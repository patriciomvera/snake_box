import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s1568646 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 125358017388676) (lf 3187075) (lf 141839281831940)) (node (lf 7969822190145161576584) (lf 999917878962176150) (lf 3375461) (lf 7969822190145161576584)) (node (lf 1035923583082487970) (lf 1013431976714764496) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12953526455) (lf 7315693613) (lf 12953526455) (lf 12953526455))) (node (node (lf 92918464454789) (lf 5436448837) (lf 3522841) (lf 92918464454789)) (node (lf 12819095703) (lf 15101272279) (lf 3457393) (lf 12819095703)) (node (lf 1417261) (lf 13134568226422340206660) (lf 1417261) (lf 1417261)) (node (lf 68723570860077) (lf 140203773452463) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 7674638256168252833928) (lf 1728595) (lf 3359035) (lf 7674638256168252833928)) (node (lf 123705863905425) (lf 139103322218715) (lf 117659019165736) (lf 123705863905425)) (node (lf 4362477613) (lf 1071984270166999238) (lf 4362477613) (lf 4362477613)) (node (lf 69823216705591) (lf 1728691) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 30238650343447) (lf 12544200349672429617172) (lf 3195211) (lf 30238650343447)) (node (lf 55528357437477) (lf 69825364418591) (lf 123159530176596) (lf 55528357437477)) (node (lf 93696104703966975552176150) (lf 128108608659625) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1581121) (lf 14020088513050138345532) (lf 1581121) (lf 1581121)))) (node (node (node (lf 10872832132) (lf 1884359) (lf 3326211) (lf 10872832132)) (node (lf 50031738707987) (lf 1777753) (lf 3539301) (lf 50031738707987)) (node (lf 89464347826474012186542088) (lf 1013430876934635680) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12953526425) (lf 139104127639725) (lf 12953526425) (lf 12953526425))) (node (node (lf 95117487743109) (lf 14832738501) (lf 3457321) (lf 95117487743109)) (node (lf 53328528777241) (lf 15101272217) (lf 3449251) (lf 53328528777241)) (node (lf 1433647) (lf 1062977070778040516) (lf 1433647) (lf 1433647)) (node (lf 139100906021037) (lf 909393) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14161191059) (lf 6107619411) (lf 3408193) (lf 14161191059)) (node (lf 8265006124671624773784) (lf 139103322218709) (lf 1523770) (lf 8265006124671624773784)) (node (lf 97318390276241) (lf 1071983720075411622) (lf 97318390276241) (lf 97318390276241)) (node (lf 140200686117051) (lf 7986798679) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 963857191877664914) (lf 990910679573217428) (lf 3391829) (lf 963857191877664914)) (node (lf 774711505958748292) (lf 123710025162911) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015777091735) (lf 1925227) (lf 105015777091735) (lf 105015777091735)) (node (lf 869299194305118384) (lf 139104060407996) (lf 869299194305118384) (lf 869299194305118384)))) (node (node (node (lf 13221568645) (lf 12101532535097922191368) (lf 3211535) (lf 13221568645)) (node (lf 33537319477269) (lf 53332287348761) (lf 3457383) (lf 33537319477269)) (node (lf 128104984289447) (lf 7181492323) (lf 128104984289447) (lf 128104984289447)) (node (lf 94905178124558541550665754) (lf 1067481769849749676) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1433759) (lf 1712209) (lf 3522861) (lf 1433759)) (node (lf 106113677910169) (lf 14967070931) (lf 3383707) (lf 106113677910169)) (node (lf 12819226795) (lf 1892455) (lf 12819226795) (lf 12819226795)) (node (lf 139101174472861) (lf 13577299093589848621104) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 46730922074131) (lf 14698602707) (lf 3547567) (lf 46730922074131)) (node (lf 12013838499) (lf 139103053717709) (lf 1835104) (lf 12013838499)) (node (lf 12550856883) (lf 860263) (lf 12550856883) (lf 12550856883)) (node (lf 140200686117039) (lf 1900760) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 31337759285257) (lf 103367511432038939215151174) (lf 3359063) (lf 31337759285257)) (node (lf 30239724216359) (lf 1008928926708973726) (lf 30239724216359) (lf 30239724216359)) (node (lf 855785096552431766) (lf 16040943787) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 869298094524989600) (lf 17114710206) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 1677795333) (lf 1794253) (lf 3408153) (lf 1677795333)) (node (lf 10805829783) (lf 5973385241) (lf 3441003) (lf 10805829783)) (node (lf 58827831861283) (lf 15772475619) (lf 58827831861283) (lf 58827831861283)) (node (lf 855787295844221082) (lf 7449927727) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 14026940553) (lf 663569) (lf 3424567) (lf 14026940553)) (node (lf 106113677893777) (lf 53332555767837) (lf 1245208) (lf 106113677893777)) (node (lf 16040583343) (lf 108203214782563847118798886) (lf 16040583343) (lf 16040583343)) (node (lf 1564735) (lf 811091) (lf 1564735) (lf 1564735))) (node (node (lf 702645114753925252) (lf 51132995510293) (lf 3457353) (lf 702645114753925252)) (node (lf 24741763391523) (lf 1826911) (lf 2080894) (lf 24741763391523)) (node (lf 1499191) (lf 7047258153) (lf 1499191) (lf 1499191)) (node (lf 140200551866527) (lf 15571026104) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 84628054252200188107210760) (lf 122610110881943) (lf 3490135) (lf 84628054252200188107210760)) (node (lf 56628540203047) (lf 123710025212121) (lf 56628540203047) (lf 56628540203047)) (node (lf 35737953558553) (lf 7315742765) (lf 35737953558553) (lf 35737953558553)) (node (lf 6778691653) (lf 1040449) (lf 6778691653) (lf 6778691653))))) (node (node (node (node (lf 1204357) (lf 1630279) (lf 3195139) (lf 1204357)) (node (lf 32437539397651) (lf 972895731106496662) (lf 3391845) (lf 32437539397651)) (node (lf 1384489) (lf 1013431976714764448) (lf 1384489) (lf 1384489)) (node (lf 12416639145) (lf 8389500973) (lf 12416639145) (lf 12416639145))) (node (node (lf 92368641532036) (lf 5167947789) (lf 3359011) (lf 92368641532036)) (node (lf 14966579351) (lf 14564384921) (lf 3482023) (lf 14966579351)) (node (lf 90673421238059478307651620) (lf 13134568226422340206628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 35738221912093) (lf 131407344877742) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 1543675923) (lf 5839167571) (lf 3391803) (lf 1543675923)) (node (lf 123708011454617) (lf 139103053766869) (lf 138549740404776) (lf 123708011454617)) (node (lf 4362477609) (lf 1071984270166999206) (lf 4362477609) (lf 4362477609)) (node (lf 69823216705583) (lf 15168323762) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 47830836387863) (lf 121510599237843) (lf 3244363) (lf 47830836387863)) (node (lf 55528088969221) (lf 123710025195735) (lf 126458199326806) (lf 55528088969221)) (node (lf 93696104730989123407757334) (lf 15638257833) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 96716463925156082222497824) (lf 16980476124) (lf 96716463925156082222497824) (lf 96716463925156082222497824)))) (node (node (node (lf 1089541) (lf 4765294601) (lf 3514795) (lf 1089541)) (node (lf 981871590655615122) (lf 5973401685) (lf 3359079) (lf 981871590655615122)) (node (lf 89464347826477860678582280) (lf 6913040483) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12416524441) (lf 139104127590605) (lf 12416524441) (lf 12416524441))) (node (node (lf 148437157003280) (lf 15906480325) (lf 3506473) (lf 148437157003280)) (node (lf 53330676293657) (lf 1794139) (lf 3219847) (lf 53330676293657)) (node (lf 7449468967) (lf 1062977070778040484) (lf 7449468967) (lf 7449468967)) (node (lf 139100906021021) (lf 909361) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10403111059) (lf 5839151123) (lf 3440961) (lf 10403111059)) (node (lf 8265006124671490523280) (lf 123709890928797) (lf 1572928) (lf 8265006124671490523280)) (node (lf 106114751766673) (lf 1908841) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115691372719) (lf 7986798647) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1253401) (lf 972894631594852500) (lf 3473749) (lf 1253401)) (node (lf 1368103) (lf 140202833862815) (lf 1368103) (lf 1368103)) (node (lf 855785096552530086) (lf 109412288176133265261609002) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 869299194305118368) (lf 139104060407996) (lf 869299194305118368) (lf 869299194305118368)))) (node (node (node (lf 13221601413) (lf 12101532535098593296392) (lf 3358995) (lf 13221601413)) (node (lf 103914654638229) (lf 5973401625) (lf 3506535) (lf 103914654638229)) (node (lf 32438747504683) (lf 6913024035) (lf 32438747504683) (lf 32438747504683)) (node (lf 105016045559987) (lf 1957999) (lf 105016045559987) (lf 105016045559987))) (node (node (lf 11678236816) (lf 663629) (lf 3522863) (lf 11678236816)) (node (lf 123705863954585) (lf 999920078253867162) (lf 3441023) (lf 123705863954585)) (node (lf 16040452267) (lf 65428391780423) (lf 16040452267) (lf 16040452267)) (node (lf 139100905906333) (lf 1007735) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 46731190509587) (lf 14430134419) (lf 3375433) (lf 46731190509587)) (node (lf 11476983971) (lf 139103053717661) (lf 1867876) (lf 11476983971)) (node (lf 12282388643) (lf 7047274537) (lf 12282388643) (lf 12282388643)) (node (lf 140200686117023) (lf 1900728) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 84628054144109948558278664) (lf 103367511432038939215151126) (lf 3408215) (lf 84628054144109948558278664)) (node (lf 56628003282983) (lf 1144037465621479582) (lf 56628003282983) (lf 56628003282983)) (node (lf 855784546461073558) (lf 1071986469458690218) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1613893) (lf 17114579134) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1677860873) (lf 1925325) (lf 3424537) (lf 1677860873)) (node (lf 12819112095) (lf 6510288921) (lf 3375473) (lf 12819112095)) (node (lf 129205167038635) (lf 15504007331) (lf 129205167038635) (lf 129205167038635)) (node (lf 855786745484361882) (lf 69826438291503) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 11879587985) (lf 123709085556881) (lf 3473719) (lf 11879587985)) (node (lf 123705863938193) (lf 68725718556749) (lf 1277980) (lf 123705863938193)) (node (lf 1450033) (lf 108203214755541699262988326) (lf 1450033) (lf 1450033)) (node (lf 35738356244535) (lf 811059) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1237015) (lf 12544200349672429731908) (lf 3490121) (lf 1237015)) (node (lf 55528088969251) (lf 53332690034775) (lf 117659958689846) (lf 55528088969251)) (node (lf 93694038668630720082395158) (lf 7047258153) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 140200551833775) (lf 8389615675) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 84628054252200188107194376) (lf 122609976631495) (lf 3539287) (lf 84628054252200188107194376)) (node (lf 100617059377319) (lf 123710025212113) (lf 100617059377319) (lf 100617059377319)) (node (lf 31339772715033) (lf 68726792478821) (lf 31339772715033) (lf 31339772715033)) (node (lf 5704818693) (lf 1024097) (lf 5704818693) (lf 5704818693))))) (node (node (node (node (lf 1335429) (lf 6912925767) (lf 3227907) (lf 1335429)) (node (lf 50031738724379) (lf 999917878962077846) (lf 3457381) (lf 50031738724379)) (node (lf 89464347826477860678582308) (lf 1013431976714698912) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12416639129) (lf 59930162339885) (lf 12416639129) (lf 12416639129))) (node (node (lf 24740957921293) (lf 14832771277) (lf 3375401) (lf 24740957921293)) (node (lf 1318945) (lf 15101272277) (lf 3539313) (lf 1318945)) (node (lf 90673421238059478307602444) (lf 13134550210374361710628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 106115557187741) (lf 909421) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 82814444134824463330082835) (lf 6107603027) (lf 3350935) (lf 82814444134824463330082835)) (node (lf 123708011454609) (lf 139103053766813) (lf 1409068) (lf 123708011454609)) (node (lf 106114751783085) (lf 1044962122311188646) (lf 106114751783085) (lf 106114751783085)) (node (lf 69823216705567) (lf 8523800679) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 47832447000599) (lf 121510599237829) (lf 3342667) (lf 47832447000599)) (node (lf 125905692598437) (lf 140202833862875) (lf 125905692598437) (lf 125905692598437)) (node (lf 93696104730988573316399126) (lf 15638241449) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106115691421881) (lf 16980476092) (lf 106115691421881) (lf 106115691421881)))) (node (node (node (lf 4630618117) (lf 5973270537) (lf 3547567) (lf 4630618117)) (node (lf 18143888236565) (lf 48934106603545) (lf 3408231) (lf 18143888236565)) (node (lf 89464347826477860678565896) (lf 7181475939) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 864792845495894168) (lf 139104127590573) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 1302673) (lf 13758931085) (lf 3522857) (lf 1302673)) (node (lf 106113677910173) (lf 14967087323) (lf 3391869) (lf 106113677910173)) (node (lf 91277957943850287122169894) (lf 1044961022799544484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 106115557073053) (lf 893009) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 12013723795) (lf 14430150867) (lf 3473729) (lf 12013723795)) (node (lf 87650737709102135901454371) (lf 139103322218701) (lf 1736788) (lf 87650737709102135901454371)) (node (lf 106114751733905) (lf 7047274597) (lf 106114751733905) (lf 106114751733905)) (node (lf 106115691372703) (lf 7986667575) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 31337759301653) (lf 990910679573102740) (lf 3490133) (lf 31337759301653)) (node (lf 30239321546787) (lf 140202699612375) (lf 30239321546787) (lf 30239321546787)) (node (lf 855785096552530070) (lf 16040960235) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 869299194305052832) (lf 115457101795695841518534718) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 13221666949) (lf 12101532535098593280008) (lf 3522835) (lf 13221666949)) (node (lf 8117414157133615890572) (lf 6510288981) (lf 3539303) (lf 8117414157133615890572)) (node (lf 32438613270563) (lf 15504023779) (lf 32438613270563) (lf 32438613270563)) (node (lf 105016045559979) (lf 7449960551) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 1187857) (lf 794705) (lf 3359031) (lf 1187857)) (node (lf 123708011454623) (lf 1810525) (lf 3473791) (lf 123708011454623)) (node (lf 12819226791) (lf 61029808136231) (lf 12819226791) (lf 12819226791)) (node (lf 864795044787617948) (lf 974947) (lf 864795044787617948) (lf 864795044787617948))) (node (node (lf 46731190542357) (lf 981902380739747986) (lf 3408201) (lf 46731190542357)) (node (lf 15235080355) (lf 139103053652125) (lf 1884262) (lf 15235080355)) (node (lf 12282388627) (lf 7047274537) (lf 12282388627) (lf 12282388627)) (node (lf 140200551866551) (lf 1769656) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 84628054252200188107210772) (lf 103367511405016791359471638) (lf 3424599) (lf 84628054252200188107210772)) (node (lf 56628540153895) (lf 1843297) (lf 56628540153895) (lf 56628540153895)) (node (lf 1515577) (lf 1941613) (lf 1515577) (lf 1515577)) (node (lf 5704884293) (lf 1040509) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 2751602697) (lf 1925339) (lf 3473689) (lf 2751602697)) (node (lf 14966595743) (lf 123709622509781) (lf 3408241) (lf 14966595743)) (node (lf 837765199746654370) (lf 1876069) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1548349) (lf 140203773485287) (lf 1548349) (lf 1548349))) (node (node (lf 14027071633) (lf 15034097868) (lf 3506487) (lf 14027071633)) (node (lf 123708011454621) (lf 68725718556701) (lf 1376296) (lf 123708011454621)) (node (lf 26941055115281) (lf 108203214782563847118569510) (lf 26941055115281) (lf 26941055115281)) (node (lf 34638576148527) (lf 679987) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 30238247673875) (lf 12544200349672429731860) (lf 3539273) (lf 30238247673875)) (node (lf 55528357404707) (lf 53332690001951) (lf 125356540198966) (lf 55528357404707)) (node (lf 93696104730989123407855654) (lf 860201) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140200551833759) (lf 8523833403) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 7969714099905612644488) (lf 122609976631447) (lf 3440993) (lf 7969714099905612644488)) (node (lf 127005875298467) (lf 123710025179297) (lf 127005875298467) (lf 127005875298467)) (node (lf 35737953443865) (lf 8389501029) (lf 35737953443865) (lf 35737953443865)) (node (lf 125908377247941) (lf 1024065) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 1335443) (lf 1753287) (lf 3252619) (lf 1335443)) (node (lf 32437673615379) (lf 999917328870719638) (lf 3506533) (lf 32437673615379)) (node (lf 89464347790445215167578120) (lf 1013431976446263456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12953526441) (lf 139104127639781) (lf 12953526441) (lf 12953526441))) (node (node (lf 9887797112474236461060) (lf 15906513101) (lf 3408169) (lf 9887797112474236461060)) (node (lf 35736342732825) (lf 14564368537) (lf 3252619) (lf 35736342732825)) (node (lf 8707655931444491223180) (lf 13134568226422339960868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 139101174472891) (lf 7449976913) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10134659219) (lf 5704933395) (lf 3375425) (lf 10134659219)) (node (lf 8264866511433774596240) (lf 123709890928845) (lf 1490998) (lf 8264866511433774596240)) (node (lf 106114751783081) (lf 1071984270166769830) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691405495) (lf 8523800631) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 819742003801809042) (lf 990910679573217476) (lf 3375445) (lf 819742003801809042)) (node (lf 125905692565637) (lf 140202833862871) (lf 125905692565637) (lf 125905692565637)) (node (lf 105015777091751) (lf 128108541542568) (lf 105015777091751) (lf 105015777091751)) (node (lf 106115557171361) (lf 16980345020) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 10000343173) (lf 12101532535098593296452) (lf 3178765) (lf 10000343173)) (node (lf 18143888187405) (lf 6510288983) (lf 3424615) (lf 18143888187405)) (node (lf 128104447402149) (lf 6778806307) (lf 128104447402149) (lf 128104447402149)) (node (lf 94905178124558541550665770) (lf 139104127393965) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1433745) (lf 15906611405) (lf 3391789) (lf 1433745)) (node (lf 123705863954589) (lf 14832853203) (lf 3416479) (lf 123705863954589)) (node (lf 16040468655) (lf 1062975421309026468) (lf 16040468655) (lf 16040468655)) (node (lf 139101174472877) (lf 663601) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 1220629) (lf 14698586323) (lf 3522881) (lf 1220629)) (node (lf 11208532131) (lf 139103322218653) (lf 1753174) (lf 11208532131)) (node (lf 3959873587) (lf 7047274597) (lf 3959873587) (lf 3959873587)) (node (lf 140200686117047) (lf 15638143161) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 31337759301641) (lf 1761367) (lf 3539285) (lf 31337759301641)) (node (lf 56627600613411) (lf 140202699579551) (lf 56627600613411) (lf 56627600613411)) (node (lf 828762948696850582) (lf 16040943843) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 869299194036617376) (lf 17114710238) (lf 869299194036617376) (lf 869299194036617376)))) (node (node (node (lf 13221798021) (lf 181426532859980) (lf 3375385) (lf 13221798021)) (node (lf 6375612447) (lf 53332287332377) (lf 3391851) (lf 6375612447)) (node (lf 58827831877675) (lf 15772459235) (lf 58827831877675) (lf 58827831877675)) (node (lf 855787295844221098) (lf 8523735143) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 10805715085) (lf 6510223377) (lf 3408183) (lf 10805715085)) (node (lf 123705863938201) (lf 68725718605909) (lf 3506559) (lf 123705863938201)) (node (lf 16040452263) (lf 108203214782563847118798918) (lf 16040452263) (lf 16040452263)) (node (lf 1135011022429847708) (lf 974899) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 46730922074117) (lf 1744981) (lf 3424585) (lf 46730922074117)) (node (lf 1351717) (lf 8265136760400524181660) (lf 2064508) (lf 1351717)) (node (lf 837769598262853778) (lf 860261) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 140200551866543) (lf 15571026104) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 84628054252196339615170568) (lf 103367511432038939215052822) (lf 3473751) (lf 84628054252196339615170568)) (node (lf 56628540137507) (lf 106389051217826615441096736) (lf 56628540137507) (lf 56628540137507)) (node (lf 35737953558569) (lf 7315742821) (lf 35737953558569) (lf 35737953558569)) (node (lf 6778626117) (lf 1040481) (lf 6778626117) (lf 6778626117)))) (node (node (node (lf 2751668233) (lf 15705260236) (lf 3490073) (lf 2751668233)) (node (lf 10671579287) (lf 14564384981) (lf 3441009) (lf 10671579287)) (node (lf 1053937981860438178) (lf 59930162274341) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 35738222026781) (lf 140203773485231) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14027202705) (lf 14027423888) (lf 3522871) (lf 14027202705)) (node (lf 106113677861009) (lf 123709890978005) (lf 100066832859176) (lf 106113677861009)) (node (lf 3288703017) (lf 131407277777095) (lf 3288703017) (lf 3288703017)) (node (lf 34638576148511) (lf 1859763) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 47830433718291) (lf 12544182333624451366932) (lf 3162443) (lf 47830433718291)) (node (lf 24741763391493) (lf 69825364451415) (lf 126456051843126) (lf 24741763391493)) (node (lf 93696104730989123407855638) (lf 15638257893) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7084410014100092207262) (lf 8255266875) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 7969822190145161576596) (lf 999917878962176198) (lf 3514795) (lf 7969822190145161576596)) (node (lf 819750800968704162) (lf 123709890961569) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 106115288719529) (lf 7315693645) (lf 106115288719529) (lf 106115288719529)) (node (lf 116561924366468) (lf 794689) (lf 116561924366468) (lf 116561924366468))))))
set_option maxRecDepth 524288 in
private def p1568646 : Prog := (q (q (ReplayFast.packedGroup 6 0x11ec23b843f084605841dd833a8b570b9c13f828504a6019c05083f28b530ef413a437b86f6036c25345a78796019410285148b4b042c28681628b47014402b84028b43100428a456186421584107459f8316165a2cec4eb04b50b6e16e82db08c1166e211846a81bf0b6406f409d813a0fca2ccc1830b2f0d941e9459583061612214c4290429164e1a88205042516460cd82768b1f0a0c13f80a3008e019a258c31504360e1c2588017802e0ca22c6c2710b170ee419b4589858609a22c3c345019e15ba00bc01703fd16161b183d28b070b641f7448b89160cda2c0c1d1074515fe05c814d03e115f6121825d04e213ac239457b86be15b22a7c2a507a111a623480748a5f09cc2978074826f0b0c09b445f840a117a0cdc45b092504360be81430219037e06f83ee832f0c541a2413785a2087a045c19b032e06940454135826a04dc1f8454789f6153c222451385420b9c13f828504a614c429681830142019a1d3c1f906160a641e482050a8e144c233846b09ea105419b83a7041d0d9e19883668af306041ea4577884610ea2bac015040115ce124824b094d15c6031805f080d117e1e5835508be0eec1dc84710a9e09c222fc3cb01ea05dc19d8495092610fc22d8471077a09c206cc17b01b110461cf83f0827b104423e40df87260cda06cc01f06aa0f2c07a845f01b2058408580df027a01722b7c345068204dc07f456d85420f422b5c25f08d201da2b4c1f906b60c841dc825a8a6705f402a80a70a65153e22d843c835b12ec0d684c48a270a342894429882a11aa202c28d0a9d0dfe0a581f0837f06040e781ea80c3053c03081be86ef0ee419d431f88520c3c2024247829e11c210bc24504b506fe0df815e80030dfc1bb831f042e0004123805104bd159e0dc83f0881f12d42118336839b06bc0e640cb85b209ca013c1250246009c08b80cb081d07360f881eb039a05122b2c18107a5158624184548abf0e2c1c3821e8abb0384191453f86da0e8a14bc243052e14fc139852f8802105a258c31506be0caa23ac47504e104be09783a2895f08c4182410d803e0d740864025827a009409244ab85421582254c42d08b9128e0d783e689430e042a0449983f6085224bc35b0ab9124600f829b0a5d11fe16c83f2831f06f40c74479815605e2084c43d08b609d206cc0ed01b20422115c35f062a0cb4195822b03fd0f1e070810c87670f1c0ae418f829e03c4089815d0766063a1b9c39d06320dca228c317078507560a881d5033511161e6855e8003111400044038956100a096c451025901162288044885b1144216443188a210c222bc4a908ad104e2578412888712bc221445b88fe11e222cc47f08b510ce25184a08847128c248441589461162066c4b101991026258840886d712641b54413892e0daa096c4330259033621180cc808b1054022440988260112000c409000101ee1ae807a88c70a54231455f851a157a2b1c1cf03dd158617383028abf090c03282728807100c000455d83f208422adc0f50211110625884408ab30ab41f9455786da0fc22aac2e105be11822a9c39d07e1154607a83970679153e121825c855f0abc156827e8a9b016c0b841cb839a072c019454b83b607740194549829a00ca28ac24304e905fe0bf851488cb13ec21a8078842f119410b43d9830e0f6211bc2370425151e121828b03f2097c242832089e70c4418984a682f305e40dd814f03c613cc27d405d80c20174203454383f2150a298c2a107a913ee03283cd02bd1086102833a828b052c0a2803288370a941ea44118952106a206c40d084100ae208802a854f062415343eb844e08941f5446380aa14c2214c463042d01ee0a1817d003e043403d842909461072234c4fb08d1151624184268a870c2c190454183f20d5c193453f852e02ac03a453d864a0ee412f453b857214de14a85368a7307e4289453783f2098229ac18905460f52298c0a90a6114ce14c8531803e01ea20fc47f083d13a618b84e907c5112e225841a8a5f0d7411a821288e30f2c07a815c88db06b40f481f103a611b222fc0f506aa0422200c4b108e106660a881c7033100ee04e803b0065032e200845f042d0326064802d019507660eb81d9006514b617383f28a5706ac1f3452983aa05b2293c2d30a4b06c41f3452383d614260e881d30065122e284848a8a4306241ea451f862a0ca228ec38d0655146e1ba82b507c51466115822907c5145e0e783f0890b1214251846a8a2b03ec0e58170890712bc24145138486097a217c4af085d14461c683e48a1f0d7c1e8450d89e21092285c29f07a91426258849a886b10d4258841688c300ac10b841109561182283c16b02de0284034450585a60f9a281c2c904d114061af83d289ff0934141448f8952123a21fc40d087d12ce04f804b00cd10e625984a9087111d625984a908e90ce607a833889fb093413f44fb895e106227cc1cf07e513de1e5833907760582236c0b90065102e205846c895b12bc25642a7854e0f5227ac4b1091513ce22384f1896210d2225c4a90895101e000802b080612ac20844058002101c20244ef89461212227c40d089d13b60e781d5036913ae257846889d30b04166821e89cf00b401781de894f000410b8405094e118a05dc2c907c502be05d80af00650a461e68065052209d2272c1790971) (q (ReplayFast.packedGroup 6 0x8bc1c484128a230b3c29544138582087a086c359053207e4086853d084d0da61b4810c87d3007c085434f84860a2c0b041c7869e071a1bbc37d03d1066e14582050a2a066c19e41198232104a16ac2d5071e0fa2156c3170559093e1278588851f0a3c1aa820506ed141e211833c841f0d5c0fc81b7041d140e0d984c489db081c002434781ea0d1a19dc19b067508060098200800b0d7c002422b856a15a2002c3150ade0d1400280cf045513960d484c4833f067c25d40fb81f605c20d1c1a3097503f600380fc81cf06bc28840bf81ce0cba058c0bf016200ca271c2ed07dd0396072851c8237046c1b944df83520f921a4c2a105ce15b41ea83ef067e05a20c2c18507a907f622881fc86330e7418c8348855b0e1c197426b8b1e09aa07dc0fb0065024e166809283fb07f410f428185a2024e1c583e280b30e7428b404782a214a200ac2e7049a0a7416482ad050200541f38303008e024c02c40fd81fa141a13cc1cf07e609e40b6817102a604d408044db858a087a261c1670689117e1fe84c282d30b9c2968169050910fe21f845e8917093c210443f879610fa22fc4df079a138a21fc3c909b508a61268229050510a621f827e802b099c00a82688843099c13485190ae90d8e1b183d087b3060c28543b5876a0e041ac855c87a7061c2cb43c7834e0f920b0c20504e103c60788160876f053c0ae4347829e0d1a1d9c1ab0a0905de0bb84bc82c713c40adc163076e056a0bbc4cb02ee131a1d3c3bb076a05721b7c143097908be1f2822f07cd007600e8236868f07041d9431b859e0f9a07fc34706820c6c28b80b901fd0dae070835b07020da62a2854086c306e41f9435b86b60f1a114c24d09fa163c05182290006019a17fc2c307c50a560bb845e806f0a5401b42ad849a140a148c3510b6101a61498068806f0d5c01b425d843a0ab20a3c3c9028d07be1a883a683bb0a2c2d3409d83ba02720a4c17b029107a61a78542838f0c2c1218205051607e419d859b04bd06de2ce845483330d941ec419787120f920bfc23506a2083a0a4c0f506aa0ef20a3c40109ea162c13a412783f2097a088c361032d043e1c383e48097071c02540c98852096a025c1a702a20664025816c8137131c0bd84bc80db015429d402d869e0c2c2104021804205d41ea828907a60d2c2c284b9005a0df417f82a50a62133426784d50a860f241d38205090201b42d04071872a045c1b5406f83e207a40e880ac805b05d42cb84d2804305d42cb84d3005a135c01084e4806f07e411a84290a6d0086010817507aa133c150806e804305d41ea83d30696161426a8021006e01be268802987fe132a010c4b902ea161426a820507920c2c1ea828907a60d2c1f983ef03b6152c1c983a3066e086c1b7836d091a124c1f183e509d6116422d80710786054c0aa8009004201bc28a84cd054a0b4c11e84ed01920524014804080df0a24037806d0b260e9c11a84cd00e70a942684071856a0a24120826304ea1334036825c806f0b6410283c905120a9417c84cd07c6090c1ba82710a86116c243402d82ea12e401b802d03a2074c26b81750b0a165c04d817507aa0a241e9834b036206bc08784d1098e135425d823506160f2c039806d00e20154266850b099e08142c98453080213d40884073898a0e0426880a909aa0f2c185817507aa0a241e9834b024e150c266850b099e08140398493066e0e4c1f782f104320874161839107c501ce032820507020f2c11a841f08b2116c039820f052209dc00c81f705b216bc1f780dd07460da42b9412787960c2c0ba83d505120f4c1a58481090e100427a840b0a76133428584cf040a0194088c33704ee0e4c2c1410f82ea0a9429884cd099e135425d8055074d00b60ba803707aa00b40a381e903de135c0d883f305fa0442016c1750b0a0fcc1f883930746086c10e836d005a135a034c3cb040a01942c88336805b05d41e9834b0b0a0f5404d83e3036206bc17c82d709a2142c17884cf005a16b409d84d5098e131411a830b079608141c0848b076100de0e783d500d20fcc1e98127006e02b408781ee80d3073c018817f02d605541f9827900d1049e1ea8531024e00c40bf816b029b05540344127839e0fcc17e82eb0a92158a01bc1cf006e04460178031028e160201bc1cf07a60fcc01b810f829a044401980a302e100de0e781ef013a00cc01b81cf03de02740f483f30b0a0f541e985170746086c10e836d06e20bc414f827905ae05b40b883e302a2043c09381b685ff0fec268409b8b0a0f5401d83e507ce07c40f4822f05fe026c284857f0b660ab410f45b3845e08741b682d707de142c17845b183f20c2c2a184810ac213d41d48336845309ac13482290401075602581d482d703ec0ed816a83430fec26b409f83421312025c04b013d16be185834d0645139627284ca8b5b00cc284809d03dd160606381ee89cb1394263409f813e01a2281c29d0a0501fe17283f28047008c040400f80fe003c04042bd857a101229ec4eb090614f218fc25f07720c82186c30d063d02e61d081d107e102b605c80ad00650ab615685590b020fba1bbc37704e1144e150851307a215de1b18208807705340a381870a1207ac01d83f281e303c40768406887f028c03343bd879601941498205087e09d41de83b902c215dc19d443f8796) (ReplayFast.packedGroup 6 0x10a4141412f866204ba099c33102650a46198853e835706ac26a4135826a1352147c36309a90a362c384d4850f13b426a4005800a135207ec0fd09a9046e08d84d484f3154c26a425f866209e202cc05909a9097618c84d481ff03fc26a40b981721352128c33104b908a62c284d48447165426a420986e61352100c50f09a9071e1d084d483770e7426a41a9867e13520d3c35f09a90406198810083470cc41d1419f868613520cbc34109a9065618a84d483070cc410441798a0213520b9c18707a905ae2b3847082d307241f84163803e156a0a8c0e30aa904560d7819681f700c407d40ed834e0f9a053c0a70941033618780ed022a033200ac021002905061be83570641008e0a083ed077211d2007c00f0045050e21d843d0846116c1474141881e0fb208ec385024a088c1934111873203cc19e410981520bda030c14f00c203c2082c35507d103561ec80d481c70e5411440bb832a04c408e40af843208741c840a7890a14a2049c13f020901a627a84f1072e0d4c07a84f6802b12f41a78069012602bc26480a7098e053c0dd83ff09a20b2405d838d002902be0d484df045e0f9c1c48286815711ec24a858c80d312f40498069014f060c0574069897a02ac071809300ea131c08484c5099e01a403fc3ff00e501a60a080a707a20d8c1a5836509aa134c149830b00d201fc0a84109800201ac06a83ff0a261382071c0ab0975035614f83d106ca15dc0c840ab815612f40c18001099a02be20d81c681571314000834f015e02ac26340af833a141426640ab869e024c1d984c905a602bc0a781bb097a005426880ab01aa133c0a0817881ab0a7c1268420802b01ac152801506c61084267843f09aa090403284fb0526081408440af897a0d940a083d10a9e0a7c2688479099d024e00084cc80ff133c26a8205040101a60dc836107e20b641c9806880eb068c2624001869e000403a807f033e132203fc0010826071a03ac34f0002067418d81c6800300041fc84d88003038c0e38299015e095c00080750b2a03541378143040e044416a83150a020d7c049834502ce01fc10f40d580ea00041a484ce80eb035405780750979050e03a845e81ab035400080af0b32015426a81ef09a5044602a84bd0a661064275852909a5039602a82bc81ab000406a80af041205a403a84c081ab00040c18531099d01d605380d502850006057825703c201ac0728297040e133c03a851d04a2137400084be80eb131c06a806504a201d4088841701d6058a072c06b069e02bc05382090622039426380d502d60dbc0f140e5899e131c05380d502d609440f1836501ca05042624143828605ca128c06508d2134a0d5c0330a960e841f8417383c6112c29940af81c602bc0e340db84a20bb412f40af89760d3c0b9831b0a06050416783e306ea035405781e3014a12ac26781ab051a076c1038291097a036c269855f070e0b941f783a30a020d7c18a84c2852316542cc84d509a60f241028290815f0c6c2818141059e0f8c1ba8449089a120c21982c5097a0d74057855f01b6134a057c2cf05ca01fc1f781db072602bc25783b0858b16542cc831f09a905ce1a784bb0a220b3c1f1831b0a06050426484c7029e03540f0806b02e6133c2a3817905b202941f9830509ce0ac6113823e84030f3410041698a620a840b442978a620a841b1818c82e714c4289818c82d7111c20084d503ba133a06dc38101b5054622381e281ab0fe406a84d8829b0e3c1f141358a320e2c28f40d581c6071c195834f02d6131c0dc83f305b20a34121826f00fe06ac25d80a700aa035403a852f08320f24275848309aa10142a98595056a087c25e83e301260e3c26983b509890356195834f037205ac263826f035612ec02a805b029a12f403f80d50aa6087c049800109a50356195834f037205ac26383f305b209bc0d584bb00aa016c0a683f100fe04d4146825703c2135406a83c902a206d40b983e3056a0c920b9c36d071e087a06ac3f301aa05ca0a6c5950306166426a8171029a134a0d5c3f305d601fc1f8806b059e0c6c1f1850306ea157c1b684d30356036c25e41ab8b2a03ec1d1416b86560d3c0dc81bb09920ac42688065079a0fcc16c829700aa12ec0d5852b058a05aa158c065051a0fcc16c844508f6103403a8511097504d611783e506da087a099c37102660e8a06ac1350202001c06a83c305620952195c4cf03720caa082c35901c204121a7c3fd09ad0cae29681c787fe13420b5c22f07ca155c10f414d81d6071a071c06b01c503ee017818302d6053407d40e38042038a192c2050af90c7e0f484d286230a842d542b3842e0c34192837b0641005e00b832a842f0adc10b42878586087a12fc28709660aca122c41700ed08a618883368403019427884010451025604a820104d908a62d484fa83230a7c114417d872e0d4419b410d88860642071c17d0979036e0708368800301541ac829903f214cc086841901b6038c275848304be0c7c122800080e30de4038428f87920a3a0cdc3c9033501c61ef807081fb054c07e41c78792071a16ac35f096106ce0d982d4845b0f241a7402d879200b2100c22d040101d6053805500e903961c684e901c911a614c80a700aa11a429c418b831612e2294c28b0a71104e0ce85110346104a28ec57b09d9104e26284df07ce))) (q (q (ReplayFast.packedGroup 6 0xd74081823505120004001849f08ae124410a820303e6001c14682bc800f000c24f84570922000410284cf053e133400380150341005e08181b9039e0724263809b048e132200ac49f08ae124410284cf01ce131400a855f05220bb40e883f2802b1294216840d09361104278810307ca0f1c0ce81b1099212ec06c8463098e05d412f400386ba040c0008235051201ac00184cd000e0e4c1d883fb06ea135c1f283e303620ad425d80a9002a094416b821b034604bc017803103a2031c1f982f505b2026c17b813d08c500560ca81a7026a005a003c01f06ba00540bc819f000e05d4075820301d2042a00ac00102d213240818517098e026c0a780f5020a1094278816a8007068414f8207099e007c1ae8103046a000400183b10726145c2638149000f06540d381968007039c140829f040e133c11a828906ea0e941f182ff078e0994131821f03a6114418b82ad010a0e7c06883290006001c1028593079e055c22981cf0a9a051a000c4cb0002133403f84cb002a01ac1ea818d01320ffc00084cd00f60d3c05bc55f01b5026626583ff0996134c1fe800c8127060426384b90306052426780bb05ce094c1f9828503ca026203dc2e5057e00f42a583f2801b0c7426b800d09960fe426c80830972000400a84cd097a01cc13482c904ee07c406d83d1031a09341b384cf040e0a4c049821f0a32089c1c7826d0612131402780a501c201ea049c27902ce0972041c2a900e900361ab84d7001a0a2415482a100e612e426784cd048607e404182b5059e0b04166825b0976087c2358055041e045427781ef064e131411480e10979020e0068073099a0a842678243055212e414484d70106049c0f7846b045213bc25e80a109461312041c05500c3149425d400d83c20c7426b80750af212e42638093059203b426482d3001a00960b984bc801b05ec00f814f0592095c1ab84c5050e058c1c0813f01c212ec0ce835b084a109c2788441019a10bc241818f023a00940918125076a0c9c08b800d03e6020c02e826704da0184120804f0811024e26b84cd01260f9c26b84cd063a01d425c8579035e13140b984bd0136007c09f836a81270c7403a84b9053207e426b82b5059e0b0416684bb043e0154107811504c2131423584ef03d2028414784bc811f0c0c180803d03ce0fac11f4075830a0bcc03a806b07a20f540c4818b09960d9c1a784d904f20f540c484cb07e2071c1f983ff01660bac1728033043e08ec166830880eb131c03584d303720c4426b82f309b20f441ea834b02ea06240c584cb097a0d9c1b7811b02420ffc03a83e307ce023c27381b5016e0ac4184408f89a60e0407081210372075c0ec80b3007a0c24173823b040e0e4412e80eb0126109421384f109060e9c19140758702038409082cf059a0b0416484bb00ea087c26681bb01420fbc244848705ce113c218840b099e078c092808f0a51046e26583ff098a046c273813103be0b340a641df847e087c17282c1060104c61c481bb04120fbc09882eb03bd046e26284e5023608bc1f382c1043d0bce1fc82f286230ff4179c52109950b760d78115045e0f9c128821e80df0fd426b403b830e00ec037420f86ea0e041f281af09890756102834d061607e40ea820e84ef01cc1ea4249840a058413b824900c6118214ec29d09f90abe1298450850f133429384ca83a70fbc1f881d305e109fe0e983f284eb0d4c2a8426b8a160a7c126818104d500de15c8055006d09c6081826f02920804039828684d30b0c24541f1859210820eac51b0ac1011e0ea804683d708740d1414b840a0e5c1f684b7096a116c2118271077205f2029c05309e503061ff82a8816703040598032816302e4058409f833a07c40f585090392052c04f84c8841f090c102820e80830104019419f834e06540cf40db85920f8a069c2af01b502ee17382a104fd02161c3820904f209741f280d30175020e0418085094d02d605a80c50065057607a814f02f60374286815c84970a84103410180720c1a074c4a90921033e14082c905aa0c04172821e8033081411a845908b6164c13a82770032092c16e8406800f033c08040038006001c074424f87a6132a01ec303007a0c0211bc24f04d20bcc164416385920f9a030c17b00c1008e1e4802281bb0d540b140cd81ba0332055c3c90155076e14d823682c30f240b0411186a6044207dc1db01f505f61e2817c85eb06042b1401580d60052063c2f5018d0b5e17a82d6847b0bd411e42f385ea0bca178c2f505e10c1e18384d0860b0c14268430386061342180c30109a10c2618484d08183030426840c5818a1342059c0b309a102d605a84d085c70b8c26842c18582134215fc2bf09a1030e06184d085fb0bf4268429d853a134211dc23b09a10bee17d84d085d30ba426842eb85d61342172c2e509a10b9e17384d0858f0b1c26842cd859a1342165c2cb09a102de05b84d0859f0b3c26842f985f21342164c2c909a10aa615484d085430a8426840bd817a13420fec04d03f9046e1c4811a851b06540d3856505190c3e149859283db11fc11640d982f6053c0c780d8802b040c00a40a181c2128204cc067014202640f642d5870e0f8a114c18704510b4e0d78115026f04dc1f342c58a621342011c3dd03860e6c0114237803608da15ec195034e0cb2152c29f052f) (ReplayFast.packedGroup 6 0x13340c484d300ea020c14482a3099e0fec0fc82350486135c0ea80b1045212f4001825b08d613bc05084c5035e0dfc2914003856a0ae4030400180d600040018019099e008414d823507a20f541a58187097a007c0128027099a004426981f9042a1154241801a802301ac00080030032133c0108025004e15e41ea8187097a05d41e8834b098e08040088015084a10ac27880170025005607a801f005a042a009c06b0002000c00c84cf0042009401384cd07aa061c25e8175083e118c01b84ba8023131c1e580f5099a01ac069801f02ea08d414d821b062e08f40088013052e0f04017828505de00ec1f88411072604cc148803301160cbc01a84c901ae03740ae8425085606f422c8499002900ee0f2810f034100be13e827f00cd004e12982af009a0a0a008c21b099a007c14d81f303fe0854008801308a61174278840d085a005c231810b07e6104425d813b05de02b402040278af2034c12684ff054a06440fe826a804b000c000802107aa061c25e83d10032133c0c1820103520a6c101849108ae11f422a848309a608d41f782d904f6006c26681a10a4e108425d82b50211006e00f83fb0142135c2628115003500860008019099e0b9c1f9850900060314183803f007a08940e783ef00d60f441ea8187097a024c0d481bb01a6087a00cc00300020a4c01084cd0af20f441ea84c7069605d40c38065079a12f400f8149040200941fd803b059600bc0f28019086a009a01dc149003e0f340328293097600ec03b8079011a024401781b9039200642648437029e0f6c086402f817209e41f9802f05d60b94019823b043d00ee0a4801f079a01941498417083a13c42008415003200ec10a81f307e600bc16c82fb04e60904133403b846200be13c80b907e602d41728309058e087a013c07700f2013c0528094804b000c00080210af2131c1ea8187097a052410084d3003e0f340328175099a0a4c13784d7001a09a429381d3097606ec054821f00f208bc168841703ca108420083f30482032a010c003052600041218021098e0194012820109a60d5c0fc802f02ea061c25e801f0ad6015425d802709ae00340d8823507ce0ad4064402785260fec0288026805f000c1ea4027886e00ea012c021098e000c00081490049008600185790001000e0008289000601cc15084cd099e00842638181004e0f4c0bc84bd06a208141e484f9003e0b6417e82f905d60b9411682f5037e11ec2398477028a13ac2568415084613141088213022207d40fd8239005e135c2af83e2805f0f24071819d048603941c184bb034a13241ed83e107520adc12c833708c20eec2798063010e0112013c0010042131c0e783f300020084263818100d6000c15084cf051201cc26684d3001a014422a81cf08e6017425e801f092e081407e805903f20d5c10a823304720df417e82eb05ea027c0d5813b028a00bc262811f0142038405380470912121c02b8055099210c42058217004d01760f682228043000c15084cf00e61334144800100d6056403684d3001a014421b805d0042026a028c1f9048613ac241852904b6085c0a0805700a20aec186406d82b20f4c13884bc80bb000c15084cf00e61334000805d0292077425e847307a6120c1bb84d280bb000400182a1099e056403984cd04960a2411484bd000a134c01dc1f906ae0f340328243003e15ac02b805100aa12ec05e803b08ce11bc2358401081a1054277827300f208540a0809704720eec078403b83f2090c12d82b505760acc240848708021164139821505b208c418240378342001e0d883e7045e156410f40038002000c00384d307a612f4016c13f098a039c0d0401581ea0f2c27884f5067213dc189805c800f000c0008007045212f400f813f098a00540dd801b099a0fec26b81af026d006e26283fb006e135c25d81ad0366136c1f34015800600040038229097a04fc262801f002a0a7c27184cd07f600dc26b84bb022a06cc10f40158006000411484bd027e131400f813b0512133c10380ff079e145c263809b00ca0fc40dc81d1039211b426484bb029e02a4232400786ae000c09d82890616001c266829f099e08141e4801509260eac19b4019837207240af814f099100562678205000201ac22c8491097a008400a84c701f613e417a809d0a2e07ac1784015840a11640ed83c9077a019407b80f90031001e00083fb000e135c24382dd08161314036813f097612f40d8803a8007000411a828900d6000c25e83d304520084269834d0616006c1fd84d7002a083c26683b103f207a41c985610902145c1f88169066a0ccc27884c703720edc264401b80020f4c269822906160d3411a806b0936127424f840109ea120c22b8007099a03542678593040a0f24016801b02fe038c19b812b03ee0b6c124400787f607a410784d6800708d4144835d003e000c269807b093e001c22b8593042a133c0fc829f099901ee00184d3003e0d74000823505120fec26b820f002a133401b81f9097608540d8845507ce13ac241822a802b0a7c10783b10726074c10c821d05860bfc2518390800f000c269801f06ba000411a8289094a127c2168457042a07e4266829f07f6135c00382c305a2074c0dd821e800f007c08183e307ce06bc26280af01c20d6c0838175013603ac0e784f902e2028c1784003803e)) (q (ReplayFast.packedGroup 5 0x163c11b806e8013000426c806f000e12e414c8351000213641cb83c500060fe4265800f0542133c1028243002212f400f8149098e060402584c907ba00240b080ab0296008c23b81c5082a108c1878211067a05f40718221047207ec077800b0776118401584030b4602240224009800e12e4001800f0542133c00884bd0292131c00084d907f2132c0c0804b0992007c102829906a20e5c1e282df05c2004c005833d092a12342498459061e0844110823903e607ec2478017000e12e402f84f300b6000426c83dd07f2132c0c083970372070c0b68461002a0efc0aa815300e20dd400480bf0989005e02f84f307ba0e5c1d683af002a04a409680b502260734262401588c204642b8400b80b603ac07780f302de05c40aa81530396002401a800b0ae1004e00f820505320d441cb83c5028e14540cd845308ee03cc18782110846088411c81508023000426c83f9049d003e00084d907f2132c0cc800109b20fe426580030af2131c00384b9072e0f1425e809b0292133c00782d905c6157c1e384c907ba07041a3843907d9003e001800109b20fe400384b9099615e426384bd0292133c162801f01360a640c1808f050a0b3c02d84bb00d20154122400786a2000426c8397078a0fe426580030312020c15480c30a6a0f5c2bc84cf06ca131c10284bd01ea09d4249845b054e13340cd822d00b60b640408101001d000e00083f709b1000600084b90006132c00380c1040201d2003c00309960d3c0088007000212e403a8185098e0f2c2cf84bd01ea000c0bb84cb06de0d4400984cd002a005c16c82e7099e081414a822d037211dc1f8842307260cf200bc18503060fcc1f7836102720e4c05981a3060e0c0c10d821d062e043c15a823f09ce00e40c983c30482005c02d828500fa012412a4017879603d40ad85a5086e10ec2758423067a082c12d4015879603d40c1828b099e0b9c14283ef06c2016c1c9815b0b4a10ec106850680270a0416480cf016e08fc172803c8023000c0144007800212e400180c10995000e00084b903120f5415481a1000212e40c4801102f214d426783c9040a0f54154828907a60d4425e82a7099a039c00184c5002607d40fd8017002a00640d1803103a2001c1f984bb05b20bc42be82ab00a500661dd84cf0792081428b83f107de074c26381b905b20aac07a81430afa13cc0218164802b04fc1e48205002a114c24d801d0032145c1f784c705b203d419d822c80330f2410282350726068c1d8833702520de424982db08b608b200bc21b043a043c16a81b105ad00561e48205080213d406f822c8027081412181b702fd004600084b9054e) (ReplayFast.packedGroup 2 0x213641fc84cb0006001c114800902f208040c0824b00e60012004c00109b2000c00440078006000426c80070013134c1fa800c800f001c25c8183000213641fc84cb0006002426680730af2131c0cc84bd0292133c14e824d05d2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1568646 : (runProg 5 (evenMask 217) (s1568646,get4 s1568646 0) p1568646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  intro h26 h36 h56 h58 h64 h90 h100 h122 h123 h124 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1568646 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1761 u97 97) u100 100),Z3318,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z597,(R Z2219 u123 123),Z3775,Z597⟩,⟨(R Z966 u67 67),(R Z2482 u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u124 Z1427 124),(R u56 Z2766 56),(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩,⟨⟨Z179,(R u37 Z1906 37),Z3439,Z179⟩,⟨(R u71 Z748 71),(R u124 Z2255 124),Z3829,(R u71 Z748 71)⟩,⟨Z1076,(R Z2562 u58 58),Z1076,Z1076⟩,⟨Z1509,Z2850,Z1509,Z1509⟩⟩,⟨⟨Z386,Z2064,Z3589,Z386⟩,⟨Z802,Z2358,Z3991,Z802⟩,⟨(R u56 Z1197 56),(R Z2641 u123 123),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1566,(R u121 Z2944 121),Z1566,Z1566⟩⟩,⟨⟨Z499,(R Z2143 u58 58),Z3663,Z499⟩,⟨Z877,Z2401,Z4133,Z877⟩,⟨Z1365,Z2677,Z1365,Z1365⟩,⟨Z1606,(R Z3183 u58 58),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3327,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z618,Z2223,Z3783,Z618⟩,⟨Z994,(R Z2487 u128 128),Z994,Z994⟩,⟨(R u124 Z1439 124),Z2788,(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨Z285,(R u101 Z1936 101),Z3512,Z285⟩,⟨Z771,(R u124 Z2268 124),Z3861,Z771⟩,⟨Z1129,(R Z2588 u122 122),Z1129,Z1129⟩,⟨Z1535,(R u64 (R u56 Z2867 56) 64),Z1535,Z1535⟩⟩,⟨⟨(R u65 Z422 65),(R u57 Z2076 57),Z3615,(R u65 Z422 65)⟩,⟨Z807,Z2367,(R (R Z4018 u26 26) u90 90),Z807⟩,⟨Z1220,(R Z2646 u123 123),Z1220,Z1220⟩,⟨Z1583,(R u57 Z3013 57),Z1583,Z1583⟩⟩,⟨⟨(R Z541 u67 67),(R Z2166 u122 122),Z3708,(R Z541 u67 67)⟩,⟨(R Z911 u90 90),Z2415,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1373,Z2700,Z1373,Z1373⟩,⟨(R Z1654 u128 128),(R (R Z3209 u122 122) u125 125),(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u36 Z1842 36),Z3384,(R u65 Z65 65)⟩,⟨Z664,Z2230,Z3789,Z664⟩,⟨Z1003,(R u57 Z2499 57),Z1003,Z1003⟩,⟨Z1470,(R Z2802 u120 120),Z1470,Z1470⟩⟩,⟨⟨(R u71 Z330 71),Z2011,Z3534,(R u71 Z330 71)⟩,⟨Z790,(R u101 Z2313 101),Z3881,Z790⟩,⟨(R u71 Z1169 71),Z2594,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1542,(R u56 Z2882 56),Z1542,Z1542⟩⟩,⟨⟨Z444,(R u121 Z2102 121),Z3620,Z444⟩,⟨(R u65 Z845 65),Z2372,(R (R Z4027 u26 26) u90 90),(R u65 Z845 65)⟩,⟨(R u121 Z1274 121),(R u56 (R u36 Z2653 36) 56),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1588,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z1588,Z1588⟩⟩,⟨⟨Z560,Z2191,Z3716,Z560⟩,⟨Z922,(R Z2430 u103 103),Z922,Z922⟩,⟨(R Z1392 u123 123),(R u101 Z2742 101),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z1658 u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R u101 Z1891 101),Z3433,(R u36 Z156 36)⟩,⟨(R u71 Z736 71),(R u36 Z2238 36),Z3805,(R u71 Z736 71)⟩,⟨Z1041,(R u121 Z2525 121),Z1041,Z1041⟩,⟨(R Z1496 u125 125),(R u56 Z2813 56),(R Z1496 u125 125),(R Z1496 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R u56 (R u36 Z2030 36) 56),Z3575,(R u71 Z367 71)⟩,⟨Z798,Z2342,(R (R Z3942 u26 26) u90 90),Z798⟩,⟨(R u71 Z1175 71),Z2616,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1553,(R u57 Z2926 57),Z1553,Z1553⟩⟩,⟨⟨(R Z487 u90 90),Z2135,Z3656,(R Z487 u90 90)⟩,⟨Z865,Z2382,(R (R Z4033 u26 26) u90 90),Z865⟩,⟨Z1341,(R u56 Z2660 56),Z1341,Z1341⟩,⟨Z1595,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z1595,Z1595⟩⟩,⟨⟨Z571,Z2203,Z3722,Z571⟩,⟨Z935,Z2462,Z935,Z935⟩,⟨Z1400,(R u56 Z2757 56),Z1400,Z1400⟩,⟨(R u36 Z1726 36),(R u64 (R u56 Z3273 56) 64),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1765,Z3319,(R u65 Z21 65)⟩,⟨Z605,(R Z2220 u123 123),Z3776,Z605⟩,⟨Z970,(R Z2484 u128 128),Z970,Z970⟩,⟨(R u124 Z1429 124),(R u56 Z2768 56),(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u37 Z1912 37),Z3477,(R (R Z190 u67 67) u100 100)⟩,⟨(R u71 Z749 71),(R u124 Z2259 124),Z3830,(R u71 Z749 71)⟩,⟨Z1098,(R Z2563 u58 58),Z1098,Z1098⟩,⟨Z1514,(R (R Z2855 u103 103) u120 120),Z1514,Z1514⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z2067 57),Z3591,(R u1 Z389 1)⟩,⟨Z803,Z2361,Z3997,Z803⟩,⟨(R u56 Z1200 56),(R Z2642 u123 123),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1568,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1568,Z1568⟩⟩,⟨⟨Z500,Z2144,Z3665,Z500⟩,⟨Z880,Z2409,Z4142,Z880⟩,⟨Z1366,(R u124 Z2682 124),Z1366,Z1366⟩,⟨Z1627,(R (R (R Z3205 u122 122) u125 125) u128 128),Z1627,Z1627⟩⟩⟩,⟨⟨⟨Z35,(R u36 Z1822 36),Z3337,Z35⟩,⟨(R Z647 u69 69),(R u36 Z2225 36),Z3784,(R Z647 u69 69)⟩,⟨Z995,(R u57 Z2490 57),Z995,Z995⟩,⟨(R u124 Z1440 124),Z2796,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u101 Z1937 101),Z3514,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z777,Z2276,Z3868,Z777⟩,⟨(R u7 Z1148 7),(R Z2589 u122 122),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1536,(R u64 (R u56 Z2868 56) 64),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z424 65),(R u57 Z2080 57),Z3616,(R u65 Z424 65)⟩,⟨Z810,Z2368,(R (R Z4019 u26 26) u90 90),Z810⟩,⟨Z1222,Z2647,Z1222,Z1222⟩,⟨Z1584,(R u57 Z3014 57),Z1584,Z1584⟩⟩,⟨⟨Z546,(R Z2167 u122 122),Z3712,Z546⟩,⟨Z917,Z2418,Z917,Z917⟩,⟨(R Z1389 u123 123),Z2722,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z1655 u128 128),(R (R Z3210 u122 122) u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u36 Z1843 36),Z3401,(R u65 Z68 65)⟩,⟨Z690,(R u36 Z2232 36),Z3791,Z690⟩,⟨Z1025,(R u57 Z2503 57),Z1025,Z1025⟩,⟨Z1474,Z2806,Z1474,Z1474⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u56 (R u36 Z2023 36) 56),Z3543,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z791,(R Z2325 u125 125),Z3883,Z791⟩,⟨(R u71 Z1171 71),Z2611,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1546,(R u57 Z2919 57),Z1546,Z1546⟩⟩,⟨⟨Z447,(R u121 Z2106 121),Z3652,Z447⟩,⟨(R u65 Z849 65),Z2374,(R (R Z4028 u26 26) u90 90),(R u65 Z849 65)⟩,⟨(R u121 Z1276 121),(R u56 Z2654 56),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1589,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1589,Z1589⟩⟩,⟨⟨Z568,Z2193,Z3718,Z568⟩,⟨Z924,(R Z2432 u103 103),Z924,Z924⟩,⟨(R Z1393 u123 123),(R Z2748 u125 125),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z1712,(R (R (R Z3260 u123 123) u125 125) u128 128),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R u101 Z1892 101),Z3434,(R u36 Z159 36)⟩,⟨(R u71 Z739 71),(R u36 Z2241 36),Z3826,(R u71 Z739 71)⟩,⟨Z1058,(R u121 Z2529 121),Z1058,Z1058⟩,⟨(R Z1499 u125 125),Z2824,(R Z1499 u125 125),(R Z1499 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z2052,Z3577,(R u71 Z368 71)⟩,⟨Z799,Z2346,(R (R Z3962 u26 26) u90 90),Z799⟩,⟨Z1182,Z2618,Z1182,Z1182⟩,⟨Z1554,(R u57 Z2927 57),Z1554,Z1554⟩⟩,⟨⟨Z493,(R Z2138 u58 58),Z3658,Z493⟩,⟨Z868,Z2383,Z4042,Z868⟩,⟨Z1362,(R u36 Z2663 36),Z1362,Z1362⟩,⟨Z1597,(R u57 Z3112 57),Z1597,Z1597⟩⟩,⟨⟨Z572,Z2207,Z3724,Z572⟩,⟨Z948,Z2463,Z948,Z948⟩,⟨Z1402,Z2758,Z1402,Z1402⟩,⟨(R u36 Z1727 36),(R u64 (R u56 Z3278 56) 64),(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u36 Z1773 36),Z3321,(R u65 Z22 65)⟩,⟨Z609,(R Z2221 u123 123),Z3780,Z609⟩,⟨Z992,(R Z2485 u128 128),Z992,Z992⟩,⟨(R u124 Z1430 124),Z2772,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨Z261,(R u101 Z1933 101),Z3508,Z261⟩,⟨Z758,(R u124 Z2261 124),Z3832,Z758⟩,⟨Z1102,(R Z2565 u58 58),Z1102,Z1102⟩,⟨Z1529,(R u64 (R u56 Z2861 56) 64),Z1529,Z1529⟩⟩,⟨⟨Z410,(R u57 Z2070 57),Z3613,Z410⟩,⟨Z804,Z2365,(R (R Z3999 u26 26) u90 90),Z804⟩,⟨Z1210,(R Z2644 u123 123),Z1210,Z1210⟩,⟨Z1569,(R u57 Z3010 57),Z1569,Z1569⟩⟩,⟨⟨Z503,Z2154,Z3670,Z503⟩,⟨Z903,Z2411,Z903,Z903⟩,⟨Z1367,(R u124 Z2688 124),Z1367,Z1367⟩,⟨Z1633,(R (R (R Z3206 u122 122) u125 125) u128 128),Z1633,Z1633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u36 Z1827 36),Z3339,(R u1 Z42 1)⟩,⟨Z653,Z2227,Z3786,Z653⟩,⟨Z996,(R u57 Z2493 57),Z996,Z996⟩,⟨(R Z1441 u90 90),Z2797,(R Z1441 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1938 101),Z3515,(R u71 Z320 71)⟩,⟨Z787,(R u101 Z2304 101),Z3874,Z787⟩,⟨Z1151,(R Z2591 u122 122),Z1151,Z1151⟩,⟨Z1540,(R u64 (R u56 Z2873 56) 64),Z1540,Z1540⟩⟩,⟨⟨(R u65 Z427 65),(R u121 Z2093 121),Z3617,(R u65 Z427 65)⟩,⟨Z833,Z2369,(R (R Z4025 u26 26) u90 90),Z833⟩,⟨Z1225,(R u56 Z2648 56),Z1225,Z1225⟩,⟨Z1585,(R u57 Z3015 57),Z1585,Z1585⟩⟩,⟨⟨Z549,(R Z2169 u122 122),Z3713,Z549⟩,⟨Z919,Z2420,Z919,Z919⟩,⟨(R Z1390 u123 123),(R u101 Z2729 101),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z1656 u128 128),Z3237,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u36 Z1844 36),Z3410,(R u65 Z70 65)⟩,⟨Z704,(R u36 Z2234 36),Z3792,Z704⟩,⟨Z1028,(R u121 Z2516 121),Z1028,Z1028⟩,⟨Z1475,(R u56 Z2807 56),Z1475,Z1475⟩⟩,⟨⟨Z334,(R u56 (R u36 Z2028 36) 56),Z3572,Z334⟩,⟨Z794,Z2329,Z3884,Z794⟩,⟨(R u71 Z1172 71),Z2613,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1547 u90 90),(R u57 Z2920 57),(R Z1547 u90 90),(R Z1547 u90 90)⟩⟩,⟨⟨Z453,(R Z2112 u97 97),Z3653,Z453⟩,⟨(R u65 Z853 65),Z2375,(R (R Z4029 u26 26) u90 90),(R u65 Z853 65)⟩,⟨(R u121 Z1277 121),(R u36 Z2657 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1592,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1592,Z1592⟩⟩,⟨⟨Z569,Z2194,Z3719,Z569⟩,⟨Z926,Z2435,Z926,Z926⟩,⟨Z1394,Z2753,Z1394,Z1394⟩,⟨(R u36 Z1723 36),(R u64 (R u56 Z3266 56) 64),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R u101 Z1901 101),Z3436,(R u36 Z160 36)⟩,⟨(R u71 Z740 71),Z2250,Z3827,(R u71 Z740 71)⟩,⟨(R Z1070 u69 69),Z2541,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1500,Z2843,Z1500,Z1500⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z2058 u100 100) u103 103) u120 120),Z3578,(R u71 Z369 71)⟩,⟨Z800,Z2348,(R (R Z3981 u26 26) u90 90),Z800⟩,⟨Z1194,Z2619,Z1194,Z1194⟩,⟨Z1564,(R u57 Z2928 57),Z1564,Z1564⟩⟩,⟨⟨Z496,(R Z2140 u58 58),Z3660,Z496⟩,⟨Z871,Z2389,Z4044,Z871⟩,⟨Z1363,(R u56 (R u36 Z2666 36) 56),Z1363,Z1363⟩,⟨Z1598,(R u57 Z3118 57),Z1598,Z1598⟩⟩,⟨⟨Z594,Z2209,Z3760,Z594⟩,⟨Z958,Z2468,Z958,Z958⟩,⟨Z1411,(R u56 Z2764 56),Z1411,Z1411⟩,⟨Z1755,(R u64 (R u56 Z3279 56) 64),Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3322,(R u65 Z31 65)⟩,⟨Z611,(R Z2222 u123 123),Z3782,Z611⟩,⟨Z993,(R Z2486 u128 128),Z993,Z993⟩,⟨(R u124 Z1438 124),Z2784,(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨(R Z269 u5 5),(R u101 Z1934 101),Z3509,(R Z269 u5 5)⟩,⟨Z770,(R u124 Z2265 124),Z3854,Z770⟩,⟨Z1125,(R Z2567 u58 58),Z1125,Z1125⟩,⟨Z1530,(R u56 Z2862 56),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z2074 57),Z3614,(R u65 Z415 65)⟩,⟨Z806,Z2366,(R (R Z4017 u26 26) u90 90),Z806⟩,⟨Z1213,(R Z2645 u123 123),Z1213,Z1213⟩,⟨Z1580,(R u57 Z3012 57),Z1580,Z1580⟩⟩,⟨⟨(R Z540 u67 67),(R Z2164 u122 122),Z3707,(R Z540 u67 67)⟩,⟨Z909,Z2414,Z909,Z909⟩,⟨Z1372,(R (R Z2696 u100 100) u120 120),Z1372,Z1372⟩,⟨Z1644,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1644,Z1644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u36 Z1839 36),Z3372,(R u65 Z63 65)⟩,⟨Z663,(R u36 Z2228 36),Z3787,Z663⟩,⟨Z1000,(R u57 Z2497 57),Z1000,Z1000⟩,⟨Z1469,Z2799,Z1469,Z1469⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1939 101),Z3528,(R u71 Z321 71)⟩,⟨Z788,(R u101 Z2307 101),Z3875,Z788⟩,⟨(R u71 Z1165 71),(R Z2592 u122 122),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1541,(R u64 (R u56 Z2879 56) 64),Z1541,Z1541⟩⟩,⟨⟨Z440,(R u121 Z2096 121),Z3619,Z440⟩,⟨(R u65 Z840 65),Z2371,(R (R Z4026 u26 26) u90 90),(R u65 Z840 65)⟩,⟨(R u57 Z1248 57),(R u36 Z2650 36),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1586,(R u124 Z3098 124),Z1586,Z1586⟩⟩,⟨⟨Z554,Z2170,Z3715,Z554⟩,⟨Z921,Z2427,Z921,Z921⟩,⟨(R Z1391 u123 123),(R u101 Z2738 101),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z1657 u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3432,(R u65 Z71 65)⟩,⟨(R u7 Z714 7),Z2236,Z3803,(R u7 Z714 7)⟩,⟨Z1032,(R u121 Z2519 121),Z1032,Z1032⟩,⟨(R Z1495 u125 125),(R u56 Z2811 56),(R Z1495 u125 125),(R Z1495 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R u36 Z2029 36),Z3574,(R u71 Z362 71)⟩,⟨Z797,Z2335,Z3885,Z797⟩,⟨(R u71 Z1174 71),Z2615,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1551 u90 90),(R u57 Z2922 57),(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩,⟨⟨Z455,Z2117,Z3654,Z455⟩,⟨Z864,Z2377,(R (R Z4032 u26 26) u90 90),Z864⟩,⟨(R Z1282 u90 90),(R u56 (R u36 Z2659 36) 56),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z1594,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z1594,Z1594⟩⟩,⟨⟨Z570,Z2195,Z3721,Z570⟩,⟨Z932,Z2457,Z932,Z932⟩,⟨Z1399,(R u56 Z2754 56),Z1399,Z1399⟩,⟨(R u36 Z1724 36),(R u64 (R u56 Z3272 56) 64),(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3437,(R u36 Z161 36)⟩,⟨(R u71 Z742 71),(R u124 Z2252 124),Z3828,(R u71 Z742 71)⟩,⟨(R Z1072 u69 69),Z2560,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1503,Z2847,Z1503,Z1503⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3579,(R u71 Z370 71)⟩,⟨Z801,Z2356,Z3982,Z801⟩,⟨(R u56 Z1195 56),Z2626,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1565,(R u121 Z2943 121),Z1565,Z1565⟩⟩,⟨⟨Z497,(R Z2141 u58 58),Z3661,Z497⟩,⟨Z876,Z2394,Z4045,Z876⟩,⟨Z1364,(R u124 Z2675 124),Z1364,Z1364⟩,⟨Z1600,(R u57 Z3123 57),Z1600,Z1600⟩⟩,⟨⟨Z595,(R Z2217 u123 123),Z3763,Z595⟩,⟨(R Z964 u67 67),Z2474,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1425,(R u56 Z2765 56),Z1425,Z1425⟩,⟨(R (R Z1760 u97 97) u100 100),(R u64 (R u56 Z3284 56) 64),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1568646 ok1568646)
