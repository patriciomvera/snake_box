import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2479468 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138554908639444) (lf 155653) (lf 155653)) (lf 123705863954585) (lf 1564735) (lf 139103053717661)) (node (node (lf 3288473613) (lf 3326211) (lf 3288473613) (lf 3288473613)) (lf 100616656707747) (lf 125908377182341) (lf 15772459235)) (node (node (lf 10256777031044749778962) (lf 3211615) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11611234469) (lf 5839167571) (lf 128108541542568)) (node (node (lf 15944730714125) (lf 1835104) (lf 15944730714125) (lf 15944730714125)) (lf 3959873587) (lf 729173) (lf 13503584177088541573166))) (node (node (node (lf 4630683653) (lf 16577781943) (lf 4630683653) (lf 4630683653)) (lf 3422855203) (lf 69823216672799) (lf 12913288357382577635358)) (node (node (lf 14027202705) (lf 3277077) (lf 14027202705) (lf 14027202705)) (lf 468400752277372964) (lf 468422744456331272) (lf 9003074085041039229124)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 11879702699) (lf 414379549934633028) (lf 62129722712165)) (node (node (lf 8117288054694580748428) (lf 131953878499386) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 531458844581576726) (lf 6241869907) (lf 62129856946225))) (node (node (node (lf 2751537157) (lf 68727664902236) (lf 2751537157) (lf 2751537157)) (lf 24741763391523) (lf 140200551866543) (lf 53332690051153)) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (lf 8560118009301034123400) (lf 7315497029) (lf 9076870068535266394310)) (node (node (lf 119307817394325) (lf 102265050841116) (lf 119307817394325) (lf 119307817394325)) (lf 62125695688745) (lf 9003002017000365523092) (lf 110016382146554406048989228)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 9076653869361651826838) (lf 68725987057755) (lf 132506789224625))) (node (node (node (lf 9887797112474236461060) (lf 140204310388927) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 774711505958748292) (lf 12953575601) (lf 123709890961569)) (node (node (lf 86321931657349) (lf 3162443) (lf 86321931657349) (lf 86321931657349)) (lf 837765199746654370) (lf 7583965261) (lf 7047274537)) (node (node (lf 120407194837147) (lf 1409068) (lf 120407194837147) (lf 120407194837147)) (lf 132503030849709) (lf 9076798002144061472918) (lf 130307497500845)) (node (lf 35736342732825) (lf 12819325107) (lf 105181121531399715726917660) (lf 679987)))) (node (node (node (node (lf 1204357) (lf 974935) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 69823350956091) (lf 9298154428528259072156)) (node (node (lf 5435957257) (lf 3326217) (lf 5435957257) (lf 5435957257)) (lf 127005875314855) (lf 6912925767) (lf 15772442787)) (node (node (lf 118207768879251) (lf 3342687) (lf 118207768879251) (lf 118207768879251)) (lf 1433647) (lf 5839151123) (lf 7315742819)) (node (node (lf 414348759850500116) (lf 2064508) (lf 414348759850500116) (lf 414348759850500116)) (lf 3959840787) (lf 6510288921) (lf 140203907735783))) (node (node (node (lf 11074084997) (lf 8389615707) (lf 11074084997) (lf 11074084997)) (lf 6644097059) (lf 106115691405495) (lf 140202833862871)) (node (node (lf 1812111379) (lf 3195163) (lf 1812111379) (lf 1812111379)) (lf 97318121824421) (lf 876635) (lf 9003074083391570215076)) (node (node (lf 396334361072549908) (lf 94568200896536) (lf 396334361072549908) (lf 396334361072549908)) (lf 11745452199) (lf 119311307530437) (lf 59930565189677)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (lf 101717107957927) (lf 8255168603) (lf 508967238281003056))) (node (node (node (lf 2751668233) (lf 16980484317) (lf 2751668233) (lf 2751668233)) (lf 55528357437477) (lf 7084410014100092207262) (lf 436900847076180048)) (node (node (lf 15944596496403) (lf 3195179) (lf 15944596496403) (lf 15944596496403)) (lf 58827026571307) (lf 7315496973) (lf 9076870068535266164902)) (node (node (lf 7969714099905612644488) (lf 131951865233436) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 62125695672361) (lf 52232641372183) (lf 132507057873069)) (node (node (lf 12819095703) (lf 131956697071716) (lf 12819095703) (lf 12819095703)) (lf 101717107875993) (lf 68725718605853) (lf 1085498367919390896))) (node (node (node (lf 918828892453732493) (lf 140204243271870) (lf 918828892453732493) (lf 918828892453732493)) (lf 1368103) (lf 12953460897) (lf 1013431976714764448)) (node (node (lf 702645114753925252) (lf 3293515) (lf 702645114753925252) (lf 702645114753925252)) (lf 26941055131685) (lf 6510223377) (lf 860261)) (node (node (lf 102815008776339) (lf 117659287601196) (lf 102815008776339) (lf 102815008776339)) (lf 106114751766697) (lf 5973401685) (lf 9298240007368015970476)) (node (lf 53330676293661) (lf 12953542829) (lf 123709890977949) (lf 2007251)))) (node (node (node (node (lf 1089541) (lf 8523800631) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 69823350956079) (lf 53332690034719)) (node (node (lf 2951695242168969035784) (lf 3162383) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 819750800968704162) (lf 5436399685) (lf 59930162274341)) (node (node (lf 100615985488019) (lf 3195245) (lf 100615985488019) (lf 100615985488019)) (lf 7449485359) (lf 14698586323) (lf 7449960491)) (node (node (lf 10805813403) (lf 116560447045686) (lf 10805813403) (lf 10805813403)) (lf 12550824099) (lf 119311441764505) (lf 140203773485231))) (node (node (node (lf 13221601413) (lf 8523833403) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 106115691372719) (lf 140202699612319)) (node (node (lf 3422740499) (lf 3211553) (lf 3422740499) (lf 3422740499)) (lf 97318121808009) (lf 1925339) (lf 61029808136231)) (node (node (lf 88520954929301) (lf 116558433779736) (lf 88520954929301) (lf 88520954929301)) (lf 16040452263) (lf 121510599237829) (lf 68727060930637)) (node (node (lf 6375596059) (lf 117661971955796) (lf 6375596059) (lf 6375596059)) (lf 105015642742935) (lf 14832853203) (lf 132507192107241))) (node (node (node (lf 92919001325701) (lf 69827243663423) (lf 92919001325701) (lf 92919001325701)) (lf 10773348923200854310916) (lf 35738356162593) (lf 436899747296051232)) (node (node (lf 46731190542357) (lf 3309873) (lf 46731190542357) (lf 46731190542357)) (lf 10994736881380318601250) (lf 15906513101) (lf 7047274597)) (node (node (lf 7969822190145161560200) (lf 1376296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737416572945) (lf 4353854988144777674774) (lf 139104396091621)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 101717040758936) (lf 68725987057741) (lf 974947))) (node (node (node (lf 148437157003280) (lf 3162371) (lf 148437157003280) (lf 148437157003280)) (lf 30239724216359) (lf 6778626117) (lf 1859683)) (node (node (lf 47830433718291) (lf 3244369) (lf 47830433718291) (lf 47830433718291)) (lf 59926672416805) (lf 132506252353741) (lf 7584161833)) (node (node (lf 837756402579759250) (lf 131952938975276) (lf 837756402579759250) (lf 837756402579759250)) (lf 132504104607917) (lf 6510288983) (lf 69826572574827)) (node (lf 53330676293649) (lf 16980074669) (lf 123709890928845) (lf 2023603)))) (node (node (node (node (lf 4630585349) (lf 17114783975) (lf 4630585349) (lf 4630585349)) (lf 7084274890716363292816) (lf 69823216705591) (lf 69825364451415)) (node (node (lf 11879456905) (lf 3293455) (lf 11879456905) (lf 11879456905)) (lf 1384489) (lf 5436383241) (lf 486445941139210276)) (node (node (lf 963857191877664914) (lf 3285391) (lf 963857191877664914) (lf 963857191877664914)) (lf 4228243495) (lf 14698569875) (lf 16040943787)) (node (node (lf 10537312397) (lf 138550679928886) (lf 10537312397) (lf 10537312397)) (lf 30239992635415) (lf 119311374647448) (lf 1144046262788341934))) (node (node (node (lf 7231862348606289805445) (lf 68727732019293) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12013854883) (lf 140200686117023) (lf 1144037465621479582)) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (lf 6789194545579406164104) (lf 6241787981) (lf 4353927054535982366758)) (node (node (lf 88520954929289) (lf 92369446043676) (lf 88520954929289) (lf 88520954929289)) (lf 26941189365801) (lf 9003002018649834406084) (lf 68726792429613)) (node (node (lf 3468267126628559306774) (lf 138552693194836) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 7010591510958326464662) (lf 14698569883) (lf 132507192074417))) (node (node (node (lf 92369178402948) (lf 572024230804963390) (lf 92369178402948) (lf 92369178402948)) (lf 95119098552453) (lf 35738289045536) (lf 123710025179345)) (node (node (lf 10182981046450943836164) (lf 3342661) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 129205167038635) (lf 15906611405) (lf 7584161895)) (node (node (lf 50031738724379) (lf 117659019165736) (lf 50031738724379) (lf 50031738724379)) (lf 91882494582086001678942224) (lf 9076798002144061571270) (lf 139104396091565)) (node (lf 35736342749209) (lf 549473243359494186) (lf 51132995575837) (lf 1007699))) (node (node (node (lf 11678236816) (lf 3252619) (lf 11678236816) (lf 11678236816)) (lf 56628540203047) (lf 55531042086981) (lf 7181492323)) (node (node (lf 30238650327059) (lf 3293523) (lf 30238650327059) (lf 30238650327059)) (lf 486415151055323148) (lf 131956429430988) (lf 128108608659625)) (node (node (lf 981886983952621714) (lf 1523770) (lf 981886983952621714) (lf 981886983952621714)) (lf 132503030800529) (lf 5973401625) (lf 69826438324327)) (node (lf 88521357631641) (lf 16980123805) (lf 123709890863261) (lf 1108019663920054450))))) (node (node (node (node (node (lf 286725) (lf 2023543) (lf 286725) (lf 286725)) (lf 123708011454623) (lf 35738356244535) (lf 139103053652125)) (node (node (lf 5435957261) (lf 3350935) (lf 5435957261) (lf 5435957261)) (lf 127004935774371) (lf 116561924366468) (lf 15369789603)) (node (node (lf 10256777044239291965458) (lf 3244383) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11611185293) (lf 6107603027) (lf 131957033582760)) (node (node (lf 51129237069845) (lf 1867876) (lf 51129237069845) (lf 51129237069845)) (lf 3691405347) (lf 5973385241) (lf 13503584176538450182190))) (node (node (node (lf 4630814725) (lf 16577650871) (lf 4630814725) (lf 4630814725)) (lf 6644080675) (lf 96111964126363120197550110) (lf 123710025195735)) (node (node (lf 7674638256168252833928) (lf 3211543) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 468396903785332744) (lf 468422745127436296) (lf 9003074085041039229092)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 11879702695) (lf 414379549934632980) (lf 68727060930667)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 531454995955236886) (lf 8255152219) (lf 62129856716849))) (node (node (node (lf 22541666230281) (lf 8389492828) (lf 22541666230281) (lf 22541666230281)) (lf 55528088969251) (lf 140200551866527) (lf 53332690051105)) (node (node (lf 12013756563) (lf 3227943) (lf 12013756563) (lf 12013756563)) (lf 8560118009301034107016) (lf 5167947789) (lf 9076870068535266394278)) (node (node (lf 101715094446217) (lf 116558702215196) (lf 101715094446217) (lf 101715094446217)) (lf 62126769446959) (lf 9003002018649834291348) (lf 110016824868412175078228012)) (node (node (lf 10671579287) (lf 131955757547606) (lf 10671579287) (lf 10671579287)) (lf 9076653868811560468630) (lf 53332555816989) (lf 1085498367919587536))) (node (node (node (lf 9887797121270329483268) (lf 140204310257855) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1026915284316102818) (lf 12953575585) (lf 123709622460577)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (lf 1053937981860438178) (lf 62128917192781) (lf 7584161893)) (node (node (lf 102814874558611) (lf 100067101294636) (lf 102814874558611) (lf 102814874558611)) (lf 106114751783081) (lf 9076798001593970114710) (lf 139104127393965)) (node (lf 53328528777241) (lf 12819325099) (lf 105181121517887267174711324) (lf 549504032302579762)))) (node (node (node (node (lf 1335429) (lf 974903) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 35738356211759) (lf 1826911)) (node (node (lf 3288604689) (lf 3178765) (lf 3288604689) (lf 3288604689)) (lf 100617059360931) (lf 179227241136199) (lf 1876069)) (node (node (lf 100615985504407) (lf 3195235) (lf 100615985504407) (lf 100615985504407)) (lf 3288719403) (lf 6107586579) (lf 7315742763)) (node (node (lf 414348759850500108) (lf 2080894) (lf 414348759850500108) (lf 414348759850500108)) (lf 12550856883) (lf 6510288921) (lf 132507192058031))) (node (node (node (lf 13221568645) (lf 8389615675) (lf 13221568645) (lf 13221568645)) (lf 6644129827) (lf 106115691405487) (lf 123710025162911)) (node (node (lf 3422724115) (lf 3277083) (lf 3422724115) (lf 3422724115)) (lf 92919941079177) (lf 181426532859980) (lf 9003074085041038983332)) (node (node (lf 396330512580509704) (lf 1245208) (lf 396330512580509704) (lf 396330512580509704)) (lf 12819226795) (lf 121510330785989) (lf 68726792478765)) (node (node (lf 6375612447) (lf 125357211287616) (lf 6375612447) (lf 6375612447)) (lf 105015642841255) (lf 6376087579) (lf 508967238280806448))) (node (node (node (lf 9740061028098951421956) (lf 139104597410012) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 55528088969221) (lf 9371810785588751483038) (lf 436900847076180000)) (node (node (lf 46730922074131) (lf 3309867) (lf 46730922074131) (lf 46730922074131)) (lf 32438613270563) (lf 3984911095072614285324) (lf 9076870067985174806694)) (node (node (lf 7969822190145161576596) (lf 138548935098396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737416605713) (lf 4353854988144777773126) (lf 139104127639781)) (node (node (lf 14966579351) (lf 138553766936676) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 53332555767885) (lf 1085498367650955440))) (node (node (node (lf 918828892453707908) (lf 140204243140798) (lf 918828892453707908) (lf 918828892453707908)) (lf 25841275035683) (lf 869299194036617376) (lf 1013431976714698912)) (node (node (lf 954848892909928580) (lf 3342667) (lf 954848892909928580) (lf 954848892909928580)) (lf 59926672416811) (lf 7583965201) (lf 7047258153)) (node (node (lf 120407194820755) (lf 123156845821996) (lf 120407194820755) (lf 120407194820755)) (lf 97318390276241) (lf 5973401685) (lf 9298240007367613317292)) (node (lf 35736342700049) (lf 12953542813) (lf 139103053766869) (lf 2007219)))) (node (node (node (node (lf 872488965) (lf 7986798679) (lf 872488965) (lf 872488965)) (lf 123705863905425) (lf 69823350956063) (lf 69825498701911)) (node (node (lf 10805715085) (lf 3211535) (lf 10805715085) (lf 10805715085)) (lf 1035923583082487970) (lf 4765294601) (lf 486445941139456068)) (node (node (lf 118209782145171) (lf 3309933) (lf 118209782145171) (lf 118209782145171)) (lf 3154468903) (lf 14295916691) (lf 4501501009324950700074)) (node (node (lf 10537361557) (lf 117659958689846) (lf 10537361557) (lf 10537361557)) (lf 12550824083) (lf 123709622509721) (lf 140203773452463))) (node (node (node (lf 11074183301) (lf 8255266875) (lf 11074183301) (lf 11074183301)) (lf 12013838499) (lf 106115691372703) (lf 140202699579551)) (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (lf 128104984289445) (lf 15705260236) (lf 4353927054535982596166)) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (lf 16040583343) (lf 121510599237781) (lf 68727060930605)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (lf 135802505322663) (lf 14832853147) (lf 132507192107217))) (node (node (node (lf 92919001391241) (lf 69826438225983) (lf 92919001391241) (lf 92919001391241)) (lf 95119098552483) (lf 35738289045536) (lf 123710025212121)) (node (node (lf 46730922074117) (lf 3277119) (lf 46730922074117) (lf 46730922074117)) (lf 96218878664867) (lf 14832738501) (lf 7047274597)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 62126769446953) (lf 122610110881991) (lf 132507057823949)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (lf 105565532782744) (lf 53332555702301) (lf 974931))) (node (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (lf 56628003282983) (lf 6778691653) (lf 6913040483)) (node (node (lf 30238650343447) (lf 3195219) (lf 30238650343447) (lf 30238650343447)) (lf 59926672416781) (lf 123709085556881) (lf 7584161833)) (node (node (lf 981871590655615122) (lf 138550008840236) (lf 981871590655615122) (lf 981871590655615122)) (lf 132503030833297) (lf 53332287348761) (lf 69826572574823)) (node (lf 87046200935750735069642768) (lf 16980074653) (lf 139103322218709) (lf 1859795)))) (node (node (node (node (lf 1409392645) (lf 17114783959) (lf 1409392645) (lf 1409392645)) (lf 1335331) (lf 69823216705583) (lf 69825364418591)) (node (node (lf 14026940553) (lf 3326223) (lf 14026940553) (lf 14026940553)) (lf 26940786663461) (lf 7047094281) (lf 130307497681093)) (node (node (lf 963870386419859607) (lf 3309935) (lf 963870386419859607) (lf 963870386419859607)) (lf 7449468967) (lf 981902380739747986) (lf 15772442795)) (node (node (lf 121506572181645) (lf 117660227125306) (lf 121506572181645) (lf 121506572181645)) (lf 34638307581975) (lf 123159866687640) (lf 1144045712696983726))) (node (node (node (lf 1122313) (lf 68727664902236) (lf 1122313) (lf 1122313)) (lf 12013887651) (lf 105015911309487) (lf 1144036915530088606)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (lf 8560118009301034123428) (lf 7315529805) (lf 4353927053985891008550)) (node (node (lf 119307817394327) (lf 94568469331996) (lf 119307817394327) (lf 119307817394327)) (lf 35737416622125) (lf 8117540287063797563540) (lf 59930162339885)) (node (node (lf 10805829787) (lf 139652204838996) (lf 10805829787) (lf 10805829787)) (lf 9076653869361651925158) (lf 999920078253867162) (lf 132507191877809))) (node (node (node (lf 24740957921293) (lf 572024230268092478) (lf 24740957921293) (lf 24740957921293)) (lf 125905692598437) (lf 35738289045536) (lf 123710025179297)) (node (node (lf 86321931657363) (lf 3211591) (lf 86321931657363) (lf 86321931657363)) (lf 102816082649251) (lf 14832738445) (lf 62129454243881)) (node (node (lf 10404368998033204142098) (lf 126455112319016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 91882494649641645491191824) (lf 8191327264458147414166) (lf 132507057627309)) (node (lf 53328528793625) (lf 549473243359494170) (lf 68725718556701) (lf 1007667))) (node (node (node (lf 1187857) (lf 3260675) (lf 1187857) (lf 1187857)) (lf 10846928735012546469922) (lf 55531042021381) (lf 6913024035)) (node (node (lf 47832446984211) (lf 3178845) (lf 47832446984211) (lf 47832446984211)) (lf 486413501586505740) (lf 123159329734800) (lf 132506789404841)) (node (node (lf 1286173) (lf 1572928) (lf 1286173) (lf 1286173)) (lf 132504104607889) (lf 6510288981) (lf 61030076833839)) (node (lf 106113677910173) (lf 16979959965) (lf 139103322218653) (lf 16980549861))))) (node (node (node (node (node (lf 286739) (lf 1040503) (lf 286739) (lf 286739)) (lf 88521223381137) (lf 35738356244527) (lf 8265136760400524181660)) (node (node (lf 2214731785) (lf 3178761) (lf 2214731785) (lf 2214731785)) (lf 100617059377319) (lf 125358017388676) (lf 15772475619)) (node (node (lf 87421443301523) (lf 3277151) (lf 87421443301523) (lf 87421443301523)) (lf 15906218149) (lf 5704933395) (lf 1925227)) (node (node (lf 51129505521685) (lf 1884262) (lf 51129505521685) (lf 51129505521685)) (lf 3691405331) (lf 5973385241) (lf 132507192090855))) (node (node (node (lf 2508919334607006007301) (lf 8523849851) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 2886000675) (lf 96114251527134608856825886) (lf 140202833862875)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (lf 468400752277372936) (lf 468422745127419912) (lf 8707908163813707907236)) (node (node (lf 18143619768329) (lf 85772107743256) (lf 18143619768329) (lf 18143619768329)) (lf 12819243183) (lf 396363501956268052) (lf 62129722712109)) (node (node (lf 2214846491) (lf 139650460008506) (lf 2214846491) (lf 2214846491)) (lf 531458844581478422) (lf 6241869851) (lf 62129722499121))) (node (node (node (lf 1677860873) (lf 16980549869) (lf 1677860873) (lf 1677860873)) (lf 55528357404707) (lf 140200551833775) (lf 53332689952801)) (node (node (lf 7748434236364146507923) (lf 3309863) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1400875) (lf 7315628109) (lf 8781695141208057757862)) (node (node (lf 119307280490633) (lf 117658213859356) (lf 119307280490633) (lf 119307280490633)) (lf 35737416605737) (lf 1761367) (lf 132507057873125)) (node (node (lf 12819095707) (lf 138552827412566) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 68725718605909) (lf 1085498367919587504))) (node (node (node (lf 95117487743109) (lf 140203773386943) (lf 95117487743109) (lf 95117487743109)) (lf 1026915284114751620) (lf 12953526449) (lf 1013431976714764496)) (node (node (lf 117108257235077) (lf 3244363) (lf 117108257235077) (lf 117108257235077)) (lf 1053944579064430763) (lf 53331750395921) (lf 7584161893)) (node (node (lf 120407060603027) (lf 102266124582956) (lf 120407060603027) (lf 120407060603027)) (lf 132503030849705) (lf 1777753) (lf 9298240007368016167084)) (node (lf 35736342732817) (lf 12819325083) (lf 123709890978005) (lf 2023669)))) (node (node (node (node (lf 1335443) (lf 8523800679) (lf 1335443) (lf 1335443)) (lf 123705863938193) (lf 35738356211743) (lf 53332690034775)) (node (node (lf 5436088337) (lf 3195149) (lf 5436088337) (lf 5436088337)) (lf 127005875298467) (lf 1753287) (lf 59930162520101)) (node (node (lf 118208171548823) (lf 3342691) (lf 118208171548823) (lf 118208171548823)) (lf 3288719399) (lf 12470404365078758055954) (lf 7449960547)) (node (node (lf 414347110381682700) (lf 102266795671606) (lf 414347110381682700) (lf 414347110381682700)) (lf 12282388643) (lf 729113) (lf 140203907735727))) (node (node (node (lf 10000375941) (lf 8523833451) (lf 10000375941) (lf 10000375941)) (lf 3615787041520735256611) (lf 106115691405471) (lf 140202833862815)) (node (node (lf 5570207763) (lf 3326235) (lf 5570207763) (lf 5570207763)) (lf 97318121824393) (lf 1794253) (lf 1892455)) (node (node (lf 396334361072549896) (lf 100065759117336) (lf 396334361072549896) (lf 396334361072549896)) (lf 16040452267) (lf 121510330785941) (lf 68727060930661)) (node (node (lf 2080595991) (lf 138551351017536) (lf 2080595991) (lf 2080595991)) (lf 105015642841239) (lf 4501428942933745877018) (lf 508967238012370992))) (node (node (node (lf 84122371432581) (lf 2089087) (lf 84122371432581) (lf 84122371432581)) (lf 55528357404677) (lf 9371806279240076607646) (lf 436900847076114464)) (node (node (lf 46731190509587) (lf 3178801) (lf 46731190509587) (lf 46731190509587)) (lf 58827831877675) (lf 14027432133) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 139648446742556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 62126769446957) (lf 4353854988144777773078) (lf 130307900350637)) (node (node (lf 14966841503) (lf 139653278580836) (lf 14966841503) (lf 14966841503)) (lf 105565532897448) (lf 68725987057749) (lf 1085497268139327664))) (node (node (node (lf 253969) (lf 140203706269886) (lf 253969) (lf 253969)) (lf 30239321546787) (lf 1613893) (lf 1013431976446263456)) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (lf 59926403964965) (lf 62128917192721) (lf 7047258153)) (node (node (lf 120409073901723) (lf 125355869110316) (lf 120409073901723) (lf 120409073901723)) (lf 132503030833321) (lf 48934106603545) (lf 1957999)) (node (lf 53328528744465) (lf 16980123835) (lf 121510733455517) (lf 2023651)))) (node (node (node (node (lf 1409359877) (lf 7986798647) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 34638576148527) (lf 53332690001951)) (node (node (lf 11879456909) (lf 3244303) (lf 11879456909) (lf 11879456909)) (lf 1035927981531660455) (lf 5436399625) (lf 486445941139456036)) (node (node (lf 118209782210711) (lf 3211631) (lf 118209782210711) (lf 118209782210711)) (lf 4228243499) (lf 14698602707) (lf 16040960235)) (node (node (lf 10805813397) (lf 125356540198966) (lf 10805813397) (lf 10805813397)) (lf 837769598262853778) (lf 123709622493337) (lf 1080995317913796782))) (node (node (node (lf 13221666949) (lf 8255135803) (lf 13221666949) (lf 13221666949)) (lf 15235063971) (lf 140200686117047) (lf 1144037465621479638)) (node (node (lf 5570256915) (lf 3326241) (lf 5570256915) (lf 5570256915)) (lf 128104447385737) (lf 1679437) (lf 4353927054535982596134)) (node (node (lf 101715094462613) (lf 123155503644696) (lf 101715094462613) (lf 101715094462613)) (lf 8781505959783715651750) (lf 119311307415701) (lf 62129722466349)) (node (node (lf 6375596055) (lf 125358553464916) (lf 6375596055) (lf 6375596055)) (lf 135802505322647) (lf 14967070931) (lf 132507192107185))) (node (node (node (lf 83572548509828) (lf 572024230805094494) (lf 83572548509828) (lf 83572548509828)) (lf 125905424130211) (lf 4362584112) (lf 123710025212113)) (node (node (lf 46731190509573) (lf 3350935) (lf 46731190509573) (lf 46731190509573)) (lf 102815948431523) (lf 15906480325) (lf 57731273498665)) (node (node (lf 32437673631771) (lf 105564391079976) (lf 32437673631771) (lf 32437673631771)) (lf 62125695639569) (lf 118211661586583) (lf 132507057823917)) (node (node (lf 35736342749213) (lf 139654083887216) (lf 35736342749213) (lf 35736342749213)) (lf 1531963) (lf 68725987057693) (lf 974899))) (node (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (lf 56628540153895) (lf 5704818693) (lf 7181475939)) (node (node (lf 47830836387863) (lf 3227987) (lf 47830836387863) (lf 47830836387863)) (lf 216197523944275980) (lf 132505178579089) (lf 860201)) (node (node (lf 981886983952629915) (lf 139649520484396) (lf 981886983952629915) (lf 981886983952629915)) (lf 106114751733905) (lf 729175) (lf 62129856897071)) (node (lf 87046201075363972919820304) (lf 12953428125) (lf 123709890928797) (lf 1859763)))) (node (node (node (node (lf 2483134469) (lf 17114783927) (lf 2483134469) (lf 2483134469)) (lf 2617548835) (lf 69823216705567) (lf 12913153249393756520478)) (node (node (lf 11879587985) (lf 3195157) (lf 11879587985) (lf 11879587985)) (lf 22542605918217) (lf 468422745127436356) (lf 130307766132933)) (node (node (lf 963870386419851410) (lf 3342703) (lf 963870386419851410) (lf 963870386419851410)) (lf 7449600047) (lf 1744981) (lf 1071986469458690218)) (node (node (lf 14832345237) (lf 125356808634426) (lf 14832345237) (lf 14832345237)) (lf 279253416822489110) (lf 1794139) (lf 1974385))) (node (node (node (lf 22541666164741) (lf 8389607532) (lf 22541666164741) (lf 22541666164741)) (lf 8338730055520019054755) (lf 105015911309471) (lf 1843297)) (node (node (lf 12013707411) (lf 3309861) (lf 12013707411) (lf 12013707411)) (lf 8560081976655523119240) (lf 5436448781) (lf 131407277777063)) (node (node (lf 119307280507017) (lf 1277980) (lf 119307280507017) (lf 119307280507017)) (lf 62125695688749) (lf 9003002018649834406036) (lf 68726792233005)) (node (node (lf 10805829783) (lf 123159664394326) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651925142) (lf 1810525) (lf 132507057856721))) (node (node (node (lf 24740957888517) (lf 572022031244836926) (lf 24740957888517) (lf 24740957888517)) (lf 125905424130181) (lf 4362469408) (lf 123710025113761)) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (lf 129204361715875) (lf 1712209) (lf 860263)) (node (node (lf 10404369013426501148690) (lf 131952670539816) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 97318524526761) (lf 9076798002144061571222) (lf 139104127590605)) (node (lf 53330676293663) (lf 549473243359428634) (lf 68725718491165) (lf 811091))) (node (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (lf 10847144907794660253730) (lf 11953940565911115702276) (lf 13060772241828668530722)) (node (node (lf 47832447049751) (lf 3195229) (lf 47832447049751) (lf 47832447049751)) (lf 486415151055273996) (lf 131955422757008) (lf 132506789388457)) (node (node (lf 18143888236565) (lf 1736788) (lf 18143888236565) (lf 18143888236565)) (lf 8855234388183685070992) (lf 6510288981) (lf 69826438291503)) (node (lf 123705863954589) (lf 105565599924380) (lf 139103053717709) (lf 16980549845))))) (node (node (node (node (node (lf 141839281831940) (lf 974951) (lf 141839281831940) (lf 141839281831940)) (lf 106113677893785) (lf 35738356244511) (lf 9298167940976811278492)) (node (node (lf 3288473609) (lf 3227913) (lf 3288473609) (lf 3288473609)) (lf 127005338443943) (lf 1630279) (lf 15504007331)) (node (node (lf 100615582834835) (lf 3318163) (lf 100615582834835) (lf 100615582834835)) (lf 8707655931444491223180) (lf 6107619411) (lf 7449976939)) (node (node (lf 144131132739452940) (lf 1966192) (lf 144131132739452940) (lf 144131132739452940)) (lf 3959840803) (lf 794713) (lf 140203907735787))) (node (node (node (lf 10000343173) (lf 8389615723) (lf 10000343173) (lf 10000343173)) (lf 3422871587) (lf 96114251522628260181950494) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (lf 468400752277356552) (lf 745549) (lf 9003056068993060733092)) (node (node (lf 18143619751945) (lf 92369177608216) (lf 18143619751945) (lf 18143619751945)) (lf 16040468655) (lf 414379549934518292) (lf 68726792478821)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (lf 4353710854812276670486) (lf 6376087635) (lf 508967238281003088))) (node (node (node (lf 2751602697) (lf 16980549853) (lf 2751602697) (lf 2751602697)) (lf 24741763391493) (lf 140200551833759) (lf 53332555735073)) (node (node (lf 1220629) (lf 3326247) (lf 1220629) (lf 1220629)) (lf 32438747504683) (lf 6241755149) (lf 9076843046387410583718)) (node (node (lf 6789122479188201341064) (lf 125354795368476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 26941055115281) (lf 47834326425623) (lf 139104396091627)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 51133398294557) (lf 8892402629997261095088))) (node (node (node (lf 918820095555379332) (lf 140204243271902) (lf 918820095555379332) (lf 918820095555379332)) (lf 1026915284316102788) (lf 12953526433) (lf 8302034753247350751392)) (node (node (lf 117108525670533) (lf 3260747) (lf 117108525670533) (lf 117108525670533)) (lf 1417261) (lf 7584096337) (lf 62129454227497)) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (lf 132504104607919) (lf 53332287348821) (lf 8855504637150434525356)) (node (lf 53328528777233) (lf 855786745484361882) (lf 139103322218715) (lf 2007267)))) (node (node (node (node (lf 10872832132) (lf 8523800663) (lf 10872832132) (lf 10872832132)) (lf 123708011454621) (lf 69823350956087) (lf 69825498701915)) (node (node (lf 5436219409) (lf 3326221) (lf 5436219409) (lf 5436219409)) (lf 127005875364007) (lf 1884359) (lf 55531981545509)) (node (node (lf 118209782161559) (lf 3178861) (lf 118209782161559) (lf 118209782161559)) (lf 4228259887) (lf 14430150867) (lf 8255299691)) (node (node (lf 414348759850450956) (lf 105565330604086) (lf 414348759850450956) (lf 414348759850450956)) (lf 12282388627) (lf 123709622509781) (lf 140203773485287))) (node (node (node (lf 11074117765) (lf 8523833435) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 140200686117051) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (lf 128104984289447) (lf 1925325) (lf 61029808365639)) (node (node (lf 396334361072533512) (lf 102264782405656) (lf 396334361072533512) (lf 396334361072533512)) (lf 12819226791) (lf 117112149942421) (lf 62129722662957)) (node (node (lf 4228112411) (lf 139650862661696) (lf 4228112411) (lf 4228112411)) (lf 100617327796375) (lf 14967087323) (lf 508966138500743216))) (node (node (node (lf 92918464454789) (lf 69827243663455) (lf 92918464454789) (lf 92918464454789)) (lf 10773096719422698307588) (lf 1581121) (lf 436900846807679008)) (node (node (lf 15944596496389) (lf 3260721) (lf 15944596496389) (lf 15944596496389)) (lf 10994736874783114616866) (lf 14832771277) (lf 62129454243941)) (node (node (lf 7969822190145161576584) (lf 94569274638376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 62125695672337) (lf 4353827965996922093590) (lf 139104127639725)) (node (node (lf 8191210140627843104918) (lf 138553901154406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532897432) (lf 53332555767837) (lf 1007735))) (node (node (node (lf 385041) (lf 1148553160883421374) (lf 385041) (lf 385041)) (lf 56627600613411) (lf 5704884293) (lf 1013430876934635680)) (node (node (lf 30238247673875) (lf 3211601) (lf 30238247673875) (lf 30238247673875)) (lf 26941055082509) (lf 12396716473473078755344) (lf 925801)) (node (node (lf 120409073868947) (lf 126455380754476) (lf 120409073868947) (lf 120409073868947)) (lf 106114751766673) (lf 6510288983) (lf 62129856929895)) (node (lf 53330676293657) (lf 12550774941) (lf 139103053766813) (lf 2023635)))) (node (node (node (node (lf 2483101701) (lf 7986667575) (lf 2483101701) (lf 2483101701)) (lf 123708011454609) (lf 34638576148511) (lf 69825498701855)) (node (node (lf 10805715081) (lf 3260687) (lf 10805715081) (lf 10805715081)) (lf 1035927981531652258) (lf 7047094341) (lf 468429893160960036)) (node (node (lf 819742003801809042) (lf 3244399) (lf 819742003801809042) (lf 819742003801809042)) (lf 7449468971) (lf 14430134419) (lf 15906726059)) (node (node (lf 14832378013) (lf 131953610063926) (lf 14832378013) (lf 14832378013)) (lf 1499191) (lf 123159866687700) (lf 1144046262788374702))) (node (node (node (lf 13221798021) (lf 2072701) (lf 13221798021) (lf 13221798021)) (lf 11476983971) (lf 140200686117039) (lf 1008928926708973726)) (node (node (lf 3025491222364862709779) (lf 3178789) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 128104984289417) (lf 5436448837) (lf 4353900032388126785574)) (node (node (lf 119307280507029) (lf 139648178307096) (lf 119307280507029) (lf 119307280507029)) (lf 1450033) (lf 121510330671253) (lf 68726792429645)) (node (node (lf 6375858207) (lf 131955623329876) (lf 6375858207) (lf 6375858207)) (lf 135801968320663) (lf 14967070875) (lf 132507192074449))) (node (node (node (lf 92368641532036) (lf 572024230805094462) (lf 92368641532036) (lf 92368641532036)) (lf 125905692565667) (lf 4362584096) (lf 123710025212065)) (node (node (lf 10182728842672787832836) (lf 3178821) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 129204227498147) (lf 13758931085) (lf 7584161895)) (node (node (lf 32437539397651) (lf 116559507521576) (lf 32437539397651) (lf 32437539397651)) (lf 62126769446929) (lf 122609976533143) (lf 139104396091597)) (node (node (lf 53328528793629) (lf 139654889193596) (lf 53328528793629) (lf 53328528793629)) (lf 279255615845777434) (lf 68725718556749) (lf 1007715))) (node (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (lf 56628540137507) (lf 6778560517) (lf 6778806307)) (node (node (lf 47832447000599) (lf 3277139) (lf 47832447000599) (lf 47832447000599)) (lf 486415151055323172) (lf 132506252353681) (lf 132506789404901)) (node (node (lf 981886983818403986) (lf 1490998) (lf 981886983818403986) (lf 981886983818403986)) (lf 132504104607913) (lf 5973401625) (lf 69826572574767)) (node (lf 87046201075363972919787536) (lf 16980123821) (lf 139103322218701) (lf 1728691)))) (node (node (node (node (lf 2483200005) (lf 16577781975) (lf 2483200005) (lf 2483200005)) (lf 2885984291) (lf 69823216672815) (lf 12913288357932669026334)) (node (node (lf 14027071633) (lf 3227925) (lf 14027071633) (lf 14027071633)) (lf 26940786647049) (lf 396360752371892232) (lf 130307766132901)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 4058562945784431853606) (lf 46734814781461) (lf 1941613)) (node (node (lf 14832345229) (lf 126456320278586) (lf 14832345229) (lf 14832345229)) (lf 531458844581576742) (lf 6376104027) (lf 62129856946257))) (node (node (node (lf 1677795333) (lf 8389607516) (lf 1677795333) (lf 1677795333)) (lf 1351717) (lf 140200551866551) (lf 53332690051161)) (node (node (lf 14161191059) (lf 3326245) (lf 14161191059) (lf 14161191059)) (lf 8560118005452542083208) (lf 6241755205) (lf 128108608413863)) (node (node (lf 101715631349909) (lf 100066027552796) (lf 101715631349909) (lf 101715631349909)) (lf 35737416622121) (lf 9002984002601856041108) (lf 110016824881924623630630988)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 9076626847213796245654) (lf 53332555817045) (lf 132507057660081))) (node (node (node (lf 42334217805837) (lf 4686022498755334094910) (lf 42334217805837) (lf 42334217805837)) (lf 125905692565637) (lf 12953575609) (lf 123709890961617)) (node (node (lf 117108525670547) (lf 3342663) (lf 117108525670547) (lf 117108525670547)) (lf 129205167022243) (lf 6510223437) (lf 7047274537)) (node (node (lf 87421711769747) (lf 138549740404776) (lf 87421711769747) (lf 87421711769747)) (lf 106114751783085) (lf 9076770979996205891734) (lf 139104127590573)) (node (lf 18143888220177) (lf 549471593488007194) (lf 105180088500219139439820828) (lf 811059))) (node (node (node (lf 2214731789) (lf 3293443) (lf 2214731789) (lf 2214731789)) (lf 10847144912193109418018) (lf 125908377247941) (lf 15504023779)) (node (node (lf 10256632915856673923090) (lf 3277149) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11879686315) (lf 1728595) (lf 131957033582820)) (node (node (lf 51129505521691) (lf 1753174) (lf 51129505521691) (lf 51129505521691)) (lf 1466419) (lf 53332287332377) (lf 13503521126143666995246)) (node (lf 106113677910169) (lf 138550948757660) (lf 121510330736797) (lf 16443547861))))))
set_option maxRecDepth 524288 in
private def p2479468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153a5e1c5490d6d2f062be856b1379264e404880b13252efe3ad87c8944b28944a0460982f618225dec5010ad6148228fc7dd0a3e1a5a5ddc1090ab91a9612d867f0d492ee62de8b94976f03b455b4bb5877a0eec0858a8697670a141dd4bb188021db442b49d1900a27425d7c0ed0a992eb6219843100f12eae2008a1292b71bd436e895a94bf0dd452f4ba9888a111c03c4ba78a0212242a74ba580a6028a5d1c58116652e8641f8b9f8fb21482355c6ab0fce1a925cec5010a9d2e6e27387ae97331ccc4214b97899e1f325cac825107d2e4e076855c96ef19fc5bb4b9186ee11aa5c7c67f0d021e6a5c6c71905c52e2e3fd825d0d452e2616a823c970f1f943f382870f161b0a5c2c5070c1a152a5c1c82510b121c64908871000d2e06200839e96ff0c341cf4b7d81ee04aa5bdc46d0a412de6076854e910f247c4434b7790321e243604b758fca2dce3ab884a94c70f145314b718abe158428a863896df20ac5b6c5d5107d23ae47584aa96d71fbc29c4b698c0214f25b3c5eb0b752d9627484a294cb0efc1de832f14c92d8e37e89cc8a871fdc29f453b8a761fa42a14b618a0215a45afc4730a492d7636c847516b61adc35982770ede27e25adc6790cf627e25acc7d90a452d5e07980ef10f12c9e2398b2696ab139c2524b5384d20a925a8c0f7102e0e825a7c4890d6d2d361b7835f00f12d2e0f18650969316245964b198b122c625a3c34d08b9224e4498070968b0d3459b4b4389122d0633986b2967f0d1422e4b3d8212031259dc38108060e7a59cc28907752cde0f4845c966b1f7434a4b338a02148a598c6f70d452cbe0688b18965b139c3284b2b82260efa472c8e509552ca60f08456964f19cc3494b25821e157a591c4730dca1a62582c0c116092c862e78b1c963f1a5c3ee8524963b15ec58e4a5788e6295a58ec4730a4d2c6e08783bc9633078c58a4b178b062c56024812e93a3201c4e84b13821e0f241de4b118df21a8a587c13905712c3614083ba961711fc3544b09848e0a9a473c8ff10fb12ac43e88e6960f09c420a839e960b070c0bc4b038092163409549fd8ff61a044fe884a9603210457fc7d70d292b3e33f86f9159d2bf656f825d057e1a8c35384d50056120a57dc6f309ce128a57cc10f077d284e40a8a1295ef1be415d4af58a5e120a579c6950fae20f2578c6d504ea0a82570c2750dc20a8a133c5eb15c1098e131800b04cd2bbe1088375079611aa576c071084e2bae44b891911a52ba6396883c95cf097415f4ae58382027403c4ae388fe14e2570c5110a812b7e3ff825d09021a9a56ec10d0ab92b6e3c38ad98e8e1f0a56bc7850d0a1b0256ac10b00f12b4e0e8845695a3144429c4acf84aa1a8a566c40f10b10d961b280789597209441d4ac98e8a1a043504ac781ca14fa562c37b06ce01e2561c17307cd238604e832700f121ce43988e109552b063398694957f248c43a4abd89da1eba55dc82510792ae6383870d0d25071e0e385b70c712ade280854c90bb1284044849c90b721743e7885a956b20c41ec4ab38faa1f6c42c4ab186620c9c1604aaf902210641d04aad8fb620fa555c32f05812aa63b987a682c7058c5264aa791c612aa552c38108060f6a551c81d07792a86220844300f12a7e314881b10d526be20c89ae953b038c30087fd0a1e14f2216c72f130510ae215842c9537184c42c4a9986ba01e254bc43f07792a56142843b07712a4e17a82fd0e160b42548c7f30a792a3e21b843900f12a36160822f05852a2e2e68650951310a41de4a87850a01e2542c36d04b60b0a541c67f0d412a063af86a294ff1c7c2de884a94fb207422383bc94f71354269884a94f30a2415f4a778f1221a253ac8250e7220f2539c82b107d29c6140838d077d29be21a8a6d903a21a2216c42d00f1298e1428a63086229ae3f883c094d30a041c683b894cf0c94532c1bf00f1298e21883b894c30d8c14282c094bf0d8c03c4a5d8e5e1eba52dc2c3058208bc1324a598a2214f2527c7ff0fe61a0c527853e94af14042924a55914622a649188a89193248c4644a53879625ea528c6730da21a5a527c0dd001d292e2808a4a949b144c0624a4b8ad61492524c3770f89291e34487f8948b106442c4a438eea1dbc520c0710956224c51fc92311c528f61dd83bf0392046251dc40f08a928e6287855e946f173c51ac1e90c9528ce33f86f90d8528c60e180c1022d28be309864a945b078422e4a2b8c162152514c1c50b75289e13a86b4944b17e4511c5e9096528862878558943f0374289853c943b176c41f4a1b86ee07fc2354a19902a1ad43ef83a29137237c441c0711106226a50bc5d50c95285611b8296942709d41cf4a1188da14924f5c81513d5283e3aa86a2941b07bc22b4a0b89ee19aa504c1e908ad281e28c87f8940b19cc501c2490d2928060c7818900ba055c0aa8879800e01c443a8923112521de003887910ed27fe2fe84b293fb179c2fb84b293f701cc03a844893f3001c2558877123e23924fbc007110622024fac82b107927ce04589f180e20d644488921119927be10681fd00f127b637d8289058127ae13a86b50fbe0e7a4f4c2790eea1ad24f3c0fd0c2a10344f2c54d0fc20e824f1c4e30ba619424f0c5c30c1a192a4efc5870aea26f24eec5710b1624ca4edc9b10ae226ca4ecc34d08a9) (ReplayFast.packedGroup 6 0xd4c4b34ceb8842107c4494ce984861a52673c1b30251339602181eb025d338e0f3865098b71ebc62d84ed1125178664c85e0802f0a8400b82a499c3102461b4cdf824e0a9a66ec0490545336e48e878299b3101c0ec8cd099af12e425b852699ab246c3c14cd38ebe2722668c35308b509ae1a08319063a0a8434887a8845b09ac1164ccf807a008c1534ccd993223da663c4e30b96192264cc523097e14922f0c87d11fe178247dccad1122225c47d89050c3a14045258523097e178233ec585100a010c097808d011604ac627806f196e1bc43d782a50f5a0a9c3838773043a19f43f083810712149413f802310ea230233ec21d106219f466388f5193221d401182470a4e13143a14cc791822404663827e8cfb087428280ef0a4a1f8c13f86910cfa2302665c4b70ca1332628181590b8e32b42d64cc7906210645a88859198b32b430e4cc383de33061a9845c997f076465ec40708ad32ee19f840508a932e6480861c996f20c46528c87025132d649e8cb387f62582658c35103d6116a657c1d9036a04a2656c5030b3e148a655c3f9127932a6309897e994f14042828abf957e040a643c831036a321a652c1a903562162651cbc903e932864188617190d327e392873511ed316e3d787a909c6316a64ec83108361ddc42b4c9b8a4a11ec43a4c998486092c43a85050fc61a3c2924c978eda1b0a64ac40910b1324e2048c649923230c13f4c8f84d2302a646c60b19171dcc40688549913140c2df8522990f107442c4c8581a215fc2e78c690312192c27f8c8382a6182c2dd4c8188122ca263fc15707bd31f6439888a98f709a407683c2963f160c58f4c798822104c43f4c778eba1d2c2594c759062102454d4c7381da04aa638c7150f2931be05c811898db117422a81ef08021024635c981153e262a634c57f01a2173c2914c6790622a6a632c83117ed318e239869698c316fc2e588ea98bf102422a4c5d89d2137c6284c5b8ee223da62cc48709392a6e4078a9a97ef20345fb4c57902a09d436a8c558ce61ada58fc6ed08e62c7a629c4dd0f5d314630786171481313e02181ed025d191632287ae989b012437982a698970b2c33d822c85fb0d1c02d82fc98931d5c2594c478a0a148a622c7630e9e12ca621c72f164531064568908987f01c448d877e987b138c5204c3b890e156a61cc71f0f5d30de1a2845495f701242c48afa986b035402e84750082091c0124c2f84e230ba619c60b10d530c61638878985f09b45ab4c2d84922bc2615c4750a4d30a61a487ae984f09b412082a29137226c2454c25869a1eba611c6a70d4613542414c2180e60df260fc05b09d2024260ec249054d306e408839e983317540f4818882870af40a182ba982f13dc3374c1586861c8c5204c13904a2e0c22b8455107e06ac2cf861d011630464418908980b1e3c342871c95231f9c5484a9986d62a6248fc0dd020e247c0a38a9513bb014c03c493593ba26f42bc8934926715d42c6893297ff156c2ae881f091d2f063ff8b5d8d021fe2485c39312152cf606e8b3c89b3136426a854095eb013c0514aa78cea1f8a491c6770fc524863ff86a8923f0e4c289810502d2031248cc843107a17242ee882711c924460a881470b220472364c7eb0fee1502362c6c50fda1b220b7c16f001d242e1c8800e920f20545ae48fd8b0e2cb247cc8171781235601a8af4918f235446348bf91aa22fa45ac8d5116922b646a88ac911f2354447488991aa2222286c9070a1912ae48384aa80e3241c0384007920e001a43dc91910f523a648f88e89187247c46148bb923e22ea452c91f1149227e48f889e91bb247c46e467d924619f244ac923112923de4918aa690eb248c43a48f592462442479c92311f92276491889c911b248c44648919242224233ec90b0cf9143647c850c91d323d4286489991ee143244ac8f30a1912ae47484aa80e322640384891912201c243fc89500e1001e43f800690f721ec0034b5d88de2d725dac3c91769279e40b89e6965f15ec5974a058daa28125e0c56d180927a640a89e894370f2c50d46a58df21a925b3c51116cd2b063688ac0952b0e2c54a4aaf87022aba542c6fd150929861e28a60970f1bec5c34b8d887e2ffa133c7fd04cd28561948a1493b72f044ed432d865a2e32607c43508d530363b98c0b8ce61ad2604cb59107d301e3148668980b1404601c0f70a9930064538897912e01c255fc007157e228a5ffc81d10dd2bae28287e288472bac2114bfd81ee0e8a5fdc7ed0fca1aa251fc4ab147e240243ac875000d2fe602782b897ef1dcc42b4bf584ea0a8a5f9c76d0d692fc6305886e97df173441d4bed88e612725f5c4730d31299e04e8a6697d31a0c11e4be78fbe1a525f2c11307790d861b9836100f124360ad83de9103001c33e888111aa24325f1c2d70479238e3058858919f12ac3bf88e312462452459c8cf123222ca5f0c053174a054426d802d00d52f7e411811507792f76075814697b71e343e44bd9821e156a5ebc7550d5508e611c87f897ab186c30c8a4097a7147c2904bd18c1619225e7c7890f892f265e48070979b03b45814bcb84da08b25e4c891124222ba5e3c75504b61aaa226c07500e611322b0c10d0c56156e2ad87ef0ac122e649188b891af21cc46b4425884a2bae5758070912f246444b4bc58736)) (q (ReplayFast.packedGroup 6 0x208414683c29b7b1a0c35386a30eba120a6ddc4e70c9d36e6063853e822f157c2ac81cb0172045a6dbcbf70fae1aca5b8c55b0abe2dc43fb81cd17bd36d624486b89b2b36543504db39122222c0304da7905a369a6d8c5010a9536be559839e9b5b10441a1845a9b57143c29c4da98ee62fdc42d882d18a1369e4178a409b4b00ec2514da381da156a6d0c54b1b3f1f743594d9d8d0a1fe26cdc0e50a7e00ac0a64d99905e215261ec4ed1879365e07b857316a21f842a64d95806e120a6c9c4890d65364627386f30f59363e39787a89b1b0d246264d8b86a631326b0cd6110cd362612b825f001d361e33f86c69b0b03b43058bfe9b071fdc29e4d81881a35fe0ee84569afb0cbc198886885c70ca411b82e286cb0de41b24a8987162a226bdc1bd022d35e629c8d778a7a35d601a8484807b00f4067812e9ae71f6c42b4d71878e2eb41dd83bd051e2b52264c729099135be283850913f10b7e16f823c9adb0e346b5c38f001d35a607a80f110f12bc6124834915e12efe1c1838510e90dce1b984f5177d359e3148a209acb1f9c3f9853e8f231e444344d6384ea0a926b0c76d0d65357e02486e1102a09d45708c2707460a941238d5d868e2d5a6adc7391405356634987dd0a4122b61ed80af0e170f641ed870b02b622b44754d578b8a20fa6aac73310792cce1a98a2c948715b4599470d8e1a1f8a271c7af0f5213b42718a429aa70e0420c8a129aa3105c20a887e83eb1bd40fa4d078bb62e5267ec76d10a9336641588ab8b9a20fa0fac1f512f1132633a8a0283eb24ac4be842d1156113c6a6893d162e20ac41f85d70b8a173441e8d4d0e5607d406580d309912c5e1fa8960921b00cc00748ab92fa20ac66c8d4d107e20f44bd85cd0b8a175c6958cbb197e224c52088a90e121c2c45580cb01a6056c48688749247069c0da864a834b101c0d28456916b0e1c49144c991ca132402183471a0d132645a84c883eb16144728b1703ea022c0218d05054e04ac176824719fa21da575c38915d5353e18d8311054135364158a1c9163094415141a5834a0f6a0fac8f7162e22c46a281f49a970c444674d498cea1a4a583c381160d351e1c080f319fd351658181a7162d22de3ee86b690e321c445b4d438f0e219a45ac8e5116a032c0698877070e0b2c1ef81af07b122d64758585162e069c0d481a502560f741ed803d05960e244fb44c991d622d444788e5110607d419c8b170196034c26488769a832394693c67710ed24361c383de91571614693887f112e22ac48685250fc60e1c1c4887702b600f466783dd08a204ba486c7e10a0a243269fc5cd17290e6e1cd82a49a7b0cfc20884549a772084343828d0d8534e63838a409a6f258469ac3f51279336666c897a9a670e045094d3188122e0a468c41910ad0d6e468835a9a5f1d04255891299fb0e2467e4d2d8a061482695c3511a5307ac22e4d278b0a33943ea8809100e0f642038891113623b402484ef094534960ed80f30259177e47385de954710d45514d23835a0f6a690c0490945347e2eb8d1d8e6220ea674c67719d133661a9882b19b211740f58cbb107a20fc39887231a371714520442d885a254268cc045025d345e68a8877161300f45844d15848209b41504d13873e30bc1d048b7916e0942688c6830d51132612082cb05ee0bd426480609a1f2ea44364d0d807a092c1534d0b8fb220cc41a8c9911d534260ec84569a0f21dc682c2a7043a0a92681c1e30251340613f82a4885b10b44c44cff882e0e8267ec0af07bd10b64be892b085a25e266fc7fb0ea2212a636ccdf18d933ee1a382a699f313c43354cf18086077c0974cdf8eba12ca636cc49139110b62168c6d19be034c06580d1127a0fe41fd897b12c232ec61b8345080e33c267bc789130931b62168c6d19bf1bac66f8ced8ff6260a66fc6eb1096334e4c38751130533363ac8cd298db10b466f884b0fd61f943fd898318da25ec1fb8ccc98db16142278ce519760f4c676893d07f625841248345186e31b4153845d080e25fc09281ef11f633ce4048ab699db078459481290802100c07683bd12ed337e4c387510eb2260c666c961163f092458f467d92e21d444b6442d885a19f4068893d07f20fec4bd8b3599c22582537c75f12c119f640285850de220c464e867d196e224c4418909166a3334204897b07ee0fe44b0893d069229ba59acb1703c62cd2537ccc9193e29ba666c85910ae32b430e87710a023332537c89310621ebc3d48cd70ee22c5c47b8cc9194510b6378842d01a22cd44c5893d14de1fec4c183f907f625ec676896108ba092466f4a6f94de212a678c45d03d6049c44982a7048221d259ac93d07f2330c4bd442d8de210b44c58a6f10961fac3f287fb13062cd44bd83f712c232161a4824918992cd62c2844f19b20d4c6728c6d1976117422a83d312fe078420084030a02202447d89770a9a03b41de4a6f93021c7c59a897b07ee25841a487af0f5213743b6866b14de33ca59ac35319e2115440e840312ed10b63788cc3190a1fec4bd83f707f225842168b34990b212c38f897b07ee0fe449e8b3503c6321463b4b359306258449e8249166a31a267ac1ef08b933ce305898112ee18a447c897e99e31c7c1a987af0f52260426e876d0cd621a43128401186e3116622896099df202c4bb4ced8692) (ReplayFast.packedGroup 6 0x3aec03c4f278b9a210a792c9831e471bac4a84f2183a2116a1d2c32305290e761d287d5073904d6410828d1b7e04d41dd4f1f901e25fa3e8c7df0fa20e7a648cc9118f13c76335898097130a0c5c44f1b930e3c661a989509617095c3b08b0a9e2f209454d4f158e9a1d842594f13930e2fdc4c24f118f9e20f25b2c04716c9306e20c8c1a988f032c6234f0f905e183c42a879f0c913c3624086c89e171f2c26887c49e13182c2008b829e0f1c7c55d4f058dd23c0e23985811c953c0642c831d10a93bfe021812c9dfb01c448d4efb8e72210277cc6a909a6120a77bc7450d453bd63a384b29777145c5dd4ef3825a04bc05381029de3225c45381029ddf1b546ad4eed8e6e17444214eeb904a393455d883f0e6e170452048df9d460eec11e832b0895222644488de9dd30f1c1de4bc9979207ca60ecab314252e261c8868704a62e22376c6ed1839325e1348c969dcf0b643a487850e393b960b385ba9dc71ffc6b286a09dc31b8c3d64eb18ffa17ac4254ea58796014c0a34dbd808a3a923b5c7fb1b790b7e34482de8ecb1d94257876a9bc30d5c6f0426b8dce09aa752c58916c937a64078ea493cb205c4f24d97902e365a663c57b198d332641a8cc8923f0f2448f4d9f9026367a6dec00b1b79307e4178de89687079c60f4029878a00a2367c6cf1685381e2b48e06989720a46ab4bf9870e312a1b5c36b17f101563f88054964f1b4c5934e89903a3a22711c81b1c452c964118b24966319fc59842df87220b7a679c56b19e52cf628b8b3c9657208c5954e2d90463ac2666c7511c5919f6666867c9dbf1fb419583330e393b760f8887e9db708dc1494c638ce61b4c6314ed98fca1fb46114ed7812e015a681c0f70ae6340a76ac40308ad3b4e27386d909393b4613a8e0c9d9f01cc0298ecd823a053a765c9090c3d3ad675a897e9d93133427e4ec78db212246cf4ec5811a022c3d54d9f9b3e153a761c7ed0fca1a8a760c2891042284275fc42907160eea5fcc25917f1037e06f800e9b0f1cb43978a619d722622508c6f91b0d0ebe33887dd14221a9a02ac7f7075e158a014ca61050a0d8c02a80290575015603a805514c12f7e5d68bdf00f13af672b8055057d3aee1c5828508760eea75cc3f712c13ade1dd87f70ab139b63978e6c809f0dd402782c29d6b1b643b98e50964303445904c558da63152759c4850a813ac628b81130ac53abe27481f10ca13ab6274864e969f1b4c3398b4e9d5739346fb4ea989d21292753c47108ee27e2752c61315361f642a54ea3877e07241dd4ea1806a120a74fc82510a93a760768b9c9d3710fc4344e998ede3a5e16687129d2b00ac15c4e938a361fe2748c38f02313a3e2f485ba9d1b14fc29e84d309093a2e0f185d50ca13a26142844507753a1e15d802905813a161b5804f1d0709641614b0d871a2c32740c5130172150245bc8b70a9d399e3998aba818303047334e7f901a10443be88569cfb09741614e7b904a2fda73cc72d157539de06885db0a4539d620c8c649ce710dc3c688689ce3204467588931cdf185c42c4e6d8ce61b3c34a4c0d901a3032734c38f175a39a403c4e6b8ce61b3c35a4e6982220ef2733c1c302313996312886a9cc71a143c286ca9cc30e3414683be9cbf015c0a74e5d8296009c0a746bf8d7e123a72dc5db148539661c6800e9caf0aec04c82be9cab20945b64b2b871e2caa729c25d04aa003a535c35308a90ee653583b89ca3122440786130d661f5c42a4acd900a2b32727c0490b1204ba05dc519017616ea726c8270e4e20f2725c5250fba1a4a724c5c30c1e192a723c4e70c91350633a8d409c8b1dcc35a43c187960dd41b18bad00f2042c1e04e43821e208c2c88a389c831cb44214e3f8c16285a6fcc5c91bf138f62e1860f0c9135c64108d709c771cbc4b24a79879229e271cc0e5001d38de1e4810b029d38d60a881bd029938ce18786510c96023c0db887e9c63230c43f4e2f86220c3435a4a77903229da716c6f71c5719fc714c7fb0d41389e3c286850d8538960bf812896ef1bdc5bb4ded9bda20f2711c62910cd38863c4881910ce07344344089811202143274e1f916e152a60ac36d0f892336205840d110622444668c150b8217446f088eb06b23876413872b1079305644888cd107e210c4138829182a290439e83589c3707442354c158e62305270cc4890aa1385e480861e9c2b07b40964e1384e209b443c4e0d902a03dc2bb84891c1938463ef86b69c1f15fc2e6864a9c1b0e8c705c7e10a9d3826393824313f1381e40a80f7174d381607b812c9c07032c069887487370e6c0964e01819221da6ffc4b7148137f63f7853e9bf717046fcc829107d37de41f883d098a37d62e088e49be7115422e8d81081637c60f88a409bdf0d440f8845c8c1b18543068a409bdb1f5c34946bb84d21aea6f5c2a51a56117422a831903b22bb26f4c619101e1dcc42a4de7882237962098a409bc71c8c6ef4de1868630545208ddf904e20f26eec513001d376e3bb8771148137660138033057d375e0158037057d2aa627386d91551375606f80e7001d374e0f18a169ba309a435c4dcf808e13ac6e54dcd814e03fa6e5c6d90912128a6e4c8a501fd371e367880d0ee62d02606c6cf18192d0e4078773168537162de883e9b871fcc3f68b249b8311b43494dbf871a))) (q (q (ReplayFast.packedGroup 6 0x123c1e48565038e1fdc1c7838d0ac6182c82b9054909f1f5c42786b4838f2cd41e4851d0b2e043c41183bf050209a409e848f038e348c2b2800f00a2051c0e88a6500f6261436e902920af173c49e50298c961944305860f0c2e137c2b184ff0a42124435b86b90cf240a2691c51d0b2e043c1e48d2301b6038472c8823077e0a040074d238a3a165c087848f1a460e3c1c6800f079201440a381d1040a07e403c82851f460ee24cfc99f192b20c464a50558c9607448294d23821e208c1e483bf1a46071c1409053828e014400750518c86115a76dc3291db52cd64bd8b351301372622a845706a22f2259acb35027a15941cb811f131626144a889890dbe41444bf86131e2e104c244854b16ca15442848dc918f141464c485911a7e25f2827c31d0d71413604482a69be338746f88b3e966b2cd44bd504b914e03fa824c6af0fc52cd659a8980a06734f48195047810a2f2259acb35131541164bf904398ea25e2820c34b08b940a63be8a40966b254459a9028a07f2cfc4b0503d8ebe344280ec5cf12f93dfe8138a089cc30ccc7e248898c2633ca09ec97b13023984444898b127a07a409e8979203a07a41e4828910421594087859116562f4c4be800f0b9e376437d8b2d130d04f61e48289104215941c58f7f1d46043c09e8fe512fe261c3098dbaa0770dac00748899cc20f2414488210aca262c81d83c905120a6441086ad0aca047c2a2810f0b222cac80083bf17a625f4007840115fa00446ec80e100a2260c36686fb028e11cc4c381d109ce129422c8087111140ee4bf861318ea40d44bc87d9175e3dfa81bd03712f940e63718982a06f184c6798c7501da3dfc4bc50358c260a244108a9b10aa10043b683bb0fea3f12730ce6112f53ab60f38eac9cc339844c05033a062117422b835118f140c60ea81e510fd40be3258f810b7e23da6bfc4131afd40ae3098db09cc33984815898b205b262472a893ca05739844c58951205324f40f48b37068a258422b83f1204f10244bc502592f224f4811c409141140861a28b36a03f134c80b4e619cc22cd480f83ef131625444c48961104a2e5441e8b3f0b821744321872b03ba07c47808a40a03f262c4bc897d0b22407663a897e9cc32cd480c898a966b0fec1f9898b12a22cd44bc46398c72158a5e9c8211cc12c762398bd31639406e6288a4103ba192a80ccd3f1311405e6668751090600dc59850159e02233c42a4d238276348a7edc0db1fb5058e1c5810702c5348e1028a64838f145c08980c5038e38b2456cd2311593f663438fd89e3f3c7c4c55013894221740254ffd95de3ff44354d9b821e16446cd800e95fb1fac3fa828915fa35b2444c49d094a122c444804aa023043c2c88e5d1ad9403e01a86a6a01b122c250500b86a61bc4150500988da1f1c803c4dd09392b1e3ff8ac6a00b011c251500387920a246ec8d6d077d40061e4828907712b1e2408ac69fff0a241e04ffd8c6601e27fdc28907820b027fcc48104be24827fbc21103fe01e27fac4dd0949305637d8c149fe704240a64a818ff6096c5404ff18b222a724eec14b02a204344ee4fef88160d0c22a4fed840a01e27f5c23b0e393fa608684489fcf1f3c4554fe586ca27b27f1c7931f893f863e18fdf81421f127eec48d16ed3f6e070800e9fb30a343634fd797522ed27eacbc11f693f4e200876d0c1621b27e8c57b0ade26c27e7c04d02a13f3610281509f970d4c6c84dd980a20f2414483b9077e3efc6ec8a67028d2bf637c8afc9f93014472e814d14ce00cc15c4fc78e0e352a7e2c48d0d953f0e37d87890d8925ce0d689729f831d2c35449c1900e20244e04fbf85123a1c6b64fbd8df219fc56f8d6d0ff13eee37786e913913ee625f849c9f6f1a9c7dac47f09653ece3ff85fd0eba212a7d8c6830ff11d8623f87610d553ebe3c48e22952f0e2c54b4fad81da04b27d5c38b0ff13ea65d4886b10d218cc7d3c78d00f126ce4d985fb12853e960d9812c9f47100422b4fa18cfe096c3534f9f84d23e7620083b89f37030c2dd4f99845e0a427cbc7cf15d13e563c486c29f27100454f4f9183de04b27c7c7f30a561aa27c6c9090c413e2e328859f0c41283e12d867f141d3e2639686949f0f394c57b402784b20af401580270a753e1601584849d7b1be475e45398a7200d429e4d758a7214f453d8d749d7b19fc7298afd1d793e0e04d80a1058129562f485151dc925ce057815b14aa040a33ec67d12e61d544e94ee78d0a3b9a7c0c64b0972193a7bfc38b077d3df623785209ef703dc6cf4f79869a3dde20184549eeb07bc5a34f7383d223f2769c4891da53dc61ab8d289627208c1c58b129edf0d5c22d4f6d8ee21c4a7b5c1f106ae1172671c4ed19c53da613480ed07713d9e00388bd049d3d96244854a9ec71cc44214f6188f21a4a7afc46d0d313d763988f5b8bba210a450c87b114203627acc1e30c953d5e718827e9eab380c47d4237846e0a427a9c1d108593d4607685509e9f380c4494f4d820e0efa7a5c7d70d693d2613982a49637208c58d4f47880628227a2c40114193d0e1a28cf49e8307c44414f3f8b9a3cf62398ba09e7709d41ce4f398e722b022a3c7e30a8e1ada79bc59114413cd607685629e67208c5104f3186962902797c8f706763cb61a588929e570e1407783a298370e0460d4f299d46) (ReplayFast.packedGroup 6 0x36da81ac6730fc53f0666f87510c06425a62fcb8b090530f61a68c5e953b1a047e0413d827a25ea4edc6e91571227637c906a827b04f4828813d12ee103c83c813d12ee227461e8a9d12fe0fcc30989db12f130f681a889d0b2204f44bb897f03d230f281ac93d206a22726bbcd771b5522764be889d203140ae68389888dcb1b946d7c72f09ce309244ec97d113a25ea5a0c6d11681277e10e827c913b40f4207811f0afa115c4ef81dd03e207a449e83f312f220c41c08acd0c8622724efc40f0c26277c6d74cc7849a294244ec39f113a0e82600c34b0676300408049df881e15f43098c3d13ce40ac42d81f109120c6c66389dea15b07c422d9045811e194244ec89d0a461f6484f8857114e0c6c44b489d814e040445188a7113a225c06b831b00424112855c25b1d85267e20786df1786267a71cc0dd1c71387e2b786e10912387a854c6130ade391a6c2cd8510b11a1e343839120e930f62b88613081e2b343ed87d9105a20bc1cf89e70a96216c327831b0d62139661e877f119e24742728882a0a325dc8288988a14f17ac7da5051904a103c5ca90511599058e3b98162a14b1b945f650a39bb6369c42b50a190b621644178dda998f216c42c8777198e369a84fc5010a0a040284ec393140d368e13a86df0d7228642438da2a13709d46055099861a0c4484acd73073d2e4e3f88b9288f7092c23d4b9386fe1fdc5c983a0a10f0c6c1cf507383061482830c35103ca116a7a0c1dd1e8141165cf8856a07b04f44bb503587e6410c830502d80621212730c40f12ed35ae4128d1f1bb534c60468bc8978709d436f8c1d1e761f445e1499f881e09d45098c1d1e7627ac1c18385036a1df408088a3114e267c43a4cbd811641ca5b8cc5d09392da61cf83a101f6384a59ac76d04d21b124efcacd10b620b461f447b88f61a5a4edc8311599267e44b8351002d0ede74680370a7d04f609e898a840b318c4e641f98d621eb20cbc7fb207906560ee8cbc82c71ad43eb8c8a827b26044bd89df1a6204f40b18b71205a065441083c91cc203b483f903512fd06561e489db12fe06540769034832b0a2441083c920022f4c1df8fc91ad5058e4ef902d16d241fc4ef8b691a6204f410287e50fde0654071853d0a7e16f42f6819700a23a347da816301da041c1db899f001e095416f416382c6184c5ca89c4832f1fbc3f280e30a7a0f240cb8150832b2da469883c9027a06540299045166a03b454a807903f210f40a58a691fb506565b4897f0c2606540768cf312f9065669883c9027a05340ca814e840b277c5b48d31079204f483b8e6101da042c1028053210d0816730810b01da038c1e48151040a421e03c8ebb133d398607183c9029a052c82d80511ada29925b4cd31027a421a4efc97b16d239844ef50358c2615343ec9034a06f1be47298a789cc304f46988b7112fe184c49e81e91cc20e2c64a89789cc30a2441083c9077e3a8c1dd8107206e0144029800f00f21a1c7305037879220841448ea30ae23f947e6cdbb130d2da609e8d3113be2dc45b483c910422dc414487e70fd63f1475183bb06660fcc2254b69851220841e4903701c618045b48a910fee3f1475183bb066601e40298fcca06f0a2441083c9206e25fa5b8c28910420f240878b2b200229c47e4800e93bf42545b8882313bd42565b888232129425e5c584830d412da60718b689bcb03840074b71a12e34c41e4813d091e2dc44efc97f0c2626144ef8de4a10f0f2484341c78dba12240e35097827a34c41e4848f16e242561f99044a127041c0074f518d021c720e3cf51038d42461a98c5e96e3043c5b84d31930234c44bd508f858a08f2846c1b30a99422e071893ca0ef40644be5025946e24f26f8c687130934c64a88df1208a37c409e8823021e409480c897d0a1e157430589791a622622812cdf1204a25e46708cb29be337c40f4908320ed37c649e83f3131235fc69e8abb172a17042628df121130fbc4b0504d868e4132843c823021e123c5b85085868a2592841cb3f21030fc44b04eef8ce63bba83fc57112fd41f61f9893ca0f7208c087814d0296025c5325079941224f283bce55131141d63fe87f8a0e7023c327507187e62622837c9790812115a836c4dd0ca141ae3fd86a6827b04f44c55069922a1e02833c509014e153a832c21d0d6d418e1298a990571417e75a8986a0bb0a1415c50539062215a09ec13d13013e7e22b845501160cec5e44e1990ea230413d4ca981b6003a09ec13d12f5071e2a587d90fba21647cf86b681c30144070905b028e07e403c413d827a15940e380ed021e2cd665489851c3225fa0e3c1c7166a04f42b2905d0b2e417c0b1d04520c60f24071905b152a058c829843d00f1414e1e4905b14d22a1c0fc9052a0c737944c2499f9952267c8318859081238644cd50638fb220c42a6899aa0c316444bf505f8c2641744bf4de5927a25fc24486dd03d239443bc877d1bd22e147568f811bc941762c8897ca0b7014c10281469fdb07e47f65059911225fa82bc1e9127941561f989789a472a5403c4a87950e0ee20e3c51d0b2e043c411813d166a159469181c7018e415c1c5902720a9415e28e813d166a348c1e481c7018e165c08788230aca0ef42009055891e40a482b8522a05313fc3ec88e30ac5071e09e8b351a4614742cb810f1046)) (q (ReplayFast.packedGroup 6 0x1e8e4028b22831b20143ce818d21462c8c85c863d0f4624f44ec83fb08aa0d0c88250a38f3a4372850cd310f5d42560d38ca50fb60e827b0c381106243ac60d4f198eee09c484a4e4b836206b455983a099a328fc30e47a39c961e740c6845508ae07543ce8b23069a0d0c1ab90b91e3225dc4b090f90c7a220c4848cd1130a2a044c187a310b2216c85087d70f423d823d1c63d2146429441787a310ad429631e88831212334485186191136160485250a391062424851861d0bb211e45de4cd18ee633445fb4a818df22a02877d0ef128144168778964a1f31b3436b86e32209392e87c8e4b217218f43ce818d08aa0d0c8778978a1f31e745918e4b20f943be85b883110b1392e877879d21ba063422a86ef0f3a25e441888571e261db43d08821051228cc4c1858108e6392a877c79d220d42de22b8455011643ba84dc33b216d368e40a8da2804b033c0124b1d8af62c727fdc8211ff540a63748bea9f7b1ffc7de4dd990423762801c82120053ca61c58f289d331c9474c46d5902a1b527ebc81d1fad065e12b819696171ffc5854b69902e2da25e1c82521f1009623b8024901f203c5e14ffd90363ff246fc38d11bd387e4098e1e8fa71f4c8144ffb878a3fea6bac7fd1ae9058e40681629b6f20346db4fbd90423ef26cdc50f1b353ea640e8fa8a0071be48014f3f8af63cfa763c8131d8d3a664198e9883eb0a640fa484f8f9e213a36ac6d52135405e3fd90169fff20847ff415f871e057a44ec67f1139435640990d4a217204c5a74f8f8fd23e3a507c6f7141d3e8637c8fa0826b0e3409a4ea584223a92585c683161515862c98560a18b208c86251098532256a54ec7fb15392a5e40e8a969fb320847ec467d8d1619f2816c4d7205908de1948236a20f063478c8454a20b260c4c28a818cfe2a0286ec18d21b9440e02982b8a1bb2c8c1f889d912c106362048979031a41f4591418d881e06344bb4c1f8de20a920c6c409164606344bc8401071624ac1e48b13167225fc4c284130822307c2288f6788ba0d34840418d881206344bc4dcd914a15ac6e6418d96463c6c26184011256104c208840f18f225441c590b90c7a117484088a50de206342b58f671b9b035406681851b9a21dc5de8b9d092634127b3c56b0a022e8c64c85c71bb6290439287a8831b1bc44bf810f10460f0c13482a1002e090443b8581019a141486e818c8b5b045403c418d912e24147b38cc510aa16b46ed85d9031a149a2d6c5030b8e16b2839c3570987079422e418d898606327b3c7d91ecd32be87c8859195e41ca869c5030c393da65df83a09ecf32646d34d6b83c203440944b2396462622668c85b1b6e1f6c41783a10a921872591cb23130d304e8698f6921a127ce4128857217218f44f984550622304a4f9cb950b8a175c4128b8310ae115422b861b062242dc4f9492992522c4c4b44b23904a33446b591031cce16145c188571a3e1db43b887771ede441406580d31e262f544bf8b2304d20a244bb839d073e0e0c5ab4b23903e0a645198fbb130611cc3968b230d2619dc7b35105995e32b45204f6f83d63dba881c40912f2399c880cd0721db422449e4d6b9ad6209442b90ed107935ae66884010812103c20884131a0e25dc5ca85c512f2209468f8de1071642e431e8d6b08ba2f2403d892b176a43fe4108984a1f320b441785e0a0e7215c42c877711f517863ec85e09ad7209485c863d0ee61b5c22e8a1d1a621eb2668c98919a2261a68dd07310b133464a890f9104a16143788d1b19a2215c42c877703d607641a990cb1ad632b40938d051c0543f663d812c9a37104c20888251a3e2e546f18d2b1a3543e64a890f921720d4c37884550c7a104c208840f104a347c50e835308ba2e546f185c5208e0a94682827f21f723dc46050f9a1f226244c389510ee6209436d835317ee10442098d1f0f521c8c6958d1b172943e64c4898712a21dcc41290b90c7a1b6c1a98bf71cfe28743d684131a62117287bc5d70e6e20ea57cc82315f1281e007890b140d43d63af89fd1501432e0ec90caa1e717ec7a950f1809a028a877c1ab179134066828d00a1db1e8422a50eb87b243a6112827ca1cf012415250e592121872839cd3d08ae06ac6e4402580ba093401f802482bf04440af80c49c971a4c72587df0fba41cc1ed50e389c22f52870c05302a1363e1a68d8ea1bf1fec37e875113fa1a8286ec17f0a45436e2ec84790a4143663f6871ca1af164c5ec50d58a0215a47b24f7d8a022f542b48f7c983f12243b986d9183e1eb43d486b3097613ac33c8a40a1a7071c36e848910a6367a868c1c70dba122442986b8a19f092473650cd8e66252259cc821167142e685c8980a19707ac4494c979836325c42b50c98062120a85cc84d089e42e2863c7550f99431628b81130ab942e685c9018a187012437a82a6a0db41b43e450c18fb214922f0c5e116b1127e24f84a50dba122a85fc7510dfa1f1a85cd0bf130207bc22b840912f20fcc49e80d10b9e42e285fc13d125542f618c86b4a1771db43e350b98afe149c3288499025d42de70e8f30a16b09a401d82bca03f337c80f8ccca167140c282815aa16311e429350af8d021a8a84bc6750e2541ae417860f10b13cbe6c08f2f1be504f609e898aa0a3360470e8f311be540f60238e12827b04f44c04db78ee6) (q (ReplayFast.packedGroup 6 0x164c0878823164a15841e185171db62b0a1accdcd17450a7e6ca86a284ff06344c38229000e44dc66f85f712a21d444fe827e81f303e41148805226e18f414f8d3d06b224ec1f890ef081225021acc63d100a0fcc1fd89650812441214fc0f904520a7c670907d12810a7e07c834504520fcc813845481f31604114818d000e44dc31e83ef1e520d6407c88310d760a7c37e90f512c91aee4b883f113410fbe40282291256063400391370c7a0d6422a845716d20cec1f7895d132e42dc7cf83c910b2069c4188bc319e6268406389c307163dba1f7c4550676001c89b863d100a0a7c87785fb19bd0d66204835912920fcc4d043598ff61d444fe829f12a6250437e8fc0853f1d444fe83f319be24e42fb827fa1be1bf462f42299312341c114835904fe43b4813422984fe08a489b863d1272253c35d840907de254a13fcd07226e18f414f9137125608a44a883450c7a100420784130822409c13f897f12ee2cfc823838b021e208c1e186f516a509fe89b863d045225442088413081e0d142b58b9508ba17148238abb1a621bd488e84a3054a3414463848904fd0d664128805226e18f468d422993120d641148299226e18f435dc825031a341c07c4359931208a489b863d053f20944028d0708aa115c1a5833b194a2f22114c8051646001c49584010812103c14f822906b226344b283c90eaa2a1435d870980a235b21acc92b100a2c8c204840f053e08a4003818d06b2258c68383ef127d0d662c0838b08020f2459c868b100a2e542e285d715761c7c35d835912511aee1e486fd04b62a14761805317690d664b78d2f0e121aea14fc401100a26644d1838b07922c4c59c89c5139e15ac6094229881225e4207892b12ee100414c838b07922c4c59c82290ad625fa114c411081e2e542e28abb100a25fc4c2911d0d764344463822904f50a6e2f38cde81f32014459400792fa260c14f80f919220a6c00391370c7a3b94402818d08aa115c0458359212a1f6c5bf8bc89e53253c1fd89389dcb0a7c07c8c91226e18f45b4c80508ae42547cf429f81f2324414d8007031a2da4648829b000e44dc31e818d08aa115c5f9829e9b930db44b043598116215c652831106b12da6402845508ae07940ea909913e127ce39d869281f30a6c4bb4007a26e18f40038dc912ed001e89b88050dd618f483089771dca001c42b885b0fb61f5c41783a1073e11ec0da8271112e24145b4861c800f27cc40286eb20c206343ed87d7105a0e841cf847b04e209b43bf891d1236220c07c800693e7201431e88590dd641840c68d3d08ae075444b80711126241448d877f095219d430e847b13e534b62e28d2c9dcb20144cf4dc9900a34f422b90951b9127ce5df8b68904316f4772429b930624ac4f98c91226e44e431e829b2026254449e83fb12c20f24402845508ae3e7c81581a3194a2614418882105123f947948978a0270a6c22a845708e616044a883c9100a063431e81d103ca07545f9897f053e164c08789f102960c4406390c110ad0a7e0ea81e508e61604374902b067640c444d8887093a404c47680d519ad0a6e14d893d07f625846709054853718f4402845505360cfc239858120c21bac0c684572066075446e8bf30916127425088ed053e12ec8144bf388e62d840c28bbc85370a643568701066e19cc3758b2718c61c7c14d8bf30f8940ae59382f118c522ce42b845508ae0c440458ca506b30d6445981f293e740ac64891370c7a26244128805031a346c4f94c9192fa103c4bb840912f2260c880892b20fa2014374847321a625446489080a1a70e2c20083c916262ce44bf89850ce6434a648d10d081e09241a28f210d2e0a8433b8c90a27306344c35137900a2134227813d217224c2880c98312fa44d420489792202262265cc8f71972405289aca75131128be1cf83a104f209dc5ab45738ae628ba899c5d71a5d44c655683a0a25f184c6cb512d869a2572895c83102aa185c55983daa0eb1a1c83a4b938c162e4a894c0450945449e1c08b50a0eb41d41c9800ea24b158c51885ba9f8f2aec5ca84c50b3e3f1a891c59d1f6944862e0911ca23f2aec5ca8e1d098a177a88ec73d0e5623aa476c89111da13ba88dc7530d41446638391178cf21aca705c0f71c15325e4088c9681bf037c29e4d85906236145574e0b9c162d4206fc53901bd445639b8de6a227167c283854aa22311dc2504b3581ee35cc59a839c9def1a0477b510fa05a121426a8306a20f1204883510d86a2130a883c0e50a7543763b986d90d653f6633f86f716621a847ec904b806e003a35dc40109122e7486a80ed10a61aec1dc487b90f6412a869c48921aa214c3594c9188223242851c5111f6a14ec072800f161612ca81ec04120793bd63ab8ef49f9f03947e74e8d80a23a32385c4c50e153ca60298f289edf164c83d4f218492318a657c7370d25063688390dd214620dc0c6811f0f3a14744bc8831100a42e45fb863d130a327442b88591ede32043b6893d195e17ec790910d03b204848658883155e380c484897710420a245198983116a1404869510da20e115a790cf1b1e4210b2883d0dd204d43e641082890785437686e907d214543ae0d680af1de143760c681e11ece428a852c5c702b932be0c688050b0a3dbc85c863d214620dc6574d73902235cc5a850a38f3a) (ReplayFast.packedGroup 6 0xbcc4a9897f08ae115462581d903d623e44bb4953927a18a45b481d116462dfc3148a5512a6388a648c1d10a02204c24490d50a9e128c305812109ba290c2de866a98d310fc1dd4c5f86ae115c22a81d903d62b4c4f84c139c06326a5bfca9f0c52113c71187870f1a11244f781c516462dfc259497390560d5c1ed8d5712e53046305854c8adb03dc2b6835719e62d441ce845708aa0e0c18681d903d607bc7aa90ca9787166433448f981ee23e41ce861f061a30425cbc381101616141ab83a1073e351c22b845501de048418681eb2196220c4548d0b07b6056c85985a50a452dfe28a8e8e96d30d5c22b4b5386ae2832591c5f919f12c4e1f78c4b1bc12b4e38c8c4b21350d5e179835713152b0e53d875d1c5527f636b86b491f70f4c1de46c78d8e2612362c5cf174513b62768650884f1db45f8435785e6047c1ab85010ada109c47d89fd130207bc22e8c69127a0c3c3628977103a1004227886b10d2182c3b68cf3197a192c0768aed112616f48178ac30fd60ef41e183d3051243544c24ac39066212c659871f069a0b3484b8cd293fb0d5c21388fb12ee2074200811f10d6182c4c6893d0ada03440f0893f025e124c525498d903a21a473289fd0ff6260c40e88690eda14744c689870dc6363c659498d8bf626324fec5fb0eda212c659871518ee12cc4c18757130e273e3718d8e8c071d5c301884a91f70d5c213840301ee25e42b683f31ad624f224bc893110623ec7018909070e187c41a85ab0fc608ac1ef43578b0a0d5c4bf43fb8f62212a1abc427092e100c2028401153e26041fd8f7506ae32d21fdc401153e26040f7881b130e29dc43589850c16117451b864b127a16f41fd8cdf12c240ac4c1494f8a06148a1abc0d103de2cdc094835721d6253a4a9c7870965208612482a0893709041378bf8884f109c4c444978802109c4c4897f153e26040f784971ece25e224bc5850802208424d8497130d253e2e78188892f25fc4bc8427129e0bcc1cb898103de3ea403d845d061e125a24dc98712f2109c4bf849b129f034449dd07d1311126e200882112f225dc213849b131226044a881ef2105126e206840b1036109c20082991312260424d81ef10d621a4669898308ba18bc3c386fd19be0cdc5cb84b28937126c2e590b0893707bc179845d025e32240438897148227c448287290c42193c24d8f0290432a7c4bf442785e6109c4c544978d4a2bb2213c4971302336424b898110420e5c21347cf836e4232352c1a919cd125e31e82f312a6261c3528c4b1bc60fbc47b89010d8a253c6f0861f080a28b422e8cf312f224f40908a431496125c41c89ce8d8b06cc0db8cf28d4b254c4c38821103a10044bf862910de1db4362845d1896378c1f788f72196161422e81e1127a0e5c1798319080a25e4352893b12a11a964e786ef0fae1f3c3d486b50e3e20e43968733130a2e844c1896108da1a924e7c83d0e664222362c9870b0a0c3c1a686c5129e101c4b7d0ed12f1254e2c28821103a100454f886b10d225fc3058789127e12244c24821904225dc205840d12a62602410c9770c7a161420082f30806102c2068c4b12f2253c4c38a9f12fe03dc67986c50c16187c49e886b10da24144b787ef0f0e10b441084b2933f1b544c1498d90d21e3454f896312e327bc2cc8c1692df13c42fc886d0cd61e344f748d393de17e4505442783de33d41878427036e383a213c5cd0b0a0bcc213842d11a5258e43588690c5a3e9a4a9c1ef0b9a16143288cf5189620fc5d0808f104e37fa4a7cc4b1bc60fbc5208de11a5124fe4048db092771bc40248dea8e33175c459401d85f20bdc00e806085c71c641714497863a1eac24b87a8927328fc30f49298c3e240448288f70bae10b2459c73d10851b1650e87d91ced1aee6258e4d1482175c2b0c737108510b6625883f10862e8441384c110f90fbe2eb8f6285e72014179845508ae022c0ec856108590bce81382f3131220141f7845703b211540458561904a2e5455d88570b8a175c1888d3887df10b468383ee89af220c88e43ef87de10b6179898887df10442098b950b8a175c8768e1d07de07ac52043ef972a175c2e2909b08b90bce4028585217218f441b82f3085a25e42048831197e115422b8857196a022c18883ef06b23d3a216c2f307e10d661c382cb15690bce83e83d506b20a642c281e101a235ac216845708ba04bc0768401081e104c2088087227239841c590f905e602bc44990eb115242945d142f381a2061c0c482f305de16f466f898315822612216c585031a0784068845708ba04bc2098411010e27c21f7c805178623ec42c4359900a42e428e835907de0b9c65a83f1990225e21f7c837023e0fbc1f8893912a617ec2048ad308590fc641b83f10812338422b90f312750fc641b894112ca17ec7a98b3e87df0784640845d210a254a1acd07d07e225440f0903e853734b46a086971c121a4a13fc6c5130908a626b90c881f3063407c898682fb05fc0be852281f30d6440280f904fe001c1148751226e0a6c49589791062215c42c8d3d221a11543b6860b066e1f1437b848f130a267c3bc8cdf12ee16f486b8f7d12fd0d66813829ba26e001c114829b04fe0a6407c817b0ff624ac4028cdf203e16f4884848f210226141a28c37167e40cc4cf8401082625dc1c5835912fe))))) (q (q (q (ReplayFast.packedGroup 6 0x277e1178fc4853b0a744ef4dc78eea09cc35c4d9586aa0a926b5c4191b09234641888d09ad321a4195871c9857011470a40d381a630aa6b3c6e121cd355e07b89731b3e3f4c2a84d3986aa0d045204d33904e1c9c41d4d2d881234a641288051706215c22a8abb0f423f1a634c81d18d1346e0d490469a1720f441f84c5223234ba684c381073e0f64134908e836310741ed81b110b133e63d487af0eea34c2676c8430ba22392673c76f222d32ce6fc845508ae07546f04c9b87c60cac1704c9188360f6418b885698f71bec636c8191f29305e6068dc717ee322c13484870802182c75b4c1390aa216c1878da698230a048314c078dfa431a5f2c009005a04747524bc383de162c32581b70ca2210c41f8b7f8976209c5204b6983de162c2ea8cf5061e37e4421883f1ba6194425d8827036e023c5204b53904a44346fc911510792bae39c8af292cf26ac4b3824912a92a7e1438fe294ff100c6994a23818206824b5c345225925a67268e1d12d924d60de811885d720ac41e83d9034a115418582eb13e104f61098ff70279233640484890dba1ada30fc1a91f49131e26382f88bc312fc34945ad9dfa1e020ecc98912ee076442685ad0c3e23344b585e11419233608f89350c3e25a44b580f703de2a7a30fc80b023e24d44de8963119a288c30f49bd881a342230fc9bd01ee187a466c1eb208116b60ec881b0b5a162c4c045ad919a16b44b548cd94fe23340f78980919b11741a588cd130116b65068cf5080223346198cbc83b3262452a85ad12c225dc4c9863d109a2bac0ec81eb12fe03dc2bc89630c3d2bae4c9863d109a25fc07b857908ba0d2c19d8457081a187a54fc12d08ba115c043840b081a27c230fc8971106241430f883f107a4474283859f0a99187e3ec88290c3e15324b1c40b067611522d6c5ad12c22a7c0e881e112c616f42fa90cd10852a7e7c984568b5b206c2d68faf091d1d4e3a987cc94ab056c4be4a2383de11741a588cd1419282e28884b293df1d34857498d8baa2cb24b8c38f17c9258e2c78c0692a73ed488d492985123f0a47cc2550575234e47288291bed1e2625c85de8bc333d47b588cc8b5b163c6b3456d8c2223da24bc979085b25dc893897e875f078449e42f39e2a1aa20adc2f302b6262a1abc3af0d6d056e5a9898102b616b42b688f9085a1e24469898716d2078449e81d106ae29ac4a889890fca1f9c28e811f092e26141448fc5131a17ec4328bc2892f056c47c842d0ada20243c488d316a614042c2835705e6047c36886730bc203444c48987127a3dc44c68b6908aa10fc0ec81211c5e25e424b8cf28bc3161447c880902b615b421687890da219cc46985011416178421f897891a72d4c2c282f316d207646258e4d16c204844948cf28f13254c512442d96a6260452a88f90ada16b40ad87e50a3a047c21688d3130a1e24434844516c203444c4893d12c617ec4b848d394aa1e7447c88090a0215b42c285ad02b60d5c179851d023e1b443398a0b088a10fc54f80d101a6234c4bc893d12c617ec4f7807b1786182c5118ab691a7034c068856d02b6202428085850da219cc505843f088a16b4216879d0fca0d5c179851d023e268c4a5896300f6234c6088a2382422bac717845291a727bc6a18bc311a6288a575c6730da2202428080f51ad2220c44988b5123a20cc41a88f70f0211e435a821d14a12a7e2b6815b11f22024280858514aa1b443398a0b087e16b421689790bc320242c286d10ce62d4c280835716522da422a85e11c5e22d45758c13219510b65a9858505e6047c5b481d103b210b4679812116c1295652a85ad0b0a23e40ad8a2516d207640e88b530ada0bcc28e811f085a33cc0908ba30b7a166460b8962885b312c28e860b0c3e2f0c48285bd085923e62d6897e8adb16b447c897f12ee2dfc2b64a2599da262247ccb7f11f1282e3f2886b10d2182c3b687e50fd6153463d86b48b5b0d5c2d68a0b130e262422b845503c20d3465a4a0b94aa16b40ad87e50c523ebc711886b144a1e340e480ed00f216144c48d6b127a27bc2fd8a0a8b5b254c5bf88f914aa18a40ad85ad1f5e28963f487e5171916b60ad8a9f087e388c3c687e50c52350c2d68b7f16d2074450585bd14e6289262fc0d11cb53016533809705812e5e40e807917521e4c4344963903a2ea44b14b8d891e158a0adc15b16ff07845b44b238e8e30122f0c833106a178253fca0d1301056e0ad8a548cd71454317912482b724f40ad8357196629fc40e866b15a727644c3466b8bf6212c301874709661894335886694ff056c49e83f312f22e5c4bb466b8f1a1ecc4f7866a949731dc6368747139125ce40b8e0a915306fc22442218dd211cc7818a7f0a4d056e4c48a5511f2254c0ad835708ae147408f81d11f5e1664246897f16ee260c2398bbd0b7a292c33481210c1633ca0adc9530f3a0d5c4c28585100e1b7422b845503b22b4c10f8e2f18be0124648897f0c52056a10fcc4b0fae19cc33c883f226620f20adc35708ae07ac0ec8c4b0dba201c227811f18be224c43f8299009222a445283d312e62c0c0658e0302b619ec13786b505461db410f8221171a0f5c4bc4973872e03b40818a97016225cc4bc4b13920a187a47cca5511f2254e1ab845703b2254a52acb531301254e1ab84551626261a47cc63d06ae) (ReplayFast.packedGroup 6 0x18ae31589808c5b18b44c046278c4e2602312c625130118a6314898089e313c44c045f18be226022fcc5f9130117de2fb89808beb17d44c0420984122602106c20d130117ee2fd89808ca7194c4c045958b2a26022f9c5f31301083e107898095b31e1456c4ee186a63b8288dc7ff04b62c42690c6f51a41446607b85509a4316346904e338aea3d926face330ba237d288bc1ef141a37bc22e883f061e20a45e14ced9c9a33b288ac4df0ba21942737c6a51cdd4216429864a9a132e542e085d11afe426a64bc4191a11315e20c8c9695c32b842498c569bfb1f946fe4b0f890e1b1a4f6cff7050a2c3c5314335a10a27b2162c381073e0f6413482c5066944261e48107152d3d361c78f4c9d7f43fc75f4d179a2e0a94021887ea20b37c41418c7aa2071db436550e184224382191c3231f31440641283810832341c5578abb18961c644564929891a24a287cc7ff0dfa1d143408bc11dee1a842898255209543d618e8780a1e70f2c103846aa1df1a0c0074e739ce601e2875c6f70cfe31b2873c67f0ff1437e0858df6a1af1d4459850d399ee219a705c34d08b135ce07b880b081e382c6b9839d090e1db413486b1219b1bec13f50cb8d0a1e1438e50c986ee1f22860c6fb2181431e12a8a9ca1830ddc3a387850f8930c61ac8c30a1733fdc0a750b3825e04ac0ef8b56a16337c487f838d0ff142be2478e429d37207474d50a59032423a84cc407212f075422b508f99ee1bec844508d8d9a1b4440c908990d2219c3e28fe1039a2a841928ba9089131ce14490ff1f7e27b41df803b18e5421670180531759420e5d6846a9f3b042c1dc4dd18ee61b5c2448dd11f392ce61e48b38a0eb03dc5574bb197620eea831c0f1025541861ba8ba48ecb0b9c3b25047a1fe0f0a820c50f103e1fe281fc5db108540de2ea8842a0670344521502f849240a2813cd6d021e0f1c72e501f850609fa80bc617194a192a31cc823164a043c2c986389f3b122436e87731d8e03b47ce8db6a0271bec87f82890d8d3e96305885e953f1e3421b886c8d5b1ab47d24985953e26124efc9df13092c4658889849c07380c4c24c7b98f62612636cc6d130931c63568c70971b1ab45c64b97972e2612591cb23130924a6494898495872b0c4c25003a0ea261264bcc9713092b5e56b8984966b2cd44c25001a1f226127eccfd913092ce659c89849d833b044c24a819502261244ec89d13091a1e34389849fff407c4c24ffba06e26127f2d01713092f4e5e989849b3b36744c24fe39ffe26124e0c6ad138128ce519898495fb2bf44c24fbf9f7e261260acc151309283e50789849fbb3f944c249d18d5a27427e9d00113092a0e54189849f7b3ef44c24fc79fba26127d0cfa1130937666ec89849f8b3fec4c24fc3a00626127e0cfc513090e9635683a4826b04d44c24edb8d5a3b6a7c3cf8713093af675e89849dcf3b9c4c24f138d5a3c4a5c4cb891309284650889849cc7398c4c24e2b9c5626126dfcdbf1309389e713898496632cc44c24a7794ee2612666cccd130929e653c89849c4338844c24b7796ee26126b8cd7113092f3e5e789849a7734ec4c24b87970e26124adc6ad12b52b3e567898495ef2bdc4c2428f851e2612143c28713090a0e1418984851b0a344c2478b8f16261235ec6bd13091e4e3c989848f1f1e3c4c247858f0a2612144c2891309206640c8984903f207c4c246fb8df6261237cc6f913091c063568700942b1ab450a42958d5a0a52149c6ad05251e563568794852f1ab414b46cb8d962612361c6c313091b0636089848f331ab43cc46858d0a261233fc67f13091e6e356879a8dff1ab437f448f8d5a123a4f6c9ed13091bde37b89848e071ab43814faf8b0a355a4a7c3770dfa1f322e2c5c5129d3ea60c2812c97eb01245fa466b903619aa7a7c04921862b847a782a281f3056c07c4fa790921f2272fce5f08b935564158d549f4b0ccc3cd4f9580760ae27c9c08509453df644d8afa9edf139c71e90a90c26174c3278ead03ae376c60987ac931b07a44c6413b9fee04ec5314c0f878a0ddc607881d1ce63fda73ec0511cf923e614088f89edb143c2c8853c9ecf20a42e0883a98531ccc6144f1986922c2220fc41f1e3129164188a449ec728c42ad4eff83be3bfa7aac0f303a604a27a9c5bd173132e670e8cb89e9f0c3444d4ecd80e602647664f29903621a25a5c5cf16953bf62ed8ba29dcb1ce46f642f38a2214bc1794eb78e3e3d7a5b4cb6914113a3e3758e5a8e171074895417f87920e3414091031fad02be41584030702202c1d083db034a115c41e883f015e16940bf870a9cef099c25947898e66378c41e88430f5e20a4323878885e71ffc3f982f29ccb20fc890883c9cbf115415082a703520c648234e5b8e7209245794d57900e1b742448d5680831bd440482750912387c4668b850d7218543ef867b0cf21f441d1831d01f60102711c56b127d38562d087e2962319fc5884e0f8482091c4fc4e0990620b347b6404f84ba013a701c6fb1f7e2ce22afc5170212157a6ffc5d5173101065b28a411126137c43a8041094530c641883db156a05540ab8c309bef397472f4deb8a12141c6b78ea7195d04061d1839f036604026f0cfef1eba130c2068cb28987378c6fc8f5d148237842614b6b8fca2daa6bdc131017235ea6e6c80912fd)) (q (ReplayFast.packedGroup 6 0x310c4ba44f384220f240a88ffb1fc60cd414490ff1f8219c43f3868509e61d9c27c865f10963f143668ffb23563dbc7c489cb133a35544b64f899f122622279c7f30fce133c27985410b2d0eb61c6838f128608441e49059075a24340a3505995de250e87f8d71175a1fd43f587f7071e0e347e9904b0216043c03c898512853dbe7f18335130d250e7e9810f01da3f143668fe3066a0f2423590f3042a04c409d853f130e3c7c4c58fd120b2250c7b789b0a3bb0f2415c89ed23b7014c84151758b1e143c40d9174a3b3130425d849ca3af084c1008078a39f206c2c9916910ce027c8e78668a3ab0b9c1fe51d38fca4746433886b239f2ea4550833311513ade75b884aa39b2a848b451cb86960cec43f51c98b3219a28e3c60b0cd1471625684f11e3a073431d51c389e23c728e0d0dd1e3946fe2ca85f3143d46f637e8948a37720b438651b9881e34a28dbc67f04fe1b047cc8ec28a9714f454887e50d9501fe2a5898900fe103c4bd841912f246d672a91b387d624f2897c3631fed407e33f86f915be407c007503d87da25e2559d1b30c9525768408978921f19fc351482f8bc6192a3a1c6f90dee25722a5c07f0832139620781e792f20fb44bd407fa25e184c2b8880b13ca2a6c42d8ab301fa03ec3ec882f105a1db41cf854b04d20c6c24386b104fe1394366864900fe22440388da7110a231425f84a5207a012c001827c80ff184c4058571153620bc42d882d13ca03f4559839f06361f642a586b109ca192432782690eda121c13f86cd01f63c5c8d7808903ce01fc25284bf119e21f443988e50f5e23fc48785e308e611d43a18877043a089417a408380fe020c32751b3811a19228d8c21508d546be3098cbc9ac70d446b151ad8f7a212a8d5c3c505123afa859c4f1090530be13690b3185e032409681d31c252f2e43b8d4104860e0c5e54d95808636525d9c823175a2ecc5ef51a98e72210a3cfc4890ce611cc86a8b9d22161acc593885d093a06d418d8ab90f3e16b28d3c13d00f1467e39d8729233d19de2c086e908e61a4c78186991a921f7433b801f019a14844fb85c70bb223aa8d2c5db0a4d468e37d82891c4d468618d85ac8a3f148429385030a0a035428f919f848a27e28cec69301aa03346a0506991ee41a28cdc10701b6416c0af8078a3331ff42f9884a9ff73f0c0838ffaa32f1b746c951958f1211528c9c20d00f146462028a40a31f209441f8b6d0b7a13dc4718f1ca31b189486951398ce21b2a86ccac508c244e23c8c325064243643c84a2f80f628ba8c5c669099e19b251ac60b0c52161c51a51898bee212a8c3c5750c26071a8c2c24d08ee1a5a8c1c4890aea1b4433988070e721a4c41e8e4d0fb220a475380fb0a9d460624386caa2ff19cc40386e30e5e2b0434987af047e124462a86ff04d2395a0fbc1f7140145f60ab815913f145ee371872f04920d24153869909321eba8bcc48d0d8145de3c58cf7089545d63148558982f208c60b5173900a2e0a1b0c3610f9145c6101821700f1239e47385e2a2df13dc3364d5d84ea01245fa8d67184e091c19c8d5ca2db01d427d516b89ee198c841500589124012175cf7708ae022c1755169903618a44355143a1fe450a8b3c4c50e0e34ba8b2c5791361458e2f391618bee12ca8afc7fb1ffd45762f384b2846319fc3c28ef715921d1438e8ee7228e08c482550df80e6437a16ec2dd0e39437610b820321b93ede3ff8ef71f6d456e0ab80c90311434e40c90d28f1311740d487330f521e2418e84c2a2b317c48abc5e50965455600984bd00c521e624484e71b96153c2a8803f0a12185443c51538eda1b028a8c0f912f9453e1e383bf1dd210c48a6c22f0525452e200841912ee0f1c1dd514989e219ba8a3c009001a09828a2cec105122cac2465143851228ca43dc60b1c5a25da0d6c1ad10f5308603b8c20863f0b1c19c827308361df418f40e982f603a21ccc7df07321ada3dac7b5227145062da87f88b7316e43fc513f8eea0cf43d6513d840601e289dc59317b144e6316886ca26f08540a54d778a1e35da899c4f10be21992896c4f7151d027e334809f0cc9350e40d86291a8544ae2f986650ea21ecc6ba87ef10cd4496133853f0c6e1652890c62910cd4386332866f0382085c86ec079158a1e2c3e550d1901a4342639c6fb18e528be40a8a2e9b0b20446c24f6188323d820e3c80d038d37464068dd0a12b20ac1ed4d578aee355a648c831192106c641881b083b30a640ec4f6583524252725c8131c652fd63708bf4883f204420f4953895a254a6e3c8111c9527b61e589ec866b0f2c19a4c2b90263d9236dc6db1b8d16262c48c2aa0c3203486e4bc787964382522c21120c1234640888d093672044522413d80ea04f24c0c6fd178d18f62f989b28b2f18f42cb46078c7a181a302c63d0c09166e31e859a89f718f427d44f98c7a13e231bc63d0c6d18d631e86348cdb19b44c046678cce2602334c6691301199633289808cdf19bc4c042138426260210bc217130107f60fe8980840308044c0420384062602311c623130117a62f489808bcf179c4c045e58bca2602330c6611301085610a89808cb7196c4c0458f8b1e26022c9c5931301196632c89808cbf197c4c046638cc62602279c4f3130113de27b89808cbb19744c046578cae260232ac6551301) (q (ReplayFast.packedGroup 6 0x1fb43f280c701b6100421481990f32067c37f825b0d3e0b8438e89c9066a25d44b6419f878214742cb4199827607dc1c783c9020e2a8c05f83b9078214742cb8198827704ec05f83c9134a297c1e0851d02c6002c119825304aa08d44b28c0f0b2e46c48b58199175a0ed45d28c6500d60fe40cf88011e3a450431d496582c60954444c0bf0792269452f82c10dfe00ba1d9c88913150aa627b86fe83ef003c2b283c1005e201c0b1803312fe0abc0768ba6817f0f0428e816307920aa405f810f076207dc1d946399cda25821d9c163050a02fc1408107121a266a0fbc597236102fe4b283b3085210d4219840107920a147fb814f02c60abc019828107821474017898b001e3f6c4bc80bf127a20c45fb89871376123c2cb8e2d0c722db42d781f719be26224e4d163109525960b182851fee0f24154846a878325941e0897c9377164c0cc43c19376058c01783c9215e0f0401982af01da042c52f82c104d2271c4bf49bb82c60f241178ad5151926962198f9c87830f0400742b587920ad24b2c97d078225944d2800f005e058c12a86ff181e262a4d2c965005e123c721897f07820f244f685950e12038c4d2800e936f08548d8916f1759269610a8163056600bc1e4825304aa1bfc8d88bad09ee26865f0866e92cb00bc2478e4302c60f2412e80330dfe303c384897f1293461c4c5494388e227ca3e9c8b72342367a384c2150b2a05421e0c10701ba0aba181cc670b290ad653190b8855f0f245318ff7028d06665d6837502c6298c7fb83c9055a051c019916b174a0c0c0cc8ca8855b058c1e482ab00a62eb41dc4163934200bc40387d302c60f244a189df055a051c57a828104d2274c15a86dd0e12270c71c89cd080211ac1de83c1055e2592384c02f0dba26843e989df12860f241568147018e053c2b28af5050209a415a90af1046164c58d840112923f6c3844949900e27344db4709891e1b7440389cd0e1225224d0c9d313151f4e4e9898b079200bc4ef8af50502250c156814f028e0ddc23582c30dfa0ecc20081f7079200bc4e989df15ea0a044a182ad029e051c0b1837708d62eb44e884010b2645ac7ed8ba5128a00b4632918f00d60fdc4e241f7891e031c2b28e390b2e07dc4da8fdb128e1c262e787d30a4507de3e98b5f12f9058e4ef894307920ab40a3814f0aca2bd413489d3056a00bc0b185951392118416189a503ee27548858b6283ef1c244d283c9005e0ad44e989df15ea250c1568147029e15940b18595139210a44dd81f7134126ee0178af504d2442c15683c913be00bc15a89d315ea250c0a3814f0aca058c2ca89c908c20b0c37e87091396251a384c9df07922bd44a182ad028e0a04142870883ef2bd4134802f13be250c1e482ad028e442c4d282b513a6053c2b281630b2a272423082c303ee46f44a341f7906200bc57a82690792250c4ef82ad029e159415a89d3028e058c2ca89c91376031c5d6807b0802204c227811f119a1f7c33d8679156a0f6c0ac81551922224c4488a41119222bc2ec81f7059d272e15683c913be00bc15a89d315ea250c0a3814f0aca058c2ca89c908c20b0c5d68401102615148b586fd231e2e944e5802d07ee32a60358c6589b647125e3c9870dfa260a4ddc9a5055a0f244ef802f056a274c57a8943028e053c2b281630b2a272423082c304d226dc37e910b1369269615683c913be00bc15a89d315ea250c0a3814f0aca058c2ca89c908c20b0c3668401102609a44d289cd137526961e489df1286058c156802f056a274c57a8147029e15942ca89c908c20b0c3668bad00f610a42008813018e0a0413489cd1fb626945e3894c981b122440988b71856233435c81b50fae1dd41ed888302b23b2a5e3c4890a02204c4e38c2b19ce1ae46648c99036a1dd452049cd8ee63d2c5fb49c984d211ac1de8377055e25944e4910b1ba227324e4d10b139125963f287ed12c90ab657a89df0792014c156908292872bd4142894295eb0f248ee8ad594be11847ce494382160ec4577807882c715140b1894313db00bc1e491869287277c4e983c913aa0ddc8ee846b05022eb41d880531d4a250c0a7416393a600bc4f6816323b927b64e9802f0792297c230810b0772058e13486d71316184c0b149dfa25e27b24e9c2b51fae10d457749c78aea122436e89bf900e22da4cdcff707922f1c56a814a92eb3bf4244894d1b6e25224b6c9c3138e31944cd4965a01e3b624a1ce390b2d1c260708ca88783270c1e089c689e71cb481b43c1981a26fa1d6c5af0c6d0ad61e48709056a0ae44f683ab08d50cd64e989d71ba2271215ac709071a1fc41e48a5f03fe10cc0858e37028e0ad471c836314be3ff443585970c590ad652f81ff0e120f2408581470fe20f0415787eb0fea35b401a86a713161fc41e0826906ee00bc4c38c0d130500be1e482891fc600bc15c805100a635b46b8402f9fc60f240178053056a3efc6b8402f847e0a2487f83c9075a2ce457c8401086a00bc1298df113be1db478f8fc50d9a3fec8d58f6f1306262c42b8aff106238ea017c28907920eb457c8b39086a3c7c87f83bf020e10044a1821100ea3f143668ffb047e3f8c19a91ab2096003c019802f04b22bd40a884dd09e61db43cb84af09f216544c387a712ca2734829899c92cb3c7c4b6872f10ae20c44b2496d9376) (ReplayFast.packedGroup 6 0x2c343f587f7001e01440728dd715621504156c3ad1a1d06b60cc881d13060154049854500a606b4144892914f203fc4c3823f12c21b8c39786951b1e19c43b686c2835b014c4c1805501260f24885826901fe0b044b083790dca261a0ccc0550ae22024366884d1306024c08580ed0a8a0f240cc898712520d94885848904d2367c2a8876d0c161854687807b00a61f4c15c8707047e2b020ccc055103a260c049810b0a8a1e7437286ff12c20a2407f80791fae1fd44c240ff8216041c1e480530559038602a897d0ace024c08383c9023e057c00380e101fe0ec40cc81ad207503fe070811f012625f402a856702be001c4c58983101203b407f810707922c340078303130e1b8c55b860b10de1db46c7896106d609a473582888607047c049897d00aa159c0af80071316260c4048545060506664b0898b012601542b3815f130620240768545080206644c3830392521b4c3cf41ad81c2014c08f809312fa01542b3815f000e262c4c1880901da03fc08583c9161a304420089610332261c5d39104833320242b386e30e5e0d347058645156d038608f809312fa01542b3815f000e262c5d480e082bf03b402a813d901215142468ba71d8103fe4be881d0765038602a880912fa159c04980ed023e001c4c5881d18662ada049c3c901fe29a41dc8285012624f40708fed1fb604f2049c0550a8a0f24049819900a606b40af4199833206b6063809312fa173c02a8ba312f906661e480ff01260154534854507823f5c1c7800f00a2057e2cb814c827b0f2402a85450331024e02a80ff1fa6204c1e48a690126003c1c780dd077a20744c5813d02d2410a09ec053027a051a049c1e900aa03fc7e9881307920ee4134805101ca051c0a685650dba057c0d68a87012600e45a789828073120412e8038835b207436e80550912204c0e0886f0eda1ae20afc05513c23f4c40983c9131604f43098e51150e3e04756877d0ef2068c52040e1879224f415a80e11baa01e4007851302bd06662cb814a81ff0664144828100aa0f241818ba9056a03fc4be85010ace173c0d685210b9e159c0f48ccb03d2173c2b385010a46278406a80cd16b506b60cc828904d2233402a40ff87920664140830317520ad454b8979051209a42008055023e0e5c07f800f0022271c1eb8157035a19ec46643d7919a0abe3ef87d707b503fe1e4819905020c0c5d482b503d205ec029807b152e25e4223805505120eac1348401023e0e5c05280dd149a05340a981750aca16cc4e382af0c2a03fc453889708b20c2c1dac3d70fb60f72157c4ad01ba3f3450b898904ce337c157430380aa0664144881307560a1401783c10f3201540cc828910260a0414283c9001e0ed402880e5087a469c0a3419980aa066421d8445060506660cc802f079214a4007838f1e9a200c40e83c10f33037452681c500f2112c09e891e8a5301541e48a7117a620744a443b580aa0c0e821898a85b716ec2594199879201540cc881d1752111c1df87f50fd61fdc7e485450b2e202400582b503d20dac4b08051001210042a280e5028e299c60282b90d9a097482589830a82382c1d6898718f612243398d6083330f247e48051080201542a28f1f0782262c0728147037e04f403c843b060625e202ac11f12fe043c16d83b50b2206642478fc3000e262c4bf810f10460ed40cc848f05120f245388b2b001e376437d82db00aa0d742b28591130e25f422280e1127a07a42e78b2c878325f407c898a833314a44bf8199076a16444be83c1127914a64bf810f10460f24538800f12fe043c1ae82db07921e6407090570a511e664bf8051076a164402a82db0792047c1428445064a0ae412e8007131514a616d8fa300a90f061ae85cf05b625fc1da859101f2043c41183c10ac628d44c543c192fe1fdc28b88230792043c538800f15f20a14070835d00aa100483c82da876b0ed402a81d10802115c16d43b580aa25fc08783c9029e39740298d6d15f20a141da828886bb01544bf810f0792164c1ae8d6d15f20a14144836d076b01e40e6848f17b10db60298213029d0d764bf859300aa208c08783c91cba3f2410983ab14c901564bf8823021e0f2458d87f700aa164c6b6855d1cba18ac1098a8680ab161c16d897f021e3f4c85783c907720a1458d882312e229c424780550c1625f46f29024866b07446dd42db805e25ea15ac93d1fb6416a132c2e704c90abe0048484855b0dac608800e846b0a041c683c91d760b6c3f687e50fde08f412a8e8c840b0c6c70c4199871e0f2457c8517050a466a0b4c38f152a05a403c80c5087a1fbc1de416982d2348a0b1c35d20b904ee46a852902a104e60288e82817f0f241c6828104aa2fa447c832106ca0db40858ea307721f9421e8ef705c900be1e4802f055a058c158813923b500be0b183c9017e00bc087882316560abc538890c805f08d409d82b5020e058c017825d001d00be1e483c1033200bc0b1823f1112303c1024235817e0f244d28a5f0582058c12a802f0dfe303c1e08199047e08164bf91870409066609d80bf0792269452f82c102c600bc10a819904aa1bfc60781f7936e46c431d85af175a067e27b866e8333058c09d83c9042a05440199093056904ee05f83c9134a297c16086cd078200bc0b18565027607dc1c781071e9a298c15783b91546)))) (q (q (ReplayFast.packedGroup 6 0x192209ec13d21a90ad640b88b7170a1adc07d8b5a855b17ac2888d74855317ac56842598be635d2129c595226d08f605980f711d108d602e805b070230c20e1c113035b163c51c419b833244f42354199842e11aa0bfc46b041e0ffa09ec60b0cd904ee0e185ba826f189c78e4135806e3a52099c3bf1d0228f207fc6850e3902562dc85ba812718942f38f1c80cb33dc7e0403988da401a01ac3c9012600d404a8133007201941b64039812a04cc049821300a600d401c805512fa14044c183c90aca01940a380c716bd019602983c900e6304454c8213020e03fc00782891d0a019415480a28267024c04a821300a601cc01a811f0072001c4c5881d00aa25f428089830a8a0f24099898712520d9427b8813014615a42448135026e2de40a3413780aa0f2409b802d221629c400782691e9904d61098053014605444d0819b0cdd04ce4b08055006a260c01c897d08e6047c003898b103a1b8c39785450d26363c33886730eda0a247e04095806a047c01c8007131620744c1809307923f5c5d4838f071a21a4435800f0c5a014403c8b97050a1e3419382b9130e08fc12c863880d327d44bc4039806a024c1e4803901ca0374071800f00d202540858131182204cc09a813d0275058e2f9866e82bf1cbc349413d855216544d083790dfd04ee01a8135026601a41e4803901ca03740078095021630444b0828113060b0419b837922fe261a09ac069079200e407280dd001e02540858c1112c20a0401a898300aa151487f8fdd1be23f044c3876d139d04ce04a810b0072039406e800f050201542a28079026643fc6f8813506663f02099c069079200e407280dd001e02540858c1101c601e401781331d760ff2099c093006a260c03483c90072039406e800f012a042c6088961071a3f5c4c5807914ea26242f982810b2a1fb45b5846d02660ae4190823c826708fc528409580d200e407280dd001e038c0498595005e0f241b6814f040201e46088a9507f901a601c80e501ba003c1c6821b006a260c02a854507920e5c14c803b00a604cc7eb8bd31e3e262c33986d3091215d40e3861918aa1acc250877d0ef211c487d827a8073024c2ca83c90072014c0348079021608040a54069807201440498595006a0f24142809500d204ec00785131e9a1f94746413b80ee2a64142838d04a60b4c11e910f1ac902560288595079208242fa814b0a76041c816800f090a068411a84ad160901a64b0803900a202544c580351306024c0349134812b0a141e4881d1d123d3472c406980a2165401787fd237e003c11a83fc8073024c2ca8035130601542a2802f0792053471a8151020e084c03c828500d2003c1c68c111fae25844c58a7513121ff42f9853b0a7a2a4423687ef00723aec46f8333047e29447e040698792024c2ca8e3502a2084c03c814d020e00d44c1800b00d2412c12c8dfd0a76258475d85bd0be625e44c4882b1df501a61e480930b2a38d40a8821300f20a1401a898300aa15140b182bf05722584246836514ce238401c80690be6195c4c48d0f14ea262a034c6ff0a9500e63fb87ef176900d604983c9012a014412e803512fa16540728ac7220e054401c85111f1e17c42fa821309661d340344035806a01542b5815e806b04ec02a809500a23fec4098093079200d436684890aea05fc4be813d0a0206340d18201028e031c86a8ce701c105fe2ca80e5029904f609d803500aa15d404a80511ff61224366881301260f244be8501031a04f44c590d519ce06d407080c7028e084c5d48a8681c332646568938806b04ec02a809500a23fec409825d00121a2c04983c906060afc1348285006a2a6403c896104260db407081470aca16544c580c712fa1b642448a9712f235545128356806b0254028825d07920afc142813b0f3a3fec04980730402051c072803512fa1aac0c68c71131618b4687413b812a097402880090d16024c1e48987178e0c0c0d6810b040239740a38595006a0f0435584470f690256345813b020e042c04a8987178e06b204ac09500aa15141e4848d02d23b0209dc09500aa0f247e1813b02d315d46e8413b812a038434580930792261c5e380bf001e0e3c8a885950ffe03742898a4d029614f40b48209040217940ba40e181260f241b6859522a1025604980550792262c40e809504d20a04144800f071e041c8848a7d1fae0ef44bc807b00a6084c1b682b5080215942ca817b0dba25f4280813b130e13dc1b28a8501c201ac051413b891220247088c0c81c31a2c4c38bc706ca1d4a04ac0930792262c40e80551e9a003c1c68a7104aa1a0c7448fd718d22fa4029821301fe0b9438b84af0aea057c4be859517820ab4490409380aa15141e4809301da041c08580e103321ffc2468ec1138e09a41b586fd20be262c40e8095001e0e3412a86831d123f5c634817f17d2014c07f809d05ca1c5c2578b5d02761aa2156c8d502a1025602a854507920144072848104ba00e415c809500f23f5c19382ad0d910dae02a8545091a3b041e481ad20be262c1b5800f00a22b9a1b5c3c9071a095472b8fd686070f2473e88f9001d06b61e48365017e39f4007419980aa06644c586130ae2202404980ed0792153463a87d912f221641c58401230e2ce20ccc0e10126042c08380550a8a0f2440e8199035a01e45d48fd7050a) (ReplayFast.packedGroup 6 0x123c0c3840105de45a44bf42ef92ee09ee207898a830f061c1ae892a830f25644938e4312ad02d6394873b11ed02c637491848107020c50482f90676020c0f488070dd2161c59f850b08ee11c43728673016202d46bf8d81036e06bc327849118aa1acc0c38ac10e5223dc48a90f4830f0914177827b1c32061c46080ab015a1c3447b40b1900e1ba42c386730f020dac05840b58ce61ba440385870a1611dc17c833b069621fc4618893010607a459f84a90b46220c484847114821ca4560824505de09ec43b89e7081e188432784910d661c3405680b5030d12a633986e9100e161c17c834b0676220c484808303d22cfc2858c5522161ad424884a90c9e214c31042f9966e020a113c035125502c624886b28107201c3748083067619cc51e40838a1611c423986730dd2201c2c380830d661ad424884930b5202c446084590ca21e0411385e311fe21f43948ac1048a09ec22c845d1b023cb2113c73915e64144122827a8163201c37485870a1619cc04186b30926124435a82f908ee11c4239856d0c22231446188c70a1a1f8c113887501621bb4475878103ba3b723c0ca790ca114362d3850d11ee02cc376ce1d1f222992308c587100e1ba4339850b08e611c417c80830d6612442b684930b521ad423b85a30fc6169c47b87290e262b041748e1d19ea29922b6c8f30ada23dc413882d0bc6194432481dd1e823e322d4c3450dd9169e2d385a10c91168e1138bbf04f515b62d485a30c9113a63078d988107142c23b84710dd2201c2c386e501060924264834505421bb4358826f008e12642b6864f03ba11642d68db31192338454940838dca142c238882f05f211cc04184a903de2992254c50b0dca115c1b5c587100e1ba427484a90ce61e0446186110b5a214c428840f0c96193c2d084910fc63154113836a8c23201c37485870ce618444b4864b0c9e168c2d084910fc6089c62a4781922e31e43c044e99d5e13a453cc59f0c9d25a60db840d0c9e12441b5445983ba07c444940838dca161c2858471105e11cc22c87290dca161c40386e90ce6142c2398471105e1164388877905f211dc56082450106223447985e31d5e007453c81dd12d2192a53cceaf10ea1de4441887f1212230c310864b0c921144248836b177e3da4059870c8107161c460890114f218844498083069607c42748089012129e6403858703ba36041b584910c9e25a60db845688b323dc43e8459122a23fc1a587810bc6406a417c2e70d161ce453a8f6712d241a217cc50b08e219cc37488070b0e122488586b3170a0c6c17c8eef0e7241445608ced048a230c1b542f9900e1ba42c3910b0ce61224359831b170a142c23884730dca20bc26482f8905f23dc43e88eb122a23fc7a087810bc642146f442f9900e1ba42c3910b0ce61224359831b170a142c23b847108e60be41a589e7043a2b04394887d11d6183447f8f41105d279e403858709121acc18d8b8514d2279c797889310ea2efc284870c94d3201c24486b306360dac70c88c50a1201c44f4c54f036a38ca17cc8070dd2161c885867309121acc18d8b850a1611dc23884730dca1164394871115820be412289e91c3214243868a5d8162153a4f4c9e708ba07c46d9445991ee21f4475891511fe3d043c085e308b23abc6f3450b8ce61ba440385870d2e1a4c126824505e21ce4394873b13d207a40f78a5d11ee21d42858a6914ca29c62448b8494d316fc2904a65925624f44be89891fe225fa52ec1f103ba201c4498a3d93e6115251ac5210a0a140c4fc49f3863a42f24f6c31904f527a637486730d2e1a4c178845c8adb19cc62a86b3063631443c085ad0ada245228fc73b0e521ba4239851e93c3388440c8cf70f8a2b1484449df9c42206467b86fb211e297c3e249d58b1e35aa4e9c83107b60d648be49d18a06171c290452788e6160429341fd83fa464a4e6cfdf09f505360a58ed70299272e6f8828d21fe3f024e3c34f157926ee4c18a0512a126de200846a93431cd43d3499b869229724c2c97712eb01fc4bf496d847e3632210c541084214ea4b2c2870571252641183d6925320c464b491f9462158a486c83118ad23f627587ae91eb32244fc44218a1e166a0dcc1db084206e2456c8ad155d23a61c0841910620f6c64189b291c3078c47e48df9f522c0a46ac7dd1bd5222639686e31bd9213e0ea8a408e1f143c2c7853c8e1b1c3c38648098816421a3e8c9e904f2102c3e84803881a0e82276c1f109d91f4e3bc8a40837303cc6e3861703711ed63c3871d07c621a20bcc00902f1035e2be815b215a248c43f889f114a427c29085230042029c06b400782b6001a3ccc5bd17a11c5e3218a410ef23a7a36ccd3310761cdc47546d3825a04ac1c08d47160e0e8c65180cf185d1ade34183910ff11a6e5188bfe8caf1fac6c146458e3e1a7434d91530f4d18e63058e4a8b6708441bd80a28af733dc4374567904e20a4472454b995e0a6a294c015003e0a8a223c80b0dbe289a21ec8f5112510ee27884b2884f1bd466e43fd8eda3e9478e43d7871a3ec21d9ca9f22e23c721d8c26918160a221bcc58f1b550db618e831108a90dae35986b7063609ea102d10b040a465a1abc4c50d250c863be8273082239fc427885a86071fec87342e58aee1224889854f185623dc07a8e16857f15ec2738d91084e)) (q (ReplayFast.packedGroup 6 0x80c0b84ae7869e23f2154c7fd05512b5637e829e8b57117419b85aa95a337140fa4abd8912180a1b9c37312c12ad6314886c956711e45cf90f681af035c1d04ab1956220946848e651e821172558c8251cfe10446944aa3900a13842758bd51bce216254fc59f0bbd2a6641182ee8eab143c24645ab8b7a41b225ec75512c101f60f1812f031e0624325865100fa455425e85ab18f92a5e3fe85f31d650c463d783110f4d2a565b7898895273ecc546ceb109652a2e066919e8bdf20dc4c18a250bde337a301c807168117be2f786030965277e31491ce9043113c40c90d31c4233dc314862512fe3f1c77a89832332277c846897d12a214042b584730a4216f442587e700ca09a46be807909ee1f241b08337104225823bdc03512ed1c4e3fe85fd10950b263bd82c90e2504c66bb870f09e204c43334a878dfa42aa175c38108060baa456c8ad0ba22e52456c419070220ac4fa8dfb115929f630b858716ca220a53ccccd0ff6337c8538ffe94db43743e68f1d0c4e2b12532ce270f0a207c246827e84af095c4b04a3d9be2003a12dc25b12c1289e3e58f0b13d313ec7c180750136279e546829692c71ccc3d4493f9aaa26222d1c6791d3115ee4038f4a87d3450c87f828915fa2ec21cec6ef17350b764b083e912f1076670e883f107a16f438f87390e7a260c520807b03b225f449f848721aa2dda0ecc5950ffe441c3378669143e13c43168625001e12cc03c86890f0e0b720d5c39705ce20dc4bd839d147a15d44b185a3130e15ec61b845712a206ac4ed81d91ae6262a0d5c1ab034e27924edc455069638747cf88831bf244747ad88ea8af725ec1ce8a3d0aea168c4c3880b1c3a258c200840f081a262c53b86dd09121e8c41f883d22261cf4520857b0f5702347c947a3891215d440587d70fb22f1446645a392c61ccc1a686ef1bc22d1c22a91950f5e10340ad8d308af7115c22e840d21350e764bd8963073a37ec513439d92f60e742bd898b12fe206c247880b0c5245d44be815b1256164c2ad886b239e03b420085bd226115ee405840f104a2aec8b98a3b172a115c652873d0b3e426a1cec5a3130625fc4bd839705ce20dc40f91b913160e74495815b03b2254437a8c37068a3d0c20087890c5215ec4c345a392f638744bf85a30e721ba441e88430fae20a42de869308da11c42398f2f06f225f21cec11f12f646e44c5839d080210343d18a77130d1e8e4b18733069a1bbc6f0845d173642821cec67f0d16202c61b845508ae25441a68bc7130e31b4134839d073e069c1c28c008b4725ec41b87e50b461e744f387a313161eac1a6873312c6115422e8e1d07de312c200840d10de29043b68ec493ab1ba44c145a3930e25ec4ea87e50b4625fc4ed87ff13061ce453a89f5108620f44c589790b7a1f6c53289e910d529962008aa108ae2d4427b81d11256165433749db92fe27544be83c118961c644ed860b13d233cc20080fd213611524edc97d130e0f0438c8c4b12fe14043f290d310d6100422a8457213606ac72545a392f627543f487e5072e276c4c187ff12fa0f040ad8629125645a443385930f1a15742d18fe893b7275417388370d161ce44ed8a75100227d4421898b0b1e25e42de809f23992756532897d0ffe260c39c89631ece27544214a659e4e1cf43958dfb1e5d28f66fd8963144f4144459c5d1116527a63d589870fca182c405862912fe29dc434876d232e1f7472547ab909a182c399834d13ce056c793862912fe378422e8cf3034e258c70e8719189634c447b8c250f56245436b878293cf0d344be91950ffe40e24edc96114ea1ce44b18843131620f4314882913ab174482848db8b823c3c7b348518ba23472042c4e711ee290446d848b10ba128c0438019010a2144545835c9347171451f8cc492d30e0420c8ab486170c2c1674959900a186c42c49579e022acc44949278cf609bc722491797ae2582484d14505123af247fc4dd1e3923ce217886891af09d440a8a27143219ec5ab4879891236f44098e0d01ee09dc13c8878918f204c2448ce71c5e183407a48518e5a2e6a417cc7723311e064be870d82b624aa1b8c37112c11bb65d4886a8dcb17f45b94611849225422f1c3490b530fa44b045a38fca21ac2208aa123ae45ba2b6c07303fe072c6fb450d9baa24f2285cc7d00c50c961928868865b14042904329865a0b8419486c28a0f143c4ea44a987d20fdc4d1436b83ce26221aec8d708f909ee02284a3011a04b20afccc714a212242ba86e910ba442c24486e9100e19cc359831b048a020c0af84890aea19cc40386e90d661a4c24e89db0e7635bc4f488ec84b321dc07e887e81eb122461585510a0e03d45204187830e201c59f86e90aea09644be86730162442c041827b08ba0d2c534824515823ce438f9199131109ee22b827b030e201c59f86e90aea09644be84890ce61acc3b680b12216020c1ae89890be61ff4425871f15821a4c122846d06d6355c22b892b080216545b5886886d7122440386b30eda15d44bb8a6914da01ec5d4435d89121ba440386730d661db439c8af313ea25e41228e9b230625da12cc51d01f21e7a0c3c187205611720c3c083167e115c0c3825912fd0be639c89f484b3020c2478259103618a452a82ef8b1e288212cc98b010629d44be850f0b1e1a2c12c8988830f) (q (ReplayFast.packedGroup 6 0x1d9a16ac2d512c10da61b4896084c30b9c130437d85ce0df2170c2e705c10c1e18389608ebf1d8c4b0426385ce098a1ffc2e707fd1d263a489608eb71d6c4b047598eb22582182c30512c1097e12f896086030c044b0436f86de25822e2ca131e7603b461d83988a8f048c5098809081a16b2281c81b22410ce60218cfa848f202c13a86df1e56161413a804917ea35746b38c27048e3cec1a3833910ee187c43f42f18092109c15282f1107912562c08f3c888f13f433643f78b2619a21d1c3330f290e6e28d8a4685f71a245f14251a16e06dc49c42238cda19a426784fc83ff0f2c03b81ff13b907662c8850f143e14e400741218dfe0aea071c60f0b0e391a044c773024501062c6892a8027038c00980891956010466c89888083038c0ec84470446202c02081208447202c2be8571024325fc4be827507020e8c076839a8027038c54a801307ee022653f897a80272584223880b0dbe09d407183811426105c20083a318362c1c091876d10da3ca4305897f0ae203ec04482a105462fe482681211aa21c44383887700260bea044c417048e090443b8089068e35420ecc4470702284c200880b04ea0e8c091876d1e5224ac07b897e81c709d460d80e3131504861a4849481c729fc1c080e314261004091876d10da189409086290c1606ce86a897e824325f40908989130e3bd48cc412192f625f44c4882f13060fdc8bd896081c70e0440582750746306c5838a7f02461b7c41581210366047c0718df907ea2ba441e8de31aaa3d743d088f711d60a8400b88a3117e094400282230a8e0402071c381074603b414c897b12fa085449e85950bea038c337853b0292026c01580568367048440582751836048c36f898b04ea0e041d180ed1426105c2008c1b160e29fc3b681d907ea24ac79580f70366229c4b08e1d1a2e12561a385ac87eb20ac6fc883d107e1c1c2ee906883b31db413a876f125635544b080ed01ee36540d988a71bf23d7452041b3934e26a4287858f103618a42ae4121901620ac1c08a13082e100413a83a318362c1c53f81230eda35340ec81b31a3e35544b08121114e25ea090c1230ede09d436f880b126e16146ca8a410a0617143f1867b024106ce6a6882b08020e043af8961092a06cc1fa894c892b1db44058495114f21b431483f5124a03dc4a2475f8e323874625906883b3202c1c08a13082e10045838a7f02461db40ec8446892b1db455a886d1352182c280856b209236c20ecc97b1a9a0854436860b0c5234d4415883712c224fc625897f130e15ac0ec444784ea306c4c541b3880626ba091c001092a06cc2008c6b0246000424a85931016111c6d187d714551cfe0a780b902a1131e244897e893f475c8a4449592fe09d436f880b1b6911463a3875705a318942594001888e1f5c40580010aca0b446d1860b10aa09d436f8a190d7203b4243857d12fa28e41f5c81b13150b4683f800083671b7c4f5400180820002044c017054a21dc044887e80031b7c4f583eb0816100c20784470cf219ec3eb87df04ea28640d9880b0d721b54091811f0002127c16840018816103c13a800108a21164150801711720942000c275094e225c0388905114e22f429481010002125445844a7808e358a168c345166e0a946c88047112e01c444889051196244c44582d1092a1cfc25386210c921314263473f8e7e0072294cf8b0c9d0fae22387d704ea1b7c50c80ed024614a44558b6d12f61d7c49e83eb13161e966a989788a531b545128989133e111c3ee86710dbe27ac13a8a1901da202c35c86d5024625ec1f683f712f2258429484a919a514a66a9898b109616f4294823f0d5211b4290875f92fa0e6c020897e8a53354c4c5840104ea1b7c15082a30692261c020849312fe1484794897d0f0e2a4a254c71f0ebe2cb43d4449f907a37ec41f8def098a29021cdc5911036123c51c412384ea1b7c50c892b10160e6c091858b1e56111c33d89eb1ace0c3c6ae8bf50092267c34584a9093e2d5401188d6873709d436f80f71431048e495839b0246267c34582750dbe202c7958a19088e27ac33d858d095309d46b3830f01e609d436f8bf51aba127c090835b08a22c5224fc08b162a14a4438435b80e20d6a091c2750dbe048c50c844713d6365407987d70cf619e42c680491ace2fd4090812f0682328c46b8023094a13843d28a410b9220ea1cdc92b0b1a0e6c36f892b04ea36543ce899f0d160a642238a190092359c5fa86710cf203cc6ae8703068208fc43f896111ae23740088023093e28942708c230d4e27bc8918a408737267c345892b05320e5c1cd87ff17ea123c11f84a90be6337c4e187030a1e163c38781171d86292c3118f6316cd12a61cd89c5091e45d44eb892b04ea1b7c6a989eb1432103c6ae89ad095225821cdc6df04ea24ac2c68299072e0e6c4dc815b135a111c3ee867913d6286420080f31ace0cdc1878b391296083c5a0c3d108d52ce60688cf10a4632642e38a40873724ac4cf858d0ff60e6c66f85fb0b7a111c3ee897d0cfb148c068893c8737267c49582750dbe0a643818bf5088e08fc3388a190d46357433e412386a609d43e88d95002e235a090c123024214a41cd830f16ad2cb61a489609637306c42b826922052c366ee838f0ff12c1618c8aec95fb188c3344af58c46145486285bb0cd2) (ReplayFast.packedGroup 6 0x64c54b8e8712fe25447688096813b434c049848f0cbe13c40a484b30cd6024c27881490966197c66f84f70cc6434c8e4919913ce2d9c288871f0f661efc3de886d1542071403c832f23aa0f3c0c98a971d0e25444cf8097940a2652049c149016221ac43687ef0f1a025c03c80930cc206ec5ba82da8127052404940978292025c049cf1d0126458204bc0b110d621b43c6876d103a1f94869866123ae027404b8cdf10961ec41e782c112a2267c4bb40b192f602c40a481bf02b624ac10991631e3906fe0a481bf0e2625f20dfc0b100ea05243ab87590966024c0fe91d512fa0f945b340b1829202c44be85f32332165478e8757037e08640c88b67096502c60a4916321a602c40ad892b0b2627045d48aa1080205244268cdf1e3a07448e88a67115221845ba87c906122dcc3ac8501039226544ce83811c9603f4229834b0966225c2ce8b128163434c0a482ff135619cc36891631e3a474453387e50fde206c4308b750f9226a425987590b3a16ec0c880b112790bfe0a48cdf131e45720a4c7870e8e0e6c43387e51096052432f82fe82931e1c1cd886d02922c5c54741c988e6057a0a4c39b21a61e1c3a3919910da219c3f6871d07c625f45b98edf103a22a4336871b091215a426e844903921f9442585bd0dba2e8c0638da502911c6e3c3874723320e6c433897d16e62074869892b1f5e24b21cdc7470f0e0e6c38e868115b62c8a1b2c3650e010e6e5bc86530f0e1d1c5bb87c90c5a1e4403c809915ca0d945628d43073620741e6873f0736207431687870e8e2ddc3e48ac523322de440c8d430bf624f42de892b125a2e246ab89b087371c6c31687870e8e2ddc3e48365158a1e441b091991a8612c44348b9f172e1ed449f8449001a0e341cd4b9f80ca08dc1468e9b05c12e5e3fd87870e8e2b6e5bb87c90c5a0d943808ada971340cc5b94b798f0e1d1c5bb87c90c5a1e441b28ac506c22b6c6a18cdf10961f9c3f2871d10d21ed449f84490e02272a5bbc62d0e8e195427b884b00f21f9c3f28d6885ff1d1c3e4886710da1fb43f290d90e3a212c1f182ff0bf647525b9c50312fd2d8e4c4882517de25f25aec81112ed2d6e4bb81ab13112d5e4c3897d031a25ea5aac4d10ec522de24488b69517091443b4221820e0532058c56b08e619dc11080b115161a5a420cac52361135e41583d907b62104163815902aa135a28fc51f0ced2d3e8c6898a969b19c433990128e7f1cfc76648cb8956232a104c20912792ce6029873f1d9d113610a8df7029e01d404c819b07da113257ec5bd0baa422c29d40df927a377406f47558bce2bf22facec10eaa3ef2169c5f512790a2e14582d317d11bce1a487330de52cc62738c288adf15bc76945479016151a107c20f12791bce3798b9a965b0f2c4a84b17842e45ba322c46d18b21912585c23b127d2c062f88f1c956b162c0f785aa954f0c8462844bf897e177a551c4e70b0e1292549c6d7069a46520dac1b50a9d12e688985df09723ee2543c7731b6e339c83084110f5a1f5c551406f80de011c6804a85897a2cc231ec63d0e1d29564028c9c928f37ec6f78a408f1330dc1a286f10f1101c60388cd4928320cc55348f3881a29021b6c33f1e9106d60da893883b7076c520435b8666475a000c00113160db44a38b1719ee2064479844f0b16202c3ce8a55151e21b43058dd31282430c6a38b07197a0d6a52ac80b0f3a01ec54389412186351c583835a928f33dc40c88f31016295453b8a8f00f62c5c543894704962a12543c58b1ba6182c8694a8592822a061c08d1294ab100453b436d80260b72000c58b131612f41b6837114aa000436f827500261db43e484dd0092109c252823f08da2fec479897894ab1bdc5e7436d931612f41cb829912f629543ff836d047e2fd467b90eb0dee2a0c1918f9908fe1f1e8b687c686db25ec52a87ff097a2cc4000868b0f3a37ec88b89bd1bde0db48b38ddf0b59296e0098978949f092439c8b00949703248314a478b1e0de4337846d1fe928861bb83c518e528663378f1d0c461662046c08d09dd283e07880c9025105860b081ce8ea713c43a949ef86ee1bf41e28029033527b62c785e50c4635dc33487e522e228842478b86922f37742a04803a2d61f322b3ceab1dda159a350c4bd122e1a847718033149d03f607e88028eb71d6c259456d842a2b143e0856d0cd907de10a90df158a07da389ceb10e2612ca4f3c75923311b863708d92827f04fc33742c193ce0b02056c0ad113127ae87a89ed0d69275e34482d785ae1c724c8c6fd1ded263e3fd875d2311248e1c0892319fd148e28280cd0a4524b64c7899102b624b24b0c8b10d450ca65438960827304e44b042e785ce0ca20bfc2e702fd0d861b0896093733fe44b049af85ce30824d3c2e7228d260688d896092cf3e844b042f385e625824a6cb8912c1252e7738960928b30544b0493f85ce326a17dc2fb12c124de6038960924b0b9c4b3491393de258246bc98112c10b8e17382e2917f428c4b048bd950225820cbc19712c11d863b089609173283c4b04027804e2582458cf1512c122ae5858960914f36244b047a1969a25823caca8512c11da61738a5a85a70b4c4b042ff85fe25821afc35f12c101ae173806a85b30b644b042d785ae25823b3c2e70ed11d3e3a789608e9b1d344b0476385ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4754200838b04c60a860c3898284c743fc80088fa832300b42f38cdf055a05b601680651316179c66f8056829300b4311851510460524495810f0b2615720a4c0650292098c01685e70c4614542dd81910cd10526032816d0ffa05220b6c11f005a179c31185150b760194425875923aa05b41318669013e0862131c58f029108b641185631c5a04540b8421b926a030428c85ba83ef0b2c16689f8800f001c4be41bf900a33f20deca2b1e39046e0de8d7b0e1e046a0ccc595093d02c62c0851e805b019401680b119be17cc0a4c3c112f5015e02b897c816300b405884b30eae0a8401680651316147402b40b18e8e46644be806513161d1c8cc8057800e25ea026d1d70b262772016c02d009a256c016804d00ae457c0268f250059015e2f98cdf1e49013677a804d21820ddc01686cd08761f32026c6dd005b05243a3919907f224f41f68eb9005a24ac02681bf233216341bb8065131620144be8979130603444188527004a16f42ec809701620f1452b897f176613dc10b81990f923c74200876d1f490136032898b1256013475c83ed07f21d1c8cc858d127a20dc4a8897d12f2354c61a80d100922c54678812b03a63c84512884b0b7a19f45218c470fc21f746538ef104820b2c116404d9d720fe449e8747233212bc8608fe512a225f44c180d1163d00b60a483f907da01944c588050e8e085401690cb21821e1402b84f7009a164c40f81f7046e0c9471387c104360b1442582ff00f20cac13142c5842a164c0fb881f07da262c40288470caa36745dd855502ee113422f81cf00f2098e4bb8979229620c4162421b8b2608ec04b83950caa2eea0fbd0271ae1013602b84f721820194246821b0cbe01341e381f6809b015c24684af0e8e46647f290cb0d0a1e148608eb907da01944c5823712ee0c9413f87f10f820134170893f100a25e4418841905890136131804c843743043a38097109635c43f2832480af430475c8747095e46647f282630d0a1e1486583ed00ca262c56c87c908ca0d9c2b682e10b2608ec4e58977009b20144948978805b08540a483f91d720fb43a3919900ca262c0168593091e01344be8977089e1e9441b895106d606fc4c18c63164e0bb44b4404d90460f1c087855f02963974075402d82921d1c8cc897d00ca262c402897f0ad6122474e81490e8e46641fc8eb905b600bc1e3897f00ca07dc10a84af0f3a015c56288410c7645ac4018bad08623c743e487010b7a211c5c7821b065e0134878802d028d0cbe1308ef8843701ec244856b127a002c10d806b014600ec5d180d5019a21dc47884a1094611bc2774057878e00bc03b8073134a0a4c006800b00ae2f7216dc97700ca262c3a3919907da0cbc402844f106e0b6c4a8836b12fe20c41c08501037e40d44c1432f8f4a25da192c747219608dc73142ff8fd21f943158adc85b71d1c150d19912f906fe3a384af0d021fec56a414980ca262c4028ef502920a641508eb922c2337c04b83ed07f2117c23284670966260c49e8979096a13c48a481bf049220c478e87cd0f92159449583d10c161db442f83390992106c20e8a4105a225f42c787010c761af40e5904685a3034466442a182923bd425984b50bee13c41fc8b75012e0fb449e81bf00ca262c4958cdf07da025c75c8805130625e4020883105421004230846307fa1f22150c0651316092416880b1077609a415083370f920cc40cd42d19a1a00f40e4c3371c3506fe2fb8cdf1d722dd427884b500ca262c10a91491e3a15942c985950c7647140e58ee912fe260c4bc897d12ee40bc239850107021064394852501aa274a0a4cef500ca262c25984b50bee13c41fc8b7519be3ae41f6893d130625e44a883770f9a1f2437d86ad0f360cc4049892b004a025c05883c5077502c64bb809d88320e044b482cd13a5025e3f5884a81272cb48d84065812611440df8065076644b40584093829202740a4916300ca024c04b8cdf076618b456280790f921f3467b886515de1c020dfc14922c502768b1806509ee2a3c04e409780ca052404b84f7151e458c04ec84b01621f943168e72812f01948cc8149012645c48b183b30cde18a42cc409386ce2f6a032c0650126466404b85f709e22dd48a4809d23ae06ee495897d02b625ea04ec78d064a1f2204bc1490966024c03286250bce19a404f91d31095024e0498807013a025c3ab87510e3e01940a484b3055a064e593897c813b1d5c0a482d100ca0524895858d125615d42c0916313be26c204bc7570ea201940a484b30c4a179c89586650cd2027c05889b509ba0274550819323a1024e3ab814905a2434a032c1490126189462480930ca6212c3f287e719be19643168629012e42944f0806519ee1b3413487c906c20cdc0dd8955124a0a820ddc821012f024c314897f233225f4049860b21a9024e2b2814921a6024c26e84f109ee197c04e80970b2a164c4e080b1154225f40c988670f661e3442580790fd2071416d41938802337c86981490fca1fbc430884b16e61c7c3ac8b27132a26741c086dd091212cc2ce85bb02a60e841cf83b5093a03ec13b82cd08ea11bc4fc40b190d621b43f287b31095027640e86ec812f24ac049865f19be13dc278866321a6052404e876d0a06219c43691c90fde2a848cc89e70e3e1efc3de82db038a01e419791d5079e) (ReplayFast.packedGroup 6 0x1748be41f181a2078c0c740f98ffe12bc4a940d78dee1a043c286c2803b01844be815b1256262407c8979003a035c01a89771e8e32d206bc951003a03e44bc897d00c226241e080d71e362cdc65a40d781ae10045048cb481af15f453b8a7f12ee2074435860b146e32d200ec0f912f225f40ad892b0782035c7bc834d12ee115440e80350802254415f81951ed60d3422a840511062cdc2df85cb18c21c9400e40d792fa03e44bc8195078201844c4815b1256261c06b85bd0b7e172c66f8983089a07c4228803519de25dc7bb838108063cbc8e583a11282229484f4451930625447928cbb0992290206bc98912f2056c495844f08a247540bd85ef01ae1e1c40e803510d225442008c3688a3056c495868b089a07a406b803512a23c941248b1c81af33bc4bb8f770702100c19d80d6889b056c4958ed5167e0c564bb803512a103e64be80f9127a173c18a898301620184225d08113110c564be857d01f224f42e781e90ca2137403089890d16420422e8b3f066e0d344a8898719a62f1c3e640f9a0e201864be8fe712fa15f42e6883f104e37ec7938ba1098223ac225806112ee36042058df31e824114441406192fa056c49580f91316112c20085cd107e209c7938dfb103a00d44a8844d057e25f4225857d0b9a37ec41f88271e4e2e8426088f7089a117422c831d062a0c646f788eb111e302401081e900c211b438f89871e7e260c69786f505ea15ec11f86f70d5511362be85cd174213041a983451e7e34ba225c5cd0afa20fc6fd8f2717421f6c41384c108ae115447b844b02b6116419f8951044f089c4bb444b873e0c3422c42cd942a0c1a13ece3104f9007622e81dd1bde32ec22c8a41111a0b3400e44499bf23934776850a887732ec0ca894685b3190c54f40ff85b203fa1fec5151f550fe61c5826287e7393441f883d0e6e1a3470a85de87cb18a44c540e38b7e038a1f1c5d70e7a20ea1eec77112c50e2643f8a4110ee0b341c48c7e876727343e143af8a2216542f2853c87571ca474b439b975a118427b87cc83fb1d344dc41118ffe2a0c240867f0f161e148b88fb50a22179453684f70f7601e431386690b2a163c29a848d03fa43fc6b68fd9022216e406241fd87a207f40cd432386461f1c7cc4237846e1c7219cc987065f00b44c4432b8bda24f217fc7ef0fe620c458d402b81ca0f1c7e781511ae200ac3f5854285db18ac03c42e98c461a6c2dd42cf9016141a165c62301750a3e1e28bb2845b1ffc2f88ae2840b10646c241938cf641920c8c989026f25e44158ae8819b0f641ed82cf02b2232a039c62307ed00b603983ed005901963c587c4805b064409b8065131600b42f38073040a24f44028eb919be16740664191832224ac01685e7026e337c31185150b760a3c26e822d0e3e0b2c5188193103e158c24382e88327064c4c142cb80e60fb41478073045a1efc38f802d0bce04dc0c8892b040a24f466f8af522d60f1479282ca85b73c9416d422d8322081401686230a2a179c2dd884b0fca01cc1f6822d090e0a3c26e892b026e337c174c9d505b716344be8bed130508b62b1822d14610a3e01685e70a2a188c2dd8191026e01cc66f8a19040645c410b8ac505b61c7c4258097051e1f945c38467176628c45c642db85b600b42f381370322081449e892b19be0b2a16dc02d0bce04dc0c88a1900e61b3436e90dc8597086c4be82af9e06260a147c7cd0f921c043c5421d8b0a459210dc0d112f908161fc8072832301cc1fc8191127907f63138a28832300b42f3807300ca07f42c98f1f026e3ae466f819083fb00b42f38cdf00e63ae409b82150eaa0fe449e80651e3e06462ce898b07da03364c1897d12f225fc418856b0a0211cc29280d5019a22d44fb90db0cee1ca44754137805a179c66f813703221ff401685e719be12b42c78d76832300b42f38cdf00e601944c5880512560fb41fc893d23321c7c75c859d03221594246898312f225fc374907512ee07f4236847108ee099c063821b12a228845a6910b15820874244910b0dd2081453480f104f5086e5018049149635020fec6930d322d343084191805a179c66f82ac82db1f8c34a80250a122a2a0b0c389070e009443b4149906216741ac88590c162d9c0a983db055e0f741c48693059a3a9a039c02d0bce01944c5807302da14444bd8977081e052449588e90596115a0a4c02d0bce337c0b681378b2a0ab2039c02d0bce337c032898b00ae25ec032898b03221654495802d23321d6438f85110bce337c40280730dba0b6c2048831192a115430585bb02a60f741ed82e917ce260a039c073005a179c66f8149032207f42ca8161026e098a0fec5950a2212b406082ed0c4e2d9a09bc1910b2a24ac01685e7029212348cc87590802115c22a81d103c20d1449e83f312a21bec144827f0f6604dc8bb4161805a14443fe90b121fe05240c8848d23321d642ca85e719be1fd41c5838f2026475400783d301ce150481681fd02c20eac36387b10d9507f649a8a2282c30ee4147807903fa189c0b04073832201944c58595125600b42f38cdf029212b48cc87590a22201403984f704363c743058c9505b60bb417f8263071625e217fc07300ea1004225845707e60eba176c59518de04640048a9685b70a84165c1e1058b415449e421b83a2196c10d820d08ae)) (q (ReplayFast.packedGroup 6 0xa443b482c3047e00dc019826712fa260c4ea8bea8a83306c4bb413b839604ea032c36700c90bf649581e30ae508e66f88238839b00b42a088050fa61e741f68eb9195625e44ea89831062161c17e8ef51942216c4a88249039a132431a886d0c1e21bc42b841b18ba017c5208047068e2d0a437c249005a1e743b687c909ba017c6a788ce80bf1cec2e9805f08e2132a436c8050b0e1a6c7808ead187d18d687f833708ca11841bd846906ce2b148618e69125605dc6b8810b039e404431a485b90621bec1bb87c50eda234442b897708020a023e9c02d14f21d4437b85350f0a0eca3bfc7fd0bd63adc133454192fa457c655802d0b9e260c0588eb885c3173c65541cd805a25dc677879d0a3a073403f897f07da143c40f8979070210645838aaf106226cc468906b01da1bd4305856317fe121c2c88b6514fa24ac738891d01de22548dd877e839b25dc677879d0dda1c6c3d287b5080210bc4bc8381073e09a437a81cd1d6218bc75c871f19a6123489c8a02839b1bb438d87a5086e1ed40e6842f0a4a1ff401684b30c6e3ae434284ef208208ee11d82e085fb17ac3fe83ed12f2144401688e912ee3ae4655870b100a212c38f8cdf130616744ea81490802106c14089510492132417e869908e22902140c3c506ee380a0b7c5eb0a221ff42ce84ad02de260c3e989d51af225dc1c5885b01060a0433884110a81216e0168595130e24ac416c65920f915062cd803512a20d1459b907c88231594227858f0b2224ac0f78a0d0802104c208826301da04a42c480c71126150405a8dc08fa7103c3b08a0920f91d860168ad282df05bc33f87fb095a1d844c3802d0a0633347f280370a22242c140904113091d860b7867f0ff606344be8511050225dc1a68a3a850343fc7d5416f8b3a1b740b78773069a1eb43d484eb09761c946f3845482df1a2c4c3802d003a41f450481e9167e103c4a88977178e00d4495828102de097434584810d56099c66980e701ca1964495416f8dba1674402816f16ce41f43058761130e00b459b85871afe07a47c0833b06961f4c60947618ee60d34645907310b61eb43d4882d0976379a0b3d08104b61d843ff8913096614444c48167129a19fc2fa8a8515be25dc4c38a07081e207c4bf848d1bc201fc59a88671255059e4c4825b0ec21ffc48984b30a22059c4c388d7097a0ca46e484810d461adc247800f0ce221b43b687c490db20144c488250cb6155442a897f081e21ea0b3c8250a2220143b98bf70826104442a84c30c160cac0b3486b9526196449d428182b625f436e825505020b7c3ff86830d16201435386a308da3ed438f859d0a2225244bf8863091200ec15e8337150e334c55d898890d3143c2c783e517fd059e0b385ba90cf165484582d30a7921968458f6c90c712242bb84a090c31c7c399825b0d45217e2f28a58909b0cac52c4847887e1e9241dd08b05a614ea410c57716f91efe21f87be903b1db440dc60b0f6920663b687a4902f1db43c948158d0a1e3c3da86cb07ca1232409c60b0f61200e302884a87471ed41d187b085cb122467382e481b7036c00747e18eda1ed23eac5f90965083610685e91e391d263a483608f8f1e1c3d247c38eda2af438d47c18f0e01e20bdc17b23a918160bd86048c0f05ec303421982f608621ffc17b07fd03ae0bd80ea80d705ec035406782f6019a0b9c17b02e505d60bd817482e305ec0b8417782f605da0d0c1a112790836106893c8bf717ec49e45f98bf224f22f4c5e9127907ee0fd893c81cf039c49e419d833a24f2105c20b1279081e103893c8c03180449e40db81b624f22ffc5ff1279059e0b3893c82cb059449e4635909a18d23cdc84d0f351e5e42687968c77213431d47bf90de262a3dac86713151ec6435898a8f4b21a44c5479390da262a316c62d13151e3e3c7898a8c6318c44c544418882262a221c443131510e621c898a886f10dc4c54445888a262a317c62f131518ce319898a8f231e4c4c5442f885e262a21ac43513151e36431898a8f0f1e344c547558f0e262a38dccf713151c4e432898a887f10fc4c546ed9032262a373c81d131516ae2d5802c8dcb405c4ab42e590260b922e2c8150b8904c62ca81308dc31bd47a746bd8aea4342356cab500591a864088928838f15d40e3469b900a215233ec7fd2249088600482208cd7204c45b46658ffe1a82331c02f13dd175e2eb8ab28cc30154484465b9026465a118c6f7046119660f08b468c7b00bc8a74629805e2f92313c8111ec9189628988be83e3173c0f84611900e27f21d5c833075517be40986e08bdb1bbc55140fd902e03f22dfc7fd0c790b2633c82c88b071b9c4cd457f901a249a2bdc25712c115b62b891ae8aab209442b43998faa0e622a1c58d162914d63fd8ac28a5f15fc5a545278e4a3822292c7fd0dc90a2e12b828a817f1bf405f40d38b06034a28fcdc9126d00a6017802883fb1a040fe4329897a0ca2285c3c7134914263fe91be8a0f43fc8d145038ff6435a277c74721950c4e18990e88983208c4b843658f920d943e1449f8fde1f9432a86591af111d63a58f5088a700b44c3405580aa3b042a2848c84430374110445182b625f445889b8889b1db45f8898a878318944c542bf8fe614bc490411590460454315855c831320c44028d4f0836215a02ec189031e) (q (ReplayFast.packedGroup 6 0x181430384df07da25e402c8eb90e0a004c4bb81cb086a1d542d5c6e70f49072e02c801312ee123c40385bd10620c7c0e881e312560f1c721897f0c26072c4db8858863f161c328864b063e317226fc4b1095e181c2de897b03d21b8437a85871d5e194426f85bd0c961d1c38287d30b562a9c3aa46e192f607a425884af0c0e20dc37081490ae21d544bf83eb1f461e92370c4b1095e181c3a3883712f607a40a487550b5514ae29584811ada3f5223ac68104ae26e458688a688cb1c2c52a8ce318b60bf664f889283971fec3a88cdf05322b141b3846508c2072c76d914d0526002c3418d110d463be43dc85eb08ea3ed20e5c50b0772072c17e80a285471bb40ce85068207040c43b848904de064c15140f3809203bc07980f705461b848888e1280bf137c02f46ad93f245f441a83da8b7f10546a88e01140113663168a5e87eb08ec3b242a18eaa1e920a9c7f10d262354339854d0e36206a04bc097130e054c15087eb09b2212c1fa89790b1a1fc465a8c4503c22ca464084010f62182c6dd83c089b30fd44bc81530b1a056c4be87f10b7a17cc30081ef1652320432584011025025e0a982a10eb20fd44bc815b12fa025c65a86ad0bfa17ac64083fb8eaa12ca150c3f512f2054c227815b12fa1fc41fd8987005a07bc22b84010ece10244bb838f071a1e94007817b0e36039c3008f0d05410fee1fa897902a6056c4be87f70fe21fac3ce8f79069a3dd44bb8455145a17cc1c7838d0802102400780e70f4a4664786871509b21d8a1fac15307ea0fec416898687f70fd4227811f07160f3c4bb890b0722054c2c687f10fd600b40f785bf0802103c83e87b10f4a2cfc59b860b0f0e1c6c4a883370c960a5c2de83fb1d0d0fd684081539312054c1f9c90b12f202bc6b6897682a7113c1f9838b16b643b41f9898902a60e2c4bb840f07ea102c4de844f16b610043f88de103c2261c22e87a50f621db43c3871b0c5a048c03c807b13e10fd64c4815307e60e2c4bb840b081e16344de844f16b6056c4be87f503de2da46fd8cf501ce0fd44c1845106563c321face4d1dda23dc5208901197a021c702862087e726240a9858d02b625f44bc8405197e27d4415883f0b7a13141f98b6f1bf6039c78686c9130611b472689d51482011475443f382b625f43fb87eb131216344bc882b107e16f429c89f5098a1c7c0a98409197e101420080110fe21fd42c7897f07e607842618df9145a283c4c383f5213626e43d289830e36350432d43f392fa1fdc3f5898912f220ac41f85bd0a72163c6e687f106fe039c78686c9130611b40c883f3130e2944283415382b625f41bf8b2908ae283407381d105a63c34364898308da40b44ea81a11dca43b40a9909512f116fe3b48393001e0dfc5a8897f02b625f422b81ef03c2039c2df476982b625f41cb837f072233bc4bc8b5112fe28341bf83a101da21a42c78831172621623b3c40312f117b602485ec8ec31bb43c782370d951b1633f86ed121e1d9c3c786af8d8210c4246463586f611aa1bec5070f4a11ac3c8837c8a0f1c6c3d24411886a11aa06dc14b1cba036a0a4c989100a001c4ea89830c6a104438f87591dea05bc4bc840902911046016841112fe184c63a897920fa00b42c3880503d23ab43278f812102137459f8083166e35fc4a8833718261bec85d4411805a18ec20890811efd1046016858703d2392428787fd089e2cfc0418a0920462544200840f12f225dc0b7838b006a141c13190410966044c3388a3d0bfa104429c463b8ffa1804432892b141a10241624635930e18d431d8979187a32d231dd07d0c6b261c4c18635210218da1fcc44f0802103c1fc89768c6f261c4028979081232746498c8108ae1154818892b1e360d4c46180351ec225da31ac34d22f6117451d895103c2089a1abcab9110623ac62e8b710ca2226c35783568c1328243b045b781da36fa29bc5371d4116d611d866d0f9216bc31d87128aa7437c42044f5878e142c42044ef87fe01ac21584f7148908ee016823b131112b68ab897c88630f941f587b4836b06d4725442987ca0fac17743258dce211a16dc3eb0f610a4637687a484771c7c2de884284730ccc3cd82c1039b014c0cec439086e01e20a3c00900a20ae40198151028e164c08e41758df60a2415d4145842a00b421a8bad086613dc33685af0c76409c83d819d0c1214b42ca8215086a2eb4219842909ee3f3c0ba866d0c7640445928af9167a123c146800e818b2eb4218846109ee1e6c3e540a38dce10d43d84059839a1c6c37687a508722b1421b8079014610d421787b5005a3ae422f846304721bec02c8637018a1ff428784b309de08ec6ce40c581461f4c2598747064a1f2424385530aae137404d814f05b624aa051c75709ea1f2202cc2390df60734376871b0f4a118c22f8cab1d7210e4562843700f21f4c3da860b086a100401684ad0b5e16dc2da862f091a0514004800d00d6121414886cb0fce1fd442587bd014601642b98fd112fe25dc4f280ed018a031c362897c8ae703741334145895a00b408e85731aea3ac42cd87bd028a099c7c28146828b03940a2806b0b6515ce2cb897f12ee365c495814b1cba03aa11cc1cd0dda1c6c3d2845f1d7210e4562843700f21f4c21a87b50f8a3c2c3e5871f0e8e211404d84b30b6a18bc246827f0472) (ReplayFast.packedGroup 6 0x10c43d8833323ae0a6a24ac49513050cb64bd8983015612544be897f067215ac280847316be0cb40c28cc0892b25f4222c5db092908be3738325087e08bc1f342198f0e111209dc3e510d2143c2c791330cda12cc2f2813b0cd2027c10c466d8eaa10c22efc74906e612ca1adc7550c5a19543a4432f87ca10c4334835b0f6102ae4a8898301563a3c19780ab0b43260c2a5d17b130d0efe6c58986815702ac4bd8cb50a960f4c4c4879d13061c344be892b0b1a025c8768d2b1c9a25e4057882b13ea32ec65f8977107e1cdc2ef88ed0b3e168437386eb009212942518691090e109c214826912fe37345d783be8a9732d42a58988893f27d44b74445888a1e4a23dd1490cde19a427b862d093e0a1403c40ab92a202ac197898308f60924375866d130e25f439785048cdb260c2ebc2491886261a23dc0ab07ef32d44c4429b87ca19b421884dd0eda3b820d2c78f0e39068637688148157047c4c1897b01563c8c4a88249068a397a055c0ab12fa05e40d2898682f3165441d908b05a608248a48669205a121431683c121da05e40d041a5930602ac4be85951076054e2368888815725444bd854b13061bac104811f02a61c9c39b82af034a1a44346824b0486160423d829b146a2d7c05585bd10721f8c6e683e507ed0696375897708e6318c38d832512f21a5c72f882b19761f7c1a881a50d750abe057896e82a7260c0a98977164e27d438d832512f1054e41b851d1002260c375880b000a33a4814824b055e11cc2c08b270862352434985d705361bb45a7897f0ce2029405381531d25152e4c3898321da04da282c5951ebe20ea23dc7dd0a0a11ec2a544438666110c03c444188022062142c4410f8d080e30589b2823310d41e2802f0dce080c8b8828514c60eec1c780a307ca04623f3c3c710820ffc0858a888cd70f1c8d842e38dce0e2c21f82e3077603b4134866a8f7b0f945ec47b981ee2d4424490f51b3d13561bb86fb0d6504fe26a84d1027e14ea3dbc669040205c23d9c50f0b2208123d5c27717f11e2e21787a48f0b179c10a80728efb10bc3d847698782028a2dac5b50cdd04362c9810d1bed1d9e3898f1c8ecb1e4c31688408dfb3c7411d87c8800b1db4091871a8007000c00280d88dc31b5c3b989628db3202c5fe46b38e361f2c27b82a28c57182c40b420b841601e2262c4010f610b8e373843f07790b6e0f78a0d13ea37ec22e830f080e1cac39e8f30845f0b8c1dd4037805a2624402860b0c56188c16d876d1706100440f850f0b1e20943ff822d0dee19fc2598fb70d861b043a28ac9045e155c01b84c512f62b345dc83f312ee076413144c5958a1f1216dc60b005a2624412869a82d71db40168989104a2014515897f0a3a1db40b582db098a085449580410a91131601684c513110b6e3c5878522e212b4334416b92fe14743b685650b2a24ac2a4878b0f0a45c425684b31e3a144427b87bb0f6e1ecc16d80790ffe04445888a83159e412c0b585ba8c0f23444bc4549805a262441288050dba122434d861b0c32367c30186b30d72155407b89830cf20c6420089770cc625440248d2110c612dc1ae8a41011e333a0dec02d13121db44bc86071a6e15240de861d8b7a29ca0dec02d1312209440281bc8a9313c42a446078a3a00b44c48825100a0ffc42a8b950b3e447a16dc02d131213dc4c182db15761ce42d48d3712f215246a6897c85b71db40ce82a30f0e19cc03c865b0c5a0b6c4bf45498a92275437a86dd0bc31ffc45c89508a9300b44c4876d09ee13742a48401033a20142aa4549805a26243b6846b0bc216a4402882512f221544688b950c1625dc2de8669078e0f142b2858f125625444bf8d210092152446f45e18a3a1db43c3871b0eaa45c424784ad096610a41e0897f014619a42ba848912ee16547bd892a80731e4c1f2897f0aea373430587a50b561bb424484df042a1654337803916d5137e4bb9119125510ae36e831f8e360a4215bc80508022e0c30586691e3a163c2ca84f712fe24ac5d6842b12ee41d44bc40f18bb6083a036c6dd008224ac03680450c3a128c07884dd219225420e5c0f112a215d415b8bf7130e262440386dd09123c5c2aa88590eda1de43be860b0c360c7c4c18673039621743d5847312fa165422b897b042a13165dc8668863f047c37e82b112f6276c46b8dc9097a4022158cf07149103c607882b7131103c6158892b0aea1b7c4038959101e155442c87790efa18642448d210092218c25b8bd511ee2394047827b1146333c0788102856315d4158868b100e0adc4c48f170aaa21643bc877d063e25ec40386df186e216430c8bf70912342a18fc60b0dbe08545ca8abb0b7a131478e8bd509ba401215bca9b005a3c4a158c575130619cc54d86df100e2fdc4c3802d1312155442c87790efa18640e584892216217413784771d4e235452e87e28397186c30c8bd511061cdc2f086d883470854029819d08d60ddc52f8363056e0ac4316879318e23b0c3d84013896212bc30386050b7a1c1414c84df0e8e3ae402c83ed0dbe25e40d18013039625dc247831f0e02078c1d9892b0eda390c1d6ce5112fd068e25884af0c0e137c02c87550b5625dc13a812307da25e41c086df100e1e74382858717021e943c983eb075a25fc0d18489160e2d942d645ab886a16aa0e5c4b1095e)))) (q (q (ReplayFast.packedGroup 6 0x73e0e78d36858f117c05541cf8e7201a205dc5e50a22217c05d81710b75046e2c785f1023505561ec83db058e0c4c0aa8e30821b0f2c59c40fd9312254407e810d065e1b9c4c180ab039e45ec39c8987140a141a197c9830156073c39c832f0f261684502871a865f260c05581cf22f61ce430583e5065e281418f432f93261bac4cb89c30af203dc2a687dd1ab5073e8bd87390872067410b81cf140a261c27b871b158a1bf20e7c3e50e261e3412486eb0e7228146ad8671091a1b2c1348426821b254407e810d065e02ac05181ce865f02ac07e810d039e0cbc4c1435b8f0e16aa197c3e5130e25fc3e185aa839f260c08f80ab065e0d6c3c9847b22e2073c5a0447b8eda1e1c3c88123132d0d6e08f862d07821e845a091710cba0d6c4cb878706c20fd63a4875a86b71bac69b83e512fe0d6c62f897c865f02ac21c832f03390df627b83c10e26177a197c0ab042e1e841978976821b260c1be80aa81fb262449580ab08f603f4086817312ed04361fa89830156085407e849312ee0f1c4c384f5108218d43b28269021a1c6c885897e8927260c05591b3026d0fd607e83f5015511ee23d89888923042c2858293071a3ba223dc0fd125602ac4c183f506fa110e4bb898706e219aa1fac43512ed03f64c4895101fa110c4c186eb015611ec8bd8987000a1e4c3168ac500720fd432a87c8888712444c180fd0e7202ac2178443130602ac249859522f6261c109c439158a084a249c6eb12fa176c527449181fa24ac4c182490dd61ce4282847b93061ce4817897c888727d449740fd81fa2622220c6ed0f1e1e9207ec0fd12a1102e2f891488427085421c8213033903f64c180ab01fa1bac1be840b06b714744c3800500721e4c2f8835b0959102e21c819d0f42085c197437d8e5a27d416e40fd81fa02ac1b9c5a9049d084e27b821307ca16d2197c987000a13dc1b987490dfa09ae1e084b2849f25f4117cd4d12f1073e1b8898682e708541e3843508d61b9c3f383ff135e0e2c544822f0ed2041c0b941938dda06741be41798c5a073a0b6c58f0235054e07b88210aee3ea208dc3e510d2046c334409981321cfa07ecd370157260c4bd80fd015600b48cc89870e3e054c0b6834d02f228b44954179805a261c2f98595069a1b8c5a381d118a619ba0b6d19921021d3c3af815f125612cc0f089790782115c20084030f621b9c4bb415fa3321d7c3a7908102bd054e0168987196a41f41a689791eee25dc37384550882273a055c98902da25ec0a9898301fa02ac0bc81930e72047c0208a2d069a0cec1a5898702762ca417c8f11107a25fc57687d90f9d064e08f829912ee2ca42008193130e04ec4bf89870dce1f0c3d2419383c2047c020845d16520c3c6fc8e4d0e5a1b8c7ae88891f2e130c48c8af30956008c30f88bb12361264249824f0f4e064c3c1417984d6260c07e851d13aa05e2135c16d02a6047c4c180fd0a3a02ac0208977093e1c7c3968727130e09ac4ea8807091e10a44bf84890f8612e4192828594e625e20b6c98912f6054c07e80ab035605b20bcc739107a20a48d48e1d097e3b920b6c58d055e078459489bd08ba102c15781e1023e0a646f0898713e204ec0228e0512fd054e495897b01561dec1cb8b5b131225ec0a9898301fa02ac14c8de1130e0bac4bc8199065a19cc247842912fe23347268df90cb609e4834415381fa16544c1817902a5057e25983c1050a2d9a07ec97b02da00b44c3832f01fa0fac1f287b10802276207ec0ab02da260c197897b12fa056c495877b005a261c4bf86e31b1e1db41a6872f0f5e202c0ad847302be110c27586930dda1f7c3d280fd101210045e4845a889715a4239850116c2274486d919c865f02ac4bd897d02b624ac01a816d12f625f40ad892b08964204197444b92ee05b44c98cb512f625f40b68983005a261c4bf856b0a02436c7f79073210225e41c084032132250422b8a4102fa20d4552416d92f625f40ad892b02da25ec0558447806a2d6a0b6c983015605b44bd4213842645ba222c5e90fa905b64be815b125625f401a816d1311110e7f790730ad6140486d84730cee2fcc4e8872111e6115a0b6c445055e25da048c38101ee15342a887d90fba05b43498d510926124402d834f03be0242199c5810dc61e7a197c02d07d60f942c9832f08621ec42fb8333115227ec223429b87ca0fac21884430f610a162f985950a121eda0a9c83b02a6261a135c71b128902ae4a880ab130625ec14d828504d510363b6832484d709ac4958989005a2ccc4c3426b8dd60f4c206826b130e04ec6e689770dce125421f838b064a0eec3b68c8f0e351036206832d221a37e4726892b1482102c5944285930625ec142829b06721bac1a9917b089626248cc871f188a25dc3d483c10dce1f82225c3531eee112c4bc432d8bba1582142c97b053602ac4c1826b130e260c24a8595065a25dc3738325050a475c23d449592f2426424a447b8eaa456423d44959c9a37e48868979197629cc2ee8a40865b1bac726910d1cb600140578979065a0cfc0cc81230b5a10360ea840d08ad06663768b4f12960a1425985f103310cb6886845d08aa0754200840b0f4a16b409186ec84d739346fc910d111229ac6608f5d04d6213a14dc97b12fa056c495898312f602ac19683eb07ca164c24a898908a6) (ReplayFast.packedGroup 6 0x25ec0c9cf751255056e001801b02b3111c4bd407d84d20e9a001c01b0532008c001897b00fa261c3ac8cb503d200743fe9081109625e42de845708ba3d1c84c830f13e2023c328858b044d01f64bd80030036008c4c1819302b61dec37181e9125625dc02086e713c6420422e907308ae25e41a18401080e224c441888d00fa1c842738dbb089a1e9a03ec8eb0b86056403e818b019e018a0c9c97b0046000c0ad819183d2420476a897882ff1ff4011848f01520fac317891f16cd056e65a80028153166c6bc4045808a2902040c4791ab1000e4c4897b0102056c01181ef00360a644c1817f130e2da42c580a912ee063c33986d1100e43b44bc8cf508ae39346fd8567197e38bc44f88c31dda23dc5208915010e27ac001812e831f1bec38d828904fe121c2c581ef012e047c37491151b7a12340c7897908ae39346fd8cbf2321063e373843f0f7e155c13140a9853202a20bfc97b0046260c040872d16d2127a0b1c4e71b76057640e87a6810302044c4413f8c9213b4306408192f6006c011813f010102a6175896e8123252c259408192560a64048877b03d21174504830f0baa2dbc6c08dfb13e2023c04086510c9a063c0c58571015205746208620828f06dc4f8413f92f6008c00d8983125613cc048c2af0ef5006e4a880230036024408ecf4312f503fe3fe89870eb23ac4425811d1969006e4bd8091068a008c59b8983012209244bd801b00461bac00e87fd0c0245ec4c3884b12563bd4845877e8123006c048897d0ffa25ec0118cb501fe261c3ac8eb1109604762fe8013802612ca07fc02301fb0d4c59b40f39c262c12048c51d012103be3c780fe8157012487e84268143162c0f786eb02b60124727812d01de03cc12588a08037254400d898881371fcc2878fc0803725ec01189831d1e006c87689791bde39347768dfb19760654520401b8baa07a45048df91a6611746f78eed067e29040d78c190316006c22440998ce219cc37687f8812325ec00e8022809b00744bd4023930602ac011802d012202644c3804d1d720fb44bc811f0e5e02840e891710232118c2348c6b013625dc020897f07022b0407b86d9047e09a407e40a181320244011802d015602848cc811d08d6297c1b1862d0f261ec463886ec823b02ac01180a10ffa013408f85f301220264070816d07da25e4200842c814302ac01180a11305038605184d90821028601689871d721cbc655867712f9013604c8023005a02ac495802f042a01342ca91990be619bc268866907ca043427e404d81560264011892b005e02444c18cef005a261c10a804d18d611ac52f862d0f621bb44be833312fd013601180ab012202644958215005e32ac21c843708c206443c283eb07ca164c5dd804d0862462c07584b30016051c14b878e80ef00bc10a810d0cbe194c03b4099804600b40558eb9013204fc49540998156008c04c80a30c5a16ac048821508220c9c03c80a1023a02ac011802d1306038475c413787763a441dc411d8b2a058a04dc7910521026604c80ab004600b409f8eb8813302ac011809b18d60244016892b042a11ac08e8595233217cc04c866f09a213f208ec0ab0122026c011892b042a11ac19b89831d7204dc4bb8193185a254204dc983004602ac1f689791d7202440168401086a10e40ce846300f63eec677809b12a225dc4c38f191501026e495809b0f0a0f942c9843123161db44bb84b30f1e048c4a8409b925605fc2ca85f30a1219bc08e809b029d05fe4a88eb9005a175c4be4137804600b4055836f130603864be85d712a10246011802d0156260c09b898707960f14495817f19560fb422f846712f231ac07091990be63eec6778977008225fc89380910c161e4c78e871516a90246397809081c302ac011845f18d60fb44c18137195625e41e5892b078a086c24b8cef043a25dc4bf897d0702105c07b850119e625040704137804600b40558137078e24ac0bf813f930625446428986826f0b1c63583d1004602ac0bf8983027e1bb409b8976827f0b1c011817f0f4a06440168595233217cc09f87150ec506464c18023015632ac0168fbb12fa25fc2298d87089505fe0118eb9015504de2298af1165903f67ca812c80ef085c5228f1d0c52136c0354023931203f405589830322008c1e2811908220da41bb8313130d008e0c880fd0156260c011898706ee073c09b819b08d601dc3c387930cba05fc1bb87c90f260f041fa413781fa008c4c3819101560a6c6358137053a1e4a09bc0ab09aa201c1e5860b026d0a764c187c312fd0a6e1e58040839f0ddc26a829d033646c403a878705361e4c49981ce853b0f2c02083cb09aa073c3c987b10eda0fac2638602839f201c30583e5026f25fc24484de8047064407e80ab130604dc0e7872d0dc633bc01185a9062611ac10a9171042e24ac184829b1c822ba4196897712fe17243ed87d9104e23dc1728aff02a61b64460829c86271b8c127c337049d008e0e7872d0dc60f2c2d4892b17322ba44448aeb123201044bb87db0fb2008c1228877019203bc71280b6849f297c31687930eda258a0e7d1b3039d064618981910156067410b80fd0872297c217832f09ee1bf478e875522b2093a197c0ab085e260c09b8986832302ac217831307fe02ac0ce8439085e260c0c8837d130d0c4e055842f1306)) (q (ReplayFast.packedGroup 6 0x2624001814912f6017c040897d07da25e4054892b059e41d44bf40a980be02044be85f3000608542ca83ed0cd2026e10189788103029c4c1872f0cee32aa02fc0a700061e747dd880513061cbc2c384e71552271c2c183110f4e25443b68771010225f43fe80b712ee00bc14490ff2356026c4bc8ca1019612d402f84710c02127405485451135032e5208e3d195502de05380030f3a3eec27389830e5e20143d387710622271c554858700fe25fc065892b0372226c449887f093a128c238847718a2369c5208bbf0c9e19242d385a5024e04943f180b71a4d032e040897d0a1e260c053872f00062aa440f87fd09ce160c4a8879d1f761e9c4e38587165a04dc8458e391c7a017c3438ddb0e1625e2040c0a700061e747dd84e713061cbc3d387710b06271c2c38beb01c602042398f05048a093447289f9094a221c065804a82af029c00189830cea149a081c003016b05244bd40b3902233ac5c140b18bb2138426540a78006260c0538987005a44d2053c003130629d44c18003029225ec4c3898900b21b440cd8805041624ac02081e31c92055c4bb80b112a226ec264803d0e7602d447288a300922c641f6812d014e25e464381028163260c001814912f6262402c880503c6392433983c507da25e441880b100be461c0598779075502ce33988e510fa05843f18899015a02cc094420b9306000c0a4897b130e262402c819b02ae25dc1e380b1230e123c4be81fb9c8625fa0abc00300fe25fc4c1814912f6261c4c480590da22014339819b06d620c45578419070225a46488c1b13662344076906b07b60d643f187110d62182c0ab84ff17fe15947538b708337000c0cd8a75130507c64c18739039f2aec001419b800605244c48cab12f502062e5873b0101054647b8cea829f0fac31787b0804b053c69b40238dda1e2c3b685e30f51000e0a8802500060b740cd8b6f0045053e2d48b6f12f101f62358401033a014c15c807d029d070637686850f1e1b0a0cdc989004a3ae40014187880228bc0ce415580b2261a0a8c003004a34da09bc591076e3a340ff815114be25947fb402593060094001813702aa3a3c4c4415580b2152a09bc1370046260c0e78137004a1bb40018023130601644c38fbb0e5e0554020892b03c6058a0aac059130e1cbc4a886ed005e0fb44bb8cef12f20e044e3858709ce058c3d3831103ae1db444187a5123a10043c1839f106605520c0c141130d05fe0fd820a828335540904137830e26244c18739000646cc034410d8e360c941ff40999e32344a02ec00901ca2442012c0030046260c012809880b710947b48892804b201c4c186d1021a19cc0018023004a0a6412480411256433c4c389bb14a21c7c39d87291956078c01e805b12ee16ac3b687550d6a09bc02e897d0a4a2a3202ec5cf01a2148c47a405b84922b82012c00313061b440868673004632ac020892b03c600944c3872f09ce017c0b189c70f5e0fac463897e804b000c4c18023021a32ac4a883771256078c02088070da200943738435078a16ac051846b0eda1d540e083b1026e0ee431780ed096604a4292821a804b008c0868983000632ac495897700ba40f439d871f03c62c844be8525004a016c12287aa80bb000c81e80031306008c0868cab008224ac40386d10ce61a4c5608245049a25dc6a3805d12fa14940f1805f00b6212477a851102fd016e3fe83811d62212c25985bd0e0a456c8be86ad0316016c2df41358f8a3ac41fd405d83c6173c0f880d108f20b4402e8b5900b60b241c4410d8006008c4c1810d0133262404c82f9024346cc4bc410d93061b440018023021a1e7439786ff09ce433c5608951165a08fc3d7833705760b0c134805322160674090897e821b000c0118983021a0a643808987033625dc7908a05000a25f438f85250765043600189830da219cc2278023130e32ac2c3895114a600bc1bb8977016225f4292818112fe12244a1810d04ca1fbc0a08a1b15de01e43c387930cfa1214008813504d20ad20a0c003005e098a086c0030a4a0ddc01180e500d612140868a1b15de11ac12584fb00f205045b587871f4d04363fe8377005e067421b846300a604342d982c10a6646b20c0c0030a4a1ff424783eb0b223cdc6bb824b04ca0ab43898849033a12cc06e80e50a6614b400781810d120fac7f587f884cb000c1bb83cb005e092c131c439033a10dc2318053122200240068265052e0ae2125ca1b15de1f043d2422786ce11aa10ec19b130d085e3c3818e839f02644c4419b86b6063e1e384350dce3fdc31a849100f1061e655800280fb03b403e412187d6261c00183cb130619cc3d287b10eda18cc3088a5f04d204820c0c02f04220432041c3eb06ea297c0ce80828163173c058415b83020f7a04cc739206d000e001897a810718cc3d8401b95560b02001c0990006006c0118983168a261c0418447031d020e01189830132000c4c386090802020c18f409992f6008c04c89830006056c4c38fbb1b5d056e49581ef08ae10040c3831e813325ec0ad8003003602644c3877b1ef20b1204cc15b004600743fe86012116006c83e884b0e3e1d5c3a38e7708da1214004800b096614443bd8983072e0e5404c89d50d25056e001801b0046260c0cd898712f6056c0c7c989125607bc5ad8187031d066e001802302b6) (q (ReplayFast.packedGroup 6 0x261c33f874301f225dc01386ed0e360a8c3608fe10f6a12343a2862f0965009e00189870cfe1d0c07c8027041e00dc4a8816b056100de00182d30b1e00dc3344027800619fc3a1807f115a25444bf89790a1e207c00187ff15be242c3fc40178bc2000a003c68b0007005c0138003000e39540a4403f805e0f1c2c8810f04422f4c6cd401f8b2238e47f9800e802f25ec02f8eb91312009c0018e55000f01b40018017015201b401f809b0142026c0038397062a01b401f8983003e026c3938003104a009c00383971256162c0f78e7f010e192c62e8650810f260c01380030b1607bc39b87270b82239467a8d7f1dd62294043856d1de5007e04d806d007e007c050c0031306009c69e8def1afe3baa00fc09b000e0e5c18a80270136000c4958983100a01b401f8d2d0e5a261c39b87270e3e017c4a88979128a1db42aa84e91bce0fe40768588800f01b40018007002f20dc05a4007804e000c0368983007e005c36880a1000e25ec56585d112ee1b543bc80ac800f02844c180170da219cc001806d007e2094013800712fa026c00f892b12a204942c88acb1b822bf200fc0170142026c036803f000620145658977081e007c3bc8554815b000c1908027081e30742538c508143000c036803f13061cdc3938017104a009c402809b12ee103c8358e7f11ee116422b409b80da25ea00bc00300da00fc01388051306001c4be809b0dd625ec00b8acb19d23d9c050892b12ee103c03f855522e625fc30b863f0c86164422d8afd067e0d4423683568143260c001802712ee103c65880a0802f01b404d897b007e25dc4c187370e4e1cb40018805004e1bac207855520d6352c46788e5101209c418b8385002e2f2a04dc09b015301b40e7803e813701b401f89830e3e1cb44c3806d007e000c402805f12a225143b6897b12ee103c2aa403f800605244d6401f804e17442e089830ce6000c03f88250b162014003887d11ca23dc04d80a90fc60e0c1c2887708ee00fc00f8a50815308f405681288137009c00181ed0c8602ca00fc01f025d010e460889300860d5468040078a3a001c013405784da0332013c05700da009c04d897c814f1db41b0409b8136015c02f85a9045d026e05380578006015c013c09b0a3a017c00189830152009c8768abb172a393439b811301220b648b940278152009c04d8003130625ec55d832d0e4e34f48868df91306000c5208b53212d03066788cb7148102a6081809b813602a402f81150b2a08541cb83c7130e110c20580c08137000c05389771772017c08a8595042a000c33485a90135045603680a9014e24ac013898300061634412898702660324067811512f237e4539832d1c9a27e40c18243070e0f7c11284268267009c0248543160633c40e881a700be0dc401389830dd6000c2d48abb12f206f438f87270e6e37e43e48a4109ba062434884a482630d5447e40fb81f60962095c0dd020e094a093c07500cd045602f85a88153260c08a80a6804f009c0018983015239e40a440a98152009c4c181159cf2000a013c02712a103065d68145033d01b602f8d36808b20145ca8a2d0971009e0368027130e0ce402280c1022a000c41281258ef625fc20781ca8183030408ac00323721dea060c003100a123c5dc80c10c1639845c140c18a1e165479b8bff0fca04c2036c027072e01b43bd897a808b01b44bd402780da0ce401380031256017c022897b12ee103c59490ec808b25e44bb80af12f5009e001806d1256163419c880500be261c6e480450df60a24013848d202643343fa876d0aaa1004092904701da03041f390ed06022e5415e803b1f5204aa013c05f0df637242c7828900062014412805f12f634b44bc894d004d0116495851d008a25fc4c186d100062014339858d104a25ec244865b0ef2045425c883e808b000c402848f104a163c4118a391e6603b4305869b17063c043bc8125000624ac2c6805f130625ec20990ed03c20cb40968df900890496001811392f210244bd40279772009c0078113218a0fe4471411583c2000c4c186d108ae0cb46fc845d1bce023c8944091a0de25ea036c987067201b41e5805f005e000c6e4821508d610045ae8595104a20fc2de88e30cd101b619c89871256000c4c1858d00be3724412851d01220f140938d37065a20f46fc8e4d0e3e23dc480811512fe12248858549038e1db418d885300da2f5208ac48f000620142c7850f1046156408a860b0d3621643b68401026502464bb858d0006201428e8091024a25fc07b84890a9215444298972824b000c02f82cf05b9024602f8003012225fc83a82dc81231bec02f80030b1e0b3c092897913da0242099c3650cba11aa093cdc90df60a040ba8305073504962f884f121c102de2608f091c59001e0038d3f0005001e0018007015325ec053c9891d72017e0f8805e8103306c64e827c80bf029c4c1805f22f6254202fc003029225ec4c4805f014e1e747dd880513061cbc040897d0be61ff41f68979106202a44bb802f078a32ac0ab8c9d016e25fc367828921fe0494122824d024e1a4c3388fc10eda1ea43d3869b069e438a093c46d08e21a3c6b787e306fe04ca092c003014e260c367879d1f761cbc34c869508e219c47e0876d0f521a6c1a78bd4816f029c00189830b1e305c287870f051214e459580e88153) (ReplayFast.packedGroup 6 0x261c08385950ed205cc2208fb51075041e00187330ffe015c081c10312a100ae00187ff007e0f1c0838595042a04ac015800f051a3afc4bc81091aaa261a084c0030cfe1bdc07c816b1395041e00187ff007e015c4a890ff000625fc30988250cfe123434d876d0d821bcc37b8986819f000c3ff83c700ae26242d48979020e033c2ca82150822437c3d0410780061ffc01f80c10b5225e41e3898921fe19fc0678595042a04ac015848d001e095c1c6828d05160bec3cb86ca819f20ac5b68d368183000c87f867f0ffe1bdc07c84bd091a26e47ec8d6d15ae03740838a4d0b7212ca021c0030ffe015c4a880cf130e1bc402180c1069235544b1840d12f103060018043086a24ac3ff8057019e261c4a8867f0b5225e406084410ed212cc7da88ab021222c425a8921018e143411f854313ea37e462681d30e4634e2084c0030c3a19fc3ff89f50e3e26e448b40c1800624ac87f867f16de17b423680c1020a031c28685b71605041600187ff0841030600187ff065617fc45884b308ea2482021c00312561ffc02b80cf130e254437890ff0cfe209402183491aaa258c4bc876d07160bc4134806d1f81010e001880512561ffc02b8041019e261c4a886f1072e01242d489791a6e327453989f51bf2177439180c111ee06140218c87025903be00187ff0a223eaa067c0030ffe015c87f80370e3610d43d2403780061bdc33f80f90f3a0104495895121fe1ffc41288050142012437a82f104d2299436386c30966121c246876d0b3a14447d58d210942151442b8979083a12dc01b8cb88143000c37b8041125619fc3ff84bd150a2a0c11f80490dea11b421384a104d22c3a02bc003078a1982011c0231311009e1a9845d03aa32ec2614023804e24ac4bb802312f62d6c02b80a1015e25e40cc89871bc243b2050cb5b0dda25ec4bb8587015e25e405080a9130e263487640a980061bb433f87ff0dee12f438d8a8501f20c8c36140a18006161c3ff82991172017c4c34057a37225ea011c05701de033c05489510142261c39986f113ea008c4bc40a98006165433f87ff0df22b7c1e584d50152095471c8ddd10be1c2411684b305560702067c0cf12a20284379898682070d241ce40cf819e17540818b99130d040e376871b0f160ffa067c0030df21bb433f80cf091a1b0438d818081df015c6778977104a03bc2ca821502062aec39e87330e562e546fc85bd238e4052081c0030b2a1ffc84582d310ce20ec42f88650fde11fc259848d02061bdc56b41039cce261a077ce55000601fc4bf87ff17722192067c0030b220f2c845820703fe052c4ee8a5f02120a1c7c340578006015c0128595042a033c08187f7158e242c4bc89f514e61c7c2de86570cd238e41e0825701dd040e00186ed0cfe1ffc04a88b1137203bc12b8ddd0ff103be001867f0ffe1aa44878fb50ec21afc0d040cf80061be412d836907960b0c0e6846a816706942594057800625dc41280b312a2033c2ca8103130e107c69b810501de0dfc3fb8ac7121625e455d841918361cc43918056820b000c2ca87ff04ae097c71c8ddd177214f2077c00312ee02cc0818d37130e165433f87ff01de217c71c86a105b903be001897712a2107c412867f0ffe22c43548fb50e0a16a44bc8abb0702106460d873100ad033e001867f0ffe01fc4bf850f0b222b1c102897912164102059c0030cfe1ffc37c8adf04b626041b483cb11622bdc16182870506014c7fb80791c72003c082814b075e16444ba4027804e262204ac0030ffe0f042f28511012902a6001867f0ffe02ca013c027000619fc3ff897b12ee2d6c04b80af12f202a437687f90a26144422888b1016b003c07788ab096502a64bd91b912ed016e001867f0ffe1be456f81671302253400786ed213a22c201bc003107a387438f873d11a62a0c46e846d2019009e0138003023e113c3ff89770b1a33bc01b8111130e1bc405480b50092026c02d897f02da3d4c08a405b809203dc4108eff0da604b406781d300b5045600180490b1a25dc08f87ff0a3a10a4434816d0236121c07685e5095a09ec36988b101de25e205ac049024a25fc05a8f53022904960a98b94822b000c3ff858f0a1e0b3c40f80b5045a25e42f284b31b3a07f4485411192ee0a640508e5500922e542de8153016a25fa081c0030dee12f41b881110f8900de08f829907a200dc066c087130d02d600187ff0b1e143c167853912f2242c03640ad8916226c46e81ed120614a204dc2710682307a01bc00312ee19fc37b80f90142026c169820f056e00dc2358abb091a05ac1b3871f236d0286001867f0dee1bb438d82a30d861b043da80751f3212343178fb68137000c33f86f701f21ffc03f897f0a1e207c4868979046212cc19590410d6e242c2868f0c804f009c04d80a1015202b2059c6a708fe1b12056c0030dda19fc3ff897712a2163467786f915be21844fa8979085e242c63587b10ff225fc30584ff180502a62ea88e08143000c33f87ff12a21be44308aba8137009c043c1411a6d01b6001867f0ffe410202fc0030ffe25444c089670dde139c32240278006261c3a1802700be1c6c151837b0d661f2c2c684dd1d15017e0018987002e19fc3a180f9104a201472a883f0b7a17742e48abb1c3a1c7c80a80650c1645c4334858f12a205ac52440278006))))) (q (q (q (ReplayFast.packedGroup 6 0x9c087850f0aba067c6b6914104fa12cc130828d01ad005e00b80b3004624ac05690ff012902b600b80b3004624ac87f80e7015a042409b80c2815b005c05980231256039c16b8027049a0c0c189895112f6261c23680ad1b15039e05482d702aa25442d58349017b1db46c840b3802e008c87f892b015202cc8cc8109026e02f4061c4b30a220a7404b897a817b02f438f802d05da201487f8397089e079c0b5816d069214440248d8d053a09041bf8c910362307c0988f568167005c01190ff0152093405980bd0e3e20140b5816d06921bc42ce80ef12f232746508c5a817b0b5c4a840b3802e24ac05482d7004e02cc08e8950816724ac126805912a20c4c4c3846d1b1a02b611f80b48153009c0548189071a0a3412b82fb141642c2054c24d058a0ad487f8ddd001e0e3c14e409b819e039c0824017802e008c04d892b0dda0256126919902da0f0404a87b116ce025c1f081c5018625ec0b88caa813724ac054879d0136161c013824d09ce1bbc056895112da0882056c6ed004e093412e8153026604946ee800f053a242c05e824305ce02b416f826702d902b61268eb1016502a6181898681370b1416180a9049a161c4c382b5004e25dc4a8831309ce012457d846d1a4a026c05681970a8a20846ee859b1b7104ce12e824d0265005e01181b9002e08cc495897705d2097412f42e9805a261c4bf907512a2079c1a48a3a846717cc01383790466066409b919884bf12344bf8b3520ea1392119c5110b1e0ba20dcc0230372097c00b8977125601fc013824d046641044bf4233934e08cc130904b0066060436485bd0c0223844c3425f8372008c12f8017004e0934110c2ed0626261c4a8846d0692139c61c80b4837306e44bb807f024a093412e8153004e003c4bf881f20820e4c48689788373008c110802704ba0934060825f130e161c4bb807f0dde139c4bf881f05bd005e1629199062e08fc49582c312ee254403f897f103e06e400b84272186261c18683551ef90c5e1629199049a0b1401380b504be0b0c236831392a224ac2f6898686231bd402484a082cb3774013832b109a003c2cd81650c5e16ea184c4e70dde0b7a176c6ef130d04ce12982df0265068e11790e10cd213dc17640038346000a182c52b00050c0e3e98002860343bc001416782ce000a07cc0f9000508b6116800285f320bc00142bf857e000a179cf0d0005035e06b800280ab015400142eb929e000a16fc64500050b664c8800285af17d40014007800e2202168c66500050b3e3a980028593198c001428b8516000a12dc25b00050b1e2548002858b29bc00142c3917a000a160c32900050ad64dc8002856315ec001425784ae000a156c00710e10aae1f4800285470f5c001429f8d6e000a05fc0bf00050a7618180028537001c1ae4291a03e000a140c00722cd09f67db800284f7001c5e34271a18e000a136ce7d0005099687c800284c74514001425f8a06000a12ec6f900050966519800284ab3b0400142539622000a126c67f0005092e715800284932b3c001424585e6000a121c535000508f65088002846323e4001422f8dee000a112cbe90005088644e8002841738a400142039162000a0ffc0071a1507f628f8002809f013c00141f19faa000a0e9c0071449073e46b8002839b0a7c00141c19dee000a0ded1070005069e85f8002834b2a740014197832e000a0cfcac70005066e7c7800283333ed400141899156000a0c2ce530005060e3b5800283033334001417599be000a0b6cc77000505ae0038cd282c32fec00141579716000a0a9cadf0005052e3ca800282931d1400141458e9a000a09bc74b000504ce3538002825f1a74001412b8d3e000a092c2550005046e12e8002822b001c3a04111800e11f2084c75d0005041e23f8002819f120400140c18d46000a05ac6a900050286355800280bf1a0c00140438d02000a01bc4bd000500d63a8800280571fec00140278ffe000a011c0230a3a2624015897b006e00d44a880270086017c3c4898680bf000c87f867f0ffe1bdc38d8d3b0d821b0c71c848d0a1e043c2c88ac7029a0ea48204043800625ec01a895121fe19fc3ff851d0f12261c37b80f91a5a25e407782310965009e0018023005625ec4c48037006a254433f87ff0086017c4c38f1b00da16540508979004e27d430e88670e3e287c8838625001e1e3c16b40a1800643fc33f87ff071603bc3fc88b10a2626e405a406d930e1bd44bd89891f961db41928b9b12f21cc4391843a80bf000c33f87ff097a03044dc8d6d2081010e001897b006e00d44a890ff0cfe1ffc02189871e3642444bc80ef116226e402d85951772287c0078257051a22ac16f84b280b720144128851073a161c7e5872311b61ddc47b84591981010e00187ff150a030412b8bb903b100de001897b0a3a24ac04b8043006e016c4c387890bea254202dc00321fe19fc3ff86f70e361b04820848c806f000c021897b1256025c33f8e67130e01b401b848d2025010e001897b008224ac04b90ff0cfe1ffc0218017130e016c04a88b10dde26044a88f1b077e012411f82a50d5209a42368fb509421e3c8c0405b92f6010400b89871256330c02f40178142005a021c97b125634b44bc805b12a200dc4c38b3321d900ae0018989004643fc3ff80570086033c01584350a0e) (ReplayFast.packedGroup 6 0x2ae3b48441041e005c4a884b30bf246cc0fa409d8282005c3c0897b012a01fc8d9820f100a005c4c48825013a030a045c805218602ac0458ca51945030e4a88bb903e902c603880998512097412a805700520f1424687eb17be098c04c409d878a0aaa04cc1851cad02068b88593034501fe03f80c30102042404c809d028610040588951186e25ea058c02b058a04bc4e440a9805a261c08486ed12a225ec535840101610276054825d0586005c016898712fa0424015824d039a1c7c4bd80f902da475c37785e7078223fc612409980fe030c04083ed12ee04240a1819d00f61004016809d05da32ac75c8cef002e25f4229895112f20d241c08099186a24ac68a80fa821300ac084918881f725e404e8951160e0e040a18401033a0e841cf807b01f609a44bf81a10f0a12ca04cc6f101310276376802b002e093412e82430286067404e81cd026e12cc2f383c108be013c00785191f360a720a1c6ed01631ec4220826a8103005c03f80c3005a02045ab409d824a060a040c07f018602c400b808112ee00b4655897d07da261c4bc8951186a0272040c07f0186005c677802b049a0974121808107da07344bb8979028610640b68785091a0bfc474408180fe030c0588cef125625dc00b8cab04361634016898704ba090c126802b039a1c7c14c8f5507da25e43778ae708320d6404041438bce05b2058c02d002e3ae45ab409d8832027411a846f0e6a02c2099c3cb06ee0b3c8d8826d09dd030e061807f12ee26240a1815512f6378409941558266005c4be85db1a9a25e45cc85a88287030c0a0c989002e341c4be412f849a1e3c0a2812e8187030c4bb8989028225ec5ad82ae828301fc69b81410267261c081c22f020504be11b81a082071bb4126871b0d5d03e6386897a81cf05044c440c38186035e00b915112f5030e8d9801712fa25dc4c48979220234da05dc0cd131102ce2d88604810b120c13081a480ff005c026807f010a005c4be8cab0b9e01644c3857d1d721bb405989510692139c6c8881d0c9102ce00b897d00b2261c2be802b0dda093412e82431956173c0e686ef09ce1c7c0ae8648810b01fc04280b281531bb43c880c2810b021469b85a9152a25e2042c57d0dda26242e68cd912f210bc28389870e661bbc27387a7089a192203fc017009a021403f8977016602a4162871f020605aa054c57d00b2261c12e802b049a26140b6881f0a2a1bbc273890d053a04cc4bc811b121501fe0428977017602cc02c82ed00fe15f44c3895101c6139c20f8eb9069202a205dc25d005609241268157001e25dc4c2824d103e145c486829d072625e2059c01712f902160428017009902a63d687af0ee21cd447288eb11ee23742458b6514fa224c3138dba810b2614054897712f2021430789b2815346d44c4408592f22624412801712fa17342be8977103e1514402824d18362d8c486892311a21b34117831b0e0e261c4288084812b005c83b407192fa24ac035cb2f12a1008e2d48130802f008c035807105f201ac0548017012a02cc4c382d705da25ec4a8803f09ce29ac660831d184a3d043928cda8167039c0114017804601ac03890ff016616f430083050302005c4c38f7312f500fe4bd8fcb12a1005e035802300e243fc0598305030216f400b8027007e261c854897e8167008c0358071004e05b44254071a1fe005c01385110bd642c414e838f025e003a035c023002e009c12680d70dda01ac2ca82f9015a0f04059820101760822035c0d700460c0c05480f900d625ec4b582ed130e3dac22e845503ba139c5cd87ad0e4a0c74038412f81ca0bca07cc0d7004603e424686ed049a0974360878f025e06641258109096504be06b86ed0046093412e815301f2123411e82831bba0a741818987002e003c2c385730612065a07cc017004603bc12685910a1e067c013904100d602a4485817a81df009c300886481af008c06b802d00d603bc24680f9130e25ec4bb8951081e29aa07cc0170be616540de802d0a12009c126825d01f205b412982492096082a07cc25d002e165401384b110be003c1488283024a03e2077c017004617cc0548027049a410443281d9072205ea06bc9850046035c0a1406b8046005c077806b0b2a085403cc0ad05f101ae077812f00d6008c02c80a9004e09340aa895105da123427383490f5e1c7c4258eb10ec227fa035c0230dda01640548017049a09740a98cab091a090c363806b0d8213e41988a450f1e067403c84b30c621ec20cbc0a90046009c126884b1d6217f4259878f08822c2c38e412f802e1644287819f004603bc37680a9004e05542c384e70dde04bc4a883490f5e364438f876d10961e643da412f80b20974655824300d613e4522819d029e110425940ef80460164227801701de17cc2ca9199042a0be43378073026e0aa4764848d025e01d43cb827f04d215040f340ef930a03bc0a1c0170b22143c098c977040a25e207cc797064e050a077c3ed0045035e00b85910a1e067c06b40a9804602a401180ef060603e4161898712f625dc4a88979080629aa08ec97712f201fc3d9897e81f3420401140ef9d72008a06bc24d103e400a04ac6ed049a1c6c11786c1091a005c2c8809481870a1c12c40b3804e144484e829f033e003a056c3c10bca19a204ac22f049a03e416b90ff002e)) (q (ReplayFast.packedGroup 6 0x74471f820680530004027800700d226244c389770baa2dbc4bc85a91bf638744218aad0e7a23dc48a802912a2048c87a8a128053001c1e5827b06ee00a451387871fed01a6103898700de00a600383cb04f60ddc2358a270eaa08e2000c04f0b0e02ec37380b3000e013c05d86e7086a00042c38989130e24ac36e802912a201248d9897900d220ac395873d1bf620fc17885bd04d209cc0718cd9018e25f4082809b01c1038e2a18c4f03b503862368d6d094a0f0c3238fac80530f1413d837708d600a40bf40bb8b0e013c05d8007131224ac4bb80b307d62db44bf87db0f462d4205dc0010b0e013c4c4897700de001c40389870dba24ac8d9897900d20e046a38dfb1c3a1c7c39e88f705d6240448a84dd0f7214a40f68a41082a09e41cf40018b0e013c00086e71a6e02ce4c4892b16de374c4bc860b0ef900062c3804f1a6e26244c3892b12ee3a2c000803701c501fe01581cd09a6082a027c07f009e02cc00386d7017624ac75c80e101d6254401789768177139c2978caa8167013c03f80bb000e15f4015851d101a123c4c3816b02ea32ac1f682e112f220c429180fb1256042c01783c712a2461c24d8c3512fe21d408788230dca182c2b187f30fee02cc31e8a7b0169042e06d8103879603e207dc52f165e038e26e82eb12a102ee75c807e812b001c1e5898704f60ddc12d81cf006e0aec11482cc80ff4064027c97d009e01fc05d80948197001c61587dd0bdd02ee003848f1c8600bc00389511d6a004a04ac0070b0e01fc027809512b62544071801382d6261c65581750a4a3ac40094095800e0fb4406848f125625e436e8831012a139c75a850f104632746508c8b0c16158c65580ed03c616244f18eb90b46032a04ac007130e09ec0b5817506ee02ec3e28eb1060a1db441183ac809f25f403f804f000e0f1c2478e43000e461c4bf404f809e025403f40df818e2f3205bc02701bd02560038989125601044a8895b104a012404a82f104e62e542de80b708da03ec063810481f7001c2e885c1104a203462785431cde1c5a05bc00700920c4425286b10c821a6a04ac9891256010469b8007091e374c0f180950c1604b428788231e69027602f82570181013e04e804f12f9027603f802f0b0e001c4c4892b09ce2aa4745809c809f01fc003827b078a261c1bb8231101a123c4c4918712fe02dc007804f02a61fd414740f9800e261c13d803502ea0ddc3e684cf13d103ae003880d0ee613a42738aa90f5a44fc39a8725069e05446d4407f81d6036c075897d12ee261407c807f207903e6287898704f60fb40ba80bb0a6204c2075c989104a2db44bb88ad024100ce01980ea81c73ae4070c0070ee602f206dc3ed00b1035e66b89a081a30fb44bb80070ee6181a061c21b1a0625da05ec4e706921eb205dc0350a4a082c7588056816304641e280e0802f085401783c7086a05cc3738769082216a41af836f0f4239a400b40ab8b520162044c00712a202244bb40a9800e176c4128bf719162b2c0db87230e6203442c28c5f134502662ed8a73125625e462f842f016102566e9897f0c16184c051408586921b82040c60b037d01fe73a800680e7001c21a83c7005e089c0c74071853201be8d9805880cb001c4bb892b048e2542030c6e705450166003897714b6254202bc0430965005e0bb801680ab043c2c98e5c802f042c0bc400780c201fc02b8055000e005c4bd801d22a202a2003c07f00ae0184032801700aa01641f68eb900e2042410a82ed078e25e400385ab0f1e01ba003c01712fa1604229805512a20d24084802b21fe09344028831186a01cc29180851096179c2598705010225fc2808ba30a4211b405a823f134e146c14e837f0fc6001c115815b05e902161a4871f02da0b1c3d7859d0ee213840fb8e0f05ed020602a8017021e164c5e98e5d010901ce64e802b0b7a17642e3884b0e3e05b41638ae700e61dc46ed897f17aa321c55b407185da25f44a8898712f20d2403880bd0b5501c62e7857d01c6119202bc0170f0225ec03f80611256005c015839700ae01940408071086a1104051860b012a1da408484b2812b163480e8f5880e3016417680170b1a086c4be807107da2544678845312f20d240248d4514aa307c6828f5681033ae4030406f8ed212ca032ccab00c301fc04c8065010201bc02a801712fa0e5c4c4897b12a2176c0308103130e3c6c378858108ba29ac5d0883f03ca07544158aed063a0c643d68499183d01be040807f0132019400b897d131225ec0308103130e015400b806102063c6c4a8811f072e1bc422a8cc11bc6312c1f781a910e612ac45788c500de07ca040c0d700cb026403f8065012a00bc4c489510dea02040b9810d1662261a04ac14100c9020600b837280cb01fc03280bb086a43fc2834065900a0264103807f078e00bc00b90ff12fa26244a888250dea160404a8065130e347c040897f1a6e0d244b18d550e662b9c1ee877712f22f545db8a888103043c2c98bd301b50196402801712fa209487f824d0f3a08bc69b83e315762e546258e1d202a1c7c2de860b073601948e0866b01021eec8bc409d8e6634da04cc0170376262404e809900fe10d400b897d1256176c10d80ab174602c6635897e8157005c058807e813301fc04e8099086a2544055843521fe34dc3798507130d) (q (ReplayFast.packedGroup 6 0x137c6cf802f880218aa014c007091e10a41f283eb18d625f410d877d0802176c02f89790702135a012c00712a202c44bb86dd0242008c4bf8e07091203dc893897d1b3e1004169876d0071008e1f28c6b0cda067425984f70419002e000800a8033000400c8023004a001c19c8299091e262404483ed078e25e4418800702d2322c4bf860b227500960038023003200040128085004a0a6404483c71a6e001c0b4804a804b001c0128825042a1b7c14c8807130e00a455d8df91c3a2e5439e88f70b7a176c4be8595056e19a43058859005e25dc1e38552805f001c13a8ceb068e011c1524029800e209403883c715761c7c5ca85bd005225fc0e586bd080209a427a4029800e0f1c10a848f0b26208c02a8029021e409c5928dc32292120c31e87e9016900960038825100e261c1b88025009e19aa012c2990155008e00380190dbe0a640008023004a1e743b9870314c20d243d4871f131200ac8cc884b00fe04242f38056804b000419c4023800e00644128023004a322c30c861b000e151449986df100e24ac2448dcf1a42339c36d889309c223da012c0070046151449980190dbe209440380011256261c24480491a420c4426e84b7004a0bc45ca826f222600bc5258e1d13f223dc01e88ef011900be00380230a8a24cc00c8807091224ac0008d2109ba00945ca91130b7a083c33785990a3a447a012c007006e0dc469b87c918be1db42a44023800e006414c86df104a00bc645860b1cf610043ce87030afe20dc000848f089e25fc020892b004a0224411802305de083c4be91b312f207d420d85bd0bf211140698c470086051415681cd0fd6022a027c037080210cc5d6885709ee029a017c00700321b7c412800112fe01044958049005e0bc45ca826904ea09cc13785bd12ee013c30f805300ca0744107803d0a8604b40648abe80cb001c36f8ad1004e291a029c4011046113c1ea838b08460f0c0768eff2365013e003827512ee208c2de8825100e123c42b88590d62182c69082ef09ba25f40788f1c805f001c00080190532123c05588231a6e0b740038825100e341c53989f51bf225f41408a2b05dd006600c8053009e25440178007131225dc1f68979106210640e5404f8002006402980651cce013a032c987000e00b44a88989165a0ddc41291b10802072a027ceb900ca001c4a8804f131101962ba806480a7014c033801880a700644c38951000209ec02980070a8a24cc403892b12ee1224703897309be214c2a44067800e1dcc2a2893312a224ac76380f712ee0f140b44065800e261c4a886dd0017002c69b404b800e20943b988070aaa322c6fc8de31eba012a02fc1df1a3101762c685811261014e1648007018a05241cd404b836e3342005c00706e200dc13d81cf03fa096c3e282cf08da137427b84a50076052c15e83c5142a0cc414b83070016019a00cc00112a225fc00c804b00a6017401780d11cce262202ec0070ee61b744bf8001008224ac01283ed12f220c402e897d04362fdc34d81b70b46331465680d7147d0176015858f0be6466428785390a7a05b416580e8804b00944c44053800e0004025897f0032254475c89890046013e73d802f12ee106416e4023800e000475c8989104a123c4958c8b0152182c4be858f0a1e3ccc011404b92fe00646558989004a34da014c02705a62192012c0070e6620943708bf719162b2c19e834f036e167c44190e48033001c4a8848f130e09ec0168989104a00640128133107e16f42ed897d004e163c287870f157614e4074871f01722924040855a804b083c012897d005a2624014897705922aec38f839a805300b44c4910102410096013858f0a1e0b4c29c8669016e188c02f801f824a09f200cc00712a2261c1bb802d04f6123c01b81cf0582096c524846d0eda34dc00c8b2d005e46c404a8239004e0b6200cc989104a0104495869b0c160bbc4be821b2349004e2e185d314810006000804f0032004c75c85ab0eda007c01780070dae02f44a8401f8032013c00980010b0e32ac49581e30dce10d43d8860b1b75006600980db000e013c0098001195600941f689790796047c273858712ee0a6475c86d7100e1e742d1913f005210e40ce843700f6014c108801f12fe2ce42cb856f1b96122428e8019170a012c14d888513c6075c448401f800e25dc1f68979070232ac01583eb003e25f42e786490c161ed41d18c71095e12c4401401f94be0f2c4bb805d0b22007c092807c8053001c27385871956201c014897f0ade372c2448019170a019414d85cf0a46241a032c00709ce161c36b91d913c607243d7402987d6020c3d8846b0c160cd2012c0070b0e25dc01586d7125623840f185bd10f2212c4bf871f07d6058a009c001131200946aa8dff02410006003804f00ca0004017821c8003261c003800102ea16f402783ed00ca040c4ad811f100e32ac75c897712f225442c38381002625f424d8c350a4600a2032c001009e32ac4c3817500ca24ac2d580a30eaa16bc0ba8035096617f4267897d05d601aa032c0011d72261c495806900ca2544009897c80d300040ba804f006a32ac13d837701f20bac3e2845f099e1d5409a84b30186053c4bf402990ea228c0038bab000e09d40808e1f0912182c40b86b88003013c0008029000e10d40178989130e161c03982170f26) (ReplayFast.packedGroup 6 0xb040cd81f0804b006400f802396d224aa00fc92b000e201c65a8989003e002c014848f085214744bf86dd0912008c67384b921da0a12011c001000e32d44c4801f0016123c214897f09121b7400c8029130e005c4a883d300420124690831105c60db425b89791a5632fc4764017800e000436e8025079e005a00fc92b003207bc2c5801f001636ec305802312ee1b9c2628a0c80470abc00c401f925600044c380190016025c2c581ef003e25441e98049025a03b401086e71e8a0ef2010d0ed00b1007e01b8027001609ec12d81cf0382027406781990a1a0592005c00b1256007c01089870cb20062010c00b130e001c00f892b003207846498dad12f242044c484c3082639ea00fc0010376001c0058987003e24ac28e8019192621ac4bc401f800e000465a8989104a002c4c38bf721da044a005c001037624ac00f8989005a00640f7800b12a22cfc65a8c8112b9002e003892b003e2624016858b003207bc01a800b0f3a203413d8021004625fc309864f1f0213746bf845d066e0d2c609876d034d008e495858b0042025c0f78027072e1514411850f0c760a8c3fc8c81145a18244bc833b0696104c0b781f100ae02842fe811b020a003c06380a51de204a2010ccb502ce0fc200fc001000e002c3ce892b101a2094011848f0b1a1b7400f83d300322ee473f8951009200cc4bf8489038e218c690861b096e23b4672835103d6419c01082a71a0a2cfc1564033804e208c0d680df0e1d007e003892b0046163440686dd104a1474005802500322ee473f8e1d107a1cf400f897f091201141a58bd501e9007e003879d04f6123c01388230a1e2a642c781c30a72188c0078301003d0096003879d04f61b742478027006e073c160825b1b92027423680cf0182003c33881c312fe218c85a88cc804700044958023003207bc5b490ed0121008e55880188023001c3ce827b004e00dc0fe81cf04b6372408382d90f8a13ec03a879a801700040dd800b131200b4495801912ee103c506400b800e24ac005858d0dba0044011897f091200644bb840f12e5008e00388250b1e00644bb8acd12a2103c30585c48023001c000892b0dba20dc1e7801112fe2d6c00bc007039e052c236803b10c50046000800b106e2d6c003850f0b1e08b43ce827b091e009c01b82c104b6030408b885f00ad002e00083cf0022002c00b8019800225ea00bc0071256256c2c5882503de25dc5668951222a048c2538779154d0046000883716b5002e003879d04f607f40e78dc9099a27a2001cda1000d000600080190016000c011821500e620dc00b80cc8007000400c8003000e25dc4a8827502461db4218804a8007000400c800b002200943ce898903a6298400180468037165403c4003800e32ac1f683cb0006085421c819d086e1184019801b00ee212c0b68c7102560f043da82b90fde0a5c2dd800d02e1011e003810907961e7410a8aef18d611ac27e897f14be0d8c2ba862d0f261ec41118f1d18e21fb42ca85bd00fe25f4159850116f60582019c0070212123c21483e507d6164c4ee809f0746157c0198537034900960128047009e26640168996809f001c13a81230eda00bc21889c5005a270a023c987005a257a008c001001600640084025842a09ec1e58987004a2e42008c00712ee0044023895100b209d4091842f0eda31ac025c02f12fd011e41b804701ce012c21783fe8097001c1e586dd042a093c2354047800e25dc4038d3706d2096c2d4897907020f2c10a807d1a9a16544be4011800e25dc4c3801112a209d4002802f12fe0f942c982130f2500be00386dd100e12242ba89bf07320e7c46684010fba18e43c94011842a0a6413d8377004a024a005c01900160044011c00700021da44c481d3005a04240b680b100ae466438181cc8023001c01780230002002c4958019100e26241f6897712f20e040088951160e357a01cc401102d0046003897707da25e41c081090f3a00a4403848f007210040c383a116a20044076897f10d20f941f584830ac60e8c28b8271001d00e6003897718d625fc24480f709be18ac763402f80162982011c0010672002e003800b0dae000400c8807091e24ac011802f0e662e6481f883d1eba25f43ec842905ca25fa017c02300320004017800b00722544003892b0dae00a4403848f013225f4214897f0912339c36d8d2109d6138407a860b014500e621a836902320f14235402f800e002c00080190052201c247892b12ee008c04c897d085225fc24480f712e6137c0178ec68047021c005c007003200040238769086a00a400586df106e24ac4c380490096008c635897f18be1224525886312fa348426e84b700720cdc5848d0513ee23640884039886a013c30580cb0eda1f2411d8038809f1b9c3be83fe8047001c4958001003200a436f820f004625fc2448d2109ba013c4be85990279013e011897f041e0b4c01c8f1d0eda182c0654023841e0f943368023088a470a025c00704060dc469b8c6b12fe317c244897d1a4213743e4876d0eaa1e1c06584b322e2182c5804047800200640058043800e24ac4c389771da2001401ec43112fd00a6003848f126610a402e402586ee067427b82eb0f9608ec3b3400b800e261c0008019100e2544020892b0dba09ec1bb82cf016225dc0058025005225fc24480f712e6)))) (q (q (ReplayFast.packedGroup 6 0x864149802d071610fc1e1402d802e001c4038979189620ac0ff40298006164c3de401f80224542007c00304f637241e480bf0272003a009c04d0059001600f801b005225444bb8987000a004c01e40298022454400c401f8022261c01b827b1b92073c00d801f004f42cc0fe401f8006001c12d805100620b3415e401b800200440264017802225f2009c00704ea00140174011800e000c00880270be60064009801f0dbe005c8458033167e07440ea81e50036000c0038353002216543b983210f5a1ea426e84bb0cce369c64640278006001c00b80dd01ca003c00f801900260d4c36f908b0a3a2624014845d1bc2095c0ea8977048a130c190802700c1004e0018007002e422c00c8011130e123c00f86df01ba039440385950672003c8868df9002625dc721897f091200d459f8c371c3a074420080390dce102c05682a1096500e65ca85dd1bcd00d60018007211637e4013803704ae07fc15f882500c1004e0018001000e005c0728019003e0fcc06e800f0532422c1cb81ab00b200dc12b82d50312089414a83a50025007e00c801f0082000c008802d130e005c845801900660d3400180110032117451d81d1003500ce0018011005a420431b815e803f000c00b908b0032007c010c9891bc2010200fc003002e006406e80e5004e261c4a8803904f6003c01b809c802f000c0088027075e0be400b8021003e001c00c8353100e004416984550dbe11740d490730b7a26246f08bb9001620fa00fc019002e00843ce82990a3a007c014c789131100860108003000e00442f882d30b7a261c00b8027075e006419c84b317721c143aa910d0c3a2ab42a38979064a25da010c0070002000c01380110b2a14f427f853b08da287c0de800f0cae1c3c00b86df05320064403897f1c9615d4244860b0a9e127407684dd029a199c1e681d123ae2cfc1454017802e000c0088027075e0be200fc003000e004401383af0b2a287c0de8a910e060ac40074017802e010400c40178032005c4c480390051005e4a880030022261c01383af04f6009400180110b2a009c168825b05b20662008c011003e005c07e80188023000c00080070032007c00b86df0532201c008851d131232d4077897f0ae200fc27384890eea1dbc6128735170a239c09f401f802e006400f90210041007e008801701fe262200bc017003e00640f48b470076005c00c81910081007e4c3803b006a005c00c8951008209ec59b83371412103c00f4017800600640108033007603bc00b8041862a000a00bc0071fde201c4bf80170b0e29c201dc011131100ce00883f6804300444c389890c0205d2008c011006600641a98b370002001c0088033053220dc00c851d15260d4c3ce805b00da0082019c837004a0064001801112a21dec014c0af1bc225ba009c127060d00462c3800300020044845801312f617540f48b3708ae40dc3288a171bde20fc6fd833f036e2dfa009c0030022422c41b8013004b0004001803312f5004e000802912f500462c380110026000400388070dbe20dc4bd848f167e30dc4598def1bf638740ee802514821224139904e804b000400181fb16b5004e003880700221b7c00c801303d22db422b910d206e285c88a87d7104e27cc0db843d0229004e0088025000e201c36f8489170a2d9401d800709121b7c40381ff00261f6430a8e4a8077001c40386df170a20940ff4025930e001c001848f12fe390c01290ed023900462c38010807300040018033888e2542008c01112a20004001883702b1004600c8011005317540f48a0908ba1944047830f028e285a008c011130e0094013897f12a2001c24486dd006e09ec6e481cf04b611b4060849d0ce2137485d865a804b001c001848f006e009c1f5850f0b22067c2af884d0a7e003c0cc875513ad004600c8ab1130e00444a84023823e000a00bc007069a1b5c6c08f6b05fa138a00ac1a919f1004e00384890dba201c0ff87d7104e196c46682730b59002e00387d7105627cc5764003800206ec4958001000e008c00b8019002620dc00a8807001607840208b5b168e1b9c4c38b290276100436e897f0f4a1ec4244876d0c16000a011c007002a004c00c800b13120ce48cc86d7069a1c7c0b684550f520f0401c4017800e004c00a851d100e002c0208e1d091e10a436e897f091212e441f88430fb220a439e81b4802b004c00a8989002e24ac00c800b145a0cdc1a2834d12a2261c0b5827b003f05d42fe8134802f00544c48019002618040ba8193130d005600c80231256001c0008013003220dc013851d100e002c04b858b03de28347ba8b5b035637ec4c38b3f08ba0b6c373895106760d2c4bc826515da2f0c70e861f0d4a06dc2de85d11bea0054063889f01b2041404d80a501ea066418083fd12fd004e009801713120b148cc40179256001c00c801f0026009c40381e1008211745948df9061e005c7b88de31eba130c439861f0d4a06dc0d7888b002a031c031818b01ea16f4387897e802f00040038019003e010459484011bf2004c403800b130e10ac09d897f0912005c0ff895107a620ac02182e312f1004e00f8025131224ac0148007003201040f489e30dae002c5a484e7210225e4839845708ba06542028013112e19e448288c70a5100a600c892b012e0b144c380ff12a205d4758825b039e) (ReplayFast.packedGroup 4 0x5f400b40078fa2001a018c8cd000d008e0118d30805f063400b402d8046427c00b4029800e435400b4027977a005a012cba3002d008633d8006803f15ac00b401b84ee001a00ac775000d004e4038006801f160400b400d81aa005a005c6d7000d002600880070046006400286d7003a1e744c4800912a23c6c005800d0e662cfc00a8c36801b0064002879d1e362544006897f21da004400b8023000e006400286d7031a00744bc83ef189629ac6f18cc1197609442038d1b1c4634c40fc82a48017001c00b800912a2262400c80050dae201c0c68de1143a3d74659907319820754005400d802e00440038019003a00140c690ed00b2123c01440098002000c4c48019000a0a64223877b00420aba002c0110002261c0098019000a0094008800500320074007800d0012261c00f801b005d00160008b5b0009006e0088027039d003e0088001130e004c007801b003200960088017000e454400e802506720d1422e8c370e32387462581a91272123c01481b2803700045ad800f930e001400780190062001c00d801f100e0ce44a886df006600b42438029098d00ce00b8007071a095c16a8325044a1db4134821f0d6900c600c8987000a003c00d801f005f005c003848f00521b9c4c386dd100e0ce42c0897f21aa12245ce860b01da)) (q (ReplayFast.packedGroup 3 0x3cc8054003801200640088005005e003c1a6800b002611542008c6b00560054425897f0b7a0094006801f002e11740d490730006001c43f88770042006c01840158e3e05b43d483c1102d004e00c8005001e0d3400880090056002c2fd884b0e3e115422e87a90f5e06a400a8022801f001400c8009002200bc840879d001e3c6c02c84550dce10043d88c6b0c1600a44bf400f8032001400580130012004465a908112f24264084802b058a212c2f384b30e0a41cc0018f77000e2cec2018381112621fc00d83a108ae2324452830b005a003c01983b480071dec0014001800205ea008c0110039005e29180168067) (q (ReplayFast.packedGroup 1 0x6401780110012003c1a6800b002611542008c6b08ba06a4839802b12fe000400f83d5002a212c2de9163004a009c00b800d08da069411f800312a2) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479468 : (runProg 6 (evenMask 217) (s2479468,get4 s2479468 0) p2479468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h90 h94 h100 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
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
  have u36 := (R (R (R Z4022 u26 26) u90 90) u100 100)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u130 := (R Z3330 u207 207)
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
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479468 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2998 u90 90) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z791,Z1553,Z2374⟩,⟨⟨(R u7 Z337 7),Z3327,(R u7 Z337 7),(R u7 Z337 7)⟩,Z945,Z1758,(R u121 Z2519 121)⟩,⟨⟨(R Z515 u3 3),Z3752,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u94 Z1107 94),(R u57 Z2067 57),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z657,(R (R Z4027 u26 26) u90 90),Z657,Z657⟩,(R u57 Z1248 57),(R u60 (R u36 Z2237 36) 60),(R Z2830 u39 39)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z3040 121),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z819 1),Z1572,(R Z2408 u39 39)⟩,⟨⟨(R u71 Z370 71),Z3417,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z992 u28 28) u148 148),(R (R u36 Z1842 36) u164 164),Z2588⟩,⟨⟨Z547,Z3866,Z547,Z547⟩,(R u71 Z1158 71),(R (R Z2138 u58 58) u170 170),Z2754⟩,⟨⟨Z700,Z4061,Z700,Z700⟩,(R (R Z1364 u28 28) u155 155),(R u37 Z2281 37),Z2863⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u36 Z157 36),(R u36 Z157 36)⟩,Z865,Z1594,Z2437⟩,⟨⟨(R u65 Z424 65),Z3500,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1021,(R u37 Z1911 37),Z2641⟩,⟨⟨Z585,Z3964,Z585,Z585⟩,Z1189,Z2168,Z2776⟩,⟨⟨(R u71 Z740 71),Z4142,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1392,Z2332,Z2904⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3255,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z911 u90 90),(R u94 Z1634 94),Z2474⟩,⟨⟨Z477,Z3661,Z477,Z477⟩,(R Z1070 u69 69),(R u36 Z2023 36),(R u36 Z2657 36)⟩,⟨⟨Z629,(R (R Z3999 u26 26) u90 90),Z629,Z629⟩,Z1212,Z2221,Z2798⟩,⟨Z770,(R u94 Z1474 94),Z2353,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 (R u57 Z3002 57) 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,Z1557,Z2380⟩,⟨⟨(R u7 Z341 7),Z3359,(R u7 Z341 7),(R u7 Z341 7)⟩,Z952,(R u36 Z1773 36),(R u121 Z2532 121)⟩,⟨⟨Z523,Z3757,Z523,Z523⟩,Z1129,(R u57 Z2080 57),(R u37 Z2706 37)⟩,⟨⟨(R (R Z675 u30 30) u142 142),(R (R Z4032 u26 26) u90 90),(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R u57 Z1254 57),(R u36 Z2241 36),Z2837⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z3111 57),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z827 1),Z1580,Z2414⟩,⟨⟨(R u1 Z392 1),Z3443,(R u1 Z392 1),(R u1 Z392 1)⟩,Z997,(R u37 Z1885 37),Z2592⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z3941,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u71 Z1167 71),Z2145,Z2760⟩,⟨⟨(R u7 Z713 7),Z4071,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1369,(R u37 Z2290 37),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u94 Z3204 94),(R u36 Z161 36),(R u36 Z161 36)⟩,Z877,Z1600,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z441,Z3519,Z441,Z441⟩,Z1027,(R u37 Z1915 37),Z2645⟩,⟨⟨Z594,Z3976,Z594,Z594⟩,Z1195,Z2188,Z2783⟩,⟨⟨(R u71 Z748 71),Z4154,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1428,Z2339,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z3259 u125 125) u128 128),(R Z297 u69 69),(R Z297 u69 69)⟩,Z917,(R u94 Z1646 94),(R Z2484 u128 128)⟩,⟨⟨(R Z487 u90 90),Z3668,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1077,(R u36 Z2029 36),(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨Z637,Z4009,Z637,Z637⟩,Z1219,(R u36 Z2225 36),Z2803⟩,⟨Z774,(R u94 Z1528 94),Z2359,(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3012 57),Z35,Z35⟩,Z801,Z1562,Z2386⟩,⟨⟨(R Z360 u136 136),Z3382,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z964 u67 67),(R u36 Z1819 36),Z2560⟩,⟨⟨Z531,Z3811,Z531,Z531⟩,(R u7 Z1139 7),(R u121 Z2096 121),(R u37 Z2716 37)⟩,⟨⟨(R u94 Z681 94),Z4041,(R u94 Z681 94),(R u94 Z681 94)⟩,(R u121 Z1279 121),Z2253,Z2847⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z3118 57),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),Z1584,Z2424⟩,⟨⟨(R u1 Z401 1),Z3470,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1008,(R u101 Z1901 101),Z2613⟩,⟨⟨Z573,Z3951,Z573,Z573⟩,(R u71 Z1174 71),Z2154,Z2767⟩,⟨⟨(R u7 Z720 7),Z4132,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1384,(R u101 Z2307 101),Z2886⟩⟩,⟨⟨⟨Z181,Z3226,Z181,Z181⟩,(R Z889 u26 26),Z1614,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z453,Z3550,Z453,Z453⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R u60 Z2649 60)⟩,⟨⟨Z598,(R (R Z3981 u26 26) u90 90),Z598,Z598⟩,Z1199,(R Z2195 u171 171),Z2790⟩,⟨⟨Z758,Z4161,Z758,Z758⟩,(R (R Z1444 u90 90) u124 124),Z2343,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3317,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z922,(R u36 Z1724 36),Z2488⟩,⟨⟨Z497,Z3691,Z497,Z497⟩,Z1089,Z2051,(R u60 Z2665 60)⟩,⟨⟨(R Z646 u69 69),Z4013,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1223,(R u60 Z2229 60),Z2808⟩,⟨Z778,(R u94 Z1535 94),Z2366,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u121 Z3036 121),(R u1 Z39 1),(R u1 Z39 1)⟩,Z805,Z1566,Z2394⟩,⟨⟨(R u71 Z366 71),Z3388,(R u71 Z366 71),(R u71 Z366 71)⟩,Z970,(R u36 Z1831 36),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z541 u67 67),Z3823,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R u101 Z2742 101)⟩,⟨⟨(R u94 Z695 94),Z4048,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1355,(R (R Z2273 u100 100) u124 124),(R Z2857 u103 103)⟩⟩,⟨⟨⟨Z87,Z3166,Z87,Z87⟩,(R u65 Z851 65),Z1589,(R Z2432 u103 103)⟩,⟨⟨(R u65 Z415 65),Z3489,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1017,(R u37 Z1907 37),(R Z2619 u179 179)⟩,⟨⟨Z577,Z3960,Z577,Z577⟩,Z1183,Z2164,Z2771⟩,⟨⟨(R Z728 u143 143),Z4138,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1388,(R u101 Z2320 101),Z2892⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z3234 u64 64) u191 191),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z902,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2466⟩,⟨⟨(R Z465 u26 26),Z3641,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1058,(R u101 Z1939 101),(R u36 Z2653 36)⟩,⟨⟨Z609,Z3991,Z609,Z609⟩,Z1205,Z2217,Z2794⟩,⟨Z764,(R (R Z1469 u30 30) u157 157),Z2347,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3322,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z935,Z1729,(R u57 Z2499 57)⟩,⟨⟨Z505,Z3704,Z505,Z505⟩,(R (R Z1100 u30 30) u150 150),(R (R Z2058 u100 100) u103 103),Z2677⟩,⟨⟨(R Z651 u69 69),(R (R Z4018 u26 26) u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1227,(R u60 Z2233 60),Z2817⟩,⟨Z785,(R u94 Z1542 94),Z2370,(R (R u121 Z2945 121) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2999,(R u1 Z6 1),(R u1 Z6 1)⟩,Z794,Z1554,Z2375⟩,⟨⟨(R u7 Z338 7),Z3328,(R u7 Z338 7),(R u7 Z338 7)⟩,Z947,(R (R Z1760 u97 97) u100 100),(R u121 Z2523 121)⟩,⟨⟨(R Z519 u3 3),Z3753,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u94 Z1119 94),(R u57 Z2070 57),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z659,(R (R Z4028 u26 26) u90 90),Z659,Z659⟩,(R u57 Z1250 57),(R u36 Z2238 36),(R Z2832 u39 39)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z3041 121),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z821 1),Z1574,Z2409⟩,⟨⟨Z386,Z3424,Z386,Z386⟩,(R (R Z994 u28 28) u148 148),(R (R u36 Z1843 36) u164 164),Z2589⟩,⟨⟨Z548,Z3868,Z548,Z548⟩,(R u71 Z1161 71),(R (R Z2140 u58 58) u170 170),Z2755⟩,⟨⟨Z705,Z4063,Z705,Z705⟩,(R (R Z1365 u28 28) u155 155),(R u37 Z2284 37),Z2869⟩⟩,⟨⟨⟨Z158,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z158,Z158⟩,Z868,Z1595,Z2439⟩,⟨⟨(R u65 Z430 65),Z3501,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1022,(R u37 Z1912 37),Z2642⟩,⟨⟨Z586,Z3971,Z586,Z586⟩,Z1191,Z2169,Z2778⟩,⟨⟨(R u71 Z742 71),Z4143,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1393,Z2333,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3256,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z912 u90 90),(R u94 Z1635 94),Z2479⟩,⟨⟨Z479,Z3663,Z479,Z479⟩,(R Z1072 u69 69),Z2025,(R u60 Z2658 60)⟩,⟨⟨Z631,Z4000,Z631,Z631⟩,Z1213,Z2222,Z2799⟩,⟨Z771,(R u94 Z1475 94),Z2354,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 (R u57 Z3003 57) 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z798,Z1558,Z2382⟩,⟨⟨(R u7 Z342 7),Z3372,(R u7 Z342 7),(R u7 Z342 7)⟩,Z954,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2541⟩,⟨⟨Z525,Z3767,Z525,Z525⟩,(R u7 Z1132 7),(R u57 Z2083 57),(R u37 Z2710 37)⟩,⟨⟨(R (R Z676 u30 30) u142 142),(R (R Z4033 u26 26) u90 90),(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u121 Z1274 121),(R u60 Z2242 60),Z2839⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z3112 57),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z830 1),Z1581,Z2415⟩,⟨⟨(R u1 Z395 1),Z3446,(R u1 Z395 1),(R u1 Z395 1)⟩,Z999,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2593⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R (R Z3942 u26 26) u90 90),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u71 Z1169 71),Z2148,Z2762⟩,⟨⟨(R u7 Z714 7),Z4073,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1378,(R u37 Z2291 37),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z3205 u125 125) u128 128),(R Z162 u3 3),(R Z162 u3 3)⟩,Z880,Z1603,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z444,Z3524,Z444,Z444⟩,Z1028,(R Z1931 u166 166),Z2646⟩,⟨⟨Z595,Z3978,Z595,Z595⟩,Z1196,(R Z2191 u171 171),Z2784⟩,⟨⟨(R u71 Z749 71),Z4156,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1437,Z2340,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z3260 u125 125) u128 128),(R Z298 u69 69),(R Z298 u69 69)⟩,Z918,(R Z1657 u128 128),(R Z2485 u128 128)⟩,⟨⟨(R Z491 u90 90),Z3670,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1080,(R u36 Z2030 36),(R u60 Z2662 60)⟩,⟨⟨Z638,Z4010,Z638,Z638⟩,Z1220,(R u60 Z2226 60),Z2805⟩,⟨Z775,(R u94 Z1529 94),Z2361,(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u57 Z3013 57),(R u1 Z36 1),(R u1 Z36 1)⟩,Z802,Z1563,Z2388⟩,⟨⟨(R u71 Z362 71),Z3384,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z966 u67 67),(R u36 Z1822 36),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z535,Z3816,Z535,Z535⟩,(R u7 Z1141 7),(R u121 Z2100 121),(R Z2722 u181 181)⟩,⟨⟨(R u94 Z684 94),Z4042,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u121 Z1280 121),Z2256,Z2850⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z3123 57),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z845 65),Z1585,Z2427⟩,⟨⟨(R u1 Z402 1),Z3472,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1009,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2615 u179 179)⟩,⟨⟨Z574,Z3952,Z574,Z574⟩,(R u71 Z1175 71),Z2156,Z2768⟩,⟨⟨(R u7 Z722 7),Z4133,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1385,(R u101 Z2311 101),Z2888⟩⟩,⟨⟨⟨Z184,Z3231,Z184,Z184⟩,Z891,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2462⟩,⟨⟨Z455,Z3610,Z455,Z455⟩,Z1050,(R u101 Z1936 101),(R u36 Z2650 36)⟩,⟨⟨Z599,Z3983,Z599,Z599⟩,Z1200,Z2201,Z2791⟩,⟨⟨Z759,Z4163,Z759,Z759⟩,(R (R Z1446 u90 90) u124 124),Z2344,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3318,(R u71 Z320 71),(R u71 Z320 71)⟩,Z924,(R u36 Z1726 36),(R u57 Z2490 57)⟩,⟨⟨Z499,Z3699,Z499,Z499⟩,Z1092,Z2052,(R u36 Z2666 36)⟩,⟨⟨(R Z647 u69 69),Z4015,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1224,Z2230,Z2811⟩,⟨Z780,(R u94 Z1536 94),Z2367,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u121 Z3037 121),(R u1 Z40 1),(R u1 Z40 1)⟩,Z811,Z1568,Z2401⟩,⟨⟨(R u71 Z367 71),Z3390,(R u71 Z367 71),(R u71 Z367 71)⟩,Z971,(R u36 Z1837 36),Z2573⟩,⟨⟨(R Z544 u67 67),Z3824,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u7 Z1148 7),(R Z2112 u97 97),(R u101 Z2745 101)⟩,⟨⟨Z696,Z4057,Z696,Z696⟩,Z1358,(R (R Z2274 u100 100) u124 124),(R Z2858 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3179 u58 58) u64 64) u190 190),Z141,Z141⟩,(R u65 Z854 65),Z1590,(R Z2434 u103 103)⟩,⟨⟨(R u65 Z418 65),Z3491,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1018,(R u37 Z1908 37),(R Z2620 u179 179)⟩,⟨⟨Z579,Z3961,Z579,Z579⟩,Z1184,Z2165,Z2772⟩,⟨⟨(R u71 Z733 71),Z4139,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1389,(R Z2325 u125 125),Z2895⟩⟩,⟨⟨⟨Z261,(R (R Z3235 u64 64) u191 191),Z261,Z261⟩,Z903,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2468⟩,⟨⟨Z467,Z3644,Z467,Z467⟩,Z1060,(R u101 Z1940 101),Z2654⟩,⟨⟨(R Z621 u5 5),Z3994,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1206,Z2218,Z2795⟩,⟨Z765,(R (R Z1470 u30 30) u157 157),Z2348,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z334,Z3323,Z334,Z334⟩,(R Z938 u3 3),Z1732,(R u57 Z2503 57)⟩,⟨⟨Z509,Z3742,Z509,Z509⟩,(R (R Z1101 u30 30) u150 150),(R (R Z2059 u100 100) u103 103),Z2680⟩,⟨⟨Z652,(R (R Z4019 u26 26) u90 90),Z652,Z652⟩,Z1228,(R u36 Z2234 36),Z2819⟩,⟨Z787,(R u94 Z1546 94),Z2371,(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u60 (R u57 Z3000 57) 60),(R u1 Z15 1),(R u1 Z15 1)⟩,Z795,Z1555,Z2377⟩,⟨⟨(R u7 Z339 7),Z3351,(R u7 Z339 7),(R u7 Z339 7)⟩,Z948,(R (R Z1761 u97 97) u100 100),(R u121 Z2525 121)⟩,⟨⟨Z520,Z3754,Z520,Z520⟩,(R u94 Z1120 94),(R u57 Z2074 57),Z2700⟩,⟨⟨Z665,(R (R Z4029 u26 26) u90 90),Z665,Z665⟩,(R u57 Z1251 57),(R u60 Z2239 60),Z2833⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u57 Z3106 57),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u1 Z823 1),Z1577,Z2411⟩,⟨⟨Z387,Z3425,Z387,Z387⟩,(R (R Z995 u28 28) u148 148),(R (R u36 Z1844 36) u164 164),Z2590⟩,⟨⟨Z551,Z3939,Z551,Z551⟩,(R u71 Z1163 71),(R (R Z2141 u58 58) u170 170),Z2757⟩,⟨⟨(R u7 Z707 7),Z4064,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1366 u28 28) u155 155),(R u37 Z2285 37),Z2875⟩⟩,⟨⟨⟨(R u36 Z159 36),(R u94 Z3202 94),(R u36 Z159 36),(R u36 Z159 36)⟩,Z871,Z1597,Z2444⟩,⟨⟨Z436,Z3505,Z436,Z436⟩,Z1023,(R u37 Z1913 37),Z2643⟩,⟨⟨Z587,Z3972,Z587,Z587⟩,Z1193,Z2170,Z2780⟩,⟨⟨(R u71 Z745 71),Z4145,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1425,Z2335,(R Z2907 u128 128)⟩⟩,⟨⟨⟨Z285,Z3257,Z285,Z285⟩,(R Z915 u90 90),(R u94 Z1643 94),(R Z2482 u128 128)⟩,⟨⟨Z481,Z3665,Z481,Z481⟩,(R Z1073 u69 69),Z2026,(R u36 Z2659 36)⟩,⟨⟨Z632,Z4001,Z632,Z632⟩,Z1215,Z2223,Z2801⟩,⟨Z772,(R u94 Z1476 94),Z2356,(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3010 57),(R u65 Z31 65),(R u65 Z31 65)⟩,Z799,Z1559,Z2383⟩,⟨⟨(R u7 Z343 7),Z3373,(R u7 Z343 7),(R u7 Z343 7)⟩,Z958,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2548⟩,⟨⟨Z526,Z3774,Z526,Z526⟩,(R u7 Z1135 7),(R Z2086 u33 33),(R u37 Z2712 37)⟩,⟨⟨(R (R Z677 u30 30) u142 142),Z4034,(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,(R u121 Z1276 121),(R u60 (R u36 Z2243 36) 60),Z2841⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z3116 57),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z833 u145 145),Z1582,Z2418⟩,⟨⟨(R u1 Z396 1),Z3449,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1002,(R u101 Z1891 101),Z2594⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z3943,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u71 Z1171 71),Z2150,Z2764⟩,⟨⟨(R u7 Z716 7),Z4077,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1379,(R Z2299 u173 173),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z178,Z3211,Z178,Z178⟩,Z883,Z1605,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z447,Z3545,Z447,Z447⟩,Z1032,(R u101 Z1932 101),Z2647⟩,⟨⟨Z596,Z3979,Z596,Z596⟩,Z1197,(R Z2193 u171 171),Z2786⟩,⟨⟨(R u71 Z751 71),Z4157,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1442 u90 90) u124 124),Z2341,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z3261 u125 125) u128 128),(R u7 Z304 7),(R u7 Z304 7)⟩,Z919,Z1712,(R Z2486 u128 128)⟩,⟨⟨Z493,Z3689,Z493,Z493⟩,Z1083,Z2031,(R u36 Z2663 36)⟩,⟨⟨Z641,Z4011,Z641,Z641⟩,Z1221,Z2227,Z2806⟩,⟨Z776,(R u94 Z1530 94),Z2362,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u57 Z3014 57),(R u1 Z37 1),(R u1 Z37 1)⟩,Z803,Z1564,Z2389⟩,⟨⟨(R u71 Z363 71),Z3385,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z968 u67 67),(R u36 Z1825 36),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z538,Z3820,Z538,Z538⟩,(R u7 Z1143 7),(R u121 Z2102 121),(R u101 Z2729 101)⟩,⟨⟨(R u94 Z690 94),Z4044,(R u94 Z690 94),(R u94 Z690 94)⟩,(R Z1282 u90 90),Z2262,(R Z2855 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z3124 57),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z847 65),Z1586,(R Z2429 u103 103)⟩,⟨⟨(R u1 Z405 1),Z3475,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1012,Z1905,(R Z2616 u179 179)⟩,⟨⟨Z575,Z3953,Z575,Z575⟩,Z1177,Z2158,Z2769⟩,⟨⟨(R u7 Z723 7),Z4134,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1386,(R u101 Z2313 101),Z2889⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z3232 u64 64) u191 191),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z894,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2463⟩,⟨⟨Z458,Z3613,Z458,Z458⟩,Z1054,(R u101 Z1937 101),Z2651⟩,⟨⟨Z602,Z3984,Z602,Z602⟩,Z1201,Z2211,Z2792⟩,⟨⟨Z761,Z4164,Z761,Z761⟩,Z1447,Z2345,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3319,(R u71 Z321 71),(R u71 Z321 71)⟩,Z926,(R u36 Z1727 36),(R u57 Z2493 57)⟩,⟨⟨Z500,Z3701,Z500,Z500⟩,(R (R Z1097 u30 30) u150 150),Z2053,(R u60 (R u36 Z2667 36) 60)⟩,⟨⟨(R Z649 u69 69),Z4016,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1225,(R u60 (R u36 Z2231 36) 60),Z2813⟩,⟨Z782,(R u94 Z1540 94),Z2368,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u121 Z3038 121),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z814 1),Z1569,(R Z2404 u39 39)⟩,⟨⟨(R u71 Z368 71),Z3413,(R u71 Z368 71),(R u71 Z368 71)⟩,Z973,(R (R u36 Z1839 36) u164 164),Z2579⟩,⟨⟨(R Z545 u67 67),Z3825,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u7 Z1149 7),Z2117,(R Z2748 u125 125)⟩,⟨⟨(R u94 Z697 94),Z4059,(R u94 Z697 94),(R u94 Z697 94)⟩,(R (R Z1362 u28 28) u155 155),Z2276,Z2859⟩⟩,⟨⟨⟨Z155,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z155,Z155⟩,Z859,Z1591,Z2435⟩,⟨⟨(R u65 Z421 65),Z3495,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1019,(R u37 Z1909 37),Z2627⟩,⟨⟨Z581,(R (R Z3962 u26 26) u90 90),Z581,Z581⟩,Z1186,Z2166,Z2773⟩,⟨⟨(R u71 Z736 71),Z4140,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1390,Z2329,Z2897⟩⟩,⟨⟨⟨Z264,(R (R Z3236 u64 64) u191 191),Z264,Z264⟩,Z906,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2470⟩,⟨⟨Z470,Z3645,Z470,Z470⟩,Z1062,Z2011,(R u60 (R u36 Z2655 36) 60)⟩,⟨⟨(R Z625 u5 5),Z3995,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1209,Z2219,Z2796⟩,⟨Z768,(R (R Z1471 u30 30) u157 157),Z2349,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3324,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z940 u3 3),(R Z1737 u33 33),(R Z2511 u33 33)⟩,⟨⟨Z512,Z3743,Z512,Z512⟩,(R (R Z1102 u30 30) u150 150),(R (R Z2060 u100 100) u103 103),Z2686⟩,⟨⟨Z653,(R (R Z4025 u26 26) u90 90),Z653,Z653⟩,Z1231,(R u60 Z2235 60),Z2824⟩,⟨Z788,(R u94 (R Z1547 u90 90) 94),Z2372,(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u60 (R u57 Z3001 57) 60),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z796,Z1556,Z2379⟩,⟨⟨(R u7 Z340 7),Z3353,(R u7 Z340 7),(R u7 Z340 7)⟩,Z950,Z1765,(R u121 Z2529 121)⟩,⟨⟨Z522,Z3756,Z522,Z522⟩,Z1125,(R u57 Z2076 57),(R u37 Z2703 37)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z4030 u26 26) u90 90),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u57 Z1253 57),(R u60 (R u36 Z2240 36) 60),Z2834⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z3110 57),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z825 1),Z1579,Z2412⟩,⟨⟨(R u1 Z389 1),Z3427,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1875 37),Z2591⟩,⟨⟨Z557,Z3940,Z557,Z557⟩,(R u71 Z1165 71),(R (R Z2143 u58 58) u170 170),Z2758⟩,⟨⟨(R u7 Z710 7),Z4070,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1367 u155 155),(R u37 Z2287 37),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R u94 Z3203 94),(R u36 Z160 36),(R u36 Z160 36)⟩,Z876,Z1598,Z2450⟩,⟨⟨Z440,Z3506,Z440,Z440⟩,Z1025,(R u37 Z1914 37),Z2644⟩,⟨⟨Z593,Z3974,Z593,Z593⟩,Z1194,Z2185,Z2781⟩,⟨⟨(R u71 Z746 71),Z4146,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1426,Z2336,Z2908⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z3258 u125 125) u128 128),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z916 u90 90),(R u94 Z1644 94),Z2483⟩,⟨⟨Z484,Z3666,Z484,Z484⟩,Z1076,(R u36 Z2028 36),Z2660⟩,⟨⟨Z635,Z4002,Z635,Z635⟩,Z1217,Z2224,Z2802⟩,⟨Z773,(R Z1499 u125 125),Z2358,(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z3011 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z800,Z1560,Z2385⟩,⟨⟨(R u7 Z344 7),Z3380,(R u7 Z344 7),(R u7 Z344 7)⟩,Z961,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2551⟩,⟨⟨Z529,Z3810,Z529,Z529⟩,(R u7 Z1137 7),(R u121 Z2093 121),(R u37 Z2714 37)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4035,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R u121 Z1277 121),Z2250,Z2843⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z3117 57),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1583,Z2420⟩,⟨⟨(R u1 Z398 1),Z3469,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1003,(R u101 Z1892 101),Z2606⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z3944,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u71 Z1172 71),Z2152,Z2766⟩,⟨⟨(R u7 Z719 7),Z4078,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1381,(R u101 Z2304 101),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z179,Z3225,Z179,Z179⟩,(R Z885 u26 26),Z1606,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z451,Z3548,Z451,Z451⟩,(R Z1046 u5 5),(R u101 Z1933 101),Z2648⟩,⟨⟨Z597,Z3980,Z597,Z597⟩,Z1198,(R Z2194 u171 171),Z2788⟩,⟨⟨Z754,Z4160,Z754,Z754⟩,(R (R Z1443 u90 90) u124 124),Z2342,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3263 u125 125),(R u7 Z305 7),(R u7 Z305 7)⟩,Z921,(R u36 Z1723 36),(R Z2487 u128 128)⟩,⟨⟨Z496,Z3690,Z496,Z496⟩,Z1088,(R Z2035 u39 39),(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨Z644,Z4012,Z644,Z644⟩,Z1222,(R u36 Z2228 36),Z2807⟩,⟨Z777,(R u94 Z1534 94),Z2365,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u57 Z3015 57),(R u1 Z38 1),(R u1 Z38 1)⟩,Z804,Z1565,Z2392⟩,⟨⟨(R u71 Z365 71),Z3386,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z969 u67 67),(R u36 Z1830 36),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z540 u67 67),Z3821,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u7 Z1145 7),(R u121 Z2106 121),(R u101 Z2736 101)⟩,⟨⟨(R u94 Z694 94),Z4046,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1341,(R (R Z2270 u100 100) u124 124),(R Z2856 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3158,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z849 65),Z1588,(R Z2430 u103 103)⟩,⟨⟨(R Z410 u137 137),Z3488,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1015,(R u37 Z1906 37),(R Z2618 u179 179)⟩,⟨⟨Z576,Z3959,Z576,Z576⟩,Z1182,Z2161,Z2770⟩,⟨⟨(R u7 Z725 7),Z4136,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1387,(R u101 Z2317 101),Z2891⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z3233 u64 64) u191 191),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z897,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2465⟩,⟨⟨(R Z461 u26 26),Z3632,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1056,(R u101 Z1938 101),(R u60 Z2652 60)⟩,⟨⟨Z605,Z3990,Z605,Z605⟩,Z1202,Z2214,Z2793⟩,⟨⟨Z762,Z4167,Z762,Z762⟩,(R (R Z1468 u30 30) u157 157),Z2346,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3321,(R u71 Z330 71),(R u71 Z330 71)⟩,Z932,(R u36 Z1728 36),(R u57 Z2497 57)⟩,⟨⟨Z503,Z3703,Z503,Z503⟩,(R (R Z1098 u30 30) u150 150),Z2057,Z2674⟩,⟨⟨(R Z650 u69 69),(R (R Z4017 u26 26) u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1226,(R u36 Z2232 36),Z2815⟩,⟨Z783,(R u94 Z1541 94),Z2369,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u121 Z3039 121),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z817 1),Z1571,(R Z2406 u39 39)⟩,⟨⟨(R u71 Z369 71),Z3415,(R u71 Z369 71),(R u71 Z369 71)⟩,Z982,(R (R u36 Z1840 36) u164 164),Z2580⟩,⟨⟨Z546,Z3854,Z546,Z546⟩,(R Z1151 u151 151),Z2126,Z2753⟩,⟨⟨(R u94 Z698 94),Z4060,(R u94 Z698 94),(R u94 Z698 94)⟩,(R (R Z1363 u28 28) u155 155),(R u37 Z2278 37),Z2862⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u36 Z156 36),(R u36 Z156 36)⟩,Z864,Z1592,Z2436⟩,⟨⟨(R u65 Z422 65),Z3496,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1020,(R u37 Z1910 37),Z2630⟩,⟨⟨Z584,Z3963,Z584,Z584⟩,Z1187,Z2167,Z2774⟩,⟨⟨(R u71 Z739 71),Z4141,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1391,Z2330,Z2901⟩⟩,⟨⟨⟨Z267,(R Z3237 u191 191),Z267,Z267⟩,Z909,(R u94 Z1633 94),Z2472⟩,⟨⟨Z473,Z3651,Z473,Z473⟩,Z1067,(R u36 Z2022 36),(R u60 Z2656 60)⟩,⟨⟨Z626,Z3997,Z626,Z626⟩,Z1210,Z2220,Z2797⟩,⟨Z769,(R (R Z1472 u30 30) u157 157),Z2351,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3325,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z943 u3 3),Z1755,(R u121 Z2516 121)⟩,⟨⟨(R Z514 u3 3),Z3746,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u94 Z1104 94),Z2064,(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z656,(R (R Z4026 u26 26) u90 90),Z656,Z656⟩,Z1235,Z2236,(R Z2829 u39 39)⟩,⟨Z790,(R u94 (R Z1551 u90 90) 94),Z2373,(R u121 Z2980 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479468 ok2479468)
