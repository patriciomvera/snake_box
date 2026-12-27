import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2455598 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10469531676) (lf 286739) (lf 286739)) (lf 15369412773) (lf 12101460473106039078920) (lf 140754468831452)) (node (node (lf 1302663) (lf 12885606464) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 1843417) (lf 3424537)) (node (lf 10330573015638421454868) (lf 105015642742935) (lf 6778806307) (lf 3424585)) (node (lf 35736342749209) (lf 140200686117051) (lf 68726792429645) (lf 3441021))) (node (node (node (lf 11074084997) (lf 11543371820) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 7315628109) (lf 1153061708313116862)) (node (node (lf 14026940553) (lf 13422477384) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 53332555702301) (lf 3227941)) (node (lf 50031738724379) (lf 855787295844155546) (lf 1062977070777794724) (lf 3277149)) (node (lf 106113677910169) (lf 1581121) (lf 8523735147) (lf 11543830572))) (node (node (node (lf 1630343) (lf 123157382692916) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 1712335) (lf 3227907)) (node (node (lf 29139004465157) (lf 17046683727) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 53332690034775) (lf 3391797)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 130857387475110) (lf 3457381)) (node (lf 8265006124671624741008) (lf 9445602264933595480224) (lf 1657385143260282928) (lf 1106006))) (node (node (node (lf 9887797121270329483268) (lf 139650191573046) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103915728511147) (lf 1613973) (lf 3178765)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 53332555735073) (lf 3326271)) (node (lf 6375858207) (lf 69823350956087) (lf 16040960235) (lf 3482023)) (node (lf 29140078338053) (lf 15369543813) (lf 8389615707) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 10469687324) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 8560262138234951729288) (lf 139104060407996)) (node (node (lf 927837191354318982) (lf 138551351017536) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 1777817) (lf 3244315)) (node (lf 84122774184073) (lf 12282282134) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 53328528777241) (lf 140200686117039) (lf 139104127639781) (lf 3359103))) (node (node (node (lf 11074183301) (lf 125355869110316) (lf 11074183301) (lf 11074183301)) (lf 15637733513) (lf 15906513101) (lf 141304359002305)) (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719405) (lf 12839492372788972978204) (lf 3260711)) (node (lf 12483543195) (lf 106115557187757) (lf 1892455) (lf 3342687)) (node (lf 106113677893785) (lf 175926223028256) (lf 8523735087) (lf 12214919222))) (node (node (node (lf 9739988966106397196292) (lf 139650057355316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 102815948431523) (lf 1712209) (lf 3293443)) (node (node (lf 99516339658901) (lf 15435874390) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 69825498701855) (lf 3522869)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 1908967) (lf 3408231)) (node (lf 2885984291) (lf 581699) (lf 1007667) (lf 15301927012))) (node (node (node (lf 95118293082253) (lf 12482895930) (lf 95118293082253) (lf 95118293082253)) (lf 130304812884133) (lf 120960776175764) (lf 3211535)) (node (lf 30238650327059) (lf 103366241058964) (lf 12986944728738600452128) (lf 3440961)) (node (lf 12819112095) (lf 34638576148511) (lf 1941613) (lf 3391859)) (node (lf 10773132750418740527108) (lf 98530627489893313900199942) (lf 8523833403) (lf 13892780056)))) (node (node (node (node (lf 1409359877) (lf 138548935098396) (lf 1409359877) (lf 1409359877)) (lf 10846928735012479320070) (lf 1695949) (lf 1720444884832075870)) (node (node (lf 5435957257) (lf 704579) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 6376104027) (lf 3440925)) (node (lf 720660063086346376) (lf 11584834533905444192282) (lf 1603340847750594628) (lf 3342667)) (node (lf 35736342700049) (lf 140200551866551) (lf 139104127590573) (lf 3473791))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 127555161342116) (lf 15906611405) (lf 17249050849)) (node (node (lf 10109040946669330530323) (lf 15033172047) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3288702993) (lf 123709890863261) (lf 3309867)) (node (lf 51129237020685) (lf 103916399665309) (lf 1612349146651181094) (lf 3473761)) (node (lf 123708011454621) (lf 141300197744829) (lf 1144045712696787118) (lf 12886007872))) (node (node (node (lf 13490004101) (lf 109963377180726) (lf 13490004101) (lf 13490004101)) (lf 1053937981860438178) (lf 6510223433) (lf 3449251)) (node (node (lf 12147957909) (lf 126458870415456) (lf 12147957909) (lf 12147957909)) (lf 3691405347) (lf 105785658223678075989245982) (lf 3473719)) (node (lf 2214846487) (lf 9298010295745849426076) (lf 15638241481) (lf 3539303)) (node (lf 11208532131) (lf 55530236715013) (lf 17181769944) (lf 16912539772))) (node (node (node (lf 918828891648401540) (lf 125356808634426) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488486564) (lf 1540282755513507862) (lf 3326223)) (node (lf 86871620378758) (lf 103366241058964) (lf 9445746397716005191888) (lf 3547567)) (node (lf 14966579355) (lf 69823216672815) (lf 68726792478821) (lf 3539315)) (node (lf 15369281699) (lf 126457663250566) (lf 208915598884972) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 102266124582956) (lf 2483200005) (lf 2483200005)) (lf 15503515811) (lf 5436448837) (lf 141304358887615)) (node (node (lf 82209907429036952849055752) (lf 16912449603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11745452199) (lf 68725987057755) (lf 3178785)) (node (lf 972865490711117960) (lf 11585104749883086422042) (lf 1603340847750348836) (lf 3424599)) (node (lf 87046200935750735069642768) (lf 140200551833759) (lf 1067481769849749676) (lf 10201653272))) (node (node (node (lf 581639) (lf 109963242962996) (lf 581639) (lf 581639)) (lf 127555161325704) (lf 663631) (lf 1157564759124213952)) (node (node (lf 29139004465171) (lf 15435874383) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 16980353181) (lf 3522861)) (node (lf 88521223397517) (lf 139100906021021) (lf 130857454854310) (lf 3228003)) (node (lf 123708011454609) (lf 141300197630113) (lf 7315529777) (lf 1695751))) (node (node (node (lf 7379382255801213173892) (lf 123157516910646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926672416805) (lf 1008921229322191048) (lf 3547567)) (node (node (lf 12147925125) (lf 138553766936676) (lf 12147925125) (lf 12147925125)) (lf 1482805) (lf 53332690051153) (lf 3391803)) (node (lf 4228112411) (lf 35738356244511) (lf 7315742763) (lf 3375473)) (node (lf 1351717) (lf 15369576645) (lf 17181769944) (lf 94568200896536))) (node (node (node (lf 1187975) (lf 12885450816) (lf 1187975) (lf 1187975)) (lf 8707709976289488437388) (lf 53332287348809) (lf 3178773)) (node (lf 13745439023113) (lf 1396149973036711958) (lf 9445746397715736690848) (lf 3227975)) (node (lf 1318945) (lf 96114251522628260181950494) (lf 7315693613) (lf 3219847)) (node (lf 12148121765) (lf 12101460473106039095364) (lf 208915598770268) (lf 98966515908636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281669) (lf 128107132035269) (lf 140754468831420)) (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 15101272217) (lf 3473689)) (node (lf 10330573011789929414664) (lf 104465886920854) (lf 7181492323) (lf 3457353)) (node (lf 53328528793625) (lf 106115691372719) (lf 68726792429613) (lf 3473789))) (node (node (node (lf 13221568645) (lf 13892943916) (lf 13221568645) (lf 13221568645)) (lf 11208532105) (lf 6241755149) (lf 140203706269886)) (node (node (lf 11879587985) (lf 123158724870216) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 68725987057693) (lf 3326245)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 127558718357668) (lf 3211615)) (node (lf 123705863954585) (lf 35738356162593) (lf 7449960495) (lf 12080021511))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 10994736881380318601250) (lf 1695943) (lf 3252619)) (node (node (lf 10182728842672787832836) (lf 17047347326) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12953460881) (lf 69825498701915) (lf 3424565)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 15638257893) (lf 3506533)) (node (lf 8265006124671490523280) (lf 1153027620231053472) (lf 202317522141232) (lf 15033171975))) (node (node (node (lf 9887797121271134789636) (lf 105565599039546) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318390292621) (lf 14832836805) (lf 3195149)) (node (lf 30238650343447) (lf 1387137825643986964) (lf 12986944728738600517712) (lf 3350935)) (node (lf 86441664369572614550798358) (lf 69823350956079) (lf 15906726059) (lf 3506545)) (node (lf 55528894341157) (lf 1026932878649892996) (lf 8389615675) (lf 10201096216)))) (node (node (node (node (lf 10872733828) (lf 123155772080156) (lf 10872733828) (lf 10872733828)) (lf 30239724199971) (lf 8560262142083443769480) (lf 2089087)) (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 15101272265) (lf 3277083)) (node (lf 119307280507017) (lf 104465886920854) (lf 1876069) (lf 3195211)) (node (lf 35736342732817) (lf 140200686117023) (lf 130307900350637) (lf 3383707))) (node (node (node (lf 13221666949) (lf 126455380754476) (lf 13221666949) (lf 13221666949)) (lf 15637717129) (lf 14832738501) (lf 17249067233)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 4362477615) (lf 16980386013) (lf 3309863)) (node (lf 1286173) (lf 106115557187741) (lf 56631493189671) (lf 3375457)) (node (lf 123705863938201) (lf 1441187619047604256) (lf 69826438291503) (lf 12482723847))) (node (node (node (lf 9740205138888510980100) (lf 102266795671606) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 129205167038635) (lf 53331750395977) (lf 3326211)) (node (node (lf 10537345173) (lf 16912449622) (lf 10537345173) (lf 10537345173)) (lf 3557187619) (lf 69825364451415) (lf 3359031)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 15638257865) (lf 3424615)) (node (lf 6644080675) (lf 811075) (lf 811059) (lf 15435874311))) (node (node (node (lf 95118293049477) (lf 13893058618) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 52232775721031) (lf 3244303)) (node (lf 47832446984211) (lf 12617949348) (lf 12986944728738332016672) (lf 3473729)) (node (lf 14966595743) (lf 69823216705591) (lf 7315742821) (lf 3424627)) (node (lf 10773348923200854310916) (lf 98531217785703672605851654) (lf 8255135803) (lf 10201251864)))) (node (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (lf 10847144907794593103878) (lf 1925327) (lf 1720444884832075838)) (node (node (lf 3288604689) (lf 15033172035) (lf 3288604689) (lf 3288604689)) (lf 11879702695) (lf 6241869851) (lf 3490077)) (node (lf 972865490711134356) (lf 11585104751532957909034) (lf 1603340847750594596) (lf 3457357)) (node (lf 53328528744465) (lf 140200551866543) (lf 130307497500845) (lf 3506559))) (node (node (node (lf 73735) (lf 102266661453876) (lf 73735) (lf 73735)) (lf 1044931881714614408) (lf 14832738445) (lf 17249050817)) (node (node (lf 1220629) (lf 15034081376) (lf 1220629) (lf 1220629)) (lf 4362477585) (lf 139103322218653) (lf 3326251)) (node (lf 10478164982626875818004) (lf 139100906021045) (lf 1612345298024710182) (lf 3490145)) (node (lf 106113677861009) (lf 141300197744817) (lf 7449976913) (lf 1105987))) (node (node (node (lf 10268844169) (lf 12214460470) (lf 10268844169) (lf 10268844169)) (lf 1053944579064430763) (lf 53331750363153) (lf 3482023)) (node (node (lf 99516339626117) (lf 138553498501216) (lf 99516339626117) (lf 99516339626117)) (lf 3691405331) (lf 140202833862815) (lf 3506487)) (node (lf 4228128799) (lf 1564735) (lf 1908937) (lf 3285391)) (node (lf 11476967587) (lf 11953832472922519257092) (lf 2097384) (lf 17046683655))) (node (node (node (lf 139271) (lf 126456320278586) (lf 139271) (lf 139271)) (lf 8707655931444491223180) (lf 1540279456911376406) (lf 3457297)) (node (lf 100066162565254) (lf 1499191) (lf 8302034753247350751392) (lf 3178821)) (node (lf 12819095703) (lf 69823216672799) (lf 68726792478765) (lf 3252619)) (node (lf 99517413499043) (lf 1646665) (lf 208915598884956) (lf 138548666662936)))) (node (node (node (node (lf 78582687194285503361908741) (lf 105564659515436) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12282355879) (lf 6241787981) (lf 140754603065566)) (node (node (lf 10805715085) (lf 17046683715) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 53332555816989) (lf 3391779)) (node (lf 1269787) (lf 105015911211163) (lf 130307766132901) (lf 3473751)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 1135037413930401964) (lf 10469212167))) (node (node (node (lf 1122439) (lf 12080242740) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 647239) (lf 3162371)) (node (node (lf 15944596496389) (lf 15436734566) (lf 15944596496389) (lf 15944596496389)) (lf 12953460911) (lf 139103053652125) (lf 3457327)) (node (lf 121506840682651) (lf 106115557138605) (lf 1071984270166769830) (lf 3375461)) (node (lf 8264866511433774596240) (lf 869299194305052832) (lf 202317522370640) (lf 1105999))) (node (node (node (lf 24740957888517) (lf 125356540198966) (lf 24740957888517) (lf 24740957888517)) (lf 11068532859376786292772) (lf 1008921229322190992) (lf 3383707)) (node (node (lf 810733705035423876) (lf 139653278580836) (lf 810733705035423876) (lf 810733705035423876)) (lf 29140480991253) (lf 53332690051105) (lf 3440955)) (node (lf 6375596059) (lf 69823350956091) (lf 7449960547) (lf 3408241)) (node (lf 29140078338083) (lf 13490495621) (lf 17181769944) (lf 98966247473176))) (node (node (node (lf 1302673) (lf 109964048269376) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 53332287348761) (lf 3227925)) (node (lf 18143619768329) (lf 1396146124410372118) (lf 9445746396616225063072) (lf 3342663)) (node (lf 18144022470681) (lf 106115691405495) (lf 8389501005) (lf 3375485)) (node (lf 11611185285) (lf 12101424440460528091144) (lf 141304224653501) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 128106595131529) (lf 140754468700348)) (node (node (lf 1695903) (lf 125357211287616) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 1777865) (lf 3490073)) (node (lf 10330573015638421454856) (lf 12752183462) (lf 6913024035) (lf 3490121)) (node (lf 53330676293663) (lf 106115691372703) (lf 59930162339885) (lf 3506557))) (node (node (node (lf 10000375941) (lf 11543429164) (lf 10000375941) (lf 10000375941)) (lf 15637733541) (lf 7315496973) (lf 17249067261)) (node (node (lf 14027071633) (lf 125357748158536) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 68725718491165) (lf 3211559)) (node (lf 102815008792731) (lf 104466155389082) (lf 129757741613220) (lf 3244383)) (node (lf 123708011454623) (lf 1441187619047604256) (lf 8523735143) (lf 12080701492))) (node (node (node (lf 40133852209157) (lf 126455917625396) (lf 40133852209157) (lf 40133852209157)) (lf 96218878664867) (lf 1827023) (lf 3260675)) (node (node (lf 10182836931262867980292) (lf 15033172054) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 864788446912544912) (lf 69825498701911) (lf 3473717)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 15638257893) (lf 3539301)) (node (lf 1335331) (lf 1153027620096835744) (lf 202317387923504) (lf 15033491552))) (node (node (node (lf 86321394720901) (lf 12482797626) (lf 86321394720901) (lf 86321394720901)) (lf 103915460059301) (lf 14832836757) (lf 3326221)) (node (lf 47830836387863) (lf 169328347742228) (lf 106389051217826615441096736) (lf 3375425)) (node (lf 10805829787) (lf 69823350956063) (lf 16040943787) (lf 3539313)) (node (lf 55528357404677) (lf 1630279) (lf 8523833451) (lf 109961363914776)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 8560262142083443753096) (lf 69827243663455)) (node (node (lf 2214731785) (lf 13422362691) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 15101272217) (lf 3326235)) (node (lf 88520954912905) (lf 104465886920854) (lf 55531981545509) (lf 3244363)) (node (lf 53328528777233) (lf 105015911309487) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 13221798021) (lf 138550008840236) (lf 13221798021) (lf 13221798021)) (lf 15637815433) (lf 15906480325) (lf 17249067201)) (node (node (lf 1812111379) (lf 704591) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 15101304989) (lf 3326247)) (node (lf 51129237069845) (lf 139101174472891) (lf 61029808136231) (lf 3408225)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 110621361574202983892762670) (lf 12483354682))) (node (node (node (lf 9731907717) (lf 105565330604086) (lf 9731907717) (lf 9731907717)) (lf 102816082649251) (lf 5436448841) (lf 3350935)) (node (node (lf 99516071190661) (lf 17046683734) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 69825364418591) (lf 3408183)) (node (lf 1302559) (lf 139100905906333) (lf 15638241481) (lf 3457383)) (node (lf 2886000675) (lf 1613893) (lf 203417839222834) (lf 15436144742))) (node (node (node (lf 112711552966797) (lf 12482953274) (lf 112711552966797) (lf 112711552966797)) (lf 130304812884109) (lf 52232641372183) (lf 3260687)) (node (lf 47832447049751) (lf 12617949332) (lf 12986944727638820388896) (lf 3506497)) (node (lf 10671579287) (lf 69823216705583) (lf 8389501035) (lf 3473779)) (node (lf 11611185315) (lf 98531217821735768159698950) (lf 2072701) (lf 123155503644696)))) (node (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (lf 11745419427) (lf 15705161932) (lf 1720444884831944766)) (node (node (lf 5436088337) (lf 15301640259) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 6376087579) (lf 3522845)) (node (lf 972861642219094152) (lf 11585104751532957909018) (lf 1603336999258325028) (lf 3359063)) (node (lf 53330676293657) (lf 140200551866527) (lf 139104127393965) (lf 3539327))) (node (node (node (lf 188423) (lf 105565196386356) (lf 188423) (lf 188423)) (lf 127554490237064) (lf 15906480269) (lf 141304224555201)) (node (node (lf 15944596496403) (lf 15301640271) (lf 15944596496403) (lf 15944596496403)) (lf 11215908654132681342992) (lf 16980353229) (lf 3391789)) (node (lf 10478164982626875768844) (lf 103916399599773) (lf 1612349146650951718) (lf 3514795)) (node (lf 123705863905425) (lf 141300197744801) (lf 7449976881) (lf 13422362631))) (node (node (node (lf 13490069641) (lf 13893025846) (lf 13490069641) (lf 13490069641)) (lf 1053944579064422562) (lf 5436416017) (lf 3514795)) (node (node (lf 10537312389) (lf 139653010145376) (lf 10537312389) (lf 10537312389)) (lf 3959840803) (lf 123160269275294) (lf 3522871)) (node (lf 6375612447) (lf 35738356244535) (lf 1925227) (lf 3309935)) (node (lf 11476983971) (lf 11953940561512599404548) (lf 2097368) (lf 17046757502))) (node (node (node (lf 385031) (lf 138550948364346) (lf 385031) (lf 385031)) (lf 8707709976289488486540) (lf 12617996333166656798742) (lf 3358995)) (node (lf 1253401) (lf 34638307581975) (lf 9445746397716005191840) (lf 3227973)) (node (lf 14966579351) (lf 96114251527134608856825886) (lf 8389501029) (lf 3449251)) (node (lf 125905692565667) (lf 44535120453701) (lf 1711436586065690716) (lf 139648178307096)))) (node (node (node (node (lf 9463472261) (lf 11543273516) (lf 9463472261) (lf 9463472261)) (lf 15503646887) (lf 6241755205) (lf 140754603065534)) (node (node (lf 10805715081) (lf 13422420040) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 68725718605853) (lf 3178789)) (node (lf 32437673631771) (lf 104466222637226) (lf 129757943210180) (lf 3490135)) (node (lf 106113677910173) (lf 9371810785588751483038) (lf 1957999) (lf 10470088732))) (node (node (node (lf 1237127) (lf 13893009460) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 778319) (lf 3187075)) (node (node (lf 29139004497941) (lf 16912449615) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 1135030266232406172) (lf 3178801)) (node (lf 88521223348365) (lf 106115557138589) (lf 127558852591782) (lf 3391845)) (node (lf 8265006124671624773784) (lf 1153027620231151792) (lf 202317522370608) (lf 1695879))) (node (node (node (lf 42334217805837) (lf 126456051843126) (lf 42334217805837) (lf 42334217805837)) (lf 11068532859376786292748) (lf 1810649) (lf 3178761)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 169328347856932) (lf 53332690018385) (lf 3522875)) (node (lf 4228112407) (lf 35738356211759) (lf 8255299691) (lf 3441009)) (node (lf 55528357404707) (lf 15369609413) (lf 8523849851) (lf 100065759117336))) (node (node (node (lf 1433745) (lf 12885549120) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 48934106505241) (lf 3375385)) (node (lf 48929945329673) (lf 1396149973036613654) (lf 6913040483) (lf 3375433)) (node (lf 35736342749213) (lf 106115691405487) (lf 8389500973) (lf 3391869)) (node (lf 15369347237) (lf 12101460469257547055112) (lf 141304224522429) (lf 102265050841116))))) (node (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 8560262142083443769540) (lf 1153060608667254972)) (node (node (lf 1695919) (lf 126456722931776) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 14564270233) (lf 3522841)) (node (lf 10330573015638421438472) (lf 12752183446) (lf 7181459491) (lf 3539273)) (node (lf 35736342732825) (lf 140200686117047) (lf 68726792233005) (lf 3539325))) (node (node (node (lf 13221601413) (lf 123156845821996) (lf 13221601413) (lf 13221601413)) (lf 15637815463) (lf 100344827939109294114897932) (lf 141304359002337)) (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (lf 35737416622125) (lf 12839366271999406604316) (lf 3227943)) (node (lf 10604478619) (lf 106115557187765) (lf 1062977070777794724) (lf 3318163)) (node (lf 88521223381137) (lf 175926223028272) (lf 7449927727) (lf 12214255623))) (node (node (node (lf 40133852274697) (lf 138550545711156) (lf 40133852274697) (lf 40133852274697)) (lf 102816082665643) (lf 1958095) (lf 3285391)) (node (node (lf 86321931657349) (lf 15301640278) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 53332690001951) (lf 3506485)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 15638257865) (lf 3359079)) (node (lf 2617548835) (lf 565315) (lf 1007715) (lf 15301640199))) (node (node (node (lf 95117487743109) (lf 109963645616186) (lf 95117487743109) (lf 95117487743109)) (lf 130304812916909) (lf 14564237461) (lf 3162383)) (node (lf 47832447000599) (lf 103915996881045) (lf 12986944728738600517664) (lf 3408193)) (node (lf 10805829783) (lf 34638576148527) (lf 130857723322538) (lf 3359091)) (node (lf 55528894275589) (lf 56630687899719) (lf 8523833435) (lf 10201194520)))) (node (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 12175328519692063703106) (lf 69826438225983)) (node (node (lf 3288473609) (lf 1695811) (lf 3288473609) (lf 3288473609)) (lf 91277957943850287122169894) (lf 14564270233) (lf 3375389)) (node (lf 119307817394313) (lf 1531963) (lf 59930162274341) (lf 3260747)) (node (lf 53330676293661) (lf 105015911309471) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 139649520484396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768164659336) (lf 13758931085) (lf 141304358772929)) (node (node (lf 1812127763) (lf 1695830) (lf 1812127763) (lf 1812127763)) (lf 4362477613) (lf 139103322218701) (lf 3195179)) (node (lf 51129505521685) (lf 103916399665325) (lf 1612349146651181126) (lf 3440993)) (node (lf 123705863938193) (lf 175926222913568) (lf 1076488969238724782) (lf 12885426183))) (node (node (node (lf 10268778629) (lf 12214362166) (lf 10268778629) (lf 10268778629)) (lf 129205167022243) (lf 6510223437) (lf 3416479)) (node (node (lf 10268876933) (lf 125359358771296) (lf 10268876933) (lf 10268876933)) (lf 3959873587) (lf 105785658228184424664121374) (lf 3424567)) (node (lf 2214846491) (lf 9298023808194401632412) (lf 1908965) (lf 3506535)) (node (lf 87650737709102135901454371) (lf 55530505183301) (lf 17248887001) (lf 16912449543))) (node (node (node (lf 918820095555379332) (lf 123157785346106) (lf 918820095555379332) (lf 918820095555379332)) (lf 6936768500368374268044) (lf 1540282755513507910) (lf 3293455)) (node (lf 100615985504407) (lf 12148048020) (lf 141302345375905) (lf 3522881)) (node (lf 12819095707) (lf 69823216705567) (lf 7315742765) (lf 3506547)) (node (lf 12148056227) (lf 113263121064070) (lf 1711436586065690716) (lf 125354526933016)))) (node (node (node (node (lf 1409392645) (lf 100067101294636) (lf 1409392645) (lf 1409392645)) (lf 12282290339) (lf 1679437) (lf 1720444884026638398)) (node (node (lf 5436219409) (lf 15435874371) (lf 5436219409) (lf 5436219409)) (lf 16040468655) (lf 1810525) (lf 3440927)) (node (lf 972865490711134344) (lf 11585104751532957843482) (lf 13134568224772871192612) (lf 3408215)) (node (lf 53330676293649) (lf 140200551833775) (lf 1135037413930598604) (lf 10200743943))) (node (node (node (lf 319495) (lf 12080144436) (lf 319495) (lf 319495)) (lf 127555161342088) (lf 1695823) (lf 17248821441)) (node (node (lf 29138736029715) (lf 15302516836) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 14832738461) (lf 3457325)) (node (lf 88521223397525) (lf 139100906021037) (lf 130857454854342) (lf 3539297)) (node (lf 123708011454617) (lf 141300197728417) (lf 7449747505) (lf 13422878792))) (node (node (node (lf 13490135177) (lf 12214517814) (lf 13490135177) (lf 13490135177)) (lf 1417261) (lf 6510223377) (lf 3522821)) (node (node (lf 12147990677) (lf 126459138850916) (lf 12147990677) (lf 12147990677)) (lf 3959840787) (lf 1843297) (lf 3359035)) (node (lf 2080595991) (lf 35738356244527) (lf 7449976939) (lf 3342703)) (node (lf 93469629776035) (lf 13758963909) (lf 1900760) (lf 85772107743256))) (node (node (node (lf 9961593105864873607174) (lf 139650460008506) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709974640019669132) (lf 1777753) (lf 3522835)) (node (lf 18143619768341) (lf 1396149973036711974) (lf 9445746397716005126304) (lf 3342661)) (node (lf 14966841503) (lf 96114251527134608588390430) (lf 7315693645) (lf 3187075)) (node (lf 125906229436579) (lf 44535120437257) (lf 1711436586065690716) (lf 94568469331996)))) (node (node (node (node (lf 10000343173) (lf 109962706092076) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 7315497029) (lf 140754602934462)) (node (node (lf 11879456905) (lf 13893173320) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 68725987057741) (lf 3195173)) (node (lf 32437539397651) (lf 104466222637210) (lf 129757943210148) (lf 3539287)) (node (lf 123705863954589) (lf 9371810785588483047582) (lf 7449960551) (lf 11543085063))) (node (node (node (lf 1368199) (lf 12080300084) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 909391) (lf 3195139)) (node (node (lf 29138736029701) (lf 16913129596) (lf 29138736029701) (lf 29138736029701)) (lf 11879686289) (lf 1826911) (lf 3375413)) (node (lf 121508719763613) (lf 139101174472885) (lf 1071984270166769830) (lf 3424613)) (node (lf 8265006124671624773776) (lf 1153027620231151776) (lf 1657385143260282928) (lf 704519))) (node (node (node (lf 9887797112474236461060) (lf 138550679928886) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786243596) (lf 1777861) (lf 3227913)) (node (node (lf 30238247673875) (lf 139653412798566) (lf 30238247673875) (lf 30238247673875)) (lf 169328347856916) (lf 53332689952801) (lf 3277119)) (node (lf 6375596055) (lf 35738356211743) (lf 7449960491) (lf 3457393)) (node (lf 55528894275619) (lf 13758931077) (lf 8389615723) (lf 102264782405656))) (node (node (node (lf 1695889) (lf 13893107776) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 53332287234073) (lf 3408153)) (node (lf 10330320810210796666888) (lf 11437260579116744491030) (lf 7181475939) (lf 3408201)) (node (lf 53328528793629) (lf 106115691405471) (lf 7315497005) (lf 3416479)) (node (lf 12148056197) (lf 12101460473106039095304) (lf 139104127525053) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139a471c2af074d 0x13b2472c49b0982 0x11c2473c44f0942 0x14c2474c0ed098e) (w 0x11ca475c20f0b4e 0x2a476c0e708f6 0x172c17b48ef83fe 0x23ce0e9800a91e3)) (q (w 0x222477c1ef11dd 0x1af247ac1af033e 0x1b0247bc6670eee 0x1b2c17c48f98efe) (w 0xc326864a91f7 0x23f62f185f08c97 0x180247fc6510d85 0x1dcc38649018956))) (q (q (w 0x240e001840f0c82 0x1bba482c4b50829 0xb1c16f46ef8cb2 0x242616482dc920f) (w 0x1b14485c7610e81 0x19063218640921b 0x1de433446438006 0x243e00180770c7e)) (q (w 0x1b2a488c7750dd1 0x245637289138f16 0x1e2c3a3491785ee 0x2a48dc73b1233) (w 0x2476177820503e6 0x1df248fc4890ba9 0x248e37389218efe 0xb2416f49258752)))) (q (q (q (w 0x24a647f8780924f 0x24ae16485f705be 0x1732496c1950751 0x1d243b4c64f0ed2) (w 0x6940dc8088925f 0x24ce0ea82209263 0x139a49ac1e305b9 0x193433849378946)) (q (w 0x24e637d867180ee 0xbea49dc06904f1 0x35c178493d859e 0x199c3bb865c927f) (w 0xbe2025c0770096 0x17324a0c2cf06aa 0x2224a1c65b0ece 0x3441774945836a))) (q (q (w 0x25263c5877a928f 0x1d9e2e685f30ece 0x19fa4a5c3870c3d 0x1b224a6c6c10efe) (w 0x5e41d446c98cb2 0x7dc103800a929f 0x81e3c586e483ef 0x1c624a8c58f0829)) (q (w 0x25563c789538eea 0x87429e495788e2 0x1b3e3ba86ce92b3 0x12e4304495b8f1e) (w 0x25462c4895092bb 0x11c24afc4c509cd 0x2a4b0c65b0e2a 0x1dd43c749638052))))) (q (q (q (q (w 0x1e2c3c449658e96 0x7de0fb82ee92cf 0x1b524b4c54f0a3d 0xcfc17646d58cb2) (w 0x1d2e3ba874a92d7 0x1d62103c2070f11 0x24843ad496d92ce 0x25c6230852492df)) (q (w 0x25ce29184670bad 0x1cb24bac6e7075d 0x139c4bbc77d0efe 0x25ee24485d692f3) (w 0x1bb4399c7350e65 0x25fe48b83a692fb 0x248c1d7498186c2 0x26162a185d29307))) (q (q (w 0x148a4c3c4b90c09 0x1bbc1d7498988be 0x196c37283a69317 0x5cc078498d8d96) (w 0x1c2a4c7c3050612 0x1dc20786690ef2 0x169c4c9c59f1323 0x1b2c3c5867c932b)) (q (w 0x18524ccc101132f 0x1e2c3ac499b86d6 0x267e2328604933b 0x1caa4d0c171024d) (w 0x153c2ed49a392ce 0x1aa63a986a8934b 0x269e41a8633108d 0x2a4d4c33f0c09)))) (q (q (q (w 0x1dd439f49ab8f5a 0x26b63d8800a8e7f 0x176a4d7c3d90a39 0x18c42ed49b18c66) (w 0x176e24785da9367 0x15444dac3d90a45 0x26e60fe8522936f 0x1aba4ddc3d90aa2)) (q (w 0x1e8400546af8ef2 0x26f647c86e68f43 0x2a4dfc5910c05 0x1b9c1d649c18f4a) (w 0xbba4e1c73d0c9e 0x1dfc35a49c583f2 0x271e1ec85268d6b 0x175a328c6510e5d))) (q (q (w 0x7bc17549c9891e 0x27363bf873c9397 0x171428c89cf8eb6 0x274e15d808893a3) (w 0x1a5235bc7610d6d 0x123c4d846958cb2 0xaec10d82369363 0x275e1c1830293ab)) (q (w 0x2224ecc2170611 0x277614a89db82d2 0x2224ebc21b13ad 0x10d403749df86fe) (w 0x13b221ac26f04e2 0x243428a49e18e5a 0x27961c3861c93c7 0x175a4f3c6330ba9)))))) (q (q (q (q (q (w 0x1d843c149e9890a 0x13be27781be93d7 0x17c24f6c5e30be5 0x25d24f7c5dd0b06) (w 0x23bc17749758c9e 0x1b064ba86c093e3 0x12344d9497585ca 0x27d61a482ea93e7)) (q (w 0x10ae216842b0c01 0x27de2b484970c01 0xbc24fcc1f313e9 0xd0c30249fb83e6) (w 0x194c36282e493fb 0xa6c04446538e82 0x28060fe823893ff 0x452501c339063d))) (q (q (w 0x18942e84a058196 0x28162448a04940f 0xc1a504c21b0111 0x154c4f44a0b86f6) (w 0x26764ce8746941b 0x283e11b81d10471 0x28461c4838b0111 0x1854509c9670ef5)) (q (w 0x12e41a28604942b 0x193e32789e0942f 0x75a4f0c0d713e1 0xbdc18982090476) (w 0x286e25986049433 0xc1a2edc5530bb5 0xce43024a1d8722 0x27fa510c4b9143f)))) (q (q (q (w 0x59418f832302d2 0x288e262861493ff 0xc724efc37d13bd 0x19343884a25849a) (w 0x196c36b83148c9b 0x28a61b5888a944f 0x28ae1c983950111 0x1812516c20105dd)) (q (w 0x165420a4a2f8c4a 0x19543494a318b1a 0x1a4e1c6831c8cab 0x28ce16783550629) (w 0x75a385c70b081d 0x18a43014a35842a 0x28e62d285ba946f 0xc7a349c2470d25))) (q (q (w 0x1a4c0448125071e 0x28ee2e485f28d27 0x13ba51ec36b05f1 0x248c1d544ef82ce) (w 0x6a40d58882947f 0x290e48682dc9483 0xc4a522c5c90c29 0x13f42984a478bd2)) (q (w 0xff404883f89493 0x6f403d81c29497 0xa8c14e831c837b 0x1e020e1c5610b62) (w 0x24a42f84a4d8eea 0x17c2527c2c905c6 0x152c1f74a518bba 0x115c2e2454b87e2))))) (q (q (q (q (w 0x243a52ac2b314a7 0x144a52bc20f041a 0x131430b4a5989fa 0x1c242074a5b8b4a) (w 0xa5c044463d8c7a 0x244c3bd42978146 0x1e243c586be94bb 0x25264a486d68f13)) (q (w 0x22252fc361074d 0xf842914a6181de 0xcfc51b4a638406 0x18ec3bb867894cb) (w 0x22233cc0030186 0x29a60b58a678146 0x19b633687530dbd 0xc7a1bcc07706f2))) (q (q (w 0x1e2c38a46df86f6 0x12ac240846894d7 0x1c243bb866094db 0x113c22b840f00be) (w 0x6544c185f08e13 0x2606163898094df 0x29c628985c70be1 0xbea39ec73d0efa)) (q (w 0xe9a539c035006e 0x178c1aa85f11246 0x78c2a4882a94eb 0x29de288851909fa) (w 0x178c1b58a150be1 0xabc2be8a74942b 0x25160d1894494f3 0x29ee19b824b04ed)))) (q (q (q (w 0xe94488c9110d01 0x1cd43424a7d8202 0x2a060b6812894ff 0x2a0e14c81d504a9) (w 0x191e20786470e1d 0x85c182470f8e42 0x2a1e29288da950b 0x181a544c5450a3d)) (q (w 0xc12303c3430c66 0x61c1d44a8b86a6 0x1c36386840e951b 0x2352547c45109d9) (w 0x25f42764a918c62 0x2a5631985d29527 0xeaa54bc21d0609 0x151c2e84a998dde))) (q (q (w 0x196c07388fa9537 0x5c60b881288cb7 0xb8a54ec0d705d9 0x3441764a9f921a) (w 0x2a8e27e852e9543 0x25340834aa587ce 0x19a63348076954f 0x20ba32cc6590d0d)) (q (w 0x1dd4340468784f2 0x2aa62ba85f08d03 0x1d02555c47f151d 0x624276474193d6) (w 0xad447b807693d7 0x2ab62ba851091ef 0x2abe16082b90111 0x236a558c3e70a65))))))) (q (q (q (q (q (q (w 0x39c17c4ab38aea 0x2ade10b898e956b 0x17c455cc96f0b89 0x2ace2a78ab29577) (w 0xc2255ec34705d5 0xb1c16e4abf8412 0xe9448a8ab49583 0x1022561c355059e)) (q (w 0x1026247855300ae 0x17dc562c7410a25 0xba22fbc5c90b96 0xa7c4ed4ac7867a) (w 0xffa4edc309060e 0x2ad44664ac988a6 0x2b0a565c2cf06aa 0xb1c17d4acd855e))) (q (q (w 0x2b461838860959f 0x253416f4ad3858e 0x1cf256bc10715ab 0x24441d7473d8efe) (w 0xcbc1784ad9820a 0x2b7648a83a895b7 0x253407f4adf956a 0x2f456b40ff85be)) (q (w 0x1c442074ae195a6 0x2b8e25185f28e23 0x1bbc1d44ae58bc6 0x237c1f388cc95cf) (w 0x1c042eb854907fe 0x1144276872f0eea 0x28340bc80431156 0xea2574c497021e)))) (q (q (q (w 0x1bb4239853305ea 0x1e2c39a87150e8e 0x1bf4382886107ce 0xf342008307119a) (w 0x237c22884fd08d2 0x175c2a7854911b6 0x59c0bc804315d2 0x43c50688ab02d2)) (q (w 0x964343410f821a 0xebc16e8569054a 0x4fc25c88e10bf2 0x1e143768179092e) (w 0x158c543413f8d8e 0x20bc192893504a2 0x21dc09f8149066a 0x1b2c36382f906aa))) (q (q (w 0x19f4342878b0e6a 0x20c0bc80e7020a 0x1dea09fc16502d2 0x4fc56842599232) (w 0x2b4c00e8021000e 0x16400f802302ce 0x135c0de809d0faa 0x283408787f50742)) (q (w 0x76466804302d2 0x8400e82ef1091 0x1f540878059003e 0x212200eca0d013a) (w 0x7c01082ef15c2 0x68c40987f500b2 0x230c00e88d511ea 0x2740bc80430faa))))) (q (q (q (q (w 0x28340b481670106 0x7c0868058803b 0x10c570410d813a 0x6843fa816702f2) (w 0x5a4445819d1026 0x1144327877c821f 0x128c2f185f5027f 0x174c47088771566)) (q (w 0xba419f83b7064e 0x164010810f1092 0x24c40d0881311aa 0x5e4461888b033a) (w 0x4344558083013a 0x7600e87d5141a 0x2332086c4791199 0x68c3fa810f88fa))) (q (q (w 0x22ac00e810d11aa 0x194438c401d941a 0x5a653586fc821b 0xf9c1dbc3f908de) (w 0x154c02b840c8beb 0x1dcc32f440d891e 0x194606e84728c9f 0xa32fc7730de9)) (q (w 0x52a342c7770c76 0x1852343c069034e 0x130423746cb8bba 0x1c5612481d68deb) (w 0x1c660f6824904dd 0x17ca3a3c56504a1 0x1712361c6c3149a 0xe64044477d88a2)))) (q (q (q (w 0xb0c4e94931872e 0xe141c18088949b 0x1b0e2ee86c2950f 0xc1c18280ef1411) (w 0x111c221853e9413 0x14860fe852095a3 0x21bc43b84c510d9 0xdd4336807695a7)) (q (w 0x19b63bc869e86eb 0x13e234fc5dd0be5 0x170a27cc4450882 0x1e2c47d4ae18b3a) (w 0x199c3bb869891f7 0x138c1fa846e8d33 0x1a6634c807687eb 0x2ba626684cb1321))) (q (q (w 0xc7a575c1fd04f1 0x92c18e4aed824e 0xf401f830295df 0x2bce0fd822e95e3) (w 0x9d257ac92905c9 0x1aca57bc4310866 0x103e120840f0c9a 0x1a22326c31b04dd)) (q (w 0x190609180030c82 0x1a72344c2490639 0xc0f5863b0eee 0x277605189dc8c77) (w 0x1b7236bc78b0dad 0x1e1c18a86dd8de2 0x2bee25f862295f3 0x9c2279c4f31165)))))) (q (q (q (q (q (w 0x8ba57ec23b0ad2 0x18fc0014aff809a 0x2c06073886c8c7f 0x2c0e10480e705f5) (w 0x11c2582c59d0c45 0x16945244b0781ce 0x111422084f29613 0x1d1e14e874689e7)) (q (w 0x16c226ac44509a9 0xfc11045b1888e 0x16be22385ae8443 0x3ca499c2991265) (w 0xf407840f3807a 0x1166220845881e3 0x16222dc44108b5 0x111453440598076))) (q (q (w 0xa5e223829694d3 0xfa2585c3910c45 0xe41f543e98072 0xfb601c83ec87d7) (w 0xf4a024c0330091 0xf1c1ea43d3878e 0x133e21e84ce87ab 0x16b2268c43d09a1)) (q (w 0xf2c28445ad887e 0x84e01b82128a13 0x28f2108c0370421 0x2942774a3d859e) (w 0x13be2c68a7a814b 0x27fa025c0330095 0x111c0e149ff810a 0x1c2621c87088387)))) (q (q (q (w 0xa1fac47907e9 0x192400146458c8a 0x6e32b801a8007 0x1da324c66b00ed) (w 0x19bc03b46578cce 0x266339809880ef 0x2c2333c6750161 0x1a5c0b140b18cee)) (q (w 0x73e34d81ce82c7 0x109a147c6bb051d 0x1ce428444278e26 0x19ae3b585cc8a13) (w 0x1732337c7710b99 0x1db42e646738ede 0x199e3c586668b9b 0x1d3233ac7610e05))) (q (q (w 0x1d843af46778ec2 0x2663b080988d2f 0x109a147c761051d 0x1cd438244278ec2) (w 0x1aee39a871c8d37 0x73a36cc77f0db1 0x1dd438041cf8efe 0x19ae3ba866a8e03)) (q (w 0x6a35cc6f10d71 0x1bc4058401b8de2 0x195e3bb86568163 0x18fa331c7790cc5) (w 0x1de4385463f8ef2 0x1be63b986f88de3 0x1a8233dc7730cf5 0x1dcc35346a18ee6))))) (q (q (q (q (w 0x14263b985088d4f 0xa322c7530c89 0x1c9c03b40038e4e 0x1996371866480ef) (w 0x1a8a346c6e30d19 0x1b8c35646a38dc6 0x1ace37186b28d5b 0xfa2370c6e30dc1)) (q (w 0xf241f543e98792 0xfb61e483ec87d7 0xfaa1f4c43b07d1 0x10ec1f643eb8876) (w 0x1b8e3de800a87db 0xfc21f7c44307dd 0xfc49943f18886 0x1c163d9800a8e07))) (q (q (w 0x2a018c0310015 0x1ef420a470b8f76 0x152e221854a8e27 0x2a38ec7b70015) (w 0x1f2400547278faa 0x1ce63ce800a8e6b 0x2a3a6c7cd0015 0x1ea400547538f82)) (q (w 0x1d863cc800a8ebf 0x2a3b5c7d10015 0x2044ff476d8f8a 0x1dc62f18a4e8edf) (w 0x7aa349c3350d25 0x190c34e870d0b02 0x9c03747738d0a 0x924371808880df)))) (q (q (q (w 0xb1c17b4775848e 0x1de616382f88eef 0x127425285df0e19 0xc823bfc5f90be2) (w 0x277c044878b824a 0xae619482b90582 0xc723ccc04d0151 0xb34321479d8722)) (q (w 0xe4419247b38596 0xb7c47c86cc8f6f 0x9e23ddc2c70ef2 0x1f061f0802d0b2e) (w 0x75a499c2bd0775 0x27fe12481ed042e 0x293e382870b121d 0x2642394c6710e51))) (q (q (w 0x243a53dc2ab0ada 0x77c44988b10f86 0x1a41374b0d919e 0x5b40794b0f866a) (w 0x128c0c781329623 0x2c5648881069627 0xfb258bc2af0b89 0x11ca49cc43b1272)) (q (w 0x2c6e3698b198d76 0x220a58ec6331351 0x187a58fc6330c62 0x21b2590c353097e) (w 0x1ac41204b23956a 0x2c9e2af8b258006 0x1a0a594c44f1321 0x7cc1754b2b8cea)))))))) (q (q (q (q (q (q (q (w 0x18cc312888a965b 0x130c2648990965f 0x2cce380878e9663 0x1d7259ac4fd0a65) (w 0x1be41f54b378e02 0x169430943eb8c92 0xd6c1d382071673 0x16742de4b3b8bd2)) (q (w 0x2cfe4aa846e967b 0xa842d84b418c22 0x215a2d8c5370a7a 0x17a459c4b439446) (w 0x2d1e2f48a22968b 0x16f25a4c7330ec5 0x29ac33e4b4b939e 0x10525a7c471169b))) (q (q (w 0x61c4054b5190aa 0x5cc0784b53832a 0x8245aac3050612 0x2d662b085ae96af) (w 0x288a5adc83d0829 0x14525aec5e906b6 0x273437f4b5f8e8a 0xd8c1b2864896c3)) (q (w 0x2d962ce853696c7 0x249a5b3c9bd0751 0x2cf430e46c18d82 0x2da64de83a6967b) (w 0x2aba5b5c87f0829 0x2db61e283bf070a 0x16f25b7c5890c11 0x13fc2894b7192da)))) (q (q (q (w 0x16dc30b4b738ad6 0x16943084b7589d6 0x2de634b86c496ef 0x2d125a4cb490b85) (w 0x1aa43454b7b86b6 0x73424a81230426 0x184c06f80e30516 0x291c18a8b7b0c2a)) (q (w 0x1b5c4b38a3d05ee 0xb3c1d486e51226 0x182224ac5e906aa 0x16a4309468b8b22) (w 0x2df62f4836d0d53 0x18425bfc3cb1285 0x18525c0c43f087a 0x4025c1c15302aa))) (q (q (w 0xea25c2c18102be 0x13aa5c3c18106b2 0x1fda5c4c439087a 0x170a5c5c3490696) (w 0x1ffa5c6c439087e 0x4125c7c33f0696 0x1d825c8c0350066 0x63c1d44b9381a6)) (q (w 0x2e5e0c684ec972b 0x2e661b983710cd1 0xc1a5cdc58d16b5 0x2e7e2388b9d81ba) (w 0xbe25d0c8bf0829 0x6041d44ba386d2 0x2e9e0c88648974b 0x26425d4ca6b08e5))))) (q (q (q (q (w 0x2eae45a88950f8e 0xc52539ca730f4d 0xcec3fb415782ae 0x1c3c2534bad867a) (w 0x1c3e0e58942894f 0x2ebe0c180e30209 0x26425d8c191075d 0x184a5d9c7c31126)) (q (w 0x1abc3344bb586d6 0x2ee62b98818976f 0x1bc45cc86a91321 0x1e6c40089908d53) (w 0x140628086429733 0x2e8a5ddc2090609 0x14425d1c2cf01c6 0x53c18a4bbd89fe))) (q (q (w 0x24ea5dfc3590752 0x22c45d9493b8582 0xda41b386489767 0x2f0654383be86d3) (w 0x2ad25e1c62d0ba5 0xdac1678b4712b6 0x115c2278994978b 0x4ca4cac5c50b7a)) (q (w 0x250a5e3c11d02f6 0x34c3af455b8ab6 0xd0440a4bc98ff6 0x25b42e14bcb8ff2) (w 0x48c3468710979b 0x2bc18983150ab2 0x24a44f640af862a 0x17c44b785ba979f)))) (q (q (q (w 0x2f4e262861097a3 0x2f5648587830be1 0x25be528896f0b79 0x18444b6c96d0b75) (w 0x2f6619e87fc97af 0x2b6a4c1c9830bf1 0x1aec2374bdb81a2 0x1aec2384bdd8e9e)) (q (w 0x18fa5f0c6d317bf 0x243a5f1c2d105a6 0x75a5f2c0e501c2 0x87c5304be7849e) (w 0x87e5438305060e 0x1b42530c5c90c25 0x8245454be98cee 0x18433186689517))) (q (q (w 0x2fae099813502b2 0x7e45f6c32f05d5 0xb1c1b082f897df 0x7560ea825097e3) (w 0x7525f9c1e705c1 0x4c58a41d58532 0x4e05f8975075e 0x15f41d589230be1)) (q (w 0x1a5c3754299855e 0xeac5fac5c5162b 0x2fe6157857d17ef 0xea25fdc5530bad) (w 0x2ffe1af8bfd830a 0x49a600c66b0f01 0x300e192831d0656 0x301642585e310bd)))))) (q (q (q (q (q (w 0x11dc603cad309cd 0x2c541d74c0990de 0x303633a87309817 0x26aa607c6250ba9) (w 0x2f4a608c1ff03de 0x189430e4c1396e2 0x305e35d874e982b 0x4024b9c20112e5)) (q (w 0x21ac4824c198312 0x306e5a68472920b 0x174260ec47d10d9 0x12144334c1f890a) (w 0x18142c689049843 0x12042ea4c238c06 0x309e06c89aa984b 0x2ea2614c9430d7d))) (q (q (w 0x18c46124c2b87ce 0x30be15185ae985b 0x1f7a618c4810ba1 0xb0c1e24c338912) (w 0x274c1de4c35835a 0x30d45e08a87033a 0x2f065ee852e93a7 0x144a5eec48913cd)) (q (w 0x30de2bc84fd0ca6 0x153c4388c3983c6 0x2f41a18819152a 0xd143fe833f1066) (w 0x219a61dcbdd0fbe 0x30ec4394c3d8aa6 0x14ba61dca950a92 0x169451c8c3f933a)))) (q (q (q (w 0x18741c584d49883 0x181448285610c36 0x11441f38c4110ee 0x154c438886709fa) (w 0x2a54616886f0a9e 0x30ec31986030ad2 0x1524439490590da 0x241654a89051877)) (q (w 0xb92621c195075d 0x121454d4c45817a 0x311e2bc85bc9537 0x307a624c9bd05bd) (w 0x25f41d64c4b8aa6 0x187425f835309d6 0x2d242754c4d8c36 0x245648a87789693))) (q (q (w 0x30fc2e14c4f875a 0x314e2a485d298a3 0x186c30e817709a9 0x16742d2887718ab) (w 0x315e6298873185a 0x153c4388aa510d9 0x246462988730ba6 0x114462b85c30eb2)) (q (w 0x30b44378c4b10ce 0x18042b08c2e98af 0x30be43b861b0c3e 0x40262cc18f09d1) (w 0xd343fe80bd15aa 0x21bc0ca80e71846 0xb1c4828863185a 0x12fc2628c2e95ab))))) (q (q (q (q (w 0x30be6298c2d10de 0x1cac62dca6b08dd 0xea262fc4eb18bb 0x30bc1bc84971526) (w 0xf9c62f84c7098a 0x1eac434886d15aa 0xabc40c82ab0566 0x312c433845118ae)) (q (w 0x175423b8c5310e6 0x218c616886f032a 0xd246114a93920a 0xabc40c8a931066) (w 0x2a4e482886318ae 0x2a4e549891f0fbd 0x11ec49689610dc9 0x308e22f851c95ab))) (q (q (w 0x39c617c47b08e1 0x2ca622b8b2898af 0x318643684791879 0x179c3084c6390de) (w 0x11dc63185d698cb 0xf9c59f4c63985a 0x21bc4368ad314b6 0xa941174b3f90ee)) (q (w 0x2cfe59f886698cf 0xe9a634c0c905d9 0x31b63ca8c6b8dde 0x2cc449c83cf07f1) (w 0xf3c2884939898a 0x31c62f3899098df 0x144259fcb3f10e5 0x15dc1e78a39139e)))) (q (q (q (w 0x2cc2639c45109fa 0x169459c86170bca 0x15242a98b3e98eb 0x189461685d718c6) (w 0xe8c2e14b3f9526 0x1e44399869709d6 0xacc5a44c778f26 0x153c4384b49832e)) (q (w 0x2d244c88c7318f3 0x31dc30885e50bce 0xd943d5886510d2 0x2b4c2d2845106c6) (w 0x30b42eb8c6310de 0x21dc4828863167e 0x31ba59fca930c4a 0x262c39b4c6f8aee))) (q (q (w 0x31ce1a686089317 0x30ea63bc50f0b89 0x2d2259fc5d7167e 0x2cfc61e4b4988ae) (w 0xaac1d64b3f8bae 0x7f45444c7b86c6 0x14bc48c86fc98fb 0x148440c4c7f87f2)) (q (w 0x170c2dd82af0ad2 0x30b43128ad29903 0x29244384c839526 0x82410e81fd10e6) (w 0x2f4a642c2370472 0x15ac43689910bce 0xf3420f8c8110e2 0x1eac43288690802))))))) (q (q (q (q (q (q (w 0x32140218c210b76 0xa94157884b1032 0x185c2e1836106ca 0x1cac4b389191692) (w 0x1cc434b872f0e02 0x13ac39b86ef18f6 0xd8452282f6883f 0x14e4104821d1096)) (q (w 0x107c2ce85a510e6 0x13ac395891312ce 0x2d262f28c70883f 0x107e20f84511841) (w 0x16a41558bcd0c2d 0x6546194bcd86c6 0x21dc4378c83083e 0x30b448288630c4a))) (q (q (w 0x2a4c59f85cf18c6 0x24166368616883f 0x2a4e1d68b150b81 0x14da59fc59118f9) (w 0x198402f4c2187de 0x7e44fa405f8cae 0x25f64be84ea8cc3 0x27d659c85c70a5d)) (q (w 0x30ce10482af1301 0x1de2624cc491259 0x114427549999332 0x31b655783bc98c7) (w 0x2f4a60bcc1708e9 0x16942ee83ff1666 0x21bc43b847908a2 0x45c31b862d0086)))) (q (q (q (w 0xf9c20f88750baa 0x2cce43688670912 0x1eb459981b313b5 0x247a599c55310d6) (w 0x16944b74c718c5a 0x1a745ff865698f7 0xaac3c381e90dde 0x7a64c185f90566)) (q (w 0x1a7652883611249 0x11e45e9895508e9 0x3744368ad307ce 0x18b459988770b4a) (w 0x5e408b4b3389ae 0x1314263837898fb 0x320e2ee8aa89903 0x30762a98c1d10cd))) (q (q (w 0x318623b8c610bad 0x30ec552c5a51549 0x21d4528877b1232 0x31e2642cc79083e) (w 0x32166428c878aea 0x18ac43b855310ce 0x107c43a8c6110de 0x322643684770bae)) (q (w 0x24c2551c5a51545 0x28141838113013a 0x1bf4535847301ba 0x2ccc1f383f90c72) (w 0x322443587ad08a2 0x1ff40658469079a 0x21bc20f88750946 0x10c63e4b33892e))))) (q (q (q (q (w 0x11cc1ff84ed01ba 0x1e1453587010e66 0x17cc63ec77b0f02 0x322420f88751666) (w 0x154c43383e708a2 0x21d2599c5d710de 0x175c643c41f190e 0x31f663e85f89917)) (q (w 0x188c338808b1261 0x12fc263859d0b4e 0x11a41e685f518fe 0x128c38887fd0196) (w 0x322c63e8497093e 0x1eb43d5886510d2 0x322420f887510d6 0x30f41f3845110ee))) (q (q (w 0x171c2ee85df0bc2 0x21bc20f88751666 0x138a599c86d0bae 0x30ea61ec5ef12ee) (w 0xffa599c5d71666 0x169c6284c3b87ce 0x12245994c7d87ce 0x322e2a485d69667)) (q (w 0x323e5998c8d891a 0x15d4552825914a1 0x2ce44b2853484b3 0x21cc12c8c789923) (w 0x21d43158877191e 0x175c2a98867083e 0x2cce4368b33091a 0x31e62ba8a1314a1)))) (q (q (q (w 0x162647c5751575 0x8e449d85270046 0x24ee2a782bd03fa 0x324e30c82a30739) (w 0x263a29fc5490a7d 0x24da64acb330f5a 0x3544d549378312 0x32662288a38992f)) (q (w 0x326e20f8a5110e9 0x32762a781fd0461 0x13f422883e71881 0x15242a9887310ce) (w 0x310620f88750aea 0x320262fc45118bd 0xea452a8c9f8b4e 0x246437786970a5e))) (q (q (w 0x1cc639587370e62 0x1bbc2978c9f0751 0x327e3ac87651232 0x16ec4c9c2ab1325) (w 0x13b424f8c9f0b8a 0x1cc626384c10e62 0x177460489770be5 0x302620f887510ee)) (q (w 0x17ca64fc9670d95 0x16844c8497992f2 0xf6c4d54ca18b52 0x128c3fe8c9708d2) (w 0xaac64049ab892e 0xea41d784e7192f 0xbcc3d58869032a 0x21b459987df1912)))))) (q (q (q (q (q (w 0x32962ee8b769947 0x329e316887715a6 0x153c0fe89c71275 0x206443889c78682) (w 0x15a42be85750ffa 0x24843998c9b126e 0x1694308878d0f26 0x18b443b8ad30bba)) (q (w 0x1f7c644841f10ea 0x87443984d71666 0x12144d54c9b992a 0x21d42738c6310ce) (w 0x325c1d749ab883e 0x177c2f84c978752 0xaac53d89911953 0x32a62b68ca89957))) (q (q (w 0x21d2656c62d10c5 0x32b2657c41f0bf2 0x138c2768ad3032a 0x113c65787850e66) (w 0x107c43a849f0af6 0x135c59987df1912 0xebc1598ca2995b 0x1e1c3c286ef0e66)) (q (w 0x328e59987df032a 0x2464298821d10e5 0x115c2d98c970dca 0x1eac43484ed09ce) (w 0x8244368c8905e6 0x2ccc3ef8195192a 0x328c2f985c70bf2 0x11c22d9c41f10ea)))) (q (q (q (w 0xacc53d8c9701ca 0x1cdc53586ef075e 0x17e42f085b30e56 0x21944348ca30be6) (w 0x21b464482f30f56 0x65420f8875195a 0x317a2d9cb330fbe 0x21cc4338ca387ce)) (q (w 0xacc64b821d141a 0xbcc3d58869075e 0x65464a886d1912 0x26aa64bcb330fbe) (w 0xacc6558217098e 0x32243d5886510d2 0x6546568c9510da 0x16cc24c8b330fbe))) (q (q (w 0x1b9c490841f10ea 0x32be64b86ed0e66 0x325464482171355 0x1ccc59987df032a) (w 0x170a4d5cc970dda 0x32c610e88730b4e 0x21cc43380471875 0x32c44c8821d141a)) (q (w 0x32bc4d584c709b2 0x248438086971952 0x325c37386e90dd6 0x32243d5886510d2) (w 0x2ccc3ef8c9510da 0x21d42d98cad0932 0xd944c845b3883e 0x326c43149ab86c6))))) (q (q (q (q (w 0x26bc43845b38b66 0x2cce52885690aea 0x2fea644c1d905c9 0x16cc4378c958902) (w 0x107c6428874992f 0x21dc43685d7190b 0x21bc240862b1937 0x16ce64b88670b66)) (q (w 0x174a55ccab90bf1 0x2a1c6364c978a9e 0x3022636c1ad033a 0x59c1834c098902) (w 0x120426a861e995b 0x32be2d98cad0baa 0x219c4368c850ba5 0x16cc658c5d5090a))) (q (q (w 0x21dc1c38cae9967 0x3dc16f4caf9966 0x187c25f8c6308e2 0x172453586c90e66) (w 0x2aec3ac87650ec6 0xa94228857d0b8a 0x32cc43b83870786 0x1f7c23b841f10ea)) (q (w 0x1214433886d123e 0x16cc2ea848110de 0xaf41e14cb3995e 0x128c0c48c09070e) (w 0x20645b683410ffa 0x1f7c4378caf1966 0x1eb42ea891f0902 0x16cc20f887510d6)))) (q (q (q (w 0x21c42ba85c49813 0xebc375854f0d2e 0x32be0ca841f10ea 0x13f41f3873118bd) (w 0x314c43888730aea 0x114465782b30a9e 0x1f7c433886f032a 0x11dc242848110da)) (q (w 0x21a42ea85d3123e 0x16cc17987ab10ca 0x3024431841f10ea 0x1ecc05b82de8e63) (w 0x302633486490c7e 0xb7462fc0bf0f65 0x2a9c1724caf85ca 0x1eb455b8c26954f))) (q (q (w 0x2fe60ca8bf8984f 0xd4c5fc838710c5 0x8940fc83051032 0x310443b8c2705de) (w 0x1f7c436886f08a2 0x107c43a891f0902 0x174c2a988670baa 0x325c43887311066)) (q (w 0xf9c23945b38b66 0x131c26089908e63 0x309e62e84e297f3 0x175262ec9210e2d) (w 0x5a423a4cb38c5a 0x32de2d28c90996b 0x264265cc5430bad 0xebc5ff835d032e))))))))) (q (q (q (q (q (q (q (q (w 0x15d428c4cbb874e 0x177c3778cba997b 0x2aec3b28499093e 0x1b2a65dc5c51572) (w 0x24843c785f309b6 0x32fe2ee86cd0d9e 0x12442ab84210e21 0x1b2c3098a510be6)) (q (w 0x248437289670bba 0x12643864cc18dce 0x330e2f985f10842 0x331624f857b0bf1) (w 0x32a466185e10e22 0x330443b862b10de 0xbe405586430c96 0x21d43d5886510d2))) (q (q (w 0x244c2d9884b083e 0x330637389210dca 0x15ec0f586a30e21 0x2642351c5750afa) (w 0x1a8c2fc849f14aa 0x32a40e386eb0d2e 0x17ca663c6e71242 0x332e24c8cc98bc2)) (q (w 0x21dc315886f198e 0x33041ae836106be 0xb7416f8019038e 0x21d43d5886510d2) (w 0x1b9c49088f9083e 0x33062d9884b058e 0x640e384990d45 0xb7c5288ca90be6)))) (q (q (q (w 0x177449088f905ba 0x18b431b887710de 0x21944348cc110c6 0xb1c373841f10ea) (w 0x11a2351c5b31096 0x247a660c3cd092e 0x32c08946a38d46 0x1dfc33c4cc78352)) (q (w 0x21c40ef85750c86 0x21a424485d70a9e 0x107c43a87ab10ca 0xb7c05580190fbe) (w 0x1f7c35182fb05ba 0x248447c86e51226 0x16cc42582c70dce 0x34460882ee8d47))) (q (q (w 0x15242d288729823 0x1a8c6088832999b 0x153c2eb46a38fbe 0x326e2448c9a9823) (w 0x333e10481d90461 0x17ca668c1f91579 0x31762f086f518ba 0x2d862888b6107f1)) (q (w 0x29ac49086f51955 0x1241ff86fd0dfe 0xf9c5b083cf07a2 0x193c27e845108f2) (w 0x21b415582b30c92 0x152464388731976 0x122460885d710e2 0x21bc431845117fe))))) (q (q (q (q (w 0x326c48f862b0c5a 0x1eac43288690d46 0x16cc425841f10ea 0x122460846a38fbe) (w 0x334e5098b389937 0x272266ac9671671 0x219c3ef8cd78aa6 0x24842f846a38d46)) (q (w 0x336e24c85f899b3 0x2dc266ec0cb08d1 0x337e59c85a50aea 0x338659c85a516e1) (w 0x17c2671cb0105f9 0x18ac2e84ce58b92 0x2dc65b8861299cf 0x1a040ca80e70209))) (q (q (w 0x1204374886f10da 0x16cc42585d7074e 0x256c17e4ce98d46 0x268c2734ceb8c26) (w 0x1aec6174ced8c2a 0x21bc5698a230f26 0x16cc42586a301ce 0x107c43a85dd0c16)) (q (w 0x2cce4908b32985f 0x19dc17d85cb0a65 0x11cc38f871b0daa 0x33be073847d07ce) (w 0x107c43a8637194d 0x33c631b8c24994f 0x1a0a679ca6b08e9 0x33d608285c50d2e)))) (q (q (q (w 0x11d2267c723099d 0x314c23e887307ce 0x21dc3168c4b10ce 0xd7c1b9816110c6) (w 0x38c4898a6b156a 0x33de2d9884b0d46 0x41431684770ba9 0xdcc0a9886310ee)) (q (w 0x212c35180e306be 0x18dc2ec4cf98b66 0x21dc26686ca99f7 0x21bc2a985d10c56) (w 0x11dc23e847b10ce 0x1b3c3c7841f10ea 0x33dc33e8cf9156a 0x33f62d9884b0d46))) (q (q (w 0x33f4082815508e1 0x33e455a86d30d76 0x1a8c0718cf70cfa 0xf1267bc5b31096) (w 0x218c3fe8637067a 0x1a8c0bc818102f6 0x33e631585d482f7 0x29ac23884cd10ee)) (q (w 0x38c0bd81050cfa 0x33dc16388330d46 0x4120bdc5b31096 0x60c2638b4f969e) (w 0x21bc240817a99ef 0x212c35180e319ee 0x2834433417b8b66 0x21b4351817b08fa)))))) (q (q (q (q (q (w 0x15ec53d417b854a 0xb7267bc2b314f7 0x127c4c84cfd83be 0x17c42fc8ca90bc2) (w 0x33fc2608a7a99ff 0xea41ae82b318c6 0x1a0449086e90e5e 0x21a407381050cfe)) (q (w 0x16cc42587ab10ca 0x107c43a819502f6 0x219c43686a308fe 0x310443b417b941a) (w 0x17542eb88710c5a 0x412620c86d1822 0x16d45e94cff8cb2 0x254c490878f14a2))) (q (q (w 0x2b4c23885dd0e2e 0x39c20f887510ee 0x21b423d85b31096 0x17e2680c4d70d46) (w 0x248423a810509b6 0x1c1c37f8a6b0cb2 0x11441f38c3b0dfa 0x2f0c6298c8710e6)) (q (w 0x21d44338d010c5a 0x16cc42580e7083e 0x2834351886d08f6 0x129a0bdc17b10c6) (w 0x184c24884210aae 0x1e3c52885f30d96 0x1b3436780bd1242 0x17740738ab50f76)))) (q (q (q (w 0x32144334557858e 0x12042eb8c858aa6 0x340643b886f10da 0x5ec437848119f2) (w 0x1d063a08a5082f7 0x33e640c858310e1 0x21d43158c8310ed 0x6c41e24d03883e)) (q (w 0x307467d4d058c6e 0x1a8c23b8c6110de 0x21cc6438ce0983b 0x18dc2408c5319f6) (w 0x341e20f88750bba 0xd4c0dc8a1110ee 0x1eb431b83bd078a 0x2d3a684c17b10d6))) (q (q (w 0x30bc1a983bb02f2 0x39c4378c1d098a 0x1a8c684886d1096 0x114467a4b4f8b66) (w 0xf14643886702f2 0x21dc3168bc3141a 0x21bc43680e7169e 0x16cc4258c1d1a12)) (q (w 0x187a5a7c17b0d46 0x18b450883bf14d2 0x25e260ec2c30576 0x1ff463084a315a6) (w 0x5e40d2819d10de 0x177416182bb0112 0x1eb44358c1d10ee 0x69620f8875169e))))) (q (q (q (q (w 0x33d626b8c2f10d9 0xd4c67a8d0710dd 0x307443b817b077e 0x6945a787ad10d6) (w 0x33345068c20834b 0x329c5e988730b3a 0x21bc20f88750bba 0x30863d6863710da)) (q (w 0x64c2708ca10b81 0x126424f8cff09c3 0x1e543c689210bde 0x1eac43288691842) (w 0xaf440c857d02f6 0xb0c15d8089029a 0x21ac60e88770bba 0x318420f8875169e))) (q (q (w 0x18dc43680e710de 0x212c35187ad034a 0x25843ac4ca78b66 0x21b456980e7194e) (w 0x69431b886f18c2 0x21ac3d68b4f183a 0x69635185b31096 0x127c2708b010209)) (q (w 0x1eac43288690932 0x5ec35185b31096 0x1e0c34b87870cb2 0x107c43a85dd0be2) (w 0x1ccc60344e198c2 0x30223d6c4d70f0a 0x3dc0ed877906e2 0xb1c16f82dd017e)))) (q (q (q (w 0xcf41a088331032 0x1eb40c981890ffa 0x1eac432886909c2 0x16cc425860b0d46) (w 0x1e1c364877b1226 0x21d40d285dd0be2 0x31845d78c61083e 0x196435185b31096)) (q (w 0x21d42ee85f10f0e 0x321461844e1883e 0x21b4270886f0c6e 0x1eb62408cfa89c3) (w 0x127c1a08bb91321 0x17cc0c987fd0932 0x1cac3bd8105126e 0xdcc1b889610cfa))) (q (q (w 0x21b456980e7185e 0x212c3d5886510d2 0x182c0d286a30b66 0x318420f88750bba) (w 0x138464387ad10de 0xffc59b85c4834b 0x21cc43383e708a2 0x2f0c2a48c870aa6)) (q (w 0x5ec4378c6110da 0x18b461281a510ee 0x4120d2c1a510ee 0x1a0443680e708f6) (w 0x21bc0ca83af0dd2 0x5ec35185b31096 0x2cf2270c1a510c6 0x18ac24085d1190e))))))) (q (q (q (q (q (q (w 0xe9c1a9836110ee 0x1a0c34086970dd2 0x218c0bd85b31096 0x33a23d6c4e1034a) (w 0x6944318361190a 0x2c062d9884b02f6 0x112443985f510cd 0x13ec2a48553097e)) (q (w 0x21dc31585d109ea 0x12b423483cd1602 0x1eb408180b30902 0x2b640bc81870ffa) (w 0x13840d2886302f6 0x16cc42586a301ce 0xe9c59986e68207 0x154c673887706c2))) (q (q (w 0x40c23b847d10ce 0x5ec35185b31096 0x107c43a81a510c6 0x3092081c86d09c2) (w 0x696437817b8c56 0x1442270c6a31886 0x219c27e85c507ee 0x321c2a9887310e2)) (q (w 0x120467385490a9e 0x1a5c37389cd0206 0x219a1fbc4e10dd6 0x321c2a98cbb08a2) (w 0x21d43d5886510d2 0x175c2d9884b083e 0x3122fac3f710de 0xd746278ab505a6)))) (q (q (q (w 0x127c38689910cf6 0x318c27684c10946 0x39c0ca8ca908a2 0x23a402380450202) (w 0x1214436886701ce 0x219443485f508ee 0x40c2d9884b0f56 0x24843728a6b1226)) (q (w 0x1ccc37486810dce 0x1a8c0ca84e10dda 0x107c43a83f710de 0x17e42f08a7a818b) (w 0x15cc2f843f78be6 0x127c65544e18bbe 0xfde1af83f70932 0x1eac43288691646))) (q (q (w 0x21d404785b31096 0x17d63518103083e 0x23b429585070425 0xb72283ca6b1286) (w 0x141c17d452b838e 0x127c38885df10da 0x21d443288690932 0x3e42d9884b083e)) (q (w 0x1a9c54786a30206 0xd7433886490096 0x1bbc3998bff0752 0x17d43bd87870f0a) (w 0x16cc42587ab10d2 0x3f40ca80c5011e 0x3f608180110d46 0x248437283f70751))))) (q (q (q (q (w 0x212a283c6cd1226 0x17d635185b31646 0x11fc02288e700c1 0x154c2518867026a) (w 0x7e455e82390ffa 0xb7c41982af1032 0x198c36486950e66 0xfdc33487870f0a)) (q (w 0x3f42fa835d06be 0x65428382a50086 0x314081808f0d46 0x107c43a85b31096) (w 0x18643488650f56 0x219c2fb804503d1 0x321c2a984a310e2 0x2af411c87fd0a9e))) (q (q (w 0x20cc157881903f2 0x65403082c705a2 0x107c43a87ab10d2 0x10c35185b31096) (w 0x18606282a50206 0x692062c6c91811 0x2ea439d406180c2 0x82411781d90a26)) (q (w 0x1a8c0738cef07ce 0x11dc15281030086 0x154c4338c871966 0x21cc27e85b31096) (w 0x174c2a7887118a6 0x21b443b88630c5a 0x1d6207ec87700c2 0xf9c22885c51752)))) (q (q (q (w 0x1204436886f01ce 0x16cc42584770d46 0x321c2a9887310ce 0x3f465985d318a6) (w 0x21dc03088630c5a 0x340207eccb100c3 0x8da0d2c6e5125a 0x308443141e9854a)) (q (w 0x259c2d9884b14be 0x17c43c386ef0ef6 0x21d407e80610bba 0x39c4b04507883e) (w 0x16cc425886d15a6 0x3184030860b0d46 0x17c43bd863710de 0x21d407e80610bba))) (q (q (w 0x3ec17e45f5883e 0x17d443183610d3a 0x141c15282370412 0x1a8c2f8877b1226) (w 0x21d42ee81030086 0x16cc4258061083e 0x8040fc8cf88a0f 0x8243bb88330beb)) (q (w 0x107c43a8239046e 0x16cc42581030086 0x212c67186a28bef 0x17d443a46638b66) (w 0x2b0441945f5883e 0x82411a81d90bea 0x297c37388f90cc6 0x10c48985f7054a)))))) (q (q (q (q (q (w 0x212c1b085070206 0xd840d280610b66 0x182c35185b31096 0xaf450041a580c2) (w 0x15f42ba881910e2 0x21d428381a510c6 0x40e0818043083e 0x69631b8c4110dd)) (q (w 0x18e41b08cd31a05 0x21cc43881a510c6 0x40c2a4854f0b9e 0x182c2d9884b01fa) (w 0x107c43a80610bba 0x3ec5b382de80c3 0xf9c23740fd81f2 0x24404684ea8207))) (q (q (w 0x107e00a83d4834b 0xefc1de8cad052d 0x2442e24507870e 0x7f428f4091811e) (w 0x6b40ce80888b67 0x17de0ef86428beb 0x1ecc31f80b905bd 0x14c2331c1df03ce)) (q (w 0x1922351c28104fa 0x58432447ab8d4e 0x9fc27684e7012e 0x4640b381148f5b) (w 0x219e0ba84d490cb 0x62c500c2b3075d 0x1a1437983d294f7 0x1a1626083f487a7)))) (q (q (q (w 0x1bce24d84c309c5 0xb72569c6c905c9 0x2c060f1858319ca 0x27ba24ec49d1991) (w 0x18a430f4b23958a 0xc2e077830a9667 0xb0c15d8a870112 0x2cf622884e2966f)) (q (w 0x17c25a7c209045d 0x75a5b3c5df0ae2 0x299a5d7c29b053e 0x171c5a04a6782ca) (w 0xf9c23c84c51782 0x259c57486149683 0x323c3bd844d08aa 0x2dc42d085a90be2))) (q (q (w 0x2a5b8c5dd0aea 0x201c20a4bb9805a 0x8742a4853c9783 0x2b8e2ee8ae2980f) (w 0x263a610c4a312f1 0x14f402083ef091e 0x263e2a485d7043a 0x27e118809f0469)) (q (w 0x169451c84dd0c21 0x1e0c34b877b12ce 0x2fc022810689bb 0x31060b680f0985f) (w 0xc4c0e4827b121d 0x8e213dc1970746 0x15c11c405580aa 0xdac17f4c4f8aa6))))) (q (q (q (q (w 0x2f7c3a742ff859e 0x2f7e26285a51492 0x16943bd89191491 0x321649089ee98c3) (w 0x321e22384450c35 0x17ba653c34705d1 0x256c5114cb198c2 0x3326073836b05fe)) (q (w 0x32c62ba85dd1961 0x1ccc2f785b909c5 0x16e63c687931242 0x2f4c2db85b51879) (w 0x16e62ee84c50b72 0x2962110ca0f0441 0x18942e94a0f8aea 0x338e1bd83bc999b))) (q (q (w 0xeea58fcb1f11a5 0x283a674c32b0bea 0x20a23a0c5750e82 0x20aa67ac885055e) (w 0xbb267cc887055e 0x18944174cfb867a 0x2cbc4444d01905a 0x2092681cd01055e)) (q (w 0x1f5a683c881055e 0x7bc5e44d098946 0xba25e4c2eb05da 0xd2c5e44d0b83fe) (w 0x15d44b74bc98ff6 0x343e0698d0a9a1b 0x34460f781ff0e4d 0x337a689c2011369)))) (q (q (q (w 0x122c4d94cdf8bba 0x345e0ff87609a2b 0x2922609c5a51825 0x346618289190412) (w 0x337c2de83530eb2 0x1b7a66fc5a50aea 0x33a4161808902da 0xcac18383050436)) (q (w 0x5cc649416d86f6 0x87429c83050612 0x346e2be8a509927 0x194268ec5b31085) (w 0x31041834d1f94d6 0x1340fd82389a43 0x7f440d4d23857e 0x15d45ea8a0e9a4b))) (q (q (w 0x34a60218c3a9a4f 0x1d3a695c5690a3d 0x13f4696c5331632 0x34b62e38d2c9a5f) (w 0x34c610d83970609 0xb16118809f0589 0x34ce27689770bf1 0x148a69ac1890946)) (q (w 0x34d2233c2ef08ce 0x2a69bc45108fe 0xfc1844d3981b2 0x11e43f54d3b807a) (w 0x128c0c78d329a7b 0x167c0468bf89a67 0x1a8c1ff84ed09c6 0x246438087330a5e)))))))) (q (q (q (q (q (q (q (w 0x17e43bd87810f0a 0x2361f384511572 0x1d8261fcc3f0b75 0x78c1714d3f81b2) (w 0x39c60b852e9a83 0x2a7c52c4c1787ce 0x2fda54fc57903c6 0x15e45fbc19508a2)) (q (w 0x3516011822e9a87 0x17d26a3c3490c05 0x35261e283bd0712 0x19ca6a5cc010be1) (w 0x353623986738d76 0x77429981cf0e91 0xb3c27e820d047a 0x8f61c8861c839f))) (q (q (w 0xc126a7c5dd0c21 0x11ba6a8c30902e6 0xf444814d53898a 0x2d9c6614d55879e) (w 0x2ac627e8ab09aaf 0x13aa086c10d08e9 0x24842fc4d5988a6 0x3216642878c9ab7)) (q (w 0x35762a784810bad 0x2d126afc2190a71 0x120431c4d619426 0x35960ff82ea9ac7) (w 0x17d26b3c5a51681 0x35a61de83bf0576 0x2d962288b6517ad 0x274a6b5c21d0a7d)))) (q (q (q (w 0x296a6b6c633068a 0x24644b38a491516 0x78c2bc8a589517 0x35c66b3883e9adf) (w 0x34861968d210dbd 0x318a6b9c4c518c5 0xe341824d758e66 0xdec1824d778436)) (q (w 0x27c02c82349af3 0x1f402c89d4846b 0xfbe02083ee9af7 0x28e2690c37b1a41) (w 0x35f62bc8d6f139e 0xaec6bd80210461 0x2362010c9d50436 0x64c49c49d58afa))) (q (q (w 0x16ec27685a10b52 0x132438086970e66 0x30f43c087830f0a 0x11fc2ee85750bde) (w 0x1624301493988a2 0x35ee2a2853c987b 0x185a57fc1fb15fd 0x310436f496d92da)) (q (w 0x15616180549aff 0x231a6c0c21d1af5 0x20e26c1c8a51ace 0x230c20a4d859ae2) (w 0x11f460d81009b0f 0x15f46ad4c1b87ce 0xf440f385149ab7 0x14c07981168a2b))))) (q (q (q (q (w 0x2b743bb4d8980f6 0x362e22883f895bb 0x3066073847b1831 0x4526c6c58d0c05) (w 0x15c08c840b014a 0x7600e81be814b 0x18126c7c3550f75 0x246459a4d91965e)) (q (w 0x365643280f29b27 0xffc595cb2b0209 0xbba229c4530326 0x36660668d9783fe) (w 0x19be55a86d50cdd 0xebc1ab81970c91 0x1ac3934d9b874e 0xfc26cec3350296))) (q (q (w 0x1042a543f18082 0x1be217806e8a97 0x2e4a6cfc86b0829 0x2eb45e54b938192) (w 0x1dbe03d876e9797 0x32b257fc2bf15fd 0x15446894da18732 0x2ade0048ab68aa3)) (q (w 0x276a00ec09d0039 0x20145cc409d9a76 0xf4e1e383d293b7 0x2cc25ccc5e91991) (w 0xc45274b31887a 0x2ba621e8ae8949f 0x2fe25f2c03517c9 0x10e45944bf9887a)))) (q (q (q (w 0x328621f8ca09653 0x3202636c34118d9 0x11f460b4c81887a 0x33261e38d54982f) (w 0x1f02229c47f08a5 0x131456a47c1804e 0x1eb65c487ac95ab 0x1aa24cacb8d1329)) (q (w 0xacc65546a99702 0x114e0238452971b 0x24ea3e0c3df0f81 0x158c192493b8682) (w 0x4144cb82fc9957 0x344e0f68714932f 0x1daa6aac3530c3d 0x6626d1c9cb1a1e))) (q (q (w 0xa6c1ce41998d32 0xe766a8830503ae 0x63c262847919d9 0x317c6ab46998946) (w 0x23e449082e505ba 0x160424c899098bf 0x17745b38a510be6 0x160424f85f89b4b)) (q (w 0x24b464f86e48b03 0x236c1b0885a993f 0x158e2b1831c9b4f 0x1d7a6d4c24704dd) (w 0x46c5134dab83a6 0x18541468610944f 0x36b60358278851b 0x129e2ac8493094d)))))) (q (q (q (q (q (w 0x1eca6d7c37d0641 0x12d45a84db18182 0x248451d82de9b67 0xdac17b4db591f2) (w 0x218431588589b6f 0x222c31588829b73 0x180c21886049b77 0xfba6dfc6251b7b)) (q (w 0x61c4ba4dc1891e 0x2d0c42c4975817a 0x370e59c88449687 0x2af26e2c5930829) (w 0x359c4434dc783e6 0x3726441887b1116 0x23726e5c4c5193d 0x9ac2b34dcd9ace))) (q (q (w 0x1a4c1cf8baf0546 0x277c515832302de 0xcd40368069082a 0x2ad2135c2490012) (w 0x162c6e242a3858e 0x37162ee8a228acf 0x1c6415f8baf0111 0xc8c135816f03da)) (q (w 0x92419a8009063a 0x373e635876484d7 0x344a686c5a51a19 0x1cfc2894d138432) (w 0x4026e8c7810b96 0x1e04538494d929a 0x374e36288ff1216 0x27ba6eac9bd120d)))) (q (q (q (w 0x2226ebc3a71246 0xfba6eccd511aee 0x152429e8ddb93d2 0x113c63a4ddd8432) (w 0xd4c1c088e11472 0x377e44c88bd0f9e 0x377c674ca2519d1 0xa941588d0511a6)) (q (w 0x22fc135882d0012 0x296c4654d058656 0x16942de875912ce 0x25a60f889689bbf) (w 0x37862b4857911b2 0x234c2b183531bbd 0x147c31b842d0b36 0x7c42a78c970a46))) (q (q (w 0x1d6c4e68d6f11b2 0x211c4168de10b7a 0x35a26efc5a51396 0x30d61958c3513be) (w 0x33a6195800919d1 0x7c42a780551151 0x35bc51c88d908a2 0x1e343c889cd0d2e)) (q (w 0x7c42a7809e80ab 0x35f429888d90412 0x1d6422785c71232 0x1546828c750c26) (w 0xaa4674835313be 0x16946ef82a50562 0x18dc31688d311c2 0xcac4e58847186a))))) (q (q (q (q (w 0x226445e87cf0012 0x20b46f08ddd11ba 0xb1202ac8bf04d6 0x35ba04fc1f10a9e) (w 0x358c60842c59696 0xb1446c8b4b992e 0xabc6f088e10b4a 0x8244bf4ce99112)) (q (w 0xcc44e5497f813e 0xc141c88ce89a0b 0xe84560885f042e 0x35bc3a286c903c6) (w 0x211c45f826b105a 0x33a66ee88dd1a0a 0x33a667480551111 0xabc4c6c98d0eed))) (q (q (w 0x85c42f80551112 0x158c5f383530412 0x147c291842d0b36 0x33a446c81f10a9e) (w 0x211c45f826b105a 0x15e416240559a0a 0x85c4c0885e858b 0x10b42cd8be70412)) (q (w 0x7c42a7851f0a46 0xabc2d282c511b2 0x18ac26a4d63905a 0x188c30e81251bbf) (w 0x153c28f85611956 0xd4c4c64cab83e2 0x85c42f82091956 0xcac44481f117ce)))) (q (q (q (w 0x10b42cd8d05108e 0x7c42a7851f0a46 0x358c470882d055e 0x211c02a832b1112) (w 0x237445f826b1a0a 0x33a446c40559bba 0x31ac3a2405580aa 0x212441782af1ade)) (q (w 0x341418283530722 0x31ae3128986931b 0x2632655c33910c2 0x78c521498d842e) (w 0x358e1638ce99ade 0x32ac6358849105e 0x15419c8d05131a 0x21745b48ac0931b))) (q (q (w 0x93c2b1879d06a6 0x18946df86030b32 0x211467c88df03c6 0x34146ee898d1056) (w 0x142c1d080550672 0x230c312861a8f3b 0x31aa4c6c447088a 0x254428f4b698672)) (q (w 0x2da446d81f10a9e 0x1544c6826b0f3a 0x235c6c188ce8f3b 0x31ae6b3881e92a3) (w 0x32ae1d082af1a0e 0xb14635cc6b1049 0x32ae2d28d851956 0x209c6c1c2af0589))))))) (q (q (q (q (q (q (w 0x32ae2d28cab1082 0x5441e8819700bd 0x11c412f851918c6 0x29ac35c89cd0e66) (w 0x1d643b2875b0ec6 0x114423c85c5179a 0x232445381e3098a 0x20ac4228cf911a2)) (q (w 0x254465588b90f96 0x34140958a0d0742 0x18242b4858f00bf 0x105c6de84bb0c62) (w 0x274220bc26b0672 0x229c0f1844f079e 0x20ac4228cf911a2 0x17c50689511956))) (q (q (w 0x15a413583a11a0a 0x17e20b84150b12 0x166220bc6311435 0x16624e8c1f103da) (w 0x85c38a8217013e 0x104420989d1010e 0x1664157897e813f 0xd8416386891046)) (q (w 0xe8404f8b51073e 0x21420984110c16 0xce4682883d010e 0x257419c841700be) (w 0x1546ee879d0672 0x27e3198c3480bf 0xe7e4408a0d1b91 0x27c3058339082e)))) (q (q (q (w 0x2da4445479d8012 0x27e004809f0f3a 0xaf4191813b0789 0x181464b85990492) (w 0x104c43f86330c06 0xce402f809f0822 0x1b3202acddd00aa 0x2434484405f8db2)) (q (w 0x16660ca869c813f 0x1b8a3cecc871185 0x248c528490d81b2 0x128c4c1492394be) (w 0x248c42a497f831e 0x286e4da889e93a3 0x1cc25b4c3331395 0x290c2894d0581ce))) (q (q (w 0x377636489089487 0x188a6f0c1871585 0xd4c6e24de386a6 0x11dc5ce81049bcb) (w 0x24326f3c0431822 0x2ac17d490d842e 0x367c58588c29bd3 0x104422385e30bba)) (q (w 0x1b8a6f5c413088a 0xb244a14ded83ae 0x13c625584f09bdf 0x1da267dc0d719f5) (w 0xb3c6db4df189fa 0x37ce0fc82e89b6f 0x1b8c3ba81ed04e1 0x37d63de808500fe))))) (q (q (q (q (w 0x1dd26d6c1fb1b59 0x111c6f1477580d6 0x33f43214de3888a 0x37de19982ec99fb) (w 0x9c413c87751781 0xe9c1d482a5031e 0x21403f84130822 0xd545ca47758f7a)) (q (w 0x37e61b08c9e8f7b 0x170a6fdc35b193d 0xcdc4df4dfd962a 0x13e624084f8937f) (w 0x2d52634c34b18d1 0x15f44b741d183a2 0x128c54e8bc092df 0x22cc37389210bf2))) (q (q (w 0x230c6f1862b074e 0x15d420984111246 0x22cc31588c29bff 0x17e42de84a30b4a) (w 0x1b9c37589210d2e 0x7de06881f69c03 0xb92701c34b130d 0x15f42f84db19b62)) (q (w 0x381e0e48b249c0b 0x15ec252c4a50bf1 0x38162f18e049c13 0xbea354c3730d51) (w 0x378c1d34e0b838e 0x1784662870c9c1b 0x190c31588b31986 0x1de43bb80ab038e)))) (q (q (q (w 0x32a444787b9086e 0x241c6438de30032 0x244c47c89211582 0x383e42a86e50dce) (w 0xcd46fa81fb0ee9 0x104c1d4818f1782 0x326c2cb47758822 0x22cc0ca87e90eea)) (q (w 0x1e746f1862b0752 0x165e208860b0826 0x5443bac1c7121d 0xea43bc87770156) (w 0x6444787b9086e 0xa942f685969beb 0x383c70682af1046 0x165e22384451616))) (q (q (w 0x227c45d8d67115d 0x110c22385db0a7e 0x18e43f487770412 0x17b426b8195197e) (w 0x37d265fc8c30742 0x2b04483828b0566 0x1b243bb861314be 0x1e1c48989670dde)) (q (w 0x13ca6fac5dd0ef6 0x17cc24b84f38902 0x177465f88b31bea 0x22ca65fc1791186) (w 0x328448244f389e6 0x65c26d849919ee 0x10dc2bd84f3030a 0x5e4461888f0f72)))))) (q (q (q (q (q (w 0x35ac45d44db892e 0x1dec4b38b3909e7 0x1774221844714a2 0x37d62a28ad0920b) (w 0x259c59c88bb043a 0x136c45b869f0ef6 0x230c2ee89050aea 0x2b4226dccbf10aa)) (q (w 0x136a482c21d0a92 0x1e52568c83d0b2e 0x37d445b4ae795ce 0x1a7456e85750412) (w 0x2ce445d890510aa 0x230c2ee8ad115ce 0x325a568c83d0b2e 0x17b45a54cbf8c72))) (q (q (w 0x34643bd4b4b8742 0x2d2c45b857514a2 0x230c48288bb0b4a 0x2b441a9836110aa) (w 0x165e41e85971186 0xd6c5bd84db15cd 0x165c435883d1186 0x15d427e8d4a89b7)) (q (w 0x264424b868495a3 0xaac2cf88af08d2 0xf3c2e28bd10912 0x1104206889f08a2) (w 0x29ac44787b9086e 0x1bbc5df87850e66 0x2cc3bd86d70592 0xf343c386c9124e)))) (q (q (q (w 0x13f43c0873f0a22 0x17c43c1869714aa 0x165c43585e30aea 0xaac604440d907a) (w 0x10343f48c430d0b 0x223c3dc843714aa 0x1b2469381df03ce 0x1bbc5df87830d2e)) (q (w 0x1dec36b82c90f0e 0x21ac2f185750be2 0x253a206c83d0b2e 0x188427c87e986a6) (w 0x111c20688b30c56 0x1e1c37784db088a 0x21ac2f185750be2 0x1fa427b440d8b2e))) (q (q (w 0x110422284470c42 0x13e62498cf689ef 0x15a42be85b31045 0x2f422d9c8b70a9e) (w 0x114452a89951326 0x1a5c44787b9086e 0x1e1c3778bbf0f06 0x17c43bd86d70592)) (q (w 0x20f42cb886b0bc6 0x153c24c849f1436 0xb740ec840d116e 0x178c2f887870d92) (w 0x20f42cb886b0592 0x22cc31584f68fd3 0x17c43c386ef0fd2 0x136c2cb886b0bc6))))) (q (q (q (w 0x13de20685b3092e 0x19b40f581cb0ecd 0x10dc15982ab0cd2 0x178c3778bbf0f72) (w 0x249c00c877b0dae 0x76428f859b04ae 0x27b43c386c905ba 0x165c43582c909ee)) (q (w 0x103445b854f107a 0x16ce2f684130822 0x30e0f580010185 0x366c0c7867b0d42) (w 0x10dc2d983af1886 0x178c3778bbf0f72 0x249c00c877b0dae 0x76428f859b04ae))) (q (w 0x27b43c386c905ba 0x165c43582c909ee 0x103445b854f107a 0x10362f684130822) (w 0x1034459862b0f39 0x14da206c4db0c16 0x22ec22184470a8a 0x4db881a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(9,26598766346968594762637317),(13,130868728892618215167950853),(14,76775054551653624084242558),(16,8560190076241860485272),(24,10872717319),(36,1188963496839159812),(37,23576710020813959689478148),(42,102815277228156),(44,900803498022609028),(47,2580791),(48,1523770),(55,108312365498509),(59,14942214005766452543494),(70,11419185922101019884112481971754751407649628635142),(72,202317387407369),(76,128451320029296518781566984),(78,927842139358019728),(79,196266785415204),(82,5213153737606118457527893253890196),(87,28683330126454147512456834814838538996538088325143),(88,15975105562108967944211),(97,5923146977392742264197138486566916),(98,589382020818794591037401569767299716530180),(120,10604445847),(121,12215107735),(126,19647332203721133792616457),(127,16020111928430140967780360),(129,12618036868861905264713),(134,13023824702788266934294),(135,1143983580557942809),(159,14056855883913974325280),(171,94905178124557991190716439),(177,126940679326662691903455254),(180,2810185),(182,7600927855913037176966),(184,14966800539),(189,2089185),(204,1947304454500553425822304321011718),(210,12986944728738331500553),(222,1008911880453062808),(225,1144045712897966267),(231,31133566412664003778420771),(232,100616388239512),(234,128654404575399),(244,127554490007601),(251,125906229338246),(259,3137857),(264,1324087980348203042),(265,1324114368627269666),(271,69823067010598546839830662),(272,70126183859674299409686664),(282,8560190061397178253444),(286,1153061708312830135),(300,4686036001307274960969),(309,927844339186688157),(317,1924905699427054138844654218362020541764606029068599607300),(326,1720444884831944751),(327,128452426897000134244384806),(331,1076457628526428294),(332,4612235493320216125472),(337,11437373172956055117849),(348,510089633756252594936701231238),(354,4058747622506614882349),(383,11437553315291882373142),(389,855784545655709849),(436,119686534117683002794442758),(442,2555776748051376657561661292544006),(444,2555776747748960717202868393869318),(462,76773873933023404207931555),(463,1144040764223258688),(475,28413003779757911432544324),(489,22972247214591635689095172),(490,1459221259950268420),(500,179226167279687),(501,252563344724350988826827685894),(502,179227241136199),(503,1638599),(504,1884359),(506,871613154393576503571420618821),(507,517249968874847473924858459855352206852102),(516,110514207752345),(518,932344087301644353),(519,2150158270771006118235230364327970),(523,139103321948317),(527,1459221259950268425),(531,128452353245149422426816524),(533,140754468577477),(538,465518653890705178656339263620),(553,3578997151557035933713),(556,123159329734856),(557,123159329734800),(563,1044961022195441828),(586,38385793115236675270967321),(590,208915598630941),(594,1711436585125912605),(595,2211020359395978209648516473782299),(615,14462814860124271362078),(616,12913288357382577635358),(618,15034212510),(621,1031438126201937985),(622,115154870340786686196981849),(624,208915598762029),(631,9335110950025413558412),(632,9445872500154973225168),(633,1071970524056707174),(636,20771398447066532342024390612902699014),(640,119989614284947483120418820),(643,77380661371280285484114054),(644,14647192232167689969698),(650,13134536697924534312965),(656,1062977070777794733),(661,1387137825644011555),(671,130857387475110),(677,1908935),(680,15369576629),(683,21104029971996780498509908616191320089),(685,1860053723763269682),(689,1067482317055295675),(691,130307497509037),(704,1711436584656314445),(715,932347939283509313),(716,38388006945224994117312537),(726,13503584176538450182190),(727,131407344877742),(728,1144042963783704774),(732,38388006895682650980933681),(742,233104653172786),(749,17181515929),(762,7600927848764735201414),(763,982954919004746136508650536964),(771,1139540462862344365),(797,247607956756579826726766428164),(798,14352044320389790793794),(799,14499438098204019703812),(800,1825580282690812405835944039596036),(801,14647012050793696116740),(802,14794586003383372529668),(803,14794766178158820032578),(804,14610172612439680614406),(805,15089733908562725355524),(806,472949921420412164803229081740),(807,3252489),(808,1540314091594899526),(809,196266382622740),(810,3514653),(811,14351918195407746891782),(812,3547417),(813,15237402452140222726169),(815,3252549),(816,16980025517),(817,8053089726611606117099180201844742),(818,3350797),(819,15237235799160585879571),(820,14462598659850004201478),(821,231455385731122),(822,3219749),(823,36875853451931893033746457),(824,15089787958356128956422),(825,188574432247858),(826,3481929),(827,3481959),(828,163418362088262686699541282820),(829,3252501),(832,3449113),(834,3434420939639644749683349256953638294986473476),(835,66497856833785376866992273),(836,855787295844180131),(837,1139536614571606189),(838,3350811),(841,62266579616690819971547270),(842,3547421),(843,3481969),(844,2576175541549400047359819294162973),(845,3514697),(846,4686036004053637849120),(847,208915733127260),(848,3252517),(849,1612345298024538159),(851,3252519),(852,519972560624343499848986184133241045385222),(854,3350823),(855,3219755),(857,3350827),(858,3416365),(859,3481901),(860,3547437),(861,3514711),(864,2398342471100536193044),(865,169883070341212),(868,3547445),(869,1720444885033271358),(871,3449143),(874,3547447),(875,3383611),(876,3416379),(878,3547451),(879,869298094726373530),(880,3350847),(881,13892862084),(887,3547457),(888,14499618272979467206722),(889,106390158035981287140491293),(890,12618009845614873600070),(892,3252551),(896,3449161),(897,126456052408487),(898,10872717379),(900,262472608100405034159400132612),(901,10872717391),(902,14610298737421724516418),(903,1860053719669055523),(904,15053020595190753755202),(905,15705145479),(906,842268249215500451),(908,6936818041613744103564),(910,109962035494984),(915,139648849444990),(916,12949965645805820968966),(920,12618036865563303157782),(921,3514721),(922,125355198283876),(924,89070911914012),(926,1878069771338817572),(927,3449189),(928,572025879065829412),(931,131403183644834),(933,3449191),(934,126454709911654),(937,10872717398),(943,100066430844982),(944,89070643478552),(947,563017030208028722),(948,229256362475570),(949,138549337817212),(950,123156175028320),(951,103366643687583),(952,4612172439626294001684),(953,1393944955634238029669111417706056277599240196),(954,12961311711839042777250506621497425924),(955,1396149973036736550),(956,1396149973036736534),(958,1657384043010400304),(959,119697676230353639839383581),(964,3137845),(965,7010609527555322273949),(972,7674638256168252833925),(974,17181565054),(976,94568872706092),(981,10883930309550351187974),(982,8032705742153564118512365650313222),(985,14647012061241271173124),(987,1148520721598988442),(989,279253417023684628),(990,11806353092076055748637),(992,76170960599260626574221445),(1074,972864940955304072),(1075,15034212503),(1137,175926223028269),(1138,106389051204313617468227613),(1139,12986944725439058542621),(1140,12618009843965538787359),(1141,1612345298024587311),(1142,12618009843414642122777),(1143,12148056198),(1144,1396170314471628838),(1145,94019318235268),(1146,8301962670360853979270),(1147,193137990749621265948722987014),(1148,3416373),(1149,1860020734655873046),(1150,208915598770235),(1151,3449141),(1152,140754468831457),(1153,2150158270771006118228631549427716),(1154,15503843511),(1155,169328482099220),(1156,169328750534692),(1157,3481957),(1158,932345740327706773),(1159,1582191371073917402547305542893572),(1160,2629913),(1161,3383607),(1162,1445689568937811990),(1163,1445689568937787430),(1164,3383655),(1165,2941285),(1166,99517413359750),(1167,2097305),(1168,3416445),(1169,4686036004053637849136),(1170,209461327675424),(1171,169328750534676),(1172,3121461),(1173,37783433354950488090910740),(1174,1441205211435089945),(1175,197370525270066),(1176,9408767324130752200838),(1177,869299194305028256),(1178,1387164214124494893),(1179,106390084249006641569308697),(1180,172884213652326751530160130504031968894982),(1181,71335072866874920239603864),(1182,1396148323769171990),(1183,103366241058973),(1184,1396151622572630038),(1185,227057339220018),(1186,8301962670360853946502),(1187,12148048025),(1188,3121467),(1189,1153061707239137463),(1190,11400484171913575448596),(1192,8486529217780159340644),(1193,3449175),(1194,3137879),(1195,1724930340235698198),(1196,127558852591799),(1197,3137847),(1198,139104060145821),(1199,106390158035981836896362528),(1200,1860038329056813078),(1201,90720582148230),(1202,3137895),(1203,3383679),(1204,15839568035),(1205,139101174407316),(1206,4685968450061173653566),(1207,572025879535157293),(1208,129757741351061),(1209,127558718234773),(1210,2398315446753187569689),(1211,3121505),(1212,37783433305411993916342304),(1213,1900697),(1214,11843246596168339816480),(1215,4612172460517820334109),(1216,4685765758938132119590),(1217,4612172457769041264672),(1218,17181761765),(1219,140754468438173),(1220,127558718529700),(1221,194068164771872),(1222,16980238462),(1223,1892535),(1224,2150158270771006118235229424582662),(1226,7464194160325719286939221154316294),(1227,217896187293743957622208512008),(1228,217896187293811511616619069460),(1229,14093884496543291498551),(1230,3023207),(1231,1153060607391924373),(1232,14966554779),(1233,3137889),(1234,17181745368),(1235,1157524068602740788),(1236,1153060607593291957),(1237,21103644591356310488466182758950109190),(1238,105563988983872),(1239,129757943210185),(1240,1139538262564020377),(1241,139103792013528),(1242,127558718398628),(1243,15369576612),(1244,127558718357677),(1245,15369576621),(1246,2629941),(1247,1153060608197222573),(1248,98966919217204),(1249,1607820805260312608),(1250,12148121748),(1251,8707894633220059406488),(1252,15570903193),(1253,12617949347),(1254,3416421),(1255,3023205),(1256,62568626351925769468911664),(1257,77378853383192729974186118),(1258,1135032457738616877),(1259,106115154436246),(1260,12282257558),(1261,386269332112014665571836854288),(1262,927846538478362758),(1263,7600927858112328761478),(1264,12147990662),(1265,1391667816771911716),(1266,1153061708312879287),(1267,16980312257),(1268,1900745),(1269,106389051208817216625811481),(1270,208915598639163),(1271,1711437685778587693),(1272,12147916934),(1273,139103792013465),(1274,115465624213971494951764030),(1275,140754467790941),(1276,139100369035427),(1277,846776247359135892),(1278,1153060607593291949),(1279,102816619536547),(1280,175926222782481),(1281,1139515171880018074),(1282,86321931665544),(1283,140204712984792),(1284,7600914342913118437510),(1285,106115422937238),(1286,201),(1287,1603350193733672996),(1288,9408767325230800699526),(1289,3137917),(1290,4686036004055584038967),(1291,140754468479133),(1292,6369444187942954241130943197143090),(1294,140200283398294),(1295,1153060607593242781),(1296,140754468429981),(1297,14093884496543493054526),(1298,855787295844196515),(1299,15237708729900702588978),(1300,9371810715761507786807),(1301,9408767324131020636294),(1302,15369412756),(1303,140204712886460),(1304,139104127402157),(1305,11585104753182225391642),(1306,96218677280931),(1307,1148557009039663292),(1308,1657394489109307472),(1309,208915598639155),(1310,1396185707433091094),(1311,1715907196317204512),(1312,725165861937872960),(1313,3984951637363254509604),(1314,1720444882952634419),(1315,11585127269531094761514),(1316,1612349146651205670),(1317,12101460469257547055121),(1318,927847637989965958),(1319,401132468977764085492573405188),(1320,208915733127276),(1321,1657384043010195473),(1322,1657384043010334737),(1323,17115392637104586048600636859390935044),(1324,1603340847884836900),(1325,14093884486098132590654),(1326,3121463),(1327,1441221704109449264),(1328,1720444884026376243),(1329,15571132549),(1330,1148557009039663285),(1331,7600855791170697257094),(1332,1004400035360940166),(1333,3383639),(1334,139103322013844),(1335,37783433354953237272592409),(1336,14021128846213328445476),(1337,170436516528135),(1338,4612172442925231693872),(1339,107602994903118861514080309),(1340,562985691509088301),(1341,175926222757905),(1342,217897094246408121622296969236),(1343,3514649),(1344,12483518615),(1345,128655344099495),(1346,12752183459),(1347,7600927858112060326022),(1348,129757876101284),(1349,1022593785491939923664283902039),(1350,1441187619047448601),(1351,12986944727638820331552),(1352,1157564759190519904),(1353,33249444896445932046254112),(1354,16980443329),(1355,15503704247),(1356,1950094376940470304),(1357,17181761737),(1358,12617949341),(1359,3800484171886946000916),(1360,12617949337),(1361,1612358492500041798),(1362,13208440770560342548553),(1363,26598323548540835505274888),(1364,208915598884965),(1365,12986944727637813362713),(1366,1603350193599430724),(1367,7600927850414807957638),(1368,13208332683068834390054),(1369,1144042406913482861),(1370,11437373172956055093273),(1371,12282257560),(1372,563009333223882800),(1373,563017030879019056),(1374,99517413490845),(1375,12282150951),(1376,169328482099236),(1377,26296534919090384597680153),(1378,1715930838434856996),(1379,869294244891959444),(1380,99135496273106796059697160),(1381,93701122533612496628408345),(1382,26296534919090384396353561),(1383,1396146124611698710),(1384,563017030543646770),(1385,238047824478228),(1386,38386973832963681820024854),(1387,26598323611591230288461832),(1388,26598766324441800062976008),(1389,842272647731773588),(1390,2398355982999265525792),(1391,26296534932601183614009369),(1392,202326179184688),(1393,1711437685778554909),(1394,1711436584387567645),(1396,2576128491667288936085706539925510),(1397,8707894630471481794700),(1398,855787295844057244),(1399,1058450378654703789),(1400,12752183431),(1401,792728653314195589),(1402,209460522156052),(1403,8154384221869138354346),(1404,14056968457410037825562),(1405,140203706007647),(1406,6936768500367971164203),(1407,95118897062021),(1408,14020912673430744506413),(1409,11437733474670140080153),(1410,140202632265839),(1411,12617996333166656675865),(1412,1612358492500041766),(1413,1148548761762881719),(1414,37887541377321827859103476480848560132),(1415,56523776100114064710279313),(1416,12215083159),(1417,85838345315541998721253396),(1418,3023169),(1419,1657384041869484077),(1420,1932092624492609558),(1421,1400667868462891030),(1422,139102986444981),(1423,1157548257858814016),(1424,140754601893951),(1425,38388006945227195355078692),(1426,2150098839976533167854894152990724),(1427,2251510887994791519974630409420804),(1428,262472608100405034160608231430),(1429,12138353934861957513224),(1430,103366241132707),(1431,141304223744064),(1432,2576128492272046993798200480104454),(1433,1148557008100139198),(1434,1612345298226036774),(1435,62266800977621904113475718),(1436,1720444884832018494),(1437,572013781887442992),(1438,12986944728738600517705),(1439,139103724937389),(1440,4685968447312595968073),(1441,115460680734267067421147190),(1442,1720444883556614203),(1443,14093884482798926413883),(1444,2576170576490284032236265043787782),(1446,2810137),(1447,96768030212135),(1448,128656552149046),(1449,1008892082800304153),(1450,12282282136),(1451,12282167335),(1452,131407546204334),(1453,128656552132660),(1454,14093884482798926438459),(1455,1945610570938482724),(1456,267425577478545607964517515332),(1457,119688341966159519812812806),(1458,4706091016191851477460166745243721),(1459,208915598762085),(1460,139100771754147),(1461,128656552230976),(1462,633887566915114843949606633606),(1463,1139539913710731452),(1464,21104029984376180891395238762067132422),(1465,195720251220004),(1466,7748752016769568874162902570246176),(1467,1720444884832018526),(1468,3023157),(1469,1720444883556638779),(1470,210015244214319),(1471,227057338966066),(1472,210015244730447),(1473,1720444884831445023),(1474,84628312650750550461325332),(1475,1441187618846138393),(1476,1585320401054588960),(1477,1139514621720625180),(1478,63140865323836744350787136037151031302),(1479,1139514621720789020),(1480,1261056276323049479),(1481,815240603533221912),(1482,1441205211435089949),(1483,106389051208817216625811473),(1484,38386973832960382815485977),(1485,9335119966570986971188),(1486,12752183319),(1487,12618428730958156595287),(1488,138554170245244),(1489,1396148323769114649),(1490,1441187619047464985),(1491,980472087565787576298069237766),(1492,1860035030454681622),(1493,564532698138107373520033136656),(1494,869298644078395420),(1495,105015105847459),(1496,1441187618107891729),(1497,554629177676250378731163729936),(1498,14093884496544365240375),(1499,11031504262140027600902),(1500,108312969625734),(1501,12752183335),(1502,1603340848153272388),(1503,96725650673923516201844767),(1504,128656551936028),(1505,17114661057),(1506,4685909891718796730393),(1507,85837127659277656353087508),(1508,1139510773430009884),(1509,869298635421351964),(1510,572008835091800111),(1511,169882935853115),(1512,563017031013466192),(1513,14093884496544365551703),(1514,196271215165548),(1515,4686022494357153366096),(1516,7121294495048188510236),(1517,842272647731773593),(1518,16980123801),(1519,314467903545020866963161006102),(1520,1400671167065022486),(1521,14499438109751106387972),(1522,1764762774112797123438590556241924),(1523,1058448727910678691),(1524,2941239),(1525,25942680003083386629978382538154258800297690316804),(1526,102816485318820),(1527,12550840493),(1528,11437553318590417379350),(1529,11363649242107861958661),(1530,176478864670768),(1531,32644576126743798457171993),(1532,2150175607069896720337866078683142),(1533,1769673),(1534,1441205211435089951),(1535,1441205211435032607),(1536,209465153175602),(1537,869299194237894814),(1538,1135009372893569078),(1539,15503769783),(1540,419240837358325359305714266051415610802180),(1541,202864257794080),(1542,2892105),(1543,17114833112),(1544,1876184),(1545,38387896264763852542631984),(1546,140204713033918),(1547,272377942098623961824756162585),(1548,84628386433217747979804692),(1549,31133049917325893372657684),(1550,9408767325230599643270),(1551,17181769929),(1552,37783433305411993647448093),(1553,129757943210201),(1554,2097377),(1555,29319919527920164951162950),(1556,169882734575666),(1557,15237474524030059487254),(1558,2072801),(1559,84628054328772927114387461),(1560,17181769953),(1561,6161784513509485617197),(1562,9445660813377951473798),(1563,3800484171886610382868),(1564,463926290513502228),(1565,99135717634043377827258376),(1566,1153060608600219836),(1567,4058770141607283523654),(1568,10403119255),(1569,1441205211434975257),(1570,1387137824704405529),(1571,1657385142790258733),(1572,29318849481636657039089684),(1573,2097353),(1574,5192928279889528504252182466789408),(1575,110512731095193),(1576,4058747620859159560240),(1577,2097383),(1578,140754603065568),(1579,12618009847264073670681),(1580,106389051217826614904102941),(1581,1860038329056813126),(1582,37782510945688660766023750),(1583,567611759686263561220191520715571594469382),(1584,1715941283929563174),(1585,12986944728738331959328),(1586,1720444884026638427),(1587,91270472073265),(1588,139100368904345),(1589,7379472318445629743148),(1590,633887566915092320453106311302),(1591,1603336999258398793),(1592,17114341529),(1593,1139540462862180509),(1594,519972560238955430832119850388857202802694),(1595,13577258545797690425381),(1596,210565000568933),(1597,572025879401390128),(1598,31133455808772301266485295),(1599,272377942098596936378701365316),(1600,1967628966458137380985054450286598),(1601,208915733127269),(1602,1724948484660699181),(1603,17181958351),(1604,169335864074260),(1605,1892568),(1606,15503990937),(1607,563017030409257008),(1608,38387896273771049985228838),(1609,9482671416006738919607),(1610,1843401),(1611,2097381),(1612,13577375654783446949961),(1613,1876121),(1614,125905893957798),(1615,38388006895683748948852761),(1616,314470320990737138909272211462),(1617,31133418946813750225215520),(1618,1720444885033345118),(1619,815246651317002388),(1620,25502392427),(1621,554657590532433650110790672449),(1622,104465886879903),(1623,119997251088368065554096134),(1624,4686036001307275001894),(1625,17114529985),(1626,12138380987250208456726),(1627,4686022490506312269862),(1628,15504023768),(1629,20771378174561053910273186345859284998),(1630,1603350193599184932),(1631,1144052859186970816),(1632,118757188673605),(1633,980563363679120083354257047618),(1634,208915598680141),(1635,972883632921452694),(1636,2150185509078721673959301611405318),(1637,208915598680155),(1638,17114833128),(1639,127555160301605),(1640,12148121757),(1641,1715941285204647998),(1642,1860056473280503870),(1643,1646745),(1644,229256563998828),(1645,1711436585126076507),(1646,990910678431932569),(1647,6752080356856761720880),(1648,4686022493257305931824),(1649,9445602263834016800944),(1650,208915598770227),(1651,140203303641304),(1652,463926290513543213),(1653,38387896273748508990029846),(1654,314473645795076575262272897056),(1655,3800421132487614578713),(1656,1843393),(1657,15237433991633413128214),(1658,1026926279700283441),(1659,2535571098588731946571302363709446),(1660,1035933478955040817),(1661,12953493661),(1662,8052879214241725106761782192553988),(1663,15975276702193544249352),(1664,1157519670690938924),(1665,9482491239581621387313),(1666,103366958002694579468820505),(1667,105564659695665),(1668,5756068766866727477272),(1669,103366240927877),(1670,572025879065829424),(1671,103366241001605),(1672,139650124783742),(1673,127006143783075),(1674,139103792013513),(1675,815242253136232472),(1677,208915733127213),(1678,8707908136872115470388),(1679,1860069665138204742),(1680,1139516821147672728),(1681,127554959843461),(1682,1031429878857596972),(1683,563017030543646756),(1684,99136972080194934712959049),(1685,127558718095469),(1686,37178269378793631952191510),(1687,31133566493744191240454166),(1688,17114259631),(1689,37782916796574630708518941),(1690,37782916796574630708224025),(1691,4612172460518357049369),(1692,99516675170438),(1693,1499271),(1694,684600475647549464),(1695,815240603197677592),(1696,11363649242107862163476),(1697,250093207080289873112565391385),(1698,887305894756647045),(1699,1153060608666935469),(1700,633902376736042989820562350214),(1701,563017030879166514),(1702,36875853456449237563097110),(1703,1720444885033402462),(1704,12282282143),(1705,12618144956902229598278),(1706,140754602934335),(1707,980563363679120080605477978178),(1708,106389051217824415410814993),(1709,229256563753005),(1710,1876193),(1711,130857454854307),(1712,1715941283929243707),(1713,463926290647785517),(1714,12617949317),(1715,572013784035156041),(1716,77378853383193829821358214),(1717,130857387475127),(1718,9334980348935425728646),(1719,1603338098971156525),(1720,6641399880319473623092),(1721,106390158035979637805883424),(1722,15827743316089602908192),(1723,12550856879),(1724,106115422937254),(1725,127008962560166),(1726,4685936921014551617581),(1727,7121289991998451941527),(1728,127008962560183),(1729,4058747622507420229677),(1730,7379508347242648707124),(1731,139653681873022),(1732,972877585808826513),(1733,12101501009900731940932),(1734,1153060608599883949),(1735,2398342472200383283220),(1736,1139531664621289536),(1737,1860043277731414054),(1738,7969813179097481904264),(1739,12147916933),(1740,12147957893),(1741,8032626513990533241755717719015430),(1742,5152276789468475225108085965226110),(1743,128656552181818),(1744,140200014782623),(1745,1135010472338366588),(1746,517250301749810843667535316035428029693958),(1747,9371972910221762240575),(1748,56826413396900891879309452),(1749,819749151499649078),(1750,8707709976289488380037),(1751,7121289991997915218074),(1752,983017480915911201266231123974),(1753,1139539363417735222),(1754,1878069770264682516),(1755,1396185707433091110),(1756,1157525168248848438),(1757,1157530665806987328),(1758,140754468577468),(1759,140204712763580),(1760,14564253849),(1761,115460902086188752681025588),(1762,14093884498192760496190),(1763,99517413482653),(1764,76775276056719139566968896),(1765,38388006895679900658155545),(1766,76170812710020873307480137),(1767,202864257908784),(1768,1715930838434471972),(1769,1391681011582804004),(1770,176475307679764),(1771,38388006913682204338290733),(1772,7600900832115108741254),(1773,1900743),(1774,238048227270692),(1775,141304358756510),(1776,26296534919090384597655577),(1777,17114456127),(1778,14094172729670302965847),(1779,84633256837594344912584729),(1780,11437229051169768382483),(1781,113811735421051),(1782,932338592495468676),(1783,1860053722890461237),(1784,1878068121735831602),(1785,103366241132692),(1787,139100771754132),(1788,38388006895683748948795417),(1789,38388006895683748948828185),(1790,176478998888496),(1791,5213091832140935252635989007851568),(1792,794835186342639432259428810781),(1793,140754468380829),(1794,208915598368813),(1795,2150098839976533167856543420432388),(1796,208915598516253),(1797,11437229051169701388310),(1798,1441292082383167536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455598,get4 s2455598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x640ef80ad121d 0x2efc18a82b30556 0xd5453a89071582 0xb2444787b9086e) (w 0x1b24377877b0dae 0x22dc2ba85f10f0e 0x165c43585e309b6 0x35ac42a4437907a)) (q (w 0x111c20688bb086e 0x764177440d8886 0x37ac20684379a4e 0x136c48288ba89b7) (w 0x36455b86e289b7 0x136e20684db01a2 0xc241308109045d 0xd3c371821703ae))) (q (q (w 0xbbc17580cd0192 0x16411744f78402 0x1b8c0eb855104c2 0x36410082eb00fe) (w 0xbbc17583a1069e 0x94c6f6407f8402 0x104c03f834701a6 0x80417782eb010e)) (q (w 0xbbc48683a109ee 0xc3c26d88b70402 0x25ba03fc5ed081a 0x31ec4614253855e) (w 0xabc22384451616 0x367c5f788230afa 0x1034209841100fe 0x1fe221844709e6)))) (q (q (q (w 0xd3e157857513a2 0xd3c26dce0d1185 0x10345f78823055e 0x15d42f887870dde) (w 0x13ce51688b6869f 0x10321a7c40d069e 0x28fc2fc44f7945a 0xcc45e084a3031e)) (q (w 0x208c17688b3055e 0x22dc2ba8bef0c56 0x230c6438de309ee 0x104c208834f0bba) (w 0x8246db434f881a 0x230c5bd88bb0a7e 0x1dec48989670c46 0x111422385750be2))) (q (q (w 0xe841cd88550886 0x178c042807f010e 0x1034279834f10d6 0x21e52f84da810b) (w 0x1034042854f12e5 0x1dec27e8942810b 0x21456888b6869f 0x2fbc43585e3059e)) (q (w 0xe6e03f8855081a 0x22ec208c5490a6d 0x110c223839b0827 0x1fc04388548737) (w 0x136e1cd8823055e 0x17c43c386ef010d 0x215404288b70aea 0xe6c41182af00fe))))) (q (q (q (q (w 0x38041988806810f 0x22dc2ba83a71bfe 0x208c157840d010a 0x178c435879d0736) (w 0x21c2ee88c31bc6 0x245a042c07f10aa 0x22ec29f84db0412 0x17744618de3010a)) (q (w 0x1fc42a80870b92 0x186a03fc443088e 0x104a042c8c30c5a 0x1442043c443088e) (w 0xf6445b857509fa 0x27342428407079a 0x2f4c44f878d0aa6 0x17742d288af1ace))) (q (q (w 0x21e04384430882 0x21fc22284470109 0x33c4459408580fe 0x1fc43f8085010e) (w 0xbbc0f7800a80ff 0x21e0d48932810b 0x28021cdc457172d 0x77c6044407832e)) (q (w 0x136e1f38d8a881b 0x22fa279c6a716c5 0x2ea227bc07f131a 0xcdc304455181ce) (w 0x16ce31885d48b2f 0x39c61546e3891a 0x1ee64e68d6e8f3b 0x9e23f4cdfd0759)))) (q (q (q (w 0x273c2dd4807866e 0x359c506889e9047 0x2f8227bc8af09ee 0x15244bd483d898a) (w 0x111c27b841290ab 0x120427844138886 0x111420988b30c62 0x1fe03f88bf0882)) (q (w 0x4141d6804303d1 0xc2418280dd06a6 0xea20f4c6590dde 0x12d45e0441386b6) (w 0x12dc5d044418972 0x106c27544439022 0x12e43fd444589ce 0xed4183444790be))) (q (q (w 0x13de36182dc89e3 0x229a361cc1111ad 0x29c11b486b941a 0x298c11a40a18142) (w 0x145c1e6846890ff 0x105603f84148a2f 0x223e06a83df08d1 0x9bc57b80290295)) (q (w 0x16346c3489f80da 0x22ce6de8603115f 0x22245bc07f11e9 0x1fc4ef408980fe) (w 0x1a4e03f86929177 0x27245fc07f1289 0x1fc504409d80fe 0x23d603f8a109187)))))) (q (q (q (q (q (w 0x24c2482c07f1455 0x1fc4ee490d80fe 0x245e03f8a86921f 0x2aba15cc07f0571) (w 0x1fc10f493180fe 0x251603f8b6c843f 0x30722fac07f0be9 0x1fc636494f80fe)) (q (w 0x25ce03f89d292df 0x35b20b6c07f02d9 0x1fc6b4498d80fe 0x274603f8b369327) (w 0x9aa4e9c07f14cd 0x1fc6a4426b80fe 0x159e03f856693bb 0x29324efc07f1461))) (q (q (w 0x1fc6ec4a0980fe 0x1fe03f8c349423 0x209a50dc3dd0829 0x15a42be8a8903fa) (w 0x15f46928a889457 0xd344c34a318ad2 0x17442a488c8947f 0x297e25a8414949b)) (q (w 0xea2533c4630a39 0x23224bec19512fa 0x2daa543c8a708fa 0xabc6214aaf896a) (w 0x2bde620831e95cf 0x2cde312862b11a5 0x2a4659b8a9111c1 0x2cde31b862d11a9)))) (q (q (q (w 0x2d2e46d862b119d 0x27925b1cb371b75 0x34ec2834b6d8a0e 0x154c455450793ca) (w 0x25be4b78944972f 0x223a5e0cdd305b9 0x164c293488f896e 0x18a450b452787ba)) (q (w 0x2f862ca84148b27 0x2d8260ec1d91211 0x318a61ac3cd0ad2 0x86c0444c6d898e) (w 0x34662c78414990f 0x163420a4d258b12 0x35a64ef86089a93 0x9ba6b6c3910619))) (q (q (w 0xfc6bc4d9f8476 0xd144b9416d82da 0x376620682dc9b77 0x14e25b6c62916d9) (w 0x182229cc5410a96 0x10542a0c5950976 0x1a1c3494de395de 0x14f26f5c0cb0972)) (q (w 0x188a6e0cc8b1b82 0x69c08c4ded89aa 0x9ee0c2827a9beb 0x370610e85491b81) (w 0x37f669d890d1185 0x3372582cb050b81 0x11445b04cdd8972 0x38066df84149bff))))) (q (q (q (q (w 0x19e2706c3370c05 0x69c0444e0f815a 0x384e15583a69c23 0x17dc3244e1586ba) (w 0x38661aa80609c2f 0x2225eac57517a9 0x17c270dc1b30342 0x274411b4ac5958a)) (q (w 0x33c08c4237843a 0x31ce25c8c7293a3 0x387641683411021 0x2d6a70fc59d17a1) (w 0x55c0574e21896e 0x7cc1028726815f 0x46c0bc814082af 0x38962ee8c209c47))) (q (q (w 0x389e5ca820716b9 0x31c3b54e2986b6 0x1a662ee86989c57 0xb7213dc27b074d) (w 0x354c4484db19b62 0x38b65358d538792 0x2ff21f5c43b07d5 0xcdc3454e2f86ca)) (q (w 0x6360c68d589c63 0x9026acc0191c1d 0xc6427f8357176e 0x13fe36b8943062a) (w 0x255e262895716b9 0x11d25dbc18f1841 0x200a610c0350072 0x38ce4078e0f87ce)))) (q (q (q (w 0x11d271ac4bb1b0d 0x66c0a04e37898e 0x34b66968d4c9c73 0x18362e3860d0a61) (w 0x321e5788c870605 0x38426f8cdf10f19 0x69c0884e118336 0x66c044411180a6)) (q (w 0x38f61048ab09c77 0x1d4a71fc0b305dd 0x26b2720c1ef03fe 0x842721c1ef03fe) (w 0x38ea722c63f0d4a 0x31c3b64e3b8222 0x7bc0ff876c9c8f 0x392e06882ef1c93))) (q (q (w 0x231a726c21b045d 0x24bc5524e4f9956 0x2a94467492f89fa 0x1d642de4e518a9e) (w 0x39566b7882e9ca7 0x8bc15b82bf0111 0x71c2994e5783da 0x396e1e68d8a9cb3)) (q (w 0xba652c4c51949 0x25c2754e5d87b6 0x39860cb83af1cbf 0x17e2731c33305d5) (w 0x23944c84e658afa 0x36d2734c4451ccf 0x49471c4e6b8946 0x20cc5ae883e9c73))))))) (q (q (q (q (q (q (w 0x39be4de82e49cdb 0x200a6adcd5b0dcd 0xb72738c80f1ace 0x1b9c4b388f9148a) (w 0x2a2a739c3a90dca 0x37244404a8b8b4a 0x16542c68b6a9ceb 0x17242e38a429cef)) (q (w 0x39e6635882a9487 0x360a73dcd851089 0x44404e4d838b4a 0x383204ec0cb0226) (w 0x2bcc3a9411193be 0x23247278e57056e 0x2bcc4ab806095e7 0x69c044821b1aee))) (q (q (w 0x274432811901ba 0x34ec6088a0d0196 0x37c445349578912 0x11e42f482c916ba) (w 0x86c6bb8af300c2 0x4644a881a70112 0x255c50680cb10ca 0x255e2448d3b1822)) (q (w 0x8ac0058a110739 0x34ec1cec97b0452 0x255e4ab8053009e 0x1d4c38e8d670e99) (w 0x2bce08a89d9019e 0x15ac26482ab1321 0x318c47386f30b86 0x273439987590a22)))) (q (q (q (w 0x29243a4874f1232 0x2bfc0178209079a 0x4640df808b0136 0x13f40c780cf03f6) (w 0x395a379c4510b4a 0x39f63a98df1842e 0x23244508e4f0de6 0x202445687bf1122)) (q (w 0x82457f46f392a2 0x1caa73fcbdf1956 0x39fc4358c6312c2 0x33c08c8179037e) (w 0x3bc37984c501ba 0x3044506895115e6 0x1c741048e569cff 0x2f7e6b38bdf1956))) (q (q (w 0xd4c39b8cf91531 0x85c54284eb1cae 0x203c3a68451031e 0x131473f8bdf10d6) (w 0x2bcc06e80ef0de6 0x12246088a0d12a2 0x182379c9571a76 0x14445bd8569100e)) (q (w 0x1d243a589cd0f1e 0xbc10483cd1492 0x6fc051809b15fe 0x13f406781fb0232) (w 0x393c73e88078b4a 0x304450689511192 0x201c6f8871c9533 0x2a6423c88a71956))))) (q (q (q (q (w 0x254431c8af301de 0x3044379891f141a 0x1bce4ab8d3b0912 0x1bcc02780530739) (w 0x283473d439d9a76 0xcdc6f5439d873a 0x33c43288068de7 0x21bc4ff86f30eda)) (q (w 0x32ac3a5878f16f6 0x283445186391ca2 0x234469d891f12f6 0xe744628c11119e) (w 0x21ba379c4891916 0x1d2c3c78b7b1422 0x228c4bd82291ca2 0x2314379805300ae))) (q (q (w 0x322c69d839d11a2 0x322c1cf439d8912 0x45a1cec489073a 0x171c5bb439f837e) (w 0x1bce48c89670a62 0x454177803d11dd 0x344042480781a2 0x216403804f0076)) (q (w 0x11d21cec489073a 0x5a46c5415d82ba 0x11e466e83cd08e6 0x2ea435f416987ce) (w 0x27406e8168900f 0x396a04ec97b172e 0x1c9c3a7802f0d36 0x8bc1048217166a)))) (q (q (q (w 0x29642da852e82d3 0x273433b83ab12af 0x1c7c38b871b0dde 0x894182847306a6) (w 0x26c051816903b2 0x46443280dd037e 0x2e5c1f38479022a 0x63c60888db09fa)) (q (w 0x25ec31c809d1026 0x322c46f88cd123e 0xe7446a888b0912 0x44c68f86fc82d3) (w 0x5a4021801d07fe 0x2e5c22883e708f2 0x247c4bd8639013a 0x235464588df119a))) (q (q (w 0x35ba00ec489073a 0x395c4178d031386 0x27646a883530212 0x33c3938217150a) (w 0x274409818f003a 0x237c46686390bda 0x247c6088c8b11b6 0x235444580851092)) (q (w 0x76244839d0faa 0x2761b0835b1095 0x5a62ce82090a75 0x180a0dfc0931cbd) (w 0x2540cc439d8a36 0x9e01383e28a37 0x1c5e01a803705f9 0x49a4e1cdd50751)))))) (q (q (q (q (q (w 0x2dd41d64a9982de 0x18542f38ca095e7 0x2d243094b758c2e 0x20f43bc4b499942) (w 0x1bce2d286f297bf 0x2d0a655c54d135d 0x31ca67cc6e512ce 0x2a641914d1f93be)) (q (w 0x3446fb4a99863a 0xd3421780709bab 0x223c12584149bd7 0x9ac19a800b063a) (w 0x131423c8b3c9be3 0x39464948906967b 0x248a72dcd1f1015 0x76c16e4e5f8afa))) (q (q (w 0xadc6d44e7d8f66 0x86610c853c9b53 0x39fe21f843d0c2d 0x3a06484878916b9) (w 0x2422741ce4105d1 0x9ee2f4841304f6 0x2c5a742c5890a3d 0x338258bc57908a2)) (q (w 0x8840504ce18af2 0x1f622d807d014e 0x1bbc36486dd04f5 0x17941458e688143) (w 0x1ccc5118617031a 0x2b7437286ed12ce 0x152c2eb40a7972a 0x29e0c780a6831b)))) (q (q (q (w 0x36c2110c04f0ed5 0x9ee33486490cc6 0x2f7c07684c5014d 0xf5c03e40a786c2) (w 0x15c2a984090816 0x359c428407d8912 0x39a642e866390ae 0x20246088d1f1c9d)) (q (w 0x393e24488551192 0x93436b8a4700c1 0x8ac0eb86e50476 0x25ec00583a9042a) (w 0xec02781791c76 0x12240658a050226 0x50c0278dea842b 0x1ec0cd8865028a))) (q (q (w 0x12e410a8b1101e6 0x85624480cb19ba 0x37ae42a8e711c9d 0xacc608827b118d) (w 0x114430b85c30992 0x2324450820f0b4a 0x1b9c47c80371122 0x259c73f86eb0d2e)) (q (w 0x38ee1b08b950dca 0x39fc71684451205 0x296c453444592ce 0x71c060844508f2) (w 0x17942f38e73120e 0x38ec2628a2301d6 0x259c47c873317e2 0x1b9c37680371226))))) (q (q (q (q (w 0x63c5ca8add0dca 0xd8416382151bd6 0x21540c6807d1cd2 0x85600e82d90912) (w 0x2322222ce711011 0x2e5471386e519aa 0x21473d45e58bd2 0x122442a818d00fa)) (q (w 0x247c31c801d042a 0x288e50688a8842b 0x148a5f8c639123d 0x1f46e44cd58a8a) (w 0x22042448855031a 0xfc210ac215003a 0x259c4fa43f18a52 0x9ea4fac5a51232))) (q (q (w 0x38540498dc982fa 0x233c72d83a70752 0x1b9447188271822 0x228c1f389f50d7e) (w 0x634468807d118a 0x224c458848910aa 0x7442c83610f86 0x210203ec2151106)) (q (w 0x2fc410a807d1c96 0x24c13e877480fb 0x24e1d383a90eee 0x2b020c6c5490431) (w 0x347c417421593c6 0x30d463942199026 0x31dc6c5477599ba 0x23e438086971582)))) (q (q (q (w 0xebc37386e90dd6 0x2dcc4c8477788a2 0x29ac48588e90dea 0x85435f86c5079e) (w 0x1b9210ac4791582 0x2ffc07684c719e6 0x12434d83fe986b 0x192413d864f0d8e)) (q (w 0xacc10a81e7186a 0x204c0c787770556 0x11446b1882f0eea 0x236c27e847907ce) (w 0x304446f88cd172e 0x3d4244885512f6 0x2354460889b0fa6 0x7403e88611116))) (q (q (w 0x3360668726842b 0xbbc4e681d90a31 0x15e41d583cd0dce 0x17f44178d0308d2) (w 0x236c0c78aa10692 0x21dc0fb881306aa 0x3446ea891f18d2 0x17b410a88490912)) (q (w 0x218444588d50faa 0x24a00ec01d00fa 0x1f600c87790156 0x55c049c0c9194d) (w 0x7600e8bf08193 0x55e2f384c30c29 0x259c374872f15e5 0x29120fbc67d0d02)))))))) (q (q (q (q (q (q (q (w 0x182210ac6e512ce 0x172417145e78b2a 0x28616480a08bfb 0x1dd62a4821d0461) (w 0x2b023eac0e717bd 0x8ca550c90700fa 0x41c119c2090086 0x1ba4489868105ee)) (q (w 0x2dc6244af38dca 0x4125f8c7730f66 0x153c7424c69834a 0x163e2c7860898ef) (w 0x1c32653cd6f110d 0xa242984cdd8b42 0x33ce2bd8ca08a63 0xbb41a589cb1725))) (q (q (w 0x7bc68b4b938696 0x46008804a9a2f 0x16462a785910a41 0xd40198037132d) (w 0x34ec01488f2932f 0x163a479c2ed05d6 0x343c3b644bb8976 0x23cc18e458f9396)) (q (w 0x2912479c0610666 0xa04675495592aa 0xcc46d14a4584fa 0x343e1b0885e99d7) (w 0x1e826d1c7331711 0x37560fc81ef03fe 0x230c02981b50231 0x7fc39c4af195e2)))) (q (q (q (w 0x398c4b18df69bd7 0x389e10e8b5492c7 0x2cd2049c1f90125 0x311a55fc919157e) (w 0x14c08c4c47855e 0x11400d8b5e9c77 0x84200dc05b03ca 0x11c56c405b89e6)) (q (w 0x375417544f38322 0x37560a8807c96bf 0x9ac0a5806b1381 0x55415981989c9f) (w 0x1b2c1d383a90b52 0x1e1c4b386ef0c26 0x144272dc5dd0ef6 0x2092739c3c70796))) (q (q (w 0x6045d34e8581ce 0x3a1e1028ada974f 0x2ad417e82d10425 0x1dec32489130d4e) (w 0x375c4f78a45055a 0x291607383610bba 0x2d42259c4b3143d 0xcdc40f4b518b2a)) (q (w 0x2ce44b28aa49baf 0x3a2636a8ab492cb 0x16a745c6a70421 0x184c01b81c706c2) (w 0x10e448c89671612 0x2f443bd82b30556 0x177452887411a1a 0x372202dc5a50aea))))) (q (q (q (q (w 0xe9c1d482b30556 0x4626e4c6ef0d92 0x9ac71581ab0442 0x30245d38a009d1b) (w 0x32344224a018f66 0x372472d4c8d8fb6 0x1f2c44b885d06c2 0x1dec4b38b810f0e)) (q (w 0x396e2ee857514a2 0x2afe5358651157d 0x60434e4e8f87ce 0x14fa522c583148a) (w 0xbf430982090b3a 0x3452748c91312ce 0x16345a84d158aa6 0x3a4e4e68a7696a3))) (q (q (w 0x21fe2a7820110fd 0x241a74ac631192d 0xd842ee8b390f12 0x64415983ac8f13) (w 0x3a662d282529d2f 0xbe2500c2cb1401 0x62c1d74e9b97c6 0x3a7616682de8317)) (q (w 0xb7a74fc053045d 0x10bc0134ea18b92 0x37ce19d8df2804f 0x26e2751c33f1395) (w 0xe41f549b98a8a 0x15061a6854087d7 0x378a72bc0091cad 0x9ac6ce4de38672)))) (q (q (q (w 0x284669d8a109b3b 0x146a727c3351c9d 0x1514649451b8872 0x17961ad85e48a8b) (w 0x6a62ec49918b9 0x39fc5a4401b87a2 0x23623c808c9693 0x1fda00dc0bb0035)) (q (w 0xbe2649c339066e 0xa46d54ea58b92 0xccc7318df7063a 0x36ae1a98361013a) (w 0x23ce1a9835b11e5 0x244c4b38a611569 0x2e2e4718b8a94c3 0x21146e1860d0de5))) (q (q (w 0x259c48c8209043a 0xe401b85328c1b 0x1f646428b5c8de7 0x2a7419883470fbe) (w 0x13142ee8bb70fae 0x1fac6b387e4976f 0x1fba6e1c485190b 0x2edc69f8ea7945a)) (q (w 0x12043f687eb156e 0x322c3f84bb788ee 0x30443f78d3f80b6 0x1faa5dbcbb71d53) (w 0x1fb43f88eab9ace 0x1fcc616898f1d5b 0x2ede50687e5176e 0x2edc757c4890109)))))) (q (q (q (q (q (w 0x1f644f78ea6976f 0x248406b82ed068e 0x371434c878d0fae 0x1fb424287e50fd6) (w 0x345c73146998902 0x27bc71487de93df 0x1a643f98b930fae 0xd8424087ed0fd6)) (q (w 0x30443f746998fba 0x3a9e34c8ea89a2f 0x1fbc3f289650fd5 0x1fb268ace951a2a) (w 0x1f7c2f48d150bca 0x1fcc5c989ef0fae 0x1a6464587f11d4e 0x17965db87dd06c2))) (q (q (w 0x217234ccdab1a1d 0xd846d3805b10aa 0x1f244f849ef8c16 0x343e068805b176f) (w 0x34442a87cd13e1 0x343e2448c111a1e 0x34437187d113e1 0x182c1d08d0f003a)) (q (w 0x2e543eb45e58bca 0x345625c8d689a1f 0x1d826d5c16701e1 0x34943004ea781aa) (w 0x38bc7308da49a4b 0x1b94395877b0b56 0x1e5c1f38c5b1682 0x1f9423b87e70fc6)))) (q (q (q (w 0x1fb43f584c5090a 0x301c3f845ab8902 0x12141f785ab1683 0x1b2436a8aa08b57) (w 0x371407687950dde 0x1e5c3ee836117be 0x2a863ed87e70fc6 0x1fbc2a78a630ec1)) (q (w 0x11dc55085ab156e 0x16ae24087ed0fd6 0x12043f68dc31681 0x14fa550c48507de) (w 0xabc2ce89810412 0x35a42b487d912da 0xd8426283390c12 0x370c3f884510972))) (q (q (w 0x1f7405387d707de 0x1fac24287e51542 0x1f9c23b84810fda 0x282053c7970fc6) (w 0x2d74740879503ce 0x2f7c07580a70fbe 0x1fac55087dd06c2 0x1f9c23b84810fda)) (q (w 0x1f62050c7970fc6 0x1fc459f8d7b1866 0x1fb424283ef1b86 0x1fbc55087dd0902) (w 0x1f6c2d587f30142 0x28468b8d3f0143 0x16cc75687e4814f 0x29c3f98bfb1916))))) (q (q (q (q (w 0x72050c5e50142 0x16c64640a7891a 0x3ac371884681d7 0xe843058843003a) (w 0xfec235840081d7 0x193c65e81e70092 0xacc5a48649079e 0x133426585a90b6e)) (q (w 0x1774365861316e2 0x11ae02789d087f7 0x2a1457880cf0e99 0x229c46483fb06a6) (w 0x22e43e580a7192a 0x1c043bd8967112e 0x15d452887810e7e 0x215430583a1003a))) (q (q (w 0x135c02d8e5b0142 0x182c1d0801d10aa 0xfee2f280a101d6 0x2a1457880cf0e69) (w 0x2bfc39a44cb86a6 0x1c322d5c9ff1422 0xc4c24982831d16 0x14142d58061062a)) (q (w 0x32a4297857b0b96 0x1b7433b8a510d3e 0x1e543c8877b0412 0x132c59c89f5196e) (w 0x231c1f382531052 0x17741798c95114a 0x742d288b5112a 0x215446b860b0742)))) (q (q (q (w 0x2b046ea87788997 0x1bbc36486d50752 0x27bc3c48b390f2a 0x22d446b84cb10b6) (w 0x21541fd87c7112a 0x182c1d080a70bba 0xfee2f280a101d6 0x238c265c9bd1581)) (q (w 0x193e4b3828c8b57 0x27fc45f846b0ed5 0x1e3c5bd80611aee 0x2a946c1874b105a) (w 0x1b8c45488cb11ba 0x7442a8c951a76 0x292235c60b0742 0x22a43dd85530166))) (q (q (w 0xf944658aa508da 0x1d443ca8aa30c2e 0x226445e88111b92 0xe842d283610f9e) (w 0x22a42f4892e814b 0x3a3450688cb00c2 0x22a455288ca87cb 0x37243a880a50bb6)) (q (w 0x358c41683e51022 0x743e78899117a 0xb1c1b0860b0742 0x16cc46e846b10be) (w 0xe8400e80a710aa 0x179405080eb0c16 0x16cc46c40a587f6 0x29c00e83fb014a))))))) (q (q (q (q (q (q (w 0x2961d0860b0142 0x124c0e68283081d 0x1a7c18a83130af6 0x1dec36e8a511952) (w 0x2dec4fa8cb70f2a 0x94c2ee835b0592 0x304405240eb8b4a 0x182c1d080a1014e)) (q (w 0x2963a88aa48143 0x9c1f1842d04e5 0x29840b482fc87c7 0x2c8a0b4c0e71226) (w 0xaac5d343e58b06 0xfee2ba89230d3a 0x2312207c49108dd 0x2282235c47f08fa))) (q (q (w 0x183c5cf446d9b8a 0x1774129829906a6 0x15d4528877b14d6 0x247406c874c8533) (w 0x232455b82991056 0x3d454388450f9a 0x203a14cc0f51c4e 0x389c42287cd13c2)) (q (w 0x16c07a8299030e 0xcc454e42998142 0x7e455e880e8bcb 0x291434e882b030e) (w 0x22e4464885d0aea 0x183e2408c8b0f96 0x3a4434ec77b1551 0x20c4422836101ce)))) (q (q (q (w 0x183e2ee860f107e 0x2342365c4c51bf1 0x18e4629885d0b32 0xe84050860b0aea) (w 0x2841f7805b0c1e 0x30341ff42998532 0x243c326459989d6 0x7ec0358e4f0292)) (q (w 0x12b46f889c101aa 0x183e13587a50902 0x24723c4ce991051 0x1f2455b87891a72) (w 0x1e262408c8b11ae 0x39c59c8b190f25 0xf9c3c4885b1b4e 0x182c2408c8b11ae))) (q (q (w 0x231c23e85dd01ea 0x29ac0814789914a 0x263c39588d7117f 0x243e262847d126e) (w 0x2a741988dfb00c1 0x1314452890f101a 0x231c0508789119e 0x243c6d38c9e921f)) (q (w 0x1e2446784c50c16 0xa6442188c70142 0x1e2606c876a8533 0x2dec4168bef00c1) (w 0x1d2c3ac878f188e 0xf9c2d28aa31232 0x28407a8e2711ba 0x211c46588a911b2))))) (q (q (q (q (w 0x1724744474b8532 0xf9c55189650ea2 0x243e2408c8b11ba 0x39c4878ad511a5) (w 0x232c3a5885f0d32 0x22a446c88470142 0x39bc1d442998532 0x30823a5c187017a)) (q (w 0x1db2487cb91169a 0x155c42c491d81aa 0x372c2ab49239b96 0x2f0249bc85b1b4e) (w 0x25b62ba8a511ba2 0x322c4dec05b1191 0x115464749d18902 0x322c3e544558566))) (q (q (w 0x2e0473984551812 0x1e044b386c90e7e 0x16c528877b0f0e 0xd8c1b285dd0aea) (w 0x77c0f380a10902 0xe401983fe93df 0x16dc2668c091423 0x18541d38e730b52)) (q (w 0x1c0439f8e7f0c26 0x1e044b386ef0d92 0x1154528877b0f0e 0x133623e85dd0aea) (w 0x25b40f381df13de 0x229a2d4c9d10142 0x12042d48c8b00b6 0x2a5c46845a98532)))) (q (q (q (w 0x82455888968b6f 0x1c6c1828a970cee 0x24b24e8c8931aa6 0x1efc4628c5f0dce) (w 0x2a5c4de49ef8bba 0x2dc56b49bd86a6 0x26ac3d98643008e 0x6fc60449ab8e1a)) (q (w 0x1e1453786c90e66 0x26ac5b385710f0e 0x25e424f84990ae3 0x16dc0ca84c5121e) (w 0xd941a985dd00b6 0x6546d145b786c6 0x17745c088b10f26 0x26f44e885b68f27))) (q (q (w 0x284235879306a6 0x355c5b38bf08b6f 0x1b9c261892114a2 0x1efc462892d193e) (w 0x79c0f185dd1122 0x16dc266890f83be 0x25b40f381df0f26 0x422dbc0a108d6)) (q (w 0x310c0828101037e 0x654373867f0e5a 0x79c3d987688023 0x444908c5f1aae) (w 0xc1c45380dd09fa 0xd4c1b28363152e 0x228c23d84c51b96 0x227444687b51142)))))) (q (q (q (q (q (w 0x177405085a90b6e 0x24a413d40118532 0x1fec2ba845514a2 0x1e9c3d488171be2) (w 0xd8c04e8853109e 0x17741a9836106ca 0x37c748409d8902 0x294446486430ef6)) (q (w 0x1efc2ba805b07f6 0x177442b88ad1122 0x79c0ef809d07de 0x19ba02dc96d03c6) (w 0x6fe1e5884f058e 0x77c04e84cd00b5 0x16e4b681e303ce 0x228442883610aad))) (q (q (w 0x135c02d889d111a 0x79c0ef857080b7 0x25e424f849912da 0x215c42c8195098a) (w 0xd941b1884f0f4e 0x11ac3c985dd06c2 0x224448789ee813b 0xfec0df892287f7)) (q (w 0x17742358793013a 0x214436588a2813b 0x4402d809d1142 0x402008c2990142) (w 0x61c05e8c2b0cfa 0x37c4183880d01ba 0x324202dc47d0f92 0x20a402d835316ae)))) (q (q (q (w 0x1694075825300c2 0x120471388d707ce 0x22542ee80a101ea 0x16e46388a5116a) (w 0x372c1a98a9712a1 0x284463805b119e 0x225445a88c7126e 0xa64050860b0022)) (q (w 0xd6c6f880608023 0x3540a5405b86a6 0x224034876b013b 0xcd41c7838d116e) (w 0x12b43e88df104d6 0x6fe1048b0881d7 0xd4c35f83051232 0x204405e874b05ca))) (q (q (w 0x23746c1882d01d6 0x232a129c4811916 0x2ad4465438d81ce 0xb1c56086bf1226) (w 0x94e129885f06c2 0x12046458b3911b9 0x242435f896707f7 0x94c030835b0bd2)) (q (w 0x280416f42538142 0x2c243a886ef0d92 0x2f446e83050412 0x16c42f8811131e) (w 0xd4c1b0836506c6 0x226445e87d10142 0x20b40f384810f9e 0x3a8202dc25303c6))))) (q (q (q (q (w 0x1e5437383fb11f2 0x61c05e8dc90752 0x226445e80eb1022 0x270a075c4810f9e) (w 0xea2266c187017a 0x244c0bc85578dca 0x3540358ab50296 0x9ac19a876b1196)) (q (w 0xb1c2668811095a 0x28402d80eb10be 0x236412981e3105a 0x1a1202dc0110532) (w 0x1b2459d8e97170e 0xfec46e87950dde 0x1f3c44c88bd1916 0x1842f4835b0902))) (q (q (w 0x94c0f381df00b6 0x4414c88d90142 0x18e46298dcc80b7 0x232c46988a90c16) (w 0x46008805b0742 0x397a02dc1870aad 0xcd430740eb855e 0x2a242c58a1a84a7)) (q (w 0x4214cc1fd1372 0x6343af43fb9aba 0x140e281852e8ae3 0x228c235847b1141) (w 0x3643b6446b88d6 0x175c10084668b53 0x298c00544678a9e 0x359c2b8885c8b6f)))) (q (q (q (w 0x183e428885714c6 0xfec1d0860b197d 0x120464540118022 0x232c6b388a887f7) (w 0x193632681408cdf 0x1c42342c1e307c9 0x21022b9c5870ae6 0x7541864587985a)) (q (w 0x182418e8c410ac6 0x378c25c83391406 0x1b24203827a83ab 0xc3663187370dde) (w 0x1a662f688f30d31 0x20c454b8e7b0b0d 0x22d45f288c68b0f 0x78c0ed8047112a))) (q (q (w 0x2f44ba81070202 0x202c4c78e708d97 0x1b2a3b4c8090ff6 0xebc00986e90d02) (w 0x39e441346cb855e 0x310418f83370f27 0x18c445bc98f060e 0x2164262830c91e7)) (q (w 0x214c42787a710ae 0x1da436588b710b6 0x30b45a9846b01ea 0x1a642c3836306ca) (w 0x3762186c35306c2 0x1bbc36484071402 0x1d7c631800d0e6e 0x216402a8195098a))))))))) (q (q (q (q (q (q (q (q (w 0x214c42787a710ae 0x105c0ea846b10b6 0x17b407a830d0672 0x1a642c3836306ca) (w 0xc7a186c35306c2 0x229c6208d831bae 0x2294428898f060e 0xd4c07a8587061a)) (q (w 0x25d2186c69906c2 0x31da1b1c2af03c6 0x19fc12888f91912 0x95c05e8101064a) (w 0x11dc3b480dd1882 0xc1c74a8b5311e6 0x2a146bb8c970bae 0x161c2a780f503aa))) (q (q (w 0xabc60585bc84a3 0x217440b81870b4a 0xfec4df87fb0ad2 0xc9631884b31202) (w 0x21641f7854f0c1d 0xc3434c8251064a 0xd4c1ad836100c2 0x2102128c0110142)) (q (w 0x2f92186c83f1ae6 0x16d4289847103be 0x2e5410a8c48864b 0x2a9a10ac4c5017a) (w 0x13144be435b817a 0x39a442c436188a2 0xfee533860086cb 0x1ecc4738cdd0c25)))) (q (q (q (w 0x1cdc3ca84c30b92 0x37244be8c4903ce 0x105e0ca80bd0e96 0x37c0e685a11991) (w 0x28f4523861307f2 0x259c38084c31b6e 0x1ba44be89130dae 0x11fc2f48a8d0dca)) (q (w 0x26620e6c2cf08a2 0x25f2259c187017a 0xd8438e458788a2 0x398c0ff8e491c82) (w 0x183e616846b16d2 0xabc6708bf711a1 0x17a44a887930af2 0xfbc3308c070d33))) (q (q (w 0x1d4c4b2874c8d97 0x7e44fc82e901b2 0x17a44a886990692 0x202c5c5858e8d33) (w 0x21640b486e5151a 0x33722c7c549118a 0xfb430988e70df2 0x73426189670e66)) (q (w 0x215c4be86e50dda 0x2a3445688910f7e 0x11440ca85e91c52 0x65424a8bc8839b) (w 0x38a40e688c687db 0x1a64294858f07da 0x30b423583ef0d96 0x207c15783aa839b))))) (q (q (q (q (w 0x6543ca86ef0cc2 0x73445088a316ba 0x944050860f00c2 0x37da0e6c011185a) (w 0x7321f6c333133e 0x15242e841cd88ce 0x183e61680108b1f 0x20942228c931a29)) (q (w 0x23242288d83082e 0x22443df88c5107e 0x1a664a8846b115a 0x202c3498d230015) (w 0x2a9441387511b92 0x22c442088d11b06 0x1a641b087c31126 0x2adc69d895108d6))) (q (q (w 0x19dc0df46cb81ea 0x296c3ca879103d2 0x228445188a7032a 0x7a64a8846b0d96) (w 0x21044688dc90149 0x2963e188931162 0x22e43e58897082d 0x2946b38e7b08a2)) (q (w 0x2964a8846b0d32 0x229c5ca8a8b0dc9 0x254405288a11146 0x1b9c749860c814b) (w 0x1e4c15783ad0dca 0x10540bc83cd0b1a 0x223c032814b08d2 0x2240058b5501aa)))) (q (q (q (w 0x18241c785cf0ad2 0x12e40ea8a210672 0x2adc0f480a50ed2 0x3d41798d771a76) (w 0x3454404406592a2 0x358c20b88251926 0x231441f88c908a2 0x29645688910f7e)) (q (w 0x23443bc8be91549 0x1f5473d41d59082 0x11ac05280e703aa 0x22843ea88a2814b) (w 0x2940f4c46b1072 0x1964a8806506ca 0xce430481c30821 0x114420b88090972))) (q (q (w 0x1efc46388c5107e 0x29630588ad1122 0x209c304858d0b61 0x202c47184b90672) (w 0x21640b484cd0dca 0xc920e1c60b1082 0x3a5c1d685c7185e 0x2d0c30b883110b6)) (q (w 0x1bbc4e68bcd1cfe 0x29ac4b381691c5a 0x7dc39587370e5a 0x65422884c518c6) (w 0x263c2a480a50386 0x70e0f48850814b 0xfbc032898f014a 0x8543fd406588d6)))))) (q (q (q (q (q (w 0x296418885710b2 0x7a641f84cd1011 0x39c3ea84b31015 0xc32052c0a503d2) (w 0x21040ca8e6d1346 0x23420f4c46b1072 0x23144678965180e 0x35aa0fbc3ef1146)) (q (w 0x2d7430988c90b3a 0x24b4372896716f6 0x7de2f483ef03ee 0x1b945608e151619) (w 0x64405b80bf0d7e 0x1eec0ea8e910302 0x233c42c80e7092a 0x33e20eac5e9118a))) (q (q (w 0x7540ca892d092a 0x70c0f480a50256 0x7dc2f4846b07de 0x284307806500c2) (w 0x1960e682510022 0x38c2052ce7b1081 0x1fa20eac59108c6 0x341c0ca84510b4a)) (q (w 0xe8445088c51192 0x23441f389f483ef 0x318c45342159146 0x8540ca84c514b6) (w 0x1b9437689670e66 0x1e4c0fb832591c6 0xfbc6c085d703aa 0xc320eac46b0a9e)))) (q (q (q (w 0x2940ca81690e56 0xfbc41f88411062 0x1052052c1c308d6 0x7f40b4c3dd18ee) (w 0x8244c0430d8b22 0xc340fb8d071af6 0x7de1f783a110ae 0x7f47188c770881)) (q (w 0x1f5407388270966 0x7dc2358365064a 0x7642d5882686cb 0x16c42b88c770faa) (w 0x182c1b28b3f14c6 0x7dc235854f07de 0x2960ea854f014a 0x756468879d10b1))) (q (q (w 0x2324496820716f5 0x85437241f7918a 0x2d4c3b484131c52 0x1644231868b069a) (w 0x175c0fb83250f26 0x153c1f782f31b02 0x8246bd420788d6 0x215c0fb819515ba)) (q (w 0x2cfc46841f7918a 0x1e3c4718b7b104e 0x2ad448986cf0dca 0x7dc1b082c910b2) (w 0xfbc0f482070386 0x29403080a508d6 0x4405080650c1e 0x315a008c1cd04a2))))) (q (q (q (q (w 0x19641e8ab512aa 0x26d2052c9211551 0x153460f41c383fa 0x2b8c05e8af4839b) (w 0x248451d8ab483d3 0x7de37286e71226 0x1d32103c3531be1 0x1c7c237421584d6)) (q (w 0x46506801084a3 0x1812032c4c500c9 0x2fc586432594be 0x2b0470a8181016e) (w 0x1b3447c83a90f76 0x1de448986e51d2e 0x39c23d806486c3 0xd9623d895e80cb))) (q (q (w 0x1d821c7c1e30b55 0x39f432143ad800a 0x1046135881687bb 0x104e1648c29124d) (w 0x105e5c085dd1179 0x12564c88b8d1761 0x1252259c0e71299 0x2e3224ac5e10bbe)) (q (w 0x36d437345718f02 0x3e007804a8b23 0xa762b2829d0b5d 0x180c2b2c5610829) (w 0x183630e85ab9b7a 0x1342307c35510bd 0xd5442c46178e52 0x11c30b468b90de)))) (q (q (q (w 0x325c467461798c6 0x1cb4273469983c6 0x12bc2ca86008d97 0x1ca668882ea895f) (w 0x2ad23a5c9250be1 0x1b9c489892119ca 0xabc2be83a70dca 0x1e4e1c883048ed3)) (q (w 0xe921fecb2b07f9 0x122c2ea43a58dca 0x178c209448b8c56 0x1e7625f85868827) (w 0x17043f4c59d1899 0xb1c164884a8b83 0x18361c8860c907b 0x2da44b148b78672))) (q (q (w 0x16462c883a891c7 0x232c60c89110751 0x2aa2479c18710be 0x244c49082f90b92) (w 0xba487c6e50dce 0x4dc026c04d03f6 0x36b4214842d0f32 0x4940358089057e)) (q (w 0x2704123824b16b6 0x9ac3d2831d063e 0x244607389988f33 0x248e0a4809b0289) (w 0x1492492c2bf161d 0x34c39345258ace 0x17de0f385f681a7 0x241a48ac9150751))))))) (q (q (q (q (q (q (w 0x78c5e044b38966 0x2114682883e926f 0x1b944a8ca6b1072 0x311c4ea85bc92ab) (w 0xa8c463495f855e 0x18741a9838f12c7 0x1a5c4aa895f0b3a 0xebc37286eb1226)) (q (w 0x167460b4955855e 0x18744b6c4bf12cb 0x24544bcc3531aaa 0x20a441284fd01ce) (w 0x25f640a881f1056 0x211c4c0c769107d 0x26646b189629333 0x257c2ce861d06a6))) (q (q (w 0x1b9437589130d2e 0xabc4aa83af150e 0x122c2a4854f12fa 0x17124aac62b1862) (w 0x2dc2f089030836 0x32a42f881db03c2 0x248434b8ac1120e 0xebc37386eb11f2)) (q (w 0x209c2be82af1306 0x210444988b10f86 0x216a20dc95511a6 0x153c373885d0f72) (w 0xabc61883af0a92 0x36e440b88591062 0x106e30585e50836 0x21643dcca79104d)))) (q (q (q (w 0x106c030817b11a6 0x25561c788c68837 0x23624b1c6bb0e61 0x163c2a788dd1ac6) (w 0x2e9a4bec4811862 0x1b941ee83a7054e 0x2b040f08c08854f 0x268e6158e529333)) (q (w 0x20fc46382c51191 0x20e423e89a29357 0x22942e38c169347 0x15f44d182c51576) (w 0x24da162c0e70a9e 0xb1442288d7058e 0x153c224857d1356 0x30c4245858f09f6))) (q (q (w 0x12fc2ce84ad0902 0xd4c1d18d550c3a 0xa9a162c62b02f2 0x244c05b80bf11f2) (w 0x39c15187bb0d9a 0x24de4aa883e854f 0xb14618854f0ed2 0x76c4cc42c58c56)) (q (w 0x72412147699582 0x1254211825d04be 0x13842be85f90be2 0x9760f18a588487) (w 0x1adc37487810485 0x1abc3b486c511fe 0x6041ae83a30cd2 0x1f0c45888930322))))) (q (q (q (q (w 0x90c15388c48487 0x224c45887c31082 0x90e2f2830f058a 0x2d8438f83d10189) (w 0x834107857508ea 0x33bc41483e709fa 0x153c415847d01ce 0x207c41284bf0892)) (q (w 0x13d427d8ce70b1e 0x12b4240862b0916 0x20543cf881d1042 0x6040bc8243104e) (w 0x290a062c5e50322 0x112442d8abb03c6 0x15f415784fb0a9e 0x20c425684811862))) (q (q (w 0x3146dc881710b2 0x3162f281790c16 0x234c548897d108d 0x1794062882d10be) (w 0x297455440c58c16 0x1ee446942438546 0x112455d42a782f6 0x12042be82af09f6)) (q (w 0x301440b8859095a 0x184153885f1b72 0x106c0bc860b018a 0xfdc4948768818b) (w 0xa9e1af835d055a 0x15cc481849f1305 0x190c3258cc30bc2 0x13840ed81e1016e)))) (q (q (q (w 0x23e44908ac1120e 0x76e0ca8c430dce 0x74c09287471bd9 0xcc418e831f127e) (w 0xab61a9835500c2 0x182162c0d71459 0x1b9c49085e51c0a 0x135c15681950752)) (q (w 0xabc56188ca8747 0x6541d18ceb00c2 0x2aa416288288747 0x18437385e31242) (w 0xe8c41685e50752 0xab60ca84d7055a 0x2b9a153c2a703b5 0x1efc15343a39ab6))) (q (q (w 0xa9e4568891107e 0x11c425f84d91609 0x15f41578a6b0d2e 0x2b9c1d186e50dd6) (w 0xa9c23d80e706a6 0x224415781da854f 0x1c5c4c082a3115a 0x6541d486e51226)) (q (w 0x76411941db854e 0x2b0408282fb054a 0x1b2432c86d5075e 0x1daa119c2c70dde) (w 0xa9e2a78a6300aa 0x2b0447f86e915cd 0x18415388d903c6 0x39c48a42a786aa)))))) (q (q (q (q (q (w 0x108e0ca88cb0837 0x76c42382a7108e 0xfda0edc0c5055a 0x18ea153cc43080e) (w 0x2b0405f80b7038e 0x244c47c82fb120e 0x1e1c15386e50dce 0x2094073847b0466)) (q (w 0x1e7c0ca850b0a9e 0x20541638821103a 0x76c41680c5055a 0x2b0405f840c8467) (w 0xa9c3c386c9120e 0x10361af835d080e 0x77c2f0849f1205 0x17e405f80b70893))) (q (q (w 0x241c5608b671552 0x103437388f91242 0x8cc4148575092b 0x2054410881d0f3e) (w 0x76c41680c5055a 0x8cc74289148467 0x65415681db102a 0x301453741db818a)) (q (w 0x217c2f2857d055e 0xb7c05b83dc8467 0x177c2b9c70d055b 0x23e424f84990b92) (w 0x1b9c4c18a6f0026 0x11ec573857d055e 0x1e9c427819510ae 0x179642f881710a6)))) (q (q (q (w 0x17e42e4849f0ae5 0x20c22b9c4e10be2 0x76c40b82330bca 0x78c56040c5818a) (w 0x8ce2b48a9283b7 0x2c6a2f2c6251a49 0x39c55a847d07ce 0x163c41c883f108a)) (q (w 0x192e31284810916 0x21040ca8acd107d 0x380c16783550c96 0x358c526464b8c4a) (w 0x1abe46288c70902 0x229446b847d0e61 0x233c240848b0b1e 0x1b4c47c86bb03b6))) (q (q (w 0x1abc07382a30d9a 0x2b3449b46b78c4a 0x192c1aa86b7032a 0x12e451080610bca) (w 0x192e06286251c06 0x1bac22886970b81 0x21646218851032a 0x30c41578477090a)) (q (w 0x18042b4854f140e 0x163c42e45c18c4a 0x2b9c42c84811ade 0x1b1447f890b0dd2) (w 0x170442d81e31212 0x111c4188a2100c2 0x380c2f6812b0c96 0x106a223c0c50c4a))))) (q (q (q (q (w 0x30c44138825032a 0x29da20dc6250a9e 0x192e6188a6d079a 0x1b94325892d104d) (w 0x1b3448980b3139a 0x209407382a31b1e 0x15a41aa841b1052 0x12e4510860100c2)) (q (w 0x380c2238817102a 0x15ca062c0c50c4a 0x23e449082df017e 0x29bc37385c90bc2) (w 0x106e2be82af15ce 0x330a156c7b30559 0x2e9a223c70d0bc2 0xebc1d3825b050a))) (q (q (w 0x32bc3c386ef0d72 0x96e0f185831602 0x124432387210951 0x65423f8c63151e) (w 0x15ce25b8414850b 0x11441578bf515cd 0x362c446464b9072 0x22a235bc3c9078e)) (q (w 0x1adc20d86bb8efa 0x1a5c3998b911712 0x1bac37686810e02 0x192c1578ae70dd2) (w 0x2adc3b68717832a 0x30441628a6308ee 0x5ec50680f50a9e 0x5ec3e289e0858b)))) (q (q (q (w 0x78c6e9825a8e63 0x1f0c15787311082 0x234c46788931162 0x96e06282c502f6) (w 0x314162cd3b13c1 0x1d1e58a8b168e63 0x20e4421876995ce 0x1cc423587168f73)) (q (w 0x96e0bd8a0d04b6 0x22a437687330509 0x15bc2bf88bd1132 0x4ac3b6857d15ce) (w 0x25a43158a0d14c6 0xa162b48c970a9e 0xa142be857911b1 0x2adc3d0425b84b6))) (q (q (w 0x34ba142c54f14c6 0x374415820907ce 0x1cc61838a97060a 0x18437385e319b1) (w 0x24de1a983910752 0x207c23f88250e62 0x5ec4138195141a 0x3d406282851052)) (q (w 0x20a42ba825b105a 0x3d412d882d050a 0x27c6b7425b818a 0x2104468809f83c6) (w 0x35bc4534285919e 0x1a5c2e28451114a 0x192c37386eb139a 0x15a4157828515ce)))))))) (q (q (q (q (q (q (w 0x314c25c817b0c02 0xa1666685530c4a 0x305430d83530f39 0xf9c61f859d0c97) (w 0x209c412856908a2 0x12e40bd84fd0c02 0xa14414882b103e 0x303c66684770aa6)) (q (w 0x22dc0308c9718a6 0x96c3128e030c4a 0x3a942f840c5818a 0x1b9437389131242) (w 0x382c12f425b8752 0x4c43348be30c7e 0x4042798045016a 0x1ad4372891315b2))) (q (q (w 0xebc37486810dce 0x25b430f4131830e 0x5ec40542858c3a 0xd741af81308d6b) (w 0x231423580e704b6 0x228c44988b10f86 0x24842fc8a0d02f6 0x61c15783af0dce)) (q (w 0x5ec41341318afa 0x5ec42c41318262 0x5ec46941318262 0x200a098c6b50262) (w 0x1bac34b8a0d0efa 0x1fdc2be82af15ce 0xa9c5ca47319022 0x1cdc39686ef1242)))) (q (q (q (w 0x283440f847f151e 0x208440e879f032a 0xa9a3cec4a30746 0x1e7440b42a78f02) (w 0x30623cec4a30746 0x236410088cb1c7e 0x217c50688a9162e 0x1bac34b86e90d02)) (q (w 0x3064465420195ce 0x1a041008847017a 0x20b442f8ae70dd2 0x31409887310f3a) (w 0x8fc2d1828e8263 0x1c8c32186f10416 0x37c268835d0e4a 0x4045c28617008a))) (q (q (w 0x11fc63182af020e 0x11fc54788e70936 0x1bb439986eb030e 0x2b9c37486811832) (w 0x19f425f896081bf 0x80648881011aaa 0x82e05e80e7030e 0x303a11fcac300c1)) (q (w 0x12a147c62507da 0x1ccc25f8c63034a 0x1bb41ae835f1aaa 0x2b9c56c89150026) (w 0x11ec11f828f0ff2 0xabc0ca880901ce 0x20143fb87fb0d6a 0x6960988625018a))))) (q (q (q (q (w 0x231a100c0e70401 0x8fc45088c51a86 0x8fe0308355055e 0xb3c11f8adf1049) (w 0x314211fc06106aa 0x13f41f384510fd2 0x217442c885b055e 0x8fc40b885110ae)) (q (w 0x303c64b8a0d08ee 0x18946298c2d051e 0x1abc2a78c30847f 0x734463428f918a) (w 0xa3c06f83631142 0x1efc4568891017a 0x25441d240df907e 0x210c23e84fd12f2))) (q (q (w 0x22920e6c839108a 0x80423e8a871ac6 0x163c2a781cd017a 0xabc0c38625140e) (w 0x210405e8200839b 0xa3e0c384770902 0x73650385530399 0x16743008d550465)) (q (w 0x318c6268497097e 0x20e43998451151e 0xa3c573820b0dda 0x37c0e68477090a) (w 0x61c312860b055e 0x281c2a9881e81bf 0x2f4100847708fa 0x189406f8825102a)))) (q (q (q (w 0x36cc2e040df830e 0xd8c0ec885b18ee 0x205c41882af12ea 0x6940c3823f01be) (w 0x2b8462640df8262 0x249a098c45108fe 0x7364f681a59252 0x27c2119c2ad0efd)) (q (w 0x128c1d1423f9a72 0x37425f84748747 0xfb6398880a874b 0xc1c30f8a6b0749) (w 0xf9c1d789370dca 0x231445188d10afa 0xabc506817b11a6 0x23642bc86ba874b))) (q (q (w 0x2b9c37586970746 0xd8c42044d1855e 0x325c26883a48b47 0xe96506817b08d6) (w 0x207c2e0c5751a6d 0x1abe4168829104e 0x325c4c783ed074a 0x37c0bd8b53141a)) (q (w 0x34ec11f43a5818a 0x202c3b48802847f 0x1a6461b46b5901a 0x23444678841017a) (w 0x1a5c09888a48d33 0x2b9c3dc86eb06c6 0x2d4c15786b50d32 0x143c56987508263)))))) (q (q (q (q (q (w 0x167461f8c7f0a5e 0xf9c22880bd0c96 0x209c40f881509fa 0x1fdc412882b1052) (w 0x11ac1d2823f0262 0x325c0bd8a0d156e 0x37c06280f5131e 0x13442d18b4a8263)) (q (w 0x2cd449b8bba847f 0x1b942be83e71232 0x231445188d11696 0xabc26883af1522) (w 0x1abc31586250c16 0x2d4c312846707da 0x4c4506898f0c56 0x8ca1d2c0df018a))) (q (q (w 0x22c4420857d185e 0x2e4454888a31126 0x362c32f83d48467 0x23941f38c2f0e1a) (w 0x237445488470ade 0x1adc5c488e71196 0x1ccc11983a30e2e 0x23e449086810e02)) (q (w 0xebc37386e90dda 0x1cb2119c46b055e 0x128c05e8a8f1b6a 0x209c40f88150747) (w 0x142c11944d1905a 0xe941f684d1047e 0x182c4c78a0d08d6 0x18ac5a9862501be)))) (q (q (q (w 0xa9a062c0c50262 0x2f448340df8dd2 0x8ce27e82848263 0x8fe1e8804507f9) (w 0xcbc56d86891a71 0xa9e1a9835500c2 0x2e32028c0511cb9 0xebc24e8cf7094a)) (q (w 0xd7c47f86e90f02 0xe9605e84cd120e 0x1dca1f6c0e70f75 0x15640568493017e) (w 0x24244f685f10392 0x24841898315124e 0x1b9437386d711f2 0xff616485e30752))) (q (q (w 0x23fc24f84990ae1 0x129649381cd0d82 0x128c23d8db50d95 0x13e42f844d1817a) (w 0x1ba43c08315074e 0x73435f88ff0dae 0x13e616485e3124e 0xaac60481cb0cd5)) (q (w 0x23fc3728909074e 0xb242f186db0dae 0x241a0e5c4f9017e 0x11ec080450b929a) (w 0xacc3878c088ab3 0x1bbc36483af05ba 0x15c6164877b0f0e 0xde615582b306f1))))) (q (q (q (w 0x1ccc547849b0c2d 0x6544938ad70d8e 0x24522d1c47f0592 0xcd457b466b86aa) (w 0x20e234cc391143a 0x1e62357c8430b82 0x8cc42146b5866a 0x163c2a78839108a)) (q (w 0x18ac61884810916 0x239467b46bb9062 0x1cbc47485f9075e 0x1a0453589210dd2) (w 0x3064251867d0cfe 0x61c35d884108f6 0x20dc41f86b50ff2 0x2fbc41887a31076))) (q (q (w 0x65456f46cb818a 0x210441f8355059e 0x7542ab470f9062 0x75646288a30d16) (w 0x1fec42885c110b5 0xa0c09086168aaf 0x41c5c488091142 0x2e8c17b83150626)) (q (w 0x1b5c3408733156a 0x1b9437486ed1226 0xd5416789970752 0x314c0ea81078aae) (w 0x11ac5a985e3192e 0x3ab 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(7,23576710020813959689510921),(8,1040449),(9,26598766346968594762637317),(13,30528992835895347489480709),(14,139653010686105),(16,8560190076241860485272),(19,125357748953229),(24,10872717319),(36,1188963496839159812),(37,23576710020813959689478148),(38,7231902881003271716997),(40,905313694988206213),(42,102815277228156),(44,900803498022609028),(45,1855518784765534233),(47,2580791),(48,1523770),(50,4685909891718998056985),(55,108312365498509),(59,14942214005766452543494),(62,3568541194861193425228125765881074310231269382),(63,1153027620029571206),(66,14496997529),(67,7121298999746791448729),(68,95668115996806),(70,1393943594006472153822324422508697033913155590),(72,202317387407369),(73,99517413433497),(76,128451320029296518781566984),(78,8117414157133615825029),(79,463926290916220973),(80,8523358232),(82,229256563998821),(83,139652540924057),(87,3501383072076922303766703468608220092350824471),(88,15975105562108967944211),(97,5923146977392742264197138486566916),(98,140199275798553),(100,9371761236095299428478),(102,9371761230047717007486),(105,9371761230047985442942),(111,69787005320092483896362109014213074950),(117,572025876515315757),(120,10604445847),(121,12215107735),(126,19647332203721133792616457),(127,16020111928430140967780360),(129,12618036868861905264713),(131,170628125935507089547024807072899217402458786001788948),(134,13023824702788266934294),(135,1143983580557942809),(136,140754468429997),(152,1387138925356883993),(159,14056855883913974325280),(171,1720444883154198590),(174,103366625961301252495630367),(177,126940679326662691903455254),(180,139103590457508),(182,106115422937245),(184,14966800539),(189,2089185),(197,1441187618107924497),(198,15503769763),(204,1947304454500553425822304321011718),(210,209460924948500),(222,1008911880453062808),(223,1612380484343226469),(225,127558718398637),(229,3512537522913345372911323720563902639039971334),(230,563000534916046868),(231,31133566412664003778420771),(232,100616388239512),(234,2854800311647153796446338211827162700241379348),(237,1387164214258737197),(244,38388006895661207014055961),(251,97020909124471417293168665),(256,5192928234554441185188480899293204),(259,7969835708091137572927),(261,5192928234554441230225578093944857),(264,1324087980348203042),(265,1324114368627269666),(266,8486344542155005001830),(268,1144053402029096988),(271,8523265057397478129798),(272,1134996176807993468),(281,5192928265382640088356160868376601),(282,8560190061397178253444),(283,70126220802705889611022470),(286,1153061708312830135),(287,250090486997218241700841046021),(289,309521885785477465060072136729),(296,1945606721976852550),(297,8301877105267274129460),(300,4686036001307274960969),(301,37782916652445147303510038),(302,13134568225872584024109),(309,102815948365981),(317,51177326554227825285614408649511403526),(322,5192928265382640074845361986265113),(326,1720444884831944751),(327,42540468416886621362784341154764922905),(331,1076457628526428294),(332,15504023725),(334,16040902827),(337,11437373172956055117849),(339,54710276649675484190728247),(342,983017480915911197966957854724),(348,58337570675921678262050950),(354,12282405021),(383,11437553315291882373142),(389,855784545655709849),(390,16980418733),(402,140754468815036),(423,1715938535150493746),(429,26598323548540835773751304),(432,4624944015786798733757227559231510),(433,3726535066005186781209),(434,106390158035981836828803097),(436,119686534117683002794442758),(442,2555776748051376657561661292544006),(444,2555776748353608112469717907914758),(454,1134975279509479447),(455,3726535070953660391469),(461,12986944727638819971089),(462,9445872504553489268901),(463,4543794599349214674518097890771080),(465,309514329519426472367152668697),(466,20770769625516127604034543695687786502),(470,89070643503128),(475,28413003779757911432544324),(489,22972247214591635689095172),(490,1459221259950268420),(494,983017480915911197966488092676),(497,564561111473924030507882152068),(498,4686036000207561662500),(500,179226167279687),(501,3763460089245669244944),(502,3210012722242485690388),(503,1638599),(504,1630311),(506,871613154393576503571420618821),(507,517249968874847473924858459855352206852102),(509,9445872506202958373081),(510,170154144772228119448092621793398899286022),(515,175928370536465),(516,110514207752345),(518,3568289389731831205532159521272591609015508998),(519,12617991831216364118086),(520,6899902028320287932460),(521,563003833450930196),(522,1917132),(523,210023633379407),(525,2535541384400568912232851265757190),(527,1459221259950268425),(529,623959260079200830417558478873),(531,128452353245149422426816524),(533,140754468577477),(538,465518653890705178656339263620),(539,6678387956155373379685),(544,139103926198300),(545,1135035763789889564),(546,8486403079602298429468),(547,980563363679048020811141709890),(548,11419353181773895727338197251643776348635954987012),(553,3578997151557035933713),(554,4612235513112163786769),(556,123159329734856),(557,123159329734800),(563,1876149),(565,123158724812825),(566,115459795042852448668024894),(581,17114603721),(586,1393943593674144825416911480216071001944039430),(590,208915598630941),(594,170157301932109500653883748887458555789318),(595,2211020359395978209648516473782299),(599,1153060607928934573),(601,26599578012717786016718868),(605,1139536613564973213),(613,176475307679780),(614,2398355982999265452057),(615,14462814860124271362078),(616,309514329740850451646450475033),(618,15034212510),(621,99135717674576324699168836),(622,115154870340786686196981849),(624,208915598762029),(631,9335110950025413558412),(632,1157531219388539030),(633,26599061548916969174122513),(635,4686035995256739479588),(636,20770769625516127862315993870324891654),(639,37726371496548079471665006867458304745435018952710),(640,119989614284947483120418820),(641,1612349146919657542),(643,1153061705292939447),(644,14647192232167689969698),(645,26598397412078324008796180),(650,13134536697924534312965),(651,881479806860929592300569116708),(653,237708969987889299084955287558),(656,1062977070777794733),(658,125907236135076),(659,1044961021390069924),(661,1387137825644011555),(664,13208364209366475726895),(668,15973802150),(671,130857387475110),(672,139101979648157),(674,9482666911307599921335),(677,1908935),(680,15237406969484752117785),(683,564561110920431609910869278745),(684,84628386433205103327625236),(685,1860053723763269682),(689,1067482317055295675),(690,16040960204),(691,15906676909),(696,34803368190578302036537622096354061791877455200260),(697,15705284765),(704,1711436584656314445),(707,29319919509897518627930137),(711,17181761752),(712,37782326356634788463640596),(713,140204712665245),(715,1139540462862295213),(716,240188780625112002195978715144),(721,94293254940205751423917817908666950076389426492243974),(724,1008905833206161504),(725,140754468855996),(726,13503584176538450182190),(727,131407344877742),(728,1144042963783704774),(729,16980386008),(731,127558718079110),(732,38388006895682650980933681),(736,4612140935320965455897),(742,233104653172786),(749,17181515929),(754,140204712960220),(755,1139531665762648237),(762,869290396399935622),(763,119989614136321549866778630),(766,1387176308752285716),(771,1139540462862344365),(774,9445881522745108816055),(775,9297978736455878959163),(797,247607956756579826726766428164),(798,14352044320389790793794),(799,14499438098204019703812),(800,1825580282690812405835944039596036),(801,14647012050793696116740),(802,14794586003383372529668),(803,14794766178158820032578),(804,14610172612439680614406),(805,5192928284428202350172623195349017),(806,31739131955413126791725489957255676044),(807,1860056473280430127),(808,1540314091594899526),(809,196266382622740),(810,3514653),(811,14351918195407746891782),(812,3547417),(813,15237402452140222726169),(815,3252549),(816,16980025517),(817,7379517354441903448118),(818,3350797),(819,15237235799160585879571),(820,14462598659850004201478),(821,2398342472200383365142),(822,3219749),(823,9298059802902398820449),(824,15089787958356128956422),(825,188574432247858),(826,3481929),(827,3481959),(828,163418362088262686699541282820),(829,3252501),(832,3449113),(834,4686036000207561728045),(835,66497856833785376866992273),(836,855787295844180131),(837,8264979114614571147327),(838,3350811),(841,6899906537417474179206),(842,3547421),(843,3481969),(844,9408681751339114668184),(845,3514697),(846,226507784929381),(847,208915733127260),(848,3252517),(849,1612345298024538159),(851,3252519),(852,519972560624343499848986184133241045385222),(854,3350823),(855,564561110846505006631399694361),(857,3350827),(858,7010605020107605516340),(859,1477290635450581059),(860,3547437),(861,631417429123479765193327018009),(864,2398342471100536193044),(865,126458333544548),(868,3547445),(869,5172484922670101647423445978521620),(871,3449143),(874,3547447),(875,3383611),(876,3416379),(878,3547451),(879,869298094726373530),(880,3350847),(881,16980385945),(887,3547457),(888,14499618272979467206722),(889,196819494387719),(890,12618009845614873600070),(892,3252551),(896,3449161),(897,126456052408487),(898,10872717379),(900,262472608100405034159400132612),(901,10872717391),(902,14610298737421724516418),(903,67706561323945735074775065),(904,15053020595190753755202),(905,15705145479),(906,842268249215500451),(908,6936818041613744103564),(910,109962035494984),(915,139648849444990),(916,139650594676862),(921,3514721),(922,125355198283876),(924,89070911914012),(926,1878069771338817572),(927,3449189),(928,572025879065829412),(931,11843264612215109984301),(933,4612235516959917588512),(934,126454709911654),(937,10872717398),(943,100066430844982),(944,89070643478552),(947,563017030208028722),(949,138549337817212),(950,123156175028320),(951,103366643687583),(952,4612172439626294001684),(954,127005875372196),(955,16783471058415629500713516919341580320),(956,1396149973036736534),(958,1657384043010400304),(964,1135006622772535420),(965,7010609527555322273949),(969,140200283398310),(976,94568872706092),(981,10883930309550351187974),(982,8032705742153564118512365650313222),(985,14647012061241271173124),(987,1148520721598988442),(989,279253417023684628),(990,11806353092076055748637),(992,76170960599260626574221445),(1002,314466089676631048810878378009),(1027,1391660669208150038),(1041,196270208417872),(1054,102266795630643),(1066,1892505),(1074,972864940955304072),(1075,15034212503),(1077,15435874376),(1087,1031434277978685592),(1095,118761014403205),(1103,507612242114560930430376452229),(1111,9372085530455996473470),(1113,9445877019145481330814),(1117,869299743993495686),(1119,15237474527328661594185),(1121,855784544783171718),(1137,139100771754118),(1139,12986944725439058542621),(1140,12618009843965538787359),(1141,1612345298024587311),(1142,12618009843414642122777),(1143,12148056198),(1144,1396170314471628838),(1145,5111617867774800194426637260103700),(1146,1148524020670529670),(1147,193137990749621265948722987014),(1148,3416373),(1149,1860020734655873046),(1150,208915598770235),(1151,3449141),(1152,140754468831457),(1153,2150158270771006118228631549427716),(1154,1148522920890466438),(1155,169328482099220),(1156,169328750534692),(1157,3481957),(1158,1148522920622030982),(1159,11843372700804451852310),(1161,3383607),(1162,2398355982999265476630),(1163,869299743725060230),(1164,3383655),(1165,2941285),(1166,1008895387510153312),(1167,2097305),(1168,3416445),(1169,8117414155484147122321),(1170,6899861499772402901137),(1171,169328750534676),(1172,3121461),(1173,37783433354950488090910740),(1174,1441205211435089945),(1175,38387896242244754222948402),(1176,869292046472691846),(1177,869299194305028256),(1178,1387164214124494893),(1180,172884213652326751530160130504031968894982),(1181,71335072866874920239603864),(1182,1396148323769171990),(1184,1396151622572630038),(1185,227057339220018),(1186,77378373745326065938858118),(1187,12148048025),(1188,3121467),(1189,1153061707239137463),(1191,1148524020469473414),(1193,3449175),(1195,886472666326762175451621629988),(1196,127558852591799),(1197,3137847),(1198,139104060145821),(1199,13577938670708035428397),(1200,1860038329056813078),(1201,15827770334388765138966),(1202,591766472234252072748730212377),(1203,3383679),(1204,15839568035),(1205,139101174407316),(1206,591802740193325966759576395801),(1207,77378373745326065938833542),(1208,129757741351061),(1209,9445602263833748152454),(1211,3121505),(1213,1900697),(1215,4612172460517820334109),(1217,4612172457769041264672),(1218,17181761765),(1219,140754468438173),(1220,127558718529700),(1221,194068164771872),(1222,1139516820879024262),(1223,1892535),(1224,2150158270771006118235229424582662),(1225,9445602264933595324550),(1226,7464194160325719286939221154316294),(1229,14093884496543291498551),(1230,3023207),(1231,1153060607391924373),(1232,14966554779),(1234,17181745368),(1235,1157524068602740788),(1236,1153060607593291957),(1238,105563988983872),(1239,129757943210185),(1240,1139538262564020377),(1241,139103792013528),(1242,127558718398628),(1243,15369576612),(1245,15369576621),(1248,98966919217204),(1250,12148121748),(1251,8707894633220059406488),(1252,15570903193),(1253,12617949347),(1254,3416421),(1255,3023205),(1257,797232802361991302),(1259,106115154436246),(1260,12282257558),(1261,386269332112014665571836854288),(1262,77380661164111953040482438),(1263,16980484269),(1265,1391667816771911716),(1266,1153061708312879287),(1267,16980312257),(1268,1900745),(1269,106389051208817216625811481),(1270,208915598639163),(1272,12147916934),(1273,139103792013465),(1275,140754467790941),(1277,846776247359135892),(1278,1153060607593291949),(1279,102816619536547),(1282,86321931665544),(1283,140204712984792),(1284,106114751643782),(1285,106115422937238),(1286,201),(1287,1603350193733672996),(1288,1477229061658451975),(1289,3137917),(1290,4686036004055584038967),(1291,140754468479133),(1292,6369444187942954241130943197143090),(1294,140200283398294),(1295,1153060607593242781),(1296,140754468429981),(1297,16912449608),(1298,855787295844196515),(1299,15237708729900702588978),(1300,9371810715761507786807),(1301,8523427209522172502112),(1303,140204712886460),(1304,8523427191929986457664),(1305,11585104753182225391642),(1306,96218677280931),(1307,1148557009039663292),(1308,1657394489109307472),(1310,1396185707433091094),(1311,140754468315293),(1312,725165861937872960),(1313,554002134572900388),(1315,11585127269531094761514),(1316,1612349146651205670),(1317,12101460469257547055121),(1319,401132468977764085492573405188),(1320,208915733127276),(1321,1657384043010195473),(1322,1657384043010334737),(1323,17115392637104586048600636859390935044),(1324,1603340847884836900),(1326,3121463),(1327,16980459741),(1329,15571132549),(1330,1148557009039663285),(1331,1062977070777999577),(1332,1004400035360940166),(1333,3383639),(1336,14021128846213328445476),(1337,170436516528135),(1338,4612172442925231693872),(1339,107602994903118861514080309),(1341,175926222757905),(1342,217897094246408121622296969236),(1343,3514649),(1344,12483518615),(1345,128655344099495),(1346,12752183459),(1348,129757876101284),(1350,1441187619047448601),(1351,12986944727638820331552),(1352,141295700901984),(1354,16980443329),(1355,15503704247),(1356,103366643761308),(1357,17181761737),(1358,12617949341),(1359,3800484171886946000916),(1361,1612358492500041798),(1364,208915598884965),(1365,12986944727637813362713),(1366,1603350193599430724),(1367,1139539363417817152),(1368,13208332683068834390054),(1369,1144042406913482861),(1370,11437373172956055093273),(1371,12282257560),(1372,563009333223882800),(1373,563017030879019056),(1375,124828342847467732846960710),(1376,169328482099236),(1377,26296534919090384597680153),(1378,4612235516962333802532),(1379,869294244891959444),(1380,99135496273106796059697160),(1381,93701122533612496628408345),(1383,1396146124611698710),(1384,563017030543646770),(1387,26598323611591230288461832),(1390,2398355982999265525792),(1391,26296534932601183614009369),(1393,1711437685778554909),(1394,1711436584387567645),(1395,1441205211434950681),(1396,2576128491667288936085706539925510),(1397,8707894630471481794700),(1398,855787295844057244),(1399,1058450378654703789),(1401,436961110308472910821522481204472924282900),(1404,14056968457410037825562),(1405,140203706007647),(1406,6936768500367971164203),(1407,95118897062021),(1409,11437733474670140080153),(1411,12617996333166656675865),(1412,1612358492500041766),(1413,1148548761762881719),(1414,37887541377321827859103476480848560132),(1415,56523776100114064710279313),(1416,12215083159),(1417,85838345315541998721253396),(1418,3023169),(1419,13577258555143807836205),(1422,139102986444981),(1423,1157548257858814016),(1424,140754601893951),(1426,2150098839976533167854894152990724),(1427,2251510887994791519974630409420804),(1428,262472608100405034160608231430),(1430,103366241132707),(1431,141304223744064),(1432,2576128492272046993798200480104454),(1433,1148557008100139198),(1434,1612345298226036774),(1435,141300197212256),(1436,1720444884832018494),(1438,12987079838376689066057),(1442,1720444883556614203),(1443,14093884482798926413883),(1445,1157550457016320096),(1447,96768030212135),(1448,1139541010067857462),(1449,1008892082800304153),(1450,12282282136),(1452,131407546204334),(1455,12617949228),(1456,267425577478545607964517515332),(1457,141295700672576),(1458,4706091016191851477460166745243721),(1459,208915598762085),(1461,128656552230976),(1462,9408978994413086105734),(1463,1139539913710731452),(1465,195720251220004),(1466,7748194933777477551852326106562566),(1467,1720444884832018526),(1468,3023157),(1470,210015244214319),(1471,227057338966066),(1473,1720444884831445023),(1475,1441187618846138393),(1476,1585320401054588960),(1478,63140865323836744350787136037151031302),(1479,1139514621720789020),(1480,1261056276323049479),(1481,139100368904216),(1482,1441205211435089949),(1483,139653614125128),(1484,38386973832960382815485977),(1485,9335119966570986971188),(1486,12752183319),(1488,138554170245244),(1490,1441187619047464985),(1492,1860035030454681622),(1493,564532698138107373520033136656),(1494,869298644078395420),(1495,105015105847459),(1497,554629177676250378731163729936),(1498,14093884496544365240375),(1499,125356473483364),(1500,108312969625734),(1502,1603340848153272388),(1503,96725650673923516201844767),(1504,4612172462716038299684),(1505,17114661057),(1506,4685909891718796730393),(1507,85837127659277656353087508),(1509,869298635421351964),(1511,169882935853115),(1512,563017031013466192),(1513,14093884496544365551703),(1514,196271215165541),(1515,4686022494357153366096),(1516,7121294495048188510236),(1517,842272647731773593),(1518,16980123801),(1520,139104127631533),(1522,1764762774112797123438590556241924),(1523,1058448727910678691),(1524,2941239),(1525,25942680003083386629978382538154258800297690316804),(1526,102816485318820),(1527,12550840493),(1529,11363649242107861958661),(1532,2150175607069896720337866078683142),(1533,1769673),(1534,1441205211435089951),(1535,1441205211435032607),(1536,209465153175602),(1537,869299194237894814),(1538,1135009372893569078),(1540,419240837358325359305714266051415610802180),(1541,202864257794080),(1543,17114833112),(1544,1876184),(1545,38387896264763852542631984),(1546,140204713033918),(1547,272377942098623961824756162585),(1548,84628386433217747979804692),(1549,31133049917325893372657684),(1550,169335864123445),(1553,129757943210201),(1554,2097377),(1555,29319919527920164951162950),(1557,15237474524030059487254),(1559,84628054328772927114387461),(1560,17181769953),(1562,29319698144463385218441247),(1564,463926290513502228),(1565,99135717634043377827258376),(1566,1153060608600219836),(1567,4058770141607283523654),(1568,10403119255),(1569,1441205211434975257),(1570,1387137824704405529),(1571,1657385142790397997),(1573,2097353),(1575,110512731095193),(1576,4058747620859159560240),(1577,2097383),(1578,140754603065568),(1580,106389051217826614904102941),(1581,1860038329056813126),(1582,4612122917624928198726),(1584,1715941283929563174),(1585,12986944728738331959328),(1586,1720444884026638427),(1587,91270472073265),(1588,7140101456227307312058351917121553),(1589,7379472318445629743148),(1590,106389051190802267890778143),(1591,1603336999258398793),(1592,17114341529),(1593,139104060022941),(1594,519972560238955430832119850388857202802694),(1596,210565000568933),(1597,572025879401390128),(1598,31133455808772301266485295),(1599,272377942098596936378701365316),(1600,1967628966458137380985054450286598),(1601,208915733127269),(1602,7379382246453082333208),(1603,855784545118765200),(1605,1892568),(1607,563017030409257008),(1611,2097381),(1612,13577375654783446949961),(1613,1876121),(1614,125905893957798),(1616,314470320990737138909272211462),(1617,31133418946813750225215520),(1618,14093884498193163231319),(1619,107602884312722561030332461),(1620,25502392427),(1621,15839568073),(1622,104465886879903),(1623,119997251088368065554096134),(1624,4686036001307275001894),(1625,17114529985),(1626,12138380987250208456726),(1628,15504023768),(1629,20771378174561053910273186345859284998),(1632,118757188673605),(1633,980563363679120083354257047618),(1634,208915598680141),(1635,972883632921452694),(1637,208915598680155),(1638,17114833128),(1639,127555160301605),(1640,12148121757),(1641,1715941285204647998),(1642,127008962543780),(1643,1646745),(1645,1711436585126076507),(1647,6752080356856761720880),(1649,9445602263834016800944),(1651,140203303641304),(1652,463926290513543213),(1654,314473645795076575262272897056),(1655,3800421132487614578713),(1656,1843393),(1657,2576175538225296778784306335186950),(1658,1026926279700283441),(1659,2535571098588731946571302363709446),(1661,12953493661),(1662,8052879214241725106761782192553988),(1663,15975276702193544249352),(1664,1157519670690938924),(1665,9482491239581621387313),(1668,5756068766866727477272),(1669,103366240927877),(1670,572025879065829424),(1671,96719821637921805393444888),(1672,139650124783742),(1673,127006143783075),(1676,139104127631589),(1677,208915733127213),(1678,8707908136872115470388),(1679,16979959965),(1680,1139516821147672728),(1683,563017030543646756),(1684,99136972080194934712959049),(1685,127558718095469),(1686,255045270022387703670724935702),(1687,31133566493744191240454166),(1688,17114259631),(1689,37782916796574630708518941),(1690,37782916796574630708224025),(1691,4612172460518357049369),(1692,99516675170438),(1693,1499271),(1694,684600475647549464),(1696,11363649242107862163476),(1698,887305894756647045),(1699,1153060608666935469),(1700,139104127385773),(1701,563017030879166514),(1702,36875853456449237563097110),(1703,1720444885033402462),(1704,12282282143),(1707,980563363679120080605477978178),(1708,163419269004006344253384073222),(1711,130857454854307),(1712,1715941283929243707),(1713,463926290647785517),(1714,12617949317),(1715,572013784035156041),(1716,139102986404013),(1718,1148520721598955670),(1719,1603338098971156525),(1720,6641399880319473623092),(1722,15827743316089602908192),(1723,12550856879),(1724,106115422937254),(1726,4685936921014551617581),(1727,7121289991998451941527),(1728,127008962560183),(1730,7379508347242648707124),(1731,139653681873022),(1732,972877585808826513),(1733,12101501009900731940932),(1734,1153060608599883949),(1735,2398342472200383283220),(1736,1139531664621289536),(1737,1860043277731414054),(1738,7969813179097481904264),(1739,12147916933),(1740,12147957893),(1741,8032626513990533241755717719015430),(1742,628940037776913478527738871934),(1743,6936768500367971418155),(1744,140200014782623),(1748,6936818041063988297868),(1749,10805772439),(1750,8707709976289488380037),(1751,7121289991997915218074),(1752,119997251088368065554128902),(1753,1139539363417735222),(1754,1878069770264682516),(1755,1396185707433091110),(1756,1157525168248848438),(1757,9445872482560169451654),(1758,140754468577468),(1759,140204712763580),(1760,15503646873),(1762,14093884498192760496190),(1763,99517413482653),(1764,8782533445845597685855752194072582),(1767,202864257908784),(1769,1391681011582804004),(1773,1900743),(1774,238048227270692),(1775,141304358756510),(1776,26296534919090384597655577),(1778,14094172729670302965847),(1779,84633256837594344912584729),(1780,11437229051169768382483),(1781,815242253136265244),(1783,1860053722890461237),(1784,7969849226587675009158),(1785,106115020202132),(1786,7969700589106596290696),(1790,140200014717072),(1791,267425577478586144759210360900),(1792,140204713001148),(1794,208915598368813),(1795,2150098839976533167856543420432388),(1796,208915598516253),(1797,11437229051169701388310),(1798,1153060608666984621),(1799,7379400247656378327068),(1800,783714856385847430),(1801,175926223028271),(1802,175926222970927),(1803,137487037547788311558150771558505498329092),(1804,102258943975479),(1805,869290396399902854),(1806,9298028311789867204636),(1807,1076429038606450768),(1808,1053963820920447028),(1809,6936682918229544542235),(1810,38388006895683750492110877),(1813,9297888682611179692156),(1817,8486403079599613861916),(1818,9372085528807869751422),(1819,103366736641765694752677910),(1820,56826413320329801267052684),(1821,972865490711117969),(1822,13208620914545437368393),(1825,105565264322624),(1826,163424407381511107640194809860),(1827,8264871014483444801632),(1828,123157450367072),(1829,123157450268768),(1830,824255500577439880),(1832,209460656513044),(1834,107603769666379853054386229),(1835,779214005940240520),(1836,13208332681418425802787),(1841,139100771754148),(1842,208915598639149),(1843,263407354616377900741002057703977473162736818802786310),(1845,15385147560757058314260),(1849,195720318328899),(1850,9371981940517473091648),(1851,1139541010738946112),(1857,103366240927830),(1859,842272647731642501),(1861,1787958741967364130),(1863,124828342847467732846960713),(1866,16980418785),(1869,973114565064578500976355360772),(1870,169328347611155),(1871,792724804889419921),(1873,139101174407331),(1875,729669461498568728),(1877,5608382212191738732568),(1879,1482905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d2c1d480e7121d 0x41c42c868b118a 0x11ac5a985e31822 0xa94579410783aa) (w 0x1a2c1678ac30752 0x34da141c859118a 0x21442ab82f79a56 0x128c54745578ff6)) (q (w 0x2ad430bc8091142 0x1b9437689130e66 0x155c1aa82cf0752 0x75408385cf0506) (w 0x33445068b5308d6 0x1840bd870f03f2 0x1b2e30580c50d96 0xa9c40888f311a5))) (q (q (w 0x211c0fc8cd102f6 0x16ea153c7d110be 0x17bc10984d90a5a 0x9f43248cf70d4e) (w 0xbf42e482d10982 0x1a5c55a847111d2 0x244c53585511242 0x40433e867f0d06)) (q (w 0x39c0ca847b14fa 0x14b62ba825a85a3 0x153c3fc8843030e 0x21043158c3104a6) (w 0x22c41f80e705a2 0x20ec41b87a50112 0xe4c1ca88310f46 0x94e1a980c517de)))) (q (q (q (w 0x155c08080e70c2d 0x1bb414186810e66 0x41c1d485cf0dd2 0x28345a9846b03aa) (w 0x5ec38781f919a2 0x1b2c1a9825300c2 0x41e30580c5054e 0x92c18d8e211245)) (q (w 0x7ec4e041d5866a 0xafc03481d504de 0x9ac19a86b5120a 0x153c35741d58f4a) (w 0x15d468e42538aa6 0xa0e1298d370ad2 0x115c3c3804b19fd 0xa9e2518d350bf2))) (q (q (w 0xa9c2ba81c31085 0x31412982831072 0x11ec0c380e71076 0x70e41f835f06ba) (w 0x70c0fbc1f71729 0x20c435d88410946 0x14b442141c3907e 0xa0e3158c310a9e)) (q (w 0xa0c42084a303ed 0x61c05d81c306a6 0x20fc07381d50ff2 0x3145f78831108e) (w 0x271205dc1070166 0x5ec38741c38166 0x41c05d80610386 0x19646f340bb818a))))) (q (q (q (q (w 0x15d411c87371086 0x9941308253151e 0x1edc18f84a31a66 0x31043fc8b5308a2) (w 0x1a6442388411072 0x3d45f78391143a 0x170439a410788d6 0x1dac3b687390e3a)) (q (w 0x2714668846701b2 0x262460841c3941a 0x318a0eac1fd0a9e 0x2f44399859d15f6) (w 0x210c55485750f0a 0x20e4228819503aa 0x178c0bd8841141a 0x8e4694884483ef))) (q (q (w 0x7f464b854f0a8a 0x24843808aa91086 0xea415f86e70dd2 0x1e941d08353121a) (w 0x178c0ca845103ee 0x211c41f88411072 0x11ac08380610386 0x2ec0bd8a0d156e)) (q (w 0x202a05dc0c501ea 0x224c45887c3074a 0x41e5a98a9110b2 0x127421285751755) (w 0x1e0409a8ca90bf2 0xd7c36388ff0caa 0xebc13f8407120e 0x70e2518db50dce)))) (q (q (q (w 0x217a0fbc58b0a3d 0xd544278853094a 0x1ba453983a9170e 0xb7c35f88ff1226) (w 0x9ac3b64253832a 0x39c23d850a84c3 0x2cc3a9875f04cb 0x224406f427f832a)) (q (w 0x39c47f80fd115a 0x142c4838ad7006a 0xd8206fc195058e 0x1f1446280e7040e) (w 0x35413f428390b2 0x1f04125826e84ff 0xa9e19a806b005e 0x39c2ba84951229))) (q (q (w 0x1c1438580310e6a 0x1dac018c1950ea6 0x92c49242d18ebe 0x223c6f88415120a) (w 0x1d7a1d2c00503f6 0x5ec14183a50062 0x2ec062826b03aa 0x39c10389148063)) (q (w 0xc43e8885f1196 0x7540bd8283032a 0x2472018c0bb018a 0x298c130420784fe) (w 0xacc279427f8a9e 0x142c71186668507 0x2c3460480b70d7e 0xd741af81df0506)))))) (q (q (q (q (q (w 0x1ac1b085751782 0x9fc4678261001a 0x1f0c45180e7058e 0x234c42c88931162) (w 0x120423b8335118a 0x1c4c2db400d890a 0x7f42a7852703ee 0x1dbc044427f84d6)) (q (w 0xf7c25b804d0296 0x7ec0358da9000a 0x1e2c0444361866a 0x92c13782bf120a) (w 0x1ac6d48361082a 0x9fc168800503f6 0xc42408207001a 0x2ec062826b066a))) (q (q (w 0x23740738c1a801b 0x11ac06f88cb1152 0x8042a9846a8063 0x41c42c88c50ba2) (w 0x142a100cb530c16 0x232a06fc0df071a 0x37c23d88090386 0x241c47f86e90752)) (q (w 0x260c263837881bf 0x128c2ba84d10b22 0x1fec42f885b10ae 0x37e06f87a710a6) (w 0x30d4677828314ad 0x38cc401880f01ce 0x20043cd88051012 0xc405e80bf016e)))) (q (q (q (w 0x2142018c46b16a6 0xc43fd885f05ee 0x26d42e881070532 0x8020e1c1fd0a9e) (w 0x17e2100c80b017a 0xb746548aa90892 0x103437388f91242 0x15d416380e7122a)) (q (w 0x202440687fb040f 0x2044400879b100a 0x37c05e80bf016e 0x5ec5a981c30402) (w 0x3418780c50c16 0xa3c46241c38176 0xb64305880b020e 0x120401881078902))) (q (q (w 0xe8c4284031890a 0x2d4c3fd885f10b2 0x2024103880c84ff 0x2044400879b100a) (w 0x37c05e80bf016e 0x9fc08380310532 0x11dc240848516a6 0x314187800d0386)) (q (w 0x13e2006c0bb0c16 0x38c46588ad1122 0xd546c7803501ce 0x22b444883fc8063) (w 0xd5448a803501ce 0x50c0b884f481bf 0x81e073866a8387 0x70c0bc80df1196))))) (q (q (q (q (w 0xc40598469004e 0x2b4442e41c3895a 0x20f442f885b180a 0x20342f1824284ff) (w 0x70c05e88111012 0x153c13f83550062 0x1204673848b0b1e 0x18406282570c56)) (q (w 0x234a0e1c0bb001a 0x385470342438846 0x248437282dd1952 0x1b34489831311f2) (w 0x22c43e187790396 0x2fc05b80f71126 0xc40c08191032a 0xd5412185e301be))) (q (q (w 0x1bac02380988063 0x32ac1d7806310a2 0x15a467b89910cca 0x12643888b2910b6) (w 0x32a455485f1093e 0xd5c1ac857113da 0x94c1fe80bd017e 0x217c42c8c05032a)) (q (w 0xc442787a710a6 0x34030883d0386 0x3605d80c504ae 0x92c2d788671615) (w 0x287454b8c410f6e 0x31407a83911aee 0x16da018c00d02f6 0xd5c70940638a9e)))) (q (q (q (w 0x1bbc3648b871812 0x2f043c381e703be 0x233c2ba84551552 0x22c43e188a300c6) (w 0xb2450687c51126 0x2660bd80610bc6 0x298c11a803f00c5 0x37e50681fd0a9e)) (q (w 0x1e045c48b871719 0xcc5bf87330dd2 0x1b1c47f849f0932 0x249c0e68ad70d7e) (w 0x6542f182c90d82 0x349c22a8e168067 0x224445088c9118e 0xffa0e1c7bf115a))) (q (q (w 0xf9c02386e90e02 0x22945d58b29075e 0x127c24c8cf711ae 0x27b42f88aa91952) (w 0x72e0ca85e30ae2 0x90e44a8b7f0d39 0xdc3e58d2f0f8d 0x1cb2129c0350072)) (q (w 0x2965c488b5014a 0x2a5c0e182530395 0x90c1a9835706b2 0x178c0ca80a50592) (w 0x1ba43408b908387 0x2940e1892d07fa 0x178c16480df0486 0xcc05b80bf032a))))))) (q (q (q (q (q (q (w 0x11ac07a8ab70132 0x95c0308a0d02f6 0x38f41814033818a 0x306c35f80dd1232) (w 0x364c37e4099924e 0x3e41818c3b0412 0x201a052c3e701ba 0x2fc67e40df87ce)) (q (w 0x294141864901be 0x2a5c46e8099016e 0xb241a9835706b2 0x6543e78899117a) (w 0x171c63740a588a2 0x190439083150952 0x2a3c0ef80b70c8a 0x1ccc16e8927185e))) (q (q (w 0x1b5c47c89cd0d02 0x1ba437684c1098e 0x24b42c386e50dce 0x4ac03188d9014a) (w 0x1f3c3e888990592 0x234c0ca8a0d1152 0x7dc5d0406382f6 0x2960fe854f0a4e)) (q (w 0x26406fc35301f9 0x306c05288d915ae 0x263c40888dd017a 0x232c454819500c6) (w 0x2adc235803311a6 0x283401880610592 0x3d405d800d02f6 0x244c02d400d818a)))) (q (q (q (w 0x159c4b84031956a 0x2b5c06f8c1a8067 0x1ba45c3405b8132 0x18e47f82ab0b46) (w 0x2fbc7068dbf1735 0xba2052c625066e 0x7e41a48c0f133e 0xd5401840bb8c4a)) (q (w 0x1fe4418883f059e 0xc63128a3f0176 0xacc3a78bf91ae9 0x14bc2bb856b0556) (w 0x11442ce8c3f18a2 0x20fc27e83e70c96 0x2114420883908d6 0x263c0bd8a0d1086))) (q (q (w 0x1fe40c38031192e 0x29403087a3106e 0xc605d8625147e 0x2402052c6250221) (w 0x37e31284af1a92 0x215c40483550999 0x2d4c10387fa81fb 0x216408382008223)) (q (w 0x344ef80c4820f 0x2f1c4738e668387 0xaac15986550e66 0x214c16f86c10d8e) (w 0x2f4105884f0f4e 0x155407e811108f6 0x180424b84b5082a 0x37c5a981070386))))) (q (q (q (q (w 0x28fc0528061107a 0x31400680310c4a 0x37e19b860c814b 0x2f416f80630d81) (w 0x22b446288091142 0x18e1648b530f7e 0x234445180bd00b5 0xb245a9880b119e)) (q (w 0x143c6ee875080b7 0x167461f8c7f0a5e 0x200c27e864b08a2 0x1894406880f1c66) (w 0x24345ac8c1481fb 0x8bc054803f0436 0x9b422c8ad70086 0x18042ca826704d2))) (q (q (w 0x3a083c6250c0a 0x4d45e38b89151e 0x23c15586550e66 0xb7c56b86c10d8e) (w 0x3f405e8107092e 0x184164806300b6 0x6f45a9846b01be 0x325c4c7817b141a)) (q (w 0x3d451f8031014a 0x189430580c50742 0x784657400d801a 0xd7c5d2400f855a) (w 0x16e6ef86228063 0x2222031c15f0ef1 0xe441bd88e10022 0x2962f18d26811f)))) (q (q (q (w 0x29c206fcd950229 0x18cc40d40fd8b06 0x85c72b41078022 0x4d62708cc28223) (w 0x1c1c5ba841d0801 0xd4c18341bd8f2a 0x3ec42681bd0387 0x21e423880dd01ce)) (q (w 0x2cf4228871f0f5e 0x11ec63181930306 0x26b20dec4c50e6e 0x6f443d41cb81aa) (w 0x7866b38880837b 0x8066938dd30bf9 0x2c1a105c0291359 0x184a121c47b098a))) (q (q (w 0x94e1b68313050e 0x329a133c4fd0825 0x7c44428ddb031a 0xb94362890b1036) (w 0x82c0f680b303b2 0x84a134ce43106a 0x1524653426d8f56 0x76417286c51216)) (q (w 0x22140f6881b0166 0x390c41a820b03e2 0x1224607420b84d2 0x93e127831c84d3) (w 0xeba13fc54f0a41 0x91c6d74283831e 0x9d2143c3350bea 0x158a13ac24b0572)))))) (q (q (q (q (q (w 0xb2449a428f9176 0xea40be8b8c8533 0x140a156c49d074e 0xaac0cc42d18b3e) (w 0x56c30a41998566 0x28620adc36f062a 0xb6616786dd0daa 0x145a17bc4c508e9)) (q (w 0xb9416e80b30b96 0xde613587d886c3 0xe3618e829d0c39 0xe8e06887b113e1) (w 0x1ffa1d2c1891c49 0x278c17143318662 0x11d44a9816287bf 0x306208ec4c7023a))) (q (q (w 0x64c0824163817a 0xd4c74d4105808e 0x3541f0846887fb 0x108e2f48bb4881b) (w 0x16241058aaf08d1 0xf661ec89af136a 0x281c65c89b31ce9 0xc221ecc54f07b2)) (q (w 0x172c56244258ca2 0x318a224cbc11486 0x29ac399847101ee 0xb84289873b0e86) (w 0x13145b285c90b8e 0x9b222ccd67110e 0xdcc1b882fb020a 0x2134163806501ce)))) (q (q (q (w 0x1ebc43e81df12b2 0x9b66b388870fc2 0x2f443183390ffd 0x122e16e82e50592) (w 0x11642b4845d0c11 0x1b2423b826d0916 0x1f840de86d50cb2 0x173c43d88810c72)) (q (w 0x135c305848507de 0x16c42c48c22837b 0x173c31c81bd110a 0x22046b3888707de) (w 0x135c305848510f6 0x9b600c8c08837b 0x233222cc633142d 0x39c6c7445d801a))) (q (q (w 0x129673b881a892b 0x37245df81990751 0x1dec3c386d70dde 0xb1c2f18a751552) (w 0x26445c6818a895f 0x62e654849d1c12 0x13060c5835f0559 0x184c05581c7164d)) (q (w 0xdac51e8db7148e 0x2c92266c2530032 0x184c2af81c9015a 0x94c00c8a47062a) (w 0xef40d988ba89a3 0x128c73244e1878a 0x13e605b8e9c89e7 0x32ba1adc18906b5))))) (q (q (q (q (w 0x3dc70545038bee 0x9b6163890704da 0x177434f864f0ef5 0x147e00687f08a2f) (w 0x148646f85531392 0x149e008800d11bd 0x18cc3188a2f0039 0x15164ff885c8a5b)) (q (w 0x155619a8287028d 0x2722abc62d0c3d 0x9ac3a6809d80d6 0xc544a485f08abf) (w 0x85c74f8dfc8acf 0x237c00888868ae3 0x119c2e088d68aef 0x28344538eaf0fe2))) (q (q (w 0xb16162880f11ba 0x237c2c3c2690a3d 0xcfc2c8c8870022 0x5ec2bb42c5858a) (w 0xb140bdc8d119e2 0x3440e8874c858b 0xb1417582ed0052 0xefc1c28a0883a3)) (q (w 0x36417442c5878a 0x272c6b2874c870b 0x21cc1c088de8b47 0x203a2dbc5e30bba) (w 0x121465945c78972 0x203c69b88a70b97 0xcfc46e857d067a 0x17f62d1833b1056)))) (q (q (q (w 0x17f4468862f1849 0x13140c48cec8bfb 0x203c67888d10946 0xdac46485e3067a) (w 0x74442e832710e6 0x23743f885fd11be 0x23422fec5a3067e 0x1fc42fe847b19e2)) (q (w 0x23ec3bd45fd9192 0x120c08980dd14a2 0x15f416781b701a2 0xcec415833f11ba) (w 0xc9c439836b0bfa 0x120e0e8885d0b46 0x23442798a131b89 0x74442e836b0906))) (q (q (w 0xcf4407832710e6 0xcec415833f11ba 0x17f20e8c8c90b46 0x7460e888df18e2) (w 0x3522241c5e91335 0x147c46f45a39b7e 0x182644385fd8022 0x3444f841d183a2)) (q (w 0x4d20e8c7cd03a2 0xb2418c400f801e 0xc66035874c826b 0x9d2306c91f0fe1) (w 0x12dc3a6841500d6 0x9d613583410f9a 0x221a30bc0d50429 0xdec5ce462f8a4e)))))))) (q (q (q (q (q (q (q (w 0x12cc33f885d0202 0x19060e888451b6a 0x128c464847b0c5e 0x13bc5f046458312) (w 0x1fc432288dd0b2e 0x2cc0678029004a 0x1812012c617101e 0x1512277c3370a5a)) (q (w 0x17e43c386c9120e 0x14b60e888450aea 0x14b446b81f50065 0x2374251874d0166) (w 0x74401280db09de 0xc72012c617101e 0x386c6c440db86f6 0x7d6244837d1176))) (q (q (w 0x13be1dd81a115d9 0x148c147842d0b35 0x235c0ec854f12d2 0x1e1c3648d4105c6) (w 0xefc31988dd09e6 0x13bc50482c30342 0x744422880f0f9a 0x35e400e428f9056)) (q (w 0x1d3426b82170f26 0x7d4147442d819e 0x1f34134801d065a 0x2174163874d09ae) (w 0x13ca0fac1d1108a 0x18cc302428f9ca2 0x2372291c32d09df 0x10b442e828f03ea)))) (q (q (q (w 0x211406580cf101e 0x9441580b303a2 0x1fc4291862e83eb 0x18b41c6442d83ea) (w 0x29442f888df0b6e 0x221c40787810656 0x241c20d828f11fe 0x2cc45c88970f96)) (q (w 0x23742be81f50fe2 0x2114012882b085a 0x35fc505428f83a2 0x19fc2ac88c88a5b) (w 0x203c0c484a31b6a 0x282c06e852d0656 0x225c3e5841b110e 0x7d43f880b31172))) (q (q (w 0x94415842d11ba 0xa3c42e81d1108a 0x7d63198c96804b 0xa3e57289771555) (w 0x18bc0fa88dd0946 0x25a20fac7f10312 0x23fc3c085f10ad2 0x211416485e305be)) (q (w 0xd14277441b83a2 0x1d3420d88dd0c5e 0x1fc40fa880f01aa 0x9443980b31936) (w 0xd4c0bc83be83eb 0x36442628b4718c6 0x149c44383450c66 0x1afc36389670e66))))) (q (q (q (q (w 0x2cc06587f105be 0x211401288730592 0x252c46f441b83a2 0x1ccc63184bf098a) (w 0x12cc16f885d0d8e 0x10b60e888450312 0x1644296c6330c1a 0xb24059841b101e)) (q (w 0x744422802510e6 0x178c0d28aa88837 0x7d446b841b11ba 0x21cc05981d1108a) (w 0x12144f341f5804a 0x15a465588d68837 0x23fc3c085f11552 0x106c46e85e3124e))) (q (q (w 0x21cc05981d1108a 0x7d60fa88a7004a 0x203c2a2c4a30399 0x744422851f0196) (w 0x161c46e451f8166 0x221c00888df0a3e 0x2324012887303ea 0x147e23d88c883eb)) (q (w 0x161e0fa85598fe2 0x232423c85db114d 0x722c3c1f50b0e 0x23722c8c6330c4a) (w 0x32c40785910a8a 0x2cc26b81d1108a 0x15642c3802510e6 0x31c10a402583ea)))) (q (q (q (w 0xefc16088ba83eb 0x4dc14342c1878a 0x15662fb8b728a8b 0x14c3a6890d1509) (w 0x157a2c3c7cd009e 0x91c601455f866a 0x19242ac89908b37 0x16de0fd8da88ab3)) (q (w 0x2fea2edc4791191 0x18362ed88a708ee 0x185e50389b10039 0x235a322c98b151d) (w 0x7444228935192e 0x320c2848cc28c97 0x1bfc4a189211952 0x11440e284010dfa))) (q (q (w 0x101401188a70e9a 0x217406f82c70086 0xf3430688b9112e 0x237c2ee897b08d2) (w 0x247c2c888dd18e2 0x74442284d70912 0x3740e14509804a 0x29ac4b384711b8a)) (q (w 0x153c46b41c3898a 0x14240e1877b1906 0x25ec2c888df11ba 0x183426b891f18e2) (w 0x37d440741c39192 0x15d46998dfd0b0e 0x229c228801d0c1a 0x247c2c888dd0aa6)))))) (q (q (q (q (q (w 0x70c443897b09ae 0x122436180250912 0x16b41fb85c288e3 0x32a403b807d0eaa) (w 0x101c70a8ac1120e 0x1b24490875d11d2 0x1c044898a6b0dde 0x100437e87070dfe)) (q (w 0x154c02188a708a2 0x225c3e5897b01be 0xf34464860d1172 0x44012848908d2) (w 0x70c443847110ba 0x315203ec1d1108a 0x10ae21586010aca 0x7403e88dd0b22))) (q (q (w 0x135c24484690386 0x279c443407d804a 0x189421541c38022 0x135c23481c311be) (w 0x183429641c3804a 0x21cc16488a71192 0x285c40780bd0a46 0x70c2428527110e)) (q (w 0x744422807d0fe2 0x18cc31285768387 0x1f430441c38386 0x235c4e3882a8857) (w 0x11c62b485750afa 0x12640c981831941 0x131459e8c63093e 0x259c5e987850e66)))) (q (q (q (w 0x21ac284c5dd0ef6 0x225c3e584710be2 0x13141d2880f0bba 0x10ac31688df1192) (w 0x237403e87f10c1a 0x9ac18c442b8386 0x24c445d83bc8633 0x1f342af819d035a)) (q (w 0x142452844718656 0x1214453838d11be 0x183444b87cb08d2 0x237401288c90856) (w 0xe3603e87f10386 0x235c293c1e30891 0x15f40e8884507c2 0x14b4512874c8a5b))) (q (q (w 0x6b42fa88bb071a 0x15f419587cd0296 0x9421584711056 0x1052012c1c311ba) (w 0x93e1c6842f049e 0xe0442e87d511bd 0x2324306835306f6 0x1f43f881d1108a)) (q (w 0x93c296874c8abf 0x20ac2be8025071a 0x2374215832b08e2 0x1902012c55f0386) (w 0x203c25180bd0312 0x2114464860d004a 0x1fc40e188dd03a2 0x1f43f8862f00fa))))) (q (q (q (q (w 0x93e03e85fc804b 0x27721c6c42b192d 0x78c46f882b0682 0x203c5e082a50a12) (w 0x1f2c22885c1191e 0x10ac30688970f9a 0xb2403e87f11192 0x93c44381d1108a)) (q (w 0xe3446b8aa90aea 0x237401288730bc6 0x312c45340258386 0x1762012c42b004a) (w 0x15a413a407d8aa6 0x125c4f685f910e6 0x584144826c8387 0xb740828aab09c6))) (q (q (w 0x196439982a305f6 0x1e1c3c289130d92 0xb1c07381c30ef6 0x1f2c1a0896f10ba) (w 0x125c45c88970f9a 0x11440e88845004a 0x31542e48e1e8387 0x142436488df0c96)) (q (w 0x20ac2be85f90f0e 0x125c44b87cb0386 0x135c23588c9004a 0x70e62588a708a2) (w 0x6246da872d1555 0x229c0e1880f017a 0x211401284971896 0x920e1c62f03a2)))) (q (q (q (w 0x93e0e188dd0972 0x1214164842d114d 0x217469085d510e6 0x211405e80f50966) (w 0x93c407818903a2 0x232423d81c311ba 0xd0c6c641c38c5e 0x211405e85c6849f)) (q (w 0xd94464426d83a2 0x6240b6880e84eb 0x217450580dd0202 0x21cc3c386c9120e) (w 0x36d40e6869f0cfe 0x18cc31688dd11be 0x9424b81d1108a 0x125c13a43658386))) (q (q (w 0x232213ac8df004a 0x125c1c6c8a7167a 0x145c1f5442b804a 0xfcc46484c505ee) (w 0x64c0c180f70856 0x1e14535873304ea 0x18b446f869f0ef6 0x125c1b2826d11ba)) (q (w 0x18bc28f81c3004a 0x7ec0f6874c81ef 0x7d418c864c8387 0xaf419481a9010e) (w 0x10c40e184bd03eb 0x1fc42f6802509ae 0x10cc25e426d81ee 0x9426b827903ea))))))) (q (q (q (q (q (q (w 0x9b40e182bd0652 0x70e2f680f70fe2 0x235c0fac5750891 0x74442281d903fa) (w 0x7440fa884484db 0x8f40a6805a83eb 0x1ecc42e86490722 0x22e444b87cb058e)) (q (w 0x186a13ac1d1108a 0x5e425f81190b9e 0x176c17bc4ed09c6 0x8e413a82df0166) (w 0x16ec15282ab0b3a 0x79c45384511572 0x1ccc20381f50a42 0x1e1437786c90d2e))) (q (q (w 0x15d42fc87870f06 0x221c012849711ae 0x1fc426b801d0c16 0x9b40e8884501ee) (w 0x3dc3f88c9b0386 0x203c5ff827a83eb 0xacc15586ef0d92 0x17e455c8787042a)) (q (w 0x114464d88d70aea 0x13c02b885d114e 0x22e444b87cb0b0e 0x744438025092e) (w 0x3dc3f884d70386 0x70e0fa81d1108a 0x31c446f8cd70719 0x235a0fac025092e)))) (q (q (q (w 0x7d44438b171936 0x1e0c34b80f70fe2 0x15f42fc87850e66 0x70c01284971056) (w 0x3dc3f88cd7114e 0x100428687668387 0x10c17b41f588f2 0x2cf423c81f511be)) (q (w 0x114401284971192 0x178c07b87f112f6 0x16743c287330e02 0x1e0c34b85750b76) (w 0x1e0466b88a708a2 0x1b2448482c911ae 0x73405989ed0f0e 0x211424b81c310e6))) (q (q (w 0x9407b87f103a2 0x3dc64d87f0804b 0x164448f4025804a 0x1fc401288dd09ae) (w 0x17a4268402581ee 0x70e2f484cc81ef 0x5ea0e8c3871665 0x13444844025804a)) (q (w 0x7d62c1844882f7 0x268418f421583c6 0x5ec493426d8c3e 0x5ee36b89670d92) (w 0x1ea213ac2d115d1 0x2c5462142f79a76 0xd9605f8bf28633 0x155a1c6c19318d1))))) (q (q (q (q (w 0x341d643eb8702 0x44393862b123e 0x319c2e243ad935a 0x1cec3ac8a0f03b2) (w 0xbdc01f803b0aa2 0x1f242ba8c53004a 0x343934401992e 0x10ae00480050022)) (q (w 0xf42448a05073d 0xee04080790076 0xf9c393862d0801 0x11fc00480051ace) (w 0x2614012403d88a2 0x20629b802480f3 0x921cfc53d0049 0x14a42d744018a76))) (q (q (w 0x10c62948702885b 0x92219c5470049 0x150c01244718a92 0x87610e8024897b) (w 0x92268ca890049 0x32e4012421f843e 0x143662980248a13 0x9228bc53f0049)) (q (w 0x16c4012451f9536 0x14b64c780248a43 0x9229bcd130049 0x2154012453b9916) (w 0x14e629c80248a7b 0x9211bc2370049 0x28c4012453f9456 0x151e54b80248a87)))) (q (q (q (w 0x92222c5290889 0x3354012418d831a 0x157e3ba80248a93 0x922b2cd810049) (w 0x357c01245779b82 0x962c780248b07 0xa722c3c52916b1 0x33c41d6429d8a52)) (q (w 0x1d821d6c009000a 0x14a64d6897b0856 0xfc2c7c471073d 0x14294403f8082) (w 0x359c3a940418012 0xfc506871d0a53 0xeb43b68bc30e4e 0x10600480050082))) (q (q (w 0xfc1d685290ed9 0x1402085530e3a 0x31c401d45918012 0x141d685910e4e) (w 0x2d4527403b8012 0x1140c48c19023a 0x164c0308c3b0e72 0xd4c1c0867d0dfa)) (q (w 0x83c10685510ed6 0xf9c01e828508a6 0x1c9c3a980e719de 0x153c39a84fd05ee) (w 0x1c7423f8451007e 0x26b41d6876d0aa6 0x1401d87610856 0x14a402085cf0012)))))) (q (q (q (q (q (w 0x1042a9871d007e 0x2400283ad0eda 0x16446598726807b 0x1d8421589ad007a) (w 0x1600280090076 0x2a004c5dd001d 0x173c290400b800a 0x13245c184e6801f)) (q (w 0x212c20887fa8077 0xfe0028088807b 0x1a4a020c0051175 0x145344089800a) (w 0xa5e0028296850b 0x23d217bc0051185 0x1448643ad800a 0x10ae00289168823))) (q (q (w 0x24c215cc0050571 0x1410f44c9800a 0x14a60028944843f 0x253a2a8c0050be9) (w 0x144b94591800a 0x16c600288ee8b5f 0x264a2e3c0051319 0x144e945d9800a)) (q (w 0x17d600289dc8bb7 0x1fa2fec0051411 0x1469c407f800a 0x8de00282368c13) (w 0x2db2306c0051c35 0x144f8462f800a 0x192e0028df08c83 0x1382326c00511c5)))) (q (q (q (w 0x145dc44e1800a 0x19460028e108c9f 0x1552143c005050d 0x141604555800a) (w 0x151600285448583 0xb1232ac0051b75 0x13141d24005800a 0x9241358a98858b)) (q (w 0x199615e8718874b 0xfa126c24d1469 0xefc14981670146 0x59e10e83088147) (w 0x3832149c0471591 0x220a184c3370b46 0x247c3f680c5818a 0x9b2184c8d50612))) (q (q (w 0x28841848381065a 0xfb4462430991aa 0xfb61a9838710b2 0x143446282331145) (w 0x8ce3f68859141a 0x242c1198d6f0a8d 0x325c46789350d8a 0x202c05e83ed0592)) (q (w 0x209c06287ed0b26 0x247c18480610fda 0x31646a88d31522 0x8ce1a1824f1c01) (w 0x8cc184c00d1105 0x2a4448f87ed018a 0x233a062c8d311aa 0x143405e8c971872))))) (q (q (q (q (w 0x285c405891f0fda 0x44441824f104e 0xfb62c48caa8467 0x1822c9c0e71479) (w 0x209c29185a3813e 0x14341198a5f13fa 0x325c46780111106 0x234c0628011163e)) (q (w 0x8ce2d38530818b 0x17f2298c0ef007d 0x176a333c3b30616 0x1b7c0028ce30522) (w 0xa46196837b063a 0x30aa2edc26b1239 0x5f41d4466b81ba 0x7b43b6417d86b2))) (q (q (w 0xc12349c1fb0d07 0xbda0dfc547037e 0xe0e30681b30706 0x1a66029842b05ed) (w 0xe122b1c56314bd 0xc9234ec76d1c92 0x2c744694325849e 0x25aa357c0c51082)) (q (w 0x31442088d308ca 0x234c31985d50d5e 0x247c00687ec818b 0x220c0088a9111aa) (w 0x32cc18440c5818a 0x4400688d48613 0x320c52e82fe8d5f 0x82428686af16c6)))) (q (q (q (w 0x119c46780c5073e 0x18442c80e710b2 0x220c1d883270a8e 0x14340c686af0d3a) (w 0x121446283ef08e2 0x272c34e42ff8a76 0x8440b087aa8763 0x2c2459c842316ee)) (q (w 0x1dec0ee891912ce 0x18441382b10552 0xcec6868a511a4e 0x1f0c45883b1064e) (w 0x15d400888830bba 0xc2446a85a5018a 0xc2617f8467119e 0x216407382cf1a99))) (q (q (w 0x11dc07a85a9156e 0x1842f188c507ce 0xec417f84fd064e 0x121445186af1106) (w 0x31423388cf0612 0xc9c03085e3086e 0xbfc35783b11106 0xbfe0628467119e)) (q (w 0xbfe17f8e4b0fd9 0x132413181250aa9 0x176c40543098572 0x1db40fd8b0e8763) (w 0x1a41d881410636 0x1040d6832b04d6 0x2d8c64b43b19016 0x326c46744378742))))))))) (q (q (q (q (q (q (q (q (w 0x233c6b1853c8aab 0x8d22d4c8271936 0x26dc53188c51606 0x10dc528877b1226) (w 0x764357854f1106 0x1fb4062857d058e 0x1abc21b8882846b 0xb7447f878114a2)) (q (w 0x3142be82c7046a 0x3f406242358fda 0x1b1447f890b0f02 0x8d446781e3126a) (w 0x3f616388270b52 0x9d211ac209073d 0xac448c8c5b089a 0x31ec3bd8bd10552))) (q (q (w 0x15f42ee8a510b4a 0x345b1427587ce 0x224c3e1827511aa 0x11dc46287ed018a) (w 0x159213ac827192e 0x2164451827507de 0x31207ec48501fa 0x233c0fac1e303ea)) (q (w 0x287207ec82701fa 0x233a13ac7b71882 0x15f407e8c110a4e 0x209a07ec0c5104e) (w 0x10cc2eb41f583ea 0x3f40fa8554873f 0x7d6215830681fb 0x188a219c1b31c75)))) (q (q (q (w 0xbfc420444d853a 0x162c13b40fd81fa 0x26ec07e42778496 0x98613080fc8a4f) (w 0x9ca2c5caa90189 0x14c6fe42739506 0x176e4bd87ec8b53 0x153c467834f0b15)) (q (w 0xb2406285e30bb6 0x15dc43782ff1082 0x12ba1a7c6af0fda 0x53c0cc44af8aea) (w 0x178c53a85670e96 0x1f0c2578554829f 0x1abc3f688b11126 0x21bc17f8841018a))) (q (q (w 0xd3e1a7868b10b2 0x1fb407e81f917b5 0x23120fcc34f0d5e 0x1dec257c9191562) (w 0x82466b88a30a7a 0x76407e82bf045e 0x153c46785750892 0x7e4420897b018a)) (q (w 0x155635787ed00a6 0x2e416f84af0d7d 0x38242f889030b92 0x224c3e18ca9093a) (w 0x12be06285751162 0x14c2aa822f0412 0x228c40580fd057e 0x7640ef81e719ae))))) (q (q (q (q (w 0x233c2ba853d0892 0x7e4420897b0a9e 0x155635787ed018a 0xb7c47f86e90981) (w 0x12bc481820f0172 0x1f0c654849d1c12 0xb1c06288b11126 0x29ec1af827a895f)) (q (w 0x1bbc3648dc911d6 0x12bc3bd87871232 0x77c2aa8dfd10b2 0x15d427e844903ce) (w 0x335c2a788a3119e 0x224c3e1853d12f6 0x1fb400e80c51162 0x7e442083a10d5e))) (q (q (w 0xafc01f41f99016 0x1ac1538e391b52 0xcd413081fb009e 0x1fb41a781f90196) (w 0x3f406285ed0d5e 0x46c57c89ec83f3 0x178c0a58141092e 0x259c26642618592)) (q (w 0x13dc3bd89130dae 0xb242f189ed039a 0x23fc60e8270869f 0xfc2b486db0536) (w 0x46c0b78567062a 0x21641a78497028a 0x1a41d6842b11aa 0x95c44987c304c2)))) (q (q (q (w 0x178c1a980fd0682 0x23f20b7c2c9018a 0x1b5c3c0831315fa 0x249c0f686bf11fe) (w 0xb240b780b31c8e 0xd4c1d8886f0bc6 0x290404980871082 0xd0409582bd018a)) (q (w 0x24e07e81f91106 0xd4c18984a70629 0x178c09588b11126 0x98621082c9018a) (w 0x7e444183411265 0x1a0c13c434f81fa 0x36b4130834f027a 0x23fc3c088fd0ad2))) (q (q (w 0xaf40598927039a 0x3f40fc88830682 0x15d4062413d818a 0x233c293893a84c3) (w 0x7e4441856904c2 0x1621a7c09301fa 0xeec5318239035a 0xd0415e85270a9e)) (q (w 0x24c07e81f91106 0x2164584855e8763 0x2d8c5be81c30422 0xaf412b88930f86) (w 0xb2407e81f91106 0xc35581df03b2 0x7641d888cf03be 0x13e44938909017e)))))) (q (q (q (q (q (w 0x244c48c89670d92 0xd3c47e877b0f0e 0x24c3f688930f86 0xed40b74003818a) (w 0xaf409e800302df 0xe07e81f91106 0x5bc13083b1119d 0x242447e80b303b2)) (q (w 0x1b5c47f877b124e 0xaf406280030db6 0xe07e81f91106 0xc42080d71be5) (w 0xe07e81f91106 0x1b3c09ecab51189 0x1fb411d83130db6 0xb3c06285e30126))) (q (q (w 0xd0400185af10b2 0xd4c0fc888301fa 0x8bc2a9805882df 0xf142a8829f0462) (w 0xaf4137806b00d2 0x3f41a080030126 0x1a4c0b781f91106 0x3f41a085d901fa)) (q (w 0xe0fc88830006 0x274137824b0ae5 0xaf43b681fb00d6 0x3f413588830682) (w 0x4e42db876c80b3 0x9ac1a08551050e 0xc437805901fa 0x33ca001c1f91106)))) (q (q (q (w 0x184c24e85f102be 0x23fc4b387810c2a 0x177448387bb0d7e 0x1fb4244843280b3) (w 0x22c02c80b3017a 0xd4c1bd804110b2 0x1f0c1e283bb16c6 0x202c15e80c51126)) (q (w 0x220c07e83290006 0xc093409383f2 0x18341da82470642 0xca415e84e10342) (w 0x49e0fc888301fa 0x233c64e84310a7d 0x2d8c1908c8314a2 0x1040dd83bd02ca))) (q (q (w 0xca400182bd018a 0x57e0fc888301fa 0x32a402c85dd0d51 0x1f0c5b1849d1c12) (w 0x1e0435f89671126 0x166062890711fe 0x1641de83530279 0x244c3c0815f0116)) (q (w 0x2f448386bf11fe 0x216416381270fda 0x220c07e8329057a 0x24c001880b03f2) (w 0x233c2b48aea80b3 0x3f40628c8314a2 0x233c23b8c10824f 0x246432c8b090202))))) (q (q (q (q (w 0x374093877b0f0e 0x35e45b184f10412 0xdec1de854702f2 0x220c07e8329057a) (w 0x26c3f680bd03f2 0x220c001880b0366 0xbdc0dd412783f2 0x1641bd8127195a)) (q (w 0x7e444180030126 0x16434e884080b3 0x7e444180fd0652 0xbfc049884080b3) (w 0xaf412484350136 0x1994003800303da 0x7e4441832900b2 0x5ec3c3400781fa))) (q (q (w 0x16616485e30ef6 0x1b74493812d0629 0x178c5a287950d92 0x7dc13940938592) (w 0x9fc2a78c9d00de 0xdbc1b68bb30116 0x233c0fe84d10126 0x38246548c830ad2)) (q (w 0xaf44f688fd093a 0x21bc07e81f91106 0x314001880b000e 0x3914584853c80df) (w 0x1fb464d88cf03be 0x242405e80c10172 0x1b241b5836d124e 0x1dec3c380591232)))) (q (q (q (w 0x1f0c17f884100de 0x21bc07e82571126 0xc40580c5000e 0x2f4133405991aa) (w 0x202c63887ed0a1a 0x10dc4678b630006 0x16430581f91106 0x21bc17f8841018a)) (q (w 0xa2c7454003800e 0xb4459a852f0e1a 0xadc01f400789fa 0xe1c1e14059857e) (w 0xae4137406f8c5a 0x11f461d40938652 0x6742cd8550818b 0x36474340fd813a))) (q (q (w 0x4b61b582d8824f 0x70403581250291 0xcd41358d9d0016 0x5265fd887a827b) (w 0x57e29d81bd0a19 0x57c0b2c1e110f5 0x222c001801d141a 0x12145cb85d082bf)) (q (w 0x4f20b7c01107e6 0xf3c026808d092e 0x1ac2288b61079a 0x20bc135800b01aa) (w 0x23042ba844903c6 0x1fd423f889b0fa6 0x23841f384fd003a 0x136001815f0022))))))) (q (q (q (q (q (q (w 0x1dec1e78919000d 0x349c5548b6103be 0x81c2e98ab308a2 0x204c02680610bc6) (w 0x23044708c5d0b82 0x13f423f81951136 0x5bc455845d07ce 0x44001801d0fea)) (q (w 0x239c2ac404d82be 0x29ac399890b0dea 0xacc15580e501c2 0x306c35f86c70d8a) (w 0x204c05e89270d82 0xb24674882f147e 0x65444d87d31182 0x22ba046c3e708fe))) (q (q (w 0x20bc19b8e0d1b7a 0x184510881306c6 0x134008845d011a 0x743fa816f1156) (w 0x1360af80110006 0x440268c9711b5 0x127c276404d82be 0x17b431c408d8896)) (q (w 0x10845b0413d809a 0x318c5558bf9083a 0x255a0b7c45108fe 0x1cac3968919139a) (w 0x1f4c46683e702de 0xaac15981951136 0x167c411417b89fa 0x11440bd856b16e6)))) (q (q (q (w 0x15ac2cf8c3e82f7 0x2ea439541a189fa 0xf9c5f281a102de 0x5ec0ef81e7119a) (w 0x226c3e988c109fa 0x11443fa847f032a 0x5be15582b30006 0x440b7830d11b5)) (q (w 0x1b0405e84a882df 0x165c32380610e42 0x15a4210859f0922 0x1ccc2e285c318c6) (w 0x125c37586ed0d2e 0x34040b78645075e 0x11fc0ca889b1182 0x238400184510fea))) (q (q (w 0x292c5fc416f8022 0x197c46683d507ce 0x15bc2d384910e1a 0x17142e18c630afe) (w 0x1c0434b87331ade 0x1ba437586ed139a 0x2b9c32280130dce 0x4f4228816f055e)) (q (w 0x226c3e988c108fe 0x7400887f5032a 0x4e026800302be 0x1361f68d191955) (w 0x4c09eca0d1155 0x22ba009c15f0022 0xfbc0c6416f8a82 0x1214455417b809a))))) (q (q (q (q (w 0x78c2bc8b1706c2 0x1bac47c89cd0d2e 0x34020d0cae70dce 0x6ee46d81a11a3e) (w 0x238425c87f502f6 0x31ca0bdc0110016 0x158428e416f82de 0xfbc0dec0810a42)) (q (w 0x6ec02684bd07c2 0x1fd400184b902f6 0x444708013003a 0x14b4430404d82be) (w 0x204c05e84b302f7 0x654466847b0377 0x1340e0c0110fea 0x57c009801d0006))) (q (q (w 0x12e40d0882e809b 0x11fc0ca81bb147e 0xfea0d0c51f1156 0x236c25e85210b12) (w 0x23341f780250342 0x1fd4470804d0a3e 0x57c008801d0006 0x18e42e9401d8026)) (q (w 0x4c00e84710bda 0x10ec21f852e8027 0x57e23788ac809b 0x241c16e801903d5) (w 0x18cc31280128343 0x7ae26b8c970377 0x21a414c8a3f1041 0x4bc16f41f9943e)))) (q (q (q (w 0x4be24b81f9100a 0x6ec09781eb1169 0x10e42718b8909ae 0x10ec0af412f887a) (w 0x944456415f887a 0x7ae21e843b0d92 0x148c402818f10f9 0x4bc1648061143e)) (q (w 0x138c5c4849703d6 0x135c0dd843d0872 0x29ac0af412f917a 0x30fa097c12f0e56) (w 0x3a5445a815f89fa 0x18c425586010ad2 0x10ec21c812f0006 0x185a097c8bd087e))) (q (q (w 0x6ee2a9848f13e6 0x4bc001847b1159 0x7ac318807c83d7 0x4bc23b88bd0fce) (w 0x7ae008887c80fb 0x1f645e81bb00f9 0x4bc00184791159 0x16ca03ec07d113a)) (q (w 0x22f403e812f08ee 0x4be0f588c080fb 0x30940f5c62b0c6e 0x22b46b388c083f3) (w 0x15d40af42079786 0x10e42a788b502bf 0x81c11dc43f0876 0x283444e42078006)))))) (q (q (q (q (q (w 0x81e0fc807d040e 0x81c43e800d0025 0x57a009c7e703f2 0x1f421f843b0872) (w 0x1f464d88b480fb 0x33c400140138026 0x7e6371800280fb 0x21f2103c0130a79)) (q (w 0x9460ca88c10c5a 0x1cac3c78b89082e 0x7ac0018a6b12a6 0x39c0b3885284c3) (w 0x11ac130847501ba 0x10f421d89e9115a 0x14342f681eb08e2 0x59e00982070fce))) (q (q (w 0x2a542e986310039 0x59c45e801d999a 0x1820b3c01308e2 0x9445c442079442) (w 0x1c044b3872f1a9e 0xc21e843f0dfa 0x18d400141eb83d6 0x99e315800284a3)) (q (w 0xa139c6310005 0x120400141b18362 0xa7e31b8002850f 0xa15cc6270005) (w 0x12ac00142bf891a 0x6be0d7800285b3 0xa0d5c1ab0005 0x12c400142ff895a)))) (q (q (q (w 0xd3e2698002861b 0xa0dbc1b70005 0x67c00141a38346 0x6e60dc8002833f) (w 0xa0dac1b50005 0x13d4001436189f6 0xd8e26b84d48007 0x18e21b6c4d708b5)) (q (w 0x17b400e43b189ae 0x41623f8104803b 0x11c2149c47f0525 0xdc722423b8476) (w 0x56e2f4815a87c3 0x3a129c5e904a5 0x5fc08e400f8c5a 0x5fe16c8604823b))) (q (q (w 0x4443e86330a19 0x2304312850c87db 0x10ec62d43ed87da 0xa1c2ea43fb887a) (w 0x227220ec273082f 0x446b3887d1362 0x22b41f68ccd1182 0x125c4d44421883a)) (q (w 0x4443e84e30c66 0x10f421c8ccd1182 0xfec39580131076 0x107421087e708f6) (w 0x153c210c3ed115a 0x214c19f8506886b 0x1f9c58b8c1710fa 0x189405d82691042))))) (q (q (q (q (w 0x154c44e8d671182 0x4c41d843d087e 0x13448c87590842 0x107421a88b509fa) (w 0x44a009c8ad07da 0x99c097404d836e 0x309a05dc417053e 0x122406883b71982)) (q (w 0x20ec21e843b0872 0x2274456847902ce 0x22f2097c0bb141a 0x1caa0b3c0130476) (w 0xffc07d8b8907f6 0x11d445e81eb0872 0x1f9c0b385d304c2 0x22b423c8013025e))) (q (q (w 0x10ec05d8a0d113a 0x161c3104013887a 0xef41df82bb050a 0x2ee19f862914ca) (w 0x4be2d382a90b85 0x12a0b3c33f05d5 0x4c324404b8026 0x7ae009870c836f)) (q (w 0x1da11dc0130cad 0x4c33440778026 0xa16009867084c3 0x1bc2154c0130e21) (w 0x4c31e43b78026 0xfee009899087db 0x2faa1b4c01306d1 0x4c1ba44218026)))) (q (q (q (w 0x2be00980ae86eb 0x30221fbc01307ed 0x4c63a44358026 0x10e60098cba886f) (w 0x24e221dc0131719 0x4c6ab443d8026 0x116e0098d9a887f 0x13fa235c01311ed)) (q (w 0x4c13d446f8026 0x11d60098dc884f7 0xab2240c0131205 0x4c0c542ad8026) (w 0x66600981988317 0x53a004c0130011 0x4c003414f8026 0x4e0098446800f))) (q (q (w 0x20ba223c59d0101 0x44157848d801a 0x124632f81ea891f 0x4ca174c33f05d1) (w 0x193a253c11f016a 0x6e402041d383a6 0x6e619482c1077a 0x2ff2160c5e31255)) (q (w 0x1dbc2fe435986b2 0x318a254c3bd077e 0x12ae0c783ab1642 0xfa256cbf90205) (w 0xb6430041af835e 0x31e063872685b3 0x2b1a257c2bf1821 0xcf44e58d1101a6)))))))) (q (q (q (q (q (q (w 0x12c65cb85d281a7 0x12c475785c10fe9 0x325c46d85d5050e 0xba225ec0d31026) (w 0x23844d484651a22 0x21da174c5d5097a 0x2c5c4178bef1282 0x222c4b186d30ec6)) (q (w 0xa1c46d80e705d2 0x12c464b88cd08ee 0x3abc3fa850d0baa 0x244c56542e990c2) (w 0x344473144b18dca 0x130617f8812897b 0x204c1aa84b11519 0x133619f87288963))) (q (q (w 0x12f41a584b110ed 0x133444588610e52 0x12c64708eaf0fea 0x61c0c4829f1115) (w 0x12f61748eaf0fea 0x12f440980d70c81 0xd541678ade897b 0x4040598640899b)) (q (w 0x11f425e86e90d02 0x23340738a0d1156 0x40675787f510c2 0x2fbc080848f075d) (w 0x218446684cd10ee 0x40675787f5097a 0x28342be8d371155 0x204c19d882f16c6)))) (q (q (q (w 0x40444580d30e52 0x3abc3fa82e90962 0x36455b872681a7 0x34440698eaf05de) (w 0x371c04e872681a7 0x3244094101868e 0x3260ca818f0fea 0x334393820505dd)) (q (w 0x3340f98946819b 0x204c17f8100819b 0x32406687f5030e 0x12dc6c340c982f2) (w 0xdf407e8726819b 0x9ac1948d9d0aa2 0x2a401f40fd819a 0x7c13c82470852))) (q (q (w 0x4943938029113e 0x361c135806d028e 0x33418480fd0a8a 0x7ec04940a98652) (w 0x2a4393824b00d6 0xa7c0dc409384d6 0x8c421884d08153 0xaf42a781fd04e2)) (q (w 0x3f610e8d78819b 0x14ea080c5cf0039 0x15e43ad89cd04ba 0x6e60698849162e) (w 0x2124597853d0381 0x12461d41c181a6 0x101c11d865d02c6 0x1ba4475851517fe))))) (q (q (q (q (w 0x246453f869b1216 0x1afc36386c511fe 0x8c623c84fd08a2 0x30d415982ab04f5) (w 0x11e41f382310eee 0x63c44d87d3119a 0x31f2118c0d31092 0x42fb42798556)) (q (w 0x24640f580071b62 0x1b94250849b0b3e 0xacc53d864518a2 0x11e427e818f08a2) (w 0x57423a400187ce 0x318c395873714d6 0x63c000827b098e 0x13f413c83e708f2))) (q (q (w 0x824212400188a2 0x1f4c000415d9562 0x606988491136 0xf9c0008abf0d7d) (w 0x8c4466886108f2 0x20bc0b788130382 0x34c42481010372 0x64708a91165e)) (q (w 0x138a0b7ccfb0ff5 0x7bc0054095812a 0x15c24381188373 0xccc19f88628383) (w 0x25604a84e68463 0x218a174c0dd0229 0xc9c198430997b2 0xde475343098612)))) (q (q (q (w 0x2a198c7df0fae 0x68c01f437987b6 0x2f436041a3836a 0x11c411b41b5830e) (w 0x20a42be8770846f 0xdf642188d910e2 0x87a1edc73d0eb5 0x8e210fc23700a6)) (q (w 0x42c2fe82378b9e 0x8da085c30701de 0x42c21583b300a6 0x199c34c822e8217) (w 0x10cc2988112846f 0x33c3a943b38c1a 0x85c067800a884b 0x8dc10d810b0766))) (q (q (w 0x8de6b38a228217 0x204a085c10b123d 0x10ac18143b3888a 0x88e085822300a6) (w 0x18341118489022d 0xa7c48f411793ae 0x359c3a088ca8447 0x10a405288e08853)) (q (w 0x18cc00581ed06fa 0x2cc0ec821f123e 0x184608810b0052 0x1bc08580290372) (w 0x35e408b80ef0bfa 0x42c08c897b044a 0x122434c83830446 0x22943a088a88053)))))) (q (q (q (q (w 0x247c64d88ab0c66 0x87c0148a0d18e2 0x2d82014c10b03b2 0x2a7a052c3cf0b0a) (w 0x3954424410b8592 0x6e615b8e4c822f 0xa444080111199 0xafc13385d4843f)) (q (w 0x19c212802e844b 0x1ec088875303f6 0x13cc465402f80a6 0x2c5c3ad892104d2) (w 0x231c4128881044a 0x974757883e80cf 0x1d7458b822480f7 0x20942bc807b0e7e))) (q (q (w 0x87c0148881005e 0x22842388c9b118e 0xbe4bd854b0812 0x1ee58b89cf1add) (w 0xbe10f802f1bf9 0x354457f81110ea5 0x97610f85a91bfa 0x14e42ce8dcf188d)) (q (w 0x9a410f42b786a6 0x178c5ea851086fb 0x232a1c1c4fd0aea 0x231c436838306fa) (w 0x87401783cd1936 0xc7c4d0844c86fb 0x8f2212c391063a 0x17e42ce84a304ce)))) (q (w 0x1cfc48c87811492 0x232c2ba85110e76 0x4ac1be8425066e 0x13f4104802f079a) (w 0x231c412821f043a 0x23d9936 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9482770437469616513097),(1,9445732885817342558304),(2,1153027620096893088),(3,7261357684284088501624458577362978),(4,63144577096415981166736575117937287174),(5,1327236),(6,17113292825),(7,9482680415509814976614),(8,1040449),(9,119697676230352541602906178),(13,30528992835895347489480709),(14,16980443189),(16,8560190076241860485272),(18,17181638758),(19,125357748953229),(20,12953510041),(23,107764421697622),(24,1441187618577702937),(25,125905692557461),(29,945892580172179104599559045151),(30,6715348961458999623708),(31,11678236816),(32,106115691405456),(36,1188963496839159812),(37,2656538328690782707716),(38,7969862718693315870816),(40,905313694988206213),(42,102815277228156),(44,11879686302),(45,1157565307940225182),(47,2580791),(48,1523770),(49,11437409201753074081823),(50,4685909891718998056985),(51,631418335891586401620298637341),(55,1148524020133920928),(59,1823983139865886726),(60,17181745254),(61,31133566534268890969972781),(62,1581152),(63,140750441898141),(64,130857454583910),(66,14496997529),(67,7121298999746791448729),(68,842273747243344016),(70,106390084249003342296588320),(71,1135012122008674428),(72,202317387407369),(73,9371815286988483043454),(74,12986944728738600517649),(76,258645007039655091543645143711207624220692),(78,8117414164280642871429),(79,463926290916220973),(80,8523358232),(81,77378373754336014241161367),(82,250093509865214661223571308589),(83,139652540924057),(84,869297544232280160),(87,427414925790639929054189556803002207272983),(88,15975105562108967944211),(93,9408978994413220307047),(97,5923146977392742264197138486566916),(98,99135717629535929439035400),(99,9371675658906017898622),(100,9371761236093218332705),(102,8707894633221066244269),(105,17047134334),(109,869298094726373546),(111,972877585339023496),(117,572025876515315757),(120,10604445847),(121,12215107735),(123,520003631430057976609522833652068470923270),(126,106115422937190),(127,16020111928430140967780360),(128,141304224489525),(129,12618036868861905264713),(130,10330613570575056158737),(131,1157564203998896172),(133,3800484175185682210836),(134,13023824702788266934294),(135,1143983580557942809),(136,824253850504642696),(139,107603769702433940384309349),(142,1967611635297845658095384078295062),(147,102816485318789),(150,130872271239496351332393015),(151,1657381293090267181),(152,1387138925356883993),(154,11585104749883287748634),(158,17046683720),(159,14056855883913974325280),(164,118760141291584),(167,170159129985684600992166132798790010339334),(171,1720444883154198590),(173,14094726672420039966751),(174,7261949444406325943441562586914886),(175,4612181471018026139718),(177,84628386433217749590450201),(178,7379562390438177153088),(179,139101174407332),(180,139103590457508),(182,106115422937245),(183,869294795787780124),(184,14966800539),(189,139646433280054),(190,1441187618846138397),(191,140754468438112),(197,7708107968794144530410048858595334),(198,13288890470),(204,237704134395291305010513772550),(207,88521357631584),(208,762659319474222659129443713058),(209,95668317397088),(210,209460924948500),(213,88521223381088),(215,783714856452989024),(216,106113677893728),(218,2398342471100536168473),(219,1783450743219552262),(220,824254950687408264),(221,16980189337),(222,9371990950465372717158),(223,1612393132485238885),(224,110511657263252),(225,4259869779082362584854504896625700583462051846),(229,864780199434297408),(230,563000534916046868),(231,31133566412664003778420771),(232,1148557008100139191),(233,13221847205),(234,1876141),(237,1387164214258737197),(240,7084121738088502861888),(244,38388006895661207014055961),(245,1783483732595408962),(250,106115154231440),(251,1058473471150235812),(252,16979796064),(256,37782916823603373486145556),(259,140754468184122),(261,105564190449728),(264,1324087980348203042),(265,1324114368627269666),(266,68726255165485),(268,1144053402029096988),(270,12282290278),(271,139650258903126),(272,1134996176807993468),(273,12953264224),(274,17114013792),(280,1139514621720789050),(281,1612345298024652847),(282,127556637212711),(283,9297731038478923997271),(285,1751925545827958790),(286,6752260516233878011933),(287,250090486997218241700841046021),(289,12618144956902162227225),(294,102816082591907),(295,1153060608599924909),(296,141304224292960),(297,14094726672420039966767),(300,4686036001307274960969),(301,37782916652445147303510038),(302,824253850705928278),(304,1765436344710070278),(306,29319661106850701659807764),(307,17249067104),(308,17114833049),(309,102815948365981),(310,9445881488110492541084),(313,17249050720),(314,1148520721598988440),(315,71032841357924768882655372),(316,31133455808772301266624559),(317,6247232241761881723086555094056966),(319,129757741613229),(321,1441205211434975261),(322,1841997538375368710),(323,1777760),(326,1720444884831944751),(327,309514329667000428255363964953),(328,1153060605781303479),(329,12101501001654193037329),(331,131403519107230),(332,1387164214527172653),(334,16040419431),(335,17248559200),(337,11437373172956055117849),(339,5111630262894033054227367273234565),(340,1837526928123854914),(342,7708107968794513469805570184945670),(347,57732332665053706354819117),(348,141304359002208),(351,14563876960),(352,4612172457768638652436),(354,38388006895680451890094105),(360,196819762864198),(364,140754468831328),(372,972861642084778007),(379,104465886814352),(383,14832345184),(388,851279839670779932),(389,855784545655709849),(390,121509793472608),(396,1661881593176129561),(402,1153060605781311661),(408,5608481266640972120088),(423,140202699120736),(428,1441205211435065375),(429,29319697991322303774007304),(432,9445723876418527690848),(433,14966571105),(434,11363649242107861999621),(436,14610105065593773359110),(438,114912656490593),(442,311980235037580650697946431494),(444,13490495650),(449,563006585048694843),(450,103366241058949),(454,871594416043372474616028250129),(455,3726535070953660391469),(461,12986944727638819971089),(462,9445872504553489268901),(463,14497161318),(465,105565264224320),(466,103366643785891),(470,140200686117008),(472,1157564759123951713),(473,9371846795138746294300),(475,1769972933713297474),(489,22972247214591635689095172),(490,1459221259950268420),(492,1139536614303203392),(493,1661896989225033764),(494,983017480915911197966488092676),(495,30528992813381748808515604),(496,19949268479188367631859716),(497,564561111473924030507882152068),(498,4686036000207561662500),(500,179226167279687),(501,140202632290491),(502,1751958535203815490),(503,1638599),(504,1630311),(506,871613154393576503571420618821),(507,63140865341164277717481730080164151302),(509,262470491963644309505084358662),(510,973114569676282533802252746756),(512,1071984267951915110),(515,175928370536465),(516,110514207752345),(518,1031445275443699845),(519,12617991831216364118086),(520,140200551833744),(521,563003833450930196),(522,1917132),(523,2097248),(525,16980189377),(526,2072672),(527,1459221259950268425),(528,3166831054731319257118140343387460288481640452),(529,1720444884026351671),(531,128452353245149422426816524),(533,106115691372688),(534,131407344418919),(537,972883632652976273),(538,51176616607988650182734148460234194948),(539,63473212919794364041416990683211890694),(540,2535568624824347347112648862203910),(541,7707625161601091249870353375412230),(542,21104029986856292911396497556418797574),(543,119697676230361337964535874),(544,139103926198300),(545,1135035763789889564),(546,7379400260851591815196),(547,127556637286502),(548,563009333827641380),(553,3578997151557035933713),(554,4612235513112163786769),(556,16980123805),(557,980545228758551464768329465862),(558,69275004444697),(563,1876149),(565,19344621101943064459608070),(566,115459795042852448668024894),(567,4605269958074453046198134035985106732216090630),(568,1908838),(570,1072086601833347573243160272902),(576,262470491963644302907209203716),(577,1720444882952609847),(581,762647535842285814455130685465),(582,774688409502711833),(584,1463728159052103746),(586,26296534919090384933167124),(590,208915598630941),(594,1139541010738053164),(595,85837127659278206108901395),(596,1153027620231151803),(597,58492522819511839656483014334384308253),(598,3813571725788089092477206226161504502144958470),(599,15369183328),(601,26599578012717786016718868),(605,1139536613564973213),(608,1144035809843478556),(612,106114751766686),(613,176475307679780),(614,3210026235240525332505),(615,14462814860124271362078),(616,129757741351014),(621,99135717674576324699168836),(622,115154870340786686196981849),(631,139102986444988),(633,1711436584387452957),(636,169328347652115),(640,119989614284947483120418820),(641,983017482207241834319828893702),(644,15369699430),(645,26598397412078324008796180),(646,2097254),(651,130855172620390),(653,237708969987889299084955287558),(656,1144042963783434342),(658,125907236135076),(660,9445602263833748283552),(661,1387137825644011555),(662,1499238),(664,824254399589310608),(667,102815948365926),(669,1769574),(670,1253478),(673,8449473545614222213184),(675,12752183398),(676,125907236061286),(683,140202632290494),(685,1860053723763269682),(687,100617126445158),(689,9335119975917507018939),(690,125907370434662),(696,9408663733091710558361),(699,12282175590),(704,1711436584656314445),(705,130857454297190),(707,131407545745511),(711,13288915046),(712,140200686092465),(713,11437553330685313736729),(716,240188780625112002195978715144),(721,837726162318172205),(724,140200014717065),(725,140754468855996),(726,13503584176538450182190),(728,1482917),(732,38388006895682650980933681),(736,4612140935320965455897),(739,139101174423709),(741,17114407105),(742,233104653172786),(754,140204712960220),(755,1139531665762648237),(762,9445881489759759892637),(763,119989614136321549866778630),(766,12953460894),(771,1139540462862344365),(772,12148031637),(774,106114550341785),(775,9297978736455878959163),(791,1148557006153941175),(797,247607956756579826726766428164),(799,14499438098204019703812),(800,1482900),(801,14647012050793696116740),(802,29319845722921223789608992),(805,972881985667440797),(806,16980074677),(807,13221798050),(808,95668317429913),(809,196266382622740),(810,1153060605781270685),(812,3547417),(813,15237402452140222726169),(816,16980025517),(817,7379517354441903448118),(821,15237690705058577702985),(822,3219749),(823,9298059802902398820449),(825,188574432247858),(826,3481929),(827,3481959),(828,163418362088262686699541282820),(829,3252501),(834,4686036000207561728045),(835,66497856833785376866992273),(836,855787295844180131),(838,3350811),(842,3547421),(843,3481969),(845,3514697),(847,208915733127260),(848,3252517),(849,1612345298024538159),(851,3252519),(854,3350823),(857,3350827),(859,1477290635450581059),(860,3547437),(868,3547445),(871,3449143),(874,3547447),(875,3383611),(876,3416379),(880,3350847),(887,3547457),(889,196819494387719),(890,12618009845614873600070),(892,3252551),(896,3449161),(900,262472608100405034159400132612),(906,842268249215500451),(908,6936818041613744103564),(910,109962035494984),(915,139648849444990),(921,3514721),(922,125355198283876),(924,89070911914012),(927,3449189),(928,572025879065829412),(931,11843264612215109984301),(937,10872717398),(943,100066430844982),(944,89070643478552),(947,563017030208028722),(949,138549337817212),(955,16783471058415629500713516919341580320),(956,1396149973036736534),(958,1657384043010400304),(964,1135006622772535420),(969,140200283398310),(976,94568872706092),(982,8032705742153564118512365650313222),(985,14647012061241271173124),(990,11806353092076055748637),(1074,972864940955304072),(1087,1031434277978685592),(1113,9445877019145481330814),(1119,15237474527328661594185),(1139,12986944725439058542621),(1141,1612345298024587311),(1142,12618009843414642122777),(1144,1396170314471628838),(1148,3416373),(1150,208915598770235),(1151,3449141),(1155,169328482099220),(1156,169328750534692),(1157,3481957),(1161,3383607),(1164,3383655),(1165,2941285),(1167,2097305),(1168,3416445),(1171,169328750534676),(1172,3121461),(1174,1441205211435089945),(1175,38387896242244754222948402),(1177,869299194305028256),(1181,71335072866874920239603864),(1182,1396148323769171990),(1185,227057339220018),(1187,12148048025),(1197,3137847),(1198,139104060145821),(1199,13577938670708035428397),(1200,1860038329056813078),(1201,15827770334388765138966),(1202,591766472234252072748730212377),(1203,3383679),(1205,139101174407316),(1206,591802740193325966759576395801),(1213,1900697),(1215,4612172460517820334109),(1219,140754468438173),(1226,7464194160325719286939221154316294),(1230,3023207),(1234,17181745368),(1235,1157524068602740788),(1236,1153060607593291957),(1238,105563988983872),(1243,15369576612),(1253,12617949347),(1254,3416421),(1255,3023205),(1260,12282257558),(1261,386269332112014665571836854288),(1266,1153061708312879287),(1267,16980312257),(1268,1900745),(1269,106389051208817216625811481),(1270,208915598639163),(1275,140754467790941),(1277,846776247359135892),(1279,102816619536547),(1283,140204712984792),(1285,106115422937238),(1286,201),(1287,1603350193733672996),(1288,1477229061658451975),(1289,3137917),(1290,4686036004055584038967),(1291,140754468479133),(1294,140200283398294),(1296,140754468429981),(1299,15237708729900702588978),(1300,9371810715761507786807),(1303,140204712886460),(1305,11585104753182225391642),(1307,1148557009039663292),(1308,1657394489109307472),(1310,1396185707433091094),(1311,140754468315293),(1320,208915733127276),(1321,1657384043010195473),(1322,1657384043010334737),(1324,1603340847884836900),(1327,16980459741),(1329,15571132549),(1331,1062977070777999577),(1333,3383639),(1339,107602994903118861514080309),(1341,175926222757905),(1343,3514649),(1344,12483518615),(1346,12752183459),(1351,12986944727638820331552),(1352,141295700901984),(1354,16980443329),(1356,103366643761308),(1358,12617949341),(1361,1612358492500041798),(1364,208915598884965),(1365,12986944727637813362713),(1366,1603350193599430724),(1368,13208332683068834390054),(1369,1144042406913482861),(1370,11437373172956055093273),(1371,12282257560),(1372,563009333223882800),(1373,563017030879019056),(1376,169328482099236),(1383,1396146124611698710),(1387,26598323611591230288461832),(1390,2398355982999265525792),(1393,1711437685778554909),(1395,1441205211434950681),(1399,1058450378654703789),(1407,95118897062021),(1412,1612358492500041766),(1413,1148548761762881719),(1416,12215083159),(1417,85838345315541998721253396),(1419,13577258555143807836205),(1430,103366241132707),(1431,141304223744064),(1432,2576128492272046993798200480104454),(1434,1612345298226036774),(1435,141300197212256),(1436,1720444884832018494),(1438,12987079838376689066057),(1447,96768030212135),(1448,1139541010067857462),(1450,12282282136),(1455,12617949228),(1456,267425577478545607964517515332),(1457,141295700672576),(1459,208915598762085),(1461,128656552230976),(1463,1139539913710731452),(1465,195720251220004),(1467,1720444884832018526),(1468,3023157),(1470,210015244214319),(1471,227057338966066),(1479,1139514621720789020),(1481,139100368904216),(1482,1441205211435089949),(1483,139653614125128),(1484,38386973832960382815485977),(1492,1860035030454681622),(1494,869298644078395420),(1495,105015105847459),(1499,125356473483364),(1502,1603340848153272388),(1503,96725650673923516201844767),(1505,17114661057),(1506,4685909891718796730393),(1509,869298635421351964),(1511,169882935853115),(1512,563017031013466192),(1513,14093884496544365551703),(1515,4686022494357153366096),(1518,16980123801),(1523,1058448727910678691),(1524,2941239),(1526,102816485318820),(1532,2150175607069896720337866078683142),(1533,1769673),(1535,1441205211435032607),(1536,209465153175602),(1541,202864257794080),(1543,17114833112),(1544,1876184),(1545,38387896264763852542631984),(1548,84628386433217747979804692),(1549,31133049917325893372657684),(1553,129757943210201),(1555,29319919527920164951162950),(1562,29319698144463385218441247),(1565,99135717634043377827258376),(1566,1153060608600219836),(1567,4058770141607283523654),(1568,10403119255),(1569,1441205211434975257),(1570,1387137824704405529),(1571,1657385142790397997),(1573,2097353),(1575,110512731095193),(1580,106389051217826614904102941),(1582,4612122917624928198726),(1584,1715941283929563174),(1585,12986944728738331959328),(1586,1720444884026638427),(1589,7379472318445629743148),(1590,106389051190802267890778143),(1592,17114341529),(1596,210565000568933),(1599,272377942098596936378701365316),(1600,1967628966458137380985054450286598),(1601,208915733127269),(1602,7379382246453082333208),(1603,855784545118765200),(1611,2097381),(1612,13577375654783446949961),(1613,1876121),(1617,31133418946813750225215520),(1618,14093884498193163231319),(1620,25502392427),(1621,15839568073),(1624,4686036001307275001894),(1625,17114529985),(1626,12138380987250208456726),(1634,208915598680141),(1635,972883632921452694),(1637,208915598680155),(1638,17114833128),(1639,127555160301605),(1640,12148121757),(1641,1715941285204647998),(1643,1646745),(1645,1711436585126076507),(1647,6752080356856761720880),(1652,463926290513543213),(1655,3800421132487614578713),(1658,1026926279700283441),(1664,1157519670690938924),(1665,9482491239581621387313),(1668,5756068766866727477272),(1669,103366240927877),(1670,572025879065829424),(1671,96719821637921805393444888),(1677,208915733127213),(1679,16979959965),(1683,563017030543646756),(1686,255045270022387703670724935702),(1688,17114259631),(1689,37782916796574630708518941),(1690,37782916796574630708224025),(1691,4612172460518357049369),(1694,684600475647549464),(1698,887305894756647045),(1699,1153060608666935469),(1701,563017030879166514),(1702,36875853456449237563097110),(1703,1720444885033402462),(1708,163419269004006344253384073222),(1712,1715941283929243707),(1713,463926290647785517),(1714,12617949317),(1715,572013784035156041),(1716,139102986404013),(1718,1148520721598955670),(1719,1603338098971156525),(1720,6641399880319473623092),(1723,12550856879),(1726,4685936921014551617581),(1730,7379508347242648707124),(1731,139653681873022),(1732,972877585808826513),(1733,12101501009900731940932),(1736,1139531664621289536),(1739,12147916933),(1740,12147957893),(1742,628940037776913478527738871934),(1743,6936768500367971418155),(1744,140200014782623),(1748,6936818041063988297868),(1749,10805772439),(1753,1139539363417735222),(1756,1157525168248848438),(1762,14093884498192760496190),(1763,99517413482653),(1773,1900743),(1776,26296534919090384597655577),(1778,14094172729670302965847),(1780,11437229051169768382483),(1781,815242253136265244),(1783,1860053722890461237),(1791,267425577478586144759210360900),(1794,208915598368813),(1796,208915598516253),(1798,1153060608666984621),(1799,7379400247656378327068),(1802,175926222970927),(1804,102258943975479),(1806,9298028311789867204636),(1813,9297888682611179692156),(1818,9372085528807869751422),(1819,103366736641765694752677910),(1836,13208332681418425802787),(1845,15385147560757058314260),(1849,195720318328899),(1857,103366240927830),(1863,124828342847467732846960713),(1873,139101174407331),(1877,5608382212191738732568),(1879,1482905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2455598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202432884890231 0xbc01581b9047a 0x6e6412821f0b52 0x2bfc02c84110615) (w 0x193c00581b9045e 0x2094017821f0b52 0x8f61bc802e8373 0x1ec32882bf0231)) (q (w 0xbbc033883f1012 0x228412b88c71102 0x326c014823d00cf 0x16a410e821b0372) (w 0x2c015864f043e 0x34c4033421b805e 0x6e464d8029047a 0xbc327800b0056))) (q (q (w 0xc12015c21f0b52 0x8bc152802b056e 0x6e410d85a90c9e 0x231c10f80291102) (w 0x251a015c02f1936 0x209404f883f03de 0x85c3c9886d04ba 0x231c2bb821f0056)) (q (w 0x44424402b9936 0xc442e48316805f 0x84435682a880cf 0x29644e78c468373) (w 0x7cc005421b8af2 0x15bc1fd421f840a 0x97610e8b54847b 0x381215bc02d1a89)))) (q (q (q (w 0x11ec162430b9ac2 0xc466308c82858b 0x23f218bcdab060d 0xdf62f183799802) (w 0x1232026c2bf0099 0x31ac14344118022 0x109654a85d50aa6 0xf9c0b186f5000d)) (q (w 0x77c1e78287104a 0x29fc4858a5914ee 0x1b1440f8a6b1232 0x154c23b86bf0d8e) (w 0x20bc5e18c0f05be 0x1fdc16480bd084a 0x206c19683451032 0x15a440e87d90822))) (q (q (w 0x1e2fd850d1052 0x10a63168c6b105d 0x9e461f859f17f1 0xfea218c45107ce) (w 0xacc48c82ab05a2 0x11362fc8ab90ef6 0x4440d8c6b0445 0x121e29e897b0aa6)) (q (w 0x63c25184210751 0x1e7c05980cb0fee 0x20945fc83f48843 0xf3c2108469092e) (w 0x1ccc55683cd07a2 0x29ac37786950e7e 0x1e043c285a70b3e 0x2f4422a877b0f0e))))) (q (q (q (q (w 0x13f440e879f1552 0x309a210c57508a2 0xf9c13c82b317f2 0x125c4128ab908f2) (w 0x114440e879f08d2 0x34cc23c882488ab 0x123640d80cb0fee 0x2d841e683cf08a9)) (q (w 0x13f4412847907ce 0x177c246857508a2 0x206c22885750842 0x31c41338d010b9e) (w 0x20a4243882f123e 0x25ec2a9854f103e 0x41c68044218a7a 0x10843ec4107905a))) (q (q (w 0xa8615083048843 0x133a22ac3870aad 0x11cc08183b701ca 0x40e23e83e7081e) (w 0x206c207c4110841 0x121c14f85d4890f 0xe740b3448d850e 0x41c64b4167867e)) (q (w 0x624132439d8bda 0x209421080bd091a 0x17b40838a16891f 0x1392247c48f0fee) (w 0x1b1c3008733092e 0x18bc16f84bf000e 0xb24212882f03a2 0x207c2288189017a)))) (q (q (q (w 0xa442a987f71032 0x108407a850d0caa 0x11dc2e9839d091a 0x41c24788170baa) (w 0x119417640078bda 0x17b408385d50c0a 0x1e0038815067e 0x108400384111035)) (q (w 0x178c0708d4c800f 0x11243d988190bee 0x1fdc5e581eb00fe 0x20743cf85c118ba) (w 0xf3c1e88c3f0b3e 0x114441283e716c2 0x103c40d850d09fa 0x11fc003882d0aea))) (q (q (w 0x325c4148421091a 0x17d469b87f680ff 0x31ac417807f0b22 0x325c41485750a1a) (w 0x20b4246842107e6 0x1fe207881b000e 0x1fe03f8c4b103d 0x41e2ee85b91825)) (q (w 0x1e820e8c485073d 0x298c6ed8c6b031a 0x18b4417848d0a9e 0x111c5eb439d80fe) (w 0x2094207c4c5073f 0x20bc2ee84711bb6 0x15d424684510c5a 0xe744148007105a)))))) (q (q (q (q (q (w 0x10a403f8a0d103e 0x1e03f848d141a 0x121a03fc00d0761 0x15344f44007800e) (w 0x11a40e9831c873b 0x34455b860883a7 0x9ea208c5b105de 0x10b4585435786ae)) (q (w 0xfbc078856502ea 0x2f9c4db824d1ada 0x14aa10bc1f1042e 0x93627c83e10596) (w 0x14bc299828b0421 0x108604b846a87c3 0x16ea051c0a30779 0x37a2210c5bd0842))) (q (q (w 0x17840f542d385a6 0x70c48444258bbe 0x2ef427e85ac8853 0x3b471b442d8a22) (w 0x244024865d0476 0x11442dd828107fe 0x24635381b68093 0x29ec70a835f04f5)) (q (w 0x3b636486ef08ea 0x23ac107835d11e1 0x156a11dc9191226 0x128c4f5435d8aba) (w 0x123626c85ba890f 0x186c30e838b06c5 0x12c61c0861c891f 0x2daa25ec273130d)))) (q (q (q (w 0x261a25dc4bb16de 0x133e25c84690202 0x318c2e284c51a05 0x1cfc0bc87330eba) (w 0x78c28c814b0e86 0x2214013847908a2 0x261c25d88810ad2 0xfcc2f6800712ba)) (q (w 0x12f426783cd0972 0x12ea267ca9d106a 0x2de42dd44bb8972 0x160c431859d0532) (w 0x15e46be847100aa 0x12e42f68d9108a2 0x133c0e584bb110a 0x12f40038a9d106a))) (q (q (w 0x824567405588b2 0xa66238801c8397 0x325a25dc2c919d2 0x12ec44283d90202) (w 0xd2c19c8863106a 0x1560038055068a 0x21ea19cc9e71069 0x15422c83d9941a)) (q (w 0x12ee1588a5288b3 0x6ba096c5e90259 0x65c130419f833e 0x130c6324185830a) (w 0x5fe199817e832f 0x6be1e3849107a9 0xf56194834310e9 0xa42248c11711b5))))) (q (q (q (q (w 0xe2c2fe42918c66 0x1ce225ec3bf078a 0x367a267cdeb070a 0xd4c1d683130136) (w 0xaf431684bd077a 0x1fec2d2852c8137 0x56c5be81c30842 0x1c0ec809b1026)) (q (w 0xe8410a890905be 0x178c16488010f36 0x1dec4b386d71226 0x1e0c34b87870d92) (w 0x1fea04dc57511fa 0xb7c2d281c30a5a 0x94c0ad84211212 0x1b5c4b386c90d2e))) (q (q (w 0x1dec3c387831226 0x20043cd83a11906 0x70e12b85750592 0x15d416484fd06f1) (w 0x204c316850d0bc6 0x17b404d83510386 0x7204dc7f9061e 0x20220e1c8030aa6)) (q (w 0x143416485e9125e 0x26c40881c30c66 0xd0c00341c38ff2 0x15a42bc860304a7) (w 0xd0c67480068627 0x11042b0848e86a3 0x105c1a88a370c0a 0x204c40686330a1a)))) (q (q (q (w 0xb2404d88110386 0x133a04dc80d0ff2 0x70e1d08ea3171e 0x20221bcc9cb099d) (w 0x6fc3fd43ad9b8a 0x24641d6835306d6 0x178c554877b12ce 0xb4414984ac875b)) (q (w 0x11441f383cf025e 0x1f5c27e88090a22 0x31c428684771006 0x204c3168cb30b96) (w 0x1c0439f8697075a 0x1e043c18a6b1232 0xde45d68aa90ef6 0x20342ba88010f36))) (q (q (w 0x26c0e188110bc6 0x11c4290409b80fa 0x242c16485cc8387 0x13f42f181171092) (w 0x244108411784ae 0xdbc0ee80970123 0x2f443d1828906d6 0xc2c1f28d0d0622)) (q (w 0x178c08b85a50d0a 0x212204bc4fd0aea 0x13f4554877b1bde 0xdbc21041178bc6) (w 0x16943098b7d0de6 0x24644b38697022e 0x25c554877b0f06 0x15d42f183a109fa))))))) (q (q (q (q (q (q (w 0xe2415d83bc812f 0x9b208bc4bd0c1a 0x20e2136c6290702 0x8ec37242bb97f6) (w 0x3834003423b9c2a 0x309c263844c86df 0xf3c0658469092e 0x31745b087f9079a)) (q (w 0x20fc23c83e71a66 0x99c228853b09fa 0x20dc3d185750baa 0x210c00888490576) (w 0x14ec6b882ba86f3 0x18b414f83ad9092 0xde61bc88350baa 0x18944d380110001))) (q (q (w 0x4419c43e5908e 0xce460788488673 0x20d219cc379108e 0x128c62c402f805e) (w 0xa7c133802e86f3 0x17b41d0807e805f 0x18b41d6407f87ca 0xce43ed807f106a)) (q (w 0xbe01788430576 0xca4003407f8baa 0x20e424282ba8653 0xeb624288388577) (w 0x123a1f2c00d1069 0x18b418985bf0b3a 0x11062ba877c8627 0xc4e2208313108d)))) (q (q (q (w 0x14bc14583cf0959 0x2ac40238d8b05a2 0x1c0441f8c3b07ce 0x1d643ae8a6b1232) (w 0x13f422888370f46 0x18b464b88430a1a 0x325c421831307ca 0xf9422884770c5a)) (q (w 0xb4435184ac8517 0x39c4b1431387ce 0x1bc6d08362889b 0xf94226883108aa) (w 0x18b44f2406f907e 0x123e0b583c288ab 0x982256c10d18c5 0x12fc263862107fa))) (q (q (w 0x39c229823f095a 0xbe4167883287fb 0x5e41e183530702 0x115441880e707fa) (w 0xf9431688370f46 0x14bc351859d107e 0xf9c03786d30e9e 0xa9423b84fd107e)) (q (w 0xf94316850d0516 0x1bc64b884280df 0xa1c1d683e50c5a 0x1bc65983e480df) (w 0x1224608833880df 0x1a037c06f0fb6 0x15a42be80cd819a 0x11442ba839e8517))))) (q (q (q (q (w 0x1bc42485dd0576 0xeb62b080808673 0x1bc0de83391085 0x142401741bd88be) (w 0xbc2e781bc805f 0xaec1f98d8507de 0x444d3883f098a 0x3614286806f1092)) (q (w 0x1bc42482bb07e6 0x6f649d8006805f 0x269215dc5690afa 0xf9614f8339850e) (w 0x21240088835005e 0xa1c03f43f380de 0x982017c02f07e6 0x13aa03fc28d012a))) (q (q (w 0xbb204ac4c702a6 0xa3619d8b2d0c12 0x17ca1f9c3a30fc1 0x1f942f1818f027e) (w 0x4fe1f987f30fae 0x15a4608846304fd 0x21ec2e08d37110a 0x33443ff43fd941a)) (q (w 0x22241d187e107fa 0x34f409f43fd851a 0x251c09fca0d0fca 0xa3424b800d19a2) (w 0x87c1fe8bed00c2 0x41e2ba8106843f 0x23820fec1fd000d 0x6cc6c44237846e)))) (q (q (q (w 0x15c1eb840b06da 0x15e24285530812 0x6ce14f862d046d 0x1a11bc64b000d) (w 0x2f3c484421f843e 0x28f424f80ae851b 0x17741b589ed11fa 0x1afc36b8913058e)) (q (w 0xc521b6c8ff0f02 0xb3c1b58a3d00be 0x44442405f8bba 0x23b21fec8db07af) (w 0xbb2204c8910ce6 0x107c1fc440b8612 0xa042dd43f987fe 0x82c17642818b8a))) (q (q (w 0xa0c3eb42eb85d6 0x9021ffc2af15ce 0x23fc09a82e50392 0x4cc34786910dae) (w 0x1ac424d81210bd6 0x1a090c07707f6 0x22fc395413583aa 0x726251818f09ce)) (q (w 0x7563028c3d14bd 0xb9630285630c05 0xef20bec17d06ad 0xd8c30f43578856) (w 0x5d630f8175083f 0x1a22ac307083a 0xaac0db445f9a3e 0x101c1ac845b88b6)))))) (q (q (q (q (q (w 0x14342a98c8488c7 0x443f086330ba6 0xb241a8449b883a 0xe1c05d87df0fb6) (w 0x115205dc2910c5e 0xd4624d87f50c4a 0x1c374834d1a1d 0xb2416e807b11fe)) (q (w 0x1d1c1ff4455883a 0x1f6c3308b93000e 0x1f941a8835308aa 0x2ec3f08ccd0aa6) (w 0x18942868c970fde 0x2ee20e849b0fea 0x5d61c881751439 0xd441cc83630839))) (q (q (w 0x30fa1ccc49b0fea 0x1fac1f38c7f0a1e 0x161c30180bb09fa 0xe5c1cc861b0b3a) (w 0x11440ba87df06a2 0x11dc2a987ef0fca 0x303c6668c970a1a 0x107424d87f50c4a)) (q (w 0x5d61a480068177 0x12aa052c44b0149 0x1d943b186ef0e66 0xc961a183248693) (w 0x1a172c33305c9 0xd5451443438a4a 0x9be137800686a3 0x1a031c16100c5)))) (q (q (q (w 0x4740db4247848e 0x1c7c239411d86d2 0xb5c08f80b50162 0x21e1a080868163) (w 0x1a05ac33b000d 0xcd4003411f868e 0xcd61a0800685af 0x1a102c205000d)) (q (w 0x7b400341f383e6 0x7ee0fd800683db 0x1a197c32f000d 0x9c40034337866e) (w 0xcee2ca800684e3 0x1c2036c06d000d 0xaf4003407184ae 0xd061a68006857b))) (q (q (w 0x1a124c249000d 0x1634003406b80d6 0x92e1258006868f 0x1a131c263000d) (w 0x1a40034245848a 0x226044800680d3 0x1a1a6c607000d 0x2bbc00343698d0e)) (q (w 0xffe38c80068733 0x1a22ac9ff000d 0x24cc00344738992 0x12ae29480068937) (w 0x1a25ec25719e9 0x367400344c98d12 0x134e6e38006899f 0x1a135c26b000d))))) (q (q (q (q (w 0xf8c00344d5947e 0x7de0fb800687c7 0x1a26bc715000d 0xa9c00344e19b52) (w 0x13964fd8006854f 0x1a278cd69000d 0x9fc00341118222 0x27604e800684ff)) (q (w 0x1a127c24f000d 0xcc00344f58a6e 0x16602c80068067 0x1a1d2c3a5000d) (w 0x9dc0034127824e 0x13de459800684ef 0x1a054c0a9000d 0x32400344fb8bce))) (q (q (w 0x13fe6a380068193 0x1a283cb51000d 0x95c24840938126 0xf561ea80068923) (w 0x116202ac25700a9 0xc94003425784ae 0x1e0438006864b 0x134c234864f05e1)) (q (w 0xa1c08f82ff01ae 0x11660f9864e810f 0x4b6445812d1099 0x1fd446684cd1b71) (w 0x1e1c09680110192 0x7cc14f85e30be2 0xcbc1248a988193 0x15d455b80c8825b)))) (q (q (q (w 0xd0c1fe812d00c2 0xa7c304846103e6 0x7cc1774087810e 0x2c10282ee8193) (w 0x21e04380c98192 0xa7c13983a31112 0x23840688086825b 0x9cc064812d0022)) (q (w 0x49c1d2800a810f 0x21e04384168193 0x49e14d829504dd 0x21c096c267082d) (w 0xbc4102800a810f 0xd1c52f41f389ca 0x5d431284ff145e 0x32619780c8840b))) (q (q (w 0x7ca14ac3470829 0x1fca0f9c11f01ae 0xe84006813f1a12 0x8140f980c900c2) (w 0x116423440c9810e 0x3240688489128e 0x34c0438205043e 0xcc44240c98022)) (q (w 0x5d444480870b82 0xb9c08f87ff07e6 0xce0648b5f016a 0x3245af80b50292) (w 0x324019887b090a 0xce1778b5f016a 0xcc0ec8a0f03a1 0x221455487810e7e)))))))) (q (q (q (q (q (q (q (w 0xcbc03085e3073a 0x2d7c05a81751112 0xa3c43d40338192 0x1ffc0c484a30066) (w 0x47c030888907e6 0x2d7c1978175016a 0x22a2019c0870192 0x215a043c87b0c66)) (q (w 0x1352064cbd30846 0x2f473540d184ae 0x10fc2c08424823f 0x52616288a0827f) (w 0x4fa0bac24f1b65 0x13e447c89210a06 0x12cc46641f391f2 0x13042344205832a))) (q (q (w 0x204a10fc0b3017a 0x304a12bc8770126 0x1ce2147c5dd0aea 0x1f5a101c1f10406) (w 0x44409800d12f6 0x134214dc54f0ffe 0x142403c800f075a 0x1e450683b280f3)) (q (w 0x153c5e182031bb6 0x1e614d83e50536 0x80e2a98a951021 0x19dc52c8ccf1611) (w 0xa943c68791139a 0x17742d2828f17a6 0x154c4048bc31026 0x1e440682030aea)))) (q (q (q (w 0x11c41cf420383a2 0x11446b384c507de 0x203440485dd0aea 0xa3e03c82031006) (w 0x1f5c27e89651011 0x31c428684b1097e 0xa3c409862d07d6 0x1e4406809b0ffa)) (q (w 0x9d2147c2031006 0x9d631684b1053a 0x204c0df899d1931 0xa4296837b04ea) (w 0x20342ba828f0ff6 0x200c03c809b0ffa 0x9b440942758406 0x18cc196850d088a))) (q (q (w 0x1ff410182751022 0x26e03e80790136 0x204a054c2bd0151 0x26c3ff8011025a) (w 0x1ff426b8738825b 0x2aec43285e3019e 0xa9402c8227045a 0x30d415982608407)) (q (w 0x1fec2cf83b70872 0x11e413c8571187e 0x2024067800b1c1e 0x1e6c24b849908d2) (w 0x9b640184511002 0x1e6c404843107e9 0xacc53587331002 0x17e455c877b0f0a))))) (q (q (q (q (w 0x15d427e820304da 0xf3403d84511022 0x1ce2101c803079e 0x1ce20f6c1ed03f6) (w 0x16a13ac3e30492 0xadc08a80df0602 0x9b413a80cf009e 0x276c152859d029a)) (q (w 0x1df452a85bb0502 0x336c2fc8b670b02 0x1ff439f87810eba 0x7b410183830a22) (w 0x122448f84fd00f6 0x9a4408857512f6 0x2034409800d0fae 0x2834401845100f2))) (q (q (w 0x4b404d87ff0022 0x16c042806e80b7 0x204c00687d70912 0x14f404d87ff0022) (w 0x44409800d0fae 0x10e202dc09b0ffe 0xae416c406f88a2 0x2160e3848080f3)) (q (w 0xf4a04dc56904e1 0x144c28881e503ba 0x4b612882d8822b 0x16a0a6c329063d) (w 0x35c02d41b18362 0x79623c84da81af 0x75a0f6c0a70231 0x3a3c46641d7848a)))) (q (q (q (w 0x2332101c5f10ef6 0x14442fc83cf0206 0x23fc535890b0f02 0x177c16f86bf0d8a) (w 0x212444d82030b92 0xa9a081c4fd01a6 0x21dc00582270452 0xf341c18ab716aa)) (q (w 0x2cc05e821f00b6 0x11240ec853b042a 0x236c06988491566 0xa1c43085d71822) (w 0x40a101c0f511c2 0x2acc46d8203021e 0x14ec2eb8c111156 0x21844708287141a))) (q (q (w 0x13c06781ec8207 0x35dc22a81a30e4e 0x85427e841310ee 0x12bc46d802908e2) (w 0x25ec069884910c2 0x7b62ba8200821f 0x80627e857506f9 0x46408980530a61)) (q (w 0xb6c10041a38346 0x178c69380d31092 0x2cc0d18d7710ee 0x12bc46d853d021e) (w 0x218408187f5057e 0xbfc02d410391c2 0x40e20e8102821f 0x68e445829110ed)))))) (q (q (q (q (q (w 0x2124100c54f0039 0x1ec26a420381a6 0x40c42485c71116 0x218406980010a1a) (w 0x22ac10188db0bda 0x1ccc4738312843f 0x1b1c1598a6b1232 0x21dc49381b50d7e)) (q (w 0x13dc12983371116 0x143427e889b0fa6 0x40c0c485d508ee 0x212410f805b017a) (w 0x236c2f68001119a 0x6d606988ab0406 0x212403d810b0345 0x34c000850d0206))) (q (q (w 0x80c46d85ed10c2 0x16c05e81b51156 0x68e0698849043e 0x68c3fa8029014d) (w 0x80c46d80010baa 0x29e2f688611156 0x181430183471c69 0x283405341a38682)) (q (w 0x21dc0b6805a814f 0x40c4308e0509e6 0x6f20dac0a711c2 0x2aa42b488db1956) (w 0x5b443b85e311fa 0x29c47088610052 0x47c39641b5836a 0x10c06241bd890e)))) (q (q (q (w 0x171415288cd0472 0x25c46d82bb0a9e 0x1c0434b81d902f6 0x21dc3c087831212) (w 0x6f402d816d036a 0x29c47080d31092 0x2834455845108fe 0x40c43080290fea)) (q (w 0x6d4243805a82db 0x1b1c47f87330f02 0x22ac23f845102da 0x218401487f5141a) (w 0x5b605388e10206 0x114422e80950875 0x11fc4968c43011a 0x1ccc44d87d3032a))) (q (q (w 0x1e0466586e90d8e 0x23840b6888b11fe 0x247a0bdc103014e 0x29c081816d0762) (w 0x4f609e817b0fea 0x3174168808d03d5 0xf9c28187490e5a 0x23340ca84f903e6)) (q (w 0x14343fa88db08ee 0x22ac48f8c970baa 0x1f4c09e8a0d0762 0x222c06988491136) (w 0x29c470810302da 0x40e5ff81b6814f 0x16a09eca2100b5 0x2f410c416d84d6))))) (q (q (q (q (w 0x1c9c035827682f7 0x133c1868d8703fa 0x236c13582d7018e 0xd442ba857d10ee) (w 0x66428d83a70b8a 0x16c0d583a10fa6 0x1b9c70a875b0fea 0x13c3934199814e)) (q (w 0x21dc13580c70232 0xebc1d482af06a2 0x6ac1d082bf014e 0xd7c0a88778818f) (w 0x1b9c36680c70332 0x34c42487f5014e 0xcd402d40c780b6 0x358c19d829482a3))) (q (q (w 0x34c42488db08e2 0x174447082d9014e 0x17442a782871522 0x49a0ccc2871522) (w 0x274234819f005a 0x8dc00580d500d6 0xb617f826b05ae 0x2aa40a7865b0ef5)) (q (w 0x103446d88cd0aea 0x212414382c70fa6 0x178c17f812b01a6 0x27605383550332) (w 0x23e43728e150869 0x244c05f81910302 0x2ad424a84cd0d9a 0x28ca093c355058e)))) (q (q (q (w 0x1b6448382dd1ab2 0x71409380c711f2 0x226c3e9800b119a 0x34c42480a7058e) (w 0x6642f1841716c6 0x4ac20b8b63013a 0x31e60888da813b 0x27443b802d042a)) (q (w 0x34c4248199050e 0x62c1af82ac805b 0x1e0404ece151c12 0x3b406341278dd2) (w 0x34c424809d0f0e 0x2763e9889b014e 0x7ac60885f711b5 0x2484654849d1c12))) (q (q (w 0xb7405c809d0dce 0x16c09388ff120e 0x66420b8b63005a 0xb1c44d87d3050e) (w 0xb60698849014e 0xf3c2fb84251285 0x1cfc48385110172 0x1dec3c387810d92)) (q (w 0x24c02d84a30bf2 0x33a4224809710ee 0x42f685750762 0x14f450684fd1156) (w 0xb1c44d87d3123e 0xb40698849014e 0x95a000cc1111b6 0x11fc69a8215012e))))))) (q (q (q (q (q (q (w 0x22ac55988db08a2 0x28342eb853b1822 0x222c2ea8b2f11c2 0x43fa80d31092) (w 0x83421a4093805a 0x236c11f84530d8e 0x11346778c350476 0x153c23d80e707ce)) (q (w 0x174422e8025172e 0x226c3e985ed0762 0xe8405380d31092 0x1fd40168093032a) (w 0x5ec42440258002 0x814053409781a6 0x34c4248093005a 0x12a04ec0010fea))) (q (q (w 0x16d421680ff002a 0xfa4299852f05ea 0x11fc23d86fb0eae 0x24b404e8031050a) (w 0x242c3748c43080e 0x1afc36288ff1232 0x13f46748097120e 0x34c42482c70fa6)) (q (w 0x8ec01288e1032a 0xb400087f50126 0x2332018c0c7014e 0x34c424809704ca) (w 0x12e47087f5014e 0x76446d81690a91 0x1b9c47c82dd03b6 0x2384018804b15ce)))) (q (q (q (w 0x212405382c7004a 0xb4049819501a6 0x16a000c0010fea 0x325c24881a30262) (w 0x29c06988490202 0x309a012c4890fea 0x10d42408063093e 0x317448384f9017e)) (q (w 0x83c168802511c2 0x1d3c3638743041a 0x113467784530da6 0x212444d87d307ce) (w 0x22ac228847701a6 0x2334073802d090a 0x29c00084890fea 0x236c0fb81c2804b))) (q (q (w 0x331400983dd0bee 0x2b3c36689211952 0x1f4c16e81d9046a 0x11c405382c71136) (w 0xfea009c0d31092 0x332c6628289012a 0x2b3c55a81051952 0x244c53f87330f02)) (q (w 0xb1c35f86c711fe 0x4a018c0e708a2 0xc448384f9017e 0x34c424889b0fa6) (w 0x21da009c0a701ce 0x3445108195099a 0x2f42854031814e 0x2124018805b0312))))) (q (q (q (q (w 0x40405380e701a6 0xfbc012801311c2 0x122445587f5119a 0xb40008477090a) (w 0x16a000c0d31092 0x128c23480138196 0x1a5c0244025892e 0x1e043c18a6b0e02)) (q (w 0x942fc8ab90ef6 0xf9c5b083cd07a2 0x92016c45108f2 0x248455685ef079a) (w 0x177464c875b139a 0x1eb2018c4fd0aea 0x26541f484df0df2 0x184459c81970b76))) (q (q (w 0x1ccc083803b0a5e 0xdc48c89670d2e 0x1dec3c1878509ba 0xf1c01285ef1962) (w 0x15d42d285dd079a 0x17ba018c03109fa 0x1e043ae8611091a 0x144439d873f12ce)) (q (w 0x17742ba84fd0062 0x10bc03840318b4a 0x13c0b98143000e 0x10cc06f80f31622) (w 0x16c06581a9198e 0xa424b84a3004a 0xfc402b88a0800f 0x329464c853d0052)))) (q (q (q (w 0x1dec3c189670d2e 0x962ee85ef0a7a 0x231c03083290515 0x1dec4b38ca50192) (w 0x1c012857d0d3e 0xa429e85a50062 0x17b41d880010bba 0x1082003c223123e)) (q (w 0x35bc119802582c2 0x169427e8b771672 0xe8c41a87af0a7a 0x259c39f86970022) (w 0x1dec3c087831232 0x304444285751906 0x1c00080110bba 0x6cc46540078912))) (q (q (w 0x279c48f853d000e 0x7840fc40318912 0x222429e81bb10f6 0x1c00080110062) (w 0xc65888322800f 0x11aa024c1ab00b5 0x180a025c23308ae 0xabc6f04057894a)) (q (w 0x2854262807c80e3 0xd2400040938afa 0x2760fd84e0812f 0x29e02c81fb04dd) (w 0x21c4463859310b5 0x31e2828e58817f 0x249a064c0d90ea5 0xc72065c2c70852)))))) (q (q (q (q (q (w 0x52c02d40d18652 0x2f402a805a81a7 0x3ce22f805a80ab 0x3fe000862d022d) (w 0x3fe07f860b000d 0x1a080c1ef0e69 0xb245bf410798e2 0xf6c58b41178bc6)) (q (w 0x5c384412b8af2 0x52e16b805a802f 0xd401b8acf0f4d 0xc140518306806b) (w 0x110c1b480888147 0x22602d826b1c56 0x20a7c4b509f5 0x5ee00881698c4a))) (q (q (w 0x53c20a834706de 0x34000414f866e 0x11e4547400d8022 0x12142a98a068303) (w 0x1ccc3f581810fca 0x1f7424b87bd0dda 0x3431280bb0c02 0x440008079031e)) (q (w 0x117c030805b068e 0x5ec3004079829e 0x1e420a833b096a 0x53e20f800080f3) (w 0x16a0bdc24b0641 0x299c503418b840e 0x18940ea854f0bfe 0x179400680a10002)))) (q (q (q (w 0x64600680a10002 0x30a081ce150205 0xb7433d86a10032 0x1bbc364846305be) (w 0x1f9200cc2c9001a 0x7c43ee89b700de 0x1e5c531800b042e 0x4d42be82af0fc6)) (q (w 0x28400081910fe6 0x1f92061c54f001a 0x1e0c34b8a0d0efa 0x15f4061806111fa) (w 0x6443f98135055e 0x99c19c40c3801a 0x3405080010186 0x15ec05740a19936))) (q (q (w 0x28cc47e82f90926 0xb1c1aa85e3051a 0x1e0435f86d71226 0x3872057cac111fe) (w 0x9a400340c384a6 0x36606c8d96826b 0x82003c225000d 0xc9c25440218052)) (q (w 0x656008845c8323 0x122a058c0e10161 0x11e40e44199801a 0x68616381a0833f) (w 0x25a03fc03b00fd 0x18b40004097855e 0x6ae31480008347 0x20d9c3910001))))) (q (q (q (q (w 0xe1c00041b58c32 0x70e1c080008377 0x20e4c3970001 0xe2c00041d58712) (w 0x7be1ca800083b7 0x20f8c3930001 0xd3c00041f384ce 0x7ee30e800083f3)) (q (w 0x2101c61f0001 0x188c00042058c36 0x81e30583b08003 0x16a09cc13900b5) (w 0x4ec02d4125824a 0x85e25b805a8277 0x16a036c06d00b5 0xd1402d4219867a))) (q (q (w 0x88e1a5805a843f 0x16a112c32b00b5 0x6a402d42298972 0x69e0d3805a8353) (w 0x16a0d6c1ad00b5 0x35402d4137826e 0x1ae035805a81ab 0x16a034c06900b5)) (q (w 0x66c02d419d833a 0x8d61a0805a8337 0x16a0a2c14500b5 0x51c02d41438286) (w 0x16e0a0805a828f 0xb20a0c47b12c5 0xdac185402d81ea 0x35bc02a865281eb)))) (q (q (q (w 0x15e5978056846f 0xf3c07285a70241 0xf7c60d852f05a2 0x1afc02382c91232) (w 0x2f40c4835b10c6 0x15c11a83370332 0x13f443c87af046e 0xf9c1438d6708ee)) (q (w 0x486242887b1102 0x1afc352891907c1 0xb2405882df0c7e 0x8d419b80bd10c6) (w 0x78c0f381df00ae 0x13f443c87af0242 0x359c23b81350fc2 0x21ec44083e7050e))) (q (q (w 0x15e59785d5090a 0x486101896d03f5 0xb3c0ccc23105d5 0x1b4c1518ab5005e) (w 0x2134090844d06a6 0x2204625887b08fa 0x13f409a87e1165e 0x486238854f110a)) (q (w 0xbcc02b8411005d 0x11c42a788850242 0x105a02bcb2f0ba6 0x15c28688811ace) (w 0x6665e281988243 0x4860908c4b10f5 0x220412e81991099 0x9cc1f983a300ae))))))))) (q (q (q (q (q (q (q (q (w 0x9cc1ec81e10242 0x20d2090c0570242 0x90a0ccc1210532 0x154c0b241e194d6) (w 0x740cc8057083a 0x318a02bc121106a 0xfec53581830e56 0x336c1e7831317f2)) (q (w 0x13f42ba8441155a 0x18c08680948243 0x19b40d040638ef2 0x18c1ba82611c0a) (w 0x221443f88350ef2 0x1b1c3a182d10242 0x1b4c3a787850ec6 0x114c104820d041e))) (q (q (w 0x21340738cef089a 0x1f8423b88790f5e 0x114402b88890912 0x121443d8d6707ce) (w 0x32d2031c2871102 0x48466283f917f2 0x1e143b1874305a2 0x1f8423b88790e9e)) (q (w 0x114402b88890912 0x2204242887b07ce 0x1ebc14286f7050e 0x22041f384530282) (w 0x12243f0848510f6 0x131c256410d850e 0x9fc44241218306 0xa041e685690aea)))) (q (q (q (w 0x1bf43ac81e5025e 0x11dc090810d1752 0x15c44484890fc2 0x21ec1f3828708a2) (w 0x9fa086c881090a 0x50609782810ad2 0x1bd4168808d035d 0x1d8c53589190e66)) (q (w 0x5407d81410eb2 0x11dc0f280c5079a 0x15c44484890fc2 0x21ec1f3828708a2) (w 0x564428881090a 0x1d7429a827d0b85 0x169c37e87011232 0x5040af80148283))) (q (q (w 0x114402b88890b4e 0x121443d83e7050e 0x3ec65140159102 0x114414980c517f2) (w 0x214507414187ce 0x24644e686f50a66 0x50437e86ff14d6 0x30fc1e783d10b3e)) (q (w 0x114427e857516c2 0x2042c0e107ce 0x248466241418366 0x3814120415f8dfe) (w 0x178c033831505aa 0xddc25f814110c6 0x1acc37085990246 0xaa402381930d1a))))) (q (q (q (q (w 0x21e43d7815f07f6 0x39403182f31ace 0x248436b801501c2 0xb4453586f50dfe) (w 0x22041f386fd1232 0x11dc380872f090e 0x12243f080571112 0xa1c242887b08a2)) (q (w 0x14142bd81b880cf 0x167429785bb0a6a 0x1d7437a82d100ce 0x1bf43808a6b1232) (w 0x15c444847710f2 0x21ec1f3828708a2 0x220403182f3090a 0x31c1704063802a))) (q (q (w 0x20d448c86c90596 0x234233872b0e6e 0x3e437b864307f2 0xa140db804501f6) (w 0x22140318293018a 0x3940708015010a 0x11dc43c87af021a 0x15c44484890fc2)) (q (w 0x21ec1f3828708a2 0x48200ac881090a 0x150c442406381ca 0x19e02b88890aea) (w 0x6342388a631359 0x21600a848507de 0x151c10381b50a2d 0x163a046c50d043a)))) (q (q (q (w 0x31e24283ef002a 0x114436886970501 0x19c143848510f6 0x34dc18440e1802a) (w 0xbf4017836705d6 0x22240638209159e 0x234426806710f6 0x121414383ef002a)) (q (w 0x38424487e100ae 0x31e06b840a80cf 0x24f2070ce0509e6 0x35c200840b0412) (w 0x1ccc2dd84870b3a 0x1e0c3c289130d2e 0x39601980e10ef6 0x167448981cb0801))) (q (q (w 0x178c47e8bd10ef6 0x41404a837481f3 0x1d8c0f086590e66 0x16742dd87590eca) (w 0x2b3c15182090a2e 0x60c636409588a2 0x1ccc2e2810508d6 0x1b44369869714fe)) (q (w 0x20d410a80f9012a 0x11c4046884d01ca 0x19c04288850aea 0x22041f784770f5e) (w 0x15c44484890fc2 0xa1c242887b08a2 0x2344264067802a 0x1f8400a806701ce)))))) (q (q (q (q (q (w 0x122414383ef1102 0x2d8a00ac057090a 0x190406b82590b82 0x14ec1f980571112) (w 0x2fec43d85d51102 0x19e00a8c11110a 0x5cc0888109156d 0x2d3a042c9d9150a)) (q (w 0x2d8c66f8311054a 0x35400f87e10b82 0x175402b8889019e 0x26b200fc20b002a) (w 0x7b40f1801f010a 0x20d402b88890166 0x218a00fc87b00ce 0x309c2f184bf0282))) (q (q (w 0x7ac24b87b30ece 0xf442ce859f08d2 0x30fc62e83cd079e 0x2d8c228847916c2) (w 0x7c44083e704b2 0x19c41a88790f5e 0x15c444857509fa 0x7e00a85d510f6)) (q (w 0xfea042c1250641 0xf3c03180e708a6 0x30fc5b087e10b4e 0x2d8c2288479005a) (w 0x17742ef85e107ce 0x21e43d78d4b1102 0x22242ba84fd002a 0x2134163887b00ae)))) (q (q (q (w 0x7e0338835003e 0x7e00f80150ba9 0x23ac5bb80251671 0x1e0c48c89670d2e) (w 0x7a012c5a50ef6 0xa7418e401f941a 0x11a2016c1b30282 0x304202bc013021e)) (q (w 0x7e00f8885002a 0x5600f80150a75 0x7e0a382630641 0x16a033c069028d) (w 0xf3c21340958252 0x1762c284a100ba 0x80a067c1bb03f5 0x75401f40e58376))) (q (q (w 0x13243b540f983b6 0x41606b82ec81f7 0x1a4035804101f5 0x272c3c440c38186) (w 0x91c18e40fb864e 0x214403881948213 0x2b9c3758697162e 0x436307887480e3)) (q (w 0x1daa02ec44b00b9 0xc7a06cc0d9150a 0x1cd2088c14b024a 0x422090c0d300d6) (w 0x7fc080410983e2 0x48e06b8bb68203 0x1cd2094c1b3060d 0xeac1a98d99150a))))) (q (q (q (q (w 0xabc0918007031e 0x4d446c41418066 0x504373892109e6 0x5060918033000e) (w 0x22943be89f70c89 0x23640b485d5090a 0xabc008847b09e6 0x51e09181870066)) (q (w 0x51c0afc1f3082d 0x1b9c37589210d2e 0x5043f78187075e 0xcc15780110246) (w 0x1bbc1414141918e 0xabc46c84f30f0e 0x48c0038135028f 0xd4c12d40078066))) (q (q (w 0x15f44af859d03f6 0xebc375869711b2 0x5960738187055e 0x7bc1b185ab0409) (w 0x594199817f05ca 0x50442d8de100c2 0xcc15780070fde 0x23620a0c0110246)) (q (w 0x5960b481f309e6 0x24840b28141118d 0x1fbc0c383af0dce 0xabc0088123000e) (w 0x11944f340078066 0x26a44b58007110a 0x48e00388850c66 0x272c08083850e69)))) (q (q (q (w 0x50650688a48203 0x1fbc03e857d1a6e 0x22140808219020e 0xcc09188d9000e) (w 0x40610c8104800f 0xd5a091c1ad007d 0x12ac0ce81ad08e6 0x28e0dd80a282cb)) (q (w 0x1b610b806d01a5 0x123a0b9cc19118d 0x3941818363044e 0x374073885b0376) (w 0x359c00e8c1b118e 0x210c05e850d118e 0x231a00ec189000e 0x312c452417f978a))) (q (q (w 0x4b400ec01d0307 0x41c3f78603043e 0x61e0e181fa825b 0x1fbc302801d0451) (w 0x60a00ec41717ba 0x231c28680e71836 0x1fbc10f8189017a 0x210c00e841717ba)) (q (w 0x20c2c3401d800e 0x359c07280cf06c6 0x216c2ea8485114a 0x143420b88c7003a) (w 0x2f40b9401d825a 0x76319801c8107 0x343f78169123d 0x7600e88850022))))))) (q (q (q (q (q (q (w 0x33e00881690279 0x2a054c0a91109 0x39606983a500d6 0x1240a5810f0026) (w 0x2a6054800d0fde 0x5440bb84730789 0xa1c0d8810f0006 0x120c4ad80be825b)) (q (w 0x4b41e0847303f2 0x43c3f78003097e 0x12ac42d8107050e 0x2fe43881510362) (w 0x100c01381710285 0x15c00183610ba2 0x12415f810f0026 0x2fc442800d0fde))) (q (q (w 0xa7c1eb40038152 0x482001c00303e6 0x49400f40578296 0x2a606a8734803f) (w 0x4940bd405780ae 0x15c10b8473082a 0x2fe44281510782 0x6b40ce8109007d)) (q (w 0x5440e184c9017e 0x41c4424121910a 0x22140a88094824b 0x1afc5138066812b) (w 0x2cc0e68927092e 0x76c07c8069012a 0x21c42f182c906a6 0x236400388430242)))) (q (q (q (w 0x19e4428151003a 0x54403382bd0781 0x53c0014067910a 0x19c0d680f9033a) (w 0x19e44281a3110a 0xc1a98065118d 0x924042409580ce 0x5441e080bf08e6)) (q (w 0x25442d4085910a 0x4943f781510956 0x216a042c885010a 0xc25580bf82fe) (w 0x1fbc033888502a2 0x2160428871024a 0xef2090c1e10e55 0x67423981510082))) (q (q (w 0x4964428085035a 0xc05f815102c9 0x2140d487ef00ce 0x2160928871110a) (w 0x221408380950fdd 0x1b420a824b01a2 0x216c054888502a2 0x85c20a824b01b6)) (q (w 0x22140a8816d00ae 0x318c090885a80af 0x3c445284c51416 0x74c23b8485118e) (w 0x4ec09c813704de 0x1fbc01f82470642 0xed41dc81ad033a 0xc02b81790352))))) (q (q (q (q (w 0x214033888502a2 0x3dc1a9849a80af 0xa343bd86d712ce 0x1f1c24b89ed039a) (w 0xb240338151112a 0x1c421805710e2 0x256442801d11b2 0x31045e281f510b5)) (q (w 0x34c0a28069118e 0x19c0a88003012a 0x41c3f7805710e2 0x10ac24d4069910a) (w 0x32a442d83fb0116 0x1e041b6815b16fa 0x127c24c86d712ce 0x249c0e686bf11fe))) (q (q (w 0x22543e380690166 0x19c44281510006 0x210c02b88710592 0x1a600e88d9000e) (w 0x231c5e2831710b5 0x6a444283b50fde 0x21402b887100d2 0x15e03388850006)) (q (w 0x44c01881b30731 0x52c03684150496 0x343f784890026 0x643c3403180ae) (w 0xc3e3849713da 0x21c4003884300ae 0x9a00cc01d11b2 0x642348143080a)))) (q (q (q (w 0x25ec08981191502 0x1fbc00984890062 0x422018c057001a 0x69c0cd803f0296) (w 0x15c00687ef0062 0x1cd410481d680cf 0x2bc0118add03b2 0x225442d80df06aa)) (q (w 0x4c234801d11b2 0x210c02b800d0fde 0xa840004023800e 0x641b180230392) (w 0xfc03388710912 0xc40bc81a70336 0x15c00687ef0006 0xd8a000c0570022))) (q (q (w 0x52c0d9802d0222 0xbdc5d787348007 0x14c027822b007e 0x66089811901de) (w 0x2292011c1f3123d 0x15f41578cd700de 0x236400088950f8e 0x8c0838885003a)) (q (w 0x2cdc20b402d90b6 0x1fbc00688850063 0x114c66283fa80a7 0x83c62e806305a2) (w 0x33bc1f3874f0f0a 0x229423b80e7089a 0x312c28685d5118e 0x3444280530346)))))) (q (q (q (q (q (w 0x22543e3802d0fde 0xb642d801d11b2 0x7446c80eb1109 0x17c08d814280a7) (w 0x70423480dd004e 0x4c15f810f009a 0x14c07f822510e2 0x216c00e88d90002)) (q (w 0x2362013c049005a 0x2212024c01d1a36 0x1fbc006804d80fa 0x41c0294027804e) (w 0x14e000885b005a 0x1243bd81e1118d 0x216c00080530fde 0x1fba013c027005a))) (q (q (w 0xc4442800d0046 0x1df40bc8c0a8047 0x15f425e88a50032 0x42448a0d12f6) (w 0x9c011801d11b2 0x221400687ef0026 0xb633581288033 0xa9443885e31575)) (q (w 0x236400283c3044a 0x321a002c027003a 0x140d6819d01e2 0x68c2be88a508a2) (w 0x400e88d9141a 0x6401380290376 0x1f41eb80058046 0x151c6f288c68033)))) (q (q (q (w 0x1a5c50688a51932 0x1243bd878312ce 0x7446c80010afa 0x600c8005004e) (w 0x1601180110099 0x1cd417d804f05d1 0x210c16381c5038e 0x51c31d4019800e)) (q (w 0x2cc05c80c10032 0x1b3c4838ac10912 0x22543e3812711fe 0x1400e88d90002) (w 0x1c421800d0fde 0xaac5fc819e8033 0x2342bd856d0566 0x11e41f78d330c8a))) (q (q (w 0x1f1c00c885b0056 0x7446c84a3112a 0x343f78001031e 0x144528451110a) (w 0x19fc0414019941a 0x408387ef023e 0x7446c80071086 0x502011c019000a)) (q (w 0x62408f872d1556 0x8c42d80290fde 0x1425180071086 0x6400e88d90002) (w 0x1601685468003 0x23c0a583990111 0x19e4056846e800f 0x1b245df840705be))))) (q (q (q (q (w 0x1dec3c386d70dde 0x6616485e311fa 0x7622481e703be 0x151a011cc4f10a1) (w 0x116a013c1b30006 0x37a014c3590bee 0xb6244800b009e 0x2ffc66d8cc50875)) (q (w 0x1d1439f86ef0f02 0x614074825a8063 0xfdc1db843b0bee 0x336c662813f16ce) (w 0x12615982ab0aea 0x5b429e80030059 0x14f2001c01302be 0x6401c8037166a))) (q (q (w 0x23f43bd8919022e 0x77c0f3800300c2 0xbc0af85750892 0xe00a80010066) (w 0xf3c6a585e1076d 0x84c216835d09fa 0x1a9c2fb82d30eaa 0xb7c2dd826100ee)) (q (w 0x1b2434b8bff0206 0x1e1c3c189130dde 0xacc02480310ef6 0x77c16384390556) (w 0x6622885750892 0x1f943b0806b00a1 0x5b401387dd0032 0x1e5c00e80610662)))) (q (q (q (w 0x11240ec80030fc6 0xbc00a815f0aea 0x9ea001c0010066 0xde40158161006a) (w 0xaac0c784510302 0x1dec489897f0566 0x2e543c287330d92 0x128c2fc87870dde)) (q (w 0xd407640198aea 0x2e41e9401d8046 0x56427484191626 0x5f413d8c810a22) (w 0x28342af87b509fa 0x6400e82f30056 0x11240ef81e703b2 0xacc15582a5031e))) (q (q (w 0x1b243bd891312fe 0x2e543c287330d2a 0x1cfc73987870dde 0x15d425185f90f02) (w 0x1f9422884e88033 0x1e5c13d8a0d02c2 0x1ccc5ca8e730032 0x1e1437786c90e7e)) (q (w 0xaac15987870f02 0x128c0c7897f0bf2 0xcc01785750006 0xe000815f002a) (w 0x88200cc4a30bf1 0x824086822f02da 0x17dc05582d305f2 0x40c4838ac103b2)))))))) (q (q (q (q (q (q (w 0x1bbc36486d5080e 0xb1c17988990f9e 0x1641168864803b 0x30ec02180de8047) (w 0x7438388cb08f2 0x114429e800105e6 0x8c506815f1152 0x4e4bd84890026)) (q (w 0x1a9c05582111a59 0xb740db81df0052 0x1b24203835905be 0x7616484fd0dde) (w 0x8e38f875102b9 0xf9c13c8061003a 0x217c015800708f2 0x13f444c87cf0026))) (q (q (w 0x22a422880010a7a 0x2fe2003c15f141a 0x239c3bb82d10566 0x232c23c83e718c6) (w 0x8ec07687370ea2 0x429e88990f9e 0x57c0c78a0d1152 0x13ac002872a8027)) (q (w 0x101c1a98c8110ea 0x1f3c3778475003a 0x11e442f818f1132 0x114427e827907ce) (w 0xac23c83e70046 0x22a4003801310be 0x1fcc000853d141a 0xc017815f002a)))) (q (q (q (w 0xe00a800d0066 0x540018079026a 0x97c00b85c48007 0x7b435c875d0bc2) (w 0x1d1439f859f1a4e 0x35bc10d88a9111a 0x15e429e8cd700f6 0x1f92002c1e3055e)) (q (w 0x1e3f9812b141a 0xbc00681e3000a 0x54001815f0002 0x1406b8640800b) (w 0x4e00687dc800b 0x386200bc1350009 0x2ec3ee838f019e 0x4017800d002e))) (q (q (w 0x5e00a80050006 0x1400b82230209 0x1cfc3c08018800b 0x28346b7807b1152) (w 0x409a85790a7a 0xbc002800302be 0x4c2658282802f 0x4c05d80068027)) (q (w 0x340f18017055e 0xc0af8001005e 0x367578007800a 0x2c5a009c1691895) (w 0x2adc03887e5012e 0x1824320401780c2 0x17543268477002e 0x4006801302d2))))) (q (q (q (q (w 0x1c002800302be 0x22a418c8b16801b 0x3abc4bf82af0fe6 0x345068579055e) (w 0x14001815f0002 0x41c001c015000e 0x6ac04f818a800b 0x1e0008003005e)) (q (w 0x363f2813110a1 0x1bd416582cd0901 0xf9c17182d1014a 0x1f7442b80550036) (w 0x29ac0f1800d1ac6 0x246437987450d92 0x1a6c35b84fd0e76 0x182006cd6f0e86))) (q (q (w 0x2ec14880bd0216 0x1c4f38477001a 0xe840af80010836 0x1e01780050006) (w 0xefc1de816b052d 0x70c11281870406 0x3601781a30b46 0x1e042798c450fe5)) (q (w 0x35bc3a2873f0d92 0xc0af8007001a 0x401781e3000a 0x2c2328d0a800f) (w 0x6ac4d48ea30baa 0x360018007067e 0xef41e281ad01f1 0x64200bc2190027)))) (q (q (q (w 0xefa00cc0610386 0xb0c2fe80f9033a 0x5e0d18219002e 0x138c2cf8bf90fd5) (w 0x17425d85bb0502 0x1f9434b873308a2 0x312c23b87830f0a 0x1fcc2ea84f30946)) (q (w 0x6e2bc87e30f2e 0x23ac02286430239 0x19d433b80c50526 0x2c40e788ed0e36) (w 0x232c22880e707ce 0xdf427e87cf1152 0xb3c625857909fa 0x22642e0888c803b))) (q (q (w 0x217c0dd80d88047 0x1cfc2538114804f 0x1e043da844f0d2a 0x128c2e08d350f0e) (w 0x8c00e802709e6 0x1842ea8c4b08ee 0x6242bc84fd064e 0x2142014c0170036)) (q (w 0x8c00e80270b82 0x6c2ea8c4b08ee 0x6401480a3002e 0xc0af80010346) (w 0x1e0068007000a 0x1c00181a30a19 0x360ce8122800f 0x68c0a882bd0025)))))) (w 0x27 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867876),(1,15302393982),(2,15302074494),(3,15301853229),(4,63144577096415981166736575117937287174),(5,1327236),(6,106114550341660),(7,9482680415509814976614),(8,1040449),(9,106111328157724),(10,1572928),(15,4462600586844709339169101179093020),(16,1044945077666242735),(18,63307059467366296592420701745581490182),(23,1474612),(25,1482796),(26,170436516552711),(29,945892580172179104599559045151),(30,6715348961458999623708),(31,11678236816),(32,106115691405456),(37,487301465229145936480010453869747367034886),(45,6936696432327499284508),(48,1523770),(50,4685909891718998056985),(62,1581152),(63,65139920545477648263511426641215291398),(64,130857454583910),(67,1157535063719084096),(72,16322195840911354315800582),(73,58335356832398366042677293),(76,258645007039655091543645143711207624220692),(77,6936768498718703722540),(78,6936818041061773451308),(80,1876033),(83,6936741470522259316780),(90,106115557138476),(97,76169447921184744103313436),(99,99510097756188),(100,99516675170390),(101,520003635142338116702095508980667689304070),(102,8707894633221066244140),(106,10000310300),(112,14020340716277800108077),(114,66497856896837420581224476),(121,16978903068),(122,4686036001304456126509),(125,9298028310694181642364),(126,106115422937190),(128,12953493532),(131,1581209),(151,1657381293090267181),(152,1387138925356883993),(156,88521089064988),(158,140754468429852),(164,60450977016729465528754201),(166,869299194237763628),(168,106115556016156),(171,1720444883154198590),(175,1032288),(177,84628386433217749590450201),(179,9445872504553489309877),(183,869294795787780124),(186,77380587503239196949528620),(200,1153027620231143605),(203,1720444884026663003),(206,106113677910044),(209,17248559230),(210,209460924948500),(213,141304224292990),(214,106113677795356),(219,1783450743219552262),(221,106115691372670),(222,37782510927668212593303577),(223,1612393132485238885),(225,106115691405438),(232,1646694),(240,15237582615368918556697),(244,38388006895661207014055961),(245,1783483732595408962),(251,1058473471150161964),(254,15369281580),(256,16980418613),(266,68726255165485),(271,139101174472732),(274,106115557187612),(276,16980353052),(281,1612345298024652847),(286,2211005498977129194745740096831494),(291,102816082649132),(294,762591013468304966751510274052),(295,1153060608599924780),(302,12282167398),(320,202317387923503),(328,139101174456503),(332,16979378229),(335,17248559200),(350,12953460780),(352,4612172457768638652436),(354,4686035998007800078361),(392,572025879065829414),(402,140754468479020),(413,139104127393836),(422,1139540462862344236),(434,11363649242107861999621),(454,871594416043372474616028250129),(461,12986944727638819971089),(475,1769972933713297474),(490,869298640253304876),(502,1751958535203815490),(503,1638599),(509,262470491963644309505084358662),(511,6936818041613072826412),(516,302086991847196984601066487833),(519,4706009290690640813707925138366544),(522,1917132),(528,911157118358864260217195184134),(539,63473212919794364041416990683211890694),(542,21104029986856292911396497556418797574),(547,127556637286502),(548,563009333827641380),(565,19344621101943064459608070),(566,115459795042852448668024894),(568,1908838),(569,106114751643692),(579,106390084249003342497554457),(589,869299194304921644),(601,26599578012717786016718868),(622,115154870340786686196981849),(624,6936818041063384121388),(631,139102986444988),(632,139102986403884),(634,102815276777516),(640,119989614284947483120418820),(643,1139541010066882604),(645,26598397412078324008796180),(646,2097254),(651,130855172620390),(662,1499238),(669,1769574),(687,100617126445158),(721,837726162318172205),(763,119989614136321549866778630),(817,7379517354441903448118),(823,9298059802902398820449),(842,3547421),(843,3481969),(868,3547445),(875,3383611),(889,196819494387719),(896,3449161),(910,109962035494984),(921,3514721),(927,3449189),(928,572025879065829412),(937,10872717398),(943,100066430844982),(949,138549337817212),(1139,12986944725439058542621),(1148,3416373),(1150,208915598770235),(1155,169328482099220),(1161,3383607),(1164,3383655),(1165,2941285),(1168,3416445),(1172,3121461),(1200,1860038329056813078),(1203,3383679),(1286,201),(1288,1477229061658451975),(1289,3137917),(1308,1657394489109307472),(1320,208915733127276),(1361,1612358492500041798),(1371,12282257560),(1372,563009333223882800),(1373,563017030879019056),(1387,26598323611591230288461832),(1393,1711437685778554909),(1412,1612358492500041766),(1432,2576128492272046993798200480104454),(1436,1720444884832018494),(1438,12987079838376689066057),(1455,12617949228),(1465,195720251220004),(1467,1720444884832018526),(1484,38386973832960382815485977),(1506,4685909891718796730393),(1512,563017031013466192),(1513,14093884496544365551703),(1515,4686022494357153366096),(1524,2941239),(1553,129757943210201),(1573,2097353),(1585,12986944728738331959328),(1596,210565000568933),(1601,208915733127269),(1602,7379382246453082333208),(1611,2097381),(1612,13577375654783446949961),(1641,1715941285204647998),(1652,463926290513543213),(1670,572025879065829424),(1677,208915733127213),(1683,563017030543646756),(1691,4612172460518357049369),(1703,1720444885033402462),(1714,12617949317),(1715,572013784035156041),(1723,12550856879),(1726,4685936921014551617581),(1773,1900743),(1791,267425577478586144759210360900),(1849,195720318328899),(1857,103366240927830),(1873,139101174407331),(1877,5608382212191738732568),(1879,1482905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2455598 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c00181ab0649 0xef404c83d4802f 0x11dc259885f0376 0x312c2ea88cb1152) (w 0x62405e82bd0a1a 0x41c3f981a30026 0x211c003800302be 0x1c0198001002e)) (q (w 0x1c0098002802f 0x13b40aa846a8027 0xe6c27182811572 0x11dc22886970e66) (w 0x17543f287830f0a 0x68c62585750bf2 0xc1d080050f2e 0x4c2518001000e))) (q (q (w 0x532002c01702be 0x46c16080610386 0x17e43c386950266 0x2f40c484a30aea) (w 0xc0af80010026 0xbc0028017000e 0x4e05a8b5e800b 0xe0018007000a)) (q (w 0x102002cd770019 0x1e1e283bd035a 0x5e19380fb05d9 0xc2bc877b14a1) (w 0x33a400040198002 0x44043850d058e 0x143200dca0d0006 0x6c00ec4511afa)))) (q (q (q (w 0x5401780010c66 0x140200dc0030022 0xd9428981b7016e 0xe341b8837305c2) (w 0x19f435f872b0e76 0x13140f080e700ca 0x22a43f9847f1196 0xb1c00d87cf1132)) (q (w 0xbc00081e30af2 0x4400a8107141a 0xa442d1401b8006 0x283400088510a1a) (w 0x4400a8633005e 0x4319801d0006 0x4400a801b005e 0x35f4296401d8006))) (q (q (w 0x74454885f08a2 0x283400180010036 0x1f400a401b805e 0x6c00ec0030022) (w 0x6c10a802e8037 0x359438e401b8002 0x8e454833f1d46 0xcfc75180c91d05)) (q (w 0x9e0118d670cde 0x2f5c104859d0a2d 0x18426285e91732 0x18cc00b87f31196) (w 0x41c1f780270a1a 0x4400a802308a2 0x2834013801a802f 0x8e0018011002a))))) (q (q (q (q (w 0x1434319825d10bd 0x15e408380170046 0x4400a8a0d0002 0x5403e801b0006) (w 0x31a00bc0030022 0x1f944508093058a 0x8e0088015020e 0x32642dd8471088d)) (q (w 0x15e41f7802308a2 0x3843c18697141a 0x5c001801b0022 0xd4c23640238002) (w 0xc0008851037e 0x1f74243816e804f 0x326429d847704ba 0x1ccc011802708a2))) (q (q (w 0x1e1448c89670d2e 0x41c070877b0f06 0x4400a8a0d0af2 0xc00b80010036) (w 0x77415880908047 0x1846938d0d01ea 0xd4c11981610322 0x1bcc5848b3916ee)) (q (w 0x13f400c891912ce 0x1774011829f0a1a 0x54000801b002e 0xc8200bc0030022) (w 0x1d7a00cc03f048e 0x3543b5401b81aa 0x4c44948c828047 0x52013c0010006)))) (q (q (q (w 0x141c1a640298022 0x54400f84728057 0xb608387f2803f 0x1e5a018c1070fb9) (w 0x11442074039820e 0x15d46ed87e50fd6 0x1774083847103a2 0xc00e8001005a)) (q (w 0x5c0a884f08087 0x10e02180458452 0x740018a0d1909 0x392021c043020e) (w 0x2f144654049802e 0x13e04e800a809b 0x10f40f08a0d1141 0x17bc3bd8913006a))) (q (q (w 0x5c0a88049092e 0x10c00e80030bba 0x14ea028c0010aea 0x7c1dd405388ca) (w 0x74001806506a6 0x1d4a00fc01702a2 0x354029801f09ea 0x7e021801700a2)) (q (w 0xc8409c84f5009d 0x6b4020803f048e 0x5c0a8801f033a 0x1b2401a80ca803f) (w 0x1e1c48986d712ce 0x7c03088fd0ef6 0xbc00180010aea 0x320a00fc0170026)))))) (q (q (q (q (q (w 0x13f42ee8017004a 0x13e00180010aea 0x13c01a8be90de5 0xe8400f800109fa) (w 0x7e00b8013005e 0x376c228840f10ad 0x17740e8847110a2 0x42ba801d0006)) (q (w 0xd4c66985ee806b 0x54402483bb092e 0x15d400185dd002e 0x2743af40498002) (w 0xfc12383210272 0x1240ce81ad076a 0xc3c003803d0036 0x1e00b82bd02a2))) (q (q (w 0x79c13e86c90499 0x6e1888d0d0f0e 0x1c42588fd0e82 0xc00f8575006a) (w 0x5c0218013005e 0x29c00540078002 0xeec02d837f0636 0x5c15e815107fe)) (q (w 0xfc04e876a8017 0x8c005819d035a 0xaf40a880c307fe 0x134030400b802e) (w 0xc003885f0016 0x126a003c043003a 0x160a8837b000a 0x139c1a981790935)))) (q (q (q (w 0x5c00184c302ae 0x1124017400b803a 0x5c00980010aea 0x8e07e8060803f) (w 0xbc01181a511f9 0x5c00980010aea 0x2dc2fb801e8047 0x5c009802f0046)) (q (w 0x126424f81eb0002 0x114455d401f803a 0x1cc03a87b5056a 0xc2ee83a1002e) (w 0x8e0008575003a 0x8a01ac4770a75 0x12641f6801f0d7a 0x10c00381d1093e))) (q (q (w 0x13645e8401f803a 0x7400085750bba 0x14030403d8006 0x353c3c6892111fa) (w 0xc00f85a1007a 0x40038575002e 0xf463c8b76803f 0xc2d280010bba)) (q (w 0x1314450401f803e 0x1af4011843d00fe 0x1dec4b383ed076e 0x17742f787850e66) (w 0x74400085750006 0x8e00e8043006a 0x64c2358a110f69 0x5c27682810b8a))))) (q (q (q (q (w 0x7642af403d803a 0x113c0118b73057a 0xd401d800b007a 0x5c0a883a103a2) (w 0x1c043bd89670086 0x1e0c34b87810e7e 0x17742f787850e66 0x42ba801d0006)) (q (w 0x16f401d804a8017 0x137459c8a390de6 0x1ccc00584fd0b4a 0x1e1448c89670d2e) (w 0x7c2f7877b0f06 0x1c1d080170aea 0x7400185dd0002 0x2834337852c8017))) (q (q (w 0x1c0058003003a 0x17742044007808a 0x741e583c91132 0x213c16387e30006) (w 0x2e00b8033005e 0x54400fc22909dd 0x223423f8dfe8047 0xf1c1e4801d03a2)) (q (w 0x408387e30796 0x2a8c48d8e72806b 0x8c44c8575006a 0xc00080070792) (w 0x1e0018029002e 0x1faa011c0170065 0x41c0e887e5167a 0x4c40018029003a)))) (q (q (q (w 0x1e1c3c286c90e66 0x1c00e84a315c6 0x78433e40338006 0x74465803582c6) (w 0x1fcc01ec003000e 0xcc01481070532 0xce011802f0006 0xa401fc6330649)) (q (w 0x215a021c0170006 0x7414c885f058a 0xc0148031000e 0xce011802f0066) (w 0x9e00380270079 0x177457185750049 0x5c013802d0072 0x13f40148011000e))) (q (q (w 0x960008003003a 0x5c19d84b50699 0x93c20a80030052 0x5c01280278c66) (w 0x8c01780030052 0x6c0f440258066 0x1c00e800315c6 0x5d4015401b8002)) (q (w 0xc01480170c66 0xac00d885e8057 0xbc01980250062 0x6e00180290046) (w 0x740018a0d0cdd 0x1ccc01d84208047 0x9f426e89670d2e 0x1dec3c18785006e))))))) (q (q (q (q (q (w 0x2b8c68683110aea 0x10c01185dd0946 0x74000852d0b4a 0x5c0018011000e) (w 0x2a003c01b0003 0xc01481070002 0x5c0148027000e 0xe2a780018006)) (q (w 0x2003cc970001 0x308c000400b83ee 0x5e0b380008023 0x200dc0cd0001) (w 0x804000401d83fa 0x605080008047 0x15840084025802a 0x376c2eb8081001e))) (q (q (w 0x3e01284710ba6 0x6b40ce80410031 0x4e42704011844a 0x3600e800d0022) (w 0x239c51c812f0479 0x259c3998697032e 0x1b1c36280e3008e 0x241c2858ad70d7e)) (q (w 0xb1c0c480bd08fe 0x4600784510b4a 0xfec598815318c5 0x15fc2b782b1086e) (w 0x326450885c3025e 0x3c2d2819708a2 0x1bfc396875b0f1a 0x184006849a8033)))) (q (q (q (w 0x22840328bc506a6 0x360a88a0d0fca 0x16945e885690035 0x3400784510bba) (w 0x198c0a880f30cde 0x2282006c00f141a 0x19ba00dc7e5006a 0x1fac23f81bd007e)) (q (w 0x3400d8d6708a2 0x3c5068663005e 0x19bc043813c801b 0x18435f877b0012) (w 0x39c23d8bc512c2 0x22343da88a1098a 0x198c01783a10fca 0x96007800d141a))) (q (q (w 0x24337821f003d 0x11fc00c88f91242 0x359c3f588910f7e 0x34506802f004a) (w 0x1efc008401f801e 0x6c6b387eb1122 0x2834331800d003e 0x23f2006c00f005e)) (q (w 0x18400582550136 0xaf400e8ab70042 0x5445068003000a 0xb145e9878d1242) (w 0x17742d287e51142 0x2834006803f0cde 0x26c5e84011801e 0x2adc010800b04aa))))) (q (q (q (w 0xc00282bd003a 0x11fc0de8151141a 0x446b384510fd6 0xfc2d2866f0bba) (w 0x3c506800d005e 0x353c5098d1a8007 0x19ba002c00f0b4a 0x1314002800b8046)) (q (w 0xc506802f1142 0x240054005801e 0x11fc00c88f91242 0x359c3f588910f7e) (w 0xbc5068003000a 0x3a001c07d001e 0x41c00140058cde 0x1e0d180068007))) (q (q (w 0x2608080038006 0x4a005c6330009 0x1f92006cd370afa 0x4650680090292) (w 0x3aac004800d0005 0x2a004c00f0022 0x12005c009141a 0x2400585d3002e)) (q (w 0xc7578003141a 0x400a807d000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h30 h52 h56 h58 h59 h60 h64 h73 h84 h92 h105 h107 h109 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2455598 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3966,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z905 84),(R Z1844 u52 52),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z327 71),(R Z4071 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R u124 (R u106 Z2261 106) 124),Z3434⟩,⟨(R Z569 u28 28),Z1384,(R u57 Z2497 57),Z3654⟩,⟨Z764,Z1583,Z2770,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u37 Z1913 37),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z367 71),(R Z4106 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),Z2344,Z3491⟩,⟨Z609,(R Z1497 u125 125),(R Z2590 u113 113),Z3746⟩,⟨Z790,Z1606,(R u56 Z2808 56),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4027,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),Z3321⟩,⟨⟨Z457,Z4130,Z457,Z457⟩,Z1222,Z2383,Z3564⟩,⟨Z699,Z1540,(R (R Z2646 u113 113) u123 123),Z3780⟩,⟨Z809,Z1656,(R (R u56 Z2883 56) u64 64),(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1104,(R u106 (R u105 Z2152 105) 106),Z3372⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,(R (R Z1312 u28 28) u58 58),Z2450,Z3612⟩,⟨(R u7 Z725 7),Z1560,(R u101 Z2729 101),Z3830⟩,⟨Z881,(R u106 Z1758 106),(R u57 Z3111 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3972 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,Z1868,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4077,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R u124 (R u106 Z2265 106) 124),Z3445⟩,⟨Z574,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2511,Z3661⟩,⟨Z771,Z1588,Z2784,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4011,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1006 84),(R u101 Z1934 101),Z3294⟩,⟨⟨Z386,Z4112,Z386,Z386⟩,(R u56 Z1186 56),(R Z2354 u42 42),Z3503⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1528,Z2594,Z3757⟩,⟨Z796,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2815 56),Z3906⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4033,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1054,Z2011,Z3325⟩,⟨⟨Z478,(R Z4142 u107 107),Z478,Z478⟩,(R u57 Z1242 57),Z2392,Z3570⟩,⟨Z703,Z1544,(R u124 (R u84 Z2682 84) 124),Z3786⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),Z3928⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,Z1120,(R (R u106 Z2169 106) u122 122),Z3384⟩,⟨Z505,(R (R Z1335 u89 89) u92 92),(R Z2459 u64 64),Z3616⟩,⟨(R u71 Z739 71),Z1565,Z2753,Z3835⟩,⟨(R Z885 u20 20),Z1787,(R u57 Z3118 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3978,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z938 u20 20),(R u101 Z1889 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z4087 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z3454⟩,⟨(R Z593 u92 92),(R Z1468 u30 30),(R (R Z2562 u52 52) u58 58),Z3670⟩,⟨Z775,Z1592,Z2797,Z3884⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1939 101),(R u124 Z3302 124)⟩,⟨⟨(R Z410 u41 41),Z4118,(R Z410 u41 41),(R Z410 u41 41)⟩,(R u56 Z1198 56),Z2370,Z3524⟩,⟨Z670,Z1532,(R (R Z2616 u52 52) u59 59),Z3761⟩,⟨Z800,Z1636,(R Z2856 u120 120),Z3910⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4038,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1072 u69 69),(R u56 Z2028 56),Z3333⟩,⟨⟨(R u106 Z482 106),Z4148,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u57 Z1250 57),Z2408,Z3577⟩,⟨(R u7 Z710 7),Z1551,(R u84 Z2689 84),Z3792⟩,⟨(R u65 Z840 65),Z1728,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3936⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4059,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1124,(R (R Z2193 u41 41) u59 59),Z3390⟩,⟨(R (R Z541 u73 73) u107 107),(R (R Z1339 u89 89) u122 122),Z2482,Z3620⟩,⟨(R u71 Z746 71),Z1571,Z2758,Z3841⟩,⟨(R u84 Z894 84),(R (R Z1817 u97 97) u107 107),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z947 84),(R u37 Z1906 37),Z3246⟩,⟨⟨Z360,Z4099,Z360,Z360⟩,(R u71 Z1167 71),Z2332,Z3469⟩,⟨(R Z598 u92 92),(R Z1472 u30 30),(R (R Z2567 u52 52) u58 58),Z3719⟩,⟨Z780,Z1598,(R Z2802 u120 120),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R Z3314 u120 120)⟩,⟨⟨Z446,Z4122,Z446,Z446⟩,Z1210,(R u106 Z2374 106),Z3534⟩,⟨Z680,Z1536,(R (R Z2642 u113 113) u123 123),Z3769⟩,⟨Z804,Z1652,(R u56 Z2875 56),Z3918⟩⟩,⟨⟨⟨Z189,Z4043,Z189,Z189⟩,Z1089,(R Z2058 u120 120),Z3339⟩,⟨⟨(R u106 Z486 106),Z4156,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1288,Z2437,Z3591⟩,⟨(R u7 Z719 7),Z1556,(R u37 Z2710 37),Z3826⟩,⟨Z864,(R u106 Z1752 106),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3941⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4065,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1128,Z2228,Z3412⟩,⟨Z548,(R (R Z1364 u28 28) u59 59),Z2486,Z3645⟩,⟨Z758,Z1579,(R u56 Z2766 56),Z3868⟩,⟨(R u84 Z901 84),(R Z1839 u52 52),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z906 84),Z1856,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4072,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1141 7),(R u106 Z2262 106),Z3436⟩,⟨(R Z570 u28 28),(R (R Z1388 u89 89) u92 92),(R u57 Z2499 57),Z3656⟩,⟨Z765,Z1584,Z2771,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z999 84),(R u37 Z1914 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z368 71),Z4107,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),Z2345,Z3496⟩,⟨(R Z621 u5 5),(R (R Z1498 u89 89) u125 125),(R (R Z2591 u113 113) u122 122),Z3752⟩,⟨Z791,Z1614,(R u56 Z2810 56),Z3903⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,(R Z1049 u5 5),(R u101 (R u71 Z1997 71) 101),Z3322⟩,⟨⟨(R Z462 u42 42),Z4131,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u84 Z1225 84),Z2385,Z3566⟩,⟨Z700,Z1541,(R u124 Z2675 124),Z3782⟩,⟨Z810,(R Z1657 u92 92),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3925⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4050,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1105,(R u106 Z2154 106),Z3373⟩,⟨Z499,(R (R Z1313 u30 30) u58 58),(R Z2456 u64 64),Z3613⟩,⟨Z728,Z1562,(R u101 Z2736 101),Z3831⟩,⟨Z882,(R Z1761 u97 97),(R u57 Z3112 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3973,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z928,Z1869,Z3211⟩,⟨⟨Z334,Z4078,Z334,Z334⟩,(R u7 Z1148 7),(R u124 Z2266 124),Z3446⟩,⟨Z581,(R (R Z1392 u92 92) u123 123),Z2541,Z3663⟩,⟨Z772,Z1589,Z2786,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1012 84),(R u101 Z1936 101),(R u124 Z3296 124)⟩,⟨⟨(R u1 Z389 1),Z4113,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1191 56),(R u106 Z2367 106),Z3505⟩,⟨Z652,Z1529,Z2610,Z3758⟩,⟨Z797,(R (R Z1630 u30 30) u64 64),Z2824,Z3907⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4034,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1058,Z2022,Z3327⟩,⟨⟨(R u106 Z479 106),(R Z4145 u107 107),(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1244 57),Z2394,Z3572⟩,⟨Z704,Z1545,(R u84 Z2683 84),Z3787⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z3929⟩⟩,⟨⟨⟨Z290,Z4055,Z290,Z290⟩,Z1121,Z2175,Z3385⟩,⟨Z509,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2460 u64 64),Z3617⟩,⟨(R u71 Z740 71),Z1566,(R u56 Z2754 56),Z3837⟩,⟨(R Z887 u20 20),Z1788,(R u57 Z3124 57),(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z940 u20 20),(R u101 Z1896 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4089,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1161 71),(R u37 Z2285 37),Z3456⟩,⟨(R Z595 u92 92),(R Z1469 u30 30),(R (R Z2563 u52 52) u58 58),Z3675⟩,⟨Z776,Z1594,Z2798,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1019 84),(R u101 Z1940 101),(R u124 Z3303 124)⟩,⟨⟨Z440,Z4119,Z440,Z440⟩,(R u56 Z1202 56),Z2371,Z3525⟩,⟨(R Z675 u30 30),Z1533,(R (R Z2618 u52 52) u59 59),Z3762⟩,⟨Z801,Z1641,(R u56 Z2862 56),Z3913⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4039,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1073 u69 69),Z2029,Z3335⟩,⟨⟨Z483,Z4151,Z483,Z483⟩,(R u57 Z1251 57),Z2418,Z3578⟩,⟨(R u7 Z713 7),Z1553,(R u124 (R u84 Z2693 84) 124),Z3823⟩,⟨(R u65 Z843 65),(R Z1734 u42 42),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3937⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4060,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1125,(R (R Z2194 u41 41) u59 59),Z3395⟩,⟨(R (R Z545 u73 73) u107 107),Z1341,Z2483,Z3632⟩,⟨(R u71 Z748 71),Z1572,Z2762,Z3854⟩,⟨Z895,Z1818,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨Z61,Z4002,Z61,Z61⟩,(R u84 Z948 84),(R u37 Z1907 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4101,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),Z2333,Z3479⟩,⟨Z599,Z1487,Z2580,Z3721⟩,⟨Z785,Z1600,(R Z2803 u120 120),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4023,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z3317⟩,⟨⟨Z451,Z4123,Z451,Z451⟩,(R u84 Z1213 84),Z2375,Z3540⟩,⟨Z682,Z1537,(R Z2643 u113 113),Z3775⟩,⟨Z806,(R Z1653 u92 92),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3919⟩⟩,⟨⟨⟨Z264,Z4044,Z264,Z264⟩,(R Z1098 u30 30),(R Z2061 u120 120),Z3341⟩,⟨⟨(R Z487 u73 73),Z4157,(R Z487 u73 73),(R Z487 u73 73)⟩,Z1296,Z2439,Z3593⟩,⟨(R u7 Z720 7),Z1557,(R u37 Z2712 37),Z3827⟩,⟨Z869,(R u106 Z1753 106),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3942⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4067,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),Z2230,Z3415⟩,⟨Z551,(R (R Z1365 u28 28) u59 59),Z2487,Z3651⟩,⟨Z759,Z1580,(R u56 Z2767 56),Z3873⟩,⟨(R u84 Z902 84),(R Z1841 u52 52),Z3199,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,Z1860,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z331 71),Z4073,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1143 7),(R u124 (R u106 Z2263 106) 124),Z3437⟩,⟨(R Z571 u28 28),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z2503 57),Z3658⟩,⟨Z768,Z1585,Z2772,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4009 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1000 84),(R u37 Z1915 37),(R u124 Z3291 124)⟩,⟨⟨(R u71 Z369 71),Z4108,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,Z2349,Z3500⟩,⟨Z628,(R (R Z1499 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z3753⟩,⟨Z794,(R (R Z1627 u28 28) u30 30),(R u56 Z2811 56),Z3904⟩⟩,⟨⟨⟨Z156,Z4029,Z156,Z156⟩,Z1050,(R u101 (R u71 Z1999 71) 101),Z3323⟩,⟨⟨(R Z465 u42 42),(R Z4140 u107 107),(R Z465 u42 42),(R Z465 u42 42)⟩,(R Z1232 u120 120),Z2388,Z3568⟩,⟨Z701,Z1542,(R u84 Z2677 84),Z3783⟩,⟨Z811,(R Z1658 u92 92),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3926⟩⟩,⟨⟨⟨Z284,Z4051,Z284,Z284⟩,Z1107,(R u106 Z2156 106),Z3380⟩,⟨Z500,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2457,Z3614⟩,⟨(R u71 Z733 71),Z1563,(R u101 Z2742 101),Z3832⟩,⟨Z883,Z1765,(R u57 Z3116 57),Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,Z932,Z1870,Z3225⟩,⟨⟨(R u7 Z339 7),Z4079,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),(R u124 Z2268 124),Z3449⟩,⟨Z583,(R (R Z1393 u89 89) u123 123),Z2551,Z3665⟩,⟨Z773,Z1590,Z2788,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1015 84),(R u101 Z1937 101),(R u124 Z3297 124)⟩,⟨⟨(R u1 Z392 1),(R Z4116 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,(R u106 Z2368 106),Z3506⟩,⟨Z659,Z1530,Z2613,Z3759⟩,⟨Z798,(R (R Z1631 u28 28) u64 64),Z2832,Z3908⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4035,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1060,(R u56 Z2023 56),Z3328⟩,⟨⟨Z480,(R Z4146 u107 107),Z480,Z480⟩,(R u57 Z1245 57),Z2401,Z3574⟩,⟨Z705,Z1546,(R u124 Z2687 124),Z3789⟩,⟨(R u1 Z823 1),Z1712,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3930⟩⟩,⟨⟨⟨Z293,(R Z4057 u107 107),Z293,Z293⟩,Z1122,Z2188,Z3386⟩,⟨Z512,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2461 u64 64),Z3618⟩,⟨(R u71 Z742 71),Z1568,(R u56 Z2755 56),Z3839⟩,⟨(R u84 Z891 84),Z1791,Z3158,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z944 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),(R u37 Z2291 37),Z3458⟩,⟨(R Z596 u92 92),(R Z1470 u30 30),(R (R Z2565 u52 52) u58 58),Z3716⟩,⟨Z777,Z1595,Z2799,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1941 101),Z3306⟩,⟨⟨Z441,Z4120,Z441,Z441⟩,(R Z1203 u20 20),(R u106 Z2372 106),Z3528⟩,⟨(R Z678 u30 30),Z1534,(R (R Z2619 u52 52) u59 59),Z3763⟩,⟨Z802,Z1642,(R u56 Z2863 56),Z3915⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4040,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1075 u69 69),(R u56 Z2030 56),Z3337⟩,⟨⟨(R u106 Z484 106),Z4152,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u57 Z1253 57),(R (R Z2430 u107 107) u109 109),Z3579⟩,⟨(R u7 Z714 7),Z1554,Z2700,Z3824⟩,⟨(R u65 Z849 65),(R Z1737 u42 42),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3938⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4063,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1126,(R Z2195 u59 59),Z3401⟩,⟨Z546,Z1358,Z2484,Z3635⟩,⟨(R u71 Z749 71),Z1577,(R u56 Z2764 56),Z3861⟩,⟨Z897,Z1819,(R (R Z3182 u30 30) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4003,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z952 84),(R u37 Z1910 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z365 71),Z4103,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2339,Z3488⟩,⟨Z602,(R (R Z1495 u89 89) u125 125),(R (R Z2588 u113 113) u122 122),Z3722⟩,⟨Z787,Z1603,Z2806,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4024,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,(R u37 (R u7 Z1973 7) 37),Z3318⟩,⟨⟨Z452,Z4128,Z452,Z452⟩,(R u84 Z1219 84),(R Z2379 u109 109),Z3545⟩,⟨Z689,Z1538,(R (R Z2644 u113 113) u123 123),Z3776⟩,⟨Z807,(R Z1654 u92 92),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3920⟩⟩,⟨⟨⟨Z267,Z4045,Z267,Z267⟩,(R Z1100 u30 30),(R u106 (R u105 Z2144 105) 106),Z3351⟩,⟨⟨Z493,Z4160,Z493,Z493⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2440,Z3596⟩,⟨(R u7 Z722 7),Z1558,(R u37 Z2714 37),Z3828⟩,⟨Z871,(R u106 Z1755 106),(R u57 Z3106 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4068,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2232,Z3432⟩,⟨Z561,(R (R Z1366 u28 28) u59 59),(R u57 Z2490 57),Z3652⟩,⟨Z761,Z1581,(R u56 Z2768 56),Z3874⟩,⟨(R u84 Z903 84),(R Z1842 u52 52),Z3200,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,Z910,Z1865,(R Z3208 u125 125)⟩,⟨⟨(R u71 Z332 71),Z4074,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1145 7),(R u106 Z2264 106),Z3439⟩,⟨(R Z572 u28 28),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z2506 57),Z3660⟩,⟨Z770,Z1586,Z2773,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1003 84),Z1931,Z3293⟩,⟨⟨(R u71 Z370 71),Z4109,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1184,(R Z2351 u42 42),Z3501⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1527,(R Z2593 u122 122),Z3756⟩,⟨Z795,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2813 56),Z3905⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z3324⟩,⟨⟨Z477,(R Z4141 u107 107),Z477,Z477⟩,(R u57 Z1239 57),Z2389,Z3569⟩,⟨Z702,Z1543,(R u124 Z2681 124),Z3784⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),Z3927⟩⟩,⟨⟨⟨Z285,Z4053,Z285,Z285⟩,Z1117,(R u106 Z2158 106),Z3382⟩,⟨Z503,Z1331,(R Z2458 u64 64),Z3615⟩,⟨(R u71 Z736 71),Z1564,(R (R Z2748 u113 113) u125 125),Z3833⟩,⟨Z884,Z1773,(R u57 Z3117 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3975,(R u1 Z36 1),(R u1 Z36 1)⟩,Z935,(R u37 (R Z1888 u5 5) 37),Z3231⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1151,(R u124 Z2269 124),Z3451⟩,⟨Z590,Z1447,Z2560,Z3666⟩,⟨Z774,Z1591,Z2796,Z3883⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1938 101),Z3300⟩,⟨⟨(R u1 Z398 1),(R Z4117 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u56 Z1197 56),Z2369,Z3519⟩,⟨Z665,Z1531,(R (R Z2615 u52 52) u59 59),Z3760⟩,⟨Z799,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2855 u120 120),Z3909⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4036,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1067,(R u56 Z2025 56),Z3331⟩,⟨⟨(R u106 Z481 106),Z4147,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1248 57),Z2406,Z3575⟩,⟨(R u7 Z707 7),Z1550,(R u124 (R u84 Z2688 84) 124),Z3791⟩,⟨Z833,Z1724,(R u124 Z3095 124),Z3935⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4058,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1123,(R (R Z2191 u41 41) u59 59),Z3388⟩,⟨Z525,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2481,Z3619⟩,⟨(R u71 Z745 71),Z1569,(R u56 Z2757 56),Z3840⟩,⟨(R u84 Z892 84),(R (R Z1813 u97 97) u107 107),(R (R Z3179 u58 58) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4000,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z945 84),Z1905,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4093,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1165 71),Z2329,Z3463⟩,⟨(R Z597 u92 92),(R Z1471 u30 30),(R Z2566 u58 58),Z3718⟩,⟨Z778,Z1597,(R Z2800 u120 120),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4020,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1021 84) u92 92),Z1958,(R u124 Z3309 124)⟩,⟨⟨Z443,Z4121,Z443,Z443⟩,(R u84 Z1209 84),(R u106 Z2373 106),Z3531⟩,⟨Z679,Z1535,(R (R Z2641 u113 113) u123 123),Z3764⟩,⟨Z803,Z1648,(R u56 Z2869 56),Z3916⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4042 u107 107),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1076,(R u56 Z2031 56),Z3338⟩,⟨⟨(R u106 Z485 106),Z4153,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u57 Z1254 57),Z2435,Z3589⟩,⟨(R u7 Z716 7),Z1555,(R u37 Z2703 37),Z3825⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 Z1749 106),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3939⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4064,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1127,Z2223,Z3410⟩,⟨Z547,(R (R Z1363 u28 28) u59 59),Z2485,Z3641⟩,⟨(R u71 Z751 71),Z1578,(R u56 Z2765 56),Z3866⟩,⟨Z899,Z1831,(R (R Z3183 u30 30) u58 58),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R u37 Z1911 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z366 71),Z4104,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2343,Z3489⟩,⟨Z605,(R (R Z1496 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3724⟩,⟨Z788,Z1604,(R u56 Z2807 56),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,(R u37 (R u7 Z1974 7) 37),Z3319⟩,⟨⟨Z454,Z4129,Z454,Z454⟩,(R u84 Z1220 84),Z2382,Z3563⟩,⟨Z694,Z1539,(R Z2645 u123 123),Z3778⟩,⟨Z808,(R Z1655 u92 92),(R u56 (R Z2882 u52 52) 56),(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4048,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1102 u30 30),(R u106 (R u105 Z2145 105) 106),Z3353⟩,⟨⟨Z496,Z4161,Z496,Z496⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2444,Z3610⟩,⟨(R u7 Z723 7),Z1559,(R u37 Z2716 37),Z3829⟩,⟨Z873,(R u106 Z1756 106),(R u57 Z3110 57),Z3944⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4069,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),Z2241,Z3433⟩,⟨(R Z567 u28 28),(R Z1367 u59 59),(R u57 Z2493 57),Z3653⟩,⟨Z762,Z1582,(R u56 Z2769 56),Z3875⟩,⟨(R u84 Z904 84),(R Z1843 u52 52),Z3204,Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
