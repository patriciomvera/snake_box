import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138549740404776) (lf 286725) (lf 286725)) (lf 8265006124671624773776) (lf 5704818693) (lf 1007699)) (node (lf 148437157003280) (lf 10920688686960707141640) (lf 51132995510293) (lf 3260675)) (node (lf 117108525703317) (lf 4362477615) (lf 123709890977949) (lf 3326251)) (node (lf 10478164982626875817996) (lf 104465886920854) (lf 1071984270166999206) (lf 3375457))) (node (node (node (lf 9463472261) (lf 1523770) (lf 9463472261) (lf 9463472261)) (lf 2751766563) (lf 1477229061658411016) (lf 2056315)) (node (lf 9731940489) (lf 58827831894059) (lf 122060287918278) (lf 3162383)) (node (lf 1252030385236402194) (lf 106114751766673) (lf 1826911) (lf 3522871)) (node (lf 6375596055) (lf 35738356244527) (lf 15772442795) (lf 3457383))) (node (node (lf 22541666230281) (lf 95119098552453) (lf 15906513101) (lf 1711436586065690716)) (node (lf 10134659219) (lf 11068532859376786292748) (lf 6376104027) (lf 3277079)) (node (lf 10330573015638421454856) (lf 12148170915) (lf 12986944728738332016672) (lf 3342663)) (node (lf 53328528793625) (lf 106115691405487) (lf 7315497005) (lf 3449251))) (node (node (lf 42334217674757) (lf 127004935774371) (lf 15034097868) (lf 7449862207)) (node (lf 46730922074117) (lf 7449468971) (lf 51133398294557) (lf 3522847)) (node (lf 50031738724379) (lf 99517749035156) (lf 15504007331) (lf 3342675)) (node (lf 106113677910173) (lf 175926222913568) (lf 16040935598) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 2885984291) (lf 14228693124) (lf 679987)) (node (lf 11678236816) (lf 92919941079177) (lf 12544200348022960848916) (lf 3326211)) (node (lf 99516339626117) (lf 4362477613) (lf 123709890928845) (lf 3522861)) (node (lf 990879889489084564) (lf 11585104751532957909018) (lf 1908904) (lf 3490145))) (node (node (node (lf 10000375941) (lf 1572928) (lf 10000375941) (lf 10000375941)) (lf 24741763391493) (lf 1925339) (lf 8389615675)) (node (lf 11879456905) (lf 102815948431523) (lf 122059885166742) (lf 3293455)) (node (lf 10671562903) (lf 1466419) (lf 15101321435) (lf 3522875)) (node (lf 10805829783) (lf 35738356211743) (lf 8389501035) (lf 3285391))) (node (node (lf 84122371432581) (lf 1368103) (lf 15906611405) (lf 208915598770268)) (node (lf 7748434236364146507923) (lf 130303739076749) (lf 104576584825608357357961242) (lf 3424537)) (node (lf 88520954929289) (lf 12282388627) (lf 141302345474265) (lf 3457353)) (node (lf 53328528777241) (lf 105015911309487) (lf 138554371817644) (lf 3391869))) (node (node (lf 86321394720901) (lf 127005338427555) (lf 1522266157712302098) (lf 1720442135247568958)) (node (lf 46732801187861) (lf 12819243183) (lf 53332555767837) (lf 3260711)) (node (lf 102814874558611) (lf 11437260579116744491030) (lf 195720318304324) (lf 3473749)) (node (lf 123708011454623) (lf 140750441922736) (lf 7449747505) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 5436399625) (lf 2056371)) (node (lf 5435957261) (lf 8560081976655523119240) (lf 990910679573217476) (lf 3482023)) (node (lf 7822122132367603810436) (lf 3288670225) (lf 123709890863261) (lf 3424565)) (node (lf 1302559) (lf 138001528610971) (lf 7315742763) (lf 3391845))) (node (node (node (lf 13221666949) (lf 1736788) (lf 13221666949) (lf 13221666949)) (lf 2751766533) (lf 6241787981) (lf 8255266875)) (node (lf 7674638256168252833928) (lf 129205167055019) (lf 5973385241) (lf 3457297)) (node (lf 819742003801809042) (lf 3557187603) (lf 1843297) (lf 3440961)) (node (lf 12819095707) (lf 34638576148527) (lf 1024109) (lf 3457393))) (node (node (lf 83572548509828) (lf 56628540153895) (lf 1712209) (lf 140754468946156)) (node (lf 46730922074131) (lf 1062944631225090188) (lf 14698569883) (lf 3195163)) (node (lf 7969714099905612644488) (lf 169328347856932) (lf 9445746397716005126304) (lf 3195211)) (node (lf 35736342700049) (lf 860289795624386718) (lf 909419) (lf 3506557))) (node (node (lf 112711552868493) (lf 1035927981531660455) (lf 1794259) (lf 17249042656)) (node (lf 86321931657363) (lf 12819226791) (lf 68725718556749) (lf 3408169)) (node (lf 981871590655615122) (lf 11437512784544503480342) (lf 195720318058532) (lf 3178845)) (node (lf 106113677893777) (lf 140750441808032) (lf 1657385143260282928) (lf 1277980)))) (node (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 8338730055520019054755) (lf 12101460473105837752328) (lf 137454121795762)) (node (lf 3288604689) (lf 25841543503907) (lf 990910679573102740) (lf 3383707)) (node (lf 30238247673875) (lf 106114751783085) (lf 139103053717661) (lf 3359031)) (node (lf 6375612447) (lf 1126004372998013082) (lf 16040960235) (lf 3539301))) (node (node (lf 13745036271621) (lf 95119098552483) (lf 7315628109) (lf 16846250171)) (node (lf 3422724115) (lf 1417261) (lf 15101272217) (lf 3178773)) (node (lf 10330320810210796666888) (lf 3959840803) (lf 53332555735073) (lf 3547567)) (node (lf 1318945) (lf 4228341791) (lf 8389500973) (lf 3391859))) (node (node (lf 24740957921293) (lf 10846928735012546469922) (lf 794705) (lf 8255299679)) (node (lf 15944596496389) (lf 3288719399) (lf 53332555817045) (lf 3391773)) (node (lf 972865490711117960) (lf 169328347742228) (lf 876643) (lf 3440973)) (node (lf 87045020344130017658339344) (lf 175926223028272) (lf 7449960551) (lf 3408255))) (node (node (lf 918820095555379332) (lf 26940786663433) (lf 51132995625029) (lf 3187075)) (node (lf 117108525670547) (lf 1450033) (lf 105180088500219139439820828) (lf 3522857)) (node (lf 18143888236557) (lf 855784546461073558) (lf 128108608643271) (lf 3277151)) (node (lf 123705863905425) (lf 696389) (lf 974947) (lf 116559507521576))))) (node (node (node (node (node (lf 286739) (lf 102266124582956) (lf 286739) (lf 286739)) (lf 8265006124671624741008) (lf 117111747289221) (lf 1007667)) (node (lf 1302673) (lf 1333088032240467976) (lf 12544200349672429731908) (lf 3285391)) (node (lf 99516071190661) (lf 35737416605737) (lf 139103053766869) (lf 3391789)) (node (lf 10478164982626875768844) (lf 855784546461073558) (lf 1044962122311188646) (lf 3408225))) (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (lf 29140078338083) (lf 181426532859980) (lf 1024123)) (node (lf 10805715085) (lf 10994520702001000833058) (lf 122060287918230) (lf 3211535)) (node (lf 100615582834835) (lf 106114751733905) (lf 6510338139) (lf 3359035)) (node (lf 6375858207) (lf 35738356244511) (lf 9224444023324234498218) (lf 3539303))) (node (node (lf 1677860873) (lf 99517145063557) (lf 14832738501) (lf 208915598884972)) (node (lf 10403094675) (lf 11068532859376786243596) (lf 6241869907) (lf 3293463)) (node (lf 10330573015638421438472) (lf 12148170899) (lf 12986944727638820388896) (lf 3375433)) (node (lf 53330676293663) (lf 106115691405471) (lf 139104127639725) (lf 3187075))) (node (node (lf 42334217805837) (lf 100617059377319) (lf 1728595) (lf 1720442135784570974)) (node (lf 46732801155093) (lf 4228243495) (lf 68725718605853) (lf 3178785)) (node (lf 10404368998033204142098) (lf 12148048020) (lf 15772442787) (lf 3375445)) (node (lf 123705863954589) (lf 141300197744817) (lf 16040902830) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (lf 2886000675) (lf 1630279) (lf 13651140118577370775602)) (node (lf 1187857) (lf 128104447385737) (lf 12544200349672429617172) (lf 3350935)) (node (lf 117108525670533) (lf 3288702993) (lf 139103322218709) (lf 3178801)) (node (lf 990879889489084556) (lf 11585104749883086422042) (lf 1925227) (lf 3514795))) (node (node (node (lf 11074117765) (lf 138551351017536) (lf 11074117765) (lf 11074117765)) (lf 3020234789) (lf 15705260236) (lf 1007723)) (node (lf 14026940553) (lf 129204227498147) (lf 1777753) (lf 3326223)) (node (lf 12282175639) (lf 3691421747) (lf 15101321375) (lf 3350935)) (node (lf 12819112095) (lf 4362592311) (lf 7315742765) (lf 3375473))) (node (node (lf 92918464454789) (lf 30239321546787) (lf 14832738445) (lf 141304224768237)) (node (lf 1220629) (lf 792728653582860428) (lf 14832853147) (lf 3473689)) (node (lf 119307817394327) (lf 12550824099) (lf 123709890961569) (lf 3490121)) (node (lf 35736342732817) (lf 105015911309471) (lf 130307833036972) (lf 3416479))) (node (node (lf 95117487743109) (lf 127005875298467) (lf 1745107) (lf 1720439936224313406)) (node (lf 46732801122309) (lf 11745452199) (lf 68725987057741) (lf 3309863)) (node (lf 120409073885339) (lf 11437512784544503578662) (lf 195720318304292) (lf 3490133)) (node (lf 88521223381137) (lf 140750441922720) (lf 7315529777) (lf 123155503644696)))) (node (node (node (node (lf 1409392645) (lf 1474612) (lf 1409392645) (lf 1409392645)) (lf 15235063971) (lf 5436383241) (lf 1859795)) (node (lf 2214731785) (lf 1044931881915957384) (lf 990910679573217428) (lf 3514795)) (node (lf 7822230218758660702340) (lf 4362477585) (lf 139103322218653) (lf 3473717)) (node (lf 2214846491) (lf 855786745484361882) (lf 7449960491) (lf 3424613))) (node (node (node (lf 13221798021) (lf 1835104) (lf 13221798021) (lf 13221798021)) (lf 3557138469) (lf 5436448781) (lf 16980599019)) (node (lf 1204243) (lf 129205167022243) (lf 6510288921) (lf 3490065)) (node (lf 1253401) (lf 3959873587) (lf 53332690051153) (lf 3473729)) (node (lf 14966579355) (lf 34638576148511) (lf 893005) (lf 3482023))) (node (node (lf 92368641532036) (lf 30239724199971) (lf 6510223437) (lf 140754468946140)) (node (lf 29139004465171) (lf 1062946280693858444) (lf 16846119067) (lf 3244315)) (node (lf 972865490711134356) (lf 169328347856916) (lf 9445746396616225063072) (lf 3244363)) (node (lf 53328528744465) (lf 1581121) (lf 7449960495) (lf 3539325))) (node (node (lf 95118293049477) (lf 1035927981531652258) (lf 1728659) (lf 17249042624)) (node (lf 99516071190675) (lf 16040452263) (lf 51132995575837) (lf 3424553)) (node (lf 981886983952621714) (lf 93696104730988573316399126) (lf 1892455) (lf 3277149)) (node (lf 123705863938193) (lf 1613893) (lf 202317522141232) (lf 98967321215016)))) (node (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 1351717) (lf 1477224662940811272) (lf 974951)) (node (lf 5436088337) (lf 32438747504683) (lf 14564253847) (lf 3178765)) (node (lf 30238650343447) (lf 106114751783081) (lf 139103053652125) (lf 3408183)) (node (lf 2080595991) (lf 1126002723126591642) (lf 15906726115) (lf 3359079))) (node (node (lf 1140924421) (lf 99517145063587) (lf 7315496973) (lf 16846119099)) (node (lf 1812127763) (lf 59926672416811) (lf 123709622493337) (lf 3277077)) (node (lf 84628054144109948558278664) (lf 3959840787) (lf 12986944728738600517712) (lf 3211591)) (node (lf 18144022470681) (lf 4228309039) (lf 7315497005) (lf 3424627))) (node (node (lf 42334217707533) (lf 10847144907794660253730) (lf 6510223377) (lf 7986864223)) (node (lf 29139004497941) (lf 4228259887) (lf 68725987057755) (lf 3440925)) (node (lf 1269787) (lf 12148162724) (lf 811043) (lf 3490125)) (node (lf 87046200935750735069642768) (lf 175926223028256) (lf 7449960495) (lf 3441023))) (node (node (lf 918828891648401540) (lf 26940786647049) (lf 51132995624981) (lf 3195139)) (node (lf 117110136283283) (lf 35737416622125) (lf 105181121517887267174711324) (lf 3195179)) (node (lf 51129505521691) (lf 104465887019174) (lf 128108608413863) (lf 3293535)) (node (lf 123708011454617) (lf 565253) (lf 974931) (lf 123156577386536))))) (node (node (node (node (node (lf 141839281831940) (lf 116559775957036) (lf 141839281831940) (lf 141839281831940)) (lf 1335331) (lf 14228750533) (lf 811091)) (node (lf 1433745) (lf 1333091880732508168) (lf 12544200349672429731860) (lf 3293443)) (node (lf 117108257235077) (lf 3288703017) (lf 121510733455517) (lf 3440941)) (node (lf 121506572230805) (lf 1531963) (lf 1071983720075411622) (lf 3440993))) (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (lf 3557072931) (lf 1794253) (lf 8389615723)) (node (lf 11879456909) (lf 10994736874783114616866) (lf 118761350283414) (lf 3244303)) (node (lf 10268893331) (lf 797232803100295312) (lf 6510338079) (lf 3391803)) (node (lf 86441664369572614550798358) (lf 4362592315) (lf 1941613) (lf 3359083))) (node (node (lf 2751602697) (lf 99517413499013) (lf 15906480325) (lf 208915598884956)) (node (lf 14161191059) (lf 130303739125901) (lf 6241869851) (lf 3375385)) (node (lf 84122774184073) (lf 12550856883) (lf 141302345490653) (lf 3408201)) (node (lf 18143888220177) (lf 106115691372719) (lf 139104127393965) (lf 3219847))) (node (node (lf 9887797112474236461060) (lf 127005338443943) (lf 6107603027) (lf 1720442135784570942)) (node (lf 29139004465157) (lf 7449468967) (lf 53332555767885) (lf 3211559)) (node (lf 10404369013426501156891) (lf 1499191) (lf 128658297348258) (lf 3391829)) (node (lf 106113677910169) (lf 141300197744801) (lf 7449976913) (lf 98966247473176)))) (node (node (node (node (lf 10872832132) (lf 116560312827956) (lf 10872832132) (lf 10872832132)) (lf 6644097059) (lf 21878325319) (lf 2056419)) (node (lf 1140957193) (lf 792726454291169416) (lf 121510599237843) (lf 3424517)) (node (lf 117110136348821) (lf 35737416572945) (lf 123709890928797) (lf 3375413)) (node (lf 990878240020267148) (lf 94905178124557991190806554) (lf 7449976939) (lf 3539297))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 1679437) (lf 1007707)) (node (lf 11879587985) (lf 129205167038635) (lf 6510288981) (lf 3375377)) (node (lf 12282159251) (lf 3959857203) (lf 14967070879) (lf 3375425)) (node (lf 14966595743) (lf 4362592303) (lf 8389501035) (lf 3408241))) (node (node (lf 92919001325701) (lf 56627600613411) (lf 15906480269) (lf 141304224653533)) (node (lf 15944596496403) (lf 1062946280693907620) (lf 16846151899) (lf 3490073)) (node (lf 88520954912905) (lf 12550824083) (lf 141302345474257) (lf 3539273)) (node (lf 53328528777233) (lf 864796144299262110) (lf 138554371571884) (lf 3441021))) (node (node (lf 95118293082253) (lf 127005875364007) (lf 14698586323) (lf 14093861976347205419070)) (node (lf 83417800140907063963435012) (lf 12819226795) (lf 53332555702301) (lf 3326247)) (node (lf 102815008776339) (lf 11437512784544503578646) (lf 1603340847549022244) (lf 3539285)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 202317522370640) (lf 1245208)))) (node (node (node (node (lf 2483134469) (lf 102266795671606) (lf 2483134469) (lf 2483134469)) (lf 11476983971) (lf 5973352457) (lf 1859763)) (node (lf 3288473609) (lf 1044931881915941000) (lf 972894631594852500) (lf 3522821)) (node (lf 1237015) (lf 91880723694654925561987088) (lf 139103053717709) (lf 3506485)) (node (lf 2214846487) (lf 1126004372998078634) (lf 7181459499) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 1884262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3020201989) (lf 6241755205) (lf 16980599003)) (node (lf 1543675923) (lf 1053937981860438178) (lf 15101272277) (lf 3358995)) (node (lf 18143619768341) (lf 3691405347) (lf 53332690051105) (lf 3506497)) (node (lf 12819095703) (lf 4228341815) (lf 892973) (lf 3539313))) (node (node (lf 1155085) (lf 56628540137507) (lf 663629) (lf 139105000063196)) (node (lf 46731190509587) (lf 1433647) (lf 9224371956933029675162) (lf 3277083)) (node (lf 972861642219094152) (lf 1387137825643986964) (lf 1859683) (lf 3260747)) (node (lf 53330676293657) (lf 35738356162593) (lf 909415) (lf 3359103))) (node (node (lf 112710479093893) (lf 1384489) (lf 14698569875) (lf 17248813248)) (node (lf 117108257235091) (lf 16040583343) (lf 68725718556701) (lf 3457321)) (node (lf 1286173) (lf 105015642841255) (lf 13208400242012121219142) (lf 3211615)) (node (lf 123708011454621) (lf 5704884293) (lf 202317387923504) (lf 100066832859176)))) (node (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 24741763391523) (lf 1477229060987322376) (lf 974903)) (node (lf 5436219409) (lf 32438613270563) (lf 14161600663) (lf 3195149)) (node (lf 30238650327059) (lf 106114751766697) (lf 9298167940976811344076) (lf 3424567)) (node (lf 4228112411) (lf 1564735) (lf 15906726059) (lf 3408231))) (node (node (lf 22541666164741) (lf 99517413499043) (lf 100344827939109294114897932) (lf 1135045110511911098)) (node (lf 3422740499) (lf 11068532859376786292772) (lf 123159866671256) (lf 3211543)) (node (lf 10330573015638421454868) (lf 12282405043) (lf 12986944728738600517664) (lf 3227975)) (node (lf 35736342749213) (lf 4228309023) (lf 8389501005) (lf 3539315))) (node (node (lf 24740957888517) (lf 10847144912193109418018) (lf 663569) (lf 7986864191)) (node (lf 46731190542357) (lf 7449485359) (lf 53332555816989) (lf 3490077)) (node (lf 32437673631771) (lf 12148162708) (lf 6913024035) (lf 3227987)) (node (lf 87046201075363972919820304) (lf 1441187619047604256) (lf 7449927727) (lf 3473791))) (node (node (lf 253969) (lf 10920688686960707141640) (lf 46734814781461) (lf 3227907)) (node (lf 86321931657349) (lf 35737416622121) (lf 123709890978005) (lf 3244331)) (node (lf 10477894764999764770828) (lf 104465887019158) (lf 127008828350631) (lf 3318163)) (node (lf 123708011454609) (lf 5704884293) (lf 974899) (lf 126455112319016))))) (node (node (node (node (node (lf 1204357) (lf 1409068) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 13691822212) (lf 811059)) (node (lf 1433759) (lf 1333091880732491784) (lf 12544182333624451366932) (lf 3318163)) (node (lf 117110136316053) (lf 35737416605713) (lf 139103053766813) (lf 3457325)) (node (lf 720662262378037388) (lf 11585104751532957909034) (lf 1908966) (lf 3473761))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 29140078370853) (lf 1925325) (lf 8389615707)) (node (lf 10805715081) (lf 102816082665643) (lf 122060287819926) (lf 3260687)) (node (lf 100615985504407) (lf 864788446912512144) (lf 1576312652513886238) (lf 3440955)) (node (lf 10805829787) (lf 35738356211759) (lf 893035) (lf 3391851))) (node (node (lf 2751668233) (lf 774711505958748292) (lf 13758931085) (lf 1711436586065690716)) (node (lf 10403111059) (lf 130304007577765) (lf 6376087579) (lf 3408153)) (node (lf 119307280507029) (lf 12282388643) (lf 141302345490593) (lf 3424585)) (node (lf 35736342732825) (lf 106115691372703) (lf 138554371817676) (lf 3375485))) (node (node (lf 9887797121270329483268) (lf 127005875314855) (lf 5704933395) (lf 1720442135784439870)) (node (lf 46731190509573) (lf 11879702695) (lf 68725987057749) (lf 3227943)) (node (lf 102815008792731) (lf 34638307581975) (lf 7315431461) (lf 3424597)) (node (lf 123705863954585) (lf 106115624206496) (lf 7449976881) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 11208532131) (lf 1884359) (lf 2056403)) (node (lf 2214731789) (lf 1044931881915957412) (lf 121510330785941) (lf 3449251)) (node (lf 117110136283269) (lf 4362477609) (lf 139103322218701) (lf 3391797)) (node (lf 990879889489035404) (lf 105015911211163) (lf 7315742819) (lf 3375461))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 3557105701) (lf 5436448837) (lf 1007675)) (node (lf 14027202705) (lf 102816082649251) (lf 53332287332377) (lf 3440913)) (node (lf 12282224791) (lf 3557187619) (lf 123160269373598) (lf 3408193)) (node (lf 10671579287) (lf 4362592287) (lf 7315742765) (lf 3441009))) (node (node (lf 92919001391241) (lf 30239724216359) (lf 8707854109071898083468) (lf 1153060609606910172)) (node (lf 29138736029715) (lf 1062946280693907596) (lf 14967070875) (lf 3522841)) (node (lf 720660063086346376) (lf 1482805) (lf 8302034753247350751392) (lf 3162443)) (node (lf 53330676293661) (lf 864796144030826654) (lf 1957999) (lf 3473789))) (node (node (lf 112710479126669) (lf 1035923583082487970) (lf 14295916691) (lf 141304224555201)) (node (lf 83418980732527781374738436) (lf 16040452267) (lf 68725987057693) (lf 3375401)) (node (lf 120409073868947) (lf 11437512780695877238806) (lf 195719646969892) (lf 3359067)) (node (lf 123705863938201) (lf 1153027620231053472) (lf 202317522370608) (lf 100066027552796)))) (node (node (node (node (lf 4630618117) (lf 105565330604086) (lf 4630618117) (lf 4630618117)) (lf 15235113123) (lf 1477229061658427460) (lf 1728691)) (node (lf 5435957257) (lf 1400875) (lf 990909030104334484) (lf 3547567)) (node (lf 17044108140563) (lf 97318524526761) (lf 121510330736797) (lf 3522869)) (node (lf 4228128799) (lf 1126004372998078618) (lf 109412288176133265261609002) (lf 3506533))) (node (node (node (lf 1122313) (lf 2064508) (lf 1122313) (lf 1122313)) (lf 3557072901) (lf 5167947789) (lf 16980598971)) (node (lf 1812111379) (lf 1053944579064422562) (lf 14564368537) (lf 3490067)) (node (lf 13745439023113) (lf 3691405331) (lf 53332689952801) (lf 3522881)) (node (lf 14966841503) (lf 4228341807) (lf 8389501005) (lf 3359091))) (node (node (lf 24740152582149) (lf 56628540203047) (lf 6510223437) (lf 140754468831452)) (node (lf 46732801122323) (lf 3288719403) (lf 1810525) (lf 3326235)) (node (lf 972865490711134344) (lf 1387137825643986964) (lf 843875) (lf 3342667)) (node (lf 53330676293649) (lf 1441187619047604256) (lf 909359) (lf 3383707))) (node (node (lf 112711552966797) (lf 26940786663461) (lf 1744981) (lf 3162371)) (node (lf 99516339626131) (lf 8781505959783715651750) (lf 68725718491165) (lf 3506473)) (node (lf 18143888236565) (lf 100617327796375) (lf 13208400242012121219110) (lf 3244383)) (node (lf 106113677861009) (lf 630853) (lf 1007735) (lf 105564391079976)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1490998) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29139809902627) (lf 1477229061658427400) (lf 7986798647)) (node (lf 82209907429036952849055752) (lf 58827831877675) (lf 14966907031) (lf 3326221)) (node (lf 1252017190694215698) (lf 97318390276241) (lf 8265136760400524181660) (lf 3473719)) (node (lf 6375596059) (lf 35738356244535) (lf 16846282987) (lf 3424615))) (node (node (lf 1677795333) (lf 99517413531813) (lf 14832771277) (lf 2072701)) (node (lf 82814444134824463330082835) (lf 90673421184014633310388236) (lf 1794139) (lf 3227927)) (node (lf 10330573011789929414664) (lf 12550840499) (lf 12986944728738600452128) (lf 3260743)) (node (lf 35736342749209) (lf 106115691405495) (lf 8389500973) (lf 3252619))) (node (node (lf 42333143932933) (lf 100616656707747) (lf 6510223377) (lf 7986733119)) (node (lf 29138736029701) (lf 3154468903) (lf 68725718605909) (lf 3522845)) (node (lf 32437539397651) (lf 99517749035156) (lf 15772475619) (lf 3277139)) (node (lf 88521357631641) (lf 1441187619047604256) (lf 16040935654) (lf 3506559))) (node (node (lf 385055) (lf 1333091880732508196) (lf 51133264076869) (lf 3252619)) (node (lf 99516339658901) (lf 3288719401) (lf 139103322218715) (lf 3309867)) (node (lf 10478164982626875818004) (lf 100617260679318) (lf 1071984270166999238) (lf 3342687)) (node (lf 8264866511433774596240) (lf 46734412128261) (lf 1007715) (lf 1376296))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ac0c746778f8619dc00249cf85b217ba4e6c4a5094e11c429749cb863a0fa24e4c353138f222424249c58a32270e23584968eaf1d5c21149c1867e0d824dfc22f050d26f6124838292b3155c4ac89850ad526ee0a1870f06a526e628184d491cb0dfc1be82f111c926de30b8360936b0d7c30b849493671e142a14051804e01424d8c6030c0e191c4d7c7950ad526b627384849357180424249a986560d424d3c11b023221524d2c22f1229260e1fc898293470d544d0c6090909238e29084a88deb238c37a499f8c8622a42fa470b86420c640444315862a1c2c040499d8f2a15a247cc6410f2b23e43ca46c98d921f043c289778966263a474c4b312ed1b3647486cc933716c432146cf8f821b2234bc6970d9d1a8e35180809333155c2ba4997820e0d720d9c10d06b905ce0d981728d231a4437a496b8b8a25aa4cac26706f5217e308800b0182217c1bf82f106f917ae0e480dd09d2150c24285eb0c0a15aa42cc859050d1bce3e086f2932703744bb4991850e0f7c42cc8590de5263e22c8542931b04b41bf47538ea6108a4c5c1c707b5235e46b89789313050c446c6f50f661b2a3b2c88d0ec9261e2b889858f221bc24c1c5570ad1260609584a492ff0fe42b841af895e075409e40c7818e06ba4bec0e909d225e24bdc56f0c0a121a4bcc4ad07f2122a4bbc1c912e525d62588973808e050a4b8c31d05a525be095837c80df01bc0c5496d82920a323b9c25f06f51d563b9868388461a0c3aa496b80ee0b4a1d8c24f07620daa0d7c1af02e525a63c586cc87af04f41eb896790b21b22347c7110e261a3c34887cd0f2a259632385ff0ad5258e15682d092c30cb443e41f9867a0dfa0f3c1e703f1107e22c841e92bf04ac1bf495d8c3e09441b5495b8ad617fc321495984a209fa464c6030bfa2322431c32b10c522ce0ea88b30c85254e281895292af038c1ac49558186132c0b846b9815a0222077c00501de19dc3e186b892a711b424b4951824e02224a7c1b907b5222e1d583d88fab222c391474f8faa1f5c386459f8b3e186233cc6790e9e108a4a6c32d06a1252e2ab856a92931f1433d494788be17d24a2c6230c85250e196835710ea190a4a0c7c10f9924fe04a809307bd24f60d984cf0a5d19ae07184b106a6182424346698cd617dc334493b8c5e0e1a49cc5fd0c06199a49bc5ff0c0615bc428c85106a124d61178812904b07b40f788248ecf1f043b34933863a2482498c61d076a0db2497c463094524b6301864492571b74044892982ce0f2c1cb46dd854e1b72493c2f1052524962ea85ec919705a446547518ea2108a36ec3c907291a4e34986dc92470cf41ae492184720a3234cc6990e460e2248fc2a907352476080891b8a3211ac249468b8d161d5a477c3c111dd24360d38397073606ac4864919862e022248bc89b06b90de61e48378922b0cac1ab49138526083c14a4911877e0df2487c889090d24361768088921717542bb4909847a0d82483c23d06b51b663e586d8920b0f84481c8d306b1193e22284430c9d1cfe3d4873e9203188c2df864291ff13d447ec6290c8923ee2dc870785861c1c32148f98f661f3a47bc25f068e0dfa47ac7950d221c4c1ab48f386aa23c6428856e91df0f0c04448ed8f2a1ecc3b448eb84c60f141c048e98f161f42473c2e911cb06ac04448e38d221c4a36dc4e903061b6c34787110ece0d5c30484888dbf1a5c36f47078f9e1ecc38348e18636022246fc5f50ae21eb43c8c7cb0f21237611d835a8d870d041ad46878d0e1b0a46dc6bd11b31f1436847038f961c0a382c7110f821c1246bc543115b22b43b248d5868603cc1ae486d90da1e42469c8410e5d23463e286fa919f21b436c48cd867e0d6a465c46f01911e4e3e087928dd31ea437448c991460f62463c663118b227c3c048c3876a199a38cc7190fae1b12460c08108461a8c45fc7c50ea122f638c86990e5a0f6a45dc50d092522e631b88b78a32194a45ac50b092522ce43483e090c70eac43183d891631cd43c4c78b0f1122be29e87c98f9222b63e58782915711ac25248a990ce1eb2453c89f0f5522961a180fb06b9228e332888f911e1f52390c6970e4122860ad8388913f1f5c3ea479f8f3e1f043ed489d8c6e186244dc34311330d040064131835e031c09848978baa17ba44ac1c707c1224e3ed871d8f821c72448c1d507bd223e3eb872c8e2f1a5c38b470f8e1e22363e586c68f6f182c32287b711171f5c3e348898ed61c52443c4f50c89221610d829483f307e404448838d32118c440c7b70c1521fe08683608e831d04355c0810d161aaa43ec22706a121ee119835090f308541394877845e0d4243ac8450f991dae349876a90e70cb41a9487185a60b3c10882b690d70754435486f90d20f6a436c7cb0e5d21ae1ed864510d31cbc433c7cb0f9121963c7879b8fae1e6a431c36b0e5a21863eb871890bf003413780c106fd2176003885b8016091a42cc7c10e61215e0c1817f00ba057c0ae8855800a020433d87c50d4519fe002867d8cfe19f2429c56b10a31c4c427c7b30f29213619583528e6f1a5c39b484b8e5e21263e58764908f0014211867d0f7e1d4a422c68f0e21210e314864290831f2c387470b8d421f0c38541e383e6078c044483f8422003241ec5770c0e0daa41dc45709da150a41cc30907b1) (ReplayFast.packedGroup 6 0x16c51d822900c1016e182804103a6117c0a186cb0d52016c02b884680c324c408d8a3b0d5600f43ab845709ca01841ff86850879087618283330c5e297430e821d01960344070818f031201540ad8a630e361c941c6829d053e1a2433f86ee94c724c451d8135026e117c35046ef8e3e1c743ed86670a4614943ab868d08ae01040e986a8843b1eac3628305066618bc52e84af0c3a1bbc114821d14c6074c51d871d0fb6199c29b85f48ddf1bbc532c047050d28be27481c914ba12bc30e86c50f0228bc41d853d0a861c7429187db0cca1744292845f1181264e414866f1066264c403881314be1fc2531c143027a01044d340bf88ce046405f4a2f895e07245174a6188ce121252ec61d049e175c1b589739126199246cc8310fda20841cf88d901c6297246cc8210fda20c4530880711b225cc3f84a61906e204c410839f0fda20c452f8a330fe1297e4aa80f706ba0d8c0c786110592195207bc10901ee003252eca5510e5296e51e8a598e5e210443e4a5781c60d4a52ac8410e5e294e18783d894a308ac527c5b512fd29363a486ca94970d0c07b835c9493115c4604a4383aa0c3c5214a478b26250e00286ff054923661cf8a3d0e5a227c39188610e660e7c4a183330c3a18bc49886670232046c46c4a4582c6236c08f4a4387be1cc439a86cf0e8e1e24257804708b225d421084810a8523663178175060628fc0ad84c70316058c02a86d511b20e643ba804103a21aa422f8526930b011c187897f130a0a1a520c303147e0f640ad872f03161c0c02a82c2947f0c0c1ec83890e4a1cba450c8a1031128f618183d89367227c3324973896225ca4c9c1c909d212bc4d9899294770ed430e8333126228941b54a398ca6195c3198635146f17142154a35808e107a519c0dd038e262c518c7310d9e25d2517c0dd028604f401e8041144a26e2516c0470966107a512c24f1449287611584bd008e154450e82870df21f82515c4c70cf9215e19986c50d8e218439186d906d6250c0c1824b00b2215a514c29b10a9289e020803d06662184391836b1286289612589a69447169432b49b388b21b3c4d94a218bea1bcc3d747418e82103250fc3090be92876290861d0c5e199a50dc29d127525ce06e81c712e60e7c4018303008e0f844b3814292e70f6c39886cf12e51a9602c845b0d4928661158286937318741b549438666093c14d836b0bee0e1a3ebc06d05951f2e30784928f8b0d1411c825f06fe0dec09383c90112013c18f828c8f870efc1f3870b024e28623e0c31d07cd1efe154870108551ef6195877b06a61eee420871a8f7318ec26a416f8c7605bc29484d48f670d341a5800c8f630cbc198867e8f53112422284968797059c1e583928f4f0c6419087a08f4b148c3ab86830d621a242ad88808f4323bc044816707251e2e1a5839a8efb185c24b477b86560db23b7c32b06d51d8633f85bd0ea51d7e31489428ebb18d44dc472b85ea286a344c72b0d111bb639586ec8daf1cac36b469f8e561a7a040c77d010100163be80048ea31df43bd46818f521a02234c7bf08d11b9e3df86e68d7f1efc35f473d8f7e1cf239cc7c50ea119ee3e2867a8d3b1f1434e46958f861a520d2c7390349007e39c801e8df31ce437c47098e721c22370c7c10dc11a163e086848e8f1f043a346b78f961ada35ac7cb0d691c963e587248d5f1e2c35746ad8f161ab2352c78b0d491d2e3c5874a8d531ecc354475b8f661ec23acc7b30f411d263d987488b2f1f5c2cb44c98fae132205fc7d7017d182e3de860a8dc31eec30546b78f72182a2cbc7a50b2d1ad63d3859689931dbc26444698eba11a2359c76108d11ac63af8468887b1d6421e46af8eb610f20d2c6e1034902fe35a80be8d5b1adc05f409f8d5e027a354c6b1013d1a96359809e8d431ab404f40818d52020234ac6a101011a363528080803f1a5400f46858d1a007a002c68500091a0634080048d131a240024a1b8b3217822f5c4af0bd5218e30e886292570d1449546db81d21b6a4c9c4ad132528661a2837c937311b44dc49638b86258a36ec3450db924261a0890892630ccc49849558682241a43cc2eb10f106160c28954942f175450ac5570aed284e3608399873202024a4c11f000a252435e49df89ea277a45fc331065e08b433f4423884622fc3ba467b8cf60012025c04b0519284639287cb0fb1283e1fc841c8e531ce439447238fae1c8a473c0ad11cd2836303856a941704b41be4a098c0e0d52503c31f011122063eb8880940b0aa41ca47018c720e5237dc2ab043119f60b180050cfa1b4a368c2a50d17108c345870080071f1436886fb02c6000c1524a03825e0df24d0c9a106a52806224844b059d27fe32289fd90ea0d624fdc3450c720ab41ca49f982e20e5a4fbc3f90ad127d623e84828dc71b8c04041d981020764371c6a10f861b8a1e8c08501060f424efc0e913bd27ce31186448d4f00dc0a843998f521a9a1c9c3990c220e4a4f8c32b12b91bd61aa86f504fd11f6302847d0add27be09284a293db04ac25149eb84c60dea388c6230e2127a60da808893cf0f1c1e2808893cb0c8c47049e3809e02c24f0c6010905277e38883529283045425147118e22250432249dd822a148425149db84720aa416549d9855208624ebc16903112756196835693a7188c33349d180da)) (q (ReplayFast.packedGroup 6 0x14843334ab583aa0f6a559c3a514a52ac61de83bb0d452abe3d88752955b08842b549bd873a26f2555c67f14d92aa60e68542954f073c1ed401184fe00441424109821200322e9c67b0cfe1a8c2e98752954b136429e442f886210bc2454aa388ae139429d4aa1890a10d42434a9f8cf61b9254eca950a4d2a6e0df83a307b52a6617e83a107b12a5623284c10909216e31781a110b52a260cb81990ccd077637181dc950318bc292885a94ff08842ad847d1101297e31783b71483175c3324a3f90be15c41fe873880b7016c3ff4a318b9e1602374c24506c50e7e317861d073e0ccc1ed872d10c21c8c44f893106d624ec1c48a230cce199408c811b05ca082c263816304b61ba436a4a278b661d4a511c3a51325235e31788808ddb08cc1ab405b80b620da2f5c45911ad11461ec87310d9e1bcc02384b1146104de1968a5680df1b9c12e405b80b62084037813685c7186c41a4137826e1fb441882e308a114de2ea861b0cc51146409832d1472201c52b822715010b8e1828228826f20c43f6881f1026038c35488290cde20cc19686ed0c6618d4325842b085a12bc40980e3126a0d5438a871312d21dac3c4884f026e25ec29b885f07e61d5c171830505fe17ac403821d0d561fc403b81c1089e11442a042e386aa1c544b481370e261d6c386889f0c221bd412482e3027a04541bf485f8b4e15642b5453788ca136424242e383821aac17185d70be614dc33446f78ba2169c2f746ed90621fb4257862f10260cb407186550b4a24d41aa870d0e2a1c4c44f89690ed6213c09b897b0ad60ff42fc86050aae15642ad848509b21d5c37686f705fe0874355885b8772199a37bc3550e261d6c2f786f505ca0972354c30f0d5101c61d28a3280df208403886530c6618d42158621103e0cf432b8a390b4a201c37b882906ba0d6c017824700de002c08846f784560c141d28a95147a1cbc39887030f221bcc16182bd0ae215ac13f829d0536005c303825d148228fc3728a890fe101c640f833d10421fb44188a27105219bc1ae835b1066086c017862f095e01c4403830510b618cc31a842b00de1fc408881c909d203041bf8249008e116414085430f121bda037c33d01ee083c1bd837f13ce031c037485b867a0d6c1ae8655005e217c42d811090bf169410d833d01ee084c107861906f60dfc1ce872b093a161441a83ff0aae288c3ec40718cde20cc257833d06ba0d6c017895514be00343f880c1039213a453f86330c6a192c42f837f06fa10ac13683e313ce01c44384a7f867a0d741ad802f12aa003406180c5043620cc32a85a50b86171421584d50a4214f43c186190f2215542b54a278fda2084418830f144e201c54785b504561cbc39887330e6a1c0c3c886f30eb60b0c15e856b0ae209fc2fa843301220a7414d86070c0a155c200825d0dca1bac34e867b010201940668a7e944f0c3c3f6883114be289c3f84a97810e020c1934a95874a17544c98a93914e17ba517c1c7145d0b0614b82c09523234c1a84a8f874a28f2546c3a513152a2e1878a649513057c33d4a8787e20fac1e3870a94fb038c1178a7d06b12a161ce89929507092408a838295031c4c3488a6494ff057c08b86ac94fb1c54389876b109e12c402f4a7b81c629e643988410e5e29de1d283da94eb1c4c427897e94e70e9443981d511a60f6a538c3550e2a1c4c3b5884f00bd29be3ac871294db0eb41d7868c931326244df46a98d5221ca535c7910e8929a63cc856e94cf07541f04a63845615aa518c33d050e0a1410d824906be0dfc0658115027d28be06e8974944f071c06e8a3107c1288e3c8856a943b12bc06e84e90909264e31783fe92c30cf41ad42f38afe160c17985e091bf035c07588468db70c3c36d48d9860a16d422c88de912f0fe42b7485789061bfe34486ef89b213943ab46db929a1aa6420872f074a0f62342c62f074a16ee1ec888f07fd16ae29084510aa1154e3c887ad112d114e22d8453043910ee205841687ff186c2ea866480b7016c41b40618e8e1eba02fc3f912f5016e41088d9076a017c41887ed1472201c182805b1066194c32b86330c6a10ac2208a1d0aa5016e11480610fe2288c02d42299472201a02fc7ed106220a4199866f1066187431784af14ba08a4071805f00c225843f8870d0e2a016c44f89690b5616ec33381370439017e07183330c5e2974257861d0d0a2184391889f12621dbc33386650232092c29185d100be010418881d308be04dc37786c70d962104354835508760054423405f8a4618743b7824b1262046c08c862f066628ec10e86a1045a017c1ff81c90db51bbe188845f026e1b2c3ad85f48d4302041cc86ff0daa0a940b1838c8d0b038c1a783330e1a24d41aa422990621fb4414866f106612bc317861d13260c1403087f100b616942d585bb0caa183c1148861113e24c433381150a4212f425142298d8a1d0c114804103a6117c09b86a1019601540c74229866618bc52e861d043a199c3f0872112ba24c451d811b007a1d0420f421d8a46149446041378082074c0a14061895e18bc30e833301ba07242748a2f10ae04f4513814280b70c14199862f14ba12bc30e821d10c2227c498836b0cce199408c824b0a46174402d80cb01c204d409b818f14761a2402a845f0eae1aa427287870a85016e4988119095e) (q (ReplayFast.packedGroup 6 0x1f344804bf78b3a0ad25fac5b112952fce30e8ab10d4614943334b49969214f25f8c61b142d2fb630d8bec97df1b3409d4bed8baa1f1c3cd8a1487ab075c1ea838704120b5c42a4beb83aa2f525f4c0df007e050a150c75305421a3245ac4b511692f9e1a38be584d60dfa5f1c1530046055a503c2e9140d22be31184ef115d167e2cf85e0931b0d244c64be187f217cc3d688490f2225ea5efc0db06a52f7619f839697b722b429d4bd988d612d42858b1a97af069c35c4bd5808e12cc0a14bd385da0bc410c447588ea030c26a4bd1845e0cc406783549577121c30285688acf159c55d8465090d2f3e26e85230a791ac63a986b10c562202572c55915c92f36191831b13ce02245e5c12707012f2609584b711552e7e2718b9e978f1374291853a9413124424983f3019628242b74bc582b206a40aa48f18a16124c24880cb07e623c41ac42db85b6150c29e809d03461a325e1c225046e1ec433d8bc181a60d4a5dfc2250cfd2ef61178570977707c45dd4bb78a0e2eda5ddc1e101112ee604a80970be92ede28d842a976b1c5c5c74bb390ce139c4f949c789ce12bc4e34bb18f8e25125d7c75b0d952eb6127824b10a92e561a98b950c89231633388c50a792eae2d68221108d224e332889306e12ea608688ba95272a4c3324ba789be2302030c5f500c210825d2c3ff0baa2a4a4b9c2770fa6191213bc32b0e6e1c5c390827707b115fe30e85830afe09242e789730edd2e8e43386f094d729ac20b4ba18c9218144ce4b9f8c4e19125cec6450c8610e426d875284ef0dac13b8350973721242414b99845e0fe449b8a7e972f188c2d8830f0c8621a44454b67861a2d9a5cac0cb09ae124a5c9c35906a22e4606f87b0971f1a8c346867b0f62033c1a94a0d941a0d425c6c5b116a92dbe0f881e113ce2dba4e3c0e3138e1f4c3e687170ece26824e3c0e3125a191452b8601138d2e2e3c987cd12892e261178571126e2c325c3c22f04fd2e161f984969707175c2e888c0917f0d6445f8352915f22bc3224b81913e274a4b3c3db12ce05025bfc45912492df62d6894495f32be42104b7b884a109c2b0863d0c312d265a4878296f316c44cf4b778f2a260a3e4c6410f9214ea4ccc61b0baa26625bac5b112892dce27789f296e325141d5886e96df1c2c1f44b5196a22ad24e6c5e9149218ac33244a7894e12944e68617036e280a34ac6950d3601925b6c4590a8122b6456848296c318ac5b04b6b8b4e17b25b4c3ad06020f7a513c5a7144d2d9e0eb83e096cb11ac2484b638baa0ffc334862b04392d8631688c096bf08743a083f7082d2d762af861896b7041424a802702a92d6631686629493117c5244885910a15ba5abc0db11d12d56117894a91bf136427288de916322c41ef4b5388b217ca5a8c8d306a52d3e39a8b4b8f1211645a54877865621da5a6ca3910052d2e2568542969321242424b478f261ebc4924af3911225e2470cb4715e6279c0f088e107d12d1e0f88b4586460fc25a1c7990df229925a0c8810e192cfe187888a967b072409e4b23861e1754591485990b20f8259dc61709250ea61d48b3983860f6a59bc88906a52cd61ad880c96670c242dc83dd10d2190a596c2eb16592cc611b8354940b0d2c5024b2f869a05a41cb4b2b8c3a03a45954b2d842a0ad2595c3ab0f792ca619583ab06d92c9e11f88cc964b08fc4b04b238c3609441d583df0aee1d643994b21867a0dea488c34512212c7e48783548d3b1e6c485419d82fe060c0ce80670d3a1a8a58ec71512d21e2409e89dd0a7917ae27481c901ba12bc2f54b1b8922124c58cc031080d00f601e80d9028525464f3837b06fa09b44a84aeb8b5e2baa58bc3470692003258ac335066e19ea312c6410c4a189c3ab4b138cc6229c2f64af78c462bda588c945115217ba587c6cf0f092c1e58385bf161b213c3e78642961716c4117864310ea0d42584c3f5118129fe25684e70c8a1f343c987670f8e0fe44bc8b0515fe120c2de85ad0c1217ec233847d0eae29fc1188688960f16fc5314765890e1d9409f4b0587f22c0e2b4860509052c061c480bb0daf0e1c1c4859102c61b5c3ab4aff88ca137c57ecaef0c89231e2dc8305133d1fbe463853a821304243f74afb867a0d7a57cc7490ed12256187889495ef12bc2d8804707f2139c22c864108422bd63a387cc95e7279c1f54af18ece1e4c2b88569043618141b180cb090d21ae273886a92bb0ccc1da895d1126264a577c7cd0ece120a459c30311652bb6233848695d7156453143a3832a068429e41938746064c1ed433b8676119c35b4ae985ca0b7413f419383260e22573c5590ad10ec619983b087670ccc08d83b295cb1d4c2ad867e94831ce45588a4111812b8e17e83ad07b12b8646886a295bf1584135858095bb1e444248401046225ea56ac33315a92b6e1a1800c95b30c344604ad7876a199256ac3b507190e2e1c58387033a058a569c46509052b4618681d107c12b3e2e88664959b0f9c501870a89f31d5427c4acb83360e22564c4f10b6e1902563c09b0be92ab62ad8aac944b0dac512836c958b07443464a8395060502561c03d04620a1a560c287040e0a1255fc25d05092a0e541828487670ecc1b64a3f90be28fc2d98738957b03444234abb8b66169c2b387570d12119c0688486957317bc2e785a2956f) (ReplayFast.packedGroup 6 0x8e411e820f140e0d2c31b839507360ba40d88b9b10161fdc41183cf12be1f9e53e87e6973718dc32a82a919060b3c3d3863705a208e41a5839505d20e6c0d8839d05f208f4109820f0436281c00487b3040a135c289851b0856162c2d185cf079e1864231895f17361f8c3f987f90ff612b422c80e317c12e6e5cd87e5101a290c4074b9b8fd632043f484ad16a60fe45cd87ac99032244396872f0e621ccc44f88410de61d6c3348bd1158617bc29185b3108d1fae4168a7d0fd531f606b867a98f7038c3f6406f80de29b2503cc81106e0aa46418c9b059e16941a58c7d140e27642b08c7b0432086c64287ff073a204c64e8829077e23bc40f808b03e2188c30e832b14ba327c38d87d90ede1dec3338665034217441cc86ab0ef2328432087d30f9a1c5c3c989a5177a006c05a8bac99430684260875709d6149a64fc84110ce269432080cb09ae063a64dc34b0552281c2b08c7b0432086c642839d13b21ffc64087a7193620a464c8c9d94a61cbc3c8886712b5326e640883698f732141ce8a0713b2320c3ff834b18fa0aa4107826b05960be43d38813103e31ec4144c85940e276464187ff069631f400487b3055228143df860f190a083c13582cb05a20be43d480cb1026092449a881f06561bd2642cc81106e0d2c63e8813140a188450389d90ffe0d2c1bd8b0b0656207a641c0090f6601dc64187be93b309844ec4a07855200243d98a070f7e0e4c03b8167190a24643ff4c9785f232562ea8c049233276c18f891899270b3c16585a5043615aa642c835069631f449a8c81180620da503cc8319020aa464a8a07055232043d38672940f320c45c8c97190a06c46498a0713b5324e1a58c7d192624d43ff4c998b6220da649c8b91925325e1548c8311ce3256165821b19270e7441b883517eb188c1ff87d90f222fd2648c811134a2072647cba50ff93236529872d1917227c644c62307fd192632487d30e2e26c41a84c87861e1fca510ca6508b22882642c2a900121ecc0c5878b0a2e10aa641c2a900121ecc1a5807700da10ac47785630f1618e40d8892b079e2f4c17a82c90b45320600487b30c6e146432a8c7f8b8a170c2154c7d847a21fa400c80118061ff2415c2e91055261e154834b17a60b2c415c7a7079d1e862d8857084d31f9c41587f70b62261c5324215841e085413487d70f4131ee1ec88d310ed31e632884490ca531de1da89b8925b2104433892d06a531d619f835c923f03943d847b382d618ec3d9891e8acf038c598856706a92b760708adc98e703445304c7186220bfc10e45e58c5a148c33185e50a7531be372825c916b0fe445a4c6d86c60d6c1a0810897f321145fc4c6b82d6062a634c32d0dd9319e2df822b0e0d1a660ad869898cb1be41434c639092268a3c5c6390f15318631d816b072d1c062ce870080d307c4034818e93d30fc41f582e9015227a24f7c47313dd317e07981ef13ad317605a812098b70e64360812098b32ad45c0cb810e59315e38b8b9298ab0c3c5334c138c462df44a286450b7a136c4604b919082219c1ac835117222e72594c1b506f6086417683cc8dc708b410f867e83b71b8c0ed47198e320db24ecc34b0ac208e44ec4aff9826124a57cc61d165128c61248a30948306dc29748d98c3a290245ac22b11b11a962568af8817f034405f45cd88d622d22e4c5c9084e173202dc27500b507360e686a48f7f0d2c3df46278c4e2bfa05fc337017d30d618f8c3482df11cc0b7490d810624321d0c3d907c20e84629c1d70d19314610a826e989f045401b80cb02a93136440878e9897040c121835e989329340a04c47855a0e6a622c5c30ca122f645e876e98870fec11b856e80a7054c0aa80a700a531062d88b8896bf11ac418474d87820e6c10882b482770cf41ae837f019604ea025c323009515b62da82330a4a148c22c84b3065a310462185ed0bea175c1858b5f043a1d143a683f70f22156c2b64c438f6a1eb438b879106ae15ac2b880cf0ab6306a620c62f0b6a17442ac885f053e165e2cb878e8e9b16d4119874d0e8a1c5c3c8835710be15c40678c1a987f042c006459f84ce0d1c3b98561078a11ac2cf8584987b038c61dc3f9090d30e61df834506f530de18e898d07020dfc4f38347001a30d6120804a851f30341478239001930ce1df83ea9863116425986230b6219043e487cd0f9e1f4429287470eb61e242f685430ba2175c0e98b5e8277045409d4567844a159a5a3c5b5168e309a617c9e714060222616c34504c60f241bd4c2b8f122db2614c6170941309e11985b51295309614f8596984706c41e64c2188e604b4254445b88b6075c2a14c1f82d206325cecb7d1739307622d842098370fdc1fd8846836b0dfc0da837a95f30fe422c8af912f13066013828c982f16d411988f512952c0e32387cd0ece1e4c58149b788de26dc60ac23b04860032609c5170a0a10aa608c4030069303e24a84930886101a606c28f004a0a4a3b9c3470ee5302e036818a9813186c2ea85b1174a17bc1ce87ab06f61e6c1248a14915316c427385ef11521902603c61b075a17743324b49839e13a45a44ba58c4616c45d24adb86c60d7411d824315b523761a088dc980b16c45884bdd8c6e2f72601c5b117162fd2600cbbb07cd2ffe1f382f717752ff61da899297f7124c07d800c97f3)))) (q (q (ReplayFast.packedGroup 6 0xaa400d823d05961e9c1a582a900121ecc2158563003608f410c87bf19060b2c17c878b02ce0d9c5cd8987069609ac60488268037320c154836700361cae10d82cb0f4e08bc405401b86ce00243d987bf073a2e6c00d880b05aa1ab65fa8826803700243d985a519060aa43df839d1736281c3d380b1077e006c477464997ea207200dc1f10116006c4a586258ae20fe4417401b8f1e227c00d8c891021006e3cc87170f1e322c40e8c910c46006a1b3c0090f6610ac64182a90f16059c48c87bf0ac62e6c1b3859705460b543f9823d130d165e31f85970bdf086c4004597873a0aa4165836985f2323a1b3cb9b00121ecc21585a519060aa43c5816712321efc1ce856306960d9c1b4821917a609c44b08c9d08f332341b8c22f10210da600487b3173616943df839d043632721b3c0090f661efc1ce8010858f08c420087a0842b0dc42fe8368802302c44ec856119060aa41a58011042a0b2c10c82e7064d004600487b30552320c5038b9b05aa0a8c058834b010a020c1e78a050f7e18842168367011615840058175058e0864124801118da2022220c7371121106e02384b1050a223409f40118b620c3c008871b0e3e218438e88670eb61cb43ed86410bde0f7c37b861d0bae199c54484c11181004659a861d0b620dac1b8830f1526175c20d8b830d461aac26f8b150c4a2e8c008441b832a06845c083de85ab0b541178a0717360a8c16a82690b4a10263248b89072221dc1ac848110310e463898845109e1f344ad426999060aa4168820f04d10d9e1658215841e085216ac0b113b20a8c5cd87f70fea08142d8832b0c460eac30e8b71128a1f1c3e98861113e1cdc38b8af906d6199454483d9109a0d4405a82e50626006442a42a385520b541a5856104d608641638a07043627645cd826905450bde31188a314a50a8e2d882a285ab2e6c5038c8313b20aa41a5856104d6086410d823d059e169420482a38ff22e2c4bf421581621f9a08ec26b06f502c65038c83055200243d9800b0f4e0b2c11e82a301620efc3e187bf022628040c740b193b21ffc10a82a91906281c5cd87a7059608f405886230a620a8c10d82cf0b4a204c102881f122a0cac418870d0e2a1c4c422861d113e1a4442787cd1592217c3d0864108f2100426b84df031628fc3ab815b0eea1a24356811d11b2149c18889d306ce2e1a10ac2a9190600243d98a07173627643d382cb047a188c15180cb031e28043df88ef01161ffc1ce80cb031e135c165821b059e169410a880d0c821f343c9897e842b207c00dc32b0196063c26b82cb04360b3c2d28641193e1f3438d87d90f261e84649801b0bf232141b680b50cce06845d640b19736188c1518a070012002c1548c830f4e0b2c11e87b3173618fc16a818f02261f0c065818b0696276410d82cf0b4a08542b0841b08820f9c1ce88ef0e560e4405882f70c32118c3f485970fc61fea3f4c80d1032217c2ac832b0c3a31322cbc4e70c821f343b384ad1359106e1518a070012002c1548c830f4e0b2c11e87b3173618fc16a818f02261f0c4ec821b059e169410a856108561efc2c58599073a23bc17b846101610bde06580370b0a102c17b841b0ff21fec27386a488371f8c2cb841a8fc7203c4168a751035106e3ec87450fc617a420f841b095a20641fb861d18e2199a3f1c6f1050d0bde17b85970f5a1bf622c85ec8b2f219c32084e7101a1fe43c88c9f0f420fe440c42f7901e1fec40d8c9f0c3a1f6433242d594021472151c0090f660aa43d389d919060b2c11e8a07042a2e6c1c28205037207d40f68bbb05aa0f0417b8a050f7e173c310842d0546203c3f587fa85470b2c10d82cf0b4a0a8c3fc87f3104a1f8a151c2cb04360b3c2d282b905461fa427388a90c821f1c3e6889f0f26217c6498c710bf2198a151c2a315ee2032151c9a309b62ae406f80cf0d1219fc3ab86fd10be15641518596957311645ea8baf0bd9268e2b98c30904b038c27384af0c821f4c3e687170ece268a411c70f02791f9e6418a071736086c11e823904d20b1c20485a5104a208c3f348259016203464388090c4618741d5897f15261e3c3cc87930bae174444f87370df21f344e983df050e190456481990982024c46048238fca208c40b862312fe1e643c987170f9a269432080cb09ae139c412818e881316941a58c390812257c3f3c7e50fce208a3f2c2a9193a0e7450286210c862c2c3e686070f26324a204c80b101a25fc3cc86f91516257c3f24269940e00243d982a9190608f411c821304362e6c16782f90f4e3104134862319420ba419380af101a16c4004840912fe10ac3c986390f5e2ae2650c34b06f509a6154821b059e16c417c82390c7e0d2c4af8269193a0e7450286210c862c2c47cc7cd0c0e1e4c2b5426990460fe4134482b8552320c16780090f6620ac3df444f90560e52204c80d0b621024227897f09ae23e2620c23d0552320c16787a704722a5c17c8a0700121ecc10d8b9b10561efc31185b1085a3104405880d10120eac30e897f15261e3c3cc8793113e1cdc37c87cd13a60f7c1438641033213040498b8298832c2c195881907f231025cdc0090f662e6c63f883696ab154c5aa4a7594ea269264dc4490315321630385f906d52e6e5cd88369903218444f8af917c327743334b9b8552320c16787a705a2) (ReplayFast.packedGroup 6 0x131606580db11761fc2218c837108a1f340b142f380d220dc419843110421314414861d103e0bcc3ff856d0fa61c5c43980db0fe219c4470456d82c620da147c28f100d13162fb85fd03aa29cc1d28a7701be033c396872f0e462104433838707120d444f989450412164426287608863187440f861b106a0bcc3ff826700d220dc419834518720dec414839d156a1cbc433816399322512034c5fb00d212c43fc40698c3a207c30d883505e61ffc13385f910622d7c03484b50a161244018898d001a0d1c2b086190c6e1fdc3378b29043623c2034c61b0c3a18fc4188b5f103e20d417987ff04ce20cc415898d086220840b188290ada032c06d87f10a8227140348611068e22dc0068033004e21a4146456d8c7e20cc5af84311042058c414861d103e186c41a82f30ffe099c4c6882b106217e42fe83530e2a1c4c4b48789109e15b40e487f10a8201a430883470caa00342d2810b0ad20fcc4e2406984ce26341bf837b0936279c2cf800d021601a22b6c4b3106a099c09e8b6d022a15b461b880682c712cc2fb85fd03aa0e940b18a728863187440f861b106a0bcc3ff8267131a17f41a28637187206d41bd861910520e742b081d5001a30d4403823315220f6a0b1ca7701be036c067872d0e5e1cd439188410f120e1c1c4894d04121fd433b8681098a1dc436a84fb02c61494218482b9066186c30e883116be207c41a82f30ffe099c4168821106220ac539882905e61ffc2598b5f0bfa22340e483530e2a25a43c4813d13ba2db2446c8310c7e150424888190062101c10d8233088a111c4b8880680631244018849290d327941f1882f825e0e02416c3450c6e18642af8561104e12442498031001a101c0968425094629041c1482b8196036c48d87f08c9f0d1431b86190abe193c413c5030a2a10aa327c4910926193c58c4825909e15a2405c8450f9a2dd23fcc5fd0e1f1fe461e44cd899a1862179c5f70bfa2c2c1a78935101611dc2fe8825096a20cc179854101b61c3c47442f38c36202c41284b51066116425582750b12011c41b834f126a11dc5af88350bf217f4413856f0ad60fcc2d284970caa032c306863306aa0bcc38a840b0e9628d2413c5fd0f321e5c38b874b06aa108406583f3138520964058837069e24d423b8b5f0bfa206426b85410a16036c41983550966072458e48198bf217f42488819092520762fe87118e220d4240cc0cb07e623ca40bc6330c6a10aa408c5f90b6a298a407ca390a1e13fc215880d8c663112405ca7d1061200605d816311b604823fec5fd06a6032c24947fb956620823fcc76d0e2e295a3fbcbd9088a195a3fac1d50bee17f453c83a514ee033c39687350e461e241c4853d098e1a0429286d502c51c3e38783548a8320c43f88519106d10c629e84310a811fce31b86548fd70d141bf444f8bda113c3d647e9868a0e523f3c6e714d91f9607488728fc70d144b747bf83ae1ece18983e08f4f117c554478b8066101a3a6c0cf01be1a22395c9af128917be18485ee8e0b10c446046fd8e9a0e5a356c251142d1a7648f83588d0b03fc491464988de0032312c30f0d0917be2dc8b108bc70fe457e45df919229641ec44c18c461eac3d6889f10ce198c26086448b2f19ec2eb8c6e8053090401482d28ac7095433d4553847e0d8a23cc33318ed113e3c8898287970cac1d589b886e31c1415e436f91160da6434894486cf0cdc08c836e84e3141c215426988b22d1a0dac1b5185a0222058c97f0f261ebc37e401b87b221a44804011869600244ec82d50022241c3f9401180120b5415180b104d2006c40480111015006e1a5890680230eac008400984e20da45cd82a904e2320c004837100360e74502862107260d2c1e5844f08920d9c16843cb8552320c5cd8271079624641b88935192e1ff2227c2f9089e0e7423c818f01960d6442287cd133511e65eb82e706f5113e40885b10aa6252a1b8c2a9190609c400d839d06960b2c1b3c20f06f5006e64182a904e20f2c48c8009084e2e6c2ef836700360da611e8960803718fc1b4880106e2169416782f900362e94413436984360b2c1b484790e550dc631f8801193a1ab21b3c3bf06e109c600484271736281c1548c8304e21e9c4ed82cf059628042d2821b047a177c1b8839d11de07c40c780cb0c920d9c22788110baa252c30f862313661e3a227c9a50e1a1c4c430884f13e218921b8c2a919061e9c165820f17fd0d9e3fc87fd0fea1fcc311861b0aae252c195878f0f321e4c44087170f9a190423d891484e300245cd82a9190609c41b3837111ce113c11c891905a2059c64d444f86ce320c5cd82710b2d1026469884c86e3276c2cb436784e22e6c31f82a919060e4c0b389190fee1fd41d583690bde0b2a138c2750552320c1a58367047a0b2c54b827104321834227427185ce09c21b3cb9b0552320c1b3872b06e20c3c117880907562e921b3c2a919062e6c1b382cf0b4a102418787e50f15102641388171296155c128861f0d3a1e3a1b3cb9b140e0be43c585b10811006e2d88c9c801300243d982a9190610ac3df85630c72006c16785a305d20d9c2f1478b902220242d8895886cf006c15480090f6610ac3c58167054620aa00dcc83055200243d9842b0f16059c48c87bf073a2e6c1b3801b0fee1e9c05882cb0ffa086c5fa401b9906)) (q (ReplayFast.packedGroup 6 0x1e542b840b3816620a425b8813103a1fc4419883109d2073c255897d0ece1e144c7481d906220cc13384ab025605dc1bf89110c2a2c5c1a3804d103a053c1fc81df11ce1164044828d05ea086c1208585100e102c5358a4e9243234c4a6491f845e253247fc14b11fd22e633a88b8920f089c48348cb868a048c4654907960e16fc30387f6816704ac25b88330ffe20c40598907122303c407e8b17122123b611388ec8167204c3ff80b3106612dc4188b99106d02e631184e70c8a1f4c38b87c7113e0d441ac80b9065e03ac33d867f0d4629b429289d29237035c1ea40b3902620a43ff8833096e20c40598329162e0d1441089190fe2073c0748a78923320a41d288130c5e246410d802b06a21c3442287230e620e241ed815b0372061a48cc829102624d41d2894d11da1c3442288070e461cc4039893b07b20a5c17c82ca91db25344698a8e8a37063c01a851b08090de613683788167204c41487ff096e20c4419812b11da02cc23980c902b624644108169120d2466317832d074a0e2439387230e4a211439687d906a22b8c1ed8a810dc6314a476c7ff025623b4488cbe5001923b641984b7106223b4483c7f111e3204c074893511e225f2476c907100e04ac03988ec920f20cc25b88b5106123fe0f588e491e31db438b835891db23b40c789d111c923b65db86331097170c33a86508b2b086c2ca87f1039e25f442583da8b2b0fe449b82b9040a05d416a8821065a253438687150e262114391889f0ed6213c3988389032624ec333805f0ade2b8c1ed84c7016e16540eb86a091c311cc09680c9127a308246dcacb160122de1af8243181d10c61a48473025a10c4064453f91ba0d7404a835a8a3b18cc5ae443b8ac210ea07dc0fb021e0032253c16901910b8e09584b716b60032140c0e91691012607e804903d605420bbc267070101a603482e28153099c5e64095805e0032034c4a700d21fb404a85fb0bfa187440f812b0a3a2a1c4038233050212ac25c84b7106620c41fc817713ce02a458f42818466025403487ed0c3a207c4158821025614742fc85fd116e055c5f18153073a279c01b804f162e032c3ff837f06ae092438687130e461a44427856b12760aec140451d83ee279c28e88b68153032c0a780a907e1129e25382e28a3b07dc0f2814b011209b41c044cd962e0474006444388861472253c0690fda02542fd85fd0c3a207c095882b1042129c25c81fb0cde22dc0a9815717c620dc1ce89e701962c5c045804f06fe1ffc135800d01ea03c441887f111fe13d43e387d30f9a1c8c38b8767127627542448209045a0fd415044a780d21fb425384b7106212ac419809508b201a43f6861d103e04ac1a785f907f205dc1f284cd0f2e15a42b785b5126a201c3ff8267186d13362fd874b0ed6108424380370196053a0bbc0690fda187440f812b012a0d3c1be8381162e099c3ff89350a7e1e5c3b5817712fa13340f6c1ed0fe1133626b84e90fe203f40c78021029d129e04a80690fda187440f812b094e22dc1e383e517c62c5c1bf857d04d6003423984a3099a14ba45bc37d07022c5c1368be3114707dc0f28088912f009c607482b82562442094c15302b204a40278088874f0e9c18083d8903b07ac0a7881981fa17de078800c854317dc2fe8389070e057c0b0815d0cfe0a823fec56911da12223dfc37f0702197458b46ff986a0c7c490800c8b07139c4188b5f096e193a21dc26b0b050f560e183d4812b025430e881e82ef17ec1fc84ad0905025603481770fda186c41a826702560dfc3f583810c2a185c58b8821009a197425584b7106202541e6c4b9106502561fc839d0bf6116404a821b051a0ba447383cd029e06dc06584a9090e102c3b48749082d025622c83f90bf202542b785cf0f2e16143a5843a8cbb01345f1815511ce00bc146409588b20fe42fc85f70bfa02c42b785b30b4e1e3c3cb87930e46227c3a587af070e19a421085f305ae025410e417780d20d3c2fe87ed0ffe05dc25c865d106e24d440e835109ae1c4c427853f106211ac40c427d87b226f413e465d869e17f449a83510e26213c41588310a7f17e444b417790521ffc0bb853f106d196e1d288208c9f135c27784930b2304043f8453f906601a43f68591096e20c45d9853e8b2320cc29f886713e6139c4188b5f0b2114fe187872f0f5a228a0bbc8290cea1ffc187883300d21fb42fe8177095612dc41884590a7e1efa0bbc30f106617f422c817710621efc256853f8eb62d4c32d865d0ba2294c397873510821e241a883530a7608b410f80d70dfd05de22c863f00d21fb4095861b106a17dc2fe847708d6193c25188210a420e94559872d0e5e1cd439188410f120e243fe835309ae15040bb853e8feb0fe44ce87f491532bbc4f948a396a6197452948918256103c25347bf8bfa1ccc3898a530f7e0d4c1a88a6d01ae1b8a446cb1714160032434c0f9187d20060cd880090a7099c6068b169057142c23584b51031100e28b84028ff3194c63c850308551fde1c883508feb17dc4cd477196de2a1a2cfc0cb07e6167a387c30914cd19de2588c3c8b3f135c24c45918bee17f44208867172915b63a38416898b214c1a84431927a128a201c10b08061262179cc35001901a62fd85fd00d212c4387406985e620c45af84b5098a01a42fe843106a5) (q (ReplayFast.packedGroup 6 0x20a432e87fe91ff03a4426486f90de27ca32ec65d0fe220c447883ab095622c2478c009103d23b628c81b311cf18444c7465d896e1972470c637131d00b6016840691230c0c00d465d90661ffc32e8828894f0d34253465d8012197444880ff06c623841ae44a7824a129a470c83111360914465c8b5100d22464488828909718dc4c7884b176d224641884ab0012204c40f847d10af20dc31184e712e514e620e841704f214e41ef447d9026002440f8133126a0fe402f871b0f061dec3b7824b11221c54389876b109e25ec2b7847d01ae03ac2ac8856912325344d2882101ae03ac31b8681131e1b0426b83a3023d21f63118ac917051aee1a684a6835706ac1e740ed87f221244c389790906088411884670d021aec076482d82d62802412c09b03b5205619f889c889b1da42ff882480f7063c32a844d00f5146e039851a8fa3004400647cb880215ba221c073031e061c01a84cb08851aa6292852307f21e442b789870bfe156427285350cca1ce41ef8ae9061a1a8a353c3ab074a205232ec3ab103d129e23984a68cb3303c01984948c2708cc1ac4595809a041c1af823b0c92303a024c10706be312c11d800c80130024024887d04ce04ac4c6817711ee197400645838ca619443808bb6898b04140064431929a1c3442287230e62281a1e4c4f503be0de63e989f285470cb41e442818c0617fc262427d88da2c6a10cc60f0c722bfa08ec1010d4d012641988291122002441a804901730cf4095815517ce03ca024c891106a1ffc0048813017211dc02487f1039e086441b811d104218bc1d28a770e5a227c3338b5f0a4227b210ccb730fa6077e39b871711c104761a2847716be04ac455889d0afa20b2024c477102600240ba804910420e9432c8837025611ac251852113a61f64433811c809320d400488b9106e0404465834502560124403827d0fa604762c189f281731ffc4098831023a20dc27389f30fa61f4439b87170f122b8c4ce84ad08b602e4351868d043e08b43d88c7d06a501261a2801106f20124006411d8ffe204c448883504321fc40ef80cb01fa03c458b800d023a0e74135880705461aa4410426b844e240c51e421991e220c20efc8310ffe204c448883500121f2c410862f074a0cb44768281100e1f8409584310cce077c29084a30c26185c2388919095a00342ca826b18fe086432a82ab176d077e30786330c6a128c49e852f03be2edc0c4427d8df21cdc13e404980e6012404481671469238647088e593460cc45e048e195c626bc1ed89b307c122462b9887d801222423e5c009068a0556095815502a6029c47246a78a321f2c32a46599062189648e87f084fb0c0c11389c504fa06e43534433925e1212140c32d0e6e1c5c394891b07b507e62918aa483d71b843934147924229da004c009106502ce0f582808013051c19e800912b6051c00480b3081e0cf447b80f303f225620a3c14710510a060ef8088828f051c47341eb809e07ac0a741f9869223820a3c12b0166103c00484ab028e07e430b83450952148440987f110420e9414041f9816600240a381f9019604ac20784ab06fa0dfc1ce8249102620d43f881cf09d20a0429084a908c612143b1876d0ece1e6c44f86df0f0a060c2a1845b086507e60598009028e04ac20784ab0c4a185c1a48347068a12a429081f909d21fc2312c0b30012051c095840f09560df41bf88e1073a092412f8813106a00343f8804d039e13a4074814f11ca022c14085210952118c24287630eda1d9c3cd889f0dbe1e140c18543086710cc3128665180e176410e46258bfe19642bb428189d2073c46286010501051e095814701e203f458b837f04be00320a3c12b081e12ac0a3861706920d1c1a284a90a420034410804d0c5e0e940a78667037230ac3ef41f9801a2084026862f074a053c0dc88c4828f04ac1bf88ff11c2097c0a7804d00190026004833d06ba0d6c0a381f9041e270a004c829001220ca1e4cb411299002640980b30012239c25588350ffe20dc31184e713e61f1c3e987cd0fa2227c39b87670f12301c4ce845b01721a8c346821f045a1b8c63e8467135900263ff80b30012239c25587f1039e13a40748a79104218dc159872f07c20f6c181839d100e0d140958a0513e90ace4208849134109be1758c50801302cc00488210c4a20d2004c4b7106220d409583450c6e24a400488070606089c137839d079228f42ef80890e5a1cbc2ee808b113e210443e8359065e0cc449c80eb0cf61494351426f8c6e0d14159400982560d1431b80090dba09bc1bf4a3583be061a503c62f065a29dc54c819303b60e9404c83d8856727d431b839505662edc4c74a018a0e06224fac383072a0bac13749f1848a00324e2c30307c1270e0798922937b2b8415249b9816a03ba4d9c30d14d926be0de81cb0d19268e371869c933b0ebc59c499b8b8a1fca34ec69d06a10bf63468a6d05fa0f7a246c5030a2a123428e842a931f19d4329491b929a21cc1ec822d1235237e29784a880bf0fe43c88849045e017a1eac3d507b101d603a818e80bf15bc4c3805f0ab2156c46f498787f21e4442489f512f125c60e1853c92b7048c0a38959982a0d7a059c0b3067a04ac0fc826b126f0d74079c0f302060032458c83309d220a40e7830f1162263a488c6370ca1239e25b8830903b) (ReplayFast.packedGroup 6 0x1a72002c005106100d60ac8bc5015a0802002c00501da0024414881f074212b440f83ab026620dc3f884e700fe088c195803513e61c440e187d30436013407e84430e6e253a03fc13300fe075a1d0c3ab039e10240eb425381960d8a111c813047e0d8c0f5c0ff0fe1075e2998812806b20dc31184e70c8a208401a87c680ff20dc273807e8387129c3e8414b8b6a116450f4005906220a40768533000901fe1118806800b204c2568004806b18bc19583ab10c21c8c44f8af907122a0433380bb098e2912002c8f10756052c3f8832b000a03b400481330746201c03f84d709ca13640e1870d0e5a1b8401a882110e611ec06b862f15ca07ac12940358c7e2e6c078800d009a090407e8073006a266c20241c386560eac0eb83a107522b9442581c2875303ac200890f0dc10e8606b83f901661db438b887304f7238441041d788c6180449741c38656220c13d407f86561ef403f872d0e861d8c3c088ad05ae070c1d58af903ae0f2a16bc52512e1094e3178a7707aa25320e1c71d0fb61c6c39288ad06561ef440383ab02961fc431f83f912f2116c24180cb08c6180423286670cca14842518125038606e4129800d040a2e6c33d867f10422fcc1c382d70741094e02682410a35070e1ef854305ba273203fc32b0f7a0eac4308af9079601fc3c687830f0a1cdc4248747115a075c29281c30dd1075e099811f0d7a1b0435f867b0e7e094c12a868d081a075c49f83df013a0fe420c407f90c20f2c57c889f06561ef409983a900fd1ef607584010dc2222424543a986561a421d1c3ab046626a43868715108a218444f876b0e622be41ec83db07520e8c18382fb01ae119c4568aa11281088e19583ab0d221ef439683a904451ef619586910756218444f8af907960e8c397873505661e24075807e87470f641d4830705f6284c08f407f8746116c03f469181ae1a4203fc07f023e094c50946e181d62cc2002c831000a20a2299c8dd01e62b6a002c8f1075600140768813090e1fc40e784e9169e2a9a243c0ff149630541b140059062001441440b381ae2bb203fc6890d0219ec360811f00fe01f41d18bf30c561bba002c8f101da04cc0598225046e14cc00283cb0e362184420872d109a0ea406b8948800b0fe41d584ab04ea04cc002884d0e1a1c54422889f0ed61cc44bc848707b614d43008666800b0eac19580d7000a1a2434086eb0d82047c03f85250752070c12d88570e62155c23d86ef0c561b82299c237044a0fe41d584ab0ef61c6c430871d10921cb43ed87bd07520f641ed80d703ae19fc34682dd0cd22564332414b839e14ca059c8f10756218c07680090166052c4b983ca82970fe4255813313521c54422876b0e620ea41ec83db05b2075c4ad40b387560cac31f8b2b0ef61fc438d884106aa25340658821173603c4006804d048201cc28d8035029602cc202831712d525ce38d88411351218e41888f101da201c431882884471c34396884d13520f640758223060e0bec42a495b87321b0408f88b101ae121a431c3ab095609d4099883906121cb4397873510c6218444f88410f122be442689a901d6035c11180050d021bac360811f00fe01f4292825b15462d8a4acc53513c1250629a8b610ccd239652a88e481db03b4419493d8b6219043ca8bbc925f218444f8be10ef503b607688288e3f14bc251465d8ae6103a0b8c39502e20e6a327c62f17c224c213dc3ab190109de2b0834b113903b63ff827701da1974004827a8c4b218444f836d13ba274a13dc46b103e20dc327827a88fb073c38f42778ffe03b432e827700122474235881f10261fc41d581070926209c31288350abe147440a88210c5e2a9c3968861113e2adc23e46258fe2073c40f855716450de604283ce84ef0024076865d0c4a1ffc235881f075624bc13b81cf01960de2497c59104ef0eac24984d704ee20da312c7ff0012207c1d5834f0c4a073c1ed872f108224d44d4462581da1974312488f954e223c4c9490997062d8433248cb8cd2199c3168b829163119c08f48ad81ae298242bc8c50a7a1804456471f87b61cbc4338b7283632d3c1ef4171836205c2374c45907f223143008bda8db7040c374405f895a017a138c24b137106ae31783ab0656296c55986db14ba1744396821f045a2184391893107120e1c05d894281e318dc078834d02d22cbc1cd82ad054e06ac0c3818900ee09c2354c34d02d2311c215469188ce2722076c0ed105114e61288a1481db1ffc41884ad01da23c441883ab116114ce4188813081303a41bcc40907b503b63f887ff11e220c4076883709ce09ee4f987d30e6e2cfa076c8f110620de407f865d026614e429089ef069e0eac25683f910ae1c6c38f88610e3a03b434887490e5a1f6c29a85330d520f7c13d842090af14841d5847d06c2232c48489f08a7320c409983ab069e12b429c871b0e3a03b43ed84d70cce212e470862f104114e61fc84ad07560d3c42587e10fb21f7c39b80ed0e96135c470882108f224c429c81150816263c30784a490970eac333862f1042212c46547cb84621f2a23ec3290c2e25041b643798ffe11f447883ab1062215c409427784ee0de223ec7ff08fa248625688309237204c403832b14b511f64788831075611f248cc0970a85129e07884a68cbb12dc32e486d8456293c4368a3c8cbb))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c3e988610e6e1be41ef8ac3037e074403286a280c3188c1878a930bae1744258804707f22614030822108aa1174392864109be1d4c460867f037e020a392c7d30f9a1cdc3a383df083a06fc3a0406f8b620c3c31186430fa61cdc56887cd0f261be41d683ab155a011c03782848d53188c3e387d3113e1cdc33289d307b20f6c2eb81990626076a2d4c1690b52062220ac5b10c821f4c3e687cf0df21d9c3c9875b050a17d420a8b048b732104433835116fa2aba2dbc62315920eac44583a707b619145be8313037e2e9a200c3e1120a1cbc116840087ab0c3c1d683af07a916a6280851109831aa431c842a81370c3c58885b70b520f2402b853107c21c7c04d80930be61ed43d684c10df21d4c143822d0dc6035c392436f8b720dba366c6cd02791c964338b7d080110260e384088e3f0c3c5718a5307c20ebc0ed471d8a22063a12cc7e704b116ee18785ba803f017411a803f003e29a2060c33d06fe030429f470f80460a32374c98d08951b063b9888c8d7b0d7c146804d11351ad648085bf16ed17de2fb87f08d3f18dc40a817109a20e6a348c245047a0032344c057106a12e405c4653920216fc115881c8c430fe42d88b0d0f41055619e84b90256055447b80f28b2b255449b458396ee190a2bdc63f1931146e10d8252894f0e944108485873a1f8a23dc4f50fe1118e214863913f1112e60a87fe885f0744351405780ae20ca1fac861113e11e45188664835f1cb4430872311b624c208bc593098e1a8202bc3d308ee054c02b88128107034408b83d680af015c10d8363010611ec3ff84630fe1020e21783f5035d01e6592802905a60b34088844b00f20a9c0618083079e2f7223dc42f14860fd602b83a507ea208222dc0f70fe10b5e40382d70fe110be1e9845a87eb086c466405787a611dc02b42f185b20b7444942d7802203da02bc00502a6015c40982f105ae0fd43f6883709ce27cc3e987370e1d0fd61d28807164e2082178c00500ae1fb43ff883709ce27cc3e9873718a90b5e3f688370c4621aa15ec5270ea21baa14cc2ef10e1015e02b883284770cf41af824304763054446812d08e6263406482f1184506be27480dd03aa12bc0d74109867e18dc1ca8bdd18ea030c15e810904220d6a0d7caa705321cd43c481d5035d0af64b0802f107d0a6639887350d9e1e2448c814283f30fd45c141af895e150c0fc872d0e5e227c42484af135610bc0d74065962a289202bc057074a0eac1ce847b00ca13a440f88210fe20cf414c406580ca116c02b83a507560e7423d881f10420cf45ee82bf0ffe0c0c15e42998c6e0a6215fc33d18ea030c29f42bd8c6e2f740ad81d5057e0af41f088cf02fd0afe31b80dd057b1fc414cc6750b05070e32986371699019602b83a507560e7423d881f1042201c4fd863717ba263c2658bb70a3e19d463c405780ae1fc4274845b01ba07542578065154e1cb43978735113e1b6442487890306122c4d581f9086e01640d7406580ae1fc4274845b03aa01945a587de80cb201c02b87f109d2116c06e81d5095e11ec032872f0e621cd442486cf0f1226ac0a181f905ae150c0e18665012e2e0a032c7f103aa0f7c546830f10422c9c3ff405788b619d415e8807061205d40ea84af07be1cb439787310e6a227c38186cf0f1207e40e1806509ae194c22b86570c4220842d28057035d019625781d50e6a1e240e181f90e5e2124381872d113e0c2416b854308be24240d786210c0218ac6398651090a1d5c2d280e10d3e1a240328299057d0af651c880d176d015e16182bd00ae023414f829d157a050a0ceca2f01ba1b1c36786d910921cc40c1848b07c20f6c5718ad1002e10dc181819c88f7054c4094469881e3082231c8dd01ed116e00287ec82a7054c41444578c6e194a0d7c665035e199a221c7b108d2220220cc225046e1d843d880cf16a1102627a886e880b119c44043d587aa087c1168405128a1f4c39b871715a22e3a202c0e30b6e16a4200872f15a22e3c460884509be1f344f94401908224b41a984df155d0f5631180e312ae241442281d10f9a27cc5648b7d174d0ea63978841046626a2159c137074a2114398883884f7038c36c8841056605f452b895709ae138427980150c06181c19783310caa19fc2d2827a87471aac3bf85268743170c15682cc85b7141c635427b8ea6174435a420187fa122a0e1c4e508ae150a0d7c525170506b62e286548323210463141539062054c00288330fda271c41b4153800a1fb4418815309ae20cc0ea8a7b04f5054e00287ed106620c425780e303aa0acc39786c70f06267455a83e1035e0eac16d86bf02420526198869081db149449c40d38c5a148c33340ad81ae2cdc059407f8b7e2dc2024c3d907b60e9c04c8035837a01fa002c005106500265fc887a800b20a400280ed0012041c1b188a518290026409800508d6002401a84b7103e0eac19588370c4a188c195870d0f8e2e5201ac00501da02b4069810708d62474249850302a606444f78049068230a4251800d0292090c01a828d081e15ec14a4191835a14ba0a9c10702b2054c0268595024a2262069c813015a23c41d58005026624743f881cf154e22f4396872f10c2210457c811508d626a442682070196034c07284930cf6140c35e811f03221c7a056c4b7000901fe351868d1786) (ReplayFast.packedGroup 6 0x23241b5421f89c213cc484417b80ca05ec1ec83db14a606f4180831301d2040c02b853100ca207c1958b2b109a26bc35186ab0e1a1c4c38b86bf0dce1dfc430884f11620f2c44f806104b6081c1068a3f0c5a182a0ebc1d70cce232c2ff860107fa16cc3fe41d7867e14c429083a3097e12e44f7869102e227040c9c2a901e505ee03283d9061e05e2030c5d500c20ffa0bcc7ff03ae1fb2081c0650fda040c0c9817b0e5a1cbc391889f108206d40b1c163104218bc1968873129a199c1c3838901d608240bc41b58fe21a14409417b80ca05ec0c9810300ae14c41ec8313060203661ed80d9104105ee0bd81030fda01941ec83090446201a0c9c7ed02f6040c032811700ae18dc31f87f10d0a07bc289881304d6201c157883901961cbc0c787910326309c41a419384ce06d402780a5051a086c52740d983b60364317832d0cce28440c9417b844e040c3f680570a62019441087ff0fe218bc3428813156610c4196872d0e5e087c1168723113e21041c4866702c605e60cf8a2a82071fb408181790e5a1cbc44f88411042288c34487e5102505e6081806507b20c241ed81bd01320a1441088070c5e2c94409832d01d20d4c38687150e46227c1c4866502f605840bc85e70bd22e0c1fe86ae850b040c03288210ffe0c3c1ec872f10821f9408188210c5e01942dd87ed0d12204a06cc3db07b20264142401f81b2007a0dac3450369105630f8538880301a4497401f87f6007a1eac61f10790a8e03482a287930eec52e42e388d60b8a056c33101590e7e30d86ac85ef0d1449442f380d21dea158c0690edd00b6223802c844f040c08b806500ae1fb431b83650c7e1ffc3f885130d0a204c1358227100d09ae5cd892b10322742113c30f07b21cbc42081630e621bcc113826b14b6177c13f80eb065e17542cb410380ca1fb40818533102603a4157880705621c7c41a42b18f8a0d1413387eb036a048c17942af90721cbc42086128427201c2ca88128207045c08183450ffe201c18783d90e5e21042ca881301d224d41ac410382ea0abc491810311aa23341a280f3107e084c34f42af8ffe204c074826a82c7035c198835280cb01943f641558e2e1b7c34e835302fa00543d84075855e0ac440c800d00ea10aa04dc6010135045e00e883681372a845b0406f838e037409e40618cd218b4293401d80de018404d81630c461f1c3e9889f0e6e274c33283db0332175c00e409b80de018402b853102c61cfc3e9406f875e0eb403080650fda058c00ec7d30f9a1cdc38b876714ae255c037801d0cd501be197872480cb0e9441083ab090a207a030c06502aa102404d806104ea204c403823f00de20844b0881f06660e7c0df81d105ee2184391811708f2082c49d42f78e5a1f1c2db41178666188c4308723113e24c41c4893b13a6199452f8119022d01be0aa809b100e204c032840900de018216ac01118c20e5459782a7055a00340f182d5085505560aa806085ab01cc38e415587560e941ce82751026208440f833f132a096441a408f900e01be16b855280cb018402b853100ca01bc047409b8612006a047c7ed0d52088c480880680df188c13a84f5110e21bc3e387d3039606f4430889f0e6e0ffc33283d90bae0c2441a88130fda201c34686bf0dce1a2440f806f104224c423c83331162096c10687b680df08fc4ec80f306c5019603083ab00ae204c3f68155103d018641b806107a619cc03287ff0c46015c2988a5305ee1cb439785d1113e219c4e989f31592137c39c806f0eea2a2429340658ffe0f5418783af075a0eac1d2839d0c46015c29887ed1042207c1e487f100ca20d403781db011e022c04d8807044e23ea04dc1ef12560b544fd863b0856144403b8819031d01be187862307c21cbc4338b7d13e62b2420084df01d6035c3a986e30b7101963f6805707921fc40f78345061e188c2ea85ef0136201c396873313f6227c3ad8c61085614dc2f985110b55018641b87ff082a1ecc1878623193201bc0308064882b1ffc02b85311026326420a47bd831e01cc0064415861e188c6028b97128a267c2eb881f0fa60cf439b83d907c20e741d7837b104a092427a84148f6720dc3abc5d5180a0c3c12c43d7838e03741eb47518b361592070c74f026d034625883f9157615a406880e115c91cfe01a86a8842b17445c1873902361b9410a836c885f06fc21747258f622e3c12e87b28e3f03a401a876d0fc20ffc30186010c5618b41a988450e620f641ed8313060206f446083fd09e6122201ac7370e2e0f641ed8313060200d212cc5d50b62188c4a28c03192a1f1c18983010f36227c50b8665040e0eac12c4705861e1cdc37c81df0e3e01144df43358c461c4432286070f9a1e4c2b74215842a0cd412d46d1848a27022e9c0470e5a1d0c3e38ad115362b8c21089f316fa1c12041c4b1010511460e380dd0d9a221a142c19903b509760df8ac484632b0455f4221861e11420cec3330c5e0c3c1ec872d0e5e1ccc4308723113e1e443ad86f708f20ec4498838707121994333824b10b6131c05d819d0b6616d4368419d92fe17d4118845d08aa174a041c1c709ea0672040c3870416096a032ca9307be175c0df81d100ca21f426f864080c31cbc3c882c700c1019618787d30f9a1cdc37c879307be2ab40df81d1008e0a1404086eb04ba)) (q (ReplayFast.packedGroup 6 0x29ec31782b3065a1c340e381bf0e46227c49d838914be199433384c7085e1744001403f807e204a031c0290cb5016e1338382805300fc031806700b600fc05c8015026611dc1e9805710261fc4071806f00520abc403409b909a207a014c5130c6e004401480d1001a01cc04d831f062e02240f18167031503461a68169165e0e6c17682ad03c60f3c0c585a9036e01dc23a842a8137090403983a105960b4c15385c503c60b6c21540298a2618dc495802903e601b418f818b031e05a41c78113005e1f5a037c015007e204c53e87fe80cf00fc03183ab073a016c05c8637007e005402b88130fe2207c07182f7068a2cbc1ca829700ce01bc0148807046616d41b8835880530d146308637165e24ac00882d513f60c7c014406f868a318431b8b2f05f20c24403801105aa27ec014c00d146e00a2033c3ab103e204c1ce87ff061e24d41bd824904de0bac37a84cd01120cbc198800f01162aaa02dc01501ba00fc409805b0e5e210442483530c1219da02dc015038e0f6c01f805b00c701a4409405b802a071c5b483e1002a00fc40981c7017218dc1d5881f068a0e741cb815b072a0a5c258827b0d8e0c4c536801501ba071c0aa87e10eda0ebc355877f00ae14c41d5809b027a2a7462d8663029202b427081f880ab168410b8564807f016c03c803f0ae6019c40f861d00ae14c41d5801500b6018c41083330c5e262c39688610e46227c1d9838914be199c0b082bd00a9018e00a81c702ea00fc033881f0c3a015c1d5805b0ffe02e4099847700de0f7c396889f0962018a037c3d305f20c24403823f101e2704037823f074227044ec86370caa1714215816f0a5211c426a800d102a04c401184a90afa15e41484063817218dc00a80dd038e019c40f861d00ae0eac1eb83df022a1cbc42480630ca2195426b85450a9210ca031c015038e019c40f83ab07be1cbc3c880b90b4a018c40385c30b8a10ac23888150aaa27da031c01500ce207c0e380dd07560f7c397879110921c0c36c83d7023602e419f861d044e016403188cb152a034201fc05b007e01e607887f0807f0054033881f096200fa037c64d00f100fe00a80dd038e20d42ea83ab01fe0c4c18081030fc21f7434b87210eb201bc0a1811b02321a8c41a803f0ac60f52081c5d50c3a015c29883ab002a0ffc33486030c5a040c08d83a282071c6403740ff802a03740e385d50c3a015c29883ab07ae0f7c08d872d0e5e227c42483ff0cd21804315862d153a2a8421140f18ffe237452580f708960d8a033c01501720cf402d87ff01ce1fc40e38067164a201c18483d307be1cb444f80f104ce030463a823a81e30cf441a85d50cd21484234853e81cf292c29f4067873a0e9441082bf17b9016e033801500b6015c30e881b148602e4033805b00ae187440d80e7073a042435340e7802a12bc2fd830f01ba28745a4876d0cbe110202dc067002a0c3c05c863f026611dc40f83ab01e21fc4289805b0c6e31d432a80e705ad03c61d58a330029016e02d81b907be1cc436786f312ea146c53240e78b4a08ac4c240d98b6212c42f184f101a102e608b85f9106e32643fa4075825a1aea033c01504420054187833d073a0df41bd81150492248c065841a802b00540348813002a187440f87ed002a186c034833d106a02e40da821312de12e4184839d106613a40e781b0802b019400a806700ea0364396872f0e46227c42087ed0fe21ffc24381631025036603a8067002a040c02b853100ca023204bc89f10c20f641ed831301aa076a046c81f104205e453b83d9074e026406c407580ce00540818065022e015c1e9881f0fda1fc40f7851302f2025c40383a91071019e0468075002a019408b805710421fb43f883330c5e07bc28987fb0e5a1c8c44f866500ce03fc4504075802a040c02b8065022e01d404640d5832a2a24301836c80eb0f4c3f687f103de144c03a891b012f03c4008807b90321ef203ac51303de18dc19f8c5f01fe01ec1ca8655105a0d8416a807504222fda046c103103d01ee31b833f01fe19540c78361031200ac164816706f201ea040c3330c5e24c452f805510b61bac34383890176047a03ec8610e46227c4d786e714460156199862f010211e200ac0150206019440f8821066618bc02a817b0e5a1cbc4308723113e1b6423c8931070e0e2452f8a230cca082c05d859302c2096c37286e711a219ec39c89af054a017427980e70305019e0d5881280ab019400a88210206067440f401582f61cbc4208103103e23fc081881f022e204c0bc830f067e1fb4032817b0e5a227c399875b0e621bcc39787910db2218431b8057045a201c40786f700aa01f40de819b09720054065836104361a44143812513de00dc2a38150802b05f40bf84d709c213cc32a86790b4a1a6c033801512fd015608b830f0dee0cfc31b8055019603540738361043609fc143824b175a024c04b808d0cfe17d42d285b30caa1d4c26b862d0302131c333405580ae045c111830f0a660cfc31b83d303ae072c02a84d70caa16942fa809701220a1c0be821b02b627040c9839a80ab022c0bf818302b60154048808d073617d414382a70b4a086c19382d283af05d410f81d6845b019443681788337227c430819f033624e41b642278c6e060c0be84d702b619541cd85a50581088e18785d7049e) (q (ReplayFast.packedGroup 6 0x434348818f08de06d200dc00f10420e9441b8005008e14c431184b100e20fe43f886270ba61c8c44f801b003a06e40df81d1005217f42fd83891152056c40084d70312032c3b240298c46274c33285270eee1de439e8399081a176c0de8682803b0f6c4b3872f1002219c56e838915922df405e8339108d006e25883f90c4e011c311861b0b06301c4e985bd0b5a1ce43ba842f12ce0684293400f906e188c0028061001e207c1d5861d0036204c195800310622d7c25a86250e1a1cb44d4884d07b60f6411b8225026a06fc0e882f1171d006e002881f106e0cfc0c9801b106200a464c8b708037207c1d5800501de20da007c061106e001404b8813001e05543f88103106a007441884b500360234403401b920208cc00d87d305f605ec39b81bf07b5007641b80690039003e0308097102601a41a28837000a0e740808807039620d402d89d9022a04b4006800f0fe205d408b8831096a100a007c00f000a071c06d8163044a05bc36381390086202c0be41cb906e018404b8103102505d61a289fb18c210aa0aac17502a104061d683af120208cc3e9817b0e6e1c5c1f08b9304b9025e41b8623000a025c001883116be12d45d48b270fe2201c0e38b3281df10240474097868a20dc1ce8995106a1b041be8115010220c45af84b5021e22da040c623000a12c435a8451011d018641b87ff017200143ff883700c222444038081102624d453e815110622d7c3f884b5012d02063ff8837000a01844488807068a000c4188b5f096a00a41ed872f10ce25144f985a509ae2d94078802d01dd01861a280050ffe011c1ce83ad00c2204c49a837b02aa0924186828314da1bc4420818280c30e741a287ff106e02040308830810708ac0804081868a00141fc80830ca602044fd880683672e8c50c4081900e1fc416b81b280c3001404080610fe2086c43f41bd87ee16f420e8af50c8506d601684968053201c0dc81c70fe20b5c014887e8367318421589c10a2201dc60f86908363036c3668b72807f067401f41ab868a06ca0cec1c701b629e201fc32d074a01a4311872d0e5e1c8c44f884110ce0e244e98873128a23f40cf84c7019e00fa0cac61d07e9064e184836e83072e4c37180cf117d044e1d5811315690606085818e82fb0ebc1d68b8e82f7240418387d318ae1a320b7c225046e05ba0bac225046e071c06d83db0e5e05be420886706a625145be8b9f06621d820b1c5b1128a23e43fb415590b20a1c12e86f110822e4a0a8c1c701b6240c1ed4147913e2184327411d805a1262080c30310b1025e008809681e300c45fd40ef847a0aa416840978a1a22ec01880f900190236235850d11762d9401880f9001a101c58b801116f502062d88369112901f630487f70e2216b426184f880cb0fdc2de8b8880c716fc45940618b6203c4545404981ea131201acb5f0925001603087ed00c6204c03483d3000a047c25d893504661ffc40380650a1601f408e87f10fe620841d28151103e00d43f08a2300922184391808080931c34396804880fb17142e1827d08550196031881300c224d43ff87ed00d20f4c002811f097614c441b8c99128a01940a8881e80cb1f4c38b873700d20eac02486a880c3018c409810104ea03bc40f83ab00d20f4c3f680050a620184410894d028e1c34422889f0e62297c03e808c80c3019431b80631026040413a80ef103e0eac08f806907a61fb4002850b0a6226a43868713108a218444f884f0e620ac444583a707b6025c18981bd135e1aac373877f0caa01842d2825b041a15aa080c0ef07a6018c3ff881f023e204c03487ed000a12ec1d5830f14a61cb4397873110c221043798af906b2313c14340ef82aa03bc3ff80631026047c03483d30fda0014032850b097611dc298870514a62d7c3cc872f10822822077c4a70fd90196031811f07a61fb403287f1102601a4002850d0976040424c81ef005a063a032c065106e188c031881300d203bc40f832b13521c44386884509c613dc430889f0e621f341588af913a619941ed894505ca06842c681cb118103be077815580c6204c3f6806907a6001408f84bb02a32f24095840f04ce1efa0a4c5d50ae903be41b806310261fb403483d3000a047c25d84770ffe03bc0a487f102022d7c45d41498c4601a40ef87d30fc225143228b9f0cca10e42c688e50ea504de019800c81df0e9441083ab103e0d141ce80630ffe20dc31188130fda01a41e98005023e12ec23b8907100e03bc09b87f10202086416a4137875a0ebc0ef84e309ee1f4c5be8ad9026d03be4f983350e221f4c1fd832f06621c5c0ef80ef06b104de5cf88c1008a072c42c411f800620c2089c8d313510426181830d1379040e034875681ff08bc3118b0b0b62181c39540f197462512068c5170a0a1302031c00307a6018c3f68831103e041c30e80050976034441b850b0926185c4db85950ffe201c1818067111503463f680031062018c40f861d075603441e980050976041c3ff89b70926135c311806f02b219140dc81e70fa61cdc1ee82f90ffe188c12c8b33106a201c132823f0d79034603180b9972e207a037c04d181d019e2da822b0e5e1cc439987910de61d6c2b88287082617d2031c33d00061fb44cb8830807f10e436b40298b521a4200ac5bd0ad1000e01f806900c600a400a8821026e) (ReplayFast.packedGroup 6 0x6f613688348377099441a41b584c220d20d8c561106906be1338834835715cc43c41a18ae609ca0cec5851069064e2c08834830b157c41a41838ae6161a0c0c3f9095a139c2f1844d0905044e06f8b308187030c089417d82060fac19188ee82f718dc3e186dd114500661a8862f003105d61df87e882e7117c18885f482df0fc41f5832111dd0336066835081a303440c4416388d612dc249415580d2110a0a9c62f1185054608d81bb0279007619f8c75119a0f0c0c2801d0df9052e1f883eb078e279209cc3890faa190a090c0730301047e2d88568822f1e4443389648227133c0b9410980d20cb446b410387e20fa40fb88ee816f18bc1c4893b02ba057c5144019817a006449d83890cca164c10480b7128502d605e8019076a24c423c893b0cca02d41038a468203170416184370ae103c61da814681df18bc56b400986560022076c04303a60502066c8450199039e18882ff118103363e68b7281930ee41c4819f0ccd0306196887a817b0edc1c382e10cc902ee19e8a0a81730684179409790462132047c0db109902364718b6c810723f443a8872810308cc4a5407f846e2efa03ec4e509b2120401e4075841a081c2b5407190261ffc3f8833d01cd019e119897e80cb139410040579892107201fc42b085a230201ecae50add00e619c8a1a803b18e400e402980522b942b78bab0ad100c631c8c468053137c569401b86d60db412b8255134d003e19f88a50d220d6a002cb7301b627f2001c0050006204c034802910420e94317832d001e20cc0ea84b3156a1cb439787310e6a1c8c44f88410d9e1e241c4893b150219943338be90036164c170852308a6150c0188209129900c633e867f09da1d4a007c00f023e1734065846b0a1612d42488003102600a4410832d0c5e0e94002802d033a0d4c53c87f10e1a06e434c818a80530f4c007811f005200c44038637131e209c2e18675122100c60018813000a003c08f802910660f4c1198113103e00c41ce815111721fc2018c46b068a227431b83950b4219d43fc40298c6e11ac28584b50caa12442228bd88037033c05d813c800700f401f8061103e11dc13a80031066003c31f800507a600c4410801b100e08fc01487f10a82239c43f4029866618bc30e83ab09660754546872d0e621cd44308723113e1d1c3c4893108f20e1c3338665179e046410582df0b26306c2298943111e20ec10a80390841006e01e803f00c2207c1d5846b000620cc014801a806300f401f833f006100fe01e800307a620c402b861b0c3a00fc41a881f067e099c031c98d0a7d00f608f8003001e0f4c01e88ed0fe100f61e98005001e000c08f883303aa1ffc0238083100e0194410862f074a11ac2598a8d12ce1cb4398811510c21c8c44f86cf0de62f5401e80cb019a0d8c10d8691050626441a180c905b20c340ad8a3b00c6316a032c637067e263c28188270a320ab4452817080c7149449c838880531ccc3ad814a8007003c001883116be12d428580f10052016e4aa88068053003c0018b5f106212d45d487f10a1612445ec84450caa18dc41083a5000a262c399875b0e5e1e443968723085a0fcc0788205061216d403385710bea1ffc11a845d00c200a201fc61b0c3a20d440f8267018208ea014c2a1028e207a00ec59d0735006e0028ab5131620cc3f884b51751003e41b8005001e20cc0ea801b0052207c1d5861d00fe11f402b803f1026023c410801d0a46316201fc61d07560754311832b07b6044c5b88c5916a21cb411b85bd0b5a033c3d240298036003c4198837000a0f4c0148821074a016c418803f08fa204c3f8810d0475016e311886b000900a6002800f1066075441b8623005211f43f88003106206ac409806907b63164397852310ce2e445ce8b7d08322512014c3450036001400788330966075441b813307a60e74014881300d2054c080846b100e016c3f8801102ea01dc28b886900ea06340c7800d02ce080c05382411821016e45781b10a420454254805b081d00a61a2899506fa1b0441a811504860204418810f06bd006e41b87ff017200143ff8047001e20cc25981d5106e188c1b2801b10420e9423e8ab512ce1cb439787310e46227c43386cf173a25144f98beb0d7e16f426d80b511b603b4090401b906e003c41987ff0036001423e87f1068a188c031880714fe2ad4418872f0e62210443386cf173a2fac0c180cb102601d4348887e80370d1400287ff075a0ebc1ce8365008e12cc0ea801b0e5e1cc443386cf0de6304c1868a8280370eb41d78047096607545b382fd18261afc3e9869717d631740a0400f906e00140078821074a000c418803f1026006c40f861d16be12d40a380288037001441b800f1042006c01f881300060184418403f874a00fc53b8a9b07b207442d881630602251411b8225176a1f4a030c33d0063229429f401d86660e943118b7107b616f40d7401b801e208429888370ffe007400d80b880532ea43968a8d0fe1007600283a50c46204c49a803f065a29f4032819d129a01f454d8ae307b21fdc38682a30b5a1c8c2ad8109070d006e1b2800f10420e9441b80051122201c023833d003620c400e83db0e5e1cc443386cf13e6135c23584b516ca00c424980f1080e032c2128427027218f408a861911561584207401d8372071c3f8887f0a1a)))) (q (q (ReplayFast.packedGroup 6 0x1b0c1af802101ee008c4c6811080c707245f78b7280a3112c4b0403f80261ffc16189e5078e00fc409882f063a201c4f280510c2e0ddc32e84a904d209ca028c3c7140500fe3ff82c313ca0f1c19e8a02804303ec57d401385861ffc0d781050fda008440380130b92014401f898d08d6018c41385cb088a1ea4042849106fe0dec05b849b078a17840ce81b1001a00bc0254063807e08540d786330b36075c1558329162e018c04280331831018e409823300c5021658b877d005e1c3a01fc1af13ca0f1c41740138ffe0414028808512c2008440382150fda00fc41b8821102608cc19685b5002500fe4098233007e079c3088655102608cc10a8821065a018a042c7ff020a01440108807042a06bc3f6821b01422c840f387730652185c1a48b17026e00bc24b8063904216d403188370027004c5d8406389ae11dc31f808504b2150438a81c90485004e44f87231042204c03485b5106e018c1c886ed017a032418580db0025028610d87ff020a01440108807035e1fb4374803f842a20844f3808b073a16d44098069065a018c042803f0e1902160608812807f18bc391889f070e0e2405e80c90cca199c14b829f02b6173c29084c70eba00fc31981850b45018e4098821065a01a441b8127128a05dc2ad87c701be033c391889f0cfe02f4064868c80a304143ff8021100e085441081af00a2204c19e806280af1c54389876b109e2aea028c831065a08cc16088f500cd00860d7831d010a279c0f38b1704820a3401082d3010a279c0f38b17063a06bc120828d0042008c0288b2110260e0430b821510421fb402b883705b2031c2d282cb0b3a210c21587cd08921ea43b38793031a20c4160847b023d015e0f38b17063a06bc120828d0042008c01b8381022a18543b982150b8631fc09f83e70596254c25981b9056e0bbc418819d07f2102c02b4085863a06bc0428c35162e0dfc4c6800d0dfe08e40d886fb014e028405585e1033a127424f849b05a627a40a58c7f0c96193415f84d48297171c15984490521049e41b8c990ad61e5442141058ffe013416140c582c2057446040a9878e2f2a04ac32d182d0136026821b012a197410b812b105623ac05488f71042228c0ab814f09560f34065802f106203cc40c8b17001a1b0440987f1016e0314610839d078e01a419684e9011607e429083570c5e12fc38687150e46227c3b583890cda122c0ae85d90bba2c22054c04d0512013c4f38380809b01340a581e90475013604a804d13ce0f8c0278183052901364b7804d01520a3411d837507cd02a64f281e5009a049c0a780cb012a2c5c082861b067a204c5e68249063a02542ea8345065228542ab87a30f3a1c5c3c88c2710062014317833b0d6e0d5c232807f144e260a026c04d162d02560d780a9012a0a34026804f162e071a04ac0a9012a013c14581d5038d05de4098821106e32643af4095835e257c0bb81f706920d1c0958095029d05de4f3812b02ed07a618d88a2827f095c0a582eb03d227941f44093827a024c09f4215835e30e20b6c34d042a05b40444101864201ac16940b793ce27ac6174091924a229c4c94017913e1c8c31185b504560c144638b0718ce20445758aad020215c458886070c0a024452f801701922e0c34a80b705ca138c33084c885d7279c0fe814a85cf1c8c11142e582be058442342db87d20fac0f489e485330a6416742d9884a10a42e342d583d207f404442cd8eaa13ea009c6290b6a08cc3af8b790e0e004c22a845d0d290b26083865902b2225c4da42ab867a18620eec2ab0b860b32049c09303b90b0e0018828858331ec41842bf89a2134c30c42bd83d202220cbc46b1635006e30f801a828f18740a341398c5204e205ec62f0179032631780c881ab065c06a419b8c3a066a076c4b301d9019e2da80668293186c0a4417183ee05c2077c61d01dd054e30e8152856714c433842af8a6212f20ffc53103fd0ab6298851e854714c423042a18a6214ba148c54f10650a1e2a8883283fb07f441941e983d220ca142c50110650a0e27f883284ff13f4419427d8a9620ca0fdc1fb106509ee25a883284ef153441942738a5620ca137c509106509b6288883284d7143c41942678a1a20ca0f7c1ef10650996289883284c31524419425d897620ca12cc50b106507d60fa883284af19bc419424f90ee29bc20a42438f1225da0cac3b5032908fe08786d0846b26c411a423b9146098c4b688ea823f0fe42448605023d03460b480d0816b202c4a64083865a18a403488fd01061c443e388610e46227c05a42358d1e0d5a0bfc16102fd08b65a1897e844f04dc60c4223807202da110c3bb0bae273c15842198362086210fc4791262096c08c8a9e84330d1c30c42178cba2f2210ac8ef072d084e19680eb01d2035c4a18a2b0719084622e874083530fac17381a90d7108360b7810303ca1c2a0b8c32313c5002e00582a9002205c2104c46b0c31081e45189e311de1f02102c8ef011224341f342038a4a2a2429e420181b62cf20fcc981025612e446f418189ce0fe42d88ba1030101562b98054832b065441a41f38ae61d420f3c9951069078e13b883483bf123441a41db97ce20d20ebc51d106902a6054883483ab214c41a417782ee20d20e8c43b1069073e4ec8834839715fc41a41c792a220d20dfcadf1069) (q (ReplayFast.packedGroup 6 0x7be28387f0837b14143f84193837a064a008c1ef00210a1e1c38389054a058434542838ab216bc2b540c5870e0e2414d80c4824701a430e8808821b04343f840538246014a13cc0e90c25039e117885114a1035602f8745095a0fe422c8421008a105c3ec87830e36039c2eb8741017301a405c80d516d9039e02f8745095a0fe422c84210fb21eb438d822f00d202c45a980c10b4e16cc13c80e7077a0ac213ec1ef0fe109ce0e083f084cf099c3f840c381860a1a11ac4f501d208d20fac1f50fe109ae48f882084d3088418a85f4849b11b41264263819612041b1821b0f4107fe0fd81fe84c321043c8886706aa2ef42cf864080f712cc36481428023004440c89d700f5046e08d8292816f217c2b8897b0ade16cc03e855b016d097e4bb8b0f17a909462058743083d0936307823f0016192211ec6330479051e1da8146848f1f343b38793023d03de1fc80f6832b091c324819506bd091e30b819d06bd09162228449092106e61f883d105d206e2068c0d1100d06b60d6880684870a6440341dd83ba201a106c20d100d090636d8806847f08fc403400b8016201a103c207100d073e0e78806803b0ae400e423d988a201a0bdc17b100d05be0b7880684770ae442e423998fe201a007c00f100d00c6018880680f701ec40342278d22201a111c3a1100d00460088806842b2b3440342118f82201a102c70b100d07fe3e1880683f3276c40341f792c6201a0f9c933100d01b6036880683d30b1440341e78632201a0f2c5c3100d075615c85ca80e701cc40341c78552201a0e0c31d100d06ee15c824683730ae419241af90e2201a0d4c2d1100d069e167880680ef01dc40341a58b8a201a0d1c2d3100d068611c8806833b08f44034195848a201a0c8c321100d061604381e5025105fe153880680e301c4081417d844a08dc4a140b9834602e20bac62b159d033e067840c82af279c1f4414b8bea0b742f6413f879a07ec23582c88243033409b40d1802221a409080d1001904de4a6808309b604b2097c28304d610aa066c32b019904b642287cd0e1a1c8c430832b0c460ed447e8843126213ac46d412790ea210a08dc9130341044619983b51275009e2ae8026820b2a1c403410187f2188c2d88b0281ef011c2588a0f04221082078c79d073d03860fd825707d502ae23580aa819f1cf451340c98b5e170439c40c18a462d6205dc4d9090502de241846708ca211a055c27b01e1029e317838900720b92051c30b128d028625987ec813306ec14640858026207a040c62f032901c60f4817c80d707041de811b033614940d24063896e128a030c043134d0176373868c8053125c3d4878b06c1005600a802880b302645634055866e1012028c1a907d1012e13d8b64807f09445c6886517e1009e126890a802f2dd43e387d30f9a1c243c980168047017402c8333044500863ff88a511ba112c07d836280271ffc00982c30046008410d8c03014100864b08020804700841a787ff002604143f68023104218bc03880510392018405d8831073a13a43f68831095e04b4239861b118a148415784a28047008419e87ff05860efc05d853e80431ffc0828013007e0b0c0108023106209243f68027106e012c03189cb07ce11ac3608813020a1fb43ff802104c60b0c5dd87f101b6004c12f824900aa0ca45f88a6f06a5015612080b70202192c0f98618809709241318023004e20dc41887ed00c6300402583450c6e0e5c1f38175034e2cb423180070d81012e40388130fe21fb406d80951041009e5f68b748047098c3f68023106e012c16a802707cd012e41b89c7102500ce57989d480471fb440980e308ee097c1318249004620841df83450c6e300401983e7040a05d41cb87f1095e028c274804b056a01ac1698055057e31fa035c21b03221e745f8404b877e0d1431b842708521c0415686548047204c131824900460e741db83b9006611dc3f6865d055e1b040258a03025e185c252404b8cba1164257862f0baa01a4044808b0d56012c23884a10a4214dc3f78b130fba1bbc3ac858f0aed012e025880700d6090463f82d28097038c04a402380461fb2019c257014e0af41f740238096204a010c01305860084409802310620414019837b0fda0e741df8821009703844c940338ffe00fc0098b1703063032011c0210ffe0b0c01f8013020a1fb4011883700c60e0401980b706920d1c58b812f044e02141f3851903fe0962019c7ed00c6204c41b808b08ee1fb42ab8c3906f620841948b17186a012c01988070436021426b83e7104e15040dc858b01b60d5c47980810e2a0fdc1db83b90d2605fc46040a783fa095c1f7408181b60cb42ab823306ae007c173870c80c7204c1df88210c5e279c1ce8837150a1f843ec87170e521e446138807065a0e240ad806317be1fc2031c51903e2302a011c0210ffe0b0c01f8013020a008c013c623077e208431f8a850fb2219c64c86428047020440388130fda0e0408a837b0c2e2c5c120828d006e008c0138085092a12ac053863f00c61fc4159877080c7036c03140a784c209f41f74081902611dc03487ed0aae16fc61c8821065a18a4040878f0f321e4c39188810e2e1f34634864701b6037c06784c302aa1acc369874d053a0e2a040c081102500863748020814304fc41b4021867a1ffc01f8105051a) (ReplayFast.packedGroup 6 0x6cc3f64023803e03fc004c01d0042002400fc01d000620a441b801f04ae09640d78656803f007c182801d0b6a11642fa87b50d2e008c4098025103e0cf44b08923132e043407d87ed0142083c02381c90275009600188290046204c00f822b0b6a116418285f50f5a1e442b883fb07ee1eac44f872304ea00740158107004a31d40538820804716d422c801f060a17d43d7822b0075007e00e88370b6a02140108813003e08cc195825906a21c4c427857107e6012a00fc459010a1ffc00e88370b6a204c1198b4700461fb400f8039104218dc01e856b0aaa00bc024834b041100f6042832b0ffe1e6438b803d06ad00e622c8b47010a0cac11987ff003a00e44ea803d819600be23b800310522d7c037402388b22d1c19582330c3a16d4259835100760a0438687150e261e143d787db10c225a442780a3029602e42b8856b17e60fec2ad805d0cf5007e00e88370522058c3f6401d90620074311801f0456188200fc831003a188c00f88130b6a008c27a89450c421f3410d87670f26094c08f4023803a20c4311801f00f2204a00fc2330c4100764188003105220dc00f802304ea22d42c48257007a204c00e881f12c2248c028823b005e061c0df800c803b0c1445a822b04ea000c41485b506ca007411687ec803b095c0c2801d01c100f6418802314a21e6438b883714fa1fb413c88b5000620a40fd8257007a207c61983eb07e2279c05780a5018500f619580e6804720dc41883f9000620a42da87ff010a025412b8067069e01e40bc81cd05b612c4477839d15e22084393862f0666008c1c3829f00e200f40e2830b0086117404f407189e6115421e4067800620a412b80850ffe20c4409823300ce0cac3c787990e461c5c15181fb00e2208431783b506ae0e2406580e902b609940c44095906202541a780790bd605e204ac831095a116400f83f90b6a204c119806701621e5c3c985d70ba21d2c3b587890f5e105c05d80a3081a1d0439d852515461ce200fc01f106216d44c187990df20c142ab878f0f3605243c987af0baa17c42088a18803f000c41488370b6a20c44c187930f5e2dfc12b878f0f362fc43cb876b0e46155c2ea83f90ffe021412a8095069e01e40bc801f05b60374258839d003a30ec24588210c121804279813705ca0e2204ac8310b6a260c3c7879b17e2021412a87ff000620a43c987af16fe095c3cc8717113e1c8c30d85570baa204c119832b054601c4410862f012a0ed4084838900aa03a4075866d08ca067c33e418783aa0bd431985e0830b095c0fd81b901c105b627b83f7103a191a053c333076a044405380ee82cb1a0c42386d502ca02fa01ac831095600d2076c3f107d207c447740a78b26029a02ec3670232096c076805c81530924054400990260024042416786c62294113410b8216003209ac191040a079c0b3816d03ae061a046c115026a02320acc2b104e20bca063c22f00d20ac41d8824b054a15ac14083fd0ab20a1a04cc1c1055100ae51087ec804b07b40f5835d18ea0d8c1a081bb004a00ac0a7818f030e132c063406f896e1964037818502b2279404c88a28547204c04282c112290a5603786590529046e493811a853b254c21540fd81fa17da14dc7410e7a289c0a5426787f212b43b687990176289c03f8a7101d602da0ebc0730019065641381d7091e06520c5cb850add030e132818f0186062a0eac65118f216640ea4235845e16c411a425d81e61fb200ac7911092181423387cb002907860f881e111de08141f440c584ce09742c880c485330d2c14e41a3834a068a141c16b054e062c47781e983d20e4a130c2650cad007631b8457003a24420f7c1ed031e053c0c381ef018d07f61308077031d055e08281e103e208140ab41cd83fa2d1208ec26704f607d408e818e818b031415141af84f60a620aec0290ca9032632a8633035d0316016818e807b0ed4062403b908a1e4c5064039876a18bc38687150e261c8c4278111071200e4141829b02be05740b08c1b0ae2170415d803d019200ec0e642a983da0fc2064c6a31182032457342a780da062a0b1c59102c50a96117885117790a8e2c8826709310a760e3800b02d60e6a0d9cb75008e06ca14cc46b048b09140cb425f8966011c11780db03922d5c4c4825f0d8e1b3c27687910f0a217c6388b6c83ef125432c802d03ed00c60b480308127269c17983bd01250a4e3e387d30e2e00620d1c0770345061e0c387f08317062c3f8418d831a1fc20c4c1890fe1099613287f084db09b43f84285850a1fc20f0c1e10fe101b603687f080e701cc3f840fd81fa1fc2085c10b0fe107c60f887f0852314643f840f981f21fc203bc0770fe1098628b87f082d705ac3f8416782ce1fc20b4c1690fe1081e117826081571874055417d846605f2029c1c1040d001e0038052826f18c409b40278c36009a05dc4650175066e1de819a80170d2c005428d8c922fea126c33f0499014e07a8052835b0b8452340978a2a06b2030c09700c226ea028c33d164201441be4129914612dc02481288033227c391832d00d20064439428b80ba096a144c43f0545026e04d8812832b185c0ca424189262cec0ca401189ce135c27a80110fe103ce02d80f30482245a0c7c18f0fe104de2d78c24824f11e43dd88fe81a3049c43940cd819a1fc409b80d11041))) (q (ReplayFast.packedGroup 6 0x7f426b81bd127a045c3e4842b07ee1f6429185250b162362012c00110610056006831102e601143da86f9137d004637286a300820c441184001802a00342f580090002204c02d845b06ba0d8c1a182268003003423b8011000229f400ac00904ba204c01280e9001a13a423b8011000224d43f68837000620a400a817b0066208200ac01100120974409800d08ee000400a881e804b1fb423b8003105207b400680110002002412e8935102620dc012881f02f62084196803109b2139401b88410f221b841aa80d700f900de034800d0de21f6452f8a81006e0f9c1ce89e70116242201bc00905f208140548b868063003423b801100021fb40018829106e009440f800902f62084317825d102601a425683f908b2017c3a287830fb21084101854314be01140ec4025801a11dc0088001001209744098015801a017c07880d480230604006c0251062002400a80f31026000c41481fb0062003401b8039106e188c00883f9127900e612b826504c20a0c11c403780120054079800d102608d4032400d801200540798813000620a401881ff103e0cac0fd87ff02de07040258211106e23bc31189df00da00e40b880fd04ee0032018c009002a03cc4108031126a204c01b80b5106d00de0048003105201c4004801501e620840188813000620a40fd826b0e1a1c4c4308723109e00dc40f805d046a20da01bc031001200540798813065a0ed402780c68063002400a80f31026000c41481fb010a1ffc1da804b106e32641498842802b0194001882900ce00243f68037010a005402a8031102624d407180578c4627fa02ac003105200dc00a80850fda019c0fa800909ae003416b8054802b019400a87ed0c4618fc64c86410f9a1d9c3c984b11609005601b881f010a1fb40328067002a015653e8812802b1fb431f8c99002a1d8c3c7826307f212c455d401590421fb444f84b1000620a4004833d09be135c13a87ed0c4607d42c48047002a1d14507840b00aa264c1ce821480ab0cf40e8845b031e01b44f38214806f1fb403286230c7e019c00188290012326403980311026038c01b89a50e1a1c54389884510c225a4427875b0f9a0b1c5de8aad0c8211fc02c403780120094001882900ce01cc018881306561fb4071838500ca18fc64c862307f212c401b810100ae137c27882a30dc201543b1878f15750156112861d00f2156457380550f261ebc0294079908e05940cd80be806307d419f82d7001a09b4142842b0062089c1b1407380ca18fc64c87ed104201cc40980e301a101ce41080650fda01cc19986230792257430e84b10202137c00a871b0e8a0ecc07b401589620fe400a407380ce01e2006c18f031201dc039816902d610ac005800c802b21243c8801501b101c612b82650451019e03287ed0af6037427a8623048e1902032c009000620a441b8257047a04bc114404f8b66169c196862f00120ed4093811105be013a02cc22101262ee402c814280bb095c0824053844a01fc33d8847144e17440ba86f70bda02745584025804a0b0a014c0090fe6093407d8028809f082c143403d8b7a05b2012c03d001200944098051009e207a028c92300b603ea027c5b1009e208442180ab0f8d013e004824d047e09ec607804f01f609fc137800b0855009601280ff007b002401e400b8c72002a027c0090482043c146819d049a071c016c0090922091401681a8805727540af817c804b1ffc161802b001207ec0268025027e048c0258c99010a20dc409832b0c462dd43e387cd0e46227c3c9804f10420ed40888a5f027205d40af816102fa05dc0b6856b01ca2b92027c00903f6012c41b862304220e741e083ff039e04a2025c25704e500ae0018009005620a401ec83704ae0964114402b90520084015403b81f2042a01cc29903f218ec31c8077085500ae4098b750fa61c5c04287ed109a023c065811c804b09f4062401d803a000600087fe8047010c0e980388003000c4148009038200044188085106e1fb4257802507f217ac03c881301c60cac01584d709b2139401b803b1042008c10d8a708047068c111842b004603b201dc4590c3a2a040778153170614d4021803982862934210403781c61f843ec871710921e442b38aba8057038c22c83f9095e187400489790d4a1d8c3b687690ece010c430889f00d61d243ad878504d2105c2f280ce804b20c400087ed095e004c04285d507f211642f5844f00f2204c071832b013602b438b8266804705ac23887b90fe614b414181f107ca02240bf83928003000400ec181106100063ff883107f20074490800901e6204c042883708b20004274897d0ed21d9c3a4875b0f0a105c3d38bc70a8614ec2068199053500060018829001207040f683e7000207b40e788ef078203f403680530512063a000c009038207b41f3839d08b20fe4079881300d22084011803708421d0c3a28723113e21243c88a8102a6034c0ba8a5f016600940008225016d0096059862f0012084c032897b046e211a011c1ed003e03f40a781ef024a075a00fc1b503e5007641883f90aae000c4148009038224840798813010a060c22c801d01d213a44be86a50ed200dc4278884803b01340e081ed07ce046c01b804f084223bc3a18821113e2ff200bc47914be0a2a004c01f00120c1400b88210046204c00e833f132e) (q (ReplayFast.packedGroup 6 0x144409800b001a001441b800f04be1fb2007c009058605ec410862f002100160038009000601444098013000a085c3f64005845e002c002800c800f0b0c001800f000e1fb2007c0030012014440980190025000e0008831103e00540078813000617541274003802a0b0c00080090ffe070400b80030fda060c5af84b7052a012407a81a1051e07740d588270059000e00a80170baa003400788130246002c09981c901b6006c41080a100061b1438687810f5608045f48915179e20ec5bf8119044a169c423401b8016204c06d80ef0e9e026a00bc7ff001e204c19580150aae048c0058001001a20dc3118b730f8e1f4c3e68723113e1c5c3c9808f0fda310c00b8821076a02f408880ef02a60e242ec815f02fa00f43d24017801a0b0c00481c10566040a00ac81f001e204c00b81230002006c3f6801504d62084386862f076a218444f82f30cce04545af852100c5005600d87ed001e204c0918015106e002431b809708d612dc0f18197009207dc413401b801e204c00b80198016097c0064017801e204c09180150ffe20dc00b87ed00120b0c0e0800d08d612dc0378049003e06840ee814d028a209c10884a3032e06dc21282a0802f0034007881302460004005801710420ed4317832b0392036c4268b5f0e1a1c5420088610e46227c4b484ab08f202f40888be90416018200bc0090ffe073c00b87ed009200ba00bc00b001e204c06d800d0392048c00a88370966116400186c50e1a1e043d5813d028605445f4891510762f3c08c8043044a2e0c5b5884680070034161800908b2002c06d81c90ffe07040018861002e25dc03d878d0f0e010c38b806b0eb62454134821b0b4a088c41387f2802f227c430800d08b212cc00580db03920cac26b84ed09ba1fcc2d280170d8e1b2c36788410eb61e1408989150bda2db4029866102320bca00bc861001a1164259800b01b6072419580030002002409e814302a22fa408c804315ca09a43da8717003a245200ac32b0016000400680090c7e188c5b987c70fa62184391889f0e2e023c3f6801510420ed405e811101de054c1c4859316be14840af802b096e128c0728115035a082c1b940158586002400682b30419003e0048021103e00544ae800f1041005600a8837001a002440f825d0042002c0e4846b0966011c00b86c50e861e044748141145a102c046401788d6005c410802104ea16240a380810c1a18540d880fb03be057200bc009067e078c0ca8028802b002412e800d001613bc618401188d612dc0958bc90946102c29089990f3e14da003c04d096e04ac00381db05c5002e1618009001a002c00c8015004a0a44028803910260cb40348013126a004400b894b16aa1e3c3cc82ff06221e6c44f8717004e2a040898bd110a9005e2ab8069065a00342d286550c1e006c540801680371f843ec87170f22006c1aa40178b4e16cc2ea862f001a297c29b80c118e2087452485f3008231943da40118012006400a802500a2004c1488229102601a401c832d0c5e002c00683650002005c2d282390c9612fc23682190076254c1f98bbd0f1e1e643c9889f0e2e1be43d78a8114be044c5e8801102e619ec346855b02a9005e0048019002a00941488655102e01dc308801304ea00e41c280168037032c0c540178b12005c0c881e7185d005e32a86330c1a090c0c980c8802b207c0068019002e002401280390c5e0a44005861d076a0ccc1e4801b1026008c2d281a503ca00c44308723113e0ecc23c893101a605d400a824b02321a82018c70d0f1e26945de80cb07e60a72011c00d12ba0ed413a862f0caa18342c481cb010212cc0238250803700940048030802f207c0058019004a002401c80350b4a00844098017076a0cb4006899301221f8422f87170e42044c00d4017801200640128039076a002c0068021006a07940d285a510260cb4091863f07a6116400b870d0e861e043c787ab0226052c01187e10e4200da011c00d08b217b42e885f5029612cc00080091502034c0198315059a2ee421a8c1c802f003422c84b3076a18bc00488610e46227c1d984791262297c0a980d302ea0464290842b0eba056c56a820b1286005c60d80df004500d600680190016002401280390c5e0e1414881330002195440f87ff0c1e18d440b81c100ee068c06481a70342021c14b803b054200d424b818d08b20fcc0ad813115aa12a4393840b0ad900e61488821038618dc3f98299047200ec141816b07ca07a40c6403788f201d410f4019906e009400c800900a2204c07f8013003100ce00680090a86052c2fa81d306290076112807f0d021ac200cc837103e009400e85b100120084409800d0ffe00cc41083b50106210c26d87c7025a0062019c0090382003415980ec803b20dc0128009003a204c018c10d02cd0076117800d0012207c0908821056607840b7400b803a00c400e87ed00160024006825d106e207c01987ff05660262019c03f1025002e00e800b0063002400682b302ad002e005801d8fda009414881628017002c3f6800d003a164401787fe8017002412e88130002207c19588370c4608bc006812110421fb40f68031095600942c880cd03fa135c0de842b0c72002c64c82b3026a015c49e820707da0fec38d839d02b100c60f68623045e002400685b108b200540128591019a) (ReplayFast.packedGroup 0 0x11062001c00180130012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h36 h43 h50 h56 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u107 := (R (R (R Z4144 u43 43) u60 60) u124 124)
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,Z808,(R u50 Z1732 50),(R u57 Z2924 57)⟩,⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z993 u52 52),Z2135,Z3323⟩,⟨Z479,(R u56 Z1191 56),Z2359,Z3525⟩,⟨(R Z676 u30 30),(R (R Z1392 u92 92) u123 123),(R Z2642 u123 123),Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4062 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u50 Z868 50),(R (R u36 Z1844 36) u52 52),Z3105⟩,⟨(R u71 Z361 71),Z1038,(R (R u107 Z2217 107) u123 123),Z3382⟩,⟨(R (R Z519 u3 3) u43 43),Z1222,Z2382,Z3579⟩,⟨(R u7 Z723 7),Z1555,(R u101 Z2745 101),Z3789⟩⟩,⟨⟨Z158,Z902,(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z415 65),(R Z1100 u30 30),(R u37 Z2278 37),Z3427⟩,⟨(R Z571 u28 28),(R u121 Z1270 121),(R Z2460 u64 64),Z3651⟩,⟨Z765,Z1581,(R u50 Z2772 50),Z3861⟩⟩,⟨⟨Z266,Z947,(R (R (R Z2058 u100 100) u103 103) u120 120),(R u63 Z3231 63)⟩,⟨Z455,(R u7 Z1145 7),Z2336,Z3467⟩,⟨Z609,(R (R Z1339 u94 94) u122 122),(R u121 Z2529 121),Z3706⟩,⟨Z787,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z2856 u103 103) u120 120) u127 127),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z817 1),(R (R (R Z1762 u97 97) u100 100) u114 114),(R u57 Z2928 57)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z999,(R Z2142 u58 58),Z3327⟩,⟨Z483,(R u56 Z1197 56),Z2366,Z3534⟩,⟨(R Z701 u94 94),(R Z1470 u30 30),(R (R (R (R Z2699 u100 100) u114 114) u120 120) u124 124),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4076 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z876,(R u101 Z1901 101),(R u57 Z3112 57)⟩,⟨(R u71 Z366 71),Z1054,(R (R u107 Z2222 107) u123 123),Z3388⟩,⟨(R u107 Z526 107),Z1235,(R u107 Z2409 107),Z3596⟩,⟨(R u71 Z736 71),Z1559,(R u56 Z2755 56),Z3823⟩⟩,⟨⟨Z178,Z917,(R u101 Z1939 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z436,Z1121,Z2299,Z3434⟩,⟨Z577,(R u121 Z1277 121),Z2473,Z3656⟩,⟨Z771,Z1590,(R (R Z2801 u114 114) u120 120),Z3874⟩⟩,⟨⟨Z284,Z956,(R (R Z2086 u33 33) u43 43),(R (R u63 Z3235 63) u64 64)⟩,⟨Z459,(R u71 Z1163 71),Z2342,Z3503⟩,⟨Z631,(R Z1362 u28 28),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3712⟩,⟨Z794,(R (R Z1654 u92 92) u94 94),(R u56 Z2869 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4029,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),(R u36 Z1825 36),(R u121 Z2941 121)⟩,⟨(R u7 Z338 7),Z1019,(R Z2164 u122 122),Z3335⟩,⟨Z488,(R u56 Z1201 56),Z2370,Z3566⟩,⟨Z705,Z1489,(R u37 Z2710 37),Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4137 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u50 Z880 50),(R u37 Z1907 37),(R u57 Z3123 57)⟩,⟨Z386,Z1064,(R u36 Z2238 36),Z3395⟩,⟨(R Z540 u67 67),(R u57 Z1245 57),Z2435,Z3616⟩,⟨(R u71 Z745 71),Z1564,(R u56 (R u50 Z2764 50) 56),Z3829⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z926,Z2011,(R (R Z3206 u94 94) u122 122)⟩,⟨Z444,(R Z1127 u94 94),(R u101 Z2320 101),Z3443⟩,⟨Z594,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2485,Z3663⟩,⟨Z775,(R Z1605 u127 127),(R u63 (R u56 Z2808 56) 63),Z3878⟩⟩,⟨⟨Z289,(R Z968 u67 67),(R u121 (R u107 Z2102 107) 121),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨Z467,(R u71 Z1172 71),Z2346,Z3509⟩,⟨(R Z647 u69 69),(R Z1366 u28 28),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3742⟩,⟨Z798,(R (R Z1658 u92 92) u94 94),(R u56 (R Z2882 u52 52) 56),(R (R Z3977 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,Z859,(R u36 Z1840 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u7 Z342 7),Z1024,(R Z2169 u122 122),Z3341⟩,⟨Z496,Z1210,Z2374,Z3572⟩,⟨(R u7 Z714 7),(R Z1497 u94 94),(R u101 Z2729 101),Z3783⟩⟩,⟨⟨Z152,Z891,(R u37 Z1913 37),(R u121 Z3149 121)⟩,⟨(R u1 Z395 1),Z1076,(R u107 Z2256 107),Z3412⟩,⟨(R Z567 u28 28),(R u57 Z1253 57),Z2450,Z3620⟩,⟨Z758,(R u63 Z1569 63),(R u56 Z2768 56),Z3835⟩⟩,⟨⟨Z261,(R Z938 u3 3),(R u56 (R u36 Z2028 36) 56),(R u63 Z3225 63)⟩,⟨Z451,(R u7 Z1135 7),Z2330,Z3452⟩,⟨(R Z598 u92 92),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 (R u50 Z2493 50) 57),Z3674⟩,⟨Z779,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u63 Z2817 63),Z3882⟩⟩,⟨⟨(R Z295 u69 69),Z976,Z2122,Z3318⟩,⟨Z473,Z1182,Z2351,Z3515⟩,⟨Z654,(R Z1388 u92 92),Z2623,Z3754⟩,⟨Z802,(R u50 (R u36 Z1726 36) 50),(R u57 Z2920 57),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,Z809,Z1756,(R u57 Z2925 57)⟩,⟨(R u71 Z320 71),(R (R Z994 u28 28) u52 52),(R Z2138 u58 58),Z3324⟩,⟨Z480,Z1193,Z2361,Z3528⟩,⟨(R Z678 u30 30),(R Z1393 u123 123),(R Z2644 u123 123),Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,Z869,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u71 Z362 71),(R Z1044 u5 5),(R (R u107 Z2219 107) u123 123),Z3384⟩,⟨Z522,Z1225,(R u63 Z2385 63),Z3589⟩,⟨(R u7 Z725 7),Z1556,Z2748,Z3792⟩⟩,⟨⟨(R u36 Z159 36),Z904,(R u101 Z1936 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z418 65),(R Z1102 u30 30),(R u37 Z2281 37),Z3428⟩,⟨(R Z572 u28 28),(R u121 Z1271 121),(R Z2461 u64 64),Z3652⟩,⟨Z768,Z1582,Z2788,Z3866⟩⟩,⟨⟨Z267,Z948,Z2064,(R (R u63 Z3232 63) u64 64)⟩,⟨Z456,(R u7 Z1146 7),Z2339,Z3469⟩,⟨(R Z621 u5 5),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2532 121),Z3707⟩,⟨Z788,Z1641,(R (R (R Z2857 u103 103) u120 120) u127 127),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4019,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z823 1),Z1765,(R (R u57 Z2929 57) u58 58)⟩,⟨Z334,Z1012,(R Z2143 u58 58),Z3328⟩,⟨Z484,(R u56 Z1198 56),Z2367,Z3545⟩,⟨(R Z702 u94 94),(R Z1472 u30 30),Z2700,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4077,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 Z877 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z367 71),Z1056,Z2223,Z3390⟩,⟨(R u107 Z529 107),(R u57 Z1239 57),(R u107 Z2415 107),Z3613⟩,⟨(R u71 Z739 71),(R u63 Z1560 63),(R u56 Z2757 56),Z3826⟩⟩,⟨⟨Z179,Z919,(R u101 Z1940 101),Z3186⟩,⟨Z440,(R Z1123 u94 94),(R u101 Z2311 101),Z3436⟩,⟨Z579,(R u121 Z1279 121),Z2474,Z3658⟩,⟨Z772,Z1591,(R (R Z2802 u114 114) u120 120),Z3875⟩⟩,⟨⟨Z285,Z958,(R u121 (R u107 Z2093 107) 121),(R (R u63 Z3236 63) u64 64)⟩,⟨Z460,(R u71 Z1167 71),Z2343,Z3505⟩,⟨Z635,(R Z1363 u28 28),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3713⟩,⟨Z795,(R (R Z1655 u92 92) u94 94),(R u56 Z2875 56),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4031 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z847 65),(R u36 Z1831 36),(R u121 Z2942 121)⟩,⟨(R u7 Z339 7),(R Z1021 u92 92),(R Z2166 u122 122),Z3337⟩,⟨Z490,(R u56 Z1202 56),Z2371,Z3568⟩,⟨(R u7 Z707 7),(R Z1494 u94 94),(R u37 Z2716 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4150 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 Z882 50),(R u37 Z1909 37),(R u121 Z3136 121)⟩,⟨Z387,Z1067,(R u36 Z2241 36),Z3397⟩,⟨Z546,(R u57 Z1248 57),Z2437,Z3617⟩,⟨(R u71 Z746 71),Z1565,(R u56 (R u50 Z2765 50) 56),Z3830⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z928,(R u36 Z2022 36),(R (R Z3207 u94 94) u122 122)⟩,⟨Z446,(R Z1128 u94 94),(R u101 Z2322 101),Z3445⟩,⟨(R Z595 u92 92),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2487,Z3665⟩,⟨Z776,Z1606,(R u56 Z2810 56),Z3879⟩⟩,⟨⟨Z290,(R Z969 u67 67),(R u121 (R u107 Z2106 107) 121),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨Z469,(R u71 Z1174 71),Z2347,Z3510⟩,⟨(R Z651 u69 69),Z1367,Z2594,Z3746⟩,⟨Z799,Z1712,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4043,(R u1 Z44 1),(R u1 Z44 1)⟩,Z864,(R (R u36 Z1841 36) u52 52),(R u63 (R u57 Z3010 57) 63)⟩,⟨(R u7 Z343 7),Z1025,(R u107 Z2205 107),Z3372⟩,⟨Z499,Z1213,Z2375,Z3574⟩,⟨(R u7 Z716 7),(R Z1498 u94 94),(R u101 Z2732 101),Z3784⟩⟩,⟨⟨(R u36 Z154 36),Z892,(R u37 Z1915 37),(R u121 Z3150 121)⟩,⟨(R u1 Z398 1),Z1080,Z2262,Z3417⟩,⟨Z568,(R u57 Z1254 57),(R Z2456 u64 64),Z3644⟩,⟨Z759,(R u63 Z1571 63),(R u56 Z2769 56),Z3837⟩⟩,⟨⟨Z263,(R Z940 u3 3),(R u36 Z2029 36),(R u63 Z3228 63)⟩,⟨Z452,(R u7 Z1137 7),Z2332,Z3454⟩,⟨Z599,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 (R u50 Z2497 50) 57),Z3677⟩,⟨Z780,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u63 Z2821 63),Z3883⟩⟩,⟨⟨(R Z296 u69 69),Z982,Z2124,Z3319⟩,⟨Z476,Z1184,Z2354,Z3519⟩,⟨Z656,(R (R Z1389 u92 92) u123 123),Z2630,Z3755⟩,⟨Z803,(R u50 (R u36 Z1728 36) 50),(R u57 Z2921 57),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4008,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z811,(R (R (R Z1759 u97 97) u100 100) u114 114),(R u57 Z2926 57)⟩,⟨(R u71 Z321 71),(R (R Z995 u28 28) u52 52),(R Z2140 u58 58),Z3325⟩,⟨Z481,(R u56 Z1195 56),Z2362,Z3530⟩,⟨Z685,Z1447,(R Z2646 u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z873 50),(R u101 Z1891 101),(R u57 Z3110 57)⟩,⟨(R u71 Z363 71),(R Z1046 u5 5),(R (R u107 Z2220 107) u123 123),Z3385⟩,⟨(R u107 Z523 107),(R Z1231 u120 120),(R u63 Z2392 63),Z3591⟩,⟨Z728,(R u63 Z1557 63),Z2753,Z3801⟩⟩,⟨⟨(R u36 Z160 36),Z907,(R u101 Z1937 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z422 65),Z1112,(R u37 Z2285 37),Z3432⟩,⟨Z574,(R u121 Z1274 121),Z2464,Z3653⟩,⟨Z769,Z1584,Z2799,Z3868⟩⟩,⟨⟨(R Z269 u5 5),Z950,(R u57 Z2070 57),(R (R u63 Z3233 63) u64 64)⟩,⟨Z457,(R u7 Z1148 7),Z2340,Z3500⟩,⟨(R Z623 u5 5),Z1341,(R (R Z2537 u97 97) u114 114),Z3708⟩,⟨Z790,Z1642,(R u56 Z2862 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4025,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z827 1),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u121 Z2939 121)⟩,⟨(R u7 Z335 7),(R Z1017 u92 92),Z2144,Z3332⟩,⟨Z485,Z1199,Z2368,Z3563⟩,⟨(R Z703 u94 94),Z1473,(R u37 Z2703 37),Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,Z878,Z1905,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u71 Z368 71),Z1058,(R u36 Z2234 36),Z3392⟩,⟨(R u107 Z535 107),(R u57 Z1242 57),(R u107 Z2421 107),Z3614⟩,⟨(R u71 Z740 71),(R u63 Z1562 63),(R u50 Z2758 50),Z3827⟩⟩,⟨⟨Z181,Z921,(R u101 Z1941 101),Z3198⟩,⟨Z441,(R Z1124 u94 94),(R u101 Z2316 101),Z3437⟩,⟨Z583,(R u121 Z1280 121),Z2475,Z3660⟩,⟨Z773,(R Z1603 u127 127),(R (R Z2805 u114 114) u120 120),Z3876⟩⟩,⟨⟨Z287,Z961,(R u121 Z2096 121),(R u63 Z3237 63)⟩,⟨Z461,(R u71 Z1169 71),Z2344,Z3506⟩,⟨Z637,(R Z1364 u28 28),(R (R u50 Z2564 50) u52 52),Z3715⟩,⟨Z796,(R Z1656 u94 94),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z3957 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4034,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z849 65),(R u36 Z1836 36),(R u121 Z2943 121)⟩,⟨(R u7 Z340 7),(R Z1022 u92 92),(R Z2167 u122 122),Z3338⟩,⟨Z493,Z1203,Z2372,Z3569⟩,⟨(R u7 Z710 7),(R Z1495 u94 94),(R u37 Z2719 37),Z3780⟩⟩,⟨⟨⟨Z87,(R (R Z4159 u60 60) u124 124),Z87,Z87⟩,(R u50 Z883 50),(R u37 Z1910 37),(R u121 Z3137 121)⟩,⟨(R u1 Z389 1),(R Z1072 u69 69),(R u107 Z2250 107),Z3401⟩,⟨Z547,(R u57 Z1250 57),Z2439,Z3618⟩,⟨(R u71 Z748 71),(R u63 Z1566 63),(R u56 (R u50 Z2766 50) 56),Z3832⟩⟩,⟨⟨Z247,Z932,(R u56 (R u36 Z2023 36) 56),(R (R Z3209 u94 94) u122 122)⟩,⟨Z447,Z1129,Z2325,Z3446⟩,⟨(R Z596 u92 92),(R (R Z1312 u28 28) u58 58),Z2488,Z3666⟩,⟨Z777,Z1614,(R u63 (R u56 Z2811 56) 63),Z3880⟩⟩,⟨⟨Z291,Z970,(R u121 Z2109 121),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨Z470,(R u71 Z1175 71),Z2348,Z3512⟩,⟨Z652,Z1378,(R Z2615 u52 52),Z3752⟩,⟨Z800,(R u36 Z1723 36),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,Z865,(R (R u36 Z1842 36) u52 52),(R u63 (R u57 Z3012 57) 63)⟩,⟨(R u7 Z344 7),Z1028,(R u107 Z2211 107),Z3373⟩,⟨Z505,Z1219,Z2376,Z3575⟩,⟨(R u7 Z719 7),Z1553,(R u101 Z2736 101),Z3786⟩⟩,⟨⟨Z155,Z895,Z1931,(R Z3155 u127 127)⟩,⟨(R u1 Z401 1),(R Z1098 u30 30),(R (R Z2275 u100 100) u124 124),Z3424⟩,⟨(R Z569 u28 28),(R u121 Z1265 121),(R Z2458 u64 64),Z3645⟩,⟨Z761,(R u63 Z1572 63),(R u50 Z2770 50),Z3841⟩⟩,⟨⟨Z264,(R Z943 u3 3),(R u56 (R u36 Z2030 36) 56),(R u63 Z3229 63)⟩,⟨Z453,(R u7 Z1139 7),Z2333,Z3456⟩,⟨Z602,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2503 57),Z3701⟩,⟨Z782,(R (R Z1630 u30 30) u64 64),(R u63 Z2824 63),Z3884⟩⟩,⟨⟨(R u7 Z304 7),(R Z991 u28 28),Z2126,Z3321⟩,⟨Z477,Z1187,Z2356,Z3521⟩,⟨(R Z673 u30 30),(R (R Z1390 u92 92) u123 123),Z2636,Z3756⟩,⟨Z804,(R u50 Z1729 50),(R u57 Z2922 57),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4014 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u57 Z2927 57)⟩,⟨(R u71 Z330 71),(R (R Z996 u28 28) u52 52),(R Z2141 u58 58),Z3326⟩,⟨Z482,Z1196,Z2365,Z3531⟩,⟨(R Z699 u94 94),(R Z1469 u30 30),(R (R (R (R Z2694 u100 100) u114 114) u120 120) u124 124),Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,Z875,(R u101 Z1892 101),(R u57 Z3111 57)⟩,⟨(R u71 Z365 71),Z1051,(R (R u107 Z2221 107) u123 123),Z3386⟩,⟨Z525,(R Z1233 u120 120),(R (R Z2404 u39 39) u43 43),Z3593⟩,⟨(R u71 Z733 71),Z1558,(R u56 (R u50 Z2754 50) 56),Z3803⟩⟩,⟨⟨(R u36 Z161 36),(R Z913 u114 114),(R u101 Z1938 101),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u65 Z424 65),Z1115,(R u37 Z2291 37),Z3433⟩,⟨Z576,(R u121 Z1276 121),Z2471,Z3654⟩,⟨Z770,Z1585,(R (R Z2800 u114 114) u120 120),Z3873⟩⟩,⟨⟨(R Z270 u5 5),Z952,(R u57 Z2074 57),(R (R u63 Z3234 63) u64 64)⟩,⟨Z458,(R u71 Z1161 71),Z2341,Z3501⟩,⟨Z628,Z1358,(R u50 Z2560 50),Z3710⟩,⟨Z791,(R (R Z1653 u92 92) u94 94),(R u56 Z2863 56),Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,(R u65 Z840 65),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u121 Z2940 121)⟩,⟨(R u7 Z336 7),(R Z1018 u92 92),Z2150,Z3333⟩,⟨Z486,(R u56 Z1200 56),Z2369,Z3564⟩,⟨(R Z704 u94 94),Z1487,(R u37 Z2706 37),Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 Z879 50),(R u37 Z1906 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u71 Z370 71),Z1060,Z2236,Z3394⟩,⟨(R u107 Z538 107),(R u57 Z1244 57),(R (R Z2432 u103 103) u127 127),Z3615⟩,⟨(R u71 Z742 71),(R u63 Z1563 63),(R u50 Z2760 50),Z3828⟩⟩,⟨⟨Z184,Z922,Z1957,(R Z3205 u122 122)⟩,⟨Z443,(R Z1126 u94 94),(R u101 Z2317 101),Z3439⟩,⟨(R Z593 u92 92),Z1288,Z2483,Z3661⟩,⟨Z774,(R Z1604 u127 127),Z2806,Z3877⟩⟩,⟨⟨Z288,(R Z966 u67 67),(R u121 Z2100 121),Z3306⟩,⟨Z462,(R u71 Z1171 71),Z2345,Z3508⟩,⟨Z644,(R Z1365 u28 28),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3733⟩,⟨Z797,(R Z1657 u92 92),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4035,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z856 65),(R (R u36 Z1839 36) u52 52),(R u121 Z2944 121)⟩,⟨(R u7 Z341 7),Z1023,(R Z2168 u122 122),Z3339⟩,⟨Z494,Z1209,Z2373,Z3570⟩,⟨(R u7 Z713 7),(R Z1496 u94 94),Z2722,Z3782⟩⟩,⟨⟨⟨Z141,(R (R Z4165 u60 60) u124 124),Z141,Z141⟩,(R u50 Z884 50),(R u37 Z1912 37),(R u121 Z3138 121)⟩,⟨(R u1 Z392 1),(R Z1075 u69 69),(R u107 Z2253 107),Z3408⟩,⟨Z548,(R u57 Z1251 57),Z2444,Z3619⟩,⟨(R u71 Z751 71),(R u63 Z1568 63),(R u56 Z2767 56),Z3833⟩⟩,⟨⟨Z259,Z935,(R u56 Z2025 56),(R (R Z3210 u94 94) u122 122)⟩,⟨Z450,(R u7 Z1132 7),Z2329,Z3449⟩,⟨(R Z597 u92 92),(R (R Z1313 u30 30) u58 58),(R u57 (R u50 Z2490 50) 57),Z3670⟩,⟨Z778,(R (R Z1627 u28 28) u30 30),(R u63 (R u56 Z2815 56) 63),Z3881⟩⟩,⟨⟨Z293,Z971,Z2117,Z3317⟩,⟨Z472,Z1177,Z2349,Z3514⟩,⟨Z653,Z1381,(R Z2616 u52 52),Z3753⟩,⟨Z801,(R u50 (R u36 Z1724 36) 50),(R u57 Z2919 57),Z3984⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R Z4047 u60 60) u124 124),Z61,Z61⟩,Z866,(R (R u36 Z1843 36) u52 52),(R u57 Z3014 57)⟩,⟨Z360,Z1032,(R u107 Z2214 107),Z3380⟩,⟨(R (R Z515 u3 3) u43 43),Z1220,Z2377,Z3577⟩,⟨(R u7 Z720 7),Z1554,(R u101 Z2740 101),Z3787⟩⟩,⟨⟨(R u36 Z156 36),Z901,(R u101 Z1933 101),Z3158⟩,⟨Z410,Z1099,Z2276,Z3425⟩,⟨(R Z570 u28 28),(R u121 Z1268 121),(R Z2459 u64 64),Z3647⟩,⟨Z764,Z1580,(R u50 Z2771 50),Z3854⟩⟩,⟨⟨Z265,Z945,(R u56 Z2031 56),(R u63 Z3230 63)⟩,⟨Z454,(R u7 Z1141 7),Z2335,Z3458⟩,⟨Z605,(R (R Z1338 u92 92) u122 122),(R u121 Z2525 121),Z3703⟩,⟨Z785,(R (R Z1631 u28 28) u64 64),(R (R (R Z2853 u103 103) u120 120) u127 127),Z3885⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z992 u28 28) u52 52),Z2128,Z3322⟩,⟨Z478,(R u56 Z1189 56),Z2358,Z3524⟩,⟨(R Z675 u30 30),(R (R Z1391 u92 92) u123 123),(R Z2641 u123 123),Z3757⟩,⟨Z806,Z1730,(R u57 Z2923 57),(R (R Z3996 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
