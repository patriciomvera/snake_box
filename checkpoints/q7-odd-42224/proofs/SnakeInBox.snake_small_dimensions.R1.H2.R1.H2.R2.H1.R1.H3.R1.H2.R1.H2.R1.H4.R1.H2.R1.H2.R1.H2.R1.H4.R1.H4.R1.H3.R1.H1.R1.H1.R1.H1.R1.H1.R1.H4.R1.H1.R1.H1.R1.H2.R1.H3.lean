import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2375156 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13893107776) (lf 286739) (lf 286739)) (lf 1384489) (lf 6510223433) (lf 3277083)) (node (lf 1695889) (lf 16040452263) (lf 141302345474265) (lf 3375445)) (node (lf 32437539397651) (lf 1126004372998078618) (lf 59930565189677) (lf 11543085063)) (node (lf 123705863938201) (lf 6778593349) (lf 1007707) (lf 105564391079976))) (node (node (node (lf 11074084997) (lf 2031811) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 136903761928345) (lf 3522857)) (node (lf 11879456905) (lf 97318524526761) (lf 59930430971941) (lf 3473761)) (node (lf 2214830107) (lf 35738356244535) (lf 139104127393965) (lf 1695879)) (node (lf 11476967587) (lf 12101532526851584983048) (lf 140754468831452) (lf 13087637548))) (node (node (node (lf 40133852209157) (lf 2031695) (lf 40133852209157) (lf 40133852209157)) (lf 129205167055019) (lf 6510321693) (lf 3506491)) (node (lf 1946361861) (lf 12550840499) (lf 9076870067985174806694) (lf 3457393)) (node (lf 4228112407) (lf 106115691372703) (lf 1657385143260479568) (lf 102264782405656)) (node (lf 125905692565667) (lf 1794253) (lf 3227907) (lf 1695924))) (node (node (lf 24740957921293) (lf 1062946280693907596) (lf 1135030266232406172) (lf 3375433)) (node (lf 711652314142883974) (lf 1396146124410372118) (lf 1049465172316979368) (lf 3473789)) (node (lf 35736342732817) (lf 141300197744817) (lf 1126035161941164210) (lf 102265050841116)) (node (lf 8412526040113757855876) (lf 15906480325) (lf 3326221) (lf 138550679928886)))) (node (node (node (node (lf 1335429) (lf 16644571200) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 123709085556881) (lf 3457315)) (node (lf 1695903) (lf 35737416622121) (lf 141302345375905) (lf 3359063)) (node (lf 50031738707987) (lf 35738222026781) (lf 8389501005) (lf 12214255623)) (node (lf 106113677861009) (lf 125907571875973) (lf 16980598971) (lf 11274936360))) (node (node (node (lf 882795696314450053) (lf 13893173320) (lf 882795696314450053) (lf 882795696314450053)) (lf 25841543503907) (lf 6376087579) (lf 3326251)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 13134568224772871192612) (lf 3375461)) (node (lf 88521223397517) (lf 4362592287) (lf 7449960495) (lf 15301927012)) (node (lf 1351717) (lf 8560262142083443769540) (lf 210014909087806) (lf 123156845821996))) (node (node (node (lf 79790579942186610048679940) (lf 125359358771296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 33538393350181) (lf 8389369885) (lf 3326269)) (node (lf 1243008891927805956) (lf 12282388643) (lf 57731139051561) (lf 3359091)) (node (lf 12819112095) (lf 864796144299327646) (lf 1657384043480219696) (lf 109961363914776)) (node (lf 125905692598437) (lf 1925315) (lf 3293443) (lf 2031796))) (node (node (lf 112710479126669) (lf 4228259887) (lf 6510338079) (lf 3490121)) (node (lf 2214797335) (lf 855784546461073558) (lf 7449960491) (lf 3383707)) (node (lf 53328528744465) (lf 140750441922720) (lf 141303956185305) (lf 109961632350236)) (node (lf 10846892702916925472774) (lf 663631) (lf 3260687) (lf 109963645616186)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 119860928987282) (lf 3260711)) (node (lf 5435957261) (lf 26941055115281) (lf 1859683) (lf 3490135)) (node (lf 102815008792731) (lf 68723570860061) (lf 68726792429613) (lf 12885426183)) (node (lf 8265006124671624741008) (lf 1630279) (lf 1711436586065690716) (lf 15436415016))) (node (node (node (lf 319495) (lf 16644636744) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 14698569883) (lf 3359031)) (node (lf 10403111059) (lf 864788446912544912) (lf 1062977070778040484) (lf 3506533)) (node (lf 120956816408716) (lf 4228341807) (lf 131407344681134) (lf 2031751)) (node (lf 24741763391493) (lf 8560262142083443769480) (lf 141304224751809) (lf 138550008840236))) (node (node (node (lf 92919001325701) (lf 15436906596) (lf 92919001325701) (lf 92919001325701)) (lf 95119232770189) (lf 139103322218701) (lf 3440961)) (node (lf 30238650343447) (lf 12148162724) (lf 128108608659625) (lf 3252619)) (node (lf 12819095703) (lf 1581121) (lf 203417839222834) (lf 125354526933016)) (node (lf 99517413499013) (lf 5436448837) (lf 3449251) (lf 12214362166))) (node (node (lf 918828891648401540) (lf 7449600047) (lf 778271) (lf 3244363)) (node (lf 1261025489527685128) (lf 1107989974220062870) (lf 15906726059) (lf 3506559)) (node (lf 87046200935750735069642768) (lf 581699) (lf 136905708339416) (lf 125354795368476)) (node (lf 100617059377319) (lf 1712335) (lf 3277077) (lf 125356808634426)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 22952001558) (lf 3408169)) (node (lf 5436088337) (lf 35737416572945) (lf 15772475619) (lf 3318163)) (node (lf 120409073868947) (lf 68723570745373) (lf 139104127639725) (lf 1597575)) (node (lf 2886000675) (lf 1646665) (lf 141304224653533) (lf 100067101294636))) (node (node (node (lf 1368199) (lf 15301640271) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 8389369947) (lf 3506487)) (node (lf 945853788618670227) (lf 3691405347) (lf 9076870068535266394278) (lf 3285391)) (node (lf 4228128799) (lf 106115691405495) (lf 7449976881) (lf 92369177608216)) (node (lf 95119098552483) (lf 876623) (lf 141304157438144) (lf 1474627))) (node (node (node (lf 110512261243017) (lf 16913318012) (lf 110512261243017) (lf 110512261243017)) (lf 130304007577765) (lf 1135030266232520908) (lf 3547567)) (node (lf 3691241495) (lf 1482916) (lf 136904835899593) (lf 3375485)) (node (lf 53328528793625) (lf 1441187619047702560) (lf 2056419) (lf 92369446043676)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 3227913) (lf 123157516910646))) (node (node (lf 9961593105864873607174) (lf 11745452199) (lf 1585320401457348688) (lf 3178833)) (node (lf 972865490711134344) (lf 94905178124558541550665754) (lf 7315742821) (lf 10469212167)) (node (lf 106113677910169) (lf 1728707) (lf 8389615723) (lf 94569274638376)) (node (lf 127005875364007) (lf 1712209) (lf 3490073) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123158187999296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 5436416017) (lf 3326235)) (node (lf 1302663) (lf 16040583343) (lf 123709890961569) (lf 3391829)) (node (lf 50029725442067) (lf 1126004372998013082) (lf 8389501029) (lf 11543830572)) (node (lf 106113677893777) (lf 6778626117) (lf 1007675) (lf 11274838056))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 136354476007624) (lf 3195179)) (node (lf 11879587985) (lf 106114751783085) (lf 13134568226422340206660) (lf 3490145)) (node (lf 1946378253) (lf 4362592315) (lf 1067481769849749676) (lf 15033171975)) (node (lf 15235063971) (lf 12101532530700077023240) (lf 8255299679) (lf 109962706092076))) (node (node (node (lf 22541666230281) (lf 2031823) (lf 22541666230281) (lf 22541666230281)) (lf 129205167022243) (lf 53332555702301) (lf 3522875)) (node (lf 237593) (lf 12148170915) (lf 1908841) (lf 3482023)) (node (lf 6375596055) (lf 105015911309487) (lf 1657385143260479536) (lf 105563317338136)) (node (lf 125906229436579) (lf 1925325) (lf 3252619) (lf 15033860192))) (node (node (lf 24740957888517) (lf 1062944631225090188) (lf 1826911) (lf 3408201)) (node (lf 819742003801809030) (lf 1396149973036613654) (lf 7449976939) (lf 3506557)) (node (lf 53328528777233) (lf 141300197744801) (lf 16712130791) (lf 105563585773596)) (node (lf 1368103) (lf 15906611405) (lf 3162383) (lf 105565599039546)))) (node (node (node (node (lf 1597573) (lf 138551351017536) (lf 1597573) (lf 1597573)) (lf 89464347790445215167578120) (lf 1008921229322191048) (lf 3309861)) (node (lf 1695919) (lf 3288719401) (lf 9445746397716005191840) (lf 3408215)) (node (lf 10404224882845128286226) (lf 68723839311931) (lf 8389500973) (lf 12214919222)) (node (lf 123705863905425) (lf 1026932878649893058) (lf 16846250171) (lf 13892911144))) (node (node (node (lf 1105927) (lf 123158724870216) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 12765696389844770185242) (lf 3391789)) (node (lf 1204243) (lf 106114751766673) (lf 13134568226422339960868) (lf 3391845)) (node (lf 87971467575436) (lf 34638576148527) (lf 909359) (lf 1884167)) (node (lf 24741763391523) (lf 7969930299079227113608) (lf 210014908956734) (lf 125355869110316))) (node (node (node (lf 79791760533807327459983364) (lf 15436873824) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 90673421238059478307651620) (lf 139103322218715) (lf 3350935)) (node (lf 1237015) (lf 12282388627) (lf 7047028777) (lf 3391859)) (node (lf 10671579287) (lf 864796144299262110) (lf 1007715) (lf 10201194520)) (node (lf 99517145063557) (lf 1925339) (lf 3326211) (lf 16912908412))) (node (node (lf 95118293049477) (lf 7449485359) (lf 6510338079) (lf 3539273)) (node (lf 1677910025) (lf 1107989974220161190) (lf 109412288176133265261609002) (lf 3408255)) (node (lf 53330676293657) (lf 140750441808032) (lf 1153058410315186392) (lf 10469629980)) (node (lf 10846928735012479320070) (lf 647239) (lf 3293455) (lf 12482895930)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 761925) (lf 3309863)) (node (lf 2214731785) (lf 3288703017) (lf 7181475939) (lf 3539287)) (node (lf 102814874558611) (lf 35738221912093) (lf 59930162339885) (lf 12886007872)) (node (lf 1335331) (lf 12027628456416746422278) (lf 1711436586065690684) (lf 16644374568))) (node (node (node (lf 581639) (lf 138551887888456) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 1810525) (lf 3408183)) (node (lf 14161207443) (lf 864788446912512144) (lf 1044961022799544484) (lf 3539301)) (node (lf 120957017759884) (lf 4228341791) (lf 131407076245678) (lf 16912449543)) (node (lf 55528357437477) (lf 8560262142083443753096) (lf 141304224555201) (lf 12215287862))) (node (node (node (lf 110511187370117) (lf 16644866148) (lf 110511187370117) (lf 110511187370117)) (lf 130303739125925) (lf 123709890863261) (lf 3473729)) (node (lf 2080579607) (lf 1482930) (lf 136904835915977) (lf 3449251)) (node (lf 1318945) (lf 35738356260913) (lf 2056439) (lf 15436283928)) (node (lf 125906229502117) (lf 5436448781) (lf 3482023) (lf 13087719478))) (node (node (lf 647185) (lf 11879702695) (lf 122610177917086) (lf 3260747)) (node (lf 87971199107208) (lf 9076653868811560468630) (lf 16846282987) (lf 3539327)) (node (lf 87046201075363972919820304) (lf 811075) (lf 140754200363224) (lf 15436316700)) (node (lf 127005875314855) (lf 1695943) (lf 3408153) (lf 15436562490)))) (node (node (node (node (lf 73733) (lf 1884227) (lf 73733) (lf 73733)) (lf 128104447385737) (lf 22951804950) (lf 3424553)) (node (lf 82209907429036952849055752) (lf 4362477609) (lf 15504007331) (lf 3375457)) (node (lf 981871590655615122) (lf 11658900734477227884572) (lf 139104127590605) (lf 13422362631)) (node (lf 6644097059) (lf 44535120453701) (lf 140754468946156) (lf 102266124582956))) (node (node (node (lf 1630343) (lf 15302516836) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 68725718605853) (lf 3522871)) (node (lf 1946361875) (lf 3691405331) (lf 8781695141208057757862) (lf 3375473)) (node (lf 6375612447) (lf 106115691405487) (lf 7449944113) (lf 94568200896536)) (node (lf 99517145063587) (lf 12175328519692063703106) (lf 141303889002688) (lf 1597620))) (node (node (node (lf 7379382255801213173892) (lf 16913465468) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130303739076749) (lf 1008927827197264028) (lf 3211591)) (node (lf 87421443301523) (lf 1499191) (lf 136904835899561) (lf 3391869)) (node (lf 53330676293663) (lf 11806208975238779502624) (lf 2056403) (lf 94568469331996)) (node (lf 8412526040113757855906) (lf 14027432133) (lf 3326217) (lf 125356540198966))) (node (node (lf 1187975) (lf 12819226795) (lf 1585320401457348640) (lf 3211601)) (node (lf 118757994471560) (lf 94905178124557991190806554) (lf 8389501035) (lf 10470088732)) (node (lf 123705863954585) (lf 1859779) (lf 8389615707) (lf 12080971816)) (node (lf 6715398561535624495238) (lf 5436448841) (lf 3522841) (lf 13087801408))))) (node (node (node (node (node (lf 1106053) (lf 125357211287616) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 6510223377) (lf 3522847)) (node (lf 1433735) (lf 8781505959783715651750) (lf 141302345441489) (lf 3424597)) (node (lf 50031738724379) (lf 1126002723126591642) (lf 7315693645) (lf 1474567)) (node (lf 123705863938193) (lf 6778560517) (lf 16980599019) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 1044931881915941000) (lf 123159866572952) (lf 3244331)) (node (lf 14027071633) (lf 106114751783081) (lf 13134568226422340206628) (lf 3514795)) (node (lf 6241361947) (lf 4362592311) (lf 1957999) (lf 15033491552)) (node (lf 11476983971) (lf 12101532530700077006856) (lf 7449862207) (lf 11543371820))) (node (node (node (lf 40133852274697) (lf 16912449615) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 68725987057693) (lf 3195197)) (node (lf 204805) (lf 12148170899) (lf 7047258185) (lf 3506545)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 1657385143260282928) (lf 10201096216)) (node (lf 99517413531813) (lf 1925327) (lf 3260675) (lf 15302295652))) (node (node (lf 9887797112474236461060) (lf 1062946280693858444) (lf 6510338139) (lf 3424585)) (node (lf 819742003734659206) (lf 11437260579116744491030) (lf 7315742763) (lf 3539325)) (node (lf 53330676293661) (lf 106115624206496) (lf 16712130743) (lf 10469531676)) (node (lf 30239321546787) (lf 14832738445) (lf 3211535) (lf 12482797626)))) (node (node (node (node (lf 1204359) (lf 13422362691) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 1008921229322190992) (lf 3211559)) (node (lf 927837191354318982) (lf 4362477615) (lf 9445746397716005126304) (lf 3424599)) (node (lf 10404368998033204142098) (lf 33539064438813) (lf 7315497005) (lf 12482723847)) (node (lf 123708011454617) (lf 918844288368394372) (lf 16846119099) (lf 123156577386536))) (node (node (node (lf 73735) (lf 125357748158536) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 14832853203) (lf 3457325)) (node (lf 221203) (lf 106114751733905) (lf 130307766132901) (lf 3424613)) (node (lf 120957017759898) (lf 34638576148511) (lf 131407411994799) (lf 1884295)) (node (lf 55528088969251) (lf 8560226109437932765320) (lf 210014103650366) (lf 15436447788))) (node (node (node (lf 84122371432581) (lf 16644833376) (lf 84122371432581) (lf 84122371432581)) (lf 90673421184014633310388236) (lf 123709890977949) (lf 3375425)) (node (lf 30238247673875) (lf 12550824099) (lf 136904835916005) (lf 3424627)) (node (lf 12819095707) (lf 864796144030826654) (lf 1007667) (lf 13892780056)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 3350935) (lf 102266795671606))) (node (node (lf 112710479093893) (lf 7449468971) (lf 778331) (lf 3162443)) (node (lf 18143619768329) (lf 1107989974220161174) (lf 16040960235) (lf 3441023)) (node (lf 53330676293649) (lf 1597507) (lf 140754200477928) (lf 13892812828)) (node (lf 100616656707747) (lf 778319) (lf 3326223) (lf 13893058618)))) (node (node (node (node (lf 1597603) (lf 15033983072) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 22817767492) (lf 3326247)) (node (lf 3288473609) (lf 4362477613) (lf 6778806307) (lf 3359067)) (node (lf 120407060603027) (lf 68723839311917) (lf 139104127639781) (lf 1597447)) (node (lf 2617548835) (lf 927851487757353094) (lf 1711436586065559612) (lf 138549740404776))) (node (node (node (lf 1122439) (lf 15033172047) (lf 1122439) (lf 1122439)) (lf 10994736881380318609451) (lf 6510321755) (lf 3424567)) (node (lf 12013756563) (lf 1466419) (lf 1062977070777794724) (lf 3359083)) (node (lf 1302559) (lf 4228309039) (lf 7449976937) (lf 16912539772)) (node (lf 55528088969221) (lf 647245) (lf 141303956119745) (lf 12483723322))) (node (node (node (lf 110512261111941) (lf 138553766936676) (lf 110512261111941) (lf 110512261111941)) (lf 130303739125901) (lf 139103322218653) (lf 3506497)) (node (lf 3691192343) (lf 12148162724) (lf 136904835915945) (lf 3187075)) (node (lf 35736342749213) (lf 35738356260897) (lf 2023651) (lf 16644243480)) (node (lf 125905692565637) (lf 7315497029) (lf 3547567) (lf 109963377180726))) (node (node (lf 647199) (lf 12819243183) (lf 1843297) (lf 3293515)) (node (lf 118757994471574) (lf 1531963) (lf 9224444023324234498218) (lf 10200743943)) (node (lf 106113677910173) (lf 1614019) (lf 2056315) (lf 16644276252)) (node (lf 127005338427555) (lf 1827023) (lf 3424537) (lf 16644522042)))) (node (node (node (node (lf 2483101701) (lf 1884355) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 136904298930377) (lf 3457321)) (node (lf 10805715085) (lf 3288670225) (lf 15772442787) (lf 3408225)) (node (lf 981886983952621714) (lf 11658900736126696652828) (lf 139104127590573) (lf 13422878792)) (node (lf 87650737709102135901454371) (lf 12101532530700077023300) (lf 140754468946140) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 1884239) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 6510321741) (lf 3359035)) (node (lf 204819) (lf 3959840803) (lf 9076843046387410583718) (lf 3408241)) (node (lf 2080595991) (lf 106115691405471) (lf 7449747505) (lf 12080840728)) (node (lf 125905424130211) (lf 1695949) (lf 3187075) (lf 13423247432))) (node (node (lf 1155085) (lf 792728653582860428) (lf 1135030266232520860) (lf 3227975)) (node (lf 100615582834835) (lf 1396149973036711974) (lf 128108474212521) (lf 3416479)) (node (lf 35736342732825) (lf 1441187619047604256) (lf 2056371) (lf 12080873500)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 3178765) (lf 15436529718))) (node (node (lf 1302673) (lf 16040452267) (lf 1585320401457250336) (lf 3293521)) (node (lf 1269787) (lf 855786745484361882) (lf 7315742765) (lf 11274616839)) (node (lf 88521223381137) (lf 1613893) (lf 8389615675) (lf 100066832859176)) (node (lf 8486322024707362447494) (lf 6510223437) (lf 3195163) (lf 109964048269376))))) (node (node (node (node (node (lf 1204357) (lf 15436611648) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 101553310987325458780586000) (lf 3178785)) (node (lf 1433759) (lf 1450033) (lf 141302345441441) (lf 3473749)) (node (lf 50029859659795) (lf 35738222026797) (lf 7315693613) (lf 1474695)) (node (lf 123708011454621) (lf 125907840344261) (lf 16980599003) (lf 109962437656616))) (node (node (node (lf 13221798021) (lf 13422420040) (lf 13221798021) (lf 13221798021)) (lf 1400875) (lf 6376104027) (lf 3309867)) (node (lf 14027202705) (lf 106114751766697) (lf 13134550210374361710628) (lf 3539297)) (node (lf 2214830093) (lf 4362592303) (lf 909419) (lf 15301640199)) (node (lf 8338730055520019054755) (lf 119310502125705) (lf 210014909087838) (lf 13892943916))) (node (node (node (lf 40134926082057) (lf 16913129596) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 8389369933) (lf 3277117)) (node (lf 237573) (lf 12550856883) (lf 7047258153) (lf 3539313)) (node (lf 10805829783) (lf 864796144299327662) (lf 1657385142991847472) (lf 13087473688)) (node (lf 95119098552453) (lf 1794243) (lf 3285391) (lf 1884340))) (node (node (lf 95118293082253) (lf 1433647) (lf 794719) (lf 3457353)) (node (lf 1253401) (lf 105015642841239) (lf 7449960547) (lf 3359103)) (node (lf 35736342700049) (lf 140750441922736) (lf 16577781943) (lf 13087506460)) (node (lf 30239724216359) (lf 15906480269) (lf 3244303) (lf 13087752250)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 14698569875) (lf 3227943)) (node (lf 1187857) (lf 35737416605737) (lf 9445746396616225063072) (lf 3473751)) (node (lf 87421711769747) (lf 68723570860077) (lf 68726792429645) (lf 12483354682)) (node (lf 8264866511433774596240) (lf 1026932878448541828) (lf 2072701) (lf 125355600674856))) (node (node (node (lf 188423) (lf 15436677192) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 14832853147) (lf 3522861)) (node (lf 1812127763) (lf 797232803100295312) (lf 1062977070778040516) (lf 3457381)) (node (lf 990879889489084556) (lf 4228341815) (lf 131407344877774) (lf 2031623)) (node (lf 55528357404707) (lf 8560262138234951729288) (lf 141304224751841) (lf 16644407340))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307602444) (lf 139103053766813) (lf 3408193)) (node (lf 1677910035) (lf 12550824083) (lf 128108608659657) (lf 3539315)) (node (lf 14966579355) (lf 860289795624386718) (lf 811059) (lf 123155503644696)) (node (lf 125905424130181) (lf 1679437) (lf 3416479) (lf 105565330604086))) (node (node (lf 112711552966797) (lf 7449468967) (lf 6376087583) (lf 3195211)) (node (lf 2214797321) (lf 1107986125593821334) (lf 15906726115) (lf 3473791)) (node (lf 87045020344130017658339344) (lf 565315) (lf 140754200477912) (lf 123155772080156)) (node (lf 127004935774371) (lf 909391) (lf 3457297) (lf 123157785346106)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 22952001606) (lf 3375401)) (node (lf 5435957257) (lf 3288702993) (lf 15504023779) (lf 3490139)) (node (lf 120409073885339) (lf 68723839311901) (lf 130307900350637) (lf 1105987)) (node (lf 2885984291) (lf 1035941177349128326) (lf 14020088513050138345532) (lf 12081004588))) (node (node (node (lf 1237127) (lf 15034081376) (lf 1237127) (lf 1237127)) (lf 10994736881380318601250) (lf 68725987057755) (lf 3473719)) (node (lf 14161240211) (lf 3959873587) (lf 9076870068535266394310) (lf 3391851)) (node (lf 2214846487) (lf 4228309023) (lf 7449976913) (lf 85772107743256)) (node (lf 10773096719422698307588) (lf 745551) (lf 141304157634784) (lf 12886376512))) (node (node (node (lf 92919001391241) (lf 2031846) (lf 92919001391241) (lf 92919001391241)) (lf 97318390243469) (lf 139103053652125) (lf 3522881)) (node (lf 3691175955) (lf 12148162724) (lf 128108608430249) (lf 3219847)) (node (lf 35736342749209) (lf 1441187619047702576) (lf 2023603) (lf 138548666662936)) (node (lf 125906229436549) (lf 5167947789) (lf 3383707) (lf 13893025846))) (node (node (lf 647215) (lf 16040468655) (lf 53332690051153) (lf 3342667)) (node (lf 118757524684936) (lf 94905178124558541550665770) (lf 1941613) (lf 10201653272)) (node (lf 123705863954589) (lf 1630403) (lf 1024123) (lf 138548935098396)) (node (lf 127005875298467) (lf 1958095) (lf 3473689) (lf 138550948364346)))) (node (node (node (node (lf 4630618117) (lf 2031683) (lf 4630618117) (lf 4630618117)) (lf 1044931881915957412) (lf 136904298930329) (lf 3506473)) (node (lf 11879456909) (lf 4362477585) (lf 1876069) (lf 3440993)) (node (lf 1286173) (lf 1564735) (lf 130307497500845) (lf 1105999)) (node (lf 11208532131) (lf 12101424440460528091144) (lf 139105000063196) (lf 11543273516))) (node (node (node (lf 22541666164741) (lf 1884367) (lf 22541666164741) (lf 22541666164741)) (lf 102816082649251) (lf 8389402717) (lf 3391803)) (node (lf 237587) (lf 12282405043) (lf 9076870068535266164902) (lf 3441009)) (node (lf 6375596059) (lf 106115691372719) (lf 7047094321) (lf 100065759117336)) (node (lf 99517413499043) (lf 1679555) (lf 3195139) (lf 1474639))) (node (node (lf 24740152582149) (lf 1062946280693907620) (lf 1135028616763637916) (lf 3342663)) (node (lf 100615985504407) (lf 1396149973036711958) (lf 136904835670185) (lf 3441021)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 1859763) (lf 100066027552796)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 3195149) (lf 16644489270))) (node (node (lf 1433745) (lf 12819226791) (lf 1585320401323032608) (lf 3342673)) (node (lf 32437673631771) (lf 1126004372998078634) (lf 68726792478821) (lf 11275395112)) (node (lf 106113677893785) (lf 5167980613) (lf 1007723) (lf 102265856147496)) (node (lf 8486322024707295297670) (lf 5436448785) (lf 3244315) (lf 12885549120))))))
set_option maxRecDepth 524288 in
private def p2375156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1c482427d87ee09f2473c31512410f6e47383da925b115c49644d786ee135a483c2b7120d07ae01881ea83d300c40f4404b805a012a024c02d00910e4e0198392880f0fa420348978aca225a474c37711d10e361ba838c80b700d402d440d87e21032205c3f10815038601b80e081cb00dc07240e3806e038a0fec03903f907ee01c81fa83ff00e40ff441186f210421c5c375071514be1fb852e8a630fdc298453387ee14ca239c3f508e50e5e1bb8396872b0ddc1ca498781aa1062181c30300f116fe2df80028c871964321463d8dd218f2471c0a311c521fe154808c8c531ba443f45ff84760bfa2e1c58b05fd0d2608680030b8617fa1a3c349010e0d1a2e6c233077617343144001821a000411943e587c60f94130498580b203ea4c1c2c71303162c11e82fe92ff11c423688b08c0f181c03c439b88f20e6c20b416f80f205bc303c5e30daa181a4bec1c9096925ee03f807d069d17a62bb859486071ae42f442fd8606157417e497988ce1fba1c7c375071d25de1fb83f3097d25d629285a8867f0d0419f808c92e700e401d84be91bb0ab446e445f8786117a48bc4010a91118624b84b688bb11841e0845c80ab015448b4971837208ec12e496f8476069a4b6c113025925ae36f859092d315dc2d5496780ce05f4099496588ce11e22ecc6d10bb10e761ce84170d121982346c0d502be10642e8c47b0ba21a3233bc6770775258e2dc856e84270ba410982d492c3162c0f0495f90e225522e0c41d0ae502ee03c85e70bc61b4436a85c10c0e000c05d817292bb0344066886a92b71a2430b495983c6083a4abc593114215224aac0d505bd254e15582a3011917ee28185928beb1b4c2fa45d58baa17ea2f2c5e500f11876269856a8ba7174c30e495180f219e436a85e2929f07cc175494d8aa6252e2d8856c87bb0f7c1ee85a092931574168486d90da084230dc6d30c35251e0e982d6928b229c23f486d90da186a4a1c40108fd250618489408ce319c41dd494182ba0d6249fc61d0d8617da49ec6ab0c3124c62c285590aa612dc49884bc9277137c49cc4210ae124de1c084c50955249e0588926926b107c2b749338b621682498c2810a6124be18f828706c924b60bf85a112570f9c099492983620842339c30706ad171e1dd85c70ce5249e0a5811c8bf31a942fc49258a8e0e7429283910981062e0e78221096212cc1f08023071905ee0bd818a9247132c20083a292430a54285892091fb15f419788fd0b2524862be83210b26247e43a8356923b00bc01882e0923712942a585929123153444846898dd21a220f0c2c706720c020edc1db0012078248cc4db122f073c110491581be0232489c32506ad19b627985608b7b16f433683ba922310142a444d7872e135c1ca44e78aee164a13ec4ed0a620a0c13e82fe812b0254049835c89c7138c27384a2921f160c17b490d8a9a16aa485c28104ee088a484c6df0d0b1b4c3424907865e0b7a482c905011a04441a28300920b08e4482466f8cde0eea482c34305fd240e18387f692030afc16948ff84760c122e6c5cd0ced0cf619d833c91e3119c2d546e786020c140a488f085430a8404645d788ce175c37385aa91fb16ac44c86d891f7119c23e48f9887e11fa47bc33905d923d626f88f38aca15c2478c27b011923be24b84ae91db147425848eb83e60882464c1cd05a10ec620f88c8875f237c1d783b1070e1032474c563072d18b6127862d0b25239e1ba8377075d0cf619e808c91c307c4470833f11cb155c17848e384ea052404648e1867e0ba246fc3f107e60ec2316c6e10d8618b246ec2a50119236e2a484ab0d7a1aae36e86aa91b306ec16848d785860b4246ac2c311a706fc16843db87620ebc1ed838e8ba3174434f48d18ac61e422fec6d70bf918ae36e862a9147135c26f88568d07228c341487990f21aaa311c6d70c45173e35585cf0d7a1522467c2c105a12336210857291971074464c5af0ae51ab636986ac8fcf1f9c3878016918f073416c48c58f6e1f2c2d887c88c231ae4308489191220d5a461c563099a15aa460c5a7117f226434d48bd8aa615ba45dc2c505a522e62338418916f18c430b48b58aae0b4a459c32f0b5522c603c83bb0bca1b5c33748af85d60bbc0a880e0915b155c16a48ab8ac613342b648a990ea0d7a453c6550d471a9435148a588f61b6e36d88a38dba1a72450c8730d79227e44c86ba912316a4441c8830dcd195e32b88910b5518ee2ea863a913b136c258489b8882059423d48998dd21b9a44bc2bf05d92256233847a912705741af48918baa1bca447c6ed0c6b1b4c31a488d857e07cc17584bd097e1264141853091171064444c6ed110f1b4c346488589ee166a441c6e90c991b262a885950d921ba436c4881889216520c5c18b011921fe364855084cb019c132487d8cbe17b603c85cd0bd921de0b5887690f721d41ac48798dba193a43bc3590b2a21d632788738dba1b6a438c64d0c631ba4318486f800e00440ee486d8da61942435c00300f216fc36b85e490d3000c2e1c5c30b811abe36186ae90cf175432b48658dba1a0a431c00307761704368867088bf0f2c22f4185822e0c120bbc18502ee0232430c7e90fe2217e1c0841487930f2400b446981aa106a06cc0d908d21062221c3fd088611fa42ec7f50f5e0c1c190829506ad) (ReplayFast.packedGroup 6 0x1a8c080810505ba243c22181e5045e218a247c3211369020640c805d000a020439d8737131e20443a981b18ac61872040c321056e1bdc40e875a80bb123c02e83bd010201c4099405d80ba1e6c3a08325051e06c42d787ef02d626e20d8c59d0b4216142c3892b1339017619086fb0e761d1437a86730c9a226402e85af1379017619086730c9a226431e8631060e0adc08f859d0b4215d427b89ab120e0174057813d036226024afc95f0ce51bee19086fb136b16bc4da49b182d626da37dc3210b3a16842ba85850b0e1bec31886350c9a1bb433985ab08c626fc1ef848d136126fe00980150d2926f63a789bb8b0623c24dcc35d0c9a18c444c895512f224324dbc047099610041d2841308fd26d64d8864d0c621bea4d9c4cb09ee15224d8c6730f5205ac4d7c29b06b926b615b895480bb0a3c18389ab06ae03f4327812f0c56017412749ab851e0c1c1ab82f90c7e193a446c1a905ad19ce14786728df70adc19289548def0adc1838321051e2232247c2db091e1bec06186f693531a344c849a78b3a16842c285870a42264a45ec32f056e22f44834997932e1d543fa88210ee9265e4cb87570e821cdc1908309134626962d7874f0b060a6c48985d78bae19324d1c59d0b4216142c385211343005400986ca932f265c3b087f702ba267c2d787ef08820c9414d835d0caa1a8c4bc847a933f16742d085850b0e14844cec01500261f9a4cbc2b7064220843bb89970b5e266e3b7816b053626664af835c932f16742d085850b0e1484491c01500261a9245ec98b05b920960238922891f123c3bf877d0eb21e543c98825101e1e02247c48f0e76030c3ad448f891e1cfc061875e891f123c45e87570e821cdc3aa898f101e1d0a4c7c321061a0a3c1ab86550d46263c20e874f132b11040b28894931f0c8415b830d051e0d5c32686310ea6158c1ca82dd03c622642c185a90a4a13042488628917b22f44c789889317079c4c5498f931e26542d889910d1a1d8a4cac0c313291a3622084670d1926563fd87628f0b1f8c40787f686570cac3c248bd851e206406188bd0ec1260615b8583121e0be42d5822d0f7710a41a4448f891e26043dd4993802a004c36149918b6216bc40147bb8eae1d0c3dd8754845708ac435498f81861dda4c6c4d3100d262e0f28920930326044c4c0c30ee9260606187630f761dda4a0c0d50c62241a474c2930a91123e40c848f0f321f7c3f0877d0e7e1f343af828f02ba0d7c32a86a30c9a22644a0832311d125062d787d908822252474c5830b56118c233848b0fb1123e247881990321d6c1838760891f123c3ad87610e6e1d6414788bd856e0c84446c95f06ad123e247877f104b208439c448f81861cec3ab87410e8a1bd43a58755051e0adc19083570c9a194c32a86310c7a226433386a30f0a1d4c247874f08820594221847f08f6160c487846b08ca16a420284e91161208615b8321103b257c4a043e1896612c41f0838c90330c24189879a902b08b448748118e761d043a4828f06420d5c32986550cce1a8c3a9848f0e9e11040b28942891f158c2d7848f0ad6230c1fc84c30ea2141c2a4480f8b621fee1b4836b04ea0d3c3e9c07d055d1eee2d888bd0b391e860d982108f0b0adc0f382dc8ecf052c05880e48e8f019c12e4735902620d4391886a8e4308ec2e180148e3b0b3c4c080128e330b3c16683c68e2b095412980288daf045c2c681e08153163436b8300809f013c054470385460aac37446ff8a061e3a374c33d011a044417e4555885e16342aa86dd859a0c122aac58d078e1b5c1678304897712ec2aa84be8daf04641e346d588ce25a2369c0130d710ebe1d783da8da3159c44640178e4a005a366c7350d991b2e37b86ca8d871cc436146c18e161b0235cc7130d711ade38386b68d6b1cb435a46a58df61a9234cc7290d311a5e37f86968d2b1c0c34a46918e3a1a4226bc3f309ad0f3639083cc8c9700ac325437780760dda1b6c71706d91b3e1f988e8872f0fcc1cb439587e60e5233ec7210cf90e4e1f5837107250f3638c83cc802b00541e6400b80160f32009c0130799005e40a80168d9b209400b46cb8e8e005a361c821002d1b063e980168d731fec00b46b78f76005a35ac81d002d1a963b380168d33206400b46978f0a005a34ac7a1002d1a4640780168cfb204400b464b8e2a005a1e3c3c7002d0dde1bb801686db0db400b437986f2005a1dfc3bf002d0dd61ba801686f70dec00b45cb8c96172a324c64b0c91185632586148c07192c30145e18c9617822edc64b0bb50eee34c83ba80f31a6403c40038d32000a337c6990cf9171635c85c48c1f1b44307465d8da2197232cc6d70cdd16fe36b85be8c8b1b5c32245df8dae177a2f1c6d50bc5051632c81448c431964310462f8cb218ba302c6d30c09199636986648bdf1b742f745eb8dba17aa31fc6dd0c7d179e35285e68ceb1a9434846698d4a19a20cec6c30339026e361809a8ccf1b0c36046098d86199a275c6e909d510ae374842a8aa31b3c2a846058d9a15422f7c6cb0aa113ae35a84ea8bd71adc275442b8d2a10aa2f3c69708550eee33a83ba833b18240ce41458c0a051204dc5ef013501e62f580788bc7178c03c45c98bce01e2001c5c9000517162e280028b97172c001495d89da14c2490c02f12b9062e005818a920b)) (q (ReplayFast.packedGroup 6 0x16842ce85850b0e122c2908779060e07a20a7c16b02ba1e343ac85a10b3a16142c3848b07ba0f9c246812f029e11ca245c78b0915057e3bf8a110efa18443c0815f0ef5184639c85b10b5e1e043c6816b0ef6030c3084a158b0a167a509c5250971181630286ec8c2307a418386018ef2235416982c50d2e09be0e882d883d3160c19082b706b21934318863d1132241c16e890f05f216ac2d480cd01a209bc0cc8429021a07a43088600942324043bd4a0d88ea1092245c00b002a004c34b40018002122c5064a0f93aa220c1ac4a0d8fc224043e54a0b8d8a151a05ac41d0169282618f8896940f119c2d34a058c1e07aa245c0010916280e4fb87c8940311f44ffc53d0b5927f627c8493094927ee29384f90a8527e619985aa93ef24043ef49f5894a082424881e3097127ce043807d056527c644f854293df0a0c29849ed8b0a14542cf49eb8ace215a4f4c3230ce5279e1b583690682254a4f2c7e913c7134c3f949e18aca15b24afc80112bd277e260883e9247002c49149dd931a1ff24ecc3910a4a12da4d9c4cd0fe5203e19383290b911b4e3558662891726cc000848b101e27643db86d30aca15b42b7859d06d60da42c38275055e0d040538473091a10944edc4d30f8d27662458901101f1ecc3e7815f82be203a245c48b1385275e28d8515130127562c1832311e126063e0898093a706cc25249d1857e2234108448b853616842ce84f70aea0c8c4e7831d0f2e19cc32686531132199c47885ab0f86118c245848d083a0fe43de84cb0a91273e2ce89cd8aba0b4a4e5c16b02ba1dba18ec7c10b3a161c2c285a10102148418e49c98fae005400580130d8126c614d816b13620d724d9c0011366270e3e689bf92021ed24d9c5b1000226cc3e7890111891b1635186c4936726cc4e189be938f06a44e049c5892e133425849c3853624044e1497592ea12da4e1c5af0f86160c19184670cae270a4d8c6550d46194433289b0938716bc1ae816b12021f0a4e0c2bf05a126fe14d85af0fb205ac2c183230baf175c1ae49bd896e12f414085309373169c444841691b70a4c283840111b526de2e589b5886a10f433b49b38e7e26ae480873c9353118c1fc848c934f149c32c40b589a615c2000c001016a1d5a4d2c5c90cba0e4a30ec6650d7d02d63e580c30eee187405a4785865e26b202ec0250265000602e82db00021f8c3fa85b107e21e124cec00b133926661fc8548931f134c25c400180ba00041978999131d268e2c3859c931f1d54495884d0b06210c15b859d0b4216142c3899307be1234231898e9327002c4c9499f908602044d3499b80f20c0c31386010466043417d49998eaa20242d9892b1099263e4c785aa932f119423588b0931f1bcc31d89548def011c26582108003017400086f680c30a44030824e8ff3002c4df4001865e00043fc82db101d260600a801300161ada3fcc0011256200c3fc82b70b0625543ce82930c6e18d433386ed0b56118c245848d083a0fe43fe89b30b41257e00a801300161ae23fcc2b70ff22642495c2b70ff3160c4aa86350dda23c2000c6d3065e0002369c7b7118a1f04499859d010214642908587063b005400986b68003091c000815f8b4216742ae80ad06d6096416840ad8b3a161c2d085210a32200404080150da500062d88991063a00044d482b70b061bec3ff87f90e2225542c182b70c6618d44af863f0dda180417c85ab027e10a40564001856e160c37d87ff0e22057c0ac8169060601e4300862712aa160c31986350c7e1bb417c890f0b5616a421484e900010c7615b85b10b061bec4c887ff0e2224ac4c089a90639260615b85830df61ffc3fc87110c8e25544afc6390c6a1a8c37685ab0b5211ac23285270606171c202843d08fd24ae0af815902d20c7432285e48df7079c29582dd111e16a237bc2db0e8616c4407874d0df5017602e87f506420adc3aa86f712be1eba37bc05d10b61f243fa8321056e1d5437b881d0ee91bde16982d90266157412d859e87e31fb44c7405d80ba1fdc3e583f10f621bdc3ab448f8a0e24da1f8c321056e1d5c1f8881d0eed0fc64c080b5825a0b4c05a82c30d99017602e848f07e21fb43a0892b131f02044cf492b8b5e1fbc0b58325053626e21f8c3f10e7a24ac4c0c06b026524ae46a882191761b2a37dc08113450fc61f885af06420adc12389550c6618dc31c86310c6a18fc2e986090cea193437683210b0616a42d584670df502b6056810c8df70fbc2c183210e46204c14d852b0a4e0d740ab816700f217b4313865f0df619dc06a841b0726011c265837f07f60e9237dc2b708520bec11981e5032e03bc10343f587fa22c21f8c59d0b4215d42c2858709ee148428e83f101021bea1f8c321056e0fd41f8848d053620dc0b589988df70c8400980150d320a6c26389ad0c6e18c431a86670c9a1bb42a4835d0b560fe40b58463091a005a247c48f00ba0c8437d874d0e6e265c18489a501011bee37d85af06420adc410899a9023000c31382328df7017437d80c30ed91bee4cb80818b3a16842c285870a42002a02ec05d01021bec30e87b48df71bec30e873c8df71bdc3cb861d8266009416c40818102123e3b0844381861d02040c81900ba006415b8321010216bc247873b0e8a1bd43a587370e9e19cc0b285830c9a19544d586310c7a) (q (ReplayFast.packedGroup 6 0x150a1f8ca870fd20fc43b089e3119a110a1f8ca870fd2175c4ce87f109de256c3f683f10a422b3a4adc5d7150e1fa43f884ef125a1f8c4b287cd05362afc3f7852307c61fcc2ce856309a615642ba856b064a119c21087411512193455844ef898e24b43f189650f9a0a6c276851909de1e6c0d987f30ac6134c2b584b7097210841c881e30e8208244ad8468950f175c27b892d0fc60a6c55f87ef0802132c55985490ec21af44ce88650d561fc442f8937086606cc4f2c3f10f35175e49687e312ca1f3414d8abf0fde166c55c85750ec20c940b285d692cb15944b284c30ad925962b28a870e8215bc55f87ef08421fa4200856d13ca13dc2d0896508661a7443287f3099a21824b2c5a108662592543c9e509ee2ae4061876093cb15942b68565125a1f8c14d8abf0fde2a443cd89e50e8215bc21087e9156610043b0854907e21af44ce843315a1279649687e3157e1fbc54389e4956f27043da4a8782d6159414d8401008e152436385d50c422a1c3da4a9193c62a443f44ab182d60d72548c92d0fc60a6c55f87ef0802152435e86ab152206cc49b49b38802152456086c6927f035449f821102a6185c30c83690c621aac18f84a50a9e2552496cac9125a2b5c3bf492d959226cc4968ac90b622afc4f28201073213842128ab0925b24b43f885b1156d24b656684210fd22b242d88abf0fde100449686870d0a1abc34f8ac5158e141c3cd83f1086625e423c4ac583520b643da492d959a108424f85b1157e1fbc430843308821d844968ac50b412b6655f897895af13543f94acd8b622b3256ac3cb0a452ae63f685a10b36113c22b8ab89557060c156836a933b26742ce85a10b0e2aaa4cec7ed089e115c555899d0b0a166a569c53909492b262d88ac895a321944304acf889e2672566c56f1597158c3f94ac98fe6158c2b64abf8b5e2afc2ce89cd0f692b1e49b89e4958b0fc42ce85850a452b0e3598ac18c421bda55fc5af08aa1d843f985630ade107c2214abd82a6000255dc4d9095d2ae62c2899c95671104200816515652ade45587f290e321c41ae4ab5839a136c16a85570ad924fe108893f01e11f9e0e581bb0fcd2ace23f86c50a912ac62b1856e955f18243504aad85361bda555c7ed0a2a146c4ce4aa9892e12f2436c86d06bd2a9e18587b4951f0c2c5474aa589be15c2551c15301f52a86333865295370a54285835b10ea164a13cc279153517fe16685fe953f0b3c0898300953b2554540ca81130d2a6e0d282449533071446748f7858e23da54ac54d0b51245619f82eb05da07e448a4a638a02298a535c0d3019e21aa15cc2b9057616fa2e8c5d1130d26a63a08a6b0fc626a42818a9094e3074c16c49a993c61fa454a84c3152215dc53883810fde1ed453786bf0dda26a2369c401008e140c53883810a96128c36983a4952f227c2a04a958b6a1fbc2bb89e30fd229c45484a9389ce22842a14a6b951e29ac548c9b30fe129ae2bb84c314d62792547c3150f6a1e6c16c81d1037e22ec3f34a8d950a1444545c6af0dc2164a544c6891132105c4ec85a6950f0afc07880cb05de27040f181a9040d2a1628889d28c07158c25e84b705030a040fd44e585f202bc17b82f909ca043430186768b8313642e04a838a160a4c4ab4a818cea18e253fc89f0a8d2306460847894fb10fc2c886d90dc61a243518a7294f70b4c16c82c50586074c0eb869494f322ec34a43a387d20fac50d861d0745224e14d889294ef0b1416186c294eb10140b488f894e3140c2638047070229c2539c43f08ce1064074847a92570cbc4954a71887e10042c883a50cca1b7a4edc9db0f7929be35684ab14db06a416c4a6b808e140c1c085930dbe1b8433286850d5a199c1d083a5144a12ac52e8a3f00660dc41fd81b5082a29a621c8a3090ef10fc43b49a986d20dac18f82871351299e36f8a658d0a1052132c2ab04c9298e24989d294c3019c0994143826e050c23d4a5f857a12542f74a5d8926128a196c2b701a20cb252dc671092a21a252cc6f90eca22c252bc659144e057c4584a558ace126c0fb84b894a70b143654a51865e16a2527c32f05f5293614c816706bd292e0ac80d101e1292609e82f88a13111c2848590948f0b143604a4586de1052521c2b5056e0b5c520c1d30f3128fe1f483ef0a81289624a8a24947b20e440b8727116128ee2c3848a925306ac434803f125106ae0d581e5041128e616e898b05bd28de01f81b5042100a60358028832b08440ca820e9443288425c4a35808628ce0f5820e865b0cb416f4a31817a218a4a8c951080d28be42380150016004c3664a2d82d60d624d0c5870b0a1d3400589a085230a441084a2b8b0a161c4c049a98a9226a42d540ad815a1e72514c29305361e72513c337066a1792512c1ad0949288e2c085aa93431d342c28587134128860f181a904110f762a483dd080a17923e8c30902ca0d6200ec209003a083a294c5bf10d2179429486708c23184415b87d0943f10d423d4a1d805e00b40784a1b87d20fbc2a3437986f20dec2b04a1987fa10f423c4a17886a119421549f98b06050c4fc4a11827204ec2d541738c0e05ca4d3c3ef07da169a308c3730c510f762a4854307fa269a190c5830662057e29585a8829f0e142df400180021dfc3ca87931422057c3be83210c220adc39c814f103a) (ReplayFast.packedGroup 6 0x1f3430180d50fde25e444588f0897f0a6c25f46818b5622fc23d44bf87321a0425f84c90fe61fc424b85630c0626fc3e6801b0fee1c3c1ca80d5097a12dc0f185250aee0c942d4888f05c512fe4df87cd064a180c02383990d0226fc3e6801b0fee1c3c1ca80d51352078c3f98563097e12f4292855f0aee16a437988670c420d5c108888d154d27c606a80f093c727c42d449a9841e22dc171498b817a03142df4681937e1f3419286808c3b152430e83a48d031fcc14d801b0fee13343f885030c06134c3f48047098626fc3e687e50fd6278c1078a370d02193c328865310ca17d433385490806262c00d87f70c06011c073885f01e210cc0a989a88d030a6c00d86810fed278e14d801b0fee186c3288681951e0d5a301c6030fd2278c3a086030fd22b2c49c46038e82180c340877e959b1d9c09646818d022b42430c4db0ae11a061cc868110c21ed2340c01b0fee107c3f7843f159e15dc340868511321b7c34f85a70b2214dc5664861918e2182568cad7159615c2567c41f12f12b363f7801b0fee25e421f847890c3006c3fb841f10c21fba562c8650829180e3a08201073226fc38783950fe6158c1f087f1159a2b14301856e958b1fcc4df839904021c3c1ca83e10fe21fbc00d8ac50fed2b363f8801b0fee107c56287ee8c0716d43f189bf0f9a006c3fb85770a062a3c14d859310ea244a1f0c563099a125c25e86030012067c1f04ac98ac613342b8439d87020e72430c43f10c124b60c18175067e24b2563c4db0ad92b161c084c50732140c24f843f10c21a1c34286af0dbe128c560c54b0b212afe193832911612ae627d85790b252ade0b58894956714ac29388b0914b22942ca44b58aee29f2132c4990a61089626a84be80b70a0c1a5402389b60a9c0e4822504ca12d4011805a9523140c262895694ff1a8c1cd8414944710fc36dc5910db611e2505c4d9083a15c24ffc31506ad270e164856703ee0bca4bec5630ad524b64a983668bc7167c2ac84b08bbb100423e45a38b5a227c27743f18a7a0fd42bf85a887b3194434f86bf0dda0d742d688f102b605b429585270b0222c41ee83f507b211e21eac6390cea10621c6c9c5071a12ba024c5e30bba019200dc92d0fc62afc3f785a300360f541f88049065211ac0ad887d08fa14fc4be864d06b921f634d86a71132219c2d6853b06b90fc655f8979157e1fbc50c869b0d12168c55f87ef0a821fa42108741130e270a1eac3f10b4615a455f892d0fc62b2c3f7846507aa27fc43e869a93ff10d423c487d88ca16043448899083223c4065831f064a1fcc3e68a890abe0bb21eac465080225f43f4869b08421d040b58a1e8093168c55f892d0fc61fbc02489790fd210843a0816b0e1a1f943f583d50ce219741c984170d261a24433869b150e0fd423e43d58afe149c50389b90de61bc41c988670d461974543847d080a1722024c01b07e2168c2b48abf125a1f8c56587ef0802131426587f10fe61dfc024857f0a4e0f5427e879b052a151435d8899140d13f628e8a9089f30d74550854487ab13dc27e89c503921e6a024c7f30fde10041cc87e50fd619644bc87f1092e1c3c38687eb009217940b6847d0d3618c444c84f9072a12f2024c7f1064e14ac14685ad0dde199c2a284f7138a07343da401b87e2168c2b48abf125a1f8c3f7870d0fca1fac56c83d502b605ac0b2816d0e8210843f484010a821a0c2e485e50bb217f400d80490cb11a0e193852b051a29fc2d64541887a0dfc50c810b8d061052024c581086a11e434d8689142e1064057810a803710042bf8527140e1bc437786690cce151c559829b074a006c02443d58e1a1f943f583d5080210141fe897d0c9a1a6c543847b086a21f444386ed0a820ca44ff835c8a83150445883930afe149c4dc487d8fd210843a0870d0fd6105c20c839301a621f24bec4010fd210843a084050e1a1fac3448899082e1064069854107251a862bf8a228a83197c32e85ed101e14ac2d643d588fa1a6c35386310d122264433862107aa14943f9854103c613e43bf829b04120d740d48325156e1f322a0c4bb0722105a27cc1e303e61f34192890d05b90f5623e86a710ce2a1c35086670d3e19942ea869b1132282c2d68547063e0c94194828705361f343bf8ab9007a0f543f484210e8203c406588970f690f562a3829b0efe150438687e50fd60e941be83d512fa1fc427c88b10b02281a55cc22303e61fca559c54705361dfc1be83810fe225f62a38541052a13dc4be879a952307244e24a87864e0a341ae4a0b880a282a2d1c5a3138508c65128230941705b414f8a0b08f923ee1ae86550d4623ea511c5811161168e55f892d0fc62b2c2b884c30fde163c38687eb064a1fcc26684d309aa1fc43f4877f08020a6c2d186f30dde219c333835d1226151c2a4815b02ca05b4295850712cb1794322831a8b470a6c3f787e908021fc4192870d0fca1fac4b2852b0a4e168c31b86310cce19342a4835d0a0a056c0b68997144622c22d1c401064a23c4293852b05360c9438687e50fd615342d1858105be032c54386a70d8e11f42a4815b02da14144584a8790ce2ac41ae8741133b054c07a4965864a25e42d6495b893215821fac40507e90e36013838c87e30fc43bf87f3114f158c26a856c8baf229c1ae44ef8802132c2a344438a0e)))) (q (q (ReplayFast.packedGroup 6 0x113408e808700fa05341578364961b1f7c16c8a4703a21e6416087cd161a16c43f0830f02812c362ab856d05b2291c0e5877d03a2075c3cc87db11b61f5426987dc91b70e0446d4b0b88ce1a02584c511036618b2523c2c3148d09c62d582710b4d2c1e0b4804301e12c1628883810b2d1b762c586dc9607163408b83008b8713c42e14b01889e16724b6c2c305a5181e0c0896c82e3181c0b84aff9176236452b86cc95fb06fc0e886cc927b24f449b496f859a126c0dc896e8f4313243d04a1383c6284a57dc05701e50fc61f483f092f3010c4bc438d8ac60e3246dc1b311b52a6e18a8a9a81530034054405b8ace016a1cdc3f307ee12ea0a0c43f0aee165436c8899140e1a2423384170dbe1a1420a86e30d460e6c4788271083205041f7802f08f611e404c89a487b3119c1ec4979880a25e2294c3ef0a51236e26588da917f00b445f40b38ace02ca559c3ef15650fd61f483f490d700c44354a6b805e29aa4bfc3ed12fd265e1f6899694b31dac52c4721840200020c5c2cd0e41015602a818a837b13440de40a98b1a02a2112c5630449285e2c08a168ff31e9c3fc49939086264a3fac58b0fe9135e01d84d68d9f00ec367439780760e5a45fc043007e22fa2a8c9550c761542314c6290d512be61ed81cb05a92bde11e830495eb14642cd4af383ba0b5a07cc0e501f112fe28c85a08233119c54e40a982320b3c0088007079602a425f830495e30b2c3614a9786720b1c17544dd952e16b202ac4dd00a92bbe2688aa895db161428a859a83c30ce42c481e0915f2464457438d892e12dc4de83c309da0e321cac03b07292bae2c4859e95d31ac435185dc95cf119c2ee41e1858e0784572c0b105d92b8e22789d695c323144ed89e0854b0d9c1b482a50da52b7e281859095bb126c0f784b895b7044c0984a6788ce105a4b0c4110ac1165e5338596923300dc01c82ee855b0b1416b41f1843e008411141ed918a229c3e340e18a16139a058c0b101c1052e163833905da0bac0f881ed12320a9c156808d0dd2052c4b082449143140c21f8543114216421efc3df0819294e16c82d30376072c5294ad9887e119c2bb86df0d3e1bb42c884790a6e281a56bc8cf151d2b4645d8a57002e236616188d8959f158c4034a918dda2a0619789ba94bb140c5494a2f8b1228ba52dc8bb05a60b0c3608a5783960b62464c557119118162c189d5056e18124bbc4330b3925ce40382950f5924663698364921707cc3e348a586ca0a14369487f8dd621cc2c8466d9322213a25fc27b04890e9e25f869a86c313c412242e5944e179423585aa83bf15c40ef856c85631f0c3e282218a0629f20efc41d0b71071e15b832f05c903860a580e0816b0b241bb405b83e6135445385711202077c1b0805b05d60ba42af82c9058e00dc25e837700360e541d38421016a0884111890b01c2071c03e82b106a224643e187970f8a231439e85830a0e29f202dc4d50ae20d8445381f30506099425e803b072a0e9c21082210446016c457436183e6135411284b912e60e542af8421115d077e48084d50ae207cc4bb8007001a004416582ef05d605441b0822509720e9c24b82210446077c13a887e86c307cc05941cf82ca119c18b8577088a2292059c2cb05d60a0c17780b304ca19b4298405b85920b1c1b0837700b6071c03e82b0837b125c0e781bd06ee12f21d3c3a7072928be160830092471db449149bf8b42167c2b489308217042c23c49158aee140c26289e30a4e14ac2c98a910db20fec201889912fe16aa472c56309aa15c2174c8e505d1235e42185150a36264a3fac5890b1a28ba3f8c27b04fe069a3f5c1c311ad1fa620084788fcf124c52d42f1855a0a9419f808d01be0bc23f2c4f7086616823bfc56712291c3e07d814701ed1b4e0c186d28e1b006c3fa46d382ea023204bc097012611f2301c16b06bd12fe344841882e7140c273401b80361ed2060c5b5030e0daa00dc01b0efe0b6416982c50fcd02ee0e282d880371b4c30187f30e1e134c3f48047137e1f3406a8ad1097e1c343f287eb0182100c00d85d50c762b3c05d401b8fe61c3c26987e90182100c1fd801b0fee13343f88603098626fc3e680d50e1a1f943f586930d661b943798a8102e6140c2518a5d0a96164420c842714ad2a063498603137e1f3406a8471083105ce3f9870f099a1fc426983810fd103063f9870f099a1fc426184d30fd2180c02389bf0f9a2b44540829d01822b3c3358172959f03542ea863b01e204e44aa4a8180361fdc3f9870f099a1fc428184c309a61fa4301804707021872060c4bf0da61fcc38784cd0fe2130c26987e90c06011c4df87cd01aa2b4438687e50fd60304304817387020e92060c6370bee02ee17080f103ce079405d80c102e51b4e38787f309a61b4c3f4497982d20a7407885490cce17da387c9bf0f9a180c3f98563097e1f8c00d87f70ada16d44bc87ef0e1e05a421f85d08e1f26fc3e68603097e1f8c3f985630ada16d4387870d0fd6289c5408ad10fca2b3a540c9bf0f9a180c25f87e30fe6158c2b685b512f22a02435c1e703ca21aa369c7f30c06006c3fb84c3099a1b4c3f84ad18f6a0ad416944bf937e1f3419284be959f035417081e513152b2e0b5843f08f522fe15c85e4897f12fc3f4870f0fe6223e2b180b48e1f006c3fb8577137e) (q (ReplayFast.packedGroup 6 0xe040858605086611043f6876d153e167c17f867d0a46014438a41c7907e0e6c3eb80d50a8e20fc1cd87d703fe0fcc1fb822503c60f5413e81c70fd90f5623383d4847707fc26f842104750a86150835c8a8f015442385b10a6707fc453883e84fb01541de87f503fe022c044834d0f822a6413e452f8b62166a296c5af0add109e2e5865e80ab210c41f8055100207fc45385b5106e15dc0fe883b0a060ac40ff8055100213541fb856307e612dc45385b5106e119c1cd87d70abe156411286d9113225a418f832f0fda1f040ff83c5153209e417f40558aee109c02a883b0a06164c37288670a5e1e9c14a84270a5a244c3eb452f884e1f040ff88430a5a1f5c02a883b0a060fcc1fb8a990fda15f42c986d90c6214ca0dbc0030c1606da02ac1ff0f8207344568055084f07fc54783150f822a643d341ff884e1e2a02ac7c10a5e20ec42184270f16073426d82d50abe0b0c16281ff00aa19f2297c52f0fda15f429687d7084e1e2c1f983f70a06164c36c8631108614ce41f822503c6090a297c8ff0f810e6e213878b03e613541cd452d884e1e2c1f983f7107e07cc112884289eb01ac09844ed8a16164a24ec5770802119c51144618a0607d2216c8b50add109e3e082d30aae08041f9808b07ee157c15f82c303f6277a1f2c92b056723fc38642a98702140c152c41512121642150caa10a8d07f626681fc84fb0b0404583c505fe09140d082d684c7074c467425d82da17b2121c2b7162508ee02c88de83ff0fcc04583f70abe0afc16184b703fd07f61f983f70ac611820fac91310ea139a0e0c5af08aa16720d3c4c50802173a0c5caab067a0a92049c56309360b342c485610b120b3413e8092830710741ca409389360b342ad859f085a115c00a82430dba13d429682ff02220d32004c2cd00120aa404988d30ef5024e0c180090382024c2134183859a234c3e4400980121f1c0df89c0801300241e1800f047625bc0c5870307ca14bc0d3833d030604ca0d3c23b12de003c381825d033e22920c5c009001e08ec4b781a703ea07f4471818b03720a841318111165907f64b8879083eb069c11d896f05fa04441508790834f08040c5c00f047625bc16687c7037e09744f9818b034e1564595418b84e607f2004c00f00121c6411d896f002a062c24e858b0566098427a82750a660acc11d800f00121c6400a86dd022207d458c42b3801e002438c801512de08ec36e81110542062c24e82b30f2207d43bd81bf16350ace00780090e3200544b7823b0dba0444150818b093a0b3404982b3034e1fc40fe89c10f8d0ace04981bf0f8d068e26381b5070a1ba2049c1c103460aa424d896f04760b34276809304ba069c13982b289db00240078719047625bc0e081f5034601fc03e834d03160f8c276825d012706fc04987c889db028c09943038a560c0a0e0c00f00121c6411d896f03820b3446987c4884f158c4b7823b04c6067c52a4093833e068c2b1809283eb08ec00780090e3225bc0e082cd093607dc0d381bf0ace068c15487c50ef6024c3e441a3847625bc00780090e3207044b0870304ba06fc2138577034607d4130849b02660f9400a84ed0bfe030442945ff826610cc12e81a904c213dc2c887c90dbe0cec35689370f79109e0d1800f001208ec4b787030e3225842c781df02650cee2b1898e856310fc2c841df87ca11620d1c00f00121c6411d870312de09740df81c112c2061c0bf86d3067617fc2ba82b10e79024e4b0858f03be25840d481a3037e06e452a895d09ee131c38287b90f7e1edc59487b30f7a15dc192893713c61aa435986ad0a56149c44c88670c421b7c4b4835d04221644284813b084e024c458495d8b1e0b3459182eb072a0d0c4ae84c096472cc40efc4d303bd29564b78961164608ec0d18261050e2cbc13b8a54965f131c281858b130613d418f85250aee278a52acb2f14a92c6611d896f04c2003c00487191632062a595cb1905fd2c8e0df823b001e25bc1308703037227cc14380090e32068c0d48961163217fc0c585770b1609dc25c8503079e130c38287b90f6e1ecc4ed8325126e278c35486b30d5a226443386210dbe25a41ae82110b2204ec21380931565258600780090e3208ec4b7896116422cac591825c88d30e442344b318aca2a5a597c4c109a60e52595c009001e1c644b08b2104b22caa596c3e3025d2cae3e582cd05a125864b0896f0476098c591c1bf0f9509de13b853092c316242cf823b001e25bc13087030b12098c16682ff04ea0c140a681a300121c6400884550b360d342dd856512c12816502880e92df003c004871900de2c8c0c542a983de25ba150c00f12e20aa41504b1f90a6140c42d439787660eac26983968383070458f826296530a6c3bd4b2785361e32592c747098a1e3a58fc517163d2c8e11d800f00121c64166806f00ce005419e849d0dba162c0a68905069a1fc4141825b09e92c86290851900292c7e28f8014963309d458c4b1d8f22131c4284b1b84760b3400787f104ba2c66381834c8e8f131c265882c8dd3140c25541f5833e06940fa87470dd12c5e2108394962b166c1f1859c96270cbc16e48ff85820b4a38cc1170b1a1c6447f4b118a6e14ac23f847902d2265a586cb0d05a52c3e19d82fc961b22ec16c82c1148e074401281cb161a1f640c381330256) (ReplayFast.packedGroup 6 0xa644ef43d5805e00c4171438d84ca1f7a00cc2650032200c1c6842110561f643c683250f86032416c82d31176193c0d482c3002e1aac0e881d70f52123c424438d80322132064c2d911760b4c16082c30fde005c33981d10f5100661bc8b170842099400c87810efa1e1c192892d0f2a1e442b1883b0f1e0e343bd82d305b2157c2ae8a7f050100661bc8b170842047c13280e700321ffc38887fd08ce03244058577087e210c4b0869d100e21941f0841507022012064c3790842099400c87fd0f9e163c3db88bb05a60b642ae82c105861f8c35c832f03ae0744402866d0992220a00ccb170842171406483d5003220cc302ca5502810066192892d10b20f8442a8325125a2114399882308ce22ec16982c10586006c47186cd074e1814421801901ae125424989b687ab0c943de892d0f9503262e28325162e108408f80e7114a22ec16982d90abe0ad42ab855d05820b0c00d83d513aa1bcc37886ef10ce18ec33486750cce19cc121890514ce29ec0f183eb123a0324416491d923a07443a386990d6a0e0414d8401124924763d687ab0502132453f48a58b1e119c3e3856311490f5601783d5123929fe2b4888294ef1f840a087b314ab23fc54745c58b8a138e2718a4991fe1eca2e2c7b305a60b641608a47003607444ea85c50f310de63c9880904ca0de43e482d905a60b0453b870d03a227542e287ae884f109c1c94a238aee14245594a1f82920d324ffc28f13fd256e08b895a850312f425b819f0501284e04c817093e712b42cd49e78a32004c0058690925b119c21f88430da9220e1c084670b3a166c21984f710861054478827d8d0e152c13e45f18a321e62064c9d50c0a1bcc37586f10926219433a8a67072618ec064865b087a24b22e2c8830ce501c6099859f07ce01c2064c0c9070a1052064c2dd05be079406b85c50be203224efc2dd05be035c4354963870a129a475c7ab07021e8a41fc113153e156c05c47cd83ae070c34b44e3864a0c8c3e64379864a1f7a0eac1d703861b0a014c38903aa00a2132c90104ca0de43e4834b91ca1f1a0dec1f30ace13440de88ea811316ec2ce859b0b860b2a041c0370072020c042871501120d2a1bcc9010f8624043db826513be0de42b2896286f31dec13289df0f8e2b242b2857109860de400d83230e0a1ee43df89db16521f144df838107b2100423386f30de2210c33286ad0d0615042d188670d4610d41d284e306ba025c41f43798aca15c456482c71232276c3e2838111b61004233810b0f2e11041bc875c93bf24043e44431886210424dfc9d50f6926962328a1e931f0c243ae49718376072c35c417d80ae05f40794265920209943e3496f8842215a4b0c27108f611e4508809902dd2576189875c92b7113c0964953823a05340954931863205020b0c1d1002d05560aa81610b9124b621a865892130fac4d2490586e2299a476c02f0066106a471c9d50fed237e3e583150f2d23763da83070f2d01b6036813291a7056c23d48ad954e1f2a445c5890b3509964808264824f141c24786b310ce18bc1ad8127049d0e9e233888b137509961d382650f91126625e84bb093209da132c1f30ace2c5c26a8264874f1f243e18b170842159c3db87bd08ce22940a0843f154e210c16386d5063e0d54176847b01960e9a452c7bd0ef61f2c594883b0802132c3e2838111b6042c3cb84330da213dc29085190a9228ac35e859d0d5615a425184911379211e1c08ac490871bac37888650cea29fa1c6c4c3071a2c9241fc15b11610de62c482c70ace0ef4033817d001216244b3812b089e115c089841106f22004005483b899a0e3241bc56703f20d0c17948298376072c36144e594921392400c58512b51fd6010802707591fc63a888db0e751e9e03481328717002c00a87a685d30f341c540b583e60ba457780b505dd0bc60f982f0844707cc17882228fdb06240bc808c8faf168429089a08f83072447647a780261b2a3c5c00b0026005434c43f78536132c2e986670412284c1fb477f899a2aa21fbc29b09dd0ba602881f305d20bbc0f883f701e5099625e84bb0abe0bac14182648cdb1e0433687fd100a236c3ce44d78982135c25c42cb889e115c4c9414b829600e454b41f18abe07cc25e81f1016902760968131028e02740c840b5859602d23b6c013002a002c35a474d8c2607aa38ec5d5019603c238cc2c915e11c5601b803905d119f633e85ce8e0713dc21986d0831703bc1cf405580aa062a049c0550125002602a80088dcf015446e46dd80aa2c82369c05512c10bc602a82f0829701540a546d180aa26fa33ec0551259182e02a86d28bff01543bf45cf80aa279a005c0550015004e02a801281030154040454780aa1c72299c05512a5005602a8014867f015419f43f780aa238a1f9c055126105ee02a817a878b015437343bd80aa241219ec05506790e6e02a86d0811b0154046417780aa05da08ec12b026610bc08e438b80aa260c38e800b06f109f635784a28477125c4f689bc840b1354269878683ff16142c3899283fb131c25241c78b0a2bd2045c20501e1022616382ee80ab210c02a8847011220dc2d785328113151c4008055108e07fc1f9808b01120f141de83f708ce20fc0fe839b044a158c26a84b710761f5c1a681ef092215642af81c70e9a08ec414838b0802))) (q (ReplayFast.packedGroup 6 0x3dc1ecc8d503a2208207bc7510e7603dc3a484c7053608043a9856309a60f641408491093612940ee86ad0fea1afc4cc43d98dea1d143a5839114ce221c1ec438980321cf41c488c70e710e2633680190e9e1cf434182d70abe155c16082c50586006c3658753138a133428e84b30e7619cc329838907ee1d22341c1d703862082336c0190ea9178e18f832506461cfc3a082c70b1228bc2cd859d162a10bc2e1838a8bb7176c33f44db89b614742f1465b8b12167227ac5a909ea16aa04bc09701e1195e3b789cb0b8b11242e246458d1222e2098c11712b604c4033819084bf146411e825e8bd7006c2c482c70602159457242e98b120fcc0048565058e260c180811705d1168e14f840511f5166621e83fd08fd13e626a81f3043d029655980d9014a0a3423b84f88a832a1c1ae80d908d6280227ac46b1565138e22b844f0715137635088b11566124c2f543f388ae14842cf4255822e256c098806704aa06440a482fc84d709ac2d4434b83ae0b62072c4d5093603920adc41b0cb60e4a00cc15b0032099656887c2834f10cc0ec415b80320d2c00c815b07e6137421f857704ca138c0d3832508ce05044968681151e13d40a98a99130a1ef227aca8f11fe237a271c42114ee0c9426e84e3028224b45478a990f79138e1928421028224b418a87a289bb2bfc3e543f382b6006440483f3097b216c3d7831502810fce05d87c887b71a1434f81d882b7056c00c834b897a1eda0adc4e30032056c45d88d914ae0ddc1a582d90842016426f81cd07b50d2e45d88d914ae0b6434881a9038a073434a80f70d31056e0d3801909c60d2c1928421162e056c3e384d507e5056e23387bd0f7e1ee438287c7080213542b1883b0f8a15041c084c502161a0c21984350b3e13dc26e85250a4e12dc33b849102b62ba425144ed898a128a271c37900310fc623588d284d70d7423f826b07e112f646c88bb14ae1ae21bcc3790f9111862c18b0a87bf0b4c162882886f322ec41482d883df0fbc1f685ac834f00641328a5b0f6503de2838295034e123a072c1ef0979032638780e501ed017614d8460803301741bc88030f1a09943ec832500321f0c1ef884901920ea63d488d50751032640181b31096158c2b8850709a620ac064893687bf2b2442543a9917605860b082d881931acc43380c886f30174426435b825604b403782510aaa11620ecc4670fd1073e327887309d9024e17f8093060906964ff89e90fed05b63d8830b0f35053e03f834c80bb01740a782650f9e0cbc0e7414f80ba053c405843f0aee0de400c84670daa24b456c86eb0de21ff4342888710e61a8c20a8a670b2211e41be83910a060fe440284d90751053e1bc858f00ba00643db82d911760b4c2ab82c30ade15c435c81d103ae2634336405d88ce017206ccab30d4216a202ec37900ba09943be832500321dec47f82d911760b4c00d82c30b061a5c2d581d100421bcc3bc80fb10ce0c1c14a815306b502962d685ab0b022aca02ec37900ba138c19287028127053408d405d88ce0174271837900321d943b586f9064a1dcc2b18ac90ae21dc414d84c309a60f643b4888701b2024a02ec46700ba138c1bc8325003202942dc801b11fe1f2c3e38577087e25a437588731186164428187c480bb119c02e4125815e204202ec37909c6006402e80a5003502a62698938814b0c942c185ab0de618ec48380cb10ce0a6c4ce835c80bb163c271832506f2006413282f511fe1c143dc87bf16521f1c02e87c5098e0f6430d88870d5a036420c8a6701ae024c3de83930cb619140528797063600240d283570d6e195435184f4814b131c0d985070356053c2554093864a049420083810b4615040b6810b086a2aca02ec8ff092e0b3402e8093034a004405481d913ae2712049c5630b12024c35b405d899a125c461838900a623bc1cb84b30b320f7c052805c859b0e541f041a58b120b3c0898a9f060a08f411c8a1f025604b4037844f00250616167811315ee004a049c2cd0126158419d8411034a061227ac5890cae10cc2cf84f50a42146408b800a8caf014c551847a89c70de4233826509c61ecc16c82d30582291c00d81d10b06195c3cc487b952a0b7243cc70d04c61eba3f7c30b062a1c343d788cf0012074436147d1836a258a32bc6570ce5175e0e886b482cb070c0eb86b48053014c01441258536175c2ee4019803209940b288030ede1f443ec832508422c5c3e1882b10960f844248b27070223fc3f782b70b060c241ab864d0c9e18f443282f9024a10521c6c1b3091e21e41c647d182ca21321c6c28f06260d5a0b2c01904ca05943e78763101210843fe87b7071a0cbc47f87e28cd306fc35c438d88ce110442189bb039f1f8c47f87b682cb006413281cf0efa1d64192844102ca1e4c3bd84670d02160c12ec8ff0035073e00c8265071a108412e87d1039e0c9433441cf839e1f822e2c3170b891f463af87770ed20c94496425d84ba19a419284e28e071c0c32a86a313291c0e0b287d106ba006c47f8b288cd30594220846708f61a9c43389ae84bb2c5c210875f0df21dac3b28769064a119c3b983e10ee213241c0875d053610041ec810b0e0629ba0adc15b04b9171643d85e8871b00641c683251082207c3ba844102ca119c44d86810d361a9c2a686310d12219c06c835d018e) (q (ReplayFast.packedGroup 6 0x1efc38287cb06a20d741808287026a097c4c0844f026108ee1a9835104f21f2c00c873d04d60e9c10087bf0f721c1459489b115621f1c4ed864d0ca60a842b186890cce10cc25980c504761f140d684c713f626d405e85ca86a729b4135424982d628b4124835c84f318143e4860506a210fc2bb80190e7a05ac58583510c0a0c8c3da83250f660b1c18f856505d609ac00c873d04f2242c3bd427986461ed419287b3058e0c7c2b282ed01960bac0f18329064e1efc3dc87050aee163c0a08353075209e43e243a9887e06b44c585e5160e010c2f985f710e6174c2c884a1041d09e61a885b911561f1a135c35100be0ea41e8879504d62bfc13c43d186a2017c1358279075211841e887b108fe0b4a1e8c01b07a219cc326889911c511fe45d82c304de1b32230c35100be09ac47f827887a30c8c47f87f687530d441e8835104d6017c13c83a9087e1a744398a550bd10fc62338119130e222448643d184d6017c13c80190c0a1d5a0efc55503bd09e613c80190e7a0c8c00d83250f660b1c2b2831f05da032c1e886450d350f463e583a988ce2b2a13cc7cb087e15dc00c873d02d62c2a135c01900be1f2413582790752091c25e43a986461ebc54c870c84f30ea413c875487531d540b5872f10b615dc21f887706161ebc386826310a60ea434e8873163e16421d4c81f087e15dc23f83d10aee1a0423282cb0a0621fc27a426b8032017c3e4826b0eaa0ea43c9816b051e216c21f8315115217a21d4c79310b610fc3d783a90bd21b94433829b0c050ea619287df057e251c429835307510f4628783d112d50ea621f85770a06131c2c888a10dc616943518aca84d7006402f826b0ea909e642d8577062a21da135c79302d61cbc14d881f10b62ac42bb843f0c9a193c34082cb113221cc232850909e903de1f8826a80bf017c13c815f15a203da0afc32512021f6207bc05f04f203dc1d48901106a204c3c6828f0fb2057c103c16702ae081a1fac6170c620314044415f902620d41ae864d0ca218c444c85f513e2010c01f8a3907ea15340af43f58c9a22643188723102620d451c8089121a11c42f2422f8412084451c81e7117d081e06280bd01de03a443582e3116e081a02fc05f01ee09e411782dd02d623fc00d8307141d08be02f8279045e0b76191825c845f03dc117816b0b4508be07b827900be08bc21a843d02d6240416e835d0c9a193c328863111321aac2fa8a1d07ea160c30884f487eb07bc4808435087a1104219816b00361624160859f05ae13dc23084a905be0344052837307e912a62a6854f09ea0fd63cf826307e911863cc875f11aa096c0e88adb0d810b761168901018a10d421e84610b060a3414d87890dfa1df43c182b709ea1bcc375863b0bde241c16e819b1241118611684410866006c2c482c10b3e0b5c14d87590ef2002412d81d115b61a5a165c29f080a25141ae422f91fe006c0b58460845b236416c82d30396071416286948453160c34084650b32291427a4089857228e202fc0f700be0c8c192831f04f21f7c38682bf0b12030c0448774838f16742c489e480bf03dc4c480f70b76210440f872f038e1ebc14a811f02d60d74326864f0caa226431586a3134a166411484330b3a196c2d085750e1a13dc27a830700bd08a60b586550d4616644d2864f0c56193444c829507e211fc20280d909ea15d42bf80bd0b3619dc27b80c50bc2172c03282290499071e4cf81c70595017e127824b00be08bc1168a3088ef0dcc1fac36f0952205a04ac09501e10f662c1857f0b020c6c324867687a30f4453242798f92006413c83a7863e0c9419185eb0f6509e607b82e90f8603dc13c877b0f9205ac3df87b90e0a0f64219843d086a0e9c34d86a70d3a226443386ab06ba2a1c14a829f01b21e5c27a846b07ba152c43e85ad15a61f121d3c7c301ee09e43bd87c907b210d421e8433023e05ac3df87b90e0a12ec3de84db0f8a0fd400d89bf0de6219c1ae8467074e11f4069853f08ed0fd63e1816b0f7e1ee4382858f05ea137432686891132119c20c88f108fa16b4069857f0a560fd226ec16b145a0d741798295053e1bac18d83010d56191c23585c708fa14fc4fe44db8ef6137c3e1816b07ba1e5c14a835d0c9a1a243e38563096608ea25dc7c301ee05ac573447786ba2a1c179829f11621bac35589fc87ef119c3e143dd8392136a1ecc11f02d61efc382858f156e1a6c353869d1132219c355835d052a0a7c3cb89bf05ea0c0423585ad0d0221f429c854b0f8e129427e87c4860305ac516835d150e0a544b242f386ba0a7c2a0427981ee09e4174c0c30eb90a861ec87c284f31f2407b82010f861efc3dc870516520fdc219843d086a0a8418f832506460ca419387b3003615942c482e915d60b1c27b85c306020bfc08b822704f2275c17987c50196131c4bc83dd09ba1af2150c43304022ca40b58ab11362193432886891132186c3e389db0ac612cc11d87c5098e08240f184bb0a4a0a8423b85ac89670e4453343f780321f0c07b87c907b20c7c19283230f66006c2b282c70b122a7c18082e905fe045c3e38245858e10440588801138620dc12243d984022ca40b58ab107131954351889481ef006439e80f7064a240439f40f78cda00643a7873d071203dc529873881ef0b643a880f70a0e0f6439d40f79202) (ReplayFast.packedGroup 6 0x15dc2c986e50c422a4c29280ef12b212e206fc50301bd05c616382d30f89037e14d85770b261b94433835f149a1b7c3568621064e0c942638a2501de083c0188a04805315dc12a805f00521e243a5829b030a131c10a88388053095401480df0e7104ee2bb86d90dca226443385a912d20d5c1ac852b02760a7c0b840df80be1dec10a89010dfe1df406f8a5503e9037e3bd804d852a1802014c25500be11d402680df02f60c54185831700360974144818111fe1e5c0048299086609ac0fb86b7098e132c0d280290f790a660048133025a01ac08986b6851323fc3ae425d8a0608540d241f78aee164414d89e30a561b6437286e11132219c310866706ba1524508809902e200b4018820e82f70a6c2bb805f06ae193432786510c6218f444c88730c3616a40ce850909ce165429284f70a0614d421c808302f607da041c563010507de3ed81a5102e02e20bdc21502d724043e240df81be0c5418583170e7a1cec39b801b0582002446781d100ce1b2a06fc29b0aee158c1ab864d0c9e194444c88730c3616a4273852509ee140c29a87510107133424b8a211389013612a856300be0c7c19183250036020c01586f50e12107c16382ed05d6037c06e81f903ee192c046817b009a03ea041c32300360c9412a805f02d60c54524832300360c7c14d85770ac60d4416389ab01060bb4175821501be078c0fc808d011e203c2ec81a50a060974263801d088e10e4118425d91fe1ee2118c32706521794311832305362afc55989fb09261aec35e84eb0d5608c200ec5030b221b9436f86210d0a0074107885f0095069647f87c482d70c9412a805f02d61cfc3d9841f064a0c8c00d85770ac60b0410a8571111e1f6c26187d5111a06920b5c32300360b1c18f82550ac6017c1a8808305da0bac0fc81f704ba1cf420f80df01ba05ec35b816b01f5019e006806684f3010c0238950830b269c44f8a1a80cf044c1358adb025a01bc03383c50b1a0612135c44d08a606160c2858b002502e605c801a84ab21643c882550f8e0a6c3ee8a5500ba07d4428850b14e21eb2132c15d0b89098e18b889310ea067212fc4530265095648087c684a313140d241cf8f0e1e3c59281ce82ab0e3c1d540bf898a140c1c0819d062e1b7c0d286ad0946125406380bf036e21a40aa8a9a8493060407d423b870215dc281891508da11c42cb829f088e2aca11ac4df154a01642ab86cf15f108a620f88c910c1089620f88e4842b107c56441df883e223c2968832839f271c0d241af8d5e123a0d2c3810a062a2c37440e1862a03820cec3171101065e4e088bb15f902ce0f984d50aca23940c18225093202cc0f888ae832313544728183073505ae026808d03f21f1a07bc715057e159444b841f05d624d429680dd11e6067c10a86cd03ae008407d848902f607e407b415f90521e4a098c1cd0f9903de0ee84e1004e0e5a052c567129d027604e81c50376072c34a409d8ef207440df869680bf029402f82650f19022e0b385e480bf029442680a50f8629b41a880a501ee017c42785770116006c185809d039e069205cc2b701c50276052835100be213c045801b061600643a780f70cae047c2bb87c310261c8c41a89010fb20adc05c86d9013a18c40f28242817317a42c98447087202e432686310c7a038e272890681730c2c1008b2706ad027615b830b0aee1b6437286310c7a2264433890706560cb448782f912d216a452680af09d210a44cd408b86a2029407b805f109e15dc04589ff062a073a045c351014a1f0c16080190e9e03dc02f884f0cae1ea400482d703a2005c04e843301150276089809d15b602e4037855b081e0612045c0a50e4a0d4402f80190e9e03dc42786570f521f0c00482c105ae074400b811306b6054c1a88019014a1d3c06280f700be213c32b87a90f860b0416b81d104c62124480857701c6022c1ae864f10e62b7a045c7a90012005c08980ab0fb20bd4427835100321d3c40987230e4a20d414382890532022c439859109fe04c409a834d00fe09ec0c881df025904c639188350bca04c43118234811718cc045808901a21792071c351003202943a780f700be213c32b80090f860b0416b81d1002e044c480883f05fa0944095814701c5022e31985f301160b8a098c8130e4620d42f2886b0e6a022415c8495033a18da07bc0a502be1f0a052c3530f920d4400c83530e7a05ac13c87cb04d606a41d3823b0ef603dc12486550d46225421980a509ee141c2cf87c50ab22272052c35100320d4c39e816b04f209ac3e583a701ee092432a86a3014a10141fb847c814b0d4400c83530e7a031405e816b04f209ac3e583a7047603dc124864d0caa1a8c44a84330b32269444c87bf0f721c1427a80a50afe11ac4da85dd0b961ef40d784db0f8903de1a983510f2e09ac00c873d04f21f2c1d3823b0ef6030c0b587bf0f721c1405e80c50262006c2c180f7086610d421e83dd0f8a06dc52f864f0d3a1bac17940f782d60b2c07b864d0c9e195444c88650d4608a207bc58302d61a04232846b059602f454385e50bfa262c08682bd032e0bec320863f0d461bac07b413186a60d4400c873d04f21f2c061875d0b120fcc098843315d6146412a8980826309e41a883530f9609ac00c873d074e030c3ae858907e605ac0d482cb07120bd43ae873d02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x70400085a10b0a161c0a989c910da14840d9879883a716bc59481df040e006c0e988dc840f073c4ae817a83bf011c073858f01861d7422a865b0002054c43681b3063a1e5a033c29b00ce0d5a0d2c1a5118503de28c844b1245013601480f7009a0b343a9805f083e16bc21687c682d727cc467404d81ee017c01485af009a05ac2b1893483a7263c22a81c1038f16842908a2a82f71e5c17a85891116071c58a851902f5073e22a865a82f7112c4c0416b89c20ec2026c74700be16bc37a87450e961cf43a4873f0ea2178c0b58741009a0c2418387370e7611543eb81c082d716bc2c4859b0b3a2c540e0844b0e6e0e2c1c685190e7503de02f80290b5e26ac2b2893481570adc48380838aa218d424886ed12e9019e0418650805f0654519402980be0954014802f04ba2152017c02904aa1e5401787cb00ce24043f0829b01ee0d7432680ab0c6205764d6801a81ef00a43ca816b005e1f2c03389010fc20a6c42288230e6605740ab8167039e18d437681d3035a03dc00d832102f5074e14d8206839f131c42288230e66073c00d832b117a17941fa8a36839f131c3e5884510461ccc17a80f7039e185c30c88990d56074c282850707b20c6c2d483030c8d074e26381fd0956153c1c28a38839f28dc117416b805209543ca802f0f96019c48087e10536158c0b58855099a125c1ab864d0d1218c406a895508362764448416b85360d5c328861b0c9a226431e863110461ccc2638a37018602ac00d8583056e0cb4121890705f216ac0f280cd0f7502ae06187770ca6199c14d84c713f6194430d8a370c9a2264318884510461ccc160816b0a0a141c3d886d305ae06a40e8820904221b340f28043015628e44358869121a11bc338419785360d5c328861b098e28dc332864d0c62011c1c083a50a6e100c4488a3882d7194430d829b098e28dc32986670c9e1aac42288230ac6150c2a4852501d220cc26989f501ef06a446740e9898e193c355864d0c620e0420184a30a9e28e2041c61b13a1019e16e87ca805f00a43ab805f083e00a442288230e661e5412a85630f96085444781df10aa1d1c01789010fc223fc00d804d061222ec3bb82d304920b6416180210d99013615b858305360d5c326864f0ca618c431e88990d56199c4fd82430656241c17b82f90b5216ac0f289f9085202bc02685050a0e1732026c9370a9206d420183fb0a5100be3e5831f064a1f844e0819701ed00a612a8029005e1dec02f808304ca1d64026831506161de400d82c1119e019c04e404d80be020c12e85770dfe164c3728867009a0d5a041c577064a1df412e8a55111e073a017c57704aa0a6c01783e907de269c0c286eb0dde130c26388730cce20e40708545092e1e9427b84b103a61efa017c02904aa017c0748083062a0c2c00d816b04ba00ba044c6e50c4203bc107402f853615dc01787b90e0a1f1428184c7046200c64f1835d0a56055c0b38089144610e42c8402f8aee098c02f80310a0600ba018c2c10ee21eac00488cf03a2019c34c402f8aee098c14d84c713c6149c295826b011214242c88433087208c41ae815302ae059c52c82bb144600bc016803113521c2215dc009119e04b40e8811306d908c6263864d0c9e18c4355828902e20f5438441718536131c32986670a92193c3558a250346194430d857713c614ac044859108721424293805f08ea05c433b86590ce2185433d8231146a101a044c4c705361b9436f88670c421ab41ae8a2502ae059c077820f006201e430981eb01120a261b78373094509ae263829b0f321e7c38080890a12164421c86710cee08c41ae815702ce17b2118c4c70c9a193c31886ab0346289443480cd05760b7a044c6d90dca18c4433862106ba28dc0ab8167011217920b5c255005203a402f825d0462140c0b5423185b6020c185801b0aee098c14d805f08ea24043dc870511be1d743e284c713c61494293852b046214242c8843904d602e40da817084d71ee42de86790e0a1c1c14d87bd04d622c420381570a922a841ae426b811e059c02183bd06ba1564328833b0c362562118c4c705361b9436f88670d5a0d74512815702ce01e43a6828882e315dc14d84c713c614ac2938047070202e430e81ad07f6100c0b88a690b2105c636c889912fe25a205cc93d1559020e2bb826305360d5c326864f0ca218c431e889910e6186c2d480e10a122ae427385950a4a14d427b85030872020c40b87c50f5619c448087db01721dc440b87270012233c0d481d10412084434c81e5007e02ac43440e9805215dc131825500be0c7c1918325003603a418a81710f661d7c3cc82c11606002446781d10d8209ac2a3806f15b505c6191801b00be08c4281817084630c8c00d805f02e20c8c00d82c706aa0c541948327064a15dc131829b00be131c52a87b90e0e1c1446f875d054214242c88433087208c402180bd018a104c14c87e702ee128c41b871d0d650a8626386df05121ab451281eb13161832144c4c70dca1b7c31086ad041e2894021817b93161792074c3250ac6037c14487db0f66133407484f70a1629044e240e9864a037c3ed84970e120ca4193829b0aee164c36c86e50d12219c526835f0bda05ec32f84cb072603a2144c05f01be0c8c00d817184ba05c2074c0e9083509762b18ac9141606960c1883a82f7) (ReplayFast.packedGroup 6 0x3740ea82d4803b001c02f847510821f244298b1f0eaa215c263801d062a0c2c18b87af0e1a1dd4480818100121f7c19281f70866181c01fc13300d61b0a00ec4c710821cbc14d857714ba017427389570a561f7c3728567057e219c1ab835f063e0ca404c82eb1426203c0f184490bb20072014c8790f910046223850f0b21001e003802900be004403385af009a1f1c1cc81a4802300fc003802900be02041a8825d10b21f1c0e68a7115ae1eb44b9850b0021020607380b30f8e07344e0403f80be001c014803f045209743a940678b5e2ad2031c51f0a2e2602014c06310a2017c01485af114e001a031c05f0052001c031804d8b5e229c026882e80c7017c003808101ce16bc03187c70ac61354059856b0f66060c19280d500ce006c2c180aa80cf073c174406380be16bc00388a7107a1cac40d89010fba0c9406a80830036160c15b890700c62a7431c86310c6a125423885f90c9a1bb4190898b00ce02542f240838b5e229c1a881cf1532233c3b989730f5a06a41898126810316bc01f88a70ea622d449a4063856e1542026c4df1195012e1c084c5094602f406287e6805300a403188ad0f8a012c02687ca80c700a43e280630f95019e0ab808a80830e0449b83a50946010424a80bd036d018e025800700be013418b88df0f8e1d7445388e5090e120414c404d8a0615dc003805f09ce1b6437286df1132219c33280630b520d5c1ac853b0a7a01343e3888f0f79018e07383250f8e02cc3d9404b800e017c01fc7c711ca107c39e40298052001c02f88ff003600fc42a885103221f6c473822c807f006c1918583000e017c01f88590ac613540c888e50fc2060c15b808312a900fe00d83230b06001c02f8503151e00fc36c86e50dbe18c444c88670cca1ab44d385a912d20d5c1ac85250a7614f4143828900960714026806309be1074447821f11ea078c12187dc80c70714417856309aa2b741568a570d2101361c080ef0749012e14a835112e61c04447823b0f4500fe2818a8f0b2500a647f801b000e017c0148751044a2142014c3230b06001c100805f08ea00a420f823511ca20bc42c883d0e56206c4808a550a060044273828d017e04ea014c3230b06001c100805f08ea1d5c37a87450e9600a43a98a550db204ec44788990e920c8405f40298eae29542fd401190b207d43ee40078022017c01480070b5e00fc20e81b10f2100fe2d781a50f21001e008877b0022017c01485af000e006c01f8309060e1d643bc84550382081c25f8a3a807f017c01485af0022001c00d8323009600fc031877d056e2074073858f0eb207a422a8abc807f16bc003801b0646039c3c7858f083a1e1c1c08b2501861d6422a80010b42054c27b835914de1942003c589039e00fc2cd859d162a112c003404b80221ce4008805f005216bc20f88d10add00fe2c4888b040e14642ce844b0915004602f80290b5e00fc2e0802900be16bc01f841d0362012c58e83990022006c0268309060e03dc22a81c10b4216142c387ad040e020436e80130d69013602f85af083a06c4428804d00c60c8c2c1829b06ae1cac40d87dd0c9a194432982b70c6218f430d86670df6243c17c8243120e28dc4fd81990249018e2b2852c809b017c23a81b3051e0c8c2c185070ce6061439589e30c9a193c32886530a5618f444c862b0d56186c33385ab049e274c108854907a6153c13c813f05f1012e014805f0b5e00fc2e0802900be00fc20e83990022006c2d7804b0612018c07b404b803616bc20e81b107320134428806300ce012c3b940678f5a15bc2ab82d111aa22ec2eb4063883a07042a9852c809711d40d9828f0646131c28386730c9e1944329862b0c36199c030824f0422152403183d30096176c20340118b5e16240e7859d0b362c54225801102f60b0400385190026024c12988ce800f148c27880068023091c29184f1009a001e1608093000e0044579404d93b625f43e3403f809a017c0148067007d02e62c4816a80cf16bc0d280c30ee611540e089ed0b42161c28d876c807f017c01485af01721ef401f806700360c2418387690f4611540e082070102168425f85870dba004c34840678b12073c2ce859b162a1da422583130f461b744f3403f8536013402f80290b5e00fc3ea832512261934318815d039e030c3b4403f853620b438d880d104e1d1c02682dd00ce0d5c01f80430c9a193c344889911fe006c2c1832114be16ac53584711212106a05cc747009a00a402f81df0172074c3e240b980be00a42d780b9032e06d400d8309060e1dc43d584550382081c25f85870f1506d62c481cf0b3a166c58a877108960c4c3c585190f55065e14d805f0b5e030c48987710c9a115432d80e98c621e1400d40b981d20e0419282db008e039c02f80290b5e163c14d83a3032e006c2c1830901ee115400085a102a613dc1ae80b90c3a19340da84030c62184445e40f79032081c117859d01ee166a117c5850b0e248a103c4510a4216820cbc5890582166c27b888d017103a61c08325008e0a6c1ab83a30ca2031433283a507420dc40cb80e883bf077c3e289010fb5077e3a385af03a624040ef820700360c24183875f0f3211540e084bf0b42161c29089c8840f16240e7859d0b362c543af844b13920c4c2f841df8536011c07385af0b1e030c3af84550cb6)) (q (ReplayFast.packedGroup 6 0x16fc32c810300cd019624f836906ca0a1c0b3885912021f7441e881b0e56215c00182d91176212c28181a902ae10fc2bb87ad0b221b6437286df0dc21b8c44c862f0d5a199c0b58791163a298c0d18a250dd222842a483830a56101417289970bbe188c2df865900ce01940848237049905ae52b88d90d69059e2d8885682bf0dac1b483410dcd057649887ac800716d4001880680a7014c35a415783a206fc35a414f9176235413786b4827f002440340af90e61aac0d980ae827b140c27640cf8832105c067842682770dac1b38189067903fe2c182f9121e03fc080822a826f076c0cf84d6824f144c12783d7095503c62c18a50808b01140b480f080bf132406286ab108e02f402f41238292254a025c43f0aee119c1f880d50ba2261c19b833502d21a4c34585e50c76031403640198032048c093804b042a201a025c04b100504b614e828b1161012e0258140824f049c0548806824f006409381238246202a093c8050ffa012c2bb8a6d04a1048e20f8acf0a59012e02588bb05b20744334404b8b1e23fc02540a98ac602a2090c57909fe164208ac33305f204fc2d54113867a170a088c60b04722c3a087c33105ee09b42d440fd87822b5206dc0db01e501be149806e81d726442cd40d98b4e16b413486a0816f00243d785b10f3902be288891a8097012c405879d061e1f8a04dc35502dd020e227898080bf10f421a841300bd02062c8854b03f901c606f8671019e19741c9841a80df131c0d9820880db262c15c85ef03360b82034cad10f19019e2bd84390bcd017e06f84a680bb0af440a40318b1600c2025c16d062a240a020c439082900ce2b282bf117622ba018c4f10609009e01383748053107c00c401d8aca27aa004c0670007240400387df00be0c9401880090f26207c397801d01aa012c001877508aa017438682b7120e2a7431986370c7218c431a846d08e21aac30486750c9a1bb420d802910ba0c84123808101b200cc429850507f61314020405d8eea0b042c4859f05ae071441481bb02262a7c182827b06c100be0af82d88013017c00480070fbe0c94018829b003a163c07380d501861dd422a88ff0e1a1c84483815310e1002603680070096002438685830ace1cc402f82db00620a6c00e858f01ce000c3ba84550e42054c0bb835d04ce07e4326864f0ca21a2444c85f50c3616ac2d484710a4a017401784970982020c25c402f903e1cbc42984c714be03ac4c5860d005d017620d80f1008e010c0194009803a162402580070e62017c004834506860234001877508aa05dc2cf806f00ba256c46b405d848e16242cf8567057e04cc096806900ba200429140098062001c00e804b00be039c004898880df1dd453087ae80db0c8c386804b003a0c7c01880e700be001c00480030ee9017605b8430801328bc15f858905fe159c54f8b0300120912025c00710ad00fe28182a9088e012a018c07106a201b401883470006017400e800700be1c343aa87310eea0adc2c1818108aa01bc32686310c7a226412185a903c614940338133025a03f417c82fb060e089c3d7896711aa00fc156810f04ae0a14046406f90ba1f24099812d11aa01bc01f82ad022a096c50a89928063000c036805f003a001c018404d826e28442a682de80630d443aa87750f9211540c085890582181c01882ff0b3e256c16b8009009a06841b0407180da001c3ef40318b120b042cf813305ae04b4012825b0222053c03840038006001c077400380621c341848583000e01b43ef82b71082207c397805d053603841ab864d0c9e194c318863d113218ac121890705ee0be42d481e513f202bc2748105018e048c090886b0b96000c33b862707fe08cc04d850d04060182018c0070061049644c86310a56079c43d40f7913218c409f813d121a0b7a077c3790f250206268808081cb159c11140b58ace02d206cc1ef01b1038e2938b1081c30cd437d40df86e61f9a05ac4d1016902fe167883e8177159c17840b38aae07c2019c033121102ae0c48afa812b158c07240938b1214ba045c3991649022615f8a468107133c1ca4081892e1f02036c90100cf001c3e4405d800e0c94501404d847e0904361806d13250076003801d10b500a60b3829f06b90076014804d000e1ebc3e480bb00390026004873116060bfc54f8239047a1b0c0bb899300d6097a026c315052a247c070403191fe1f22014c01d064a001c3e487df07be270200ec00710b6001c3c9801d00620a6c003805f08ea1f24014804d0c9e21cc0708a710f5d01364ff806706ad00a642b84970f9215dc131877510821cbc14d831f06460c9419383290e1a00a43ef82c1062a0384285856716061b6437286e110ce199c526835f101e17b4307867f009a130c02e83cf1326162c2e18a9f03aa12c202ec4cb0986101c2a285a5151101363728621011203bc0ca81ea80630a6c2bb8007103e1cbc42087c910a62c7c263804d02e200c2026c57704c61dd4420872f103e0a6c18f8323064a0c9c19480df0e1a1f7c18a82c116061ebc15089830b22264c219806f15b61fba00ec0070f260a6c00e80070f921d5442b804d00ba0c54033c30b0051017600387c91082207c2bb83570c9a193c318863d10e60674070850909ce17a401489010872290c07187de809b0c7c19183250e1a1f7c160856705da) (q (ReplayFast.packedGroup 6 0x7d6228801083e3115400841eb883e00420f2c5b50021061e0c3801082c316cc008415f883a00420aec0090ffd03a6343854b03d5029619c82c7014900463e180111099033e00e8a9681570afc47080ab02ba00ec10980f280b3228c02c80e480e3069458b81d880d305dc2b8403f834a005e58b842103b1004616c8011002e0b4a008c1a902c2075c0e882d310921ea4160801b0afa0c3c008874f02c20944054882a802300440f28848802305842bb81610a0601a416c81a9002200fc33a8413010100fe0b0850305b206a401f801107060e1403484c70e46204c41a80e90d5a28940fe80cf08da01c2074c1610a0600fc0088383070a1c8c40988350dbe164421c80e900e3124c038401182c2140c03484c70e4620d453786df0b22004421c815f018a02f406f41eb8d5e04f20f3c2d9035224fa00bc2c3058a005a0b0c1610012200a0b0c84d109e1f0c2d881eb086607c456888bb03ce1e34424817110560e0420a86870d5e05840f9c1b3091d07c6426884f0b6204dc426842502ee213442781ef830a252a0f5c7c3109a213c2d889ce83d32b0c49b41618f5223540b041e78f86079645d87eb0696005a0cfc197003a0b242b04179800e26420b8c421036105be1c38aba82bf140c3e180e985b20b4c0d48069056a18a40fe403f8e46204c41a857701d20aa421c803e81d31f0c354890105a61f6416080e88297250c5578824828f15940a540a386d209cc0a380a3006d04ee081813b02f20442002c00502bd040e002810282d7001433e40c9800a0322089c0050225009e00280268277001409d40bb800a02ea0aec0050fd9039600280e4816b001405a4055800a01520aac0050dcd053e002860a827f00140cf4129800a173a088c0050a6503fe002837a818300141e3408d800a0f22042c0050aa901ee00283be8077001419f4039800a0cf201bc005011900d618680fe805711ac508847a801f15a40da400d898a140c0b74005800a003c006803700561a4409f8731001e001400685b10d9a15dc0078005001a030400b843f055200e2015c00f000a003406080170e6204a438b871f0056002435c85b10d9a00d4210804b0d9500d604280c100f61034398803b006a00141d784d902a900de0ae800f000a00340a786cb0072003c002800d02d61a44007800d000a0e040608017006e1a94220811082d71cc40428005084223340b884d9071d053e0078005001a05ac34881290182005c39887170e3e00ac0f284d90ada154c346804b0d4a1b342cd859d0a2a053a0f2c00f000a00340b5869100f60304042803b006a0e3c0f2840d075907960bb873082e30304042807b007600d420683aa82d7039c06087310732109409b40c18e62003c002800d03ca107420f86910d96002435c85b502d61a5c0b886b701861a9416c818703ba0b4c06083690582095c4a941e58e6205742da8137830a15ba001c137000502a60548002836306c400140a5814a000a0efc4f90005025604a8002837b06f400141db8502000a0ecc83b000502ee05d8002816702cc00140e581ca000a05ac0b50005074e26b8002839f081400141c58676000a0e0c8e5000506de368800280b7016c00141b5937a000a0d7c8ef00050696564800283432a24001419f8bfe000a0cec9c50005066e4fa8002833307e400141978936000a0cac1f3000506462668002830b158c0014183896e000a0c0c497000505ee4558002807300e4394417789a6000a01cc0030e6200ec01c85630efd05c61cc873102520b6c01d820107c21cb20b7c381087e0aa40b6c27d082905ae39880090e2616d40b2873082d3135400140858786021429887310e5a158c01d80390982157c1698706829f113c22b83cc806f05fc01a803701e5025e0b4809682531c2c094814e82cf16c40b2c8a700050576007800d000a04fa0a7c14f0e0d055e2608002829f1c2c0028089123104fe00486b88253159439841258d3a0762088c3db08290426202829d0a91020637186b10101036655980d90a85040e1b5836905560cf2001c0030f8d03e62c485b10b3903263058111047204a41304003800604fa050c57b086e1642047c50b11d1019e19a812480cb160c459405381aa22e2001c065093e215c0478003109622d42b6856f083a019c270400380a6000c18f890107e21f72047c14f0f5a215c24f8003063e24043ee881b0e5616c42da850710b2212c2bb82d9117606a40b58791163a0a4c4f1852b0a4e023c47f87f3061e23f43168a8307a6265a047c72d011e101419e8957061e1fca029c75300ca000c48088bb029e1eb40b5879110ae028442580c906c6236c417842105a603ec161805281931d4c45d816b10ae019424f88b50ade15b421084e0814306342da841f06d609d4157807d014203e2001c0650006019e16c81cb037622ec35a40038006053c3d640038006019c3a980c91096061c0618772819324043ee80670ea623fc49587f280cf000c3c8817f0ee6063442580671202091c24f82d910de0324010896d0d69019e220806712de20ba033c1b3070210540d786868007000c032c85105b222ec0b2400386d20d940b3885900ca215c14389010fba000c42580670f220a9c0ae40678a0611242bb85910dc2199c36f86ad0db22264371883d10361cac26381a3144a22844fd85490a5610141fe82e5132e) (ReplayFast.packedGroup 6 0x241c3ae870d0cb62b8c44540978f7a01b43e284d901ba057c06f873d001227844628ad90aee10fc3428a7d082a13dc1be81ae80db037c00487b7027a1f2c03685830e1a025c3d9856503c1025e004813d0f9601b446280dd0f7a057c2ba89770afe160423380df0e7a1ee438280d5130e1a4c34586890baa219434d8415070608e41f88097047d01b606e87bd02be119c06f873d0f721c1409f87b301aa261c349868b0d12221c2ea863b10ca1a6c37683f11432281c04b8271066e08fc293823d01460e14036413f80122b8409ec0dd0f7a037c39e815f0aee0882072c0c501c9037e3de842101b901061c088650d561054020813d018a02f422380de8243140c48b40ff824203fa09cc1eb0271048609084c50f960e0409f8433040a07d420a8a2b13021a1c4428af50d5e12ac00a816503661dea09fc13f03d61cf409087cb01861d740c381330b3a16841f38a2a827f127c09c40e98702105407482a8827304dc09c81e501fd04e606e87c5026e0034090c009118903fe00487b681f70ae411f40b588e2262c11a40a1887e1aac43980bd014202d2072c0bd0485037603487bc80e71ecc1698b0d0aba022413782d903ae1f7c2d8807281b70da41b5897b02a209d401b40b7831a05841b440ab82ce1dda051c4350829024642d81c10f2901fe14b891080ef07c42ce407582aa085c06d405d800e167201fc0a306cd005603f879900ba1ec400a803f0f3e1c04025405d80ba01da024c36706d625ec02440738b3601cc2ce405d807e00543cb80910ef201d402e82d903520572048c8d914ae29e203ac7af030a04e43d7405d8f5e163c055817a802b1ebc03b81e502f61ebc00a84f700ee079402e8779007e01643d180470f56132403a401580ee02443d880b70b0a161c00a87f8816f02443d887af00ee0d4407540918f5e01dc0f281370f5e01dc0f2817b0f5e01dc0f2809102ca1de2059c1e502c902463d585030f5e057c3d184c500ee079401f804700eb01d43cc807f92021e5a03ac79701861d6c0c3836b050e079a01fc7af00ea024439d87af007e01d405587af0e76003405487a280eb01d406e87af016e1cec03f80090f3a05ec072879901f6119c013879b1502210c059402781f2024c1f1802681f705fc1b4836b04ea021c1a788ff0f2d0396219844101f21d6c0bf87fa80eb03743d780b70e7615942b78b1708421e8c0bd88eb08020024233879d021610cc220875b0b3a06dc2ae858500ea148a06ec73b0f5e07ac05b80090f3a02ee0c2803a816f1cec3d780b703d604da05bc7af016e05ec3d540b78f621cec3d7800d016705c43d140ab816e1ec203fc7af00fe00fe01f87aa80ff1ebc03f87a308420702052c467034101fe3d78169014a01fc00687b0814b1ebc0f585730123079403b407f816e01760b287ae80b3057c0d8401f861e05cc36c86e50dbe18bc356801e800b0adc0024057872a055a027c1410eed00ee2d8856e806b07942b7400580ba00d2001c1950176000c0ef821d00a2015c38c813e800702ec0018057043602cc09f4003832a007401d807f000602ac0dd81cb01fd000e01d807f0122065400e80a505de037400281b9032e000c29883cb09e610440cf4005832a029400e82ef01ba00ec0c4807f017603fc012804f031203ec072816900b2048410981f90009048611181fc81ff023407f853103a5029601d8189014a0b9c07940a58076062405d8364807702ec0ca801d027e00ec2af81d30a4a0d940728169014a01640c6817f0eea20c4386858308ce110420088c081af035c20c409988f6026423c41158f660416586875e820307240ce40b5824228942c8854b09461f441c18242815703740554091816a03740de40498292063a00fc8990c7a0c3c2bb850703660a4c2638a83151a2c245318a25024e12ac549854f01220c8400f81151566012401a8101087616942154101820204141214073962a009e29183cb043d004e0af8394801708140fa8226800f08ac00381c3001608bc1ca81d8801708bc005822b0b0e16142ac84d900e612bc0098026848b16c42a981f5134205be0f5856e800f08bc00387b70aa608a2039c22f001615640b7404b80e6012a096c0730259026e039809a806b01cc01a405f80e6017a121c07310c5037e03980de848301cc435404980e6012211fc073144d08f603988b0847701cc1dd423980e6196211ac0730bc901e60398078846701cc2e4423180e622f2117c9cd0f9101d609f817f0f4d00560b08074801716142c3822b095a146c009800b002a002435c89d7129a0752116c5b1158d08ae2c3894913ae06743e44087810e1f4a113c00912bd057603987ab098e1c0447587a3008e100402f8663074901de004879c80e701cc42283ed07de0fac2bb89b880d30614034407583ea1682039c07302ba209c4208009030a1ffc4a584c307da0fac1f4839c80e705741dc807300ee0ed41db8075147a0e5411342298b6206442b6422782ba0764420415d82ba21040c2813982ee252a06cca3f01b102062818080821f160c087409b8272026a08ac5830229013609c804c844b11d42db422388ea108a0c7c475031d087e23a845a842b11d422c421388ea102a104c47508b900462468010840f1134008420588960042101c483002106360c6801083fb102400841f9890a00420fbc4530021)))) (q (q (ReplayFast.packedGroup 6 0x8a024c10d0bfa08d2007c6f9001d010e21f857708ce0504478847b013209c418c809a80830c3c01cc00b0045005600586c2801f1d94025400b801601ec16c8a7b05a6010c2af8557058a0ddc046869900921b3400a800d0d22003c034401585b2010c16982c500f60104365801501861a9200ac0390092005416c8083017e03240ba8132810700e403d82d3058a0b64021808900821b2c15a800b06ce0c7c08c404980720b4c16282d9008601ec1bb80c10aba155c2af800b0b62020c2cd80b906d60d9c0a7827f0506055a020c03900f60b640218a7b05a60b1434c80c10aba002c02085b10106166c0bf80b906d50106366800d01521a4201cc00900f60b6402180dc8017002c0248136801722d402481eb0026057c020800b0ada130c03d82d905a623fc0d480430abe0b14386809d011a1b2c34880471282185c01c404185a60b6402180888017002406f80490012028c005880b00b21ff4388805500820acc3198784814701ec1698a7b05b20b140218698801702b40058585014603aa06fc9010f9d012600482d9008601240f280dd91761ae206dc36b12f609d403b401b804e08c200ac01b0029036612380fc810f091c04340d782760052069c26f00290346123886e819b091c51440c98222005205fc257002902e612c80148147146400a4097848e148a042c24703b901de12382ae809306fc00a404383a2005201dc16100ed009e0218290800f001c2d88754800f1d540248749000e166c2ce805d004e138c529851515ea1fc439c40278ada001c02e8083007602e4013404982ee15b201dc0070b3608a407e82d90076001c580859b00ba096402440078aa6001a041c59d162a087a013c8cf004e024c07c81d10a42094c042821e800f001c3a88083002a01743aa809702ca1ce446d874902ee2532041c0a301061d22051c05d0b121d042c2855900761cfc54087550de219d40bb8a67072206d2041c03b0e7e01744d085210b121d0454087550de224cc35181a6807701743aa8097010600ec4f081771419025e2d88082812b0a4c22140918a0e23a202ec75500ba020e004874280bb05e4041805d0ea1020e04181790b3a1574169873c810702ec0af8749070205e42198083048a105457a8687002a1abc0f981650e71017602e8aed010708140fa838a80f7235400a404d913218c42358337028603dc026814480db03544c5815a80d70024402406794ce035c213406381861d52028c8bb03aa0b6201cc20d0422078c143815713de0d9a019c83308020e5404a846700661f8410081d910aa13141c0810b086611043bb805102fe2b3401c4051941a024201cc17f02fa03cc01e8051074a1b34330889915021c3401c80be8067065400180330045017e21f883280af294c39e405580321d0a00dc01b03ca235402a401b8036015c1048203026d015e46a818700ab22ec16c81d100a9006e1b4836b0222053400d80570411015603d80c10429006e094805511aa0dac15382a303f60da4088814d063e040c02f801b00af0b6412b812a8037117c13b801b056e030c3bb857d00ae154202fc0c3022901561b4836b0206036c031820900aa017c39f4063822222ec091825705b1017e1b4836b0222040c06d88d500aa017c10381f71176048c1c5806b0119017e08180db06d60a9c02a8757003615f415b88d5054607ec219845f0e6e09dc18886c900af12440c2805900ad01560f580f4808b008c3e4403f84e2026411a402380121edc01181e502f601b400487b7004607940b2877b09961ee438287c5027203fc39e8503008e03a40618381008210cc22384390eba1a2c33186bd0dd6061c1d283f908060044231841901a60362011c03f00461cf4036839900e200343e2403f801201b420087cb118a119c0b2817b0ef61f141c088db002a042c21981c712ed008e00480450ef607b4022877b007e160c061875d01ce01b41cc80090f6e10fc00687c500461644439843f024a01b2011c4f70a16008c00a4045807e160c03683990f721c14022800d0f8a01541c881d880ab10fc412814b0cc619940ac88730d3e1afc28485910fd213ec0718465025a13ba022c0c30eba00243e588c5008a1f14576800700ba2c54041404580da132c023803f0b06030c3ae840100121edc3dc87050702236c1d280150cc219ac331816b0c6218f444c85d500be03143d980f10146292c0d68065056e019c29380cd102211941a48a4e807f1c3401f80970f6500fe022877b00121edc061875d00da1ee4382856511ee0ce454b86d703c600fc462800d0f8a0154143829306ca005403180c880ab10fc2bb84cb008e083c30c861f0c3621cc35186bf0a12164407184ee808b00243db80c30eba0154462814700da00343e2843f0aee00243db840107321ee438287b301ba01142c886db01a21b6436f86e10dc6119444c86650cce1a8c53a88f903b2054c076839101be0e7a022c401087e15dc1cc80dd0b221b6c36c86e50dbe1b84371846b08ca22642ea86650cce1a8c022894303b2054c1c8818b01bf0dfc55985a9125e151206ec4f70a16040400a40a3808e011452580c5017a090417180fb05c1025e03680090f6e1ee438284670096261c3e5868901f21a6c0d3406d80121ee438287bd01ba037c0af873d08ce01b43e280970f66012c06a89870f962314349863b0186) (q (ReplayFast.packedGroup 6 0x15442d804501de0804007800502c200e4012870d0b120b044458089022600c403e806901a20b5a012c85b00120154002804501de003c100890105ea018c00ec161031a036c05b4005808a0acc02289f70b06003c220872f103e0cbc2338a810d021bcc06381630c860012007c00900aa00bc020872f103e002402a802f00b2014c000804501de080400f870d00420094082801d019e0ce447b819906ca01dc04f80b1001d00960048055005e0114077820100a6207c397800100421d542638293036601641cc80470a560b6401286d90dca1a243108987004e06ac05a40478002131c149803b008e1b1c31081aa804b000410085770a0e14242c88433087200a401280850326011c29380e4808f000401d86bb0d1201b2017c02f00a6013c00b804500ea002402a8001098e06cc2bb8507087e0ac448082a50102011c36c86e5020a0dbc1c286a30c3202f453a804d048201ba03ac0010dea1d14039c01f0565013e01780530002141c0228017003212d4529403588ca00d2017c0530b1e0894397881f0aee000400480550a0e10fc15886d90dbe1b8437188990d5a199c351802f0366131c0478a25021200ec01183fd0a56265c4b4831f009e1d544c5803e809f013c1b4402f808a000428380530aee0ac437186a30db21a242c78225005e29cc3aa402f801201543c9804f05b201cc03a802e80a7002402a80530082002402a805300b2216c0b0805b001616740ff808b87ce022a029c00900aa01140298017000e0f9404940078eae061400340538002002402a80450122023410080210eaa014c049c9010209014e149872f103e000428383f100a6035419a83370d2625e41198621017a24a2048c4c7003202340b285b115fd023645d802e8043013c16988ff05b20b0c0428021004a03cc014800f085e249a045c05b005102264458b15012d01ae03580c30e9101ae22483190a220e040b68b0480bb01743ab405580aa2022000c0010f89002e02d85a08003214c480806b100a000400b87510112079400580c300f60164043836904ea23fc1a7400180022154005850b0aee0ac436c86e30d121a8c00b8a730ea1022646c88bb14ae1a62000c089000201ac40280718b62002c04580d905a61574038408b8b6227342cd40718b3a2c540384089800201ac40285b100160b4c2ab855d057e0b14161894b0b361a6427b82d914ae06a401080250f1e0a4c0448751009e03cc3b3800e8113130c4d981771059000603588050b62163c00b808900f6016402d859d0cb615744a6800104320b42044c01701861d42035c35100d5020e42984c5106101ee02c836a80e7013c1b540558f6e0b6402a8901030a002c0d4807b0f02033445d82d30abe0b0c35c81d7100a141c0f487fd02ee076c02a800b019a141c3e7808308d200ec347852500e5020e3e786bb0d1211a203dc2d3058a25c2039c4c7030a174c35786f713ba066a038c11f043d01a608f811a801f04ac0074067825e003a02dc1f1001d013e0bf800e8097045c007403f805600fa002c30d0009012626380908077131c04a4039840a05844d14035821e012417c40298266003a00ac0d3117601ec00a40238926140425240198f2600644b682d9004622ec0984023802e1ce4011879505b200a40d485b111fe002c3c780d1010a00940c282d3129615740e7859d0186123c219800f0d62013c3518153128500a606182d3001e157401d402385b2002c47f870d061e160c0d4802303ae1e3c128878700d205040af402391761a5a00cc0090f01005e0048029002e16c400c8022802f005c0148035030a002407381710046002c02a88ff1296141c38684c3120201cc025880d0071012e283838114de2a4201cc4670b062a0437586f10dda297c33a8a6f11da0e041c28066806b06140f581790add00a600b80230012039c02a8029030a012a014c0e7001201540058029015220cc46d80330f2900a60058141061e0aca00bc035084207ac011800b002e01c441688550802119c2bb843f0a161b6a00bc03503d600a4011800b084216c400b882d0802119c0b2878f01160a4c01c870d00b61a6c35d87e90fca152202dc4670d12226420c8a811376032c5048072802f005c01a40398b62024c07c80d709ee10cc14985490d8a11e201ac0a90106061401a805b00e220b424e850b0071016e02d80bb010701c4035405b80e2215202cc187001d013e08e8953010e0d92007c00f0ee9011e43986ab150a1444560400f809e05ec3b881850ada05dc3b484c3001e1d6400487630046002c14981b30a0e236c0b787371202011c49f875e809f013c3bb85b10105013e0278771034a01640c88181030a008c005850b0aee0ac405286d880b3057c00981d8809f020c02c873701521da4027800d03c9016600787590046002c263850b0eca1be402c876900d2057c050868b0d3a29ca02cc04f001e1d64011800b0366131c14986f70c32186c05786bf062a04840f28762809f061400787590046002c149856d02ee1da40278737008e1e8400787590046002c30c86ab03e5013e006816e809707ac01a404183ca0162007c083016602ac0078769008200343b8400f8096061402d875f1276003c39b404b89be07bc3bb4041810602cc0208777030a08b2020c04b009e01043b088cf0045013e2c7804e810700243b1404b839a) (ReplayFast.packedGroup 4 0x760008507002615dc15886e30d461b6444c80050e360114015801d0e9202f415980010a0e15dc15886e30d4629d436c88990c7a0c3c47e82b701860cbc01a401d81ce010a009c00f008a006400480550166011400c800f0012015400281650b6200ca005c00f001201540f2805900b6002c2ce85850116025a007c0051062020c397881f001201540008507001e15dc00680ef03660a4c0f9801f04a21aa4356870d0632226436f86bf00b214242c8808f007627ec219843908062acc11c813508e2004c3ef80cf067206641b28037013e00a2009c23f12d1003e42d80ef008a27dc1498001000a20c446d81b30402002402a850705b6003c0f48754801f23fc00e4005800a003c0008507004615dc18c85fb0db21b9436f86e10dc6226431786210d5a199c3518177030a00940d98293098e2a0c0308a85144a298c01d824b08ee049c25583f909221494295837d038a060c0f1820b005a00f400f83b3046e004c3118445132e00fa012c005002e003c02280190186015a011c005001e002402a8177030a005c4a580c30ead001600285770002003c18c85fb0dc2199c36f86ad0dca18bc36c872f103e0e6428380ef03660a4c263801f150601840d18a250076092c09380230a5608dc312862710d219bc03c823b020e285c20340058012))) (q (ReplayFast.packedGroup 3 0xc3c219870d00ce00440258472801b0004003800d001700040018007008a001438d880d00e5001e007800700060a4c00081b3000a141c00b805d03d220cc061800a800f011400380030002001446d89010fa9001e0048055001e01140018001000a236c419871b101a004c00382b30002131c14985070b060adc19780e113c6149c00c804900fe0ff44cb80650de618ec06282308033000426381b30d761b1c3188621018a006a009c0030402003c004805500e20082001c00f0012015402280190166004c000800d002615dc2c780450032002402a80050002141c02f82b10db21b8c34486a3003a1f540018a730e91) (q (ReplayFast.packedGroup 2 0x112000c04500060614004800112da0b6445d8005000e002a001c0030089002e1bb81da80030604000400983220002003c1d7000100160e6800080070144000c001002a0112000c00100120154002800f000608040d984c7000e15dc00681e5002e01ac02c807b06d2021c13a8077013e029c005825101d2) (ReplayFast.packedGroup 0 0x11202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375156 : (runProg 6 (evenMask 217) (s2375156,get4 s2375156 0) p2375156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h26 h28 h42 h43 h44 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2375156 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4069,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u56 Z2028 56),Z3446⟩,⟨(R u71 Z322 71),(R u71 Z1174 71),Z2473,Z3707⟩,⟨Z605,(R Z1496 u94 94),Z2760,Z3901⟩,⟨Z797,(R u42 Z1726 42),(R u63 (R u57 Z3117 57) 63),Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4098 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1020 u92 92),Z2269,Z3515⟩,⟨(R u71 Z366 71),Z1209,Z2554,Z3761⟩,⟨(R u10 Z653 10),Z1554,Z2799,Z3920⟩,⟨(R u65 Z843 65),(R Z1842 u44 44),(R (R Z3210 u94 94) u122 122),Z4004⟩⟩,⟨⟨⟨Z156,(R Z4126 u60 60),Z156,Z156⟩,Z1064,(R u42 Z2342 42),Z3595⟩,⟨(R u10 Z451 10),(R u121 Z1268 121),Z2646,Z3829⟩,⟨(R u7 Z722 7),Z1585,(R (R u56 Z2880 56) u64 64),Z3944⟩,⟨Z897,(R u101 Z1891 101),Z3321,(R Z4024 u26 26)⟩⟩,⟨⟨Z261,(R Z1126 u94 94),(R Z2381 u106 106),Z3652⟩,⟨(R Z541 u107 107),(R (R Z1365 u28 28) u59 59),(R Z2696 u120 120),Z3877⟩,⟨Z772,Z1641,(R (R u121 Z2945 121) u122 122),Z3964⟩,⟨Z916,(R u101 Z1937 101),Z3380,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4076 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z992 u28 28),Z2052,Z3483⟩,⟨(R u71 Z331 71),Z1187,Z2481,Z3716⟩,⟨Z618,Z1503,(R u56 Z2767 56),Z3905⟩,⟨Z801,Z1754,(R u121 Z3138 121),Z3988⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4104,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1024,(R u37 Z2291 37),Z3525⟩,⟨Z386,Z1220,(R Z2566 u58 58),Z3775⟩,⟨Z680,(R u63 Z1563 63),(R u56 Z2810 56),Z3928⟩,⟨Z864,Z1865,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4010⟩⟩,⟨⟨⟨Z162,Z4147,Z162,Z162⟩,Z1087,(R u42 Z2348 42),Z3604⟩,⟨(R (R u10 Z461 10) u26 26),(R u121 Z1276 121),Z2663,Z3833⟩,⟨(R u71 Z739 71),(R Z1602 u127 127),(R (R u56 Z2885 56) u64 64),Z3948⟩,⟨Z903,(R u101 Z1899 101),Z3325,(R (R Z4031 u26 26) u60 60)⟩⟩,⟨⟨Z288,(R u7 Z1137 7),(R u43 Z2389 43),Z3658⟩,⟨(R u10 Z547 10),(R Z1388 u92 92),(R u37 Z2716 37),Z3881⟩,⟨Z776,(R (R Z1655 u92 92) u94 94),Z3095,Z3968⟩,⟨(R Z940 u51 51),(R u37 (R u7 Z1962 7) 37),Z3386,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z996 u28 28),(R (R Z2112 u106 106) u107 107),Z3503⟩,⟨(R u7 Z338 7),Z1194,Z2488,Z3722⟩,⟨Z628,Z1510,Z2771,Z3909⟩,⟨Z809,Z1765,(R (R Z3179 u58 58) u64 64),(R Z3994 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4111 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1044 u5 5),(R u101 Z2320 101),Z3572⟩,⟨(R u65 Z424 65),(R Z1232 u120 120),(R Z2589 u122 122),Z3782⟩,⟨(R (R Z703 u74 74) u94 94),(R u63 Z1568 63),(R (R Z2856 u120 120) u127 127),(R Z3934 u60 60)⟩,⟨Z876,Z1869,Z3303,Z4015⟩⟩,⟨⟨⟨Z181,(R Z4153 u51 51),Z181,Z181⟩,Z1108,Z2369,Z3616⟩,⟨Z499,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2677,Z3854⟩,⟨(R u71 Z748 71),Z1606,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3954⟩,⟨Z907,(R u37 Z1906 37),Z3333,Z4036⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1149 7),(R u63 (R u43 Z2401 43) 63),Z3665⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1392 u92 92),(R u101 Z2736 101),Z3885⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),(R (R Z3102 u92 92) u122 122),Z3974⟩,⟨Z948,(R u101 (R u71 Z1988 71) 101),Z3417,Z4059⟩⟩⟩,⟨⟨⟨⟨Z35,Z4092,Z35,Z35⟩,Z1009,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3509⟩,⟨(R u7 Z343 7),Z1199,(R u121 Z2525 121),Z3756⟩,⟨Z644,Z1520,Z2788,Z3914⟩,⟨(R u1 Z823 1),Z1818,Z3198,Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4120,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,(R u42 Z2335 42),Z3578⟩,⟨(R Z436 u74 74),(R u57 Z1250 57),Z2642,Z3823⟩,⟨(R u7 Z713 7),Z1580,(R u56 Z2863 56),Z3940⟩,⟨Z891,(R u37 Z1880 37),(R (R Z3314 u120 120) u127 127),(R Z4020 u26 26)⟩⟩,⟨⟨⟨Z187,(R Z4160 u51 51),Z187,Z187⟩,Z1115,(R Z2376 u106 106),Z3620⟩,⟨(R u43 Z512 43),(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),Z2687,Z3873⟩,⟨Z765,(R (R Z1629 u28 28) u64 64),(R u121 Z2939 121),Z3960⟩,⟨Z911,(R u37 Z1913 37),Z3353,Z4043⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1167 71),(R (R Z2456 u44 44) u64 64),Z3689⟩,⟨(R Z597 u92 92),Z1470,(R u56 Z2754 56),Z3897⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R u57 Z3110 57),Z3980⟩,⟨Z961,Z2011,Z3437,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4072,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,(R u56 Z2030 56),Z3449⟩,⟨(R u71 Z327 71),(R u71 Z1175 71),Z2474,Z3708⟩,⟨Z606,(R Z1497 u94 94),(R u56 Z2764 56),Z3902⟩,⟨Z798,(R u42 Z1729 42),(R u63 (R u57 Z3118 57) 63),Z3985⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1021 u92 92),(R (R Z2270 u106 106) u107 107),Z3519⟩,⟨(R u71 Z368 71),Z1210,(R Z2562 u58 58),Z3762⟩,⟨(R u10 Z657 10),(R u63 Z1557 63),(R Z2802 u120 120),Z3925⟩,⟨(R u65 Z847 65),(R Z1843 u44 44),(R u63 Z3225 63),Z4005⟩⟩,⟨⟨⟨Z158,(R Z4127 u60 60),Z158,Z158⟩,Z1067,Z2344,Z3596⟩,⟨(R u42 (R u10 Z453 10) 42),(R u121 Z1270 121),Z2647,Z3830⟩,⟨(R u7 Z723 7),Z1590,(R (R u56 Z2881 56) u64 64),Z3945⟩,⟨Z899,(R u101 Z1892 101),Z3322,(R Z4027 u26 26)⟩⟩,⟨⟨Z264,(R Z1127 u94 94),Z2382,Z3653⟩,⟨(R Z544 u107 107),(R (R Z1366 u28 28) u59 59),(R u37 Z2703 37),Z3878⟩,⟨Z773,Z1642,(R u121 Z3027 121),Z3965⟩,⟨Z917,(R u101 Z1939 101),Z3382,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4077,(R u65 Z23 65),(R u65 Z23 65)⟩,Z993,(R Z2058 u120 120),Z3495⟩,⟨(R u71 Z332 71),(R u56 Z1189 56),Z2484,Z3718⟩,⟨(R Z620 u5 5),Z1504,(R u56 Z2768 56),Z3906⟩,⟨Z802,(R Z1759 u106 106),(R u121 Z3149 121),Z3989⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,Z1025,(R Z2299 u41 41),Z3528⟩,⟨Z387,Z1222,(R Z2567 u58 58),Z3776⟩,⟨(R (R Z699 u74 74) u94 94),Z1564,(R u63 (R u56 Z2815 56) 63),(R Z3929 u51 51)⟩,⟨Z865,Z1866,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4011⟩⟩,⟨⟨⟨Z163,(R Z4148 u51 51),Z163,Z163⟩,Z1098,Z2358,Z3613⟩,⟨Z493,(R u121 Z1277 121),(R u56 Z2666 56),Z3835⟩,⟨(R u71 Z742 71),(R Z1603 u127 127),(R u57 Z2923 57),Z3949⟩,⟨Z904,(R u101 Z1901 101),Z3327,(R Z4032 u26 26)⟩⟩,⟨⟨Z290,(R u7 Z1139 7),(R u63 Z2392 63),Z3660⟩,⟨(R u10 Z548 10),(R Z1389 u92 92),Z2722,Z3882⟩,⟨Z777,(R (R Z1658 u92 92) u94 94),(R Z3099 u122 122),Z3969⟩,⟨(R Z943 u51 51),(R u37 (R u7 Z1971 7) 37),Z3388,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,(R u42 (R u10 Z2135 10) 42),Z3505⟩,⟨(R u7 Z339 7),(R u56 Z1195 56),(R u57 Z2493 57),Z3724⟩,⟨Z631,Z1514,Z2772,Z3910⟩,⟨Z811,(R Z1788 u51 51),(R (R Z3180 u58 58) u64 64),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1046 u5 5),Z2329,Z3574⟩,⟨(R u65 Z428 65),(R Z1233 u120 120),(R Z2591 u122 122),Z3783⟩,⟨(R (R Z704 u74 74) u94 94),(R u63 Z1569 63),(R (R Z2857 u120 120) u127 127),Z3935⟩,⟨Z877,Z1870,Z3306,(R Z4017 u26 26)⟩⟩,⟨⟨⟨Z182,(R Z4155 u60 60),Z182,Z182⟩,Z1109,Z2370,Z3617⟩,⟨(R u43 Z500 43),(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),Z2681,Z3861⟩,⟨Z758,Z1608,(R u121 Z2935 121),(R Z3955 u51 51)⟩,⟨Z908,(R u37 Z1909 37),Z3335,Z4037⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1161 71),(R (R Z2434 u107 107) u127 127),Z3666⟩,⟨(R (R Z593 u74 74) u92 92),Z1393,(R u101 Z2740 101),Z3886⟩,⟨Z782,(R u37 (R u1 Z1678 1) 37),(R (R Z3104 u92 92) u122 122),(R Z3975 u51 51)⟩,⟨Z952,(R u101 (R u71 Z1997 71) 101),Z3433,(R Z4060 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4093 u51 51),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1012,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3510⟩,⟨Z360,(R u56 Z1200 56),(R u121 Z2529 121),Z3758⟩,⟨(R Z647 u69 69),(R Z1525 u26 26),Z2796,Z3915⟩,⟨(R u1 Z827 1),Z1819,(R (R Z3206 u94 94) u122 122),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4121,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1054,Z2339,Z3579⟩,⟨(R u10 Z441 10),(R u57 Z1251 57),Z2643,Z3826⟩,⟨(R u7 Z714 7),Z1581,(R u56 Z2866 56),Z3941⟩,⟨Z892,(R u37 (R Z1888 u5 5) 37),(R (R Z3315 u120 120) u127 127),(R Z4021 u26 26)⟩⟩,⟨⟨⟨Z189,(R Z4165 u60 60),Z189,Z189⟩,Z1121,(R Z2377 u106 106),Z3644⟩,⟨Z520,Z1341,Z2688,Z3874⟩,⟨Z768,(R Z1630 u64 64),(R u121 Z2940 121),Z3961⟩,⟨Z912,(R u101 Z1932 101),Z3359,Z4044⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1169 71),(R (R Z2458 u44 44) u64 64),Z3690⟩,⟨(R (R Z598 u74 74) u92 92),Z1473,(R u56 Z2755 56),Z3898⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R u57 Z3111 57),(R Z3981 u26 26)⟩,⟨Z964,(R u56 Z2023 56),Z3439,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4073,(R u65 Z19 65),(R u65 Z19 65)⟩,Z976,(R u56 Z2031 56),Z3467⟩,⟨(R u71 Z328 71),Z1177,Z2478,Z3710⟩,⟨Z609,(R Z1498 u94 94),(R u56 Z2765 56),(R Z3903 u26 26)⟩,⟨Z799,(R u42 Z1732 42),(R u121 Z3136 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1022 u92 92),(R (R Z2271 u106 106) u107 107),Z3521⟩,⟨(R u71 Z369 71),Z1213,(R Z2563 u58 58),Z3763⟩,⟨(R u10 Z659 10),(R u63 Z1560 63),Z2806,Z3926⟩,⟨(R u65 Z849 65),(R Z1844 u44 44),(R u63 Z3231 63),Z4006⟩⟩,⟨⟨⟨Z159,Z4128,Z159,Z159⟩,(R Z1072 u69 69),Z2345,Z3599⟩,⟨(R u42 (R u10 Z455 10) 42),(R u121 Z1271 121),(R u56 Z2659 56),Z3831⟩,⟨Z728,Z1591,(R (R u56 Z2883 56) u64 64),Z3946⟩,⟨Z901,(R u101 Z1896 101),Z3323,(R Z4028 u26 26)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1128 u94 94),(R u63 Z2385 63),Z3654⟩,⟨(R Z545 u107 107),(R Z1367 u59 59),(R u37 Z2710 37),Z3879⟩,⟨Z774,(R (R Z1653 u92 92) u94 94),(R u121 Z3029 121),Z3966⟩,⟨Z919,(R u101 Z1940 101),Z3384,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z994 u28 28),(R Z2061 u120 120),Z3500⟩,⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1191 56),Z2485,Z3719⟩,⟨(R Z621 u5 5),Z1508,(R u56 Z2769 56),Z3907⟩,⟨Z803,(R Z1760 u106 106),(R u121 Z3150 121),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4108,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,(R u101 Z2307 101),Z3531⟩,⟨(R u10 (R u1 Z392 1) 10),Z1225,Z2580,Z3778⟩,⟨(R (R Z701 u74 74) u94 94),Z1565,Z2845,(R Z3930 u51 51)⟩,⟨Z868,Z1867,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4012 u51 51)⟩⟩,⟨⟨⟨Z178,(R Z4150 u60 60),Z178,Z178⟩,Z1099,Z2359,Z3614⟩,⟨Z496,(R u121 Z1279 121),Z2675,Z3837⟩,⟨(R u71 Z745 71),(R Z1604 u127 127),(R u57 Z2925 57),Z3950⟩,⟨Z905,(R u101 (R Z1904 u69 69) 101),Z3328,Z4034⟩⟩,⟨⟨Z291,(R u7 Z1145 7),(R u63 (R u43 Z2394 43) 63),Z3661⟩,⟨Z551,(R Z1390 u92 92),(R u101 Z2729 101),Z3883⟩,⟨Z778,Z1659,(R (R Z3100 u92 92) u122 122),Z3970⟩,⟨Z945,(R u37 (R u7 Z1973 7) 37),Z3390,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4090,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3506⟩,⟨(R u7 Z340 7),(R u56 Z1197 56),(R u57 Z2497 57),Z3733⟩,⟨Z632,Z1515,Z2784,Z3912⟩,⟨(R u1 Z814 1),(R Z1813 u107 107),(R (R Z3181 u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1047 u5 5),(R u42 Z2330 42),Z3575⟩,⟨(R u65 Z430 65),Z1235,(R Z2593 u122 122),Z3801⟩,⟨Z705,(R u63 Z1571 63),(R u56 Z2860 56),Z3936⟩,⟨Z880,(R u37 Z1873 37),Z3309,(R Z4018 u26 26)⟩⟩,⟨⟨⟨Z183,Z4156,Z183,Z183⟩,Z1112,Z2371,Z3618⟩,⟨(R u43 Z503 43),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2682,Z3866⟩,⟨Z761,Z1609,(R u121 Z2936 121),(R Z3957 u60 60)⟩,⟨Z909,(R u37 Z1911 37),Z3339,Z4038⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1163 71),Z2435,Z3668⟩,⟨(R (R Z595 u74 74) u92 92),Z1447,Z2748,Z3895⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z3105,(R Z3977 u60 60)⟩,⟨Z956,(R u101 (R u71 Z1999 71) 101),Z3434,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4094 u51 51),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1017 u92 92),Z2266,Z3512⟩,⟨(R u71 Z362 71),(R u56 Z1201 56),(R u121 Z2532 121),Z3759⟩,⟨(R Z651 u69 69),(R Z1526 u26 26),Z2797,Z3916⟩,⟨Z833,(R Z1839 u44 44),(R (R Z3207 u94 94) u122 122),Z4002⟩⟩,⟨⟨⟨Z141,(R Z4122 u51 51),Z141,Z141⟩,Z1058,(R u42 Z2340 42),Z3589⟩,⟨(R u42 (R u10 Z444 10) 42),(R u57 Z1253 57),Z2644,Z3827⟩,⟨(R u7 Z716 7),Z1582,(R u56 Z2869 56),(R Z3942 u26 26)⟩,⟨Z894,(R u101 Z1889 101),Z3318,(R Z4022 u26 26)⟩⟩,⟨⟨Z247,(R Z1123 u94 94),(R Z2378 u106 106),Z3645⟩,⟨Z522,(R (R Z1363 u28 28) u59 59),Z2689,Z3875⟩,⟨Z770,(R (R Z1631 u28 28) u64 64),(R u121 Z2941 121),(R Z3962 u26 26)⟩,⟨Z913,(R u101 Z1933 101),Z3372,(R Z4045 u51 51)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1171 71),(R (R Z2460 u44 44) u64 64),Z3694⟩,⟨Z599,(R Z1494 u94 94),(R u56 Z2757 56),Z3899⟩,⟨Z795,Z1712,(R u57 Z3112 57),Z3982⟩,⟨Z968,(R u56 Z2025 56),Z3443,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4074 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z991 u28 28),Z2033,Z3469⟩,⟨(R u71 Z330 71),Z1182,Z2480,Z3712⟩,⟨Z612,Z1502,(R u56 Z2766 56),(R Z3904 u26 26)⟩,⟨Z800,Z1750,(R u121 Z3137 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u37 Z2278 37),Z3524⟩,⟨(R u71 Z370 71),Z1219,(R Z2565 u58 58),Z3764⟩,⟨(R u10 Z663 10),(R u63 Z1562 63),(R u63 (R u56 Z2808 56) 63),Z3927⟩,⟨Z859,Z1853,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4007⟩⟩,⟨⟨⟨Z161,Z4129,Z161,Z161⟩,Z1076,(R u42 Z2346 42),Z3602⟩,⟨(R u42 (R u10 Z458 10) 42),(R u121 Z1274 121),(R u56 Z2660 56),Z3832⟩,⟨(R u71 Z736 71),(R Z1601 u127 127),(R (R u56 Z2884 56) u64 64),Z3947⟩,⟨Z902,(R u101 Z1898 101),Z3324,(R (R Z4029 u26 26) u51 51)⟩⟩,⟨⟨Z287,Z1129,(R u63 (R u43 Z2388 43) 63),Z3656⟩,⟨Z546,Z1379,(R u37 Z2712 37),Z3880⟩,⟨Z775,(R (R Z1654 u92 92) u94 94),(R u121 Z3040 121),Z3967⟩,⟨Z922,(R u101 Z1941 101),Z3385,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z995 u28 28),(R u121 Z2109 121),Z3501⟩,⟨Z334,Z1193,Z2487,Z3721⟩,⟨Z626,Z1509,Z2770,Z3908⟩,⟨Z806,(R Z1763 u106 106),Z3158,Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4109 u51 51),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R u101 Z2311 101),Z3534⟩,⟨(R u1 Z398 1),(R Z1231 u120 120),(R Z2588 u122 122),Z3780⟩,⟨(R Z702 u94 94),(R u63 Z1566 63),(R (R Z2853 u120 120) u127 127),(R Z3933 u60 60)⟩,⟨Z871,Z1868,Z3302,(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z179,Z4151,Z179,Z179⟩,Z1102,Z2365,Z3615⟩,⟨(R u43 Z497 43),(R u121 Z1280 121),Z2676,Z3841⟩,⟨(R u71 Z746 71),(R Z1605 u127 127),(R u57 Z2927 57),Z3953⟩,⟨Z906,Z1905,Z3331,Z4035⟩⟩,⟨⟨Z293,(R u7 Z1148 7),(R u63 Z2398 63),Z3663⟩,⟨(R u10 Z557 10),(R Z1391 u92 92),(R u101 Z2732 101),Z3884⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),(R (R Z3101 u92 92) u122 122),Z3973⟩,⟨Z947,(R u37 (R u7 Z1974 7) 37),Z3395,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1008,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3508⟩,⟨(R u7 Z341 7),(R u56 Z1198 56),(R u121 Z2516 121),Z3739⟩,⟨Z635,Z1516,Z2786,Z3913⟩,⟨(R u1 Z817 1),(R Z1817 u107 107),(R Z3183 u58 58),(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1049 u5 5),Z2332,Z3577⟩,⟨(R u65 Z431 65),(R u57 Z1248 57),Z2641,Z3803⟩,⟨(R u7 Z710 7),(R u63 Z1572 63),(R u56 Z2862 56),Z3939⟩,⟨(R Z885 u26 26),(R u37 Z1879 37),(R (R Z3311 u120 120) u127 127),(R Z4019 u26 26)⟩⟩,⟨⟨⟨Z184,(R (R Z4159 u51 51) u60 60),Z184,Z184⟩,Z1114,Z2375,Z3619⟩,⟨(R u43 Z509 43),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2683,Z3868⟩,⟨Z764,(R (R Z1628 u28 28) u64 64),(R u121 Z2938 121),Z3958⟩,⟨Z910,(R u37 Z1912 37),Z3341,Z4040⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1165 71),Z2437,Z3670⟩,⟨(R (R Z596 u74 74) u92 92),Z1469,Z2753,Z3896⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R u63 (R u57 Z3106 57) 63),Z3978⟩,⟨Z958,(R u101 (R u71 Z2000 71) 101),Z3436,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4097 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1018 u92 92),Z2268,Z3514⟩,⟨(R u71 Z363 71),(R u56 Z1202 56),Z2541,Z3760⟩,⟨Z652,Z1553,Z2798,Z3919⟩,⟨(R u65 Z840 65),(R Z1840 u44 44),(R (R Z3209 u94 94) u122 122),Z4003⟩⟩,⟨⟨⟨Z155,(R Z4123 u51 51),Z155,Z155⟩,Z1060,(R u42 Z2341 42),Z3591⟩,⟨(R u42 (R u10 Z447 10) 42),(R u121 Z1265 121),Z2645,Z3828⟩,⟨(R u7 Z720 7),Z1584,(R u56 Z2878 56),Z3943⟩,⟨Z895,(R u101 Z1890 101),Z3319,(R Z4023 u26 26)⟩⟩,⟨⟨Z259,(R Z1124 u94 94),(R Z2380 u106 106),Z3651⟩,⟨Z525,(R (R Z1364 u28 28) u59 59),Z2693,Z3876⟩,⟨Z771,(R (R Z1632 u28 28) u64 64),(R u121 Z2943 121),Z3963⟩,⟨Z915,(R u101 Z1934 101),Z3373,(R Z4047 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1172 71),(R (R Z2461 u44 44) u64 64),Z3696⟩,⟨Z602,(R Z1495 u94 94),Z2758,Z3900⟩,⟨Z796,(R u42 Z1723 42),(R u63 (R u57 Z3116 57) 63),Z3983⟩,⟨Z969,(R u56 Z2027 56),Z3445,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375156 ok2375156)
