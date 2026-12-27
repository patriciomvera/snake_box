import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 2886000675) (lf 565315) (lf 15369789603)) (node (node (lf 1216014783430770704) (lf 125354795368476) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 32438613270563) (lf 1695949) (lf 9224444023324234498218)) (node (node (lf 30238650327059) (lf 109964048269376) (lf 30238650327059) (lf 30238650327059)) (lf 12953460911) (lf 1744981) (lf 17114783927)) (node (node (lf 120957017759898) (lf 126458870415456) (lf 120957017759898) (lf 120957017759898)) (lf 9076653868811560468630) (lf 51133398294557) (lf 3293455))) (node (node (node (lf 872488965) (lf 11543830572) (lf 872488965) (lf 872488965)) (lf 55528894341157) (lf 97926090784102505085681668) (lf 1044961022799544484)) (node (node (lf 3288473609) (lf 125355869110316) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 7315497029) (lf 15906480301)) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187603) (lf 1761367) (lf 17114816699)) (node (lf 12819112095) (lf 9224227823600260169882) (lf 139103322218653) (lf 3227941))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 15369281669) (lf 12027664488512367419458) (lf 128108608413863)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907620) (lf 909391) (lf 17114718439)) (node (node (lf 972865490711134344) (lf 117661166649416) (lf 972865490711134344) (lf 972865490711134344)) (lf 6863008549520194945170) (lf 9076798001593970114710) (lf 17114587327)) (node (lf 35736342732817) (lf 69823216672815) (lf 105784551419033653416149022) (lf 3309875))) (node (node (node (lf 13490069641) (lf 126454038577176) (lf 13490069641) (lf 13490069641)) (lf 12282355879) (lf 468418346611163144) (lf 1908967)) (node (node (lf 46731190542357) (lf 139650191573046) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 15101206673) (lf 811059)) (node (node (lf 120407194820755) (lf 2064463) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 6241869907) (lf 3260675)) (node (lf 106113677893785) (lf 140200551833775) (lf 53332622934048) (lf 3342667)))) (node (node (node (node (lf 1161964990027153412) (lf 3309933) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 3615787041520735256611) (lf 1614019) (lf 1876069)) (node (node (lf 1695889) (lf 98967589650476) (lf 1695889) (lf 1695889)) (lf 10994520702001000833058) (lf 1794255) (lf 1639370194860736556)) (node (node (lf 10256777031044749778962) (lf 117660629778496) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11879686289) (lf 50583239802948) (lf 2056315)) (node (node (lf 2214846487) (lf 16913301604) (lf 2214846487) (lf 2214846487)) (lf 549473243359494170) (lf 51132995575837) (lf 3277077))) (node (node (node (lf 2483134469) (lf 12886007872) (lf 2483134469) (lf 2483134469)) (lf 10773348923200854310916) (lf 112713432342661) (lf 61029942616135)) (node (node (lf 5436219409) (lf 100067638165556) (lf 5436219409) (lf 5436219409)) (lf 26941055082509) (lf 14027432077) (lf 139104127393965)) (node (node (lf 18143619768329) (lf 15033983072) (lf 18143619768329) (lf 18143619768329)) (lf 3959840803) (lf 52232641372183) (lf 16980599005)) (node (lf 14966579355) (lf 35738356244511) (lf 139103053652125) (lf 3211559))) (node (node (node (lf 40133852209157) (lf 100065759117336) (lf 40133852209157) (lf 40133852209157)) (lf 125906229436549) (lf 7896134315035445444742) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 1062946280693858444) (lf 1958095) (lf 1958125)) (node (node (lf 118757994471560) (lf 16913072200) (lf 118757994471560) (lf 118757994471560)) (lf 3557179412) (lf 123709622509721) (lf 17114833089)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 123710025162911) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486322024707295297670) (lf 119310502125705) (lf 15638241481)) (node (node (lf 29139004465157) (lf 109963645616186) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 6107603027) (lf 2023651)) (node (node (lf 981886983952629915) (lf 117661971955796) (lf 981886983952629915) (lf 981886983952629915)) (lf 34088551759894) (lf 8255168603) (lf 3350935)) (node (lf 123708011454621) (lf 1581121) (lf 15101305041) (lf 3227987)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 12013854883) (lf 1613893) (lf 486445941139456036)) (node (node (lf 1695903) (lf 11543273516) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 1925339) (lf 139104127639781)) (node (node (lf 118207768879251) (lf 16913006656) (lf 118207768879251) (lf 118207768879251)) (lf 12953460881) (lf 50583239688212) (lf 8255266875)) (node (node (lf 4228112411) (lf 17047715966) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 123709890977949) (lf 3326231))) (node (node (node (lf 4630814725) (lf 1105999) (lf 4630814725) (lf 4630814725)) (lf 99517413499043) (lf 125908377247941) (lf 61029808365607)) (node (node (lf 10805715081) (lf 13087703092) (lf 10805715081) (lf 10805715081)) (lf 486415151055323172) (lf 15906611405) (lf 61030076833839)) (node (node (lf 13745371906056) (lf 15436636262) (lf 13745371906056) (lf 13745371906056)) (lf 12550840499) (lf 51682885550102) (lf 69827243663455)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 69825498701915) (lf 3326247))) (node (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 44535120453701) (lf 7047274597)) (node (node (lf 3025491222364862709779) (lf 12214460470) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228259887) (lf 53331750363153) (lf 1941737)) (node (node (lf 10404369013426501148690) (lf 14362001487) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148162724) (lf 119311307448473) (lf 2072769)) (node (lf 87046200935750735069642768) (lf 140200686117051) (lf 8265145767599913156766) (lf 3260743))) (node (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (lf 11879620745) (lf 8560226109437932765320) (lf 7315742763)) (node (node (lf 83418980732527781374738436) (lf 117660227125306) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 6107586579) (lf 2056403)) (node (node (lf 51129505521685) (lf 16913170516) (lf 51129505521685) (lf 51129505521685)) (lf 135802505322663) (lf 16846135515) (lf 3326217)) (node (lf 123708011454609) (lf 4362584096) (lf 7181475939) (lf 3178845)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 29140078338083) (lf 46734143692805) (lf 130307497681093)) (node (node (lf 2214731789) (lf 13892943916) (lf 2214731789) (lf 2214731789)) (lf 129205167022243) (lf 6241787981) (lf 15906676941)) (node (node (lf 100615985488019) (lf 1695811) (lf 100615985488019) (lf 100615985488019)) (lf 1466419) (lf 120960776315090) (lf 16980599003)) (node (lf 6375858207) (lf 1126004372998078634) (lf 123709890928845) (lf 3178785))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 13221601413) (lf 13221601413)) (lf 11611185285) (lf 7822338331541218279556) (lf 495453140528414758)) (node (node (lf 14027071633) (lf 116560312827956) (lf 14027071633) (lf 14027071633)) (lf 97318390292645) (lf 1695823) (lf 13503584176538449985582)) (node (node (lf 119307817394327) (lf 17047249022) (lf 119307817394327) (lf 119307817394327)) (lf 12282388643) (lf 8191327264458147414166) (lf 69827176546398)) (node (lf 53328528793625) (lf 34638576148511) (lf 69825498701855) (lf 3178801))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (lf 1324114369164197927) (lf 57729796874249) (lf 15638257893)) (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 114912724066449) (lf 1007715)) (node (node (lf 102814874558611) (lf 15301640271) (lf 102814874558611) (lf 102814874558611)) (lf 1482916) (lf 1008925627905540248) (lf 3187075)) (node (lf 106113677910169) (lf 105015911309471) (lf 53332690051153) (lf 3195211))) (node (node (node (lf 918820095555379332) (lf 13892812828) (lf 918820095555379332) (lf 918820095555379332)) (lf 127554490237064) (lf 630851) (lf 4501501009324950700074)) (node (node (lf 47830433718291) (lf 16912957498) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622125) (lf 14295916691) (lf 1728691)) (node (node (lf 414348759850500108) (lf 126458199326806) (lf 414348759850500108) (lf 414348759850500108)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 3162383)) (node (lf 2617548835) (lf 12953575601) (lf 7181459491) (lf 3342685))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (lf 3422871587) (lf 581699) (lf 15772475619)) (node (node (lf 1187975) (lf 126454307012636) (lf 1187975) (lf 1187975)) (lf 58826892337187) (lf 1679555) (lf 1941613)) (node (node (lf 47832446984211) (lf 12885549120) (lf 47832446984211) (lf 47832446984211)) (lf 1450159) (lf 51132995624981) (lf 16577781975)) (node (node (lf 120956816408716) (lf 16913268832) (lf 120956816408716) (lf 120956816408716)) (lf 1531963) (lf 53332555767885) (lf 3326223))) (node (node (node (lf 1409359877) (lf 12080701492) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 97926681079912863791333380) (lf 1062975421309026468)) (node (node (lf 5435957257) (lf 126455380754476) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 7315628109) (lf 139104127590605)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 52232641470535) (lf 16846250171)) (node (lf 14966595743) (lf 1564735) (lf 139103053717709) (lf 3260709))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 99517413499013) (lf 12027736546106405347394) (lf 9076870068535266394310)) (node (node (lf 1812111379) (lf 16912908340) (lf 1812111379) (lf 1812111379)) (lf 8707655931444491223180) (lf 1712335) (lf 17114718383)) (node (node (lf 118757994471574) (lf 123158724870216) (lf 118757994471574) (lf 118757994471574)) (lf 1482805) (lf 123709622509781) (lf 9408965512754617893054)) (node (lf 53328528777233) (lf 69823216672799) (lf 105785658223678075989245982) (lf 3244351))) (node (node (node (lf 13490135177) (lf 16912678936) (lf 13490135177) (lf 13490135177)) (lf 15503581351) (lf 468418346611146760) (lf 15638257865)) (node (node (lf 29138736029701) (lf 105565599039546) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 8265082710607389065360) (lf 679987)) (node (node (lf 120409073901723) (lf 2064591) (lf 120409073901723) (lf 120409073901723)) (lf 34088551858214) (lf 8255152219) (lf 3285391)) (node (lf 123705863938201) (lf 140200551833759) (lf 53332622835744) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 1630403) (lf 55531981545509)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 1925327) (lf 15906726117)) (node (node (lf 10256777044239291965458) (lf 123158187999296) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1450157) (lf 50583239802900) (lf 8523833451)) (node (node (lf 4228128799) (lf 139653278580836) (lf 4228128799) (lf 4228128799)) (lf 549473243359428634) (lf 12839366271999406604316) (lf 3211543))) (node (node (node (lf 4630618117) (lf 1105987) (lf 4630618117) (lf 4630618117)) (lf 11611185315) (lf 125908377215173) (lf 61029942616103)) (node (node (lf 2951695242168969035784) (lf 102266661453876) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 59926672416805) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 18143619751945) (lf 15301640259) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 51682885648454) (lf 16980484317)) (node (lf 12819095703) (lf 69823350956091) (lf 9298167940976811344076) (lf 3227943))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113556504708) (lf 8486430125394151096454) (lf 9076870068535266164902)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 1433647) (lf 1712209) (lf 1958121)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 29140413874196) (lf 119311441666201) (lf 2089185)) (node (lf 53330676293657) (lf 106115691405495) (lf 140202699612375) (lf 3227973))) (node (node (node (lf 86321394720901) (lf 100066027552796) (lf 86321394720901) (lf 86321394720901)) (lf 11879637157) (lf 128107668906181) (lf 1908937)) (node (node (lf 46732801187861) (lf 12482895930) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 5704933395) (lf 2023635)) (node (node (lf 981886983952621714) (lf 123159530176596) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841255) (lf 6376087579) (lf 3178761)) (node (lf 106113677861009) (lf 35738356162593) (lf 8302034753247350751392) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (lf 12013887651) (lf 46734412161093) (lf 468429893160960036)) (node (node (lf 1695919) (lf 13087637548) (lf 1695919) (lf 1695919)) (lf 129205167038635) (lf 1053962173398220994) (lf 130307900350637)) (node (node (lf 100615985504407) (lf 139650862661696) (lf 100615985504407) (lf 100615985504407)) (lf 1581233) (lf 119311307530437) (lf 8255135803)) (node (lf 6375596059) (lf 105015911211163) (lf 139103053766869) (lf 3195163))) (node (node (node (lf 11074084997) (lf 1695879) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 117111747289221) (lf 56631493189671)) (node (node (lf 11879456905) (lf 109963242962996) (lf 11879456905) (lf 11879456905)) (lf 486415151055323148) (lf 14832738445) (lf 69826438324271)) (node (node (lf 17593863946248) (lf 2064451) (lf 17593863946248) (lf 17593863946248)) (lf 12148170915) (lf 122610110881991) (lf 69827243663423)) (node (lf 1318945) (lf 69823350956079) (lf 53332690034719) (lf 3195179))) (node (node (node (lf 9731907717) (lf 109961363914776) (lf 9731907717) (lf 9731907717)) (lf 56628540203047) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 10403111059) (lf 13893025846) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 12396576851988690042896) (lf 1941681)) (node (node (lf 87421711769747) (lf 14362992726) (lf 87421711769747) (lf 87421711769747)) (lf 1482930) (lf 123709622395033) (lf 16980385985)) (node (lf 88521357631641) (lf 106115691372719) (lf 9371954918371161129118) (lf 3293511))) (node (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 96768164659336) (lf 8560262138234951729288) (lf 7449960547)) (node (node (lf 83418980840616371454885892) (lf 123157785346106) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040583343) (lf 102157552558725185994768402) (lf 2056371)) (node (node (lf 144131132739452940) (lf 139652204838996) (lf 144131132739452940) (lf 144131132739452940)) (lf 135802505322647) (lf 14832853147) (lf 3178765)) (node (lf 8265006124671624773776) (lf 35738289045536) (lf 6778806307) (lf 3195229)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 55528357404707) (lf 55530236715013) (lf 130307497435301)) (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (lf 837765199746654370) (lf 7315529805) (lf 15906676909)) (node (node (lf 118209782145171) (lf 1597519) (lf 118209782145171) (lf 118209782145171)) (lf 3691421747) (lf 118761551708356) (lf 16980598971)) (node (lf 3468267126628559306774) (lf 1126004372998078618) (lf 139103322218709) (lf 3244321))) (node (node (node (lf 13221798021) (lf 15301927012) (lf 13221798021) (lf 13221798021)) (lf 15369347237) (lf 8412634141899923931268) (lf 468430992672604198)) (node (node (lf 14027202705) (lf 117659824472116) (lf 14027202705) (lf 14027202705)) (lf 130303739125925) (lf 663631) (lf 16040943847)) (node (node (lf 119307280507017) (lf 13422420040) (lf 119307280507017) (lf 119307280507017)) (lf 12282388627) (lf 9076798002144061571222) (lf 69827176546366)) (node (lf 53330676293663) (lf 69823216705591) (lf 69825364451415) (lf 3244337))) (node (node (node (lf 13490004101) (lf 117657945423896) (lf 13490004101) (lf 13490004101)) (lf 11745419427) (lf 468418346611163204) (lf 128108608659657)) (node (node (lf 29139004465171) (lf 125356540198966) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 14027432081) (lf 1007699)) (node (node (lf 120407060603027) (lf 15302516836) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 1008925627771322520) (lf 3195139)) (node (lf 123705863954585) (lf 140200551866551) (lf 53332690051105) (lf 3244363))) (node (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 127555161342088) (lf 745539) (lf 16040960235)) (node (node (lf 30238650343447) (lf 139650460008506) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 14698602707) (lf 1126035161941164210)) (node (node (lf 414348759850450956) (lf 16913186902) (lf 414348759850450956) (lf 414348759850450956)) (lf 1107989974220161174) (lf 1810525) (lf 3211535)) (node (lf 2885984291) (lf 12953575585) (lf 106993846205060452603936802) (lf 3211615))))) (node (node (node (node (node (lf 286739) (lf 3195235) (lf 286739) (lf 286739)) (lf 6644097059) (lf 680003) (lf 15504007331)) (node (node (lf 1302673) (lf 16912711708) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 1794253) (lf 59930565189677)) (node (node (lf 47832447049751) (lf 13893107776) (lf 47832447049751) (lf 47832447049751)) (lf 12953460911) (lf 46734814781461) (lf 16577781943)) (node (node (lf 120957017759884) (lf 139653010145376) (lf 120957017759884) (lf 120957017759884)) (lf 279255615845777434) (lf 53332555767837) (lf 3178773))) (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 3288604689) (lf 16912842796) (lf 3288604689) (lf 3288604689)) (lf 26941055131685) (lf 7315496973) (lf 139104127590573)) (node (node (lf 18143619768341) (lf 14362894422) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 52232641470487) (lf 16846119099)) (node (lf 10671579287) (lf 35738356244535) (lf 121510330736797) (lf 3309861))) (node (node (node (lf 1630343) (lf 94568200896536) (lf 1630343) (lf 1630343)) (lf 125906229502117) (lf 12027736550504854511682) (lf 9076870068535266394278)) (node (node (lf 3422724115) (lf 139650057355316) (lf 3422724115) (lf 3422724115)) (lf 1062946280693907596) (lf 1695943) (lf 140203773485287)) (node (node (lf 118757524684936) (lf 125357748158536) (lf 118757524684936) (lf 118757524684936)) (lf 29140480991253) (lf 119311441764553) (lf 2089213)) (node (lf 53330676293661) (lf 96111964126363120197550110) (lf 123710025195735) (lf 3277119))) (node (node (node (lf 7379382255801213173892) (lf 139648178307096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15503646887) (lf 119310502125765) (lf 15638241481)) (node (node (lf 46730922074117) (lf 12482797626) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 1728595) (lf 67076786634802)) (node (node (lf 120409073868947) (lf 17046683727) (lf 120409073868947) (lf 120409073868947)) (lf 34088551858198) (lf 6241869851) (lf 3293443)) (node (lf 106113677893777) (lf 9371810785588751483038) (lf 53332488618016) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 1728707) (lf 59930162274341)) (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (lf 10994736881380318601250) (lf 1794243) (lf 16980484331)) (node (node (lf 87421443301523) (lf 125357211287616) (lf 87421443301523) (lf 87421443301523)) (lf 12953460909) (lf 46734747664404) (lf 8523833435)) (node (node (lf 6375612447) (lf 16913317990) (lf 6375612447) (lf 6375612447)) (lf 549471593488007194) (lf 12839352759550854397980) (lf 3227927))) (node (node (node (lf 2483200005) (lf 1597575) (lf 2483200005) (lf 2483200005)) (lf 12148056227) (lf 117111478853765) (lf 57731273252903)) (node (node (lf 10805715085) (lf 105565196386356) (lf 10805715085) (lf 10805715085)) (lf 59926403915789) (lf 15906480325) (lf 1957999)) (node (node (lf 144128933447761928) (lf 15302418532) (lf 144128933447761928) (lf 144128933447761928)) (lf 92484965266054652776169490) (lf 51682885648406) (lf 139105000063196)) (node (lf 14966579351) (lf 35738356211759) (lf 1826911) (lf 3260711))) (node (node (node (lf 1188963496839159812) (lf 105563317338136) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1368103) (lf 8486466157489704943750) (lf 9076870067985174806694)) (node (node (lf 5570224147) (lf 13087719478) (lf 5570224147) (lf 5570224147)) (lf 3288719403) (lf 53331750395977) (lf 1958097)) (node (node (lf 10404368998033204142098) (lf 14227767375) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140413874196) (lf 123709622493385) (lf 2089153)) (node (lf 53330676293649) (lf 106115691405487) (lf 140202699612319) (lf 3211591))) (node (node (node (lf 95117487743109) (lf 102265050841116) (lf 95117487743109) (lf 95117487743109)) (lf 11208532105) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 46732801122309) (lf 13893058618) (lf 46732801122309) (lf 46732801122309)) (lf 16040452267) (lf 6107619411) (lf 2023603)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 14967087323) (lf 3211529)) (node (lf 123705863905425) (lf 35738289045536) (lf 1859683) (lf 3293523)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 8338730055520019054755) (lf 55530505183301) (lf 486444291670442020)) (node (node (lf 927837191354318982) (lf 109962706092076) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082649251) (lf 1679437) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 13422362691) (lf 118208171548823) (lf 118208171548823)) (lf 1450129) (lf 121510599237829) (lf 17114833147)) (node (lf 4228112407) (lf 102816351084699) (lf 121510733455517) (lf 3244315))) (node (node (node (lf 13221568645) (lf 14228185172) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 125908377182341) (lf 61029808136231)) (node (node (lf 14026940553) (lf 12080242740) (lf 14026940553) (lf 14026940553)) (lf 486413501586505740) (lf 15906480269) (lf 69826438291503)) (node (node (lf 17593863929864) (lf 2064579) (lf 17593863929864) (lf 17593863929864)) (lf 12148170899) (lf 122610110881943) (lf 69827243532351)) (node (lf 35736342749213) (lf 69823350956063) (lf 69825498701911) (lf 3244331))) (node (node (node (lf 110510650499205) (lf 10201194520) (lf 110510650499205) (lf 110510650499205)) (lf 1324087980348203042) (lf 44535120453641) (lf 7047274569)) (node (node (lf 945853788618670227) (lf 116560447045686) (lf 945853788618670227) (lf 945853788618670227)) (lf 3154468903) (lf 12396644407632502292496) (lf 1908913)) (node (node (lf 102815008792731) (lf 15033172047) (lf 102815008792731) (lf 102815008792731)) (lf 12148162724) (lf 1008925627905638600) (lf 1843393)) (node (lf 106113677910173) (lf 106115691372703) (lf 9371954918370892693662) (lf 3342663))) (node (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (lf 127555161342116) (lf 8560262142083443769480) (lf 8255299691)) (node (node (lf 1237015) (lf 125356808634426) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 14430150867) (lf 1859795)) (node (node (lf 3394345040695296950284) (lf 123159664394326) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 135801968320663) (lf 14967070931) (lf 3195149)) (node (lf 8265006124671624741008) (lf 35738289045536) (lf 7181492323) (lf 3244381)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275619) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 5435957261) (lf 117659287601196) (lf 5435957261) (lf 5435957261)) (lf 1053937981860438178) (lf 5436448781) (lf 16980484301)) (node (node (lf 118209782210711) (lf 1695939) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 120960574963908) (lf 17114816747)) (node (lf 10805829787) (lf 1126004372998013082) (lf 123709890928797) (lf 3277089))) (node (node (node (lf 882795696314450053) (lf 15436144742) (lf 882795696314450053) (lf 882795696314450053)) (lf 12148056197) (lf 1630279) (lf 495453140528185382)) (node (node (lf 7674638256168252833928) (lf 123157382692916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739076749) (lf 647239) (lf 17114718443)) (node (node (lf 119307817394313) (lf 13893173320) (lf 119307817394313) (lf 119307817394313)) (lf 12550824099) (lf 9076770979996205891734) (lf 69827176415294)) (node (lf 35736342732825) (lf 69823216705583) (lf 52232909938719) (lf 3309873))) (node (node (node (lf 10268844169) (lf 123155503644696) (lf 10268844169) (lf 10268844169)) (lf 12282290339) (lf 360328107062231048) (lf 15638257893)) (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 15101206729) (lf 1007667)) (node (node (lf 120409073885339) (lf 15435874383) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 1794139) (lf 3227907)) (node (lf 123708011454623) (lf 140200551866543) (lf 53332555735073) (lf 3260747))) (node (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (lf 127555161325704) (lf 876635) (lf 15906726059)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 1369121227842879504) (lf 14430134419) (lf 17114783975)) (node (node (lf 121506840682651) (lf 139652339056726) (lf 121506840682651) (lf 121506840682651)) (lf 1107986125593821334) (lf 53332555817045) (lf 3244303)) (node (lf 3422855203) (lf 106115624206496) (lf 15504023779) (lf 3244383))))) (node (node (node (node (node (lf 548899) (lf 3178861) (lf 548899) (lf 548899)) (lf 3422904355) (lf 811075) (lf 15772442787)) (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (lf 58827831861283) (lf 1925325) (lf 59930162339885)) (node (node (lf 10256632915856673923090) (lf 116561118134336) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12953460909) (lf 51132995510293) (lf 16577650871)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 549473243359494186) (lf 53332555702301) (lf 3195157))) (node (node (node (lf 4630585349) (lf 12483354682) (lf 4630585349) (lf 4630585349)) (lf 10773132750418740527108) (lf 125907840344261) (lf 1892455)) (node (node (lf 5436088337) (lf 139649520484396) (lf 5436088337) (lf 5436088337)) (lf 59926672416811) (lf 14027432133) (lf 130307497500845)) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 47834326425623) (lf 16980599021)) (node (lf 12819095707) (lf 35738356244527) (lf 139103053717661) (lf 3326245))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 127008023060679) (lf 8781695141208057757862)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 1062944631225090188) (lf 1827023) (lf 140203773452463)) (node (node (lf 972865490711134344) (lf 126457259802696) (lf 972865490711134344) (lf 972865490711134344)) (lf 3557179428) (lf 119311441764505) (lf 17114833121)) (node (lf 35736342700049) (lf 96114251527134608856825886) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 9887797112474236461060) (lf 94568469331996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 128107668906183) (lf 1908965)) (node (node (lf 46732801155093) (lf 13087752250) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 5839167571) (lf 2056439)) (node (node (lf 981871590655615122) (lf 17047347326) (lf 981871590655615122) (lf 981871590655615122)) (lf 30239925518358) (lf 6376087635) (lf 3326211)) (node (lf 123705863938193) (lf 9371810785588483047582) (lf 15101321437) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 1859779) (lf 486445941139456068)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 1925315) (lf 15906726061)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (lf 11879686289) (lf 414377900465750036) (lf 8523833403)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (lf 4501284809600976371738) (lf 123709890978005) (lf 3277079))) (node (node (node (lf 4630683653) (lf 13422878792) (lf 4630683653) (lf 4630683653)) (lf 15369281699) (lf 125907571875973) (lf 61029808365639)) (node (node (lf 14026940557) (lf 12080144436) (lf 14026940557) (lf 14026940557)) (lf 216197523944275980) (lf 13758931085) (lf 69826438324327)) (node (node (lf 17593863946260) (lf 15435874371) (lf 17593863946260) (lf 17593863946260)) (lf 12282405043) (lf 47834259308566) (lf 2089087)) (node (lf 14966841503) (lf 35738356211743) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 1188989885118226436) (lf 10201096216) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 30239724199971) (lf 1646665) (lf 1908841)) (node (node (lf 5570256915) (lf 109963377180726) (lf 5570256915) (lf 5570256915)) (lf 3288719399) (lf 53331750395921) (lf 1958065)) (node (node (lf 10404369013426501156891) (lf 14228774996) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3557064724) (lf 123709622493337) (lf 2072801)) (node (lf 87045020344130017658339344) (lf 106115691405471) (lf 140202699579551) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 11879637129) (lf 7969930299079227113608) (lf 7449976939)) (node (node (lf 83417800140907063963435012) (lf 116560715481146) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 5839151123) (lf 2056419)) (node (node (lf 18143888236565) (lf 126458065109076) (lf 18143888236565) (lf 18143888236565)) (lf 105015642742935) (lf 14832853203) (lf 3227913)) (node (lf 123708011454617) (lf 4362584112) (lf 6913040483) (lf 3342675)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 55531042054213) (lf 486445941139210276)) (node (node (lf 1187857) (lf 11543371820) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 5436448837) (lf 16980484325)) (node (node (lf 118209782161559) (lf 13423370312) (lf 118209782161559) (lf 118209782161559)) (lf 12953460881) (lf 990910679573217476) (lf 16980599019)) (node (lf 6375596055) (lf 855786745484361882) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 11074117765) (lf 11074117765)) (lf 12148121765) (lf 8412670172896167502018) (lf 495453140528414790)) (node (node (lf 11879587985) (lf 13893009460) (lf 11879587985) (lf 11879587985)) (lf 486415151055273996) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (node (lf 88520954929289) (lf 17046683715) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 35736342749209) (lf 34638576148527) (lf 53332690001951) (lf 3309867))) (node (node (node (lf 10268778629) (lf 13892780056) (lf 10268778629) (lf 10268778629)) (lf 1324114368627269666) (lf 44535120437257) (lf 7047258185)) (node (node (lf 29138736029715) (lf 117659958689846) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 14027432137) (lf 1071986469257216176)) (node (node (lf 120407194837147) (lf 15034081376) (lf 120407194837147) (lf 120407194837147)) (lf 12148162724) (lf 1008925627905638552) (lf 3162371)) (node (lf 123705863954589) (lf 105015911309487) (lf 1843297) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 10469629980) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881714614408) (lf 8560262142083443753096) (lf 7449960491)) (node (node (lf 30238247673875) (lf 126456320278586) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 14698586323) (lf 1859763)) (node (node (lf 414348759850500116) (lf 125358687682646) (lf 414348759850500116) (lf 414348759850500116)) (lf 855784546461073558) (lf 14967070875) (lf 3244301)) (node (lf 1335331) (lf 4362469408) (lf 6913024035) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 55531042021381) (lf 1062977070778040484)) (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (lf 1053944579064430763) (lf 6241755205) (lf 16980484269)) (node (node (lf 7895918115861830975622) (lf 14227767363) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 120960776315076) (lf 17114816731)) (node (lf 10805829783) (lf 1126002723126591642) (lf 123709890863261) (lf 3178789))) (node (node (node (lf 1122439) (lf 2064519) (lf 1122439) (lf 1122439)) (lf 15369412773) (lf 56630687899719) (lf 495452590436827174)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (lf 792728653582860428) (lf 778319) (lf 16040943791)) (node (node (lf 87971199107208) (lf 116561655005256) (lf 87971199107208) (lf 87971199107208)) (lf 12550824083) (lf 9076798002144061472918) (lf 69826371108926)) (node (lf 53328528777241) (lf 69823216705567) (lf 69825364418591) (lf 3326257))) (node (node (node (lf 110511187435657) (lf 125354526933016) (lf 110511187435657) (lf 110511187435657)) (lf 15503515811) (lf 468414498119122952) (lf 15638257865)) (node (node (lf 29139004497941) (lf 16912924726) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 14027399313) (lf 811091)) (node (node (lf 102815008776339) (lf 15436734566) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 6376104027) (lf 3252619)) (node (lf 88521223381137) (lf 140200551866527) (lf 53332622934096) (lf 3293515))) (node (node (node (lf 385055) (lf 123155772080156) (lf 385055) (lf 385055)) (lf 1400875) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (lf 11879702701) (lf 14698569875) (lf 17114783959)) (node (node (lf 87971467575436) (lf 125359358771296) (lf 87971467575436) (lf 87971467575436)) (lf 1107989974220062870) (lf 53332555816989) (lf 3260687)) (node (lf 6644080675) (lf 1597507) (lf 15772459235) (lf 3277151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17824c9c42b0a2d 0xd924cac57f0b5e 0xebc4cbc52d0dc6 0x124a4ccc1050b6e) (w 0x14ba4cdc5970b52 0x123c00e499d81fe 0x267e106829d091f 0x2686330826504f5)) (q (w 0x268e116823d0039 0x269638e871f0925 0x1ee24d3c23706a1 0x20417e87791032) (w 0x243b487669353 0x26ae17b83ee8ecf 0x11fc3ae88170fb5 0xc6c1a549ad8012))) (q (q (w 0x164c2d18492935f 0x26ce18d83489363 0xd1a4dac2f704ed 0x1d7c3ae49b7863a) (w 0x233a3afc0090ebb 0xc7418d88e907b6 0x1d6c40d877a9373 0xfc24ddc0090102)) (q (w 0x26fe1d189bd838a 0xb224e0c4ff0df5 0x8fc1aa49c380de 0x271e0e583f0938b) (w 0xb24162820d0541 0x272618e8348858b 0x272e18a805d04f5 0x273634d82450c3d)))) (q (q (q (w 0x9a24e7c24d04ed 0x8841a349d1841e 0x275603780bc93a7 0x25124ebc217068d) (w 0x1da43c149d98cce 0x276e3ea87838102 0x277631c86e106cd 0x13c3bc88190ed5)) (q (w 0x7b404a49df8102 0x278e198835093c3 0x1cb24f2c4f50a6d 0x13d429d49e78b4e) (w 0x27ae2da85e093d3 0x27b62fe865d0c89 0x1bea4f7c6670c3d 0x7142f049f18e36))) (q (q (w 0xd4a4fac58513e7 0x13d429e49f7866a 0x27ee1d883ee93f3 0x18824fec59d0a31) (w 0x1f624ffc6f50a26 0x20423f877b1036 0x280e1dd873c9403 0x59a502c6ed06a5)) (q (w 0x20443d64a078352 0x28262a881448f5b 0x282e47388270039 0x268e48b882f1345) (w 0x252506c4f901a9 0x184a507c835129e 0x2512508c5ef0ca2 0x11d2509c8b3047e))))) (q (q (q (q (w 0x248400e4a1589ba 0x285e379872c9243 0x14423d9c81b0f65 0x19a413b4a198b0a) (w 0xc4c4474a1b8476 0x8dc1394a1d8616 0x206c3c94a1f860e 0x1922510c78b0f27)) (q (w 0x139c2864a23888e 0x289e37a851a944b 0xd42514c4f70a31 0x82c1254a2b845a) (w 0x252125c27d04f6 0x98413d4a2d8602 0xf4c1bb4a2f8602 0x28ce0d080949463))) (q (q (w 0xce41bb4a3585ca 0x1bb41bf4a3784ba 0x98451883d31473 0x28ee1e780949463) (w 0xd8a51ec32f06a1 0x28944ba4a3f8636 0x102420584729483 0x1c6c1cd4a43803a)) (q (w 0x291e50e827c948b 0x292612e833906f9 0xe6a525c42b0c41 0x293e1bd8a4d8dce) (w 0x294622387030a79 0x22ca3e8c8110fa1 0x29044b54a538cd6 0x9e2520c5530a96)))) (q (q (q (w 0xf8c1bd4a5584ca 0xc2c13e4a578e02 0x1a5c30f4a59846e 0x2976118835094b7) (w 0x187252fc6a50c3d 0x8bc13c4a618bfa 0x2996175809494c7 0x9f2533c3a30735)) (q (w 0x9ea534c30b0476 0x98404a4a6b8606 0x29be1e5837a94db 0x29c613d820b04f9) (w 0x1c642494a738cd6 0x146253bc71714eb 0x19c41464a798dea 0xdda146c2af056e))) (q (q (w 0xdea15bc26107ae 0xbfc04a467187b6 0xe7c0d08a6494f7 0x29f60ce8a658736) (w 0x25c253fc5b50e79 0xf3451d4a819432 0x11fc3b487e09477 0x154452047698f22)) (q (w 0x5541ec8a4e9483 0x1c844c84a4f866e 0x13d428c4a838e36 0xa441cf4a858b4e) (w 0x2a2605083f6950f 0x252545c6971219 0x6c2546c3dd07be 0x8dc4f141b182aa)))))) (q (q (q (q (q (w 0x2a46331890e951f 0x11fa549c3d70731 0x111c2a04a958fb2 0x2a66383837a952f) (w 0x2a4a54dc2ef04f5 0xf641cd4a93851e 0x2a4c04a8a9d82aa 0x2a86272853a953f)) (q (w 0x9ca551c6af0e71 0xeec1b24aa585fe 0xbc4173827a954f 0x2aa636e873c85cf) (w 0x1432555c70f070d 0x116a556c3490dc6 0x14b2557c45f0146 0x15dc2e94ab189ce))) (q (q (w 0x19cc3074ab38352 0x27c1fa4ab58cde 0x1bd43244ab78142 0x29d255cc44714a2) (w 0xd3253ac68d0d3a 0x198c2244abb863a 0x206c3ad4abd889a 0x94c12889ba957f)) (q (w 0x2b061b283630206 0x11fa561c5ef0c21 0x28b23acc7590fae 0x10b42394317862e) (w 0x17fc30e47d780b2 0x252562c68b145b 0x13dc28b4ac78606 0x2b2e0d983f09593)))) (q (q (q (w 0x2b362e284fb0a6d 0x2b3e12084350c41 0x145a568c4f70a39 0x20643c24ad38862) (w 0x3c600480f10eae 0x68c3c2c0b70129 0x2b5e120827895ab 0x1f163bf88110f89)) (q (w 0xd3a1e4c0810792 0x164c5684ad981ce 0x2b6e32e827495a3 0x1c0c223865b0c91) (w 0x45c1be465b8bfa 0x27860ed89e095bb 0x188425680350871 0x2b3c12082790c3e))) (q (q (w 0x2b8614982c695bf 0x1882571c0f5025d 0x83c1504ae5885e 0x151428b4ae785d2) (w 0xb22574c6f1084a 0x1d8c3ee4aeb80ee 0x1d3c4c2476388fe 0x2bb612e83788fbb)) (q (w 0xfda577c13704e5 0x259c53a4af18366 0x262a53ac7151272 0xd1c10b822113de) (w 0xe324f7c8a70dde 0x60c163814b04fe 0x45c1bd4af380ee 0x2bde07589c895eb))))) (q (q (q (q (w 0x221c38d871511f6 0x183a57cc715118a 0x1a0c351898b082e 0x1c5449c896714ee) (w 0x2bf6073850c95f7 0x262c57fc65d0c3d 0x29d457988a70442 0x1c2437789b7042e)) (q (w 0x259c4cd831d14ee 0x1c5447d89390e2e 0x1c5457c88c50e36 0x2bec2f7898a94eb) (w 0x24e44b38a770d46 0x2bcc4f74afb8e2a 0x195457d89b7042e 0x1c244a58a75131e))) (q (q (w 0x1c6c47d831d14ee 0x259c57c899b118a 0x27be38a89390e2e 0x8844c586690c3d) (w 0x2bc253ac2170dde 0x1dc164818505ee 0x26dc10b8a75114e 0x1c5c4b3899b14ee)) (q (w 0x1c6c38a88fb1272 0x27bc38a8af9118a 0x24e44b38a770d3a 0x1d44489499b8e2a) (w 0xde24cdc7151336 0x105c28849ef8746 0x2bce20b8a2494eb 0x2be630986df0a19)))) (q (q (q (w 0x2bee075858514e9 0x4ba580c1cb025d 0x45c29e4b038bb6 0x2c1e2f7860e960b) (w 0xfc2584c4e70a11 0x1f6c23f4b0b837a 0x2c3608d837c8fb7 0x266e4cd86f306a5)) (q (w 0x142a122c24506ad 0x7141fb4b0f89ce 0x2c4e1d283629623 0x1de258ac6a915d5) (w 0x134c04087e31032 0x6a60d4816a962f 0x26da58cc2211421 0x17bc31b4b1b8442))) (q (q (w 0x1dee3bd8080963b 0x29dc37884310a39 0x24e44cd89731362 0x26c638a89670e2e) (w 0xd9253bc43f0c75 0x1b8c2854b1f81fe 0x2c1a591c34b1643 0x3dc4dd4b25882e)) (q (w 0xc6c1a34b2781f6 0x2cae36d850a9653 0x2cb62fa85f71359 0xd42597c06308e5) (w 0x105c2864b318dda 0x2cd637383789667 0xe0259bc0e70269 0x19fc36b4b398746))))))) (q (q (q (q (q (q (w 0xdec1778a329677 0x13442304a3386fa 0x2cfe2c98578967b 0x2d0627a85450a31) (w 0x14625a1c0df0691 0x15145424b458b4e 0x2d2618d8366968f 0x11fa5a5c6830e59)) (q (w 0x13d42ac47e18fc2 0xd225a6c51d0a3e 0x2d3e0758b219642 0x14f429f84fb0ba5) (w 0x1dbe40b876e96a3 0x9ea5a9c0f70261 0x3ac0e74b5580c6 0x205c3e54b5781ce))) (q (q (w 0x20643ab80088f97 0x1bc0ef818496b3 0x13b42d7852a96b7 0x2d7e1b7827a96bb) (w 0xc545b0c06104f5 0x2d96148821496c7 0x2d9e1158291057d 0xa725b4c2410c3d)) (q (w 0x16b429d467f8cfe 0x39c5904b6b81ea 0x1c8447389a496db 0x2696413809491cf) (w 0x2b5a5b7c0f50a75 0x199430e4ad780b6 0x2dce273852e96e3 0xe6a5bac6db0a11)))) (q (q (q (w 0x17fc30f4b77866e 0x199c5bdc68b16f3 0x2dfe0758b0e96fb 0x14ba5c0c05d0179) (w 0x51a5c1c4e7087e 0xf8c04a4b85822e 0xf4c04a43e387c2 0x15b429b43d387aa)) (q (w 0x9841bc456f8ade 0x2e263338624970f 0xdec1bc811314d9 0x2e2e088853a94db) (w 0x141636f85050c25 0x2e360398239058d 0x26ca5c7c04708e9 0x39c4214b9181d6))) (q (q (w 0x2e5611c827c9727 0x27525cbc06f02fd 0x16d447849d589be 0xe6a5ccc8f311f6) (w 0xe5a2b8c5710ae6 0x1dfa1cbc39d0de6 0x1f14040439d9022 0x50a3e2c3c70eff)) (q (w 0x111c29f4b9b81ea 0x1bac29f4b9d8e06 0x8ec31245398a72 0x20643cc453f8d36) (w 0x2040e787998ef2 0x2e7e3768540839f 0x14aa5d0c6ad0c99 0x2025d1c5df08a2))))) (q (q (q (q (w 0x141428447998f32 0x16fc2dd8a008a0b 0x2e9e5cd8364974b 0xe6a5d4c66712b5) (w 0x84437d4bab82ce 0x2eb634d86248423 0xdda5d7c0e71645 0xe625d8c0410086)) (q (w 0xcdc5d9c7230526 0x269647689a4976b 0x269404a83371761 0x2ede08b85389763) (w 0xdea5dcc01f0ebd 0x20325ddc707023a 0x11fc35b87d91036 0x243ae87948fb3))) (q (q (w 0x17c4ea475d829a 0x43427f80d493ab 0x2efe3918398977b 0x29ea5e0c2910731) (w 0x20643cf4a7b861e 0x1d5e00482290eae 0xdea5e1c9c911c5 0x1b843084bc58236)) (q (w 0x2f263008214978f 0x1d0a51ac0b71469 0x1d6c0044bcb8b5a 0x2f3607389c88eb7) (w 0xf125e7c6e90c45 0x1c843a143c58efe 0x2afc3c5477f8e02 0x2f460848abf8012)))) (q (q (q (w 0x1e3c1cec39d0101 0x2cbe2238b2e97a7 0x2f5627380ff0a59 0x2f5e38184470c85) (w 0x2f6647b865511d1 0x2aca5edc5ef0c71 0xbb433f4ab3898e 0x112e205844a85db)) (q (w 0x1132224c40b0891 0x131c2ea444d8816 0x174626385d08bab 0x10da21dc4090875) (w 0x131c2e944378812 0x9a602182688ba7 0x48233fc2e913a1 0x10408f41218082))) (q (q (w 0x138e26184e2823f 0x10e2032c03f00c9 0xccc52e44398812 0x29762638ad493a3) (w 0x13523bfc3db0efd 0x100421044d58976 0x170625f85c08843 0x1ada2e1c4bf0b85)) (q (w 0x100421146b78982 0x134e25d84d28847 0x17ea35cc4c10d71 0x101427945fb880e) (w 0x29a63338a6889e7 0xada553c323154d 0xcdc54942b7866e 0x2af62058abc9527)))))) (q (q (q (q (q (w 0x2b82561c6511585 0x15443eb4ad58d2a 0x2b8627b8b3e8faf 0x2ae259fc66b16c5) (w 0x24453e4ab98e06 0x2cb62038b2c94fb 0x2a7a3ecc4c10fb1 0x4456f4a9f866e)) (q (w 0x1d863b0800895bf 0x202004c7650011 0x1de404047658efa 0x2063c080808ef3) (w 0x11fa196c7c10659 0x1fac279447f8fbe 0x1e063f784f28efb 0x13ca3e0c7e909e5))) (q (q (w 0x20142fd44f38fda 0x1f7e40c880a8bf7 0x1dd23bcc8190ef1 0x206c3c347759036) (w 0x1fa640d87f28f0f 0x2a523adc81b0eb5 0x206c2fd47eb9036 0x1f3e40b87ce8bf7)) (q (w 0x1e823c6c8170f19 0x205c3d547a1902e 0x1f0640b87c08f57 0x1d823d1c8110f45) (w 0x20043e947619022 0x2640080088fa7 0x11fa040c8010101 0x2004279447f9002)))) (q (q (q (w 0x1dc63e3877089e7 0x1e9a3c8c7c70f21 0x1f1c3d847a78f8e 0x1efe3e387be8f63) (w 0x72207c40f0039 0x120c00e44098812 0x1036206801c8907 0x721ffc3ff0039)) (q (w 0x123400e440b8816 0x1f1e48d801c891b 0x723f6c91d0039 0x224c00e47ef922e) (w 0x200649c801c8fe7 0x72402c92d0039 0x24c400e480b90e6 0x205e492801c9023))) (q (q (w 0x7240cc8b10039 0x233400e481b91fe 0x2146428801c90e7 0x72449c9350039) (w 0x64249401d9252 0x4600884928033 0x124a00dc01b0925 0x100c2204493905a)) (q (w 0x110e20184428883 0x1102222c4030889 0x12f42214441897a 0x111625e84448887) (w 0x112a3f6c8330fd9 0x1314224444b898a 0x1136262844c8893 0xffa33fc0430cfd))))) (q (q (q (q (w 0x11420543ff9056 0x1f1e41887c68817 0x2af2249c8330925 0x1c64570482d898a) (w 0x1fbe41787ee9163 0x20023f9c8210fe5 0x20ec40248019082 0x202e40f880a900b)) (q (w 0x205a408c83d1021 0x20d44904817906e 0x20664118818903f 0x21ca40dc8291035) (w 0x20744284821904a 0x214641f8892906b 0x29f200ec8390039 0x1fb404a48738116))) (q (q (w 0x1472449c28f0522 0x1be419e88cd8812 0x245e00c881e91ff 0x253c14882930022) (w 0x24760b2848c9237 0x191e32386e90c95 0x1472325c31b06c9 0x1bc428d49218df2)) (q (w 0x24a619e839e924b 0x13e4086815f01a9 0x17cc372492d867e 0x1f843b1877d0ece) (w 0x2932498c5b10b6a 0x17c437249358dda 0x1c9448e839a9273 0x12c4256851c949b)))) (q (q (q (w 0xc7c190875e94fb 0x17c26f80bc952b 0xcfc19e848c957b 0x2d8e2ff86fa95c3) (w 0x14e429d87030895 0x2f7e392857897bb 0x2f8619f8bb30031 0x2f8e1488bbf0035)) (q (w 0x252183c30707f9 0x24b409f82b700ba 0xc241394be5821e 0x44c1eb809500ba) (w 0x854374837d06f2 0xcdc148822b04ba 0xc2417f8bb097cf 0x192c07a814097d3))) (q (q (w 0xffc3e389ba97d7 0x2fbe3c1880297db 0x2e6e1268b9b06cd 0x2fc649389551375) (w 0xafa5f9c6f10a31 0x12b421c4bf580de 0x11125fbc6210c3e 0x245a4edc4bd13b6)) (q (w 0x16b455049178036 0x6c00c880a9543 0x6c00c8a0a97f3 0x6c00c883497f7) (w 0x2ffe37a853697fb 0x3240a68a210211 0x6400d87f29443 0x243db828a9803)))))))) (q (q (q (q (q (q (q (w 0x2142601c6770f6f 0x204c35b4c058666 0x39c1a44c078102 0x302e2b5814c9813) (w 0x6c00c80111035 0x640088818981b 0x13ac2854c0f8036 0x304e00c88049823)) (q (w 0x1a74600c0111801 0x3dc0684c159132 0x16e450040d189d6 0x6bc2bc4c178b62) (w 0x445fd4c19834e 0x306e2f7863a97f7 0x1d9460ec7cf0885 0x13442668c16983f))) (q (q (w 0x15f42c187e09843 0x235a612c7671847 0x9245724c2794fe 0x30ae3878a7e9853) (w 0x30b608e85d30a6d 0x6c00880191041 0x6f443f4c2f91a6 0x3d40984c318396)) (q (w 0x303e45b8c0e9867 0x30d638783ab14fd 0x1a8e3518691181d 0x30de1d983b50ec9) (w 0x190a61cc5b90215 0x14f261dc43d0d5a 0x445fc4c2d985a 0x30364828c0c97f3)))) (q (q (q (w 0x245a61ec3ab1615 0x1a4439649178022 0x11c09a4c3f8e2e 0x310e3c887e69883) (w 0x1cf25b8c42716e1 0x15f42854c45877e 0x310c2694c4789d2 0x31261528aaa9887)) (q (w 0x2e82625c3ab0e79 0x1ab43224ba1849a 0x1c3c2dc8c44989b 0x101420386e4988b) (w 0x130425f8738989f 0x62c0c6873c98a3 0x315655f810a98a7 0x42a62bc4e709d6))) (q (q (w 0x157c2854c598b6a 0x65c0974c5b89d2 0x1a943964c5d836e 0x31863a7895498bf) (w 0x318e0db83a907e1 0x319620284010a19 0x162a633c75b0f51 0x139c512850b093e)) (q (w 0xe743f887ff0b82 0x162a634cc5b0ef2 0x1432635c7630fee 0x178a636c50b093e) (w 0x1bea637c4bb097e 0x1442638c40d081e 0x1f72639c499092e 0xcbc1a947dd8e8a))))) (q (q (q (q (w 0x31de2be85e098eb 0x142c635cc6d18d5 0xc741c44c5b98b6 0x1c5c38c8bfc98f3) (w 0x6540974bfd90ae 0x1dea63ec1b918f7 0xfda63fc3c30782 0x3d41bd4c818396)) (q (w 0x321634b88a09907 0x1a7400d80111825 0x1a746064c1392b6 0x304e34b8c12990f) (w 0x322638b87191819 0x1c5c42b801117f9 0x253c48b4bfd8e32 0x322e2d6873c922f))) (q (q (w 0x6c008801910a1 0xee41b24c8d92c6 0x323e039803c8773 0xac415784a500cd) (w 0x32463328438894b 0x2a5a649c1c70ec9 0x13ec37d4a978e06 0x10142008508992b)) (q (w 0x326619a8820992f 0x326e25d84bf0bbd 0x20220ffc1ff0dc9 0xeec1c74c9d88fe) (w 0x327e1dd873a871f 0xd62650c323071d 0x99c3224ca38076 0x197c652c7050c0a)))) (q (q (q (w 0xe36194838c994f 0x32a63ed85f30ebd 0xee2655c6df0c75 0x183a1dcc32301f6) (w 0x65c2f04cad8be2 0x13ac2864caf8312 0x32ce2fe89cc9963 0x1b9265ac3bb1855)) (q (w 0x1b7c2844cb78ce6 0x104c5004cb98c1e 0x1ce2209c511188e 0x1ce261dc52b1876) (w 0xec439e4cbb8b6a 0x10ac5138620997b 0xc94193875a997f 0x3f407c89ba9983))) (q (q (w 0x1f6c2de87649987 0xce419d8408998b 0x332614c8214998f 0x332e383811713f1) (w 0x333627684ef1359 0x1cea667c32f06f9 0x12ac5f94cd18dba 0x137423b4925924a)) (q (w 0x33563e787da99a7 0xcdc5374cd78882 0xc6c1d8836494df 0x336e38788f899b3) (w 0xa72563c315158d 0x5641cd420f841e 0xcf45e04cdd867e 0x337e66e88511783)))))) (q (q (q (q (q (w 0x83a670c2250695 0x6cc0a4420f85d2 0x33960dd83f099c7 0x154428d4ce7875e) (w 0x296e3338a5a99d3 0x2f72675c23f06b1 0x1922676c0f50b5a 0x8b45054cef8bfa)) (q (w 0x6fc0974cf1847a 0x33d621f863699e7 0x189267bc31b1811 0x14b267cc4110d2e) (w 0x33ee07f8b1f0dc6 0x146267ec42d0a35 0x180c37d4cff8b26 0x340e36f86369a03))) (q (q (w 0x145a682c70d1401 0x2aa41b14d0789ea 0x342e273852a9a13 0x19a682c70b1a09) (w 0x2eea686c7790ee6 0x14f45a886f9035e 0x1d1c47d4b518a72 0x1cb4377861e9a1f)) (q (w 0x344e208860e9a23 0x345607a81b3028d 0x41a68bc78d020d 0x93431e4d198182) (w 0xd401d82789a37 0x347e1da8a009a3b 0x2e42374d218766 0x34965e383469a47)))) (q (q (q (w 0x1d6c54a80d70691 0x2a52693c77b0eca 0x34a61a7834701c6 0x34ae2db85af1401) (w 0x482696c1b3027d 0x7341fb4121835a 0xeb40e68a009a5f 0x34c61f783f719ce)) (q (w 0x34ce1d181b307f9 0x28fa473c92511cd 0x1d6a69ac649049a 0x14ba69bc0d901ca) (w 0xcd45054d398dc6 0x10fc2984d3b8666 0x34fe3578a009a7b 0x35063ed81f90ebd))) (q (q (w 0x349a6a1c1f9068d 0xbdc13d4d458432 0x55e0ab85789a8f 0x178a6a4ccab0a55) (w 0x187a6a5c0a3013e 0x35362fe869b0476 0x6040bf84b300f5 0x353e1d888c68967)) (q (w 0x1912575c30b15d5 0x2f5a6a8c6bb0c06 0x1cb26a9c6bb0c06 0x32ca6aac5a90d3a) (w 0x19645304cb38cb2 0x355e11082fc94c3 0x184a6acc21d0ebd 0xd226adc3470dc2))))) (q (q (q (q (w 0x2a543ad8d5d81b6 0x23ca6afc21d044a 0xb446ab4d618e9e 0x1d7c1f883470f76) (w 0xfdc06d80e90152 0x23946b081c50692 0x358647c85f30dc2 0x9f26b1c74f11f1)) (q (w 0x85c4258d6580c6 0xd241a382f701be 0x358c47981c507ee 0x17bc47b86630dc2) (w 0x1340e08a889ac7 0x182c3ad876d08c6 0xd1c06d80df01d2 0x358c47486570692))) (q (q (w 0x239437085f31ac2 0x23bc0758b328c17 0x2ab2599c4e509ea 0x358e0758d61882e) (w 0x9946b3c70506f1 0xc6418d88c71ad3 0x343e61b8d0e9ad7 0x35ac1a480db0ebe)) (q (w 0xfdc0e083ef0746 0x89410e88e511d6 0x35b647c8b1111e6 0x7044d282cb0ec9) (w 0xfc4089805d036a 0x35ac1d1837d04e6 0x1c14132831911d6 0x2ce26b7c31b118e)))) (q (q (q (w 0x6f409783f101ea 0x9943828d6f1096 0xc6418d8a95118e 0x282a59cc8e50692) (w 0x9cc087833900ae 0x35be132837f06f2 0x23ec6b8c74511f1 0x35bc46383b11ae7)) (q (w 0xe8c42582f7042e 0x1c146a788fa9adf 0x353e47b8d6f0dfa 0x1984463826504e9) (w 0x7043bd82cf147e 0x1d6c6a783f1036a 0xbdc59c80db01be 0x239447588f71ada))) (q (q (w 0x2ce6112821d042e 0x353e16982cf0c71 0x1d943af8a951ab9 0xfc40da81c11a9e) (w 0x5ec2b281509adb 0x1f40e0809b02e6 0x1e543dd8d570acb 0x8941a48321152a)) (q (w 0x353c6ab4d6f9a9e 0x146a6bac60b0cae 0x10fc4788b330a8e 0x28423184610822) (w 0x212c3de8d750152 0x35bc06d80df0012 0x87432b860b11ca 0x2cce6b188ef044a))))))) (q (q (q (q (q (q (w 0x6d40e083ad0ec9 0x1d7a6b7c3f707de 0xc6c6b7834901b6 0x9543d587649adf) (w 0x10fc31b863b05be 0x35bc4638ccb11e2 0x6f40e0884b0a9e 0x23ac1fb83ef036a)) (q (w 0x2ccc58888f311ca 0x189c2258d6311de 0x209c10e82251672 0x2cce47486570c16) (w 0x153c28f859b11f1 0x1044477884b1673 0xd3c30980eb01be 0x195c3058b1111e6))) (q (q (w 0x1d92665cb3311d2 0x17942f080a90332 0x1d1447d4d6385a2 0x151c33788f11976) (w 0x15fc28f88f90fb6 0x7141f88d630af6 0x23944758b3911e6 0x1d7c477884b0dba)) (q (w 0x37c0748411082a 0x184418f832101d6 0x23941a3834f0c26 0x2ccc47486570c16) (w 0x12842104b339996 0x2ce628086130c22 0xdf413d8113158d 0x23dc13280630e0a)))) (q (q (q (w 0x1f2459c864f0ca2 0x3a44638b591096 0xc6c18f832101be 0x23941a3834f0632) (w 0x113c30588ed104e 0x28d40a44b399666 0x35ac463826504f6 0x332e47688270636)) (q (w 0x5240a2819f158d 0x5126b5c26504f6 0x51a6b7c149033e 0x2841e44d758226) (w 0x4d40508d269aef 0xb440e280df18fa 0xbdc335827c98fb 0x18c0e28d7987ee))) (q (q (w 0x273e33589ce9af7 0xfdc63e8d7b1095 0x239447581c507e2 0x89410e82171666) (w 0x1d2c47d4c7d9672 0x7046bc4d7b8762 0x9844f081489af3 0x35d26bec8ed104e)) (q (w 0x9cc17f8be913c2 0xe8c6bd88c71afa 0x18c2a688ed104e 0x2fa66b683ee904f) (w 0x13c69381950259 0x1d6c3ca876d0aca 0xfdc1908a951a9e 0x212c06f81bd0692))))) (q (q (q (q (w 0x31f44798be9104e 0x182c47288eb0ca2 0x87410b8b33089e 0x2ce4110888d044a) (w 0x3d4023812c8acb 0x994382838104ee 0x85c18c831b118e 0xe8c06f8b330cc6)) (q (w 0x6f41f883f705ee 0xd2459c856511ee 0x2b2c5f5412d81be 0x8844468551104e) (w 0x212c0318a55118e 0x23dc5998663025a 0x209e59c82170aca 0x68c36088e70e85))) (q (q (w 0x25c1318b9b134a 0x23ec3b282770dfa 0xe8c1d883ad05ee 0x23ac67383f107ee) (w 0x71452a88c711da 0x36c3af882711e6 0x2954463831b0692 0x4b4425855100c6)) (q (w 0x8942b288f70cc6 0x239459c8217043a 0x16145a7412d9666 0x154c66583488acb) (w 0x23bc075856511e6 0x2ccc0318663025a 0x1c145718380904f 0xfc446383a304ca)))) (q (q (q (w 0x6f41a483190636 0x23bc07588271096 0x35e46874827825a 0x13a473c8eb00c6) (w 0x6f409a83f70142 0x1db447c88e71096 0xc8454a8be90eb6 0xd2410b821d044a)) (q (w 0x182c47288eb069e 0x19440758b33089e 0x209c47b856511e6 0x1082096c12d11de) (w 0x238a305cb590f92 0x4b647c812d0ea2 0x45c383854713f1 0x239e0878a08904f))) (q (q (w 0xf4c04a811306fd 0x32a2180c3110602 0x1c2c372437f8be2 0x1782599c7db0efa) (w 0x274a2bfc57f0b62 0x1b7c3074b398636 0x8846924b9b8a1a 0x124c1a08c7097d3)) (q (w 0x2fae00d80190022 0x31f638f86ff1929 0x325617582ef0429 0x32a638d87251919) (w 0x1ce23c2c19d0f09 0x10fc2da86370db2 0xdde51c83769997 0xe6a43cc87917f1)))))) (q (q (q (q (q (w 0x102c3244a398662 0x2fe62fe8241045e 0x2162586c33b1619 0x9e2687c0eb01be) (w 0x102a059c2750166 0xa5410a4d6d8672 0xce4133837c9af3 0x1914233864c9af7)) (q (w 0x6960d2811e9afb 0xe1c0fd82cd1375 0x9f26bfc1cd07d6 0x10042874d8180c2) (w 0xcd440d450f880a 0x36162dc873c9b07 0x9ea6c3cc7f0ef6 0xa726c4c03f0086))) (q (q (w 0x1ab43234d8b85d6 0x28e638d8a389b1b 0x2002515c3331455 0x17826c7c22d047a) (w 0x90413e4d918b0a 0x1cea6cac05b1b27 0x6926cbc3b30d6a 0x8643af40d381a6)) (q (w 0x3666132837c834b 0x366e02d842f08e1 0x2bb26ceccab0a5d 0xcc13d4aed8672) (w 0xf841bc4d9f84ea 0x10c1be4da184c2 0x12ac21d4da38082 0x426d2c51b0a32)))) (q (q (q (w 0x10326d3c5a50b2a 0x5fa6d4c22d047a 0xd41394dab80d6 0x36be0d785409b5b) (w 0x6ae1be81ab06f1 0x16d453f86db0a55 0x105420d89ac9b63 0x36d626884629b67)) (q (w 0x29de32985ef14ed 0x178a6dbc1590305 0x7342f24db989a2 0x46c2a04dbb89a2) (w 0x1b3c13a4dbd89fa 0x306a6dfc2650c8e 0x97c3224c1b8ca6 0x1be429b4dc18c0a))) (q (q (w 0x9841eb83789b87 0x19413c4dc5866e 0x2eec04a40b38166 0x1142244bbb87a6) (w 0x1be41b685408893 0x33be32e8cee9b8f 0x28b621586691459 0x335a56bc66915ad)) (q (w 0x34a66bc5b50b62 0xcdc1bc40d38e0e 0x1c146774dc98796 0x1ba430f4dcb84ca) (w 0x340e681852e9b9b 0x12445268d8b073d 0x59419f8017001a 0x6bc2ba85d2802f))))) (q (q (q (q (w 0x12dc0be81668aeb 0xae415d839b017a 0x1b4006803b0066 0x17bc329861080db) (w 0x6c00c88008573 0x89430942bb92ce 0x3fc6794a4d8836 0x373e215851a9b17)) (q (w 0xd526e8c293073d 0x105c3094dd3847a 0x334a6eac5ef0ca6 0x4415d4cd38aa6) (w 0x7343b242bb92ce 0x375e1f783f7074e 0x1132225c0450895 0x114416444d808a))) (q (q (w 0x34ee1988d3a905b 0x2fea654c7231951 0x22646004bfb91da 0x321634f8c849803) (w 0x354a530c69714c1 0x1c1c6de4d538cbe 0x2c363838b0c9b7b 0x3052439c08510e5)) (q (w 0x1a645b84c158d3e 0x332619e8cc896e3 0x2c1257fc5fd15fd 0x1c046d04b058e0e) (w 0x36563348d949b43 0x2c926cdc6691b35 0x1bb46e346538ca6 0x5e3928016964b)))) (q (q (q (w 0x34247fc33f11fd 0xc745a140d1864e 0x2bae3508aea9b8f 0x2b7a5fcc65d17f1) (w 0x368c5194ad795ae 0x2b7e19e8be29467 0x33325f1c7071859 0x10043054c2d880a)) (q (w 0x333632c8d4c8c17 0x305a66bc4bf19ad 0x12fc5d24c17897e 0x331625f8cc4974b) (w 0x3082695c4bf1a55 0x10046d94c21897e 0x35ae3308d6a9a9b 0x316a6b1cc6f1ac5))) (q (q (w 0x12fc6344c5b897e 0x104e287841298d3 0x191a287c4bf1261 0x191a498c4c50992) (w 0x33226d9c043008a 0x4c00b4cc98c0e 0x34606c80d0802f 0x315a5f3c01517cd)) (q (w 0x100c66b4c57880a 0x2f960098be499af 0x143a62dcc6518b5 0x1544513450f989e) (w 0x289c30e4dd98856 0x377637a861c9bb7 0x1a025efc15d17bd 0x1aee149868f0d76))))))))) (q (q (q (q (q (q (q (q (w 0x32326efc15d0305 0x31326f0c6a10d1e 0x369c6d24c4d849a 0x8ac5b24da78a32) (w 0x7425b2c33d0c0a 0x1a2c64647998f32 0xbac1f24de38d32 0x37960d58379042a)) (q (w 0x379e4c583b111b5 0x37a61ce878f0215 0x30ba5c5c4fd1715 0x19f45df4deb8d1a) (w 0x2efe11e83588cfb 0x37b6392815d0735 0x24a26f7c28f057d 0x1a2c31149298e46))) (q (q (w 0x187c2558c909be3 0x8f44104c918c46 0x37d604088129be7 0x37de39e82df0e71) (w 0xb2264cc3331931 0xc4c1fe4df980e6 0x37f6110834e9bf7 0x195c5cdc4171735)) (q (w 0x38063a888de9bff 0x14745a686651bb9 0x381621a89209c07 0xe5a66bccd70c6d) (w 0x36460843cd879a 0x3826073850a9c0f 0x5743928ae1150d 0x382e0748a94950f)))) (q (q (q (w 0x1fba706c33106a5 0xd8a707c00b002a 0x285c1ab4e118776 0x384e06f834e942f) (w 0x6a613cc2711b1 0x1a0270ac6a90d2a 0xf9c64a82f3057a 0x24a439181a7153e)) (q (w 0x6c51d8a8d0c0e 0x2a1c19e807700de 0xaf61488015001e 0x12da303c31b163d) (w 0x85c30844b78b4a 0x2d9612f8b649253 0x2a1c03b82bd15bd 0x346215ec015001e))) (q (q (w 0x3b406e8abf957e 0xaf411582c695bf 0x38546f042bd8522 0x540078a87057a) (w 0x325c06e875a801f 0xb1e5b5873c857b 0x742543c6e106c5 0x1b741b141d18f36)) (q (w 0x6ac6e280948f37 0x16a42cb801a96d7 0x38461918e10992b 0x257c498c6611261) (w 0x385e1d183ee9c2b 0x2b0c1108351116d 0x8845614e198d06 0x83470c8e149c37))))) (q (q (q (q (w 0x304c14e820f0426 0x122c4b1869f182a 0x1842109c4890126 0x24a41a84e158442) (w 0x194470a88b70662 0x386c45b49298bde 0x24a634189289c2b 0xe1c1f782a51585)) (q (w 0x2b0a70cc9670e1e 0x28f445b4e1d842e 0x385270fc2170442 0x24c44af868318ea) (w 0x1a0c3a28e189c2b 0x386646983a50646 0x3862710c4171279 0x23b43a889051c2a))) (q (q (w 0x12242458c131252 0x1dea494c93112be 0x24c63f582f905f6 0x24a644c892912c5) (w 0x385618d83b106c5 0xfba70cc3a507dd 0x1d444b14e238756 0xc8c1cc8bfa9c4b)) (q (w 0xf9c1d883630632 0x244245848111a6 0x259c48284890126 0x387c561895e9c4f) (w 0x1c9c1268e2704ca 0x122c4b18c130e8a 0x226410986830912 0xd9a109c9291c4a)))) (q (q (q (w 0x1a7c6f049298182 0x84e10984891827 0x15026f0c43f12a5 0x105c30b4e1f81ea) (w 0x29fc69985e09c4f 0x90c3f64d338b6a 0x151c4f242318462 0x38ae293863a9c53)) (q (w 0x1fb2716c23706b1 0x8e46fc4e2f847a 0x389671289049bf3 0x385a718c1cd0f05) (w 0x1ee417e4e1785ee 0x2ffc3264e338eb2 0x2ca41108ba897ff 0x34be17d8d2e9753))) (q (q (w 0x16c439e8e35986e 0xbc4b38a950fb6 0x184c34386850efe 0x1b743708bc717f6) (w 0x8841a3834f136e 0x2ea4469866712b6 0x122c26384810992 0x193c48c84b90912)) (q (w 0x27dc7174ba992ae 0xd4a717ca2b06b2 0x38bc45b4e379242 0x226671288991752) (w 0x35fa118c23113c5 0xb41f783f10186 0x27241d5870f0712 0x2ea618e8c45136e)))))) (q (q (q (q (q (w 0x224a717c9190972 0xb04164887900e6 0xfbc1f882f7038a 0x244044848b0902) (w 0xb2271cc8330912 0x224c0b380730daa 0x38e41d183990736 0x20cc24480910112)) (q (w 0x36f419b871b0426 0x2802419c4c7098a 0xb4c24c88938152 0x3f41fa85e10bc6) (w 0x38ee48c84b90396 0x256c68c841d0ed1 0x32442858509195e 0x253c37a872d0af6))) (q (q (w 0x3d471d8a0d01aa 0x1b6c385870d0a5a 0x33741d18a7f0e7e 0x12e403987ed02b2) (w 0xb242da871b1232 0xa4610982c10522 0x3471c816714cd 0x1204164829100f2)) (q (w 0x84c24480910112 0x20cc4a986d50e36 0x38bc5fd833706b6 0x12044ab874512ce) (w 0x310a044c48b0912 0x2c2468c84971746 0x1cb42d3894f1646 0x177c10b82130a5a)))) (q (q (q (w 0xa4437183468523 0x7340e281bb10f2 0x38bc5fd871b0bc2 0x85c24584890902) (w 0xa464ab89530b6a 0x84c3b4c57b0e59 0x72c14848338e36 0x254c2da88330bc2)) (q (w 0x259c7178bfb06b6 0x122424089570e8a 0x1fb2148c0890916 0x2c02119c2470466) (w 0x384c43c483381ce 0x12045d7894f0b4e 0x24662bd84890916 0x13942a58e210a11))) (q (q (w 0x45c4a785410a72 0x15ec48c8857104e 0x1c1c119895b0e5a 0x22410b82911b7a) (w 0x22dc7178bfb0e36 0x12043a2896718ea 0x1314244848b098e 0x2264b189570426)) (q (w 0x33745e08df90fd9 0x259c1f38e2f17f6 0x24c04886d50e8a 0x226404483e90426) (w 0x258c4a7856510f2 0x122424589571c4a 0x38bc47642338902 0x253c119871b1336))))) (q (q (q (q (w 0x8ce712896312ae 0x1c544768e2f12cd 0xec44de42918e36 0x169c4b388790fdb) (w 0x1204119872d0e8a 0xa4410984890916 0x255c44c808911a6 0x26f2119ce2512c6)) (q (w 0x1d144b34291874a 0x2a9a4a7c3b11233 0x29fc47689531c3e 0x1bc437387090e36) (w 0xb02262c4c5098e 0x122c4e882a1046e 0xbdc54782a18126 0x131e109894f07ea))) (q (q (w 0x21e41508cdd0461 0x131426381c50daa 0x122c240872f07ce 0x84c24480930122) (w 0x234c4a7895707d2 0x22411988b71232 0x1d3c4b18e251132 0x1c1c57a408992c6)) (q (w 0x256c6f08c1a8123 0x373412a895f0e0e 0x9c40fb8ca515da 0x24c24584c9053a) (w 0x9e4031893d11a6 0xc2c14e820f041a 0x234c3d583370732 0xe8c1d883b3186e)))) (q (q (q (w 0x122c1fb81cd07de 0x255c17b84b90126 0x24143a786d70e36 0x84c3a289670ea2) (w 0x215a049c4c90986 0x241417b80931902 0x1b5c3a8874f12ae 0x22410984c30992)) (q (w 0x24c71188ec8127 0x1d144b3890505ee 0x130c26486d70ea2 0xdf2044c0890426) (w 0x2244b14093821e 0x84e11f8a5a8113 0x27d2118c0f50a61 0x13e420642338b6a))) (q (q (w 0x120638d872c8543 0x2ac2244ce0b069d 0x34c1bb448b8b6a 0x15ec5a540d386f2) (w 0x130e03981828973 0x14aa262c1f91375 0x1e9411344c7887e 0x38c3b344c98012)) (q (w 0x114c09846d581ae 0x93407a837690af 0x22de075850a9133 0x2bd2469c03b0875) (w 0x2bf2476c707066e 0x15b453c4905882e 0x111c2a289e517c6 0xcdc1be49198dea))))))) (q (q (q (q (q (q (w 0xfc24a7c0f5127b 0x321439649538756 0x164c2d1887892af 0x165464648798b4e) (w 0x256e4b888850b4a 0x12662f084990bc5 0x237c46a85a710d5 0x229430186ba92bf)) (q (w 0x22924b1c723131a 0x102234dcc850d36 0x3d45374967885e 0x299e27d8bde93a3) (w 0x1aea57ac5451325 0x9ea35dc6030e46 0x2ca05ac0b50176 0x19742fe8bf915ae))) (q (q (w 0x2b6e5fc8ada8167 0x64008849318e1 0x2522b8c0890ae2 0x22451d40958112) (w 0x2a7e0448a9e9477 0x2782532c08914c9 0x22418b49e18112 0x28ce0448a32862f)) (q (w 0x2ec253dc08914f5 0x2245364b238112 0x2a360448a8c94db 0x28d21f1c08907c5) (w 0x2241e94a358112 0x6e044801a87a7 0x2f925d8c08917cd 0x2245f04be38112)))) (q (q (q (w 0x66044801897c3 0x2b1a008c0890021 0x2246b54ac78112 0x2d460448b5097cb) (w 0x2faa5ddc0891775 0x2241804be78112 0x1e1604487848603 0x369a007c089001d)) (q (w 0x2245b54beb8112 0x2260448c9496d7 0x25ca57ac4f515e9 0x1ca64cd872917e6) (w 0x170a621c21f1a89 0x170a642c5e50abe 0x72c0994c919006 0x32962d18c0c992b))) (q (q (w 0xdda6a2c41108c5 0x349a6b5c24d0746 0x6540994da785a2 0x25ac2d0887a9bc3) (w 0x10402183768b43 0x382e22585369bf3 0x384e02080450a79 0x1bea643c68d190d)) (q (w 0x276c22f4e1f866e 0x387e3908e1e9c43 0x1022338c3370ce1 0x1a9c3124e23885a) (w 0x6c20446a78862 0x10c42498e258032 0x6c00e4e2f886a 0x205a71cc0190022))))) (q (q (q (q (w 0x38ee00880190036 0x288a6b6c33b1ad9 0x2b40fa49199232 0x288e0c08183033e) (w 0x25271ece2f0c41 0x10445684e3f84c2 0x140443c895a9c83 0x9946b68cee9c87)) (q (w 0xf6c19b83809c8b 0x39262d18e389c8f 0x17f45678e450df5 0x367c6b64e4b8cba) (w 0x367e37b82650c92 0x270a726c6910c45 0x30ba727c3090d52 0x191a728c5970b52))) (q (q (w 0x39563308e538d82 0x20b6326882d0c89 0x395e10b82f704e9 0x3636126843d1b19) (w 0x2b5a72cc0570289 0x28d409f4ad78cba 0x9941bb837d1b3e 0x77c0a44e5b80ae)) (q (w 0x397e02f80949cbb 0x39726bfc1bb1afd 0x1440a4405f80be 0x398e5b18e2e9cc3) (w 0x298a732c08703e5 0xf8c5364a6384ba 0x99c3244e679b46 0x39ae35286229cd3)))) (q (q (q (w 0xc3c4eac1df13a9 0x39b62d3851e861f 0x2682363c6c71059 0x30c0784e6f958e) (w 0x39ce0ef80949ce3 0x25273acd590ec9 0x50c0a4811500ba 0x39e600c88349cef)) (q (w 0x297a73dc5471509 0x172c5334a5f8476 0x323e02b8c8e9cfb 0x369273fc3a307e1) (w 0x25201ac51b006a 0x174a740c1eb03b2 0x16aa741c5410e32 0x1c8466e44ab8956))) (q (q (w 0x1c7c2e587429d0b 0xc0613283009d0f 0xdda744c4350a35 0x35b41be4e8b84ca) (w 0x3a361328e5b19de 0x3a3e02881df0281 0x39e2748c5a90021 0x168c73cc0110036)) (q (w 0x3a560618d7e9d27 0x1bdc1328ad71c89 0x2c3308e5a95af 0x35274bc81b1c8b) (w 0xec2384e9982b2 0x181473440338066 0x340638b8d009cd3 0x46c06a8ab31b79)))))) (q (q (q (q (q (w 0x77c5194e9b89fa 0xf42d484369d3b 0x13dc5ef4e9f830a 0x3a7609c8e9c9d43) (w 0x35fe06e80ed1afd 0x8ce4bb82331101 0x3a8e0d5813b1cdd 0x198432486f706fa)) (q (w 0x2bfa752c2650e0a 0x298434b84390076 0x3a9e0dd85e094c3 0x29d220cc4190a11) (w 0x612282c4170a0a 0x35ea754c5a900ea 0xa941f74d7b8e0a 0x1a7c3964eab870e))) (q (q (w 0x25ec61a88f89d5b 0x3ac61d589bc9d5f 0x3ace43e8c3510d9 0x2212244c489068d) (w 0x1c2c3ed4eb58aca 0x3ae619081069d6f 0x1c34221849719a9 0x36c458485df0e16)) (q (w 0x248a75dc5b514fe 0x205a75ec4031b62 0xc3c54f80130016 0x307a187c71b001e) (w 0x16d46854c1f897a 0x41c06583489a17 0xed46724ebf9a32 0x1f4e3e987ae9d83)))) (q (q (q (w 0x3b0e1f780a50f31 0x1d926aec3211ab9 0x321a762c1b50382 0x1c6c0c0872d02ba) (w 0x11f435b4ec78b4e 0x1fe63fc88150b1a 0x367a0e1c1c31b71 0xe8c1f782f70cc2)) (q (w 0x1c1408b8e8b06fa 0xc644f74db984ca 0x85c17b834707de 0x18c3318a5504f6) (w 0x3a8a764c2650e0a 0x99419b893d1b46 0xb47384ecb8e0a 0x27241c4821d1ce3))) (q (q (w 0xc7438783ab136e 0x3b3649188f112ee 0x1ab41bc86f71059 0x1c1453f87390746) (w 0x3c2767c5b504ca 0x2934296821d0182 0x1b6436d8349068e 0x239432b8ecf0dba)) (q (w 0x16d461a88f511d2 0x14046778ecb1d9a 0x48c6dc85550892 0x3b3676482650e0a) (w 0x30d407a893d1155 0x22e4768c5b51562 0x35ec72288189da7 0x9943828117161a))))) (q (q (q (q (w 0xcdc09688f49c8b 0x254c1f883a306f2 0x11246778ecd038a 0x1c141328db91d92) (w 0x3b344208ea49d9b 0x36e66dc8ec90892 0x3914766cc351175 0x36e44628ecb1156)) (q (w 0xfc402b8d2c9b73 0x35ec1d1801d1c8b 0x99408b8b0d1d16 0x3b542248ea49dab) (w 0x36e445e88391d92 0x2c346bd8e969b73 0x3a5e1328705022e 0x3b2c471870f1d9d))) (q (q (w 0x242c4898e971212 0x253c4714db99b72 0x3b3c36d870f0a5a 0x24242da82650e0a) (w 0x2dfe2c28b7e929f 0x221274bcc3511e9 0x25c2752c3f1038a 0x20b2765c97b0916)) (q (w 0x3a8c6674ed585e6 0x36e41978da304ca 0x165c0c04db98e0a 0x20642b2881e9d47) (w 0x2e5c04a4ed79016 0x397a5cbc01302b2 0xba41cc4e5f807e 0xe7276cc3d706ee)))) (q (q (q (w 0x1cfc1f886b5039a 0xbec1fb4edb9d82 0x1e3471a8eda9dbb 0x3b6e7608ebf0f1e) (w 0x57414c8d550035 0x3b7e38d839b0732 0x25a2770c6e71d59 0x3b8e45d887d0aca)) (q (w 0x15944418edb10cd 0x220c21f88749dcb 0x3a462cb8e909dcf 0x5fa774c6970e59) (w 0x1ad46824eeb83a6 0x1cf439f81bb099a 0x3bb66dd85e10bbe 0xfba777cd050dc9))) (q (q (w 0x27244a989b71afe 0x248c2da852a9aff 0x30da778c403080a 0x29c0e74d179a2e) (w 0x3bce2ed83f0839f 0x25277ac43f1a15 0x15c02e840d1b5e 0x3a6c12e82ef027e)) (q (w 0x368c1bd837d1d3a 0x3bb2177c1170e0e 0x4fc02b8a0b0756 0x325c2f08c9b0366) (w 0x312e3878c4a9b5f 0x312c4744eed91ee 0xdda6d7ceed1b5e 0x74c04a82611cfe)))))))) (q (q (q (q (q (q (q (w 0x15c09f81b303be 0x312c5054ef78016 0xcdc2a085ad1dee 0xbbc37c833b0672) (w 0x155408b87070896 0x15944414ef78a02 0x2b2c09f4ef99182 0x3bdc7228ed69df7)) (q (w 0xe8c6dc844b1d36 0x1c1c1bd837d04ba 0x39162808555022e 0x1cec6cb86af182d) (w 0x15c1d58efa9dfb 0x36bc2c2880b10da 0xce419b85410b5a 0x112c72286f90676))) (q (q (w 0x14042aa81170e0e 0x15026d7cdb91dee 0x322e27286db1916 0x4fa722c71b1dd1) (w 0x1ad47194e9d9d3a 0x126476d870b0e1a 0x14b439e873f07ea 0x16d4434887110ee)) (q (w 0x28cc2f080970b0a 0x16d4273835b0366 0x3be409f837b0746 0x14040918e9d1dc6) (w 0x9ea719c54b00c6 0xdac77bc3e505ca 0x38fc1bb4eff866e 0x19ac77f4e3f9bf2)))) (q (q (q (w 0x18c0ef81d31c7e 0x3aca77fc063027e 0x3bfc77185b513ea 0x14046dc8e33066e) (w 0x1fca719cdaf0a96 0x15ec770852d1db6 0x20642da84e70bc2 0x2c00a8831102e)) (q (w 0xd6c15b80950026 0x3c043358ef69e03 0x77c0e98e3f06e2 0x18c2a581230366) (w 0x9e277bce331b5e 0x4fa781c2170cd6 0x3bde6d780631dee 0x2aa445189d3130d))) (q (q (w 0x3aec2bd8ee11dd2 0x24bc4ae89790b6a 0x113c6dc8ef71182 0x38cc3738daf0a96) (w 0x3c160ef813e9def 0x1782783ca4f1c7e 0x3b842bd8f099a5a 0x139c2968edb111a)) (q (w 0x22ac47888eb1732 0xe8c1d58f0711ee 0x36e41ad81231dee 0x38cc6d780630a96) (w 0x3c1e05483f49def 0x1784772857b1dc1 0x16d42b288770a5a 0x36444344ee589ce))))) (q (q (q (q (w 0x140477185b51dca 0x48c77b8d2d1b23 0x18c2a58db906b6 0x205a696ce331b5e) (w 0x2af4538827d006e 0x38ce031866b158e 0x312c4784ee59562 0x2545588dc51def)) (q (w 0x38cc04a4f0b9dca 0x35fa786c5b51b8a 0x23c438783ab063a 0x12fc2da88bb1e1a) (w 0x25e26bfcef11e16 0x3aa440b4f0b8916 0x57414a82971c76 0x3bdc786c39b0732))) (q (q (w 0x3b967728ab1012a 0xe0c7868e331645 0x23c478189b69c67 0x3b942da88bb1c66) (w 0xdcc1ba86e70dda 0x152c07a81391afe 0x34b4020810f0226 0x3b8a719cdaf00c6)) (q (w 0x152c2808e330916 0x34b669680f51b5e 0x39ca719c33b1d35 0x3b9609f8e9b83a6) (w 0x28d477bc66b04f5 0x74c0ef8e3f06e2 0x18c74e883f027e 0x159446143719dfe)))) (q (q (q (w 0x3d45584e9d910a 0x3a744bd85b506e2 0xdc66968daf0a96 0xbbc19b8c4b11dd) (w 0x1747824d2d8a8e 0x1b4c3688d889b5f 0x1c6c527872d012a 0x23326c4c5a7056e)) (q (w 0x10fc22f48cd881a 0x23a44788bd91d3b 0x1cf428e870f0822 0x28dc52483a30dd6) (w 0x11c01f8057119a 0x3c0e21f8db09dff 0x38fc47488f10746 0x4fc0d981d312a6))) (q (q (w 0x22aa77fcdaf1dfe 0x3c0c4784ecd9d9a 0xe8c39e870f11d2 0xcec50681531c7e) (w 0x169c6d78d891dfe 0x112c1b88d2d0aaa 0xe8c4764eff9b72 0x254c1f88f0591de)) (q (w 0x3c3e2a3887b038a 0x28dc3f78f03102d 0x15c02e809507b2 0x3c0e77d82b7007e) (w 0x2334405857b13e5 0x357473a8a109e23 0x250443e897709a2 0x13474e84d29ceb)))))) (q (q (q (q (q (w 0x9f43b587e30c9e 0x3c4e04b80b70ef2 0x39d4789887303e5 0x147420884350076) (w 0x17842f184990af6 0x15c09f81b318de 0xdec3758f11003e 0xed41d98a371bf2)) (q (w 0x48c7788f030746 0x347a73ac71b066e 0x36c45ae81c30932 0x71466586af0d6a) (w 0x21a445d843f0caa 0x347e45788b51166 0x15fc39c86af0fc1 0x31bc43e8d050f06))) (q (q (w 0x41c69e4f138932 0x30dc3f3878d09a6 0xed41d98f130f06 0x25c2f1849907e2) (w 0x24b40d9809518de 0x48c00980bf17c6 0x39d4083cef106b6 0x332a73acd1f056e)) (q (w 0x23c45ec84d11a7e 0x31bc2f1849911d2 0x7142bf83ab0766 0x39d475989bd1d82) (w 0x3bfc78785551de2 0x362269fc3711b72 0x355c4c34d899b5e 0x85c37487bd14b6)))) (q (q (q (w 0xecc244837b0102 0x3b041f88c370746 0x220c0e281c307ee 0x251c77683371b12) (w 0x2304497895d12de 0x34fe1b88db91a7e 0x1c1c2a086f905dd 0x254c74a83ee9ceb)) (q (w 0xc741d5870f0712 0x2ea45cc4e95805a 0x155445d89231b12 0x16b46dc844b1cea) (w 0x362669f85b5097e 0x3a42f285871659 0x1b842fa83491842 0x1cdc1bb824d0c72))) (q (q (w 0x35741f883a30766 0x250443e8655038a 0x3c3c4bc88bb1246 0x36242da85b1097e) (w 0x34fe1b88db91a7e 0xadc5278daf141d 0x34145518a009b13 0x3b04551c3b30152)) (q (w 0xfdc1f885e30932 0x362443d81c50afe 0x247c2da8c3511de 0x15444b4896f129a) (w 0xdc46dc8d3f0a96 0x574008824a9a7f 0x1a7434686d30da2 0x3ba439681810d3e))))) (q (q (q (q (w 0x23c2369c5a70e36 0x362636d870f0a5a 0xeac4748d3d11e1 0x36267768d890e7a) (w 0x16d445d89231751 0x2e666c48b99097e 0x3b041f883b31e25 0x250443e81c50386)) (q (w 0x178c24c88929b13 0x7141da86af07ee 0x3b9c39e87391b2e 0x14c436d84ed097a) (w 0x224e7788d890a5a 0x1ef407481a505f9 0x30dc0408349068e 0xfc40e186e30766))) (q (q (w 0x35741fb852d1d82 0x251c4bc8883038a 0x224c460892f12ba 0x205c2fb8bb88f7b) (w 0x9cc126825d0c72 0x224e4918489042e 0xbec5918a931139 0x1cdc4498c37012e)) (q (w 0x2c4417b83f10746 0x21f432a81c51aba 0x16d44bc88bb1282 0x1c6c36987bd097e) (w 0x1b4e2aa8b990706 0x207c53680371579 0x9f413d8a7106ea 0xcdc1d1866b158e)))) (q (q (q (w 0x30d436d88ef0e7a 0x15444b485b50a5a 0x44c09c813b0da6 0x3d40208117021e) (w 0x1b4e1b88db91a7e 0x3c3c73a85ad1a59 0x36bc5278e3e957b 0xf6441f80949647)) (q (w 0x2ee66d782b71646 0x178c1fb80a9186d 0x15c09f81b318de 0xe8c51b8df91e22) (w 0x10fc4a44d2d9e06 0x3afc3c68d2c9a7f 0x48c68f81071d82 0x1ef44c682b706b6))) (q (q (w 0x25ea5dcceaf1772 0x39d65dc8d2d8b6a 0x36e42258abd0aaa 0x25c255ec6d306e2) (w 0x34fc2984eff8aa2 0x34b4781c98d12f6 0x2af407a81171a5b 0xdc46dc86d31dfe)) (q (w 0x2c8c1ec809486e3 0x252369cdaf056e 0xadc47683d91b5e 0x2af638383371b46) (w 0x22de4378585116d 0x322c38788e3157a 0x152c22587070e7a 0x74c04a4abd9b72))))))) (q (q (q (q (q (q (w 0x322e02b8ee49647 0x161407581c30825 0x1ce43578c8b10de 0x1c3c62283bd1036) (w 0xdec47182610676 0xe8c4768df906ee 0x152c5248901157a 0x36e448789030e0e)) (q (w 0x137c34b86d68827 0x2b1c04a89d50496 0xadc3358c8b149e 0x1cfc47186ad1222) (w 0x275603188291856 0xddc13088291dc9 0x155403189d50746 0x22b428084131212))) (q (q (w 0x9346a449d586e2 0x10fc61583a306ee 0x242448088e30caa 0x241c2a385510da6) (w 0x20a46dc890f13aa 0x104c48349d586e2 0x2dfc48444138a8e 0x1cf46b5863a957b)) (q (w 0x352629586db0dbe 0x15444808655087e 0x104c4848abd120e 0x36e448789d510de) (w 0x2422209c371115a 0x34f448049d59562 0x24244ea89070aa2 0x243c20980f5022e)))) (q (q (q (w 0x22da209c3711b72 0x150437c84e505de 0x151c2a589070896 0x16d44848707022e) (w 0xdc445684130b5a 0xcbc17743719b72 0xdc663a837085df 0xd64116823d102d)) (q (w 0x8b411e881e8827 0x39fc47648b786b2 0x4fc0d9895311e6 0x2924719801d00ae) (w 0x27562a5844b0e0e 0x27241c381fb1ce1 0xeac18e89b70712 0x5b436988f30e1e))) (q (q (w 0x140441c89270246 0x1d6c3d48254957b 0xc7c6cb863b1a7b 0xd1c07486dd0dc2) (w 0xdda6b5cd5d069e 0x346e1d187371a36 0x353c738c1f917e1 0x125c0188b2d0c76)) (q (w 0x4fc023846108be 0xfc41f781b30382 0x16ec2df8d6b1a36 0x2af443f8d5d1a92) (w 0x250c2aa8655087e 0x25d4493895506b6 0x2c8e6d78b229dcb 0x93432786af0c71))))) (q (q (q (q (w 0x85c1bb827d0fb6 0xbdc01886e1152a 0xd3c63685810746 0xfc41fb8a410692) (w 0x2c8c43f80eb169e 0x6cc4a988f3056e 0x18c4b5813f09ce 0x249c4aa8ee50aa2)) (q (w 0x26044ea89751072 0x3b964eb827293ab 0x1b7c31d824d158e 0x195421f852f0dc6) (w 0x25d445e88391286 0x25fc2f78d4e9dff 0xbdc0528d950f32 0x3c3e4aa83f107de))) (q (q (w 0x34f2788cac71b29 0x1b9431c831f0642 0x1cd4788897f0bde 0x7c78783b30e6e) (w 0x3c3e0b68839124e 0xfbc05282f90f31 0x8341cc4f1587e2 0x3c6656382729e2f)) (q (w 0xe8c57686e71e2e 0x9745d8889f1e2a 0xd6c0918f0f003a 0x5b4485883912aa) (w 0x3c4400e4f0f866e 0x193c328897f14c6 0x3b0a78bcf0f1072 0x1c3c1d589531b2e)))) (q (q (q (w 0x48c0b68f1711e6 0x5ca761c90b12aa 0x3b140a883f70136 0x365c3af8bf10f2a) (w 0x290436e831f0062 0x35744e48349069e 0x16fc761887f01d6 0x25ac2738ab10b76)) (q (w 0x4ec4ba8eff0aa2 0x3d408b810f0226 0x36e44c088bd13aa 0xdc4485892712aa) (w 0x8b411e801c8137 0x26e63a809a86e3 0x25b24eac26104e5 0x39941f242338466))) (q (q (w 0x3bd445c4a418342 0x38fa732c8bb1166 0x23c0d98ec39cfe 0x200402b8c8b027e) (w 0x29244208e331b5e 0x15944438707022e 0xd52719c985118a 0x16b46de8eff9b1e)) (q (w 0xcbc177888713ea 0x152c4b9844b1c66 0x3b0a177c9850a8e 0x36bc09f81b303a6) (w 0xcc26f8a6c9c67 0x9ec13e836f06da 0xce0898063158e 0x29ca1b6c8410cd6)))))) (q (q (q (q (q (w 0x2bb41d183ef05ee 0x38cc087836d1002 0x9ea1b6c91300c6 0x2104539c66b158e) (w 0x38cc089836d06ea 0x155444380631226 0xbbc22685010aca 0x26c48989851b72)) (q (w 0x3c40fc863a86db 0x3042974ec3965a 0xc47618f1789de 0x11844db89c9092e) (w 0x1b4c02388fb08be 0x24dc091816d1c66 0x1b4e21f884112ca 0x14bc07485b7157d))) (q (q (w 0x1b7c2fb83490a56 0xddc126863b0dc2 0x7146ae83f10746 0xd6c09186d3110e) (w 0x10fc5ae8655126e 0x275c4208f188da7 0x1b8c36f863b049a 0x3d4089813b0a5e)) (q (w 0x15444a5843f0caa 0x252c369898f12e6 0x263c1b689730aa2 0x26146dc82ef12fa) (w 0x231209dc09b1226 0x26c09d82ef98ea 0x4ee74a89c88137 0x4ea1b6cca914c9)))) (q (q (q (w 0x4ee47a892b12b2 0x2afe37c8d6d1609 0x178a63bc5b118ed 0x2a42f14db99e0e) (w 0x12644ca8aa29d2b 0xfdc76083f10bc6 0x182a551c1c50b6a 0x2fcc3964ec38942)) (q (w 0x16d42964f078b4e 0x50c0588a329e33 0x3c6e3838117028a 0x2a7c0078051102d) (w 0x3b6405880949e3b 0x2c619b81450286 0x11b26b6c0591ad9 0x112a78fc42b0cca))) (q (q (w 0x2d4478d81451ada 0x3baa6b6c707022e 0x3c7472e4eeb82aa 0x3c7619b8f1b153e) (w 0x2a7a2bac5750735 0x21dc5d44f21812e 0x3c8e434886d10e2 0x23ba792c78f1d7d)) (q (w 0x2e8c5844f278756 0x3ba445f4ba389ce 0x143428584170af6 0x3cae4de8f229e53) (w 0x3c1a77ccef912dd 0x164c6524f078d3e 0x2d4608b8b50994b 0x352226fc4df08e9))))) (q (q (q (q (w 0x3b9c68542318462 0x43c6384d4990f6 0x29c413e81470482 0x254563805d03be) (w 0x371438d8da3153a 0x23c2796c667066e 0x3cbe4a889231752 0x30d44468edb1731)) (q (w 0x3cbc2da8ccb0982 0x3cce61a88e89e63 0x2f62798cf2f1e62 0x3bb47978f31186a) (w 0x3cb47668f2f0b6a 0x112c5a8835b0246 0x15c21c4f2d8136 0x199c5348aeb175a))) (q (q (w 0x3cb47838f318476 0x10fc1184f2d8136 0x16d479bc6551e6b 0x25dc4c389451e73) (w 0x26c2258b511e5a 0x3cee08781449e5b 0x2346fc893d07c9 0x3cf602080430116)) (q (w 0x298c5218d6f1e21 0x3c460318f3b0cd2 0x2526bfc0f51afd 0x371438d8a9d00be) (w 0x2ea447a8f3f866e 0x3c4445f89591256 0x3cb679e809b1e5a 0x3d41bd89bf1a91)))) (q (q (q (w 0x3c9a4dfc5b50f7a 0xcdc7598f2b0aca 0x3b8c77c8e65137e 0x43c4498c36937f) (w 0x29b41bd809700ba 0x362419b83a30e6e 0xbdc5d488f107e2 0x195458881c51aba)) (q (w 0x25e44a8892310fa 0x3b9a732c8bb1282 0xdec1d18db1137a 0x3c9e2da87bd01ea) (w 0xeac5054f41866e 0xcec19c8f2b1d12 0x26fc7a08f270df2 0x16d468f88c0937f))) (q (q (w 0x3d044df8e969a3f 0x26c2258b511cca 0x45c50449bf9e7a 0x3a5e04d8d6c9413) (w 0x43c0a380b91465 0x11cc2178a43198e 0x18c3348a6308ea 0x220455189769e4f)) (q (w 0x3d0e4c389591256 0x26fc74b844d1e4e 0x26fe79e809b1e5a 0x397604a805d1cb9) (w 0xcdc6e2871b153a 0x23a45ec8f349e4f 0x3cbc2da8c351dda 0x16d41184bd99e4e)))))))))) (q (q (q (q (w 0x22cc45d8651087e 0x2f665ec8eed9182 0x2c664bc8b191139 0x2f62793c4e50a31) (w 0x26c2258b511e7a 0xeac0964bd9937e 0x39947a08eb31e56 0x112c5a88eed17b2)) (q (w 0x2f664df8f3d0136 0x2540ef8d7f028d 0xcdc6e2871b153a 0x18c79d89691e5e) (w 0x399607a81449aff 0x3cfc795c8ef1562 0x18c6bf85b5186a 0x3d464588189aff))) (q (q (w 0x3b44558825d04c2 0x35fc45d88b90b6a 0x185a6bfc0631e76 0x193c3418e6d0822) (w 0xbcc10b824b0d02 0x6c6f28a3505d6 0x31c41308dc514da 0x109404a86f909ee)) (q (w 0x14645f98a79085a 0x3c1c02f8d6f0292 0x35b46bf85a71cda 0x182479e809b1e76) (w 0xbae5ec8063137e 0x290649e8a4106ed 0x3be42f786510c75 0x26fc5048b51087a)))) (q (q (w 0x18c0a38a41049a 0xbac08b809b17b2 0x35fe0d98e7e9413 0x3d46f2c14706f6) (w 0x21ec7918ab1066e 0x8c477884bd1546 0x3b8c2da8ef90ca2 0x18e439b8f129cff)) (q (w 0xde4536824d012e 0xfc46a783370746 0x2ea40e28b1111e2 0x3bc44a8887d1d82) (w 0x1da3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1823994135250616324),(7,102815948365981),(8,128657491853445),(11,120409074008211),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(25,4990047227432367511269736604287109),(26,8412688192243150422153),(47,972888030967963793),(50,900803498022609028),(54,22838394147670992534588661047346903572227323732101),(64,1824000733125787664),(68,1139539363417579677),(72,968378385771675801),(73,9076622340864584392851),(74,95668115996806),(77,9371954915070881226905),(88,619035308536855856595864830086),(89,74357461333496025029214354),(90,127557375934609),(104,382836206641291283),(105,7010587004609114628248),(120,207993875130472238561800372228),(131,19549959683226090119129963387257410827475846152257),(143,963857191877664914),(144,1004420376862843026),(150,837725059920863261),(157,564556877650668893626264100901),(171,75566055071195379098968221),(210,119988322805685196995837956),(212,1004422576154566802),(213,1107986125593821343),(216,67102393593621030745907350),(225,436900845800628241),(231,200569862779104514964201898008),(232,119687198065345722786709520),(255,549484237871685667),(263,128654404575399),(264,9224480046622017118371),(265,139103590695093),(280,55313042188794999373226054),(281,564565343267604906635267153985),(290,125906229543085),(293,70126110063690805182267524),(308,1035927981531652258),(326,737829794609565677363315097612),(328,436884901942714397),(336,959382729979379844),(347,102816619552918),(348,486445391383437348),(349,1144042962843959422),(350,118780356360881986638880772),(354,71335257271255916770336908),(355,609131789255712062669834403863),(371,131407210209416),(373,23204159871771766849128340875096624495439809093697),(374,131403183644834),(375,139650258681908),(384,74357461171357093333246086),(387,106115624181920),(391,5131979528816109102188844903768150),(395,106114751643782),(406,122103647846613067556470802),(438,61662116684358909976248454),(440,1008905833407463520),(443,104465886920854),(447,250093812170447533426222448644),(454,549471592951078938),(455,38387896044061079367925786),(459,104466155389082),(462,1805986334616305680),(476,32439284260889),(482,193137991266184148706750873616),(484,311984466277949306299178270736),(486,869297544165146778),(489,869299743725060230),(497,1148522920622030982),(511,89070240825411),(516,887298196832829572),(517,109412279795844),(518,950348591616016516),(519,1022406185653944452),(521,117659892072534),(524,414377900465790981),(528,11953868503918762827780),(529,11953940561512800755716),(539,1026937276964864197),(540,954875284611965060),(541,1026932878649892996),(544,179226167279687),(545,179227241021511),(546,179227241136199),(548,14362935495),(549,15436677319),(550,15436792007),(575,14942340130748496445506),(576,139104060407995),(577,923326993851793540),(580,1787965339506868253),(581,572010484829167638),(582,986377388634980484),(583,1058434982672908420),(585,128657491853447),(588,53332622811168),(594,663550369827195340507324743684),(597,9298167940976811344069),(601,6346400623618463760516),(603,71334482607099957166186636),(604,139104999022685),(609,990887036314665093),(610,1582191371074101901519837234069508),(611,463922444504809545),(612,19949194683203774027284484),(617,1513254010118275088),(618,1513262256791060496),(623,8560262138234951311496),(625,1008921229187940496),(633,14942268070955837972498),(642,3837377681477190885412),(647,172883715272957970601425180759861584084996),(668,999917878962077846),(671,127558718357677),(690,53332018634781),(695,9076793500193768792262),(696,5071211538142560840257239671783586),(698,628949106085844857721984532634),(703,572010485097168925),(720,9335047913369357680668),(736,12913153249393756520478),(737,12913288357382577635358),(744,1008928926708973726),(745,1144037465621479582),(746,1144037465621446814),(765,14499618279578013556770),(771,391847256133115929),(773,25390246441303525124358148),(803,1071984270166769830),(805,34088551882774),(809,486445391383535689),(813,1040457422434017446),(824,1148553157460549782),(830,1067482317055287474),(831,126456052408487),(845,130307496640556),(849,9335119980317432512564),(851,8560320691627646886052),(859,1648378493627318318),(860,1648386740300103726),(861,129208119943341),(867,77078097838972648086167718),(873,2832443752330503358749378549518999708594872373),(874,15089733919009159716885),(916,1144053410419114110),(939,30225580658762185879732228),(940,14352044320389790793794),(941,1769950939722170372),(942,222849155601905811259270512644),(943,1787965338231652356),(944,1805979736741134340),(945,14794766178158820032578),(946,1783468336479453200),(947,1842008533760098308),(948,139105000063069),(951,3252489),(952,3350793),(954,3219725),(956,1751943139087859728),(957,1765453937969971216),(958,14757800630218742456338),(959,1148548761762881719),(960,15052948535398095282194),(961,1842015131635269648),(962,797232802361991302),(963,3219733),(966,3252503),(968,3350807),(969,3219739),(972,237708063293524588113074257936),(973,67624126308390),(976,3252517),(977,3285285),(979,3350821),(981,3252519),(982,3285287),(984,3350823),(985,3219755),(987,262463237301822896466661883908),(990,38219645809701935935446107450025451542),(991,3350833),(992,14647120165776485146642),(994,311984466314865314643757482000),(995,89070240825423),(997,3252549),(999,3252551),(1000,3285319),(1001,2679079),(1003,8560248627436069265541),(1004,33551602663466231138893870),(1005,14610298737421724516418),(1006,16979574880),(1007,3187055),(1008,15053020595190753755202),(1012,3219805),(1013,14499618272979467206722),(1014,572010483352526877),(1015,900808995714924616),(1017,774708206148550700),(1020,1010192623511919282263966466076),(1024,1144003375592931454),(1026,1026909785281298532),(1029,729668911339962396),(1032,1035916984536039526),(1035,963859390498111574),(1036,810737003167514676),(1037,864780198695960640),(1039,954852191243370580),(1040,819744202422255670),(1043,968391031162069145),(1046,9076870067985174937766),(1049,3579051192005664382998),(1050,729666712316706840),(1064,138549337931908),(1067,2693544428269966901268),(1081,1126002723126517919),(1084,1139539363417989148),(1097,36265895805125209998207852711148973614023781359634),(1100,104465885880343),(1112,1139532766214004890),(1115,116560380444756),(1126,8117526748223073468548),(1129,1026932878649893029),(1139,7859218299540953260168),(1142,968378386040152217),(1151,8117526761969183408260),(1154,3726625153942532038681),(1163,1053962173800874068),(1164,42207978913407579235229093628992741542),(1165,65894279507321682803384404),(1166,8080516166485946712196),(1168,120960574849203),(1170,138003206545613),(1172,247725469846380563),(1174,959369535638675603),(1176,2150158270771006118245676060352542),(1178,135802438246554),(1180,549497985189953586),(1182,1107988324952621206),(1191,69823362154000124820070464),(1193,69823350923296),(1195,1139548159442976812),(1197,1135035763789561884),(1199,995395578844594204),(1201,1135036311263821868),(1203,8449514117596844277894),(1225,8449599696438547857609),(1226,436899197472735261),(1227,423386197889835030),(1228,436896996973273119),(1229,139105066270805),(1230,391858252256043033),(1231,52594619603403980974112900),(1232,127005875372168),(1233,900819442350571592),(1234,837765198806908986),(1235,12148162733),(1236,2877912777172151681040),(1237,11878801470),(1238,262470492037476332791580999684),(1239,30240126828564),(1240,139105067114622),(1241,3691421716),(1242,1044926384022028337),(1243,3959857188),(1244,9408740302525538148403),(1245,193138595101796557928137883652),(1246,53330676531229),(1247,23204159871771766849128340875096606466745836511297),(1248,9224480046622621188243),(1249,8707655931444088512657),(1250,15369412786),(1251,53330676531225),(1252,3959857172),(1253,127554490146961),(1254,1044961022799421613),(1255,905320293131681831),(1256,1107991623756079127),(1257,55528894382125),(1258,824255500577439880),(1259,11073396786),(1260,128106527227976),(1261,3763523139640452431888),(1262,4058752127205888016406),(1263,23576710020813959689478148),(1264,1013405584475758726),(1265,12550840484),(1266,9076798002144061595846),(1267,1139548160517644445),(1268,9076798002144061595798),(1269,572010485164728352),(1270,1108016365720871078),(1271,1107986125593821247),(1272,9335160511064274591922),(1273,436900847075991581),(1274,436900846606229533),(1275,1482899),(1276,9076770979996407218326),(1277,69823350890544),(1278,1013428677710069917),(1279,8560320693827207323812),(1280,262470492037476332792386404368),(1281,572024229194063927),(1282,2023605),(1283,1004422574141300882),(1284,23204159871771766849185288837097630168234498728001),(1285,837758600931737658),(1286,959364587500781715),(1287,954858789118541908),(1288,56631627382820),(1289,900810641894866996),(1290,8560302678878136615048),(1291,1139540462862246052),(1292,436895897662758932),(1293,8449514106052710547592),(1294,11878793260),(1295,869294245496012936),(1296,27204003916433218269806615),(1297,67707963330589116440182935),(1298,47834460618772),(1299,124809067012292),(1300,120960977666261),(1301,1482915),(1302,1062978720045375689),(1303,1044941228704391304),(1304,106115154436246),(1305,9076622340864248823952),(1306,105015240040582),(1307,104465886896278),(1308,1139515171880214682),(1309,869299743993495686),(1310,12282405028),(1311,34088551882790),(1312,5152341173533782967171392526844054),(1313,574469467638996418572978274436),(1314,1139515171880190106),(1315,1044925282630762540),(1316,135252212474006),(1317,8560320698775009566884),(1318,3837377684774920298501),(1319,842273746303819926),(1320,8523368657784919367830),(1321,128105184821300),(1322,1044962119425228936),(1323,1148518522240098454),(1324,127555496943752),(1325,139103590695076),(1326,1004400035360940166),(1327,1139538264443338925),(1328,9335092958719265833160),(1329,1044961019913592968),(1330,75564763609927145485369478),(1331,8191345281056015605917),(1332,15369347208),(1333,127555094233224),(1334,74355948493304302486552710),(1335,1107991623756079254),(1336,127555161317512),(1337,905314795170889862),(1338,454914145604149268),(1339,463926292795432998),(1340,124809335472341),(1341,97318390186118),(1342,130306423800013),(1343,572024229395619902),(1344,9298113829601494147092),(1345,16845856894),(1346,1139529467410686109),(1347,54429986775078),(1348,35736275525641),(1349,1139541010738348096),(1350,1148522920890466438),(1351,12550840493),(1352,1049449226981654592),(1353,1126002723462176941),(1354,1787965339506991108),(1355,8523395679382683590806),(1356,968378385771675798),(1357,1044940128723001480),(1358,9224214310602354712733),(1359,75564763632451740893315206),(1360,9076770979992178516051),(1361,314467903397401872878243684381),(1362,788225053687054472),(1363,69822948237334),(1364,69825297104947),(1365,571991241496346666),(1366,46733808017428),(1367,468414498119122961),(1368,51682885672982),(1369,139653010940059),(1370,499958389490360388),(1371,35738288791561),(1372,70126220906306276448059542),(1373,32439150084116),(1374,37222704488356732609355249585219969077),(1375,7969961814379738636420),(1376,17115575208504905251150354186911219716),(1377,59380540940324),(1378,129208187396292),(1379,11879563398),(1380,990912329042010308),(1381,10805059646),(1382,9076811514592278274246),(1383,1044961022799683717),(1384,139102919499972),(1385,8449599696438547857613),(1386,9335110950025413558412),(1387,1108012517295579315),(1388,46732801245209),(1389,9076838541684915880082),(1390,9076766458802244731033),(1391,1724168240718031729039991730528277),(1392,986391134744920196),(1393,83015275585556),(1394,8560320698774203957381),(1395,128655344099495),(1396,9261256435132012273865),(1397,112711553024157),(1398,135252682399907),(1399,6494001601654664929431),(1400,10805059632),(1401,454911396825079828),(1402,1031445275377049801),(1403,46733204037661),(1404,3837377677627759034388),(1405,3726679198787327926301),(1406,382851052867067929),(1407,129757876101284),(1408,436884899660742676),(1409,3579096243393221804052),(1410,7969961829224420925593),(1411,486445941273698372),(1412,50583374045252),(1413,35738288889881),(1414,118209782268051),(1415,50583374045204),(1416,53330676416541),(1417,292766415063498790),(1418,9334975835989278490781),(1419,24483625881584896663863312),(1420,69521130608979392250544181),(1421,55529297059885),(1422,495453140528439366),(1423,391847256133091353),(1424,50583239565332),(1425,6420192103512862277766),(1426,8191322751510859112615),(1427,1582191373794443236556237485244420),(1428,3691421732),(1429,67626139820052),(1430,31133492715770148257153028),(1431,70126220906306276448305305),(1432,16577372324),(1433,4460688068078809726915169061851819083729092626),(1434,1130507972357013670),(1435,382835107532316680),(1436,55529028624429),(1437,8707921676260649337003),(1438,3837359656632313847816),(1439,13490241681),(1440,120960709206217),(1441,29140413816857),(1442,1139529467276443805),(1443,1139528917520556189),(1444,30240126844950),(1445,139104999932013),(1446,8265132254051312369816),(1447,50583239565341),(1448,628947897159993720095179727001),(1449,247711724743057416),(1450,1044945626281066649),(1451,713079154663467799570886598672),(1452,1751936541212688388),(1453,990887036314656913),(1454,53332421566534),(1455,8560149538347186053256),(1456,1044945626281066641),(1457,9224480051571094864050),(1458,127006143783075),(1459,842269898952695948),(1460,1062977070778040453),(1461,74355837812839861101658246),(1462,50583239565337),(1463,9076798002144061571095),(1464,125909249663177),(1465,47834460635158),(1466,67626139820100),(1467,1126004372998119578),(1468,1062978720246833316),(1469,129208187396260),(1470,15772459172),(1471,436896998315434013),(1472,7674638256168789745804),(1473,463918596079820822),(1474,7969961814378463568008),(1475,1107989974220161199),(1476,129757741613220),(1477,9076798002144061104275),(1478,1062944631225032837),(1479,8560262142083443769353),(1480,46732935602205),(1481,5756068744873541599253),(1482,1044931882184147077),(1483,56523702313132271911280787),(1484,345765104640341945218076883570137789636630),(1485,3984965149813551734804),(1486,8523395679932774949014),(1487,8191322758108935512214),(1488,9076838540037124382759),(1489,3579091739247999885385),(1490,314468810017979606455774724112),(1491,7969714099899706302514),(1492,38386973792431835131109429),(1493,619035913110464153746670846098),(1494,1044961020786090148),(1495,414377898519330841),(1496,842273747243393177),(1497,1058450378587521197),(1498,1058450378587562157),(1499,8191327264457341984921),(1500,23021215664976652820015472024667335870428603990081),(1501,64986884071755370049175686),(1502,8080475632439965982867),(1503,1482885),(1504,1126004372998037667),(1505,864793387331919892),(1506,9076766462650871070867),(1507,486445941139071012),(1508,8449410519962276364451),(1509,9408965512754617630815),(1510,46733204037657),(1511,1112518865702125732),(1512,212945635287622766860785827844),(1513,1256547180077105168),(1514,423386199433338905),(1515,8781695141208057897161),(1516,23204159871771766849148150635919068759987525001281),(1517,495453140528439334),(1518,67103352950441143751065734),(1519,8191345281055680061597),(1520,8043699254927503499411),(1521,7859155249146639884435),(1522,8523368640188907585670),(1523,619044377214654560521313239220),(1524,486445941139087405),(1525,70730573135648049870733469),(1526,3286111874179291240596150509764612),(1527,1580806353247780880),(1528,554626153516774707917492453380),(1529,138003475005653),(1530,6494033130150792765585),(1531,70126147164364328548991108),(1532,9076838541684244783250),(1533,1053962173263855674),(1534,1139548708125474840),(1535,609138438938069845619039060134),(1536,1053962173263740972),(1537,274842637694676699215653126148),(1538,1135006623913361540),(1539,33551602663459632055566352),(1540,46732801359897),(1541,10404391516031340994578),(1542,1053962173263904832),(1543,1053962173263806516),(1544,50583239294995),(1545,15906586797),(1546,1139541013557887020),(1547,314468810091802611547631894544),(1548,9224362949183414984863),(1549,463926291855884326),(1550,218259903807559),(1551,3763460089245669244944),(1552,314468810091802614296880889902),(1553,123314344747336099095494722),(1554,2150175606465360032561455102574596),(1555,67707741924607740829220918),(1556,8560320698774204096645),(1557,572010484828979259),(1558,32039744327098153717481476),(1559,1053962173263822902),(1560,1008892082800304153),(1561,83014805782536),(1562,572010484829003835),(1563,14610393306415957008400),(1564,688333048816540436867087261714),(1565,4990047236500343923828957760905298),(1566,571992890763616281),(1567,139103993372892),(1568,75318694191124),(1569,1582191373189980376295116338569232),(1570,69825498406943),(1571,53332421550100),(1572,38385682434769485375578149),(1573,69825297129531),(1574,9076843046387409870887),(1575,8187830322),(1576,8523825231),(1577,69827175915551),(1578,212945636025510547506212257796),(1579,25692736069540179337207812),(1580,688333048816540419273290604562),(1581,32040076422538524711157780),(1582,427877700808679444),(1583,1139548160047939757),(1584,16979329103),(1585,35738087579673),(1586,5704802324),(1587,1328598176239861764),(1588,237713202667162534831567568912),(1589,17614218285756137150674033357957070868),(1590,46734747738132),(1591,6510207008),(1592,75566940325728392431321220),(1593,46734680629268),(1594,1499317),(1595,572010485097603104),(1596,549473243359518746),(1597,283744370790965268),(1598,1148542164492017842),(1599,14462819353826146312208),(1600,53330676416537),(1601,1107989974220161047),(1602,866596112242180292797012377630),(1603,1139541012483932224),(1604,1139548708125802560),(1605,6420174086915128082565),(1606,138554170360012),(1607,7231902889800170152069),(1608,15053110669932885622814),(1609,119686534126683053747322905),(1610,436884899660742664),(1611,6174711875),(1612,819754649997312054),(1613,6510313551),(1614,13466600604851732316226),(1615,572024230267805751),(1616,4686022466316049661978),(1617,13221929093),(1618,9335106465120168443968),(1619,1071983718397567139),(1620,16845996219),(1621,468430991665971238),(1622,486447590608248900),(1623,53332488216599),(1624,46733807747091),(1625,127008962420909),(1626,572010484828954679),(1627,549500184615862322),(1628,3984965149814021595204),(1629,572024230268117079),(1630,572024229194113079),(1631,8560320693277451428004),(1632,1769950941131726852),(1633,1764762774112797123438590556241924),(1634,980480551153514194351503556624),(1635,887309743919513732),(1636,1058448727910678691),(1637,38387453524891685003911241),(1638,15504023725),(1639,1107986125795147926),(1640,69826370846771),(1641,8560302670631463493768),(1642,12064648055249806393410),(1643,21103725760616665366375855197088481352),(1644,571992890495377430),(1645,138550948388987),(1646,1126004372997906579),(1647,76171550863545237931008132),(1648,454892702778163205),(1649,118757524570145),(1650,53330676531231),(1651,53330676473887),(1652,959382182841319577),(1653,1876149),(1654,65289927305007552445276183),(1655,1108012517295702182),(1656,837769047567384634),(1657,436865108451442708),(1658,4058752127208774099017),(1659,46732935602201),(1660,1139538264442830917),(1661,423386197889835033),(1662,972894631594893445),(1663,1139531116745236690),(1664,9335160516013486391474),(1665,4058752127208035762198),(1666,314473947325474125028840947728),(1667,990910679707459780),(1668,572008833883758630),(1669,572010484829167686),(1670,193141617416327579002919297028),(1671,954846687443263509),(1672,9335115478367811109028),(1673,887268507200036962),(1674,972861641278627863),(1675,21103076621985871993782852259074424848),(1676,10256632915856673923093),(1677,453131393782626154921828335679),(1678,127556570628229),(1679,38219645809701935935446107449555689524),(1680,2576128490155799620174094575067152),(1681,65289410742128095838478472),(1682,486445941139087396),(1683,1582191373189980326751671811178500),(1684,1787965339506868249),(1685,262472608284899501994368417808),(1686,76170813101875824343916566),(1687,53330676391953),(1688,2150175605558407404426254113759280),(1689,58337164622344032837402711),(1690,609136625549358428167913005109),(1691,14499523684190199685141),(1692,47833453846550),(1693,99517815881786),(1694,19949268479188367631859716),(1695,1135017064173068359),(1696,2150158270771006118231381603663876),(1697,29140413898787),(1698,887266306565939208),(1699,127554490007601),(1700,569516498519114762651045650460),(1701,53332622319625),(1702,262473817026211141840735059986),(1703,468430992672432175),(1704,1108014716520554662),(1705,129208120172745),(1706,139104999809181),(1707,91882088771732427979923472),(1708,119989614136321549866778628),(1709,468429891147571236),(1710,3557007379),(1711,120000387192493731102367773),(1712,454910296507981844),(1713,14610258206123582955552),(1714,1044945626281050265),(1715,1040435979809603750),(1716,127006345191602),(1717,21103604058721125985966601631672074269),(1718,76775276056727937204281497),(1719,118757927362696),(1720,17114284090),(1721,12483280954),(1722,7969817686545936883848),(1723,2555776747748960717204518735167497),(1724,68311208692247067823997091),(1725,127005875265686),(1726,74357719596934553291792550),(1727,12819112001),(1728,1044945626281050257),(1729,7084364974254185283648),(1730,572024229395415071),(1731,970583378695953346030840692752),(1732,35560905755442909386539218588421079105),(1733,3579060193705750372372),(1734,1044962114592628775),(1735,1144013822228578430),(1736,23112749095422258993424383300969251909800462385176),(1737,1044961019443609733),(1738,125907571703941),(1739,572024229798092847),(1740,1108012514208530582),(1741,1031438677367636101),(1742,3837386685926659637270),(1743,9076843046384524746928),(1744,140200014921903),(1745,135252212596871),(1746,8412688192243150422148),(1747,12961311753933235796061965935391670276),(1748,950359038251647110),(1749,720662262378012805),(1750,887305894756647045),(1751,86321931665553),(1752,572010484829044798),(1753,130857454854279),(1754,3837359656632179630088),(1755,990894732896002188),(1756,3579091724402914754577),(1757,436899746289295377),(1758,999917328065290387),(1759,1044962120432017572),(1760,1108016365787996323),(1761,9076798002144061472947),(1762,135252481073327),(1763,32439150026777),(1764,1107991623756079270),(1765,127008962560183),(1766,1112518865903722660),(1767,1031443076219551945),(1768,9224430485583491866778),(1769,12148162693),(1770,463926292661215268),(1771,119687235161515096971542558),(1772,1031449123533430937),(1773,8707908163813036957892),(1774,1062977070777917636),(1775,990912327095394444),(1776,283744370790965256),(1777,138554371776730),(1778,609131788074976341059878060097),(1779,9371972910221762240575),(1780,212949262803023434589264822288),(1781,9335119974269179052086),(1782,986392784549593245),(1783,6899875013320668119180),(1784,1058471821681655972),(1785,6715430085083412971574),(1786,1652863947285708816),(1787,69827176415279),(1788,12752183431),(1789,12953567392),(1790,55528894341140),(1791,486444290798067732),(1792,12953501750),(1793,71335072974976157388144792),(1794,1031445275242553477),(1795,50583239335955),(1796,414377900465627161),(1797,74357424408491479600349384),(1798,1532085),(1799,109960961777736),(1800,69822948237350),(1801,1108004270019068039),(1802,571992890495377446),(1803,12819243073),(1804,35738087776304),(1805,486445391383273517),(1806,90716957892709),(1807,9408947487359112798391),(1808,2109623164542386594285947847835656),(1809,7859218307238138626182),(1810,8634058123378244501636),(1811,3984965149813551734820),(1812,9076798001594171441305),(1813,31435871780660140518457367),(1814,1482925),(1815,1053968221517553861),(1816,123616244075262640916799518),(1817,6752215480241900027969),(1818,119688342051735059693035565),(1819,120960574849205),(1820,1053965472738410592),(1821,1053962173935091798),(1822,70730720768154582065520804),(1823,855784545118765200),(1824,139102919499845),(1825,128657693253660),(1826,139103590645947),(1827,9408947465916823945366),(1828,76473192175779618567659616),(1829,75566940564456010818404535),(1830,9335110973118714773668),(1831,9334975834339407011985),(1832,9335106465118087782454),(1833,1148545463832068262),(1834,140203236311206),(1835,127554489294885),(1836,118757524684933),(1837,609136625549164748650830676101),(1838,7969777153049644703878),(1839,905319193217540233),(1840,972865490711093381),(1841,619044377030187124733630783666),(1842,118757524570135),(1843,9408947463717465038992),(1844,9076843046385531412643),(1845,9335083949869669654692),(1846,1139529467276329117),(1847,1040432129840840838),(1848,4543497449609602906232629869281284),(1849,6420192104062886551686),(1850,2810206990353595314943294924886149398245679169),(1851,7969961809430661243014),(1852,1053962173263577112),(1853,1139528917520195737),(1854,9408830389920846012573),(1855,184100065719910314458685327593640580226681082043179073),(1856,869290396399902854),(1857,42208120937321059761590064915854639254),(1858,1148522371134759059),(1859,9408947493956786774206),(1860,1031443076219551877),(1861,127006345191574),(1862,609136625549371930726565593222),(1863,7969700589106730508421),(1864,1139539363417530501),(1865,76473192162267170082062360),(1866,436900844190040081),(1867,76775276056727385904963737),(1868,7748474781955402154131),(1869,783714856385847430),(1870,3837386685926861209608),(1871,42041460281034626060674244708794433669),(1872,8191345281055881388189),(1873,1139531112986681498),(1874,1134992874514423870),(1875,436900847075991583),(1876,1139523416405287045),(1877,36874635854231387916050469),(1878,139104999932077),(1879,9298122885732976304193),(1880,572010483352559645),(1881,64684394240809448168235036),(1882,1134992874514587701),(1883,119688342168835247946956866),(1884,84022336950295508084260887),(1885,21103563479053288078062407182604320830),(1886,963840145755758654),(1887,10256632928501460303895),(1888,69825498456095),(1889,32946327961800136819097604),(1890,14610172622886114959389),(1891,76472417268394639100190784),(1892,8523301086194496446517),(1893,9298122900026627465238),(1894,64684394348895839225126964),(1895,69823362113436941512613975),(1896,184098603850231732466835746128249470268828837101445173),(1897,40878061194362599411144825803234615348),(1898,74357461319992924406407334),(1899,64079709997110793037971553),(1900,9224214310602354843798),(1901,172880558173908958089307422144174875672599),(1902,35737148063761),(1903,9334908288042517422237),(1904,139104798605485),(1905,7896161325635206914134),(1906,792724803009552434),(1907,8486403079599613861916),(1908,139105000005852),(1909,842260552030036108),(1910,4665484107629741640045719745994804),(1911,21103482312272440646536698535075889168),(1912,117656267792451),(1913,436901396898914366),(1914,4685936918815998386249),(1915,110512731111560),(1916,8486457135993912606817),(1917,689133215487107134),(1918,21103969142102153035277333898054844432),(1919,1144013823100993662),(1920,12706368178167912104417586934063714551171253696217576846393368),(1921,9298194958725075943446),(1922,64987585048016421076328506),(1923,1139529467276140701),(1924,5645379301272529387612),(1925,69521130406317959513022486),(1926,344407298039764132566199158012817408409686),(1927,754961202926998014024095538597495408056891145829503593948002858213406),(1928,8449581673791687434374),(1930,237708063994631475549702422552),(1931,47833453600787),(1932,572010484829143062),(1933,972895729294393497),(1934,41542756331797899221315734104494358614),(1935,8449581680390435315910),(1936,75564763632451740893233169),(1937,56221692142578159430672412),(1938,14757638482486590898199),(1939,120960776314963),(1940,626473224383339051011017179156),(1941,534854176902601775038721613882),(1943,64684394110188565561876533),(1944,8449563658842751082649),(1945,60453153741537363517571137),(1947,6752080344761529720905),(1948,6752080344761731047497),(1949,972878135094829192),(1950,1144049558168723591),(1953,569521334738902055231813328961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc789ca711485 0x41c089866b158e 0x3c8c19b8dc51bca 0x16d411884bd1546) (w 0x17bc0318ef11da2 0x43c71140338ca2 0x132c576837b08de 0xcdc1f885e30746)) (q (w 0x2ea42da81c5025a 0x24bc4ae89791106 0xce22680630066 0xca083c66b09bd) (w 0xbac5048e7f1e7a 0x26c4df8bd900c6 0x11be33584748067 0x71426fc5e30996))) (q (q (w 0xcc45d88690b6a 0x18c1758a09089a 0x205a019c09b17b2 0x1a443338b6914c6) (w 0x3ba42cb85a91c76 0x3b6473942eb92ee 0x1b9c3768a9d028e 0x14c421f893e937f)) (q (w 0x3c045074a099562 0x1bb40918a9d1db2 0x77c0d987070dce 0x28225ecc09b028e) (w 0x3cec17585b51cca 0x1c1c37386e90136 0x3c342da8a089bcb 0xf5c07a810f026e)))) (q (q (q (w 0x1bb454e8095056e 0x17401f87070dce 0x23bc77a88e89c47 0x37947118f2f186a) (w 0x15ec7744de58e0e 0x25e44a385b51746 0x1b9c6f2896f130e 0x18725d1c0330e0e)) (q (w 0x22ea6f2cb690872 0x2e8c46088b31e72 0xcc3758b450e0e 0x298c5214ba38136) (w 0x25b4334869716d2 0x2f6407a80411562 0x26c0318f3b0dd2 0x297c4464e3b8b6a))) (q (q (w 0x23ac55886691db6 0x48c71d88ef11ea 0x30d42da86e906b6 0x298c21788109c77) (w 0x39964c3866908e6 0x19a42398a6312cd 0x1ba471d82ea92cf 0x1bac5a287070dce)) (q (w 0xbae04d80631e76 0xbac4118967117d 0x2e8c0318f3b1cca 0xcc383844d0136) (w 0x2c640208f1c85d7 0x388c20b8f3b17b2 0x26c4a08f2f12d2 0x259e3838eed0dce))))) (q (q (q (q (w 0x10fc4748e2317b1 0x282461a823101ea 0x259e32889670b6a 0x2c4504c03f0289) (w 0x3c2c47b80f5149e 0x259c4ae896f1752 0x3bb4373809b1de2 0x19ac23940b18e0e)) (q (w 0x3cbc1878b190822 0x2c4031844d0136 0xdd4539430f8e0e 0x1bb45ec8a9d0082) (w 0x3cac4b3c0630dce 0x26c18785b5186a 0x26fa187c0b100c6 0x3c2c47b80f5107a))) (q (q (w 0xc3c4ae896f1752 0x2c4031809b1de2 0x259c766430f8e0e 0x2c4383830f1182) (w 0x1bac04d8b4505d6 0x31bc55140b18066 0x352477882eb838a 0x21ea187cee31df2)) (q (w 0x247c4a689679546 0x43c0a381b31b22 0x11cc531842f1dae 0x8cc18780630cd2) (w 0xd6c0918ee31df2 0xcc383844d0136 0x8bc13942338162 0x5140878375102e)))) (q (q (q (w 0x26fe3758e890e0e 0x28dc71f892d102d 0x2541178d78925b 0x43c0898375102e) (w 0x37e44df805d125a 0x23c41f882f70746 0x3a245d481c51622 0x1ba44bb895110fa)) (q (w 0x24b638386eb0dda 0x21d477386550461 0x3bc449685b505d6 0x345c1f842eb8e0e) (w 0x7143de8d5d1d82 0x251c44185b50386 0x48c175895d12f2 0x22ea175c70706b6))) (q (q (w 0xbae38382eb1a3e 0x24b6215866908e5 0x8cc17580631e86 0xcc383844d0136) (w 0x18c49642338162 0x364468a8ab085d7 0x16d404d835b0246 0x2c418780631dc6)) (q (w 0x12f44b380330e0e 0x16d432882311de2 0xcc3838ee31df2 0x1462187c2330162) (w 0x224c6b189678af6 0x15c6d2489385ee 0xddc087889312ef 0x357439b8639049a)))))) (q (q (q (q (q (w 0x17bc49186091b12 0x19441f883a307ee 0x3bda449c87d038a 0x224c031814506ea) (w 0x21f40e283f705ee 0x1bac04d88bb12f2 0x8cc05880330e0e 0x18c0a24893861e)) (q (w 0x2b1c3eb8f12937f 0x43c0898a4f8cd6 0x21d403189bf0082 0x8c425e843f1546) (w 0x355a539c5b50ca2 0x30dc3bc84890f72 0xfdc1f880a90766 0x220c0e285e31d82))) (q (q (w 0x11347788a7312ba 0x18c26f4a738b6a 0x29cc4348d1f038a 0x26c18788930b6a) (w 0x2c40198707089a 0x18c52740338466 0x22fc2b288808163 0x3964205423392da)) (q (w 0x45c5a88b0d1492 0x39ba187c2650e0a 0xcdc5b581ab00ba 0x137e13287051e5e) (w 0x24f472c833b1415 0x14b407a8a4906fa 0x16d47678c350db6 0x137e132870509be)))) (q (q (q (w 0x1c1426f8ed31175 0xbcc72e44df84ca 0x1be441681ab06f2 0x137c2d38b4514f2) (w 0x3cf418782650e0a 0xbce04d80330e0a 0x14b407a8a410285 0xc3c1328ecf0db6)) (q (w 0x137e2da809b0e0a 0xfc4416c33713dd 0x248c4a88ba911e2 0x1c1443e88bb038a) (w 0x181476a489384ca 0xc3c26f8892927b 0x2fe452a44df8136 0x224e13287050cba))) (q (q (w 0x16d429686db1d9d 0xbcc26f803292a3 0x241c2728b448067 0x51407a8ab10a5a) (w 0x16d479b890100c6 0x43c08980b085e7 0x2dfc48380b1937e 0x16d479b89011052)) (q (w 0x113448482f310de 0x22b404d890f1d2e 0xbcc187894e85e7 0x25c2019c09b0066) (w 0x3b2a179c8c31d6a 0x18c0a284df81ea 0x16d44c68f371292 0x331c28d494f92f6))))) (q (q (q (q (w 0x36bc02b8a330df2 0x3aba4f7c1450286 0x5240ef80951b8a 0x2e62520c9ef0226) (w 0x17403180951b8a 0x27bc07a81131482 0x3a5c04d8f3d129e 0x26c0a2494f8066)) (q (w 0x137e0198e9709be 0xadc04a81d30285 0x18c7578d2d01ea 0x26c26f803f00ba) (w 0x3aba26fc0331d2e 0x5241b9817d126a 0x5f63758519028a 0x2e64204822f1991))) (q (q (w 0x39d407a810f06ea 0x15c0318da51c5e 0x146c2ca817d007e 0x253c37584df0a32) (w 0x5f60198e970136 0x178c24c8097162d 0x12f40a481b303e6 0x44c3de8531089e)) (q (w 0xecc1da814501ea 0xdce4bd85b51d4a 0x18c5dc80f51e05 0xbcc4bd85b506e6) (w 0xcc04d8e9702fa 0x396419d885082fb 0x9943828d7b06fa 0xbcc07a895085e7)))) (q (q (q (w 0x26c0be830f12f6 0xce01989110066 0x2ac44a180f5137d 0x1e340e8417d9e6e) (w 0x11841f88ebf014e 0x3d468d8145008e 0x250c32a843f0a5e 0x139c0b6835b0246)) (q (w 0x22f44b5817d0b7e 0x74604d80331216 0x3c3c0d9895311e5 0x5140898f3b0292) (w 0xbce328890b00c6 0x7441798f1112fd 0x25ac273817d0b7e 0x25d44c088bd1072))) (q (q (w 0x5f604d8d6d0066 0x250c1d1805f14d9 0x14bc2df843f1e2a 0x1be427286eb0a5a) (w 0x2af45a2889f01ea 0x2554091817d1e0e 0x260445e890b1072 0x26c6b6897502da)) (q (w 0xbec114405f8066 0xfc431c8c370ca2 0x3b14357825507ee 0x2a543cf87e10f5e) (w 0xc45ac87670012 0x1b8c18f8d970a1a 0x16242c086dd0dc2 0x3ac5a78349069e))))))) (q (q (q (q (q (q (w 0x2b2c0a3417d9aba 0x338c1f841d19a36 0x3d4681873705e7 0x3cdc21f865503a2) (w 0x18ec3578d4083a3 0x125c0188b2d0c6e 0x744023845f08c2 0x10fc79b8d6b0b76)) (q (w 0x7466ae835b0caa 0x11340e880b11285 0x5f44b58d6d12ea 0x249c4aa809b06b6) (w 0x21fc4c0890b1072 0x260c01988bd00be 0xcec00e405f8066 0x5f63828d7b06fa))) (q (q (w 0x7404a893d15d9 0x1740be810f0226 0x994382883900ae 0xfc441688f282fb) (w 0x1c144858ce312a6 0x17c187817d04ca 0xce63a809b0066 0x8b46d484090a35)) (q (w 0x5141aa8dd30082 0x8fc1508da480bf 0x15c01f8355045a 0x3cec02f417d80c6) (w 0x26da0e8c32f02fa 0xbdc1fb42a1842e 0x9844a5866b04f6 0x77c2978095087e)))) (q (q (q (w 0x5246b780f50366 0x139c4c788411c66 0x15944438d6d12fa 0xcc04d8913130a) (w 0x2c8c165839c86e7 0x142c68c81430f1e 0x16dc07a85d909a2 0x10fc2958b7308c2)) (q (w 0x11c031894b0caa 0x35b44be84e706e6 0x26c1ad8123131e 0x1594443884112ca) (w 0x2f92165c033130a 0xb2c04d80331082 0x198410b8dbe86e7 0x160c2be837f0c26))) (q (q (w 0x2bcc58480dd01da 0x33bc4c58657082e 0xdcc031894b0892 0x1c14132830f12fa) (w 0x259449b809b0596 0xcc1778033130a 0xbbe6ea898a8597 0xb2e01982cb12e5)) (q (w 0xdce01681f901e1 0x13bc1a483470c76 0x3d429786e30dbe 0x48c32a843f0da6) (w 0x2c44a54375926e 0x35b44be844d06ea 0x26142808841131e 0x2c60b681d1118a))))) (q (q (q (q (w 0x10441bac2211ab5 0x26447838e6d114e 0x1124677898b0cae 0x9941878ec91296) (w 0x74446280b10e0a 0xcc489809b0596 0x7e43af8d628163 0xd1c31d857b01d2)) (q (w 0x1b8c36f85190692 0x1b4c07a852f09ca 0x35745888501126e 0x71432a83f1087e) (w 0x209c4be81d1118a 0xc3e4c7894b0896 0x35bc0f980b908dd 0x35b422680630292))) (q (q (w 0x2c44438985061e 0xcc489809b0596 0xc6402b8ee48173 0x2bb41bc810f1002) (w 0xbdc1f883a31d16 0x2e4382826507ee 0x26140588887038a 0xb2c0e888c51226)) (q (w 0x3a62019c0330136 0xeac463409b89fa 0x18d439f40b18762 0x1b9439986388173) (w 0x228420b88948597 0xd94060850a861f 0x325c3ad8cc109d6 0xf42b984aa88df)))) (q (q (q (w 0x12ae039818502fe 0x1cfc38584c1180d 0x1cc74f44df997a 0x15042d68cbc8b03) (w 0x326469d840b0e1e 0xccc19a86f90dda 0x1f342c187ea8b13 0x110c385870d1d76)) (q (w 0x3af46858a7f097a 0x1eac12b45d98a42 0x2a1c3ed873b05ba 0x15f436c85f10be6) (w 0x185c28286130946 0x29474a46d3882e 0x1f3619889f08f7b 0x185a416c15d1d45))) (q (q (w 0x24f620e8b090946 0x11bc3c680010211 0x36ec657877b0eca 0x1d843c480ee88df) (w 0x253e0d083e69287 0x26e19f81110135 0x73e2f081cf0bbd 0x1b4a4a8ce451221)) (q (w 0x17c461249bf9422 0xe421d49ef8be6 0x293e38d8eac9483 0x1c6452ace2f0a39) (w 0x29b67748c3f0de2 0x38c2539cb750e75 0x1c6c4794abd8376 0x341435b8cba9597)))))) (q (q (q (q (q (w 0x177c60684cd0cda 0x23f42bd85930b46 0x240c3c188150b6a 0x2c5e2c98e4895e7) (w 0x1a2258cc6ed1b85 0x284420e8b2d993a 0x1be42ba4b4f9586 0x15d65ce8a511566)) (q (w 0x1cec2d686ad17fd 0xd9412686dd1552 0x1cfa5a8c70306d2 0x10625baca3f1742) (w 0x1dec1b28cc10dc6 0x2d4220ccdbb08de 0x2d462238b9d01ea 0xd925ccccdb1979))) (q (q (w 0x2dbe18c86f916de 0x1cec309866f1a99 0x1b841928327178e 0x2af43f04ba18dba) (w 0x177c2f08509092e 0xd8c77482dd0af6 0x1c2436d870b0e1a 0xec439e8aa90e7e)) (q (w 0x2ee63768b6e9747 0x2f1e385873119ad 0x7345ecc2fb07e9 0x3bf43578b4f17cb) (w 0x105c20e8bc70e76 0x17bc32885b11422 0x1cfc2608ba2969f 0x2a44d44ba38762)))) (q (q (q (w 0xb4c668836297f3 0x16e45fc8bff859e 0x25462bd8950980f 0x1cc1238ad50021) (w 0x1c6c62f85970b52 0x5646e88018848f 0x1a3460a4c9d867e 0x1dc2cb8018982b)) (q (w 0xa3c4a7817f0302 0x56466e839f0526 0x1cfa4a7c71b067e 0x335e51f8d0b1b1a) (w 0x270266dc68d181d 0x69c0b349c1867e 0x38541298d0499c7 0x3042677c31b0dca))) (q (q (w 0x13ac0844c1181ba 0x126c5964d1589ce 0x345e121848e965b 0x1e0a68cc5a714d9) (w 0x1adc3ec8815099e 0x178c16e8635099f 0xd8c4cc852b0e7e 0x1b7436d870b0e1a)) (q (w 0x346e2da83b1197a 0x347e302833d13e1 0xe7a696c3330811 0x1cf2671c39919c6) (w 0xb1c3254ced99da 0x35063468e38858f 0x352654a8219068d 0x35ae59080ed057a))))) (q (q (q (q (w 0x160c2ed8d050e79 0xbec3b2877b1ad6 0x3b041f783f105f2 0x2da411788209ad7) (w 0x17fc348866714b6 0x1dea5b4cee91ca2 0x3b4697c75b1a5e 0xd1c1a7831f0642)) (q (w 0x33745b48de70442 0x1c6c6b583a30766 0x21ac5d488c71d82 0x232446888cb0aca) (w 0x35b61168df296d3 0xd526bcc35913ee 0x362611f8a5b0dee 0x2da46c6cd791151))) (q (q (w 0xbfc6f74d918066 0x370e09c8b231b7f 0x1cc56a8e51030a 0x3c4a788210472) (w 0x15944358ba9118e 0x232441288d11196 0x374471688a89ba3 0x36460198d911116)) (q (w 0x2d6c0e98dbf0129 0x1cc56a8e51030a 0x3c4a788210472 0x21ac4458ba9118e) (w 0x2344465856516d2 0x2d6e01988c9104a 0x4440a2806317b9 0x35b41ac4b6989fa)))) (q (q (q (w 0x16b42da88d716d2 0x2c4463870f0e7a 0x36445ad88a91c1a 0xcc46488d5104a) (w 0x2f7611d8dcc96b7 0x11ba4dfc657137d 0x12e612986530972 0x35543308d511801)) (q (w 0x223c25c88a30e06 0x35b6290824d112e 0x16d468580b90bb1 0x2e62aa889d089e) (w 0xe741298a611145 0x30446dd81090f1e 0x3ba42dc857b0b52 0x1c6c70a8cd91746))) (q (q (w 0x225c4488ba9111a 0x2254447856510ce 0x198436486469b23 0x165c5ef872d0a66) (w 0x12e46b688a309f6 0x228418789bf043a 0x223438d8cd91b22 0x219c44b88911752)) (q (w 0x2e4290824d0aca 0x225444783b11c2a 0xec470a80b90a96 0x2e65ad8123111e) (w 0x38541f7824d1369 0x12e61d88b29042e 0xfbc594824d1cad 0x14ce33383b11c2a)))))))) (q (q (q (q (q (q (q (w 0x8843c5892b0eb5 0x336459481090432 0xd240dd80ed01ba 0x26d61d8831b07e2) (w 0x14ce29081230a66 0x1554031866b0971 0x254447145338a66 0x1e3c0848c45195e)) (q (w 0x3b406e82190ec2 0x23f40918349068e 0x105c4df4d6d8a42 0x35b448682211b9b) (w 0x23f4481831b0c96 0x393404f8d449ba3 0x303432a85e50bfe 0x165c2d4825709a2))) (q (q (w 0x1d7c77487af0eca 0x85c10c89510012 0xd9c43780ed01ba 0x35b42b28349068e) (w 0xf0c47e89030636 0xeec471871b0782 0x15f41bf409f9ba2 0x141407680dd0d0e)) (q (w 0x105c4d78e270c26 0x27c48682210cae 0x23f4481854b1202 0x335c31a890e9a8b) (w 0x335e2da8a3f0e7e 0xf044718951039d 0x240c3348cd70776 0x2ac40828b7f1a16)))) (q (q (q (w 0x18d45484dd18b6a 0x16d451f873f19ae 0x110c3428cd49523 0x141c1bf8a110c2a) (w 0xf040e785830afa 0x8841a580ed1522 0x4140818dd1121a 0x16d45bf8d0b1562)) (q (w 0x35142aa8909089e 0x2e4299890311fa 0x2e65ad831b0246 0x30410c821f01e1) (w 0xd2466c89bd1652 0x241c48f889b0762 0x2d6c18d81230172 0x14ce3338d108173))) (q (q (w 0x7341fa8bf90bc9 0x1e3c15e824f073a 0x326c65781090f16 0x3b406e85330af6) (w 0x33641d8831b0696 0x1e8c3c742bd9c2a 0x3b406e81090452 0xaf40fc834919ce)) (q (w 0xc6c30486a50476 0xaf670a8cd90546 0x11143b28ab71679 0x1d6c3e8824f04a2) (w 0x4243c5878f0f1a 0xbf43df8c228f47 0x32bc65e83f50e16 0x1fc03e85b90376))))) (q (q (q (q (w 0x2c8a66ac3b10f46 0x15c11c8581154a 0x3c4a78e0f0fde 0x1cfa552c87511d2) (w 0x8a225fc4c1097e 0x335400486570f4a 0x8a60fc83b1097e 0x4ec007894f1009)) (q (w 0xd0c00f82250466 0xfc42ee845a8f4b 0x10044958c970cae 0x323c4024d118806) (w 0x105c119813b001e 0x374275850d0822 0x48c6888229017e 0x33641d882a30686))) (q (q (w 0x2a9209dc2171c2a 0x1e9409d89151752 0x93415e84bf1652 0x159466c8e1501ea) (w 0xec405c80330246 0x4ee2a5852116b6 0x2c8c21b82ff1629 0xaf42da8ba28453)) (q (w 0xf42358278922b 0x253c40b823900e6 0xd0c7718f2f001e 0x7345604aa580c6) (w 0x2a9468d85d91332 0x113c18d80ed1583 0x9341d884bf1d7a 0x1e945604b239c2a)))) (q (q (q (w 0x93448a8b23135e 0x48c75e8e15097e 0xec418d80b90066 0x4ec2aa844f16b6) (w 0x24562ff8a5a8277 0x14cc2cb85a9181a 0x184a560c6a50476 0x195c20b850513de)) (q (w 0x3744378ac1121a 0x240c1a580eb01da 0x10445c449ef91fa 0x2b0443780eb1432) (w 0x1c2c6114b238d4a 0x1fc03e8caf1b0e 0x1d843ad878f0212 0x3746584b898ece))) (q (q (w 0x1cc50e82c8991f 0x253c329881b0d06 0xf044718257001e 0x1ebc3258aa706ce) (w 0x21bc64780091712 0x105c57d821d044a 0x27bc10b8b23121a 0x48c290854b1202)) (q (w 0x240c151831b0066 0x10a46064cb191fa 0x130c01e8ad502ba 0x253c40d823900e6) (w 0x73c471857b001e 0x2a4408283bb0782 0x2dfc6858ab110de 0x155448480630b6a)))))) (q (q (q (q (q (w 0x48c09d89031962 0x4ee05c8b5b0066 0xf400582290b01 0x8a611c805700e6) (w 0x346c48b81b31059 0x8a42a58aa50852 0x1cc123803d15aa 0x253c40f80570472)) (q (w 0x3d4126887b001e 0x23bc66c8e15137a 0x247c4a683b11752 0xcc05c813b120e) (w 0x26c40c40b996b6 0x8fc120822f1156 0x10641a988b28277 0x1c6c774857b192e))) (q (q (w 0xd4445542478246 0x16e416e813b048e 0x1b741928aa90e76 0x2a9c1b483650632) (w 0x91e1d884bf0a42 0xbe414085db08dd 0x38645558cbd07e2 0x4ec444870f0646)) (q (w 0x1484091823f1426 0x11be30483b1097e 0x3bc16e802f14e5 0x1e2c3c78787073a) (w 0x3be25f80c10212 0x1cec3c782dd0739 0x3bc28586db1a2a 0xbec44a40ef897e)))) (q (q (q (w 0x1e1e0e68dbb07ea 0x1424285802f1711 0xd8c3718325064e 0x325c657878701de) (w 0x1a8a3c3c3b1097e 0x14cc379871906a2 0x11bc3c3857b1dd2 0x1484091816d048e)) (q (w 0xd464de8868848f 0x91e1d8824719d6 0x22cc45f86571741 0x160c1558d3088df) (w 0x106420b860f156a 0x22cc45f846f0cae 0x1b8425f88af1112 0x2aa42dc85b1064a))) (q (q (w 0xd9436e873b05ba 0xc641a983b106d2 0x11be1d8812306ca 0x2e2427580c10a19) (w 0x105c4df821b0446 0x22bc44488b3117e 0x8f42c446a3897e 0x1a8c2c4c35306b2)) (q (w 0xec4091846f01ea 0xc641a9446f8a42 0x1e1e07a85888d47 0x91e019824708dd) (w 0x11be5ad80b90a96 0x1cfc554863506c5 0xec42da85d91a16 0x104e4fb84128bb3))))) (q (q (q (q (w 0x113c2ec8a139176 0x2d6c05c846f0aaa 0x16a448a8c0e88df 0x1a9411d85330b2e) (w 0x3c4a788188a67 0x118c55b87828d4b 0x2ad420c8c211846 0x32f439d81f905ba)) (q (w 0x12fc3878e11188a 0x106632b84170762 0x15c2c081390451 0x85c20c88ab0d4a) (w 0x14cc45f8417137e 0x12fc23780330246 0x22bc2908b5b0762 0x8a62a580b91166))) (q (q (w 0x27d41fa8c070bc9 0x8a443481c50b0a 0x12fc23782a30172 0x11bc7168b5b0762) (w 0x176471688ba8453 0x2e41148555089e 0x206a114c46f16b6 0x106651589f7177e)) (q (w 0x2e4114846f915a 0x16064fb88b68453 0x2e411486a59172 0x29d407687a28173) (w 0x22546c888a10cae 0x325c6088caf1ad6 0xec425f8e1519b2 0x35ac3848c4e8453)))) (q (q (q (w 0x12fc18d8d911dd2 0x8a6114857b0762 0x323c4df822519a9 0xc3c44888950cae) (w 0x336411489b51142 0x8a61d884bf1c2a 0x3382187c6690971 0x2f1c6dc44b981da)) (q (w 0x31b467786e5039a 0x2e2406e84eb0202 0x19442f782510972 0x223438d85751146) (w 0x26d445088911752 0x8a42278063061e 0x385418d80b90246 0x336407a83b1097e))) (q (q (w 0x26ba114c52116b6 0x1792187c0ed0f4a 0x15d60e683f50152 0x2e243c7824f073a) (w 0x325c6088caf0212 0xec425f8e1519b2 0x1bc438482c6849f 0x93c2bd8ee11d5a)) (q (w 0x48c11482bd061e 0x2d6c1d880b90066 0x1ef417e42298a42 0x308c3df8abd07ea) (w 0xb7426f42c7897e 0x1cfc0e6843f05fb 0x346c2ec89991a16 0x137e1d884bf0b6a))))))) (q (q (q (q (q (q (w 0xfd400882f71629 0x2b540c181b302ba 0x8e4039857b0282 0xc3c40b824f00ae) (w 0x3b8c007894f057a 0x35ac26f8f2f113a 0x12fc07a82291d7a 0xcc0918cd91c2a)) (q (w 0x8a65ad83b10172 0x42215ec0dd0691 0x339c17d82f917a6 0x198c55c430f87de) (w 0x1e961678bf88f47 0xfd42f282d317f1 0x228e2dc8ea68f7f 0x4ec3718cf90a11))) (q (q (w 0x19a41878aa706ca 0xd4444488b50246 0x4ee12385210762 0x142c284841f1285) (w 0xd9245bc6e3064a 0x22fa077c36301de 0x3bc19388b70276 0x26f445781231146)) (q (w 0x14841d8888917ca 0xec47798ba28277 0x253e5a888c09287 0x1b745548efd0b5a) (w 0xc3a4dac8af0762 0x148444488b50762 0x17bc1298eee937f 0x23043318b2e94e7)))) (q (q (q (w 0x404286841114e6 0xd944df80c109d6 0x250c45f89b506c6 0x48c123813b0b06) (w 0x22245f288b5115e 0x137c68441018762 0x1e6a09dc3b10b6a 0x1efc2f2873b0f4a)) (q (w 0x14cc43481c507ea 0x228c15188b50762 0xfd43d285e4848f 0x228c1b180ef038a) (w 0x1efa077c3b10aea 0xc9c39d88b7038a 0x91c45f80ef0dba 0x22d445783b11146))) (q (q (w 0x2a8437240ef8546 0x91e38585f1197a 0x137e03f85b9058d 0xb1e39f82dd058d) (w 0xb1c2d68b4f129d 0x89c28684171166 0x345400280010182 0x1e443d384df0212)) (q (w 0xd9407a82471846 0x22d445783b106c6 0x3bcc55440019176 0x21a429988bf0002) (w 0x3bc2bd85851dc2 0x4ec45d81010546 0x2e40918229115e 0x93a000cb5b0762))))) (q (q (q (q (w 0x3be18d834901da 0x3bc09d84011611 0x4062c4841281df 0x4ea114cbbf1015) (w 0x3d408085211d7a 0xcc1d886a306ca 0x2432000cb5b0002 0x192c18d8d6d13a6)) (q (w 0x1e8c48041019212 0x7e412889ef121e 0x2e22123c24d0636 0x2b0448684b9057a) (w 0xc6c47e890310de 0xc45c4424f911e 0x3ac60889af1432 0x223c123824f0b0a))) (q (q (w 0x240c09189090202 0x192c07a8a3f11fa 0x1b4c0fc82568203 0x1974611890d0f62) (w 0x2404327890f039e 0x335c31a870b05ba 0x29fc082873f1522 0x4042da8b7f1a16)) (q (w 0x240c0918a3f0c96 0x195c282410191fa 0x93e3288b1c848f 0x14e45ce843d121e) (w 0x111c2728536857b 0x81448786e50e06 0x93c12b42c784a2 0x1d6c3ea87a90882)))) (q (q (q (w 0x91c48082c70ece 0xc6c47e84b90442 0x187a163cc111212 0x85c33485ff0d22) (w 0x16a41a38901181a 0xc6c774809f0b2e 0x240407a82bc813f 0x1cd4163824706ce)) (q (w 0x240c0e785ad0e6e 0x24241e083c30636 0x2d2c30a42bd8442 0x15ec2c1857d06fe) (w 0x26bc15e80dd0a0e 0x27c48684b90442 0x23f4481812310de 0xeec471871b0636))) (q (q (w 0x27e2b289090202 0x1cc01e8aeb086d 0x15e215ec23900ae 0x10a4606815d0b2e) (w 0x14242d684e5057a 0x1c6c4818123039e 0x1cc01e841115aa 0xaf611c805710de)) (q (w 0xaf4163c57b1d59 0x21bc66e8ac11036 0x19e215ec71b1782 0xa2412b84138d5e) (w 0xd9c3f087b50f52 0x2e243b3875f0eb6 0x243410e841d0c1a 0xc436d86df1646)))))) (q (q (q (q (q (w 0x2864623850b042e 0x16140758c11135e 0x48c04f888f057a 0xe8c18d88fd1206) (w 0xeec47183c10786 0x45ad80b90202 0x1f6c32b8c1c813f 0x141c3858a110c26)) (q (w 0x8841bf89af0dca 0x2544447890d0972 0x73c15e85830afa 0x2dfc5588d0b0206) (w 0x238c04f85b509ce 0xe8c1dd83c30782 0x240c05c81230202 0x45ad831b11fa))) (q (q (w 0x37ba000c00108de 0x74c1fa809505ee 0x3a3c0a0809f8366 0x2c02b823900e6) (w 0xd22080c00f103e 0x40444d830f0182 0x26f407a887b0136 0xc6c5d488ef19b2)) (q (w 0x253448f81231172 0x4062c089690762 0x36c439f863505f9 0x346c08281cd1c2a) (w 0x253448f88b90c96 0x241c08085b50762 0x16045ad80b90002 0x165c26140018002)))) (q (q (q (w 0x8e425540b982ba 0x26c00788508203 0x25845d488f88137 0x35ac45241cf9266) (w 0xa261d8893312c2 0xa240e781010135 0x17644bd4101910a 0x40215ec555089e)) (q (w 0x15c03982391b86 0xaf40e7809b0016 0x2622080c8850512 0x12fc49989491b9a) (w 0x230c11f82170762 0x230a17ec8c306b2 0x152c17e430f9c5a 0x244446f8101057a))) (q (q (w 0xaf61d883f08203 0x237c3f68b9108dd 0x44442841018202 0xd640a2822d047a) (w 0xa2417e88c300c6 0x3a3c04f84aa8513 0x3d402b80730472 0x73c66c883f0136)) (q (w 0xa2418783b11d4a 0x4ec4bd409b91be 0x237c04d83b11d7a 0x401989110202) (w 0x35bc05b81f28137 0x26c4b8409f8292 0xe7479240018002 0x1b6c16987bd0a5a))))) (q (q (q (q (w 0x2344613873f07de 0x26e76088d70b6a 0x20b46aa8deb0e59 0x40638d886b12be) (w 0x12245368d5711b5 0x1de43b2857b0f72 0x7140e185e107ee 0x140446888cb0202)) (q (w 0x2ea44638ec10b6a 0xecc0d988cb11a2 0x151c46b81230136 0xcc0008551119e) (w 0x222c32b8be88203 0x3ba4756868311b6 0x4042f0857b0e5a 0x2ea42da88c70e36))) (q (q (w 0x151c2a888d7119e 0xcc46888cb0002 0x127415480688203 0x5440bb817901d2) (w 0xe743bc87970ee6 0x17946b180a90912 0xecc2bf896700d3 0xfc41fb8ba9076a)) (q (w 0x71446888cb1aba 0x1d946af84888277 0x4ec43541518ef6 0x408084f5150a) (w 0x19f461741cf8066 0x1cb437c84f70d3a 0x1404435895f168a 0x198461d42898e36)))) (q (q (q (w 0x234446581c31a0a 0x14aa17ec5b50932 0x1bac17e87bd183e 0xfdc46e86f509ca) (w 0xa240e28aa30276 0xe8c1da83b30162 0x73c46b809b0b6a 0x40446888cb0246)) (q (w 0xdca04dc0330002 0x26f4080cb290182 0xd2475e8e1519b2 0x151c09dc3b10636) (w 0x26c00085010246 0x7e401689ba839f 0x30443881cd059e 0x26f41f883ef1652))) (q (q (w 0x385466c84bf1d82 0xa2618d83b10692 0x1404091813b150a 0x26e0e7809b0002) (w 0x235c7068c35118d 0x20b4607413b9152 0x22ac3968d550d1a 0x32f461a81b30e12)) (q (w 0x16d445788b51a36 0x24846aa843a839f 0x73a17ec23d0de6 0xcc09d8a130b4e) (w 0x73e000809b0a8e 0x34641ac82fd06a5 0x15440e782fd8b4e 0x383475941cf8002))))))))) (q (q (q (q (q (q (q (q (w 0x26c2a381cf10d2 0x151c09d87ed0002 0x4ee04d80010066 0x13dc3968d5519b5) (w 0x4ec5a285a70de2 0xec41a8809b0002 0x26e019809b1152 0x15c0be81111a59)) (q (w 0x73e0a48143007e 0x2da2187c1a30ba5 0x5f402f43518026 0x112c320827c80bf) (w 0x8f467e809f04e6 0x14ec7098409026e 0x17c37683331632 0x164c0e7830f06a2))) (q (q (w 0x13d4542851b0a32 0xbf43f68eb280bf 0x4ec02f80331af2 0x17e04d80011c1a) (w 0xec402f806305e5 0x26c09d80331af2 0x38540808cd880bf 0x48c18d83491266)) (q (w 0x5b4144409b8a02 0xcc02f88df0136 0x26e02f88c30002 0x8f43768e130811) (w 0xd641a989f71456 0x27e2a384f50a36 0x28ac080c23d10a1 0xd640bec9f70277)))) (q (q (q (w 0x16d47068b98839f 0x26c04f88df12f6 0x17e000803300be 0x192c0fc8caf17a1) (w 0x884447409b947e 0x3a2401c890d15aa 0x168c2c98c0d0a36 0x85c27a85470a32)) (q (w 0xb041848078813f 0x1e634a829315aa 0x3342b387670f01 0x17bc372864b0e7a) (w 0x180c69a42898636 0xa244878703088e 0x1e4471870f0cd6 0x89410e8221111e))) (q (q (w 0x148447e8b29042e 0x27c48a8da480f3 0x26c10b83bb11c6 0xd246ae80e9068e) (w 0x148418d88fd0246 0x2a142bd88c910de 0x17c2c98c0d0066 0x13d42a385190b46)) (q (w 0xcf41d0409b8002 0xe8c1dd88e30532 0x4440b380791036 0x10ac0a28d6f121a) (w 0x1c5c04d806319fa 0x14642c985a3181a 0xcc46485010a36 0x42a38a8509ea))))) (q (q (q (q (w 0x1974310407980be 0x3c40e181508137 0xf0404d890d043a 0xd1c016821716ea) (w 0x40c082890f0692 0x144c295852d087e 0x48c37a84e50dd6 0xc6c47e89030a02)) (q (w 0xcc46489090b6a 0x1544224805f1202 0x1dea04dc0790002 0xb74078875b0386) (w 0x1cfc0fc8103020a 0xb42da8a3f0c96 0x14ac1b08caa813f 0xa2632a843f0a62))) (q (q (w 0x5445798a6d1219 0xa24763886f0386 0xeec1e183c111c6 0x48c1a48347013e) (w 0x23f448180010a02 0x1e448485b50636 0x27e02f80331192 0x414179c2dd1a09)) (q (w 0x28fc3258a7f0e7e 0x195c55a42fd8b6a 0x247452e85788613 0x97c13184350dae) (w 0x191c4868a8b1c5e 0x1adc35683090cda 0x1c6c40a8cbb0cc2 0x238c3c18d05121e)))) (q (q (q (w 0xeec1e183c10512 0x134428e841105fa 0x12642f1857b0996 0x240c04f81b30bc2) (w 0x24242da882911fa 0x17c48080331192 0x1e400085510892 0x27c480409b8136)) (q (w 0x191c2f186630366 0x10f431a890f099e 0x1c3435682dd0a56 0x93408286db0e16) (w 0x28fc3258a7f0e7e 0x23242da88fd1206 0x17c03c89090066 0x13943758c3a85fb))) (q (q (w 0x29e428c86611a0a 0x12642f1857b09a2 0xa240d9890f0bc2 0x16d447e8903013e) (w 0x403c89090136 0x232417e83c10786 0x33fa04fc03300be 0xb1c447428989ee)) (q (w 0x24340d982210bc2 0x10f407a892d0282 0xd1c031852b0a5a 0xcc464831b0e36) (w 0x178405381508283 0x10ac2bd890d0bbe 0x2d1428d851910de 0x27c480814109ca)))))) (q (q (q (q (q (w 0xeec1e183c111c6 0x23f4481809b05fa 0x16d400080331192 0x244402f80791212) (w 0x17c20c805f115a 0x62407587988003 0xfc41a482cf014a 0x1e1c553405f87de)) (q (w 0x7203cc97511b2 0xcc451589f71ba6 0x15c4d5827c8137 0xcd41aa409f847a) (w 0x192c02f8e148283 0x242c1d889550246 0x446c831b12d6 0xb449e405f8066))) (q (q (w 0x1fac3ad85fb18da 0x95c32387a90c9e 0x18c410286731302 0x1ab416e84490dca) (w 0x139c081824d0b76 0x2a9c65e873b0a42 0x249c4aa80791c22 0x23cc191870f0762)) (q (w 0xd6203cc8d90136 0x351a102c9f706e2 0x18c70883ef049a 0x26c47980790cd6) (w 0x23641d8805f117a 0x44b5890b0066 0xb3c0528e7080bf 0xfbc1f88b29005a)))) (q (q (q (w 0x385408181050692 0xec42a389750c96 0x1a746a040798636 0x1c6c2d382890e5a) (w 0x2940748bf08137 0x3040fc82cf036a 0x38541f783f10692 0xc6c1d88b290c96)) (q (w 0xc3e10b8b2885fb 0x26c17ec2fd10fd 0xcc46c805f00f2 0x3c5204dc0011216) (w 0x25d444f8cbd0b7e 0x48c0b68a851e0e 0xcc46c83b112aa 0xbf4000890b00be))) (q (q (w 0x26c479870f00f2 0xcc46c890b00be 0x81445e405f8002 0x17e000805f00f3) (w 0x2941698c530f31 0x17c4c1409b87e2 0x2bac15d40018002 0x17e0398ad50172)) (q (w 0x28fc05282cf0989 0x34ba05cc3ef07e2 0x17c40042058432 0x337410288a7001e) (w 0xe8c1d683a511f6 0x3b406e82170172 0x221c1a48ce71652 0x259449b899b0aca))))) (q (q (q (q (w 0x261401988e10636 0x2e202fc0011226 0x26645948103005a 0x40e1a4897d0c96) (w 0xc6c4b289370a8e 0xbf4542810285fb 0x261418d8965126e 0x151c0e985d48207)) (q (w 0xa24416815d1162 0x1cb434e868d0576 0x40c1d288fb0e36 0xcc47089130b4e) (w 0x40e000805f12e6 0x229a17ec9bd1309 0x26541028069058e 0xfdc4be80e91652))) (q (q (w 0x151c163c3491aba 0x71418d8965126e 0x1c6c1d683af130a 0x221c17e83a511f6) (w 0x238402f89730206 0xdc600089130066 0x159c2b481ff0ebd 0x15ec2f080691ac6)) (q (w 0xfdc07485191652 0x71418d83491aba 0x13d41d283ad075e 0xb1c4438965126e) (w 0xe9447d871b06e2 0x71417e83af075a 0x17c4b98103110e 0xc6c4c28965126e)))) (q (q (q (w 0xcc00088e11226 0x27dc6c783588067 0xcc081c8c500bf 0x600089910002) (w 0xb432580c10171 0x1c943918a548067 0x24c469840b98de2 0x2bf442741ff99ce)) (q (w 0xb1e2028401123e 0xbf638685b10e79 0x20d434a82931719 0x16a42cb8c9d1cf2) (w 0x20d21b8c00f0e36 0xdce5cb818500e6 0x270a1d0c3711d59 0x245c40f86a900da))) (q (q (w 0x3c5da8cdd0732 0x1c6c54e8a93141e 0x8e45754405866e 0x33740ae88351cf2) (w 0xcdc38d8bb50736 0x3ab44224429801e 0x1f462c8d4a893b 0x1d6c3b6878b009e)) (q (w 0xc844828afd083e 0x30e2255c6e3063e 0x115c22985e31a16 0x2d643c587c90846) (w 0xc8457e80270eb6 0x1272211c6e3063e 0x1276000857b0e36 0x207c48d82391629))))))) (q (q (q (q (q (q (w 0xe6c66e839902ba 0x35aa25cc00f0e36 0xe8442244c39c6a 0x1c6c1a38a950986) (w 0x326c0768ba91096 0x459080e7058e 0x8643af84c28743 0xdcc6bf8428898b)) (q (w 0x1c6c19b8a9d1526 0x21221b8c371001e 0x1314422837101de 0x39c076884b0742) (w 0x326c5d48b211822 0x34a2077c001058e 0x574202889b1886 0x132c46a83370736))) (q (q (w 0xecc17b8d630152 0xfdc2f283a30762 0x23bc0e589c70e36 0x2ea476080ef10b2) (w 0x3be00082c71936 0xdce2b28b931641 0xfdc2bf83b300d1 0x21ec0e589c71aba)) (q (w 0x2ea4077837310b2 0x476082c71936 0x130c1b8884481df 0xc7c19080ed0ebe) (w 0x2ca41a3834f1092 0x442a8ba91096 0xdc4110849c86e3 0x212c38d8ee910be)))) (q (q (q (w 0x15ec00088551752 0xec4255842286e3 0x2cdc4e38c091066 0xdc442143738396) (w 0x42b2858306e6 0x1e2c62c813286e3 0x30dc3ad80a10f7a 0x34a418f832101c6)) (q (w 0xec40e58347069e 0x88425c889a8743 0x101638d8ee912da 0x108e05080251a4d) (w 0x37c1a48135063e 0xcdc1d0840510f6 0xecc47782f711aa 0x2ea41fb83a30762))) (q (q (w 0x21644a681cb138e 0x3b04077857b06e2 0x316a077c001058e 0x227a163c6db0e16) (w 0x2aa41108c371e42 0x162c774855f12fe 0x1c6c41c895502da 0x30da1b8c7f50af6)) (q (w 0xfc41fb81350142 0xc454a83711862 0x1b8c46c8c6d15fa 0xd244d9834f1642) (w 0x25ac0738bcd11e6 0x3bc42e8955124e 0x1db402740ef8002 0x160c59043718eb6))))) (q (q (q (q (w 0x218c073893306e6 0x25c407780011306 0x1aa439640ef81de 0x14421d0c5a906e7) (w 0xa4c1604405883a 0x1f0437244298d2a 0x352c099449d952a 0x4d4255890c8973)) (q (w 0x1cc40d44ab825e 0x13c3b887e68987 0x28c639845709a6 0x131628885e5026a) (w 0x137e0008b6d1099 0x238c2ed89510955 0xd245e689b31552 0x213407388fd09be))) (q (q (w 0x3bc000890b120e 0x137e35686d68957 0x241c0008ad91099 0x1aa460644eb81de) (w 0x14ce16d86388a27 0x1a7c5e084c30591 0x2434110888f143a 0x16144378cdd12a2)) (q (w 0xe8c426871b16da 0x427582170956 0x2f0c077890b120e 0x3bc483884d01ce) (w 0x3be07789110002 0x20d2255c359108d 0x12ac116823d13ee 0x8f441a44c3908e)))) (q (q (q (w 0x426144eb845a 0x36461244c381de 0x2be42f985f101ca 0x22fc20b86570c26) (w 0x16264e388bc8aeb 0x1c1c0448d550ae1 0x22fc45d866d1dd2 0x179412385b51842)) (q (w 0x1c6c45788bd0bc2 0x3ba42ba4089866e 0x22ac38d80890af6 0xec41d583b31152) (w 0x22d445785890746 0x299a044c8bd0396 0x355460745718b2e 0x2cea2b8c71b0ae2))) (q (q (w 0x22ec2b885758d1a 0x17842f285b50996 0x1c6c54e8ac70cd6 0x1cb22c4c823066e) (w 0x15ec38d85710d1a 0x132c02d84748b17 0x3b7c2f1843d1032 0x22ec2ab85b51a16)) (q (w 0xe6c55985890b16 0xcdc38d8cdd0732 0xec41d588a91156 0x22cc33583f10746) (w 0x130c0e580010112 0x1312044c0ef117a 0x161450c8135004e 0x22443480e10b17)))))) (q (q (q (q (q (w 0x3bc45e84c30396 0x25046598e0a8113 0x30022ddc55b112a 0x16ec3328b71139a) (w 0x1bbc37886e70e32 0x1b5a2ddcee9187e 0x130a2ecc6970cce 0xdfc30a45fb938e)) (q (w 0x3ab439688a10d06 0x18c662082768c1b 0xed4320c9a907ed 0x19ce0e58c6f0766) (w 0x179433980a907ed 0xcbc4d346738396 0x130c33985fa8d23 0x1a8e64084c28ce7))) (q (q (w 0x117423186550889 0x223438d860c88bb 0x8dc50b460d9122 0x11742dd860d0d3e) (w 0x141c085878f0fa2 0x4d409980e501b2 0x1ef405085ad0b6a 0x31bc32086a30152)) (q (w 0xecc1da83b10002 0x15f42c184c30396 0x17ec1d586730af6 0x964104445d8112) (w 0x116428486370dc6 0x17e4269845708aa 0x82664b8c170506 0x179410484cd13bd)))) (q (q (q (w 0x1e0c3f387ab0e6e 0x2c0469b80e50266 0xec461b878d0216 0x325c70385e10b6a) (w 0x31bc1da83b30ef6 0x17ec0e58edd0396 0x2c2085c45d0986 0x84686420998ea)) (q (w 0x9fc34182b48043 0x1c6c19883990e5a 0x39403382598412 0x8412c42838746) (w 0x1de43b98283026a 0x72c6378c8105f6 0x15ec1d983b50746 0x117408585830b0a))) (q (q (w 0x862fd84c30112 0xd5c71c8c9d1a2d 0x3c75683a10b2e 0xcc443f88390e36) (w 0x119c23482768217 0x1be45b785410ab6 0xfd417b83570dda 0x31ac59542598b5a)) (q (w 0xad615e88d88507 0xc9439d82dd17e1 0x4941b283690dba 0x1cfa22ac0e501b2) (w 0xb1c1b18c6d05e6 0x316a163c6dd0db6 0xb7435983630dc6 0xb1c39d873d18d2))))) (q (q (q (q (w 0xad40e381b708aa 0x22463a88d90762 0x84261892712aa 0x170416e8bee856b) (w 0x32f41b18ab70e76 0x1a4446c83b101f6 0x2cac58786e309d2 0x2554756857b0a16)) (q (w 0x6f4070812f026a 0xb1e61e88f30e36 0xad461e8e0d11e5 0x8601084c30112) (w 0x2292044c9c710c5 0x31d446f42b59c5a 0x22422ac3b105e7 0x407780211186))) (q (q (w 0x22639783e90a02 0x131221cc0390871 0x85c1ac445d8396 0x393c60744678112) (w 0x1c6c411815d153e 0x2864015845c88d3 0x72c070858502ea 0xe6c5da84688057)) (q (w 0x15c20bac71b066e 0x22ec4598c210cda 0x17842f285b50b12 0xe641d981cb115e) (w 0xec4454871b066e 0x11a61d183ab1156 0x241968eb70dc9 0x22fc10d837f0ebe)))) (q (q (q (w 0x15ec2c185031dd2 0x22bc06c80e508d2 0x222455981cb18ee 0x52c015886902ea) (w 0x22d438d83370736 0xec44548001108e 0x230c1d183ab1156 0x14040778089042e)) (q (w 0xcb6233872f07d2 0xc0c174866b04ed 0x22cc4ef8097012a 0x22fc10d8c571e52) (w 0x9422e857b1dd2 0xcb40978135008e 0x21a454e81751112 0xe6c1cc814b0056))) (q (q (w 0x22ac454871b066e 0xeac1d883b3076a 0x230c04482170746 0x211c0e588b51046) (w 0xfa428080ef0002 0x211c4e384670e5e 0x1404077800108ce 0x3272015c72f07d2)) (q (w 0x35403b86f109fe 0x2260ac8a231b6e 0x5d67088c4d0e75 0x23ca196c1c70ef5) (w 0x26a222ec3ab151e 0x71c634446785a6 0x25d42648259005a 0x3dc12681f905ba)))))))) (q (q (q (w 0x1cec39e8b1f01ea 0xc8c5538e110772 0x236408588f30e1e 0x260c0108691058e) (w 0x249c44f823708ba 0x3bc45e800110ba 0xac39783e90a02 0x8410b89e28217)) (q (w 0xeac47982599306 0xfa428080ef117a 0x22f2163c02b0e5e 0x1cbc28080ef04b2) (w 0x386212cc02b07d2 0x23cc46c83231892 0x260c010825918ea 0x3bc45e810b058e))) (q (q (w 0xac39783e90a02 0x8b411e87f28043 0x1c8c5d5402b846e 0x1cdc31e410b8922) (w 0x8b679b8655087e 0x195421f87371a05 0x139c26342379e6e 0x100c203863684b3)) (q (w 0x11763358a14858f 0x1182234c7310c6d 0x18c22e44c38142 0x189c22689490aa6) (w 0x13260e08bd8898b 0x1b945b985bf1d71 0x13fe273835b0462 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(4,1823994135250616324),(7,102815948365981),(8,128657491853445),(11,120409074008211),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,123153825833025),(21,99516876472364),(25,1582191376817348175994155404869653),(26,8412688192243150422153),(47,17047134334),(50,900803498022609028),(52,72592421954456328221213749537168132557475284479352850),(54,22838394147670992534588661047346903572227323732101),(60,15033172020),(64,1824000733125787664),(68,4543804502870598967806759626014867),(72,968378385771675801),(73,9076622340864584392851),(74,95668115996806),(77,21103969161908890805149674337024049176),(79,8560104485855351545918),(88,837769594772398143),(89,74357461333496025029214354),(90,127557375934609),(92,1130529415317070011),(104,382836206641291283),(105,7010587004609114628248),(119,9371954912322101698613),(120,207993875130472238561800372228),(128,1135006622973968530),(129,17046683700),(131,972888033719361672),(133,71031402507378471101235346),(143,963857191877664914),(144,1004420376862843026),(150,837725059920863261),(157,138550613155986),(160,12148048019),(168,250087464424338234599222255632),(171,75566055071195379098968221),(186,4990047236500343923828955613192247),(190,16912916645),(210,119988322805685196995837956),(212,1004422576154566802),(213,1107986125593821343),(216,67102393593621030745907350),(225,436900845800628241),(231,2064565),(232,972894629782790297),(255,2150175605558407404426254113759277),(258,132042519677083008819631920249563324235780),(260,837769045016584255),(263,128654404575399),(264,9224480046622017118371),(265,139103590695093),(276,815240603466088476),(278,55313042184282602243350566),(280,55313042188794999373226054),(281,8412670159699074383969),(283,55313042184282602243350550),(290,125906229543085),(291,454914145604149284),(293,70126110063690805182267524),(295,60480052568134),(300,463922444504834121),(308,1035927981531652258),(321,20439030608322760133011144482960408596),(324,139102919524565),(326,737829794609565677363315097612),(328,436884901942714397),(336,11073445941),(346,16912916524),(347,102816619552918),(348,486445391383437348),(349,1144042962843959422),(350,69823350890528),(354,71335257271255916770336908),(355,60480119693379),(357,314468205850267247214774861862),(371,131407210209416),(373,8449581680389965529241),(374,131403183644834),(375,76775201828336747751743524),(377,16912916534),(382,69825498669118),(384,74357461171357093333246086),(387,106115624181920),(388,499958389288804420),(391,11073413173),(395,106114751643782),(406,118477608307068424572616729),(424,999917878961709203),(438,61662116684358909976248454),(440,21763099876413338814586884),(441,1139548159443837101),(442,468429891147571245),(443,104465886920854),(447,250093812170447533426222448644),(454,549471592951078938),(455,38387896044061079367925786),(459,104466155389082),(462,1805986334616305680),(464,1139548158436941981),(476,32439284260889),(482,193137991266184148706750873616),(484,311984466277949306299178270736),(486,869297544165146778),(489,869299743725060230),(497,1148522920622030982),(511,89070240825411),(514,454914145604182036),(516,887298196832829572),(517,109412279795844),(518,950348591616016516),(519,1022406185653944452),(521,38387896264766051968630826),(524,12886384704),(528,11953868503918762827780),(529,12961311729173225973867794364218155017),(532,9335110950025614958756),(539,1026937276964864197),(540,954875284611965069),(541,1026932878649892996),(544,179226167279687),(545,179227241021511),(546,179227241136199),(548,14362935495),(549,15436677319),(550,15436792007),(554,1135006620423036991),(558,1013428676904665224),(563,4095528492075443273744),(564,38387933140237601519427654),(567,12885426228),(575,14942340130748496445506),(576,139104060407995),(577,923326993851793540),(580,1787965339506868253),(581,572010484829167638),(582,986377388634980484),(583,1058434982672908420),(585,128657491853447),(588,53332622811168),(590,65965413987461547400737329301910863876),(594,663550369827195340507324743684),(597,90170154450968),(601,6346400623618463760516),(603,71334482607099957166186636),(604,3579091706258489786385),(607,8523472958),(609,3837283095438648811537),(610,9298172440723785048136),(611,463922444504809545),(612,292768063659679761),(615,18445188629502782599727259929853411358),(617,1513254010118275088),(618,1513262256791060496),(623,1062977069368344687),(625,1008921229187940496),(629,815242252465094680),(633,14942268070955837972498),(639,3100052690392311888208566643418293179131535384),(642,3837377681477190885412),(647,172883715272957970601425180759861584084996),(649,76473302901278406086074432),(665,4058752127208773902383),(668,999917878962077846),(671,127558718357677),(690,53332018634781),(695,9076793500193768792262),(698,9335110974766774091947),(703,572010485097168925),(704,14228562004),(709,3579051173862111911956),(720,9335047913369357680668),(736,12913153249393756520478),(737,12913288357382577635358),(744,1008928926708973726),(745,1144037465621479582),(746,1144037465621446814),(748,1139541562978074800),(771,391847256133115929),(773,25390246441303525124358148),(792,70124191539250138139795476),(803,1071984270166769830),(805,34088551882774),(809,486445391383535689),(813,1040457422434017446),(824,1148553157460549782),(830,1067482317055287474),(831,126456052408487),(845,130307496640556),(850,14227767348),(851,8560320691627646886052),(859,1648378493627318318),(860,1648386740300103726),(861,129208119943341),(867,77078097838972648086167718),(874,15089733919009159716885),(916,1144053410419114110),(939,30225580658762185879732228),(940,14352044320389790793794),(941,1769950939722170372),(942,222849155601905811259270512644),(943,1787965338231652356),(944,1805979736741134340),(945,14794766178158820032578),(946,1783468336479453200),(947,1842008533760098308),(948,139105000063069),(951,3252489),(952,3350793),(954,3219725),(956,1751943139087859728),(957,1765453937969971216),(958,14757800630218742456338),(959,1148548761762881719),(961,1842015131635269648),(962,797232802361991302),(969,3219739),(972,237708063293524588113074257936),(976,3252517),(981,3252519),(982,3285287),(984,3350823),(985,3219755),(987,262463237301822896466661883908),(990,53332622581777),(992,14647120165776485146642),(994,311984466314865314643757482000),(995,89070240825423),(997,3252549),(998,9335160511064274591925),(999,3252551),(1001,2679079),(1003,8560248627436069265541),(1004,33551602663466231138893870),(1005,14610298737421724516418),(1006,16979574880),(1007,3187055),(1008,15053020595190753755202),(1012,3219805),(1013,14499618272979467206722),(1015,900808995714924616),(1017,774708206148550700),(1020,1010192623511919282263966466076),(1024,1144003375592931454),(1026,1026909785281298532),(1029,729668911339962396),(1032,1035916984536039526),(1035,963859390498111574),(1036,810737003167514676),(1037,864780198695960640),(1039,954852191243370580),(1040,819744202422255670),(1043,968391031162069145),(1050,729666712316706840),(1064,138549337931908),(1067,2693544428269966901268),(1081,1126002723126517919),(1084,1139539363417989148),(1097,1040457420286083208),(1100,104465885880343),(1105,572010485164548127),(1112,1139532766214004890),(1126,8117526748223073468548),(1129,1026932878649893029),(1139,7859218299540953260168),(1142,968378386040152217),(1151,8117526761969183408260),(1164,42207978913407579235229093628992741542),(1168,120960574849203),(1170,138003206545613),(1172,247725469846380563),(1178,135802438246554),(1180,549497985189953586),(1193,69823350923296),(1195,1139548159442976812),(1197,1135035763789561884),(1201,1135036311263821868),(1211,68916741670855888258408585),(1225,8449599696438547857609),(1226,436899197472735261),(1227,423386197889835030),(1228,436896996973273119),(1229,139105066270805),(1230,391858252256043033),(1231,52594619603403980974112900),(1232,127005875372168),(1233,900819442350571592),(1234,837765198806908986),(1235,12148162733),(1236,2877912777172151681040),(1238,262470492037476332791580999684),(1239,30240126828564),(1240,139105067114622),(1241,3691421716),(1243,3959857188),(1244,9408740302525538148403),(1246,53330676531229),(1248,9224480046622621261971),(1249,8707655931444088512657),(1250,15369412786),(1251,53330676531225),(1252,3959857172),(1253,127554490146961),(1255,905320293131681831),(1256,1107991623756079127),(1257,55528894382125),(1258,824255500577439880),(1259,11073396786),(1260,128106527227976),(1261,3763523139640452431888),(1262,4058752127205888016406),(1263,23576710020813959689478148),(1264,1013405584475758726),(1265,12550840484),(1266,9076798002144061595846),(1267,1139548160517644445),(1268,9076798002144061595798),(1269,572010485164728352),(1270,1108016365720871078),(1272,9335160511064274591922),(1273,436900847075991581),(1274,436900846606229533),(1275,1482899),(1276,9076770979996407218326),(1277,69823350890544),(1278,1013428677710069917),(1279,8560320693827207323812),(1280,262470492037476332792386404368),(1281,572024229194063927),(1282,2023605),(1283,1004422574141300882),(1284,118757524684935),(1285,837758600931737658),(1286,959364587500781715),(1287,954858789118541908),(1288,56631627382820),(1291,1139540462862246052),(1293,8449514106052710547592),(1294,11878793260),(1295,869294245496012936),(1296,27204003916433218269806615),(1298,47834460618772),(1299,124809067012292),(1300,120960977666261),(1301,1482915),(1302,1062978720045375689),(1303,1044941228704391304),(1304,106115154436246),(1305,9076622340864248823952),(1306,105015240040582),(1307,104465886896278),(1308,1139515171880214682),(1309,869299743993495686),(1310,12282405028),(1311,34088551882790),(1312,1026932878649893005),(1313,574469467638996418572978274436),(1314,1139515171880190106),(1315,1044925282630762540),(1316,135252212474006),(1317,8560320698775009566884),(1318,3837377684774920298501),(1319,139102986395821),(1320,8523368657784919367830),(1321,128105184821300),(1323,1148518522240098454),(1324,127555496943752),(1325,139103590695076),(1326,1004400035360940166),(1327,1139538264443338925),(1328,9335092958719265833160),(1329,1044961019913592968),(1330,75564763609927145485369478),(1332,15369347208),(1333,127555094233224),(1334,139103590645973),(1335,1107991623756079254),(1336,127555161317512),(1339,463926292795432998),(1340,124809335472341),(1341,97318390186118),(1342,130306423800013),(1343,572024229395619902),(1344,9298113829601494147092),(1345,16845856894),(1347,54429986775078),(1348,35736275525641),(1350,1148522920890466438),(1351,12550840493),(1354,1787965339506991108),(1355,8523395679382683590806),(1356,968378385771675798),(1357,1044940128723001480),(1363,69822948237334),(1364,69825297104947),(1365,571991241496346666),(1366,46733808017428),(1367,468414498119122961),(1368,51682885672982),(1369,139653010940059),(1370,499958389490360388),(1371,35738288791561),(1373,32439150084116),(1374,15089873544343584096289),(1375,7969961814379738636420),(1377,59380540940324),(1378,129208187396292),(1379,11879563398),(1380,990912329042010308),(1381,1139548709467193402),(1382,9076811514592278274246),(1383,1044961022799683717),(1384,139102919499972),(1385,8449599696438547857613),(1387,1108012517295579315),(1388,46732801245209),(1389,9076838541684915880082),(1390,9076766458802244731033),(1391,1724168240718031729039991730528277),(1392,986391134744920196),(1393,83015275585556),(1394,8560320698774203957381),(1395,128655344099495),(1396,9261256435132012273865),(1397,112711553024157),(1398,135252682399907),(1399,6494001601654664929431),(1400,10805059632),(1402,1031445275377049801),(1403,46733204037661),(1404,3837377677627759034388),(1405,3726679198787327926301),(1407,129757876101284),(1409,3579096243393221804052),(1410,7969961829224420925593),(1411,486445941273698372),(1412,50583374045252),(1413,35738288889881),(1414,118209782268051),(1416,53330676416541),(1417,292766415063498790),(1419,9335106466769972928608),(1421,55529297059885),(1423,391847256133091353),(1424,50583239565332),(1426,8191322751510859112615),(1427,1582191373794443236556237485244420),(1428,3691421732),(1430,32947139699610773354987564),(1432,16577372324),(1433,4460688068078809726915169061851819083729092626),(1434,1130507972357013670),(1435,382835107532316680),(1436,55529028624429),(1438,3837359656632313847816),(1439,13490241681),(1440,120960709206217),(1441,29140413816857),(1443,1139528917520556189),(1444,30240126844950),(1445,139104999932013),(1446,8265132254051312369816),(1449,247711724743057416),(1450,1044945626281066649),(1451,713079154663467799570886598672),(1452,1751936541212688388),(1454,53332421566534),(1455,8560149538347186053256),(1456,1044945626281066641),(1457,9224480051571094864050),(1458,127006143783075),(1459,842269898952695948),(1461,74355837812839861101658246),(1465,47834460635158),(1467,1126004372998119578),(1468,1062978720246833316),(1469,129208187396260),(1470,15772459172),(1471,436896998315434013),(1472,7674638256168789745804),(1473,463918596079820822),(1474,7969961814378463568008),(1475,1107989974220161199),(1477,9076798002144061104275),(1479,8560262142083443769353),(1480,46732935602205),(1482,1044931882184147077),(1483,56523702313132271911280787),(1485,3984965149813551734804),(1487,8191322758108935512214),(1490,314468810017979606455774724112),(1491,7969714099899706302514),(1492,38386973792431835131109429),(1494,1044961020786090148),(1495,414377898519330841),(1496,842273747243393177),(1497,1058450378587521197),(1498,1058450378587562157),(1499,8191327264457341984921),(1500,8191327264456065925175),(1501,64986884071755370049175686),(1502,8080475632439965982867),(1503,1482885),(1504,1126004372998037667),(1506,9076766462650871070867),(1508,8449410519962276364451),(1509,9408965512754617630815),(1510,46733204037657),(1511,1112518865702125732),(1514,423386199433338905),(1515,8781695141208057897161),(1517,495453140528439334),(1518,1112518865903722669),(1519,8191345281055680061597),(1520,8043699254927503499411),(1521,7859155249146639884435),(1523,619044377214654560521313239220),(1525,70730573135648049870733469),(1526,3286111874179291240596150509764612),(1529,138003475005653),(1530,6494033130150792765585),(1531,70126147164364328548991108),(1533,1053962173263855674),(1534,1139548708125474840),(1535,571991241227903023),(1537,274842637694676699215653126148),(1538,1135006623913361540),(1540,46732801359897),(1541,10404391516031340994578),(1542,1053962173263904832),(1543,1053962173263806516),(1545,15906586797),(1546,139104127500332),(1547,314468810091802611547631894544),(1548,9224362949183414984863),(1549,463926291855884326),(1551,3763460089245669244944),(1552,314468810091802614296880889902),(1553,123314344747336099095494722),(1556,8560320698774204096645),(1557,572010484828979259),(1558,32039744327098153717481476),(1561,83014805782536),(1562,572010484829003835),(1563,14610393306415957008400),(1566,571992890763616281),(1567,139103993372892),(1570,69825498406943),(1571,53332421550100),(1573,69825297129531),(1576,8523825231),(1577,69827175915551),(1578,212945636025510547506212257796),(1582,427877700808679444),(1583,1139548160047939757),(1584,16979329103),(1585,35738087579673),(1586,5704802324),(1587,1328598176239861764),(1588,237713202667162534831567568912),(1591,6510207008),(1592,75566940325728392431321220),(1594,1499317),(1596,549473243359518746),(1597,283744370790965268),(1598,1148542164492017842),(1599,14462819353826146312208),(1600,53330676416537),(1601,1107989974220161047),(1602,866596112242180292797012377630),(1603,1139541012483932224),(1604,1139548708125802560),(1605,6420174086915128082565),(1606,138554170360012),(1607,46733808017427),(1608,15053110669932885622814),(1609,119686534126683053747322905),(1610,436884899660742664),(1611,6174711875),(1612,819754649997312054),(1614,75565907425167600715538579),(1615,572024230267805751),(1616,4686022466316049661978),(1617,13221929093),(1618,9335106465120168443968),(1619,1071983718397567139),(1620,16845996219),(1622,486447590608248900),(1626,572010484828954679),(1627,549500184615862322),(1628,3984965149814021595204),(1629,572024230268117079),(1630,572024229194113079),(1631,8560320693277451428004),(1632,1769950941131726852),(1633,1764762774112797123438590556241924),(1634,980480551153514194351503556624),(1635,887309743919513732),(1636,1058448727910678691),(1637,38387453524891685003911241),(1638,15504023725),(1639,1107986125795147926),(1640,69826370846771),(1641,8560302670631463493768),(1644,571992890495377430),(1646,1126004372997906579),(1647,76171550863545237931008132),(1648,454892702778163205),(1649,75565907348601459046580370),(1650,53330676531231),(1651,53330676473887),(1652,959382182841319577),(1653,1876149),(1654,4381532852081638356040505637715991),(1656,837769047567384634),(1657,436865108451442708),(1658,4058752127208774099017),(1659,46732935602201),(1661,423386197889835033),(1662,972894631594893445),(1664,9335160516013486391474),(1665,4058752127208035762198),(1666,314473947325474125028840947728),(1667,990910679707459780),(1670,193141617416327579002919297028),(1671,954846687443263509),(1673,887268507200036962),(1676,139103590588573),(1678,127556570628229),(1679,9335160513813053661347),(1680,2576128490155799620174094575067152),(1681,65289410742128095838478472),(1682,486445941139087396),(1683,1582191373189980326751671811178500),(1685,262472608284899501994368417808),(1689,58337164622344032837402711),(1691,14499523684190199685141),(1692,47833453846550),(1693,99517815881786),(1694,19949268479188367631859716),(1695,1135017064173068359),(1696,9335119977568653639776),(1697,29140413898787),(1700,14647012061240868757508),(1701,53332622319625),(1702,262473817026211141840735059986),(1703,468430992672432175),(1704,1108014716520554662),(1705,129208120172745),(1706,139104999809181),(1707,91882088771732427979923472),(1708,119989614136321549866778628),(1709,468429891147571236),(1710,3557007379),(1712,454910296507981844),(1713,14610258206123582955552),(1714,1044945626281050265),(1715,1040435979809603750),(1716,127006345191602),(1719,118757927362696),(1720,17114284090),(1721,12483280954),(1722,7969817686545936883848),(1723,2555776747748960717204518735167497),(1725,127005875265686),(1726,74357719596934553291792550),(1728,1044945626281050257),(1729,7084364974254185283648),(1730,572024229395415071),(1732,16980418741),(1733,3579060193705750372372),(1734,12214255668),(1737,1044961019443609733),(1738,125907571703941),(1739,572024229798092847),(1740,1108012514208530582),(1741,1031438677367636101),(1742,3837386685926659637270),(1743,9076843046384524746928),(1744,140200014921903),(1745,135252212596871),(1747,12961311753933235796061965935391670276),(1748,950359038251647110),(1749,720662262378012805),(1750,887305894756647045),(1751,86321931665553),(1752,572010484829044798),(1753,130857454854279),(1754,3837359656632179630088),(1755,990894732896002188),(1757,436899746289295377),(1758,999917328065290387),(1759,842269349196890252),(1760,1108016365787996323),(1762,135252481073327),(1763,32439150026777),(1764,1107991623756079270),(1765,127008962560183),(1767,1031443076219551945),(1769,12148162693),(1770,463926292661215268),(1771,119687235161515096971542558),(1772,1031449123533430937),(1773,8707908163813036957892),(1774,1062977070777917636),(1775,990912327095394444),(1776,283744370790965256),(1777,138554371776730),(1778,71335183677961896250147016),(1780,212949262803023434589264822288),(1782,986392784549593245),(1784,1058471821681655972),(1786,1652863947285708816),(1787,69827176415279),(1788,12752183431),(1789,12953567392),(1790,55528894341140),(1791,486444290798067732),(1792,12953501750),(1793,71335072974976157388144792),(1794,1031445275242553477),(1796,414377900465627161),(1798,1532085),(1800,69822948237350),(1801,1108004270019068039),(1802,571992890495377446),(1803,12819243073),(1804,35738087776304),(1805,486445391383273517),(1806,90716957892709),(1807,9408947487359112798391),(1808,2109623164542386594285947847835656),(1810,8634058123378244501636),(1812,9076798001594171441305),(1813,31435871780660140518457367),(1814,1482925),(1815,1053968221517553861),(1819,120960574849205),(1820,1053965472738410592),(1822,70730720768154582065520804),(1823,855784545118765200),(1824,139102919499845),(1825,128657693253660),(1827,9408947465916823945366),(1829,75566940564456010818404535),(1833,1148545463832068262),(1834,140203236311206),(1836,118757524684933),(1837,609136625549164748650830676101),(1839,905319193217540233),(1840,972865490711093381),(1841,619044377030187124733630783666),(1843,9408947463717465038992),(1844,9076843046385531412643),(1845,9335083949869669654692),(1847,1040432129840840838),(1851,7969961809430661243014),(1852,1053962173263577112),(1853,1139528917520195737),(1854,9408830389920846012573),(1856,869290396399902854),(1857,42208120937321059761590064915854639254),(1858,1148522371134759059),(1859,9408947493956786774206),(1860,1031443076219551877),(1861,127006345191574),(1862,609136625549371930726565593222),(1864,1139539363417530501),(1865,76473192162267170082062360),(1869,783714856385847430),(1870,3837386685926861209608),(1872,8191345281055881388189),(1876,1139523416405287045),(1877,36874635854231387916050469),(1878,139104999932077),(1880,572010483352559645),(1888,69825498456095),(1889,32946327961800136819097604),(1890,14610172622886114959389),(1892,8523301086194496446517),(1902,35737148063761),(1908,139105000005852),(1909,842260552030036108),(1912,117656267792451),(1915,110512731111560),(1917,689133215487107134),(1919,1144013823100993662),(1922,64987585048016421076328506),(1924,5645379301272529387612),(1930,237708063994631475549702422552),(1931,47833453600787),(1932,572010484829143062),(1933,972895729294393497),(1935,8449581680390435315910),(1939,120960776314963),(1944,8449563658842751082649),(1945,60453153741537363517571137),(1947,6752080344761529720905),(1948,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c636c84690461 0xc7c3c787ad04a9 0x1b9427f8c1b1b2e 0x17bc21f84e706b6) (w 0x51c13089e088d3 0x140e02e814889ff 0x2784285c115028d 0x9e413e82e3158e)) (q (w 0xb8e33580630aa6 0xaa2b8c44d08b9 0x360404a458993ee 0x3522ddc66b158e) (w 0x9d208cc11902a6 0x19ac56385bb04c2 0x17e60c4803282a7 0x17ee64e87230031))) (q (q (w 0x183a306c0311529 0x95a320c401080e 0x324a339c3870402 0x6343cc4691836e) (w 0x36dc03b85fa8d47 0x90e12189e28d53 0xcb2028c0510179 0x1c1c56e40bd836e)) (q (w 0x1c3436d8282865b 0x162451e42838e16 0x8dc44c822c8d67 0x26cc2fc8b28845b) (w 0x4ba11bccd907e2 0xd922fcc1bd01c2 0x18341a446d39982 0x47404a47318912)))) (q (q (q (w 0xc841a447358082 0x32623c0c0dd0ee7 0x12bc5204787865e 0x1e3634b8de28f17) (w 0x39a234dc6090d35 0x1c0433847918e0a 0x1e6e3808e468ce3 0x2c5a3d1c6ff1d0d)) (q (w 0x1c0470f47a58b36 0x1eb63768ad68f4f 0x4623dac55119f9 0x1bb46cf41198676) (w 0xc0638283008f73 0x2daa3dfc00b1915 0x197474647c99b46 0x1f460058e5a8cbb))) (q (q (w 0xdfa3f6c7051c95 0x12ec596437f880e 0x133e26084ce8977 0x1b2398c4010e61) (w 0xb44034406d810a 0x21638a872880d3 0x399a122c3310489 0xcdc3e447298e02)) (q (w 0x1976382865c8f93 0x1b23e8c7050fa1 0x87c102406d890a 0xfbc05286a2840b) (w 0x28ac3f946a387e2 0xcc46e98a8f13ee 0x63c5548364902b 0x19cc708482d8326))))) (q (q (q (q (w 0xd92339c3230e1e 0x20ce0c48c530dba 0xd6241cccf106b1 0xae1a983350056) (w 0x2266008801b18e1 0x366245bccd1163d 0x9941c048bd8e0a 0x5f451e43818e0a)) (q (w 0x233e2a48f1a82fb 0x25da46ac6f906a5 0x16542fd48d980c6 0x22604485fb8b4a) (w 0x8c621f823108d1 0x6c2234c7370c6d 0x10bc66941b18226 0x15c202cc66500b2))) (q (q (w 0x154c03188ed1ad2 0x15c601d8408885f 0x25402e8b5f028d 0xf641eb8ac713c2) (w 0x24560ed8d74920b 0x2c7a48bc669197d 0x1e2c28f491b9a72 0x1c3c6768aa6923b)) (q (w 0x246e07f891a925b 0x1bea498c7251c5d 0x1a6430e493d8e4a 0x1de43f184d49287) (w 0x25463c5851c929f 0x18924afc72316c5 0xcfc20549678d32 0x2c7a4bac9f112db)))) (q (q (q (w 0x347c4ba49778646 0x25f62da8cfa92eb 0xd941298251164d 0xcbc04849ab86c6) (w 0x195c6b48946936b 0x105c1ba49478ca2 0x251a4ddc9491186 0x8c44c64947866e)) (q (w 0x23b46b4897b0463 0x251c19b89491186 0xeac43188f90746 0x11a479b49bf88aa) (w 0x25a44b785ef087e 0x251c19b88ed1ad2 0x26fc42c88ef127e 0xec446f83ab0746))) (q (q (w 0x18c52c44699312 0x26fe19b842e928f 0x237c1d583a311f2 0x11a623488630762) (w 0xfa4000802110b1 0x11a623488598e5e 0x11a44e6c74f10b1 0x4c005883488d3)) (q (w 0x5f60be88c293c3 0x154c217866b1209 0x3ac6b08949107e 0x4b2482c33702fa) (w 0x2624482817d15ee 0x2522482c86310b2 0x10bc6b4897b0462 0x26ea118c33711da)))))) (q (q (q (q (q (w 0x1ac452824b0cd6 0x138402e8b8100de 0x8c41eb83d9012a 0x8c60f1883f0686) (w 0x195c4c68ec91291 0xfbc17b82310ca2 0x11a442c817d110a 0x1cea118c90510c6)) (q (w 0xfbc47c870f0136 0x21642eb8231097e 0x26e4c4890508d2 0x8c632982ab1ba9) (w 0x218a04dc9cd0135 0x237a125c8590e9e 0x26e04d88590e9e 0xb8c1a88a710201))) (q (q (w 0x13142a9866b00c6 0xbdc41f82311292 0x139c66086e48203 0x17c455a85c1083e) (w 0x16b408086b708fa 0x40649985d70e7a 0x341420e86870c1d 0x40439d42e38db2)) (q (w 0x1dec3ff881305c6 0xbe40da839d0102 0x8dc1f783f11186 0x40649984bf0992) (w 0x7040da8bff1351 0x40425f83ef07e2 0x2c240b88a248203 0x334c223841112f6)))) (q (q (q (w 0x25242a9806308ba 0x194432b83f1131a 0xad2080c1010c9e 0x8dc46188331e2a) (w 0x175c1f8893312c2 0x11a412588590202 0x20e204dc9cd0136 0x2622080c9f71c1a)) (q (w 0x26e04d88590e9e 0xae20b8c66b128d 0x25c20dac2a5054e 0x26e04d88590e9e) (w 0xd3a0e0c42712cd 0xad607682a7843e 0x25ec4a4822d1319 0xcdc47689bf1ad2))) (q (q (w 0xec41d188df11f2 0x8b612588590756 0x290c13d810f09fd 0x24545318045158e) (w 0x154c02c806308ba 0x233c4bd40598cce 0x1e6435181891562 0xb8e1f889610bae)) (q (w 0xd4607587311559 0xbe41718ec502fa 0xcdc1f783f105f6 0x2584116824b10b2) (w 0xbdc11f827c82fb 0x8b411b83ef1186 0x199c031893312c2 0xb8e46f824b0136))))) (q (q (q (q (w 0x8dc461823f13c5 0x8b404d817d11be 0xb8a0bec93312c2 0x26c125885900b2) (w 0x1bdc04f8bf685c7 0xd4446189c5047e 0x63417c8f151d8a 0xb8c39e83ef07e2)) (q (w 0x25840be88f90e1e 0x199c12588590bae 0x385204fc22d0136 0x286c46f88c3049a) (w 0xc2c031805902e2 0x3ac798888480b3 0x8ec5d68411155a 0x91446141718cce))) (q (q (w 0x314c233417182e2 0x5c447c870f0e76 0x1641f783f1014a 0x8b404f8961114a) (w 0x2734125809b10b2 0x27e257843880b3 0x60403b806f06d9 0x317423341718306)) (q (w 0x63612d821482fb 0x5f639d817d0e79 0x1cf210ac74f0041 0x3b72116c28318d2) (w 0x8b2122cc370d22 0x2aaa116c4bf18ca 0x184a12dc3290502 0x854179428186fe)))) (q (q (q (w 0x183456c42e38762 0xfdc0508b3686a3 0xc41a88d270d22 0x2b646048aad063e) (w 0x2584461893301ce 0xecc1718351842a 0xa0c0be42e3876a 0x24cc1a880e705f2)) (q (w 0x6f40db8e0d1186 0xb8c1f783f1014a 0x8544b080210bae 0xca4605838882fb) (w 0x364072875f0f26 0xb4c1168691017a 0x24cc387873b0e7a 0x258401085d711f2))) (q (q (w 0xfbc052817d042a 0xb8c1f881b7037a 0xac4014806682fb 0x15dc50340298566) (w 0x8560e58c6e80cf 0x320c558422d92aa 0x534143838c8507 0x37b400842879a6e)) (q (w 0xb8e0c58c7a8563 0x270a194c3370701 0x1b043a1406d80da 0x1c5439088f886a3) (w 0xe363a2898286db 0x156c2258ae30a79 0x187c31286f5084e 0x8fc333878d15fe))))))) (q (q (q (q (q (q (w 0x262220ec4850246 0x1bfc20e841f8e8a 0x18041348630883b 0x31f417b86c30d82) (w 0xe8c64683f70f46 0x8fc3a2866716f6 0x140420e841f0662 0x2e6a20ec38d0396)) (q (w 0x170c2f184d308b2 0x26a43ff87e30d0a 0x2841ce87791402 0x5f41fb8135188e) (w 0x160c202441f8396 0xeb41c6841d083e 0x1d14461438d875e 0x237a1c6c38d080b))) (q (q (w 0x31941c6441d8e8a 0xe363a58d71083a 0xd5a20ec74512f5 0x2214742841f8276) (w 0xe8c3a28331085f 0x8b41c680e1080a 0x8b66b8841d0e96 0x5da1c6cc750809)) (q (w 0xe34116441d8b0a 0xe363a58982845b 0x26a433382311311 0x54c1fb827d1292) (w 0x2b1c09d809700a6 0x46c39a898d10a2 0x35a45768da1023a 0x1bfc4b0883f1532)))) (q (q (q (w 0x237c4bd83a3065e 0xea41d2838d0396 0x14e461822d074e 0x14a116c0191131) (w 0x17e421740538e8a 0x23e419880ff0746 0x320a217c8df074a 0x263221cc32f0746)) (q (w 0x1b3436084751a7e 0x10f402387430d96 0x2ac45b981330b5a 0x260c2ab81cb0872) (w 0xe8c28081230e96 0x116621787010a42 0x28043bd8793050d 0x4cc2d780d90142))) (q (q (w 0xfdc21c8ab1025e 0x5b43a589830396 0x10bc380893312c2 0xdb41d483a70e12) (w 0x1c7438f8c8d092a 0x10e42fc428788b2 0x10bc3808287110a 0x8b2029c0531186)) (q (w 0x1d14029422d8926 0xa1e1d288de80a7 0x27d2217c2230c21 0x33dc02944398b5a) (w 0x26cc46f445991be 0xb8c6bb8b3688bb 0xd241fb831d05a2 0x1d2c4c181cb08cf))))) (q (q (q (q (w 0x258402980e702fa 0x1b2029c45906b6 0x37b46098a7b09b6 0x5541cc828f012a) (w 0x5f4233406d8736 0x1d14029445981ce 0x11660e5845880a7 0x1162233c0f50701)) (q (w 0x11660be805312ca 0x5de0de80e102ed 0x5dc4438cdd1dfd 0xcc4240814b0af6) (w 0x23841d288fb1472 0x5f44c8899b0746 0x2c820bbcc7500a6 0x14c4c8899b0ed2))) (q (q (w 0x5dc46280e702fa 0xaea0bbc05302fa 0xcc46f6867d0d3a 0xe8c47083a511f6) (w 0x26440bb8c75110e 0x1f720bbc05302fa 0x23ec51c814b083a 0x26441d188e1074a)) (q (w 0x3840de805302fa 0x1f720bbc17718ea 0x14c4c88cf708b2 0x5f40bb88c502fa) (w 0x72c1c6405380a6 0x271a0bbc05307e2 0x39c6b0405380a6 0x5de3a28176871b)))) (q (q (q (w 0x5dc4c880530fb9 0x2b40c0405382fa 0x141c14041778306 0x13a0bec5830afa) (w 0x17340ab4281804a 0x10761128d5882af 0x1d5a15cc2210571 0x1bac28e445983f2)) (q (w 0x12be07a864a88d3 0x3952262c22f04e9 0x38bc4a144e184ca 0x3d42d6853089ff) (w 0x16be06f89b28a0f 0x19ac11d842b1759 0x173619d8bc48b83 0x2de22f8c6f30e85))) (q (q (w 0x16546ef45f98d26 0x22619f80888c1b 0xfba318c05312e1 0xe9458f465385f2) (w 0x71c76e46938646 0x13046fa86b88e63 0x1da624f860e8e6b 0x1e4e27a854313f9)) (q (w 0x18ea3ccc18b1bc1 0x23d1c43f0caa 0x192a3ffc1ed1d02 0x67c08f4839832e) (w 0x67e2b6851c823f 0x233e40886511009 0x8d612482350819 0x5aa470c7150e59)))))) (q (q (q (q (q (w 0x27dc0c2818303a6 0x1e2c21d84851c1a 0x241671b803b047e 0xd62363c2630d8d) (w 0x1045044905920a 0x250e4fb8850922b 0x374076817d0a09 0x37620b865715f2)) (q (w 0x1cf444583a316ed 0x1fdc3b1870b197a 0x16b42f084990b1a 0x157427b815d17be) (w 0x223438d872d182a 0x72c44b88911752 0x141644d85a702da 0x1ce439f82d11a09))) (q (q (w 0x14ac0828c1e8e73 0x124435548978a5a 0xb6439d46ab890a 0xe6216cc3bd070e) (w 0x13ac1ab42998532 0x164c74943bd8662 0x1cbc0778ee909d7 0x17fc42387510bae)) (q (w 0x85c52d8d890dde 0x1c3c755494790c6 0xd5c42582090632 0x2122104c21713c6) (w 0x217a4b3c9bd0762 0x8244238221128e 0xe240c9873c8413 0xcdc6b34193877e)))) (q (q (q (w 0x24663828918877f 0x82417d8489186d 0x1a42bd8a4f108a 0x3b041fb857f10c6) (w 0x212c0e28d5d137a 0x217442788551752 0x82432b8d24928f 0x1cb4422885f0d06)) (q (w 0x218c38d8a4f1dd2 0x21545d4884b10a6 0x218a104c85d109e 0x251c42182090b4e) (w 0x35a442442098496 0xcc44de83a30762 0x214c758884a90a7 0x92c43185a71086))) (q (q (w 0x214e104884710ba 0xccc41a8ca31699 0x82442389f706a6 0x216a104c8530496) (w 0x1c6c574884b186a 0x210a429c24b17fa 0x30d44de885b168e 0xef24a3c24b0756)) (q (w 0x1a743468e79002e 0x21744298ead0e5a 0x13d43e643bd8412 0x17842da885b0e06) (w 0x13ac4218603038a 0x212c1de857b0b4e 0x82442e824b128e 0xca442443bd90c6))))) (q (q (q (q (w 0x36c407a83a30762 0x16d45d4884b0a62 0x213c21e844710b6 0x211c104885d10aa) (w 0x16d42984329877a 0xe8c233852c8c07 0x16d465d873f0db6 0x191c42d86f70d5a)) (q (w 0x198c13289190c92 0x2174125872f0e0a 0x8da104c3290412 0x21241d88855109e) (w 0x8261de88470412 0x244a194c7231261 0x39c4d743bd81de 0x85c1108a4688cf))) (q (q (w 0x144e34a851290a7 0x4ca48cc0df1b15 0x327a498c04b0392 0xeec49649478e1e) (w 0x26ee3d78256925b 0x8b24dfc02d1a4d 0x270e14485190dd6 0x64204840d0a2d)) (q (w 0x145e249801b0022 0xbac567822f0815 0x389248bc9170cd2 0x297a212c42d084a) (w 0x7e460149cd8cce 0x3844555873b0182 0xb6401683bb154e 0x7ec06187b68183)))) (q (q (q (w 0x2aac1c4873b0cee 0x4223dbc2d9005a 0x4261b38363032a 0x60c0b8807315c1) (w 0x44429e49ef82ba 0x1ee46b4411189fa 0x1c3c37249f18cc2 0x15dc0d449fd863a)) (q (w 0x2b342e580008353 0x512503c4fb0a6e 0x28260318547022e 0x1fe23b9c0d70ee5) (w 0x1ef439c878302a2 0xfdc24c89eb0766 0x16d476081cb138e 0xec411b47f980a6))) (q (q (w 0x5445448134846f 0x2262509c0df037a 0x5743968d550d1a 0x1c6c52285a702b2) (w 0x1fe44bc8707131a 0xe8c029896f107a 0x23741d588f7066e 0xecc5098883046e)) (q (w 0x1fe6497895d076a 0x1fe44c0874f1319 0xd3c21181348ff3 0xfdc1da83b3063e) (w 0x6f406f8b0b0692 0x1a2c34c80108847 0x226603981848d33 0x1ca246ec7451319)))))))) (q (q (q (q (q (q (q (w 0x23de087833b1b5e 0x27dc5158bbf1021 0x25be3a8898c9023 0x3c7a4bcc1990a59) (w 0x280a509c4dd0a9a 0x23744c74a038e1e 0x263e11f862491bb 0x260250ac4a30bc9)) (q (w 0x946d349818e9e 0xfc41fb81950142 0xd3c0e5812f026a 0x26320cac349063e) (w 0x1fe444189871a32 0x3bc4308423138e 0x24bc46e872f0002 0x23041f485d712ba))) (q (q (w 0x25bc48747f99022 0x38c15347f98ff2 0x13d42a38518854f 0x131612e84c49023) (w 0x602430c0571b25 0x152c5c248838bf6 0x2ab4018834e9183 0x154417548dd81da)) (q (w 0x3a0409c8a3085d7 0x243e11d8e6a8273 0x302497c70f0f6d 0x1fe44c040c18e1e) (w 0x19f424947f9931a 0x19f64f38d551bda 0x1624aecdf91049 0x25be40f805980a6)))) (q (q (q (w 0x7400089c713c1 0x54009800b1036 0xe8c1e5883f0e9e 0x2344d2879b12ba) (w 0x104021808b0106 0x385c1bb479b904a 0xfc4db821704e6 0x10466788230f36)) (q (w 0x124a4aec043104a 0x257440d498189ee 0x257600a80130016 0x25744c3c751107d) (w 0x261c1f28df892bb 0xe0c4ae87010116 0x1e6e412808d0f36 0x20963278697131d))) (q (q (w 0x2c0a4aec7450001 0x14b24c6cbd501fe 0x4bc50785db1e4e 0x22c04180ff131a) (w 0x26362bd879b011a 0x20ea4c7c3a31269 0x18ac34186970c1e 0x20fc1b186d90902)) (q (w 0x263c554873d0e7e 0x21045598a03134a 0x1c0c37f84110ff2 0x22c04189f91a0e) (w 0x14e42d6879b011a 0x20a24c7c0450082 0x207c0298a19930e 0x540058013131e))))) (q (q (q (q (w 0x1d34400498f8af6 0x20c4c381f49437 0x20a2511c9150116 0x282c1d28aa71436) (w 0x1e6c00a800b0026 0x37c51c88229437 0x2c009880b02ce 0x1ea512c08b002a)) (q (w 0x1cb425a84930d2a 0x286c41f8a25030a 0x3fc2bd80831446 0x1e6c4c78837131a) (w 0x4c00e891513c2 0x1ee1d180150016 0x16d425ac7491001 0x14c5ea8829107e))) (q (q (w 0x1ec514881f1437 0x1e6c4c788370af6 0x4c00e891513c2 0x266a03dc0150016) (w 0x207c5ea883f0b6a 0x54005801317e6 0x20fa4cdc57b0f36 0x28964148a238e92)) (q (w 0xf444144a4180a6 0x59c41f83f11472 0x283c0798a2902da 0x8c3b087891482) (w 0x200441189a50266 0xc9419383230bb6 0x2c7c67d897d0c0e 0x23404580831056)))) (q (q (q (w 0x20dc3cd80ff0af6 0x540058013003a 0x20dc4c6899b00f6 0x2c009801d131e) (w 0x1ee00a891513c2 0x2c0098a1b0f35 0x2c009801d002a 0xf4600a891513c2)) (q (w 0x18d4249866d099d 0xd9c65d85730b4a 0x13b41cd880b0a32 0x6fc27286e30db6) (w 0x14b44d28d3b0746 0xf0c1e089eb0bbe 0x16d465a897d0c06 0x744158a231082))) (q (q (w 0x3fc03d800b0026 0x5448a89e10f36 0x23404583d1141e 0x196441d43d18106) (w 0x307c6d984510612 0x1ab431a883d099e 0x72436d84ed1976 0xf0c4f585df0a5a)) (q (w 0xb6c41585b50c06 0x181c07f831b06ce 0x38c67045738f36 0x4cc011875e8bb7) (w 0xf1c0e487c3025e 0xf1e41588310f8a 0x208c2b98a231001 0x4c00e882907a2)))))) (q (q (q (q (q (w 0x24544f0807b0016 0x1d1441f43d1802a 0x4c303c8010ae7 0x27ac3e1c0150016) (w 0x4c00e83d10396 0x5448a89e10016 0x15b40c043d180f6 0x14f23e2cab30ba6)) (q (w 0x22c3e286ff11aa 0x17840df880b0366 0x11402085390b5a 0x7448a89e100f6) (w 0x23560058013002a 0x14f440f84e51c11 0x2c020801313f2 0x1f124c6c045002a))) (q (q (w 0x2354411898d0dfe 0x17840d981bf1016 0xf4441b85390b5a 0x7404580450082) (w 0x24544f0800b0026 0x282a03dc07b002a 0x1c743918841196a 0x1e6c00a800b0026)) (q (w 0x1c94492849287a3 0x32d45ea89a5141e 0x23404580830b6a 0x14f441b83d10f36) (w 0x11437880410dce 0xf44042883e87a3 0x7448a89e100f6 0x1ee00a800b0026)))) (q (q (q (w 0xd9a042c715107d 0x35f437187f90c6a 0x16d430186ad0a5a 0x1c2404288411976) (w 0x3fc02186ef0dce 0x198c6d940858f36 0x32ec31a86ad107a 0x14b437186db06ce)) (q (w 0x1e6c07f85b50c06 0x1744235819e87a3 0x1bf404587431b66 0x1ec41e819f8d82) (w 0xc4307446b8746 0x72425c48d59586 0x1e6401183708973 0x20ea1b8c82b05c6))) (q (q (w 0x2496309882319d6 0x8c0128027135e 0xbc492498d8f36 0x263409880e3005a) (w 0x94425c837117da 0x1484298846b0c5a 0x2141e88801089e 0x2c009801d00f6)) (q (w 0x13bc36f84e5002a 0x2c7c07f836705b6 0x28921b8c79b0dc6 0x2c00988010396) (w 0x8c027446b802a 0x1dac235812f0266 0x249616d88310ef2 0x30b20cfc19f00f5))))) (q (q (q (q (w 0x20ec55a860f0946 0x340c28e84110856 0x15ec36f84e51062 0x233c215851c931f) (w 0x67c3fc8251131e 0x8c05185e50af6 0x24940e4812f0266 0xe8c1b885b70a46)) (q (w 0x13943718b1f06ce 0x200422780ff0a42 0x7403d808507a2 0x1e6c00a800b0026) (w 0x208c412883e833f 0x18b421583670636 0x540058013119e 0x292a1b8c6270f36))) (q (q (w 0x8fc3748bcf0da2 0xc6c35688230e86 0x20043cd836713ba 0xe8c00a800b0026) (w 0x135c4c045238856 0x15ec701851d0d16 0x11c40e480a30bca 0x18cc4c6866913be)) (q (w 0x20c4215852305b6 0x2142278045007e 0xdc429685b70b5a 0x741e8819f133a) (w 0x15642ab800b0026 0x1e6c07f807b0a42 0x1d0a26bc01513c2 0x11c423485238d9a)))) (q (q (q (w 0x20fa234c045007e 0x1044307868311c2 0x17942bd866b08d2 0xb6c4ef81c90146) (w 0x17bc1d1844f1062 0xf1c05e8a888147 0xc8c66082df17da 0xd9c4ee8325064e)) (q (w 0x20ec2f7898d0146 0x20ac418837109ae 0x267404283d11002 0x67c29685b70b5a) (w 0x1ec29085590aae 0x743cd89e101fe 0x28e00a800b0026 0x28c41e86fd06a1))) (q (q (w 0x2141e888010746 0x155c0cf852d0b5a 0x3fc03d85210ab2 0x4c00e879b13c2) (w 0x394a042c0150016 0x10c129883d0cc6 0x95a051c79b008a 0x289205ec4430fa6)) (q (w 0xdc44c68bed156e 0xc9419380a3017a 0x21458f83690dc2 0x26741e88801089e) (w 0x155c0cf852d0b6e 0x3fc03d85210ab2 0x4c00e879b13c2 0x4ca042c0150016))))))) (q (q (q (q (q (q (w 0xf4407f808508d6 0x278403d85210ab2 0x2c009879b003a 0x2a9c25a4085802a) (w 0x54009800b0f36 0x4c414089ae8147 0xe743ce879b16ae 0x2f641887790ed6)) (q (w 0x269405e8e0d1045 0x151440f883f0146 0x2340458083089e 0x20a4042883700f6) (w 0x7240dc82db0396 0x2c009801d13c2 0x6a45cf40a3802a 0x287c2598e0d06a6))) (q (q (w 0xfc00580410026 0x13d404180450086 0x72c41481b3017b 0x740cfc1bf1016) (w 0x20dc0058013002a 0x150451187c48353 0x2fb4128883d0e06 0x10409880e301ae)) (q (w 0x7240d9808b008a 0x202c0e588290372 0x208c41b84f5037e 0xb6c03d855b0352) (w 0xd941b380a3010a 0x4c00e89e10f36 0x26ca129c0150016 0x6a441182530256)))) (q (q (q (w 0xd941b380a30ab6 0x2784042879b00f6 0x4944d940a3802a 0x1e6c00a89e10146) (w 0xfc1898ef68147 0x72c092c8290086 0x27840058013003a 0x2f441b412b802a)) (q (w 0x202c03d855b010a 0x740e58829037e 0x544f0800b0026 0x28c411812b0366) (w 0x2d34675843a8147 0xc4c13940bd8016 0x1ec2a280bc8257 0x2f62428085106e))) (q (q (w 0x195c0d4c23f1075 0x2f42c9883e84a7 0x16b45028540817b 0x114020857b0bc2) (w 0x74042883709ea 0xa0600a800b0026 0x2b0c341872d107d 0x1c0c3fc823f1076)) (q (w 0x6a21a8c2170dce 0x174a0d4c2171422 0xd441b8c5410ae6 0x13d404580450082) (w 0xa061408085106e 0x22c022804106e1 0x28c1408b3109ea 0x2f605e8085106e))))) (q (q (q (q (w 0x238439686e71d05 0xa0604580450082 0x1bfc49a875107cd 0x16b46e38541134a) (w 0x169c2f0880b02ce 0x104140857b0b26 0x2340458083008a 0x2c009801d06b6)) (q (w 0x13d43cd801513c2 0x2b42140c085106e 0x1a7434b84930876 0x2c41f82810d1a) (w 0x20dc03d85450146 0x28e05e8823010a 0x207c02987511051 0x2c00989e10146))) (q (q (w 0x4c25a40a3802a 0x20fa05ec0150016 0x14c09240a38146 0x278403d85010ab6) (w 0x1ac439d4125802a 0x13345f68c7f135a 0x3cc0df85e509a2 0x4c66087610f12)) (q (w 0x20ac41880150016 0xc9c192831b0dba 0x6a44f140f38f36 0x6a41ab4281805e) (w 0x3cc2bd8b4d0822 0x208c18c89e10502 0x28c19189a50636 0x742dc85b10f36)))) (q (q (q (w 0x1fe400a800b0026 0x10427a85410e06 0x151441780450b5a 0x2340458125141e) (w 0x21441b807b0106 0x1cec35a8bec81e7 0x4d41ae80490096 0x540058013025e)) (q (w 0x1e6c19383250dba 0x1c0c3fc80f3033e 0x13d42a28541105e 0x16b42dc8125141e) (w 0x4c00e80450082 0x544f0807b0016 0xc6c4118085106e 0x20c046879b0146))) (q (q (w 0x151450740f38116 0x124013882f0a1a 0x23404580830262 0x94c0d48e20824b) (w 0x283c2a289e3105e 0x4940728023005e 0xf0c1ae84b917da 0x740798df70e7a)) (q (w 0x278403d800b0026 0x1b740428837002a 0x208c19383250dc6 0x28c19189a50636) (w 0x22c041808d0f36 0x5400580130c0e 0x20fc65a84b48047 0x743cd83531a76)))))) (q (q (q (q (q (w 0x8c03d8547106e 0x2160058013002a 0x7cc48285a71285 0x2c0208085027e) (w 0x22c041803f002a 0x1ee011807b0aa2 0x20fc042c95d0045 0x10c01f812a8147)) (q (w 0xc6c1a382170146 0x10e3cd807b1046 0x78401f8041027d 0x4c00a880b0046) (w 0x8e41f80850016 0x15042d68a030179 0xfe3cd80450082 0xfc41b8cb50179))) (q (q (w 0x1bb437c8d3b107e 0x4c005801d06a6 0xfe3cd80a3002a 0x1e6c01f8b911045) (w 0x2c021881f0046 0x20fa011c0150026 0x1643e1403f8ea6 0x2c00989871036)) (q (w 0x2692021c501002a 0xf9c387883f1472 0x1e6c1ad83e9197a 0x10429c80670b5a) (w 0x21040098793008a 0x150c27a8e130dfe 0x2340458043141e 0x20a2020c0230106)))) (q (q (q (w 0xfe0118041007e 0x42c1cc89a70539 0x1c6c3a383e70cfa 0x23404580150026) (w 0x20fc1f4879b06b6 0x1a4c4d2800b1a76 0x28643cd803f106e 0x2340458043141e)) (q (w 0x245201fc0230106 0x8c01f881d0a9e 0x2340458043141e 0x6241f8403f8106) (w 0x20043a3883e8083 0xfc4118a19046e 0x5400580130046 0x2e3cd882b1062))) (q (q (w 0x1fe2009c6590ff1 0x189c22540159342 0xfe313844c8047 0x1fe2021c5fd0ff1) (w 0x190c3fc40458d82 0x1ee32487f880cf 0x1fe2041c6450ff1 0x19343fc40858c8e)) (q (w 0x23631382688117 0x1fe2051c6270cfd 0x1c143fc40bd8cbe 0x3ce33087f881cb) (w 0x1fe2085c7030ff1 0x9943fc41258dfa 0x4c630287f88257 0x1fe20c4c6c50ff1))))) (q (q (q (q (w 0x99c3fc419f888e 0x7ce12f87f88353 0x1fe211bc2630ff1 0x196c3fc425394a2) (w 0x98e65387f884bf 0x1fe2132caff0ff1 0x354c3fc42679aa2 0xa065eb87f884d3)) (q (w 0x1fe2192cccd0ff1 0x2a5c3fc435196ca 0xdc635d87f886a7 0x1fe2059c0b30ff1) (w 0x19743fc439d95b6 0xf463e887f8878f 0x1fe21f3c7910ff1 0x3a2c3fc44478fda))) (q (q (w 0x113673787f88897 0x1fe2234c7b90ff1 0x27b43fc446b8f5a 0xc0618087f88927) (w 0x1fe2259cd010ff1 0x29843fc44b59af6 0x143644987f889af 0x1fe229ccd1f0ff1)) (q (w 0x35a43fc45579b96 0x15ce45e87f88ab7 0x1fe22fecdc10ff1 0x5d43fc43818702) (w 0x18164ba87f882eb 0x1fe2270c4e10ff1 0x8243fc460793e2 0x189e36387f88413)))) (q (q (q (w 0x23321dfc3bf0ff1 0x123c06f862d9c86 0xffc0ca46338016 0x14c40f86330f8e) (w 0x1d3c00e46339036 0x145a319c8190c66 0x145e2eb854f0f4a 0x200461a87a51199)) (q (w 0x1a4c3c38c710e2a 0x123c31987cd1416 0x207c1f4840d081e 0x2332321c00b00a6) (w 0x2c029881f0af6 0x208438387cc8c8b 0x30f41d8881717f6 0x21e40e589c713d6))) (q (q (w 0x123c32288cd0f4a 0x10342078483091a 0x2144029881f0c66 0x2082322c00b07d2) (w 0x21e432187010522 0x123c029881f0f4a 0xa443c346438016 0x190c40b86ff18e2)) (q (w 0x21e41f486330e2a 0x123c029881f0f4a 0x59c51c46438016 0x269c4cf808f07ba) (w 0x2fec69d8ce306ae 0x123c46685a70c86 0x18cc38a8483091a 0x2c1f48053103e))))))))) (q (q (q (q (q (q (q (q (w 0x59e42886451002 0x1234247851712dd 0x20d439780010906 0x18ce00583e902ce) (w 0x18b6005848f0c59 0x15ec40b899500d1 0x339c28d88cd0a8e 0x10241c187a71042)) (q (w 0x103420787c707fe 0x35740e28167106a 0x190e00589bd1622 0x36ec0a88a5b1009) (w 0x23342a8857b0fde 0x26dc1d482170a36 0x26f416886431416 0x1f1c1ff84091622))) (q (q (w 0x18cc400840d081e 0x20d428b801d0c5a 0x1234241848f02ce 0x1c0463841518016) (w 0x190e00588210f0e 0x190c1488e0d17f5 0x200438a81511032 0x145c00e862d0c66)) (q (w 0x120c2478167106a 0x33ca0a8c00b091a 0x151429b451781be 0x16e462985e08c5b) (w 0x191e70088c88c87 0x194a25bc433096d 0xd2463189bf074e 0x1cc418e83470432)))) (q (q (q (w 0xc5e0058316874f 0x28ea04ac00b0129 0x2c53246498016 0x194e0058a5c8c9b) (w 0x2a3232cc00b14f5 0x2c1f1465b8016 0x19760058a3487c7 0x120a1e9c00b07a5)) (q (w 0x2c20644838016 0x123e005848e881b 0x123232fc00b1485 0x2c207448d8016) (w 0x10260058408881f 0x2b82330c00b11fd 0x2c63846638016 0x19fe0058ac68cfb))) (q (q (w 0x2eea358c00b198d 0x2c6d446bb8016 0x1b1600587848d83 0x11321e3c00b078d) (w 0x2c73b444d8016 0x1bf60058e808d8f 0x2332180c00b0601 0x2c0a947038016)) (q (w 0x16ee00585ba82a7 0x1b20b8c00b02e1 0x2c2b8406d8016 0x1c16005892c8ae3) (w 0x109238ac00b1d35 0x2c4f744258016 0x8d600582348e63 0x4e23a3c00b0ffd))))) (q (q (q (q (w 0x42c37d400b8016 0xa540c6413989ea 0x12c59e418d867a 0x323c076837e852b) (w 0xce020803281db 0x1f72020c1130129 0xdfe4b589830042 0xc5c3a9c11306ed)) (q (w 0x1d4448543f987f2 0xdfe4c1837f0f0b 0x1e1e303805d07a5 0x30ca3c4c6490735) (w 0x11a400a837d008e 0x38e21bec12b01ca 0x169c1d086950e62 0xe864c1871b13ce))) (q (q (w 0x2b44306842d0f15 0x6bc2ea44698c66 0x11a429c810b126a 0x5c75087450fba) (w 0x1a343d2869702ba 0x11a634e8d4109ee 0x88423489b711e5 0x11a644f869712fe)) (q (w 0x261400084230411 0x11a429cc87f0e8a 0x11a61f4892712aa 0x249c4aa85a70a71) (w 0x2b2c396453987d2 0x26140008209074e 0x249c4aa853911c2 0x11a6234889f07d2)))) (q (q (q (w 0x26dc1d587b71391 0x279c4798709063a 0x2554211887f0742 0x410482a3124e) (w 0x11a434f8745130a 0xe864c183e906fe 0x11a6479871b13cd 0x38e418e89d715d5)) (q (w 0x120438c871711e6 0x14e634f85a713ce 0xfa40008dc710b9 0x14e443f88f30e8a) (w 0x741d18be08d2b 0x217411c822b1616 0x168c2c980010852 0x1a5424087450f4a))) (q (q (w 0x1a7c185853910fe 0x2554211401d87d2 0x8ae3ee885d124e 0x8ae11583e912b9) (w 0x1a0c34b8e1b12fd 0x25541d384688853 0x442e8429124e 0x227c115887f0e8a)) (q (w 0xdfc4c183a1003a 0x8c413401d87d2 0x3dc633422b9412 0xdfe7088aa704ae) (w 0x764c1801d0f09 0x245a1d0c6fd028d 0x13e41ce44298aa2 0x111e072812b088e)))))) (q (q (q (q (q (w 0x94a00ec01d00f1 0x3cc04240798a8a 0x1ab4126863508d3 0x246c45b8369087a) (w 0x9921b4c0ff0762 0x67c08845398d2e 0x1c2602186fa8d2b 0x14723c2c23917e9)) (q (w 0x1e462158cbf13fe 0x146a207c601081d 0x1e6e01f879389ea 0x1ae23cec42b05d6) (w 0x8bc2b847a585be 0x257c5bd861d09f2 0x1a2e333868b0bfe 0xc4c59f83d30c0d))) (q (q (w 0x18c22447a78256 0x140a270c4e1089a 0x19a457241eb83d6 0x1eb6356808a8a07) (w 0x292a3c8c6650f21 0x3946e447b78cca 0x24e19d80928f73 0x35923e1cae70585)) (q (w 0x43c33847c58cd6 0xd2401983648f9b 0x602019c31b1652 0x220a0bbc1770c9a) (w 0x1e1c00a464d82b2 0x9845778a308f0f 0x1a8425b47d18dfa 0x32ec10f849c8fa7)))) (q (q (q (w 0x341435785f50912 0x211417d8a010eca 0xb442bd8587149e 0x26f45888ec100d2) (w 0x8240e2857f1aba 0x2ea442588630042 0x74427885510ca 0x386c42f40218002)) (q (w 0x1cb477488450d06 0x8442185a7149e 0x21645d4884b0e36 0x218c42a88650412) (w 0x8600e8001109e 0x6540718d491a4d 0x72c1fb82fb18de 0x18fc39b85e080d3))) (q (q (w 0x11e423d82550b1a 0x1a42018007080e 0x9143bd87ab0fd2 0xfdc16883b105f6) (w 0x31bc0298ec1138e 0x14c28240078396 0x612104c01d0042 0xb14043808f03ea)) (q (w 0xc2c162c0770b4e 0x1c5c38c872717f6 0x8261048a4f1d5a 0x72c4a9816d000e) (w 0x169c00e80010042 0x254c104400781de 0x7400080210396 0x8b2104c0ef0b4e))))) (q (q (q (q (w 0x355419b84b31bda 0x232c27a87070e36 0x9140348ef111ca 0xfdc1d182d10762) (w 0x1c1048ec1138e 0x72c63780ef12a6 0x37b2003c01d0042 0x1a3415d89d30632)) (q (w 0x29b43968d551316 0xfc447d83a30e36 0x740e58c6f074e 0x1c4b985a7126e) (w 0xb12104c02100a6 0x1c6415d83f705ee 0x293c756869f0e2e 0x25cc2d38209114e))) (q (q (w 0x740e58001000e 0x1472003c02100a6 0x1bc465485a50866 0x7d426c87d28413) (w 0x22644908b4d10e6 0x82403985a50866 0x1e1215dc05312e2 0x60c0aa81f5016e)) (q (w 0x7d614980731132 0x19541f786d91a9d 0x30844b183b31b2e 0x19b44a988f91266) (w 0x25242a28cfc880f 0x17844bd84f5080e 0x7d42bd89eb0bca 0x1cc30682bb0022)))) (q (q (q (w 0x25c4044800f0c8a 0x254c47c88a500a6 0x844c8801d0396 0x912044c0070002) (w 0xfdc168806980d2 0x24cc0448ec1138e 0x72c63780071322 0x108a003c01d0042)) (q (w 0x1a2044c8851266 0x271c1688ec118de 0x21e2034c1cb07ee 0x1a44338a4f176a) (w 0x254c211886d10d6 0x72c63780070112 0x271c1d883a301de 0x37a2044c01d0042))) (q (q (w 0x37c29081350142 0x2244388ef10a2e 0xfdc3b982d10762 0x72c6378ec1138e) (w 0x226003801d0042 0x221c49b80df0329 0x72c63780070112 0x3612003c01d0042)) (q (w 0x37dc1e2402185c6 0x31542da8a7f1a96 0x1b7418f80250042 0xd2409a834f1366) (w 0x145c6e380df037e 0x88448640218ee6 0x1c6c5278ee9111e 0xd3c18e88e30113))))))) (q (q (q (q (q (q (w 0x8443785a70692 0x240c426891311fa 0x24441de801d0002 0x390430a40ef800e) (w 0x279c4868683190e 0xd14471871b1dd2 0x21bc2d386e1063a 0x213448988fd0042)) (q (w 0xef400e80011206 0x3be07780071222 0x8443785a70111 0x24441de890311fa) (w 0x213448980ef068e 0x226000801d000e 0x6140c182ff0d89 0x32242898077058a))) (q (q (w 0x223c75687170e32 0x169c536890d0442 0x240c47e802110de 0x3bc1a38911077a) (w 0x74003884d1226 0x5d2003c0890002 0x130431b40898776 0x15343cd40ef897a)) (q (w 0x14c4a6842b1426 0x7d602c894c82eb 0x25940fa87551205 0x7d62a9879d0e96) (w 0x2342122c31316a9 0x90459487c711ee 0x21dc13c8217045e 0x240c5aa82f71622)))) (q (q (q (w 0xaee3338063048a 0x854481874d12c9 0x259400e82bb10aa 0x1a10ac9650e96) (w 0x21543a8890302ea 0x7d4122800082eb 0x854397896102ea 0x18fc32a824d1276)) (q (w 0x199c26084bd01de 0x256432880ee8003 0x1b6462840018002 0x15443ce40018002) (w 0x5d63a2896481df 0x2582000c9610002 0x25820fac9650e8a 0x7d439780070ea2))) (q (q (w 0x31844b041f58bae 0x67c03d41f583ea 0x1d3c003407b8216 0x153400e40078e8a) (w 0x7a60f4801c842b 0x7215dc74f0039 0x153c00e42c58b36 0xf163aa801c877b)) (q (w 0x720f3c1e70039 0x167400e41e383c6 0x11e63a5801c880f 0x7223dc59f0039) (w 0x179c00e44898b32 0x12f62e3801c8967 0x7226cc5c90039 0x17a400e44dd89ba))))) (q (q (q (q (w 0x144e2a9801c8a0b 0x722a4c5490039 0x7bc00e45438a86 0x15362c7801c83df) (w 0x722a7c5910039 0x77400e45538b8a 0x76e0ed801c83bb 0x720ebc1d70039)) (q (w 0x7b400e41f183e2 0x762f5801c83db 0x17422c3c5d70ba9 0x175c2e9458f8bae) (w 0x138e2eb84e28b23 0x16aa2acc5d70ab1 0x175c2aa45998bae 0x1e3a880068aab))) (q (q (w 0x14fa2cdc2c50b41 0x21c3a3453f8cce 0x167e2ca8ea08b3b 0x9122d0c54b0d29) (w 0x121427f42458cd6 0x62e0c5883289ff 0x64a06ec1f501b9 0x1c3c16c41938e1e)) (q (w 0x16ae1dd867285b3 0x421bec0f306f9 0x11ce23a8473094e 0x1ee09881f300f5) (w 0x240a253c4bd176d 0x156c46883b10ea2 0x23aa25fc4bf0746 0xcbc19888d1128e)))) (q (q (q (w 0x12fc0fa88b50982 0x2efc3e3417582ea 0x445a8a2b13ee 0x67c316400182ea) (w 0x6000896082eb 0x11b20fac23f16f5 0x154c0cf8269084a 0x502236c4dd042a)) (q (w 0xd7c3d144bf847e 0x1a5c30e435f8dc2 0x1c6471786ef0cce 0x4431944c18e2e) (w 0x154e60680190036 0x124a2e2c6ef14b5 0x2c3422444938256 0x23ba2e3c5570256))) (q (q (w 0x130438d89b700b2 0x17264d885c5042e 0x2c9a1e4c0010791 0x43b245d18002) (w 0x175600087da8ba7 0x2022ebc0010ef1 0x43bd40818002 0x17a600087828bcf)) (q (w 0x1faa2f5c0010fc1 0x43b145f58002 0x185600087588c1b 0x280223fc00108fd) (w 0x463f461d8002 0x19160008c368c7f 0x30b2339c0011985 0x468646958002)))))) (q (q (q (q (q (w 0x1c5e0008d268d8b 0x353238cc0011845 0x459947278002 0x1d2e0008dd68e8f) (w 0x2af23a7c0011751 0x468247558002 0x7fe00081fe8eb3 0x8123b1c0011351)) (q (w 0x435142058002 0x1a4600086908d47 0x26aa3b2c0011a41 0x44a747798002) (w 0x1e0e00089ac8ef7 0x1ce20bec00102f9 0x40ca47398002 0xe9e00083a6832b))) (q (q (w 0x3b2211c0010845 0x401940ed8002 0x600080208067 0x172411f80591171) (w 0x864d885c50982 0x85c11f89b71159 0x8438d88e30b8a 0x1f2c2ea40218ea2)) (q (w 0x13d40ba44c18842 0x2f423641758216 0x13d4085819f0c5a 0x13dc2a6899288db) (w 0x17265bd8e3c8b8b 0x5da316c5770b21 0x1ada0bbc72502ba 0x3942494785901e)))) (q (q (q (w 0x18603082768927 0x1e6e2c686150fe1 0x7760ee81f10129 0x7c6085819f0add) (w 0x12f21d4c3a919c9 0x1de225ec5ad13e6 0x19241cc479d812e 0x1f4e0f380948f8f)) (q (w 0xca3edc70f0711 0x195467a47dd874a 0xf1c087850c8fc3 0x1a44016875e878f) (w 0x27243b982cd03f6 0xe1c1f783f1136e 0xeb41f741fb863a 0xc4017834e859b))) (q (q (w 0x36bc08c80948063 0x86c3c1450d821e 0x1fae16e87348d23 0x1fb6079812b04cd) (w 0x1a4634386850d21 0x2523f8c23714d5 0x2ad439a47f98b3a 0x18dc557819705ba)) (q (w 0x105c12c8b7314ee 0x264212cc43f0bde 0x2e1c35d47ff8ea2 0x231235dc70707a6) (w 0x19fa40ec05f000e 0x4ac223846b0356 0x20744c8444781ca 0x20860218082903b))))) (q (q (q (q (w 0xcfc3c4815f0129 0x1ee609587b89047 0xb162bd8dbb0589 0x1ef2412c3b10065) (w 0x1f3c3c248298b6a 0x1b6c385852b0886 0x110e2da8a7f0e7e 0x178a3c2c0a70bbd)) (q (w 0x1f6204cc099013a 0x110c6a58463093e 0x1ab421e80850c9e 0x18d426785df049a) (w 0xd8c16e86db0a56 0x1c2c4cb81051552 0x1c342908ef10e7e 0x95a04ec5b514fe))) (q (q (w 0x127c231804d0006 0x225c3ac876b0f5e 0x177c04e85d70102 0x18d404284cf0c9e) (w 0x14ac12682dd087a 0x1c3438586ad06c6 0x1cfc55481050db6 0x1484778899714fe)) (q (w 0x522001c97d0b6a 0x22fa04ec0630aa2 0x22e442388b305d6 0x110e3a888ac85d7) (w 0x32ea24fc6c106ad 0xb2a267c6d90c5e 0x133c29542cb9c56 0xd9a267c5b50dbe)))) (q (q (q (w 0xd7429642cb8596 0x16342f0435d8dc6 0x14ae3c285e086cf 0x140a2ebc71b12ad) (w 0x7cc24645038482 0x1b063a8884c8c5f 0x1b7e3a8800708dd 0x230c39fc0030762)) (q (w 0x1e1622885de8eb3 0x133c31486350595 0xd741e083c3183e 0x383447c42cb8b6a) (w 0x1cfc00183bb06bb 0xb2c29846298eb2 0xb2e2da80ff0972 0x14644ad866d0d6d))) (q (q (w 0xb2c31a844f0ab2 0x139436d88131976 0x14b429889710102 0x2f5448c84b91692) (w 0x16d4290886301fe 0x1cfc00183c10786 0xe8c6fd42cb8c52 0xc1d8873f1222)) (q (w 0x3cc11b82748973 0x1d6610b86b7860a 0x10fc3d183610c05 0x1d6426787c51292) (w 0x1bf41a38217060a 0x244416586290636 0x12e439f80030762 0x58e0b183968007)))))))) (q (q (q (q (q (q (q (w 0x2082182c0071109 0x193c356862b0216 0x77c5cb4397849a 0x337432d83dd07be) (w 0xbe42e941df8e42 0x140402c43df85f6 0x1d7c1ef874a8973 0x133e4db83a90432)) (q (w 0x252206c4f90819 0x116a0edc1ed03b6 0x7ea24dc4a10936 0xf220fdc70f0756) (w 0xc043c3460385c6 0x15b62b6858e8603 0x205c3f78f391001 0x9cc1b7813e8b1f))) (q (q (w 0xc4c6fd83d300ba 0xf4c1fe400b8016 0x9cc39fc05d0c57 0x18aa1fcc3f90fa2) (w 0x2c0a3805d04de 0x2e1fc82610dfa 0x1bf4315c36f07f9 0x9840058113062e)) (q (w 0x10fc6ce400b87f2 0x18c289814687f3 0x1741e983768e97 0x4fa3acc00b04da) (w 0xe823c3ca310dfa 0x1d444a443a19462 0x1f6661583bc8fa3 0x1fae6ce87eb1a05)))) (q (q (q (w 0x20061e28f390601 0x1f44400875112f5 0x20061808023104e 0x20043ffc74d0ffd) (w 0x25cc79c83c49003 0x1e1c3a6811712d2 0x19ac18087d11002 0x1d4e1ea87529003)) (q (w 0x44c18b862b04f5 0x200451786fd0f0e 0x20065bf897a8c57 0xdbc13086fd07f9) (w 0x9ae005826b0f0e 0x140412285550789 0x252a1b7c26b0c56 0x3ce4177448b8916))) (q (q (w 0xfec17a42ef8916 0x9ec36581490dfa 0xdbc1358753062e 0x2002106c00b041a) (w 0xbbc45d887d0ea2 0x9143a6858f047a 0x9ac180800b042e 0xf141d0810f01ea)) (q (w 0x5240f0820d0c56 0x2dfc405423d86de 0x8fc1208819102e 0x2c0a481e1047a) (w 0xf141b783a1021e 0x1e1a106c20d0c56 0x1cfa106c20d022e 0x8341388759026e))))) (q (q (q (q (w 0x2dec14f400b8016 0xc2c089837707b2 0x2f2426282e10cfe 0x4de19c825d045e) (w 0x6ac0d386eb01a9 0x43c19d867f04de 0x83602c893e8357 0x9d411ec2610129)) (q (w 0x6ae02e81ab034e 0x38fc37481610b91 0x17450681ab06f6 0x2404106810f0676) (w 0xcec394894b0016 0x17402b81370fde 0x23a418e87da8357 0x52c0d3809507ae))) (q (q (w 0xddc1d1820d141a 0x1ca44a581ab04da 0x12fc19d810f1166 0x240402b805d0fde) (w 0x16720d5c1370016 0x26dc04a88e90f9a 0x9f413d821704c2 0x283409f819d0cfe)) (q (w 0x43c19d864f0356 0x19444a284bf1166 0xa8413e426b8caa 0x1f3452b88e90cfe) (w 0x22cc135820d1296 0x240425f833b021e 0x251432781ab0016 0x4fa106c6550ca2)))) (q (q (q (w 0xbdc33f811315e2 0x6ac10687ef10c2 0x19444808945026e 0x836005864f0caa) (w 0x19c430584b91295 0xc418f80c50942 0xdd41a38ac311d2 0x9ae1108dfd1636)) (q (w 0x2522136c0571729 0x268c51e426f800e 0x9c413788b284e3 0x9c617f89d484df) (w 0xa7e07588f710e9 0x1c041bd89b90692 0xcec28080591296 0x240425f88b3021e))) (q (q (w 0x1c042ce42a18016 0xfc41d1837b1c7e 0x283409f81b3033a 0x2c48082a1127e) (w 0x22ca150c10f0676 0x2c480826b13ee 0x9bc1508945021e 0x27640d542a1841a)) (q (w 0x43c106826b128a 0x2c480826f0542 0xef45f18f32841b 0x8ac0e88941027a) (w 0x83445984bf0136 0xa8402e87291296 0xcec00589010246 0x2724474413d84de)))))) (q (q (q (q (q (w 0x29a2106c7cd053e 0x26c30489d90356 0x48c49f820d1296 0x2520d5c00b1202) (w 0x31e20afc15f056e 0x57a106c70f0756 0x8344748be30b3a 0x52c00589010e5e)) (q (w 0x9ae19d810f141a 0xdec02e83a31df5 0x9ac4a587010e52 0x22cc087833b0356) (w 0x225400589011c5a 0x1d5a09ec26f027a 0x167409f41ab863e 0xf64375837a84d7))) (q (q (w 0xadc0af809501aa 0x17dc3ab415f8676 0x25ea137c7a314ee 0x1524253429f800e) (w 0x159400389708543 0x8c14f822b0542 0x1d3c78289bc8543 0xade2b2891f12e6)) (q (w 0x254c106816f1391 0x836333886082df 0xa7e14f8c751175 0x1d3c39e82d90d45) (w 0xb8618e83ab0e1e 0x2ee6ca80bb1b35 0x121c25680710f85 0xbbe6d7886880e3)))) (q (q (q (w 0x15dc316867102d1 0x143406a8dbd034e 0x3c6c2a4811709fa 0x5a46e9881a82d3) (w 0x98478d854b0046 0xcbc2b98ccf1532 0x1c1c08b8a490016 0x223c038843685eb)) (q (w 0xd3410b8221007a 0x834471831d121a 0x1674056867100e3 0xcb40488a330cba) (w 0x3ac2a5813f0e0e 0x151c48382f5115a 0x2c08b8057028a 0xc063a0859c85ff))) (q (q (w 0x2b4180807106ed 0x15040d18653012a 0x152c09f87070046 0x241c17a88ad01d6) (w 0x1be402b81450a8e 0x1efc43782ff066e 0xf42038c00b022e 0x45c03882ff81e6)) (q (w 0xd34647817c80e3 0x193c4868417048e 0x9cc13d82170482 0x28cc71f831905ca) (w 0x1c4043808f04c2 0x152c2a38901120e 0x15c09f81450a92 0x22b43838117003e))))) (q (q (q (q (w 0x5a200fc00b05ea 0x984095854b0046 0xcec58685cd1e36 0x2924005801f1036) (w 0x7e14f8707022e 0x22041208a5b1109 0x1fca038c9f51016 0x237464684cf121e)) (q (w 0x123424188050f02 0x20645058409091e 0x1c603887bf07fe 0x1efc43d82a1056d) (w 0x16b4038881f1172 0x17345248023164a 0x24437b88ed0e0e 0x26d4115837704c2))) (q (q (w 0x7c14f81170896 0x2afc281823280e3 0x18c460854b0e2a 0x98404886f7136a) (w 0x45c225822b06ee 0x21ea038c071053e 0x22e44b987bf0542 0x1c1c2e68a49103e)) (q (w 0x152c091809b04c2 0x182431d843d160a 0x93400f89b50456 0x112c32885ef06ee) (w 0x24437c8071022e 0x1747844087853e 0x173c3b38e3f0e32 0x20745268c8f043a)))) (q (q (q (w 0x16b420181230136 0x105c55a8dd5164a 0x2c142a5813d010e 0x24437c863b087a) (w 0x7c11586090c72 0x19442f78377049a 0x1c414f81170896 0x20643df8868827b)) (q (w 0x16b404389f5027a 0x194431d843d164a 0x7c52480710bde 0x24438385cd136a) (w 0x112c1bb8261049a 0x38fa038c29f022e 0x14ec0a184d903da 0x24437c80710a92))) (q (q (w 0x1c614f8707022e 0xa7c2a481171cb1 0x1740f68146810f 0x6bc0118bb68123) (w 0x24451980950e96 0x2afc19682610256 0x1c1c08b8549010e 0x50a043c071053e)) (q (w 0x7a048c29f022e 0x1c40d983a307e2 0x3bec00f40918122 0x4f602b80710746) (w 0x45c52486f10cfa 0xa7c37c84fd0e0e 0x7b625e805e82fb 0x15040f684bd1189))))))) (w 0x16408b870702fa 0x159414f80910a8e 0x7e0438585003e 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,38386973738387539285483545),(1,69825498636343),(3,2072629),(4,1823994135250616324),(5,12953510041),(7,102815948365981),(8,128657491853445),(9,15638241382),(10,100617126215782),(11,120409074008211),(12,128657491853459),(13,128657491853475),(14,8191345279406278180960),(15,7305734896039202824221),(16,16980599013),(17,13423403111),(20,663568504858214719061443706896),(21,1482796),(24,4630945797),(25,297273313695555637),(26,8412688192243150422153),(31,14362927207),(32,824254399589310608),(33,15369789542),(34,17114718310),(40,62870636594534725597626501),(41,5704785945),(44,116556756066369),(47,17047134334),(48,8560194570494498078865),(50,900803498022609028),(51,9076870068534930620518),(52,38386973738388089041428505),(54,619031984101550406202859692165),(56,104465886814294),(60,7933059333877948137574),(61,1044953324540158054),(64,222654191878160),(65,9076870068534930358374),(66,1071984267951915110),(67,100615582384214),(68,609136625364445089288950341687),(69,9076870065234516426854),(70,819750800901554279),(72,118759537975382),(73,1107986124788408467),(74,11678236816),(76,53332622319629),(77,1026937271796375576),(78,117111478550681),(79,116561655931021),(81,100067035111527),(88,837769594772398143),(89,74357387415896648360018022),(90,127557375934609),(92,1130529415317070011),(93,1031434828875178117),(94,15638012006),(96,314456719431473757373736460309),(104,382836206641291283),(105,7010587004609114628248),(110,3726679198787327926308),(114,16577388646),(118,250093812170479058623748546581),(119,1031441426146336871),(120,207993875130472238561800372228),(121,1908838),(128,1482810),(129,17046683700),(131,972888033719361672),(132,84023517550922875531362322),(133,16577650790),(136,9076770979995400216723),(140,945856537733341331),(143,963858841145106578),(144,1004420376862843026),(146,17114783846),(149,12282290278),(150,837725059920863261),(152,15235047526),(155,1044961019913592985),(156,9224389968582357172326),(157,138550613155986),(158,824242854515744854),(160,12148048019),(168,9335011857087903858753),(169,110513200857246),(171,77078245363381793302241437),(175,842273745699758224),(177,986392784549527711),(179,729663412841750553),(180,532374065768264935107841958035),(183,571992890763812893),(184,8117409663430666985626),(186,999917329072070758),(187,990912327095566493),(190,116010758905942),(196,140203773485158),(197,69822679621663),(198,1017916331868324003),(201,69822948196383),(202,3578965623612744343572),(207,118210990497894),(210,119988322805685196995837956),(212,100616522457190),(213,247607957088684275947154849796),(216,549702808319047067211792621721),(218,3800484182881995169835),(224,1044961021390299300),(225,436900845800628241),(231,2064565),(232,972894629782790297),(235,88521357631584),(237,95668317397088),(238,106114550341728),(239,9408681745840482754707),(241,88521223381088),(243,88521223315552),(244,106113677893728),(245,118760209064081),(247,106113677860960),(248,8154447287659701805158),(249,11208515686),(250,129208187396277),(253,4685770268035720323097),(255,262472608100382516163746652205),(258,1967557159286397832119031714529298),(260,1130520617008996485),(262,125905893793925),(263,128654404575399),(264,9224480046622017118371),(265,139103590695093),(266,119311307448416),(276,815240603466088476),(278,9224480051020600803506),(280,3800484189480675581997),(282,1031440325292630162),(283,11745419366),(286,100616522416272),(289,102816485318789),(290,110513871962265),(293,954846692409614360),(295,60480052568134),(297,7969961829224621981798),(300,38085000704554443385512009),(301,571991241496305699),(303,1031442525658071142),(305,1071967224515027046),(306,129757741351014),(307,1108014716520022118),(308,129207046316134),(309,1143998428059148424),(310,1044931882184286341),(311,2089303612808289086198388237680644),(312,824254950687408264),(320,8781695138458540515430),(321,74355948493304298526662741),(323,1135007166018084923),(324,139102919524565),(326,737829794609565677363315097612),(328,436884901942714397),(330,3837359656632313913361),(332,9224430487233363329187),(335,14362796118),(339,29140078239749),(344,70729687574824625701625989),(346,46732801318917),(348,3984960646213118894125),(349,2072672),(350,69823350890528),(354,9335047913917569835025),(355,60480119693379),(357,684616968858951735),(358,35737819283503),(364,69822948196399),(368,38385830035748620886835224),(369,34636696854548),(371,131407210209416),(373,59848469349196826644217880),(374,131403183644834),(375,6641516999751529562140),(377,16912916534),(382,69825498669118),(383,824242854515744870),(386,10469416988),(387,106115624181920),(388,499958389288804420),(391,11073413173),(395,12953460894),(402,15369347174),(404,1130529414847176891),(424,102815948365926),(425,8191322758109136601190),(430,16912916538),(431,3800421132487614685207),(435,861635587262143582095725035548),(436,572004985794387993),(438,17114816570),(440,129205167038566),(441,1139548159443837101),(442,468429891147571245),(443,104465886920854),(446,824255495677354004),(447,2576118579381229348582729999130628),(448,855784546460942438),(454,454910296507981849),(455,38387896044061079367925786),(459,1031442519617773607),(462,9076829505347931750502),(467,2435262984144590053401),(468,53330676506655),(476,32439284260889),(478,119311307055200),(479,855786745819873382),(482,1581152),(483,1031424930250555494),(484,38083487868852574695440400),(486,869297544165146778),(489,106115691372688),(495,1783461189855322142),(497,140200551833744),(499,1044943977483362406),(508,3837386685926860963862),(514,17114234932),(515,121510330343520),(516,108312768168068),(517,109412279795844),(518,117112149655684),(519,125909316288644),(521,38387896264766051968630826),(524,12886384704),(526,14647169694375189192722),(527,138550613262482),(528,11953868503918762827780),(529,4685770268035317473305),(530,1053962173867958469),(532,8449626716386238865554),(535,3984965149814423920645),(540,1004356048922353693),(541,1026932878649892996),(544,179226167279687),(545,139100301033524),(546,179227241136199),(547,1126025815219691622),(548,14362935495),(549,104465886789734),(550,100615918256230),(554,1135006620423036991),(556,30225580658763285592686596),(558,138550679347220),(563,382836208453320729),(564,130855172620390),(565,125906363768934),(566,968391031362732128),(567,12885426228),(569,579426064126848921316006887557),(572,2089056),(573,121509793472608),(575,1824016129241743426),(576,139104060407995),(580,121510330736736),(582,120407396073604),(585,130857253134438),(588,53332622811168),(589,490949539156009030),(590,65965413987461547400737329301910863876),(591,116010624893074),(594,663550369827195340507324743684),(597,90170154450968),(599,83017289097269),(601,14967087200),(602,100616253915238),(603,71334482607099954548801669),(604,8523522113),(605,4021867639112643133484),(607,15369412755),(608,262470492258837264976979705860),(609,3837283095438648811537),(610,1044961019913699491),(611,463922444504809545),(612,292768063659679761),(615,240180317295729885812147503108),(617,1513254010118275088),(618,1513262256791060496),(619,9335083942173625352294),(622,14027399264),(623,1062977069368344687),(624,9408803348528047005798),(625,941364485729419361),(629,9335106465120168116248),(633,14942268070955837972498),(639,8634121187518869840077),(641,125909249630341),(642,14832771168),(643,122605680648262),(645,7969961801734012739720),(647,172883715272957970601425180759861584084996),(649,119310501748832),(651,436878302859436054),(657,9408965512753544044734),(661,53332622934033),(665,4058752127208773902383),(668,139103590187110),(671,15369535661),(673,119311441764448),(678,121510733455456),(679,121510732996704),(681,9335106463470297022591),(682,977398781112287329),(683,125907370434662),(684,977398780306587745),(685,104465887019110),(690,53332018634781),(694,1004424227301081185),(695,9076793500193768792262),(696,108312969625746),(698,9335110974766774091947),(703,572010485097168925),(704,14228562004),(707,1144036915261194337),(708,12148056108),(709,3579051173862111911956),(712,1144036915529629793),(716,9298154428528259072097),(717,1139532208202743836),(718,139648782508177),(719,999919528095211677),(720,9076766468696171503718),(725,10847257528572945293358),(727,30240126771225),(733,110512596877470),(736,125908377215149),(737,12913288357382577635358),(738,8449595192838920413280),(739,1031434278112747622),(740,8560320698775345209508),(744,163424709612943488351884935172),(745,217706389553168),(746,1783483732595408962),(747,1139531664553967660),(748,1139541562978074800),(749,454892702778204165),(755,215507366297616),(756,224853215133712),(757,1837526928123854914),(760,9408947493956987895987),(762,1769972933713297474),(764,1058473471150235812),(765,8154420250116200046739),(766,1108016365787439206),(769,311979932621640291904712245264),(770,626472017155182905445623824486),(771,104465887002726),(774,1806001730732261442),(778,1751958535203815490),(782,32039854976030799500132368),(787,9408947487359381135462),(788,572010484828921908),(791,986380137414033510),(792,138552692711449),(793,9334782164709875376193),(799,1765480877145907216),(800,59380608049219),(801,572024229395660831),(802,1783495275789672464),(803,12214337590),(804,106115691405456),(805,34088551882774),(806,7859155243649081778323),(812,11879686302),(813,140200551866512),(815,70125667436400930001584260),(816,990909028560691332),(817,120409074065540),(825,215421515808933400127878594564),(831,1450142),(837,9076856556085908562098),(840,269901457261869364899290955780),(841,391848905669009433),(842,3911101602428839280644),(844,130307497607301),(845,15906676780),(850,14227767348),(851,8560320691627646886052),(852,8117549279966917795987),(853,1135037413527871660),(856,108314177724548),(857,12282404908),(859,106114617475174),(860,1648386740300103726),(861,968380035039117456),(864,139098421985304),(866,22971287808256118655918084),(867,972895728690266265),(873,14499438113599665651716),(874,15089733919009159716885),(879,2072640),(894,106114550341785),(897,990909026882699396),(898,65289927305007551975219255),(900,9224480048271284650086),(906,95668317429913),(907,163424105150033683786210869252),(908,15053020599040051159106),(915,32040260867454665727688722),(916,1148518522240049296),(920,990912327095525533),(922,4649079464410648657936),(924,314470018906856187842930130960),(931,544517586435401577992574348369483201396754),(938,1842025578270933025),(939,30225580658762185879732228),(941,1769950939722170372),(942,222849155601905811259270512644),(943,1787965338231652356),(944,1805979736741134340),(945,220701673461628944),(946,314468809833462620625153024016),(947,1842008533760098308),(948,3984965149814424313933),(951,3252489),(952,3350793),(953,3556974611),(954,3219725),(956,255035597656455968619560566788),(957,3542139695506580029456),(958,14757800630218742456338),(959,1148548761762881719),(960,5704687635),(961,32039854976030798694727684),(962,3579091739247060246597),(964,9224241334399142150288),(965,125357748953229),(966,15906676954),(968,1031445275242733732),(969,118761685950660),(972,34636696854536),(973,32039965719555534158839836),(974,359033743667864827568477904900),(976,3252517),(978,1648386740300103743),(979,110513872101478),(981,3252519),(982,9076816006643677257830),(984,3350823),(985,3219755),(986,959382182840967301),(987,1031448573777617060),(988,106115422937190),(990,53332622581777),(991,783712657094131845),(992,14647120165776485146642),(994,110512731095193),(995,9224241334399142281360),(996,1107988324952621200),(997,3252549),(998,1148520721598849171),(999,3252551),(1000,13423353928),(1001,783714856452989024),(1003,8560248627436069265541),(1004,65592084716189600811827259),(1006,297273313494229045),(1007,3187055),(1008,495452590436966473),(1012,3219805),(1013,2555846084784310705146827488018448),(1014,135255702298726),(1016,127555093987430),(1020,1144009973669544089),(1023,1581182),(1029,729668911339962396),(1032,120960709206169),(1034,12550840364),(1036,810737003167514676),(1037,864780198695960640),(1038,2080894),(1039,954852191243370580),(1041,9224241334398873657488),(1042,571993440922296373),(1044,572010484828872721),(1046,571991241227755547),(1050,729666712316706840),(1052,427876053152079903),(1064,138549337931908),(1065,8559901795280186941477),(1067,2693544428269966901268),(1072,1044961019443748997),(1100,990887036516016261),(1105,572010485164548127),(1112,1139532766214004890),(1129,1026932878649893029),(1130,3984965150914137309189),(1132,8412688192243150037129),(1134,5704687621),(1136,140204713017564),(1139,7859218299540953260168),(1147,1148518520830763155),(1166,8412706208291128672397),(1168,120960574849203),(1172,247725469846380563),(1175,314456719542172236214503251989),(1176,436889297707253777),(1178,135802438246554),(1180,549497985189953586),(1182,9076816018191502762162),(1187,69826370822199),(1192,8412706206641659904141),(1193,69823350923296),(1197,1135035763789561884),(1201,1135036311263821868),(1203,55011733174674518505136152),(1206,896319142197739652),(1211,391847256401567769),(1212,391858251786084374),(1226,436899197472735261),(1228,436896996973273119),(1235,12148162733),(1239,30240126828564),(1241,3691421716),(1243,3959857188),(1245,1819510327638024226),(1246,53330676531229),(1248,9224480046622621261971),(1249,626473226376195470598019317938),(1250,15369412786),(1251,53330676531225),(1252,3959857172),(1253,127554490146961),(1254,139103590695085),(1255,905320293131681831),(1256,1107991623756079127),(1257,55528894382125),(1261,3763523139640452431888),(1265,12550840484),(1266,9076798002144061595846),(1267,1139548160517644445),(1268,9076798002144061595798),(1269,572010485164728352),(1275,1482899),(1277,69823350890544),(1278,572011034249224245),(1281,69825297080375),(1283,74357018553099709329178777),(1286,959364587500781715),(1288,56631627382820),(1290,490945691066671136),(1291,1139540462862246052),(1294,11878793260),(1296,27204003916433218269806615),(1299,124809067012292),(1300,120960977666261),(1301,1482915),(1302,1062978720045375689),(1307,104465886896278),(1311,34088551882790),(1316,135252212474006),(1318,3837377684774920298501),(1321,128105184821300),(1325,139103590695076),(1329,1044961019913592968),(1332,15369347208),(1335,1107991623756079254),(1336,127555161317512),(1339,463926292795432998),(1340,124809335472341),(1342,130306423800013),(1344,9298113829601494147092),(1345,16845856894),(1347,54429986775078),(1354,1787965339506991108),(1357,1044940128723001480),(1363,69822948237334),(1365,571991241496346666),(1367,468414498119122961),(1373,32439150084116),(1377,59380540940324),(1378,129208187396292),(1380,990912329042010308),(1383,1044961022799683717),(1384,139102919499972),(1385,8449599696438547857613),(1388,46732801245209),(1391,1724168240718031729039991730528277),(1398,135252682399907),(1402,1031445275377049801),(1405,3726679198787327926301),(1411,486445941273698372),(1413,35738288889881),(1414,118209782268051),(1416,53330676416541),(1417,292766415063498790),(1421,55529297059885),(1423,391847256133091353),(1428,3691421732),(1434,1130507972357013670),(1436,55529028624429),(1440,120960709206217),(1441,29140413816857),(1443,1139528917520556189),(1444,30240126844950),(1445,139104999932013),(1449,247711724743057416),(1452,1751936541212688388),(1454,53332421566534),(1456,1044945626281066641),(1459,842269898952695948),(1469,129208187396260),(1470,15772459172),(1471,436896998315434013),(1473,463918596079820822),(1477,9076798002144061104275),(1479,8560262142083443769353),(1490,314468810017979606455774724112),(1491,7969714099899706302514),(1495,414377898519330841),(1496,842273747243393177),(1497,1058450378587521197),(1498,1058450378587562157),(1500,8191327264456065925175),(1502,8080475632439965982867),(1503,1482885),(1504,1126004372998037667),(1509,9408965512754617630815),(1510,46733204037657),(1517,495453140528439334),(1518,1112518865903722669),(1519,8191345281055680061597),(1520,8043699254927503499411),(1521,7859155249146639884435),(1523,619044377214654560521313239220),(1525,70730573135648049870733469),(1535,571991241227903023),(1538,1135006623913361540),(1540,46732801359897),(1542,1053962173263904832),(1543,1053962173263806516),(1545,15906586797),(1547,314468810091802611547631894544),(1548,9224362949183414984863),(1549,463926291855884326),(1552,314468810091802614296880889902),(1556,8560320698774204096645),(1557,572010484828979259),(1562,572010484829003835),(1566,571992890763616281),(1567,139103993372892),(1570,69825498406943),(1571,53332421550100),(1573,69825297129531),(1578,212945636025510547506212257796),(1583,1139548160047939757),(1594,1499317),(1600,53330676416537),(1602,866596112242180292797012377630),(1606,138554170360012),(1608,15053110669932885622814),(1610,436884899660742664),(1611,6174711875),(1616,4686022466316049661978),(1618,9335106465120168443968),(1620,16845996219),(1622,486447590608248900),(1627,549500184615862322),(1628,3984965149814021595204),(1629,572024230268117079),(1632,1769950941131726852),(1634,980480551153514194351503556624),(1636,1058448727910678691),(1637,38387453524891685003911241),(1644,571992890495377430),(1647,76171550863545237931008132),(1651,53330676473887),(1652,959382182841319577),(1653,1876149),(1662,972894631594893445),(1665,4058752127208035762198),(1667,990910679707459780),(1671,954846687443263509),(1673,887268507200036962),(1678,127556570628229),(1681,65289410742128095838478472),(1682,486445941139087396),(1685,262472608284899501994368417808),(1689,58337164622344032837402711),(1694,19949268479188367631859716),(1695,1135017064173068359),(1697,29140413898787),(1701,53332622319625),(1703,468430992672432175),(1706,139104999809181),(1707,91882088771732427979923472),(1709,468429891147571236),(1710,3557007379),(1712,454910296507981844),(1713,14610258206123582955552),(1719,118757927362696),(1721,12483280954),(1729,7084364974254185283648),(1734,12214255668),(1738,125907571703941),(1749,720662262378012805),(1750,887305894756647045),(1751,86321931665553),(1754,3837359656632179630088),(1757,436899746289295377),(1759,842269349196890252),(1762,135252481073327),(1763,32439150026777),(1764,1107991623756079270),(1767,1031443076219551945),(1772,1031449123533430937),(1773,8707908163813036957892),(1774,1062977070777917636),(1778,71335183677961896250147016),(1784,1058471821681655972),(1787,69827176415279),(1789,12953567392),(1790,55528894341140),(1791,486444290798067732),(1792,12953501750),(1794,1031445275242553477),(1798,1532085),(1800,69822948237350),(1804,35738087776304),(1805,486445391383273517),(1806,90716957892709),(1812,9076798001594171441305),(1815,1053968221517553861),(1823,855784545118765200),(1825,128657693253660),(1836,118757524684933),(1839,905319193217540233),(1840,972865490711093381),(1841,619044377030187124733630783666),(1853,1139528917520195737),(1854,9408830389920846012573),(1860,1031443076219551877),(1864,1139539363417530501),(1870,3837386685926861209608),(1876,1139523416405287045),(1880,572010483352559645),(1888,69825498456095),(1889,32946327961800136819097604),(1908,139105000005852),(1909,842260552030036108),(1931,47833453600787),(1932,572010484829143062),(1935,8449581680390435315910),(1947,6752080344761529720905),(1948,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f614f81170279 0x16444058daf07c5 0x4f440f848d003e 0x2442a380871492) (w 0x1c1c0be8541035e 0x7e038829f022e 0x21e45c80591189 0xcec586826102d1)) (q (w 0x7e14f801f00e2 0x292458682ff0815 0x152c00f80230256 0xa7c08b87070122) (w 0xf5c3ec88aa803f 0x4fc0d0859d012a 0xe8c00f8087118a 0x1c62028e5900ae))) (q (q (w 0x2314048cc351155 0x22ca09ec01f022f 0x16740a385511e72 0x4f41ec809500ba) (w 0x12d43808087118a 0x2f8a0a3c01f1492 0x69c04a83e50b3a 0x1c040438169941a)) (q (w 0x51c40c833b0126 0x45a038c0710016 0x7c03883d707c2 0xf643fc813e80e3) (w 0x98440c813d00ae 0x21c0b4807104ba 0x1c41b582610016 0xe1436e838a80e3)))) (q (q (q (w 0x1c62028070822f 0x4f637086d90711 0x50c09f80630aa9 0x206427c8118828f) (w 0x21a417787bf012a 0x1abc0c3861c8233 0x38fc24c81c30d6a 0x23142ce85b51996)) (q (w 0x7c4ca844b115e 0x1d0c356863c82d3 0x195400f843f0346 0x90401e417d8e02) (w 0x29dc45f403d886a 0x5f471f80ad007a 0x5a4380837b0de6 0x5142a888b30caa))) (q (q (w 0xddc1268057027e 0x71400f80710896 0x2b602e826a807b 0x2314056815f0121) (w 0x206419d837b0e02 0x7c0388a37007a 0x7c2908146807b 0x22fc3288bda8123)) (q (w 0x15c0a285550a06 0xcec3a188190d5a 0x1c0439486f70de6 0x148404881a3010e) (w 0x112c1bb824d146e 0x1c471f803d003e 0x1ab421c8742828f 0x22fc32885ef0c72))))) (q (q (q (q (w 0x206445c85551b2a 0x1c041bd86f30676 0x2440568145016e 0x28dc01e814700ba) (w 0x112c2908377049a 0x24201ec01f00e2 0xf443481190e2a 0x1c451b837704c2)) (q (w 0x26c20288c4807b 0x2e0c2ab40718246 0x24629084491166 0x90405d823d04f1) (w 0xf1c531803f1032 0x148404880630cd2 0x44c08780f5003e 0x1c601e88b900e2))) (q (q (w 0x1c041f185f10e51 0x9cc3378e1c8123 0x24404b805d0fd6 0x14c435685ad0b6e) (w 0x29dc21f824d1a06 0x148445984e10cfe 0x22fc01e811301ea 0x19ac00f864f0e5e)) (q (w 0x206412e80b4815b 0x1742a887d708ea 0x93418a827a816b 0xfc05a88b314ee) (w 0x1c401e810f0a42 0x2d602e88bf003e 0xf4089852109c2 0x24205bc0ad003e)))) (q (q (q (w 0x3474173851d0ada 0x2bb437c881900ae 0x2541f1872904c2 0x148438080ad016e) (w 0xf4089810f003e 0x19fc13d407180e2 0x3ce41f3409184c2 0x15c22488b31032)) (q (w 0x7c290809100c6 0x156c79c8a528123 0x22ac19b83d7015b 0x44c0878091186a) (w 0x7c03888c5007a 0xcdc1d180ac8123 0x30d436d88ab0e7a 0x16d401e80f50a5a))) (q (q (w 0x1c600f8071118a 0x17403880b50899 0xf40898091012a 0x4dc430881880e3) (w 0x44c03886670cfe 0x230a01ec03d021e 0x10201ec03d0576 0xf8c37b83770c4e)) (q (w 0x39400f85210e52 0x137400e40718256 0x2462088a10803b 0x21b2045c4490115) (w 0x1f12056ce191622 0x348c73040b58616 0x1aaa05bc551085a 0xc5c5b040bb95a2)))))) (q (q (q (q (q (w 0x36b2087c3d507a6 0x34c49a403b8076 0x44e19b8dc901a7 0x46623b8545007d) (w 0x1f020a3c66904f9 0x2b220afc0cd01fe 0x1acc44441698b26 0x61e2a881d082fb)) (q (w 0x1ea0d0c6010f6d 0xcbc24f407b817a 0x1c0be41a389f2 0x1d14453417d914a) (w 0x6be22c826e834f 0xc7c19080311d85 0xc61a38d5b1a4a 0x1dcc69e831f1a85))) (q (q (w 0x37743458e2e83db 0x8ae33386eb09ee 0x18dc31d82dd04a9 0xb7c16983ee8467) (w 0x91e2a18d06847b 0x4aa11ec23d0d71 0x43a12ec24d17b6 0x1c22087c12b017a)) (q (w 0xc9c494426b8042 0x9e6022874284df 0x1d1415d8003114d 0x22740be888b114a) (w 0x8d41ab429f9022 0xa863a288a4846b 0xade0be8b1f1115 0x117c10080490ba1)))) (q (q (q (w 0x52c21e838f155e 0xb742d685790a82 0x1cec39e80f5072e 0x1c3c44883651c22) (w 0x222c1dd82b7113a 0x1bcc331888d02fa 0x186439640498632 0x12445280210df6)) (q (w 0x10d4208829f108a 0x12615088a709ee 0x229402486e71dd1 0x4c31040499c5e) (w 0x18242eb42b78086 0x227427a851c85cb 0x5f444580490006 0x33641e2888e85cf))) (q (q (w 0x227407f82351112 0x147427c817d1116 0x211417382471242 0x1bea024c049053e) (w 0x229a11ac601067a 0x2222024c0490542 0x1d244474247800e 0x3fc3498aa7114e)) (q (w 0x276a150c17d1116 0x118c22d804b0c6a 0xb7432b83091842 0xb9c208851c85cf) (w 0x251c50187050a86 0x13d43a288a71c22 0x22441dc82a1113a 0x211402488a1089e))))) (q (q (q (q (w 0xb9e0be888b053e 0x147453e88d306ad 0x1cb422784f505df 0x223419880490e36) (w 0xb2c15d42e785ce 0x22740d3817d1116 0x69e123829f05ce 0x1d0a123c4af027d)) (q (w 0x24428d41898312 0x5f470c888a8123 0xb9e029809a8597 0x1d5a17ac02b1111) (w 0xd1c0fc88dd0f02 0xc8c448860905ea 0x174a17fc17d1116 0x339c1f8841d014a))) (q (q (w 0xe941918781068e 0xb3c17f88a105ea 0xc8c448889b06c6 0x222c15d82cb074a) (w 0x169c14f42cb82fa 0x674006816a853f 0x12440c281830876 0x14740d3878b090e)) (q (w 0x169c5a384f5112a 0x34150889c801b 0x3614f88450706 0x12444a823f0f21) (w 0x169c444800d187e 0xa4443382cb0fba 0x5f444588910576 0x1260318146801b)))) (q (q (q (w 0x4d2006c00d1149 0x9e210802f004e 0x3ec41685b90335 0x1c7068888805f) (w 0xd92006c00d111a 0x19d465b40fb875e 0x5ae10a85c4828f 0x5f627a85430a31)) (q (w 0x522006c00d1149 0xba0cdc51303de 0x223a017c1b90786 0x36452800d0ea2) (w 0x69e391833d0531 0x2220dcc4f50ab1 0x1c45640898e1e 0x9ce11b827283df))) (q (q (w 0xa6628e81b90a3d 0xa7e45486291175 0x3242b5821f0eb9 0x96c39e8c45068e) (w 0x1c3c18d8aa70712 0x68611781a08193 0x6a407282630115 0x75c3e9408b8262)) (q (w 0x20342d985f48353 0xb7460b86b90e6a 0x75e2f78c1b0c6e 0x5ec2b580c30d21) (w 0x184c11182ad02f2 0x17bc32b81d708a2 0x1cd20ebc6870d0a 0xaac1f981990e6e))))))) (q (q (q (q (q (q (w 0xb1c60d861305ba 0x17840eb84030802 0x1a142f781c50bca 0x285a0ebc6571b76) (w 0x325c438891f0b4e 0x85c499868303ae 0x10043098221115e 0x23920ebc6570bde)) (q (w 0x12041f9805f0756 0x75c2bd85dd11c2 0x116c11082ab115e 0x100c20089330c26) (w 0x17e34186570bde 0xfda0ebc2db04a9 0x195c30786130556 0xb7c29942638bde))) (q (q (w 0xab63a288648543 0xa841f742c790c6 0x7340dd85e70597 0xb6e00f84aa859f) (w 0x235c45d8e190201 0x386447c41019cf6 0x40446188df13c6 0x383405641018d4a)) (q (w 0x2b6080886910d6 0x2b442489fb058d 0x15f428440ad85b6 0x2b421f8b5c8203) (w 0x17d43ad84f10202 0x98c0e281cb059e 0xaac342868700be 0x85c11082230436)))) (q (q (q (w 0x17bc32b86130c1e 0xfcc6dd876480bf 0x1fdc3aa86b90b1a 0x17d430685eb101a) (w 0xfdc0e686c484c7 0x32c29742c79332 0xb1c69e84ef028e 0x19dc56182b30436)) (q (w 0x105c20082630d0a 0x2d7402f841b082a 0x17bc21f863705ba 0x131a159c65714ee) (w 0x13bc040852f032e 0xb741198d3d0f5e 0x51a040c43f0c6e 0x179c3ad8cc109de))) (q (q (w 0x2d74040899903fe 0x7fe21f863705ba 0x34ac3fb875506cd 0x2b0c342860d0bd6) (w 0xacc17d81ff03f2 0x106c20a84170802 0x18dc16e8b5d00be 0x195c53b85ef087e)) (q (w 0x1634451861c8567 0x20343fb82fb0d72 0x98e2fa860d04c6 0x178c163c19907e1) (w 0x6ec673823308a2 0x13446a580aa859f 0x179c04c82fb039a 0x1ea43fd82cf0b86))))) (q (q (q (q (w 0x1b4c06681468133 0xfac22882331982 0x1eac2e185e10bbe 0x1abc2f485d31006) (w 0x2ae6dd84010eb6 0x2ac0dd82c70bc1 0x1fa42c68dbb0052 0x2b0c10d80990eea)) (q (w 0x19dc35782b30836 0x100420b841504c6 0x1a1432b85ef00be 0x100420a841704c6) (w 0x7342f3402980be 0x114411940998376 0x2ae0cc83af0bc6 0x1344131c55f0bc5))) (q (q (w 0x191435c42c79b76 0x80c60d42cf901e 0x158c2b084510dca 0x16cc05585e10bc6) (w 0x8ca055c6570bde 0x11443728c1b0406 0xec42f085e30ac2 0x2ac39a87370e66)) (q (w 0x11f42f782cf0f56 0xfc4055c657058e 0x15843c242c780be 0x81c10086e51836) (w 0x8062f7828d055e 0x80410b82210159 0x1c3439e83eb0756 0x1cd436287b30b62)))) (q (q (q (w 0x6ec0e681cb0132 0x105c014847d058e 0x17c20a82b30836 0x15a42b185de8053) (w 0x80c66082548403 0x159c2b085de840f 0x6ec3aa8c90851b 0x1c2c2c685e50bbe)) (q (w 0x8063f482010bea 0xa9410b8c810159 0x1a1433c82b91586 0x81c372828d0bea) (w 0x114410086390836 0x105415980290c6e 0x17bc02f8401082e 0x325405642af8cae))) (q (q (w 0x2b656182a5042e 0x33434286791bfa 0xa3427985f5018e 0x2b433c428d8bde) (w 0x1792056c5ef0d0a 0x7342e9426384c6 0x2b42f582630376 0x80c3ad83210196)) (q (w 0x1eac3d8828d0dca 0x100410082af0f5e 0xacc20d8415082e 0x18dc22984510c72) (w 0x195c02f85ef0052 0x339c17d85e6815b 0x86c12a809907ee 0x1fdc30686851586)))))) (q (q (q (q (q (w 0x2642f282630b1a 0x18e422880ad0f52 0x17bc32b80290c6e 0x17c20a84170802) (w 0xbe42f782ca8053 0x18da014c6570052 0x2c4401440ad88a2 0x178c39b85c28197)) (q (w 0x29dc31c8451058e 0xa40e2805f1836 0xbec17c85e91006 0x8062f786570196) (w 0x51c06380cf02e5 0x170c2f184510c6e 0x9543af81ff0762 0x1a14561821b0552))) (q (q (w 0x17a440184150c3a 0xa40e28201040e 0xbec2e987ab0bce 0x100420d80cb05f2) (w 0x33e2f7865700be 0x17bc13180ab0159 0x51c2fa40ab8cae 0x5cc3d480c5018e)) (q (w 0x86c15482551a7a 0x17d440687a4815b 0x18dc0568ac30d0a 0x6442f184511836) (w 0x33c7608ce70332 0x105420085ef0156 0x71432b805f0836 0x26f406582f90052)))) (q (q (q (w 0x1a1c2fa40298052 0xec4081405f8d0a 0x12cc28c40ab9672 0xaec46f870713ca) (w 0x2b6011854309ea 0x113c05682bb12e1 0xa423c80ab0052 0x2ac15d897a8157)) (q (w 0xfda055c02907e2 0x3cda055c0ab0462 0xaec4c888df0e6e 0x10fc31b802908f2) (w 0x195c1f880ab0bde 0x1c341da873c8157 0x1a1402f86b90b7a 0x195c31b8ac30ef6))) (q (q (w 0x100417c843f0bde 0x13543f187df0fca 0x131a056c029082a 0x1dbc02f8cc509da) (w 0x1a1420a84010eda 0x13b407e861c818b 0x32e21f84c70a62 0x1cd440685bd00bd)) (q (w 0x1340658ba5047a 0x2b0c2308685018a 0x10fc2f786570c6e 0x106c20a840105f2) (w 0x14ba056ca11015a 0x1dbc3af804d01f2 0x13466284c6809b 0x1054200843f0d2a))))) (q (q (q (q (w 0x1d7c08285d2809b 0x10fc263853109de 0xd941d785d2818b 0x1b8c27785250ebe) (w 0x51c1af852e8197 0x18dc02680c50196 0x100453b8081087e 0x1f92026c6570bde)) (q (w 0x13540cc81970da6 0x134230877b018a 0x10fc20084150102 0x183c2f7865714ee) (w 0x2b4111821b0556 0xa42f7865705f2 0x11840538132809b 0x110c46140818096))) (q (q (w 0x28ac4fb8228814f 0xa6c1748082815b 0x102431040c585da 0x33e1ee83988197) (w 0x211a07cc30d0019 0x4ac059410380a6 0x14ac2f340b38b8e 0x196c3a141739bee)) (q (w 0xeec55541918e42 0x195c45941978646 0x11ac2ad41ff917e 0x80e538808c8403) (w 0x102a103c23b0019 0x8a600d80110032 0x2f720b1c3cf02c5 0xf445442318cce)))) (q (q (q (w 0x28fc16a81168477 0x198c37d4117876e 0xa360108ee884ab 0xb8214dcc5f0019) (w 0xaec431416f82de 0x1a3434e8552854b 0x2b0c10580848557 0xbbc10b84650ae2)) (q (w 0x1a0c1ab89c30176 0x217c2a9801709ee 0x1a7439586c90da2 0x1c6c125868d0d2e) (w 0xfa415188630662 0x210c63a8966810b 0x1c6c152824b13ce 0xdca042c08510c6))) (q (q (w 0xa4c0b28be109d6 0x2f041cc839b02a2 0x90c43183310e36 0x2ee1258085001a) (w 0x210c007864d02a1 0xe8c1f881b3038a 0x21400682430176 0x21643182a50496)) (q (w 0x218c0428007108d 0x84c2ff84ea810b 0x211c431824b051a 0x213c042884b02de) (w 0xeac4de82a48177 0x6120a8c0851096 0x6cc27a8b4712a2 0x169c61583f110b6)))))))) (q (q (q (q (q (q (q (w 0xeac05d81511086 0xa9443180851096 0x88401840858496 0x80205dc6510052) (w 0x214156410f821e 0x21442641518d82 0x1cec12687ac82cb 0x17a43f342019c22)) (q (w 0x90e64285e28417 0x2f403d87d70cbd 0x42c2d0819f00c6 0xa3615f800c8497) (w 0x28fa152c1991071 0x32156c2dd05be 0x764363428f851e 0xeec06442af811e))) (q (q (w 0xe8c3ce86488193 0x36606c8b528567 0x3215cce5f08e1 0x8e400642bf8616) (w 0xb1e34f800c8473 0x32165c6a10019 0xb2400642cf8d1e 0xb06160800c8593)) (q (w 0x3203bc0770019 0xa8c14e42c38586 0x1ce039800c853b 0x32149c2930019) (w 0x29a4006406f80de 0xb7e5da800c85b7 0x32170c6590019 0x2ec400642e996ce)))) (q (q (q (w 0xbbe183800c85db 0x83a17accdf0019 0xa8c00b420f8546 0xbfe5e0800c802f) (w 0x32180cc130019 0xc94006400f801e 0xc26353800c860f 0x320b8c1710019)) (q (w 0x14fc006430b8b82 0xc562fc800c861b 0x32191c5fb0019 0x1b400643259b7e) (w 0xc9e4d3800c80db 0x32196c9cd0019 0x226400643398e62 0xd7e1b8800c869b))) (q (q (w 0x321a8c3510019 0x1aa400643679766 0xdbe1b9800c86d7 0x320efc1df0019) (w 0x9c400640b5816a 0x31615180c484e3 0x32136c26d0019 0x5dc1b5400d8462)) (q (w 0x59e0b3883482ef 0x6e00d80190022 0xfc46a780a51aad 0x8c632885ef07de) (w 0x9ea063c0c70ef9 0x18c443142038406 0xa8e26d859884f7 0x376a07dc10501f5))))) (q (q (q (q (w 0xc6c32341058d36 0x3943f6436b87d2 0xdce189837c86e3 0xe16344847f1011) (w 0xe1a1c7c7111271 0x45c16a814d0e26 0xe941b1825700fe 0x272c038407f863a)) (q (w 0x197a038c0f30256 0x2f4031807b0b42 0x1e627a807880f7 0x21a208bc59b02f9) (w 0x5ba056c0ad060a 0x1a6c132414d83f6 0x25ec4bb88f882df 0x7a4056425790c6))) (q (q (w 0x50c02e804083d3 0x2b2020c1db0292 0x17412342d5880e 0x42c03d42478c92) (w 0x10a427c8ce880f7 0x8414d43058856 0xe1e12887168537 0x237a1cbc0570815)) (q (w 0x281c23943a18016 0x9a4085819f00f6 0x1ee2a580630cd6 0x9a627a85451b9d) (w 0x1c520bbc32302ed 0xc4bd43238d7e 0x22a470d88da876f 0x12441678699076e)))) (q (q (q (w 0x8c714868d0d06 0xcdc37c86ed0f6a 0x1bdc19186810662 0x164438a82970de6) (w 0x12440e981e30e5e 0x1a6404d8910876f 0x78409183b70d1a 0x1bdc19186810922)) (q (w 0xede38a82970de6 0x1a644c48e1b1185 0xb3e3418491059e 0xb3a1dcc2390649) (w 0x1bcc37b86810662 0x1d1438a82970646 0xee214bc3b7103a 0x3cc04142cf80e6))) (q (q (w 0xa5c37686f7046e 0x248214bc7150646 0x167c00884330b4a 0x1ed45f585470b0e) (w 0x1be4091881d0136 0x1d1414b81e303a6 0x5740c1803714b6 0xa5c74886f70022)) (q (w 0xcc40f786f31aaa 0x19fc10641e383c2 0x2ca446f41d383a6 0xcdc19888c30442) (w 0xb3c0f181d31312 0x8e414641d38e2a 0x5fc1ca8eeb05c2 0x36aa0f1c07303a6)))))) (q (q (q (q (q (w 0x8e632d820d8722 0x52409f85350241 0x101c1de85188243 0x15e02b8120827f) (w 0x15a090c20d0c91 0x15e0e9833f066e 0x188a106c6670c41 0x12da14bc6f7061e)) (q (w 0x1b3435e801100ea 0x1bb411c87430d92 0x2ee2167c59f0de6 0xc1d8897b0a8e) (w 0x74c167881d11be 0x25c2167c33700ae 0x187c4c4432380b2 0x1bdc4e98347042e))) (q (q (w 0x1d0c36586c90632 0xb3c191881d0472 0xcc437986ed1186 0x78e02b81e303a6) (w 0x8c2a042398e8a 0xd942a580f509ae 0x18a41d888bb1772 0x207404d80071152)) (q (w 0x1bb418c81230472 0x15c19883370df2 0x8e60e981e31d52 0x169c49080390309) (w 0x78e0e981e30472 0x26c40e86bd0321 0x1d4008806b0dda 0x37c437c8bdf030a)))) (q (q (q (w 0x1d401b80390022 0x1bdc0918bdf030a 0x78c09f805703a6 0x9045be40378df2) (w 0x15e23c881c8073 0x153c23d80390021 0x15a008c1e3006e 0x78c09f80110136)) (q (w 0x2442008c6f90246 0x37ec4884037878a 0x244201cc1d30022 0x440e980390242) (w 0xe419881ee8073 0x4601c87510022 0x4440c800710a1 0x46198833f067a))) (q (q (w 0x1c9a01cc10b0891 0xe2c195860f050a 0x22c40a58389027a 0x157412d873d0b5a) (w 0x9ec488406b8e1e 0x37c16a817c80eb 0x2b4a090c3490137 0x1c3c100413d8912)) (q (w 0x2b209fc6eb0dea 0xcdc49e414b8b2a 0x74e2cb80ac8323 0x78e4bd800311bd) (w 0x134a08cc11908e1 0x61405642018416 0xef42a685188417 0x1bcc59a423989ee))))) (q (q (q (q (w 0x92e2a8824a84b7 0xb44142c0a10ec5 0x2c2c1fb813505c6 0x4cc2658b8e859f) (w 0x94c2d680f50bc6 0x13d405e8175033e 0x1bd409e43238a8a 0x3c7c562822909fe)) (q (w 0x85421584dd0cca 0x1954231413d82d6 0x160400388b882d7 0x10bc660432b92e2) (w 0x28821c4c363150e 0x3cc136418f831e 0xa3c067426d857e 0xa3e3a2881c819f))) (q (q (w 0xb0a0d2c1a507bd 0xa8c02842c38146 0x5fc04a82e102ba 0x14638a80731dd6) (w 0x21e4618745010d 0x2d42738d3f0a5d 0xd6c00f8adf00e2 0x1fa038c93310c6)) (q (w 0x1c446f83a50462 0x243ca87bb0f5e 0x85c029821d083a 0x218442840719266) (w 0x2c4c46f88f700ff 0x1d5c33381f703f2 0x1c615f80711312 0x1d144318933099e)))) (q (q (q (w 0xc742b280ad00a6 0x23743c083a9136e 0xcac02c881d1392 0x1d1425c881c82ff) (w 0x8c6003808683ef 0x2524208843d0571 0x19440148375049e 0x4dc3e6807e8547)) (q (w 0x1c540d882a31312 0x1ab436186cb0d9e 0xf6c3bf852304f2 0x16b42b280ad0e02) (w 0x2a0c40e805310c6 0x694166407f91f2 0xa9409bcb29040a 0x1643c0807f11be))) (q (q (w 0x24cc0bf832b056a 0x1cc028818480ff 0x77c06788510e2a 0x3c008881d1506) (w 0x2b403f805180b2 0xcac02988630aca 0x21c118817f11f2 0x159402880ac80ff)) (q (w 0x146195805310c6 0x1e0446e80711039 0x26dc4e48c4b0752 0x2b402888f9063a) (w 0x218c03f80870aca 0x146499832b00a6 0x1c041ed8283003d 0x33e673813680e3))))))) (q (q (q (q (q (q (w 0x44067807111bd 0x1e0440e84cf11f2 0x24cc02882b500b2 0x1594056805310c6) (w 0x4603f832b010e 0x73404c82d70949 0x1ddc1ef83f707de 0xd1c18f8a950eb6)) (q (w 0x440fb832a80a3 0xc5c0ec850a80e3 0x21e24384fe80ff 0x1b603683670561) (w 0x25204cc33f02ed 0x60c1a6819d0772 0x9ec04c885100e6 0xa4c1464137801e))) (q (q (w 0xe541c9806c82ef 0x3c04c88510412 0x6162d1836e82ff 0x37f409a82e30509) (w 0x6f406f8b0b05a2 0x108a0cec1bd07ee 0x180a0d8c19d1256 0xe9c17d82f90636)) (q (w 0x37c1fb8b0b0692 0x24ac0d881d9837a 0x37c167419d833a 0x6a20cec19d037a) (w 0x6a6039834d0772 0x2144104817f0731 0xcdc4ad81710132 0x23e446f800f05be)))) (q (q (q (w 0x5c605680530656 0x254c1d183b1000e 0x5fe40e81cb07e2 0x21420d8c19d0576) (w 0x23e400780990352 0xcac0bf84070362 0x6a60ce80ad00a6 0x6a4003893303f5)) (q (w 0x6c623c81a9903a 0x1cc10b83010591 0x23e40b882f51652 0xbdc00380ad06da) (w 0x72c1fb83f10746 0x93c38e818883bf 0xe3c24a823d0036 0x16b429485250b1a))) (q (q (w 0x1ef412182630266 0x358c38080a90142 0x1c5c3fa87fd101e 0xe9410e841d11be) (w 0x77c1d4831d136e 0x1dcc39780530246 0xfdc1f882d10746 0x24cc0ca80e30396)) (q (w 0x1b0c3a1401b800e 0x25c3de80950b5a 0x87446f87170e02 0xe8c1d489b7074a) (w 0x72c1fb83f105a2 0x25e499819501c6 0x55c04b833911f1 0x6c27b85950e3e))))) (q (q (q (q (w 0x2b4029832b0362 0x26240d48007033a 0x1c4c4401b800e 0x195c22b8374812f) (w 0x6643b5804f0bc6 0x6740288b590f32 0xfc41fb82fb0442 0x37f407181cb0ee6)) (q (w 0x6c04b89d3063e 0x144003893280a3 0xf7c339897880a3 0x15a099c2fb05f2) (w 0x4cc1fb81c70c8a 0x274c54a831f0dc6 0x38c02882bb1266 0x4ce00d80971bfa))) (q (q (w 0xfbc1f881b707bd 0x24cc4e98a950266 0x37f407180510576 0x2522099c01b012e) (w 0x184c508865708da 0x25ec2a1851f0822 0xcac20382210266 0xaec0ce80ad00a6)) (q (w 0x25c4e986e100a2 0x2f2c40e401b8036 0xd3404c870280a3 0x108c0ec400f801e) (w 0x25e0038933015a 0xd2409a80250355 0x6f404b8773069e 0x6c30480ad01be)))) (q (q (q (w 0x4da012c0071266 0x101c091800f03ce 0x6ba007c0530656 0x85c4bd816f01c6) (w 0xc744db89c90242 0x4f44a4800f11f2 0x24cc029832b0c12 0x6c0038773004a)) (q (w 0x2524208816a801f 0xc2c18680a90142 0xea410b876302de 0xb44029832b136e) (w 0xfdc00d800707e2 0x1b204bc00f0396 0x5c417a8435052e 0xe8c04b88f906da))) (q (q (w 0x3c0e5817f07e2 0x6c029832b0d36 0x3e012816d000e 0x147428f81190371) (w 0x28a473e855880db 0x132c036842b1c5e 0x1a2c02385e312b6 0x1c0419b87990332)) (q (w 0x33c46f83c9088e 0xfc43b982a70cce 0xbec17c88f906da 0x1a41fb83a7103a) (w 0xcac00d81230396 0x5b4003893300a6 0xe1a034c00f004a 0x1b8c0f68b1f075e)))))) (q (q (q (q (q (w 0xfe4681852f05ba 0x252415386551266 0xcac00d8069027a 0x1b6007800700a6) (w 0x1b841f682a10e2d 0xd3c1a481a50432 0x1b4094812701fa 0xa9c3b986551266)) (q (w 0x4f44a4804b001e 0x14c195801b00d2 0x101c0be406d800e 0x10fc036845e812f) (w 0x9432a809712f6 0x6c034813d1292 0x1b600380530656 0xcac223836911bd))) (q (q (w 0x207404b897b00a6 0x94003806d08f2 0x14c195801b00d2 0x32a41d388f880db) (w 0x6c208843100da 0xcac00780071266 0x1e34115406d80a6 0x23e428e892109ee)) (q (w 0x1c499801b074e 0xcac0348407001e 0x3e036802500a6 0x7c2ab85210891) (w 0x966ec83048037 0xcaa034c2bb1221 0xb9c195405980b2 0x25e197855a80db)))) (q (q (q (w 0x702006c69b0019 0x3cc3f840998cca 0x33e33381f48143 0x2702024c23f0091) (w 0xf2c08940fd8e4a 0x15602a80b68227 0x130205bc4e90201 0xbec02641018802)) (q (w 0x2ce00d80b2809b 0x2ffa000c00f0001 0x17bc46a41198782 0x4a632181728243) (w 0x2072099c54513d1 0x1bfc40e41358e02 0x4f638e881c826f 0x20720abc71f1039))) (q (q (w 0xf6c40e4125824a 0x116022881c82d7 0x20720b6c5cf1039 0x1d0c40e416f8b96) (w 0x5ce397858682e3 0x2b20bec72f0b21 0x56c056415982b2 0x5560aa80ac82b7)) (q (w 0x2b20aec15d0159 0x1694056417f8b52 0x1de03b80ac8313 0x2b20cac5a70159) (w 0x794056419983c2 0x1ce03980ac833b 0x2b2037c06f0159 0x60405641a983aa))))) (q (q (q (q (w 0x2b60c180ac8303 0x5fe0bf81d31819 0x14f40c1c1ad02f9 0x6b4144817c8357) (w 0x5ca0bec07902ea 0x52c514417387b2 0x6be2a68a28835b 0xd4a0d8c06f0415)) (q (w 0x2b20dbc5ad01ea 0x11423441b98f16 0x230c2c982e48383 0x81c1848315181e) (w 0x1c42c98ee8838f 0x6420e9c71b0576 0x2d0445d419181ca 0x64445482bb0006))) (q (q (w 0x164c53c859309ee 0x2d2c30741d58a8a 0x10440ea85ef0ca2 0x22ec2c9854502d2) (w 0x1c6c45f82bb0006 0x5740dc8ad082d3 0xec415d8169137a 0x17c68941698b26)) (q (w 0x3d449885e70a3a 0xe8c1da83b30702 0x150c2a38847138e 0xf42ac405f915e) (w 0xa40c885ed00be 0x146445483370576 0x74c45f816903fe 0x164c27b855d1166)))) (q (q (q (w 0x646189860682d3 0x222057c0af09c5 0x6740c041b981e6 0x5d20c0c15d0f12) (w 0x84203cc0790306 0xa740b141318262 0x5f2047c491011e 0x5845de41638a8a)) (q (w 0x8a403341618032 0x4943778157027a 0x195c20b8cb8827b 0x55e4a4898912e2) (w 0xcaa0bac1bd05a9 0xda0bec08500a6 0x15c15d854d00b2 0x27405081da8307))) (q (q (w 0xe413340a180c6 0x1e4a01cc0f308d2 0x1cdc1f741d38a86 0x13434a84c70fc2) (w 0x74c4bd41d58bde 0x86c208841503aa 0x17bc56181210c1e 0x252432b866d0072)) (q (w 0x10440e940398576 0x17bc53b860f12f6 0x62c2f341d38cae 0xfbc1f884c905f2) (w 0xdc20eac3b10712 0x9340ea88df03a6 0x195c49989110072 0xb541e282bb1292))))))))) (q (q (q (q (q (q (q (q (w 0x15c341857b02ae 0x19ec3c689890602 0xaec2588183191a 0x2843288b068073) (w 0x137403184770822 0x2444036866b042a 0x60c3c68989078a 0xe415d868300ae)) (q (w 0x5ec061875e8073 0xbec15485d302f2 0x86c11183b3076a 0x28656183f107ee) (w 0x2841b882bd11bd 0xb5401c8165037a 0x26241e2891100da 0x24cc3c68c8d0602))) (q (q (w 0x1a0c25880570306 0x1b5a01cc57b0576 0x237a01cc0390a0a 0x25e1d183b1012e) (w 0x6cc0de809d10c5 0x95c0f98cc88187 0x10b446f84090276 0x147c0d184f9084a)) (q (w 0xb540d78b410a32 0x27443181cb042a 0x25c1f881b30186 0x1be427c841e82af) (w 0x85416a801c82f3 0xfc44e385ad0366 0x383447c83ab1896 0x6cc15e401d90c6)))) (q (q (q (w 0x15440e8809d1b1a 0x9a00ec343003a 0x85c5088ac30d0e 0x1f2c0c3886306b2) (w 0x237c47c881507be 0xfdc1da83b10756 0x55c00e80c307e2 0x2624036844f0a02)) (q (w 0x14743c5820a803b 0x271c0de82d502f2 0x741f881b310c6 0x2f8c47c402780da) (w 0x74400f813b0fb2 0x6d414540c386b2 0x251c2d582510cee 0x1ecc1ae8e11032e))) (q (q (w 0x62c2e985e70f56 0x9c06188df0232 0x1b41f881b3014a 0x9e00e89491312) (w 0xfac05586b311bd 0x262401383b1012e 0xfba00ec01d1292 0xc8a00ec01d08aa)) (q (w 0x1e2013c5450122 0xed4100409183e2 0x2c444de882905f2 0x27dc5df8632812f) (w 0x65200ec01d1456 0x22ea055c0b1137a 0x2d044788923029a 0x532055c0ab0006))))) (q (q (q (q (w 0x2ac45488c71196 0x139407a8f188157 0x4b40ca8519028a 0x7c01e85b51896) (w 0x1b42a880630156 0x22fc0a688f48157 0x2ae00e80ab1256 0x6540d682ab0e59)) (q (w 0xfa42a889bd0e36 0x1b400388a90762 0x8ea058c521003e 0x2c4061c8bb0006) (w 0x2ae00e80ab000e 0xe6a058c2c70901 0xaac0ae88b102e6 0xcdc05880970e5a))) (q (q (w 0x178c24c857b1152 0x22ec2da89eb0006 0x1c6c00781cb07d2 0x2a43438764812f) (w 0x2c444de80a10cda 0x179403c85530afe 0x15ec2d18593032a 0x2860e583e91682)) (q (w 0x183c09084970201 0x19442f7866d0976 0x179403c85530afe 0x2c42bd8593032a) (w 0x1c6c04b80a1030a 0x72c227850107d2 0x22aa04bc00f115e 0x72c45f809712a6)))) (q (q (q (w 0x740558085001e 0x22aa04bc2bb00da 0x2144e383ab0902 0x1462042c1951022) (w 0x154c2f685a300be 0x5a419b83710272 0xec445588a90e36 0xfa401489bd1d62)) (q (w 0xaec0e2857f09ea 0x353c1fa405f9166 0xd7c60b87650bde 0x17942a984cd0cda) (w 0x15ec2c982c50bc2 0xfa438d80b1030a 0x3ac445540a18576 0x7142bf805f0142))) (q (q (w 0x22cc15d88af010a 0x1ce407984de80bf 0xa45888ec105ee 0x178c24c80a10996) (w 0x22bc0e2857f0386 0x65439640a18576 0x30d4455871b0142 0x22cc02f88bb0b6a)) (q (w 0xeac035405f8576 0xb1c15581691156 0x22fc459805f0d06 0xfa404b800703fe) (w 0x53202fc01d00da 0x1d8a035c8c31266 0xc6c07d81191672 0xbdc052801511be)))))) (q (q (q (q (q (w 0x25ec03183f107de 0x218c32b894900f6 0x230c32883e9001e 0x237c19b855a80f7) (w 0x1ec04bc3a30762 0x1ee03588f90ca2 0x4ac3e4805d0029 0x5607283ef05ee)) (q (w 0x13479b85bf0ec5 0x13404e8948809b 0x29400a85ef1a9e 0x23e41f883ef0366) (w 0x209446f801f00d6 0x3c431893300f6 0x15404a40159186 0x9c417688511ade))) (q (q (w 0x18c10b822111ce 0x14044a480310aa2 0x3cdc39b87e0809b 0x25c2f7803f009a) (w 0x237c00f8521002a 0x1ac47c807b104a 0x2624461800f10c6 0x1b400e805f1266)) (q (w 0x1f8435a81ec802b 0xff201fc5ef14ee 0x3d41e28517033a 0xcdc35d8a6f0622) (w 0x1c1c00588630796 0x1c5c49883c4809b 0x64c1a3821d18aa 0x13447c831d05b2)))) (q (q (q (w 0x218c3b9803f12f6 0x2444499835b0016 0x26242f78a4d002a 0x13620a8746807f) (w 0x12c04d82fd1b6a 0xc6c2f78a4d0ef2 0x247410540558a42 0x17e16a854303d2)) (q (w 0x13446da82630099 0x18fc025805f0392 0x17bc227852100aa 0x18fa025c0df0636) (w 0x2c7c21f80ff0102 0x1d843ad804b12f6 0x24444998773083a 0x17bc5268971002a))) (q (q (w 0xc6c1a3821d1366 0xc1e2404b9312 0xc943c5851a809b 0x151c0f582af012a) (w 0x218c026897b09ea 0x85c06088f90096 0xc6c4d989d3068e 0x2444499803f11be)) (q (w 0x25c42278989002a 0x25401a8272807f 0x13d42a381eb055e 0x1344bd403581f2) (w 0x274c1a38217006a 0x244400588df0636 0x26ea01ac989002a 0x8741e08b490012))))) (q (q (q (q (w 0x2ca458f80ff0bb6 0x47a004c7730636 0x156c1bb83fd0676 0x4ac07c892f0746) (w 0xc741a483471636 0x2446f87b911f2 0x54488893312f6 0xfc01a88631312)) (q (w 0x1c5a004c44f12e2 0x1c9a025c2d90326 0x49c39d845f0e16 0x28fc1b282fd05ba) (w 0x237c017863f0e2e 0xa5402588f90f72 0x24441a480df00be 0x1f54222875b002a))) (q (q (w 0x218c3b9821d0ece 0x8942278971006a 0x2429089331312 0x1ee446f4009807e) (w 0xbe18e831b11f2 0xfc0178009068d 0x23e2004c0151222 0xff406083a3048e)) (q (w 0x8840cc88df01f2 0x356c07583450016 0xe3420b8d6110c6 0x5448889330012) (w 0x1f1443140099312 0x252201ac0f91812 0x24bc47c403f8f8a 0x1102025c3a30c92)))) (q (q (q (w 0x237c2f7863b0006 0x25242dd8153046e 0x28fc46f404d849a 0x6a41fe83a307aa) (w 0x19ac13a824d009a 0x88407c82171292 0xff4037804a809b 0x13416a81e90416)) (q (w 0xd44b880f91266 0x8844a482170692 0xcfc0ac8788806b 0x1cc32482ff10a2) (w 0x1f5401a404b80de 0xfc43180df0daa 0x87410b89330692 0xd6488822101f2))) (q (q (w 0xff40ee80010099 0xf2c13087d510c6 0x237c3b3800b0226 0xc7418d832111f2) (w 0x89410e80f9006a 0xd648889330442 0x2b6418d83a110c5 0x2401a83470062)) (q (w 0x264c480151222 0x3d45a4824d0489 0xc4bd854b028a 0x2c46f80630336) (w 0x9840698dc4806b 0x5641cd403f866e 0x274447c4055867e 0x2c4318dc70a2e))))))) (q (q (q (q (q (q (w 0x1ae721820a80bf 0x1ee484800f1175 0xfc40e581bd022d 0x2c7c45d80530656) (w 0x230a040c00f0632 0xec41474097801e 0x22a404b80810137 0xa3a040c00f066e)) (q (w 0xaec0e583f10756 0x3c04088ab012e 0x6cc0de820a8103 0xcc400e8d72812f) (w 0x48c19a81671c0a 0x20419980530656 0x7600e828e813b 0xccc19a81671c0a))) (q (q (w 0x14c19581230102 0x25c14383f08143 0x10b404e80a10f16 0xcd40b38e051242) (w 0x14c19581230666 0x83204bc081065e 0x27637b84350492 0x14c19581cb02e9)) (q (w 0x29614388f88143 0xccc19a809d02cd 0x20409180530656 0x14c00e808080a7) (w 0x7405283f0803b 0xcc419780970142 0xcd4602401d8102 0xec454182fe80a7)))) (q (q (q (w 0x20646f83a3014a 0x25e1fb87bd0ec5 0x2144039817700d5 0xb840d981c50102) (w 0x16b40b68217012e 0x151c7148b290222 0xebc01580111186 0x4dc00f88df014a)) (q (w 0x5c2035c01512f6 0x4d412d83770a0e 0x2c4426884c280e7 0x26cc20e80f10ba6) (w 0x230c2778b29149a 0xd84128802b0a5e 0x1ab403988df075e 0x29dc21f824d049e))) (q (q (w 0x24cc091806b04b2 0xa430480150746 0x17bc150844f0046 0xac461406b8ca2) (w 0x1ac431800f00e7 0x741aa40298052 0x1bdc614805280d7 0x27618980488103)) (q (w 0x54050c0071221 0x4d40b5837a8153 0x262400a828e8157 0x34e0ce80948183) (w 0x37e3c481550129 0x3ee0c480770415 0x262406087511219 0x36c07481a48183))))) (q (q (q (q (w 0xcc4d98b29075e 0x3d412683f881ff 0xcdc0b580ab06f2 0x5ac1df40ab826a) (w 0x18543cf82268203 0x32b401685f301da 0x195c6ff86170c1e 0x2ce4461402d882e)) (q (w 0x44e59c80c081db 0x45e1ad88150149 0xd5a08ccb1b11f1 0x9da08fca2b1b06) (w 0x9bc12681c1072e 0x49402285fd017e 0x15c0158010817f 0x2fc07841279222))) (q (q (w 0x2ca410b8225043a 0x218c49980f30692 0x273a05fc31b0a02 0x3c44a4826f00c6) (w 0x85c112821d0052 0x2fc59489b30066 0x218c499802b1186 0x25a05fc2bf0a02)) (q (w 0x2941d78a8300a2 0x2c4401982d10746 0x4940e2835b1266 0x504136885080a3) (w 0x17f402888c30b12 0x14609280f3008a 0x18e429381470d71 0x9345a481090c76)))) (q (q (q (w 0x1e3c031866b04ee 0x1d7c3b08949101e 0x87406d83ad0052 0x26cc0198217044a) (w 0x218c499831b1652 0x230a04bc6510bde 0xa4447c8097102a 0xafc43180bf00a2)) (q (w 0x9b4049885080a3 0x4d4022808b0256 0x1d8a045c01f0a42 0xfbc16981cd0376) (w 0x17bc01487e107e2 0xc410b80b48053 0x22c32880291292 0x237c00f802b1186))) (q (q (w 0x218c093850100a2 0xa648880570182 0x230c0e5811707e1 0x3c46182f3001e) (w 0xa602b89110052 0xb2018c03b1241 0x105c05b8cb90b06 0xa61478028805b)) (q (w 0x4ac4db810111f1 0x88405d80ed11be 0x73c00888c30a02 0x30402b80291222) (w 0x212400788a88053 0xa614780288077 0xa2028ca9b0405 0x14c1ab40298ffe)))))) (q (q (q (q (q (w 0x22e0d480d280a7 0x13a02fc13500bd 0x2a4014404f80fa 0x37401a894880fb) (w 0xda01ac0290182 0x1d4400440378576 0x1944014809380fa 0x1ee408c40978182)) (q (w 0x44c03e87510c8e 0x25c01480150182 0xa400a80a6812f 0xfc0454097812e) (w 0x23f40008164814b 0x24cc0008862814f 0xa400a80368153 0x5420c8096806f))) (q (q (w 0x1d440e740b58052 0x25e04b80b50177 0x34205ac75110c5 0x18343c18797029e) (w 0x2a9c09f81b6817f 0x3460cf83bb1406 0x34e07081bf0b15 0x9c67e8217023d)) (q (w 0x282013c4f50a8a 0xd206dc02900da 0x18c3358853000e 0x1b406d80c10fa2) (w 0x1c43140358052 0xc6c01a8c0901b7 0x23e43878ca0806b 0x9fc3258649031e)))) (q (q (q (w 0xb0400383a300de 0x2840cc83fd0592 0x2dc57d8003012e 0xa406e8217082e) (w 0xb205bc1230182 0x30432b80970c82 0x2dc1c680b4805b 0xd401686830142)) (q (w 0xa40368a1d0182 0x2c700402d812e 0x194404940358142 0x36c073864706e6) (w 0x1b406080350142 0x1ca016c02d0052 0xd604b846f0ea2 0xb6014806d005a))) (q (q (w 0x15bc036c1ab0a6d 0xb6016832a8127 0x3ec025cca90095 0x1bc1e940b58416) (w 0x12e03b804a816f 0x1404016c02d006d 0x13d446c814880ef 0x36e0cc88bb0a8e)) (q (w 0xbbc2a383a3174d 0xc06d831b12f6 0xdc0cc802b1c02 0x218c0168029012e) (w 0x218c00580db8ea2 0x374005815081bb 0xee438140db81b6 0x1dc4b840dd86a2))))) (q (q (q (q (w 0x57c063812e81c3 0xae04b802a818f 0x6740ac80dd0129 0x12c05a80ad0352) (w 0x37633785d4816b 0x25c05a89631c85 0x127424d80dc816b 0x17cc0fc843d0c22)) (q (w 0x25241bf85410cae 0xab407a80f70b5a 0x2a9c50180d105fa 0x1c3c1dd89471c22) (w 0x1dc08580b511f2 0x176c001897b09ea 0x230c01480370636 0x30407088df0056))) (q (q (w 0x194400440b581b6 0x230c01480b501a3 0xbba05ac0c10056 0xbba052c3cb014a) (w 0xbf42f083a30366 0xdc04b80290b62 0xf4c1fd81b081bb 0x1aca070c0970322)) (q (w 0x128c3b440ed812e 0x75c002849c81e3 0x1eac31c873b1976 0x16343cd87f50d5e) (w 0x19444fe856101e2 0xd6c2bd80e10bde 0x23e418e85db0e1e 0xa401b8123014a)))) (q (q (q (w 0x2d403b8c751186 0x3c606d80c1012e 0x183c11980cd10ad 0x17bc328804d13fa) (w 0x1406b837d0696 0x1f3c09486890a1e 0x17542fa88070f5e 0x3e41ad861508fe)) (q (w 0x23e418e85db0e1e 0x3740608123014a 0x1dc63a88c301e2 0x2d4014803701b6) (w 0x1e9c4a44005812e 0x390a026c6510cae 0x1dc4b880e106e2 0xbbc05b82c8819b))) (q (q (w 0x179450881b3042e 0x30434184bb0942 0x2de04b80f9006e 0x16b4099811d02a5) (w 0x125c20a85df1292 0x2dc561860f042e 0x25ec38380dd000a 0x25c407c80f11a66)) (q (w 0x29447c870f00ee 0xa404b804d0246 0x2d406685ef006e 0x2142002c0c101b6) (w 0x2c341bc8aed0062 0x256c39d825d0746 0x334002866d0d5e 0x34cc4bd8707009a)))))))) (q (q (q (q (q (q (w 0x29447c870f01e2 0x25c409180c101f2 0x36c04b80b500ee 0x24cc3a88029006e) (w 0x5448840058ea2 0xc9a018c0050052 0xb1c456872d0de6 0xc40ca8015000e)) (q (w 0x1419580970052 0x25c039400580ee 0x2852026c7510063 0x15fc04b83850976) (w 0xdc00281bf0052 0x251c05888e280e7 0x19b433780b1994a 0x1ce014809700e6))) (q (q (w 0x1b5c2ba86ad0161 0x2c604b82c70052 0xb0405884a9015d 0x287416380f30592) (w 0x24240b18037012e 0xa401b88c90006 0x140df8026815f 0xd8a013c0c1006e)) (q (w 0x7e437286390e66 0x1e84063822703fa 0x1dc04b85d50c1a 0x6fc014857f0006) (w 0x19442f78037000a 0x1c2c20940b18182 0x9c48084150162 0x48430782c104fe)))) (q (q (q (w 0x287403982c71586 0xdc46480031212 0x22b404b85890052 0x2bc06086510bde) (w 0xc404b88ad0b12 0xcac014804d02ca 0x1acc461402780ee 0xc63a88027012e)) (q (w 0x9c01880ed1159 0xa40548036804f 0xa40538751000a 0x160138005006e) (w 0x92c4a486570011 0xc4bd80290182 0x3040688029006e 0x143a888df0052))) (q (q (w 0x2601a80a1006a 0x16004800b0009 0x14015807d1159 0x540144005805a) (w 0x23f43a889328013 0x1824002c009000a 0x1e40a58af48013 0xc1c0024015800a)) (q (w 0xa66758004804f 0x4c567823f00a5 0x2dea015c0050086 0x230a016c0050026) (w 0x28ac065402b8056 0x4c567823f097e 0x23e2009c0050086 0x43c05940318112))))) (q (q (q (q (w 0x124a01ac00501ca 0x1201bc005008a 0x10ac002404d8cd2 0x1ce213800480a7) (w 0x1203bc23f0009 0x199c00240798d2e 0x25e34d800480fb 0x12053c5ff0009)) (q (w 0x189400240af8c02 0x2ce30f80048163 0x1205ac4350009 0x10c400240b78c36) (w 0x31e12080048183 0x12065c22f0009 0xb6c00240cd8c42 0x35e567800481a3))) (q (q (w 0x1206dc9c50009 0x1e3400240dd8426 0x396516800481c3 0x12076c39d0009) (w 0x3a2400240f19c5e 0x3de2ec800481eb 0x1207dcb7b0009 0xc3400241019bca)) (q (w 0x43e73180048213 0x12089c3290009 0x2e40024117865a 0x46613280048173) (w 0x1208ec4c50009 0x10c002411f84be 0x48629c80048087 0x12093cac50009)))) (q (q (q (w 0x218400240ef81de 0x4ae28180048253 0xbaa096c3c70009 0x1e4400240098012) (w 0x33e0678004825f 0x12099c5c90009 0x8400241359dd2 0x4ee13580048043)) (q (w 0x12024c0490009 0xadc002413f8342 0x51611a80048283 0x120a3c29b0009) (w 0x81c002400d801a 0x53613480048293 0x12082c1050009 0x111c0024025804a))) (q (q (w 0x5465be8004829f 0x1200dc01b0009 0x2640024087810e 0x54e0e380048133) (w 0x12040c0810009 0x2740024155881e 0x2763928144800b 0x23e4085811304a9)) (q (w 0x10c00180c912f6 0xf1405a84f70056 0x10c0798133019a 0x218c0138b4311be) (w 0x44e01588df0636 0x15c4093895b0531 0x32a409c8145067e 0x42c00a808911f2)))))) (q (q (q (q (q (w 0x1404001897b09ea 0xf140798043010e 0x218c0898b4311be 0x5601588df0636) (w 0x1bcc28a8c191bf5 0x25408681610286 0x7cc02e86fd0812 0x9d413e86b709ee)) (q (w 0x21c0168133019a 0xc4c02180f301ae 0x1760488b40805b 0x237c015830f0059) (w 0x3c4884015802a 0xac00a8165005b 0x237c41289108123 0x24200ac02b002a))) (q (q (w 0x74221410d8242 0x10c01088bb0272 0x85c0018b2900ee 0x44c01d86de8227) (w 0x1d440b2411380ee 0xaec048810d0226 0x24443ff80918122 0xa3c431802b001e)) (q (w 0x1d4447e40918122 0xc4918139003a 0x232c49980210086 0x24cc15d8091109e) (w 0x244499828f0122 0x43601a81648123 0x2442089c0b50531 0xac048800f006a)))) (q (q (q (w 0x53a086c091021a 0x436048810d0042 0x2420a1c0770231 0x52048c10d006e) (w 0x9400d40159266 0x5600a810d8122 0x12320a2c96d0271 0x13dc07e809d01ea)) (q (w 0x17f40a28448813b 0x19c048802501ae 0x49402280f30086 0x2dc34040d79506) (w 0x146c0b7813317ce 0x4c406283411716 0x11242a384f50272 0x21c0338083027a))) (q (q (w 0x244021804501e6 0xd0c06b8025024a 0x9c00a80910056 0x18140364015821a) (w 0x24402185470216 0xae0ca8146804f 0x13d404e80f5004d 0x24402185470216)) (q (w 0x22a438288aa804f 0x17427a8013000e 0x5401380910a8e 0x9c003829e804f) (w 0x5415d8013002a 0x9e0ca88108027 0x43400a8013051d 0x560a481188027))))) (q (w 0x27c0568d0f1501 0x198c0a0812b0822 0x10c392818102ba 0xd2c10b80310026) (w 0x237c01780e701a6 0x3cc461897110c6 0x4c02181e30216 0x5f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4685909880173521772569),(1,69825498636343),(2,110513872085145),(3,2072629),(4,7305721347306229760024),(5,12953510041),(6,2023468),(7,4362510361),(8,1135023666410299457),(9,1744998),(10,15838527532),(11,120409073803309),(12,128657491853459),(13,109963444953190),(14,12013019161),(15,12282175574),(16,2072827),(17,13423403111),(18,14295834777),(19,1139528917520162844),(20,181),(21,139102515462172),(22,138551350435865),(23,41875144539613727957181731392220610657),(25,297273313695555637),(26,12953509990),(27,12281954406),(28,1071984269495500896),(29,819754098429009974),(30,824257698123489332),(31,855786745819947160),(32,972878136504164448),(33,1859686),(36,110513066737817),(37,9298028310691496427548),(38,1908937),(39,1188989886124859396),(40,8560149537797430116455),(41,14295834821),(42,1126004372997824540),(43,1032288),(44,14228119617),(47,76169447903162097444757533),(48,8560194570494498078865),(50,900803498022609028),(52,12885688384),(53,99516808699929),(55,79724055724060),(56,116560312934465),(57,13758963909),(58,138552693751960),(59,1482917),(60,2072813),(61,963875885453852697),(62,233),(63,7969961819877162557576),(64,1135034662936551603),(66,42041622547743025108810824061637001244),(68,74357498213433237096063031),(69,106114550341660),(70,819750800901554279),(71,8080543201828076249133),(73,609133300449902632736692101217),(74,11678236816),(75,1941548),(76,13758963876),(77,139092583505975),(79,116561655931021),(80,12885426229),(81,100067035111527),(82,7121285486197720055836),(83,1925347),(84,9297843630118472687645),(85,56524034142825626179657801),(87,1859747),(88,129757942939812),(89,129757943185572),(90,14295801989),(92,138003474981051),(93,1581237),(94,15638012006),(95,1182062011298803646118465199213804002602065924),(96,14295867589),(97,64684172866369764771504180),(99,1351813),(100,314466088864848204929666752540),(101,1351843),(102,127558517031076),(103,1925301),(104,1114156),(105,53332018438169),(108,382836206574133256),(109,1482930),(110,16980394165),(111,75564985011397773837336604),(112,1941722),(114,129758144405705),(118,1107982276497653862),(119,117111478493287),(120,128657491927237),(121,1908838),(122,118761551708293),(123,139104194527408),(124,12953460780),(125,15772483748),(127,19949674348098083476578333),(128,8707908162163501007048),(129,810731501515186228),(130,1044953875101548588),(131,972888033719361672),(132,1605676),(133,16577650790),(135,75566940505900419368132786),(136,9076770979995400216723),(137,8117526769114197041249),(139,16980394028),(140,15839035494),(142,127555631186083),(143,118210990227558),(144,16979886182),(147,15772483780),(148,127555161235589),(150,100615582711910),(151,120960574890148),(153,1044959372995371172),(154,16980590812),(155,16577650814),(157,1139545959749271654),(159,14295834787),(160,13154680934),(161,15839174758),(164,1351724),(165,121510733455388),(166,14430150857),(168,1925284),(169,8560248619738279084076),(170,15234908292),(172,102814740275228),(173,120406926319644),(174,120409073868828),(178,105563317854232),(180,42041277741824074122851472618809622573),(190,116558434132033),(191,9335106465118758109212),(198,1017916331868324003),(204,106113677860892),(207,118210990497894),(211,129205368479907),(214,120411020501020),(220,9076815967606719078455),(241,1135024766056390753),(245,118760209064081),(247,139101107290176),(258,1967557159286397832119031714529298),(263,128654337433645),(278,9224480051020600803506),(280,139102449467457),(284,120410818682976),(285,810732049928732724),(297,7969961829224621981798),(320,8781695138458540515430),(327,2072702),(332,8117526769117149986913),(335,7896026217644439642164),(345,3914978003120861800617744380665860),(349,2072672),(352,1062946280492531756),(353,584362711161498060632718368812),(356,1062946280089681964),(357,15906480172),(372,842269898281418796),(384,15906586668),(395,12953460894),(402,842269348592713772),(405,1736788),(437,106115086327859),(478,119311307055200),(482,1581152),(486,869297544165146778),(516,108312768168068),(518,117112149655684),(558,138550679347220),(563,382836208453320729),(582,120407396073604),(588,53332622811168),(615,240180317295729885812147503108),(690,53332018634781),(696,108312969625746),(727,30240126771225),(791,986380137414033510),(803,12214337590),(804,106115691405456),(816,990909028560691332),(856,108314177724548),(898,65289927305007551975219255),(908,15053020599040051159106),(924,314470018906856187842930130960),(952,3350793),(961,32039854976030798694727684),(995,9224241334399142281360),(1023,1581182),(1032,120960709206169),(1037,864780198695960640),(1041,9224241334398873657488),(1042,571993440922296373),(1064,138549337931908),(1197,1135035763789561884),(1239,30240126828564),(1241,3691421716),(1243,3959857188),(1246,53330676531229),(1252,3959857172),(1253,127554490146961),(1283,74357018553099709329178777),(1299,124809067012292),(1311,34088551882790),(1373,32439150084116),(1416,53330676416541),(1428,3691421732),(1471,436896998315434013),(1495,414377898519330841),(1510,46733204037657),(1540,46732801359897),(1566,571992890763616281),(1571,53332421550100),(1594,1499317),(1606,138554170360012),(1618,9335106465120168443968),(1620,16845996219),(1636,1058448727910678691),(1651,53330676473887),(1710,3557007379),(1789,12953567392),(1825,128657693253660),(1839,905319193217540233),(1870,3837386685926861209608),(1888,69825498456095),(1931,47833453600787),(1948,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x144410b84110281 0x25c443180e7175e 0x4c017857b1186 0x42c02181b8805f) (w 0x252018c8ab1152 0xbc408a8e5f020e 0xa040cf811f04a6 0x116021854b017a)) (q (w 0x4c02180f30201 0x18bc076405d890a 0x172033c0f30252 0x322022c4fb008a) (w 0x24cc46f88f90aca 0xc6009803112e2 0x25c017804503c5 0x5c1898066808b))) (q (q (w 0x1140f1810b0062 0xc0400a402f805e 0x85c08c4015805e 0x237c46180e7135e) (w 0x116009897110c6 0x192451f824d1395 0x3cc02ecdfb0746 0x237c46185650332)) (q (w 0xc4022801312e2 0x78c01780e1002a 0x36a017c143002b 0xcc437d40318102) (w 0x22427d88f90e4a 0x42c02180f301c2 0x78c00a802f11be 0x4c0088910802b)))) (q (q (q (w 0xbe02c89108023 0x1d4400ac013002a 0x13f419f813a808b 0x48406580c71036) (w 0x10c079808911c6 0x232400189090216 0x4c022801500e2 0xc02180dc8007)) (q (w 0x2c2001c7ff002a 0xc008401580e6 0x10e03881ee8023 0xa400180110026) (w 0x4c01783c50007 0x22b2008c00300ae 0xaec008402f8206 0x4601a80038006))) (q (q (w 0xd6009817d1222 0xd601a80370005 0xd400d80630259 0x22b4003801b8006) (w 0x4c008801b0462 0x1032001c00318ea 0x14c097851d018e 0x3840724011827e)) (q (w 0x460088e430296 0x1bbc37b80a70459 0x13416580148027 0x444b840158292) (w 0x16c41188508023 0x32a4046827700c2 0x52400a82e9064a 0x12c001804d01f2))))) (q (q (q (q (w 0x83c1cf4015814a 0xcf406f831100c2 0x124402680af031a 0xf3200dc15d0e4a) (w 0x16c13b808d041e 0x6c047848d062e 0x57400b8491009a 0x31c246401b8006)) (q (w 0x5e00b801b0196 0x2fc3b8804f01b1 0x6e2c187190f06 0x6c28884110199) (w 0x26bc6238219043e 0x19b405380e70706 0x6c04c8c8c8037 0x24cc43188c311be))) (q (q (w 0x5e00b804d089e 0x218c461846711bd 0x540088017042e 0xfc0458dfa802b) (w 0x5600a80178796 0x230c00dcbcd11f1 0x4600a801110c6 0x4400ac04d0061)) (q (w 0x37ec18980508023 0x664001804d00c6 0x461e280110016 0x16bc46f800100bd) (w 0x218c46189330022 0x1fc0244001802a 0x41200ac54b00c6 0x3ac22e4031809a)))) (q (q (q (w 0x230c008802512e2 0x5600080150016 0xc62a880530061 0xd600180ef0001) (w 0x230c01a8b7f12e1 0x1400a897b0022 0x63a883c50002 0x1bc051806504ed)) (q (w 0x52416480b50582 0xc4c00080970212 0x32c66440058006 0x5640ae8851191a) (w 0x3041cc839b0146 0xa6433080b90566 0xc000811301c6 0x69c02a85708023))) (q (q (w 0x256c0a881270e46 0xd2407180110566 0x1f400280c911f2 0xfa4323836b1266) (w 0x2a446188630006 0x28c3e340059186 0x1bb4373827511f2 0x24c0f582170e0a)) (q (w 0x13d42a38b290a32 0x401188df03c6 0x230c001807d0626 0x163a88971000a) (w 0x46c00c815b01a9 0x147406086b10812 0x5444ad84f50226 0x25ec18e8347042e)))))) (q (q (q (q (q (w 0x3ce408e801711f2 0x230c03e83131292 0xc00280010016 0x1400588c30152) (w 0x3022002c75112e2 0x14461886306d6 0x5c00d88628023 0x4400288c30152)) (q (w 0x9d404f82c28023 0xc4c0a48109012e 0x1404001800100fa 0x600280110016) (w 0x32447c807d00b9 0x24cc46f85650332 0x14000800b1186 0x63ff87510022))) (q (q (w 0x16074821f1575 0xf12005c0cb0265 0x3a72000c0bb0002 0x4240688411008e) (w 0xb446140118006 0x40f740158002 0xa7c4de8084802f 0xec1d8800f00f2)) (q (w 0x40b28015002e 0x40b280150576 0xbc0038014802f 0x59400b80198656) (w 0x7bc00a40178002 0x22aa00dc00102ca 0x3c0158153187a 0x4c2d18298805b)))) (q (q (q (w 0x30f44558169021e 0x1c1c27a80850df6 0xb400e8021029a 0x760008165001e) (w 0xbec39c86ad01ed 0x132c76083f705ee 0x1ec2da85e30932 0x5c03e802d003a)) (q (w 0x3c45781cb00f2 0x59400a82bb0036 0x40b280190002 0x33c6528134801f) (w 0x3c48880010042 0x1dc03540178002 0x40078165002e 0x840bf8134802f))) (q (q (w 0x3c06780d30002 0x1d40be832b02ca 0x5f40348001002e 0x218a007c001002e) (w 0x19540084015802a 0x3c14740118006 0x48c007c029002a 0x5540058408802b)) (q (w 0x3d408881ad0a36 0x8c09b84f50a8e 0x2e001800f004a 0x5e00080a11159) (w 0x390c008881112f5 0x252403e814901f6 0x6600780250056 0x14044a480070011))))) (q (q (q (q (w 0xc00a80250046 0x10fc78b4009801e 0x2c1d6897b040a 0xcc59489b319ce) (w 0x2e0018933104a 0x272410f8f17099d 0x3ce405588f9136e 0x2c46f801f087e)) (q (w 0x64461893300fa 0xc00480170caa 0x30c1474009801e 0x3c00b8027000e) (w 0x8ec00740098012 0x25ec2a38a068017 0x2cc06080130022 0x1f400681090292))) (q (q (w 0xc401180971292 0x46001800f0002 0x164c408829f051d 0x42408b80c10026) (w 0x4400b803d001a 0x360088007001e 0x2ac47c8005099d 0x3fc46f801f1e72)) (q (w 0x252432a8b111aba 0x5c461893301de 0x3c0018009001a 0x2c04d89bc8007) (w 0x1c0018009002e 0x289a001c0290006 0xef40a8813301e2 0x1600780030472)))) (q (q (w 0x12003c0011221 0x1afc01c400580fa 0x2ca446f80410606 0x103428c851b01e2) (w 0x85c06580c71186 0x8e41de807d000a 0xc15d800f0006 0x10c15d40038052)) (q (w 0xc02c8056800b 0x14001800700e2 0x1480030002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h28 h30 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h120 h122 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3974,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1028,(R u101 Z1889 101),Z2748⟩,⟨⟨Z505,Z4067,Z505,Z505⟩,(R u84 Z1213 84),Z2117,(R u121 Z3038 121)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4148,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1393,Z2336,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3902,(R u1 Z36 1),(R u1 Z36 1)⟩,Z882,Z1734,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z340 7),Z4011,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,(R u57 Z1245 57),Z2170,(R u121 Z3144 121)⟩,⟨(R u71 Z739 71),Z1499,Z2371,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z906 84),(R Z1787 u3 3),Z2630⟩,⟨⟨(R u1 Z389 1),Z4029,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1124 u94 94),(R u37 (R u7 Z1974 7) 37),(R u120 Z2837 120)⟩,⟨⟨(R Z594 u74 74),Z4106,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1282,Z2222,(R u128 Z3247 128)⟩,⟨Z772,Z1571,Z2404,Z3560⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3955,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z948 84),(R (R Z1843 u44 44) u164 164),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨Z453,Z4049,Z453,Z453⟩,(R u71 Z1158 71),(R u120 Z2057 120),(R u57 Z2927 57)⟩,⟨⟨Z638,(R Z4128 u62 62),Z638,Z638⟩,Z1358,(R u37 Z2281 37),Z3323⟩,⟨Z796,Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3816,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z833 u145 145),(R u101 (R u65 Z1692 65) 101),Z2541⟩,⟨⟨(R u71 Z322 71),Z3999,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1044 u5 5),(R u101 Z1895 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R Z515 u3 3),Z4071,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u84 Z1220 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨⟨(R u7 Z710 7),(R Z4156 u62 62),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1470 u30 30) u157 157),Z2347,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3910,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z887 u20 20),Z1751,Z2600⟩,⟨⟨(R u7 Z344 7),Z4017,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1088,(R u101 Z1935 101),Z2799⟩,⟨⟨Z551,Z4090,Z551,Z551⟩,(R u57 Z1253 57),Z2188,(R u128 Z3187 128)⟩,⟨(R u71 Z746 71),Z1556,Z2375,Z3500⟩⟩,⟨⟨⟨Z156,Z3943,Z156,Z156⟩,Z910,Z1813,Z2644⟩,⟨⟨(R u1 Z398 1),Z4035,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1128 u94 94),(R u101 (R u71 Z2000 71) 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R (R Z598 u74 74) u92 92),(R Z4112 u62 62),(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2256,(R u128 Z3294 128)⟩,⟨Z776,Z1579,Z2415,Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3962,(R Z270 u5 5),(R Z270 u5 5)⟩,Z969,Z1853,(R u84 Z2689 84)⟩,⟨⟨Z457,Z4053,Z457,Z457⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨(R Z649 u69 69),Z4132,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3328⟩,⟨Z800,Z1606,(R u128 Z2475 128),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z851 65),Z1712,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z331 71),Z4003,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1054,(R u101 Z1901 101),Z2784⟩,⟨⟨Z523,(R Z4077 u62 62),Z523,Z523⟩,(R u84 Z1225 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z719 7),(R Z4167 u62 62),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1485,Z2359,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3919,(R u1 Z45 1),(R u1 Z45 1)⟩,Z895,Z1755,Z2607⟩,⟨⟨(R u71 Z365 71),Z4021,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1939 101),Z2819⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4094,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225⟩,⟨Z754,Z1560,Z2385,Z3506⟩⟩,⟨⟨⟨Z178,Z3947,Z178,Z178⟩,Z932,Z1819,(R u60 Z2649 60)⟩,⟨⟨(R Z410 u137 137),Z4039,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1137 7),Z2029,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R Z625 u5 5),Z4116,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2264,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z780,Z1583,Z2430,Z3647⟩⟩,⟨⟨⟨Z289,Z3966,Z289,Z289⟩,(R u84 Z1008 84),Z1867,(R u37 Z2710 37)⟩,⟨⟨Z462,Z4057,Z462,Z462⟩,(R u71 Z1174 71),(R u57 Z2083 57),(R u121 Z2940 121)⟩,⟨⟨Z665,(R Z4138 u62 62),Z665,Z665⟩,Z1385,(R u101 Z2310 101),Z3359⟩,⟨Z804,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z869,Z1727,Z2573⟩,⟨⟨(R u7 Z336 7),Z4007,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1067,(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨⟨Z531,Z4082,Z531,Z531⟩,Z1235,(R (R Z2166 u74 74) u122 122),(R u121 Z3137 121)⟩,⟨(R u7 Z725 7),(R Z1495 u94 94),Z2366,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3926,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z902 84),Z1760,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z369 71),Z4025,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1103,Z1958,(R Z2830 u56 56)⟩,⟨⟨Z579,Z4102,Z579,Z579⟩,(R u121 Z1276 121),Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z765,Z1565,Z2392,Z3545⟩⟩,⟨⟨⟨Z182,Z3951,Z182,Z182⟩,(R (R Z942 u3 3) u20 20),Z1837,(R u120 Z2674 120)⟩,⟨⟨Z444,Z4043,Z444,Z444⟩,(R u7 Z1145 7),Z2050,(R u57 Z2923 57)⟩,⟨⟨Z631,Z4120,Z631,Z631⟩,(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),(R Z2274 u124 124),Z3318⟩,⟨Z790,Z1591,Z2437,Z3663⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3970,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1874 37),(R Z2722 u181 181)⟩,⟨⟨Z497,(R Z4063 u62 62),Z497,Z497⟩,Z1184,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4142,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R Z1389 u92 92),Z2325,Z3382⟩,⟨(R u1 Z814 1),(R u128 Z1641 128),(R u57 Z2506 57),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z825 1),(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z319 71),Z3975,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1030,(R u101 Z1890 101),Z2753⟩,⟨⟨Z509,Z4068,Z509,Z509⟩,(R u120 (R u84 Z1215 84) 120),Z2124,(R u121 Z3039 121)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4151 u62 62),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1447,Z2340,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3904,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,Z1735,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z341 7),Z4012,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R u37 Z1913 37),Z2796⟩,⟨⟨Z546,Z4087,Z546,Z546⟩,(R u57 Z1248 57),Z2181,(R u121 Z3149 121)⟩,⟨(R u71 Z740 71),Z1553,Z2372,Z3493⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z907,(R Z1788 u3 3),Z2641⟩,⟨⟨(R u1 Z392 1),(R Z4032 u62 62),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R u120 Z2841 120)⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4107,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,Z1288,Z2250,Z3263⟩,⟨Z773,Z1572,Z2408,Z3609⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3958 u62 62),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z950 84),(R (R Z1844 u44 44) u164 164),(R u84 Z2683 84)⟩,⟨⟨Z454,Z4050,Z454,Z454⟩,(R u71 Z1161 71),Z2059,(R u57 Z2928 57)⟩,⟨⟨Z641,(R Z4129 u62 62),Z641,Z641⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3324⟩,⟨Z797,Z1598,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2551⟩,⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R u101 Z1896 101),(R u120 Z2780 120)⟩,⟨⟨(R Z519 u3 3),Z4072,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z713 7),Z4157,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1471 u30 30) u157 157),(R Z2353 u62 62),Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3913,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z891 84),Z1752,Z2601⟩,⟨⟨(R Z360 u136 136),Z4018,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1089,(R u101 Z1936 101),Z2804⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,(R u57 Z1254 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3198 128)⟩,⟨(R u71 Z748 71),Z1557,Z2376,Z3501⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,Z915,Z1814,Z2645⟩,⟨⟨(R u1 Z401 1),Z4036,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1129,Z2011,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z599,Z4113,Z599,Z599⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2258,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z777,Z1580,Z2420,Z3635⟩⟩,⟨⟨⟨Z284,Z3963,Z284,Z284⟩,(R u84 Z997 84),Z1858,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z459,Z4054,Z459,Z459⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨(R Z651 u69 69),Z4133,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1378,(R u37 Z2291 37),Z3351⟩,⟨Z801,Z1614,Z2483,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z854 65),Z1723,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z332 71),Z4004,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1058,(R u101 (R Z1904 u69 69) 101),Z2786⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,(R u120 (R u84 Z1226 84) 120),Z2145,(R u57 Z3124 57)⟩,⟨(R u7 Z720 7),Z1487,Z2361,Z3443⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1756,Z2610⟩,⟨⟨(R u71 Z366 71),Z4022,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1940 101),Z2821⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4099 u62 62),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u121 Z1270 121),Z2201,Z3226⟩,⟨Z758,Z1562,Z2386,Z3519⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3948,(R u84 Z179 84),(R u84 Z179 84)⟩,Z935,Z1822,Z2650⟩,⟨⟨(R u65 Z424 65),Z4040,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1139 7),(R Z2034 u56 56),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z626,Z4117,Z626,Z626⟩,(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),Z2267,(R u128 Z3306 128)⟩,⟨Z785,Z1584,Z2432,Z3649⟩⟩,⟨⟨⟨Z290,Z3967,Z290,Z290⟩,(R (R u84 Z1017 84) u92 92),Z1868,(R u37 Z2712 37)⟩,⟨⟨Z465,Z4058,Z465,Z465⟩,(R u71 Z1175 71),Z2086,(R u121 Z2941 121)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4139,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1386,(R u101 Z2311 101),Z3372⟩,⟨Z808,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,Z871,Z1728,Z2586⟩,⟨⟨(R u7 Z337 7),Z4008,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1070 u69 69),(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨⟨Z535,Z4083,Z535,Z535⟩,(R u57 Z1239 57),(R (R Z2167 u74 74) u122 122),(R u121 Z3138 121)⟩,⟨(R Z728 u143 143),(R Z1496 u94 94),Z2367,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3928,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z903 84),Z1761,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z370 71),Z4026,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1109,(R u37 (R u7 Z1962 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z581,Z4103,Z581,Z581⟩,(R u121 Z1277 121),Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z768,Z1566,Z2394,Z3547⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3952,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z944 84),(R (R Z1839 u44 44) u164 164),Z2676⟩,⟨⟨Z446,Z4044,Z446,Z446⟩,(R u7 Z1146 7),(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨⟨Z632,Z4121,Z632,Z632⟩,Z1341,(R Z2275 u124 124),Z3319⟩,⟨Z791,Z1592,Z2439,Z3665⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3971,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1882 37),(R u101 Z2729 101)⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,Z1196,(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z678 u30 30) u142 142),(R Z4145 u62 62),(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R Z1390 u92 92),Z2329,Z3384⟩,⟨(R u1 Z817 1),(R u128 Z1642 128),Z2511,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3767,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z827 1),(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z320 71),(R Z3978 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,(R u101 Z1891 101),Z2760⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,(R u120 Z1217 120),Z2126,(R u121 Z3040 121)⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4152,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R (R Z1468 u30 30) u157 157),Z2342,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z884,Z1749,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z342 7),(R Z4015 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1077,(R u37 Z1915 37),Z2797⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,(R u57 Z1250 57),Z2183,(R u121 Z3150 121)⟩,⟨(R u71 Z742 71),Z1554,Z2373,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z908,(R Z1791 u3 3),Z2642⟩,⟨⟨(R u1 Z395 1),Z4033,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1126 u94 94),(R u101 (R u71 Z1997 71) 101),Z2843⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4108,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1296,Z2251,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z774,Z1574,Z2409,Z3610⟩⟩,⟨⟨⟨Z189,Z3959,Z189,Z189⟩,(R u84 Z952 84),Z1846,(R u120 Z2685 120)⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,(R u71 Z1163 71),Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z644,Z4130,Z644,Z644⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2285 37),Z3325⟩,⟨Z798,Z1603,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2560⟩,⟨⟨(R u71 Z328 71),Z4001,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1049 u5 5),(R u101 Z1898 101),(R u120 Z2781 120)⟩,⟨⟨Z520,Z4073,Z520,Z520⟩,(R u120 Z1223 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z714 7),(R Z4160 u62 62),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1472 u30 30) u157 157),(R Z2354 u62 62),Z3425⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3914,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z892 84),Z1753,Z2604⟩,⟨⟨(R u71 Z362 71),Z4019,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1095,(R u101 Z1937 101),Z2806⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4092,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1256,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z749 71),Z1558,Z2382,Z3503⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3945,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z917,Z1817,Z2646⟩,⟨⟨(R u1 Z402 1),Z4037,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1132 7),Z2022,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R Z621 u5 5),Z4114,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2260,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z778,Z1581,Z2424,Z3644⟩⟩,⟨⟨⟨Z285,Z3964,Z285,Z285⟩,(R u84 Z999 84),Z1865,Z2700⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,Z1381,(R u101 Z2304 101),Z3352⟩,⟨Z802,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2488,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,Z859,Z1724,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4005,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1060,Z1905,Z2788⟩,⟨⟨Z526,Z4079,Z526,Z526⟩,(R u120 (R u84 Z1227 84) 120),Z2154,(R u121 Z3132 121)⟩,⟨(R u7 Z722 7),Z1490,Z2362,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3922,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1758,Z2613⟩,⟨⟨(R u71 Z367 71),Z4023,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1941 101),Z2824⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4100 u62 62),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u121 Z1271 121),Z2203,Z3227⟩,⟨Z761,Z1563,Z2388,Z3521⟩⟩,⟨⟨⟨Z180,Z3949,Z180,Z180⟩,(R (R Z938 u3 3) u20 20),Z1825,(R u60 Z2655 60)⟩,⟨⟨(R Z436 u74 74),Z4041,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u7 Z1141 7),(R Z2035 u56 56),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z628,Z4118,Z628,Z628⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2270 u124 124),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z787,Z1585,Z2433,Z3651⟩⟩,⟨⟨⟨Z291,Z3968,Z291,Z291⟩,(R (R u84 Z1018 84) u92 92),Z1869,(R u37 Z2714 37)⟩,⟨⟨Z493,Z4059,Z493,Z493⟩,Z1177,(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨(R Z674 u142 142),Z4140,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1387,(R u101 Z2313 101),Z3373⟩,⟨Z809,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z873,Z1729,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z338 7),Z4009,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1072 u69 69),(R u37 Z1909 37),(R u120 Z2793 120)⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,(R u57 Z1242 57),(R (R Z2168 u74 74) u122 122),(R u121 Z3142 121)⟩,⟨(R u71 Z733 71),(R Z1497 u94 94),Z2368,Z3472⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3930,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z904 84),Z1765,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z386,Z4027,Z386,Z386⟩,Z1121,(R u37 (R u7 Z1971 7) 37),(R u120 Z2834 120)⟩,⟨⟨Z590,Z4104,Z590,Z590⟩,(R u121 Z1279 121),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z770,Z1568,Z2395,Z3550⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3953,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z945 84),(R (R Z1840 u44 44) u164 164),(R u84 Z2677 84)⟩,⟨⟨Z450,Z4045,Z450,Z450⟩,(R u7 Z1148 7),(R u120 Z2054 120),(R u57 Z2925 57)⟩,⟨⟨Z635,Z4122,Z635,Z635⟩,Z1353,Z2276,Z3321⟩,⟨Z794,Z1594,Z2450,Z3666⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3972,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1885 37),(R u101 Z2736 101)⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨⟨Z682,Z4146,Z682,Z682⟩,(R Z1391 u92 92),Z2330,Z3385⟩,⟨(R u1 Z819 1),(R (R Z1653 u92 92) u94 94),(R u121 Z2516 121),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3810,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z828 1),(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z321 71),Z3979,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1041,(R u101 Z1892 101),Z2772⟩,⟨⟨(R Z514 u3 3),Z4070,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u84 Z1219 84),Z2135,(R u121 Z3041 121)⟩,⟨⟨Z705,Z4153,Z705,Z705⟩,(R (R Z1469 u30 30) u157 157),Z2344,Z3413⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z885 u20 20),Z1750,Z2594⟩,⟨⟨(R u7 Z343 7),Z4016,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1080,(R u101 Z1932 101),Z2798⟩,⟨⟨Z548,Z4089,Z548,Z548⟩,(R u57 Z1251 57),Z2185,(R u128 Z3186 128)⟩,⟨(R u71 Z745 71),Z1555,Z2374,Z3496⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z909,Z1799,Z2643⟩,⟨⟨(R u1 Z396 1),Z4034,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1127 u94 94),(R u101 (R u71 Z1999 71) 101),Z2850⟩,⟨⟨(R Z597 u92 92),Z4109,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2253,(R u128 Z3293 128)⟩,⟨Z775,Z1577,Z2414,Z3613⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3961,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,Z1852,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z456,Z4052,Z456,Z456⟩,(R u71 Z1165 71),(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨(R Z647 u69 69),Z4131,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3327⟩,⟨Z799,Z1604,(R u128 Z2464 128),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,(R u101 Z1899 101),(R u120 Z2783 120)⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,(R u120 Z1224 120),(R (R Z2142 u58 58) u170 170),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z716 7),Z4161,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1473 u157 157),Z2356,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3916,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z894 84),Z1754,Z2606⟩,⟨⟨(R u71 Z364 71),Z4020,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1938 101),Z2817⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4093,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u71 Z751 71),Z1559,Z2383,Z3505⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3946,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z928,Z1818,Z2647⟩,⟨⟨(R u1 Z405 1),Z4038,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1135 7),Z2026,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R Z623 u5 5),Z4115,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2262,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z779,Z1582,Z2427,Z3645⟩⟩,⟨⟨⟨Z287,Z3965,Z287,Z287⟩,(R u84 Z1002 84),Z1866,(R u37 Z2703 37)⟩,⟨⟨Z461,Z4056,Z461,Z461⟩,(R u71 Z1172 71),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z653,Z4135,Z653,Z653⟩,Z1384,(R u101 Z2307 101),Z3353⟩,⟨Z803,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,Z1726,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,Z1064,(R u37 Z1906 37),(R u120 Z2790 120)⟩,⟨⟨Z529,Z4080,Z529,Z529⟩,(R u120 Z1228 120),(R Z2164 u122 122),(R u121 Z3136 121)⟩,⟨(R u7 Z723 7),(R Z1494 u94 94),Z2365,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z901 84),Z1759,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z368 71),Z4024,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1102 u30 30) u150 150),Z1957,(R Z2829 u56 56)⟩,⟨⟨Z577,Z4101,Z577,Z577⟩,(R u121 Z1274 121),Z2217,Z3231⟩,⟨Z764,Z1564,Z2389,Z3524⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3950,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z940 u3 3) u20 20),Z1831,(R u60 Z2661 60)⟩,⟨⟨Z443,Z4042,Z443,Z443⟩,(R u7 Z1143 7),(R u120 Z2049 120),(R u120 Z2908 120)⟩,⟨⟨Z629,Z4119,Z629,Z629⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z2272 u124 124),Z3317⟩,⟨Z788,Z1590,Z2435,Z3661⟩⟩,⟨⟨⟨Z293,Z3969,Z293,Z293⟩,(R u84 Z1019 84),Z1870,(R u37 Z2716 37)⟩,⟨⟨Z496,Z4060,Z496,Z496⟩,Z1182,(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4141,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3375⟩,⟨Z811,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,Z881,Z1732,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1073 u69 69),(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨⟨Z541,Z4085,Z541,Z541⟩,(R u57 Z1244 57),(R (R Z2169 u74 74) u122 122),(R u121 Z3143 121)⟩,⟨(R u71 Z736 71),(R Z1498 u94 94),Z2370,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3936 u62 62),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z905 84),Z1773,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z387,Z4028,Z387,Z387⟩,(R Z1123 u94 94),(R u37 (R u7 Z1973 7) 37),(R u120 Z2836 120)⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4105,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,(R u121 Z1280 121),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z771,Z1569,Z2401,Z3551⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,(R u84 Z947 84),(R (R Z1842 u44 44) u164 164),(R u120 Z2679 120)⟩,⟨⟨Z452,(R Z4048 u62 62),Z452,Z452⟩,(R u7 Z1149 7),(R u120 Z2056 120),(R u57 Z2926 57)⟩,⟨⟨Z637,Z4123,Z637,Z637⟩,Z1355,(R u37 Z2278 37),Z3322⟩,⟨Z795,Z1595,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3973,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1023,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,(R u84 Z1209 84),(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4147,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R Z1392 u92 92),Z2333,Z3386⟩,⟨(R u1 Z821 1),Z1659,(R u121 Z2519 121),Z3754⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
