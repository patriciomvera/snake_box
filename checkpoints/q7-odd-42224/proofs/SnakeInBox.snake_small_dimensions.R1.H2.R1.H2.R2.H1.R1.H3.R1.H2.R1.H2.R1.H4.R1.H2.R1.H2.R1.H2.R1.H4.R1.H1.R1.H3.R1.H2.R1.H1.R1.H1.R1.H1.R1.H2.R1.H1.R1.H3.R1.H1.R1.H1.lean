import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 51132995625029) (lf 1144052859925168320)) (node (node (lf 14027202705) (lf 13893058618) (lf 14027202705) (lf 14027202705)) (lf 106114751766673) (lf 53332555767885) (lf 3244331)) (node (node (lf 10404369013426501148690) (lf 123159664394326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971869) (lf 1612349146650951718) (lf 3178845)) (node (lf 1351717) (lf 1477224663142154308) (lf 1974385) (lf 1491079))) (node (node (node (lf 1237127) (lf 98967589650476) (lf 1237127) (lf 1237127)) (lf 97318390292621) (lf 65427317907527) (lf 3547567)) (node (node (lf 29138736029701) (lf 126456722931776) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 121510330736797) (lf 3391803)) (node (node (lf 86322065875085) (lf 16913399920) (lf 86322065875085) (lf 86322065875085)) (lf 106115691372719) (lf 136905372803273) (lf 3539301)) (node (lf 88253503491431971867082756) (lf 1925325) (lf 1007667) (lf 15435874311))) (node (node (node (lf 110512261177481) (lf 102266661453876) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 136903762043093) (lf 3211543)) (node (node (lf 17044108140563) (lf 13893173320) (lf 17044108140563) (lf 17044108140563)) (lf 104465886920854) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 10805829783) (lf 21475369008) (lf 1925291) (lf 3482023)) (node (lf 100617059360931) (lf 15906513101) (lf 139104060407996) (lf 105563317338136))) (node (node (node (lf 1433745) (lf 1491011) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 9150593986187843240136) (lf 3490077)) (node (node (lf 153933305790472) (lf 15436734566) (lf 153933305790472) (lf 153933305790472)) (lf 106115557187741) (lf 1925351) (lf 3211601)) (node (lf 8265006124671624773784) (lf 13691846853) (lf 1080994218401956012) (lf 3408255)) (node (lf 792726454291169416) (lf 62128917192781) (lf 17114833089) (lf 12215091228)))) (node (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 102816082649251) (lf 1531274456545771588) (lf 3195139)) (node (node (lf 5570207763) (lf 126456320278586) (lf 5570207763) (lf 5570207763)) (lf 132504104607913) (lf 12839352759550854397980) (lf 3457325)) (node (node (lf 102265185861787) (lf 16913186902) (lf 102265185861787) (lf 102265185861787)) (lf 35738356244527) (lf 15638257863) (lf 3375457)) (node (lf 29140078338083) (lf 128106595147973) (lf 62129722499121) (lf 12886007872))) (node (node (node (lf 13745036271621) (lf 109962706092076) (lf 13745036271621) (lf 13745036271621)) (lf 8707709976289488486564) (lf 12618104422856248672278) (lf 3326217)) (node (node (lf 46732801187861) (lf 139650862661696) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 9298167940976811344028) (lf 3277119)) (node (node (lf 6936696433977169445004) (lf 17047715966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015911309471) (lf 1117024664621465800) (lf 3457383)) (node (lf 99517413531813) (lf 128657491869900) (lf 8523800663) (lf 2031623))) (node (node (node (lf 1155085) (lf 12080242740) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 119311441666201) (lf 3375385)) (node (node (lf 10256524826167014998022) (lf 126457259802696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 67624193450011) (lf 9371954918371161129118) (lf 3408201)) (node (lf 14966579355) (lf 565315) (lf 7315742765) (lf 3391859)) (node (lf 8486322024707295297670) (lf 15906480269) (lf 69826438225983) (lf 13892780056))) (node (node (node (lf 1695919) (lf 14228570196) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 6376104027) (lf 3309861)) (node (node (lf 119307280507017) (lf 2031823) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021045) (lf 7315431461) (lf 3391829)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 62129856929839) (lf 3539327)) (node (lf 1044931881915957384) (lf 62128917192721) (lf 17114734785) (lf 109961632350236)))) (node (node (node (node (lf 4630618117) (lf 116559507521576) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 1531274456545656852) (lf 3285391)) (node (node (lf 15944596496403) (lf 139650460008506) (lf 15944596496403) (lf 15944596496403)) (lf 8855301943827363070096) (lf 121510733455517) (lf 3309873)) (node (node (lf 51129237069845) (lf 16644833376) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956063) (lf 15503777959) (lf 3490145)) (node (lf 24741763391493) (lf 7969930299079227113608) (lf 1657386792661942320) (lf 1695751))) (node (node (node (lf 22541666230281) (lf 117659287601196) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 122060287959238) (lf 3162383)) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (lf 12617949332) (lf 69825498701915) (lf 3440961)) (node (lf 8117414157133615890572) (lf 9371810785588751483038) (lf 1117024664621220008) (lf 3391851)) (node (lf 56627600613411) (lf 7315529805) (lf 8523833451) (lf 17046683655))) (node (node (node (lf 9887797112474236461060) (lf 123157382692916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 123709622493337) (lf 3490073)) (node (node (lf 118209782161559) (lf 139651399532616) (lf 118209782161559) (lf 118209782161559)) (lf 11585104749883086422042) (lf 1585320401457348688) (lf 3539273)) (node (lf 106113677910173) (lf 46734412161093) (lf 7315497005) (lf 3539315)) (node (lf 10920688686960707141640) (lf 778319) (lf 14093884496544365527102) (lf 126454038577176))) (node (node (node (lf 3288473609) (lf 16107618416) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 14967087323) (lf 3375401)) (node (node (lf 972865490711134344) (lf 17047347326) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557138605) (lf 23891312676) (lf 3539285)) (node (lf 3422871587) (lf 963883583378350214) (lf 69826438324327) (lf 10470088732)) (node (lf 58827026571307) (lf 8855446076609906966672) (lf 16980517089) (lf 117658213859356)))) (node (node (node (node (lf 188423) (lf 131952670539816) (lf 188423) (lf 188423)) (lf 11068262641749675245580) (lf 118761551593620) (lf 3416479)) (node (node (lf 46732801122323) (lf 13893107776) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 139103322218701) (lf 3473717)) (node (node (lf 1279072873654468620) (lf 16644882534) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 11732696719070832476190) (lf 132506789404841) (lf 3391845)) (node (lf 2751766533) (lf 8560262142083443753096) (lf 1007735) (lf 14362001415))) (node (node (node (lf 79791760533807327459983364) (lf 16644407340) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 999917878962077846) (lf 3293455)) (node (node (lf 116558702772373) (lf 2031683) (lf 116558702772373) (lf 116558702772373)) (lf 104465886920854) (lf 69825498701855) (lf 3547567)) (node (lf 4228112407) (lf 175926223028272) (lf 7449960491) (lf 3375473)) (node (lf 96218610196643) (lf 5167947789) (lf 8255135803) (lf 94568200896536))) (node (node (node (lf 112160656195725) (lf 16912908340) (lf 112160656195725) (lf 112160656195725)) (lf 62125695688745) (lf 136904298930377) (lf 3277083)) (node (node (lf 1253401) (lf 14362992726) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 193520556802128) (lf 3260747)) (node (lf 106113677893785) (lf 5704884293) (lf 139104396091597) (lf 3219847)) (node (lf 1333091880732508168) (lf 1827023) (lf 140203706269886) (lf 139648178307096))) (node (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (lf 132503030849705) (lf 1810525) (lf 3506473)) (node (node (lf 32437673631771) (lf 131955623329876) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472877) (lf 65428391780423) (lf 3473751)) (node (lf 1351843) (lf 44535120453701) (lf 132507192058031) (lf 11543830572)) (node (lf 58827831861283) (lf 6107619411) (lf 16712081601) (lf 16644276252))))) (node (node (node (node (node (lf 1335431) (lf 12215189544) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 51132995624981) (lf 1144050660901912768)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 53332555767837) (lf 3309867)) (node (node (lf 102815008792731) (lf 126458199326806) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 1612353544697462822) (lf 3277149)) (node (lf 24741763391523) (lf 1477220814650114056) (lf 62129856946257) (lf 12482723847))) (node (node (node (lf 1368199) (lf 12215222316) (lf 1368199) (lf 1368199)) (lf 130303739125901) (lf 52232641372183) (lf 3178761)) (node (node (lf 46730922074117) (lf 131954281152576) (lf 46730922074117) (lf 46730922074117)) (lf 169328347856932) (lf 139103053717661) (lf 3506491)) (node (node (lf 121506572230805) (lf 139654083887216) (lf 121506572230805) (lf 121506572230805)) (lf 106115691372703) (lf 136905372803241) (lf 3359079)) (node (lf 95119098552483) (lf 1794255) (lf 679987) (lf 15436144742))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 119311441764505) (lf 3227927)) (node (node (lf 47830433718291) (lf 116561655005256) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 12819112095) (lf 12953575613) (lf 1941613) (lf 3506545)) (node (lf 127005875298467) (lf 14832738501) (lf 2089087) (lf 10201096216))) (node (node (node (lf 1695889) (lf 13423263816) (lf 1695889) (lf 1695889)) (lf 35737416605713) (lf 8265118743802991411352) (lf 3522845)) (node (node (lf 153933305774088) (lf 16107044943) (lf 153933305774088) (lf 153933305774088)) (lf 139101174472891) (lf 1892515) (lf 3342673)) (node (lf 8265006124671624773776) (lf 14228750533) (lf 1957999) (lf 3441023)) (node (lf 1044931881915957412) (lf 62128917192777) (lf 17114800369) (lf 102265050841116)))) (node (node (node (node (lf 2483101701) (lf 109962437656616) (lf 2483101701) (lf 2483101701)) (lf 129205167055019) (lf 1531274456545771540) (lf 3227907)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 139103322218715) (lf 3522861)) (node (node (lf 119857371906203) (lf 139652339056726) (lf 119857371906203) (lf 119857371906203)) (lf 35738356244511) (lf 15638257831) (lf 3408225)) (node (lf 3020202019) (lf 128106595147913) (lf 1657386792662171728) (lf 1105987))) (node (node (node (lf 22541666164741) (lf 11543371820) (lf 22541666164741) (lf 22541666164741)) (lf 8707655931444491223180) (lf 12618104419007622332438) (lf 3178765)) (node (node (lf 46732801122309) (lf 13422362691) (lf 46732801122309) (lf 46732801122309)) (lf 169328347742228) (lf 9298167940976408625308) (lf 3350935)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 1117024664621465768) (lf 3506535)) (node (lf 94569275629730) (lf 1679437) (lf 7986798679) (lf 2031751))) (node (node (node (lf 24740957921293) (lf 13893009460) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 136903762043033) (lf 3408153)) (node (node (lf 10256777031044682629126) (lf 131954818023496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11585104751532957909034) (lf 9371954918370892693662) (lf 3424585)) (node (lf 12819095703) (lf 581699) (lf 7584194637) (lf 3424627)) (node (lf 1384489) (lf 1695823) (lf 14093884496544902529118) (lf 116558433779736))) (node (node (node (lf 927837191354318982) (lf 14362787926) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695639569) (lf 6241869907) (lf 3211559)) (node (node (lf 720660063086346376) (lf 2064463) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916399599773) (lf 23891640388) (lf 3424597)) (node (lf 2617548835) (lf 98531217785703672605851654) (lf 69826572574823) (lf 10200743943)) (node (lf 1044931881915941000) (lf 101553310987325458780586000) (lf 16980582641) (lf 10469629980)))) (node (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 59926672416811) (lf 120960776315076) (lf 3293443)) (node (node (lf 29138736029715) (lf 12885450816) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 139103053766813) (lf 3375413)) (node (node (lf 1279038238836817932) (lf 16913268832) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 69823216705583) (lf 131407143297191) (lf 3514795)) (node (lf 3020234789) (lf 8560226109437932765320) (lf 1657386792527724592) (lf 1695879))) (node (node (node (lf 40133852274697) (lf 123156845821996) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 999917878962077846) (lf 3211535)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (lf 12148048020) (lf 53332690034719) (lf 3473729)) (node (lf 2080595991) (lf 9371810785588483047582) (lf 1925227) (lf 3539307)) (node (lf 56628003282983) (lf 5436448781) (lf 8523833435) (lf 17046757502))) (node (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622125) (lf 136903762026697) (lf 3522841)) (node (node (lf 118209782210711) (lf 14227767375) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124557991190806554) (lf 193520556818524) (lf 3162443)) (node (lf 106113677910169) (lf 5167980613) (lf 139104396091627) (lf 3252619)) (node (lf 1333091880732508196) (lf 909391) (lf 14093884494345342271550) (lf 131951596797976))) (node (node (node (lf 5435957257) (lf 2031798) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 14832853147) (lf 3408169)) (node (node (lf 972865490711117960) (lf 117661971955796) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557138589) (lf 195720318058532) (lf 3359063)) (node (lf 10699336765825203077155) (lf 1035941177416278150) (lf 69826438324271) (lf 11274616839)) (node (lf 32438613270563) (lf 5839167571) (lf 16980517057) (lf 123155772080156)))) (node (node (node (node (lf 319495) (lf 16644374568) (lf 319495) (lf 319495)) (lf 11068532859376786292772) (lf 120960574849172) (lf 3449251)) (node (node (lf 15944596496389) (lf 116561118134336) (lf 15944596496389) (lf 15944596496389)) (lf 3959840787) (lf 123709890863261) (lf 3506485)) (node (node (lf 1279072873654419468) (lf 16913317990) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 106115691405495) (lf 136904835915977) (lf 3424613)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 974931) (lf 14362402902))) (node (node (node (lf 79791760605864921497911300) (lf 16912842796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 122060220711062) (lf 3326223)) (node (node (lf 116560313385109) (lf 2064451) (lf 116560313385109) (lf 116560313385109)) (lf 12752183462) (lf 69825364451415) (lf 3178821)) (node (lf 6375596055) (lf 21475369022) (lf 13355992209000642732074) (lf 3408241)) (node (lf 100616656707747) (lf 7315628109) (lf 16980484317) (lf 98966247473176))) (node (node (node (lf 253969) (lf 139650057355316) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 123709622395033) (lf 3375389)) (node (node (lf 1261021641035644936) (lf 15033172047) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103366643761306) (lf 15101321437) (lf 3293515)) (node (lf 106113677893777) (lf 5704818693) (lf 139104396091565) (lf 3416479)) (node (lf 1333091880732491784) (lf 1958095) (lf 17114833145) (lf 92369446043676))) (node (node (node (lf 14026940553) (lf 12482797626) (lf 14026940553) (lf 14026940553)) (lf 106114751766697) (lf 53332555817045) (lf 3522857)) (node (node (lf 32437539397651) (lf 16644735060) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472861) (lf 61029808136231) (lf 3490135)) (node (lf 11476983971) (lf 40136939708425) (lf 140203773452463) (lf 12080021511)) (node (lf 10994736874783114616866) (lf 5839151123) (lf 16711950529) (lf 16912711708))))) (node (node (node (node (node (lf 1327238) (lf 102265856147496) (lf 1327238) (lf 1327238)) (lf 129204227498147) (lf 46734814781461) (lf 3162371)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 53332555702301) (lf 3391789)) (node (node (lf 120407194837147) (lf 131955757547606) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 13208400242012120989734) (lf 3318163)) (node (lf 29139809902627) (lf 1477224663142154248) (lf 62129856946225) (lf 12483354682))) (node (node (node (lf 1630343) (lf 102266124582956) (lf 1630343) (lf 1630343)) (lf 130304007577765) (lf 65427317907479) (lf 3211529)) (node (node (lf 46732801155093) (lf 16644571200) (lf 46732801155093) (lf 46732801155093)) (lf 169328347856916) (lf 139103053652125) (lf 3522875)) (node (node (lf 103914654638229) (lf 2064632) (lf 103914654638229) (lf 103914654638229)) (lf 140200686117047) (lf 132506789159081) (lf 3408231)) (node (lf 99517145063587) (lf 1925327) (lf 1666398940255895602) (lf 16107044871))) (node (node (node (lf 900803498022609030) (lf 12080144436) (lf 900803498022609030) (lf 900803498022609030)) (lf 12819243183) (lf 136904298930391) (lf 3277079)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 140202699612375) (lf 3342663)) (node (lf 10671579287) (lf 12953575585) (lf 7584194667) (lf 3539313)) (node (lf 127005875364007) (lf 15906480325) (lf 69826975227967) (lf 109961363914776))) (node (node (node (lf 1433759) (lf 1491023) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 9150593986187708924056) (lf 3522847)) (node (node (lf 84122774184073) (lf 16107823216) (lf 84122774184073) (lf 84122774184073)) (lf 103916399665325) (lf 1925283) (lf 3277139)) (node (lf 8265006124671624741008) (lf 1630279) (lf 62129856929895) (lf 3473791)) (node (lf 8560081976655523119240) (lf 53331750363153) (lf 17114800353) (lf 105563585773596)))) (node (node (node (node (lf 4630585349) (lf 11274936360) (lf 4630585349) (lf 4630585349)) (lf 129205167022243) (lf 1531270608053633044) (lf 3252619)) (node (node (lf 82814444134824463330082835) (lf 16644522042) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827497320616) (lf 123709890977949) (lf 3178801)) (node (node (lf 119859250970779) (lf 126458870415456) (lf 119859250970779) (lf 119859250970779)) (lf 69823350956091) (lf 131407277777063) (lf 3440993)) (node (lf 3557072931) (lf 128106595131529) (lf 1657386792662171696) (lf 13422362631))) (node (node (node (lf 40133852209157) (lf 13892943916) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488486540) (lf 12618104422856248573974) (lf 3195149)) (node (node (lf 83418980732527781374738436) (lf 1695811) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996881045) (lf 1826911) (lf 3375425)) (node (lf 8117414157133615939724) (lf 140200551833775) (lf 1080992019110232232) (lf 3539303)) (node (lf 98967322140834) (lf 5436448837) (lf 16712016089) (lf 2064391))) (node (node (node (lf 24740957888517) (lf 116560312827956) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 123709622493385) (lf 3424537)) (node (node (lf 100615985504407) (lf 16644636744) (lf 100615985504407) (lf 100615985504407)) (lf 11585104751532957909018) (lf 1843297) (lf 3457353)) (node (lf 14966579351) (lf 680003) (lf 7584194605) (lf 3473779)) (node (lf 22542605918217) (lf 663631) (lf 14093884496544902529086) (lf 117657945423896))) (node (node (node (lf 1187857) (lf 15033876576) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 6376087579) (lf 3227943)) (node (node (lf 972865490711134356) (lf 2064591) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100906021037) (lf 23891640356) (lf 3473749)) (node (lf 2885984291) (lf 98531217821735768159698950) (lf 62129856897071) (lf 10201653272)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 16980582625) (lf 13892812828)))) (node (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 26941055082509) (lf 990910679573102740) (lf 3326211)) (node (node (lf 46730922074131) (lf 109964048269376) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 139103322218709) (lf 3391797)) (node (node (lf 10478164980977407000588) (lf 139653010145376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 69823216705567) (lf 1071984270166769830) (lf 3539297)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 16175194289) (lf 14227767303))) (node (node (node (lf 40134926016521) (lf 126455380754476) (lf 40134926016521) (lf 40134926016521)) (lf 3288719403) (lf 122060287959190) (lf 3244303)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 69825498701911) (lf 3506497)) (node (lf 4228112411) (lf 1581121) (lf 7449976939) (lf 3211631)) (node (lf 10846892702916925472774) (lf 6241755205) (lf 8523833403) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 131953475846196) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 119311307448473) (lf 3195163)) (node (node (lf 819742003801809030) (lf 14228774996) (lf 819742003801809030) (lf 819742003801809030)) (lf 104466222637226) (lf 1585320401457348688) (lf 3195211)) (node (lf 123705863954585) (lf 5704851525) (lf 132507057873069) (lf 3449251)) (node (lf 10920688686960707141640) (lf 1712335) (lf 17114718399) (lf 16644243480))) (node (node (node (lf 5436219409) (lf 2064566) (lf 5436219409) (lf 5436219409)) (lf 132503030849709) (lf 14967070875) (lf 3424553)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 139101174472885) (lf 195720318058532) (lf 3408215)) (node (lf 11208532131) (lf 1035945575865442438) (lf 69826438291503) (lf 11275395112)) (node (lf 58827831877675) (lf 6107603027) (lf 16980385985) (lf 126454307012636)))) (node (node (node (node (lf 581639) (lf 16912810024) (lf 581639) (lf 581639)) (lf 11068532859376786292748) (lf 1761367) (lf 3482023)) (node (node (lf 29139004497941) (lf 117660629778496) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 139103322218653) (lf 3522869)) (node (node (lf 88521223397525) (lf 139653412798566) (lf 88521223397525) (lf 88521223397525)) (lf 106115691405487) (lf 136904835915945) (lf 3457381)) (node (lf 3557138469) (lf 1695949) (lf 974899) (lf 15033171975))) (node (node (node (lf 92919001391241) (lf 139649520484396) (lf 92919001391241) (lf 92919001391241)) (lf 3154468903) (lf 123709622509781) (lf 3490067)) (node (node (lf 116560313417877) (lf 17046683715) (lf 116560313417877) (lf 116560313417877)) (lf 12752183446) (lf 52232909938719) (lf 3227973)) (node (lf 6375858207) (lf 175926223028272) (lf 1941739) (lf 3441009)) (node (lf 100617059377319) (lf 6241755149) (lf 16980484285) (lf 12215058456))) (node (node (node (lf 9961593105864873607174) (lf 12483739706) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 136904298930329) (lf 3391773)) (node (node (lf 153933305790484) (lf 15034081376) (lf 153933305790484) (lf 153933305790484)) (lf 106115557187765) (lf 15101304993) (lf 3342667)) (node (lf 106113677861009) (lf 97926090784102505085681668) (lf 132507057627309) (lf 3359103)) (node (lf 92919941079177) (lf 1712209) (lf 17114833137) (lf 94568469331996))) (node (node (node (lf 11879587985) (lf 109963645616186) (lf 11879587985) (lf 11879587985)) (lf 97318390276241) (lf 53332555816989) (lf 3162411)) (node (node (lf 50031738724379) (lf 16913170516) (lf 50031738724379) (lf 50031738724379)) (lf 103915996946589) (lf 1612353545167495238) (lf 3539287)) (node (lf 1368227) (lf 44535120453641) (lf 8855513644349823500462) (lf 12080701492)) (node (lf 10994736881380318601250) (lf 102157552558725185994768402) (lf 1144052860462170336) (lf 139648446742556))))) (node (node (node (node (node (lf 872488965) (lf 105564391079976) (lf 872488965) (lf 872488965)) (lf 129205167038635) (lf 51132995510293) (lf 3187075)) (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 51132995575837) (lf 3440941)) (node (node (lf 120409073885339) (lf 16644751446) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 13208400242012120989734) (lf 3342687)) (node (lf 2751766563) (lf 1477224663142137864) (lf 62129856716849) (lf 12885426183))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (lf 6936768500368374268044) (lf 12618104422856248672326) (lf 3227913)) (node (node (lf 29139004465157) (lf 16913006656) (lf 29139004465157) (lf 29139004465157)) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3244351)) (node (node (lf 121506572181645) (lf 17047683198) (lf 121506572181645) (lf 121506572181645)) (lf 105015911309487) (lf 136904835670185) (lf 3424615)) (node (lf 99517413499043) (lf 1925339) (lf 8523800679) (lf 16107233392))) (node (node (node (lf 900812294115631238) (lf 109963242962996) (lf 900812294115631238) (lf 900812294115631238)) (lf 16040468655) (lf 136903762043081) (lf 3326231)) (node (node (lf 47830836371475) (lf 123158724870216) (lf 47830836371475) (lf 47830836371475)) (lf 34638576115739) (lf 140202699612319) (lf 3375433)) (node (lf 12819095707) (lf 869299194305052832) (lf 62129722712109) (lf 3359091)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 69826975096895) (lf 10201194520))) (node (node (node (lf 1695903) (lf 1695926) (lf 1695903) (lf 1695903)) (lf 35737416572945) (lf 1794139) (lf 3359011)) (node (node (lf 119307280507029) (lf 2031695) (lf 119307280507029) (lf 119307280507029)) (lf 103916399665309) (lf 15705358498) (lf 3375445)) (node (lf 8265006124671490523280) (lf 56630687899719) (lf 69826572574827) (lf 3506559)) (node (lf 1044928033423917192) (lf 62127843385361) (lf 17114800321) (lf 10469531676)))) (node (node (node (node (lf 2483134469) (lf 13892911144) (lf 2483134469) (lf 2483134469)) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 3260675)) (node (node (lf 1220629) (lf 16912957498) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 139103053766869) (lf 3244337)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 128108608413863) (lf 3473761)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 13577312605488510795824) (lf 13422878792))) (node (node (node (lf 40134925950981) (lf 116559775957036) (lf 40134925950981) (lf 40134925950981)) (lf 8707709974640019669132) (lf 119311441649815) (lf 3244301)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (lf 12617949348) (lf 53332690034775) (lf 3408193)) (node (lf 8117414155484147122316) (lf 140200551833759) (lf 1117020816129196200) (lf 3359083)) (node (lf 1368103) (lf 6241787981) (lf 16712007896) (lf 2064519))) (node (node (node (lf 42334217805837) (lf 117659824472116) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 136904298930389) (lf 3473689)) (node (node (lf 118208171548823) (lf 16913072200) (lf 118208171548823) (lf 118208171548823)) (lf 11585104751532957843482) (lf 53332690051153) (lf 3490121)) (node (lf 14966841503) (lf 1613893) (lf 62129722466349) (lf 3506547)) (node (lf 26940786663433) (lf 647239) (lf 14093884496544902398014) (lf 123155503644696))) (node (node (node (lf 5435957261) (lf 15436529766) (lf 5435957261) (lf 5435957261)) (lf 91882494582086001678942224) (lf 104576584825608357357961242) (lf 3326247)) (node (node (lf 972861642219094152) (lf 17046683727) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100906021021) (lf 195720318058532) (lf 3490133)) (node (lf 2886000675) (lf 127008023060679) (lf 69826572574767) (lf 10469212167)) (node (lf 32438747504683) (lf 132505178546321) (lf 16980582593) (lf 116558702215196)))) (node (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (lf 59926672416781) (lf 120960776315028) (lf 3350935)) (node (node (lf 29139004465171) (lf 12885549120) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 123709890928797) (lf 3424565)) (node (node (lf 1279072873654468628) (lf 131956831289446) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 11732417495893935505438) (lf 136905372803303) (lf 3375461)) (node (lf 3557105701) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 14228185172))) (node (node (node (lf 40134926082057) (lf 131952938975276) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 118761685827734) (lf 3260687)) (node (node (lf 98966516727957) (lf 16107044931) (lf 98966516727957) (lf 98966516727957)) (lf 105015642742935) (lf 53332690001951) (lf 3522881)) (node (lf 6375596059) (lf 175926223028272) (lf 7315742763) (lf 3285391)) (node (lf 10847144907794593103878) (lf 7315497029) (lf 8255266875) (lf 92369177608216))) (node (node (node (lf 112711552966797) (lf 16644472884) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 136903762026649) (lf 3244315)) (node (node (lf 963857191877664902) (lf 14362001487) (lf 963857191877664902) (lf 963857191877664902)) (lf 104466222637210) (lf 193520556818512) (lf 3244363)) (node (lf 88521223381137) (lf 4899512325) (lf 139104127639725) (lf 3187075)) (node (lf 1333088032240467976) (lf 1695943) (lf 17114587327) (lf 16912678936))) (node (node (node (lf 10805715081) (lf 17047142526) (lf 10805715081) (lf 10805715081)) (lf 106114751783081) (lf 122060556427418) (lf 3457321)) (node (node (lf 17044376608787) (lf 126458065109076) (lf 17044376608787) (lf 17044376608787)) (lf 106115557073053) (lf 1892455) (lf 3424599)) (node (lf 11476967587) (lf 1646665) (lf 110620845065368920025317422) (lf 11543085063)) (node (lf 58827831894059) (lf 5704933395) (lf 16712081633) (lf 131951865233436)))) (node (node (node (node (lf 1122439) (lf 139649252048936) (lf 1122439) (lf 1122439)) (lf 11068532859376786243596) (lf 47834326425623) (lf 3514795)) (node (node (lf 46731190542357) (lf 123158187999296) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 139103053717709) (lf 3359035)) (node (node (lf 88521223397517) (lf 16644964464) (lf 88521223397517) (lf 88521223397517)) (lf 106115691405471) (lf 128108608430249) (lf 3506533)) (node (lf 3557072901) (lf 1794253) (lf 1007699) (lf 15033491552))) (node (node (node (lf 110511187435657) (lf 12215287860) (lf 110511187435657) (lf 110511187435657)) (lf 7449468971) (lf 119311441764553) (lf 3178773)) (node (node (lf 1237015) (lf 13422420040) (lf 1237015) (lf 1237015)) (lf 12282282134) (lf 69825364418591) (lf 3162439)) (node (lf 10551960982613777399830) (lf 175926223028272) (lf 15906726059) (lf 3457393)) (node (lf 127005875314855) (lf 14027432133) (lf 16980353213) (lf 102264782405656))) (node (node (node (lf 1302673) (lf 12886392896) (lf 1302673) (lf 1302673)) (lf 26941055115281) (lf 136903761928345) (lf 3440925)) (node (node (lf 1261021641035644936) (lf 15435874383) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187757) (lf 15101206689) (lf 3178833)) (node (lf 123705863905425) (lf 117111747322053) (lf 139104127393965) (lf 3383707)) (node (lf 128104447402121) (lf 53331750395977) (lf 17114833121) (lf 98966515908636))) (node (node (node (lf 14027071633) (lf 12482895930) (lf 14027071633) (lf 14027071633)) (lf 132503030833321) (lf 51133398294557) (lf 3195179)) (node (node (lf 10404368998033204142098) (lf 139652204838996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971885) (lf 1612353545167495206) (lf 3359067)) (node (lf 1400995) (lf 44535120437257) (lf 9372026984762365821102) (lf 1490951)) (node (lf 96218878664867) (lf 1744981) (lf 1144052860462039232) (lf 94569274638376))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa04139806a8ca71c34569464d8eaa1932310c6210ca52bce357833a8c6718cc02e4af1926e1b22150c293032e0a844c2c98501c52bbe1b384fc95db02cc1584aeb8a9a186630c86ae8c3b187433b4ae9857a21da573c1bf05751c662a686198c321c62572c48309b216242764ae392ba076a570c7550ce92b7e04f8ab295bb26cc26c4adb83b62b6619f895d92ba19d256bc3e3070e2b5619f895d0d952b4e1f184d88daf1b5c1cd4ad188ca10da4f6c9ed156d2b3e134803703b62b360718acb8cee1d043274ac9940619ca4b4c3010ff91d1e1f985ab081a25a4373875f0e8d2b1e0688436958b0d5427a4ac3889616ba560c0a9157f120c55b4abd8a9a13b255dc26906812ae61aa89f2956f0d542084ab584d226b2559c03701c52ac606882bc955f02942064aad83760aea36cc19103b518461cd86110db12aae05f8a26955306bc2814aa78e261942552c2bf057602fc1838aa381ba2a8619b8a9f92ba193254ec2ed040e08ba4c0c15513012a6e1f183849533034415f47198e3213b24d3c5a10b3a269a54bc0a505551bce3af86f2952b11cc08546a980ba0c6431fc6370e6e1aa2056c001015a18143ab863e95270334035475d8eba1d7c349427984f201aa548c4e30009154e2a9855907511b4e1b784308c0f181c369839a951f03445134a8d8ad612d42e84a8b8eb218220b3c26d07d2164a0b0c16100be059a544c071067d11d60e6816b036905260a4847509912a1e1f98428950b029415285a30819174e2d384fe8ba3174c2cc85d0950716d41654a818b3a16842e74a7f8b4229f62788949054529ee0cb885694f3093412381e88dd71d5437544df8282137a53bc27b14bd29d610182d494e719840358a7182060ca416b466184021982537c4c508ed29b62b5858a94d7150c2e04a6986de10ea533c6d50735299605a8a388cc30c9c16a461f8c3e19824abc30105611ba6374830712ad298e30c86e90819298614982a894bf068c0f04a5d82060b6a52dc20305b529660588a388c2f191c1cd86170db929362b58590863f2934089431d863a0c7a52bc4b50b9d25e64bc82d494ab09c40354a53815e0ac2528c1bd149f0c9c15c4a4d9272197a525c219043e14dc0fe4a498a4e11642d74a47860e0cf2522c3070579290e0f4817503d5270e4e1872294830c6c15e4a3f9306103251ec2ef05ad28ee19582bc9473128c20b4a3789ca0ea238ec4f10e3a187434c82aa946b0bfc0d382b49467069c4ef465d8eb61972518c9e1055528be0be8004945b09fc0f54a2b8352277a4d6c2ab0d2b26b434a4a29926a0aca513c36f086d26b630c89ac944b259427a4a2392c6140a289c5130bb1137e26f81629443114c2d74a1f8d3a0a9a50ec1bb00090c7e18f806a94371c743a086ec9433008c0024a0f837a283a50bc245142b050c0354a13800a28460dd82be941f0c8415c4a0d84ee06f40f44a0b8c3a1a62504c3d507ae0e5a331c6210cc51a263a08688940f09dc0354a058e76280e3ad87189403069415749ff89ea27f638c86190e76164a4fdc45f13f3149c2d749f788be16ba1dfc397072a0efc1b149f5890627b230dc61b0e1927ce1f9840c93e3190432ac7590ca91a5e35786858eb61a12343c6870d2d1e9e3d3800493df1eac00246878eaa1a1a4f6c4d9135f26bc374496592ca1c624f5c9e709e127964f282a693d3068c3bec77d0009279e4ab871893cb1a6430e871d09e1278e23c841293c324dc35747798ef2001233fc7590cfd277e17f82ae93bb259432e49db88be115447d49d98f2e235403549d78f12001238dc7550e3527563c2800493a7186c38d84f293a3210c42c85ef10ad273e22f8449120d269e4d38338939b172c4e5c9a10e110f0e1e18360939300144e3c179055d27160ba800493871d7c39c49c18ada26fe2b289bd80ba0e6c31987590da926ee15d82bf0296035a4dcc941068126de1a78418892f125c20b49b5892a105a4d9c6b50e231c4c38849b188ae16ba4d7c75b0e1526b63578340935716342e589a993421ce24d3c9870b99264619f8987930e1d7235bc6b71322173a393c7550e4d269624184d2934716fc15849a18ebe1d724cfc7270eaa1d8a4cec3070a17142c15d499b8e4613fa4ccc14501a9265e0838476932b15ac2c64993896a134a4c8c6210ed1263e0df82bb0a2a1384127857e931b10a44c5c76313131d5437b49878ebe1ab234ec6210d39261634a875b0c95260e377869a9303057c035497f8e8e16924bec05d007618c43ab862292f702d415a497984060012118c055046125de362863b80ba185c31d4975831e0a8a4b9c055010525c60bd81c892df023c158496d852625ae0cb82a292d30fcc2d246ef8c3e1bba4b3c293054925963ad86ae92c71c5c4b0c75f0e45257e0bc84e692bb1d54358495b8236045c02680fb01f22566000805d0c121d6431949578c322556357833692a7166c20549518236045c4a7c05301f618bc306c0010c171834305494d8546252e27689498d32251e3a0871c928b0a4c1514943866e250631086b6927f1d6c374493d811e0ad249dc0010736182c3a986d69273186c34b46158002185c30a49378eb61a52346c05d04de18c43ab868c926b069400245198a3206fc0f4493382ee0012498c493094a0ea2497c3e1090a1362496c47d095e134a495c2650671) (ReplayFast.packedGroup 6 0x2ffe2238bfd8a3616ba5fdc5a70ad617325fcc1a70e992fde365873c97eb06bc0eb4bf3832e2fc61aa84f097df1a740cb82a697db12045f34beb8d961d8a5f4c64f0dfe164a5f3c4b1097226f25f2c03101c52f8e01b81da97c3138c48c4bdf946a27ba0b9c1f302e5097e12f804b043d2f762f5890e97b70fdc2054af1854e2bc41c34bd98bde2f5e2ed88a897ab111c44a4bd38cf61b425e8cb9d179f1abc49b8974979b02741524bcb814a0a925e4c54d15892f1e48d8bc589c61d3a5e1c03704d22b5a5e0c74f034e0aba5dfc6cd0c9d2ef622386d297771f445dcc4e30e992ede5198740976b28cc3984bb390aa28cc3d34bb194661d425d7ca330e912eb628d88c497570f844de4ba98d961c445d24ba783020aba5d2c03707c62acc5d1c387080e13625d0cb9d106e2e7e134833e927b060449e4b9d84ba0ce25cdca3313dd2aae55580dc9733027c46288c709062e5e06e8b4109a52e5601b8a9a972711b43054b918bde2e3e2f6889e968f064c2764b118c9a2c42575c2610b252a762c98ae10e790f3e1e7897706d92a2e0c98abc94cf09942c94971953e038a3cbc4d907c61f4a3c9c54d0b251e3e0c981da84630bac118478b8c761c1a3b8c1a303760afc15d80cd064e01ac01e827d03c11db618d82df068e2d1c139475f852a0a5c306475b86560b523acc47305b51d5e10187488eab080c4eb475383262baa3a8c79f00091d3e3d780048e9b1db4002474b8f0200123a4c79700091d063cd80048e7f1dc400247378f660012399c77500091cc63c780048e5f1e4c1d44729804a0012389c78b00091c16011897086eb0f5c1ba437187ae0dc21b9c3d706e51aae3c9800486db0f3c1b6436b879e0daa1b4c3cf06d10db61a5836c86d70d2c1b5436986960da2337c6ab0cdd191e35586468c531aac314439b8e0a0e6a02ec70500b9000638280008c1f1cdc307466d8ea619b2321c7530c851b0e3a986c28d7f1d6453346098eb21822316c7590c5918c63ab86308cfb1d5c33e46b98eae1afa09fc6b9027d19ee35c867a8d171ae434546658eaa1992365c7550d9518f63ad863c8c6b1d6c31a46a18eb61a82046c71301191bee38986fa8d9f1c4c36746ff8e821cfa372c7410e511b363a086cc8a771d7c29d446f8ebe11ba0b9c75f02e516963a685a48db71d3c2d246678ea21692332c74b0b4918f63a485a48a771cbc29d46398e6614ea31ac7310a7511be37f846e87fb1b941fe439b8db60e6a0b9c66702e504fe332813e811b18f4046405d8c720172318c63100b9184e31a805c8003184c000460f8c1e000237bc5ab0ded15de1e9857692fb005c4be44df888e289a23ac01708e9130e2ab8a9c80ff01fc26f41b7803606da0dac01b0369032600c80c887fb0d341fe43ed879a0fb2260c3d109850fc61e884c086bb0d241ae403b802e00ea01cc01700710db600e836c86d700741b54369803a0da21f5c3cd07d5032e00c80ca808f007c0234045803e01121eac3d507e1035e01080d681ab008406a4971849225c20e3c023038d15f61ed857c8393008c0e444c987b213222bfc3db0afd132e1ec84ca8247048c54a414987b205224ccc021133118de31b805c8c8300045458640971b0a5c14a81950c1918fe2e6858d04b2172c2c6813d04d60c5e31f8316971702944b346098c120002352c6b90d491a7e3af869e942f01f450b45138a260b0a13ac28504ea01aa4bfc69312e71d7c4bf47358f1205e400246d5807e25ca305c0ff0002182c32b4577873615dc36a87590e692e262568430970f034c15e4afd95fa0a925c2c78916ad1c8e3af872309f92e0e010802305712e060cb87b696ff070c0024a7385d629ca5bec32b12f12dee0c084ec96f30fd449d4b77880a10225bac365086d2dce054896696e315ac27f443986de10e25b7c6070d7518fe31f805c8c6f1cdc31b4b6d835e158c28a4b6b910e224425a888492e70fbc4b9499b8ebe266a5b4c2eb16cf081c16a4b6592960a9a5b1c2a70cee074a202c40509e12d861f9840a8f471e8c002404180822d7415d4b5f88e210c25aec323064201aa5adc34f071d2d6601180250a29281e1438a0696af287415d432f865a0cbc0354b5581a203c25a9c32f168d2d460ce84ec969f0fcc2154b4d804200125a5c2bd057600844e244ab87c6164a254c4ab073e12a25a4c2bb037a01ac5a3c0cd05792d160688b43837e0afa5a0c0bf167f12b421a4b3d8346080c1134b3b87f212bc2134b3980aa055c09846058eae181400046bd8ea61af259bc04303d12cd605f83650855189e3a986269667117c293804307311bde1b38381084e1bcc363461b89a6186c37b4b31888a10d2597c9610ce12cb6152898308152cae29185ae9653250419d4b278946106a36ec6dd07352c960528650964716bc590c5210c012c7e0d782c2963b038458dca9f068119d635887550cea2c660cb81da95d3050c0a08ae88ca319440714b1396260274328c6510e261a6c1524b17891e11da58ac3e50709285615f82bd04962852589c09d01c52c4638684d8961f0fcc1aa8b0d881a286c2754b0b88be149c02183949613159449d4b07872e145457cc02715f12c162cf840a960706bc15f4b0186aa13aa57fc2a715fb168c2054afb817e282e256843a8cef282c33b4af9835e076257bc1bb13752bd61b3850284e7)) (q (ReplayFast.packedGroup 6 0x2f9a526c29317b216d42f780a5032e0a9c34986990c3a251c37f8b1909e2009c01b834f112a2934567c89d07e616a44b94a4d888e0e541cc836f07ba29344504acd8bb617b4052826918921e0c43d887f110e22446258b6b110a16a461983f3018603142d48269032e2b34567802b0062314c6268613067e15bc62ac6ad13421742629c6c30ebe18341538b630d2606c4379836b084d312e43f887b0f0609a4052841d1896065c5668acf005600c443e851b111215ac2d38c51189a0cfc35686af134224dc5fd85a1054d3146361875f06d20a9c27e86e50d31313e0c789ac9897107443f887b0f0609a40528acd005600c4625859d0b420a5414b875f0c1e1914626833f0d5a1ac44d0864d0b9e037425c80ca989b0c3c1888612989702941348acd004e065c567887d088e0a9c34d8699154e251c37f80dd09e202fc1a784df073222241ee8a4c959b2b3458c4c498d2a259a623c9690ce5311650186c898872b7c04f84830c9624fc55b4c3f832630fa620c67b0c4230da61fca1b09d930f62da830d14ad30ee2a18b469873212c1d44c3783b607640c081af05660afc04780bf01bd2ed615d82bf0296035a5d9cbb510512e8627b852c93a3219c1d447e384d22e9419f479b980e17bc2f685db0bd61e6c44588711146248c48785b5061a27444828a570ed225043f149d19146248c18689d1119621545ff891717420bfc180833b106e1fdc358825d0326027c57081d3035e2a925d0c5a7121e0c342da88550f4a238c45b82af0562060404787e30d5a1abc35889a1140619342e785cd09e213b45f285710aea0edc5f349d190aa2744180833b0fee1ac43268ade93a32154158808f15662a9c35a87e397662e823cdc5db0bda17bc603879b10ba21e44208887112227444428b6b0b520fcc1348c3706020d043f186af127e304261bc2af056206040478c33017e0af415f8307035e0cfc61ac95d03a530ce1f98c2f81ba2ea621489d58de619224e8c5ef10f217b413489d113aa0bfc1a0875310491c660c9871893ab0abc1588181011e275415e82bf04962af60ba81c693ab02fc06e89d50c9628cc5018abd10492e661f185910e8a1cf43a186211751274643c888704d22ffc43e8ba5067e0c1c15d81c313a91e6e2f78c070f36217c5ec89d10b6a2e645ec85ef114215ac61782ff104e09840c9854d09da30c6502858c985f2f642f782af030230bc6158307057605d44eb4c2f8ec2280c616ca6b09d9309e06984c9086130366068590984b1c443a14b9997222f642f78b99113a309c52b8307184a0aea613cbd9172212d42d485ef0ece1bec54380bf057e30960e189d69823027c241840a973330442f78bff173200dc44a4c118bde06044ef8193104d2e665c885ef17fe2254583c3e306aa0e1c3648969940613c23cdcc0704d22c1c5cc8c110f3625a259ac24b038d1e6e1348b991822176c2f6879b0302277c159808f184e0d0435686b11342193406e80bf057a0c1c59a8c23032620f2611c5b514ad2cd60c988308f3709a45cc8c2d04d2176c6128c230a360cfc35686b10de62684570879b07e62cd43d98c2e966b16d42d485cd0ac6074c0d782bf166a14523cdc79b185f074c0d789ba9847176c2f688c5118e1adc4684c118bb617b4428885b109e1ade2da830d0b5212d435b833e97332e64611896992d20604608496984d225a4616c307057606bc0e9861d0d660d024b4cc2304d2176c19f86ad0d6226843268ae103a606bc15f80bf185a30ac06e808f013e25a41584c2d81ba023c04f82b106021fd2615c5b517f530a622385ae984709a42ed885b1832214a5ccc2690bda2e646138341174a2ffc6114c27830221440c989df10652e9635a87110d621b2c3268ba498470604423819313be20a25ccc41d04d2176c2f685ef184a308c2d6851b108e2344186833f0d621ad43268ae10e22074c5cc81af0fd20afc18080bf0562023c06e4c2397fe308a612c2690bb617b401b81db0cf2187455386cf0e221acc19f830d174a2452611c26911a20c342d7833f0d622b840e981af057e0aec069842f0662093c28a4b0784d2176c2f6883f10da21dc2da830d067e1ab435786b10d661ad44d08a030c9a2b8436586ff0e222fec5d2886f10c62c1c610ca5710d52c1e28d844706de30840c9882305fe29ac2c685930ac60f745834c2183b6307e0138395182b0d3c2784c078f7e30546034c1d8b96262c21349ff84c215341f189fe983711ec24086dc983316d41868c178672261c5fd4c158bde176c2f587c10fb21f4c186826906721abc49b8b811289301e60387ba98270f941ef8be6981b1d0c38884d8980f1ef43df85ef0bda176c3e087cf0fb216d41868c070f9a16a425a85cf0ece1bec54380bf057a0afc1258c0d09ee071c0ba8c11855e0acc607c301017130363de87d103861d32604c56f0c25301e2f785eb0bb630246038c0b8302277c0c987b898131f043e982690fb215ac5fd87650dfe16342a1854d0f720bfc2e04c078bde1f042f587d304d217b43e787d117fe1f141f18c07011e0ac418087b509062b7656e833c980f17b43e785db0bd61f445ff87c50fa610743ec87c70f860d54602cc050e3e13c2602c35507c61b3c3778381156e13c4206836d08f6120438b859b0d8226842e68c038ace1afa600c34f06ca0e0252bc5a914ad) (ReplayFast.packedGroup 6 0x1cca646c3e3061a0d5420686e70de21bb449f89a112821b343858c85067a0e0426b826d04b612e41e74c8b9026201440f85b5100e2024406837717fe205c642856b0b4e1d843b28a030dca13f427f8369035e1b1436182bb057e19bc0a58331046606d40b8816b0c7a13b463b83f51913152c36b4c8787e630f425a85a90ece1bec388842909a602fc24182bf0fb60c0415781750e650d8e40887b7014a17bc1b18806990b0c34615479b833e13c21b1c5db159e207a046c08d10ea23f43eb888f124a0d8c490879b10b217e44538c839906233c01b85e312520c3419d86b10c9a2b845598adf01c2023c3fd80bf05660ac415f818105fa06bc41d825d03a1320e29085f70b5e244c2f18447125232064848c7f861a31f661e8ba5930e0cea3cdc9210bf2229c49080a50bc62b3c494436390ea223c47e879b06c52b261348ba50681075656481d4981b120c1f18c0c929f30942c8479b8fae1e6c49485e70bca244c453826906821acc37f86b115c2193435786850b021ebc4768c37004e253c047809f05660ac43fd818105fa074c41d81af0a9a0aec2c9821f065a0cbc1ee8049051a020a4a7c26906821ac4570864d186e00c401586b50e221abc32e88bb0f5a2a940d781d30302064c0c382af10760bf43fd8483022e24bc4a7811a8f371e6c1308269107631c645382f1178129361f189ec8f37170c2c087d70f36229c300830d06723064358891b0c9a2b846288a4d119d314622c8bfc96c720ec583c1a70e9d1e6e3eb85fb12262d8c3cd88cf006e2c1a3cdc7d70bf6244c3d7879b121226ec1f98c510dce30443fd82f318c70abc0ba874e8f3717ec48985b511d622ec3d684470b5e146c48d856b0b4e318c0d784ff0e4a25843728a030e721d9463b84ed0b221e6c2e5854b07d20c4c5f34c638bf6244c15d830706861e6c157876114061d3c27681a70a9a20ea628c4b50b521bcc4d08a870f3602fc5224b638302064c15782f110751e6e2da8c2b14ae246c5ff89088ccf06bc15d43638fae23f442c80a5111e0d8c49485e718c6229a1b1c7d711fa2164052888f06c6229c1348967061a31421b1c88f10b21f5c47e85fb12260a4c05288eb11761eb40cb82a70d361a6434e8aa70dde251c1b18c7509e22fc463b890906b20d6c46786d7088e2d8c555891a8c2f2ff448d43638b6a185a046c79b111a0d8c046461787e616a433342fb8ad6169c2e5408d8faa23ec42b80a5011a247c2f985dd114a2b3c493408d90ae0a4c3ea88fb014a239c3d488b918c622942fa891118e20be417d82a510721fe434d826109062a9c30f86ef0e2224bc06e8117081631d407c80fb07e6023406585470c2d31ee26b8c798b0e174263bc54509d931d61fa847b081531ce2b385450b1931c647d87d510ae0a4c05285c10a8629ec5b24c6f862a173a631c26918910d8e1b188a505ea318a33cc7110cf1318e61d82ae935715ac4d54c3b82f227ba1b1c88d0faa23ec1b1891f0be21774488892718c620e412e83410d5a1abc35886b513421974501864d0e2230f463787f9060230ec2e04c6f813e120c56f80dd17ca045c08d84d901f203ec02783ed0196191c3714c6385fe291e2ad85c086c721cc1348363107226fe3a983408a5716a448343638b0231ac295888d18d6246417f88fb04d21f5447488e70f5222e42e085430aae157c5ef83a9011e27bc233816906c6291c0cc8c6f124e177c488817d137e0cfc35786b10d66280c32686ff09d603745f2858d06b215b42b28c62937f0c1c1858309058602fc06e864b0c9e280c37f84eb0b1a059c1ac89be98df0c342b58c2b18db26a42c64a47923209a43d584ed0e42280c4a0867b0e762f8c0ed85930b1a233401383dd0ac615ac1c9892706ea131452385d898d7138c4f74c638dba18ec0608614843b07b410e4c5b8bbe24423cdc79b110621a462d8c63109931a60c7854d1299319e4f082a298cb0c3419d4c638bde17ac44d88f918c309a462fc34118bb1abc49b896c98b71f2c62d888296df2dbc1ae4c5b8bde17b42ed85eb113623d447f88f9061a09a419f86ad0d6226843268ae1187a30ac47988f717fe230c526c037186d1e6e526879a98b313c4390871f0d3a1bbc15385a3155d315e0d780bf057d02360c78a970d321a2434d825f043e086c027804d0119301e10f821b00a207d4303862a949b2934603442f885e0afa0f9c1af03df02fc161408d814a0a4c0f981ef03ea1b5c36e860d0c760fdc07d80c1011918be35e862e98a722641d44c5193c20ce2625c019002e037a619c19709d9293605285ef0bb617ac52689231116228c567c30d159b259c4f0833a949b17bc0528acd17222f643c38893112e21e42da8293149a09641358acf032e0a9c34986991342251c278835506b2225428d88a10ad6169c6194c2786061702572cc27086d2b3e2f78a4d04c2209c135825905262f642da8b91014a065c15386930d361a64388894715ca13c43f2834f06b60d541818acf0bde225414982a70d2626845ec85b5112e224c3c385eb0bda10742238c4b11422fec5b183150c25312e1b78395071e01ec2e0855f07a92d8e2b585a718a129361498bd90b6a2e442f7889711261e1c0528a4d032e0a9c5b186930d361a644d08aa70c3a251c5f28b1909e200dc1ac88950a3622842b585a7036630ce27685cb0a8a))) (q (q (ReplayFast.packedGroup 6 0x123c20b4d938b66172a5d5c3e91755199e372866709fd364619d86ad0de62684214859f14ad363e59784fe9b1b29fc4bf4d8b9af616426c4c9b3067d361e1f185909b0b02a41a08d8393c20a926c0c54d0b1935fe39d8a03160135f649f840a9af7270c27e494b833a15344a54d79884e073637a86f914061b3437284f1070607342814d7789fa1cac39386fb0ec6109c6bac59f1a2d20962768b470302065c41289df108135ce1f189ed813e120c4f64d7186aa31626b7c9371795286e50d84089297252c1554d6d814a35ae0ce82aa9ad313d46b3c34f082535962ab83a898b3029462c4c2589060f8c6124d6382fa16bc0f181e708a601e40224d618df61caa6afc269173215ac2ed88909abb31b468b4c2589b230942c94d5b8d9a1c3a6acc26917c5355e6a4834087870f0c20b4d55873e0d826a9c95d03b135464b0850295c72b8c1a04d4f81e203bc0ab80bc9a9b260c1524d4b867a164c6a4c6ff0d65351e19d89e11715351668688269a8711042184d378d820da24b8c0a1135a0d040058970851709241454d2b814234ac071864b126e24fc1538015155d34be0cf82a69a57002c0068d36961f29d43a7428b82f6083a13cc28b04f12c261aa85ab06ce2c3c4f986e70dda258436684fd0b060e021becd2f103a149c46783550a3a246c6958921161217ec2f288a71252169c2b5809f06fa099441d8d3d111e350442c8a850d5e1c94325833b09fe037418381af017e0b0443a4d4183520b941574d3d98ca261c642437d8b4e15ac04f83410d5a1ac435989610c9a1bfc27e80e306fa1642542c937127e2a12697cd2b12422c242d685fb0bca229c4948d3b119e146c48d82690ad621d42d38d3b119e027c69e8d41017e036c55d80270d5a1abc359896114061bfc27e859106ca0f74697834f072134fe69f833e9a830af415f8307035e0cfc27f8d3f8dca1aca69ec5a70ad609a4324864d12c21ac427f833f1a3a21d269dcadf0c9a1ac455d4d3999ae13aa69bca3f054d34d608b811b026a014c31686329a671b0c36b4d31830e335a695c5f7161131660cb8c589a5313fc27e81b31a552c264898483013e2c24694881c9613244c2d68c43119e1484490851b1236120c04f8b0918221bac38684d3095a1bc431080dd017e136407186ed128e1b9c4b087af1a6216ac21a89089a630f740138d2f069e0e4421a83749a5f13c427581cd0b0613fa584c8eb11761eb42cd83f507ee0fcc4848b970e561c7c58484f109d606640c3854b0a8a24ea584c35b06b22c241b486c10c12061c1b14b098a0613f40d88b089a5b0a9c34d8b97954e1c445cb4d2b92ee0da2694c5230a4e248452688ce9a4f0d84209409b8056026c0714a9396ba0aec15e81c5152534961fc83fb127512f6215842d07f6183436b84bd0c25256606280c312b1348e378869d179534862e589a90b15347e256843116d5347618386669a3719343864d1985fa0abc0d387489a2f16a425a85ca83a30afc15981af0302074268ac41118ea0d444de4d13935216424e6c9cd09a1344636686ec9a1b0bf46864d0f81f2045a4e0c5930b1a0fa41f089c09a1b0abc0d389d69a17211c28d88529a13023c2064d0781fa11ba682c8c706de2402681c3f70819340609d84d299ff090411d81d299fb0a6431e4577847615da3f3c76f0fce26f267dc197055533e612b830f067133de5018cf586b606642784cf381960382678c5730b9933be3d888bd137933b6133834099d70d341a48408993b312c64e89bc99d309943ff4ce78066038a672c18106c5338e0bf822699c3159427e46d980561b620f9c1f301c1337e015819903b533762cf85b70b72328436e4cdb83861d3a0b5c1db02d6076266cc1b703b107ce0f981d899af152c2a284e90dba18541fb80950819335647683a899a712b42e74cd1861a2e7a667c8d5075133360cb8a969997156c2af88e50751332601881da998f02fc15e4cc584c209a44134cc38ebe1b5a660c18709d932fe0ca8cbc963f0c1c58f4cbd8c1a3132601c59318060fa43194cbb82ea0aea65cc29b07ee18f265bc6090c1a18cc2b486d6996b0c345ce4cb388f6134a658c019002e0382657c3cd07a61642656c3af075a1042655c2ff06021f72654caa70d6a0cea653c2590b22164c12084e903a532961e683d109ad328e1f0848109a1328620583b50819327e00a86090cd5325633581b687e332541f84c9d869a0d242064c9b86160cea64cc25706120ce2637cc6f01b9325e09d80dc992b0fd4234840a88df0fd423d84b108dd324e32080ca98df16d409d8c6e99230f4c1e885ca991b16d425c8c6e9807164c2c683e11805322e2da83130ade17321b1cc7706c613c2643c3f712e50d8e1ac86be811b023440e881b06c6200a602c80f07511996332876297db0294567436386c614de2f5881886c720141b1880110221edc40285ef0bda176c4038815103e321c645880b0bde201c2f688150bb6207c6438bed0ee614dc6464bed811e027c15883010fb514de2d183e3061a20243b9880d06aa301464287690ec21d9c4a086a5127e280c388833d15062adc27584d704da096c29b8bec980b0d541f1830d0b6a20243b9880d19220cf413287ff13be06046024c918b36168c2da86ad0d621a7c4d086cb15060b342e785cd070e0e0411f813700660f3a647c7ff1466) (ReplayFast.packedGroup 6 0x6343064ddd833a09ba6edc19709e9156625285590b811ae635c86de9bb305c44464dd780e6135a082c10508ed37562b3858e9ba70f8c4be4dd1888216ba6e7c25103d137360d781e69b97110420b4ba9896e2ea40704be984d62fa40704dbf9b7e1be26e4c5cf1396134a441c4411105371e04a80a30c112fde2c98bf7070d125e05a849698db2fec2b58c6c9b8b02c420a4dc389d6311662283809b8314742d74dbf8dca140a6dec4b7095e26f26ddc6e50dd9261604e8985055536e615582a301421d7a6dbc19715c536d631986130c121d7c04982a49b67035c15e4b119622038a554caa9057d36c60cb81d2947f28fc1554daf8cf62c626d6c30f062226f26d5c56d0b2136a62938a209b4715bc2b389bc971b0aac5c682a49b430cec54f80e09b330f8c5364d978a3a14526c5c5d5049e0cc26bec0e301c202540654d119a220e1a6afcd7d0e15355e22389f893c70d3c4f14d3986ce15b46c540c9810a032268fc435057e092c0a783309a27145c2d74ce58b4e21fa577c5a90ad62bba0b8c171111d31e621a85d7057930761cf84711a4d2e8e29085ae96d7023c20b4b03896a12dc35449af81660aca4d4c2f1055d26360e182c292ef3584216494f87ea34e2445c3e309ad220e21b8883086122266c1833a910b17444d48d869107053406a487f8ad613f243ec587175616c42e6487b8d620cfa412c9b309ad201615d82bf060e02fc4c685d08f0718c431580508b4b09b41a0436d867e35242c7417186da16b42f685ef10f217ac2ed88911116221c0b885a48ccf0c3c2b7825b1a2617422e4c9af081116963c1887b10fe16941f183e907c221f42238453110a220c1f988050d5a1c2456b84d308f6209433389890ec617241888c79067d17262d485c9137a0dac2d885671839199e43e8447110a16a4229888308be1efc3c1887f0cce2a1c1b580c512ed20962d4878310f621fc2b588250ece1d9437d86e5150e217405f8b0309fd20962b58a8d1a2e0c442d889bc900b0f8c43e8447110a16a4229888308be1efc1f083e90f0621ec43f86f31342199c54380c50b920dac2b58a8d1a2e0c3c3c2c5b11b41172636286c30c7631342b785d08b4b135c38487150e1a1bcc4a086cb0b4a158c2b588890f0a172455d88048f0b1e1428a83650cce21f41b8838108820d544414667888e114c44288830b52174e1f984268b9306fc42e45a589ae1c544a08ad70e1e1bfc38686cb0c421c244d08961129e17442c8830706220944134885d100a169401385c910fa117c3df8cc701c117262c5878310f621fc1c383b706aa220c2208545110a26f42d98d168b4b07a40d781bf0ba622220b8c36d0bda176c5b58447088221f4441835510fe21ec3c185ed110e17ac44585db11220db45b5844710fa110444185ef10f2112c3df85ad0b92199c1f184b1097220946af880502e21b344a386ff070e1644013825104b607ac672863282e3169c1f1878310f621fc359870f0eca2b5c26c86130c66120433686bf1b4a16c4183885d02e213fc4b08739174505c632781af036a0b040b880bf0b4a100c06e4c89870213f44b086c6904b21fc43d87830cce0f8c25c84b5104a1acc38784d909022b5c1e78be707021b2c39e8ba38a8a162a56bc30f04b60cfa412c6cd0dfe0e042c8825b079d199e1f184b9096a15ac2b78567079e2f9c240835109b2356c1c045c987c609b401986670b2217241aa8ad68ccf1d1439e87430c421b2c3888ba301c50db62f685ef10f217ac2ed88911116221c3c1887b10fe16bc1b68d1f10fa146c2938889100a15ac1348667096a12c441283e91aae16424d5c5451911209613485a70ad60c3c1888c4d1a521b0c4b083690e72362c6398baa8ccf17bc43c85eb1116176c2f685af1a3e21f4293880504d2224428d88890b4e15ac1b6830f06220c1c42e88870f0621ec43f88250cce2eac2d885451355199e2d385b30b96199c3b248258bda221c2f788790bd6222c4a782690bb6224418783110f0621ec43f85911b2e1cec2e58a030b6216cc6cc8824929f0fa44a74d1f8bde21e42ed889106da17b444385eb111616bc68f88890a3a20146d18da784d20f8c26b89b993721c5269fc3e31a7e1d0a6d1c2690b92355c6c34d1f86ee176c44885ef10f20db42f685eb1116221c3c284f706e6347c2d3856b07c60c3c188878310f621fc6cb85cb0b6216cc4a78da31379253e136894f09ad365e3b38d3f8e22135a1b6c5db0bda17bc43c85eb0b5e224444588870f0621ec43f836d100a1474293888910fa15ac2d383e31a7e09b412d8da31b4a1d9c3b287110dca1bfc27f858b035e15146cb8be7069e0d5426889e3110536962b58bfb0ba216c45f34da387c6152c1a98a6d1b3728142754d3f90fa0f8c2b58d9c86db17bc43c85eb111609a42ed85ed0b5e2244443878310f621fc54d8d3f0ad615bc2b388890a3621f41f1833f0d621acc35a86cb0dfe1c442c984d909ae152c23484b509720db46cd4da18b6626f26cfc6d1011e287a6cdc4b517ce0f3c1a983809a7f09a444888870ba234fc43e8d9b1b0d34fe25c84b504d21e0c43f83770a3622242d38d3f1b3b16446cdc9430e8934fe13483e91a7e34a254dc26913210db636b80350d860db454d4d998a9626f26cbc7610ece1d9450186cf0dfe13c41c385910302009c12881e09b2b)) (q (ReplayFast.packedGroup 6 0x2064749881e9dd3123c24f89d09dcf029c3af4a5b85d6041c52d4cd7814a34bc66b82a69dcb02942054bdb812a2f6a771c26b04b22f9a770c0c5018632da64ac60919293b4e76982ae9dbf15ac6184edd86aa27fa76dc19b0ebd090e2e782430b952bfe49f8afe9db305fc3a54ed78be621d276ac4e50e953b4e0bc874a9da305dc3a54ecf820e0b5a29fc53f05a93b3631b864501951d5e3ab82d49d9739cc5484e57815e395a706c521144137fe0ca81850c19079603b81e4927b1bc4390840d127a13c22aac55d0aaa33526c8c48301520fcc596487d833a20f21e6c3cd10f92fa60188be89a2b16a46c849ff832627fa3b8c0030ee10a4628e8dfe851b0a3403082908c7f324431f4caf9c1a34525f4c3e917d1270665789c0996f0f4c65b472b8b561caa6f2cca51bc9364625a8d909ac705e46b14eb98b563ae2743c3491d0d334e2cd8cd298270f446094e858b523a12581c3d11605368e1e98da297570f345d54dbd87a236f269cc5ab1a71256600c895897cf0f445f34ec98b561c8a302c3490c093b1e1758b0e9a4b0d346924cef91de33ba3f3c7eb0fcd3b160e5808c942b39cc50a4ae980ee2ba257bc00315ed36ae12c8daa9a0f16e46834173853205ca237c5b308dd0f3e00e83ce9d8702d43a44ec1815e1d32665c5571995380e47483a88047008c7014375804a0dd21b9c02506e533861fa83f70c2a338275fc17b038d338636286dd06d2338275ec26903a53aee31d8c1a9b770fcc1b383550a0636ec2064eb986ce0fcc1aa84f10e2e1c7c37986cf0dde10ac1c1840d017e009c04780ee9d6f023c4db4ae995d2058a75ac3e307013ace0d387369c8b0944722479b86ae1e6a758c8471d26213a614c8770a4e3ac4614890a9d6303643d9841d15ee1cda757ca010e6d3ab655689ee952b2a542e04eab98d62462143c2d5040627ba13bcb6709cd0106020828704ee2e1a28fc1bb13dd01060df851f00813a963888ea509b13aa623c8a6a980b2074247849f09c23012600c37708823aa460084129d5311045728d559aaa104a753c021004a10da752c4790b81335e0c68cd69d4715345a88a0514d928360df8bb486e300941b8404580c201145064b8796ba2e1c0354ea186360aea74fc1bd064e0aea74ec2ef0b81344668884089d3712d44454e9992c2268427f8d1d15193a5e6e884410a3a0dcc74acd43183a2b92749c56b1aed3a4625689cc87430e841b04e8f8de6109a741ce73000901e603c8e829d1b06943d14dff9bfe16ba745c3e509b13a261f284d69d0f0d4c1ab893a9d0b12d452b859f084d3a0e02281e69d030afc0a582ba9cff011452146db88561bec36d4e7d943a0afa73dc54d1ced39e637d871e9cef0f8c6a54e7594021d3a5b2c54d033a2d926bdcd7b0b150f0e1e184189ce7008401182be851f078c03c828e9ce306f419682ba9cdf0d54375871b156e13c40478181056539b62d5859f0a063584215457b8af61752735caad0ef9270e4e1858c9cd315ac7324e6780aa04b250ec0231439387e1a783dd004e0e4a020ce1f0081362e0a58d8a9abb15ac6ae4e658c7a1d8468b4e638b4e0c3c2ba85cc9abf120c6af4e61940a13b272fcd19105d384e70982ba9cbb06943a04e5b9aae392a72cc1a50ef1395e17382b08d6f0ba435b81709cab0c344c84e5385d20b5a728c7e10602393e15781a50e9539362da830d1c21392e3d78af70e9d35d66ba82ba9c932f744894e47834a1d42722c02703d5390e6ab886a9c8324842ed89229c7f17ac3d34e3d91fa17ac47c4e3b913a0994418480587e6201271cce2d04ca38de5ec88a69c5b20ec2ed883c900b16ac25a8e2d0ad606bc4024e35913609944174e339142099441a4e31837e1e8a717ca4313ad38b62b585a909fe1cac39380bf0ec60af41838a8c9bfb149c0df8dfd03d1010602081e89c573894714c5f91c4f17bc4904e25914617ac4534e179c2e22a42f188a29c4717dc2fd88a293d327a44104e21913617bc47e4b919722244a70fc01f004607a270ec4b90b9d386e13287d29abf357c26941c99486072270cc5a716e1385e2f385f9124538562fc88f89c2706ec3a04e11890637226bac1bb0e9d1cae25a856b09fe1cac39386fb0ec635d42144e0f84ca1ee2706c34d0692103a2c3c5870a75223617482f5111a0c344524e0b828a035a016c0a1005a038a0fbc6d703ee184a704c43d1369381e0e182be9c0b011c0784e038a1e0dca700c71b09d929e668287cf11ea35c440a407983c601e40f349bb837e29e44dd82ba96b302a404e87ca937714742d789bb049f093c2cac1bf0a3a17546fe859503d126ee0df851d1b2e2d641b8845f137529e628e85af1bfe06fc6fe81e914f216540df85d589c20aec2ea857e9bff06fc2178d969bfb007c5484dfb8fda0ea26fcc5c909a135de1b385a9096a35da6fbc43d092a349a2a9c8e90aa5334e2cf8cd308ed1cbe397800492f70bf44bd4df5832e0a5c04982a699af13a466b83f5081937ce23e84b109a50ff636b83fd0b6225ca6f8c3e309a137be143827716ba01ac160c0cd058137b60688443086d2d462a68b50982b305420946058c0a1aec1ae4deb819a03c26f4c0f3028203ba6f3c4950e3b105c209808f069e1c726f2c23909b2134c03a813d0c25378e0c6819f0ebe18246f0c097054937760cb8ddc9bbf) (q (ReplayFast.packedGroup 6 0x219e26985c7067d20b62ce8c6706811f9e48c890711f60e9446647c98fce1f223f6c8fb0ff2128c49247e78b3a0a8c34d89390e221ac419d85c7075f134c1d784d68f93099c13482570b521674151869b12722a9c38886b11962329419d83110b8e313431884d70c861b7c1f68ab3006e024c6794439888e10e23a1c64301951aae25884b917ce1f9c3d684a30f29128647e87fb0942124466a46698946123c24f8dfa87b7249441c8a47123d0f5e4848dcb11f90f2e3108941057e0aec05f830701c20cfc0138dce874b138c21f8b4d144d0e8e1aa8aae83432464291891680c723a447683a307960f5c1ed806303422382033c51d1361018e33488e511e2018c74988c1074a219c20e8067060e36ca334c8e511e235e444c806307b32e9454643a58796149c22f87c880c70f5c1ec88d900c6112c21840d5940a162a031c3d707b223646a188d511e223b41e583db00c6219c14888e11aae230406a83a38bda237206ac8e50ad6150c1f180699afe162a031c8d911e223946bc88990cd215ac06a88e511da17b446e83cb1aae23041f183d707b2350c46a88f100d2018c1288c0d0b221fb43a183031d4901a647283e311da0f2c03483a5105a09946068d9d0fda0c1c1868aad1102083c17782d480c70f5c1e588ed1aae17b447885c30746018c57285ad1cfe1aaa790ca0316a13c7e17685c09e3b09b412d85451e37152c5f34f1786ce3ad24b1c00b12f9203e02183c28d0f258c580466991c20f2c1eb83db03431a1c6cb4001800219a40d043cb8796203a78ac367084d3b9e12d8db49ac70d6427546478c8e306a526c159068d282677382aa87970f2c47448f191e2176c476484b949a0aea1e5c8ed1412212c47285ed0bde176c46e889911e209a41a086b115c236c41e58d1d10cd28264728d79113209a45048d6311c223b42ed82e911e230644404f13932230aa6b1cecb10cd28260e58a091ac53c461f984b51abd35e62f788ec9ac70abc0bc81aa941328241574d538a362af24dcc3e3137213625e7c30114a522b64d38bcf06711e462a7839c8797239413483390d661bfc3588ae10d5e280c49b86ad134222b43c883cb032e2c6463982a305562a0414a8297001213b425886150a961b72472c8e911ca17ac4764cc786aa0fcc25a83671af12f5e0d78d529667063c1554a4d835e36c2511c2a7080e13c221dc2e9056103561eb806707b2035421d4a178326074a504c1a70d55274666380dc92930d9c5118b008f93010c5044687837e219a170c2e109d90f26343821a87830ba4500439d84ba063c10d4333832e30cc170c9491289079627182e103ca0ccc2f78898866717bc5eb8f13000617bc4218893112e1e1c02b8827114217b444f856b073a06ec7868aad00da0c1c5a88c311d461c5c12a8332873b17bc42f433393423c420f2c2e109c601e478a40bb8926265a03cc2ef0bda3c4c03c85c108f2128c252849303ca0e9442588e111ba23544e881bb100a236454c8d570f9223040528a4c80f302ec47082ef0bda23740348067074a0e742e183350b0201e41998a750ac101e62c0839d074a0f041eb83d9037601e446c8e93100a23046d488d480f310c454c8d570b5a01e21e0c1a30ac102ee05d81e589ca3c5a05dc05705de3c4c25285ed0b82150c1e483c5078205f40bc817f05aa0b6c08180bb082616b422b8d6281770cd478d80030a4e2ccc05d813102ca285c0f24f1b866a3c6c2b58f1d04ca38d44148b010e361cf46cc88329e3b163439d8a031e3a30c44178b0110513c764268b01108d3c6e41a88531c6623dc48688c9033a2b144fec3e313f938ee2b58e3b10a220cc78cc265186138ee2b58eb11c7630c478c88309c770cd41328e3b1e333a4c4144f1785de0ea4083817f05b53c561708f1700ae3c5278bc5db11e13c561708f1703763c5278bc5db10ed3c5619a8f131d3e0aec195885b107a09945a8854d0e361cf42c08179051e149c46885ed0b260f8c48a42e19e26138c476891b00ae20ec42c8f1705c2229c78a817d057621d2618c54d18613c5e789885911da015c41d84e3123605fc16a8f15114e0c6c43a4f158a9a099443a832b125215ac6184f1385ce2802618cc3116a13c461f08da49e1f374451083709e1b3a0474f806a9dfb116422283709df32b1438d873d1dbf0f8c2c54b3d82720372565cedf09d9296e15580ab0ebd29560cb8852932b00dc0ec8acb01bd0e6622c851b073115560e182ba844b16a4427405780ae080c52d82eb044a155477e422585d6080c02b82251df1190676f8c32844b0bac52d820300ae190451b8543044a2954128892105d626541578858932b080c0cb84ed0e361cf4271891b167a26544944f0b92c2268467282fb06ca2e2259ec75b10e9091e123857e94bb02943ea4555946e1552320c20300ae0bac77e40c98c82032252ac81d14ba000c59e827d14a93c2640c819710a93c1e4a08b9e9e0b0e641c8851b06e93c0e13489209e03215413488009dff2054134890e9dfb05e41174efb8f76211c5f188009df305e4113405794b6015a6b2c89f114622544548e93114128de2af8d6480af015c51b497b834e25ea775c8151016204c77588169def21545fd8852984330844364ef586be12842094ef3813a26b2778c44b08be0dc2777c8a90bca227a776c5e510d92c5601a8b149dd7) (ReplayFast.packedGroup 6 0x127c6294825904a0cea792c9090b56246a791c19d032e1ffa786c47909a92e261b78b889dcb015c3a54ea58bb621d234ac81d0b3a248447e82690d2939fe6b889209c8b09940ce882c9bfb24542f689289bf70c0c25185c11bdf104c2af8360926317bc494406380c624c26e9c0631e1901060318040940f018c5034a3780c628da02bc06300ad373e0318dee970f018c5c34a9380c62a4a13cc06304f109ce03182728ee3018c3b843a980c60ea23b6c0630ed92d760318b5c865f018c1974b4980c62d2213ac06304e928560318a149303018c4c04a7380c629ca18ec0630639263e031898e80d7018c0354d9f80c6015c0024d83879617ac6bcc9231ae309a40cb882c9a47018c02b89d699e7018c02b874e980324742718736971f04a4098847302192d0605280dc941b01b4626486785da20e21e5c3cb11a9175606e8b41111511c6047809d14721fe21ebc48f093e380a1e5c3cb08e216a4435844110d2111c60088628797169c1e5891b00c6169c1e584710b52240c222890d088223dc46f859d0bde22842f5891717da2c4c4338dd9106a11e424182ed0b821fd42ab805709cd0f2e23883d70b5203641e58445141a204a1e5cd23171e14741e584710b8603646968447052230346ec8cf30baa160471545d5837e180402285d49a5b16a44844d2381b211c41e58b8f037e301447e4b8f87960f5c40e43cb88e216a406c8b8f037e17ac60283cb1c7a24147158c0d0b172fb46ec43cb81b211c45c7851d037e30142f785a90b3616741e580a50b16111c1488563181a3764679889f112a0d541f183a30de21bb434e86cd0dfe0a9c1c3859103023912679c0a50b3a0c344444c0d85223a7c2ca458b80c616a42388b8f0bde03640df8c0507961674231889d1bfa2fb45898dd910623a7c13e8e731d0201aa1e5c51d037e23cc4698795115e226c47a84470522230c2b183e307961c543a2888b0b22162c25884b904b609b42a58545137930162208bb4971f11c41eb85a90b3616744098441088e2e3c4084b1384ca1a5634a8bca88e3169c589847111ee02941eb88170b52240c2cd8d5711920dcc1d184370de202fc31080dc971f2e3c405407b80f602040f44b138b4e16a41eb8b1317fe11c46e08811101630062cd859d171f348c1d148678b363b94375870d0de218844a080a507ae167456b80dd10ce34ac07184d91a0209b46e94ae589c61d2a238c47107ae200c2d385a9181a2c4a238cc010b4e16a41eb8b130b862e3c1bb8c0506e6350c23884db15c930166e08c0107ae3012600c5a70b520f5c5898c0119e534162f6887499e70f5c40185a7181b21bc28e8dd09803169c6008c0d183f17b448d4c0d98020f5c2f685af0a3a2072600c5c30b4e0f5c2d48b13171e0ddc600881706e610dc0108e969803169c2d483d71626104c2e18b8f06ee0d841cf8ae50a12169c2d483d71ba22c4a5c7cb8f17df205c6d488c8971f16bc58fc51d0a36202a589c8131b82240a1ebc3d711a92aae2708c528d5711042ce8dcb0826023c1a789e487af0f5c71583d70d56291e47685fb172123b65c788a68d5703641eb88ed0b4e291c555803707fe0f8c58f8bef18021aac441888106ca027455988c1977e2e52355c8ed07ae169c5238aab006e2c7c1f18bef180211042ce85ef032e2c4c45d847907c613341ff85c311821284572853306ca2e5436886c90d9619ec501870d17c613c4268826b04b20d4c3554c0191da16a42ce890909462c4c3f84bef8b3a30042208dcb0826023c1a7838717de1b42600c5a9174b17bc4844b1f8b8616a41eb88ed0b4e291c55583e3099a167442f889d114e11040cb8b1f08f2128c3f2809d1a592c7e2ce8c011b3e372a523ca4711412aae53c851b144129e644a8a278bde233a1a2c345057927c630e81d691db169c4768a2713e2291e2f7891a93e323b44f883d71c4127c6052859d054a029451388ed0b521a6c55389f10bde291c48449f18bde27c2523c4471555289e47683d70b52169c450889d113635c45ff889493e335c446748dd91ba232a476c3d70b3a229447d80a5124a23b441c818f054e1a644a38a8b11e317cc48f48ed853a29ec1eb88a5124a0be447d859b0b3a0294153869b0dde3b9423c8699128e30b449247c980c6015c4f74677811603fc4f880ca8917070c4f743d78f9216a42d3859d091623b449289131212246c24685f7124209a40cb83d7054e19dc34c88cf0c3a251c1b7851b183e2c621ebc08f014a0f5a476c8d50b4e23b43e485ed121919de2ce82a70cee3562476c7c90bda23a6271875091ab169c755449b9a3a2e7a24ccb1f173d122e3e485a90b36167423c848b091a126c4888495093223ea24dc7c90b52126c4808441088e23d46b888c6893711e42cd859d089e11144798499814a2cb2246c92512261114484448b8b4e23542458925123617dc49088e10ff6126c24684e119a9122e24c848b0b4e17b448c88e589c2380a46ecd7111f123563e481cb0b52169c2e180d9121a2404488891310da17ac5ee8eff11aa00dc46e88e10fe6128c4808a7915c923862ce809d1b062aea46ec47111b310d405f8b1c91ab1f2443685a91202169c48685c31a0a2d7c57248c1874e123c25047c9832e1f22433c59b1dca1bc437589410e1a219a3e4c7c9105922662f587f6910321d443484a30fc1))))) (q (q (q (ReplayFast.packedGroup 6 0x249c7a788729e9b3d3441c4f51898a17627a7c32515613d363e487f89e9700946354f499562241a7a3c0d1086e144415f4c4582ba054c0354345924616a44824025893204d42f38c45160210845a2844b01a210dc0128373057a0d145ae803f01e13d164948f418b4e246a622c1350932179c2f78c450af6112c3eb4c45893217bc2fc89211e8217bc2fd8c448047034421b802315313d0e0688a40988b16bc28e8bff026a20743eb8913119e065c1f188751626034447e843717e20d541b28c449e83179c2f7857a9e7f24542d489008af734b449444998af612644394f3d86aa370a53ec0ed01e6033c01e806a8d5702c41e1457b89323a943554499826a15ec3ea849914fa034477ac51f057d37162cc859d059a0b2c07d80fd01f218340fb451984f2146252fc27d14be27ba63cc4a31b8912662bd88a50d5631e424c89248dab0a140ab86d49b2f13947014499826a1f54068881b053a177448f8a7b0b3a0a8c34c89390c3a1ac424c8ebc98f315ec53ecc6b164d15ee3558a7d0af63bd463c4d719aae1f122bdc57b1ae134ae739832f169115ee63c81bf0bc63704778857b1b2d31e609a85db0fad29f63558a7d1ae2176c63c8d2a9e77112c5634f2580c2058a63cc0d1089631e26b8c5db1e4929f63558a7d0bb6229a53eca7d1e761aac2e1881d0a2e35c47204f3b8bb61aaa79ac03f1e693ce601f806a9e6b055c0794a7d8d56176c79a8d2b136229f440e4f3784d2361a79ac9f71a551aae3558ae5168b21dc2d3886e91cb21dc2d4886a8d5704d435588e5124e1f542d385a912322d144834f3388ba3bba547c9bb0841239609a88e5151e3bd62258eef81a210dc6c1c5af166314742938372951f04d44dd8b0091cb108428e81bf1af23704778824f8a2a093c15d46ab8d56249435589270b52241c2d38919103604d43ea829d0b3a29ec1518699128e23944e78443119a2fc447d48e5920e2a3c46684f1069e0d5447d8413091e127c472482d9142138c4eb46ab905a13347988d830b4e246c4168d831a5616a44848bff01a21aaa589cb131ba11aae40e8a7d032e1aac26d8b309b0717b44164d798fb216a43e64ac3915216a444e482d826a20b43008ac317472c04210844b01a210dc5d18372958720b4494882d0c02145c6958ac31a5929f62ce88fd119e065c1aa8a7c9a5704d43eb482d8bd634ac41685a71af120b614e88171142245c52a882c9a5717ac695850f1b053a5e4038e21172238ac44a8edd104d39162a68dc29b0717ac6c185a91af322a46bc881e9b07204c44e8d71120934ae09a859d0f6e1f3c3ec87c10fa62e042d4826905461f3434c893917fe1bfc35887c51b0e17145cf450f889603442d7850f086d2c4e6f6850f8a1e2a62210c4210b4e16a44814b018fb2169c3e8462f80ae1d321e5c55f094a17021d1c62f06b904d61d18925074604d41e585df124d23062ab8e02826b23041d1813516262292568c1330ced04d61d1813511f616744608e9717961a6c5538b41017e2c9c06c8b0106e62b42580c3a31602249447381cb06ee34ac46c4ccb8926129470141358746230409a8b0110e60c947564b27920e16ac48c4afb8bba21d2334c107075113e64cb8cca88e30ffc33484a0826b0e8c45288c1124a3a5c46c83a307fe249448c85ab120e244409a88cd06e60f8c238808f013a1fe43f68b27069e391441c8d83060613e42e0854301aa13aa238c59d054a1a6c553871101ba2bec4454135874616ac48389250796036414e859d087e11c472282a510721a6c34c89390c3e1c444a386b10682169419d825b026a104c20b834f09d6150c2e08303016d04d649287a91172239c1ff84790fda127c24781171c0604d429986a90c7603f43838ea989822eac26a4e97874631aa6c1c3a3119a24941ff808f013a1fe43f68303164e17041a785431b8530a621f8ef4962717844924b0196260f2c1d189270bc22c02602c1c317692c9602b8e8296032c04589c3a312492c061d18b0110352aae24f8aaa960323041d1829d114a29ec46c882d84d220b246cc5dd123d23061d183cb124d1a564688527103d10964608eee8843109448e43a387463a9434a83a387963cc446c8f2f08420e8c2f185db0bce39043d688a711d62c0448d85ab1212355c46780a50796166c2ce8b25054a2cb4019869b127211ec55387110d622d0444583410276130412d878a960326ec21043a387963cc42cd859d185224a446885eb17b239041f18b131c5a0e8c4f686ed0dd61ff44a3870d06062c04470cea909b123661e588d91d4a21da46cc0d90796108447085db11b2246c2d589091b520dcc6a185d71ae923866d48f31099a1ecc74b890b0b56247446ccdc1037e3012460c5fb0bce245234ac3cb10ed10962d5890a884323841e58f311b06176c2f385e3114e20744678e4104d200dc6d384ad0842242434a844111b1108601b8425084223040704f319bfa3ca62ed8e7f8bca244a470c8e107fe0f2c6c185db0bc639042f38f29114d360e1e5881f1252360c5ec48e187963cbc7068a211c82146c47085db0bce229c73f881c91c30f2c40f8929123a2f640cb85ab11c2242c3fe84a30d553cbe47f85db11f93cb613283409a5716745e589390d621a6c55380a50b362c9406e8d2b067616941a08139047225f2795c34f1e093ca62c086949e4f) (ReplayFast.packedGroup 6 0x12d42e94a5b9162235c4188613031e296c4ba4fa99e3620ba7d3c9a10de60d2c74288b09f4b006400e8b4f0f31282650482a29e9f123c7a74f9f921230f44474f1b80ae1d225bbc5c10ab6180a245c355140624fc5bb8ab6810f021c24581bf049e0afc07385199ec60aca245c0870a3224444938f1b0ff23e7c4e789db096a120c26987090de62a1c05f848a9f3f021c28c8911114a249c40d8f9f1f4723ec22180b30562241c4928fa1911a0bfc17488391bb209744c88c3c9f3f0ffc2308f9581a2122e24582be808f017c0a1804701d53c6e0438519179e249228ccf1b0a3217ac48985eb125217ac22b88fd08be112c48485c9896a0fcc3fd88cf09060d542e484d28a333c6c22b845f08961464454889d113e226c44a87e5114612d45d7c3f309060d541f18df88a33117c22b8f1b0a32245446388f5121e3bfc5d782b3056206044898e4d85d20bfc0b88833061a279c5e44baf81ce381c3a8451988be115c22585191216234447f87fd12462dfe1f9848306aa1724569451988ae117c2258519118a230c40587e9119612d41f982691abe023c15886b7119d146622b844b0a3223cc40888f9096a09a41f1888b0e1e1bfc2c9854d105e2ebc47e451988962dfc1588f67121212d428c82e50ff639340b84f6785620bfc1748171061a3d9c05f898b102620c476e8904931712d4611898b150d3d9e15882ff05660afc0e181aa96ff39cc0738b7f057d3c6e52980af05fa0acc27181aa9c4b24a455ac909096a30f43b386fb150e23f228cc81d10763b744904087810e093c3d58603037e0afc74080e90a3125a625a8f7a8ca71bac32942478a2a1384123424f837e3bc428e824e810f3d9c6358457010e25a4428884310b6213c42687df096a120c26987090e2a1bcc4a08a87017e0af418388590bd63c0419e4969810e115c22f89691152227444f889b112a1f9425a83f30152120c20586eb0e1a37c4712496988ae117c4b4881f1216234447f8ab50ff925a622b845f12d2240440a88c711ea1fcc55ac3f3147f02a40cb8355147d25a622b8f9d08be29fc2f58f9512d205c41768ab511e6234c457879511861fbc1f2882e956b2ad44bc4a7f921229fc47e496988ae3e7422f896911e6230c47c8c91896a369a4b4c45f12d225e253fcf970ff525e64628f970fd125a622b8f9d1f2a05c47398ab50cc225e4183832900d601b41aa819712d229fc52b85cd0b9e1e6445889050fe215bc1348c250ace3c6a4bcce7312f12ad6791835512d229fc6488f9f0fba20dc0548ab49f3f3b7448288b70f4a1fdc1f2c4b507c93e7640988110fb63e5e25a8f78810f115c22f80871f3a3e5c4288801108e213442c83030bd6208476e88549f3b201c44f889b112a229c18185eb104e3b744514f979f2e245440f892911fe234418185eb107a3b744914f979f2e2054489830305de17ac4198171121e063c7834f979b1a3e5c7c0c2ef05d624247c1883a9b1b204c4058811103a0c0c17785eb0ffe05c440c819d187a1d845018bc8810f115c22f808710b6245440f8ac59252242c47f83f311a21ecc2f58923032e0d5476e883d1b3e05c41498d8d1289021e22b845f010e214440a889f158a244a4b4c9690ec12b1646385eb121e065c7838ac502e13c1e6688d9b93c22512562c19711ea39cc6cf88331f022f241838f070e41021e22b845f010e210c427884d096a0fcc426884710b217ac780885507c60d546fc84790b82150c6cd8592810f115c22f8087113a201c453889b07e612d444a85eb11460f8c0cb83551bf211e42e08543158a3e6e7c6871e810f115c22f8087103a3e3e409881107e6202c2f588191f1e3dce7b981709f1f204c7398d9f0ffe3e0413283071f1e0cf27ccc56718353e3e25a8f8e810f021c7cbc1711f2a17ac6404f9598fe3e4e4828c5d19a13e2e3b48f8992823192043ce7308ae117c04384b51f123e2c6cf88291f020c1c2f588371f232e7c7c7c6b51f1b1c444454f8b99e620ea7c4c4b5042209747c083071f0f0ce43568f858d5e268449b8a8112e93e0e25a88fd19fe1ab435786f3134224dc5438975017e29145404cff84ba0d02043c087093220c2043ca7111e622c446b87991ce6084412e818f1f020c1c1938339115a01ac35686af0d6201b44d0893715c225d41558087052a2a040558609097233fc3194f8185760b54270828a9edb3db442b4f7f9efa1ad438884d3111611e41ed4f7d9072249419d8341060e09a45b383d707b50f9612e818f068226b435686af0d6a029c4d089370e2225d426b8a810ebe0f946264f7b90ae23ec7bcc3f31ea53dde251860314e2170426589970aa53dd66ec8f738b6a0a4c3328c3c997b063c12e86930d5a25d41558339010e0a540558cbc9ee33db43fc80a9159e376449282ed1edf20e4627c25d189d3db6492830305de20e46ec8f6b831e25144f08cb4949f07145274f698aa617027b3c44b18d53d960ab8a149ec706944f74f618b5e145c3004f5f940227ba5ccca331dba1ee22e2c0251002215478087e30b8a2e627aec8ff0b5223ca7adc8d10b5223127acc7fd0b521fc27abc7370b521d02295c52b124d0896012822510b53d563948dec9ea702a46af4bf394062fca7a7c49f09c20ea27a5c41708f2134a24cc0570e8104d652189ee804b04d401287d509323d2c59389190b4e)) (q (ReplayFast.packedGroup 6 0x24644e784b51ef62a1c3fc86f313121c243b18c3d1bb20bbc651806b064e0b54104c20913dd328e25a87a91172239c0368135123e2a3417d8ca3198d04d6021852504f204d26d6c18103cd331e2d885b31b59320673e8184966b1734731857117cd256e2418dc90b3e3d4a230c18507fe118435bc0d11cf9084e10984ec830b061435b891512b624a422b88ff179e1ff424188a908ae23fc225890b07e6117c40f87b3166a023c073840b000a0af43788a33060e25045ce883c966b3204468495b924e1ade04386b7100e227c45088a50896117c22b889d112a331c44d46b78d6e244c35b8815030a256c59a82ff1066097451f8dd9010e2434225890108be231c22b88f51f063e041594f8383020c344f5c35513d53e0604780e71eef0afc708c1af1b753206159818118af0d5450dca1b09e12cd615782b101ce2cd43a8495b92221ade0c280870d6e205c40d844b08be115c409880b102212d41f98367084e26243b18c3d1bb228fc40e46b7830a021c4ad844b08ae320436a8c5711fa0bfc417825d0d6d320622f8c811c2212d4736891b119e1fec30dc3670906186c2e94e6d9cae376461e87671236233c37d83670ba538466408cb788962422640c45f179e28fc6ec85b5061a320425a8c3d0ece1bec2e98e111f95320651f8dd9061a16d45e7845f08961e644588903118a1fc42418dc919020bfc418825d067a1ab435a89a10e22398c2e684d90ae2304a640c44b05620abc0738b350e81256e0c2895b1f45315e15882af0166039c3a48b3582ea0afa4adc925030a021c5e787f90906256c25a83f31f420ac40478d5e92b72f3c3fc89190f5222e44738907139e03444668a3f057e0af46ec824b060e16d419881c7008e05a4519808f1072097419e86ad0d5e1ad44d0865d0e22398c745895a947f0ba415882af01ce25fe15f81751d0506160438185108622944548807113e2284225845f08ae227444a8fd511350616043818510a22454489891108ae23d4225890107e6205451f8dd90b6a0a4c0cb897f128928fe40a890d08be231c225890106ce115c47a83f3166a28fc3f94b3585de3afc1838815121a17ac487856b173e3b243564185810e061442b885b10a62004225845f08ae0f964278847109a12d41f98367084e21340e6c35503990616043818507ca24a2261c2bf166a0af21f2c3e5124a115c47e43e5903a249422583e5190237621f2c44b12120ffc7c18a7f10763e047ec4185810e0f94493881f123a112c22f84571216234447f84c31bb222f43d885eb124609a40c283408db739b436d418585260d9c1f986ad0d5e1ac435986f3126e1b2c37f842716760a8c4b38b151d6a3cdc25b8185032a02641a88cb6898724741b384c30ffa120c0548a0b0e4a1bd42818c57169d130e40f891d06ce0bbc75f8307098620f412e818f173a1ab435886f315c22d3c57ecc5703a5130e1778ebf064e207c48e836700ae071c15f80bf1fa62d3a1f2c08707ca206c225845f0bd63baa1f2c08709862bf44ed8f7707ca112c22b86d511ee3dfe4618e931c790f964ed88e711721ea447d88cd0886241c25a83e51f0e20e41768f7e9eef1fe422b87ee95fb2bf4225845f12f23e143f88f7701523ea65678dd89f0b0ffc25a83f31ea61fd41b385d31f7a1bd27bbc7f1090602a450586af06763f1c1838f7185da3afa57ec7f9090602a45678dd914161abc38583410676134c12e830710722bf425a89ce95fb0ffc23080d11ee23f12505c937127e2bf2261c0871416130c36a8f870daa12d44ed82ef1eda3e147d44f6d85de3ddc23046d5920e115c47944c39416021c261845f139e3db436a8f8798fe376236ac9cf096a021c22f86d510723e1652d83071d7d296e12e8f868dab1eac53986d50c05130e1ff8461098605c452d8c7f1205296e52d82930b6a30f465ec3f30cc9296e4628fdb190a17ac48244c385de3afc18384c30032007400d87a10f323e944c487631cda295a261ce7305de29c475f832700d601b418384c3116a237c4818fd7096a33fc7c28cbc898739cc1778a711d7e0c9c035806d060e130c108825d067222b435686af0aea268449b89750b422a0452b84b914b53afe16a82bb0493092475f44c385de130a505c0870896110c47d8f711f72376418685b508961124466844311f60dcc0688fdb1416173a7edcbf30ec13ee6225844311f624643d587a91172239c0688a711fb620e412e818f1f720c1c1938b9d115a01ac35686af0aea01b44d0893712ea0aac14a8297150202ac30484b90c653f6e22587c89f53115c7d44fd7964a20d2261c3ff08c2130c7eb8fd9896a39cc02b866114e6071c15f80bf01ce2a1c59c86f308f21c242694fd790523f561b385d31fa72fcc37a44c39ce6231441880570cc229cc0e38055057e039c59c8479092612941d484c3030217ac24589050e7615ac79b4fd186960d3445884b5084d3f3e2da829312e53ee67e08fb89f9b05ec7dc4fcb8fea0d9c3f44fc9803200742164fc799fe20c27e2ca751f713f0e1818b769f830bbc0bd4fbf864e0ae412482d49e73007c79c417b858605ec16a4fbd8fbe1fbc5f987e89f77124c0954fb985860b5412481c69f6f120c0548b609f6b099c6264dff9bfe28227d9c267006a2c627d8c0a919f53ebe26983af08f61afa7d6c6e307d93eae188833a8ba7) (q (ReplayFast.packedGroup 6 0x1fd473982ef14e23afc183832710f601ac570898902ae2a1c05f82bf15f203c230dc5eb1f6a32d47be85eb0c363ee43ca88af11a638f43f7856b04d236b43a287690b1a16445468d1707d20ec46634fb9896a0fcc7a98f71900a1fda30dce730fe223cc46b8799116202a42418c4f0c363dc44184fb582e23e047d1cc7f12093e061348c18996b17ac65a8f7d909a2154402884e996b0bbc75f83070bd632d40478e63164a20c441b8805105d32d673982ef14e23afc193806b02ae17ac5928f3501e632d47bd80270d6209740c78ae103b526462f581c1184e05c404785b5061a2b3c78089911ded378634e89411bc21fc265acf7b196a05c41778ebf060e2e727bdc83110523a4c41b4f279eca03b275ac48f1e4d3a3609c84289cdb250434e8d1e94971a0449b868504ba063c52d8975061e313414a804b149501de03b8eaa9cc7063c5188b9c9c5f02fc7034e13908230f44274dff85ca20ea6f0c8d70f3222c468f4dad8d3a25044698795115e347a6a7c69d12821e8445a88df1a3d1266613849880ef01dc4884d1f90ce32ce6ff82971bc1219e19d8fb5068101de03b88a48e470ebc49689bc80ef01e403b8dd9061a1c8c63e89068e47034468f82bc80ef01dc39180b310ce206a43fc0d1057e39cc5174723924a01e4613881b00ee0ffc21d887e8987367c41d4077898601dc04788fb1bb21c8c48384b5187a1da43b3869d0e2226943fc80af12ce215a391c0d113de05f415f44c3924a01dc04784f700f2070448388fb096a0fcc2618bcf1abe1fe2261c8fb096a206c42b8f7b0ff232cc39141c181a210dc73984c3057e0af41b981c102ea0ca40358f391a9e25a617482ae80ef249403c80771036215c61382b11f42241a03bc07900ee376463f8c27120d01de14e8079184e01dc4b4890680ef23ec03c8c2710361eac3fc890705de29c425a8077196702fc54386fd128233fc651c7c9107101de07780ed1f7e01dc0354c2781a203bc0768077142929fe2518c2690cf249442b808f10ce298e3578937147f29ec155487f90ce1abc35a8a030e22241c43f88fa94530edc302487f896a134c23c8415069e29ec278486799fe219c7be4723811e27bc02b8839031e0aac49c86b1173a0c1c7e089248c370c1c1948327067601ac35686af00da268432e893702360a94155800f0b422a043af8e630972184a1cdc4b119650ade50586ae830b366c63240878ad61c8a03cc087030a01e448a891d0736242c15b861a8d9b120c3fe42b788be23441b3845711fe0adc05f80e9169e1bd437c8a030d9a1b9436a835515ea13c40d78dac8dab148c49183551d69186e03c892684e3068c0f0827104fa01aa1cdc0d1056f284439b4079873601e40c28087121a0adc51445c987e603ac392835514c50ade225890108be231c1b3845711ea1e7c05f80cd01d22d3c37c86e501d60adc13c887f121d0ade521875081d7148c577890e80f30e6c22f8185010e01e407582b7114222547498e2a856f172415982b71d19172673980e714250ade22b845f05660adc640845f0b9228fc2f58171187a20143b187f71196120c73742b7979e39b447e40eb889603ac0738a110e8103ae2258aa880f30e6c0c2808700f2039c50887a308be3ef4225874080f30e6c22f844b030a021c0758021019a03a403c889d1aca148c13c8e2e80f303ac1cd84570896061404380791f0202fc22b845f0896072c30d82b70daa230c4698795115e03dc3f746d58daa17ac53f49798a463e8c36ac4b507e625e47a98e930fed0ade07480cd08be112c70985230da901e607580bf0736115c2258185010e0adc47b890307e6246c25a842913121d8c61e8dd90bd6245c03c87a2856f03ac07480cd00420e6c22b845f030a3ee415b88c31d2623e42918ca2856f117c15b8aad1f7b1cc474987a70bd61d3a15bc0bf096a2a1c37e894101d20c1c15b85ad03d2094419e4fb981d2033422f844b0b5a384e709824580420adc0f4824504f201ac13e8a5081d7061450880eb13ad186e4278847109a1f7c25a861a9f47230c7c2ce9311f11b5622f844b0daa23143f88f83920a120c329c65315813ac6758885481d706141cd8a1108ae112c075873e9f03214c47b89031f2e1fd239fc77d0e821d247cb873e9e4b050c792833081d7061450880870f460e6c0c280eb02e2284422b845f08961d043a487311edb30f41b387670df6174a744ce930f4d294671d890481d703ac52882bd065239cc03541eb84f207aa1cdc39b122139f63b88750948b182433581b4945328443a8439b87360614522802101ce28a2640c1a50e912aa672e82b2948b3bd40c2446193421bcc4678c8112110e6e45281850396021c230885711ce22e43d4891911f6276c22188cd0daa0d9c25a839b017e10b44c48763187a376407b87f91eda249207bc367096a10b44c4876301ed0e6e47d84430daa021c48c89db119a04fe09f87650dca0d9c5544237846e141a09fca4506ce3a1437c86e5155103de25a8e9306ce10b437e86f30e1237cc74484d3075e03dc1888e7c81ef1a744a085cf1502174419e85b10aea0e6c4de86d70d2204fc07b826f02220aa40c4819b0c1939f618789bd0f0a15c468b4ca384f2290c3a44c8186ce3a12075c03d02ae03aa230c4611249273e1838ab088c30ffc0c2808708c2320405f8021019a) (ReplayFast.packedGroup 6 0x2b1c42b850b027e241a285c02300f20dcc5638e7314b2215c48c88cd120e23ec0e08e931d723a7c177891f030206745388279107201ac2ad8230827f072c47388b90f52246446687f901ee02fc09f44bb81a22b1c50887288383233447d8f6d1bb1048e758885280ef3dec41a40238046244c011889f102a01dc03c85af1c92048c2dd88f5018e221c0e0851b1e8e231c48083f309762ec441944bb86aa09a40c98bc91c9a1c7c15886ef1a11070618682691e262432091c023102a227c03b80791c9209a42d788510246146c486856b1f02065c6188887164220ca091c023102a227c428807700f216bc724879d11b6231c09189010382065c2858307173e1ab435789a1126e280c1518c77052a0a5c54084f109763a1a3c4c5a1129907062d785eb0a59048e03c8ac715f20dca011c07700f2008c2d781c11ec218042c0852106e62b1c20c81228ee70af415d80bf035e162220cc0b30785048e7158419121212d409188fd119e120c4d28e6f0e19048e3ed87ef0fea1fa47e581cd024510660578e5702e22ad405f8f26838301dc03c80230b5e2f3c2f585bb018e070471587e51136120c3b9851b08320f944504773912a12641f18f47113a0d5425a83f31bf116ee05989a3082d070603b8079004617ac5e785af018e05c42da830d0382146c20c85bb096a295c3b4876712821c4433f833d134a20441348e3c8cff1fbc7b887f48b77237c40944198b5e034456382bd07163c9407841c180ee01e401180c702e20c342da85eb179e10647a385bb096a295c3b08767127e1c440e08bcf0fde1fa41f98f6706aa34222ddc813176e32d220cc30d0b6a0dcc5638eeb11be12d452b87670df61c4409181c1934a135c71e83e31185048e3f78fcb0ba5031e74182e9138d008e06388a7018e201c03b80790b5e38ac011887f113a12d4091851b112a070443c884b18460c1c28585ae838321fc44e85af0a36225425a8e2b038216ec6f784188383106417681c088330f8c4138cc50a9a34fc2c941c18b82123c5554123818e01e403b802310fe227425a8e2b1086201c4508197024621e42da829305f61da43b0869d140613c41a78419011e0aa2091c8a1100e065c506871709da2d442788543104e0d3c1768ebf0b820ca43aa82db02461062011c07700f216bc0638e2b1086201c44d81c110f216d4149867f0a3622545f980230e163a6c44e467f80f238ac450856b0cfe22741f98e648cff034456384d186ca33943938763167e0bea24cc3731aca2b1c44e41c1818e210c44d807700f216bc7158789100e070428d88951d2e2fcc1f1870b004622746cf84b50fca120c26841c1913638ac45081c107cb201444e40c780ee0f944d880c70c02145c706881d10b2126425a8197123622d418382bb057a06bc05f88cf0b132bd41b3897689330dcc6f68908818f0f9424c88010b1201dc43f8813096a26c42f58819163e0f8c33387731012203444587090e2a1c2c37989a11282280c4ce85d10b9e0cf42b3859f0b661614136842909d613b41a9818d137a031c743458980ee17ac24c881910fe204c40087731012205c2b5858902e216d4186829318461da43b087650d4a280c31e86e505962d441fd84ff047a05bc0da866b0cfe18240fd819f18ed162640b80770bd601e443f8eeb102612d440c8a0d0d5a1c2438b873916a21ffc17686611d7e0c1c194833d1e72162453684eb0f330f7479545898a86162478685c0893301e403b83e510fe17ac4d887a109ee12644278d0b1e02215425a87991c26212e7c687668f3317ac42a84f71362342c1f1888b0e1e1bfc2c985430a9a208417685c1091e127c2708c38893301dc43f85eb093205c418689911f25126603b83e5136201e443f87a10a3617ac24c84b50f323c244ce88b48f3301e403b887f1362146c24c84b504d2065c1a088b50d620c1c570884a893317ac46b879911622414462819704d20f8c24c87f11bc21c843a2834115c631dc2c885930d5e00d42b7854b126e2f9c5048c4d116912660588c79069e12644ff88308f4317ac3d08f0118ce05c472a8e1298cf17ac42988550ad63c044278a0d0d5a1ce419e858d060e153475f8c3585da2082506c56b1d311e862f587a102e20c3446f899198461da44a0869d19a23c244a248df92063e0448247a1932217ac6338cc7096a1e8478488b5060e0aec75f81af05da20dc12e8c3519fd22d619d86ad0d5e268449b8a8105451e8625a82691b1a1e8445a88df14aa1fd46a78341135a2b8c3b486af011e009c49b80f31bd232cc1518163141a2a026c6c56b032e2a6c18382bb035e363c75e4a9b95362a32663ce7301620bbc5388f351d7e0c9c0354c678bd6240c482819704d215ac618883116430bb475f8307134e319c5cf49918bd614b44d8461b8fea1fdc74987e887cb01e403b83e50c363d821f2c61b103a01e403b83e50b5d0fbe1f7839687cb01dc30d8b2100f201dc30d8991198e0f944294cc791fa242448d88cf032e3ae24c8c5af158e2c841b9461b80ee01e42d7861b1002264428d80231f3a36347c749918bd620644088817132220144094991902e17ac40c81c1158e05c41b28c8513221d9230dc07900ee3b2c30d4cb591e624144628edd10612be603c8f4693231b94672461b8bd6264430d885311ee245c4818c7f07e609a425a81711ea6)))) (q (q (ReplayFast.packedGroup 6 0x234459185211466248c41e854d187e102a122c01f11fe207c03c80eb004603dc03f808f046a242c48e8135017e3dda11ac0d1158e0af407883731e4a031c591407f803e24543fe848301d601e448e82b301de03cc6138181017e01fc48583f3026a2344782834f143503de00f8079122a22a401180af179e03dc72b80ef112202fc7124023803e23fc42d881f115203ac48a88ef0f6201e401181f98ffa070624180a914161abc3858341067626941338257027a18ec35487070526364459683f50981008e40f891d122a03dc1ba802308f224a42f5892304d2065c0e080f3011e26b20e0c157038220f40f5ccff039b25945a841c18f6629cc18188910b82150c199402392160fcc011808f08161cdc378869d12ce224402b8b331079008e48583f30f6603bc0798de9017e055c03581350466234401186f50de624fc38484090f321362011c0ef017e242c1f9842b00461c54385870f0cf624fc37f8409069e3c141ca83dd0a42248c1348db109f61642011c0ef017e2a1c25784b707e622f43d884d900460f7420483970dda14844a389231bb615145d5413586ce07345a740f781a23d9407840eb803e249a011c34f01de02fc21584d906ca0de41ee839111a1007e03c802301ee03e400f89f91b8216bc1b98523158e18045158bcf026a243447a88c7120220cc72480eb0a9a1a1a09ac52300ee04d425a867f038223dc4648baf034107067bf84b509062694402870d1cde232a09ac90311e62314482856b07c6153403440f983d604d200fc8a501ee008c03c80f9003e07ac54881c083d7010c20c41c180f2008c07c804306e62b1c07b8911008600f400f81eb123207044f781bb1ba507ae3a08a1101ca2aa207cc0f7004601e409a8ecb01f1077e0478ab8826b02cc07782b3004224d207cc0f900f2008c25d8375026a2444483891911f6201448f41358a4a0efa07cc91100f2008c1b98ac71ce603dc07c8907096a04d447b88c9122e0fcc1aa83e31bf2120c3fa8bcf123504d609a88c3100a232a09ace93123d03e648c8907096a233409a808f03be02fc066858904f203e20efc2bf142206bc6dd8748826b37a40778279017e162407cc1af03c2060475c8c8081ef008c03c80f91b8203dc45088930f0e210c0ef889b026a009c0218373112a2b1c064889c83bf37044d88da90a46126209ac9f91b823bbc44e889b1142126444a8eb903020674088882681ef01e401180f91b8239cc07b88b30f3a21444868eef120204d4013803d0086231c06488f51362148c0ef80eb121e1c9c3b18c851ba6221a064c36701b20fcc1aa8eb9070606340cf86c70d921bcc49f8b4f084e103409d8085019104d603c802301f2370407b8eef120221444868135136236a429188c7121e03ac71d87270ec6321473e8886826b23d409a89f9118d04d66e08eef120224342d780eb0b921cb4047894107de02a43f941118a4628b207bc0f9004603dc09a8111004e00f402181f8826b26c46d482350a46048a088c0f7004603e473980791dde27e4426884f10a6211c0918eb90a46284c0c080cd03d503de01180f900f203dc02181111362077c15f80e50785044603c80f9004603dc0218373158e00f40888e73026a02fc066873f00d62ab474f8245060e05c42d786fb12f2262c47b413594221cfa07bc111004603e473981cb026a26c46d482350a46142c05f80cd0d5612d407b8bef03421e8c1f181bb155a135c13883070e2a38cc4a140f7839603dc749872b1c761cc40d7827081ef1fdc46587a5116e238c07b46ab920629443a081bb04e1142e50887410e623a243d14135804603e403c8eef06ea04d429383be826b008c07c807902223bbc739850b019a04d42d786ab0df71fc44798f83118904d609a81bb0e7d142e01180f900f2044477780ef057e023c0d78b2b0b5e142c355c4b512f223dc7bc87f48a171fc448188f3118a241455f856b13361b9a088c02300f20444013803d008607e402186aa83f301e401184bb01f239cc0fc80bf019a01ac74f8171061a091437d890311e62314482835507c632145f58386848b3a7c0b885eb156907e650887411f7a1e8a088c079004603e408889b10a462964300411180f2008c07c89f900f2008c07c8e730976284c06680bf0a1601ac0ab80f3048a04443d181bb155a04d419881e5122d044625a808f1f7a04440dd8aad04e21bf44c48135060e01dc34e8763033a07e2285c1bd1d3e05c418681350a161bee25a8c3d13161d9c47b86fb0221142e4818a5104e21d0209ac523026904465438110848b0334481874103762ab413882450a4629421f7c79f1bd203cc0ab8c6500d63a7c443423581a228447aa40f99222249407c88a483f32a0415441e99116233207ccecb01f104fe2b58f18826b09e40f44111885a0d9c46140f990ae01e4011813f008604d428583751ce6246448387f91dea02fc06684b50f5222e447383ef1bb216d41868293187a37243b487610ece121423e89410d3a1a9431e8711067a0b3454183fb09ae03e4088823500ea26f4154863303f2067c30443ef9d3e01ac1f7891f0e5628340d7871714be2d4441c43ef8a4a0fba285c857004604d403c87f901a228447aa88fb139e2cfc4ad4135804604fc73980790976296442b8919120e23ec1f98f7505de20145388135123d04fe011807906e6) (ReplayFast.packedGroup 6 0x1acc35a86ff0e2217ac4388269126e01fc186886510c21dfc6598c4d14960fa441184d505da11e423e84850b821b5c2a18dd4916f0d04134866e910b0f142b047a590d612d43d2485d81ca07ac42e887f8166268c6e5485d80f220fc03c81df03d6065c38e8ed51dd11e960cb88b48f4305e4399442780f221d20f5c1eb084d1e7e2b5899a83d701e40f588028f330cec4c38c2a83f3120c6e4859f03f11cfe6d187850b991cae2e885cf0b66368a387cc7b067d1bf659487148d5720d451987a28d232b4c42341eb83d6039403c88690d2212c425c887509061e04355883f0bd621c4134814702e201fc37dc5b510c21dfc19e86ad0d6a268438885cd19161bb62b38bab09b1051e17489c88217051c08546e98ad609a425a84b9067e367435683e307d2258469446ab890621843bf80a9159e17ac43882691b0a26b41a08295052e0654357860f0cba196408081168d2301e40ef88750d2220fc35586d5860e01fc17482d51da20aba355c4830d5621bc2f588710b5e146c43183e306aa37242cf8df88d5719bc34ac2690ad6315419f469189062194430877f015239b438a876909aa17ac438826907d236144d68295052e32fc5404687906e015c3d3467f8a3627da202c5eb10a909161808303104107ae072807910d21f84202807910ea2f3c41f84b103d609140b881971e0e19be2f58870848b2194430877f058a17ac438824504d22e747318bd1115a1abc05582950ebe15bc2b3868508eb1a0436b81fd0f21101603c840510ea01fc177847503d701fc2f588711dca07ac411440590ea10145e7883e880b296c20288231dca05c22e4c3f7165910162da8f8b0b9d01be26c806f02290f36202863c84df01d402e83cd0d2209ba285c4b5134913ee2a9860289eb16d46ec44bb80e61362199c82314ea1d2a0efc0790666077a24cca330009077e20c807910be01e40ef880283f316d46af8171011e10ea0efc1f900f2039443a845f08961f8424c807f10d221ac43184b507e626947a9870b107e24fc17481df05611266430886910d6218c24184b507e6134c6e487090e2a1c2c2d885b30de626844a0893f0ba6174419f840906ce09a41a8857683f301e40fc833388ae21ca0fcc07910da01e440180e500f2217c43a8869089621ac25a845f10c60ccc188830f00fe0bbc0fc847594a620fa0fcc86510c21dfc5f986730e161cec2f5887104d22c6463981f91be10cce225886b1de2117c5e784b510c620fc2f588711d2609a4437887b110a2b842b18db10b5a0cca213c07910bd106603c886c87df0eec27a438b820e3eea199c1af0a290916772882283f300d475d41c1856a03ae0d389ee81cb01e4439407f861a217203cc079003e1ecc454802300fe03e442d80eb1362148c49181c10e6e06ec5568a111d020c1c0728271107a38e44f38b50838301e4011807f01d636a41e1413589da161427e407f8046007c03c807f0166249c2dd8b230785032641e82ff125101fe00f881f004622a448a88ef117a1ec403c885b01d626c403f8b130a2e242c491819704d203243fe83410d5e1ad449b8a030e2232cc63b892d125e1b5a064ca591ec101fe00f885b01d6008c454881f07fe1ec403f87fd01920ddc706892304d2065c1a08ae3135a1abc0048097126e280c15184ed09e20a542a586048193007c45487fd122a247403c88bd0f6223441b98ac712160324088c92301ef17ac49440c986ce09a41f183410d621acc35a86cb0dfe1c4458a8d870b2636ac445892f0a6a36f203fc02300f2007c52c892880270aac15184f109da0a5414b80131451008e00f891500f223fc07580231b82247403f885b13f216bc46883730a460d5456386011246242c51583e306ce391441e407f803e01e447f80eb0046370448e88bd0f6201fc013804311a20dcc0648ac7121501fe03c801f01d6008c0e5807f0d2a16ba03fc01f11fe01e401180eb1b823bbc48583f3122a247447788bd0f6203241b38eb906aa06040ce883d022216bc49186d507c61b1c3648dc31912258449f85450ada2bd42048c1b0cde11d2011c01f11fe03ac48a80790046009c07b807f0b5e3d847a385170a362f3c485892311a21ff41f983e306aa120c688407f80f2007c47f80eb01ee008c013881f122a22a447787b110b607043fe807f158e0d941b788d117e60d54364838281ef008c00f881f00f2245445488ff01d603dc2d781f90ffa120c11a8ac712160fcc09a8b230a42248c1348245011e039420586e90579091640f826905660ac417f883d035615340ba8b4705761c841838942826b007c47f807901d6008c07b85af046a2b1c48581f915d2207c48e88d1026a02fc07682bf011e384211ac38b06e507e648e80af179e0acc6138b230302242c75c88d081ef008c00f881f00f2245445488ff01d623bc3d8885b01ee242c0fc801f103e22a403c80eb004e08d401f85af0f6614844918269032e2c643398937140625145a8889114e620f211ac91d117a1ec406488d081ef2b1c1b9838b0b5d008e03c801f122a23fc075802301ee16bc7b08f470a2e146c5e7890b124623445bf87fc81ef007c47f881f122a22a447787b110b607e403c80eb00463d1c03fcbfd003e207c42d80eb158a2452011c01f11fe01e40758915004603dc11a890b07e61ff424185af103e01fc0478737048a)) (q (ReplayFast.packedGroup 6 0x226231ac0a50eee18d432580dd017e0af43374635926e35b206bc9ff06220c1c4cd819b17da05c4052807901ae18d4357864b0e16169403d80dd194a313405f86430ede0af43f0476f9f2e120c4c54635814a24dc49f8a0b17962a5c4c38c7508f2120c24085a10b4617043b787eb05aa2abc2a181ed002a1d7c0f7c6350dad035e4ff83071336066c5f68171014a035c357864b1e5a037405f81ee81af066c49b8d6d01ad1dde39785eb106d07be39782bd1045035e4ff83071336066c5f6817101ae1cbc3bb40d79336066c5f6817113fe0c1c03c893f130e035c1f4872f03dd18d62b3863483df029441182d503de11e42e0853f10570a2c15d41ef89b21c54310854101ba0a2c0f740d797da05c4183830f0622035c397c3cb00ae2da451e81070e5d035e5f68171127e029441588230c760b5453881ed141a065c3ff81e51d3e0af410780d70a66355c60d8caf1051283649f8c75126e273c15384790902306c2d085c11b46150c31a49ff833601e44bac0a50676222435686af0d6216842d18295052e268449b893f0c9a295c2e78aaf152e261c03d80dd09720054649468989020f8426c45479b461cfc2a3872a8cd314740df828e8c5f15ac6d285d10a8f096c267836c88df2b5c19f873f097231ea207c4b91b45066e4cd807903360c340b8840f05da0bbc3dc87b516b23e5c2418c4f0f9a1edc2f58d570fa61f145698a0b0e15103e1868171060e1dac3e187c705ae03d42078b670bd61f4c23787b516b23e5c24181170f9a197c32e89390d5e1c2c68f8ad31ae21eda237c3cb0cd1103e1868171060e0b5c07a87b9081e1ed45ac8483022e197435783410bd6386a207c7b9060e1ef4186817105aa17ac3e9840f0f6e3a7c0f28541041d103e18382d7021e03d416a81ed0ed61f0c3e3840f0156313a207c18f04ca088c2d286ad0d5e11bc342893704361e4415185471985088e0c78265061e0c44626875f12ea1a6434482190f221e0a0cdc99b00f2066c3df82230d010ade5ac8ace8447088c5c08f890ed21ef42da8c2313fe1f32111c5b507a6251478387cd0d261edc4d089ff0f79066e03c876b0f861f1c4cd85eb0fa6066c3da8b5909060cec35686af1342197449b893f02360aac152800f0b42168c14a82971502173420786150962159c1dc86dc833701e4317899b00f21ee411187b503360bbc15b419b80f2266c3dc819b056f0adc3df49ff97f617343e889fd8ac60a4215bcf6b0f6e1a042da82651256306435687d11342308c2e687cd0ac60a443de422396b23e5c2418e630f9a1edc2f58d570fa621743e2419b80f2266c0cd87b516b2120c15b833a83371ee42f587d312561abc49b82650ed61f0c3e3822314160a941558295052e269c0cd86151f31088e3dc819d0156088a340c5eb0fa50e2e132892b0d5e24dc151875f1812269a111c2c50ed61f0c19d88b50d5a1abc35a84b113421a1449b893f0e220a8c2d085a3052a1d7c2e68681044617042f585430fa609942b3856f03fa086a111c7c30f8e11e4252849309b210241d483ad0a661b5a0a1c785137a368c31a412f820e0e2c0978055044605940a182d893cf1c5426c49cf926e2bfa4cdc92500f21f5448888fb17da37644cd847909061fe44e7819d133a20e24e7cbed1bb21fe405282ab0d3624e455386b101ba0cec05f830710e63f044f7470f8c9219344d086b10e1a1c3a4cec2ef16ed266e03c87d5122223ec05287a914161abc325870b1f560cec1a0899181ba134c6f284b50c86262e06585c9852e1722137c26f0b9915ce4c484890e0618442d885cf0b9a12e42b98636931316cc25885ce930f0d341a488af155e1f0a1f7c3b507dd01ee00c879516821daa03cc07900f621da20cceb3055d0f5604c8d4d0df501ee03d84188393099460c40e587aa374203dc07910ea07240ef807901ca115c03385eb1b06194c03d83969307115c52c439790de21c44358e9310c501ee22b80430a4e2c2c1cb835f00f5194e6c18d571a8610dc0a684c9073f0e7c2478d26884f18cc3098de314110f5629186008393194c213407b87aa018404081c900f525e62a68c6c92ef15341f18a6692cb213c6ab884692b729ac27949358972134a137c33f09b208ec13748d781560d6c46b89830821172604c85c891bf0cfc03a84d891af02ac697485d84ca1e966c48ad28df7026468143d3928a1d7461e43d187a60f442e8438b85de0e2a329c1df00f2217c43480e50ca620fc3d28e5102e201fc2f588710df6099442e46fb89060cf435689a11a0e323437d465381ca077c03c885f10d2194c41188df033a235c4fc886291c715ac61848df90d2117c431819d11af19bc45bc54d04ca27f45e4465381ca077c03c88690bd621c445b87e109063e5c4358d570ca6218a45bc07903be039445b85eb10e221a442f874b02d207940b8807f0b6a0a4c46b886b197a308246bc2930b6a2194430877f1aae16bc431851d07c621bc2b58c2b00d21d8465c85450a96280c31e879b16f122de434885f089621ac25a83f31ea61f847728f7290bb28ac41147a585d2393a0efc07910da01e40ef885e89ab146c1e141eb896a37c20efc42700f2200c42e80e503d601e40ef84d502e201fc63e886a89ab20fc059843a82170b5408582da83bf21740f580e503be01e443584b50f4a29643f088b70d5e) (q (ReplayFast.packedGroup 6 0x2ef470584e1131a293c107466990aa3c044238efb0cf22b4a321c85503963c0442488450ef60cfc3f186ad0d5e1ad442389a1127e1c441cd84d909a60f741f083e9096a1ba4142884f10a6342c2cf844706de2d6c204462980f6215a307c2af0f9e3b042f58175034e1f4c5da87b9198a2e642a687c51596183a0cdc07903361f4c2f5857380f21f5218ac3010c520ac20cdc07900f61eec3e7857303f2066c24187b506020c544e38ec0862b01e403d87bb0f9e15cc0fc819b0906255c3da41f9860e0c343de817105760ba415781750e99066e03d857300f21f3c3dd876b0f861f1c0cd808f062a1edc31487b503f212c425c84b50f9a355c3e28ad30e121c5438589a1128224fc19f8ad7082209b41a8873e8c530c045008ec0862b066c047807b0ae601e43dd82690c521f3418a87c50c860abc5ff82e90fa23e040b8464384d201e45ff87d1159615345fc87b88c530fcc43d86eb0815183e5ff87d0833701ec2b980790f9e1eec0cd87b7087605c415882ff0f7231f445b8d710f99066e3b587c305620c0417f82e903361ed43dc81710d5a1abc35a8d070a9a16d44d086850e2224bc12f8284862b09a4245895483370bfc707833880f701ec4538315033601ec0cb880710be0c1c5c245738b02180a2a7c55f18a50c5618a807b0a9d0c560cd830700f60c544038b8510bd0c5603c807b0f82226c44f8a970d32251c34d8aa70ae6120c3f2847b08f2066c05287871126225c5f2860f10f20c4c18a83630c6515ce03d889f00f2226c3e080a5139e22943858a970d361bbc5b086ed1139066e03d819b0a9f38ac3214475882213640718073195a0dfc1f6803b053f18a4371419b80f201ec44f85730f82226c3218197100e066c43c8b8b0d262684334419b900e153c05287871126225c505864b0e161d8423a86f10d3a2f2c2d082951502217c2e684b9053e15bc40381950335153e241854f0fc91d5e142803b0b62181c31146ed89b22e5c1f18bd48c8701ec452457380f6226c4528e2b0c86201c44f80790f8202944528a970d361c4434989a10dde11d424187e50ae619a62da829f10bd190e44f80790f82029454b869b0e221a4c4d086ef08ea120c3f2848108f231d434c8947154e1e1c4498be5050a16d443c860f85de30b22b9c8790a9f07944eb447598ea1e1c449840b0b3e173c2e684b90ade1bb2207c35b0ebd0a7e52b85cd17f622742b1829111410a162e6840f0b9d01ee03d88fd00f60a7c489423194e60a14118429f933601ec14f807912ea0c1c43a84751aea207223ac31111d61eb405284750ff6120c50586af0c96219c4c88b4088eb0294627883b060e2fb47638170856f00ac071429f80f21f5a0cdcbe51b6906262c0860080f7266c03d8e3d00f601e43e5899b03120a7c0b885b5061a319435689a10b9a158c0cd82b70fdd066e1868c650d5a26846428303033620ba14fc2ed05de0a7c41787ef060e3cb404e898710d1062603d8079133606243f78475056e05c223ac7ef0f960a7c1838757105e38d4459429f8fde027419d86af126e0aac0cb881110d20cec35789370d5a26844dd829f05490ff637486948313266c0c483fd060e0c34397817087fb01ec47a899b07fa05c42da8c650d5a26846118c850b9a23cc47b856318c22044148886887fb062403d8f1a873b1ad438886ad13420ebc2b984d2871716cc27884ed0a962dba0c4c07b11ea01e43e5899b105e38d479686b50e220624183830d06220c3c434817114e20b5c16a8107071620440f28e9f057a083c705853f1aae1704461847915a50e2e0f68f2d0d5e1a1408788d30f2a063c627839d0f22086405085430f06170403684a513b2082c667418980f620bc79686ad134238d44cd818902e216d460c85cd0ac6066e43488f51e5a1ab44d08c2311e623dc1488f6b1021062603d8869058a01e403d87cb11ea266c538819b10223a7c4ec806d105e3cb435689a11c6a25c40c48aa5111206fc14fc5a117f623da0c4c82f1e5a1abc49b86ad1342234c45787950126062414f8a8109720e2a0c4c9a1105e38d42c088d3115e1e541518181031219a4306860f11ee15ac5fd8a8d0b660ff42a783e106d9066e41788f51e5a1abc49b86851c6a234c4578795031e22b42b3856f17a2296c6dc8295096211d203dc99b00f201ec3e786431c921e741768887061a066a3cec83304ca1e740b882ef0fe622ce0ce8ef28f3b2e2c18689390d6224aa321c07b13362f7403c807b0f9e266c3218307061a21b40b882d705aa03d40f6898b0e5e1fcc052879d1166236c0f7864b13a107be052865d126e282c0898bcb152e11e423f8487001e168414a82970b8218342a181ee93170c340b8830710da20ae16a882b0a820b523b7cbcb1db62a5a321c07900f61f3c4cd819b867621b435686af134224dc5e58a970b422fec48689bb032e205206bc557040e08a203dc99b00f2066c0528bed02e227fc18880d705da0bbc4c58a0d0d5e192c385834100f603740718ca500e23134321876f11312836052893714162a5c241819d0fb9262e1888307014a262c357864b0e161694796807b01ba329462687dd1323190c3b7498b814a282c24187e10fba3cb44c3c6b10c6b19344e840d793fe0c44183899b03362fb40b880a500f2035c31a87eb14161abc325870b068201ec4c847eb8906) (ReplayFast.packedGroup 6 0x150c1fe8a010e2639443178e31057d0ff623c85c10a8602fc1e8833310c2200c1fe85470fc621bc062886309be21aa199c97f055d083635a8711075a0832039c06f028601cc183830d02e20b541998237855e39cc499407380de066c0a18073046e129c21982b1011e10e429b84bb940238fa21ccbe504ce2a82219c5b504da0cfc35686b1134219346118c850b9e12b44b780e301ba2f9401980bf0866202c40b84391025129e0b885eb0a1611e42e0854304da0fa46a542378336050c037807308f6120425384bb0aee08dc33745778b6a0cec35686af0d62268449f864d07a232342e68c8b0ab3159c64e44bb82e217ac25d850b8d0e1faa25dc171090612ec24188231dca1f8225dc465097613ee134833f0d6219345708afd01b912ee3ed8b250ffd129e4b7814288eb1ac435a864d0e2212ec071447384da0fa456e4351869200341348da306a200ea219ca010e522ecc3a08447086511965008a2b0ef108de73989c880eb16d46e484b10d1233ac142407380e625bc1d6823700ea01c458843ad897224d46e4870b047724fc58242378dfa25bc19d820d89b20e6c35686af0d62268449f864d041501ce19f86ad0d5e1ac435a89a1127e1934388893509b20834039896f01c5083626c839b12de082e65883d101c610445828cad069208ea08acf5f103501be11b830d060e050c0378479090637643fc8e530b82041c27d406f80de066c3d48237061e0c441868307028621cc6ec8e5301ea3d7c40d825d022a01b410587f9013e0eaa105c2d50f5629c4083860300d615641058e02822b0b5472980f5022a0eac3fc81070c061564701820d13dd0eae1a089dd022d045647386331172371c0b489ee80df08dc186806f08f2120c6ec8839133a1fe2037c19b0f5208dc1878311061a0c1c0a188e71bb220e45b38e5316ee03d42398ccb094e1fe41d5809f0c061604515881b075a04545f2864b0c9a1974386806e822b18ec31886e30c560fb408a89e6875b027c47381451565045631086630136014c08a4237875a1fe4241819b013e1ea445c88e7046e0cec35686af0d621ad44d0865d127e1934388811b08222c14071839b126a13641dc804b04770dfc1428618846f180c1d687f90906066c04f87a911ce160411b87690ec21d9c4a08621127e1c4419f80e3082224d426c88df001a32b41bf83ed08ea1b7c12b8630846f16041d687f90906066c04f87a91172239c11b86af0d621ad449f864d0e221044071839b126a13640398cad08c908de1d687f90906066c04f8143067e08dc38a870b0c4224fc50180e308222a245828dc906b212c42e685810f5222e459a85770a6a13b211bc7f918ca0cfc241809f0f52239c1cd89a50a1624d426c88df095a241c3c883df076632b446686e70de22584310866301ba045405f808b020229a432b865912321b0c31b8369047608da3c8c48309b2237c49a839b107216043d488b911ce186462186299456206a232c37f0c310eb630181431ebe0eb205dc0bb1ed1101e1a484f2875b206c37e819b0f52050c19d86ad0d5e1ac44a0869f1342280c3268465075a11e4240862917ca101c4ad46299172160431484ad0b822ddc2a98839017611dc6ec80f50b6a0b3c2e681f5047e2f9a314cca509ae173c1f685b11f5e1b821d6c19b02860cec4a086ad13421ac4326846511720e6c65287a90b0224d426c862904ce0eb430c462983360cec35884d9126a050c4a086ad13421934570846511720e6c65287a90b020eb46648618875b0eb41d889d28c330fb437086df0d7e18c42d88cf088cb01e41bb80371566119407080bf0c32134c20184071279186625684b5086a241a0a1c19b00f621440a186290c3219a4183830d107e05c417782ed0bd60af43ef882110aa02fc04f826516360372334c8010f221f7c33488550dfa1bb2334c483013e160419d86af0d621ad432e893f0c9a1c4408d866908211e4640082ef048a05c42da85eb10aa09947968c190d5a20fc42989a10b9a27f470946198c5201ec0a1880110a2066c03c85eb10aa1864183830d107e05c415e82d71c1610744b283e30f0627b43ef4783883a259439788b710411bb6241850b15a6259230cc07b10a2050c40086290bd61ba423c85c10a86186419d46e990aa1bf4369c4d315a619e625a89648cd3004423a446f867e09b42374143833601ec42888490ef6072c31481430bd63c0442a834115921ab435786b10d6a268432e864d0e22190c17787df013e120c5f2850b01ba083c08b8935189a022c3a14643908e05c470985b5061a111c77b8b890b9d051604f864b0c9a197449f86b1023610441a0833b19f233b400883b904ba34d20a1c6290336072c03d885100f2050c3ef809f090617ac78088550cd2083c183830d107e05c416b81491e22213c22386d305ae214c7e68acb028a150c54a420f80f6190c42841438c52066c0e5807b10a22124422877b0bd63c0442a820f08f2120423d8679060e0c34188830f107e05c439785c10a8614fc16a81ed05160b0c05f8be91806050c39d467990aa072c78088490ef60cfc3f186ad0d62211c37989a115c20ff44298d0b0cf2074c0d785150ac6367426785d08cf30d941b785d3109d083e03c807b10a2066c0e586290bd619a442a8f010c860c1c186883f02e228f439782d5029220842a68acb10a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eec0608143028a17ac42a8849108a1dec000807502e216d4065847b090203fc35686b1134219343218ce7050903fe2da8801109221143bd833f15ae09b414287690ece1d9431087110dfe0374071800b01fe12e4062888b12c903fe4de8da312fa151476f40cb875a049a03ac001024a170c19a83ff00f620840a180790f7621640a280c10cd217ac42a81830fbe2124422877b079607d423c847b090217042a185571872041c19d86ad0d5e1ac435989a1127e193437f8cd301c61034005835502ce1d5a000c1250b860cd41ff807b1042050c03c87bb10b2051406085eb10aa060c42488450ef6023c04a80a3025e05c42da807508f61204201800119fa1abc385876108dd01d623980cb0d5a1abc35a89a1127e1c4403a40cb8b6a372425884b908e6025456b86330caa371c07f829902da0b4c35186a10e221d84065412f824a170c19a83ff00f6050c03c87bb10b2051406086690bd621540c187df0796064423c85c10aae04bc61c41918b860cd41ff807b024a21640a18079028a030440085eb0dd1060e4008849108a1dec04f84830dda0eb4385823b024d030619a85c300f20ffc03d8143024a21640a287bb03061f7c06081930489030609285c3066a0ffc03d885900f21eec0a1814503962124422877b0bd62154780833f0d5a1ac4359820f1342193437f847908f6120415b85c10a86061c63981671836151c30a809501822a8a0c1c09f09060cec21c820c828b1eec0a2883f060e39ac4004145861a2104188830f109221143bd820505de0bb43ef8821013e120c0a2819104ba060c1d58be501ba022c4ac8018840b064c183830d1082208453a877c824b082c0928205124a142c180829b0ff1081609285c3066a15ca093c473041a2b5c3188623067e372425881270e121c5438589a10c4224fc2e680e306a21042093c473041a2b5c569868908de1da4310896301c5018e093849300c628dc102822e824b050c0c082af02860604105821502e2049419a85c300f20c541ef83fd07fe0db21efc81d10ea0acc047874f0676284435880bf0c9a037218ac7d70f6e0c543da833b18fa120c35a87cd0e22355c2f587970f89049610a812507bd0db6180816106d9142e5d38142824b082c0a18181066a170c03c83ff055e0acc047833b0872083423c8ec5024a05821efc3350b8601e43eb8c0b02850856105814303020cd42e1807912d20abc3eb82e705361fea105c3350b8601e40a1820b061a37640c089691249082e186830702e2060415982af011e0ba417282e70fae21d441d87fb057a120c05f80dd0c96193432e86b1023608541a041438b860cd41ff806f0416207403c81430fae15dc0b885b5061a0cec35686b10d6a268432687111f3e30f4646839b0a16233c1ef84810b9a158c2e788eb11761eb443a8291123615c459a8611006619146be43df861a16d419d86ad134217342b186b50e22173c45d87ad09b23a2c1ef8b3512360a4443a45778b860cd41ff806f0416207403c807b10b21f5c30c87fb0aee0a6a30cc2e71ce915de2e1833507fe01bc105881d060e09ba105c5c3066a01e41ff806f028601ec42c87d7041605c41fe87fb0aee17fc41d45778aee170c19a8b9d04ba1ab43588875134219345708f9f186e142c01b88ce8bff0bf45e0420b8b860cd41ff806f028601ec42c80790fae15dc10584830ff60b9c2ff82b1011e1d3c02b883b04ba2a8c05f82bf10e9082e2e1833507fe01ec037814310b201e43eb85770dfa082a245cb63055d082e2e1833507fe01ec037814310b201e43eb8577073624d426c84d3096a242428588cf091620ec14d825d0ff60cfc173896f0415122e17282b10916023c3258ab28aef0c1c186888f10ea0af415d80bf0bfe1fec04f848301ba346c2bb45ff85ce318a2bbc30710ea0af405f85c3066a134c25a89090a16233c01b80e10916192a00cc0191d9915660d387328a17111c59144df861a367c6ec42b781460ada105c6b10c9a1abc49f86ad134210e4105426f9aea21d20bcccf30ff5050e03785fe819724d4137406f80f2050c03780cb02f2043c0b084a7066621b425dca2b137617ac419890d121e099460c833702e21abc1748a03055e15345bd44a7860e0c34436846582e2066e174819a8667043c199823781720ac20cdc23705a905e603781430fe60c0415781790ea1032e488806f8286066c03c806f06020ba40b080cb02e20ff41b6443381720aca1fec483013e0c340fa436d86021f84174817119560c0419985eb13761fdc0e487f486670ba42df808c8197050c037819b06021fe4446829a80e71194647406f80de066c0a1807301960c1c1868171059f0b5411b8ed88197032c14dc09f090607d619d84750419032e19981710b6a0cec35686af0d621ad434f89a1127e193438883d1191a308c1cd836d05620abc04780dd017e19dc15f82cd059e05d42d1829b03ea1c4c205864701950db6337833b0d6a1c441cd86b10c9a16d435689a10b9a32341e886af127e322c344896f0ab210e47288802866710ec1b6866f0976023c29b825d067e1ac432680dd017e0cca1b6c43b011e099419f86b10c9a037405f83fd08e60fa421c84790b82150c1b6856b086628043d18b430e9510ce199880287fb023c358864d01ba02fc35a87110d120e6c65886ad13420f4410684790b82) (ReplayFast.packedGroup 6 0x141401c81a90d5a1abc4d089371bb232141028b7310ad06a6092833a80eb01d44ef40398a0a04940838dd9103609a419c86af126e2dcc2828dd90b6a0494122840f000213342b9810710ae06a401c85768d430fcc35046c384c203fa351c5ab12911a862cd8ce08d0f3294391467987a21cfa33bc5eb190512761a4849c81770bbc05d4315804a0c52253c4a7122919a60628ba88cb30ba47af46538b4e1e7a323c2ef0eed01ce6558072810f169c04345898882194a0a5c5ab0b11011e0a5804680c70c0c03145d385de1cba1eac29707a9049e2fb812684e316a42e94003800609c2322c5ab1b750f2e18183ca81af0bb406b41438b56050a321c2f31da518de17a8a00878f0f1c1b046238b420a92282c573024a103c28281070c4518be01e81e08c570ba461a46238c463d7c42b80a90c3214b2311c2e905da215c41c80a90c3324ac35789371ad5163e2a58d628aef20e45cd88568a0b15cc0838505103620e413483390d5e24dc5cd8857015228fa282c1070a0a30ec4b44505820e206c42b80a91cc5103e08387d487d7081c085409981320ec614b82a4841316342c883b107d50046008805280430084069806a824b0c341838573020e1f546ec8873024a215c104881b15ce246420787f90f9204fc41c440f820e206c183830d1bb221cc57389190ad62ac44838573024a215c3d488b9061e02a420786ad0d5e258449b893f0a09103e083830d1bb221cc0928857060e2ac448385a5020e1ea44738c4d01520fcc45c8311061e103c2d08785090e2cb2207c7a911ce0fcc45c840f0de21a74213440f81521ea445c840d093a1a4c2078972893b282414282a484471a743318a09054a044c007875e8413041c3ea830d1bb2049442b88e70f5222e43d58307000215dc3fc849d147a0bbc08182d503da0824035806d189a2aec3578937171a023c0558b39044620e22bbc107061a376409288570152298c55d45598b3e1562092c307111a04941574573820e24922accca10f09151e04f80dc8a170a54285452d90721dc44f7450587e60a941558295052e13fc0da8c9f08191236136833e840b00040d4820487fb2e0c5a44215830e371a083c0010bda041a0c8c09f1545041e1fe810682f31d745c541079242085408381710322000428280d910b22e2c34989a1190a1232083c2150322000408380d910b205e4246c91b025e21d20bcc191000204fc41d80a5099a29244678b09091a16bc1be81788a1716946da4107832200043eb885908ba370448d856b027e20ec0838cf30ff602a4594876917f6168444441078322000422e8dc112360c1c43a8f3313f20af415d8909119e02fc0d78106842b24840c88001042a064400085c30a1634f40b84215842a170c285c91b024e21d210acd4114920852282c505032200043eb845d1b82246a282c191000229240c88001119e16d43eb830d076624247998874842b233c2b58215107512ee3ed87ff1e46099477943b397f6267c577429f906e3e0441a403983260974186854d173a1abc35886b30d0a2b8437f825f043e076c2c9804d076600e414f83ea89370bb4414446f95be116e54f8c6486db09a41b64191800217b40c8440392822aea0c8c19107fb17dc00043df973e278454b416b82d633621d6c355188e35621d5c92104d23144467803706db21ec3268ae1186d08de183887519b60aea0c8c001046e13dc0c8887485373b3c66a4285802a1d7a11bc875103a246c490828504d230640b8823710b2029414d423781b20ffc07f883b018217fc11b43339b3e1fea142c81d050a39cc00087d710b2248448d845d032e09a42b58f0702e20b4c61389091d72233c0fa8327057606bc18ac4ff165e36c2169c08f0537065c155869312722584358849b16e10a1640e8921123609a460c80ff02e220ec0608bc0848b09a460b423b981e3d7a117caf713dd0856106854d1afd083e01e80f2841b09946c0420b8b5e17dc29642059d962464464845d13f107d622d898101da03cc0668f38835300040d48eab08ba370460f41a98002064440d8925173620e40c9825d13d506462f68ecb1235060e1a584fc82870fcc78a412f837e37042228bb4824f14746e08efd131d04964f7817705a9041e1b38b4f1ac2141207fc1930a9a2b2a065cf63103503061748dfe8147208c519874a80eb01d404ac1a91cb101d62ac87fe80df03ac41c4001800201bc2e1833507fe01ec4288913012a205403a886d0976244203ac30d00ea221a04ac001066a170c03c83ff00f6214403781cb12260c043f98161066501be19a85c300020ffc03d8851174e01ba03ac2e9122501be2e1833507fe000403789128003170c19a83ff00f6049442b83350b8601e41ff807b024a1eec42488450ef621640a181450182200433485eb10aa0cec35686b10d6a2684326871107361a24369847914d60004071800b00ea00cc33c8dd680eb0a142a385b10972181c44586230075000619a85c300f20ffc03d81250f76028c04a814310b2051406088010bd62154000833b0d6a1c4436986b30dfe099442488450ef6032c1f4858f0ace01d2065c3350b8601e41ff807b024a1eec0518095028621640a280c1100217ac42a800106761ab435a87110da61a241cd89a1109221143bd82850b6201d660d818b0c29000609285c3066a0ffc03d807910b2)) (q (ReplayFast.packedGroup 6 0x16047808801009621442e2833f1a16211c35786b10d6603fc35a404b80e6215c2f68074804300341868dd8801b01cc2e1800d004a169c1128857107e214c6068039001a0094039807510ae17b442885a710a6170c11285810b8a2ffc423400d804200340398039020e215c3fc80a50f92186441c4021801a01d4039803901b216042e18307004200942d3822510ae1f7c42982ef05ae17b40a48851028a1e0c2e28bbd108d0086183800d00ea01cc01c810710ae1fe405282ef05aa07b401087c9107206742a683c9055500861328ca2801f04cc0458018801b008401c809f00e605ac0128107001a1ab435789a1126e0a942d0800f17f63aaa007c073004205ac01c809f001a1abc49b82a5052a168404c8a970cba2504012810711ce22e43d48075058a0c1c025883905da0b5416b81ed01ea044c08b800f090e11fc30a86dd0ace151431c404b8622026404f876f0cae31340258113023611fc080400d801a0cea0b5c857020e169c0b5400d804201cc00680250b4e215c0b5c83f1376214a006cad70682041c3d488e7007201cc42b88b900ea0c1c132883905da0b5c07a82d503da07bc325826d189a00e404f82230ed21bc4188863b0e0e18cc316862704ca0004266855901c6037400683f10032172c2e483d508fe0d42006c09f07e627cc650849d001a014c18f4021804201cc03a803904121abc49f81f9007201cc42b881b14f60f7a010c20900e601d401c86af126e24fc0fc816b060e00e4039809f01b2215c3d488b911ce206c4398187171a198462682d7057a01b40108e0a841301cc2c08209020e0094780834084132aec40d416b807201cc04f807505da05ac357893f030e07e6083859b004a30440ccc5ed10a1061e42b8f6f103505ae55d8ce90681021e16a854102fe139a039c07310e6021c03a8039020e166c2d488031ca2390c2f6886302d621b2039c03900e601d4043881b01b20ffc11d8518826f0c047af40c7861a19646ec4073810e01d401c85810b86041c2cd85a70b52028c2f680c7026e043c1808073055e06040c38bff0332070628e81bf1b8210bc4c74199902a22dc4054187902e28043d14137826e2ffc4dd880b102a1f6c0b5c3e313ea304209bc817121a1fd45158d57090620d442e88c8818f2a3c40940a3860e0c342324087810e00e413485c3014600042d38b4511ca21843bf886510e621b406387e3067e218c35786b10d661ad428d80ff888e0dbc49f8a030c9a2b8437f8711056e1a241cd8c730d7e19ac07f84eb1a6213c207fc34f072a0e3c01383dd194e05aa063c075010e028c000886d018e1f841808307059e01fa063c0390b3609a404f8c111abe1bc42e389428147021c03a85ed10e5021e04380a311a9021e0cc80a304d224640438c191bb1021e05189190f5604dc00081c1083a031c194832700d601b447388b90f52133413480ff1e9a15ac01c8269030e0cfc35686b3010e1bfc1b486b9041107060518919026e09a448381c101fe3d320e0c03904d2027c19f8aa30d2a1ab42118086818f031c03a4137826e06660518c6a830f027c1aa8adf075a192c0c38199127e280c4a7840c8353382c4c68a19058504de1868dd900ea0c1c063c0a304d20ba448c80ff107229d413b40a3807209a403a81070b3a16642cd85a70b52031c6ec830d0352028c2f68bff026e231c19f86ad0d5e1ad434f893f0e2230441cd87e906020ac4166808f15a22a8a09bc0750072031c6ec830d026d028e2e1803900ea041c2d380c71bb20c3405181a984d20cfc3578a0315161aaa063c96908760604047819b060e13ea03ac57300ea009442c407590ea15cc2d38eab0b02170c19a80c700ea049c40e40c78ae601d40638dd9061a34b45ff88cf026f00e401b836c818f170c01c8075018e160419a83ab0c01031e03a85c3007215cc0518bff04d20c1c15e82bb017e06bc0e180c705ce0ac404789950e61031e01c857300ea170c0518bff060e0af405f82bb035e1fec134809f132a233a051c0d9180a3d5a03acf410ae500e62e18039004a169c09b807510ae20fc429850f044901d60e081370072170c03a8b4511ca21cc22585ed1b822ffc436880310c63b740514075826e00e42d385c3043200e409b85c3038216a42d380c71bb20c3403a82690351070643a80390b8607e209bc0390b861ef458087d50a0a00e43de80250f761f542e187d70bda1f3c0e0840f026d081648c8f9510e501d606381a904ca01d441a82350ffd06a62f68335179e08140d480d108962ac42d784371e8e3c9410e41a99206240416d8bad035114164dd87b6881f0cd413482db0f6a0c0415782b10302183a16dc4830f49093e4d98ad2846b093c6e0421d846a03c210cc52b1f2a2462102cf590a1e1fd20fccecb1e89049e093860083831f540fc87ba8353241c4fb88c4826f2c046bc87d517fe1f12092c08f03810466174804b024a023c15a818104be08642a181ed0b820b6c23c80f50231049608d811308f203d42e082db0a86087201cc039020e21ca01cc125081e00e410281a90d5a1abc34f89a1126e141404c81071bb21ea445c85b50526259c4a285cf05960b34055816d026d14162b981070ff22f3c42b4205881e00e40928573020e0812122c2ef05da1f72102c7f9179e215c3e48839039a24aa09bc137172500e62078125020e) (ReplayFast.packedGroup 6 0x2b622085c3066a049c2d785f7124202b440e8dc11662246c6a1874f0ad612b426d81a5155a104c18383c706c217441e287690eca250437f833d041a094441d817f045502b646781cb006e082c13487af15c62aec0c086b10566193404780db1c5e0012025c8750096207400180d91c95012e43a88590342244c46789090b8615ec025407584ba2b8a025c003006e02b4183833b1a2a1ab405f8461009601d2056c4b5000600dc15e8773057602fc02581af015a03820d0c1cb005e000c06c844f041630143a7418795ee00120a4c26915aa2e52099c4d71ab60e12093c44100723d841b940ff8aba08c2025c00301b206040c9804b106a30143bc40ad93e2193a03ac2bd057e0c1c0d7833b12ba075a01cc4411d2900be01c8025005d00e601c8075000603642e18335005e169c0568463026623dc43480ff024d04ce2d3800d123621d449080ff852215e42ca403980ea00e4017885911fa166c001881d10ea233c489803706aa310c3fd86770bfe376441d82e704ba310449e40ad8b5e370447b800d034101d62fb80388097000c15782b305ca023c6ec845b01c500e6490800d11f900be08388fc803f170c7ae800d0689000e2e18335003e00bc42b87d5004a01e4001891f0be2012a001c0ad005e007c01c8a7b1036000c4394039815a00bc3ea801f10ae00942e1833500f200e42288a7b033a206c41c804b092a37bc78f8dd9061a21cc6ec85b5119a01d40a48906815b00bc439802f0faa00e400f8857004a170c19a807908a21eac05680ff008627bc09981870006247a0c3c52504f2290a001c02f0faa010c01c801f10ae00942e1833500f211444f781bb0266000c41c816b8f5604fc0aaca91123104ce0aa8dea81ff012c01787d5003e170c19a813301fe247a099c857004a17c403c40ff809602b407f802f0faa00e403a8907119a04cc6ec85b502930ecc7554133805e02b400f88570faa27bc3b88839027e2f8207fc02f0faa007c42b80250b860cd403c8307061a37642f88ae7123e246409f852c815b012c017801f10ae00942e183350faa01e42f8891f005e206c00f8857007200942e183350faa01e4025849508a2100c3908c1480eb37b40688b4306e5012e0178924807300bc47d800d123e007c42b80250b860cd43ea804b00f100be00f8075007204cc01285c3066a01e401785ed10ea00942e1833500f217dc0338a491e6617b4467890912362484577813f0e4e20ec3b18c851bb21dc43a7402f803e01d401c813301fe00bc19a80250b86341403c402f804a170c19a807907fe17b42fb88eb11761eb440e891b12422c4c62882371212233c13481970672100c35786b10ed224dc57082a305562c640e98295052e2a044d3802f006a090405684bf084d03fe00f8075007204cc0a48803066a00942e1807901fe065c6f38874829313dc01285c3066a01e407f8e730bda17dc105881d1242065c134856b1e0e0c5444781af05a60aec19381f48267170c19a813300f217b442c41338b86169c1128853162620fa01cc0750072009408385c3066a01e42f688fc8073007c01c884c81ff112c22e822500f101d600f87d7026601d43db87bb004a041c3e585c313f216bc6e085ed0f8a148c3e887cf0b1203fc3e941338f76009408387cb088201d43db87bd15ee1d3203ac7bb00ea1f5c5dc81cb170205243e78025020e1f2c3e387c30ed61f4409984a30f6a39b4390872d0e8a30cc27883b70d0209a42b58e19135a3cdc0d88097014e1812099c025020e04cc3e54149804a041c3e584950267072c5c0871c80eb1eec03a87d30bd61f5a03ac1cb1702009408387cb08821f3422787cf07a61efc25a84530f8a1f5c7c882690f8e1f0c3b583070f7a0aec15e81af1c1636c451e867315c21ed449b86b11a3d008e0c9854d144a2e7200fc01f10e6008c00f85c3066a01d4099814900f22d1403388028293115c05985ed103a105c40784dd01e504ce0118075003e170c19a81cb1a0a077c472887f10e901d601c801f10d1008e3de801f8072170c19a80750266008c47d881b01f2110c228852b003d008e099807500720cd4011845701f216ec40e40238b86204447e82350bda23dc2d38022826701d401c85c30f961f543db8da90f8a1f5c2f585ed0fa626ec3e785890fa203fe74987cc80eb0a7401c85c3066a072c03a80ff11f624940598577056210ec4468dd90b6a04cc48c81491f2a14ac4da80788293170c22184510a56077a099c25d0b860cd42d3807912f204be2f8891e81ff01d40e580390b860cd407f812f0bda077c099814588ae16ea099c8f70a1e3d72097c03900ea03fc47e891b016626c422b84d481ff170c19a85a700f217dc2f688fd124202cc1598b070d8620ea03ac7d50fae2eec3408e7304d230640a387be803b007400d85028073170c03a85a700721f54102852a807301d42d485a7001a170c09780390bd603fa097c0750b52169c00685c3007203fc5d185170b5e32dc3eb40ff8fa62414287891680eb041c006891f0002012e2f8892480731ef44398b4511ca21c42258d128043242406887d6801b0084006858b007100860108073007203642e18857020e169c2d4822510a620fc025812f037e259428e829110a20f8c2b18d9d04a209944f481e2809701cc42b81070b4e214c2e182250ef6212442280210072))) (q (q (ReplayFast.packedGroup 6 0x170c0cc80db11961e644648863088200e428485ae81b7110401b833b1b421ac405f8b7501b5066616d832711f211bc3fb83010689051e0a38315088208740cc8037029209e442a414984d20cfc35a8711045605244458365034108ae1158850862b0b6c1938314828f0ba41a284411d4e051a1a2c2db064e23e408383550b360ac449e808f0c422aca193c037001a09a43ca88af11ea0cfc1f18bc30d662b6c7c88d9d06a613a437f84b90962059c6d1431f8bda00ba18ac8dd10a90b6e461800d11950a1e4828c7f121d088e1cb886c824701d401780030b86048c6ec8287044a041c111880b108e2314461819707a6231c2278de685a7317463242cf8b8601ec42642238bd60a1c2f6829b0446204c40a82c587c612d4412429b90aa3c240c24223806e088c134867519a10a2e7c9884e850f0a1c46285ed18fe231a143c5eb0bda0a1c4098819102a12d44258c3c850f17b401b85b5050e0cfc35686b1134219345708c3718410a1e1348fa31dfd09de79f810711e908ee2e18f5b020e230a11bc25d15b21e3a0f9c01f020e23e2091c5eb0245066642387e9032e0382091c199024617b42e1822507fe07cc4058847117e22ac3c688c51196231c1348197096a0cfc7798adb00620e720f9c5c303e620644828855121e00dc25a827914b621c425182ef14e220dc2e084cb09f107ce2e1822503e6203440488011026205425a83e30e1e222c333802d0e121c5438586f3134225045018a570ba20cfc246859f046316142768429031a2562111c84f10a212d47c841f384d20cfc35a87110456213c74d885082470ba42f680d90246200c431886b10da12d47c8866e8333170c19a8199044a041c118419981b2170c0cc81ef91ca041c434419985d2048e1578e73138a2ed203ac02f00060c3403a8dd8815b027462740758b8601d40568123024e17b42c4412380ea02b418380d90246066443189bb0bd60af446488cb1c1604fc24d82d683330c1c03a81f301b2066411d866f03ca1d2a0ccc30700ea02b409185c3044a0c3c18885ed0bd606644828e4910e226ec0f78916833317b42f5819901b20864111886510c21dfc435886d096a0a6a111c5eb0bda26ec15e8e0b05ae0bb403bc0771065086613288b283331fc43f087f31376186a091c83f0bd62b9c091819883e7170c056823680eb01d405681f31016211c0128197020e230c22085eb11960874134822283e701d40568307024e11042e185eb043a07cc10c8276843b3a9c2518dfb05de00142e0821d082509de13b8037045609e62f58f09130a1fda13bc5ed10061ffc01c82ed14ea0dcc2888b4d058508ae13480371b6d08662208ea70422086425182ef000a170420985eb043b13944424219833a086429b825d1de6226210cc19d04ca3bcc10e87da83e720fc40080370bd621547808abb0d62193457081f2824f170c19a8127004a08aa093c84d001a1012056c0a30da901d61878311060e03642e18219044a041c03a80ad1016211c4618863032e08ec2f587e9119609a477940ad8b86089406c827704f202b432385ed047621b44018c9110d502b6143828b096a049c056880d10121f6c2f588190537222c38a89410d3a169421340ad815a369c44c428b902602b43f84287851602b4143423b8ba608ea145c5ed10290a1e2f687f284f3170c11bc225046d09de06c883f100218ac01b85eb05ae21547808e0b15762f5c161407580ea200c10e886280eb08442e18219044a041c18380d900ea202c42388c304ba065c11d82239de61fa203ac0d9060e084410c85c3044a088c11b823b061e0c4413b84b5024e09e40ce807510121f6c04e8ef3130a0aac131869b0d321c444a384d70d0e0dfc2a484f280eb00dc03a4279843a200213bc5ed043a205211dc4a305de28f42e082d51c1614fc14582c2846f041c2e1833504632134115c5ed00f5088e409821d806e07e210cc5c30146200c431886b0bda17ac2538c9110e1082e4cc847684130b94143402f805e2492102c0d9045d07e60c9807483eb0f1c20d41ef86ce12d418382bb057a06bc05f8dbf0859061e739818681ff00dc07f41df813a2b3a0d0c4ad1a850656012807a81ff02744c2865101c606540d040e5801a21c2025c84d044a041a017c003005e03fc40e804b01ca21d20d6c08f0785039606c85c3066a0394725404b81fe2074025802f000606b40cf818d03de376440e85b5061a113c3d688bb11d637040ef85f712361da449089410d3a30642468c9b1dcd07be025802f01fe20740d6819d1076000c0f78cf30ff60274594833b0ed21abc0ef89370c4507be0d6819d1076067c3d688bb11d61ebc001830706220c3c26f88750ff626ec04e891b0bee0aec49081af1c321cb44a0869d0a160a920d6c003035a376418685b5128a1a4c4d081df889e37042fb891b17f624820d6c875089e37042fb891b124204fc41d8cf30ff6027407082ab060e1a4c15d8961035e386207fc04b119e000c0cb8037030a26146ec88750ff6065c3d780ff060e2b6c12e84c281ff065c14e8ae31e061fec0e587af15c6097441d805705d62da407f829a834b1ffc6cf87da834319343af86b110cd049e65889d51f9103fe0d680fe81c30274518833a815b00dc0cb89848097000c06c802f009621640568883178a0dca06dc0370c9a1b2c5598eb70705) (ReplayFast.packedGroup 6 0x1c4404d892d075e17ac42a854d18e62dbc277407781fe00bc001881510a2065c2f58e491dfe3c1c7798dd905de1fca02cc00f00f6114c07f802f05d20bfc2d780a31bb2148428d828700b201dc63f890c80f703fc01781990382012e2e18335044a01ec02541c1805e068407f85c305d207046ec88e518fe041c479404b8b86012a0e0c02f0342000c06c80ff066a0ba418080a31bb2058419d8c7f1d8a1abc47987f108f224fc083809f12a506862e182768333066440841339cda00c438a863b09ae0ebc7d64125896a313c67f808f0d6a1c447a540ff8b86003c01780ff08a60cd459140ff805e003c2e183350c0214842d7800f088e036e2e188fd0af6041a017c5ed005d02ee1348ef3048a04fc3fa402f805e2924007402f8bee2484001802f103a065c1348f071de637643fd82eb00eb26fc41d402f8bda00ba039cd67004501667c08ce9183100be42c85f7124200bc6ec800f08b2319435689a1190a185a017c0c1005b17dc490800f1492003c13283410d661bfc3578a03103a15340c981f90b260834277802707ba15ac1a783991235003e001807311721ea447388cd024a215c012800f1bb20c342da8293005e244419d86ad0d5e1ac435a869f134224dc3268711059a2a0c64685cd0b9e00b40998539047e12c460984d900b205b44a240598c16183424286d6805f01cc01780db00ea3824047812510ae3ea4007c02f01b60ffc0078073024a215c03a88cd11ce1ea445c80030b860cd40ec80bb10722ddc3f680ff0b8601cc19a8003005e01d4092800f01b6076405d883916ee0f5c2ab86030b02215c1ff87ed040e128c24f88e70f52206c13f8229045a060402c80e11de601b4188830f0d1902ee039812510ae0844001802f00ea003c06d81d907fe170c19a819d10e620ac183814701c212b43fc87ed0175036e039812510ae009401785c3066a23ec06d807a8267024c04580dc801f01cc0928857001e04cc6ec400f80e6049442b8003005e0bbc3fc809d05da20e403a841d11ce0674155869b0d3224e4553861f128e1ac419d8ef301ba0c3c131800f0226085c276412580e604940e08f5e824b0cd42e18003005e01cc0d081c103b6206c466803703f220e40ef8dd918ca1ac432681251565077e5bb848f07ae128c1f540bb8176180a0edc07303820684466800311f600042cd881b006e0d5449e86210cf62acc04782b5030203ac0ed825d10710706039802f05fe20e44468003119a0cec0e086b1103619344398519011e03744f780bf1421068603981a1005e17c448f800d11f601d40ecc43d092a104c6fb83c50b81070601b8236834301cc01787ab000a04bc039802f05d23764446833b0d5a26846158be0828f067445a40e5861a0392099c2930b6a0c340018073005e077c3fc8303107206744a286930d3224e434f89470d620b2c109833881cb06746cd892a81b70034097407580ea01cc00180d9045e21ca03ac073119a000c48385c30a5600bc40d803700ea0ffc06d8911096a0394099885714f626140c287f90fda376417781f907b504ce03980db1222241c7c380731036036c488802f0006241c7d088cd0b8614ac03a84b501ca247c01b8147046e20e41ed855b07ae138425a88cd103600dc3d589190a5e0d9c6bb88730266158c1ee859716ce0ca413a4147805e01cc00189070f5603641838e5310e6382c0a3898d0009051e017807310363e847e640e580e6206c6d388cc81b700bc2f880db1bb216d418685c300e614ac466881b000600dc1b88907123e14c413483b312320cfc35686b113422b842e68b6d03b1036e01785c300e614ac03a8495119a206c0018037120e239c3d488b901b6215c53d89850ff20bbc2f885c1123e150c1348d590ce219cc57086f314061cf42778cc118ee16342c9835706a60de42b783e712b212f206dc02f0b8601cc2958075092a233440d890705d217c42e0891f0a8609a47558aef0ad6270a03ac073005e23ec006812f000101ce01780db00e601d42f685c30b1101de3cc890280eb01dc06d8075005e000c18f85eb01ca26ec43188710b8626ec2718225028e1d441f184b511161c3c38487150e161bcc4d08fa71282280c33383d11842174441f848d067e167c0168230828f26ec43540e5844603640c3407780e6036c01785c30bda162401785eb005e036c2f6807701ca0a1c6ec40e587821e9a03bc02f01b617b403a80e51bb201dc46288c7187a1da44a08a2b125620a203bc5ed00ee049e4368c7f10d501de1b885c3145601dc28e898e80ef16d403b854d04ca25e473b890c81cb17b41e089691c8e3974162873080e700bc09380db00ea00bc2e1831f00e617ac16d81471bb216d40728795115e23d447c81a111ee070443441a187c615ac5fd87670eca1c4437f888b1b323c742c840e5866a003408380e50b4e245c1488ae71b162d0a0a3c3351a82051c47a88f9105e38d473d4147801a041c07285a71376245a039c0db005e000c06c823b08c617ac6e081f300e623cc47b8e9311e9048e0068147020d036e06d802f00ea048c2f68199102217ac220880b102a20641f1833b104a1ac435a84ad0d961c442188ad306ca11e46b383808333003429b40db805e17ac06d4149909a00941674147804a101206dc003024601d4017831f028e376406d829b062a0524169884681b7)) (q (ReplayFast.packedGroup 6 0x41ff800f06ee2234174833b1bb21ab42da8c7f1342241c3f385a70b9e12b421a80d302122c5c043809b87ae13944f740878f56104c002835f1b2d01d62c0802d0002004447388b9001e0ddc2e1843f120e14ac25a8c7f1bb20ba47af881b04ba064c1a086ad0d5e1ad44d0865d0d0a1c4408c84d71be60ebc26983ed08f21b8401186bf0a8616c410d85390b9501ce00885c3066a180a006c011005a04bc0078011005a000422684950006043c06c800d10ae027410c8acf1072376478f85570abe380c02cc0b71b2900360168011001a012e1348265103628ac41c400d802200340168001092a1eac19f86b30dfe012c41c82ff0b82150c2c6856b02a9012e008800d001e00b4000844d092a01640258dd880b30ba47af80731035012e006833f0d5a268400887ab190a0552011c2e90b8100360168011060e0c34011888d018e376441c881b04ca15340c98abb05aa1abc0f686850435000600888fb001a247c01685f111aa0002016c0111249008e0088307061a08246ec401f892e1fe2008c011003e355c007401f801e007c6d48010803f170c0f780111376003c0088da90046170c210810701b617b40258c81055d004600f802d001e00442f5845300460e9403a88171032026c007800301b2016404387991bb1026e3d082ae80eb000c0078011005a17ac00f84530046036402c8075010e37642da829b04d20cfc35686af134224dc4b68ef6810f3a9c04384a318521704002853d00ae1582043c08709ce05fc05b8d950215021e1d38541021501d6011801f005a003c2298ea713910166183830d010e3762016c00f003e114c5fe8011003e000c02c80750bd600b440183ff004603142e1822510da21ac41f88650efe218443781970136220433785c104d2150c56540758226016403a802d102a204c7c384b5000620043ba8147034a027459488890ed22a0203ac113002217ac02c81230202044c007812304d20cfc35689a107a21ad438886b30dfe1bcc03a84f706ee31cc07f84b51d0a295c7d383af01460daa07fc00f0022007c089800304d20cfc3578a0300b2114c42780ff032e128c60a412380ea00b44744113800601d406c8307061a376401181a905ad03fe42787f1032e3bca03ac02d0022007c2f58059004601d406288151026205c1ec8818818b0ffc06280ff0203241442a8f09096a22d207fc5c3044a003c1bb800304d20cfc35686af0d621acc37989a114062b8437f83d101fe2a3452b8fd114aa16c466f838a81ff0f444588903109e2fec0cb8cdf18e60e2a062c003121e3bfc4868851027e19040cb88330a863c1c7798dd90fe6128c78f407580060364183830d1bb20b5c7058fcc80b3003c00f84530046000c06c805910062b9403a40a38b6634ca03fc3410d2e086a03ac0110bd6000c06c800f003e008c2298059005a21b403a886b10e22a6c437407580460c1c043807e80b30abc2d78bb500b2354a00fc02d00220cd400f81230291007e007801f00220664011800301b20ac42f58bff017201d471e88f71a321b0c4174075801a041c2d38916803f000c008802d0046170c0d0804b03de066406c82af01460ac40478bb5087205d42f5801f03e6041c13488f30f2a22bc761833f154612d43f786ad0d6a03144d08711125e1caa016c5ed0023003c03a802d10b2009408388fd103a1ebc2238011021e065c38e80bb094100460078075005a2164012810711fa000c40e87ad117623ac22387fb013a313c0cb8cfb1cda1c7477980e10d361c8423c825704ce0c4430f8c3309e218cc08d83b70c5a0042016c00f00ea111c2e183351646008c157802d16c502ee2728004815b036405b407b84920b5203ac0751226207403d8859066a170c007804b032e24241e98dd9096a1eb445d88eb0f5e114c45a8311061e0494300883b0b020ccc001800f06ee04cc4c2409b861e0c4425a89851de639b401881cf0e2a1cb427f85710d0d01d640e85f7124201ec42c82690006065c7838ef31bb21fec679807480f70cd42e1800f00f6114c591800301b2003c0118875055e31445da8059157901ee2e181ef0046000c06c82af176a05d43a485c31eae041a02ccbb500ca092c6d94023801e016422389f9004500be17780b68047003c07f805900460cd40178447024605242f5807b1bb20c342da829b06761ab435789a1126e321404d80250b9e12b4218836f12da205a04dc3a510a501ee001800f05da0bbc1d2807b01761ffc3ed8219103101ee315885310aa3cb46a4856b0419008e07f82e91bb216d41868335005e000c06c830102c20bfc0078059088e16bc290851b0b7e0234209834f0712350c256807b053e0cec01186ad122e26842d385ce80f71ffc40c81c9102d01de080811280b3003c02c80ff005e27e42f5845303e60684025800d05d23e1c479405981fe016403b883f1006000c03d82d31bb101ee17682ef104602b43f0407781fe00bc17481271bb10166007807b08a603fc001805900ee026c2f581c11026206463f8dd905da0bbc25d41c18006076c17682ef1e4607040ec82691de6049412241db9bb231fc14540bb85da0bbc79180bb03b320dc05687f6838320c405687f08137003c03d805900ee000c1ff80ff06ee20044278849108a31fc25a8dd905de18ac3ef819304ba0d0435786b10d661ad4501864d0dfe) (q (ReplayFast.packedGroup 6 0xa34108895105322d8401682ca80e30b0c2ec85130a1a0e4a025c91f00960f7419d86af0cba046c0038049004e1acc37f86b115c21ab44b0869f1172239c3d587a9066a246403881cb1382160c03a832b065e3764041828d042225440d882991d7a05b416540758586176472981af049a376427f81c702d23712038c8b90f52206c01d8a2b0c4a28ec15f88390c1237640d7818b02e5016e006833a805b102c5ed83f50e8607da00fc00d003e016c2ed806310e60cec01686b080c700346a38dd880b7007c02d85db10ad016e00f805b0bb61fe202dc01f0602016c00683ff0bb61774488891f022a012c19d86af0d621acc35a8a030c9a1bfc38882b70d12031c545883900e203ac1808063056901c61e581cb0f5222e418080d90b82150c2ab858d19820ea42338bdf011e1f2406e80d31dc2241a031c06313dd016e2ef801f801a007c42c8875124a0cec6a386b102e200b63268b41017e28ea014c6af126e33ea00fc9250ff617fc41d801f0bc62484006825d0ea60cda00fc7fb10ea24942ff883b01b220742f1892100ea244c79686b30dfe396c008c977119d003e19582ba801b0004006800f083a1ecc06c8877145e2ed2007c001005a3cc400689290bd63904007885b014a0c1c014893714162e2c54b88910d9a174c43e400f80020034494800f0b7a0c1c0088b4b055d003e0068001001e216c0528929124e17ac720805b0b8211e400f405b80023cc400689290bd6390442d80a500461ff4241801f941600a2007c00d000224a41838335005a17b400882bb003e16fc00782ae803f24a40cd83ff01b217041808161003e0232016c00d0002249a014c001001a22f447787b10d5e192c1a082390051008e1778303112220f41328c488023000443b800d8176176c45c801100b6029401283f3004600b400080710c96193449b893f0d622f2c5c589f30682003411c86a7063101c645c88e70022029402d802507e6008c01680e301ca37641848b8b05263124349869b00e21bbc31d8cdd12e5039600880a501ba02fc51d887280b703fc00887a9000202ec05288e7117221cc07286490c96193449b893f14161ac43868099152e2f2c5c58c750902120c1a085a10b460a546ec87f904722abc1778015001a1d6c49d868f0d4e07b418c805b027a135c6ee85450b0d039645c88e7002200943d480a500022cf406e80e301ca08e4038863b00321aa404c829707ee17243498c1b020316dc4b940e592e20d043578937013204045e54029814a038c06e8b3d004a00a45c5829318921a4c34d80710dde18ec00c8cdd190d00a600086a90632169401486a701ca1aba07fcc5b017503164458033018903963af8d6e81b7000479840bb924a02ec43a8011014a178c49080ff111e039406d87fb0c96120c5054101852a324a07fc0a5060e2e2c34d8aa713a1039618380db0c9a1ac47968ec71075036e43a80a5060e274206bc3e909b1034e4f781a700c617040468a37023a29ba063c3e911c2059a062c78b0981004600880c5018e176c02583410d621934069854701ba1fe4047895681a70c1c05180bf0586176c0be89ee818f00042ee8e41123d031642b85db0021030e0b084a9011900460088875117623ac3d6830b06120c1c49282bd0bc60aec05f8921035e09bc40e826906822c7435880310c9a2b8431981d3042a037205dc91300eb179449240118022215c039c5db10b100466ec8075016e01cc2ed804b06821ac4326830705d20b540f68011011e0ad45ef81811072153403f4011860e0ba45c180dd017e0042039c30700e603041738f2d0ff61ac404f863480e70b5403982ae816f21d4051c5db10e5026e2ef8924810f2c3c41d407580ea24842ed891e80ef120c08b40758bc60132039c1770e9d01362ee8924805f2bec438402d883a3e944ea8c4a804704f409c8c2e803f2ab439b401182f60012007c1750e6d00361428a96800713941d44001802221cc016800107fe00442e1833500061fe43f6800d001e3f0c41c400f80220034016800107fe000c3f687f90b860cd400f800f10ae06740c28dd90b82180c2a989971d9e12b41838146801f004400187f9001a007c488802d00020ffc3f6800f0b860cd40118dd918fe241c21f8a64804702d453880230c06154c6ca8997087e132a00fc011005a0c0417788571bb206740c2400d805a00041ff801100061fb43fc87ab001e11340068857004a007c2e0802f1072137c3e483cb0aae376470185b50526365404789670d261a7c4d082cd0b9e03d42568b16805f00b4008800d10ae17c40b5891e803f00b400882ef0606376441c80e5025d003600780110002113400f80038022000401687ab0006003403a8857013a2b3c6ec80730b0200bc026883907b60f5c5b383070652038413a818101ad01360178011001a01d442b8003013a2b3c6ec8211033a0384183882a805f0044006807510ae2444001809d159e3764000802d01b20bb441c819d009a16fc0178416809b000c04e89ad04c600443d4825311ce038418886330caa0aac34d87110c3e2a9c6278acf0002003c1bb843f130a37cc06e890712fa030c026807680eb004401680010f56170c19a807510720bfc5bb80bb07ad01d603980111222043c016800100ea021c7af881b04ba064c1a086af1406026c2e085431ad1021e0088911005a) (ReplayFast.packedGroup 6 0x17bc2f680c6823b38ac0c7854d129a009409085c3114a23b42668079023904862a68b470e4219ec04c81af10be0a4c43c800f115104762a682610f82063c3c38893168e1c8434e868b0cf637d404c86d9114a31a414a86090cd6229c2a6821b17b208f447181b6823736f4214411981260ec2089ce2b114904260128fce820f06744f282a906a60d5c3498d251d1d036e06d88268007104c1af8002820b154410f83b909dd039626685c3018a114c07283710b5a2254715889d1d2622842c086010f82020c34e8107021204142a18f4f0b81042615182ab0526027443c82ef0fc9041e7158e931142170c2c08181032e201c42f81bf048e078a082ce2b096a3e6c27640ff8cf62fd2075c0d11475039622084450189036e2ab854e81a71c344c940c78bb601e2062c1951151030e4eb80c3114e2f642e180790b4e2b0c42f88a103862a62061c5ed114d02ee25a842c816f128c74e40ad800223fc00387d881470c4c165823f0b99026e22084128133098450b408d92c2268470c8d1d17f5022e2e585d104721e12041c4b50e2a222c44a407f800220e42f7882680ef115420b407586560c6c4948001114d018e0af8c4500f100ee1a5834d0855004600885db005f2074011c0d910ea392c02d887500c60042006c4c50416003200fcdd1095a2cc46a140118022001c19a80d90f56206c49285df00ea215c0178077011e02743fc87ed0606170401d802310e6007c02a827d13de068c671401f82ca01ac0958e0b003d01de4928011103601d4017885701b221cc03f8077159a376203bc32b00ed01fe008892500ea206c017887301b20c1c03b8dd910ae21cc40d87ab12ce1a6c55380dd017e00140dd82c280ef0bb416b8e0b147500be42b800711f600bc047809d0ff21fb41e58a39083610fc1b0402f90ae21cc03b8dd9159a215c00388fb10e601dc6ec841d0bbe24442ee891f1172239c3d485c306120c2c017807f08f20f5c2998c4912ce09b434d863b0c3e1c44383811701fa3aa203fc5dd0bbe21cc003891110ae23ec03b8dd9005e0c2c184841d123e239c3d485c30106105c21f807f1199020e003891110ae01dc6ec802f021e02b203fc29312ce194434d871115a611f4062402f86160c2418388fb083a247c47387a90b861fe43f683030b82155c01d8467005e3d44624896704a209b434d863b0e221c1c260807f082e10fc0f4407f93de04840d184e3044e07fc2be40778f560bb45be4075802218a4492403b8abe2302017c4c5162d004601785db103a00bc00880d90076061c031c9bb1b520dcc2208d431d4e175c5ab40539e5a1acc37f854d00c500ee01785c3000e3cba017c0111036081402987f91072206c00889250bba247c79686b10d661ad432686ff0e2200bc2ee891f0bbe244400388fb10720cd47af85bf007639c47af891f0f56104c20b8005011e0ab475681bb0baa175c14788cd071210c2008c80301460042017c21910ad0046439802f1dda20ec79686b30dfe001c47e8da90021014e02985db1076207402980750bc61534490407580a6016c2f18da900ea248479686b30dfe099403140759cfe014a031c4ab119d016e00388fc80a702dc40d8839124a014c2a688d880a704dc42b819d00a60bbc2ee875b123e07b4132807e80a70b846ec403b887e25dc466402d833e377a011c4c70209007e0de832d058500362628434800f007c000800d06761abc49b8007103e008c666885a8047007c000802d000e003419d86af140624a440f89231516002e41e8a330e6d001e000801f00b624540168923001a0cec35a87110d121ac432686af127e24dc3568961117a1ecc47787b1039624a400387fd00e2216c01280a500c62f2c54b80991682038c0118c750b460a540058877017e2abc49d8609057e29c47df8625035e06fc035891d00da159401d837b0a0d001e006833b0d6a1c4434486b10c9a1abc49f865d0d5a000400f88bd11de027c2418077023626940718c9708e62b4c582846d000e00ec4be86250c5a1afc029854903e215a429d407186023aba02dc01f00021334025cf31124d01265988436805b000400f802981ee249a00fc00d003e01c403a808b005a043c00083ff066a036401489bb0bb63904061881d011a28ea014c09b005a00a4038801f06ea176c241800d013e0ffc06c837d067616bc35786b10d6a118c49f864d0e2210440718e1f09b100a60168001011600a42f1801f137601c45ff80830bb6390440e8ac9119d00a6016801f00ea0124014804b088e120c04f805b172e1ad2025c483013e003419d86af0d6a282c388869110a900a6024807500e2007c04f800d10a2012c40a8eff00520cda025c071005a00346ab804b118d0126045801f013e043c00683ff01b202ec02480bf1952037205dc00d003e01d404d8483005a00046ab85db1c820cec12788ce8137036c016408d817e09a40c8408b9d4a00b2041c8c7102a34ec48740758bc600b2038c5e50059012e1aa8a8515e5012615e82bf065a071c0ba8432805b007c43988b911ce1eac3d4809f021e003419a80d906761ab435786b10d6a1a7c32e893f009a1934388891f0136058448889250a8e038c4d2892f090611d403b80bf011604ec01384ad1416046c56984d908222c1407a846d10ae012400388cd07ba0d3c0258b4300e20cac1978dd90106))))) (q (q (q (ReplayFast.packedGroup 6 0x23fc3a28aed0cf635643ec407181aa216c5ec837705fe20f40e880710fb10a264bd800483a3032440f825d006e0d0458e86b1017e19345708ab3011e074443b4135802a04d2064c877125228ac41e80c90fb20a2400388ff000a249c2f58da9155a248c468830704ca153473b8f30851324a445482f51d5d04ce09980d100c22852064c9271d5e032414488a913f601c2144ceaf05ea24a2143c0fb01fa09da122c489048a1c02112c05f0449051601f81e3156103de13083e317c62b8439e879280e303dc46883351e62057c03887fd050e051447f40719246057c4c1807111fe3b7440f428781ee248c132854d184a3cc2142cbe317a62e5213fc35d0d7a08da13cc60d042502ee05d89aa811702ec0454277817624ea00cc0bb003109d605d878484e702ec18b426f81761a82136c0bb19ad099e05d8da484c702ec6924257817612f2129c0bb1a51093e05d89bc849b02ec1b142498176301a123c0bb1939091605d8606847f02ec35f423d817618ea11dc0bb0c65017605d805c847302ec318423781761b5a109c0bb0c25079652e88fa839b05d40bd41c983c60af20b1c2f5055d00d66458c8d07c60e041c38035079d041e057810702c634320c4c62117c9058e0578107015e001c3a681a705fa0aba083c7b9000e209a063c0b308ae0f0a05dc8eb11ce176c4778001018d020e0418106814716d4051401b8036291203cc5a90175018e292807880c3018403140158be600520afc4cd0c0104f626685fc827313340b14135899a180a08ec4cd099104660af821282231174109410b8bbe084a072c5fb042503862fa8212802b17742f8801481b7116410940d58bb617bc2f68014818f17bc44b40c58bda031a041c8e711d6020c05bc5ed0425020e47388eb099a17bc2ed801480f30a2459b4059911e25b440e4039831e2ed200ac059002a0004600401580b20004493811100b20004493802500f202b401c88d108a6084c3ec85810c0200541348082802b234422983ff0f620d0435786b3126e280c37f8b51023238b400a854314fe1ff404e8cfb010727e440f40158b2613ac27683e1002a0634302403980b2009403c8001124e24a42f589230072073479640398002249c49485eb1246084c1f187d9015a0ffc45e88ef1c5a00e44dc834108f21acc35a86ff0e22164c2c8888b0a860eec2b284691e3e18446ec87031892027424440398002249c056825b04da084c1f1837702921f6445e87b111de0094041818d0072242c1b380b7018a1c2438a870b0de63b2434e8a031676161408c813c816f15142b28d7a807300e4441408387c6020c2a28c770aca0352041c25b04da22f43d8802501061ff425180b7011e372c4858367018a1c243858961140604d2062c3e311162b4c6de83b50776370a05bc25b04da0aac34d869912722a9c38889470d6203744458ad3067604e423483ef19dd020e12d826d013a0384155869b154e1c4459e8ad3125e11f4677405980b222940c48e2a80b3084c45488a51c56009403c80c500b2376414985b5010602dc2208a39000a023c15286931e16064205bc4a301ca2dac44e84b51c5616d414982a50d26268417d81c2810738ac45487c10fca027405b84530882225444e885f1d26020c0cf86211566201a05bc7c1013a0a4c44987871c5622a415286930d362a9c38880db016e227206dc025013a0a4c15286931342323434d87110b6a12d468b86511be60ebc6eb8da2816f1f0445485b51c563c2c2ea81c9112901664528e2b00b2348c002882703ca04744034059816e031445288a9004a01e414e82130fca08dc02c80da816f03140858827016e1f9411bc02500f21f0404e88a5129638aa085c0c505da29fc085405981ca0162085c0c51e3e123c3aa810a846b2cf470e42319ba22ed2117c03d1a55083e0ae820e845705740cc4227830a16ba112c0cd1c09084e10989108447072c008421d8382001210cc443184d085e0be82ba842b033403542139e6200045c8420b9e421c92104cad31ab62e52011cdd11662072c4388ded0fa608242e185db0046385a104cdd11662248c01c80011c45012622080491ba1015e1018057021504f674384ea827704f409d4137827a04da031c13d00c5081e09e8498840b04f46cf41c3827a070a0ffc13d188907de09e8a7c808304f402041f3827a281a0f8c13d1b9d07be09e8b86833304f40cc41ed827a09ca0f4c13d0ed9078e09e8b5c83bf04f418e406b827a01aa0edc45701d9076642f8ed710e1073e04e80dc800b04f4002407b89ee01ea092c67f024907261d28124838f08d409241c59b8204920e1ca91024907067038124837f301409241bd89ee2c9a0dbcae7024906a627b8420834b1554092406780ce0492020c041024906865348124833f26ec092419b97fe04920ccca93024906560e281248323138c092418f837e04920c5c51d0249061628d812482ff13dc382417b89ee071a0b9c515024905ae27b895e82cb1384092416189ee0dd20aac4f70a51052627b8372828f145c092413f814234ba09ece730f0104ee02180d10266283c622413785f21db43308c44824b246c48c85ef024901ee750831b05be01ea063c025018d04ce2248b54818f17bc063412f86360b52095c29305a1049e24184d881a71bac0694125914200042ed891c824706ec3178d2a8243) (ReplayFast.packedGroup 6 0xbf4021419185e2010a0c3c9a90085060648f80238046228c0008e408047064401180d90301008e70a802310e2006c0c340239aae008a0c8c7d3003621c20c0c91f0fa6001c715417b841638620bcc201008505de0598a35000905d63eb80fd8faa176c2f780fc82db0bfc021416784c236020b0c54d15d505761a0825b042504ae36181c281fb1f6400087c080bb0174127868308fa03f42dc81170cb6197c34f893902560aac0b681fa82ab1cd4157415380e6215a0a7c56b07c60fa41f086f312c22684065814b0ca617442e581b30b3e16c413a84fd047e046469b414b8ad60f8c1f484b50972094a030c061120d051e102804282770004715402f805e010a07bc19301ed04e643a819f0272148c2938921119e03942f38e9303a104e60cf83350bce039471589291d26233c510880511f903ee33282fa80af2cc46e8402f98e2000409c85e300ae05c401782890276390423c87fb15761ad43888ad3119e1acc37f86b115c21abc32e88bb0f5a09a466f82b3009a023c6878117000a03f407d81691382183405d413b827204ea017c13918e2051c01789af0f6d051e09c8c71044604ee4d787d680af0b9400282030eb2015a09cc1a70009046e06187c0823312dc74640f983622dc207ac2830085017e02f80e9983a047202fc05f02a60534702407381d201cc42140e98bde2162073c2f90085032e2588d92815724940e2881c81032a745f1407f801e21ca03ec14100d501c65018012809b114c1134043907220ec03f8e2c807b03442218ded029210d45588a990266092c0a78f38801f206c28f803d001e3aac021804d11f6215c15d87d5124a0c1c192831b1bb2005448f8857124e05e4615404d808600f4755800f0faa0aec4928857002a215c18d8dd9064a249c2da81e3060e249448f804d0ed21d8434e86a514062d4441c8293059a03d40388bcd0ff101c617c84a302b6399a026c307064a30ac4934043819600f415d8343055d00f6452800f0faa00040088926801f206c00d88a50002249c007804d123d003e61d807110363aac041841d02c206f441c801b114a003c6ec807d07e600044938d2b007a09942a681190086215c4f78a1102460204159808f01ce0e441a78b0c801f006c4528001124e147c00740438a9a06745a887210d16087c38f86ef0e2e01b445c8293008625cc05580a90b7209241ac83bd081101f600d88a50002249c695803d107223ec28f81e1001e01f44f78dd90236276c14880f9011e010c074411b8036229400089271a5600f40f381910b02055208cc8cd0b0205542a68dcd0d4501c640d89ef003622940008927045e06ec52f8d2a80cb0bfc583406181a20872027c04f03a22342027c047066a04944fb8521009e03445588a990496052c03581cd0662046415782e902bd013e4fb8047103e019447f83351216013c15e82bf0496052c030806a809f1cdc05f890b13ee1484491812500e20acc05787fd009e20f45198928809f09a445e87b11516064c2a6813b0e421c7c2b2856d0d161c4410f825f009e3cc46de89a480e3242c1f981a904d222f43d88181034e20f4545854d02761c5c38d85650ada1bcc39e85931e62059c1f0811a80cb26c40598457018e0194079838d082a268c49440658166086448589b1066a01847988929179e04e2030c11900c216ac0a3812502be01c4468404780be03345a98001124e285402388ff0166076a023cb530002249c74081af00be033450a82bd00ca052c4688225008e112c0478737121619140e0414b835e207c19a845f024a27dc078817b0a42009c4918269029620f4519815f1e61052e545819303a904ee2a684ed140a0832074c85700e70004039885a81071adc04189070bb62422041c01b113a0004485406386460b02021c29316c9006e00d8063144e070c021813b0a4e36a422f8161077d018e00d88cd0106056403180b10521018e0e581f10196215c00d88cd0276241c47d83f313de05d40d180631072247c5a887171d5a0c9418d892702123762041c1cb03e2032c42b801b119a04ec48381810ff2020c6ec80e911f602a4530869b0dde3edc16240e9839607c406588570526006c46680e9011e27bc0ba81a300c620e45b2891e81d3006c4668455042a083c19083fc810727bc18d81f102ee0b5417189248037006c0688a0f03ba28440ff82ad01e1006e1bb81c3056e03340f9801b01d2020c4f78a4302aa17cc4924083856e006c2fc81c30bce06a40888457017e07c40c08ba505860d9c5a78e7917e1006e14d801b02ba0a6200dc2b7019a07cc1bb81c3058a006c04189ef02aa290a041c2c50bce070c2f78e29125201e67498908803703cc2f485f9038606a40f8808f056e02fc0c081cb11721ea448380cb13de249c1b3885702d2068c25a807910721bd437c814b14061b94276879b09fa14d42ba8083052e006a162c0e101ca249215bca0f03fe07740788ef5056e04420eec1f103ba00f40f182b8856f17e42f382b685873e1447f42b79422070c39b8e890e810ab622589ee853f0d9c2d58d5083e328740f8421583fe083c10a80ec83e307c40f0829b807a0a660f183fc8523010c22a80f2851f18dc002428d8c861f820e8c92903a23cc2145c25b1a710746038881f0192035442d40718bd6248c5ec80d500e2216c0e884191079074676e89770326)) (q (ReplayFast.packedGroup 6 0x16c0388920822f005400080290bb600443d48071123d003600688fa82230a742bb8924821704c40604107839e1f52076c493018103a624880c0819f18dc398402f805e229a03ec2bb057a065403e40c984ba07cc451400580b6001205ac0b5018102ae05589c7019206ac00140c9855e02ae40d80ab100e000401485db103902f62f380288163177401440ad821600a2055c2f51039017e2f38034807b176c01440358052000402d80351c4e228a01ac029000200d42f780c2806b00a4101803d006a02ac02f881d1dba0494467405f8156049402f80ac815702ac039819d0a9a15ac0bd86c318623be40d7881d04a2233c2938b36806b00a400088a711761eb4101803d015601cc0128035178e15ac05885af0a4e233c03c83e306aa01a42a185450a9602f401383870e9e1b1c3648169134224fc50180cb0df61e6c13b40bd87fe075400d874f0346079c0bf81b9037a07fc0fb81a9017902c622f844b00f102b6484844b038900d605689f710ea080c014803d015601cc40e88cf17e61b241aa83e307020d943b0870b0002229c01280351e7601e201ac0b9006a3762056c0290002229c0568dd9020e0004453807b10e902b6014803d0406207400088a7015601cc012805b0b6a0a4c0568ba110ea02c41f98e68816324240a28132815b00940c288cf17e60d54364870b0ec200d674d80348157000406c811b01ca02c4001854d1212112c05688cf07c63b7405580c78ad601a2056c0ad000502c6001805f015b27ec09286c31039017e20e8079178d00f6014800101b20324067803d00e6046c02f80e480f301e4467405f80b60364000811b15da0bd4490800304c202c46ec85b50a9a031c0268d5d18da24241838ab110e900f60628029007a0ddc06784570192072c00088a701ca017c06c80ad1bb203a420e8435004221d2074c05b1242065c1bb8457121203b40d68a60815b00f406480290002031445380e500b6248405689091d2603a4083c0b910e903b634d87111d3503a61f181970a9a39840b040ad818a00a400088a71e8621d201ec0cf0052000401e80ac81af059475a40ad809a29e201ec029000238ac2b580290002035c012803d0242229a01ec0c90396065c01280cf005217bc45d8875007a039448486c3096a01ec6ec80ad0b6a0a4c0608d1701f61da43b0876507f20fec34e8a030dca29846198c7701f2029c2a5827681af1eb42f78786819f00a40008e20819300a40008e210052000406480cf018a229a067c5ef103a115c07281391212355c0248057019e03a2066c9091aae233a064c00101b201cc08d8aed05ea207400d887481630b74576405780ae350a027c0b10181012e0d480c0805324a401485ef124d00a601480cd0fb20324025881f1152001c47f8da9009e04d442d40cd809e033442d40c9805221dc46881d1001d00a6027885b0192035c3ec802912461ec403840d7809e216c49480cd804a048449340c981ae249a056c1a902b202c422b80ed019a07b45c78a4d00aa078a04cc1470181013e064892701321f64498804f018502664938dfd01b2249c08388a9015a0264060892903a223442298a648133041c45480c9103e249c02d8923000622f43d8809184c20d0435986ff0d622b843578a030d0a197400381930a9a25dc66f810509de02640b3821b04be0d74120816f0a721aec302827f0cfa08e4048847d1a1e07f2083c931124d035e5ec892881a725b46ec40c18ff21fec2f785db0ffa00043f24071832e001c1348abb15c61abc01b893700e102e611581e8812b32ec0d54065931212c4121827280b7178c2c085eb034e38aa017c05b0fad002e5f8871f0d9e1c5c379835506ce3ae41f9814302220e042678c56800b060440c40038016000c0028065015a025401740af81a62d8204ac5ef0322122a032c0050016000c2f38065012a041c3e540958016000c0038e5f017101960058003005f351405c400581b200bc04a81fb030e046c00080c910ea34ac0d98123000900be06c802f0bde176c027811a805f002c05780d90006081447e88750e9e2d8c3fd881d030e00bc08d8dd9009e178c4908269090605a43d688bb011e01941f9840b0de21bac4a086630e1a0cf408b868901ae0c1c1638951034a0d6c164874680cb09a40b487ad11760364010890903820af415f8f3b060e06bc1b2833d0d5a1abc4b0865d1406140408b8cf50b1e1594143404f8002013c43b402f81820aba006c0011e5d002e15880650565000e001800b032205b4453400b8016000c2f38154801708040bb8003040a061c715858102bd000e00080031252000c000800a8007070c10285db005e05ac059800502fa110404d8003042e16bc2eb8d4307120522001c44111060524006800282fb070c10285db005e05ac002817d01662ed443a416b882e106c22982b3074205aa102cf290409081e0ee8004820f041c05c4205816e080e52381a7800224a20bbc1a70009010e0bb804280cb01940214137826e010a03dc07b00850806103804283f728ac02141f3842233120f6c1ed008507a60f4804283e32d9c02141e794ee010a02ac05500850786110804283bb080c02141db8606010a0eac27b008506ae10881aa839b08b402141bd8452010a0ddc2110609068e0d18042834f069c02141b384fa010a0d8c281008506a617b8042833f) (q (ReplayFast.packedGroup 6 0x27c057402d800e169c013856b06ee153400ec19d16a23a8c471871707d20f8412a8961134200746728183019600b41b487891a2d00ae0158205000e0004061802b01c22492017c007004e04ac03f402b800e00040618027005e00ac02f803b00121b0c0cd85ef051a00f60df874e8077001c00080c3027a28043a7800700020a3c061402b804e001c00080c3005e04ac015402f86ee070c0a9819d004a001c013854d1d4615ac27688e307d20f8438b82550de625844d08ce5003a060c0658267005a0da425a8d170116167c08c402d8d821b1411f823d0b6212e417d402b827a0452014c1af00c5009e013813b000d009e0038001022623c4028402382ee061a005c11f05b1001e0058006802f206c009c5ef103900462f788728017048c05e8924800f030c00580ad000e004400b801304ca014a00bc011000e005c08e80711b52249200bc007039627ec03f400b8016004600381cb007a01fa005c02f0222249403980ad114e1f5c00380230016019c6d48457119e21d404180110da21c5478b89e315a500461f1828b06ce21d445d87ad0396250459480110b4a0c1c581888f09ae04343844011852600944a0869d0b4a326c15282a304260634008866d011202140da86da801721d400387d7010601c4088892500e6008c45d87ad015a071c00589fb119d002e1f9835507c60d9c00583d50dee3cf401680ba8027008c0974011993600b40ae40098156206a003c007001200f440d40078012011c00980c3015a09a400881930a9a001c1a081f90d5e005c50184070121001e061854d04d2064c04080070055004600980c3002204440a940138186004c00480470326097401d40138012009c0388013008603f2009c009004e01c40618029001202b40a98047032e09a455d89ad15c61abc35886b30d6a025c0538017126e280c5708e010dfe1c44278896b18ee004c6d8854b06920a543af82771f663cdc44582410966084a014c151028617042a1803d028602b402387d514f609a40278e01082e1cf44ed84ab1199009e08880c30012054c0138fb112721ac455d8046804f030c0048029008e09a40a88153007a009c2e080ed0272380c0748c5f1bb1009e1348153032e150c0134047807a02c448f4029807a21ca004c81d001202b445387ad117600a4023809100a3248402d8924808f0024017c8a7002204b442c40298012229c05680d9005e00a4023892480572aec57186af006200ac3428a03043e13bc08283a300a1011e02d81931242153412e801110b202d402384ef0e42250479640478326016c490854d0102233c01ac453136d00a645380d9005e004442c80b502aa035a004c81d0fae00d44538009016604445768875056600a40878075012900a60568875008e249402d89210052233c4bb87190e7500a605982b3005206ac0a3812919750026056887510b21f5c1ff892500b6115c004892080771534013ce0100b100261348197004a1f5c3d68341135a2b8c35686af0d621acc0478009004e1bcc49b8a0315c2380437f80ef12d613c40098c771b62152c05f8021052a0dec7d98d87048200ea02cc6b1068100a622a8028806b2074453803502a6044412e892500b626fc490403590ea229c03880ad004a065c01787ad1176249402d892104d200d40b880590d261a6449c86f30c3a251c35881d3173e169464c8c9b035e0c1c11d82b9049a02fc01084af150d00d6492805b124222ec3d68197004a01d401a80df0576242405f81af1b6219c433986f3126e280c67b8a87054613b43af80bb895e02ea086c10d036d04be0e5807e815b02b47988924825b000c492411d87fe00ba061c0c31149043609882bb035e0a7a074c13103e1030608580c101d20432081c1d5068d032608180c88237081c09740f7860e078c03686890cf103ce0a5806a81030f8c04040df82620af2014c0f303563ce40148cba81b70b7473a4087809601540ef808681af2d8c15a40498bde0122064c12d03c20b62061c8a7009301240ad40b7852600dc0cb82a70d261a6c55386cf01be2e5420f8108813711046e58413011e0d3c578404997b2036c0388e2b00b602dc08e837701363a4c44e84410092055a04dc0c301360324403803910bd032608e80b70236000c07b8e2a8137046c05b811d1c560f8c001854d01b601c402d8441038a201c064803717ee0d3c06b809a823b036c0388895009a2f6471580db00e2114c00189f902b1012606d80711c5627e444a8e93113a015c024814d073e04720afc437029a047206dc8a701b6056e06a884281b720b471b8e2b0006036c0acc6c3100d036e42f80db02b238ac6ab83e481b7056406d815b13f2201a0adc42500061b0c71541599c6e2254715856b0006153403483e311d9055e5d085ae825300a4035410f821e06ea060c129018104b609680c082ab067c060415183b603020a7c1510181015602a80c08297056c060414782ae03020a2c1590181050e25180c0827b0bcc0604139894a0302081c1030181047e08f80c0826b170c09e411d8b860472099c5c30afd00a6196802882630cac01441238bc200a201dc03b04ad04862d3814e822f169c0a540fb8b4e03ea07cc01b00f503ae2d380f8808b006c022403581d600d2006c00d1c41044600181108047016c0114071801a226a008c117000200a400889250f5a) (ReplayFast.packedGroup 6 0x33f43b04021800e0424338400b80ea002a00cc007000223f40178171052603ec0c5818f0461005e1a3814b00f9002e0258087001601043a781dd0399002e025814f029607b40ef806b02f2002c0e64003800603f400b801480071f5c0018009009600cc003814503d2008402f804f0031008600088fc80071ef40018001002e21a2001c7bd00be0cd40198003000d00760c7818b008a3c3c0b981650265006609a80f5068e078c19180550181005e0a1800900960514027810b03ea013c0a18076802b0004006400383b2160409a4001800e000400a8e2b00660ffc00b8009002a000c0398197000e0004061801d090602a401089cf015e192c385876117ca073c05f8d01003237640148a4110e900660128c8b0b920062014c0070002030c2f78014804300540038001018617bc0148009002a000c039801d015200cc1ff8017032e001c00080c30fae00846ec8a610d261a6c3778ac1000e00240108dd90b6a233c0468124804303e405c401d80660ffc00b8007001200540018073032e009400080c30bde1eb445d801d014a31641ac802105260a9c349869b0d32268455386ef128e00e2010c033003a0ffc00b8009002a000c0398c5906b60d6405280070002030c01485ef11761eb40cb8dd9148202fc010803f0b62151463b80430e42168c50f403f846e1d7c153869b154e0372010c03307fe005c0048015000601cc00e80a5000e000406185ef0f5a065c01285b308f631d44e786f10c961d840c4823500c90076023800700120ffc00080c3002a00a42f787d7028a07a46ec85b50066005c0018073032e008400e8bf1011a1c5a010c0070002030c00a80290bde1f5c0a2845f004203c401f81c8804300cc00388050041011e004800707fe00040618015005217bc3eb814503d2376445d87ad009600cc0018073004a005c0cc8125036200741a38bf3060e1c2c3b089891916323407b4039991632345f28c7518ee093a014c015000e000406185ef10e9005649280070002030c4788007001200040618925002a054c0bb8162802b00cc00a80291ae623341ff8017013e120c00380af120e03643d48197139e1c94325870b020e049c26980bf095a045c0d04029800e0004061892511e2005401983ff002e002400380010186249401c80d902a6079453d8f4d1bb20a4c153869b154e2f940128693134231bc3778c5900520d64200847908f63b140a7814b00d608cc0808246807301bc0b1402980660ffc00b801501b2001c0048025032e079462c89cf06b2192c3b08be51e9a37641498c6f19160a9c34d86990dde251c63a8c77048d0056004811102a600a4054803309060ffc00b8a7b0faa22e449280070002030c43981371bb200542da8a61123e1a4c34d86990de6341c3778947049a2adc360808d0faa001c019806106d609c2014c7d5000e0ffc00080c3028a00cc00b8009022229ec0a9892501ce1ea445c8873026e17cc6ec891f052600e423d8481005224dc5018a228053009401980070ce61d846458c8d00520d1c18381e300da19e2014c00904a207b40148db0807300cc1ff80170faa001c00080c3124a21cc004811102a604dc6ec82930b6a009453d8047126e280c01c4047924a1f5400480070002030c09b8dd90222054c01280330ec232342f9891f19161c2c3d488b90736134c07b84b51e91010e00384ed0e361cf438b8025134225cc14a829704ee159c31f4041809603240f64039879a0a9a019c007058a00b2017c009013100b600080c2804f2d7c00dc15f0861005e00380010186005c004807f0006054c00d80d5178d006e004807f0006054c00380050002006c01d88fd0fae009c7cb8d730199009e004800302a61f5c052800711761eb42b580c3009600e41bb835507c601a403c854b0a8a21d401780271bb201d474f8103029607ba013c025000e0a4c0168c8d1916009a017c033005d00e6004804b0006054c43a80391bb201d474f8a41020605040794039919e029400388bb0f5a15ac01285b5052600e43b08765005a18f437283590802235c4e7818d04dd00e600385b51a2e355c484402f81c62efc1c3402d8ed21d8434e893f140609b427540278196093a006c00d11f5006e00380010186005c00380010186006c004811102a601fc0628874803b29e44664009800e002409580268013001c00080c3005e03940168009005e001c00080c30082017c00e81c50bde110401c8874803b001c00080c3003a00b401780090082010c013854d1b32011c39c84410bde3c2c06d84f4808f010c74980790c6e1d02020c007005a002401780010186007400680410087033c4674041800e009c017800101860f8c02085ef178d0106013854d018e001a016c0070002030c01780e502a60074020802d119d0106017803b800e0004024402d804e001c1f18ea3178d00ae52b89cb03d5007600e802d00560134017402d800e1b0c013401d805e001c00080c301ca00ac017804d08a600744fc8008803b001c01385a70ad60ddc2a6801d02a500ae0178205005e003401780070002030c013802d0d86049401584830bde05d40cd809f007500b601780070002030c072802f0056001c00080c3005a04942f788fd103a1f5c43a8483013e010401dc0af121100b6003802f00560004061802d02a6017c0048d570bde23f43eb89090906)))) (q (q (ReplayFast.packedGroup 4 0x150c010800b119e05c42da8293011a1a4c38b82a709e2023c01a4017801221d400088fd00462494039800300a2009400c801f103a065c003803300960134467803707c600840408251002e05c42da82930056110404d802706ca0822015c033000e242401581eb060e1c5407f82ba804300cc02883e3000621d44928009000223f40118073004a006400f881d006e065c00387ad0a86152c2a2800b02e216d414980211212110404d802706ca0a142c28ee31399008601983e3004a001c25a81eb139a1c542c28dae8017012c03a800b03e211c200fc0070066000447e802f1b5200740b888cf00f215ac2da83e31d22015a00cc00910ea008c492807300a21eb401980070032007c40e8197004200a627687170e361cf40908a6c8043002443a800111fa008c492807300a2006400f881d032e11e4001803301b2012c02688cf006e0f8c0408251002e05c4149809b0079005e03a8016803f00940038033000223f40178da902e2233c2da83e3003a15ac03c801f1a4100766d4805b0039006623c800910ea0004011892500e6000c003803300a203642a183bb0a8a09142d984b108d6006440e800b02e20a4c07d8293032e009400380330f5a000447e804d119e00dc1f1809b121202dc3348093014200845f181d704b209ac2c28c950116) (ReplayFast.packedGroup 3 0xc40518c8d125e31dc02e4005801e004c01d80050066001c40e8da9029201e422080271aaa006a009c007005a003c00e8012802b21d401d88728023001c22180d109a237b2001c007005a000c005c8b90bde22ea001c009009600cc00380030016004400a80190286008c00b8153052600942f787a9001e29ec00f8a6b09da190438b872104b209ac4b089a10d3a03ac646813f1bea09e200fc00b0bde3aaa008c011001500662f788f0802f0cd46ec80491e99002e0198009000e21d43d6892500a2008c03980250032007c40e8197002e00a400b800910ea000447e8023124a01cc02880250032007c40e8197000e)) (q (ReplayFast.packedGroup 2 0x23c42b580330f5200140118153032e000c09b8dd90b6a0a4c0088907096a345c07d87690ec21d9434e8a030dca0aa46198c7701d6029c2a58262801f00540048007005a249407388f10f52046c00a8005000e00cc004802d0046054c001809d032e00940698dd90d261a6c34c829305421a7c4d08711128e) (q (ReplayFast.packedGroup 1 0x1c01681c3000a0024011815300a2001c0e5800f1bb2034c2da808d0d25003e003802d001201ea001c1c3002a2494001800f0fa9000e0038009005a) (ReplayFast.packedGroup 0 0x1c016800b00020034001803b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h44 h50 h52 h58 h62 h64 h66 h73 h92 h113 h128 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,Z2122,(R u128 Z3314 128)⟩,⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1222,Z2340,Z3521⟩,⟨⟨(R Z625 u5 5),Z4140,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1545,(R (R Z2617 u49 49) u52 52),Z3742⟩,⟨Z864,(R (R Z1839 u44 44) u52 52),Z2859,(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z2187,Z3339⟩,⟨⟨Z454,Z4074,Z454,Z454⟩,(R (R Z1309 u28 28) u30 30),Z2373,Z3591⟩,⟨⟨Z683,(R Z4163 u62 62),Z683,Z683⟩,Z1584,Z2690,Z3783⟩,⟨Z885,(R u101 Z1892 101),(R u57 Z2925 57),Z3929⟩⟩,⟨⟨⟨Z186,Z4018,Z186,Z186⟩,(R u7 Z1148 7),Z2252,Z3424⟩,⟨⟨Z494,Z4104,Z494,Z494⟩,(R (R Z1392 u92 92) u123 123),Z2404,Z3644⟩,⟨(R u71 Z736 71),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u113 (R u101 Z2745 101) 113),Z3830⟩,⟨Z954,(R u101 Z1934 101),(R (R Z3209 u122 122) u125 125),Z3945⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4036 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1195,Z2270,Z3456⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4123,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,Z1529,(R u121 (R u113 Z2525 113) 121),Z3690⟩,⟨Z807,(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2802 u114 114),Z3882⟩,⟨(R Z1017 u92 92),Z2025,(R u128 Z3294 128),(R Z3963 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3985,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1060,(R (R Z2138 u44 44) u58 58),Z3319⟩,⟨⟨(R u1 Z396 1),Z4060,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1226,(R Z2354 u62 62),Z3531⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z4145 u62 62),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1555,(R u113 Z2623 113),Z3758⟩,⟨Z869,Z1847,Z2875,Z3910⟩⟩,⟨⟨⟨Z152,Z4005,Z152,Z152⟩,Z1124,(R Z2193 u44 44),Z3359⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,(R (R Z1313 u30 30) u58 58),Z2378,Z3610⟩,⟨⟨Z699,(R Z4167 u62 62),Z699,Z699⟩,Z1591,(R Z2694 u114 114),Z3789⟩,⟨Z901,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3011 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z247,Z4023,Z247,Z247⟩,(R u71 Z1167 71),Z2258,Z3432⟩,⟨⟨(R Z514 u27 27),Z4109,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1463,Z2432,Z3653⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),(R u50 Z2760 50),Z3835⟩,⟨Z969,(R u101 Z1941 101),Z3231,Z3950⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4041 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1200,(R u37 Z2278 37),Z3495⟩,⟨⟨Z581,(R Z4127 u60 60),Z581,Z581⟩,Z1533,(R u50 Z2560 50),Z3708⟩,⟨Z811,Z1787,Z2810,Z3886⟩,⟨(R Z1021 u92 92),Z2031,(R u128 Z3299 128),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3990,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,(R (R Z2143 u44 44) u58 58),Z3324⟩,⟨⟨Z441,Z4064,Z441,Z441⟩,Z1234,Z2362,Z3550⟩,⟨⟨Z659,(R Z4150 u60 60),Z659,Z659⟩,Z1563,(R u113 Z2636 113),Z3762⟩,⟨Z876,Z1866,(R (R Z2884 u52 52) u64 64),Z3918⟩⟩,⟨⟨⟨Z158,Z4009,Z158,Z158⟩,Z1128,(R (R Z2217 u105 105) u123 123),Z3382⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2385,Z3616⟩,⟨Z704,Z1603,(R Z2699 u114 114),Z3803⟩,⟨Z921,(R u37 Z1908 37),(R u57 Z3116 57),Z3937⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4027,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,Z2262,Z3437⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,(R Z1472 u30 30),(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨Z787,Z1723,(R u50 Z2772 50),Z3841⟩,⟨(R Z991 u28 28),(R u37 (R u7 Z1973 7) 37),(R Z3235 u64 64),Z3955⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4046 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,(R u101 Z2304 101),Z3508⟩,⟨⟨(R Z597 u92 92),Z4131,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1537,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3715⟩,⟨(R u1 Z825 1),(R Z1813 u97 97),Z2817,Z3898⟩,⟨Z1027,Z2061,(R u128 Z3304 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3995,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1097 u30 30),(R (R Z2167 u105 105) u122 122),Z3331⟩,⟨⟨Z450,Z4069,Z450,Z450⟩,(R u57 Z1253 57),Z2369,Z3568⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4159 u60 60),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,(R Z1579 u27 27),Z2680,Z3776⟩,⟨(R u50 Z880 50),Z1870,(R u57 Z2919 57),Z3923⟩⟩,⟨⟨⟨Z163,(R Z4014 u60 60),Z163,Z163⟩,(R u7 Z1137 7),(R Z2221 u123 123),Z3388⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4097 u60 60),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1388 u89 89) u92 92),Z2392,Z3620⟩,⟨(R u7 Z722 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3826⟩,⟨Z944,(R u37 Z1912 37),(R u57 Z3124 57),Z3941⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4032 u62 62),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1189,Z2266,Z3446⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,(R Z1497 u125 125),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3666⟩,⟨Z796,(R u50 Z1729 50),Z2793,Z3868⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 (R u71 Z1999 71) 101),(R (R Z3263 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4050,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1215,Z2329,Z3514⟩,⟨⟨Z602,Z4136,Z602,Z602⟩,Z1541,Z2611,Z3721⟩,⟨(R u113 (R u65 Z847 65) 113),Z1819,Z2839,Z3902⟩,⟨Z1041,(R u57 Z2076 57),(R u128 Z3308 128),(R Z3977 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3982 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,Z2124,(R u128 Z3315 128)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,Z1223,Z2342,Z3524⟩,⟨⟨Z628,Z4142,Z628,Z628⟩,Z1546,(R (R Z2618 u49 49) u52 52),Z3746⟩,⟨Z865,(R (R Z1842 u44 44) u52 52),Z2862,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4000 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1112,Z2188,Z3351⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2374,Z3595⟩,⟨⟨Z685,Z4164,Z685,Z685⟩,Z1585,Z2691,Z3784⟩,⟨Z891,(R u101 Z1895 101),(R u57 Z2928 57),Z3930⟩⟩,⟨⟨⟨Z187,Z4019,Z187,Z187⟩,(R u7 Z1149 7),Z2253,Z3425⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,(R (R Z1393 u89 89) u123 123),Z2408,Z3645⟩,⟨(R u71 Z739 71),(R u128 Z1636 128),Z2753,Z3831⟩,⟨Z958,(R u101 Z1936 101),Z3211,Z3946⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4038 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1196,Z2271,Z3458⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4124,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,Z1530,(R u121 (R u113 Z2529 113) 121),Z3696⟩,⟨Z808,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2806,Z3883⟩,⟨(R Z1018 u92 92),Z2028,(R u128 Z3295 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3987,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1064,(R (R Z2140 u44 44) u58 58),Z3321⟩,⟨⟨(R u1 Z398 1),Z4061,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1227,Z2358,Z3534⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4146,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1556,(R u113 Z2624 113),Z3759⟩,⟨(R u50 Z871 50),Z1854,(R (R Z2880 u52 52) u64 64),Z3913⟩⟩,⟨⟨⟨Z155,Z4006,Z155,Z155⟩,Z1125,(R Z2194 u44 44),Z3372⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2381,Z3613⟩,⟨Z701,Z1592,(R Z2695 u114 114),Z3791⟩,⟨(R (R Z913 u66 66) u114 114),Z1905,(R u57 Z3013 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z261,Z4024,Z261,Z261⟩,(R u71 Z1172 71),Z2259,Z3433⟩,⟨⟨(R Z519 u27 27),Z4110,(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1469 u30 30),Z2433,Z3654⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),(R u50 Z2765 50),Z3837⟩,⟨Z970,Z1958,(R Z3232 u64 64),Z3951⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4042 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1201,(R u37 Z2281 37),Z3500⟩,⟨⟨(R Z593 u92 92),(R Z4128 u62 62),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1534,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3710⟩,⟨(R u1 Z814 1),Z1788,Z2811,Z3895⟩,⟨(R Z1022 u92 92),Z2033,(R u128 Z3301 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1080,(R (R Z2164 u105 105) u122 122),Z3325⟩,⟨⟨Z443,Z4065,Z443,Z443⟩,(R u57 Z1242 57),Z2365,Z3563⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4151 u62 62),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,Z1568,Z2639,Z3763⟩,⟨(R u50 Z877 50),Z1867,(R (R Z2885 u52 52) u64 64),Z3920⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,Z1129,(R Z2218 u105 105),Z3384⟩,⟨⟨Z482,Z4089,Z482,Z482⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2386,Z3617⟩,⟨(R u7 Z716 7),Z1604,Z2700,Z3809⟩,⟨Z924,(R u37 Z1909 37),(R u57 Z3117 57),Z3938⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4029,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1184,Z2263,Z3439⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,Z1473,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3661⟩,⟨Z790,(R u50 Z1724 50),Z2781,Z3854⟩,⟨(R (R Z992 u28 28) u52 52),(R u37 (R u7 Z1974 7) 37),(R Z3236 u64 64),Z3956⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4047 u27 27) u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,(R u101 Z2311 101),Z3509⟩,⟨⟨(R Z598 u92 92),Z4132,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1538,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3716⟩,⟨(R Z833 u49 49),(R Z1814 u97 97),Z2821,Z3899⟩,⟨Z1028,(R u57 Z2067 57),(R u128 Z3305 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3996 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1098 u30 30),(R (R Z2168 u105 105) u122 122),Z3333⟩,⟨⟨Z451,Z4070,Z451,Z451⟩,(R u57 Z1254 57),Z2370,Z3569⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4160 u62 62),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,Z1580,Z2681,Z3778⟩,⟨Z881,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),Z3924⟩⟩,⟨⟨⟨Z164,(R Z4015 u62 62),Z164,Z164⟩,(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4099 u62 62),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2394,Z3632⟩,⟨(R u7 Z723 7),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z2722 u49 49),Z3827⟩,⟨Z945,(R u37 Z1913 37),(R u128 Z3198 128),Z3942⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4033,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1191,Z2267,Z3451⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4118,(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,(R (R Z1498 u89 89) u125 125),(R u128 Z2464 128),Z3668⟩,⟨Z798,(R u50 Z1732 50),Z2794,Z3875⟩,⟨(R (R Z996 u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),(R u128 Z3291 128),Z3960⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4051,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1219,Z2330,Z3515⟩,⟨⟨Z605,(R Z4137 u60 60),Z605,Z605⟩,Z1542,Z2613,Z3722⟩,⟨(R u65 Z849 65),Z1822,Z2850,Z3903⟩,⟨(R Z1046 u5 5),(R u57 Z2080 57),(R u128 Z3309 128),(R Z3978 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3983,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1056,Z2126,Z3317⟩,⟨⟨(R u1 Z389 1),Z4057,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1224,Z2344,Z3528⟩,⟨⟨Z629,Z4143,Z629,Z629⟩,Z1550,(R Z2619 u52 52),Z3756⟩,⟨Z866,(R (R Z1843 u44 44) u52 52),Z2863,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1115,Z2189,Z3352⟩,⟨⟨Z456,(R Z4076 u60 60),Z456,Z456⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2375,Z3596⟩,⟨⟨Z690,(R (R Z4165 u60 60) u62 62),Z690,Z690⟩,Z1586,Z2692,Z3786⟩,⟨Z892,(R u101 Z1896 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3931⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4020,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1163 71),Z2255,Z3427⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,Z1447,Z2420,Z3651⟩,⟨(R u71 Z742 71),(R u128 Z1642 128),(R u50 Z2754 50),Z3832⟩,⟨Z961,(R u101 Z1937 101),Z3229,Z3948⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4039 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1197,Z2275,Z3467⟩,⟨⟨Z574,Z4125,Z574,Z574⟩,Z1531,(R u121 (R u113 Z2532 113) 121),Z3703⟩,⟨Z809,Z1765,Z2807,Z3884⟩,⟨Z1019,Z2029,(R u128 Z3296 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3988,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1067,(R (R Z2141 u44 44) u58 58),Z3322⟩,⟨⟨Z410,(R Z4062 u60 60),Z410,Z410⟩,Z1230,Z2359,Z3545⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4148,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1557,Z2627,Z3760⟩,⟨(R u50 Z873 50),Z1860,(R (R Z2881 u52 52) u64 64),Z3915⟩⟩,⟨⟨⟨Z156,Z4007,Z156,Z156⟩,Z1126,(R Z2195 u44 44),Z3373⟩,⟨⟨Z462,Z4082,Z462,Z462⟩,Z1331,Z2382,Z3614⟩,⟨Z702,Z1597,(R Z2696 u114 114),Z3792⟩,⟨(R (R Z914 u66 66) u114 114),(R u37 Z1906 37),(R u128 Z3095 128),(R Z3935 u62 62)⟩⟩,⟨⟨⟨Z264,Z4025,Z264,Z264⟩,(R u71 Z1174 71),Z2260,Z3434⟩,⟨⟨Z525,(R Z4111 u60 60),Z525,Z525⟩,(R Z1470 u30 30),Z2435,Z3656⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1677 1) 37),(R u50 Z2766 50),Z3839⟩,⟨Z973,(R u37 (R u7 Z1962 7) 37),(R Z3233 u64 64),Z3952⟩⟩,⟨⟨⟨Z334,(R Z4043 u27 27),Z334,Z334⟩,Z1202,(R u37 Z2291 37),Z3501⟩,⟨⟨(R Z595 u92 92),(R Z4129 u62 62),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1535,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3712⟩,⟨(R u1 Z817 1),Z1791,Z2813,Z3896⟩,⟨Z1023,Z2034,(R u128 Z3302 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1088,(R Z2165 u105 105),Z3327⟩,⟨⟨Z444,Z4067,Z444,Z444⟩,(R u57 Z1244 57),Z2367,Z3564⟩,⟨⟨(R Z674 u16 16),Z4152,(R Z674 u16 16),(R Z674 u16 16)⟩,Z1569,(R Z2645 u123 123),Z3764⟩,⟨Z878,Z1868,(R u128 Z2894 128),Z3921⟩⟩,⟨⟨⟨Z160,Z4012,Z160,Z160⟩,(R u7 Z1132 7),(R (R Z2219 u105 105) u123 123),Z3385⟩,⟨⟨Z485,Z4093,Z485,Z485⟩,(R (R Z1339 u89 89) u122 122),Z2388,Z3618⟩,⟨(R u7 Z719 7),Z1606,(R u37 Z2703 37),Z3820⟩,⟨(R Z938 u27 27),(R u37 Z1910 37),(R u57 Z3118 57),Z3939⟩⟩,⟨⟨⟨Z287,Z4030,Z287,Z287⟩,Z1186,Z2264,Z3443⟩,⟨⟨(R Z540 u73 73),Z4115,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2459 u16 16) u64 64),Z3663⟩,⟨Z791,(R u50 Z1726 50),Z2783,Z3861⟩,⟨(R Z993 u52 52),(R u101 (R u71 Z1988 71) 101),(R u128 Z3246 128),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z4048 u27 27) u62 62),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1212,(R u101 Z2317 101),Z3510⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,Z1539,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3718⟩,⟨(R u65 Z840 65),(R Z1817 u97 97),Z2824,Z3900⟩,⟨Z1032,(R u57 Z2070 57),(R u128 Z3306 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3997 u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1100 u30 30),Z2170,Z3335⟩,⟨⟨Z452,Z4071,Z452,Z452⟩,Z1288,Z2371,Z3570⟩,⟨⟨Z679,Z4161,Z679,Z679⟩,Z1581,Z2682,Z3780⟩,⟨(R u50 Z882 50),(R u101 Z1889 101),(R u57 Z2922 57),Z3925⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R u7 Z1141 7),Z2250,Z3408⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4101,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2395,Z3635⟩,⟨(R u7 Z725 7),(R (R (R Z1630 u16 16) u30 30) u64 64),(R u113 (R u101 Z2732 101) 113),Z3828⟩,⟨Z948,(R u37 Z1914 37),(R u128 Z3199 128),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4034 u27 27),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1193,Z2268,Z3452⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4119,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,Z1527,(R u128 Z2477 128),Z3670⟩,⟨Z801,Z1734,Z2795,Z3880⟩,⟨Z999,Z2011,(R u128 Z3292 128),Z3961⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4053,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1220,Z2333,Z3517⟩,⟨⟨Z609,(R Z4138 u62 62),Z609,Z609⟩,Z1543,(R (R Z2615 u49 49) u52 52),Z3724⟩,⟨(R u113 (R u65 Z853 65) 113),Z1825,Z2855,Z3904⟩,⟨(R Z1049 u5 5),Z2086,(R u128 Z3311 128),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1058,Z2135,Z3318⟩,⟨⟨(R u1 Z395 1),Z4058,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1225,Z2347,Z3530⟩,⟨⟨Z635,(R Z4144 u60 60),Z635,Z635⟩,Z1553,(R Z2620 u49 49),Z3757⟩,⟨(R u50 Z868 50),(R (R Z1844 u44 44) u52 52),Z2869,Z3909⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,Z1123,(R Z2191 u44 44),Z3353⟩,⟨⟨Z457,(R Z4077 u62 62),Z457,Z457⟩,(R (R Z1312 u28 28) u58 58),Z2377,Z3609⟩,⟨⟨Z696,(R Z4166 u60 60),Z696,Z696⟩,Z1590,Z2693,Z3787⟩,⟨Z895,(R u101 Z1901 101),(R u57 Z3010 57),Z3932⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4022,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1165 71),Z2257,Z3430⟩,⟨⟨Z506,Z4107,Z506,Z506⟩,Z1459,Z2424,Z3652⟩,⟨(R u71 Z745 71),(R Z1653 u92 92),Z2757,Z3833⟩,⟨Z966,(R u101 Z1938 101),Z3230,Z3949⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4040 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1199,Z2276,Z3477⟩,⟨⟨Z576,(R Z4126 u60 60),Z576,Z576⟩,Z1532,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3707⟩,⟨Z810,Z1773,Z2808,Z3885⟩,⟨(R Z1020 u92 92),Z2030,(R u128 Z3297 128),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3989,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1072 u69 69),(R Z2142 u58 58),Z3323⟩,⟨⟨Z440,(R Z4063 u62 62),Z440,Z440⟩,Z1232,Z2361,Z3547⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,Z1562,Z2630,Z3761⟩,⟨Z875,Z1865,(R Z2883 u64 64),Z3916⟩⟩,⟨⟨⟨Z157,Z4008,Z157,Z157⟩,Z1127,Z2205,Z3375⟩,⟨⟨Z478,Z4085,Z478,Z478⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2383,Z3615⟩,⟨Z703,Z1598,(R Z2697 u114 114),Z3801⟩,⟨Z917,(R u37 Z1907 37),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3936 u62 62)⟩⟩,⟨⟨⟨Z267,Z4026,Z267,Z267⟩,(R u71 Z1175 71),Z2261,Z3436⟩,⟨⟨Z526,(R Z4112 u62 62),Z526,Z526⟩,(R Z1471 u30 30),Z2437,Z3658⟩,⟨(R u71 Z751 71),Z1712,Z2769,Z3840⟩,⟨Z976,(R u37 (R u7 Z1971 7) 37),(R Z3234 u64 64),Z3953⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4045 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1205,Z2299,Z3506⟩,⟨⟨(R Z596 u92 92),Z4130,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1536,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3713⟩,⟨(R u1 Z823 1),Z1799,Z2815,Z3897⟩,⟨Z1025,Z2056,(R u128 Z3303 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3994,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1092,(R (R Z2166 u105 105) u122 122),Z3328⟩,⟨⟨Z446,Z4068,Z446,Z446⟩,(R u57 Z1245 57),Z2368,Z3566⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4158,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,(R Z1574 u27 27),Z2678,Z3775⟩,⟨(R u50 Z879 50),Z1869,Z2908,Z3922⟩⟩,⟨⟨⟨Z161,Z4013,Z161,Z161⟩,(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),Z3386⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4095,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1384,Z2389,Z3619⟩,⟨(R u7 Z720 7),(R (R (R Z1627 u16 16) u28 28) u30 30),(R u37 Z2710 37),Z3823⟩,⟨(R Z943 u27 27),(R u37 Z1911 37),(R u57 Z3123 57),Z3940⟩⟩,⟨⟨⟨Z293,(R Z4031 u60 60),Z293,Z293⟩,Z1187,Z2265,Z3445⟩,⟨⟨(R Z541 u73 73),Z4116,(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R Z1496 u89 89) u125 125),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3665⟩,⟨Z795,(R u50 Z1728 50),Z2788,Z3866⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 (R u71 Z1997 71) 101),(R u128 Z3247 128),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4049 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1213,(R (R Z2325 u105 105) u125 125),Z3512⟩,⟨⟨Z600,Z4135,Z600,Z600⟩,Z1540,Z2594,Z3719⟩,⟨(R u65 Z843 65),Z1818,Z2829,Z3901⟩,⟨Z1038,(R u57 Z2074 57),(R u128 Z3307 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1102 u30 30),Z2185,Z3337⟩,⟨⟨Z453,Z4072,Z453,Z453⟩,Z1296,Z2372,Z3589⟩,⟨⟨Z680,(R Z4162 u60 60),Z680,Z680⟩,Z1582,Z2683,Z3782⟩,⟨(R u50 Z884 50),(R u101 Z1891 101),(R u57 Z2924 57),Z3926⟩⟩,⟨⟨⟨Z185,(R Z4017 u27 27),Z185,Z185⟩,(R u7 Z1145 7),Z2251,Z3412⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2401,Z3642⟩,⟨(R Z728 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u101 Z2736 101),Z3829⟩,⟨Z952,(R u101 Z1932 101),(R u128 Z3200 128),Z3944⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4035 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1194,Z2269,Z3454⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4122,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1528,(R u128 Z2481 128),Z3689⟩,⟨Z802,Z1749,Z2799,Z3881⟩,⟨Z1006,Z2022,(R u128 Z3293 128),Z3962⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4054,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1221,Z2336,Z3519⟩,⟨⟨(R Z621 u5 5),Z4139,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1544,(R (R Z2616 u49 49) u52 52),Z3733⟩,⟨(R u113 (R u65 Z856 65) 113),Z1831,Z2856,(R Z3905 u27 27)⟩,⟨Z1050,Z2117,(R u128 Z3313 128),Z3980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
