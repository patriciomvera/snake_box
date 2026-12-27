import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2294815 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107823216) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 123709622493385) (lf 3522841)) (node (lf 11879587985) (lf 1387137825643986964) (lf 140202833862871) (lf 3490139)) (node (lf 119859250970779) (lf 175926222913568) (lf 15906726059) (lf 15033171975)) (node (lf 8265006124671624773776) (lf 7315496973) (lf 8121147479) (lf 126455380754476))) (node (node (node (lf 581639) (lf 131955757547606) (lf 581639) (lf 581639)) (lf 8707709976289488486540) (lf 122060556427418) (lf 3326251)) (node (lf 46732801155093) (lf 105565532881048) (lf 123710025212121) (lf 3457387)) (node (lf 8117414157133615939732) (lf 46734412128261) (lf 139104396091627) (lf 102264782405656)) (node (lf 29140078370853) (lf 1958095) (lf 1711436586065690716) (lf 12080578612))) (node (node (node (lf 24740152582149) (lf 17046683768) (lf 24740152582149) (lf 24740152582149)) (lf 62126769446957) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 5838675991) (lf 139100906021045) (lf 892965) (lf 3187075)) (node (lf 18144022470681) (lf 40136939708425) (lf 140203907735787) (lf 109961632350236)) (node (lf 6912532515) (lf 5704933395) (lf 3187075) (lf 12885450816))) (node (node (lf 1302673) (lf 132504104607913) (lf 139103053652125) (lf 3342667)) (node (lf 119309428072601) (lf 4362559535) (lf 991345) (lf 11543085063)) (node (lf 106113677910173) (lf 1695949) (lf 132507057660081) (lf 13892911144)) (node (lf 792726454291169416) (lf 118761551593620) (lf 3178765) (lf 16912449603)))) (node (node (node (node (lf 1327238) (lf 16913129596) (lf 1327238) (lf 1327238)) (lf 59926672416781) (lf 1008925627905638600) (lf 3391773)) (node (lf 82814444134824463330082835) (lf 103366442524820) (lf 140202699612319) (lf 3277151)) (node (lf 10478164982626875818004) (lf 106115490054320) (lf 1941613) (lf 16107044871)) (node (lf 10699336765825203077155) (lf 14832738501) (lf 974935) (lf 139649520484396))) (node (node (node (lf 1630343) (lf 131956428636256) (lf 1630343) (lf 1630343)) (lf 385063) (lf 53332555816989) (lf 3178801)) (node (lf 83418980840616371454885892) (lf 103366643761306) (lf 123710025113761) (lf 3342703)) (node (lf 270367) (lf 13691846853) (lf 139104396091565) (lf 13892780056)) (node (lf 3557138469) (lf 62128917192721) (lf 16980345020) (lf 12482797626))) (node (node (lf 9887797112474236461060) (lf 91882494582086001678942224) (lf 139103053766869) (lf 3473729)) (node (lf 1253401) (lf 106115557138605) (lf 1892455) (lf 3416479)) (node (lf 18143888220177) (lf 5436416009) (lf 140203773485287) (lf 123155772080156)) (node (lf 1035923583082487942) (lf 1744981) (lf 3260675) (lf 126456722931776))) (node (node (lf 927837191354318982) (lf 8855301943827497320592) (lf 9298154428528259072156) (lf 3277139)) (node (lf 7969822186296669536392) (lf 532511) (lf 991273) (lf 12482723847)) (node (lf 123708011454623) (lf 1925339) (lf 1085498367919390896) (lf 11275272232)) (node (lf 1400875) (lf 12618104422856248672278) (lf 3211535) (lf 117661166649416)))) (node (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (lf 11068532857727317475340) (lf 6376104027) (lf 3277089)) (node (lf 46730922074131) (lf 319511) (lf 9371950412022486253726) (lf 3440993)) (node (lf 121506572230805) (lf 869298094524989600) (lf 68726792478765) (lf 16912449543)) (node (lf 11476983971) (lf 8707854109071898083468) (lf 8389615707) (lf 109963242962996))) (node (node (node (lf 40134926082057) (lf 131956831289446) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 68725987057749) (lf 3473717)) (node (lf 117110136348821) (lf 103366643761306) (lf 1013431976714764448) (lf 3424627)) (node (lf 10805829787) (lf 98530627489893313900199942) (lf 1080994218401956012) (lf 10201530392)) (node (lf 99517413499043) (lf 132506252353741) (lf 2089087) (lf 116560715481146))) (node (node (lf 112711552868493) (lf 132503030849705) (lf 139103322218709) (lf 3227973)) (node (lf 10330320810210796666888) (lf 139101174472877) (lf 130857387475110) (lf 3539325)) (node (lf 53330676293661) (lf 972891882211819716) (lf 8855513644349823500462) (lf 138548935098396)) (node (lf 22542605918217) (lf 1531274456545771540) (lf 3350935) (lf 139650862661696))) (node (node (lf 3288473613) (lf 3557187603) (lf 69825498701915) (lf 3473749)) (node (lf 32437539397651) (lf 483375) (lf 7583899689) (lf 1105987)) (node (lf 106113677893777) (lf 6241787981) (lf 974931) (lf 105564659515436)) (node (lf 10994736881380318609451) (lf 122060287959190) (lf 3326223) (lf 138551887888456)))) (node (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 130303739076749) (lf 104576584825608357357961242) (lf 3227943)) (node (lf 29139004497941) (lf 106115288703129) (lf 1585320401457348640) (lf 3424613)) (node (lf 121508719763613) (lf 1613893) (lf 68727060930605) (lf 85772107743256)) (node (lf 29139809902627) (lf 909391) (lf 2072701) (lf 117659824472116))) (node (node (node (lf 110512261177481) (lf 16107110512) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622121) (lf 68725718556749) (lf 3408183)) (node (lf 1677910035) (lf 106115557187741) (lf 1925351) (lf 3424633)) (node (lf 14966579355) (lf 963883583378350214) (lf 110620845065368920025317422) (lf 94568469331996)) (node (lf 1368103) (lf 132506252353681) (lf 2089182) (lf 131953878499386))) (node (node (lf 112161730035853) (lf 106114751766673) (lf 139103322218653) (lf 3162443)) (node (lf 1261025489527668744) (lf 139100905971869) (lf 843817) (lf 10201653272)) (node (lf 53330676293649) (lf 972891882211819656) (lf 7583965233) (lf 102265856147496)) (node (lf 97318121808009) (lf 121510599237829) (lf 3547567) (lf 15033172035))) (node (node (lf 3288604689) (lf 1482805) (lf 105785658223678075989245982) (lf 3408215)) (node (lf 120407194837147) (lf 1040415) (lf 7315742763) (lf 14227767303)) (node (lf 123705863905425) (lf 7315497029) (lf 679987) (lf 13892943916)) (node (lf 102815948431523) (lf 119311441764553) (lf 3375385) (lf 15033172047))))) (node (node (node (node (node (lf 286739) (lf 983119) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 123709622493337) (lf 3195163)) (node (lf 7674638256168252833928) (lf 169328347742228) (lf 123710025162911) (lf 3244381)) (node (lf 1286173) (lf 106115557171361) (lf 1958123) (lf 15033491552)) (node (lf 1335331) (lf 14027432133) (lf 991351) (lf 131952938975276))) (node (node (node (lf 1122439) (lf 14362280022) (lf 1122439) (lf 1122439)) (lf 8707709976289488437388) (lf 1810525) (lf 3391789)) (node (lf 29139004465157) (lf 101716906541208) (lf 123710025212113) (lf 3211631)) (node (lf 8117414157133615939724) (lf 5704818693) (lf 132507057873069) (lf 105563317338136)) (node (lf 29139809902597) (lf 1712209) (lf 208915598770268) (lf 138550545711156))) (node (node (node (lf 24740957921293) (lf 139654889193596) (lf 24740957921293) (lf 24740957921293)) (lf 35737416572945) (lf 123709890978005) (lf 3375425)) (node (lf 84023517438318590189256710) (lf 103916399599773) (lf 565285) (lf 3219847)) (node (lf 35736342749209) (lf 4899528713) (lf 140203907735783) (lf 10469629980)) (node (lf 88859811084653856798556166) (lf 6107619411) (lf 3195139) (lf 109964048269376))) (node (node (lf 1302663) (lf 132503030800529) (lf 9298167940976811344076) (lf 3178833)) (node (lf 6789122479188201341064) (lf 4362559519) (lf 925769) (lf 11543830572)) (node (lf 123705863954589) (lf 1794253) (lf 132507124990160) (lf 116559507521576)) (node (lf 828755251310133384) (lf 120960574849172) (lf 3195149) (lf 17046683715)))) (node (node (node (node (lf 872488965) (lf 17046683727) (lf 872488965) (lf 872488965)) (lf 11068262641749675245580) (lf 977398781112287384) (lf 3490077)) (node (lf 1220629) (lf 101167217803412) (lf 140202699579551) (lf 3318163)) (node (lf 10478164982626875817996) (lf 106115490054304) (lf 68727060930667) (lf 16107233392)) (node (lf 11208532131) (lf 15906480325) (lf 25233924214) (lf 102266661453876))) (node (node (node (lf 1122313) (lf 15033368672) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 68725718605909) (lf 3375413)) (node (lf 99516339658901) (lf 12617998506) (lf 123709890896033) (lf 3482023)) (node (lf 253979) (lf 14228750533) (lf 132507057627309) (lf 117657945423896)) (node (lf 3557072901) (lf 101553901283135817486237712) (lf 139104060407996) (lf 109963645616186))) (node (node (lf 9887797121270329483268) (lf 106114751783085) (lf 121510733455517) (lf 3506497)) (node (lf 18143619768341) (lf 106115557138589) (lf 61029808136231) (lf 3441021)) (node (lf 35736342732825) (lf 12101424440460528091144) (lf 131407411994799) (lf 126454307012636)) (node (lf 1035923583015338118) (lf 51132995624981) (lf 3285391) (lf 131954281152576))) (node (node (lf 1187857) (lf 434227) (lf 9298167940976408625308) (lf 3375445)) (node (lf 7969822190145161576584) (lf 1040449) (lf 598057) (lf 12483354682)) (node (lf 88521223381137) (lf 128657491869900) (lf 132507124760752) (lf 138549740404776)) (node (lf 58827026571307) (lf 12618104419007622332438) (lf 3244303) (lf 126457259802696)))) (node (node (node (node (lf 2483134469) (lf 126458065109076) (lf 2483134469) (lf 2483134469)) (lf 11068532859376786243596) (lf 6241869907) (lf 3359011)) (node (lf 29139004465171) (lf 974871) (lf 1843297) (lf 3490145)) (node (lf 121506572230797) (lf 565315) (lf 8389533805) (lf 16912539772)) (node (lf 1368227) (lf 663631) (lf 8389615675) (lf 12080242740))) (node (node (node (lf 79791760605864921497911300) (lf 15436021862) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1071953480082866342) (lf 53332555767837) (lf 3506485)) (node (lf 98966516727957) (lf 12550750362) (lf 1013431976714698912) (lf 3252619)) (node (lf 10805829783) (lf 98531217785703672605851654) (lf 1135037413930401964) (lf 138548666662936)) (node (lf 99517413531813) (lf 132506252353737) (lf 14093884496544902529118) (lf 117660227125306))) (node (node (lf 112711552966797) (lf 132504104607919) (lf 123709890928797) (lf 3211591)) (node (lf 1261025489527685140) (lf 139101174472861) (lf 925799) (lf 3359103)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 1974385) (lf 139648446742556)) (node (lf 26940786647049) (lf 1531270608053633044) (lf 3416479) (lf 13422362691))) (node (node (lf 2214731785) (lf 483379) (lf 69825498701911) (lf 3490133)) (node (lf 50031738724379) (lf 483359) (lf 8120770601) (lf 13422878792)) (node (lf 123705863938193) (lf 7315529805) (lf 974899) (lf 11543273516)) (node (lf 10994736881380318601250) (lf 118761685827734) (lf 3358995) (lf 14227767375)))) (node (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 6936768500368374268044) (lf 14967087323) (lf 3309863)) (node (lf 46731190542357) (lf 101716973658265) (lf 12986944728738600452128) (lf 3457381)) (node (lf 121506572181645) (lf 46734412161093) (lf 8389501005) (lf 92369177608216)) (node (lf 29140078338083) (lf 1712335) (lf 1711436586065690716) (lf 123157382692916))) (node (node (node (lf 110512261243017) (lf 138554572243056) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 68725718556701) (lf 3506487)) (node (lf 47830433718291) (lf 139101174472891) (lf 1892515) (lf 3449251)) (node (lf 14966579351) (lf 1035941177416278150) (lf 110621361578709332567638062) (lf 98966515908636)) (node (lf 2751782947) (lf 8265082710607389065360) (lf 17114710238) (lf 12483231802))) (node (node (lf 139271) (lf 132504104607917) (lf 139103053717709) (lf 3195211)) (node (lf 119307280507017) (lf 139100905906333) (lf 7584145449) (lf 10469212167)) (node (lf 87045020344130017658339344) (lf 972891882211803272) (lf 132507192107217) (lf 105564391079976)) (node (lf 101716705222793) (lf 121510330671253) (lf 3178761) (lf 15435874371))) (node (node (lf 5436219409) (lf 169328347856932) (lf 123710025195735) (lf 3424599)) (node (lf 120409073885339) (lf 11732696719620588290078) (lf 13355992209000642732074) (lf 14228185172)) (node (lf 123708011454617) (lf 5167947789) (lf 1666398940255895602) (lf 116559775957036)) (node (lf 129205167038635) (lf 123709622509769) (lf 3408153) (lf 15435874383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695864) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 119311307448473) (lf 3277083)) (node (lf 1812127763) (lf 846777897163456660) (lf 140202833862815) (lf 3277149)) (node (lf 51129505521677) (lf 106115557105825) (lf 16040943787) (lf 15435874311)) (node (lf 2617548835) (lf 14832771277) (lf 8523800663) (lf 11543707692))) (node (node (node (lf 1237127) (lf 138552827412566) (lf 1237127) (lf 1237127)) (lf 401455) (lf 53332555817045) (lf 3457325)) (node (lf 46732801187861) (lf 105565532782744) (lf 123710025212065) (lf 3244399)) (node (lf 8117414155484147122316) (lf 97926090784102505085681668) (lf 139104127639725) (lf 10201096216)) (node (lf 3557105701) (lf 62128917192781) (lf 16980476124) (lf 139650057355316))) (node (node (lf 24740957888517) (lf 62126769446953) (lf 139103322218715) (lf 3408193)) (node (lf 86871620378758) (lf 139100906021037) (lf 7315431461) (lf 3375485)) (node (lf 53328528793625) (lf 44535120437257) (lf 132507192058031) (lf 116558702215196)) (node (lf 127004935774371) (lf 5839151123) (lf 3227907) (lf 13893107776))) (node (node (lf 1433735) (lf 132504104607889) (lf 8265136760400524181660) (lf 3342673)) (node (lf 7969714099905612644488) (lf 8523358267) (lf 925737) (lf 12080021511)) (node (lf 106113677910169) (lf 1925325) (lf 132507124990128) (lf 117659019165736)) (node (lf 828759099802173576) (lf 1761367) (lf 3244301) (lf 13893173320)))) (node (node (node (node (lf 1409359877) (lf 17047347326) (lf 1409359877) (lf 1409359877)) (lf 11068532859376786292772) (lf 1008925627771322520) (lf 3522845)) (node (lf 15944596496403) (lf 103366241058964) (lf 8265145767599913156766) (lf 3342687)) (node (lf 10478164982626875768844) (lf 106115489988768) (lf 8389501035) (lf 983047)) (node (lf 11476967587) (lf 15906611405) (lf 8523849851) (lf 105565196386356))) (node (node (node (lf 22541666164741) (lf 138553498501216) (lf 22541666164741) (lf 22541666164741)) (lf 11745452199) (lf 68725718605853) (lf 3391797)) (node (lf 117108525703317) (lf 12617998490) (lf 123709622460577) (lf 3359091)) (node (lf 253975) (lf 1630279) (lf 139104127393965) (lf 126454038577176)) (node (lf 95119098552483) (lf 123709085556937) (lf 139104060407996) (lf 12482895930))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 139103053766813) (lf 3522881)) (node (lf 18143619751945) (lf 139101174472885) (lf 13208400242012120989734) (lf 3473789)) (node (lf 53328528777241) (lf 114912455598217) (lf 140203773485231) (lf 131951865233436)) (node (lf 1384489) (lf 51132995510293) (lf 3293443) (lf 12885884992))) (node (node (lf 1140957193) (lf 3959857203) (lf 1826911) (lf 3391829)) (node (lf 7969822190145161560200) (lf 8523358255) (lf 8121098313) (lf 12885426183)) (node (lf 106113677893785) (lf 1679437) (lf 132506990543024) (lf 98967589650476)) (node (lf 58827831877675) (lf 12618104422856248573974) (lf 3260687) (lf 131954818023496)))) (node (node (node (node (lf 2483200005) (lf 131955623329876) (lf 2483200005) (lf 2483200005)) (lf 130303739125901) (lf 6376087579) (lf 3457315)) (node (lf 46732801122323) (lf 1396180759026647062) (lf 53332690051105) (lf 3514795)) (node (lf 121508719730843) (lf 581699) (lf 7584194605) (lf 17046683655)) (node (lf 1400995) (lf 647239) (lf 8523833403) (lf 13893009460))) (node (node (node (lf 92919001391241) (lf 138553901154406) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 68725987057741) (lf 3522869)) (node (lf 116560313385109) (lf 106115557187765) (lf 1013431976446263456) (lf 3375481)) (node (lf 14966595743) (lf 98531217821735768159698950) (lf 1135039063399170220) (lf 139648178307096)) (node (lf 94569275629730) (lf 123709085524113) (lf 17114710238) (lf 123157785346106))) (node (node (lf 112160656195725) (lf 106114751766697) (lf 139103322218701) (lf 3227975)) (node (lf 1261021641035644936) (lf 103915996946589) (lf 991335) (lf 3383707)) (node (lf 53328528744465) (lf 936859236700815496) (lf 62129856716849) (lf 94569274638376)) (node (lf 101716168335525) (lf 12544200348022960848916) (lf 3449251) (lf 14227767363))) (node (node (lf 3288473609) (lf 417827) (lf 105785658228184424664121374) (lf 3539285)) (node (lf 10404369013426501148690) (lf 1040443) (lf 1925227) (lf 1105999)) (node (lf 123708011454621) (lf 5436448781) (lf 1007699) (lf 109962706092076)) (node (lf 96218878664867) (lf 122060220711062) (lf 3227925) (lf 14228774996)))) (node (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 14832853147) (lf 3195179)) (node (lf 29138736029701) (lf 106115288604825) (lf 1585320401457250336) (lf 3359079)) (node (lf 121508719730837) (lf 5704851525) (lf 8389500973) (lf 94568200896536)) (node (lf 3020202019) (lf 1695943) (lf 208915598884972) (lf 126455917625396))) (node (node (node (lf 756688309946753158) (lf 139654083887216) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416605737) (lf 68725718491165) (lf 3522871)) (node (lf 2080579607) (lf 103916399665325) (lf 15705358498) (lf 3506553)) (node (lf 999887088878043286) (lf 1035945575865442438) (lf 110621361578709332299202606) (lf 102265050841116)) (node (lf 3154452519) (lf 5839167571) (lf 17114710238) (lf 138550948364346))) (node (node (lf 9961593105864873607174) (lf 132503030833297) (lf 121510330736797) (lf 3244363)) (node (lf 101715094446217) (lf 9298010295745849426076) (lf 8121016393) (lf 10470088732)) (node (lf 87046201075363972919820304) (lf 745549) (lf 132507192107185) (lf 11274838056)) (node (lf 6789194545579406164104) (lf 120960776315076) (lf 3211529) (lf 16107044931))) (node (node (lf 10805715081) (lf 169328347856916) (lf 140202833862875) (lf 3490135)) (node (lf 102265185861787) (lf 1581121) (lf 16040960235) (lf 14362001415)) (node (lf 123708011454609) (lf 7315628109) (lf 8523817079) (lf 117659287601196)) (node (lf 102816082649251) (lf 123709622509721) (lf 3424537) (lf 15436734566))))) (node (node (node (node (node (lf 1335431) (lf 16912449615) (lf 1335431) (lf 1335431)) (lf 26941055082509) (lf 123709622395033) (lf 3326235)) (node (lf 5570224147) (lf 103366442524836) (lf 140202699612375) (lf 3211615)) (node (lf 85837127537679366701088780) (lf 869298094524989600) (lf 1925291) (lf 15436144742)) (node (lf 2885984291) (lf 15906513101) (lf 974951) (lf 138550008840236))) (node (node (node (lf 1368199) (lf 126458870415456) (lf 1368199) (lf 1368199)) (lf 385067) (lf 68725987057755) (lf 3522861)) (node (lf 46732801122309) (lf 1531963) (lf 123710025179297) (lf 3285391)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 139104396091597) (lf 109961363914776)) (node (lf 29140078338053) (lf 62128917192777) (lf 16980476092) (lf 105565599039546))) (node (node (lf 42334217805837) (lf 62126769446929) (lf 123709890977949) (lf 3440961)) (node (lf 117658348609670) (lf 139100906021021) (lf 195720318058532) (lf 3391869)) (node (lf 53330676293663) (lf 4899512329) (lf 140203907735727) (lf 117658213859356)) (node (lf 127005338443943) (lf 102157552558725185994768402) (lf 3252619) (lf 116561118134336))) (node (node (lf 1433759) (lf 8855234388183685070992) (lf 9298167940976811344028) (lf 3227987)) (node (lf 7969822190145161576596) (lf 532527) (lf 991305) (lf 12080701492)) (node (lf 123705863954585) (lf 1794255) (lf 1085498367919390896) (lf 126455112319016)) (node (lf 828759099802157192) (lf 12618104422856248672326) (lf 3162383) (lf 116561655005256)))) (node (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 11068532859376786292748) (lf 1794139) (lf 3178785)) (node (lf 29138736029715) (lf 417815) (lf 9371954918371161129118) (lf 3408225)) (node (lf 121506840682651) (lf 106115221553312) (lf 7315742765) (lf 1106040)) (node (lf 1351843) (lf 14832738445) (lf 8389615723) (lf 12080144436))) (node (node (node (lf 22541666230281) (lf 139653010145376) (lf 22541666230281) (lf 22541666230281)) (lf 16040452267) (lf 53332555767885) (lf 3424565)) (node (lf 117110136316053) (lf 103366643761306) (lf 1013431976714764496) (lf 3391859)) (node (lf 778271) (lf 56630687899719) (lf 1135039063399415980) (lf 131951596797976)) (node (lf 99517145063587) (lf 132505178579145) (lf 139104060407996) (lf 13893058618))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 123709890928845) (lf 3547567)) (node (lf 10330320810210796666888) (lf 106115557073053) (lf 16040911047) (lf 3506557)) (node (lf 35736342732817) (lf 119311039013001) (lf 140203773452463) (lf 10469965852)) (node (lf 26940786663461) (lf 1531274456545771588) (lf 3326211) (lf 138551351017536))) (node (node (lf 2214731789) (lf 3557187619) (lf 53332690034775) (lf 3424597)) (node (lf 1269787) (lf 8523358239) (lf 8121098281) (lf 12886007872)) (node (lf 123705863938201) (lf 5436448837) (lf 1007735) (lf 102266124582956)) (node (lf 10994520702001000833058) (lf 122060287959238) (lf 3293455) (lf 13422755912)))) (node (node (node (node (lf 4630814725) (lf 14228062292) (lf 4630814725) (lf 4630814725)) (lf 130304812884133) (lf 6107586587) (lf 3522851)) (node (lf 15944596496389) (lf 106115288703145) (lf 12986944728738600452128) (lf 3539297)) (node (lf 121506840682637) (lf 680003) (lf 68727060930637) (lf 17046757502)) (node (lf 1351717) (lf 778319) (lf 8255266875) (lf 116560312827956))) (node (node (node (lf 110511187435657) (lf 139653412798566) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622125) (lf 68725987057693) (lf 3359031)) (node (lf 1237015) (lf 106115557187757) (lf 1013430876934635680) (lf 3408249)) (node (lf 10671579287) (lf 127008023060679) (lf 1957999) (lf 92369446043676)) (node (lf 98967590576290) (lf 132505178546321) (lf 2089198) (lf 126456320278586))) (node (node (lf 112161729937549) (lf 132503030833321) (lf 123709890863261) (lf 3490121)) (node (lf 1261025489527685128) (lf 139100905971885) (lf 843849) (lf 10200743943)) (node (lf 53330676293657) (lf 972888033719779464) (lf 62129722499121) (lf 98967321215016)) (node (lf 101716168335497) (lf 1531274456545656852) (lf 3514795) (lf 14362001475))) (node (node (lf 5435957257) (lf 417811) (lf 105785658228184424395685918) (lf 3359063)) (node (lf 102815008792731) (lf 1040431) (lf 7449976939) (lf 1695879)) (node (lf 106113677861009) (lf 6241755205) (lf 1007667) (lf 11543371820)) (node (lf 102816082665643) (lf 123709622509781) (lf 3277079) (lf 14362001487)))) (node (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (lf 8707655931444491223180) (lf 14967070875) (lf 3309867)) (node (lf 46730922074117) (lf 105565532881064) (lf 1585320401323032608) (lf 3359083)) (node (lf 6936696433977169445004) (lf 5704884293) (lf 68726792233005) (lf 98966247473176)) (node (lf 3557072931) (lf 1827023) (lf 208915598884956) (lf 131953475846196))) (node (node (node (lf 1155085) (lf 16912449656) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 105180088500219139439820828) (lf 3277119)) (node (lf 47830836387863) (lf 103916399665309) (lf 892997) (lf 3539321)) (node (lf 1318945) (lf 1646665) (lf 132507192090855) (lf 10469531676)) (node (lf 6912548903) (lf 6107603027) (lf 3162371) (lf 139650460008506))) (node (node (lf 1187975) (lf 106114751733905) (lf 139103053717661) (lf 3260747)) (node (lf 119307280490633) (lf 532539) (lf 8121016361) (lf 11275395112)) (node (lf 88521357631641) (lf 12175328519692063703106) (lf 132507191877809) (lf 109962437656616)) (node (lf 828759099802173604) (lf 120960776315028) (lf 3227913) (lf 983107))) (node (node (lf 11879456905) (lf 1387137825643986964) (lf 123710025195679) (lf 3539287)) (node (lf 119857371906203) (lf 4362477601) (lf 1941739) (lf 14362402902)) (node (lf 7084274890716363292816) (lf 6241755149) (lf 8121147495) (lf 123156845821996)) (node (lf 129205167055019) (lf 119311441666201) (lf 3490073) (lf 16107044943))))))
set_option maxRecDepth 524288 in
private def p2294815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2846131803903c916fe36085bf00091946359865082b70284052815a941f030406a491d807607922efc6b30bbd23ce47983ce8cf7126448e867a941b09ac04c80d0941709541844a0984fa281e45483d0940b162c35b86c90cda02944f386849407164c330c4370b3d0d7e330835e940302844fd49ff89fa15aa4fec2bd051927ee4fb80d881a327dc06849f984d60a522ffc5ff0d2a1af42c549f78bfe1a54319827c9267112421046c792661b1a4fac2df0f7d27ce04580d893e310c41e849ef8aea0f424f6c0bd0172171a4f5c62d0cda27a613f89e78af20f424f2c46d07e9278e2d08997932e0f424f0c259049601a24efc14d093d277649685fe8c03144c2ce45fd8d7617f22ecc5d90c0117a62f4805c93b722c406c413981620a22080c139020100c604d80308cbb19741af48af915e19b24ecc3bd079d275e24a80d293ab055c06949d38866273a4e8c2450601125e2368496922f0c7448b49cf863a0f5a4e6c241060100c60a6803101b1272e045812690d702841e9468590d6162a32fc6850b970d7c2e5865e9393014c11149c78d2a17fa437c86f0bf922960b388a4938b007400f829490b3216413d49c381420a0a33bc6d50ced270620e80fe937f05dc12f829d061d18fe2f686a70c7d26f609a89bb810201a24dcc9a7090a16ea4dbc541136b14842b149b38afa162a4d8c19704f526be43986c4935b094403449a993521b744d5c4bb001126a626a874a91a300ec46849a784ca094c03449a58a421966293836a8b83170432c835e934716342ce49a18d761b2a4cfc139083e123a4cec3bd07d1266e0d287a09333151c128856a845708c411581e4932f1b2c337c6bb0cdd260e12a8982932b101c4bf499383f20aaa4c8c5770b3d26160fb8984931f07a415542a9855205844c6c1f700d1196e32d835e93170af4156460b890a16e22ebc5d70c1526261368280930f12042dc498581ee01a24c1c1ad03b9260603a894092b702b44ad497f82de03924bec3f30dfd25ee15581fd0011225e44b82aa92f304c4156497781560a224bac45f12e70b1c2d44971913a01a227cc20b042613e40f9496f83f20aba4b6c2d90b5125ae4a6832a875b0eb425b496988be259e16985a88ba7174c31645d58baa1ae44b245d38ba61adc4b2c5830b15258e0f2818b03cd258645483d292bf07e410e495d84a207924adc45f07bd25664548280921f14a448746098d9218222d7c5290b5d255e21185a492ab095c294856c92a716042c54951895e12dc09a817e929f06cc12b81e6929b0e2c1c485a491e306cc478494b8a8616da4a4c2831187230c3164947866e0fca461c5d3118525162c689438a3a16724a0c583127f248c180493d887624ee2c9859e927315d42cf4937925e24d631689338ba624c635b858a91a3079446881e691eb06cc47a492f84d609fa496c6950d9d18362ec860c8c4b1aac312492b849e01a20dbc1e703ca062c0db4929835e0a1a493c4d50f91249626988329247191c490c5d50d72162a48fc35906ae0e0c195491d8baa1a4248dc437021924660bd80e4922f0ef41e949158a52169a489c4e10e5d244624083f0921f0b442d3490d88761682301c6c30c05242e32286238d92188a484c70b0011241e3878008920b23cc1eb490384aa06cc14b81dc9203240412a82570f9524063b882610f0523fe373800891fb215c32248fb8dc6002247cc43307ad1876361861c91ef0a7412a81dc91eb0b2414348f390c61ada478c2d7050d21e643c860891df0ecc1ac48ed85361e82475c405102d23a637d87f500d1239e1d984b691cb1bbc00446998d761a62471c6eb0011238616685a891bf175433783d691bb0a6414d875a91b70a6c3b448d9890216d246bc2610ad5235609c80fe91a70e2419448d183160022467c05d06be17a4361865a919b117c2d448cb88da16e2464c8770601231e32586938d2a1a4a462c4990d8e1b2434748c38c8a0c02460c40307bd18f62ec863c917f10cc0a884988da71b5436948bd8d761ae245dc137018922e62398498916f117c2d648b588ae111c1b546358bb218d2459c0d5116318b4457c6c90bf522b62bd859f0d5a1b5436248ab91561b2c2ea862f0cde09ec26183ce9157167c2d18577098212fc13d83cf115321fc31948a78876167a452c17900d1228e356857a914309840b2830e913f017401985e70d82176a44ec0f70559226e058828c91330afc146489783f200222f8c4230b45174602e85d10be1225621b84989127068413d4891809a020a447c1a904f506460c881ca911b05a40be8068911714242d0488984da221e0d2827a910b0ef42bd488384da168413e888190ba1b2a43fc5d70ce521f6136827c90f7110c227836a90f31b2432248778c8a21d636486c68d3b1b5434e48738daa18da438c18f097921be35d86468b8f001402e85c30d8617a22e2c0050b8e1712436c6310d371aac34d486b8d6e174c316827c90d309b413d486784d609ea432c26b04f919362ec864c90c71b243364861800a0d7c2e286b30cb9217e22885a490bb1754317485b8b2616722e7c0050ba2173a42cc6b710af1b24316485580ba09242f386c10c51214e0b9816300d1214616781750619213e2a385b6909b06bc004484b863a0f3a0c6c18d001121262c480c107d5211e226846106d5211627084d51061) (ReplayFast.packedGroup 6 0x37408b816b02be263411040dd88ce0b0c377898514da00d42318385137100de2b984230ee2037401b81110b0604743c1863f0e39047621188510b16281435c86b70e321d3435d86c901420472428c27910a2095415182cf02ea0c2a4d0c25904960b3c03480f7055e07ec45a463f8142162c35c86b70d761b2408ec6cb0cda0f442ba863e82230374211858302221e0c53785990792290c08e8a72913b15242db411d880e0a7401d80ed023a0c2a088c58302211cde0528a268223044421180dd13420954502874d09de1cda088c0dd1342095452081111139290640084ef0ec104464d0824b04b20b3c064896f020604424d0c42312f721444b882b70b16281435c89a10e7925c62cc83c914860c32088ca6b116a0444445c1fb055d133e512880c88d3295445a4367814a21921b0c36106ce11a208fc39f073612d201bc5730ee20374211803712f6160c08f84230b161ae435d86cb127616641e48467059e234444582550496298c4b884ce9117047c445825f89c21c2a08fc5990792119c167827902e209640268a4104ca047c041841d070a118a01bc5990792234423385730ee2037421180370dc61e0c2c1858b0d721aec365893b0ede29d412f8a730572093c4b8425f84be29ca53ac4230ae61e0c2c1858b0d721aec365893b0ede16641e484670572290c183829d14e713bc3aa463f8a26166a01bc59907921dc4233857301ba0b3c01b863f04aa092c2c18a7292df25bc0344a7394c6108c2c586b90d761b2c49d8599079223442338069099e25be07b896e8c7f15cc3b880dd0b320f2423382cf14860c1c14e8a630b0629ca17dc2fb0c7e01722f6c6a70bd929ce2cc83c90ee215cc06e803708ce0b3c5218a75060e0a7444ec4231139298e38584ef0dbd22762c586b90d761b2c49d84cf8f7213bc3ac40378b320f2423382cf1486096401b804d01060e14231841d023e160c2cc83c908ce099608d858a81bb108c1e4859904f2133c23380dd12f6096c1678265004629042c1889c948305c401c82a3062125ee38e89378b06259405086b90d6e24dc35d86c90d9619b45314265899e03742cc83c908ce09e412d82cf04ca0a8c184489d84b6222a132c5990792119c132825b0846160c2c5888b0d6e009c36c86c903c20284448c19713d5222e2cc83c908ce0b3c211858b0d721adc35d86c90d9619b449d811b05521c840508a63126d0aa623382cf11a2261408782a882371adc364866d0d721aec36584230116046c4f583d1032e15d4445822284cb096c0b8889081bb16641e484cf11a2119c2118265004629cc2c1858b0d721aec365893b0ede0ae406e8885913a269a06ec5990792119c21185830b161ae435d86cb12761dbc15c802314da118c1c780371486234418380dd023e03dc4bd806884cb16641e48a43099e23442338423110a29cc37187550b06162c35c86b70d761b24365866d12761dbc15c8a410efa0ef418683d104ca269c04580f714ef047c1c78056948316641e48a4109be1e0253ac467130a04444b7c96f001126165368985071a118a4d0c9a1127529ce2cc83c9099e119c5218a7184b60b3c186498591a2119c5368463071e047c4c2822094db10741564a6387a20f5c2ba84c50b3523461b0836708c522461db8890910b098414e88d0899f0f244428a63099e29c42118279054629cc0ba8a6d143529ce12d830e94e3096c1d985991486101c25a841b148926e6041838f009a11a2267ca6304b60ecc2b68523099e00ec53884231435133e12d8a63076615b41c683c913720fec19584cf06a929c645a8a6d814a028438c44cf8ad600a4267833c93730cac1ad4885937229343c446ad8daa1ab444249b9884629b42c189b914df281439c4a6d94c6160c13584230b161ae435d86cb12761a141d9825b14c2022c05280a114d6223453682b7061929b645a873c94d7009401186dd132a1b62534c5430ad526e61d987790dc6111c45a854113721de45224a67827e0c32532c10308d1298e12d8a2a94c31504291856894bf0f441eb8575097e1682446c4a5111a29762a385ba94b70a741884a5980d2092c1864a5780560d62529c3bd11e723cc2c547718ee2294a52ac1fb0555044e08982b0924f15d42cd4771949a1f4449385730792166452b84e1071a1dc43e287cb0a86148c52a836a94af13843e589010a86159c1d9838508c6295620d85bc94a713a43ad4a5189ce1d7a527c3bd07a129362118a2494971c1c0044a498b16291e18e8a289433163450c48d183ca009c4684a458ad615b41c684fd06d5290e0b6817b08cd29061ff83370712118c51fc41b07dd0e261c4838506a128f6013802909a128ee1358892947328e427984dd0ecd28e63af84df0fd528de36f84f30de528d61d0839f0b7528ce2528485061e24ae12f892a946319dc35a4a2f8d8e168a516c26b111d28ae1d0839b0ad524b62c186c68ae706a42b946738ce624b42d14a298d721adc35d86c90d9619b4317c59f0aea0f3a2b9c4230ae518b61de83ea8ae715cc13d862d0c5e1b2435d86b70d96162c2b7859e88d714742d0446788d60d8c2334a27943209f2512c58d0afa288e363859e944315e42b88684943f009401483f4943b1bac0344a1b8ae61a1413e856f143318bc4d0859e8ae715cc3638990942f14141014a158012284e0d681f90435)) (q (ReplayFast.packedGroup 6 0x29ae38087d9119d298e0a983008cbf02f406b443f8cbe10fa52cc31706260f3a52ac98502ba233a528c0a10ba52936123893e948b054c2e64a43841a082c1c080489483055c180439180a60e42404c80906d51fd63fa836a805f00bc0a480d8946b14a4296880106d528ce2c0899c94570ecc2594a278d86197250ec01d0036035a10cc219024d285e0cb828c942b0e4c1cb849c82bb0c5c18983d2822f045c0ae49ed862e119a4f5c76106d5279e31a89bd83520a024dcc78703621aaa212c3bf084a0f424d0c90709b21de24cfc4bb120d265e47e827a931b1f141b54985803a006c06a497d85b616b20d0c1a112910bbe17682ef0b9917061d585c10cc500c6018809b086617ec43189ce8f2b1e541b5497b82ae052c3a44971877a27541f485f98cee17e24b7c09b08660f4249bc5cd0caa0cca493c0c1077a18ac3198677138e21fc35889d707a116be16885ae8d931b2413f48d189ca20e23bcc4bb106502261e080b9011119663bc86590f0522ee1e083d0916b026413e48a3814209f2450c4bb0d55227e0d88286874b0e94467489191961ac2437c86f01b11d0621b8151021104de09b80c68df71f643fc87010b8d1bde11d850b119d075e0dc8295016e039e07281d701cd1b761ce86690b8d1b5623e84208d93215c31c46c384de09c42e243e3871a0e2c1f146c18b461674216843d0b1e197235dc1f90d411ace2e2851b0cb91ac62c487408d5f1c0c00446ab8e260022353c6d900111a8637d80088d3f1bfc00446958dba0022345c71700111a0636f80088cfb1bdc1b546698dea0022333c0190011196e0148008873b1bc40044191804e064219ec39d06790ce61ce833886770e7419d46418dee002219ac39506690cce1ca833286630e541984335862a0cd2199c31506650cc618a83308c43190431046078c82181a02ec68b00b9001634580048b931a9c2e443c78d660f1a30cc6b30c3117d635985f48cab1acc32a464f8d86196a2e1c6c30b85178e36185e28bcf1b042f341898c9e0622313c64f0c4d15ee35d857a8c2b1b2430a44198d2a106232bc6950cf9185e34a86568c271aac30945eb8d5617aa27dc6d509f517be36a85ee81131b54044457b8d6215ea30ac6af0af513ee34f84fa8c271a8427d44198d0210621e3c667078d17ce33483c68313185c0c445ef8c2606222f5c615031102262f9808880bb17bc02e45e78bce01722e6c5eb00b900162e680048b9317240024885873e28ca43eca2b1489214600e89ec9097006c44f453d853a22821ccc3990a79070e00f81c2878f0c5c1e3453b873214ea1d5c393075514e61cc853888f30e5c23c4475872e11d2192c313064900ce00d8032866b008419a433380420cca198c021066111de1cb84768187007406143bb873e26f201ec023007908b61cd83ba818f009406340c5804a03120c8c22d0321072601381c88aa30e842a841cb804e072a247c39f091d12461cf8490891b0e7c24647ed845e285a3f2c39f133d1dd601288ba8ee30ed40344741877a03041f445ed8bda017239bc43b0e6d1ae62c586b90d761b2c218859e8e53028443e45c38b86001238cc6c70b3919b625f83d28c7f16342be86c70b3518de23e85b88c1f0294305c26b0ba7174c13e457389020ecc1fd84ae899f10c449389f088d312cc12ec55f0b75093612e824d00d1119e36a88a286c30b0c44b431b93ce09f2154c59f11020a0a12cc4e109ce1fb2125c9970b3d046e3d78a1c822715042db411180d6233a06ec4fd0b6d00de2b980dd006e0aa206ec423049600dc06e84670222160c2c58a050d6e1c643a086c9014219b44e741118846044408989370e4d044e2c184230b161ae435b86bb0d921b2c336893b02361c82088c2cf0b06108c08887e50e4e1bcc05089a1116a162c0fd86b702261b24448821a8223160c211858b0d6e1b24336811102361ca2088c58304d6162c35a86d50c6e271435b86c90cda108c088825513421b7c37a86f10db222d405084f507ae0c6c307424b8846160c2c586b90d761b2c49d846701ba0d843d786eb08d2092c12c8069144a182c3df44698846160c4bd43618846160c50282b706c21bdc23486dc86c30adc2118583140a16641e48a43099e0d845268753061a096431f460f8cda27ac1e881a303320f041df8860899f16641e48a430c1e09642678a350c7f0adc3058a58899f183c21184cf04b2092c15b896e8c1f0adc4b84111856e160c2c586b70d9219b435c86bb0d96044445a81fb02260882088c4230a1204442cd44ed856e096c1864467806e118e27387c282270b0c08940dd806e15cc06e82a989ce1dd2132c2b9110903762c180dd084600dc2c586b90d761b2c49d811d89ce1eaa08bc11700b9037601b80dd023a0954231411d806e162c35b86c90cda03741e4811d081a099401280290e061b6405089f1077a25f2132c5990792119c167826504f20aa40b8804d060e2854151411d81ba00dc08e829d08c713a4528411d8b320f2423382cf14860c1a06ec03708461f0c2c1858b0d6e1b2433680dd0e46046e05089ce81bb037427687ca822f179c360860e81bb15cc2a980dd1202045a06ec0dd022f13cc3ad40dd8b320f2423384230b06162c35c86bb0d9624ec3d382c302361adc364866d01ba04462ba884a81bb166423382c30dde2344211859b0a12) (q (ReplayFast.packedGroup 6 0x22c645880d2965702843984b2989d21daa593c8390a2620fa592c2c313252c8e04c814b12912a7654e85a6964315bc2ce4b1f90ae21d44c8827c963b028c3614b1b91620a0a58cc0a107a10e1e2b583870ac929ce4d98a730d6d2c5e42e86cb12892c5621883d695e308bc1574a8185320a223d3c86310ea1e9a529c0fb0559258628082aa8347146c21a85a28333068c0cc85c491eb10cc05283bd141122be22485a48aab026c45745358b02294a044c091011114be29783650a6908ee123823a87270e4c2aa4771942a2bc21d2c29711e906ee1c983a4803f007c0dd40bb803a02ea36ec0a712c1047e08f87708ccf199c36e4a6f901629ba53dc74314f5272629589c8916b1644540427784da22d2044c27701111b5622186d48cb328d432c4b1381621a82588c0ab0d4d28d62928a348f5f1ebc1b54805900a0daa19ec02906790cee014833a8d9309ac05086c9052922be21d88ae961f106c2484b0d8a4a169a4a6c0c112992c2e2ba859c96130b042d44b079102168a582c061006a031c0754b038ba21a3423a4557901a0daa2aac5570aa92c064cf8832835b06b448343f3804a00a41f9433980520ce2505c4610b5513ee1688a0a83db07b427d4aff835e292a57ec471157d2bee1de843b0136278a317c86310ea18ba2f8c8750be1234e46983e095f30e8c015835495ef0e2c2b64af5850e2bce0d788fa8ce7026c21d867307a1092e21d824a95bf0b041564ad1835e1aba564c7c704821dea561c87f0d961e9a55ac1b915692abe0d786aa927b21d449e4a7390ea2512502c03b03cd15561d2855509f526fe21d8a4e937710dc46249a58b1a1982098c1311375239e40289a49137002434f865b004a0fd243dc40111cd1eae56882948f4f27bc2cd46eb85aa226a29ec5470ac911c62c78a72885310a42388498823b1eec2c1887b023a1e9c3dd87af0dd6139c26a84e10f561edc3dc826104d62814390829d007607940e389bf0a7a01a2502c0990d091ace50d819f0356024c35949af886e026450d4955885a2b0a452c1a90a3a2b2413d487b955e1d6208ec7bb0b0604743d880a504d61a143dd41d78866281208ec11d0f761ba43d48af5032e06940cf81ab0eb22be43db8afb0e42101401d8af704d62b7c13e808b0126171443d87b502a2162c37487ad0d6a1afc439864d05d20c0417582e7046a1efc2e681e100d6091c0e381d702361ee409a8af290f72bd40cf81ab0dd21ea40d2875915f21edc08e8afb0e4209ac0d4876f15be09f404985c5011600ec0cb87bb0f5e1bac3d487ad09c213043dc8257076607844aa81c70f7a229436089af10f52bee3dd809915ee09ac3424af989aa1eea56fcaf710ae1adc56f4af78b061eea57ac7bb10ce215c35b858315bd21ee3dd84050076160c07281d705d61efc2a184d109720f7c19b85bd10f6106c09d848c95e7150c2de413381da04cc0744af1844a127c24c807b025e173208ec11d0f752bbe0cf81ab0d86170c049827c95db067c2e24aeb88c2149c2d64ae98a862362571c17115c52b9e130829703bd2b963d788469393095c4e44ae382c201a2570c4e10f750fbe1fc83ee94ef29dc0904adf8b161eea56ec5210b4d03e607c842090f71ebc43d4adb84ae159256cc87504911bde0cd8ab68c53061413d424985ce0ba42e885e70c521bdc213843504760d7c1248ad78b1e14442ce46f78bce18a42cf85a30b1e164437b88cf0a3e09221a0c34110952b56344847893e30c7c541493990ea218c218893913e122ce060826b014222cc4514ad3848e1bde28b86f68b8f1a1c23a41bd884e10d432741bb837a06ec2e34aaf89b22aba568c1d101a92b3e0ab8acd88621262565c41b10f92abe55787b6959315dc2ce436f86de233a563c4270b452b162138ac38b22167a560c5170b452afe2cf859d06fa109c32e4abd86020ba41738159119d2a961218aa495770cbc1f549db93b60a0a55cc28304f602743614ab78bd217342e186c3011e09f2503c4310637028450386d10d9618d4337831a940f02844c8859f114615d4503450b8a162ada11dc23b0dee233c55bc58f0b392316462859e956b00ac0f24ab3829a22524e8c15713a12ac628989a2955f12ec47143a7874e1272556c08b07c103161f980c507dd2aae29685ac818b04ec06240498bce17840244aa9848e0c02553c3bd07cd2a960ac8300875311241ef43a587520e92551c52905ae169a550c09913ef27dc0694a9f82a2126a443c26b110d2a761c685a89537108c2d449cf9152273a33cc3bd07a20f9c43186788caf195c3194a9983520a0a457c14b07a222bc069494d829a034a469c8d307bd0ca64a68328952f0acc15582b901fd2a562bd86ca9527055c500487790ee1672437c09d12920c04007886e952306ac13f4961801e00444b049ad84c626b2547c1b3057a0a1a1a9c31906a525864b0827e8bc70424086812b0096178c2f44a8d86520f723b8c4b1096e12143b840bf888611f425840bb817e02ec2e34a8b84ea09dc2e14a89815e27f233dc67b0d61232646485a28b0b161423985b2950f1674440827a950b096c164831095030efc2158a810b3d2a0e21888df8b36237c3654a818d9619bc1e74a6b8ff229aa53fc2a5050929f62a085b494f71b6c39f88ce94f308f45204a7588622892539c50d0b3929be38a87e3119d) (ReplayFast.packedGroup 6 0x14441af4c398632131a61bc2bd112d2ff60ab86450bf61a3c52080d701a601e45fe4391876214ac1c84b8988862e2261ac9ad12c51de648384d30ef130ce3f78c3189ae2c02617cb5f0ed125f6294897c968f2d1c4184c2d8c120432615c03b080e23ba614c2d90b59309e0d989fc86430c841eb4419877e106239fc29b0e7d30963988a0b0f41308e3c084bb11f52c760d38b1c90f3006c43c404b844a012a5dbc155176d21e603688789757267c5d54bdd92ea2f72505c29b17411b264cf86c8926f0b6c5054021804224da5e6c0391799257e15e895e83af267c0eb48ff815623fa406c2cd10192f3e1608bce9843025460fc27104f93076123814f829e0c0260dc14b0136034a603c4070076301a38ec71d0e3d306657a830093e727cc1464c1789fe12f257ac14315e9305613588a298270b042d385a9153a1484608c44506d525f622c897c981f1cec606c45912e527760a5809b13ba229a522c143148921be180864510de289a605c681050d27764ee80d2944f21d42858a26981311542d24c0782de02ac0764c0589ae20ca601c4eb0ed1300621c864e97ff10ac2cf4bc997461da2592c98f0419062e0c58906882f105c1e080f495e70b045e4471d8e420af438e46818d021d560d98af28d031a043aa47c5846e1f1257ac1530bd1085610a82ae8697055c04d843306951a060d886808e7f2a3c57a439d8ee61cfc592839c963f027c58f4bd997b21cea5dbc6470c9617f43498bb701b121e6005804886970c0443c8108866b0d2c26e83348bff1c342ff8a1c97fb00344254aeb95d61e525fdc2a505112fe630185e88f8b2b5c3e24bf790ea2b5c5134b1f805a0362513c857163e09f42158a2697bb0b1c5ee4b2383522c8a5fac5a9153a2fce536846490d70c5c18987d510d61c925f8c10b012603d21cfc2e9073d22ae2cf857511550e7e1cf8abc97db2fb43c44b07911e14745834bef85d22b5c3e28abc97db264c3454beb86da0eaa58ec19b0b8617a40ac8b17847e2502577c52717bd245e319887f122d1a1658b888e8c0b09ac34240e9853603a22f0c9a90e9d0dd62f485cd15de2c72025c49f0ee201ec58e85ed0bce18142f080f50212042c0518375040e012a5f4c18503852f9e0538323152222a41eb4be580f6127a548c0a7152124a649486a0918f231c45f4be397460a124bbc29b12ed2f86361819b04f52f7e290836a8d0b022c34248bb812a22ea5eec5a9153a169c2268bdb8a421fd25eccb2511fd257e0d8895e976f01dc24f4b7988922de203cc079176d2d565aa84d5106d06f60de85e8909b090449f40e981d200ec46940e9815e03a4145802510992f5e41984e110612f5626a8a4a88c30b1c2d485a712c211825e9c02301d12f465b8883291a702bc4694bcf858a1db25e6c3b706b12f2e5dd8b0096c32eec5b04bc9857a1e1a5e3c781178b2c945254bc3886e2c7a5e0c4df0ed52d2e5a58784977f117c4be4bbd855a27064e083de977713545dcc4d90ed12ede03d849c976b279445f492192421a42519ca33146328c42c54bb385b624525d8c315062e1f5c23983e68b2b16541368466937705444dd4baf847a0c023c8c4e70f212eb62c98466975709c40498684926f0e5449b4ba9803a008431686fc963b2c7413d4ba7964a1a82355c6ab0f0d2e962c689ba834308f40d04ba3835e241a5d0c929120d2e7e2748766933f160c4cf4b9d89ce1c9a5cdc4b906d52da61c38804933f267c5b44b998f762e5e3c28b4b0e9d2e560bb816500d12e4e3c2852b0a4620125c8c4610e9d06b60d68784971f0b7c3dd4b8d8b121caa5c5c2c50b4d2e262278804970f12ec4724a0b8a5a282a5c2c52510092e0e27387e6970314b41014461889a11844024b7f898216725bec4e70fd521b643684c696f7139c3f84b7988b60daa5bbc35116eb0c9c1b54b7389c61fba5b8c4d70fdd2dbe34d84c6969f0fe45a74b6d930e208a1d6c44f08020eb25b5c3fb09692da62c3883296cf15041b54b658b522a74224880496c713943b44b618ece12ec3404b5f89d61fba429c54700d1047e429811e96bb089455b4b5b848229025acc15701ad2d5e27584d90fd52336224832890930b6c4664847909211e2330c56f0cc10e6e1cd884692570e6c4954131873604c2571c39b15c526b61cd89ac93c30e6c4f0436b87360daa132c39b04c922361cd888c849b0e6c12649a78736269a034c39b00d1214e1cd88528d572c943554b5589761a2a5a9c44908b62012194c32907b92d4612088c311452d3e19b80c4969b2d2c3dd4a19943209ea5a5cb25120d2d2603e803c968f12ec4844997932e0c021b8c49906e212725a2c31d10d52d0e16285ac9683067c55b4aa982b22aa2320c03b11a50e6e1cd8640967f061414a45178a2e2cf621e85a2963b2c74141439b89a60e6a4bbc2d912ed2cee208859e83b307641454b398d7e162a59bc07b119d268e1608288913321d445247fd816222623b0c2bb0b4d0e6e1cd84d90c831ff425d864087370e6c3b04801847e09223e2c23f119d0e864d186cb117a26ca1cfc64f046e08fc2f4439b90020e6c1d088d70f8a0bac1cf480d852e24a21cfc3a1073e16d44064b3588622322599c75709d21e82598c12d01a51cbe40a879f0e5e281c4144b2f8ec62cb6274881693d30284218859b0da21b2c31a866f13d1)))) (q (q (ReplayFast.packedGroup 6 0x29bc0fe82bf14a60ab415580f7009d07f63eb86fd119d07c621c8344809f12042de822f0a0a1fb41b5800706da115c0348a55009e272a009c01d0296004c5cb405b93261a7c4c989870d5d012615f80418b6e0aac0ca87ec8027007417f82e70092162406083e502960c8415682ab01de07a428e87df02a6050c009809115ae168c21c870d119d004e36286d110e619dc3138ba9041e08345228af5002601045458b3e80930bac0a5815702a6050c29d8a4515ea14ec2e885ed0d1211dc29d820506421f7c42082ad05560a4c07781e90306012461d809103e21b3a024c04101222b5c60085a280831b1436880890c4e1714107801304190076020801d0182155200ec0410876026c02d82a703fa24e42b885550c8a04bc00e8301047e089426280490b0d07f6020843b0136178c02d8225098a016c11f804108760a9c175853b0092161c09685548093089421d809b0da21834084810d025608242f48603082e19ca020c05b00920c0432186450cee21d40488ad703fa010428c8b351642082c13ac2eb05d21ac406084750c5a1a1c18a864e84170bac18086450c46182432385fd05ce0ba415581e9041e083443c819713e507f621c851f1191010602d80490602191443a8ad70c8619dc02081fd0a3a2cd20fec87501220bac17486b10182162423a862d0d0e1a2418a864f08720f32020c0490602191443a80910c961a4c17582e9008210c456683cd15a9010617482e705d619b4190805b00920c04322887515ae024443186230c92191c32182050a76210430b82ad055603bc0f480890526060c0fe88c90b3e15ec28f857510c2027c02083d5002e082a0fec32105560814420829303fa001c15685fd04ea01ac03480f70e9d0a4e19083990555012602d823d044a08fc120866d05d60ba41e585870d8a1b4436586770bb219bc02483bd0182162452783eb079e035c04f834080930a4c024458781221a8c1a2c51f0b450a4e36886cb0d9e17643378693143a2964566849f0ba217a4346866508f20d742128591077e22d41d5809f068a2a2c06b8293115915ee29d80490c2e17440488c3c86430afc3a740498d9e14ec30486170ba20ab434680ef08ee07c461d88410c120aac30b853b0d9619bc36880490af6027c190457b8d8a182415680ef01120aac29d85e90c2e08142e1818307331fb42db404983d2189c2ec83990116027c02485ee87970ba402d8225047e090433682eb086210ac21c86a30d8a1b4436586cd0cee176431382750d6228745814275886214ec3048275055a03bc04442758ba21aa42f48439085610c4304861705560d7c61d81e90b1e09d41ccc1e901a6036443c8211001e06744284275813e0f2c13a857b0c26161c1cc46a38fbe1c343e2466d80b619b41128301127e19142b78875128519b64a084c500b5194e2c08a328c2f194c3ec4609854e0afc6268753130e1d222f7ca17042113162c182e90b161ad435f86b70cee17644318875143a024456b84c5145229642d183790f89131611f85d10d1a0bac218843914d611d453787c50d62131202dc05b0bde19143048225060117be21d809b05d6218c49c8a4f0bdd18261bd805a8bdf10ec304810901de262c198437b8876026c1bd85e386021914431887513de229a1bdc555003a10ec04d85ef0da21b2c2ec860d0cde036408683d700ea002c1bd85e28bdf155400e843b0136229c2d189ef0cea176430680d9021a01d400583810bc515564ee85750aa9016e173805a8ae324e43478acc883302442388617119d07c62c8842b0831016e02d8b9683a711e41ae83aa80b7016c0e9812d01a617ec4e3886310ea1af42c585710cda2c820e9c6a300b60a9c2c189410b16090c35a86bf0d6e17644318875143a034c06c8b1f02ba0174148828f03a6214430f847103e217ba351c05b0b0625042c586bf0d6e17644318875143a03640ae809100ea21540c4823a84eb09d454586fb0ca713143f146178872146c2d1453b8e2a1c044c386fc898b261c3eb405b80b62e5a1e6c8750122218c2cf85a30c5e29642c783790b95016e174805a866b10e418f862e86631e243bf89870ef9016e2c1805b0116312417e80c9127e162c35f85d9143a0cc40e68bfa8663138442a418988722b0202dc08b05fa032402d8189048625020c4cc490d0229fa02dc58305d624fc2c58235048e01d403d86b50d7e1adc35e869d0bb221d430b869301ae016c048c59117fd016e048887510c631240c4862f14b2168c1bc805a831302440458c490872016c6138772812321d4238405b90ea016c04f8091054e193c1af86870d4618842e7853b03e20a44060827508f22b34198862f0b4613140c4433180b60d7c2e781830c9e194c03583cd066a0cc415682ab031213340cb88d903ee1d3407b80690046009c0f0474d8ea61d243a6874b15d21d1a46cc7890efe1df43f688d8810700e40414c57835e0a3262acaaf0519314e5f080a7034e0a0a5f0cbe10b89301e14d8c0698a302942e94a2194420f4a627c29b0076253a626c7b3057e1d1a625c5a9161a2d4a5e6c1b305492de65bc85a8831f063c525490b9482242c10648fd91fa2eba4a8c3b3179a2542624c2bf057a1ce23bcc7791071311e3a78c4597461ff2621c2d90519310604c89da9647090459146eb8dd61d3a61fc427187530f62d18c3b8a3e) (q (ReplayFast.packedGroup 6 0x91a1a0c2c117e9091e2dc85b7171e2b7c16082ab083e2a74123427182a62932020c0130f46014400982df0f7a030438985b908da1ac433f85d918361d4415f83610081014616f805083df149c6044111904a261c4164051822201443cc878b00261e8c4c3879b0b7211b4243815d058e2f3c39d88c716b5057654e85a701ba1e52028c11100a22b82042c05d0c3e17b434485cd0bbe0364212801108f207bc1d38001006501460098051104a0b0415585b7153a16a42828a6d06d50146088827100a100462f68689084a03640ae8479093a0e9c425801107a615d41c940518682004c3888807105a0b9c174815700a22bcc15f8b5b04821d44323864b013610cc1a585fd0d2627545db8499010a10545fc80f480a3004c41681570556154c4168713107e160c27785b90b6e25042c5876b08da121c2458505045e08d412086bd101201a42a887870d2601440d983a7093a088c3f883a3071600e419b83548683004c4c3882506430b0454e85a70b520aac2808c1084e30b04138431b88660422138c2ab0b7216dc54e8487048f14141b54111802604441e4824710761e7c41087b905820aac2db8a9d0b7216a428284870635091e0098341048e1ef43c587ad0dd209c42db809b0a821cf4572896c848f004c1a08111068a0d24138808b0136091c3d1873b058e16e42db84870a822baa123c01307920324123815706f60b042dc85b70b522a74190437b907e1d4415f894118aa0bf4152876b050a08f44dc434990061fe42c18157124228521a2c70d0e02160c0ab85fe868320943cc87b305820c7e2d48a9d0b4e29b45ef42718026044413887b50f7a1eec0ab85830b7216dc2c5846d090e150435e87af0d26149c4ab849884e30ba417382710f420c7c3cd427185d20b9c00983c9048e09c418f883f058216a42308bf2863f160c1a0858b085e0c7c482427186da0d04138883e8683055c17585831282162c35f86b70d7a1764431869301b2109403a85ed0bce1a243318479093a0cc61a483aa8643121c2a0831b87361192138c2c11539091e41682c10b7216dc54e848716cd04464c388250f32208460987b280270b7c175811100261e943df884105d6281c41780a1133e1f8c4058715143629442c58423085610e421d826f04e21afc35b87530c6a218c4e18a21002e0c645138bf710c220f43c484f507220b0c529855683770f945d485f9130906360948b3082230444009818d05ce0ba42c1858b0d7e18d460a87930dca1e3c190879a831b044400985830b161afc31a8c15130e1e640c4c0c11196194a088c2df0026091c17482e7031a16442c783c90192044439781bb140e30543fc87d90e02217432386cb031106ee2c8858f0f261b943c7879b02ae10c40dd849f0d2e1a3c32688750313062412541118b7216dc2a085470222281c60a87030c5619dc448881d090e122c1b5806906da01ac535411188da1b9c3c986e50f1e1e6c0ab8431159e19ec347879910ea18bc24585a300d20de4088418d848e0ba4173818d0636281c60a87f90fb21c0442e86470d96142c0c480910476298c535431b831a004c12382e70f761e4c3cd81570862167c368864d16b61db41bd8bd8831b004c12382e705d2063406483c90e5e281c60a87f90e061f64380862b10ba19dc36585b90b6e22442a3881d091601a40358418831b06343cd4247868a0c6c2c8858f0ade15dc00982e705d20d0460a862b0c6621744398677138e21fc36589c50312091a125c5910b1e092a123c56f048e0e5c4c38330848f03241e4886b014216442c7824714a90d063c986e50f1e261c3cc85b9018211b44ce83410cfe062411d864d0c9e306218dc3cd0689091e18d84390142054c123886e879b004c17382e90926261c2dc846d0682142c0c480910b3a0f34358867f0c9a18d460a87930dca1e3c3278ad318310f36175853b0c2e1e643fb81fd15a630540a988c283fb1fdc0fe43cb814230541ccc0c111610d1617382e90796004c1a285b908da261c1cc827500d61f7c386880308310f2e009879f130e02842dc882110ca11b431586770d610e6600386e70d3e0dbe05086b10cae21921a2c9870b7211b41a0c6d10c6a1b1433b86b1182a1e62104c51d0e31004e00982eb041227d2198c395154e1fda13ac5b90b6e1214429420985be09d410480130dd21eb43d487b505ce0ba42c1858b0643055c21886bd0d26127c35b88750d7e193452080910b3e28a403d858f06dd09d616f827485272b5c3e28a63119d09d610489870b06162c35a8677002622443d9424b919e08ec531420980262e3a0c6c1570862232c4624083935a020a009c013072e08243fc8157031a1d0c04d8570831b08243fc82bf0556055c37a83970ae2022c0c6828c84130bac4058397072a261c3fb83bd04121d0c04d843b049615bc33c4209857e010415f89930cd1016e2c08a31154d013e20f88d4803b17b42f48689151611d42c8861480270bac00e814b009e31245f6804f002600740ab815302860bac17385830b161ad435b867710ea024402d83e50d622ea4581405b8296055c1048c4900b5082e4c3869e84130bac198404f802600740ab804f0b02162c35a86b70cee21d40488ad703e209d2027c205002600740ab81530286052c09f82eb05ce160c2c586bf0d6e1764431887501222b5c0f88a6b14f6) (ReplayFast.packedGroup 6 0x20443bd8987051a052c0248744851b160c008880f0b161afc2ec80c1102a1fcc4a080d301ae08dc174800d0036252c26e881284eb160c0ab89410b1608fc56c86b683b70b145c585a9089228d20c3c52d1709047e458886481bb037408f8011102e312c1628b8e823f037408f81db0f42061c0a5828d0e9d061e41f88390fbe200c38682e9051a1d3c04c886510ba191c365830112aa2b4c59e823a823f0d0c17e80c9030e1e84150826b0ed2037412b882301821624401870f06fe0cfc08f819710ce18ac42b8873052a0b9c17485b9037211b4508827517fa20aa08fc26b0182162400888170e1e077c0f381b900560a5431c863b10ae271c43280990e9e047c5ac882a823f0ecc2008453023d061e41f80dd0ed2004440b81b304ae0d0c41180c10e1e061c0a583d3105610dc16f87bb057a27f4045800901a6284c2fd803f18590f4e06e87690022205c12b818702060bf4064837f076610045308a6917120cf44a8437f8fde252c6024343907e1f7c401870d01ba076c3d0898710560d0c41c837f051a19143a78857074f0264432428d851a03721a1c0dd068621744328099051a1d3a1a1c98710561f7c401870f0e1a191c3658a41049216e4035848b06950a3616f8b4c83b71c3c16f8c370f75061e0d986ea81bb03743b4411186860fb206ec18701ba1e143a7811103b62c8c3d041db83b620ac5ad86470bfa09041d38823129a0b7c04587bb05820a340cb8515131e242a1d3c011102e032427187ef169e24920edc14b0022205c1d384510b522e3c16087a1013222c451641118e9e052c00888171072076c3d0826b0132044441180c113ed076e0088817107207641608b8e83b32b745b241118e1e04442248b5311ce150453e8565091626b20cdc0c104d62a820c3c0dd00221c3440187df0f0a1d3c41f814b030e07643d08099145a066c319882b138e0e9c06941878a3a052c3ef88030e1a090416f83011192191421e842d0c4621d4238835f0c420b9c17485d10086061a0ecc83f0f0a147406e874f1072076421b85a30d9e1a4c0ed88330a8616f41e7c46d1565076e06e8785107e07643a7851d086e168c368814b119208dc11f870d10060ba42f386630d9e1a4c2ec84d703b603044a680d7012e006a0edc823107216e42db846d090e150424d8beb1009076641c81d9129620ca0ecc82b1072004440b82fd0192132426b87ef076610041e7833d12a223bc1a8844307b621f40ed81d8879f12042b98a7d17110f3632e8591157d083e36183cc81bb083c1e78011041e0b7c3dd82c712e62a742d3844d01ba1fd21e7c975171d0f3613e808f17c10e6e2c8843510c10dfe17482e715520dfc368863510ca219c04e8b4086ff2904554824884972d6c520879f0fba1ffc384824a841f0e6c38688030fbe1e1441f820f0f42066e12581571482191442b887510ce219456b819b034e023c2e285cf157e164461d8861086a2322125c2e905ce08fc12488810759083e0088817171e31143b441f395ae14642d1859d04960dfc0c3c20f0426061c0f943ad90ce066c1e7439b971e004440b876907360bf40648c45054204fc008881710561e141e6883909a620cc44e84e30c6e20141d687ee879f219c0d38ab6879b004440b882b188a1e841d3826b133e223c3158873052a06e438785b704ea150c5088bd087370e6c5c74399873221921cdc39b0ed1047e4cc811e87370e6c008882b074e1e1441f881705fa032462287a10542023c04e82e705d20f34180864510ae22621e6c8030e1a08d411f85cd04d6267c3ef870d17c218ac3198873138e0a5455a80d6874f205c05b80c110460fdc488439b9056004440b8c450f42219431989c701a603045b6439383562bb207cc48901f10e4600780328717115c223867c87032794566437b946a196429087828697213c0344349915230521a2c09b137d0d061db856c8223169408888e6866313fc402424589aa20d20c4c10d070216820aec0071135044624385b881eb13fc1b540b9891216e2042c3b309022daa020c68908e9004e0f880910f89004617580110792004c42182df0f7e021402087a5133e305442b86b70b162102020cadf05820d0407d8a9d0082169a042c01105d60b7c3df8013108630343a980850f4a09ac04d85d31081021616085a9153a169c222804192c2155a00dc075047a212a008c0410142182c0088157029602143a7882b05be30343dd401180820f2c0208011130e057441140118022055c0884011802206244114011848a02144c3804105be0b9c17480a1182a18cc4e380d3017221fc21288570d6e217432386930bae09ac4fd801b05d6267c2c5830106921eec03a85e90ba2180c34680f508f20c6c24e83710e9e0b1c00d80750bce198c60a82ab03d200441984245930e04460c4882a810b01040428c150c5619dc44840858082305442e86470c661a4c43f89c70c5609ac17482e705be0bac00988070e2202840888157084a2a4c18080750bce1744331868d08f212741b8834510762d4412280848023055c319869310fe271c31580a105d6091400843458aa60cc20c4c04102bb09ac5284051851a2f34144404180a201040c482df0f160d143cd80c10b1216e4236897101361cec1638973089a05721a2c0c10b7211b4358867f0bb2306c60742478b4e13f41b541898312))) (q (ReplayFast.packedGroup 6 0xecc1ac803d00fe2d2443d80bf10f907be17382e9029f142c4aa8517119e08ec0a740fd96c620e2059c40108a20f7c059845110be10041ee832701e902ce228840106d20d8c0f7885f0b5214c416b82c510920e5c23e80bf126602cc0b380fc872f20f4270884083df100442f81ef0a420dac1d4808b080211441d9885f0a521424257847d07ba1e2418c83970f4a06a41d5c26b10da0a021cbc40108a20ecc257847d0b520b3416089f50fa10e5606e884083a307445f4437f8876166c367809b10fe0f5a1b9c09912990dc634888b886bb2e1c26b87c8868709ac3424293829a2e920e7c1cf052909c6431887514bd092e05983de848b11cc1f6420f84da223a104c151060107f606e873083e7026c4a641d386c60da429941a7933e21642c541958d7a1a4c0ab8499025e285435f85d9143a17b4344849f0d6e21d435a867708f216042d1859f06e6163c46780c103a9050e0ab8437028628945208225032a1ad435f86b70d7a19dc2ec88750d2628744aa85a30b3e2acc24f8a1506e615d42c7812f00f6233c2f683150d12211a0cac195040a050c5208225086e28940ab858b12a615bc33089bb0da21b3c1cb812f0bb21a4c50e849f00f6156442a85ed0bce13cc344866303a506564b281431482065411f8157175e089421b8a250b321afc35b86bd0bb221d43498a1d12aa168c56b8ab3142a147c097829314de000c3ae419582862904112843702ae1b843b9877712ca1adc35e88750d2625542d1859f1566127c1b9858f025e2cda0a1c6450c8e21d445e86610b1504a60e68002815300945e9404988020f7a00dc1290cbd003645082448007012406e8003001a1e1c41681570036055c2c187110fc2201c3d1826b0b1624fc2e986bf046e023c31a82e9163a219a00dc583109a20ec16f801b0f7a16dc2dc81430a06150c25e401d82a62c5a006c003001a007406e81f305ce160c2c586bf0c6a193412581fd0f361f643fc87010151007600e81f28153069c522401d81ba160c2c586bf05ce18d42a982e90b6e16e42a1846d003a054c0ab879b0fb21fe438083ac803b0ba42c1858b0d7e0b9c35e86930bb228744a08195047e007450a8371093a179c33184dd075500762c1858b0d7e176450e879b0fb21fe400e400d8006003402481f301ba0b7c0fe80a902ae1ed2054c0dd03fa055c054897a83fb160c2c586b710ea1afc2ec884d143a25043ee87ff100220a2006c003009200340f9c77f0eee1dcc37080dd0b06162c35e86930d6e21d435f864d148209244658078801b00340ab897b05be1ed4054cad10ff9003606e85830b161afc2ec8a1d05be02a40064195904e1f6c3fd8274815316dc2a085b90a8602a425e8143832a013c15940a98b6e15042a188710ff900363da87a90f5a09d2001c0dd0006201c3f087110f0e160c05487a304d6261c006814302a6162c2e986bf013a18d443382e70ded02a600187870092261c06e800d02961d4400dc2df0f7a2abc3fe400d904a160c2c586bf0bb2193435a867710e6030438887e1100e213418080d701a620ec11f8237001a0ba42e685e900362a2c14a894b106a0cbc0e083eb078a1712001c0dd130e160c00180a90dc21dcc3bb876d0efa09ac06085d30b16027435a86bf10e618d42ec829510ce0b9c1748185156e054c13881fc834f083c0d38ab88153160c24985b10152050c0a981f30182162c35a86b710e619dc43a81d505ce0104372826b138907ce37e87f70fae1e642c586bf0c6a0b9c1d640a98b06124c2d880a90182162c4a086b50d7e1adc11f82370cee176443a8a1d05d20754020c041072a0e5c1f641d5862a0c5c1f540a98b061bf43fb87d70f3200762c589410d7e08fc11b863505d20eb2001c0dd0092261c001801d09c21e0a00ec583092616c405481530286052c24985b105be07cc2c586b50d6e19dc43a82e703aa0072054c5830b161ad435f86b70cee193443a82e70602090411f82e90e121f743ff80a9104107ce3dc87a90dd21eb412081f28007154c06e858300061b843bb877d0182162c35f85d903fa052c39c820905be1dba104c6810ff907f606b894100ea0b9c17488548007037400185930b060822001c0dd0b06000c0a5814302a61b1c24985b11352162c35a867705ce07543d987a90dd21eb4054c0c1008317b42e886890082167c2ce8c3b078610441f440418aea164423a83e8803b1b6c56b81fd06ba147c5858040800703742c186c704f200441a187b30f521ba43d680c11282162c11f82370d6a1afc43986770bb2034c06b82e9003a00342e685e90206212c54585f50c320a540548003078a2aec0e1434383aa2c5c00ec2e705d22b5c24985b10a3a00720fec74714f603042c883c316760fa200ec5830b3a168c2bb85750b22162c35a86b70cee1afc2c185d90c7a2714020843d03fa03041f580d301ae0fa418a8395001a0072020c7470e8603042f6804107d107563fe82bf035e04e415581d50fda196c00484d1051b135438341f385be160c0f9404981ba004440c877b0faa1be43f980490b0609d43cb881104d6261c2c585d30d7e027431a820f05ce2914426828c8093037400888190ef61f5437c87f305fa160c13a804915920b7c0f9c3430286162c17386bf0d6e2bd4326862710ea18740f943438b062132024c01100920b7c3d840498022) (q (ReplayFast.packedGroup 6 0x21419e40138e9620cc4cf86c7016620d4009879d133e1fec3ed8705126a11c44aa886510ce028c049823b033e10f443040b3840200f441384510096100c17580b30651080641980130f3a204c212826b007a209c009879d0ba60294606874a809708043db883300261e74396899f009615dc2c585d30d7e026431a874b111e2f1a025c2010f6e20cc025883500261e74396899f041a14743c08bc50e9624d404c84c105050836419804b106a267c38c4201809620d4009879d040200f4136883307921cb44cf87fb0fb6162c2e9809905ad012e100803d104e114439680130f3a2f5c10686bf0c6a012c3db8c0d0b521d2c162809915321e02106c9651065012e009879d0e5a00f4413827710d21d2c4be804a8403204c419899f126a1cb40098c150f3900f601e8bd683df0f641ed80ec83b70b4458641bd886224ea053c2e305c206f449d4017814e288400b828283af2f840f841b380760a740f3412d8726197205fc2bb0b5102564f386d0807b20cc5cf8833017e20d4009879d04d600f43e48261133e04b439681a705760b4404a41a7853a0c22096c0130f3a00f43e4899f0b16174c35f8099014218d43a58813111e117c2d78780817f004c3ce826b133e1fec3ed8705025a1d2c0d9872d034e162c2e981ab033e1adc04785c510ea2bf4238839b017d06ce096874b007a1f24130829d02da0c3a096c0130f3a09ac01e87c904c226bc21b872d160e0a743c0892d14061edc094c2b7061102fe01e87c90e0e289449d85a3106e1edc28482b904ca106201ec03d1065012e0d48780809309f41378283133e055c06980d9127e04b403a800f16b900f64cf892300261e744cf803d10260124025874b12ea212404ac7b70f0224d4107404b809200f440980130f3a0ba41358553133e1fec3ed870505ce0b7c3db81db0f022eac2c58b1d10b10126174883500921d2c10487050fb61fec009879d106a0b7c3a58151086e267c5d5858b0d7e1adc35e86350c1a21d434989550095012616f87b700261e743fd87db0e0a2f1c516888105ce09ac28e8b07158e10d45f7403d80261e74174826b133e1fec3ed870503ae162c3a585d30d7e025431a886705be0b9c3db8b1d178d004e2158013106a0b0401e831f106100f601e87c9106604a44138049102600443968013106a06cc0a8874b12ee02fa0d9c8330092204c01e87c900221cb42158013106a0b042c1884d09de1cfc3b341298856004c1908834809310ac0098835058216a42158013106a0b04224845b06d608041554013825201243a58013104e20cc1438c0716f904a621580490e960afc01e87c9082616643968011102604e402882a5025203a61758836809320cc5cf803d0f9220cc0248813002210ec396829b12ca1adc43a82710b46022c0d9828a8093073401e87c90026209c2cc842b01d21cb4175883700060af402440e9880603a20a1c6b710ea1afc32681ee802700f43e488330ff61f6c382801307d6204c0a18781041a1cb415281cd04e9083600983eb1026050c3c088330b0600f43e4842b0ff61f6c382829b0ece08f421c874b057e1ff40cb858b047a1afc35b864d0c4e21d417482e7154a174415583d503d2164461d820c87d7004c01e87c91066160c3fd87db0e0a004421886b90b161cb42c785910d7e1adc514829b0c9a21d43b382e9154a168c1bc84691579050e21582bd007a1f2441983eb0e5a01440a184130e950fae21583ed1511004e419803d0f921fec3ed870508c20fac3c0823d0ece09d43968013102602bc20a40138b06162c35b887505d2004a1f5c3eb085511a611c88ce88c310ac230878107d70af41f544619066160c21584390e960afc09c851d102610c45174439906600f43e48151128110be27484e70ece30ac3f5442b807a1f24212c2df0f6d08061008a4a88330c3429e8ae284bb162c2f886b6807b00f44198297173d063e09783e8831b1afc2ec818c817b02f40a080d2817f13bc3b340498e0e225a01ec833108a1064413803d0e5a05ec383818f106e012412e8425017e11a2212c4a10b7109760bd830e80931c1c01e872d0832209c0bd804904b9063e0c782b505ea1eda20cc833031e0b3441a82cb0e960ad43db892d140500f60c782b50f6e0b3441a859305961d2c4198583007a10dc511403d807a209a12ec4b504ba0c3a05fc4a70093121405f403d9066063c15a87b70e0e00f417a883716fa02144468572807b063c1648781059a20d428e8833056a1edc2c982cb0e960cf440f80c115f6204c01e8b7d08020ecc2ce86d10bb2295c06a403d8b26207c28e8afb10260cf406487070116139c3f5840107660124211863f106e223425a888500790dc63378370836706cc28e8780882f232c1f4441595fe0a2a143cb9f1065063e0c78286882702c4055881300221cb21f6c1b114950fae44f8a4a87ab167c61f859c87a7154c42243c38132182a1d6c39315710e5e0a68c4086fb14fc2b2432f811e307a193c6bf0c6a09b445182d78d6e21d435a859304da267c49d84710b3a0df421f827f8826119a11dc5a30b3e163c4aa86b283e32b5c0f880910cb9040620f810083a30304050826b133e19ac33a88730cee18d42ec82950c5a09fc06a80d3031a08a43d5800f00e6212c02e832f0c360742061c99f0b2902fe4d3830e80ff0a5409680c2807b) (ReplayFast.packedGroup 6 0x42c1858b0d7e18d4044808b10ca23fa044c5830112001c35788e50b161afc31a8695005a1a84000802100ca018c02f86f10dea006405a80e1019a1b8c16f82e705d2046c4d186e704d6308458e827a819b02d400388e500ca018c02f82df02360b6c49b80cd0cfa113407d85ad042a0492066c2db0a4a07ec5a1810f055d02d60008023004a038c05a80cd18860a7a066c001004600940718583000e1abc472858b0d7e18d401686a10de21bd400c829b0dce09ac06686e3184209ec17482e7163903365d9825e816b0004011802501c6160c2c586bf0c6a065c05a829b10ce1b9a05ac0070dbe0a7c0da82d9122a24dc38584db0e0e12e433e844d043230a2044c0070d2a000404480a982da008c00380250dce23fc14c80e28113160c135858b0d7e18d44d880890002075c04fc027004623da044c5830b161afc31a86e30112022c54c4089800e1a54000816d0046009403bc20101c500f601e805d824e048402980fb0cf9012e032806300be001c5d782df11f60af408d403d8896117433e402d80020084202801e8003018c02f8065000209cc08d800700ee1bfc2bc85830d4e162c35b887510c61afc31a80210d5e007c1fc86a1007a25bc34a82ab14a6160c2c586b710c615e44b78577000e1a542c180650a0e19f410189370d721c4a000c583000e1a9c2c586bf0c6a00b4350800111461b9a000c0070d5e160c2c5802d0d42000403b86ff0d7a1a4c014802500960e04389404b800e1abc35385830b1600b435080110dde000403b86bd0d26012c21188e080971264236815c807b0044377823b182a1b9a016c0770dfe00841fc801f89ce1bca000c0010dce001c35386af02ae003e37781d70017009c011829703ca098412f4001800e1a9c00080cb0c15000600386a700ee160c2c586b710ea1afc31a86b510e6008414a8001081a002c373800f019a2192007c0070d5e1a9c2c1858b0d6a21cc35f85d9052a000435b887500ee08a4010840d00161b9c0a281550c6a035404e808f0c52199a005c6ff07921bcc00386af029a1a540ab86ef027e018c0148025162608ec00586df037e1c1c27883f50e16252c01e400b800e0f2458982970511000637a80070d5e1a9c0aa81450452053434a81570dde04fc03b86ff0b06162c35f86270bb218d435a802100ca018c02f86f1067e0fe435080a90e260b4c025811b016a1b9c56f80ef0112000406a808b013e268c00f82970dbd000637a801900ba187c2f385db0de20004016801e8003009c01186df0066240c14b8001001e002c3718307046a13e205ac6f50032179c2ed85ed0c22056c06a892f034a0e42025c2d3000e017c15382f50d1616dc2dc830d0616040402580b50546095453b404b85a6019402f82970b4e012c2ae82668153160c2c586b710ea06f40a286f502aa0064114815714ea0bea03bc0070d4e160c00386af0b161ad443986770da601dc3458bd5147a150c12f4077818211cc12283e90af215d414a8585099614dc51e87068043008408c8583000e02a4353858b0d6e218c35f85d90d5e01dc07486ff00520312074c08b000e25345278b130d2901de04580e8804300841f986fe807b1f94247841b0241008608c8583000e02a4353858b0d7a1a4c35f85d90d5e0194031805f01820614474802102ae22e406980d70932127c237807700ca018c02f82df05ce046c0ca8713075200f407f4021800e1abc05486a702321bbc0f986e700421a2c2c1858b0d6a030433b82650aea105a132c0070d5e02a4353811903e61b9c010868b07ca017c0328063030a23a4132848d0b7109962c1858b0d6e21d41d4859f0e2500862c1858b0d6a21cc060826b052a08a435e86930da619dc239824505f222e41f481550aea161426584e7004107ce00385830b161adc43a86af03e608ee00382b5059a0b2c471871314061a520f9c05f00ca018c0c288e9000e160c2c586b710ea1abc0f9871304761a541ef845d089619f425c801305120a5c26f86de84770194031805f0206280c5de811a83e70ea42d388e108b6063633e852109721c2c2698012830b001c05486a70d5e001c2c1858b0d6a19dc358847311221a2a08cc0070d5e02a435385830b160fcc37f81190116108c35f85d907be1a840f980a108621a54373896d0e2503fe03180070d2a03fc04c8adf0dcd046621186bf0bb218d435a867710e6160c032806300be001c060894d031a046406a80d30d2a23a4039849507d215e41e2829504520f7c58986e7125e003c0c2866682331ac406089d6815302a408c420d8e16213437141198052008c273891f0de503a630586e68153160c032806300be008c003802501d202bc05980a901ca1b7c14c813f0b1623940c086bf0c9a0f7c22e81190896043c106867d05be222c08d420d975e1b8a074c6e704d6174c011802501160394054806300be03a40c08201853a075e27486de81d3160c2c58023004a022c072813f01521af434986b710ea001c35786f10dea00640b688e5053e25040e6895b07be1c4c2118be5049102ce057829b0151012e49b85a903b6113433e403d80ca001c16388b70556294c4b08b810cf9004e4198b9f007a209c00987c907a620c4025817b053a098418740a3853a0aec18540859842075a009c0e9009600f44138bd71066004c0b7804b007a209c273842f0fd6))))) (q (q (q (ReplayFast.packedGroup 6 0xc240b280e8829711cc1494145840a14ba0a1c4d5168d04e6484883909aa007a098c99300110006000834a810700040414125800230d208dc00106c101d60008074823300045ca410f800224aa080c001026103fe00089ac81d300044f040e180020932067c001134d033600083ba80d3000403440b58056033a004c001001102ce21d80a5013e0a04054c63310ba2b0a04fc5770af2278a009c37d002502265cd8012810b132460b407789922d5a03ac9ab0025019644e801280c7252c009405f899228e202eca69002501464a380128097071c0094041838a004a01ec337002500b62a280128053153c00940278a92004a012c53f0025008e2a58012803f12ec009401d8992064200cc4c90391005e26481ca802b1344009400f8a86004a005c4b90025001e264833c8007132419d40018e1e160c003800100161b9c135858b0d7e1adc31a8875001e007c00e80250716174c13d82eb011600543458023004e303413586e311261b7c032806300be1bc437a80190e26000c04286d9002e23a2013c2c300b9008e003800b0dce160c2c5801f00021ad443986bf0c6a0074175868b04d609ec0cb82fd004e008c09f816f12821a9c15082350416077406081cf0dbd009625c828c803b007c00382eb0d1616dc02f801d06ca015400f800b0dce001c34a826b0ba6026436c8023004a022c000806500c6160c2c586bf0c6a0d9c474840301ca04fc4a0823505d61a2c13d81970a0a13f42a0821f04190076000800b0dce09ac00f80070d2a174c04585830b160bac345805f00ca018c35f863506ce23a404c86d90806007436a867d089e0f7a010c30d06160954151401f8dde160c00586e70b161afc31a826b0002008c00380250ba6022c00f869502ea008401486a08043003c37780070002002c373826b0ba6007c34a82b902ea022c032806300be114c090812701f6008402b836504062a5a010c00b0dce001c000826b0ba6022c377801f0d2a003c15c817508a6048407d8063007a07ec54b40178806005a00fc08b00ca018c02f8023004a029404c88e90db2100c48c400f8b06002c373858b0d7e18d4003800f0d420084377801f06ce1a52010c0070041007e00f800102ea001c00786a10b06002c373858b0d7e18d401180250053305403b86d8803f160c00586050dcd003e00388e3000e003c34a83c90b06002c373858b0002124c37886f505be1bbc4b482d70e25005e011802512fd003e2c1800b0dce162c35f863504d600040118007004a09dc36c85d30806022c072817b05be2392005c007001e008402f806500c6002c4748001002e1b6420180af00460094072816f003a001c05986df0b06003c2c586bf0c9a04fc5d788fb0096222c00f8443089e19f200fc05f00ca018c00588e9002e1b6405788c10001007603189c0802f160c007858b0d6e21d435a8677002e1bfc02f806500c6002c474800109261bc400c80c105be046c00f871300520af417486e305ce007417580408053000402f806500c6002c474800f0b06162c35f85d9002e1bfc06086b505be046c00f871301921adc43a867705fa124c3788019000e00a434a814b1282034c06b82e9044a022c03a82eb00a2010437140298e26032417e805f00ca018c4748007162604e402882a50dc6073400189450e2d007e2288b08802f017c0328063001623a400083f707e5002e000800b0dfe0fcc1fd801e8017001c00580170dde259415a82cd05961adc4718713127a1a5200bc00b000e005c34a82bf0041005e00085830b16002c0148713002e1bcc21d831d0a6900a600382c100430b7c471400b80161c4c00085a70b522a74222818c8017001c00588e500221b642c1858b0002008c012801700421a54588816f01c60a6c51b40218002160c2c580170de610ec523401780221b6401480230de21bd400c8007080e005c34a814308761c2c51483b306a5005e36c8023000e009458889948017259435a8677000e09e435b8863002e1a5405486a70d6211b400081750052009c00586df0042137c277838b0e0e1c2c29f84d080431b7c51b84ef14561c2a00bc0210db200040bd8023004a0a64071808b077a0f444df801680430ef42c1858b01361adc431834507a2005e54d87128003001c01686a1002e160c2c586bf0c6a00041b386e68003001c35785830b161adc431802d0d42005c2198001004202240458a4f0dfe0ffc4e986f28113001c35785830b161adc43a808904762a0400040898112001c01686a10d5e005c219858311ca162c35e8693117e11b40a8849f0042008c50f8319074600a41aa84088113001c01686a10d5e005c21985830052009404488e50b1614d435e86ff0d262ed2044c007005a1a8435780170002160c2ea86cb01121c4c2c586b710c623e404580a50dce0b345404089800e00b435086af002e10cc2c180890aea23ca044c007005a1a8400b86af0866167a00bc007005a1a840008695016a02a435780890e2610c42c1858b0d6e218c45d88750d7e18d413586f10dea006400b86b9145202442d1827b010a163c1bc819711f6197404f81990dbd02d600386af005a1a8404487130862160c37886f5003223942c586bf0d6e1af432688750d260b9c17480b50d7202442d1858f06f22af446782ff17c902d62c180070d5e00b4350858b086228a2044c0070d2a) (ReplayFast.packedGroup 6 0x143428d83be82bb07dc24d40a38146057210dc21b093514c60bd82990a5f2a1424d4519809e1e5a250caa309351066175872286f30b5c19042bd8e62244c15e873505d61c8c1bc82bb08310de62d483790a420af439a82eb0e461d8420cc2f50e410af615e8379136e099453e42bd8b521cc42d285270a420dac11d841909420af439144198a4e14841b5823b08310b061bc85a4857b14a424d85830b161afc31a8a2d0e3e0b041dd4131857a04c228bc21f0b75063610f818c899309c4264450b88b61692283c33d0a0b106c0c240c587f2031208dc11b0935140e56581848a03257c483433d84e20cf227cc025100913de356882288d7163423544f58552082c40244f38a322a1a278c23b0b7106fe0df807489df18d451d40a7933e164c4f680a689bb1cac008880e89a30dcc04c8b1a802f258c00b44cb89ba018a264c1670309096e12d849a856f0adc24d44c5886e2a7a25ecb8b093512ee21b815111910b46168849a893f09dc08e440981322a621e0c49f082212720a3c14702b20fb21dfc3c1077e102225cc35d0f8511be17b83d4814711bc05144b7886e277a25ac1f311a50a3e4398677051e0a5224dc49b184507760ee84b386a211e21dcc1d7077112c626c807486eb18d43268c1d05ce0ba41ba40ed815e0a6c07644af8eea0142256c0270b7909fe13f83f68957163c2c883ea89531e9c49844a784e20a340c244a5819e0c32251c30b061205a4067424b83ae092a250ca5d087e0ca21eec2a107b9126e26a878488cb06fc232449983a22d121e3c44907b9021e04380c1078d12563b482971741124e1db8082891f147457d448d84ae2812242c3f30b8d10be01d828d085d120e270814281d700ec14680ea82f310dc2d1409381260e4c3b8416782f2059c03444438b161afc35b863510ea110c0f8448184ea0c1a23fc23f046e0f9223ec2010b5111ee194832104e2102a23cc1d704e20c1a23bc353065111d6138856288df093c08c42fb89ee14e2147c579051e0fa2076c03b080a03b2114c80d0011047e0bd830e822f034c08b80d480e70a44114809910ca18cc4e380bd01aa047c03982fa88d310c405089e90aee25644f74465933e27e222bc2610611114e138835a888b012c4ae44439842314a072c13b01c910e60ee85a487070d641c18356885308ec0c6404f888610a4027877b0872114c539881688732cb43b188190852110c22b87c708720b043d882e508a510e6596876308ae1f1c2218819085211142d4818d0b4e106c21c446182d2097c0c2445984c221f222bc29710320b34494445584161692229c0631035114614b8309061625e408740f181e203cc204442989aa205a027c04f0f620b7c214444f807a28fa223c293063d013e02784298f8e0e94597440d88521032027c04f088b0bac40d404f8886205c027842a888720542708816809f013c15e86bb056110fe0b4817d00d1013e5d3804e8873149c5ed442f84e20d62215c4d5031910962c988828833156c2da4417843e16e220ac0ff0ad50fbe4368866871310dc50c435184e20d4a195c271052600f41a98351060e0e24195435382fa05a41a943b1807a0ec41f7441381e2023408443cd864a19441f540e181c209342dd43cb843e29f213ec26d04fa0bcc49383cb11660bc408bc073022d0e061c083cc825b0e0409640a78702029a024c381009107461c081d083e30e040f8432787020c9a206c3810b81053e1c0814e88130e044304407870229121bac38106e90e7e1c0839e88070e0457e440187022ada1fec381157909261c0824885f70e0417d40bb870202ea08bc381022d0bbe1c082ee87f70e0446743f7870210fa1fac3810b950fce1c0864e86bf0e041af43ed870217a21f5c3810cb90f961c085cc87b30e0436043d58702212a1e9cb2b102d0f4610c8306878b13a438d43bb85be1c821a8c03d05260d421dcc27106a10ed65ba835a8767085418343b184e2075c16b803d00162dda1cdc2a506d50e4601e83ee86f3082c1bc438b841616aa1c0c16f10050df6138856c86f30aa41b5436583ba16a21b0c31f060e04d40be835380d2033c1a5c02d0ad50cf6146817b060d020e03080828677124c20641818926060219bc49308c908b6249822c830b12d40c2432989660612190c4b103090c7e2578184860f12dc0c2417982f206120bec17d0309058e0b1818482cf059c0c2416982d2061216bc47b03090abe2238184855311140c242a5888606120bdc17b03090a861fb8184853f0ff40c2429387f60612146c40703090a2e2558184851312b40c2428787720612140c4a9030909d61da818484e30ecc0c24267894a0612132c4a30309097e2418184849b12140c2424588fe061211dc47d0309087e240818484330ec40c24215889e0612106c4570309082e22a81848407114c0c2417382e60612100c459030907ee250818483e7100c0c241dd88a206120bac1750309075e2008184839f00944da419184c206420e5c7bd11121daa0e4c43701320aa20e3c85b0f75071600484d3003d06f635587bc82ab0adc0aa41b5877a030a0c2c6af030a007a0d3c27d04f6024c1c94199835e0104573419584e62eb20c8c29d123905960b280ce831b003c2da40c5807a03120c2c4d51055004e1308521002505be26a807482bb0aec0d3415b85a2076c5bc41558616)) (q (ReplayFast.packedGroup 6 0x1c03087ef085e2ee2030c4d700bb177c031405980ae1f342ef85cb0e6207f400881a5102e016410182150bc2201404c83cb0506208c31588730182119403240598f9a177c2e581fd16be1f343988011102e177c2e5827103ae11e418f821f026a01742ef80018002172a02bc5df09e2172a00ac7ef07920054315805707a602942f0806100b202cc3dd405984f2083c43482cf04b6266c290876880af18ac43240158fde0c74009883f0e1a1f7c00a873100ae0abc2f080a5014601642e585df018606aa02cc0590fdd030e0aa829d1805028e28e81a910da174202bc0150e62015c3dd806102f6028c2f080b381f60ae415640a3802620fc05984ec80c3177c2e5805989ae10a202bc99f002620fc2c9826d00ae177c2e5841709ed015e00a873102f6135c21485cb00b20c8416b805680b30a7c02bc1b51045005618e8013107e12ac00887cd069214d42f04013802a30cc13285cb00ae0af41258015102e004c154834b11c21e8402c87bb0e5218ac13880c3077a020c411405980260aa405f834a802b016400982a9002a16a202cc24b00b2015c091840b06960994030828702fa173200ac123002a015c125834b00260aa40678305048a11ea00ac38b0696005409f843f0606092c02b82bd00b2004c154834b11c2028c2f083790f22135413589fb005613a427384450ebd005602c81230672092c02b840b00260aa41a588e1060e11ec187855b048a01a426a801500960a8a091c0a30bc209942e5805700260aa41a588e105ae1084091838b0ac21dd41f8828906c60c3c15181cd06a50d8e15d830c86a70bd42ca412380b2004c154824b00ae15cc1a584d506a5020e16b844680b3048c1a5827104c2004c15480a30a660d8c26a81dd06a20ca4122806900b2020a1bcc09b01321e5a091c01305520d2c470824b165e028c2f0860f1665028e00982a912ce0d2a02bc01305520d2c4b38057053e004c154834b067a238412585330bc2048c2f0801305520d2c470833d0f22004c154834b067a092c051811d04da139c62887e68147028c3078b2e80af004c154834b0a662384125817b067a0de41908363060e0a1c20f80570bc2048c3c885e10c1e2e0a091c7a110461fbc1e3881680af0b4c02b8122878f029448b85d084970d2c00982a904960cf40f988cc84970d2c0098365057625a42f084390a120aa44708533057a092c3d087bb035202644c486310d3630c43f781d718720f1a125c01305520d2c47082bd12d2092c00982a90696238413285cb0afa0d9415d89690bc2162c35f8635093e1e421c5c013055216921a5c2650b960b060b785de83bb13541a5401395de0b04005801304ca172c0e7c4d50bbd004e0b788e7039e098422a856d0fde086440284d70025073e0b788e70ed2136427587ef04e207741a881cf0656205c402882304160e2c19e8329059a0af4236836f166514860bd8a5a839f09c40e7445584c20df208fc587023d0996290845504c91486293826584ca13c41b542658a8216d44db852104ca1692180c5e3060215dc43b44ef89de1b4204fc0a1077a027c5044443933e1e343e086ed08861f1a2f1c8fd1125177e17587cc816302c42f0406380c6172a2eac4290b9502ce0d480b288fb11f42f045d1814a2a622e7c25505a20c422e6c307161e0612056c0ad0bc1172e5aa8840829f191c36582e705d2053a2e3c2cf0bc10de61548378836f00ec0db45c189a604e22dec2030bc116be04c85e08b5b05440d0417582ea17822cac11d0eb20a5c3c5458785fa0a7446e87568b0b03a41864581856e0ab22bdc199001115d612b837c8a770a5c29d4573860e0ca416b840a8ae30a841528a8c87af215c19783d68807055c52089490c8a023c1ebc85710ea0eb42014349814210ec1a483d68adf0bd43dd453582ea14d2255c51d063a02840d484ab168a15e443689bc895706a428e8b6f0ce109f6050827c835706ac3dd44038806068c2554551863a15422acc48506d50e062e283808173044c1b5884f017201a22abc8890f75020604c8bc280fb1ccc008881880bb01f40408359000e01722aac069049a16e20f2c72700221f9a00bc01703c912661de84988aa302940d5437186e2293a289c21506d5126e2898afa82b7056c24d41318262126a276c4ed09351406280849a891b123424d454f9556126a094c12909350386070849a82ab055424d43a5874a126a0edc1db0935081656d849a8043008424d41d3840a074a2a5c90f0935061e0c3849a8a93245424d4545989e126a2a1cb43093514fe5df849a8a7b262c24d44fb89f6126a29dc8f1093514e64e4849a8a6b29c424d40e981d2126a299c5af093514b64c1849a8a57253c24d41b7840a06da026c04d093507d60fa849a80b3081402c45258a4a126a294c2050a6507e60fc849a85b70b6c24d425584aa126a02bc20500ad09a610282688443088424d405380a6126a291c52d0935087610e849a8447088c24d42dd840a0b72242c52309350efe295849a873314a424d4217842e126a162c2c5093506c60d8849a84af095c24d42cf859e126a161c2c309350b5616a849a85930b2424d41f7951e126a0a0c3bd013609cc1cc88b30292050417886dd07a904be0978484835710ec1eb86750c6a06ac4c440b38a3a02ca0d5c66f0d9619ac0cf81ab133e164c136890d08ce) (q (ReplayFast.packedGroup 6 0x1782100c2010bc1083610685e084770abc2f0415f82be17820b0c1610bc1013602685e082e305c42f0416b82d617820b6c16d0bc108e616385e0844b0ae42f0420385b217820fec2d30bc1072e16585e0815702ac2f0405380a617820e4c45d0bc103ee07d85e0822b04542f040f781ee17820dec5b1092106962db85ca834716ec2e541a1849a172a013c0270b95063e24485ca831315342e54157890e172a0a9c48b0b9500a601485ca828f151c2e5412b8a82172a007c00f0b95045e4c281168227162414740f9802209f206ec58d0935032e219820281870ec419540b78b2e0692053c3130799027614684c8811f0bac1ca4081856a114203cc263068101663c887a08037006c17585cb01ba139400d805900f20bf41a5883880f3055c00d82eb0b96016408980dd175e191442b801101c201e422f89730aad01e600d82eb0b96037402c81130bc202642d6405980360bac2e580dd00f202dc04780a70bc20264040864513a21f7c02c8838811f02dc0ab807900360bac2e580dd047a29e40d085e30602191404e808f04de147c28888750fbe1c341c040a78036030c05b807900360bac2e580dd0e1a029a05bc0b7003607f205bc01b016d02ee21e818880b3006c38682eb0b960374064827905fa266c02c828308060724319885d048608e42c785910bae1b2c3a081a302560fea05bc0c905fa016203cc01b107d014611d85ca8037267c49a84e10286006c4d9804989aa018a00dc2fd09c2050c00d834b002203840288049104a135427383b10fe1012635a867700922a6404e805105fa13840a1801b06961c443f0888f0d8609bc2bc899f00f224fc0a980cb05de0fa446585ca80f308fc11b847f0176063a00dc04909c2050c02883c30bc200444cf858b0d7e18d4107801b0fc22f743d4401b8092267c2c586bf0c6a223c1378a99013a055c2ec8a1d065e189c49f823d047e06a41e181470b7e006c2ed84e70065012612581130786178400880e100a206f405b844b01f201243de82c314a501264cf858b0d7e18d402887110fc21764024809d02ae24fc11286bd0d260b8c434819f09c210040a1806b00f201a42368a5c816f267c2c586bf0c6a044c02887110fc21764024809d02ae24fc112832f0d7a1a4c008824505c621a40cf839308021a0c3b8807b00f20f04236844106da02dc1b541bd80a2044c1e185e1037a09b4153824b022601443f08711133e162c2e986bf013a18d417188690396067c170840109c201ac0a1826504e226642aa426589961fc2125c5cb05ca0f0c122c5e100a206f4089c01101c2032413281130892091412583990905092e29f85430bc2092c21c4265822622bc122839903fb0bac0fe85ca848b044c22485a9058a0eea089c11306d6148c28541fd91a20372089c245171e07f427081130285092e4cf80990b16174c35f826d0c6a17643d486e900910916162824506d6149425e424588b6153a078c109021a0114078422784322bda10fc4d7098e1fbc18c83b8842706a4433888108d5080e04d814d02190566146827102f6141a0a3c99f04f609bc36185c30bca11fc49f8159028e089c52141fd85d6172a0eac5b90b95063616185e082370afc2f040e182de205a06bc15d055502de26a84ac8113004c2414051933e004407087d509c202240ab858b0d6a1afc35e86770bb21a4c05b805109ce1f4a05bc7dd062e0c544cf87d717620f9c2e5846d0855014626a83f9072200f4028846d016e127406b83a314ad0386044899f02ae162c35f86b70bb228741eb40b9952a1672044c26b0112267c2c586b70d7e18d443a88a50d6a174c4f680990b260e743d440898112174c05c85ae8113267c2c586b710ea11c435f8635114a00442bb826d132218042ce81430a12146c0c6828301320fdc20784110236172c26a800f01c215a410c80888237267c2c586b710ea167430086b50da616cc4cf858b0d7e18d414180990bc21adc43a88a503aa046c37441d5933e162c17686bf0c6a0cbc1d686a509aa0bea0c6c99f0b161adc43a857716fd02e64cf858b0d6e21d435f8635114a1ad4081801103aa16342e584e109aa050c0c680b883ab11c4511859d0a3609fa05cc26b133e040c2c584e90ba61ad435f808f10e618d44e282e904f6065c0ea80c101961f5c3b28941064e0eb411287b307ca1384161806b028614e405c41d5933e162c35a867703fa07543eb41fd933e162c35a887305ce09ac35f863504f6067c17489c50bb2174c047809d075a1004203898101ad07b610f85ca814f222442e86cb0c8e18ac1368471154a029a0dac8650f4106ae3bc801f920e26843b4854516e2007a093c1270bc100be25f8b150cea19bc2ec8691005e103425b41a7829a026c1bf87a7063217ec34780d915f212da0d2c50f03d9053e14982d70309048e20487a08187046c3dd40a381462d7a059c44d0bc1028e26f807480fb112c2f0406f856a128a032c2a50a2501860ae843f0041017603e87ce80af09ac2cc870d0fbe1f3402b8839164e0b7c3dd805d0352219c1208b0709e60fbc31882e905ce265c2c8858f06ee18941fd806f042501763e6805710721664593826b0e1a1f7c02e86d1169617840a783d910ba069a02ec70d0fbe0dd45cb40578bbe172c02b805900ba0f2c14f821f100a08640c281670a8e145a02ec05900ba) (ReplayFast.packedGroup 6 0x59c11581a280cf00ec146855301722c145d1806704d2079a063c1a1017204fc46440b9818e03aa055c589077a1474055811b0f7609cc05c411b82362f8a02ec1fb007200dc02e40db84e205141be405d80ba03840088181171a05ac2c586b710ea036c21d84e11492168c09c81e50a1215d206dc01103021c9436b858b0d7e18d435b8875066a04b438f84e102720b7c39080db02e6013424984e703c904b64338c2108e20244096413b89aa082202ec13b09c204e426a8209090a0efc02e40d7831a035a09dc1ab0f42015e02b883e80731f34044816302be089c0fd82010f9612e40eb8271045e11e418f81a102fe00e409d8078845f08c410a82a504b9058e0af81fb04021f2c2de87cd09aa118c007847904e2058c20a415f8f9a022411882270e461f342c180e10f9e14740af809b087612a20afc2310f9a110c0af81fb044e0d743e1803704021f2c138822f04ee11ec0b18173049a105213bc2310476083412ec04f131a04ac2b1422f834203fc117418984ce06240d1425984e2003c04e841484a705bc3e6424389aa1f32113c7cd044e02243e7422783f608c43e6859909ce1f0c270828d00761f2c138809d08a6105407f8227025614a41be422f845e1f32118c7cd03f608043e58901045f139c3e182710f9a0abc2b54209801e0812100c4e10f9907ee2588b6083f314944f541df851a00a4013816700d213d4240409d80ce02720e8c11b171d060615e873282d70044398415f8402080c2d440db8486035e06b80db00d1033e09380d701b6033a0a7c6470d96082411f8248828b005418f413b8302114a094c27108ea00541b0409d8342027205cc593017102c618780b1021d048e0b5815f00d2063406b41158116048207ac0f702ea1292073c0290349014e0e48053024d037e0b8806881b7063407b82ac819f013403440b183420752054c00f034501de0d0810e809f00540a2403783da075200fc25916e604e200cc0b118ae002200ac0f500ee005428484230c7e006403b82eb0836004c3e7801f02f6129a00fc077002a1424211863f002a004c5bd4019802a01dc28484230026006431f8b7a80330a9403b80150a12108c00980190c7e206200cc07705d6005428484230026007c00c8733006e013c38f401984e20da41c68013003215ac294825a8033005403b8509084618fc11d841d0afa004c00c87a3015208bc59c863504ee0acc3de40a9802a01dc28484230c7e004c00c87a30e2208ec04d8271087e053c41281d1149d027e1de81d1163101de0248015871a0cc403b85df00be013c00a87a080ef004c41f82a5102e08ec20d85090846068c00c87a1014a02a41b3405f802620fc02787a104e21424211805f083a0a940e98159102e0f4c12d8731084a027c3dd882302520adc149814f08c210fc1518af10829017e009883f009e1e84138838d0a12108c5c9880509fa0a243b4856b09b2033c06183511046017c398809f102e16f40eb8123030a21740d086cb08d5017e138838d100a13f42118013107e013c3d08b930ad6033c129809d0426068200ac2a5002a205a01ac2a5071a00d42ac405d8baa0daa027c019009e15ac145805d05920c3202ec38d006b004c01a404f8026096c1c6803589fe14a200cc05d003200d414b84fd071a017c40289eb09be013a02fc019006a106c0fc81d480bb006401a8297002620fc5e081f9001d00d600c84fd071a004c01a829b073601743e7883f17820bac007405d803200d427e838d00ba236c40285df0836051c007809d00ed017600c8035053613f41c6804f00ba08ec26f89ea80bb00d4027801905360e340098a65083601740a3809d00bd017617584df11b9013e284842301cd00d627e838d0a12108c009836b054a013c016801f00ba003c2bf850904b9007e20c801101b500661c684fd002614a42ae84fd04f20e3428484230026006400f80df04620aa41b5841d054a013c01a801105be1c8438e82ac806b00b43e7863f055d007e00c84fd071a14242118013003e0aa41b582a5009e00b401a875b0f9e137c073c63f001d00d600882eb0e36137c007402d8e6200443e6401f805a051c26a85df0592128a00cc01f0032135401640198aba13f41c6801302ce006401a80df853e077a01ac531003e156c2ae85090846140c009828d01be017c00740198a62007c2848423002600d400c800f01bf0bac06dc63f0f9d00d60b3855b09fa0e34009829f0a5600d403480df050a036c0fd813b01cd036e009855b071a061406d8114855f135400740df815e02ac06f850514c90aa621f852e853f14a43aa428f82ea072c188428984e2235a09ec1cb094504560c2813d03e6045420e8a6481eb0e3407a41f985120ad44b081f885130a5c284842300260a242b741f9871a0ad4009836b083a07e415842898c7e2ca20fcc0090a5207e2143c83f10461cc42c68afa85070a740db427f84d609840098817063a0e6413e81fd04fe05b41e9427f873206a428483aa84fb06a4052895913a505b614e816d062109be211843303fa16aa136c7cb00261f3a05fc2a9017e177a132c3ff000d098e0a381a4849b051c034418184e211e418f813500a203fc4ff8b748207040c0c0424b82060cda0bfc10302fd091608182dc80ab040c02a412182421782121c2d50bc108f616d85e082c7058c2f0417382e6)))) (q (q (ReplayFast.packedGroup 6 0x19441f851d02f21b4430682df0f7600ec09c8073053601c412880ff003604cc00e83ff056604dc08080e280e70a6c0a8808b120e0c6c0d780ef03c6010400e82df05661eea032c1fb039a01940e280730fde04e426b806280e707ec09c800d05360044005803b00e6038447580af01da0ea409988e700f2040a039c1fb027200ec005800d00c600441e4807101fe25ac03983af0abe15840d185a5031e092a039c35b04ca0d52038c29b1746281200dc1fb053600ec5d181e2801b05bc3d0801b001a1cc2035c2410a2a015e25d883e801b001400581fb0022015c3ef870d001a20fa02bc7a103520544433885d0c8e27343d0805701c22c0409c81a910ce18c434d8b710076101400c800706ae0e0c18c84c70a1222bc2d2880507b604ac2b281a304a203fc06680e480af01d43d084d304d604e413e88f50fde0146411801984c601c40ea4011814201440fd87cd00ae080c035801100320382035c20304f2309202bc05100ae01ac3e6407182ae054c473807900d101ae16f87bb04720694095805b972216a202bc7cd000a04e412085150f4206a40288a2d05be18c43dd862504722c92028c16f000a07ec00587cd0fbe1c3441f800d00a200b402d80e080a3002c00281fb0f9a1f7c386883f001a074441f87df0e1a282c006c7a1145a09ac42e8b070c8e1b2c21a842708e20e7a002c005001a07140398139094200e416282df00cd00e62a48138801b00140fd87cd040204e41cc813a800b094c002816f0036015a002c005001a20fc002c25303f6002c0e2816f0272095c0e6873100721f7c38687a104d60014070807d0a12143428d84c104f618cc42e88570bae1a4c32386cb05d22b141af83fd0c0e0bfc16f82490f7601ec038806b0fde014421b8bf1123501ae56284d7001e068c23684c500d501f605580390f421c343ef85a30da21b3c31a869310ce01fc432405180a2072403e88050256159c1db80d680d7073432283fd04920b7c03580d70f7501fe03f8151012612ea055c43700ff0b7c5cc400580721e84135870d0fbe1cc409c825708620014260827b10ba1b2c45540058862267c0e6826b0b461b1436886cb10e618d4337886718422a440cb819f098600142e489d90c3617dc03f81b903c20b9c01d8b71038501460c680ad00a1027e29181f8811313a403bc4e5004f009c41c4073847a169c2d480b306f5014609180ce80530f3c0d1402789b2018a005c00b004e004c09c8029087e00de26980e6805300dc01480b1001500de01380130906009c00980fc8053009c009800b00a2073409c8297053a0af4044807303fa0aec2ca8077090600dc41187a10132083c269862b0c6600a433b89c703aa1fbc23680c680ef002c0138073006e0aec02881cd03fa165414e82bd052e004c03b4073804e002c028829d057a0a5c00981cd06ca00dc039847d0b2a01de241870d10461e8440b8499028101ce0058027006e014414b836501120a7415e801305fa0a9c03b84830e1a208c3d08817018206a403986c880ef075403b80ea80bb1c3441187a1013e205a028c1d500a2009c005805d034a02ac16682a2815716a410582468113009c00582d10b5207540d082670b09017602e8089004d017601380130ed220e426c805c804f009c054c0a1107d027612a809c80cf04743c540278142009a030c09b08760c7446f402783aa02ac0d081ed0152002c087882301820184088859300ce123c40b8c33004e0a5c187843f01f2170403a402783ae0a9c0d0810f00a21e84122830d027e10fc1408a0d01f200ac09c84d3004d019e00580a903da068408780ab0222208c0ba830d03961e8403388170b7a046c23c813909a600a208dc7ef09ae018c00f411190461624060870d05fa1eec04087a104d6223c3158873052a01cc075c175044a0c32030c1ed001602a4055882301920684087805108da0e9404e87a101320dbc1d388170c5618cc42e8677138e1b2c03087bb0b26031c3f781d701d601a401485c101f3051c1444027804e0ed2075c17d04ea0c1c2118459164e1682063c589018204445074061856e018415540b985921252055c1a10152002c055817b0e6102ae087830f053a1cc2054c0a11795029e2c8858f014d02862708049027102760ba80918b8e0c32013c0270349023e10a83d08053075c0d281d50052009c0d08051087e01a440282750765019e4cf80a1037603e201cc1ab0e61002e0b7800b00261de2005c00b007207ec0e68065811e1cc202dcc47171d015e3d082df02621eea005c00b03f607cc02b87a111da02bc1ef83e10c8201940f7818902cd002e005801302721384005803901c2004415e806700b6002c00985c080cf002c009801e80bb138c3f7805b83aa06940d081de801700e4070805d001605ac27381e500b607b4149801103021474270813904e2036c0c2831f046a04fc21188c880b700e400580e100ba05ac26e80110302139c392805a8017038402e803703f6002c03384e109ce04e43f884d504b1019e00581fb09c204e404e84e70fd21f4c02dc9530d6e21d419a809108e207c4097865500b61354199400b907e07ec033813900161fbc04ec271013a10bc20a8007001d002e05484d703420144007800b01fe2da2054c4d70151019e01c851d03f6090402b87a111da208c055843b09c61fbc01d80c700ce) (q (ReplayFast.packedGroup 6 0x44001800504c2073413c811e802700443988bcb0006004c3f7800509ae0082009c33d00be1152008c075039e0002007c00f0286003c001801300222ca2014c00300260004138828908aa00d40eb81d309fa11e418f8b7502d20f740de40118006001400082eb04da004c007801116f6007614b826106a20c3a008c4d5001f000c41f80131071000e03a84d51072003c3988011003a00a40198817000213644a280030d8900ce21b80010b1a13640a588230a3a2d7c01e81a68053000417587cd000a125415a856e8007000405181bf018a208c2398002803b2684002800105d600743e640218332241a00ec1cb09290046000800500ea136441f82eb0f9a0b343b4829708ad003e41c89a1000a000417587cd0ed201d4130829909ae1fbc5e48a04800b01d426a800105d61f3441c87a1000a003c008801d09b2163413582130042108c40b84b30145009e0f9817b011e056427c8128803b000427789a4802320e4000800f0b1a147400287a103521c343ef82eb0f9a09ac01088170022007439880510c5618cc31883890426271c312869b084610b421e84b30fde026413581a9133e119c2638347017a276c06a8149020a021c1f2821103d60faa008c7a1000a003c000858d04d6008440b8769107214742cc81a9133e0bac3e6801100521cc40288b71013218ac319863103ae0a2422a869d138e1a6c29b84fd002a074c10f8b7508f20cb4229813f099a0a4405a4011853a098400840218a3a029404a890c801f20fc00082eb0f9a003c00682bb0add007600082eb0f9a20e43b4826100ea0a74008c1b716e1003e41f807509b220e400987a1000a000417587cd00ea135c3f78433014a06a43b4826b125e18cc4e385d7001e1cc405e80cb17ce0e5c021846e801f0984141400d9072076440b400b8ade0002002c7a1000a20fc1a18000800b000417587cd027207f4008400181120002001c0c102250006002800d00020b24605829716c1000600087a10906000402487a08003003c001800d000a002c000801d09ca003c0058005001a000c000801d135e009a00ec099135e053421b87df0e1a06d4315863310ba271c2eb86cb06e60424077801d0b021eea00ec099029a246c21b810904d6267c2c98413084a03cc05d850d07e60fd42ee81950be615445008be700da00ca000c00b0002001400684e1133e162c35e86930272096c00e813f02c205c40348147034611b424e83a303b9007612d809080030034002801d0002073400780c9054500762e3830b02c203a418440018002001400e816102e200dc034401d8ed2001400685c704aa0c32000c00d000a171c00780c9000204e2007c00f09d201dc007c0a10e620014006800b001e1da4002800d04aa154c00f81ad0365003e00c81390ed2096c007801d02ee04640a385650ad60e1c10b848d0459007612d830e8037241c0c9852c8033005c3984003800602a400684a10906006400684a111a1006600680050942120c29d876880070284001883f001a056c00240038152000c006800505a2138401c400380420034002801b001612c403a80e105a2000c2d3809f003216a2001c43309a6000a00cc41b03a9000e12a82d102721cc41cc853300ba006400e833b0006065c51f8223071e092a010c16f00ea13640068005002e13ec3b4401b8142006a000c02102c205c4000402d8b8e09540b6401b800a003441f85c703b6016a00bc29d0ed1003603a84d50b821364002801b0ed2003404087ba801b006c005800d0e6200b441f80050ed20a5c1308045086e14742c985a1029a1b3c3498017025609842b583a3092e068a00bc01b00161f7c0068731005a20fc0028769052e098402284370a3a164c2d086c505e6011c40b86d10c1a17643868b710036002c002829704c201140a6802d002e14a41b6838700120f8c29b8183011602dc07840178aca15b40a3801700560d3c1a68aad01b1011e21b851d0b261684365866f0da218342ec814d0136018458a80cb01b20c8c02182f107a901160e58308805b135426c8005003608a43b4401b89aa13643b4800d000a002c00d802d00531e840d4883f0e62014428e84d7086e053404c86330c6221742eb887f0d361b2c0868029098e168402280470792029a016c02d0b81014643387a0805b1e840d48261107e1474433885d0d96071c1128263061a075409a80de80530f4c267881680370034002800b00362dc200ec7a103b21fbc13f801d07a6205c13789ce8037006c2e0401d8f420f4c497401b8f4206a4398801b03b207f4268805080371cc40d483d3102e24bc49380508023169c2d480b311cd003e18481650615003626a8b7117761704002803b053a098400b8963028e02142b2400580ea090c0b78011000a002c032800d001e090428a84e309761fc2007c83f0fde04e428e81790d9e1a4c0a884d7112a003c23681a2801b0194008800b000a07ec006806b067e05440e681390fbe1c34398802d107e14740bc843709760b7c0a786d10d9a1b3c11b823f0f761a64306869305d20f941f6801b001e00a200dc6510036042c08680ef012e02341598a8b0b8a07a40ce81c10bd5006e0228047040e0c94263400d800a0034120800b0a2a019402b8010801b07ec01d800d053604e400d80e111d602bc09981250011006e09c8063001a0014008800b03f6) (ReplayFast.packedGroup 5 0x1e005800900020bac0b787cd00061da400780070f41003e0b787310ed200042c682eb0f9a00941d3813910ba1b2c486850908aa1fbc18e834880170024005800302de000441f80bf030d002e0b7800105d61f343b0883e801305bc0054007852e07da002c001000a001c2ef4005800e002400284e51072003c26c80268013001c004800a803b0bd40004009800e0074007800300461e8441c825b00120054280402380060adc0028007003a073413c801f8546128c41c401d89ca0012007c0a30009001e2748005800a00743b44005800e000400f8005004600ec001829d09c2241c269800e804b00041d388811561008e27085de803f001c2a9801e800b00041758003000a00743e6883f05a20d92002c003003a1f3405c87a10006001c0008ab10da218d400582b70e6221941d3808b0b7a05d409380530242013407d80f700d2134c0028804803b1384003c00716c10026164801d04b611e4004843f02fa06c40fa821b043a0efc02a400780020b0409c80070002000c0168531053a055417a8066800f04e4001825700521cc405c87a104d6008c138801d03ae115406d8099002a2e4c259847905ae04fc411800701820d6401580d080471e84398800304ae1fbc26b80330046208c01a809c8047000c15080230ae22e4c4028025040900d6533819a8067000c00082b70add00a609c802908aa005426a84b2805300a400183a500b100a65ce800113661afc31a8003074e0272011c21504320d82010ca75000100460b7876900020bac3e6800300220e943d04011902e0044398801307a600042c6826b00422a0c58a84c112b1008626184bf08d1004e580883f0b82000417587cd0006152a008c76900020bac03a84d309ae1fbc00187cd04aa005c09c819103162812007c0410a590016127804b03fe008c119400380ea134c09c800f0a3a00041d08003000a0044009857b185d004e5b88003801e000453980030022004c40b81d700420d442598129011e0a9427c40218022004c40b8029177100760ba85bd08f1004e001801100260324000800f0a3a1664002801d050e030c26c8769052e01bc2b7401d800609c40088013000a00040e5801d0ed2136406188230182008423b846d0d6219fc2ec82f50f7605d417e82f705f203d408a81168043000c0078599009e083411d84f908e9007614b8261051d004e009801d078a007400980030022001413c8299027a008401984b50a3100ce00780010afa10ec52484e90ebd008600780010026000c00e8011128a1b14369817b0afa16341468271030a11b42d98537177604a200ec003000a0044010801309ce1c9c26a801c8043))) (q (ReplayFast.packedGroup 4 0x177c00184d9017100260b7800a800f00141e4800709d20042003c013000e00840024007800e1cc400280010016026c218814d06e2208c3ef800900621fbc00a855300120014018809b001e053421880010b1a136401e81a70a1a00ba00ac8d10011003e00280010b1a146c4f84007800e00261e480110009001e274800303561e840028431000216342cf86d10c6a221a002c007000a0382003c16f0006000417587cd000e05ec004800f09da20e2007c4e502de000c00381ab0f42000417587cd001209ac0bd80170ed2173c41f858d0e6e2e5a003c16f000e002e001801d1731001e00381cd00020bac0b787cd0006002415b800b09ca007a005c16f0e62026c003800b0012000c0078023002a2e4c01282710106208c1a280c10cd619d433b85d90d62034c236813f0651008e0b787310002000c09c80dd1046138c3f782930a7a136c257400f8012002c003816f0e62003c00082eb0f9a000c011825b06fa009605180068047026c000843b0b1a166400282eb02de1f3400182b7027203742cd88230da2183426d84e30fde0a4c0118025089e29941c284610b09009614982b70642097c2c2402380020bac0b787cd00060adc09f8169087e03a40ae853d044203bc01f8106801f00042cc82eb02de1f340018509164e096c275837d0fdd) (q (ReplayFast.packedGroup 1 0x1c269800c800b05bc03a8b7102de002c3d08009107e001400089a50da218d41d387310bbe00643b4803b000205bc2ef80030035002e03a800102de) (ReplayFast.packedGroup 0 0xea136403a8003000205bc2ef800505a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294815 : (runProg 6 (evenMask 217) (s2294815,get4 s2294815 0) p2294815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h27 h28 h30 h31 h44 h50 h52 h58 h64 h66 h73 h113 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2294815 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4125,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,Z2260,Z3439⟩,⟨(R u71 Z368 71),(R (R Z1313 u30 30) u58 58),Z2414,Z3739⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2736 101),Z3925⟩,⟨Z808,(R u37 Z1915 37),(R u57 Z3002 57),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4143,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1126,(R (R Z2325 u105 105) u125 125),Z3525⟩,⟨Z456,(R (R Z1443 u91 91) u124 124),Z2462,Z3806⟩,⟨Z701,Z1730,Z2781,Z3944⟩,⟨Z875,(R u101 (R u71 Z2000 71) 101),(R (R Z3183 u30 30) u58 58),(R Z4031 u124 124)⟩⟩,⟨⟨⟨Z259,(R Z4166 u124 124),Z259,Z259⟩,Z1197,Z2354,Z3613⟩,⟨(R u27 Z503 27),Z1533,(R u52 (R u50 Z2554 50) 52),Z3866⟩,⟨Z759,Z1822,Z2834,Z3968⟩,⟨(R u27 Z932 27),(R u57 Z2074 57),Z3318,Z4065⟩⟩,⟨⟨(R u71 Z320 71),Z1226,Z2375,Z3670⟩,⟨Z591,(R u31 Z1555 31),(R u52 (R u50 Z2658 50) 52),Z3901⟩,⟨Z787,(R u101 Z1889 101),Z2901,Z3989⟩,⟨(R Z1019 u116 116),(R (R Z2167 u105 105) u122 122),Z3372,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4129,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1092,(R Z2270 u124 124),Z3452⟩,⟨Z410,(R (R Z1337 u89 89) u122 122),Z2424,Z3754⟩,⟨(R Z675 u30 30),(R (R Z1654 u95 95) u128 128),Z2753,Z3931⟩,⟨(R Z833 u49 49),(R u101 Z1936 101),(R u57 (R u27 Z3015 27) 57),Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4149,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u31 (R u7 Z1146 7) 31),Z2333,Z3545⟩,⟨Z465,(R (R Z1494 u89 89) u95 95),Z2470,Z3825⟩,⟨(R u31 (R u7 Z713 7) 31),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2794,Z3950⟩,⟨(R u50 Z882 50),Z2031,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4051⟩⟩,⟨⟨(R Z269 u5 5),Z1205,Z2361,Z3617⟩,⟨Z546,Z1537,Z2594,Z3875⟩,⟨Z769,(R u52 Z1837 52),Z2843,Z3973⟩,⟨(R Z968 u91 91),Z2117,Z3323,Z4074⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1232,Z2380,Z3703⟩,⟨Z596,(R u31 (R u27 Z1559 27) 31),(R u52 (R u50 Z2662 50) 52),Z3907⟩,⟨Z794,(R u101 Z1901 101),(R Z2909 u128 128),(R Z3996 u124 124)⟩,⟨Z1023,(R Z2193 u44 44),Z3384,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1101 u30 30),(R u37 Z2278 37),Z3472⟩,⟨Z444,(R u31 (R u27 Z1358 27) 31),Z2434,Z3760⟩,⟨Z685,(R Z1658 u128 128),Z2762,Z3935⟩,⟨(R u65 Z849 65),Z1957,(R u57 Z3111 57),Z4022⟩⟩,⟨⟨⟨Z161,Z4158,Z161,Z161⟩,(R u71 Z1174 71),Z2341,Z3568⟩,⟨Z485,(R (R Z1498 u89 89) u125 125),(R Z2484 u128 128),Z3837⟩,⟨(R u71 Z733 71),Z1787,(R Z2802 u114 114),(R Z3957 u124 124)⟩,⟨Z895,Z2051,Z3211,Z4056⟩⟩,⟨⟨Z289,Z1215,Z2367,Z3635⟩,⟨(R Z568 u44 44),Z1541,(R (R Z2645 u116 116) u123 123),Z3879⟩,⟨Z774,(R Z1865 u116 116),Z2855,Z3978⟩,⟨Z973,(R (R Z2140 u44 44) u58 58),Z3328,Z4078⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1245 57),Z2385,Z3712⟩,⟨Z605,(R u31 (R u27 Z1564 27) 31),(R u52 Z2666 52),Z3913⟩,⟨Z798,(R u37 Z1907 37),(R u57 Z2921 57),Z4002⟩,⟨(R Z1047 u5 5),(R (R Z2219 u105 105) u123 123),Z3390,Z4112⟩⟩⟩,⟨⟨⟨⟨Z88,Z4138,Z88,Z88⟩,Z1121,Z2299,Z3501⟩,⟨Z452,Z1432,(R (R Z2458 u44 44) u64 64),Z3778⟩,⟨Z694,Z1712,Z2768,Z3939⟩,⟨Z866,(R u37 (R u7 Z1974 7) 37),Z3158,Z4026⟩⟩,⟨⟨⟨Z186,(R Z4162 u124 124),Z186,Z186⟩,Z1187,Z2346,Z3574⟩,⟨(R u27 Z496 27),Z1529,(R u121 (R u113 Z2525 113) 121),Z3860⟩,⟨(R u71 Z746 71),(R Z1813 u97 97),Z2829,Z3961⟩,⟨Z917,Z2057,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z4061⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1222,Z2371,Z3661⟩,⟨(R (R Z572 u28 28) u44 44),Z1545,(R u52 (R u50 Z2651 50) 52),Z3896⟩,⟨Z778,(R Z1869 u116 116),(R u52 Z2878 52),Z3983⟩,⟨Z1008,Z2154,Z3339,Z4089⟩⟩,⟨⟨(R u7 Z342 7),Z1288,Z2408,Z3718⟩,⟨Z629,(R u31 (R u27 Z1572 27) 31),(R u37 Z2710 37),Z3921⟩,⟨Z802,(R u37 Z1911 37),(R u57 Z2928 57),Z4007⟩,⟨Z1054,Z2251,Z3432,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4126 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1072 u69 69),Z2262,Z3443⟩,⟨Z386,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2415,Z3745⟩,⟨Z652,Z1644,(R u113 (R u101 Z2738 101) 113),Z3926⟩,⟨Z811,(R u101 Z1932 101),(R u57 (R u27 Z3003 27) 57),Z4013⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4144 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1128,Z2329,Z3528⟩,⟨Z457,(R (R Z1444 u91 91) u124 124),Z2463,Z3820⟩,⟨Z702,(R u50 Z1732 50),Z2783,Z3945⟩,⟨Z878,Z2011,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4032⟩⟩,⟨⟨⟨Z261,Z4167,Z261,Z261⟩,Z1199,Z2356,Z3614⟩,⟨Z515,Z1534,(R u52 (R u50 Z2557 50) 52),Z3868⟩,⟨Z764,(R u52 Z1828 52),Z2837,Z3969⟩,⟨Z940,(R u57 Z2076 57),Z3319,Z4067⟩⟩,⟨⟨(R u71 Z327 71),Z1227,Z2376,Z3689⟩,⟨Z593,(R u31 Z1556 31),(R u52 (R u50 Z2659 50) 52),Z3902⟩,⟨Z788,(R u101 Z1891 101),(R (R Z2906 u116 116) u128 128),Z3990⟩,⟨(R Z1020 u116 116),(R (R Z2168 u105 105) u122 122),Z3373,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1097 u30 30),(R Z2273 u124 124),Z3456⟩,⟨Z440,(R (R Z1338 u89 89) u122 122),Z2427,Z3756⟩,⟨(R Z676 u30 30),(R (R Z1655 u95 95) u128 128),Z2755,Z3932⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4018⟩⟩,⟨⟨⟨Z141,(R Z4150 u124 124),Z141,Z141⟩,(R u71 Z1165 71),Z2335,Z3563⟩,⟨Z478,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2476,Z3830⟩,⟨(R u31 (R u7 Z719 7) 31),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2795,Z3952⟩,⟨(R u50 Z884 50),Z2034,(R (R Z3208 u125 125) u128 128),Z4053⟩⟩,⟨⟨(R Z270 u5 5),Z1210,Z2362,Z3618⟩,⟨Z547,Z1538,Z2613,Z3876⟩,⟨Z770,(R Z1840 u44 44),Z2845,Z3975⟩,⟨(R Z969 u91 91),Z2124,Z3324,Z4075⟩⟩,⟨⟨Z334,(R u57 (R u27 Z1239 27) 57),Z2381,Z3707⟩,⟨Z597,(R u31 (R u27 Z1560 27) 31),(R u52 (R u50 Z2663 50) 52),Z3908⟩,⟨Z795,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z2910 u116 116) u128 128),Z3997⟩,⟨Z1027,(R Z2194 u44 44),Z3385,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4135,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1102 u30 30),(R u37 Z2281 37),Z3477⟩,⟨Z446,(R u31 (R u27 Z1360 27) 31),Z2435,Z3762⟩,⟨Z687,(R u37 (R u1 Z1666 1) 37),(R u50 Z2764 50),Z3936⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57),Z4023⟩⟩,⟨⟨⟨Z164,(R Z4159 u124 124),Z164,Z164⟩,(R Z1177 u95 95),Z2342,Z3569⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R Z1499 u89 89) u95 95) u125 125),(R Z2485 u128 128),Z3854⟩,⟨(R u71 Z736 71),Z1788,(R Z2804 u114 114),Z3958⟩,⟨Z901,Z2054,(R Z3232 u64 64),Z4057⟩⟩,⟨⟨Z293,Z1217,Z2368,Z3644⟩,⟨(R (R Z569 u28 28) u44 44),Z1542,(R u52 (R u50 Z2648 50) 52),Z3880⟩,⟨Z775,Z1866,Z2859,Z3979⟩,⟨Z982,(R (R Z2141 u44 44) u58 58),Z3331,Z4079⟩⟩,⟨⟨(R u7 Z339 7),(R u57 (R u27 Z1248 27) 57),Z2388,Z3713⟩,⟨Z609,(R u31 (R u27 Z1565 27) 31),(R u52 Z2667 52),Z3916⟩,⟨Z799,(R u37 Z1908 37),(R u57 Z2922 57),Z4003⟩,⟨(R Z1049 u5 5),(R (R Z2220 u105 105) u123 123),Z3401,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1123,(R u101 Z2304 101),Z3505⟩,⟨Z453,Z1434,(R Z2459 u64 64),Z3780⟩,⟨Z696,Z1723,(R u50 Z2770 50),Z3940⟩,⟨Z869,(R u101 (R u71 Z1988 71) 101),(R (R Z3179 u58 58) u64 64),Z4027⟩⟩,⟨⟨⟨Z187,Z4163,Z187,Z187⟩,Z1191,Z2348,Z3578⟩,⟨Z497,Z1530,(R u121 (R u113 Z2529 113) 121),Z3861⟩,⟨(R u71 Z749 71),(R Z1814 u97 97),Z2830,Z3962⟩,⟨(R u27 Z919 27),Z2059,(R (R (R Z3262 u95 95) u123 123) u128 128),(R Z4062 u124 124)⟩⟩,⟨⟨(R u7 Z303 7),Z1223,Z2372,Z3663⟩,⟨Z581,Z1546,(R u52 Z2654 52),Z3897⟩,⟨Z779,(R Z1870 u116 116),Z2888,Z3984⟩,⟨Z1013,Z2161,Z3351,Z4093⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2409,Z3719⟩,⟨Z635,(R u31 Z1577 31),(R Z2722 u49 49),Z3922⟩,⟨Z803,(R u37 Z1912 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4008⟩,⟨Z1058,Z2254,Z3433,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4127 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,Z2264,Z3446⟩,⟨(R u1 Z398 1),(R Z1335 u89 89),Z2418,Z3746⟩,⟨Z667,Z1646,(R u101 Z2742 101),Z3929⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),(R u57 Z3011 57),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4145,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u31 (R u7 Z1137 7) 31),Z2330,Z3531⟩,⟨Z459,(R (R Z1445 u91 91) u124 124),Z2465,Z3821⟩,⟨Z703,Z1734,Z2788,Z3946⟩,⟨(R u50 Z879 50),Z2025,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4033⟩⟩,⟨⟨Z264,Z1200,Z2358,Z3615⟩,⟨(R (R Z540 u73 73) u91 91),Z1535,(R u50 Z2560 50),Z3873⟩,⟨Z765,Z1831,Z2839,Z3971⟩,⟨Z947,(R u57 Z2080 57),Z3321,Z4069⟩⟩,⟨⟨(R u71 Z328 71),Z1228,Z2377,Z3696⟩,⟨Z594,(R u31 Z1557 31),(R u52 (R u50 Z2660 50) 52),Z3903⟩,⟨Z790,(R u101 Z1892 101),(R (R Z2907 u116 116) u128 128),Z3991⟩,⟨(R Z1021 u116 116),Z2170,Z3375,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4131,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1098 u30 30),(R Z2275 u124 124),Z3458⟩,⟨Z441,(R (R Z1339 u89 89) u122 122),Z2430,Z3757⟩,⟨(R Z678 u30 30),(R (R Z1656 u95 95) u128 128),(R u50 Z2758 50),(R Z3933 u124 124)⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R u57 Z3106 57),Z4019⟩⟩,⟨⟨⟨Z155,Z4151,Z155,Z155⟩,(R u71 Z1167 71),Z2339,Z3564⟩,⟨Z479,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2479,Z3833⟩,⟨(R u31 (R u7 Z722 7) 31),Z1765,Z2799,Z3955⟩,⟨Z891,Z2048,(R (R Z3209 u122 122) u125 125),Z4054⟩⟩,⟨⟨Z287,Z1212,Z2365,Z3619⟩,⟨Z557,Z1539,(R Z2620 u49 49),Z3877⟩,⟨Z771,Z1857,Z2847,Z3976⟩,⟨Z970,Z2135,Z3325,(R Z4076 u124 124)⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1242 57),Z2382,Z3708⟩,⟨Z598,(R u31 Z1562 31),(R u52 Z2664 52),Z3909⟩,⟨Z796,Z1905,(R (R Z2911 u116 116) u128 128),Z3999⟩,⟨Z1032,(R Z2195 u44 44),Z3386,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1112,(R u37 Z2291 37),Z3483⟩,⟨Z450,(R (R u27 Z1365 27) u28 28),Z2439,Z3763⟩,⟨Z688,(R u37 (R u1 Z1672 1) 37),(R u50 Z2766 50),Z3937⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57),Z4024⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,Z1182,Z2343,Z3570⟩,⟨(R (R Z490 u66 66) u73 73),Z1527,(R Z2486 u128 128),Z3858⟩,⟨(R u71 Z740 71),Z1791,(R Z2805 u114 114),Z3959⟩,⟨(R (R Z913 u66 66) u114 114),Z2055,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4058⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1219,Z2369,Z3645⟩,⟨(R (R Z570 u28 28) u44 44),Z1543,(R u52 (R u50 Z2649 50) 52),Z3881⟩,⟨Z776,(R Z1867 u116 116),Z2869,Z3980⟩,⟨Z998,(R Z2142 u58 58),Z3333,Z4085⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u27 Z1250 27) 57),Z2406,Z3715⟩,⟨(R Z625 u5 5),(R u31 (R u27 Z1566 27) 31),Z2700,Z3919⟩,⟨Z800,(R u37 Z1909 37),(R u57 Z2924 57),Z4005⟩,⟨Z1050,(R (R Z2222 u105 105) u123 123),Z3415,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1124,(R u101 Z2311 101),Z3519⟩,⟨Z454,Z1437,(R (R Z2460 u44 44) u64 64),Z3784⟩,⟨Z697,(R u50 Z1726 50),(R u50 Z2771 50),Z3941⟩,⟨(R u50 Z871 50),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4029⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4164,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1193,Z2349,Z3579⟩,⟨(R u27 Z499 27),Z1531,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3863⟩,⟨(R Z754 u95 95),(R Z1817 u97 97),Z2831,Z3964⟩,⟨(R u27 Z922 27),(R u57 Z2067 57),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1224,Z2373,Z3665⟩,⟨Z586,Z1551,(R u52 Z2655 52),Z3898⟩,⟨Z782,(R u37 Z1875 37),Z2889,Z3985⟩,⟨Z1017,(R (R Z2164 u105 105) u122 122),Z3352,Z4095⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2411,Z3722⟩,⟨(R (R Z646 u69 69) u73 73),Z1606,(R u101 Z2729 101),Z3923⟩,⟨Z804,(R u37 Z1913 37),(R u57 Z3000 57),Z4009⟩,⟨Z1060,Z2256,Z3434,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1088,Z2267,Z3449⟩,⟨(R u1 Z402 1),(R (R Z1336 u89 89) u122 122),Z2420,Z3752⟩,⟨Z674,(R Z1653 u95 95),(R u113 (R u101 Z2745 101) 113),Z3930⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),(R u57 (R u27 Z3014 27) 57),Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4148,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u31 (R u7 Z1143 7) 31),Z2332,Z3534⟩,⟨Z460,Z1447,Z2468,Z3823⟩,⟨Z704,Z1749,Z2793,Z3948⟩,⟨Z881,Z2028,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4050⟩⟩,⟨⟨Z267,Z1202,Z2359,Z3616⟩,⟨(R (R Z545 u73 73) u91 91),Z1536,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3874⟩,⟨Z768,(R u52 Z1834 52),Z2841,Z3972⟩,⟨Z950,Z2086,Z3322,Z4070⟩⟩,⟨⟨(R u71 Z330 71),Z1231,Z2378,Z3701⟩,⟨Z595,(R u31 (R u27 Z1558 27) 31),(R u52 (R u50 Z2661 50) 52),Z3904⟩,⟨Z791,(R u101 Z1895 101),(R Z2908 u116 116),Z3994⟩,⟨(R Z1022 u116 116),(R Z2191 u44 44),Z3382,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1100 u30 30),Z2276,Z3469⟩,⟨Z443,(R u31 (R u27 Z1353 27) 31),Z2432,Z3759⟩,⟨Z682,(R (R Z1657 u95 95) u128 128),(R u50 Z2760 50),(R Z3934 u124 124)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1940 101),(R u57 Z3110 57),Z4020⟩⟩,⟨⟨⟨Z158,Z4152,Z158,Z158⟩,(R u71 Z1171 71),Z2340,Z3566⟩,⟨Z482,(R (R Z1497 u95 95) u125 125),(R Z2482 u128 128),Z3835⟩,⟨(R u31 (R u7 Z725 7) 31),Z1773,(R Z2801 u114 114),Z3956⟩,⟨Z892,Z2049,(R (R Z3210 u122 122) u128 128),Z4055⟩⟩,⟨⟨Z288,Z1213,Z2366,Z3620⟩,⟨(R Z567 u28 28),Z1540,(R u113 Z2632 113),Z3878⟩,⟨Z772,Z1862,Z2850,(R Z3977 u124 124)⟩,⟨Z971,(R (R Z2138 u44 44) u58 58),Z3327,Z4077⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z1244 57),Z2383,Z3710⟩,⟨Z599,(R u31 Z1563 31),(R u52 Z2665 52),Z3910⟩,⟨Z797,(R u37 Z1906 37),(R u57 Z2919 57),Z4001⟩,⟨(R Z1044 u5 5),(R (R Z2217 u105 105) u123 123),Z3388,(R Z4111 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4137 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1120,(R u37 Z2294 37),Z3486⟩,⟨Z451,Z1431,(R Z2457 u44 44),Z3764⟩,⟨Z693,(R u37 (R u1 Z1677 1) 37),Z2767,Z3938⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R u57 Z3123 57),Z4025⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,Z1184,Z2345,Z3572⟩,⟨Z493,Z1528,(R Z2487 u128 128),Z3859⟩,⟨(R u71 Z742 71),Z1799,Z2806,Z3960⟩,⟨(R (R Z915 u66 66) u114 114),Z2056,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z4060⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1221,Z2370,Z3658⟩,⟨(R (R Z571 u28 28) u44 44),Z1544,(R u52 (R u50 Z2650 50) 52),Z3895⟩,⟨Z777,(R Z1868 u116 116),Z2875,Z3981⟩,⟨Z1004,(R (R Z2143 u44 44) u58 58),Z3337,Z4087⟩⟩,⟨⟨(R u7 Z341 7),(R u57 (R u27 Z1251 27) 57),Z2407,Z3716⟩,⟨Z628,(R u31 (R u27 Z1571 27) 31),(R u37 Z2703 37),Z3920⟩,⟨Z801,(R u37 Z1910 37),(R u57 Z2925 57),Z4006⟩,⟨Z1051,Z2250,Z3427,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4142,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1125,(R u101 Z2317 101),Z3524⟩,⟨Z455,(R (R Z1442 u91 91) u124 124),(R (R Z2461 u44 44) u64 64),Z3801⟩,⟨Z699,(R u50 Z1729 50),Z2773,Z3942⟩,⟨(R u50 Z873 50),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4030⟩⟩,⟨⟨⟨Z247,(R Z4165 u124 124),Z247,Z247⟩,Z1196,Z2351,Z3610⟩,⟨Z500,Z1532,(R u52 (R u50 Z2553 50) 52),Z3864⟩,⟨Z758,Z1818,Z2833,Z3966⟩,⟨(R u27 Z926 27),(R u57 Z2070 57),Z3317,Z4064⟩⟩,⟨⟨(R u71 Z319 71),Z1225,Z2374,Z3666⟩,⟨Z587,(R u31 (R u27 Z1554 27) 31),(R u52 Z2656 52),Z3900⟩,⟨Z785,(R u37 (R Z1888 u5 5) 37),Z2895,Z3987⟩,⟨(R Z1018 u116 116),(R (R Z2166 u105 105) u122 122),Z3353,(R Z4097 u124 124)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1312 u28 28) u58 58),Z2412,Z3724⟩,⟨(R (R Z647 u69 69) u73 73),(R u31 Z1614 31),(R u113 (R u101 Z2732 101) 113),Z3924⟩,⟨Z805,(R u37 Z1914 37),(R u57 Z3001 57),Z4010⟩,⟨Z1064,Z2258,Z3437,Z4124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294815 ok2294815)
