import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2443766 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 57728186064937) (lf 120960776315076) (lf 1666398940256026706)) (node (lf 1204243) (lf 12819226791) (lf 69825498701915) (lf 3195139)) (node (lf 102815008776339) (lf 31339638497305) (lf 65428391780423) (lf 3424567)) (node (lf 15235080355) (lf 7047159877) (lf 139104396091621) (lf 3211631))) (node (node (lf 882795696314450053) (lf 1044928033423917192) (lf 15101272217) (lf 8389615675)) (node (lf 5704491033) (lf 11879702697) (lf 106389051217826615441096736) (lf 3244303)) (node (lf 4228128799) (lf 2072749) (lf 62129454243881) (lf 3227975)) (node (lf 55528894341157) (lf 7315529805) (lf 62129856897071) (lf 3277175))) (node (node (lf 42334217707533) (lf 1053944579064430763) (lf 14698569883) (lf 70926889607261)) (node (lf 12282175639) (lf 12148170899) (lf 1013431976446263456) (lf 3326235)) (node (lf 14966579351) (lf 17114325179) (lf 7449960491) (lf 3490125)) (node (lf 125905692565637) (lf 6510223437) (lf 140203773452463) (lf 3506559))) (node (node (lf 2214731789) (lf 3288719403) (lf 139103322218715) (lf 115457138711704186097745982)) (node (lf 972865490711134344) (lf 11437260579666835849238) (lf 13134568226422340206660) (lf 3375405)) (node (lf 15100813469) (lf 6778626117) (lf 68726792478765) (lf 3514795)) (node (lf 100617059377319) (lf 1745107) (lf 132507192107217) (lf 1835104)))) (node (node (node (lf 10872832132) (lf 89464347826474012186542088) (lf 14966907031) (lf 1859795)) (node (lf 1812127763) (lf 1450033) (lf 15101321435) (lf 3285391)) (node (lf 981886983952629915) (lf 1414197357364863002) (lf 128108608413863) (lf 3227961)) (node (lf 24741763391523) (lf 12101532535097922191368) (lf 132507057627309) (lf 3309935))) (node (node (lf 2751537157) (lf 32438747504683) (lf 6376104027) (lf 8255266875)) (node (lf 5704687645) (lf 97318390276241) (lf 106390194929469984315408416) (lf 3490065)) (node (lf 6375596059) (lf 34638576148527) (lf 7047258153) (lf 3408201)) (node (lf 95119098552483) (lf 7315628109) (lf 13503521126143666995246) (lf 3375485))) (node (node (lf 112709673787525) (lf 26941055131685) (lf 53332555817045) (lf 14020102025499227553884)) (node (lf 819742003801809042) (lf 12550824099) (lf 7181475939) (lf 3244321)) (node (lf 53328528793629) (lf 17114325167) (lf 16846266603) (lf 3424597)) (node (lf 1368103) (lf 7583965201) (lf 1144046262788341934) (lf 3277185))) (node (node (lf 5436088337) (lf 3154468903) (lf 123709890928845) (lf 140203773386943)) (node (lf 118757994471560) (lf 11437512784544503480342) (lf 13134568224772871192612) (lf 3178801)) (node (lf 15100813457) (lf 55530505150469) (lf 68727060930605) (lf 3391845)) (node (lf 127005875298467) (lf 1728659) (lf 132507057660081) (lf 2064508)))) (node (node (node (lf 4630618117) (lf 92919941079177) (lf 122060287819926) (lf 8523800679)) (node (lf 945853788618670227) (lf 26941055115281) (lf 15101321375) (lf 3449251)) (node (lf 1946378253) (lf 1532085) (lf 1071984270166999206) (lf 3440955)) (node (lf 55528357404707) (lf 876621) (lf 8855504637150434525356) (lf 3441009))) (node (node (lf 2751668233) (lf 10994736874783114616866) (lf 6376087579) (lf 16980599003)) (node (lf 30238247673875) (lf 132503030833297) (lf 123710025113761) (lf 3326231)) (node (lf 86441664369572614550798358) (lf 69823216705567) (lf 132506789404841) (lf 3539273)) (node (lf 125906229436579) (lf 15906513101) (lf 140203907735787) (lf 3473789))) (node (node (lf 385041) (lf 11068532859376786292748) (lf 68725987057749) (lf 139105000063196)) (node (lf 3825475609) (lf 3825639461) (lf 13060772241828668530722) (lf 3227943)) (node (lf 53328528744465) (lf 140200551833775) (lf 16846250155) (lf 3359067)) (node (lf 56628540153895) (lf 132505178579089) (lf 62129856716849) (lf 1277980))) (node (node (lf 14026940557) (lf 7449468967) (lf 123709890863261) (lf 140203706269886)) (node (lf 50031738724379) (lf 105015642742935) (lf 128108474179749) (lf 3375413)) (node (lf 2886000675) (lf 116561924366468) (lf 59930162339885) (lf 3539301)) (node (lf 1035927981531652258) (lf 12544200349672429731908) (lf 1085498367919390896) (lf 1035927981531652258)))) (node (node (node (lf 11074084997) (lf 128104447402121) (lf 5973385241) (lf 2056315)) (node (lf 5704491027) (lf 11215841098488869093392) (lf 17114587295) (lf 3178765)) (node (lf 14832345243) (lf 1482925) (lf 62129454243941) (lf 3350935)) (node (lf 55528357437477) (lf 1925325) (lf 1957999) (lf 3359091))) (node (node (lf 92919001391241) (lf 129204361715875) (lf 14832853203) (lf 17114816699)) (node (lf 100615582834835) (lf 16174686353) (lf 1013431976714764496) (lf 3195163)) (node (lf 10671579287) (lf 11732696719070564040734) (lf 131957033582760) (lf 3293515)) (node (lf 99517145063557) (lf 13758931085) (lf 140203907735727) (lf 3383707))) (node (node (lf 1433759) (lf 15906218149) (lf 68725718556749) (lf 69826438225983)) (node (lf 119307817394327) (lf 1499191) (lf 15772475619) (lf 3457321)) (node (lf 123705863954585) (lf 1564833) (lf 68727060930667) (lf 3375457)) (node (lf 10847144912193109418018) (lf 1728595) (lf 111225898279995991998988336) (lf 1474612))) (node (node (lf 11879587985) (lf 12819243183) (lf 8265136760400524181660) (lf 70927023743073)) (node (lf 102815008792731) (lf 104465886920854) (lf 1044961022799544484) (lf 3506485)) (node (lf 12013838499) (lf 1884359) (lf 139104396091627) (lf 3539303)) (node (lf 57727649128487) (lf 990910679573217476) (lf 974947) (lf 57727649128487))))) (node (node (node (node (lf 1204357) (lf 89462576903014139050622984) (lf 14967054535) (lf 2056419)) (node (lf 188435) (lf 16040452263) (lf 69825498701855) (lf 3227907)) (node (lf 120407194820755) (lf 1405154423310975000) (lf 108203214782563847118798918) (lf 3473719)) (node (lf 12013887651) (lf 12101532535098593296452) (lf 132507057823949) (lf 3244399))) (node (node (lf 1122313) (lf 1044931881915957384) (lf 123709622493337) (lf 8523833451)) (node (lf 3556974597) (lf 132503030849705) (lf 106390194929471084095537184) (lf 3260687)) (node (lf 6375612447) (lf 2072733) (lf 7047274537) (lf 3260743)) (node (lf 55528357404677) (lf 6241755205) (lf 69826572574767) (lf 3449251))) (node (node (lf 24740957888517) (lf 1053944578930204834) (lf 16846119067) (lf 14020102025499227553884)) (node (lf 100615985488019) (lf 12550856883) (lf 1013430876934635680) (lf 3522845)) (node (lf 14966841503) (lf 12819292335) (lf 109412288176133265261609002) (lf 3227987)) (node (lf 125906229436549) (lf 7583965261) (lf 1144046262788374758) (lf 3539327))) (node (node (lf 5435957261) (lf 3288719399) (lf 123709890977949) (lf 115457138711701987074490430)) (node (lf 118757994471574) (lf 11437512784544570728486) (lf 13134568226422340206628) (lf 3440941)) (node (lf 10805780625) (lf 5167947781) (lf 68727060930661) (lf 3309923)) (node (lf 127005338443943) (lf 14698586323) (lf 132507192107185) (lf 1867876)))) (node (node (node (lf 1089541) (lf 89464347826477860678582280) (lf 122060287918278) (lf 1859763)) (node (lf 5570256915) (lf 26941189365801) (lf 140202833862875) (lf 3293443)) (node (lf 1286173) (lf 1414197357163397146) (lf 131407143526567) (lf 3277113)) (node (lf 29139809902627) (lf 12101532535098593296392) (lf 139104127590605) (lf 3342703))) (node (node (lf 22541666230281) (lf 32438613270563) (lf 6241869907) (lf 8255135803)) (node (lf 5704687621) (lf 132503030833321) (lf 123710025212121) (lf 3178773)) (node (lf 4228112407) (lf 34638576148511) (lf 7584161833) (lf 3424585)) (node (lf 99517145063587) (lf 100344827939109294114897932) (lf 13503584177088541573166) (lf 3391869))) (node (node (lf 918820095555379332) (lf 59926672416811) (lf 68725987057755) (lf 1711436586065690716)) (node (lf 1253401) (lf 12550824083) (lf 6778806307) (lf 3359011)) (node (lf 53328528793625) (lf 17114325151) (lf 15906726059) (lf 3473749)) (node (lf 30239321546787) (lf 62128917192721) (lf 1144045712696983726) (lf 100065759117336))) (node (node (lf 82209907429036952849055752) (lf 4228243499) (lf 139103322218709) (lf 140204511707358)) (node (lf 1269787) (lf 105015642841255) (lf 13134568226422339960868) (lf 3211569)) (node (lf 1335331) (lf 11953940565911115702276) (lf 62129722466349) (lf 3424613)) (node (lf 127005875364007) (lf 14698569875) (lf 1085498367919587536) (lf 2080894)))) (node (node (node (lf 303109) (lf 128104447402149) (lf 122059885166742) (lf 8523800631)) (node (lf 1946361875) (lf 62125695672361) (lf 140202833862815) (lf 3482023)) (node (lf 6241361947) (lf 1532077) (lf 1044962122311188646) (lf 3522875)) (node (lf 55528894275619) (lf 876635) (lf 9298240007368015970476) (lf 3457393))) (node (node (lf 84122371432581) (lf 129204361732267) (lf 6107586587) (lf 16980598971)) (node (lf 30238650343447) (lf 11879653521) (lf 123709890961617) (lf 3473689)) (node (lf 10805829783) (lf 69823216672815) (lf 132506789388457) (lf 3195211)) (node (lf 99517413531813) (lf 14027432077) (lf 132507192090799) (lf 3506557))) (node (node (lf 148437157003280) (lf 11068532857727317475340) (lf 68725987057741) (lf 2089087)) (node (lf 31338296188937) (lf 169328549208100) (lf 15504023779) (lf 3375401)) (node (lf 10625473221738958618640) (lf 140200551833759) (lf 9224444023324234498218) (lf 3244383)) (node (lf 56628540137507) (lf 132506252353681) (lf 111225898279995991999184976) (lf 1376296))) (node (node (lf 10805715081) (lf 7449600047) (lf 139103053717709) (lf 1148555359906676926)) (node (lf 32437673615379) (lf 104465887019174) (lf 130307497435301) (lf 3391797)) (node (lf 10699552938607316860963) (lf 125358017388676) (lf 68726792233005) (lf 3359079)) (node (lf 1384489) (lf 121510599237843) (lf 1085498367650955440) (lf 1384489)))) (node (node (node (lf 13221568645) (lf 792726454291169416) (lf 6510288921) (lf 8523849851)) (node (lf 5704687635) (lf 11216124826914795126800) (lf 1144037465621479582) (lf 3244301)) (node (lf 14832345229) (lf 1482909) (lf 7047274597) (lf 3547567)) (node (lf 29139809902597) (lf 1925339) (lf 62129856929895) (lf 3424627))) (node (node (lf 83572548509828) (lf 129205167022243) (lf 16846135515) (lf 16846250171)) (node (lf 10268893331) (lf 8855234388183685070992) (lf 8302034753247350751392) (lf 3244315)) (node (lf 12819095707) (lf 12819325111) (lf 1925227) (lf 3342667)) (node (lf 125906229469349) (lf 15906611405) (lf 140203773485287) (lf 3408255))) (node (node (lf 11678236816) (lf 15906218125) (lf 68725718556701) (lf 115457138711704186634747998)) (node (lf 119307280507017) (lf 34638441930791) (lf 15504007331) (lf 3506473)) (node (lf 15100813471) (lf 12752126112) (lf 62129722712109) (lf 3408225)) (node (lf 96218610196643) (lf 6107603027) (lf 111225898279995991730552880) (lf 1490998))) (node (node (lf 14027071633) (lf 11745452199) (lf 9298167940976811278492) (lf 70926889525345)) (node (lf 120407194837147) (lf 31339772813353) (lf 1062975421309026468) (lf 3522869)) (node (lf 15235063971) (lf 4765294601) (lf 132507057873069) (lf 3359083)) (node (lf 57728185999399) (lf 120960776315090) (lf 974931) (lf 57728185999399))))) (node (node (node (node (lf 1335429) (lf 89464347826477860678582308) (lf 14967054487) (lf 2056403)) (node (lf 221203) (lf 16040583343) (lf 1576312652513886238) (lf 3252619)) (node (lf 837756402579759250) (lf 1531963) (lf 108203214782563847118798886) (lf 3506487)) (node (lf 8338730055520019054755) (lf 12101460473105837752328) (lf 132507057823917) (lf 3260783))) (node (node (lf 1140924421) (lf 1044931881915941000) (lf 123159866671256) (lf 8523833435)) (node (lf 5704687641) (lf 16174686383) (lf 106390194929471084095471648) (lf 3293455)) (node (lf 2080595991) (lf 1135009372759752860) (lf 7584161893) (lf 3342663)) (node (lf 55528894275589) (lf 7315497029) (lf 69826438324327) (lf 3187075))) (node (node (lf 42334217805837) (lf 1053944579064422562) (lf 9224371956933029675162) (lf 1711438235534573676)) (node (lf 12282159251) (lf 12282388643) (lf 1859683) (lf 3522847)) (node (lf 8191210140627843104918) (lf 12819292319) (lf 16040960235) (lf 3277139)) (node (lf 6641602578041397330052) (lf 7584096337) (lf 1080995317913796782) (lf 3211649))) (node (node (lf 3288473609) (lf 4228259887) (lf 139103053766869) (lf 115457101795695841518534718)) (node (lf 118757524684936) (lf 11437512784544570728470) (lf 107598382910851810972958756) (lf 3457325)) (node (lf 123705863905425) (lf 6778691653) (lf 62129722662957) (lf 3342691)) (node (lf 127005875314855) (lf 14295916691) (lf 132507057856721) (lf 1884262)))) (node (node (node (lf 872488965) (lf 89464347826477860678565896) (lf 122060287918230) (lf 1728691)) (node (lf 12013723795) (lf 62125695688749) (lf 123710025195679) (lf 3326211)) (node (lf 2214830107) (lf 12819325099) (lf 131407143297191) (lf 3359035)) (node (lf 55528088969251) (lf 12101532535098593280008) (lf 130307497500845) (lf 3375473))) (node (node (lf 1677860873) (lf 58827831877675) (lf 6241869851) (lf 17114833147)) (node (lf 10182981046451145162756) (lf 11879686289) (lf 123710025212113) (lf 3211543)) (node (lf 6375596055) (lf 69823216705591) (lf 132506789404901) (lf 3457353)) (node (lf 125905424130211) (lf 14027432133) (lf 13503584176538450182190) (lf 3416479))) (node (node (lf 918828891648401540) (lf 59926672416805) (lf 68725718605909) (lf 1711438235534458972)) (node (lf 1677910025) (lf 6863008549520194945170) (lf 7181492323) (lf 3178789)) (node (lf 53328528777241) (lf 140200551866551) (lf 16846282987) (lf 3490133)) (node (lf 56627600613411) (lf 132506252353741) (lf 1974385) (lf 1245208))) (node (node (lf 9731940489) (lf 7449468971) (lf 123709890928797) (lf 140204511707326)) (node (lf 32437673631771) (lf 105015642841239) (lf 130307766132963) (lf 3244337)) (node (lf 2617548835) (lf 125908377247941) (lf 68726792429645) (lf 3457381)) (node (lf 819750800968704162) (lf 1744981) (lf 1085498367919587504) (lf 819750800968704162)))) (node (node (node (lf 565253) (lf 97318121824393) (lf 1777753) (lf 7986798647)) (node (lf 3556974611) (lf 62125695672337) (lf 17114587355) (lf 3514795)) (node (lf 51129237069837) (lf 1532061) (lf 1071983720075411622) (lf 3277119)) (node (lf 29140078370853) (lf 181426532859980) (lf 9298226494919463764140) (lf 3482023))) (node (node (lf 92918464454789) (lf 129204227498147) (lf 104576584825608357357961242) (lf 17114816747)) (node (lf 1252017190694215698) (lf 16174686377) (lf 123709890961569) (lf 3490073)) (node (lf 12819112095) (lf 69823216672799) (lf 131957033582820) (lf 3244363)) (node (lf 95119098552453) (lf 14832738501) (lf 140203907735783) (lf 3539325))) (node (node (lf 1302673) (lf 11068532859376786243596) (lf 53332555702301) (lf 69826975227999)) (node (lf 84628054252200188107210760) (lf 12148170917) (lf 15772459235) (lf 3408169)) (node (lf 10805829789) (lf 9371806279240076607646) (lf 1941613) (lf 3318163)) (node (lf 56628540203047) (lf 123159329734800) (lf 111225898279995991999184944) (lf 1409068))) (node (node (lf 11879456905) (lf 11879702699) (lf 121510330736797) (lf 70927023841393)) (node (lf 10404368998033204142098) (lf 104465887019158) (lf 1062977070778040516) (lf 3424565)) (node (lf 11208532131) (lf 1630279) (lf 110016382146554406048989228) (lf 3424615)) (node (lf 22542605918217) (lf 119311307530437) (lf 1085497268139327664) (lf 22542605918217)))) (node (node (node (lf 13221601413) (lf 1044931881915957412) (lf 15101272277) (lf 8389615723)) (node (lf 1946361861) (lf 11879702701) (lf 1843297) (lf 3162383)) (node (lf 990879889489084556) (lf 2072757) (lf 57731273498665) (lf 3342661)) (node (lf 55528894308389) (lf 15705260236) (lf 69826572574827) (lf 3228023))) (node (node (lf 92368641532036) (lf 837765199746654370) (lf 14832853147) (lf 16846119099)) (node (lf 100615985504407) (lf 12282405043) (lf 1013431976714764448) (lf 3277083)) (node (lf 14966579355) (lf 12819325103) (lf 7449976939) (lf 3440973)) (node (lf 125905424130181) (lf 15906480269) (lf 131407411994799) (lf 3441023))) (node (node (lf 1187857) (lf 8707655931444491223180) (lf 68725718491165) (lf 115457138711704186634747966)) (node (lf 119307817394313) (lf 34638307581975) (lf 15772442787) (lf 3522857)) (node (lf 10805813401) (lf 1613893) (lf 68726792478821) (lf 3440993)) (node (lf 100616656707747) (lf 5704933395) (lf 111225898279994892218925104) (lf 1523770))) (node (node (lf 14027202705) (lf 12819226795) (lf 9298154428528259072156) (lf 1729453183866896480)) (node (lf 120407060603027) (lf 31339772813337) (lf 1062977070777794724) (lf 3359031)) (node (lf 11476983971) (lf 5436399625) (lf 139104127639781) (lf 3539307)) (node (lf 57727112241161) (lf 118761551708356) (lf 1007715) (lf 57727112241161))))) (node (node (node (node (lf 1335443) (lf 89464347790445215167578120) (lf 14564253847) (lf 2056371)) (node (lf 679955) (lf 8781505959783715651750) (lf 1576329145188302878) (lf 3260675)) (node (lf 981871590655615122) (lf 1414197357364863018) (lf 108203214782563847118569510) (lf 3522871)) (node (lf 1351717) (lf 12101532530699875680264) (lf 139104396091597) (lf 3285391))) (node (node (lf 22541666164741) (lf 1400875) (lf 1794139) (lf 8523833403)) (node (lf 3557007365) (lf 11879686313) (lf 106390194929471083827036192) (lf 3326223)) (node (lf 4228112411) (lf 1564735) (lf 62129454227497) (lf 3375433)) (node (lf 88255274378863047984037892) (lf 5167947789) (lf 69826438291503) (lf 3219847))) (node (node (lf 9887797112474236461060) (lf 1417261) (lf 1810525) (lf 1711438235534573660)) (node (lf 12282224791) (lf 12282388627) (lf 6913040483) (lf 3178785)) (node (lf 1318945) (lf 17114325175) (lf 15906726115) (lf 3342675)) (node (lf 8412526040113556504708) (lf 6510223377) (lf 1144046262788374702) (lf 3244417))) (node (node (lf 3288604689) (lf 7449485359) (lf 121510733455517) (lf 140204578693311)) (node (lf 972865490711134344) (lf 11437512781245968597014) (lf 13134550210374361710628) (lf 3522861)) (node (lf 15100813465) (lf 6778560517) (lf 68727060930637) (lf 3375461)) (node (lf 100617059360931) (lf 1794259) (lf 132507057856689) (lf 1966192)))) (node (node (node (lf 106501) (lf 97318121824421) (lf 118761350283414) (lf 137454121795762)) (node (lf 12013756563) (lf 62125695688745) (lf 17114603743) (lf 3350935)) (node (lf 18143888236557) (lf 9224227823600260169882) (lf 1071984270166999238) (lf 3391803)) (node (lf 29140078338083) (lf 745549) (lf 9298240007368016167084) (lf 3408241))) (node (node (lf 2751602697) (lf 58827831894059) (lf 6376087635) (lf 16980599019)) (node (lf 1237015) (lf 16174686381) (lf 123710025212065) (lf 3277079)) (node (lf 6375858207) (lf 69823216705583) (lf 128108608659625) (lf 3490121)) (node (lf 125905692565667) (lf 14832771277) (lf 132507192090855) (lf 3441021))) (node (node (lf 918828892453707908) (lf 11068532859376786292772) (lf 68725718605853) (lf 16980484317)) (node (lf 2214797321) (lf 1482805) (lf 6913024035) (lf 3211559)) (node (lf 53328528777233) (lf 140200551866543) (lf 16040943787) (lf 3539285)) (node (lf 30239724216359) (lf 123709085556881) (lf 70926084202545) (lf 102265050841116))) (node (node (lf 10805715085) (lf 4228243495) (lf 139103322218701) (lf 140204511576254)) (node (lf 32437539397651) (lf 100617327796375) (lf 130307766132901) (lf 3309873)) (node (lf 2885984291) (lf 125908377182341) (lf 68726792429613) (lf 3506533)) (node (lf 1035923583082487970) (lf 6241820755) (lf 8892402629997261095088) (lf 1035923583082487970)))) (node (node (node (lf 9463472261) (lf 128104984289447) (lf 6510288981) (lf 1684415537855905846)) (node (lf 3557007379) (lf 62125695639569) (lf 140202699612319) (lf 3547567)) (node (lf 10478164982626875817996) (lf 2072763) (lf 1908841) (lf 3309887)) (node (lf 24741763391493) (lf 1794253) (lf 9298240007367613317292) (lf 3539313))) (node (node (lf 92919001325701) (lf 129205167038635) (lf 14967087323) (lf 17114816731)) (node (lf 87421443301523) (lf 132503030800529) (lf 123709890896033) (lf 3522841)) (node (lf 14966595743) (lf 11732696719070832476190) (lf 128108541542568) (lf 3260747)) (node (lf 125905692598437) (lf 15906480325) (lf 132507192058031) (lf 3359103))) (node (node (lf 1433745) (lf 15906218155) (lf 68725987057693) (lf 69826975227967)) (node (lf 88520954929289) (lf 12148162724) (lf 15369789603) (lf 3424553)) (node (lf 10805829785) (lf 1564849) (lf 62129722712165) (lf 3342687)) (node (lf 10847144907794660253730) (lf 131955422757008) (lf 111225344864161882050265136) (lf 100067638165556))) (node (node (lf 14026940553) (lf 11879702695) (lf 139103053717661) (lf 70927023841377)) (node (lf 87421711769747) (lf 100617260679318) (lf 1062977070778040484) (lf 3473717)) (node (lf 11476967587) (lf 21878325319) (lf 132507057873125) (lf 3457383)) (node (lf 57727112241189) (lf 121510599237829) (lf 1007735) (lf 57727112241189)))) (node (node (node (lf 13221798021) (lf 8560081976655523119240) (lf 14564368537) (lf 8389615707)) (node (lf 3557007385) (lf 132503030849709) (lf 106390194929471084095537232) (lf 3211535)) (node (lf 2214846487) (lf 1417373) (lf 7584161895) (lf 3211591)) (node (lf 29140078338053) (lf 1679437) (lf 69826572574823) (lf 3252619))) (node (node (lf 24740957921293) (lf 1053937981860438178) (lf 14967070875) (lf 2072701)) (node (lf 10671562903) (lf 12148170915) (lf 1013431976714698912) (lf 3293467)) (node (lf 12819095703) (lf 12819325087) (lf 7315742763) (lf 3457357)) (node (lf 125906229502117) (lf 1712209) (lf 140203773485231) (lf 3473791))) (node (node (lf 1140957193) (lf 1433647) (lf 123709890978005) (lf 115457138711704186634616894)) (node (lf 87971199107208) (lf 65425170161703) (lf 1876069) (lf 3309867)) (node (lf 10805813393) (lf 5704884293) (lf 59930565189677) (lf 3490145)) (node (lf 127004935774371) (lf 1522266157712302098) (lf 132507192107241) (lf 1736788))) (node (node (lf 7674638256168252833928) (lf 16040452267) (lf 1826911) (lf 3162371)) (node (lf 120409073885339) (lf 31339772715033) (lf 1892455) (lf 3408183)) (node (lf 12013854883) (lf 7047094341) (lf 130307900350637) (lf 3244397)) (node (lf 57728185999397) (lf 120960574963908) (lf 811091) (lf 57728185999397))))))
set_option maxRecDepth 524288 in
private def p2443766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c36847218f3e1c8238dc7a710c91a063d386808d3b1e9434e41318e3604c236ec71b0db91b9e38d86e68c031e8c300472b8f461caa387c7ad0e1d1a863b086a080d71d84035472f8ec21cba352c7950d491cfe3ca87928e7b1e543bb472d8f2a1cb22a1c7b90a8510d63dc843482e71ee40b946178f3a185a39cc7a10c2d18063cd86008a871dec2a146cb8efa150a268c76309a110d63a8843487bf1d0c1ef46c58e8e0f7a354c74507bd0eae39e83aa8d4b1cfc1d546a18e820eaa1cac739072905ce365817282631b14098406b8d5201aa029c6a500a51a7634e80528d171a8402940018d160002343c68700011a363468000919b11a446647ed8c2a1fb2473c3e311cd202613d880891f709fc47d4943898e14124a0c34706b524fe24784bc8d471a8c029493d83c60a1a340c681000124ee01a821a92730744104493788fe19ca389c7af0c891c3638d87128d9b0c2437882798f721c3203cc07904f119fe06282f4834f00040d3867f0f4a1b323ccc7b90f310a7e158829f00b51d9600084d10d1a1c643b24935816e24ce1f58090926308d40c2492f81561a0e07a80010d061aea399c3950b521ccc3d38780925b11fc205492b818e0bd2494c60705e5249e1d783bb0be1249615c83d30be1248e0c0892182fe183a363c5b50bd9054e02981530d3a1e94363491f8b7619b248ec61b0c8d1aae05780e2866f0cdc35580528d471e1c351491b8b1217c223ec10b08f9246605b80e2922f1b64102491581761032489c22d060d244600d84f8921f078417946638c36198a486c439086e102a485c3450686016a484c69105a520ee159883a8a9b19c433786070a9a0bcc0f285c4920f0d441a9805a920b00e403f49038032037a480c3c50bb923fe0f185c10a211bd615a835a8cc71bd4331864691fb02bc23f840c91f7153c11f48f98c3619dc32f48f7814a02a40a948f58b6a143a479c4db0c1d23c623b88ef87c20ffa476c62111d7115c323473b8e760e52474c19d0a4e083245fc4c70a3a226c45f84e291cf119422248e587d20242471c2d711c318341fe48df803600ea46ec76d09c5236e26684cf0fed22f605980b10ffd20fe1b288bc8db320fc36c48d98c8a0ab641085dc853b0ab414e805a8fe30a643f8805291af1db42704847829a12a23b6c8470ed9230e20d88c28d6f158c32246978d2e1ada46ac62d0fd51a7e34f805291a71bcc39448d1883e0fe2467c32706b5233630284c311970eb41fc46938d261b62464c0bb012109d613a8240918f079417946d78f461b5a462c52d09ed230e1e284a89183031417b47358e6a0e5245fc7690da922f626384e091770d9429284ea9173030417a48b78a5e13da45ac2b50be922ce06b821a9163077417948af86da13ea39bc19704191a261ca86890e6d22b60e7832905c51ad63b086b48d231bd437b86910d261ebc3b688ab8c9617f4271488989a614bc44448a9912206f4453c22109ee13e41db801b06e1229629583c50715228e06082f6914318540e882e290bb188433a832d0c262174322489f8a5e087244ec4e30bfa191244dc51d03a2081244cc1d10a460822449c4651125225e0b1871585660d6a355c6a30f0e1c52056c001015a19fc3d286aa912b0db41fc489387c60ffa448c1bd06de13e2447c62d09a616ec2be85110cda154c27b81df03c60d040db823c911b16bc26c850e911702f402d481390261c32444c1ad09ed221e37e87a8910b0a8c02d48838aee135427a488185720a9402d487f898e138a43ec3cb0bb921ee30d86448cc71e8c3d746618cc617dc33048798c4e0c1a43bc4e710eb1fec16948738fb206743f148718f5e1d263d1874890df0a9c430486d8c260cb4172486b856a0892434c2810445219e2cf85d290cb1ccc1ca4863891e19ba430c1a904350cfe1f083fa867b0cf419f485f886210b4252485d8cbe216e3db87a890b30d241a5805a90af088c0ba822490ab19ec22884a890a70cec17a485189a613d2427c3b7076a1942426c62d0ca11c8e3c387229097186c2b7864490931884323483d84aa20f432248478f2a1ec2422c3470cd90cfe19f805a908707841a182f884f309e409a805a90830a840f08222907f1a4c37b46c38d2e1b0a41ec7b10dcb1e54372483b8542016a41cc78f0ed31eb43b4483787c60fea41ac45b0c951ae63d386b890670f94048476b8f461daa418c2b50bd920be3db8758905b1bf4369482b865a197a414c053072a1a7c3d3873287eb18241fa84f8904f11b41fd482588d60fea3afc7610ebd1eae3d587ad0eb5208e1f0840e9043200c3c7481f8f6e1e323bac7a30ee91c1e34b87068f6f1ee43db46338c66183a40ec4d30a5e144240dc7bd0e031e8c380481983a2141237dc6970df5205e1f0840a902b155432248138f721ea2408c3e507f51e663cc8600901f0ad40ab835a8d4f1c94347c0530d1e1a9a406c19505a5202e0d082d2901305f40f8480782b605a402d41bf8b0a06fc27b4805833a0b4a3a6c7f50f5d1a5634a874c90071eb43d5480187d6183a3b9c7b90ee51bf63dc86fc8fff000402986810f4e1a7a342c0010d071a1434147fd89c61fee37b87f98f2a1db210fc0230512087a3fbc001072a1a0c3cf87348feb1a4437a47f38c421912379c7ad0de51fc634e87a50dd11fbe29881e504451fb60ea85a10a09) (ReplayFast.packedGroup 6 0x6c10d4a7b88360f1433d87aa9353192c3d787490ed626a245dc76b117523d647a85b5080619aa45dc2d1117529be2288a6f107d29e623f84a494ef0f9453a860d05ad29d60d581b9001129ce23a8467073929c61fe83fb06ba111c2708a6f8eda1932536c3fd07f60ed41b947ab829a115c25487ab0c990d460f0835105e529662b189bb14b129ae10e8019044529a6154803514cf06d411248b1858a22c2532c1bd0449298e1db85f494c3158c4e04a238ac6288c52c4a5f865a254a52ec34705e60d6c0f0815494b70d242dc866c94b3158c52a4a578c260ccc34f84830cbd2956263851909c5030e163890b0186016a529c05b10b20d6c09b866e94a30cb41744a4f898e146428240c381860bd235ec6a30d7a20a407a8629061108be39a822f0d15209620e8824949b122c31b866e949713642d7851494930b140f482f6948f14241bc4a45843a01d411048eb8c3623aa460c2c71181290e0de81ad00111b3631086cd05a529062c3857907391cde31b8736932713244c94a3f85660a84485805b147b02f417c4a3b818228e620f882291bb23744254a15889e285251bc5c1069219b251ac6d10d1528ce04b8680946314b44284a2f833a13aa4cdc52d133505560af8154945b0ad410e4a2b8b5e13642884a29816e037a0aac15500b5289e2698585036e13da512c2ab0bd9187630e85610c89288e3b6887a944328343234a1f855e161427a84f70bea07041d68370943b0a040f6482f8cbe20bc251496192c2197250dc0930d09256e40186d4870713844ad838291af19342ff88d69433134c26b81f0942f112c50ac61f0c8d284e32386450752112c39a4a11878a115c1564a0f85260ab2506c44707f523a60ce88e914171b5437982d290ff158c0ce887e855b0ab43264a098ad21932503c67510f5281629085a10bb5280e2ac861d0c8928062d1859d105127fe3d5864693fb006c00f822093f70f1428f886693f3158c29288d893ef190c3d5849e93eb0f1425349dd93ba13d234cc69d0d32011a4f9c4070a2527be31189ee93e30f841fc49ef8c4a20a2353c9450d4e0d841c149ed80460e2a4f5c4d90c1d27a61fe89e7803603924f2c46507f5278e312865a93c31dd43de865a93bf17fc274495d833a25724eec01f06e1219e33c886693b70a4c43249d987c2183a443c88705cd275e16b88e313a70b0415f89d293ab134c28949d386de0022324c649104217624e8c30f062a041a4e7c6010f5d273617382e30d0e04ac35780b4910b0a04141866c847f09ec0be823e856f0adc44249cb857a0bca429c2c310a5141e0e888a10a0e1cf438149c982fe07b24e3c45f091612f2445c90b05e60bd40f5888a9333157c4cc49c5857a0bda4e1c0c11045246e16282c7001122fe0cc82930aca22fa158c2b107a2246a4d8c2ff13611f3e18d87ce903f207c2e949c190f620842ea49bf901a065437b8693113126f64d6856f13771fe43d886449373191441085d2936f158c0ce89b58c8a26ce3a682d2936300c4291861503a222643cf82e70416065c4d7c291117926b62b7895693570a0c0f649a989c217fc1f849a78612022429fc307061214fc07a86c10e7526962b4829311b1268e15e82d693430b0415f800892d70f1429586430f5e1ec43d9872b0e7e1d7c45285dd0ba6127c14782970b3e25aa194c32b06521a2a4cfc3eb133b0b04307497581e225d24cdc4d3037d266626489568f031e042d44997899213824c0c0b3130126562d886350cd5264e39a84cb0d0925be38d833312de20a24c8c4db03d214424c7c18b0d011bbe196865c8537014c377829a931b1ae407a498b86160c1c09380f49313167432e4987824a0c220c6c4cb03191cde1f3860e804f009c39b498581ea0c224c1c189039608123d1c2e30f460b924c0c32b05c925fe1ae84fa92fb1604328497b85220832199c33506661a7a0c6c18d09c525e60a784a892ef1124251497587b61124240843492e70484091865e92c7189c241896292e3189c197896f8b4619724b6c5990a2125ae24186a692d307244a1496788fe25962cf86110cb5174625385d10cc1155e2ab84c909c5258e198865e92c3207c2ea494d8ab625324afc73d0ded2576263851d09c5256e3b4872892b3162c2be839c92af066427145c58a8a17124aac28103dd254e313894e92a30f1c1e08944929f18442cf865c929b15ac4a2494b90c61f824a4c3230fa1251e19087d4928b1204241882890cb00c443248e78456133c0b9488f852200fc12a48658a5608323ffc43101e91cb62b288ba8d671cb435947b98a821eb600086df04611e9e01888a48f47073c3d147a584521ffa3d1c1cb11791e8614985dc8daf177436b87908f3f072c0c482088d4f1a9c1bb479d89f213dc1db83708f37015415d406b807e0f1c0354795833208323c9c61305c51e1e30283fa8d57072435582e68f0b16ec26c85528efb1bcc37f477b8c7a11123bbc4d50c1d1d1616587448ec70eec1db83fe8ec3120439d86890d521a34265879882030b2c1f280b7020202423aac60507f91d4620f80e88e8f18341ff4745859200223a1c52f111d1c6631888e68d1b1c6434646c18e321b02358c7190d610e563aa839480a71d5402940018eaa000235fc7550d7d1a1e3c386868e831e1c3c246178f3e185a1efc79f07bd1c263cf87088da3)) (q (ReplayFast.packedGroup 6 0x27cc17b4ad78bf21594293895695ab1f5419087e884070a241014a0b94160832569c5850f192b463ef87d108ee1fa24bcc46508e60e721e5c3cb12f12b3e0648412959b0254051868c9597107c4eb4ac98ace1932563c56708ba1932562c5690c892b0e18887dc90e30d942b183f110e2190a0bec17d03d92b06509809513c12afe20f8816957b067417d820895770bec4504ab981060b9a55bc533037628b255ac2fb10192ace05882e69563067443a895c913b1bdc3fa87f90f5e2272557c1e905e52ab617d87da91fb23f432f4aab81361a02554c0a50f992a9e3f187e70ac61fa2457c1af0b1a22ba552c57f0b1a0e72550c56309d52a7e2fb86448f270cb43c94a6f8d021b3c0ec4a69878a2692530c5f3076217b2366c1a10d9929462b781991079291e32f82730cb528c60298788944f15bc4d44a238a2e17b2502c57709ed27f624784c100ee216248ac3e9122927860cd818b0d09274653983fa8f2b14a43ca496d839225b24e1c2370af616bc2a940ff81fe1dea4e0c8d508ca19424dfc03901bd25be309896e904b0bec4df46b3805a1aca402c2fb1009165e1f088248b1f163c1cc85968f470bfc3d145d18cf21742359c41b0d6525fe28d8a6e8a0f185428349758cea27024a6c67514c121fe290887e927714b4513406b829e01aa462c675144522ee1478a0490df18ac4ba486785522a9241fc51b107d21063098a508f1b134c4624785953e1f4a3bac58114611cf631a87848dd31e643b346b3878e05441c586b301a91a7633d864c8cc30b4c053898e8b931db432544e586ce069427344cd81c60394039803c898b0eb41eb42ef87c21f7a13fc4c70a36138a09cc30f02722742069c4150836105c3e689c30fbd019e03480670bb1005e33c80170fba0c543e8814d08360f1418b87e90c3627fa00bc2ef0c4e1f645478a9f0fa6005c3f186790b9a194c065827f0fca1394308859f12ca07240ee87c30f821efc386872f0ebe1cf439f84cd08360f1428f89f510ce14140698555098a25fc1c644cd837a002416380c507d20bd4193830901d60242177c7d9151e2a7c3e980170fc619e42e68653019611fc13f84e503ba0bbc0de85c885df2a7c3e98a8f0cf21f6400b87e30196194c2e6827f09ca078423f84cd152e0de417744cd953e1f4c54786790fb2005c3f180cb0ca6173413f84e503ba07243f2859f0c22120c23f805d056619841128517078a133426285050ee61dd43c687bd10ce176c4b8869d0dd2253414c44cd8196194c54787d908fe2a7c3e980170fc60acc2e6827f0cf213940ee8661044a291c543800905de0f1428b805d03921f942cf86110c4e1a9c1f0836f0c1e13ec2aa854910ce1e343b987b70a0a25c42668945073e0e743188aac8d4f293c3ec4661806a17261bc8a87001113963f283050b9a194c27282c5116206b426b8327030a254c11387c30a871c3443c44e5918200240de85c312160be406382f300b6182c27285428b870acc49d4543837a0a841a182870436006c27d854b04ae090a272c1bd0b92170c15085450436006c27d427f83ca134c2978aa11182210428880091486171c4fe854509f9005e06583c50a4a198423f88bb09fe079447887dd04fe1f54153801684ff15940d08483090214941e2841b0cf2150c43785d30bba168c14a86a7128a1ca413f83610ed2132c272486f8f1e1da427184eb012a132c54145438c4e15942ce84c90aae08b42a1876684ff15940d085250e521da42ab84eb012a2a0a00bc0cb078a149423f88bb03ca230420d86790b9a194c18987dd0c4e005c00482c51162136c0d4886f064e0d0c0c28023044e08d42e3851506ea2aba00bc1e5154e031c29283c5036a2a9410d890b00b6006c00b82f30c16183413f48bb89be17343f283790a6a2a6c54388410faa0a9c55181dd05de29a400446618cf22aac4f08525078a106c33c88bb0faa0a9c18987dd0c4e25943f281e515520c9c48582ed0cc216644608aa50012136c0d4886f0a2a06140118375044e2abe1c5872704f221e2554c67906261f7431389650fca07941538525078a0bcc458860b0c1a0b1c00481b5043600d400d8017018e016c13fcaa90a2a166413f825d06421554556c9b90fd12aa620383fd149f02943ef48f186760b0c17948bb883619e45548565034214943ad875d0ed2200c45d84eb10961f7c04f835d0fd223c43e849e18a4a0f1420d867913c21f540d0856515361f940f282f905ee214c193890b0c160b1416387dd0566002431380350436007c52785990a2a0dd4555865f0bf20e0c27183650ede1f7c3af88ef088e127a555c41b0f821d7c554c0d113e9293e40f866093c319e442987dd0c4e2a9c0e481e50fca18442cf89e1149d2a9e15388c105f20bdc48582c500122a960da893a954729ac10e81a900112a8645881ad148a242a4eac52f13a92a7e18087d8953b158c43d4a99818e0be2534ca69152d0bbe30682ef0825210642081e105422a6400c821c9537159452a883910cd27fe22b89ff09512a6602b803b10812a5e485892b00b52a56522803b04412a4e306840a94ab06842b28a5495230acc01a8224951f1f6417e87da951b216c4a94a8b89b6077c2884a89845a150a543c3e9018a104a542c3c707192a0e1b083670fed2a0617b813f05e529fe30d86770cb526a61b289a894fb) (q (ReplayFast.packedGroup 6 0x1f9430a87db07c221344ac839d06f213543bb8925123606f427d40cf83ca29ac48d40cd95a61f8406685970cc6185c16780cf056a14c42da8a6114e614c42da82b514c20f84336866b068212541ce84d91456183c47a81df059a000c53640cf8fc61fa427f859703e617dc3f38aa70cf62a7c3da87af0df61cac40582d3014602540c9868d0d021c94375837708360f1429289f9071626e40168267053103361f085970a5e033431a863715ce0e743b18850819b185c2cb852f0cc61fa43ed80cd0fce0ad42da86c714c219ac2bb84950739033620d84d30b2e14bc33d83c50d662a7c3d487b50f5e1ec43d986fd0df61cac39f875f05a6061c27c835d019a275428883750b320e1410f85d8819b0d741f084d30c1e14bc44881c903be002404680cd0b7614345738495082503361e2841b0a1e0dd41c280cf019a27d454a82e08d6715542b484f7036f06dc3ea46178cc61fa427f859703e6080c06585f705b207941a386170e72230417982f90dda1c8c32b8607015e0ddc3f18ae30fce2a9c1e285250cf6236454f89b90d661ed413386fb10160a62082c62d06460f843a184d3109a183c1ce8317092a1c64337813b02092b7e31a877694e718d431b839c949b2b9c27c49c792360f84492877714e623ba492c36f06da246c307877709ae0e740048495150d23361f4860e8b2f1f4c56f8597138e2b4c46684470c7e0b3c2fb8873149a0d1c42c87db0c2a1f9416987f50f5e192c2aa8aa70b6a2492526ca4d10c618d41ce8469149d233656f8ad3119a0d24403893f083a293a466cadf15a6293424788630ce218d41ce8a4f0c0a123c20e88cd15d217044034ae18c6a2b824e3cadf15a602944e34aeb85060bca574c3790815271e06587df05de10744e386350c6e0e74573846913e1271e20e848f081a218c1a3834b06920324403808d127e271c3bb84690739165e2cb8ade919b107446645978fd2165c5274105811e0412573c36d07392b96223884895c716d4422484d88e6162c4264ae18b76211256fc0a5059e2b7c3f188730a52027c3e886630fd217e416986f70ff226b456c4adf95be1f9c3ef82030fd62b8c31a8637073a0db404f8ae10fa12b8e10187eb07c2027c3e889c90fca18543ed8347108a19bc2d88495073a0db4570c47511dd296e26b860e9393296c26985b50a5a183c288884513912b7e3f086630fd219ec29583c50bee027c4d28add8fa22b6618f87d4913b22741694a2187fe0dbc1b6891b0eee183c1ce84d7001212545104ad384061faa568c9070cde19b424c85b900b52b0609580d4952b0c9c49b4a2181fa11124e8c17503d9270e2da851092d717dc4018a20885312a421484868aa315440c247fd8ffa0b4a479c5fb0bee114443848278c720b2447947a79486227a101c0a504061f7c177841d013e209c3e84203814a198c3f487e10c261f6c30887e504061f4c0f288c10cee032c16787df05de25ac3da86fb013e1f4418f87d51386005c3f3853114561e9c4e849c39016195c3f1496b8c261f6c30887e503ca23043f4887b0cae1f8c553884b0a620ad455187d48f57006c1b946578a5e195a3d3c1e5118214c415a8657043a2a8c53581c7058a136c4f9476f8ff2138232bc4d3148622a454a423380ee01f41114203949e080c20e87a70fc1080e3b784470e62195c3f382030fc60b3c4398a4f07da0bbc30987db0c221f94180852900621e9c3f0846908be0e742d782d314161a4437b82890aaa15bc34985f1124a1f5410484ad03921034063890b00b608cc14347a78ede111c3988203059e21cc18086770ca91dbe10187e3149e0fb41778529059e21cc18085f907fe0d7443b47318fd2198e1918ada8caf080c3f183010bee195c33a89b68caf293c1f68ad1149e195c20e87e1078a105410180310fd21f8c293866315ae251a331c76f0e5e0e341ae88ee8caf293c1f682ef15a20fea32ac66305a5156626c863b1385080e52783010c2217dc3f28ad90fba2b742ac84470caa1f9c29686570dee1fd434987af1092192c33b85550fc21e34234845f030e0e740188a2b0b5e072410185ec8caf203416987d5030e2b4a32ac559088e2b643ee8add0c22293c180867510921ed43d786fb0e560b4c051809f012a062c3e8868108da1c7c3f0841b06ee1e9a2acca4f07da0bbc2ac85d18fc210741fd4559949e0fb4177803115ba18443f283010bee19dc20d87ab0a2e14b43f383c50ba215641ff835d071a1cc439486fb10062b0416945d1878a106c33b80310bee25ac4dc887b11b2114c22586550cae16742d187a90f660a5c41487b70ebe052c2e847ab95ba19dc56c87dd0c221f9426983010f562b7c56e867715b21f7430887e509a6293c18081f3059e17dc3ea819505a61fd43d788490c3a1914229844b0aaa1cec27a84f706de07140b58acc95bf1f9c2c284f7030e0b4c3fa87af11da2b7a3d5cadd0cee18443f284d3060217dc018841b0a560f144d287d515c215543d54ae189ea13dc1ae8187071a234e46982d28f571eac56fc31f0fa12b7652783ed0fd22b74568c09f15a12b7630887e5149e0c0456f87e7006214ac56f8add0fcd2b7e3ba897d06da18bc318839c95bb0c843ea81950526282a56cc6110fca134c52783ed05de184c3ed82c30c1e18ec31e839d15b211d456dc09f0fa12b661b683fe93e7) (ReplayFast.packedGroup 6 0x114433d8035017e20ec03c87d284eb00cc3f580490fd20d6c01087cd0bee209c07180bf053a20ec3ea87d30ad22ab440687f50f5e192c223838b127e1f820b5c5b50a5a08bc2f68a6106a5036631a891e80f30a2414e88810faa1f9c295867b078a15a4156403380921fa401087cd0bee184c3ed80c10cae03643ee816b082a107c21087df0fc219dc22888490f521ebc05482790e92037c3e880e50fc601e4193890b061200cc075891b05ee07a4472800880f3134c06c835b05ea0be418f827700ea1cf40f2852d0575012601087cd059e1c8c024874300f1057e03787d280f318b43ef82ef083e01e42dd84d90cda19ac307834104ea02ec20482cd02fe057a13ac41f0c5a28dc38c404980421f34391862d146e1c5402487e3068e2b8c422832106b61f9c2cc83230faa0a242b287d1034209d405485f90fbe108c3f08525078a138c41c85d684eb00843e688270e45041605487d0809309d43a187db0e4618b43ef82ef064604144e4831706421f443e987e70fba1f5455682930a5620340ca8a0b0de21bdc014802f04f21a4c372820513060b7c02483838ad6011412a42758e4618b451b80210f9a0d1c5708ae306420d6c18b832304ea1f4439580b910ee0e0c39cc0a90fbd0e0e426836f11260e0a395c2f903ca0aec03a80de8e4b0f142eb472380421f343f5816b083e087e3a187de82d700843e686130fb6030407180d982c6242c06c872481f303040714035806a0f1422880210f9a17ec2fb86470f521ed43d787b10f6602ac054809b04f21bec39587490e7e1d7c3e883f110aa127c1ae847f01be1f6c26984ff00421f342fb8023043e1f4c297803711fe00e442c805b028a03ac07b80f900121f740b581df035a0c24342881d09fa0ca42cc855500cd00d6228865309fe00843e682d9006a030432b87390fa61f74391884906ee1ebc39580df00462292403c0210f9a0f1448187d30a5602a44038adc9207134c29788ff00dd087e20b8aad114a087c38f837691e700843e6841f104e1f8c47987d307c2107c07488f5806e29b2479c5f7155a26da454c637092a19ca413c34701821c92390c1f300421f341c583e1083e13fc2fb80e901c60ff401180c101760d741b780090fb62ab401e816b104e0f14295805d0fba2124431896b0f52066c3948279070e0ddc38f87210d020ca4042830881b3058c0ab80d900b607ac17c487792362abc004486393662122430c36f038213ea403c5f713491cf639e891a8fdf00cc06f47438152252239ec5fb07e20d7448184f88e4b0be40f5871981c61c560b1815700b5091633d82448ddb0ff4375c01b14d9195e06088528c2f14c451245898faa16242bd839c8b2f160c1a9c577073908be31b84950cd501e61f0897907f501be07180e9017e00e402d40018b5a00043c440498bee0c2418380ef01e203b4342822e806b030416c86530bf213fc0f2873905ee0be402487230c16246c1a98907082a107c2108377006e01bc03c88670fbe1f842cb87e30a2e1f5401a87e68b2f0adc3f7404985ee012448d42a990ce0aa443080088b1b01f42f6454d883e0ff21c5c4510fbe0bbc20f8a0c870725641a8c73d07390bf60f48512848b105c479421f85a6004c04d898e840717e443b41b5806603a2072c5fb06ca105c1f84079806e079417c82f7019e01e406f406f8a5e22a2024c03701c900d61e283650aca0e0a010c2cf0406008454787850fd60d1c01a88630c0e0d4454b88070e2900d610f80210fc20b3c54782030fd60d1c3c288b105fa1434331841b006a0ad44a080490c0e18e431a863706a22a5c52e8245064a0e7403781b50b120972024c021059e1e1417e8a8f04061fac3f0821f0cc6106c01a82b500910a660aa8ada843f293c17e8021059e2a3c3c282030fd60d1c1bc88b10a1a06f41b7821f0fd2153424a849910760a6430186070c7218d427d8a5d073a16341924299868e22c428681bd05321f9c2998a9115a10a663f0841b078a19ec14c838b0fa1153633786030c0e22441a885330a99087e316821f092a19ba286c91b0cfe00221c5c5f7029a27fa17ec20300421fac1678a8f068e1e140f282f30c0e252c01080cb059e2a3c3c282030fd60d1c28087e303ca0bcc3038ae30fce246c30682f909fe0bf42fc80c70e7220ec391841b078a14941bb838b146e294c20288670b861f5400f856507fa0e0c1b287de8a03079417982c70cad0086527802104061fac56d841d02c211b449f438b83ca0d1c494866e82bf16ec26c85148043008452740cd92921fa2010c0cd15a6165c16787e10fca18543ed83471162198c010841b006a0ad44a0815f0c0e18e431a863705ea0d4454b8a5d064a09141ce80c500de162400481b504b9057e2cb82b50c2a1f6c024c94115a2057c56d40358fca1f8c28d87e90bee1f9c55385350cf60f1452c8a9f13f226e40c387af05121404112872b13d900862cb80cd0fca18543ed8ad3068e22c41c586070c6a18dc17a8351152e0e7457380c5001206f401a804900410e2e2cb80cd0fca18543ed8ad3068e0e2c15a8ad1128214cc422866f00f617d42d884950b060e721c5c7e115a6033433187e90b2e1f9430a87db08360de41a387e715b60a663f083c50cf60f8449285f7138e06f4510844708ce11d4323839d0f6613543af84fb093e151449b421f8c5a)))) (q (q (ReplayFast.packedGroup 6 0x19ec22888710c5a0fc2577c5770bd52bb615a85330be90ece1d983d6927300c449c4ae9827e038a571c56f0d222032562c62115892b8614285ca95a715a45034ad18c4e020a0b6c2d30c4e05b2564c45110910dae00a836a941f15a45074a65806e2992560c3e1083e0fea442c0211109284e50989ef814627ba419c2c110651e862b487a0804f0a4c013482b8c4e20aa13ac2bd000e02e413a82f4955f105c513473d86621cf24e3c56914f5204e18488130c8922ae32389c70c891da63b48803115522de26988b68a9f18742a789070e692aae01086270f312a460de8a90954b0fa405d840e953f115c33d8a0890730dbc0e1883909f517262e482de8f4b189c184887901da03bc3d245c98ade172254dc80311d52a562aa89dc82df0b9c171812b016905b6197801310f20c2432e854102de02143d64083865e004c196886d0f2621e432e808302da1ee20afc2c102bd1dbe11c8286874f07241dc42978ae209541d384ea83eb07d43b7420b805e0a5c1054a75865a23f2377c6270ddd29ce0ca820494db18843cc402d805a054406a49438a46250a52ec76d05bd26ce31d89b294a7273c3254917832a0bec0e8891705a5197e19883090252197a321c56f0c850c36186827d04790cbe197830704da197251bc2290516093a518c397073616521fcc60507f1284e30e8a12935b14a44d648a58a66229233fc2bd0cfd28963b684ea944306ec2998224825b04b44aa4a0d82422b02391c3c307921c8a2d5ca310b55282e043879890b3160c2fa457f8afe2162502c6210fb927fe163867e93772b9c4dd49fd8776164a4f7c095117927b62b7884f834209fa2bdc57b0fa90736427858b10a106260c481cd11cd27ae55287d48a9f11644f5423f8a9e08fa4f5c5730c9927a622c8ac8920f187c48349e59326139a4efc22b10f127764ee84f693ab02ac45ec685031e0b4a0eac2e305ca07540e988bc8e7b189c07683088c671cf431989c9859600224e3c44b138909462a08250938b15cc2b0873a937f068446e49bb8b0613d24dbc63d0c1d26ce31e8ae691a3184c46849ab87ca29b247ec7b70dfa189c47e886c92b7256c43d48dd8ade23724d3c4d5140901e6269852d0f1a13d403c898f803e00224c1c8050efa2aea4bbc1c305ad047e08f82e4929b189c4a6879292db1bf409282e48e3302ac555453f8c2a1c6202fc6110a7d003602f800c80930f84024496b8a322a6a38cc51d0e3123ae33b88ea92cb058c4df48af89ae22ba4aac02105c90ee601082e2803b0ee400e417d84f605f24a6c307129705c40eb49438062082a4a0c8b10a1924a62928928927f04240484937807203a2494c3650ac626ec55049258392081a48fc5230fa5241e22686469207167c28c894c91ff15a4479c59f12e9239653a87d291a31bf43db879312da1972452c5850be91d261f480c50819190e1b287490c850036006869884df09bc282488587be1e621eec3dd0f3109164be82450ee9216626a84f6909b1894240865e87530e8c1d484ea8d7b181431e863b0d7920e630582d6904f0b0416b480790161d34425480187c627923fec68d0d89057e16b81bb02bd1d263d7876b0e92277c1f8476f82da075a3a7c22d12a11d2e165860e8e7b136c16486328e571194573453f8b3e14fa391ca0113de1972390c2cb10011c660e889428d8f07443c946bd95ce0ffa00ec01d06e51926289850f02ea26aa316c74b0bfa1dba2fdc1cf0e6517e60e181b1001117de536801f07f914fe3b987b70a0a17f44b243538bfa1ff21a8c4d50aa50bf604b826085bf131c28e89ac856312044bb427592aa2712130c9e105a509161da822f8eea16041b8801f0f19080e00c803c81ff0f8c07f416b930e269a0afc2d7037229b2072c62f13d501e626d82fc8093030420f89e9001100ce1b783fc804300843e680330fca184430a87eb0fb60d1c06082f505f2181c162866f110a07bc24c8035912e016a019c0210f9a0b3c02487e900661fac01a816302ba059c0ab871510b21f443f085c1146e036433886070c0a18e431b839d11161f7403c87e702d622043f18a61124e145c29887d3155a21cc101835d06ca23443ef407988fe115c0a3867b11da1ecc3af83c5094900d601987eb00921fa401087cd0bee00d43f1815f083e10843ef87e108a2091407287e70e9e1d242da86fb0f5e01e4325834706ae15543ed86c7100a14c43e9415f806a00cc3f580210f9a209c3ed82610fce16d41178079064e0d041a488590fba057c01987eb0b6a1f8c02487e9059e17e42fb8873100a14a437886f704f21fe418389ad09c6089c3ea855505620d4203cc07906b5098601987eb00421f3413a862d00921fa401987eb006a1f8c33d88f3048a1f7a01ac0330fd601243f480210f9a17ec2fb8035064e0d2c1a088590fba01740b587e705be105420f84210fbe1f84228867b078a191c054809b0f521ebc3d982790e921d7c183830907e2215424f835f024610c435e853f04c209b4324416b910205aa16fc0330fd600d401087cd05be1f7c1a9862d8fc227f4074435380661fac02487e90cf6201a16fc0210f9a03a401987eb006a216402487e900421f344fe80390fc21f4c33d8720806b00cc3f5835b006a1f9c2da807991021264338403586b600cc3f580490fd200843e68275082a107c21087df0fc2) (ReplayFast.packedGroup 6 0x299e07880ed105128fe2fe8308947b00dc53348b3868a28f2421c167084603a201ac0c1108600d438a80de842b19dc5644035806a084401c890b05f100d64598035042a037a01aca3f03c200d251fca3f16ad00d605e82f1006922ce5a688b2842b2bc410a8a3e96b31fac33a87e896af086c578c8b300722bc25aac401098a2d4e03b80e882b305940ac805a96a30f94004454f900627542a74811884611ac4084b4f854a14c40f1821c894701a40a984a28f9f0c443e74b4d85421c525a5c1df001101a603484a29693134c27b406980d2127a5a3c16706b52cee2b78b3a920319ec4804b4583ca23c21dec07f0bea0ef40274b4382d2056c02d8b418b6e078c40e48cd8582233259fc69110092cf637f87a29677068444e4b3989a6144259bc02105cd2bee001837307fd243e485890f152d0a8e15f82d6844306ec002803714ca25dc11082a303e1275604d89d4904311ac32847a18cf62a7c41087a095af13d41d685ea94a3111c25f4a2989162bea500c03d1451207e0ad849109811e9602e81d48cb312f41d784c0852f11bc32840638b3e207c4a940118f6e09e430d86750aca06641498527134a26f45288ad71332063414b84eb12ea17fc03189710022048450086990f4a2ccc227865908692cd641d835a966703bc07887f69663058424784be853f0a7c2f84b2f82b605a402d497d843e25f2453c4d3037614bc45349af83a200c449c89430f3e065c14589ae965b015c1ea4a0b8cee282a595c881054a2ca605e82f505f20b140f74b2794c20f542f947fb8ff627b2592c1d105fe24e441682e296470adc2f9400f8c4215940d089f9107a003c1e183c90d31282e22b865489a30e543fb84d1141515663c185a8848b087c122417789a616bc4d388830aee18ec2a98559162e05dc4c746eb8bee03a437588e2964310fc24d4ad182d2056c5684a4d934e293258fc2bd0c1d2bbe2d78aee963b2aa43ef410586461f7c08287d89637124425f4b19879a130a58bc003000e071243bc1e51181110e17a80b910ed087e58a8443043d2c5618e87d88f3722041ad463180b21e6a221c62f0c622b9c318862f0c0a0e7423983fe88831104221860e95c7056c02d48278376209a25cc16701c501ee25e807b097126562478994826f12e4261813702d22b4602d88810b6e17ca54ec61315a1075630a81d491fb184c47e494d865a2532409c19515c5197e3108812865f189c19741218c4e197a08fc121023d24e6291893893770e5c4dd496d8c2625b24b0c61112c1082e295820a805b106c0164a8b82c62a2a377c6130ddd20ae309882a8fc319d454e40ff88ce03fa24ec6110fd5109624e842488f7127423d4479893a11e21eac49d07a9126e24e849a898313043f044bb89761f8225fc4bf0fc112f625e87e0897312e43f044c389861f820b2c1650fc105a60b487e082b305643f0415b82b61f82244c4890fc1118e23187e088c311843f0445f88be1f8225ac4b50fc1059e0b387e0883b10743f0442188421f8225bc4b70fc112ce25987e0879f0f3c3f043d387a61f82258c4b10fc112be25787e0895b12b43f0449189221f82249c4930fc1123624687e08917122c3f0448f891e1f821e6c3cd0fc111a623487e088e311c43f0446f88de1f82236c46d0fc112ae25587e08847108c3f0446b88d61f820b0c1610fc1257e37b873f0bad14fe402895f0a7d1b6636c8a7296270f0422984a891a30cb446848cb924e232a588c5630a4e067444e48b38e2a078445988428107188401088490caa1ea437e82790f6e020a587c8c1068607ba516c1ab03be14c45164b0d857e06ac16b4b0b82c624da13bc27713a11ba626386e904fd2c2630382f4960f135c0044b058a5a134c4e14b03817a038a580c98f07f9258630d85210ad20a4c2cf867512c12bfe17f86c695fb18845614a2788b6289a1fac3e50bf20fd247fc29311fd1cb60cc872c92ef0af44bb4afb8b6a19aa57cc62f09b216bc2a94af78a620ad42bc85af0bd92bd64ef87a495e70de451d4af192160d6a539c29314e50e9e19383a6917f0bec45f4ae1813602ac4c94a8b85662412509c27703d925ce24189730945235e30d8a128c5b114433d852506ca158c46b862c916f0a4c48b44ff89fe2b8213ac4ff04e91f9645b87e49387270c3f245c589fe17120e6c1cd0fc918ce31987e491a323443f2488d911a1f9203cc0790fc9292e54587e4918f231c3f24245848a1f92324c6490fc908be11787e4949329243f240e581ca1f9240ec81d0fc9140628087e4819f033c3f246178c2e1f9206cc0d90fc921de43b87e48f4f1e9c3f249f393e61f922acc5590fc928ae52587e49337266c3f2493b92761f92428c8510fc9264651587e48f1b1e343f247758eea1f92445c88b0fc924f64c887e4913f24f43f2488991121f92438c89f0fc907ae0f587e483c7078c3f245098a121f920efc1df0fc907a60f487e48b6f16dc3f245c18b821f922ddc5bb0fc916be2d787e48b7b16f43f244db89b61f920f2c1e50fc914c629887e48a5f14bc3f2453789fe14da404c4ff101107be27f81ee83e313fc0f845158a2a1f92288c5110fc9144e28987e48a1f143c3f245b58b6a1f92285c50b0fc9136626c87e489a7134c3f245cb89fe172a29ac4ff0a690de627f83788a5b14b43f2453989fe14e2316c365082e)) (q (ReplayFast.packedGroup 6 0x14ac3f388578b2e21444c88ae6835f06bc3ea484f83a207244228b05108f14ac3f342118ad2084416948458a521f8a411c5f314c208ce1ea823300ae01dc40dc85703e1205e19688788ec7189c19686c71036199223cc32308f11d1e2b1890086271f5418987dc8e630a2410642af855e1f5236bc3130fa91b2e34083328d2319dc30d841708a20664321427b91f608f413d85108cff0f84312466f883a205a327c55f0ae21c6a215c42f0856127a224c48113c50fc622483f084df09cc13740cf819e1f6a312c41d14e91746313830913be2cca2e2c329077116362c683d48b870a5443e45a7859e1e143e645a5859e163e54787cc8aa30e4c116862906160c1c09386828a87106c3e645018dae219227fc1e30435131600787da89730684275449d8c4e2342241c3c90bb910ce22b884682630f842e840b3816625b424181308593135c164860e877b134c27c84fb0a5a164a1d0cb5509850e3654e82d2863f02bc4b241338266016a17cc3e113fe2c02178c3a507420e32162c2c514b50ac65638a1505fa280c39a4299883a27c2034c4810c4a0ac4523806912e6054a109c1d1166d08463a6869c841f0a2446740118fc21ea43da87af0dce1dac00841e1884612e208ac62109c61d9c3b8876b04f21b9c3d7830b04a6045432541dd8cea0be2021c043007e2bd2063c32d158501ce0398309085a10cc52940738e2209e430087a90856192a02fc5a5045a150c365400f8fa6003c03980c703c2017c0ee87eb041e2cbc14c81870366084410981bb03721f8c15488c506b61f9c485831b07a60ef214cc9a300bd083e02f82a903ba1fac10787dd0c4e017c15e87d3121e0174007849d018e072433b89a3030e06cc0dd88e50faa1f8c040867f1096131c2b783270f521ebc3db88e70ed6258c47c865d09d212042d385a50d1620a41b48684841f0c4402f41dd80be0d1c33f88e51345017e3e980c700e624dc3e6805f03c20d1c3ec829906b5017e3e98937001e01cc06384ff0fbe1f3402f831f0a6607741078941121e182c448420f8a662a444a041dd8f9a13fc18f83790a661f7c0ee834505d60bc4485820f152200241f284131642024218fc7d90fc61cc426387eb0fbe07841bc831f0cee027c2628adc863f2cbc1ad82f10541017e3e98937001e01cc06381c903c213fc02f831e82ab0c8c3ec8adb0f99017e3f387eb0f9a055418a87d106261f5430d86750ad219143d487df0a3e0de453d82ef083a24b402f41558fb21f343ee815515b50a8620e882282ab1fac3f3867502aa0a843d48ac515b10a863f387eb0cea1edc150835a89ff2aa43ec417b82d22b8c1ad40c7926e05ec0638b4c898b146c4df40c782f624dc063831f863e1f320b4c16906b50c7e39887d8818f05ec3e98073001e24dc06381a983521f5210bc66f0fd5031e10b80c70fc50be65468ac4841f14cc1e985f30bea151427f40c7848e18fc46083e111e2290c3ee821d0a661f9c2b4820f0fe61ea43db82a105f2250417980c706de170c305805b09f60ffc4fe854b0a8a0a1a150c327068e254c3f5420f8c7e19ec5ac8347041d085e3ec83ed00421f34263856f11e21f7431082170ece1dac13c87990f5e192c04f80950856221436286bb159a08ac4c54217909e1f62107c35b02c20c920bdc17b1345079626e85510c1d034620c8a2680e7003c49b87d310760d1403987d915320ad43f3851f054e1f5415982a110760a24107821703ca182c30382c30fba0bdc3f4856911e61fac06887e309ee171442240d18c421f9c3e681a1163a027c0688a590e8e1f4433d84c516610bde33187cc83cb0d1449540738fa620ec1a282bd1255003e06785cd0fa624dc039831f001e163c17b83e103ca1d8c2c841e58a020794072891b0c9e1d1c00f8a7c8a03079441d83451531003e3e98937019e0bdc28089a300e61f5418f87e30aca07943e687d9034221dc46382f90c1a246c00787e901a20ffc2e185250b9a0d7426288df09d6086c3b5828910761e444808141026612fa007c7e30fb2068443b88c70c0e19443f187d903422d14007897901b303643f545018fa624dc18f87e305ee033c03987d5168a07943e681871262272c46388b10fb21834163898f07fe003c3f580d10fd203644bc40d1888e14942b2869105a61da4068809f0eb61f44236867b1185003e3f1856510ce1fa400787a9140d003e3db82790ca61f743ec87e3004214942b287e916b214041978121052a027c0074931830e1f4c49b831f019e01cc3ea81e50f9a05ec43bcb45068e242c02e87e30a4a159428088678cc61f622e3c4d90aa514063f187d90fba00843f587e916b227cc50384cb0f52028c04a82790f6e1a1419781210d150c7e0f285010a5e21dc4858a4314890bde49b87cd0fbe2c743ec80a1056f0c6c3e842a9863a1fa2039c073121607944e581a98fb21f3418f8ada80e7173415b852f03ca1f3402b886712360bdc17983471182002415481a909b624c403980770b8e145420484070b9a0c7c3e883210fd22a9c53d84c093e71f8c2e687e9154e2d64271876d0fe50ade15381e511822a8a067c7d30fce14c40f280cf057a2a0415b821d02f7230447240cf8fa61f9c29881e5126e2d3415a80cf043a29ac1f088c1148600240bd89f30bed2d3658e87d8926f00d43e9416582ca24da578c5990a21) (q (ReplayFast.packedGroup 6 0x169c32a42e3908a1fac1b7891b13421d143ed87d90fae1f74075832d155a2ad43be82e293a7061c0ca84f913a61f623bac8470a2e148c3f482f50eea16040e7836d136f16bc2c68aee902b108c4eb4583902a1e32266c0bb09990fae1f58441018a02421dac58310b20f34428888115a20ed458d48e1858626da233c4670fa120864ac8820836b06d4074888b003623824fac49100b52256234889491fb0cb447e42ed827e0bb404680c8872b11b40984231860e0c2411880f10729279e4f382d289630abc258835a8ff706843fd82d293e7059c37049a788b215b432546e188421b82191c63714510bd618e83230fb20bd458e492f8b6e17b2191c4210646059c497446f8602269a17ac32308c204c20f5c1df030904ce17982f503d604ca0acc159084201ba191c32308de1f424f4c57915f205f4515446f88de15e4317831d0fb2208439c49e78de209e440b446f873a11bc191831d0fa21f644e681671632278e2118738939b0c740aa49b5813e1f324d3c00f151d266e264855f09c5262e18383090452299a488c22d0ba1153e379854e8033182c00c89108faf008430987d6818716dc15c80c2931302e4266497b91022d1a462c6210e221ebc18383090c9608a407880ed118925b6228869c92a717e416b46df94521faa2acca470ab10e561ca86de928319e4010812d023e27d249dc15d0fa1098637887a904c124de0ca865492671ec439f89fa92631ea43da86fd0df6129a497c4610dc124b625b85f288db11b43e8490f8c4221f2480c9f70952048c0a94271852615a413845d5878a283a158c6f305610e0e1498195070505860b087d084e314ac480426584e21754131826507710c360c1830c8e9310743a44907857e296a47dc2670f19098604d890713d2280c130873491f300dc07448f3965a17ba478c1990ade1da246fc5af106121661e6885891a31074467c45f067d231e19689828d7303d435c869e918b1a3c4e248c385020d6a321c451082e190a460c003007a03a240dcafd08ae1722111c81b0445021e04386a8916314cc4d347d596a20ff213dca3d0fa9091e123827a877b091c1de429f853e1f52430c8610fa918c61238630915f091c58b48a593361f5230bc6170fa90c36123830c910b091c5184865914a1f522bfc57f0fa908fe123823e909f24ec3ea4835915e1f523e0ca1f0fa90a7614e87d4809f091c0274237846e1f5211ac2350fa9164e123859284b7096c3ea425784ae1f522cac2470b2916461238590854f0a9c3ea41c5848e0712026c24700990aee12382ba847b091c11e4241848e090212ec25d0fa9071e12381c68487091c1214325848e0c9212cc2590fa907060e087d485570aac3ea41b383661f52015c02b12f51bae53b86ea8f5b026c497472b8982137625e83af07ad08e6018882483b713740ed82390309055e02c815700dd06960c981a50f5909c61388273077104b6097812c8c47188c4c446d993ce1332253c4a703160b4a190c3210f821b643ea431986321f52253c2d303361caa214c429094d1f06190880d0fa90ac640182b08e572ae44e646e1891212f2360c3cf0985120e14a84828b0b14b4289c58315ad11e635889c484cf16143ea42458bba099c2e941fb8842059c0fbc3e10dd5073e3ba897d0e560912075c0eb108903fe30d856f0c9503ae423851308f2074442781f703f603fc07587dd0fd6186c0e786c10fbe0c443ec82d30fea1ebc41a81fc8d83134c22f83e30d820dbc1ff46c18c7a06fa1f3cad10bea12fc246888083fb0c543e841cf8fba145c2aa863d072e134c4288b4913ba007c0dfc74513b103ae42787eb0a26186c23c81d109a607e40fb81fb0a2e0cb40e787a90f6a1bf413c86fb0dce21b416980af0fb206fc3ea830901d60f9c12a8555169217e41608932839f213c3f580ff0a2611e40e881fb0a2e07240e786fd10da186c0fe41cf909e1fac07f85130c3611e41cb81d109a607e40fb81fb0a2e072437086f105a61f640df87d503fa21b437f87010e1e1ef40e783e704aa15545a485f907d6277432ec45f07f5073e42787eb0a26186c19681d109a6145c0df87d5061221e411680ff0b9a11e421383970c2607e40fb81cb039e19741f382548cbb186c26985170aaa27142b98b490d821ccc2fc8665010204a407a868d13ba027421187cc87cf0cb402182b683fb0e5c26980af07ce1224288840d0b6e107459789dd0aaa1784528864a81ff173442787eb0a2611e421381d109a607f40fc81f703f6145c0e780ff037e1f5418887dd056e0cb433b861b0c26115c43289c50ac215cc399865d0f861f04383870d00d621b418481250d1d2196196864d0f521ed413c86e70086095207fc4d30a2e07243ec8a0b0fa2219416984270c261bc43db887701fe1f7243bc7f50f5e1bc413c86fd0cee186c19688490fe621b4229816a81ff03fc23f8af114fd21963ec86770fbe114432a451388f20e6c1cb81d109a6145c3f4884712fa16044bc89dc88f3145c0e881c910ca07440fd81f7109e1fac28987df08f2114433b861b09a6145c32387a911a21f7418886550fb111e6289851703a21fa410f852b0fce25f40e684788a2707440e488770a56144a43ec5691369144e28b87e70b2e21f41ce83cd15a2134c42883b5097e130c201851290fb134c1cc89dc90ef145c0e881c910cb) (ReplayFast.packedGroup 6 0x1bc437c86f704f21fe440b830913be266c11480ef01da03c454184eb0ae2092c4f2864f004a01aa117c32d04f21edc197881713be1bbc11681cf8d021e020e6c2f5043e073c2c0852d039a16bc1174105863a04123dcc5311169193e34f88290c9e265a11ec18304791eb61f0841d049e10323bec24f09791dd6296822e8ed3067443a8a2e8ec70d3c1a681ec8e93067459f46a188ce20da2b3c56708a61a8434e47478c4a0d3433446a18d421eca3a2c46d08011cde22388f08e432b1454f87ce881f200424d4141881e050424d47078b32199a339c5bb0ce3093c33541dd865a0772329c5b90cd111ee2d885f08217042c23d432582160c92027c10b009d012e085804a820f042c08341098216042208ec11d0fa111c623887d088c7118c3e8411b82361f4223bc4770fa111d623a87d0823304643e840fb81f61f4207bc0f70fa103f607e87d086ab194c1aa449b8ca6126a2e5c6530b9519b633987ea8cd719ac3f546698cda1faa333c6710fd5124e24987ea8b7716ec3f54497892e1faa2dfc5bf0fd50d3e1a787ea86970d2c3f5434986921faa24ac4950fd5126624c87ea8b8317043f5434186821faa1a3c3470fd518e633387ea8b7316e43f545b18b621faa2dac5b50fd518de33487ea869b0d343f546358c6e1faa314c6350fd5189631c87ea894f0bec253457585f615d230fc6130c4902ce0a580b280e7187c03941158ade045202fc62900bd19fe309867e8d73148c4d74491858e12421f5c2c707d51a9e05487ac834b06840d2465d80062622171c67505c5148629088fe8c9318443b146458c2a2c920bbc52d02ed03ae31480ea8c5f087c4104135826a2ba21f8c5250e8d0f6e1ed83f08bdf185440c42218a6608822f5c3e515f5171e17f893882bf0f940af45b78c7a1c8211bc63b046d084e17d82128afb0aac43243518c5e0d42237c2cf08dd0ece2bc8af884d309a44a5407180e20eca1a8c57d06a116363ef858581521f62253c0210df61c1c2534575804224c2136c26d0f71122e24587ea89a3029c04b87f6891f0f345314479844a0b5c00d89a086370cb43d7871106320c6c07f88170fa2117448844078e2a107c03742eb8ed22cf20bfc1a105a61d3407f416d8f6e09e4010816c8187211c061851703e6148c26989c30b6a0e641f0817f073a165c526888315be2654479836f123505fe39b88a902fe0bac50e4399873226ea1c9c80904b908de11b85c6871f0e3c1c985748647273c322424f891e1faa0fcc32f0d720c220b9c199099608ac0c6817303f2093a18ac4510c42137c4228aae84ef220415c8a00845f16342f5421587c6108c32e42018fd61f9c191858883ff1f9c02a87eb07a60a7c2fa85370b69057622380fe8187030c42240eb8abe2a22061c8470a4609dc28b80c30fd2087c0e6822e818703ac3ed852309a609dc3ef88470fd6145c0f980c30fb208542d381ff0402057418a84070f810c5631f82670cae0c920aec7d90042186c26f831515b21f7420385550b2e05742138677159220f43d487b5015609e43db86e7065e258c127822d04561c6426880410d3d101e3c68851115e007c1dac0090182292210ac51704ee148c42380eb0fb61fac06187d90fbe101c3e680a90fa20c5456c87dd101a1fd43d78215076a05760ae85770b2e16dc37044078a2e09dc291884701d61f6c35380c3857a134c4d185f9080e277442883ad09a6161406185f4880f0fac2cb40eb81d60b643f584790fb22ab42f787d1062a2b6420387dc8bdf11e43ec82770e710ed626983b513b911e629184d304ee1f7c42387eb0a2e0c74452831b06221fa43e887dd0c36116c23c87b511d6192c1da8a9488f30cb430d861301d61c1c38686e70f260ba4021830905fe07fc10080f1011203b412a8479016916de23184710739101e3c9877d10190e1604f87d885c7186c171427784ee211a171c19510f909de3f588450eea145c0f9852309a61d145a4885106ba0dbc13b84070b6e16642d78ae707c60b8c48d88e10fba0e140d7849100110e163ec818703e622bc0e2807902ea0dd41c288a30b4d0e1633b802105a6195437886f90fea0e2c13c87b70e5e1ebc3e68543065e29fc30e803112a20e12171c8450a2e148c3a2885103e609dc2db85af15ce109c20387d91692061c26987750fd61f6c5568a0b0bde0b8c16989d910ee26cc3ee45ef94162b722dbc40710a20db41b78b4909a614440ba88f307c200240e2891b018a0abc4ec85ef13660f5402a849115b224fa248c0c507c21104048440790a20dbc5a484d307ce17b415781c502ea14421f3c8510b6e16bc5978ae708be0f9c1e9805b091a107425e4277908a145c2918745169207cc2fc840711a221445a48ae710ae16bc2f6888104ee12443a44407908a145c291874510a20db420389b715cd101e42285230a2e1d145a4885106de26842fc84d3080e11040628832880f145c422852309a61d145a481b110a20dbc5a889a10bf207cc30784410c9210ec419840707f523ce13b88f313a105f60be85528e8b21142cb83e304ce148c26987eb0eea1d14307843b13a60b5c133861b03e61f640ca89d713f719dc09849d78b061ed437d8ac10b4e0b4a4e9c4f307fd1d16422852309a61dd43f5851703e6181c4e982e309f21d144cf85f88e8b0f8c3ec83ff07fa111c22f841f0cee))))) (q (q (q (ReplayFast.packedGroup 6 0x8f2005c0590432076c2a585470af615242bb811b0232155422382f50a2e179c2f285310a1219cc20e81fb07c2276440f87db0192103415f8613095e002400583fd0dda007403f805b050e0c9c3f487cd0fa61f8c39b819905d61b5401540598432076c4468a2b0bce14c4072805905022d1c06482a08433076c2a385490811076e1dd81b2838f0bd43f441b388be0e720c0c00903620a8a08dc11b0fb60eec2a2839d08be1f7c231843705ea0c642ca85e30bbe02843e6813502b6057a08dc2f506320eec2a2839d087210ec2ca85e30bbe0af40fb84ab0b960d0c57541198236177c2f1811905ea0eec2a281b302b60874141843d073a10ec22f81c70b6a07c4002818106321e742ca41c78a8a0e742ef85e305ea056c10e8283044a172c516850b063216541de899f003600220d9c11b0bc2178c2a285df087a04641dd82f50b1e2d1c1ce846303662a2c01c825b044a16540de804e83671f6414281670bc2016c0a189e3098105ee14285cb044604fe01c84ec8237071c1bc843d027e163c1dd811b073a1084486413f85ea0eec08c811b02b604fc0bd83190b2a06ae299815f902a2994413815e82f70bd41dd81190236056c09f81c70556179c2ca8221104e2c1c27c881506e1057e583879c82b706ec2ca81b2827f046c0e3843d02320eec17a82b5027e12dc2f9853307f104fe15a82f506b60c642ca853303762adc01d8281000a07c208dc43d02320eec17a839b0a92151c0ad811b0b1e0adc23e813f07e62c344ce8008827f046421e811b056a163c0ad854b0a8e15ec1dd846d02be013c00482bf035600ec0c281db0bca08640bd8b2f00fe13040a1805a82370eec08c839b0aee071c2bd813f0bce179408d81b985ea059c15b81b9084611f208dc1190776111c17a8b4702ce12d4211847d0236241412c84ed86960d2402d44b582ce13040b28143096904fe08c85770af60e6c0e383bb088e0bd415a8b4702ce17cc1e984b30372038c09f84b580b60d2412cc7e90fc61f6407f876d13d906e615b86eb08f9056e0e3837904b2179c001843d0372056c25784b502ce032420841b982320d6c36c84ed000a10f40f88577073604641dd82f503711b662bb839b087a04641dd82f5050213b40dcc58f056e06e423e821b14ee107437644ed806e10840744259800a071c21e8119056a17cc53584b7118607c20e3c2590af60e6c27681190a6210f41dd82f50db217a425b83d30966292c1ad878500121f3c2c781c7169e246402d47cf856e057c23e478594d6078c02d813f01c6163c15b81b908fa089453b86ec8dbf02ec07146d98a620ad42f945878a6219ac33484ad02862c8a12cc3bb09de046427682f5077616541558531087a096410e81e30dae05ec2f98355095a12cc2c344ed823214c41dd82f504ce15dc27681bb056a2d0c1ad85f307a60cf41928463073913b61dd81190aee13b4298821d03c617cc25684b707a612cc1ad805b0b0f04fc1ce8439081913be15286df073913b615a8118807717cc11283d3007512ae1a3835b02f612bc22ac5b90ccd10f608c827583e6003a07cc16701f107be1dd82f506320adc23e839b087610f444281ef03ee11544bd80bd04e911561a184ef134509d60b3814512f507de2698b1e83df0bd421d8439110a1b7c4bb890704ea002208cc7d305ea07bc1dd811905f61f6415b8135086e165c0fd847c826b059c1dd82f5026a165c23e842303ed04d617a87e906221f74310831902ce1f4c2aa8447110a192c3d486fd084213042f285e10bd20f4c1ad80e3026a02bc02d8349050221040e88b388233059c3ed811912160f4c22a8421098111560b384ab01f104660b382f507762d1c4bd85e9017a046425580e2823313040a28423023210f423e41ef85ea11541cd8437087610e43e687850fa60bfc3ed82bd0af20c6444289070c1e134c2768343139624ac0f78881050624b41ad434392160d0c1ab83d30b9617ca2bcc347042d11561dd82f5073a115423e87cd056e1e1222ac5470a92169c3ec87d30f9a0bfc3ed8409857a27621fcc595063108f62f9823d07f210dc21c8409096e0f4c259835b067a0a041aa813f081910261fc84390be6033c59681ec87f317cc00f83f903da0a0415b810b096e0d6a1fcc01f09b60afc4ec83b388fa0ada11ec5b50766249c152823c876716d4440834b0932199a152c6350c520e7211ec669069203964e882a303d9007e00f85b511aa19a41a588810692016c22a8347068219ac4a3831d06b20a9429883f908120f841ce83b3047a0392204c455073a15e44f485f10806102403b80e7169911562c383d10be10fe600f88d50b6a0dce24a866a854b007c46a85b50cd20d2c440866b0bda29842bc849507390a461ce810312690736152892e819f136c490401f803e2c52035c02f052201aa012c57108aa01141b086a4803f073408280250a2e21143e982b5019e1b641fc839711260dcc00d801f04490fe657b897914820e743dc83ad07fd033e57b8979100229041ce87b90ca20eb41fc4025820a07343f180250fb625242e680cf0f83027c3c0c7cd03e6193a36cc60507c60fcc52086508c9f0fb4177841f01821b641fe4025862e1f744a381a112920bd416c802510162ad43e98af712f22b042d241cf865a189c13c87b7102e277c332822d0452073a012c32d0c4e) (ReplayFast.packedGroup 6 0x219a0ecc0270f9a25240b38b1501521f7c211846b0ef901ee2e08668804f0764013807b049e085c31a8629073a08fc131c0a10fbd08fe234813083b30adc3ec8161004e032c03d824f042e18d4314839d0cb2107458e402780f6009c12787cd02ce2cd40b3835b056a225c21084dd103d01ee12784ed00f60762103c307061208a413480ed1469041e31086ff0e021c3c462830708ba041a03dc07b01421f7c101c05906f207fa03dc2b70fb2293c20e846d00f507663e680270692056208ac565033203941a987110dc60c1c1c18107845a262a05ec1990ade0b4c4098b3b0de21bdc32087dd0ed21bf413c87f906120e8c4568955133204942168828817311a458c406587720814104832b00c9009e3f1802703b21f4c3f480bd033202e408387db068e080c18889cb0fba0724310823f098e0b7c28e85c9137a1dc4227845d040e19f43e2871b045a0452103c6dd052600c4103423f868e272c0f489a3083a0be2101c027070a02e2100c5b50e8e0c92083c7e30fa60bfc10081ff0c2a0b7c0e887670dfa0b9a05cc0bd0fd2076401387cd02ce108c13187db068e0d6c05c89a300ea03a205cc167068e0d6c1f583250c6218941618853047e080c05c810684c71f34211826303f61f620edc4ed03b506ce211862903661e1a131c7e30ade1f4c0cc82fb05a60c3c37b87f9108a098a05ec0bd06321f62100c0af0f5907fe098846908be06e611e839c817b02f404f8026817b1f340b381ff0fb60d1c0dc829d092602f4584857883ff009c3f483190fb200840ec87cd08461f4c43987e305f6201437886f70dfa1dcc34982010aaa158c55381ff098e07444c1851d0426226c1378abd02560196032829a83ff0abc2da85f103fe13b4258866684031f4c18c87d90fc6201437b87f905f6257418787e704c6080415785b514450c3e3e987e30f9a059c2938749088e1df2131c19d113a1d24271867d089e1174264871b0f89076601387d30fd21f7c2c2845b0fc60c640cc856f108a0c443ee86210c9605963d7876b06ca13aa013c2b702ca2b743f187d903421f4c3f4856f004e0bcc3e685a7088221140188b3b0cfa1f1c36889ef0dee1a4c3fc82090f2a0b7c0c6826303b10bce236816108461d142618843075a1eaa013c7e30ade1f643e981a10042058417d8ab50de21bdc3fa86fd0d261b943fc87af05e607f43ee86210fe622b44c0864b004e19f43e4884500561a8a013c527052600ac01383a90d320952179c46d0f9a108c3be4165856e106456e87d90fd21f7c3ed8aa90fbe1f4c0fe87dd068e1f8c2b78021108a0d9421e8a2f0fce1d9c17981650ee60c3a220c293006223a221ec6210ade008439687670ed61ebc4d3864b07de11345708798887307f43ee4419856e2b743f187d90fa61fa43ef82fb0ade1f8c42283650ed10d362da85310be50c3e2cc89690b6906ce23481b2847f18943a3834d047e0c3a204c6290b6219c21a7c625069e194a1fccb03067625ea1f9c42302690fae4bd8325017a214a1dec85f0d050eee1a086688767175c2cc82e486d311844f94203891615e203ac07504050d0e31b84be85e7199c249897a85db1cfc13842eb878a140211fc23f05e50b961a3866885ab13b415281c6804b0f0401242c18fee2ccc31583088577286c19442b9849e085a150c7e704b714943f1423d8b7618a4338421985720d6a0f7c4410211076e0e3866906b6170415d41c78b6a19a2099c35b0c0e058c09941b9868e0d6a0d5c3eb021202420c0c00313550596459897a82bf002c2f6415b865a2bd41b4898a826b2d1c19281650679046e298899082330cb44c540e58fea0b4a027c325009e0cf41e98a8a819306844844059849e19ba005c1190fb2039406485970fc6162418882b70fba002c1ac80588233039417a87e90192165c3f183bb073a15142a485890232155422381a11212146c29485870fa5039617a87e90192165c3f185890232111c00e817f0fb1032621b843b08be118c3ef80a90fb2046c00e866a80170bd43f48621001604642aa84470b92192c3e9800f0f520ad406487db0dfa0d6c3e6832709da02743d24059895e1154597401d803a032415b8059086e10e422f81ef026a1f6a02cc01d01921f4c005844705ea0162064c31907760bd415a82b7019211f40dc85770365032617a839b110a056c0d5401d8016184408c83bb0aaa111c17a801d0fbe117c02c81c70c36165c3e687e3073a003c2c484c70a3614ec3ed83110c961f743d487af065a1bf413c876b05ca277c03984e101622a0a02cc7e90c36165c3f185c90b11007600e85970f9a0284231401d8016007428d87e2803b00742aa844705ea1fa43f1861b1351007620c87cc8017007429683bb05ea0fe400583bb05ea0e6c1d9401d8016046c1dd82f500b217cc157801d110a0eca00ec11b00b217cc00e800b09a603243ce80051346284c28840c98016070c1dd82f50192118c2cb40c989a611f40c0843b133d016600583bb05ea17a425684b709660adc18c835b08fa22141cd843b0872134c02c807f85aa183a02cc4d3077a1e7400d80e905ae0bb4206401d8016046c1dd82f5056a0adc23e839b0632056c2ca815f044a0ef400d803a8017076c2a4800b0582151c1f2860e801708640ed85470a9215dc08d83bb0016144420e83e1019e1bb42fb886b1426)) (q (ReplayFast.packedGroup 6 0xc543ef802513160c9c0e3841f0ea9076e20f85f711ea055c074883b09fe1c5203bc0f3004e1f8c03b87e70236076c2b287e914f61f320edc03f059e032c013807301e601dc3f3820103b60c0c38587410e12046c3f18565062213143f487dd153e18843d487b104f21cfc1508269078a170c4dc828d0652244c2d642018cf61fa20edc11b0fc601dc3f38565007e1f4c0798073004e0c4426287e90fba2a7c31087a90f621bf413c873f161a0a8413483c51372170c144859903b603641ad8243113e1c520edc32709da081c18f82e082370adc01f4077807e1f4c07980730b6a14c415a85ed14c217cc152859505aa01dc26c8225119a2392079c31d007d032631283ba8117181c445403f8fb200fc04580f30fd2032455680270fc615bc03982010fce0a4c33d82688193009c22b87e30ade211406440f38fb2022c4da8073003e2354045803f0fb203cc556834701b202a43ef89790ca216441db8115883e27c2079c03f0fc601cc00f87e70a4e0a4c2b288d50fb2022c0d0802701ca1e44371888f062e1f7408a83270cd21664392408b8fc6009c03987d9007e252404581f30fd21f342d380f30fba18941a081c708821f9a079c1f30b4e1f342b7880b0fea1ebc310864b08a6112c37b87f9135a028c04a899281d70b9430388b8811710e43ec89490fd21f8c2b7803f004e188404587e70526149c33d83c511b102f6042843481171f8c01383150fbe0c1449d808b0c6a18a41ce84751581022e03985b503e61f8c01082e5038e076c55687db064e017442280bc807f1f6404580eb0fc6068403980270fd213142b7803f0fba18941a081c70fce2a7c33d87af0f621dac39f80a7012e0a8413483c50aae138c14685d30003132c000403f88ae15bc0d086210c96029c04b87a90f6a1ec413c86c30dce0444115822d0d0a00941608b330652053c01f811681d71f4c04587e30fb206843f4800f098a15bc079829b0b1e1bc43fa86fd0f5e03ac3f9843881e71fa43f184c500e6009c137811b05421f9c1e2867b087206842b780cb0c421fcc4fc89b90f521ebc146829504f21dac25c855709c60d9c2d684cb0f1602b434780f3065628fa137c7e9004e1f8c08d862d0fcd046e03980270a6216d415a834d14c20f5415289651616101433540eb8fd201cc013867b0fce14c42da82b514c217b4152859502360e9c0e3408b8fb225244da89490fa61f6403980a90fbe107c3ef82ef07f625e406c823f09d901ce3f1802700e609cc187808b01d61f9c13787e914ba2a7a137c2b704e503ae3f38ac3056e1f3428c8565098e1fa4262867b153e18843d487b114b21dcc39f819103461fb404985c305761a0432f80ed0d3d022e1878273004e1f8c3f4808b04e62b0c13987e3004e131c03987cd061e1fa43e984c5056a0adc05087df04de115c2b786210c96024c30a87a914da1ebc3b587b10a36027413f802509c206441ae83a901d6166449382db0736042a16dc7e30fd2115c2b786210c961ea404984c7013a1ebc3b5827f03221a1c30a837b14d903ae3b982790c2a131c075850505b60b02137c02700e61f34137862908360b72137c2730fc6009c03987cd061e1fa415b84570ade188432587a901261ebc3b582790f620e8c16e853b0b62027413f8025032209ba16ec2730fc6009c03987cd061e1fa426287d3056a0adc263861508ae15bc310864b0f5229b405087df029a1ed404987af0ed61a5c3d8851b013a09fc01284e103220d7434383a905ba1664493837b873a109c35441d58652075216ec51b0ee609e430a84c701d6141428182c106f60b7406a43a987b20ffa1d1c41b004d0c3e18e827380e61f8c3ec830f04e607cc3f485a7069f15bc558430f8fc601cc139829d8fb21fa4007858f0ff50a6e3ec800f0b1e0b4a139c07302a9022e40d82b680e71f8c01380730116131c15b83110fd2115c3ee851b0ade188432587af0ed609fc41f84e1030e1f7c1ae841f11c5022e18e8073804e1f8c3ec8073011609cc52a82930ed61e4417c42738a3a07cc3ec87e70fd209cc2b7893b053a115c55680c884e707cc3f387e9053627b2045c7e300e614743ec802711aa022c2b28a55052622fc1e2876b0fb61e441d9408b91aa07cc3ec87e7062e1f7404587db05860b92045c2fb130614fc4128ab104e60cac017855f0b5501ce3ec80270fc6022c52a876b0f5e01cc54f87e90fa61f640458073015209943ef85cd0a6a107c1f088f50bee0892039c7e3004e252452a876b0f221fa4039828907e10be61f887e881171f8c3ec80270fa61f9c15a807301161fa42b789ed08ae1dac3d7864b0c421f741a0880f112e0d3c02d408b81161f6211fc057080e1f7a045c7e3004e0ad403980a90fbe107c15a802716162004520823e80e70084263893b12920d6c3f481fd064e15bc4f687dd00e61d9c3b5862104f229b43d783070612192c116808b08a2114c34486a8853b0a741a78324858716e414ec3470e2a0864594805a85371dc437d8ab50fb60d1c595835a82a702bc0a9426591aa0acc41d84ed04c909be33483270581094e02283c1075504461298111061509a62e682a114221fa2132c499042d08fe46a865108e625e41ea847a844721a4111415383920ba208fc265023e054a11bc7e3108a105c1b283db15c2139a0ecc5bb046d009e01381d9063a) (q (ReplayFast.packedGroup 6 0x40ad87e2813302c406e87e9000219dc22b861b0c8e1ea43db800d0fa603d404c87df14ee076a04cc00d00021f4c06e87e9016219dc3f184570c36191c3d487b701ea184c3218099034608bc56140f5856a000433b87e30ade131c07a87df14ee0c443ee882b08fe107c48a8a7107fa239428b847881eb000433b897f0fc5037618e800c81630adc006402d8a82174200acab30162075c0168a34801b003400a8045870a1f3200ac7e70fb2003400a804501ea037431f816702261f6c05487df08462114088411387d60cec19241118002186c3f1856f0342008417d8ab50e92039437886f7088e113c22e86e30f7a1bf43fc84bd111e266423f871b06660ee42fd866481eb000447587b50df62ad43ed80a90f821f7a06ec7e70002186c3f1856f05be1724066877108ae116c3ee86fb0fbe027c55a87cd0fb6059c21183f8808b000400a87e3001a1f640d0800f01521f7c022858f141605fc05cc4470261011602287d9001a005405487df0fce1f4c15a863f07e600043f1861b01521f7c2b781a1004219dc47584570f521ebc3d887b30f6e1dac3af80a7012e009405c88dd064613a41bf838112e610ac2548147029e0f7c345841f04be01ba05cc7b700021f8c26484cb13261d843428559089101163f1800d002a1f4c3f3863f053a1f6405487df056a18fc1f980010c7e115c12c4015802a1fa43ec800d0fce1f7c00f83170fba01144da80b915e61f6a066c097014e000431387e3034225743b3877104f2062437381110d0a223c1148af506621a2a05cc001118e1f8a022c7d90fd2005418b87dd0fbe00344da8001098a0cb43f387d90c4e1f8c00f84c705ea00340d080210a36029c02285710abe1744388876b0c02139c1ec835d0a99011600086270fc6131c02f827f0ece1dac13c83090ba2044c1b08252802b1f64054800d81721f6406687e3008a07cc3ef800d02c2211417987cd0b4e005416c834f0ade00c40d08769101a0d9c37b86930ff208243ca818d0516025453740158f9a00c40f987d90b4e15bc0d080210fb62ad43b486f10dee0d9c37e869300561e5410787a2801b1f8c0f980010cee00342d38529167500363f180010cee212c3da86fb156a1f6c3d7876b0fce15bc42289ad145e0d843f1856f000219dc42587af0ed628bc49d80cb0f6a1b7437387a90f6e09e40d0802103fa1f744b18173065e00540568085147e0c9c1ad828911020954459800d124902e63ec80cd0002186c3f1856f008a07f43ee884506ca28bc3b3876b0f5e269c325809b01560fbc2268993155501de00086910fc501163ec87e7098a003c4a487e9008a058403b87df0172037421c40b988da163c21180b908021eac07440dd80020cb43f181a105a605fc3fd89e70d9a1bc421682290dfa09e44a6886d0d9e0224092898c80ef000402281610fce1f644a487e90c361f8c2b784c50fa60ad41ad81fd064e1f7403b80dd0ece1dac13c87af10f2277c4d3864b045a026c055844d0fed03763f1800102c20d9415a81fd0fba0d6c193861b0ade068401084e90992132c04d80ab0d0a1aec06e87a9134e192c226873481bb09e40e7830902521ffa03bc7e30fb20684010800104b20fbc37440458fb225243f480010c3613143f180210cee212c3d487af04f21edc3b589ed08720cb440b81210dde0cbc184884d045a16a404280f50d7e1e2201fc635092a085a000c03f06321f64000809f0089009e2d685d2800303743e687d9008a04543f1852700ee158c0ce80270cf6115c32687af0ed6138c2fe887f0c7e09a41e2828f000226e208ac7d9008a00fc3f382af022e16d408d8aad0229046e1a3813305c9045e3f387d9008a07cc08b8aad068e03ae16180ea822f1f9c422803f055e1f6403b802708ae1f8c0ce81f3121204542aa82c30a6e17b208ac7db0fb200fc18987e7108a00fc15787e300ee20143fa87af0dee1fe434986f90d2a1bc413c86fd004e115c0ce80210c4222b432585550aba15b403281c903a2072c2da8231046e17c419387df038e036433383e10c0618d428a839d0806232a06ec0450fb21f340548077007e009c3f180dd0fa600fc08a83128003025c2b1855709c6029c000411580ee188401f82a7004e115c3f185630d3a1ecc3af87b10e7e1ea413c867b0c7e096c17c83c5048a174c2cc811506b6199c0a38a78822b0c9c276830900ba03b43f840dd8fce1f4c26287df055e1b5c3ee811702c61c542dc8b270a2e14c406e85550be20f541d783ad02290376263862108ae192c3d7876b09ca138c0c3819305a2115c310864b0f521bf4010809701ba1a1c0e486af02dd045e15787df06b613b401c875081cf0d6c19384ed0072086c0a980e681bb0a9c10d803909da0d6c38a80dd0b720a1c12b85f107aa0eb4493840081e713642dd851080ef1fa401f894680e70c9c3d284ec808b2b7401fc077008a0a4c3f185270aca009c01f867b1422046a022c7e70fc600fc2b780f30f9a01dc0cc8073004e16d406487dd0c42080408d8457029a192c3d487b50f5e09e436186e70ed6024c447817312ae17fc04e81110d0a08a434580ed0612045c0978045086a264a100c84500ed00fe154803e81e703cc3f487e70fc615bc03b8199007e01cc01382b70622115c42287dd0c42192c3d487b50f5e1ec413c86e70ed6223c4cc84eb06ba) (ReplayFast.packedGroup 6 0x433b8457029a0cb4309861b05fe032c2698543105e1204049849d0a5a271c3f340938062115c0a682ff0da61d643d4809281331f9c000852d10ae165c0e681ec81270274049879f162619342b087f680ef00042968267055e0f9c2f6401d8002134c29683990b6a0b5415285110cd6015c4e884951499005600084d30fb21f4c008c52f112206ec4d082d6801b137c000c0b90fbe00040078781001a0c6404c87d8800302e43ef87db000201dc3ec87d70022000400a80b9003a003430d867711d61ea437e82790f6e027c3e680bd0fba0cb440b86ef10560c24177847f01de107c20680a7015e09b40b882e8809300d420f80c10cba292402440cd857a242c54b81e71395007605c801d0fbd02e600683190163005c3ec4077801a0c6200ec00d15ba02c421180f90fc601dc00680b115aa108c18c87d902ce1f6c40286f104f21bf455680010c3600844398845003a02e422389090aba1b5c3ee832d13ce1e4c4568171046102e63f188050de21edc13c86fd0002186c010800d097a11fc36b87dd065a279c3c988ad0cca05c42a08230803b15b400e40778fa601dc2e680b90542003400087e3006a0bcc0fd87d7128e2a9c26287e90fb2186c33a87e10f521ebc13c87b70ed602f43ee832d102e25c432f862301de03c40d2801d09c6029c4c940bd801a1b5a05cc00d15aa003400783190b1e003c0068077000219d43f187e10f521ed437d86d70fb21bf43db8279000200343ee838d00be1f2a03bc7d30fce02c403b83790846059c00682ab06b61b5c01a88d10b120cfc55f800d0002050c2568355050a0a7a058c00d063202c203bc531001a107403b88d10b120e742d7861681631f643e68099801a017a03bc469079a04da02fc09f15b900b64868141081500963ef801781522b7200ac00d15b900463f48947001b000400687e3002a005c00887dd004a0c443ec4025802a003400087e3002e00443ee81f30cea2c4455686570b4d005e0068001002a19d430d87e30b9a0a842b284c50c26005c15b831110f61f743d487af065a09e43db876b0cbe0c1c4ef862302420cbc07780f10e462a0c4fc82491541005e00b80150fa61314007800d000219d43f180770b9a0a842b287d900be0684211887b0f521ebc13c87b70ed6210c0f084eb06ba0d841b3874508021d54016845f08d21f741ce8b0b067a00dc0c088f50012183411d8138802f0054262800d000219d430d87e30c7e17341508565078a005c3ec82b70e420c4413487a90f6226e43ee829504f200942ce8118802f00341e280010cea186c3f18565034226fc43d89f90bfe132426587a90f5e0a3414a87b70ed6295c275836106ce251438d8681089602f200ac7e9063a01dc3f48099129211ac00a87e3001a15943ec83850f9a059c2118811097a0c5c23f87dd019a005c3ed81b50769005e3f18199001a15940008017100902663f48b150fc600342b283c50b9a0a8400a8293000219e42ee87970df61e440f9819900ee2ad407287db0c9e169a00ac0770fd200342e682a10fc61594007831d0fb200540d0846b0132163c16986f70ff213ac1ae8298813311ac2e6816708460e8200bc32d0c4e184c37886f704f21edc3728043105619942e78254802b00341e28001098a1f4c03b85cd05421f8c3ec896b002a1f341f682ef03b500563f1800d078a00044b581a10cf2184c2b2801708360b4c07283530de21be437b875d0f221ef437e86b50ff2170c122894109d6138c52b8367099600543404077801a00043f187df0132186c33a8077033224a203bc7e3001a1f7c04c80010c3619d405887d90c5a173415085650fa6131405c80d110f624a403b87cd0f52061c0b3808704f20afc26d81df030a089c40b8ac2817302643f1800d0fbe000430d867501620adc3ec40b1834224a204cc1050fd101de00086130c3600343f186750d6e1ea43db84c714b2240c4a783dd0322068c14a86ca80bf003400086750fc61f642c78806801b00343f3401d88ba0d84512864a801b003403b81110fbe017c00e87d3108a1f8c0cc80990002186c2b7841d07c204c4223864b0f5e1dac275835d07f9007600082b50a6228b405880b9003a12cc3dc40b994ee0ffc24784790bd6263a058ca7707fa17dc23c405f813204443ef80770002186c3f1805f0fa602e42e4405f81621f8c04c84c701fe146c04e8001001a04443ef856f00ee07cc26283110fba0cb418d805f0ed613841ae83610ba209e414c87a902b9044607f80a1016103fe03b800d0f9a03fc0fd87de81ff003408882b701321f4c42287e3033200042b7845b02ca03fa088c00d00ee059c08887df08461baa088c077001a0adc04c816700021f8c2b7845b01fe1ebc3b5883f145a021e21080e311f202ec004402d865a205c01686ee80ef01dc3e6800d013202c40438ac30fc6000433b884b0f6a1b9c2b78199111e1ebc3b587a904f205cc39e8093013a1a0451b869e810f1f8c00080990cee02c442587a90f6e09e403b87cd001a1314309811106221f741968093109a277c04e80dd0d0e131c0438a6c822302c403b80f581421f3206ec613045e1f7204cc2a9001901de3f380dd0fd2026426287db03e601dc32787de813302c406e87e9000219dc3f184570c36191c3d7876b0f6a1b9c3d482790ade003404c8199108a223c275899b1586)))) (q (q (ReplayFast.packedGroup 6 0x4401081bd07da075c0a781c3028604c415281010fce06442c9867b078a292c29d800916a202040a982cb0fba243c3108ac5031e067c3d787b304761a34300875f08561b12080c1bd03ae053c2da822f149602b2079c1b7037a067408b81730c5216ec0be80f2815b2d4431a8467001203f424a844480ef1fa40b08011037a01dc3ed87e70cea02b4211816702ea2ab43e981d7029e0a3c43d87a90f6e04d40bc85990dde1f740c88141044e2d440808215161609a402d85bd073906460eb81bd0386050c2a281310b2505e60de81d7029e292c36f8008826b06dc09a417582ce108c3f38675002200840de81750ad20b8c0d0887b0fa6061c3d481d703861bf40a181310b261aac2a281ce82eb1f9c33a8423067e111c06e4135837a075c10a80b6815b01dc3ed8161002202b455687d3026a089c20f8ac102ae245421b849a826b06f40eb81c3028604c40ba8593073604d405c417583ae0a9c10e810383c6101a056c7e7002202b40c38a0b03422b72056c7e70022032c0de83ed02060b8c0d087d3031e067c0eb814f0386050c0988593073615145258009010202b409ac10b1581040e33a8add08ae03760418312816f050c0c8817280ef186c0b08011059e06f42e681b104de1f6c03b8677020602dc55687d3035a089c04080b911d61ea405380dd158216dc085407782ce01dc104813503d2108c0d881bd07c200cc0e2817902ea2764114843b0dc104d621182b5026908262368ac083d306c40de81a503de06ee00586e08207004430d8677016e061c1c58654816f0b3c12982710f6a1bec55a87d3056a06b40de81b1029e09bc0f78143043a08945a781df00721c54004804d00b602dc080810301c60fdc192811c82c305843f44185832a276a09bc1b1026e12f41e989f482c3033400885a5030a061c3e681a10fce058450581bb025e002c14c41bb8362061c16986f70d2607a40d881cd037a045c08d82cf037620c43dc822716a216bc1e9817300b6117c24681030ef60c920d0c61b0cea21f20b0c18705a61bdc34981a10cee11b40b0812f053105860d8818702c207a63e9825f018600c439885ec82c306c40de811702360584236826f10621ee411385af07a605cc02681bf81fa04720d0c1870fb60b4c3fa87af03621bc40de887b0aaa045c0f4811b0fea1ebc0de8a1710ee1f740d081be830b00443e6809f0309079610481c90a2210742f08136830b00442d280cd0fb61f3430d8021037a0fb40c287e70cea15a4171887d10f61f4c0c7819f0f521ecc0eb81c30ebe050c04a81310b2614ec11d879903ca07a633f843883cb150c1e2842b0ff906162d287db037a06c40f7846703fa1f744fd81b10c3606f4138849d0f510336008805f80be1f3201ec63d043d004600887d9057a0c640de83e1007a04e40f4818503ca033418880570481000650c8000851f1acc0004287960e00020fbc1f7000109fe4be800084e71dd400042718b060002137c399000109a644a800084cf18bc00040198032000212fc3e700010036006838e84b70d4400040c38186000212ccaed0001095e458800084a723ec000424592a60002121cb41000108ee0068764846f21640004231920e00020e0c1c1000106de0db8000845f165c000422b90c200020d7c1af000108a642b8000844f290c0004221858a000210fc2c90001083e10f8000840f144c0004201844200020fdcb43000107be5268000834f00340d341ed904e00020bbc1770001079e453800083c30fd400041db94ca00020ebc52f0001073e40e800083871f9400041bd89a600020ddc889000106d6006836a836721c400041b18a5a00020d6c84f000106963c6800080f301e400041a38d7a00020d0c9b3000106764f580008333288400041938afa00020c8c57f000106364ee8000830317e4000417f8f3a0002019c033000105ce573800082e31e9c0004165956e00020b1cacb0001057641a800082b7256400041538eee00020a7c8910001050e27c8000828306b4000413f837a000209ec1c3000104e60d880008267162c000413186da0002097c4f300010496278800082370dbc000411789ea000208ac4f70001044e27d8000822313f4000410589ae000207fc4d5000103e6133800081cb14cc000407f8b02000203ac1bb000100f600082b7057a268c18881c30bf214340628833068a07ba00ac13d093500463f480010fb20054269803d0f9a004400e8075102a06cc0e181b116a201fa03ac00106321f4c06187e7078a1e8415b403d80021f6400a87cd0022039440a81671086070c01e80750622015c02a835506b5039600087d9002a0c643e680110cee1f6c18887d3056e115c0218a9f0c9a1f9c2aa878d107217e4068c41f0999010e22b87dd065a184c33b861b0f521ec413c87b70e7e010c40b83090dde0cbc415884d04e208b4077873312a203742b983630d49004600084d30021032600084d30a5a099c2da88fb073223cc28840bd8b6a032419240b98002107c49d815701c601bc41d80bb03c61e9a04cc00109a613ec11e8ae68127000429781b7054e089409f835a802b1fa400a81f30fb20adc049801d0fce0c644e381fe81270adc3ed82ff03e60fb418c83110fba024c177841d0fb604c44678447013219d4504861f0f51026600084d30fce026429681b11499024e00087db0186) (ReplayFast.packedGroup 6 0x76c02740518396062c102403780a206f42da803680a316d4338404383ae00440de82a7036e09ec0bf401780860c7400b40438fb200443ef80a91292005a013c0110fbe114428b81b10baa1f9a00bc0110fbe1fa422880170fa6009c021831900a21f9c030c67b0a561752028c011037a16d40d88207054a06343358495045d010e01380170fa600443ef87e908a21f6c33b8319056e24741888042804f005c3e980110fbe1fa422887db037a1f6417d8027004a065455a82110de21f9c37e85b5036202040e483b9064e071c01bc207054900963ec80110049009e00b87d30fb61f6417d80110fbe1fa42288677126e1f6c3f48677002e1f4c17d80110fbe114406e401780221f7c0eb8017056e00dc07a401780221f7c3ec80a90fd2023405b87e700221f7c00b858f00a201ec3d9875f0ad21ec439f84170cf611441e2849f08fe024c013871500de019c11380bb12ca0182049c28906ae1c1c2ec4067804e1c540eb82250366076c01c80db03be0024030c4ed00b603dc0a24051804e1c5404940178fb200443ef8017016e1f9c33d80110fbe114403d85690a9e1ed43ad878f0df61b9c4ea86c90f06105c1e28855093e048c47b805100ce0a5403082510b5902de0eb85b5056a17b4117863506e502363ed87d900221f7c0468a8f01521fa430d8677004200443ef845115ba24743d487b304f21edc3af8417011f01a44b981fd0fba0cb44ef86a7061102363f486770fb2075c00887df08a21f6c0de80a9123a1ea424e8438810306f42da81b10a21009e2e0802680f715a44b640378022079c0f681e303be1c5400481db006e20ec05f80de80f301d40e1401f856a00760eb81db169605c2008c011003a083c046401d803a004403c801f06d2099a03cc31d0021007e008801f011e056c10781bd016e276200fc7db011e02043e9807b00221f6400f87e705f619e400e841f07c201e43ee88fd0de22ad2040c01102b6070c0408226811f00442328ac10039023600e81bd083e0f844ec8033123501b6047808d023a037c036804c817311dc56040b780f6004410781bd0ca22704239839d0b76036418685528103007420f891502ae103a03cc01d083e0f84019807880f7251c0084079837a18ca024c7dd032a243a008c049002101de48d8442807b188433d845711da0ac443187a90eb6004c0c5809704f20f2c2548685021a0524185830904d61a2a013c1e3039d004603b803d00f601e400882cf003a108c0138167026a02043f487db0fce1f4c3ee8569156a18843fa87af0c96111c11e817313e1020600e8325017101ee0d8808080f300f403b81bd003a108c0a9862502ce0d0406c821700f6124c1ce805b08d21b0201ec02700ee1fa43ed8011059e00f43ee80b70fce19ec56287b50df6004455a87d3003a01dc03c85c1080d01e60eb801d037a040c288403d804e1fa400882cf0fb601dc01e8079020102de00e81bd0b6a06c41378511054a107c1f089d9019e091c166891507fa12540f7839d025e154a03cc625037a075c0a780b703220504066403d8c4a06f42da81b10a1e144405b807907c600f40a98763080619b205bc1bd029e292c06640998262042a013c077004e007421181bd02ce04d40ce822b013203cc0d781250fa9009e3f4801100ee1b5c3ee80c90fce1f6c1f680b70fa6030c5568add078a19ec010845711da0ac443187b50dfe1ca43c780130316025c37d88ad13c2198434687830e3e1b3c38e817502ee06d41c883a5004d05de1bb838682eb0084456802f03ea17120a9c3e30b6e00f40198008819306b406441358916117c25e40cd9392276205bc01d037a075c0a781b7054e02dc112821d07c618d401c81e303be183c276805b0e2a0024047808d092e051203cc1bd036209bc0a9407780ee0126024801d80f21f34331801d00f205dc3ec4079819a007416c80110fd213143e6830100be01e40ba8135034105d603c82d9098a0c040f982cf02ea1f9c09ac1850daa1bcc406407985b213140ca83470602030c03c8555026a05e43f34135836204d431a81c680f30b6426281950602030c018841b00f21f9c2b48179852619ec17540cd939a03320bbc20f07c207da066c01d05b200443f484c50f9a0c04066819502ee05e40d08675121e027c21c41a1832a030c18081bd0fce002c0d8803105a61bdc34981e482f30b64262830103e60b3c0ba87e70ad219d44ad818482eb06f40d8825f02ea06920bbc2d9098a0c0430d867702ee155443d87b50df620320bbc2d9098a030c180841b006201e453487e680f30b642628195018607cc16781bd0362069408b88af06ba01e41ba88d3071105d608b893d115e263a0a9c1770739005616383e102a6031454380150121058608d88ee82a71244004401d803a1fa43e68663003a0aa43ec401d8c7e0072072c0e50fcd02060de826f081213ba00ec01d00ee07fa00ec7db002201dc04081870b4a06f400e82d30fea1ebc0a98a9f0fce06c413785b5026a0a941b94153803a061c2d281bd0202075c0a7822702820f9405681350fce19ec487887d0fba18643a54135837a09bc2da822f04e500763e681b7003a1f9c33d809f038206bc0c385a5015a0674079812511de111c23a8863073a07643ee40818f9a00442d2807700be040404f808082031f4c00e8ab50fce0bb437b40818a86)) (q (ReplayFast.packedGroup 6 0x1dc051807280ef00fc1174069856a17b412c85b100d2050409f80ad073a05cc1d788ee80d3044408a8063023604140564007802203943ec80150fce1f342378379014a0b4c3ef818704ae018c1f1846702c202b401f8495000e0d2c5674063845e05cc0884045802218843ec87db00420b4c04a819f031e2b3445e875711561ea43d986fd0ebe26040ea83c702a210a2020c011068e00d4075402d8022039415a802d104616e438a402d8022039415a835b104616c40bd4015802a1f643a18011002a105c3f484510cee186c3ec8611005a24743d487b10f6609e43db875f12e6026c55480cb008a195c00787dd03120cbc05480ab0e3201a42a884a30d1a1a7c3fb8951138a0d7c02086a4808b114433b891d082e2aa43d9875f0f521edc13c861b0fb602a400880cb0c22023a016c0b1002b1f7c008802d06f228ec0aa87df002200b41bc8a3b0fb206a400880450b4e00b43f4891f05b213140ca8677002a111c32a401587c20b642628015044200440ca87cd0062106c33b861111de068c1ae87dd101a218c37886f90fea112c22982790f6e1cbc3d7832f02422a1430e8828802b00441f0837902c223bc0048131123600540628a87002e10fc048404584ea00b6008802d008a1f6403187db0fa62ab44a48317128e1f740ca832d0d8e1bfc381870f0d262264053802f15e9018e008806d0b3e19e43ef87db0a3e0f144a380b9062e1f741968627004a018c3e187bf0ad6156c386873f02320a542ed406d80221f9c072807f04fe0ad42fa83af046501160228949005b1f7c03682ef0022107c1bc802d158101c62b489b880db1f644da858f0fb22b743f487db08721f34196806d002219dc308884d10b6285a036c09501460cb433b861b10ee235c45e87a90f6a1aec13c80b31309019e109882d14e501460088b0f0a19011e0088521098a0c440ee87dc80870a0c2e540378022074430a862108ae19dc48e832d0f521ed437e82790f6e062443786e710821cf4184832f01de02d435686af0d621a0435189c5032e223a013c88711d9009652f8010803b004430a82ff03a2221a00bc0ff073900460088017057a0adc0de82d7027204f40c0850d07d2031419d8345035500463ec80110fbe02a44a4801d0fb2011c05b401d802e003c3ec87e9004a00443ef845100c21f9c20b802100861f34013861b0cee247400e87a90f660c9c19d890b0152026c13c87b70ebe21343ee805d12e607e2013c037017a24ea00ec01700ee00443ef80a91276005c0078677004e030400e88b8808f005c00fc167003d00de1a381c70432022a00fc0c10842038a00ec01901bd005e00e831d002e007400f8081017606e200ec01d002e007c0b3807a803b00443ef87cd01420adc3f487d90126007c00b801d006e11c40dc4037803a01b43ed87d9003e005c00887df006e1f9c03387d305f614ac56e8569032a0a4c55a86f70d261b94028820d04aa00a4017823d073a0e7c023869b01361a12033c01702ce007c0eb824f00cd007600b806d02ce1f6400f80370fce1f6c31a848b08c619ac25f8599077e01c400e87d30a562b742b4829312be2ad200ec01702ce007c2458463097e18d410b84ed00fa06fc00e40798916118c25e4067897e01e415283b100cd01e600f80170ce20ae42dd84ed079e0e72033c011037a06341d6811680870044527401f8fb6005c00881bd003e0bd44a389490fce020418e87d90086056c1ce8317031a14ec3ee851703ae0cb431387d305f60a4c0ca880d06421bc437b81cb04f21a4c3728309041a0e0c0148b328087005c00f831d06d201b200fc7db0c2600443ef87e9003e010c3e9806706220c643ee832d056e116c03c80870cea14ac2b48293158a197c4ba82ad0f5203b40788082810f005c0b38011037a1f9c0d8822f034a063409e818104ee08da03cc0110fbe1fa400f82b708b61f6c18887dd065a0c6402187d30c26109c03c86750a5615a41498ac50cbe25d415687a901da020e2d187b70e4501e61cb801100ce005c0b381bd0fce06c40dd818c80cf00443ef87cd01420adc00f4043803e005c0de81d700ea01e40a18067076e0c642c9854b011a010c3e68167010d010e00f82b70022098a00fc7e90c3600443ef87db0fb2007c3e982fb0176010c3ee832d019219d417182610152020c37e827902da113406140c9816e00443ef80a90fce08bc0d88017002206f406484710319032600b87e7036208bc0e680c880871f643ed87d305f6010c05d80170fce06c4117806d019a0e741e682371102108440f40cd836206f42d789910c7605f2064cb2f084204da05dc0bb0fb1030e22c886d0fea05ac38940bb80221f7c05b80a9002e059c23186e080870b8c36b401f8fb21fa43ed80110fbe007c05d87dd00da0cb433a80430ad22b1442e865f0f5210c4094827913be1a9a05dc7d903fa024e008873880db02dc3ec401f803e075c00b87e7056a08dc1ce822f11bd007e00b87e703ae0ad411b8011037a007c005818c803f024c1cd87d9002e1f9c0d681d7056a08dc0fd8243016e013c5a381db003e0d540368290816f004458e40938fb21f9c00887df037a16dc00f8aa8811b01d40de82bf03d502061078133052d01ee01b824f08421cac5a984c080cf01d40de81d70286004415a817f0036066201bc1b1006d013e15a8237168e) (q (ReplayFast.packedGroup 6 0x1c3ec800b0019003e101824f084212f432c890d08f90036008800d06f202a402c87de801b00342e68011001e059c1bc824f0842009c32c840b00f20d24152839d0c1219c42a2818d02b214e2007c1670051003600887db06f200543e98add156a1bc437e8abb064e009a005c02b0016001c00f400b8022001c01587d90fb6003428f8013116e001c01581670fb61f64005800d0026003c3f480810b9a1f4c18b842100460f5c18b808102ce0da41ce881f166a0d54142827d04b5008e15981690043015c02a8354801f00443ec851f0b3e186c33a807107920f0c39c80110cea186c56987a90f6e253c19983350042167c32d87af0846003c234845f073a14ec4b7842f0c02133c0538a328027002c3ed89470fd219d400987df08b624743d487b70dae00943ee40138022251c3f486750b3e108c36b87dd0dde1eec4018ae5067d003600880070fb200ac00587db02ce00843f38013001a1f4c55681d1156a209437880230dfa0b9c21080af01c1004e00587e705ea1fa43ed80130fa62ab418980110c361b1c19686ff0de61c3c17e82d3102e0c2405380970ea6062c13680ed01e21214324400b80221f6c4a487e900162b740ee84388017004410487e715ba00b43e980e5056a2d1c0ed823704460dc401c804d00220ad45a38223007208dc0fe8167005e089c01a811d0016118c0af8259073a16cc2598ae906a900d609d80fd00b608bc1428830805f044410e800b045e0a0408e80fb06a900b600887db156a1bc437e81fd155a1b1c3ee402b8fb21f3404f87d9000e0e5458e4029884611b41d04027849e10842058605057100560b380e50fce1bd415a84ed07a609642f9800b0685004e00882af01f203940c98add006a06dc13d823707a608740258392801f00442cf861b0ad201c450383bf0f5212ec3db8966801b0bd4072804e800f0044009800f1292251c00680070a3e1f641bc858d002228ec51c87db155a02bc0e8806680270034007801512921f6405487df00221f4c107837905de099420f8a39157e00cc5528495044e0024143815b1246183c328821b030625e406b825b0b7e01ba007c011001a001c1e2851f0fb2008400a83790fd219ec0098457001e2a7c2b48a0f0f521ecc15687d3098a1bf43af8289004e105420b87df154a2afc113847f094a051c073400f80221fa40098457001e19ec1e2837900522ab417d80d30dae1f7447686210f521ec43d982790e7e1d7c45d84a90796052402987170672043418440298022004c3f4867b06f21f4c36b81b7054e1f7447687b30ebe009c20a84170fbe0bbc0198aa5157e002424a815d033a0e7411a825d047e012a013c4570cf60f1424f847f157e1ce2009c0110fd219ec1e2851f15ba004c4d281fd1409004e00887e915ba15a449d867b078a147c1bc87d303fa1f7456286210f6601c446c875f0b32168414482950026105420b87df05de2b0401986a1154a2c2c0378475073a002427682a512461dba009c0cb07162402007c0110fd20f141bc800f08ae004c3ed84c501a6018401e8312802700443f4800f08ae19ec1e2851f004e004c54f856904221ea43d982ad033e063c37e875f051a0a5404b86810d3e052409684a4804f00443f4867b078a074415886ff0daa1e3c1098abb041622ec095802b066d004e008845700420de436b87dd10c602a400980970fbe069c0e98027015e28e2007c7e90cf600a40078add03fa0122015c01103a2032c2ba838b109100a600887db0fd219ec06583c50a3e008456e856903fa1f745628621121e1ea43d887b311b2067c0c786fd04f21cfc3af829504920c2c1838085023e049c1de400d8fb21f3433180110f9a001c28f87d90fd219ec006800f0602017c2b48293032a0baa006c7d90f9a027c2c780070fd219ec2a187cd002a2b740fe87dd158a1d340224007802a001c3ec87e7001a010417b400d8fb2001c18b87dd1292251c3ed800d00da1f4c556801100422ad441286f100520624034400d90ce001e00880150fd21f643f3800700821f6c01687d3123e2ab40e8802b001a065455a8825122e1bc4014802f05161bf410988a102560cdc34588e7012e1a12006c0110fd200543ec87e7000e010401687d3123e00ac3ed81d1155a032c010800d0de21bdc37e86930dae1f7445680650336062c034c0970d021ab4034400d80221f9c00a87e90fb2001c020802d0fa6247c0158aad0fb6032c010837905fa0b4c054809703161f7c33086d70d5a1f74034800d082a0bbc5608abf07fa10dc04c400d8022188404b80a70efe1d4c22b87270eb21ea4325800d00e600bc1948abb0dfe1c3c183830904da03b4086850706fa121c25040738022029c04b81d105e2134446d853d0bde129c3bc40698022074437e816e8057004402087db03a22ab456e81fd032a2ad441289170fba1bc43fa8029005e188447386fd04f21ebc10988a106521a141c580890c96092c18540078fb21f3404f80110f9a001c00780310a460b643ec846f0a861fa400a8add03fa06543ee82d30c421bc437c86f70fea09e435a86930f5e00ac106828b00d21a3c029871706720c1c116824b0c96114c225873a80d3052c506898701a9001e3ec87cd013e00443ed87cd0fb22b7400382390fa5001e3ec80150fce1f6c07280070de21bf40398069163901ce00887cd08de) (ReplayFast.packedGroup 5 0xe00044d1800105b213140f98007027204f40288180800300440038001000a0adc18e800302ce0de400740058fb6002c0088001000e0c443ee8621056e115c18c800300121f9c1e285690cf62a7c28f8a0f0f521ec43d987d304f21cfc3af80750ba6170c0b185990b361f7c0028417064e215432f898b021e0d7c2b340098022000c000800706221f7415b83190c2a0de42e6800903a2003419384ed06ae0d6402e810705d202bc3f789a10026104c24a86370c7208bc2f8860f07a2005a009c3e9048900360018001000e0c4415b803f045e003424c888102120d6c38a85b90cd217c430186070c0a0a941d6811311920602006c011000600041bc82170cce18142dc84130e2a02fc3cd40058fa607b403a83190ad20f140b187df082e27dc23f866d0c0e0912000c7db00221f34006800300020de402c82628003002c008800d0f9a053420d861500020bfc0038013002a0c443ee88ad114226c436986db031201ac04e82ba8003004400180070fa601d400683190f9a271c3f380e502ca0ad441185b903e2000400c800502fd0066008800702ca000c15a88230b7207c403a825700c618d41f18230802b004401887030e0a1a4c35a86b901a9000e001800b8552001a001c7db0006002c00383190022001c06389608017000c0f9800b000e00540b383110fce006409e818104ee2d1c01084211181006600a800b0fce004400382d71342182c0b3837908422a4c0748489003608bc08940158006001c3ed87cd00260c4400a4003800e000c00480470631000e008800d0c36001c001867506221f743ed80250a3e1f0c3dd87bf0e1a200c39f8817158e0c642b4822d09060462001c00b000e1f9c3e9807501ca095c0b282b50332007401d80030032091200ec0430021002e005800d003a1f6c00980cb03e6001c18887dd003e00dc3ef401f800e0fb4177841f02c600cc0688180803b00440068457001619dc00987db0f9a074417f801f0b8e250c35c824d003a193200fca9b0da9005600882ff03a21f7457f832d0dfe1c0c322870f0d26205c12489428017004433b8015001a115c00580098022001c3e981ed00ea1f9c10082a3001100560088677001a115c00a800b8026002c5044015801a1f9c00987d30fb61f34008814d0a86115c33b861b0c22001c1bc831101ca05940e487dd065a20bc23f8015108202bc208842503c2104a00ac011029a184433b861b08ae0cb441786ff0e0a1c04387875f0f7a205c197874f0865004e18c8006801b0adc003400b8ad224ca003c01106f2001c005802b001a0d1c013400d8056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443766 : (runProg 6 (evenMask 217) (s2443766,get4 s2443766 0) p2443766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h25 h32 h36 h58 h60 h92 h94 h100 h107 h122 h123 h124 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2443766 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z988,(R (R Z2169 u74 74) u122 122),(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨Z387,(R u71 Z1172 71),Z2385,Z3319⟩,⟨Z637,Z1408,Z2611,Z3575⟩,⟨(R u65 Z853 65),(R u36 Z1832 36),Z2790,Z3820⟩⟩,⟨⟨(R Z87 u74 74),(R Z1020 u92 92),(R u107 Z2256 107),(R u57 Z3112 57)⟩,⟨(R u10 Z453 10),(R u96 Z1213 96),Z2457,Z3385⟩,⟨(R u7 Z713 7),(R u96 (R u94 Z1541 94) 96),Z2654,Z3645⟩,⟨Z882,(R u37 Z1908 37),Z2813,Z3855⟩⟩,⟨⟨Z263,(R Z1073 u69 69),(R u101 Z2320 101),Z3161⟩,⟨(R u107 Z529 107),(R u121 Z1271 121),(R Z2486 u128 128),Z3449⟩,⟨(R u71 Z749 71),(R u96 Z1583 96),(R u37 Z2716 37),Z3677⟩,⟨Z909,(R u36 Z2022 36),Z2850,Z3885⟩⟩,⟨⟨(R u7 Z336 7),(R u7 Z1132 7),Z2358,Z3235⟩,⟨(R Z594 u74 74),(R Z1362 u25 25),(R Z2562 u58 58),Z3527⟩,⟨(R u96 Z800 96),(R u36 Z1724 36),Z2762,Z3763⟩,⟨Z948,(R u121 (R u107 Z2093 107) 121),Z2888,(R (R Z4150 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z994,(R u107 Z2214 107),(R u121 Z2942 121)⟩,⟨(R u1 Z398 1),Z1182,(R u107 Z2409 107),Z3324⟩,⟨(R Z649 u69 69),(R (R Z1470 u25 25) u30 30),Z2630,Z3583⟩,⟨Z865,(R u36 Z1842 36),Z2795,Z3824⟩⟩,⟨⟨(R u36 Z157 36),Z1025,(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨(R u10 Z459 10),Z1220,Z2461,Z3397⟩,⟨(R u7 Z720 7),Z1564,(R u36 Z2663 36),Z3653⟩,⟨Z891,(R u37 Z1913 37),(R Z2829 u39 39),Z3873⟩⟩,⟨⟨Z286,Z1077,Z2330,(R Z3182 u30 30)⟩,⟨(R Z540 u67 67),(R u121 Z1279 121),(R u57 Z2493 57),Z3471⟩,⟨Z762,(R u96 Z1588 96),(R u101 Z2734 101),Z3710⟩,⟨Z917,(R u36 Z2030 36),(R Z2857 u103 103),Z3890⟩⟩,⟨⟨(R u7 Z343 7),(R u7 Z1141 7),Z2366,Z3257⟩,⟨(R (R Z598 u74 74) u92 92),(R Z1367 u25 25),(R Z2566 u58 58),Z3545⟩,⟨(R u96 Z804 96),Z1731,Z2768,Z3776⟩,⟨Z958,(R u121 (R u107 Z2106 107) 121),Z2901,(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z999,(R (R u107 Z2221 107) u123 123),(R u57 Z3010 57)⟩,⟨(R Z436 u74 74),Z1194,(R u107 Z2415 107),Z3333⟩,⟨(R u10 Z657 10),(R u96 (R u94 Z1527 94) 96),(R Z2642 u123 123),Z3593⟩,⟨Z871,(R u37 Z1876 37),Z2802,Z3828⟩⟩,⟨⟨(R u36 Z161 36),(R Z1046 u5 5),(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨Z496,Z1224,Z2470,Z3430⟩,⟨Z728,Z1569,Z2680,Z3660⟩,⟨Z899,(R u101 Z1934 101),Z2834,Z3877⟩⟩,⟨⟨(R u7 Z305 7),(R Z1100 u30 30),Z2341,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u10 Z558 10),(R u10 Z1302 10),(R Z2511 u33 33),Z3501⟩,⟨Z776,Z1597,(R u101 Z2746 101),Z3733⟩,⟨Z926,Z2053,Z2869,(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z364 71),(R u7 Z1148 7),Z2370,(R (R Z3262 u123 123) u128 128)⟩,⟨Z609,Z1384,Z2583,Z3563⟩,⟨(R u1 Z823 1),(R (R Z1760 u97 97) u100 100),Z2772,Z3783⟩,⟨(R Z969 u67 67),(R Z2138 u58 58),(R Z2909 u128 128),(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1006,(R u36 Z2238 36),Z3105⟩,⟨(R u10 Z447 10),(R Z1203 u32 32),(R u107 Z2427 107),Z3372⟩,⟨(R u94 Z688 94),(R u96 (R u94 Z1537 94) 96),Z2648,Z3613⟩,⟨Z877,(R u101 Z1892 101),Z2806,Z3833⟩⟩,⟨⟨Z184,Z1062,(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨Z522,(R u96 Z1228 96),(R Z2482 u128 128),Z3443⟩,⟨(R u71 Z742 71),(R Z1578 u32 32),(R (R Z2698 u100 100) u124 124),Z3668⟩,⟨Z904,(R u101 Z1938 101),Z2841,Z3881⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1120 94),Z2346,Z3231⟩,⟨Z579,Z1341,(R u121 Z2525 121),Z3512⟩,⟨Z791,(R u96 (R u94 Z1635 94) 96),Z2755,Z3758⟩,⟨(R Z943 u3 3),Z2064,Z2883,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1163 71),Z2377,Z3272⟩,⟨Z628,(R (R Z1392 u92 92) u123 123),(R Z2591 u122 122),Z3569⟩,⟨(R u65 Z845 65),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2781,Z3792⟩,⟨Z977,(R Z2164 u122 122),(R u57 Z2920 57),Z977⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z991,(R u107 Z2201 107),(R u121 Z2939 121)⟩,⟨(R u10 (R u1 Z389 1) 10),(R u71 Z1174 71),Z2392,Z3321⟩,⟨Z638,(R (R Z1420 u32 32) u60 60),Z2615,Z3577⟩,⟨(R u65 Z854 65),(R u36 Z1839 36),Z2791,Z3821⟩⟩,⟨⟨Z141,(R Z1021 u92 92),Z2262,(R u57 Z3116 57)⟩,⟨(R u10 Z454 10),Z1215,Z2458,Z3386⟩,⟨(R u7 Z714 7),(R u96 (R u94 Z1542 94) 96),(R u36 Z2657 36),Z3647⟩,⟨Z883,(R u37 Z1910 37),Z2815,Z3861⟩⟩,⟨⟨Z264,(R Z1074 u69 69),(R u101 Z2322 101),(R Z3179 u58 58)⟩,⟨Z531,(R u121 Z1274 121),(R Z2487 u128 128),Z3458⟩,⟨(R u71 Z751 71),(R u96 Z1584 96),Z2722,Z3701⟩,⟨Z910,(R u36 Z2023 36),(R Z2853 u103 103),Z3886⟩⟩,⟨⟨(R u7 Z338 7),(R u7 Z1135 7),Z2359,Z3236⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1363 u25 25),(R Z2563 u58 58),Z3530⟩,⟨(R u96 Z801 96),(R u36 Z1725 36),Z2764,Z3773⟩,⟨Z950,(R u121 Z2096 121),Z2889,(R (R Z4155 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z995,(R (R u107 Z2217 107) u123 123),(R u121 Z2943 121)⟩,⟨(R u1 Z405 1),Z1183,Z2411,Z3325⟩,⟨Z652,(R (R Z1472 u25 25) u30 30),Z2633,Z3585⟩,⟨Z866,(R u36 Z1843 36),Z2796,Z3825⟩⟩,⟨⟨Z158,Z1028,(R u37 Z2281 37),(R u57 Z3124 57)⟩,⟨(R u10 Z460 10),Z1221,Z2462,Z3412⟩,⟨(R u7 Z722 7),Z1565,(R u36 Z2666 36),Z3654⟩,⟨Z892,Z1931,(R Z2830 u39 39),Z3874⟩⟩,⟨⟨(R Z295 u69 69),Z1080,Z2332,(R (R Z3183 u30 30) u58 58)⟩,⟨Z546,(R u121 Z1280 121),(R u57 Z2497 57),Z3477⟩,⟨Z765,(R u96 Z1589 96),(R u101 Z2736 101),Z3712⟩,⟨Z919,Z2031,(R Z2858 u103 103),Z3943⟩⟩,⟨⟨Z360,(R u7 Z1143 7),Z2367,(R (R Z3258 u123 123) u128 128)⟩,⟨Z599,Z1378,(R Z2567 u58 58),Z3546⟩,⟨Z811,(R Z1737 u33 33),Z2769,Z3778⟩,⟨Z961,(R u121 Z2109 121),(R Z2906 u128 128),(R (R Z4166 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1000,(R (R u107 Z2222 107) u123 123),(R u57 Z3012 57)⟩,⟨(R u10 Z441 10),Z1195,Z2418,Z3335⟩,⟨(R u10 Z659 10),(R u96 (R u94 Z1528 94) 96),(R Z2644 u123 123),Z3596⟩,⟨Z873,(R u37 Z1885 37),Z2803,Z3829⟩⟩,⟨⟨Z178,Z1053,(R u37 Z2294 37),(R u121 Z3138 121)⟩,⟨Z499,(R u96 Z1225 96),Z2472,Z3436⟩,⟨(R u71 Z736 71),Z1571,Z2686,Z3663⟩,⟨Z901,(R u101 Z1935 101),Z2836,Z3878⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1101 u30 30),Z2343,Z3211⟩,⟨Z563,(R (R (R Z1310 u25 25) u30 30) u58 58),(R u121 Z2516 121),Z3508⟩,⟨(R Z779 u32 32),Z1598,Z2748,Z3753⟩,⟨Z932,Z2057,Z2880,(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z365 71),(R u7 Z1149 7),Z2372,(R Z3263 u123 123)⟩,⟨Z611,(R (R Z1389 u92 92) u123 123),Z2586,Z3564⟩,⟨(R Z833 u25 25),(R (R Z1761 u97 97) u100 100),Z2773,Z3784⟩,⟨Z970,Z2144,(R Z2910 u128 128),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1017 u92 92),(R u36 Z2241 36),(R u57 Z3106 57)⟩,⟨(R u10 Z450 10),(R Z1206 u32 32),(R Z2432 u103 103),Z3375⟩,⟨(R u94 Z698 94),(R u96 (R u94 Z1538 94) 96),(R u36 Z2650 36),Z3620⟩,⟨Z878,(R u101 Z1901 101),Z2807,Z3837⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1067,(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨(R u107 Z523 107),Z1231,Z2483,Z3445⟩,⟨(R u71 Z745 71),(R u96 Z1580 96),Z2700,Z3670⟩,⟨Z905,(R u101 Z1939 101),Z2843,Z3882⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 Z1122 94),Z2348,Z3232⟩,⟨Z581,Z1346,(R u121 Z2529 121),Z3514⟩,⟨(R u96 Z794 96),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2757,Z3759⟩,⟨Z944,(R u57 Z2070 57),Z2884,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z1167 71),Z2379,Z3278⟩,⟨Z629,Z1396,(R Z2592 u122 122),Z3570⟩,⟨(R u65 Z847 65),(R u36 Z1822 36),Z2783,Z3801⟩,⟨Z979,(R (R Z2166 u74 74) u122 122),(R u57 Z2921 57),Z979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z992,(R u107 Z2203 107),(R u121 Z2940 121)⟩,⟨(R u10 (R u1 Z392 1) 10),(R u71 Z1175 71),(R (R Z2404 u39 39) u43 43),Z3322⟩,⟨(R Z646 u69 69),Z1447,Z2616,Z3578⟩,⟨Z859,(R u36 Z1840 36),Z2792,Z3822⟩⟩,⟨⟨(R u36 Z154 36),(R Z1022 u92 92),(R (R Z2275 u100 100) u124 124),(R u57 Z3117 57)⟩,⟨(R u10 Z456 10),(R u96 Z1217 96),Z2459,Z3388⟩,⟨(R u7 Z716 7),(R u94 Z1551 94),(R u36 Z2659 36),Z3651⟩,⟨Z884,(R u37 Z1911 37),Z2817,Z3866⟩⟩,⟨⟨Z267,(R Z1075 u69 69),Z2325,(R (R Z3180 u30 30) u58 58)⟩,⟨(R u107 Z535 107),(R u121 Z1276 121),Z2488,Z3467⟩,⟨Z754,(R u96 Z1585 96),(R u101 Z2729 101),Z3703⟩,⟨Z911,(R u36 Z2028 36),(R Z2855 u103 103),Z3888⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1137 7),Z2361,Z3237⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1364 u25 25),Z2564,Z3531⟩,⟨Z802,(R u36 Z1726 36),Z2766,Z3774⟩,⟨Z952,(R u121 Z2100 121),Z2897,(R (R Z4159 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z996,(R (R u107 Z2219 107) u123 123),(R u121 Z2944 121)⟩,⟨(R u65 Z427 65),Z1186,Z2412,Z3327⟩,⟨(R u10 Z653 10),(R u94 Z1475 94),Z2639,Z3589⟩,⟨Z868,(R u36 Z1844 36),Z2798,Z3826⟩⟩,⟨⟨(R u36 Z159 36),Z1032,(R u37 Z2285 37),(R u121 Z3132 121)⟩,⟨(R u10 Z462 10),(R u96 Z1222 96),Z2463,Z3424⟩,⟨(R u7 Z723 7),Z1566,Z2674,Z3656⟩,⟨Z894,(R u101 Z1932 101),(R Z2832 u39 39),Z3875⟩⟩,⟨⟨(R Z296 u69 69),Z1089,Z2335,(R (R Z3184 u30 30) u58 58)⟩,⟨(R u10 Z548 10),Z1282,(R u57 Z2499 57),Z3488⟩,⟨Z771,Z1592,(R u101 Z2740 101),Z3713⟩,⟨Z921,Z2051,Z2859,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z361 71),(R u7 Z1145 7),Z2368,(R (R Z3259 u123 123) u128 128)⟩,⟨Z602,Z1379,Z2568,Z3547⟩,⟨(R u1 Z814 1),Z1755,Z2770,Z3780⟩,⟨(R Z964 u67 67),Z2117,(R Z2907 u128 128),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1002,Z2223,(R u57 Z3014 57)⟩,⟨(R u10 Z443 10),Z1198,(R u107 Z2420 107),Z3337⟩,⟨Z661,(R u96 (R u94 Z1529 94) 96),(R Z2646 u123 123),Z3610⟩,⟨Z875,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2804,Z3830⟩⟩,⟨⟨Z179,Z1056,Z2299,(R u121 Z3142 121)⟩,⟨(R (R Z515 u3 3) u43 43),(R u96 Z1226 96),Z2474,Z3437⟩,⟨(R u71 Z739 71),Z1572,(R (R Z2694 u100 100) u124 124),Z3665⟩,⟨Z902,(R u101 Z1936 101),Z2837,Z3879⟩⟩,⟨⟨(R u71 Z320 71),(R Z1102 u30 30),Z2344,Z3228⟩,⟨Z571,(R u94 Z1319 94),(R u121 Z2519 121),Z3509⟩,⟨(R u96 Z787 96),Z1605,Z2753,Z3756⟩,⟨Z935,(R (R Z2059 u100 100) u103 103),Z2881,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z1158 71),Z2373,Z3266⟩,⟨(R Z621 u5 5),(R (R Z1390 u92 92) u123 123),(R Z2588 u122 122),Z3566⟩,⟨(R u65 Z840 65),Z1765,Z2776,Z3787⟩,⟨Z973,Z2145,(R Z2911 u128 128),Z973⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1018 u92 92),(R u107 Z2250 107),(R u57 Z3110 57)⟩,⟨(R u10 Z451 10),(R u96 Z1210 96),Z2435,Z3382⟩,⟨(R Z700 u74 74),(R u96 (R u94 Z1539 94) 96),Z2651,Z3641⟩,⟨Z879,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2808,Z3853⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R Z1070 u69 69),(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨Z525,(R u121 Z1265 121),(R Z2484 u128 128),Z3446⟩,⟨(R u71 Z746 71),(R u96 Z1581 96),(R u37 Z2703 37),Z3674⟩,⟨Z906,(R u101 Z1941 101),Z2845,Z3883⟩⟩,⟨⟨Z334,Z1125,Z2349,Z3233⟩,⟨Z590,Z1358,(R u121 Z2532 121),Z3515⟩,⟨(R u96 Z796 96),Z1712,Z2758,Z3760⟩,⟨Z945,(R u57 Z2074 57),Z2885,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z1169 71),Z2380,(R (R Z3289 u32 32) u60 60)⟩,⟨Z632,Z1397,(R Z2593 u122 122),Z3572⟩,⟨(R u65 Z849 65),(R u36 Z1825 36),Z2784,Z3809⟩,⟨Z980,(R (R Z2167 u74 74) u122 122),(R u57 Z2923 57),Z980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z993,(R u107 Z2205 107),(R u121 Z2941 121)⟩,⟨(R u10 (R u1 Z396 1) 10),Z1177,(R (R Z2408 u39 39) u43 43),Z3323⟩,⟨(R Z647 u69 69),(R (R Z1469 u25 25) u30 30),Z2619,Z3579⟩,⟨Z864,(R u36 Z1841 36),Z2793,Z3823⟩⟩,⟨⟨Z155,Z1023,Z2276,(R u57 Z3118 57)⟩,⟨(R u10 Z457 10),(R u96 Z1219 96),Z2460,Z3390⟩,⟨(R u7 Z719 7),Z1553,Z2660,Z3652⟩,⟨Z887,(R u37 Z1912 37),Z2824,Z3868⟩⟩,⟨⟨(R Z269 u5 5),Z1076,Z2329,(R (R Z3181 u30 30) u58 58)⟩,⟨(R u107 Z538 107),(R u121 Z1277 121),(R u57 Z2490 57),Z3469⟩,⟨Z758,(R u96 Z1586 96),(R u101 Z2732 101),Z3706⟩,⟨Z915,(R u36 Z2029 36),(R Z2856 u103 103),Z3889⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1139 7),Z2362,Z3253⟩,⟨(R Z597 u92 92),(R Z1365 u25 25),(R Z2565 u58 58),Z3534⟩,⟨(R u96 Z803 96),(R u36 Z1728 36),Z2767,Z3775⟩,⟨Z954,(R u121 (R u107 Z2102 107) 121),Z2898,(R (R Z4162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z997,(R (R u107 Z2220 107) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z430 65),Z1189,(R u107 Z2414 107),Z3328⟩,⟨Z654,Z1499,(R Z2641 u123 123),Z3591⟩,⟨Z869,(R u37 Z1875 37),Z2801,Z3827⟩⟩,⟨⟨(R u36 Z160 36),Z1038,(R u37 Z2287 37),(R u121 Z3136 121)⟩,⟨Z493,(R u96 Z1223 96),Z2465,Z3427⟩,⟨(R u7 Z725 7),Z1568,Z2677,Z3658⟩,⟨Z897,(R u101 Z1933 101),Z2833,Z3876⟩⟩,⟨⟨(R Z298 u69 69),(R Z1098 u30 30),Z2339,(R u94 Z3204 94)⟩,⟨(R u10 Z557 10),Z1288,(R u57 Z2503 57),Z3500⟩,⟨Z773,Z1594,(R u101 Z2742 101),Z3715⟩,⟨Z922,Z2052,Z2868,Z3964⟩⟩,⟨⟨(R u71 Z362 71),(R u7 Z1146 7),Z2369,(R (R Z3260 u123 123) u128 128)⟩,⟨Z605,Z1381,Z2580,Z3550⟩,⟨(R u1 Z817 1),Z1758,Z2771,Z3782⟩,⟨(R Z966 u67 67),(R u10 Z2124 10),Z2908,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1003,(R u36 Z2234 36),(R (R Z3024 u43 43) u60 60)⟩,⟨(R u10 Z446 10),Z1201,Z2424,Z3339⟩,⟨(R Z676 u30 30),(R u96 (R u94 Z1530 94) 96),Z2647,Z3611⟩,⟨Z876,(R u101 Z1891 101),Z2805,Z3832⟩⟩,⟨⟨Z181,Z1058,(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨Z520,Z1227,Z2476,Z3439⟩,⟨(R u71 Z740 71),(R Z1577 u32 32),(R (R Z2697 u100 100) u124 124),Z3666⟩,⟨Z903,(R u101 Z1937 101),Z2839,Z3880⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1111 94),Z2345,Z3229⟩,⟨Z577,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u121 Z2523 121),Z3510⟩,⟨(R u96 Z790 96),(R u96 (R u94 Z1634 94) 96),Z2754,Z3757⟩,⟨(R Z940 u3 3),(R (R Z2060 u100 100) u103 103),Z2882,Z4017⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1161 71),Z2374,Z3267⟩,⟨Z626,(R (R Z1391 u92 92) u123 123),(R Z2589 u122 122),Z3568⟩,⟨(R u65 Z843 65),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2780,Z3789⟩,⟨Z974,Z2154,(R u57 Z2919 57),Z974⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1019,(R u107 Z2253 107),(R u57 Z3111 57)⟩,⟨(R u10 Z452 10),Z1212,Z2456,Z3384⟩,⟨(R u7 Z710 7),(R u96 (R u94 Z1540 94) 96),(R u36 Z2653 36),Z3644⟩,⟨Z881,Z1905,Z2811,Z3854⟩⟩,⟨⟨Z261,(R Z1072 u69 69),(R u101 Z2317 101),Z3158⟩,⟨(R u107 Z526 107),(R u121 Z1270 121),(R Z2485 u128 128),Z3447⟩,⟨(R u71 Z748 71),(R u96 Z1582 96),(R u37 Z2710 37),Z3675⟩,⟨Z908,Z2011,Z2847,Z3884⟩⟩,⟨⟨(R u7 Z335 7),Z1129,Z2356,Z3234⟩,⟨(R (R Z593 u74 74) u92 92),Z1359,Z2541,Z3524⟩,⟨(R u96 Z798 96),(R u36 Z1723 36),Z2760,Z3762⟩,⟨Z947,(R (R Z2086 u33 33) u43 43),Z2886,(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨Z386,(R u71 Z1171 71),Z2382,Z3317⟩,⟨Z635,Z1402,Z2594,Z3574⟩,⟨(R u65 Z851 65),(R u36 Z1830 36),Z2786,Z3813⟩,⟨Z985,(R (R Z2168 u74 74) u122 122),(R u57 Z2926 57),Z985⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443766 ok2443766)
