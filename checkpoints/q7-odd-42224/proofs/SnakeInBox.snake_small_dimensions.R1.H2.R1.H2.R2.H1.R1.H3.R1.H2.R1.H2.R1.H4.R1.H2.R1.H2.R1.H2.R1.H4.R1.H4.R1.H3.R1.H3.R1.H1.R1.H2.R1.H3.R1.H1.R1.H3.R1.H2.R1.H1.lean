import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2479641 : Store4 := (node (node (node (node (node (lf 155653) (lf 3154468903) (lf 6510288981) (lf 140204578824383)) (node (lf 3288473609) (lf 105015642742935) (lf 8302034753247350751392) (lf 3342685)) (node (lf 101715631349911) (lf 4362584112) (lf 132506789388457) (lf 13892911144)) (node (lf 8338730055520019054755) (lf 7315497029) (lf 811091) (lf 116561655005256))) (node (node (lf 2483200005) (lf 62126769446953) (lf 119311307448473) (lf 3195139)) (node (lf 10134659219) (lf 101716973658265) (lf 1876069) (lf 1474695)) (node (lf 10805813403) (lf 11953940561512800755716) (lf 7584194637) (lf 17047060606)) (node (lf 125906229502117) (lf 1958095) (lf 1859795) (lf 131955623329876))) (node (node (lf 22541666230281) (lf 132503030800529) (lf 6510321741) (lf 3227927)) (node (lf 117108525703317) (lf 12953428125) (lf 4353900032388126785574) (lf 102264782405656)) (node (lf 12819095703) (lf 15503794375) (lf 110620845065368920025317422) (lf 109963377180726)) (node (lf 100617059360931) (lf 1728595) (lf 17114783927) (lf 100617059360931))) (node (node (lf 7379454313395251101828) (lf 12550824083) (lf 15101321435) (lf 3350935)) (node (lf 10671562903) (lf 140200686117051) (lf 7047274537) (lf 13423050824)) (node (lf 123708011454623) (lf 745551) (lf 508967238281003056) (lf 139650460008506)) (node (lf 6789194545579406164104) (lf 121510330671253) (lf 16846250171) (lf 6789194545579406164104)))) (node (node (node (lf 1106053) (lf 12819243183) (lf 6510288969) (lf 9445881521099197104318)) (node (lf 5436219409) (lf 9076653869361651925142) (lf 9445746396616225063072) (lf 3309933)) (node (lf 7969714099905612644488) (lf 17248559295) (lf 1080992019110232232) (lf 12215222326)) (node (lf 1315106069256880132) (lf 15906513101) (lf 2023669) (lf 131954818023496))) (node (node (lf 11074084997) (lf 11216124835161333678096) (lf 6241869851) (lf 3285391)) (node (lf 46730922074131) (lf 279255615845777434) (lf 130307497681093) (lf 1597575)) (node (lf 8117288054694580748428) (lf 125908377215173) (lf 130307900350637) (lf 1597620)) (node (lf 1368103) (lf 53331750363153) (lf 16443547861) (lf 131956428636256))) (node (node (lf 9740205143287027277828) (lf 3959873587) (lf 123709890977949) (lf 3277083)) (node (lf 99516339626117) (lf 35738356244535) (lf 8781695141208057757862) (lf 116558433779736)) (node (lf 35736342749209) (lf 3837319124235667931144) (lf 140203907735787) (lf 123157516910646)) (node (lf 8486285992611741450374) (lf 14698586323) (lf 2056315) (lf 8486285992611741450374))) (node (node (lf 647185) (lf 16443154581) (lf 140202833862815) (lf 3211591)) (node (lf 12282224791) (lf 140200686117039) (lf 7047258153) (lf 15033663584)) (node (lf 106113677861009) (lf 1679555) (lf 9445818464107210014896) (lf 13893107776)) (node (lf 8560118009301034123400) (lf 9002984002601856041108) (lf 999532) (lf 8560118009301034123400)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 15101272277) (lf 141304358904001)) (node (lf 14027202705) (lf 106115288719541) (lf 7181492323) (lf 3309935)) (node (lf 7969822190145161560200) (lf 1728707) (lf 7315742763) (lf 13423181896)) (node (lf 125905692565667) (lf 15906611405) (lf 2007219) (lf 15301640271))) (node (node (lf 13221666949) (lf 132504104607919) (lf 14967070875) (lf 3211535)) (node (lf 86321931657363) (lf 549471593488007194) (lf 9003074085041039229092) (lf 15033491552)) (node (lf 2080595991) (lf 125908377182341) (lf 130307497500845) (lf 14228553812)) (node (lf 56628540203047) (lf 123709085556937) (lf 1040503) (lf 131956831289446))) (node (node (lf 110511187370117) (lf 12282405043) (lf 123709890863261) (lf 3195173)) (node (lf 1237015) (lf 35738356211759) (lf 1908841) (lf 139648178307096)) (node (lf 53330676293657) (lf 119310502125765) (lf 140203773485287) (lf 13087752250)) (node (lf 468396903785332744) (lf 14698569875) (lf 1007675) (lf 468396903785332744))) (node (node (lf 1302673) (lf 34638307581975) (lf 1843297) (lf 3162443)) (node (lf 13745439023113) (lf 140200551866543) (lf 7047028777) (lf 17046929534)) (node (lf 2617548835) (lf 1925327) (lf 9445818463007429755056) (lf 131954281152576)) (node (lf 129205167038635) (lf 1108007568621060294) (lf 69827243663455) (lf 129205167038635)))) (node (node (node (lf 873787397950718084) (lf 35737416622121) (lf 15101272217) (lf 141304291655872)) (node (lf 3422724115) (lf 106115288719513) (lf 15369789603) (lf 10201653272)) (node (lf 120407060603027) (lf 46734143692805) (lf 1941613) (lf 15033794656)) (node (lf 125905692598437) (lf 909391) (lf 2023603) (lf 17046683727))) (node (node (lf 1368199) (lf 132504104607917) (lf 1810525) (lf 3326223)) (node (lf 117108525670547) (lf 12550840477) (lf 9003074085041038983332) (lf 10470227992)) (node (lf 12819112095) (lf 8412670172895966150788) (lf 62129856897071) (lf 16107602032)) (node (lf 100616656707747) (lf 123709085524113) (lf 8523800631) (lf 100616656707747))) (node (node (lf 110512261177481) (lf 12550856883) (lf 69825498701915) (lf 3309863)) (node (lf 1252030385236402194) (lf 69823350956063) (lf 57731273498665) (lf 12215091254)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 1974385) (lf 123157785346106)) (node (lf 92919941079177) (lf 396363501956268052) (lf 8255135803) (lf 92919941079177))) (node (node (lf 1433759) (lf 531454995955236886) (lf 436900847076180000) (lf 3293515)) (node (lf 396334361072549896) (lf 7084410014100092207262) (lf 132506789404873) (lf 102265856147496)) (node (lf 11208532131) (lf 1679437) (lf 974899) (lf 15302418532)) (node (lf 3288719403) (lf 1108007568620961942) (lf 572024230268092478) (lf 3288719403))))) (node (node (node (node (lf 286725) (lf 4228243495) (lf 53332287332377) (lf 9445881521099734106334)) (node (lf 5435957257) (lf 135802505322663) (lf 9445746397716005191840) (lf 3277151)) (node (lf 88520954912905) (lf 4362584096) (lf 128108474212521) (lf 123156577386536)) (node (lf 1351717) (lf 7315628109) (lf 811059) (lf 123158724870216))) (node (node (lf 4630683653) (lf 62125695639569) (lf 123709622395033) (lf 3227907)) (node (lf 10403111059) (lf 106115288604825) (lf 59930162274341) (lf 12214919222)) (node (lf 14832378013) (lf 117111747322053) (lf 7315693645) (lf 12215287862)) (node (lf 125905692565637) (lf 1712209) (lf 1859763) (lf 139652204838996))) (node (node (lf 40133852274697) (lf 132504104607889) (lf 6241820749) (lf 3277079)) (node (lf 99516071190661) (lf 12148121757) (lf 4353927054535982366758) (lf 105563317338136)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 110621361578709332567638062) (lf 12214460470)) (node (lf 127005875298467) (lf 6107603027) (lf 2023655) (lf 127005875298467))) (node (node (lf 112709673787525) (lf 12416622757) (lf 140202833862875) (lf 3178821)) (node (lf 12282175639) (lf 106115691372719) (lf 57731273269289) (lf 1278031)) (node (lf 88521223381137) (lf 876623) (lf 508967238012370992) (lf 13087801408)) (node (lf 8560118009301034123428) (lf 9003002018649834406084) (lf 16846119099) (lf 8560118009301034123428)))) (node (node (node (lf 1204357) (lf 16040468655) (lf 53332287234073) (lf 9445881518900173848766)) (node (lf 10805715081) (lf 9076626847213796245654) (lf 1859683) (lf 3342701)) (node (lf 7969822190145161576596) (lf 9445602264933327044768) (lf 1925227) (lf 12483657786)) (node (lf 99517145063587) (lf 14832738501) (lf 2056437) (lf 139651399532616))) (node (node (lf 13221568645) (lf 132503030849709) (lf 14967087323) (lf 3350935)) (node (lf 46730922074117) (lf 549473243359494186) (lf 125909316706469) (lf 1105999)) (node (lf 2214846491) (lf 117111478853765) (lf 132507057823949) (lf 13423247432)) (node (lf 56627600613411) (lf 101553310987325458780586000) (lf 16443547829) (lf 139653010145376))) (node (node (lf 92918464454789) (lf 3691405331) (lf 121510733455517) (lf 3326235)) (node (lf 117108525670533) (lf 35738356244527) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 53330676293663) (lf 3837319128084159971336) (lf 140203907735783) (lf 131953610063926)) (node (lf 8486322024707295297670) (lf 14295916691) (lf 1040507) (lf 8486322024707295297670))) (node (node (lf 647199) (lf 9002839869819446395028) (lf 17114587355) (lf 3227975)) (node (lf 6715326495144419672198) (lf 140200686117023) (lf 7584161865) (lf 15302099044)) (node (lf 123705863905425) (lf 1794253) (lf 8892402629997261095088) (lf 116561118134336)) (node (lf 8560118009301034107016) (lf 9003002017000365523092) (lf 999516) (lf 8560118009301034107016)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 14564368585) (lf 141304358772929)) (node (lf 7674638256168252833928) (lf 101717107974313) (lf 6913024035) (lf 3252619)) (node (lf 1269787) (lf 1859779) (lf 16040960235) (lf 1409103)) (node (lf 125906229436579) (lf 663631) (lf 2056439) (lf 15435874383))) (node (node (lf 13221798021) (lf 106114751766697) (lf 14698569883) (lf 3244303)) (node (lf 99516071190675) (lf 12953542829) (lf 8707908163813707907236) (lf 15301927012)) (node (lf 4228112407) (lf 8412670172896167502018) (lf 1080994218401956012) (lf 15033860192)) (node (lf 10846928735012546469922) (lf 114912724066449) (lf 974951) (lf 139653412798566))) (node (node (lf 110512261111941) (lf 12550840499) (lf 121510330736797) (lf 3309861)) (node (lf 30238247673875) (lf 35738356211743) (lf 62129454243941) (lf 11275567144)) (node (lf 53330676293649) (lf 128107132035271) (lf 140203773452463) (lf 12482895930)) (node (lf 468400752277372936) (lf 1744981) (lf 8523833435) (lf 468400752277372936))) (node (node (lf 1433745) (lf 279253416822489110) (lf 53332690051153) (lf 3195211)) (node (lf 48929945346057) (lf 140200551866527) (lf 132506789404901) (lf 11544100904)) (node (lf 2885984291) (lf 1794243) (lf 1007735) (lf 139650862661696)) (node (lf 129205167022243) (lf 999917878626533526) (lf 572024230805094494) (lf 129205167022243)))) (node (node (node (lf 1089541) (lf 62125695688745) (lf 14564270233) (lf 141303352131776)) (node (lf 5570207763) (lf 101717107875993) (lf 15772475619) (lf 1278087)) (node (lf 120409073885339) (lf 55531042086981) (lf 7584194667) (lf 15302230116)) (node (lf 99517145063557) (lf 1712335) (lf 2056419) (lf 17047347326))) (node (node (lf 1630343) (lf 132503030833297) (lf 6510321755) (lf 3227925)) (node (lf 117110136283283) (lf 12550774941) (lf 1892455) (lf 11543969816)) (node (lf 14966595743) (lf 1630279) (lf 69826572574767) (lf 17047126142)) (node (lf 127004935774371) (lf 132506252353681) (lf 7986798647) (lf 127004935774371))) (node (node (lf 110512261243017) (lf 12282388643) (lf 69825498701855) (lf 3260715)) (node (lf 100615582834835) (lf 34638576148511) (lf 7584161895) (lf 12483526714)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 62129856946257) (lf 125356808634426)) (node (lf 97318121824393) (lf 119311307530437) (lf 17114816747) (lf 97318121824393))) (node (node (lf 927837191354318982) (lf 531458844581478422) (lf 436900846807679008) (lf 3342667)) (node (lf 396334361072533512) (lf 9371810785588751483038) (lf 132506789404841) (lf 13087604776)) (node (lf 12013838499) (lf 5436448837) (lf 1007715) (lf 16107724912)) (node (lf 3288719399) (lf 1108007568218308758) (lf 572022031244836926) (lf 3288719399))))) (node (node (node (node (lf 286739) (lf 7449600047) (lf 5973385289) (lf 9445881521099734106302)) (node (lf 3288604689) (lf 7010591510958326464662) (lf 9445746397716005126304) (lf 3318163)) (node (lf 101715094446217) (lf 35738289045536) (lf 132506789159081) (lf 126455112319016)) (node (lf 55528088969251) (lf 14027432133) (lf 679987) (lf 125357748158536))) (node (node (lf 4630814725) (lf 62126769446929) (lf 1794139) (lf 3252619)) (node (lf 7748434236364146507923) (lf 864792845495992472) (lf 486445941139456068) (lf 12483354682)) (node (lf 10537312397) (lf 125907840344261) (lf 13429734148749317144652) (lf 12483723322)) (node (lf 125906229436549) (lf 53331750395977) (lf 1728691) (lf 125359358771296))) (node (node (lf 40134926016521) (lf 7084346957107568115856) (lf 12839366271999406669900) (lf 3195163)) (node (lf 117108257235077) (lf 105565599924380) (lf 9076870068535266394310) (lf 13087473688)) (node (lf 14966841503) (lf 44535120453641) (lf 110621361574202983892762670) (lf 13893025846)) (node (lf 127005875364007) (lf 5704933395) (lf 16577781943) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 12416622741) (lf 17114603743) (lf 3195205)) (node (lf 100615985488019) (lf 106115691372703) (lf 7584161893) (lf 1695900)) (node (lf 123705863938201) (lf 1486246157188972620) (lf 508966138500743216) (lf 109964048269376)) (node (lf 8560081976655523119240) (lf 8117540287063797563540) (lf 8255283293) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 11745452199) (lf 6510288921) (lf 9408965512754617893054)) (node (lf 14026940553) (lf 9076653869361651826838) (lf 6913040483) (lf 3211631)) (node (lf 7969822186296669536392) (lf 1614019) (lf 7449976939) (lf 12886310976)) (node (lf 125905424130211) (lf 15906480325) (lf 2007267) (lf 14227767375))) (node (node (lf 13221601413) (lf 106114751783081) (lf 14832853203) (lf 3227913)) (node (lf 1243006692703223812) (lf 549473243359494170) (lf 130307766132933) (lf 1695879)) (node (lf 4228128799) (lf 125907571875973) (lf 132507057823917) (lf 1474639)) (node (lf 56628003282983) (lf 101553901283135817486237712) (lf 16443416757) (lf 126459138850916))) (node (node (lf 110510650499205) (lf 3959840803) (lf 123709890928845) (lf 3178785)) (node (lf 117110136348821) (lf 35738356244511) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 35736342700049) (lf 3837319128084159954952) (lf 132507192058031) (lf 139650191573046)) (node (lf 1384489) (lf 1794259) (lf 1007723) (lf 1384489))) (node (node (lf 647215) (lf 1499191) (lf 17114587295) (lf 3260743)) (node (lf 1253401) (lf 105015911309471) (lf 7584161833) (lf 15436316774)) (node (lf 123708011454617) (lf 1925325) (lf 9445818464107209818288) (lf 123158187999296)) (node (lf 1342130966160039970) (lf 9003002018649834291348) (lf 884828) (lf 1342130966160039970)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 14564368537) (lf 141303419248833)) (node (lf 1204243) (lf 101717107974297) (lf 15504023779) (lf 3187075)) (node (lf 1270064574955216914) (lf 1613893) (lf 16846266603) (lf 1695916)) (node (lf 99517413531813) (lf 647239) (lf 2023651) (lf 16107044943))) (node (node (lf 1122439) (lf 97318390276241) (lf 16846119067) (lf 3260687)) (node (lf 117108257235091) (lf 12953542813) (lf 9003056068993060733092) (lf 16107233392)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 1957999) (lf 15302295652)) (node (lf 10847144912193109418018) (lf 132506252353741) (lf 974903) (lf 10847144912193109418018))) (node (node (lf 92919001391241) (lf 12148170915) (lf 995415378645057692) (lf 3211559)) (node (lf 30238650343447) (lf 69823350956087) (lf 7047274597) (lf 1409180)) (node (lf 10625756950164884619280) (lf 8560262142083443769540) (lf 8855513644349823500462) (lf 13893058618)) (node (lf 468400752277356552) (lf 414379549934633028) (lf 8523833403) (lf 468400752277356552))) (node (node (lf 1302663) (lf 531458844581576742) (lf 53332690051105) (lf 3244363)) (node (lf 396334361072549908) (lf 140200551833775) (lf 128108608659657) (lf 12080971816)) (node (lf 3422855203) (lf 1925315) (lf 974947) (lf 1597519)) (node (lf 15906250925) (lf 1108007568621060246) (lf 572024230805094462) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 62126769446959) (lf 123709622493385) (lf 3162371)) (node (lf 1812127763) (lf 106115288703145) (lf 15504007331) (lf 11275395112)) (node (lf 981886983952629915) (lf 55531042021381) (lf 7315742821) (lf 15436447846)) (node (lf 125906229469349) (lf 1695943) (lf 2056403) (lf 125358553464916))) (node (node (lf 1122313) (lf 106114751733905) (lf 6241869909) (lf 3277077)) (node (lf 86321931657349) (lf 12953493677) (lf 4353927054535982596166) (lf 12080840728)) (node (lf 10671579287) (lf 179225630408775) (lf 69826438324327) (lf 102266795671606)) (node (lf 100617059377319) (lf 8265082710607389065360) (lf 17114783975) (lf 100617059377319))) (node (node (lf 6198790635083801870468) (lf 12282388627) (lf 12913153249393756454942) (lf 3178801)) (node (lf 10268893331) (lf 69823216705591) (lf 62129454243881) (lf 12886179904)) (node (lf 106113677910169) (lf 647245) (lf 62129856946225) (lf 126456320278586)) (node (lf 128104984289447) (lf 117112149942421) (lf 17114816731) (lf 128104984289447))) (node (node (lf 1187857) (lf 105015642841255) (lf 436899747296051232) (lf 3178833)) (node (lf 88520954929301) (lf 1581121) (lf 128108608430249) (lf 109962437656616)) (node (lf 15235063971) (lf 7315529805) (lf 1007699) (lf 17047249022)) (node (lf 4228259887) (lf 1777753) (lf 141304358887647) (lf 4228259887))))) (node (node (node (node (lf 141839281831940) (lf 11879702695) (lf 5973385241) (lf 9445881521099733975230)) (node (lf 5436088337) (lf 9076653869361651925158) (lf 9445746397715736690848) (lf 3342687)) (node (lf 6789122479188201341064) (lf 4362469408) (lf 1080992019110461640) (lf 1474732)) (node (lf 55528088969221) (lf 14832771277) (lf 549504032302579762) (lf 126457259802696))) (node (node (lf 10000343173) (lf 11216124826914795094032) (lf 6376104027) (lf 3260675)) (node (lf 1220629) (lf 864792845361676440) (lf 468429893160960036) (lf 12886007872)) (node (lf 14832345237) (lf 112713432342661) (lf 132507057873125) (lf 12886376512)) (node (lf 8412490009117514285188) (lf 62128917192777) (lf 9224480056518695862450) (lf 126458870415456))) (node (node (lf 40134926082057) (lf 1466419) (lf 123709890978005) (lf 3244315)) (node (lf 117110136316053) (lf 1564735) (lf 9076870068535266394278) (lf 10201194520)) (node (lf 1318945) (lf 3837319128084159971396) (lf 132507192090855) (lf 116560447045686)) (node (lf 6715398561535624495238) (lf 1745107) (lf 2023607) (lf 6715398561535624495238))) (node (node (lf 385041) (lf 12148056213) (lf 15101321375) (lf 3227973)) (node (lf 12282159251) (lf 140200686117047) (lf 7047258185) (lf 14228357204)) (node (lf 123705863938193) (lf 1695949) (lf 9445818464107210014928) (lf 12885549120)) (node (lf 8560118005452542083208) (lf 9003002018649834406036) (lf 8188166236) (lf 8560118005452542083208)))) (node (node (node (lf 1597573) (lf 16040452267) (lf 5973286937) (lf 141304358904033)) (node (lf 11879587985) (lf 9076653868811560468630) (lf 7181475939) (lf 3285391)) (node (lf 7969822190145161576584) (lf 1630403) (lf 7315742819) (lf 1597612)) (node (lf 99517413499043) (lf 13758931085) (lf 2007251) (lf 15033172047))) (node (node (lf 11074183301) (lf 132503030849705) (lf 14967070931) (lf 3162383)) (node (lf 1243039678052057092) (lf 549473243359428634) (lf 9003074085041039229124) (lf 14228185172)) (node (lf 6375612447) (lf 125908377247941) (lf 132507057627309) (lf 1695924)) (node (lf 56628540153895) (lf 101553901350691461298487312) (lf 2023543) (lf 131956697071716))) (node (node (lf 92919001325701) (lf 3959840787) (lf 123709890928797) (lf 3178789)) (node (lf 117110136283269) (lf 69823350956091) (lf 9076870067985174806694) (lf 131951596797976)) (node (lf 53328528744465) (lf 114912455614661) (lf 140203907735727) (lf 105565599039546)) (node (lf 468400752277372964) (lf 1728659) (lf 1007707) (lf 468400752277372964))) (node (node (lf 1216014783430770704) (lf 30239992635415) (lf 9371954918371161129118) (lf 3342663)) (node (lf 18143619768341) (lf 140200551866551) (lf 62129453998121) (lf 16107405424)) (node (lf 123708011454609) (lf 1794255) (lf 9445818464106941382832) (lf 125357211287616)) (node (lf 129204227498147) (lf 14966907031) (lf 2089087) (lf 129204227498147)))) (node (node (node (lf 1597603) (lf 1450033) (lf 15101272265) (lf 141304291786944)) (node (lf 1543675923) (lf 106115288719529) (lf 15772459235) (lf 3219847)) (node (lf 87421711769747) (lf 55531042054213) (lf 9224444023324234498218) (lf 14228488276)) (node (lf 95119098552453) (lf 778319) (lf 2023635) (lf 16107823216))) (node (node (lf 1237127) (lf 132503030833321) (lf 9224371956933029675162) (lf 3293455)) (node (lf 99516339626131) (lf 12550840493) (lf 9003074083391570215076) (lf 17046757502)) (node (lf 10805829783) (lf 8412634141899923931268) (lf 69826572574823) (lf 15436513382)) (node (lf 96218610196643) (lf 132506252353737) (lf 8523800679) (lf 96218610196643))) (node (node (lf 110511187435657) (lf 12148170899) (lf 1826911) (lf 3227943)) (node (lf 1252017190694215698) (lf 69823350956079) (lf 57731273498697) (lf 1474716)) (node (lf 10625756967207516225552) (lf 8560262138234951729288) (lf 9372022478413690945710) (lf 116560715481146)) (node (lf 97318121824421) (lf 414379549934632980) (lf 8255266875) (lf 97318121824421))) (node (node (lf 1433735) (lf 531458844581576726) (lf 436900847076180048) (lf 3260747)) (node (lf 396330512580509704) (lf 140200551833759) (lf 128108608659625) (lf 100066832859176)) (node (lf 2886000675) (lf 1053962173398220994) (lf 974931) (lf 14228676692)) (node (lf 8707655931444491223180) (lf 1108004269683425430) (lf 572024230804963390) (lf 8707655931444491223180)))) (node (node (node (lf 2483101701) (lf 35737416572945) (lf 123709622493337) (lf 3187075)) (node (lf 3422740499) (lf 106115288703129) (lf 15772442787) (lf 1409159)) (node (lf 981886983952621714) (lf 11953868503918762827780) (lf 7584194661) (lf 16107536496)) (node (lf 99517413499013) (lf 1827023) (lf 2056371) (lf 126458065109076))) (node (node (lf 22541666164741) (lf 132504104607913) (lf 6510321749) (lf 3211543)) (node (lf 99516339658901) (lf 12953493661) (lf 4353927054535982596134) (lf 100065759117336)) (node (lf 12819095707) (lf 179227241070663) (lf 69826438291503) (lf 13087719478)) (node (lf 127005875314855) (lf 8855378520966094717072) (lf 2089207) (lf 127005875314855))) (node (node (lf 7379382255801213173892) (lf 12550824099) (lf 12913288357382577569822) (lf 3277119)) (node (lf 100615985504407) (lf 96114251522628260181950494) (lf 7047274569) (lf 1597596)) (node (lf 123705863954585) (lf 876621) (lf 508967238281003088) (lf 131953878499386)) (node (lf 128104447385737) (lf 119311307415701) (lf 17114816699) (lf 128104447385737))) (node (node (lf 2214731785) (lf 100617327796375) (lf 9445746397716005191888) (lf 3277149)) (node (lf 88520954929289) (lf 35738356162593) (lf 132506789388489) (lf 11274936360)) (node (lf 11476983971) (lf 6241755205) (lf 1007667) (lf 13422420040)) (node (lf 7449485359) (lf 53332287332425) (lf 140204578824415) (lf 7449485359))))))
set_option maxRecDepth 524288 in
private def p2479641 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6236fc73f00311a5e3b180188d2b1ca400c46938dbe0062347c77900311a163be80188cf31bec00c466b8e1e0062330c77500310dce1b98018861f0c3c00c4311862200621b4c36900310c36186801886270c4c00c464b8cc2192a1b2c68506c901be342806e800f1a3c00346578d26195a320c6930c8118ee349863a8ccb1a4c33546378d2e2092310c6970c4118ce34b86648c5f1a5431743658cf20d92037c63700dd18be317806e8c4f18cc03740078c4e001a216c29b08590bae30982ea8a830e642a047b78b761eda3a8c7550ea11f36124882c8a8b016c3f345438732150a1d6c3930759117e1cc854488bb0e5c22f43bf872e11721d5c39307550ebe1c983ae877b16ac3e643a185de22b2105c3a104150e7e2d4883882770e7c09d4335861a0cd2030c03500c1017601a805c87370e6c1df420d87360ef2075c03701d505fe106817e839300e40e44555874215520e3c039038d072e01c81ca88df0e7c2374333861a0cca19bc30d066d155e1d0855686870c3c1a1405f806a017a459c5371163123425f486390c617aa457c5c30682131231ac63500dd22b62e085df0c1922ae1e285868c43188400348a988ae21da453c04b03c1229629b85f4914706bc0e848a188ae183244fc43f0bcd082618b8346811f023c104489d887e17aa44dc0e7051108ee11d822b00f5226608a82b08c8f10fc4034623822a001c31186468ce7115c2fb454186ca150433986970d19225e403870a912b171c0748288912700dc01c86b70b820a3a448c0e307e51a963aa86a4911f10e4403488d8a921812445c387072215b2444c52d0965221e308854b0ad11d3e037862f0d2a193215ac52d033212ca159c74f05660ad436a48858aa2181215ac43905690ace21c82c105660fe640386da87e70fcc2cb83f88ca31a5c32847db8b860d041fc46358d1e18d23a6c5b10e990ad640382b50e150ce618683388ea31d443ed86da903716fc23284171036181a441c34107e1220628f85ec8e9f10e4403874f0e1a0aec36e480f81ba0fd23dec43910f510b6144828701be203a215c42d08560fc23d9c5b10f651e1e29a87de85c70b94171807a8e0b152c2de861309e61254263887100720c3c1ce82eb076a1ef237ec6fd09e2137c38246fd8f0e1bf23fbc23d0fed21fe17a82f700f5182e071810e8c13182c2c9860890fb17ac25cc57d07a912ce25c858d096515961d3856490f7172c2f54879892a21c2352c6a500f521de2e585f68c3b1a5430e80068ccf1a4c33348758a3e21ca316c6930c5921ce21f85ec90e316f42a584c48ff30a5c3fc410387ee0fe41e6846e80bf022c013810300bd21be1e383ea8cf719ec1b2486d88260f9a435c3a906951fee145828904221fea434c6f105861c821f6c5ad04d616941f443e587ca163c1f64867862e0f62432c43f07ad218e2be83d68f8f035406987c690ab0c5c42a4861874e0d3242fc3150a3212da318c63100dd217624684bc90b706bc12482c90b6a09d242cc4f30961215e073828a8e9b16d43a646758cea0d9242ac48d094904f607183f68147028c09e485381c60a22428c04701f51ece2d987b2909f038c14d8288909b13dc25840ff81fe0782425c1b9050d19fe19784b68cef19fc314c3650c5219da424c59d0b160c8c20983e2827b04f408f4847808e103c07b484581c60a2a421c4950b860d0427a84ca8f9f16ec3e7484189ee078a41fc169047a0a8c185483d8a3e17a209dc13b011e01ea41dc32f07c520e624a832909ea12d23dec54b0b7a1ef4232860285d7152c2de856f04620bac234860a906f11841e683f0906b037c03d4833828e0c0a418c4390bd508be117807a8ce3149c24b84ae848703141f44231848608c403d420b811e082c03d461f8c3e19c41b2482f81c60d041fb45fb8b9617a22fcc5fb0ae617e2416c5b905ba09da415c329095d20a62e38288904f126425848258ce60d92411c24905920ab2410c19d04d50bc617882f300f5207e23285bf0c0d207616e8772903716741fa481985de0a2240bc5a107cd205616186ba90270ba4175807a902307a40bc81ea901f06f403d480d892a12ba405c5c105ee0a22336c68f0cd920261a085c307ed201e2e885ea900b16a419484b4836f06dc0f248038372096c145480185ce170430247ff891a135425347f9837a1fe417187fd8b320a32104c2090ff704e403d47f985c60a123fbc22d00f51fd61e483e68fe70ca425b47f18682132a322c6970c891dc63f88233046e1dc23f8c70d047e1c7a3f7c421016a04323f6c1950e351dde3bb80188fd70f2c05247e98ea21a9400c465b8c921a3c32d47e78a060a840ce81e68fcb01bc1b286310d2e19ca1edc5a107b612d23f1c44f07cd1f861e383f68fbf115c2f947dd835e12fa3edc45108920dda3ecc3c707e11f5e28c85e88fab02d41e583e68f0f13843c347d38b7612fc2c182788fa3146421c85ec8c7319bc315c06f0c5618e20bfc17f03951f3e0d782748f9b14b40d084b08f7316ec3dc47cb82a20c0a3e4c3bb09091f1e003806f0c421a5c3184625800e188e31286228f8b0f341fd47c380e201cc17c47c1800e0d9431186930ce91efe2e885e8844f01bc113862f0d2a19723dec5db0bba0dda3ddc16702b601ea1bac37500311ee60d784bf0b0609d23dbc1b10a7212fa3dac32907c5) (q (ReplayFast.packedGroup 6 0xaac1568511022a192c33d42eb887a17aa122c0e7079e2022064c0c909a213a427084ed048a1d6c3ae875f0e4a12541de870a848b032412287310ba213b427084f109d2134439c86470e6a1a6c17584d10b620c1426886fb0d6e1844469469b89d2138427684d109e21ce432387350ba217a42f5872d0e561ccc3938383087a1a6c34442eb8bd21a84397872b0e6e1ccc28c83b70c2a159c24282eb0a6a115c2f9873a8d6f1c1437e469b8a1a23ac39d87ad11a50c1635b87aa8563163c2574245819213b427084e909a21b3406484ed09c213a426886cb0ba2032427684e109e213a42688647048a0afc37486ef0dd61a6c37286e10dda18541db88c505d617a422b86b70de214642f985350acd091606484d109c213b432385d10e3e0ac418286cf0bd217ac1c1843d04891b3e38f830510f11ade2d785b10f661d3435b879b0f1612541db841710860d040e184c506b220dc1aa854700560c341928014860b0b0c1de84950dd90ac627484f109c213b438f86470ba21dbc40a85e90bd61bac28c8383087a0b0c15883048d9b1e743d0879f092a0ef438b46cb8d961b343678495077a1aea3b9c2c70c11091628c85d109e2134412283050eca1dcc3b683b7118a16c43c3856691f314d42f943058ba223cc41c866311b20c1439042458a32138427884e909a20ac438c871d0b7a12542a584c70ace15a41dd8207048923b61a0878290f323b4386481591da1dba3d6c60f0df71e0c3d3834110f10ac626887850f5a1bec1db854b0acd03de24a83bc8193032439289070193032435e80c911f61cc42e888f90bd617a43968727087e10f422188f31072198c07b40c981922052095c2cd02560c0a064c2b111b502de06480b70d250ac615e82b09157093c45548cb8312074245ac1a1096d04ae09582ac8a8307fc2a0448f891e129216dc24901aa0b6a158c5d1056217aa44cc5490bb6180a324c399072a122c24a88cb0f2518961a3877e860b143447542b18f7e239c221843d087e0c142e888f31072198c15882c30dc603de07b87e48563110c21e843f0ba21c4c46c80f78c4e18d428785110a3a192407b80a90156189408a824d056103de20380f70c4e18d4324889907b2161c126824f0c4a045401f88b5055e0bfc07d48998b0a0f1444c4305860a239a469c46511a509c613881d2920f1c2c16186da920b086416b830092070afc35c4901887e21ea47fc6bd102b205435c48fd8a1a1f9247dc70705821b5a47cc3050e4d23de16788768d1314941b2868891eb0b0c38648ef810a03ea476c5d1107217a42f5843f070610f4476866311de1f94479c21f11e3053418348ef87321e3c3ca88eb0c1e1e62476c5d10a1a23ac45d871f0c1e21a238fc6ef05861c7a45dc6e90e7f0b0c38c40f7880e22ec2bc85770b6a16cc15583d9059a18bc07b873f0cfa011c1d7834a91d716c416785f491d3103c3c046778cee111215ec2bf057a1b52473c70d05861b72472c0470695238e22188e18a42179a46fc393072e11da46ec3930732157a46dc6e705861c5a182c2210ba20c14183814d107217a42f585210a3610f433387e491b31c4c3f248d78f221f9246ac2c70605234e20b848291a30f342d348cf859e0c0a32ec225060d08a632e82288bb3053431345d7893212da1bfc57d0bae17641bf867a82e307540b881d2919b06d40e948cb8b6612f216dc2db04ed232618a84b6918f0ed424247978f2e005c0078015003123161db84849187054418348bb808222ea460c2cf117f0884180401f839e007c0e948bd808e074245dc14d01f5199e1c983990ac50c16166814906090c863338320916f054445b48b986220c4c2d348b787260e5c23d48b5807e00940ea437f87ae0dfc1ec463f813a036431f8645022922b60a888a584420c1a331c149059a0c0a07bc62f0c6a198c3218321000200fc06c80f690730864165830082af1d3c0ab470187320e5c2f9466b8e0219aa412c2cf0bed19ae0078017002a19aa3bdc2cf10491da629b85b70be5196e3b4865a8ec7003c3b143ad875a187c33e47458e5e1dea34fc745002e003c00a869e905b08440e448258baa1ed240bc317094d1f9e19d83468f6b16dc452417d82fa169a3bac00f0ee9116e22c845b0fc9053e020814f01f51df602384ef03a91dee00b8015001e1a5232dc017002a003c34b41ed822a196c0f645fd87e60fdc2fe85a109891de61f983f500760f341e7801706211dde19d83f2860b08841824775802e00543f44763802e0054347473f872a18e419f4729896a12c41c683348e1f16e413a47038b7a154426246fb8f4a13a438146df8b1616741f3410583ca04140f14687843a146c3f243bf8b9621dc18183010bd604bc21383bf010a18ac34346d18b1a205a362c5e3086d1ad6368840f0f151ace1f983f50b860d0a357c5a9092e169a356c5a90f69012e02580928d5716a425b46a98b1616741f444cd8b2216941f544c98992165426646a7861a0faa00cc6b500311a6634c86c48d3f1a8c36f46978d4e1a5a34ac6a10d291a4e35787768d1f1a6c34946858d661a3a33cc6b70d0919ae34e86788cc31a7c33543778d5a0dda1cec6ab0cc10c3e01d830e82ff00e40bf4343873a0d0a19fc395067d0cf61ca833c86ef1aa41bb4017802e0dda007c00f06ed005600a837680331dec00c46c58d8a) (ReplayFast.packedGroup 6 0x25ce2ee846b0c0511e627b841b0682016c421847906ae06ec06e8972931b058c03d4685801e005400b868490ff003c43f498b8ae622724c4c5dd065d225603d87fb1129261e49f87fb0859260e49f87fb050e0a240e280df00f5015e02b8982930b015c03d498382c604424c0c22109dd23a60278339021a023c01781e08a8314342a0463f880e23a2098c1310c7d24ee2d181bf099624ec3fe497f8bb61aba1a8c3e706a20faa4bec2c70f951e163c287af09ce1e223c2c4eb09ca1e124bdc1bd00f51ff612e87fc92f30f3421b4977882e121a197c331065e0ddc4bac015002e0c320e3c6110682152c27c81c692a3152c489481984b22062441c417110521c627c8870926f00dc01c8284925312540cc84b488bb11f4213845c86cf0f1c4ba405986ce01623fbc3670fed1c3e1b3870e851b0d9c146487f86ce24a2409c36712a11eb61b387ac8df70d9c37d422f86ce08ba007c367001d00561b380148ef30d9c3bc401786ce005a171c36705c5023e1b3808e8ff70d9c43f42f186ce0bc23ddc367102510b61b3842c84770d9c11d43b386ce1fea081c367020508c61b3823080f70d9c03d435b86ce1eea193c4950a5a20aa029c053064e24da026c04d064e0ecc1ad41e987c600c41f34091811a02440f4497588261ab208dc449079a046a4b9c32d061925c619483e492df0964145496d85920c02427c5c704b2213a32ec1530cb90fb620a83ec92bb14844ae496b8a4217b24b4c3c7018e0fa24b3c193034a0f2c188491b84a20a5413548538af612fa397c5c710a50d9e1b3872e8e2b054c3154371887e0dbe18b887c86cf0dbc1b883670dca0b0c38a4273835e09ca2bcc5190bf50fb606383ec8ab714040ce891a8497092c069827884f709242ad427384f615e413945758b0615d413a486b8e72088437a467f832214c433f470f8a5214c400b45d3808a21aa2adc2dd0e1d11662e984590be6156c23b4965866213321c4c56f071215a24b1c34307f522362ed888c901f0f3c40749618c6a190c06c495f8a46257622085ec9003172c49385fb0bd6148c21d87e485d3011c07c41c78b7a1324262859b093a200417481c68e9f1d3c0aa46c58a6212da08dc11b0d890ac62d082b08d9720ac19484210d95102e021840a905f171c4174181893e0602343c5df0bb617742fe445b844a1a1a205c40b10d50a5e1cb845a80b30a5c02c49358b5a24d223cc5bd08f10fb62d483ec92971b8c3f247fb927e1fea417c41b105d245e27a8916846b173c1754197846a065a42ac4d710a924f62e0893c922716fc489413d8b8e04f242cc49510b1060612f81808ec7171c3b1491d8b8e252a3bac4f912391d5615e88fa816f033405b470389361c0a2fec7550ee9094e12985fc868700ec1a14817891a135c40b49538186229e0cd826a8fe3023402e459586520fa2217c145085e11ba11ec5950b1212c20cbc197114d016627e85c5037e0d0402c84cb047a08b44a94059837e13f402c87f092b7096c12e869480b3168c2ca81bf09fa01624acc503095d255e06580b90d29255618a834692a7168c4a8c2e3112a01ea4a7c5a507e1253624e81bb098d252e1e780e707f5252649388ea87530ea41a649478b9617ca4a2c449086d250e1e589410b4a09aa4a0c18b03360c4249fc03700720a2a49ec1bd05ea0a1a49dc1e3005207a2425c25b109524ce0df828a80b324cc14381e900b20b8a49cc5b705ae14fc2fa493786820d5a49ac3e707c602ec1864933806a00e40f4493180b607aa495c151125524be060842107c924b623185dd0c0d215e12d81c305150ce60858027021d003600681c8805700ac19c47fd84b60c3a3b1c25d10ad1b963728762850b1ff4142492b808e102c07d486590ca15f444e48d18bba16fc46847c586e60c3c01b85bf0f8924a61bb8015002e0c4418784650b7e0fec1f8841901d5249e2e6851d0bd10a36151823d045a0b8c03d80df0519249607185c7082a1f82174c5bd05d11bee2e286fa8aa7147c2fd42e98aa60ba43024923818a1fa2490c111026e043248fc1ff03f612fa07bc4f301ed24762a3849b115d246e11f829d03c524662a3849b098d245e24a88430d3622ba48ac14701e922ce45985e8922711943078602905716a44154911835e130a487c2370ad117f612a82570fd111e61a085fc8807100c21f84788fc703343f140ab815202ac310490d887a1f92138c27101f10dee1bd87e49217165c1f449098876173c2f548eb8bd617a41c1843b0ce9234e18083070eba0b440a987e4918b087c0a98306916715ec252487985ae0b643f24837862a0faa41ac51b10691a1e10e86870fca20d62e685e8902b06a4261480987ea0a2c108814505f5134e26988b28f670e9c23d414387ee0fc40a180a101d51eb61f983f7020616940a288948f570f1c1f1479f81a20fca3cdc49b0b4d13be1d384ef0ac51e1e1c584b28efb08843be43ed84d60fb412b82550f0d1e2e06884570d651e1e198830c8ebb0b4c3adc14b060509063108669067908be120822e8c7312fc25e81ad0c720cf23a6c13701d51c161f183e700620cda37dc29905c60a1c14481c5106907ce1288295051506060f981808d9f096c12e830c8d9b16a419484b50d9716342d083e88d6f06bc0e945b985aa16e42fb469b8426071a288c1a111110ef624c83bc860b))) (q (q (ReplayFast.packedGroup 6 0xb5c16c842d10f610f4043871d920e1c92043c5cb11c61c0422d8086885b26d4391408784b2172c38089a508e2021c183874f00fa195414d8937085a171439b82b70e3919564b386bc810f2694238853709b60c1c043856282e305c44df4117822e17da26ec2cf138105c60da817104420c0416c82d70b96238c07683d3114a21ec41a88f3028e10e421e80c912960aec46c417182e206d640486f482e3172c26e89a5044213b4380830108e20b6416b82d50b96238c110830710f620d421e807f03a605c40da86370ca913764de89c30942172c26e87950e721bbc2f4890d0a1a17d415c82cf0ebd24362e585e910f60e0c21e868889bb172c26e86f50f6a0b3c4d944dd8a6e172c26e82210e021ed416b82d911c6158428d88f3121a21ea4e1c9bf13861bd437982b70ef61be24e1c5370b96269423884dd04421c043da89390ac60b64043830693831d7c15c86ee9287110c4a148458b8e21124dec5cb137e26f42f4851f135526fe38f8738937b20f439a49bb8a6214a43a249a38292268a4dcc12f0e9d17660a485d8919b05c446649b78aba0c024c2c04703a5045e4828303025e2612072c0e5022e02924dac70905861b624d0c0b1134122a637682c30e3900e612884190b8e038c0458039100622a201cc2510832171c071808b027a00e440180c301660c424d6c343112126ae37582c30e3526a6369819b0d1d269648086b09347053431848278326209a4cfc02d06692676296857092df0f3c07383f492cf1aec15b86c0929f14742f349438a46179a490c203097d239e1e183c50229233e24b84b0801b003403b48b18e420aec378485d86520e7c4b383e89003095c059826a8f5b16b44a14057817e015c490807a8f3f135442e478b811211f211ec399072e17e20e0c19904790036358800d03821b7217dc78b0bed070600681c105f603041e3879f0e4d00360e082fb001a1eb41e38723018e1e7e2d6879e8f5b172c16a887b135616e23cfc7bd07cd01d629b80748edb06bc27084c30fa60cec3cf4769835e22c23a3c01f00911ba62cc894e85f710543a382fb0dd11c560a587148e8f268c17dc41505f51cfe01683368d6322ec39942fb83821cfc39941c1838226b400682d505f51a6e26584c502f21a6a043c0870e9d0bee480874685db0b3c39e82b70e1100360068869001a1cea03bc8690e7501d625f857b0ed10036006876d05da01d4358807680eb0bb4006876d0dd2171c03a42ed801a0a6c3b682fb001a0a6c3b685c701c60bb43d6807510060d0c02d89a30fdf1fbc062830e85f7171401c8077837e171414d80e30f5a1d8c4ca880311d20c3a03ac29b05da02c414d80e305da1eb440180bd061d00e601b803900ea01dc49b896f05f51eb607187ac801b003445d8733001b00344738800915302cc061830e9003003439341c192021daa006c1c1001a1db440080b3017e030c14a86ed0b8a038c3d68857061d20060e08901119d07060e0880110131b4c16186f29003070437a442f885e1be20e0c76d0382094414a808a838307043b685c701c6240439883c707ea115c47b8724838307042e9c2b913490706006876d02b21bb437185c501c62404373899d120a21ec3f083c708720cec1a083e70dc216a420484f10ba62004375400d8eda00340e08733017e1ba20e0c4bb05da0a54399400d838200344cf872685db171c07187ad011604344d483428383070417688a90eda003406285c701c60f1c0308809051120b619484ff06a90bb600689010e6202fc4d141c191521db412c84bb0b8e038c3d6896f051220b41a181c1058e0bb401a8833021d0036454876d001a0944045400d89761db436b85c701c600343d6808b021a26a602887fc8117171c071810d0216022c1d948a991520a5439346cb89fe1b2a467c9a90e6122a64678901052a1db43988725059e171c07183c711520fd2467c901052a1cc446789a981821b5a467c0e3052a1bd427089010e6209643b684bb0b8e1f841e3833b06860fd422b8877058e0a3c0d484c1091a1cd42cac5a90b2910be4d486d282b30aec3834103919e1c92030c5a50ffa04f2006c0e30b8e0d0c09e810307e6169403c807102b210bc084828f001a01824d7c0bf0de1267e05f86dc931b013c05e8163020e056403d46a786221a9a0b1c05502c6041a4bdc159131919ce49b897b050915f61e0857d0ce60fea2f8c57b0be212fa4cdc009009e041c0a3816302b201ec0de88d505091db63b6886913351db64d7899f135e24043b649af935e22ec4cd49b38df226c615c86d2935f266c14a82510b8e038c14482c7135b21ec43b89ab88ea0c0a416c25912de20b4144498586020c0c10f874e80ff01fc3a74035806a26124d4c2bb0de5269e05980c30d2d269615b86d4934724043734991932209aa4d0c0bd0d29267e20a876a9337266c399499d85b21d6a4cdc99b082a1cc2417c0c1105d266e480873a933311bc1fd48578b8a215a4c8c0710272041c0148060905f02c405e869288db20fc4c88606809b106c02642458bb6177400b404d81c60d04417824509ea210c3ed8703079a00e40e281c308da0c4403d804d001d090e2d48242932f14a43554995853606fc14242438662090a405c0df1015264e0df828c910b176c442499188da01ea0d1c33103461aaa4c7c16902ba01ea487c4fb121d) (ReplayFast.packedGroup 6 0x12c33540d385b61b6406982df8e9e1b6a16dc2b905860b6a047c60f011d0b6e38580d30e11023e23282db05be17242ee85db0c020bac351869f0fae023a175c08901a61a1c41982d285bf0b6c23282fd06ee244c06985490a9e1a8c17c835b027e0b4c1bd869e85b7207c4d280d3134100ee12882ea806f170416d8011006e0024009803b0f8a0fec2ce883305bd0dfe12885c105b60bae49f82930d390b6e17a85c10ff60d6c3e4843908920b7c2e485ea8403126446441318ba2022415682eb026107b61818301029208920bbc08907ad034e2e88089049216d413b827505b60ab4155837f046a034c100817706c607b21ebc3010cc608921bfc2490b6a101c044827704ea0b6c181830101a603bc0fd814d134618ac322837f055a0454473842907ad023e16983b5011e15b21bdc3cd12890de6044830286ef022417e875305d21d641818301028e0524112875f0c1e244c1bb881f042a04fc3e186a486ef16fc23286030db61524169875112f217f2174c0890f950b7e301854901d20b4e22888c6845f152443f42258e0208d422d4159854e0a2209ac535114103a61bb801512a502260ff80e90e7603a40ac87330c8e03a40ac87330e5a0224136813482b303a439682c702b2177c39282cb059a1b5c11286290e7108962ee85db133e1d120acc0e9044a1ce4396822f060e08d441a87010c6e268c07486d705960564392422f81d21ce40fe822f059a0ada117c0e90e5a18a2112c2c70805022607482250e460b44169872d01121cca112c0e90e4603a416382c905a20b4c39687250c52177c201873881d325ac07482250b92167c2e982c7045e1cf416582cd05be0f4c07685eb08720ba4064814711490ba637f862885bf07fc4498293127a20d43808235112a01f43a4422f81d208bc16582cd05921d0c314422f81d2174c32f40e981d223c4074822f04da174c3a982de845f08942e9837b0b9222743ac40e98bfe1c7c11282c70ba6241c16582cd00c7183c2cf81ff1126101c2ed85dd0b921194304854f0a96206c0b8807d0776012c03184070c1e1194304854b1036034429a85c906f2267c37186d30dda16cc27085e9046a17ac4a584390a1e121431c814705d1012e30784650c12153c2a5881b02e20eec07380e90bb617742e485930526212c117804b00c71b944188962809707341dd860f08ca18242a5881b01a2162c2cf899f06d226a4031826b0096029c48a45ff8ba617fc3af82c90e9517fe11285db0bba17242e982c70c1e2684164869f0d460ed436c85e91306146423485ff0e1208ec2b649a58bb6177434f899f0db1268634386db133f183c23286091306152c01b881a93070ed422889638c1212142a7835a903711942c9859d1036258a112c22512d707fc4344225858e1cf416582cd044a23c62e885eb087e22ea112c403044a053438f8235106a1c043a44225860e100c2e882350bd617a4221871f044a146c3a4c94b05862362201c60f103d0b7e3ac813582a2230c0fe82df026a100a16fc43f080e07fc16f473d8ba6241a1bdc2c90c8e1d22044c151087e101c23e88c3046a17ac43e80890b9a0dea32fc7530e7a0b4416986298e0208d441a845b11e21f9216fc2df0c52197a47ec235124e1f9422185230bd918a611a85eb0bda21f42e683810c511c06221896a83ff16c40ff874f059e1c943a7898283ff0c0c0a48301010a08f42e5887b0bf617d421e844303fe23f21c7c9270e3508f62e5870080730e3c4cf400d807208f400646c986821cda11ec4710b9616c411e88770bea0c040ff88e8885b0ae435c400d8b6217bc17e800d134a1b2201cc03905db0b3c15bc42d0e4900e616a82ed059e00e43ab82b70e2d264e12882950e5d00a62218688804f0ca41ab8355011a017401480270d9912762d0849d126915062fd887b0706109c2a049918c5e19f41d747cd8a5612ba2f1c5e30b4d0e6e046839a85f7175417d87cc926b07a449a498d866203141f2498780660c3237cc3c9065e0f9406283110cfe005a32ac0cf01761a6216cc3830609045e06181a504d500e632a8987022e0bf44d285ef007216c437f86f9059e0b624c3c655022e0bf42f789a5007226c208bc5cb0b62269423887010ba6045c4c1c2cf120d25ce15c86d48cab1b1c2d882d9059e1952147c5c5037e0a3a499c2930b8a24ca414c293105125be20b834292a7003c00b88b8810f16c4043493b8b62156404348e986060c0404289b88edb16ec3b644d98b761362432c5c1127519fe2d4867e8afb1004432414182822642236c5bf08d915de2bb857c80730a5401c40758b6e01d242ec5a910b91da600488e886e30ffc1b840c9839a03222f8c009131915ce2b985f089b313643b4493b8536261a49bc5c5132524a62e2898289fb166449d405389fa014a072c25d01c92436150895287b716a41ed488589ee24a2193c4f3064d19fe24c867e904f02fc4d048198b8e25ba39fc5ab104d1c762df89728ac3170440c44dd8b7a22121dfc38f0e7d0eae27681d286fb15842b1837d075505c601b80e900f5021e0438739010e1e540b882d98b9617d44d28471060207fc1df417189ba021e0b882cf0e3a021c21685cb11c61c0416c82d710f610f415b883511b2116c4784087810e05c23a7c5d3085b056436b41718b9617d44db85e8810f05c416382cf05aa)) (q (ReplayFast.packedGroup 6 0xdd41b483730d0e094c2df8952835700a434981ab0b5a1a520d5c695001200a4349887b087202dc353413d8b8e04f40718419133100ee01d81aa82eb05d40d54121824206aa091c1230355127624e81aa851f0a3c0d544dd929a06aa267c9330355132e42e81aa897712ec4d644c990ae06aa263c9370355131649481aa88f311e40d5404d809a06aa255c4fd0355126e48781aa892b26540d5448589ba06aa22dc80d0355071e0e381aa885322140d5405380a606aa201c7db03550c9e19381aa80b301640d540f781ee06aa1fbc8af03550f7648b81aa87af1dd40d543af923206aa1d0c85903550e7e37d81aa871f221c0d5437f8e0606aa1bdc4bb0df90de61cf81aa86ef21040d5435b908606aa0e2c1c5035506ee0dd81aa8387070c0d54341868206aa1a1c54d03550cfe2a881aa8647151c0d541bf837e06aa18cc5bd03550bee2e181aa85f313ec0d542eb89ee06aa174c5c503550b7627a81aa85b713e40d5417f897605fa0e4c4bb03910b6625d8554839712ec0e542d3899e06aa15cc4c903550abe26381aa8557132c0d542a9898a06aa145c54b035509de24d81aa84c712540d5424f8976155a117c4bb0a0d089625d8342844713cc0d5421d897614220ffc047114507e60d08497132d02de05b868e8027147c2af4011887e1a4a004c01300220024350868f0586198203fc07f060d07b602d80e303da1fe44c741ed8836182a0ebc3c7082a0f9a0d5c8a90e6d069e2e7843b0bcd066e068884680970f241ee804a813b174416482490b6a09dc156812b0bd217ac04e842905b1062e014800c82fb149c295800e82f71c3c2eb404b8b5216841e5804b062101fe18081cf03aa04b4101807e824316f4090417791ea1c9a0bac4951099043602d84150536171c071892510061fbc08640fd879e03741fb40d784f209d409980d6814303f4050874c82e70cac1918974829b088c0e9414985ba0bea098c4e3130903d62e6894e81b30b3c064c5cb0b6221dc2fa83010bf615742a040a384a20a4c410409b8a02267204cc0f501f20074057809b0132161a01dc5bd0d3500ce06685ad029a21bc2e08251019224fc06685ad04d6053401981930956261c1e581748067033412885ad019209ac01982c30b8224fc0a6803b0146069c3d6886c81470c8c2e08251019203342d6826b078e052201dc0cd04a216b4064826b00660b0c15c85c1127e053415f83bf066e0dac1c280a30076069c06c82f506b625ec0b940c9829a170412880cd0b5a03240988499078e05d61f5897f1312169a098c0c9058604c400880090cc104c60a685c104a203342d683c707d625fc198830d065e046409840c981920a5414982bf05720b0c0b9c70d0de6225c1c786bb0e321c2c33188f3088210ec41c88d882e3094414988a6829b10e415c82c3112d0526122817c82470e7c0c981a5061d04862ed879a807703342e082510b5a0734149803b04d60484091819b03161a9c098c0e70fd5028e2e082510252028c161826305120a2c49f87fb02f2069c0eb81d90125046e2e882ab02560c040fc822681b305e40bd828681a70944148828681930f1c20885ad0fc502ae29488ce8153097444d409f8a0a06641948888811f0cbc3e640898cea173c475406389322344387404b8e1e12da01bc1951282004400480130cc100a601481ff0e7625ac014c029011e00a40318037019100a6055802905d21ea43c7809e805300a405585ab08ca046c04480d301521e1406c883d0a3e15ec252831700950366203879501b21e22069c7b10f26027a044c08909aa0de40a48301046a034c28f870111ba116a069c79501a5046e3d78791013d02ae01485ab0b1a1564055840705d21e3c3d280d30f4e03643c188ed10e103661748089062e139c11a887d08860c0c493814d0cea187c332867d067e0ebc1a340d3811216cc24684d506f205240a68301123e23f2055c0d3006f00a42c7858b0b1211944a880370052162c307881f05de244c2a7858908ca22640b88379028e1f2421c88070ea102a62c78589110500de1fd896f07e900a601b80c9023600dc014808e813f02240f6402980521b5c0448303028e152c307846512a21c7416985db0e8900a6047802901120c0c0a3860f076e11944bb40298052023a025c08906060524180877f0f12087431440298ab20224396872b0e6e16cc26f83010052247c232804a805308d42bd848d092217ac01485e880970224181814d029208d426f85b30e5a0bf4076804b0c62189c0e680470c8a1904153809f108e02a40558115092606ac25f81d10a6a05cc0ba83a105521c9204fc26d01a203642b0809f02621c9208dc03700c70324031808f81120c0c0a4808e81930ba4399408f81120c0439682250e71018e36b860f08ca0de40a382d3011e119430785df0236207c48982f3045d012e0448303060205240a68226806f034c128808907a603b420380370dc60c0c1808235028e05240a682250dde1d3c36a86db0ba217ac21c80c90da6089c149819503f209ac15582af014e1614127824d07b2188c18a8319063a1b8437585050a2100de0258089117e0b0c15c82e904a2170445d870b0e3e183c23280371072198c031860680970b0c15c804b0e161c7c389817680970ba445d860f009611941bf404b880e183c2e0892d0076119440f89830bb6) (ReplayFast.packedGroup 6 0x1e643a180331295004e0098395072604843c882ad0b1a05cc3bf840909ce1cb44aa826482e70ab42c6817309961cb20b9c72d055a04843c885150f2a199c209858d02e61272156c1210f220ab41b5c5150f290ab600982ad078e0dac204877f081a1b1c1fe81210f221cb42d680c707ce199c0b9c2fb06820f5c2158172855b1cb41b581210f22004c2ab84d109d2139c26a86ff0efe165c46f85ad08721b8c06682bf07ce0ab43b345978656165c1e583c9062205cc19184dc8aaf0dac18a81210f220e5c1cc83950726199c4a383470f321a6c3bf436b80260dac3bf84090d3d0dae2ab872d0b5a0daa2abc6a30d8e19242ab46a38026103434fc72d0b5a099234dc2db05160fda333c4d50b25192621c892f0dc50486090872c8aaf237c00941218b520484265c26506d7004c1fe840d12d21b1a132c013072e0e4c23b84390dc60334437412180260e541c9831506520cc43bf8409047a1e6412b834706521dfc2d484df0241095e12b82550739004e00982650c261ac2090c3c70242098c2ab426580260dac3cc860f0f2a1cb42d6876706c60d841ae806d00d601a41cc83930a2a235c26586670abe192411085190dfe09940ce87f30efd14561cc83930a29179e1db841d08c20d041eb817306a9164e246859287db068438942658b5206740f3840f0d8e0a841f641e787320e541c98649068e217c2af40138026037402fc23d00bd064e1ca83930bcd03762d8805f88ca1e62009c3950726004c208869b0d3e16a4352877f0e5a099406e86a70c720f2422384830a120f8c1f3831500be0d1c396819309a21a8c26f86ff0376079a353c0130d4e1ac61b5879881bb1dfc396840f0d8e0f1c27a824307da0374357c1930739099600984110d3e16a434d836b0f32099431c86a78b7e2262132c3c9088e09941f346a58d3e16a400984110d360edc19484ff08fe19c422386388d47138427881230efd1a7e3c8869f0d43135424685b30b251a7e00984110d361a7c1db847f088e0f5c31c469f8026104434d869f0b5e16c43cc889905161c7431c469f8822004c39685ad0d360bec34f84470c722264311469f878e1c1234dc3b5089a11fa091c2dd0245132e26d84d10e5a048c275877e82471074091832906f2132c1ab8355033a069406387f08cbf0b74131882a8a2b147c272855e80271cb42d680130b5e0e6e2df862280271e543968411078e0d8c1b0835d00da01ac03487d90d3a0e6c112801311ae0d9c194844d088e0fa431c80cf0176125c1ce825503261abc28a84b680270e641c9801287371e5434e869b0ece1cb420883c706821dfc1b587990d3e0c5432f86c7053e0e6a34fc3e907c6033c05d844d088e0e7431c825502410e6e0b680c70906121c088844d07350dae1cb839906d51a6e1cb83990d361e641b5c5cb06d51a6e34d872c8d3b136c27583410efd1a6e208869b06061c4c2df8411078e0d8c1b0835d00da01ac03482c70c0e17242ed85dd0bd218e428f844d11ae19fc284469b828e120c22786e28d0f16fc23288988cbf0e541c9840f068d19161db85708c331d9c01486c68c031014271c395072608221b5c5b10be50ab6210860108390a8e2e882ac8533174441e41ff89c607fa047c36b011d03fe15180fe80130a6400442b58a020ad2238c4710c31186e238861a841b11c4106446f88e211ba243c4870d61120624086b08907120c358447f88fe1ac2244c4890d6105ae0b586b082df05bc358415b82b61ac20afc15f0d6105860b086b088c31184358444988921ac2223c4470d6105b60b686b088231044358441988321ac220bc4170d61108e21186b087770eec35843b987721ac21dbc3b70d61119e23386b088d311a4358446388c61ac2232c4650d610ed61da86b0889b1134358445188a21ac21d8c3b10d61183e30786b0889f113c358416582ca1ac20b3c1670d61185630a86b0883f107c35846138c261ac220ec41d0d6119061c887868c73005c00a800f0739180630086c68c5316a40cc81748413139c1044623847a1e622f3c4f10bcd135e1ca839309ae0822305c71305821b8a300c40d116d17fe0c5878c8bcf103c47245c58f1a170e20085bd887e237a2b1c4e107320e4c11085628b270e541cc84bc874b0e94220847c85770aec36045898b12242a155c33b055503fe28381bd01fe1fe22c3c50512611576128829304d50a46128829104d5150e10285428aaf234419743db8b520ca436683db07d5155618c828b0c09048e09180bb0995045e14a8251022d154620a808a8a9b0a2c301454b8a0e043a086c10d0a8f0894492454185c60c2a293c0df050907b61e382fb0b4d002600481ec809700240254173801205ca0a4c009029114460048952893b002424e450f80121be2284c0091269132e00484ca80af002402b44c78012131a23cc00908f1141e004898e88db002423643ed80120fb202cc00900b113f600487f6851b002414644fb8012204a27cc0090d9d0e7e004839e89ef002445c430d80120c32189c00906250dce004837286eb00241ba431180120c421b4c00906d113d600486b285c7002417144f380121fea178c00905e1094e00487ba8477002411d420b8012082a118c009046104ee004813a80f7002403d41ab88260fc205bc695005202dc00481ab00521a4c34a85ad0d4e223c33c86950012)))) (q (q (q (ReplayFast.packedGroup 6 0xc1209dc01302ad04de00987e4824f004c3444121802619da088c01306c90406009861e81d7004c31b40e1802619ea069c0130c5502fe009863480df004c318406d802601ba035c0130c5d01a6009867480c7004c313405f80261f1a02cc1790391014e1da848880a3160c13784c0809b10cc21a85a6807b14041de403b8d7600a43864037817e0b0c47a80290d7500ae0ce87ec8027004c3c685c3005616cc02f802b009a1dfc11280370ece00ec37f819301a61b1c3a18419112100ee1b1806900da0d741b0806b00261e3401585b3080a135c46b84df0e5a0e641ca819d02e61e5440a855a806f00ac396836300d201b41ae836100d6004c3c6804d0efe101426b88d70b56137c112803b07320e541c980290d8e106444883f30dd21d0c3b6834b006e1bfc01e80510542120c08881270dc5013601585b306c60d841ae806d00d601a41cc839500a61d0c02c88d700c6182c3b380e10f3200ac39680130f1a00a436386ff0542016c029804d082e00ec2d5819d0a0615140f582070396015c12a849911a212d4192834f08aa11fa070c0130bfd034e01585b307320e54031c4e11221014e20b872d0076004c3c682510b8e206402986ff0526018c36380290ece028427d82e3037a034a050c3b902de121a031c72d0526171c12880e30116200c1eb4053882e20642e3802b0e5a00ec009878d06c60d841ae806d00d601a4029805911ae16ac3058767005217fc2b186c70f321e5408b80e3076e226427f847f0c821de202cc6a10055014e3968713031e067c1ce404d882e013401bc02b0e5a16cc11e87990b7e0fc41e7803700b21bfc3c884e90b25013620b802b0b6601341cd83f0809b01343a184170dd20fcc015872d0076004c3c685a10b1e0f041e683cf00a6121c24183b7076210e43ca84550142101c36380bf057e09ac3b382a100c5028601584db00261e341b1836106ba01b403580690732145446b876d07aa237437f83150a322562029c13700a203aa026c4170e5a004c3c6836306c20d74036806b00d2224436380290ece0afc4a5402b809a1e44015836a80a30404050826a8057013401d80130f1a014c1fe8401080a1dfc1a082db076e01441ac802b07160e3423f84890ace15c4233820a80a701343c880130f1a0e541c9805304121dfa029c053002603843c64053824204ec029877e827701343c8801309c61e32090c39507260c54090813b09a20b6c312413b809a00ec009878d02760ccc01581a502fa15bc0dd84230d8e00a43b382390e2506ee1a0835882fb144c0be41a58076159c191817d8c7211841e682fb0682105c1f8413b809a1e4401d80130f1a0e2c1c685670ae20d0c300877f082e122409d847e81c316f41db405185b6004c3c6840100a1014e09083b705b60d0420b835480a30d0420b83b706a90136131804d0efe1cb42d580530dfe01443a182e904a203843ca822302fa01640d28671095e14ac31c83d10b4e177435841a5809a1dfc02986ff09e2004c3c68405072a0e4c4aa417d8e5a16ac009878d096a1ca4018811705221862070c4f10e5a16ac009878d080a0e541c9834711ba0c54389851911690146026877f00a61bfc278872d0b56004c3c6840504c60e541c981c7032601443cc86c706320d1c20c8465062a203c02c84b503ce088c3ca4059834a1aba029c04d0efe1cb42d580130f1a1014131803b05d6067439484b1096a00c40518743038e05cc3cc879505161c740be404d81c21bfc009878d009a1b1c014876705ba0bec1a0835b00b206ec3a18051082e071c3cc837f08ca0fc41e683cf0622014c31c41c78b6a08f2070c6b1009a1b1c1a082fb039a004c3c680290ece101c16e83990726071c1bf879509da16f42af841708ca14641f882b1079a0c9431c404d80261e3416e834106b6098c1fb8213009a170c06ec41b08ce01ec01a83b906b1014600985c4809b106c1a080130f1a0e5c1c9840301c201ec01a8359077210fc200847680770d8c1b0835d00da01ac034803b11ae0134396403b80261e3401d840101ba183c1b5404d80261e3401d840101ba183c3ca804d0ece10143bf871300a2140c16e80638ac61bfa028c0130f1a00ec20080dd0c1e1e54202877f080e1b1c1fe839907260684031832d00a212cc1ab85190d3a157a031c5ab00261e3401d80dd0b7e0ff420386c7080211944078257073a018c39f40dd809a1d9c00985ff0f310136009878d00761004202877f01ba013201dc3ed024200ec026c6130c4500ee39683ed0ece0ab43bf812104ca1e5430b804d0e860d8c034806d00d60d741b080130f1a119401486c70846145446b8399072a16ac01d84db0eda130c37f81a90a8900ee2df834108f20b74131837f07e200ec1ee84b1096a0f341c68016809b004c3c680290d8e17041b1806900da0d741b0806b0a2a235c1cc839501c6013426d872d102a07ca1f6c2ad0efe004c3c685bd01bb16cc1a085b50e8616c43cc80130f1a105c06e861311221862156c0130f1a1cb409082ad0b5e16c42d985b501ba1e643a1861304a21d9c01486c708320a54071880f011613241ebc0c307390ab6090872d00261e341b1836106ba01b403580690c02235c132879507da05ca132c60f0c4505ce39685ab09d6079a090c0130b7a1e32009c36306c20d74036806b00d2004c2d885b50e5a) (ReplayFast.packedGroup 6 0x6b416b89390ae617e202bc49901c900ee0548706806f1c1c01d80368033108c00c403b80760a5438683d303161c84182805905ea00d4177870b058a015c323842280b3264c01d40378e0e00ec059803704ce1d3c385864700b102ce38887070b5609a438d837100b100de01d829504a209ac01b86d481630ffc1d384ef026a11da054c251052a031c2a840a58c2a05bc185408b81ce01e620887e080c309dc28b404d809a10da008c5050021016614a82510832022a00cc281042201ec01a80b0801b037c03c829504a203b4030800d014a016400c826a801b16b400640a580c2006409c806101be0a5412880ed0282042c210800c80c30a54182886880b30a14144805905d100be4d7810a8033031c0c588da8023016c21182a0801303b407185c70012018420d8415003208940df81f3001a1cec07185c700c2106c00c8225037e07cc14d88030ec60c3c00884f3032e1c1a00cc02f0022097414d8763037a029405980190dad00be00880e30b8e02f41fd814501520a6c401802f06e611bc34784f3104e058a017c0e30536013c01785f101fe051c08380c30dad00be03084150022002407682f5001a00ba07fc00911aa004205ec5a50b1e0f3c2e3829b01c6200c2ce84f7121a21140de85f10dad01860088061028e235400440618022038c14d810f0672016c02a8061108a06f40df80ff00f502a600885c701c60a6c20c80a900c221140de81bf017a0ecc03d816901ff051425d40bd80aa02c60b5810e8153106400885c701c60a6c19c876902d609f41d940118b8e038c14d872f0b4a004420c806107ea0ce4233816b0ce500460718495021a0a6c14281bd109e171c054880300221a4c2f886e6802300442f886470fd1004632386da80130024393829b0b8e038c401800904a2133c0f98829134e04340de808b0ed6106420d82250eca029434b801106e21dba052c29b0116106407183cf0162029448e813f086209bc2b0811c80e30eec04940318b5a1572017c29b0de2038c2e388030cf202f44cd401984ba0a6c42283cf037a02c2008c0c30b5605c2004c00901c60062004c01100e20a6c0ae813d0012038c2e388450ec6089401880ff050a200c2d283fb005e1064173837308dd05760718011006206e413388270dad04f6172852681ff0a6c3fc854a80630a6c3fc8507020d0066008829b03b2015417182848023006414d80310352004403885b3027a03fc004872f0f120b1c26d81dc81ff01c426f813d003203fc0ae829b03b6041c053810f006206a4008810d08321cbc163857d0b6607743d0413d80e203fc0ae829b03b6041c053810f027a077a00cc0ff02ba0a6c0ed8107014e043c09e80710032077e08684190afa1e8a00cc29b00e2006407f803102ba076c0878107047e161c18581eb0a020a0c16380a703c2151c0ef857d0f01078614d80ff02ba076c20c810e83bf089405383fd0a8e077c2be879c83bf15dc433833283bb14dc42987b483b700c407f8019053601540ed854082d3016c211810e82bb00c40de801901be0a0441f807a81ff0d5c07f413d8032004443282e7107d00c6008829b10890066008829b06121cba008c29b0b46164412e825904b6004400c81e103d603fc13f827d021e041c018815d096e146409e85e90ba2248c3ab413d827a10620aec071053605a4053857d04b609740ae4169868e108c117415d905e1a3c06286e6827b029c2be40198022096c12e859f0b3216442d1829b09fa0a340ae82e501be07740838019006212d409e4031806213e209ec233027a0314330413d845a08cc17e87710e361c5c23688750c25006627e815d00220a6c06f81070b320a340ee82330b22168c0388019006212d439085b70b320a340d4823305fa1dc438d84d300e10066119825b04ba1982008c5990022076c146401184ba096c027805505c609643f48071053600641a385d10bd60434008401984ba096c02782590fd20da41b9837509f216442d180190ba220f4342868f096e0b042994071853606fc263807103c201541ae4071898e0a6c038805503be12ac1cf4071837e0a6c422835d02d201c414d85a504ba096c0718495020e0b9c01787fd06e604f21aec2e301c6125216dc411078e16fc16d415f82d6057c03d431187960c421adc41d076e12220bbc1770db90d5e116850686ab098c258422980d608a21a3c61502da0c2a1a0c21f0d6d05361da8334808301040a640e58a06201206dc2f9037e0eba058c0db0162058c072807a817b02f405886788667236c398432d859604da191c4af070a159a0b0c16108ce121a182c25110150b4e19d82d283c7065414981bf05f208dc0f142fb859a1d6a16dc46507e10ab611d856c82df05840b7807a85430edc1ac411b92da0c0c042811a8523141432241c58b7e119430340dd8846038c1ad834107e6071406e426f886211ba132c3c9088e1ab20d5c3c705f60d040d582db0bcd095e3368682847b0c642a6412f90ee0c041818427025e087c09b42398c1e085c11d830108d21dca044c5350551004e0098088813b004c04e407f802601fa113c0130759046e009811a8427004c3e0420b802623f2104c0131321081e009887883cf004c4d141c9802617620e3c01311d106ee0098226834b004c4b0419380261c520bec013129105e600988ea82e7004c46941578026)) (q (ReplayFast.packedGroup 6 0xca0b6c4290065012e025803281ef03dc0194153893600ca04dc09b006502ae0558032829f0ad4019409f813e00ca0a2c50f006504ee33f8032826308ac01940f583de00ca079c1f5006503be294803281cb07dc01940d78a6200ca06ac18f006502fe11b803280a31f3c13980d10eee0142024c43f01ea054c1b885ed10fa231411a8013044e128c18e80eb0c5a11f4037804904320752059c40506dd02a620c8482810b085416c4083832a00ca032c065006501d620884650905018e20a83c70f561f540f4830c805f00dc35e401f90b6007415e885b02ed007647d8726800306bc2da801d0002106403a801f00c602a413c808501a209ec041816d053e00ba054c58301510216042845700c616d4054857b0be61d842da8457015215ec2f980631161021600e80010109018e00e80010832018a042c4190ed9020e164881c80eb020c3938075003a00040b68419003e0b1c042873b08ca071424184870bb617741c38744810b007400084190b6a02a43b6857b0fbd01d600e800108321854309873900ea1cea041c01d0002106400f82d50e76018e232876c80bf08ec019405d876e13fc2b84001800216d427081af098602a42bd8409067a19942488178808305ec019401f89c21ee2000c4e10f72009c05484930b0606bc3e981330b6a130c26c801d01da0b4416a81af00020bfc03781cf003e19440c44001835e017405f806d01a61a0c32186530cde010406b833d00020d14465405d8682020c022804104ae0cf2020c45d08f5009e3aa8176804b17a448485eb118a0e0c09b401d835e13843e981d90b6a009c20684c30496035405484930f7203bc0fe814f067a07fc02381db094200740318861004a0512013c1d90082076c25081af09c207342da824b0fa602a426187b901a20354245857b09260cec07781fd003a0ff420780f3067a0744334866f03061884069801b00fa00dc019805d0b56017c04283290d8a009a042c3fd078e13d405984570be61ad2013c32901ce009c0fc879680bf101c1fe863f0f420edc27f8358803b13840d780ef03fa035402f833d0cd219bc31080d3007e0074477405f83fa03540d784e103fe018c02f822905fe2142031c08510a2007430e864f031101060d784e101ca1f4c05487b90082018c06a8493081e011c098805f01f6086c09d406389c206bc02085b5049602a426187d3092603bc19e80d50436018a0a7c6690cde1884069801d029d039611081af01ca010400f814483b71364078c9ab0e6903be098801f0481017e07880ef003a09c40fe805e83b3076435e402789fe009a0ecc9030d8602744b341cb83e200ca0e3c0c90d85046e12482c9023507062978032837b14ac19140bd8c1e02f20dcc60f08ca08f20d9c5190b5605c425b41b1858600ca0cfc19f0065054e18d84b9128503262e580c9121217ac2fd86b90066054c0d881b3060506c62d882ff08ea17da0a9c4410b620c04183815308ea081c2868946819300cc2e580c90d7206c40d9c2cf057506c62d881c70bed03262e5893905ae03220d5c4270241069e2968032834316cc3cf4161876e05820ccc3bb032f0ab4019419180121c8a0bac501038105c60d0803282df0c9c019416b832200ca0b4c59512e216941e583c907221442048c017001e0054187408d833200ca039c20d012201cc04688110395058e27585648283108c20e814082c3057c243415d8e6a139c395412f887611640d340a18882238201bc40f0e56101c398840d025e1c9c01b873b0c2602842ed85dd0e8a11344244037880e1cc41e3840f0e560ff401b87350f7a1ab201bc5cb0b6204bc39384070e620f1c207872b081a0ff40ae8163091a154c39c8615076e058411885fb0a3200dc2b686f50a6a136425e85f30e460cec22b85c707e1058e20684070e62103c39585cb035620f439c412f82c61cec2d8840d080e1cc4207872b0dae113c1b387350b9604bc01985fb0a321474291851f0e7217ac1db82370a0a04842b5842711f1057626a815c825f101c398840f0e56103436b844f06ce1cd40b1873b0b9616c437a85fb0a3a148c48285eb05da04ba0b1c4070e62103c395840d07fa16fc23287d90d921b5c2d985bf08ca1f6419d844f06ce1cd426a848d097a14d40b181690e4a174404e883d0e461ce4279860f0c1105a62ef82f10c19058e0b383b9090105760d584e50e7105362ef82e10c0905160d785bb0fba1f4c249805e82831cc409fc0290d7904f64ab86d680c71994031413988221f6209ac0090d7901be0a5815300dd047e1ea83c50786084a08ec2051241043e10181b2821b0edc0a64057831a015a03ac4ed0a6e06bc03a403380661c1a050c41708ca071405082528217147c27288b2820f0f1c20883e681ff183c34340e7883a0992072c7b703620b442ba40df8e8e0eaa005c00b023d01d603a84570ed9022628c84ad095202242af40c3894a123c246845e817b119430440b38b7e01e2034c5cd0b9e01a200ec01d00420742019c2bd0e1a00cc384874f013a1c2a054c5b509c21f72015c5ab005605d201dc4f1117900ce0198707057e1b5201bc615052100ce3868707006e00ec35d80330b62172c43d85fb070625cc38582cf10ee17d43e584270a1a0482019c0370e2e00cc383403b806e00ea019c0330e4100ee01d8716806700cc36a40598a7e) (ReplayFast.packedGroup 6 0x21f41c082210093012409340c7887e10042f5890910e621f42bf85cd07020c0c18080eb018e00a403782190dea04d439140c784ea07ec03740c382fe0392060c7bf0a461474052c83905f6029205ec475035501860e580608177183c03b40ad8b52039c20e8329076e13fc41686710122023c2d08086814706e403b409988ca01da011c43f10fa20d44ae801300460c8204bc2590bc5025622580068113032c00340878b52113441d407d85321c9200ac2e9051e0562007c017001e00540ba866b061e004203ac0cd000d01b61e384130b29010619480e7008101ae060800680b306340db404b87ce00f62278006805705940034025800e03040be401b8362001a006c3150fce0222003c6d7057a00f4375802b0b661b7400386e70dae00342e989270db61efc04e85d10a32147c29186d90bd61bbc21c8121084e109441286f10c1e170400d814706060c1c1638217111a1b941da856d0a6a068419d82da8037183c00380750dcd006602c8296801b242436b80070dce16b401e86eb0056006c21c800d0d72031c00c818301aa20dc3ff40198dae001c37380c70b5a1b742e9891b0031003600d8441007a1bac36e86d7124e0384325800d0bca01a431d851f000e1b9c015848d09aa16cc20681510f96230c04c811d026600940dd86d30102020c07d80a7012e174c01881150db6208c36c400d801a1b5a01ec6d7007a1464006403d85be01b436e803d0db201ac015801f0da6023436b80070dce16a406780870096095424c813b048a16fc2d3406d807a1b6403580070dce00ac2d986f100fa1b5c0b883c70d56174c19483df02921b6a01ec06b014e1b7400386e70b5200ac2d9806d0de201f436b8171018e021c35584b10d720c5419483e107be1344370840f0ba61b6c3bd82cf0dde00f42ea85f708ae1b4c023892b10a20d340a383a3090101f603586dd000e01f4373406d80d61b7400386e700da01f624c80870dad01b600386e7031e1b5c2e085a902e2021c128804b027609142d3406b8dba001c37385a9094200ac2d9806b0da6138436b81710ba61b6c00f86d904a2246c35c866311e620e43df85d101a614642f5868b070601b435584b1062a0ca4370821d008e103c2ac834d0a4a0824239850b0a1a17cc19788d10de101b636b80070dce16a40b8802b00d61b4c36e85d30db6007c36c87bf0ba217ac1c184391072246c35c866311e6034c34085a1092e126436883eb065e0ff41988329084a0c4c3708445012a011c0a881a501f101ae36b80070dce16a436e85d30146006600c86da805700ac36b406780ce0114466403f834e0e82015c03f0ab200ac36e806b0da60a4c03e406b807e1b7405681a2807f1b74015803f0da60a4c05e403f8dde174c36e802b0db6088427680070dce22944b6830110721b6416782cd052a1ae446188f303ce0724036806b0c66195c348867d119a011c01f86e106fa048c22f86eb06be143418f80c28057001c37385ad0dba00ac36985d30db617443df809d0bd6146436c843905d2094405686ef117e20f416386eb050e098c0b886ab078e070c13583df0a1102b606c86f1013a1b643df8519107203dc14586eb124e02b4180821f0176045c30782f7033213ca05dc5d10bd61efc1c182fb1212252a056c0d90de217442f587bf070620e416382cd022e029648488c5026d021e06380bb019e02dc32a402b8dba00ac37781cd031201f62e986d902361b6a015c02b0dd6147c006402b833a001c37385ad05d60d5436e85d301e61b6c1bb809d037e1b62003c0a50ab2001c04387550db9001e37882df0eaa1b7401486b90dae029400385d10f7e02744718235106a20f428c86d901c21bac015829504a21314369807d117e20e416680d2814b1b5c05686d3014a1b7401486b9001202f636c809d0345029600386ef015a1b4c17c823f014a1bc418c828b0c220e3c0a683890ade146436d80bd0ba2094c44f83ba814b240405686d3014a0a7436b40a58dde02b4369823f000e0be407f85b10b9614d41a185f5058e029207fc6150af215a205ec555090a177437240ad8dae0af436e86ef0dae02b4375800707a6062c378828b00521ae4024860f02f61c7407f80bd11161b9208bc60f0516155424286090bba1b9423481c1076a065a05ec60f017a106423282c71066120a024c4e90052100402440ad800e03da010c0bf0521001e36b8007001b1efc0d140078eaa1b7401486b9000e100420286e10e9e1b6c36b800d0033027436c400d84a20a54004800d132600644224007800e006e3a783f8800f1d5436e874f0db61b5c01486b9000e122c2c0848d0dd616ac0b881b3013a0c5436c83d9014e246a003c7550dba16cc2f2874f0db61b5c21e84430a3200a435c88ab02ae091c2c2824d04921b6414a800700360f6405380210ffe1bac2d5817104d5006e00d8315063a1bac2d58171096e20042eb8312800f1b5c35c8295087a110c28c8213000e147431e86eb015a16ac0b8811707b22004100868e82af1d5436e80290d7204ac0ab82c70592264c36c41a38ba61b6a020c16b008105f6227810680d305f44af8068821f150c08784be82eb005c0ba419f893e03d607a851681ab067c06a831082eb005400780b70d3100ce0ba8032832b26ec019418f834600ca0c4c1e3006505ee11c8032807b00f401941798c52))) (q (q (ReplayFast.packedGroup 6 0xc13185a90446023c0d3845b00ea063c27c81ec802f000c393800d00121bd417482630b5200bc39c886b11821c9403f81950cbe063c3958031083e1ef43ea869502d6070c09d8181002d00c62d885cb0142058c20489810a3604bc29d80eb00de2292017c0030b5200fc0b587bd00c500360018727005e1af402182e904c616a4018803b0e720034034804d0e5602c427581790dea21ac01b80470306074c25b81a9062a0cbc1a4814905a50036393802f00761ce435e8049115a003201dc03b00c900c601887268093000c2d483290cbe0de40ca816b0792025402483ea80ff000c2d483c9012d00ee0018223005e1af413185a902de069c01f872b08b6060c02384f1062a00ec1a481a9055501f600d872300ef1d540ae872680eb045407f8744800f000c08b865f06f21084077819502d6045400380da809b000c2d48115018e111c1e4804c80d3000c073865f02460652006c0030b521bd4395817902da13ac1d3800c80cb000c0d3817901ee1bd2024c0750279000e001801b0092017e065801c809303c401383d300361d3c4938725000603c43df82cf009221ec29180bd060500c606c82b680531c9416787268043040c3934015841e0592003c0b5018a1a52001c75502ee00c4014800702a200840e680f100ca26fc206801b00be1c8c00a848d09aa16cc3a7872511860c0c493890900d2198c48f863b0cae257c07581370d1a0204087800301f500560708029066603b417c8121019a06fc15784dd057216342d08035002a1cac03e8350802b0cec2068151008603b427383a5081600543928303124e2424331832c802b038408e807707de005202fc01b039a017a03ec171012a05d2032c06501e100c60bb80210062001a02fc11b056d00c602f807d0061017e00d802280631af40418075085a00c402f407d803601ee0ae819080e305c4030c095033101560a48060806b02e404480b68043008440486f50043006c0bb800701e21d3c06087248017008c0bb40078eaa03c40058007003600d428c851f137e02ec010807b00a7089409c400f900e1c92005c00f001605da007c0f1000e05dc00780bb00ca26fa007c33300e2026420c802b001e120c21c80b2801f26fc0298009083202640e6802b00aa003c241807f0e8205cc0bd811b0bf901c604c84190056120c21c888080cb006c03e400b80160cca007c02b0846003a02ac0bf0056019402a807080ff026407980df02c204c40ac407b8242054a02fc6bf013a1b02029c0ff024e0582003c007036900de39c877d0e55001e00381770282006c05d855901e2002c199803d0d7a00dc3a788f30e4a1efc41c86630a32148c104805f0e560d6c1db815b02ce014a02fc4e9008e0d2c19d813880a704a40cb40358f7e0ada005c02911fd001e07880350666107c0be801b062a001c0858738800f107c0be806b007a00ac05d835b00a6120c1df8337029a031c3a7800b000d003e05d83b7090e12240a680c702f61f440078127032d00d60da81770056050405d807f08460edc24484870fa2053402f8197026600d4049807a80ff006c05d80f1005603b40a3851d0a46057403f84a3030e06143958405023e10e404c80a880ff02ec274872b0e460c5c40b812102ae1c94253807f0ba220e42c1821f0256082a0aec09d056d051e05d80f1028e1cac39188550f7e0484392815781be055a0a3c0bb000a1efc0a2c72501be05820a0c01b137e03c403ec74f00f904c610a814500f5034e098805f029a034a057c0991121001629a80010241000e0018005015d044e16381588087006c02181130e4a02744ad87228227098412f869480871d3c089803700520ccc39282cb0cc61efc2e885eb08720e0c0a08909011225942668735062a0cac493872b02ba04dc02183a8828300a419985a50b221c942e885eb087210440f4411380520ccc2d28591048e0c0c3e58089028e00f44b281e9099a05041df80070e9e044c151872481930324014833282c30264079816082730264079813882af03840ab419982ea196a048c1170b36045407f80910551012e20f806b0095064e03581d6831b0224188418b888e1fd20c4c0950fe9055e08e815682fb01ac01e83e480ef037c08e807681270194049408582c202140ac4129826601ea003c129000d056e0ad800682cf059c003417b88a2001a0b9c449000d01960328006824b0494003417188a6001a08cc119000d05a62f7847082cb17bc12740778c1a01da0b0c60300ed0566303807682af181403b414d88d201da0a4c33f00ed05161798076826b11ac03b41338a9e01da093c54900ed04861458076823b0bbc03b4117863201da08ac5dd00ed03fe2ed807681e716fc03b40e18b8201da06fc5df00ed01462dd805081bb13b406f40db8b5205a206ac3cb0289034e2118160819f0b7406e40618bc20182020c5a90081026e05f809a8067069c01940cd85d2036a065c18b066501160228340817302e400340c788c601da058c0d701de05d2047c5a906da023a024c5b111ed008e199898b0666100421f85eb0b9a2424439887d0702038406380230e461d74168817303261e2c0694023866600a435e818b00ee031c1638401087e17ac2e685c910c621cc48485c100121bd406580490a3e02c401140498666100421f89090bd61734439887d07020122065c401087e) (ReplayFast.packedGroup 5 0x1af43aa8739004e0004021840d02a2000c37a82a700421cac02380f901a200a4070897d051100a63a7801e80431d5401d800d004e0194017804100de028401a807107d5000e01d800d0005006601e80528013001c3aa8001010a166c0344003800200dc0468089011e010402a809500e9000600d80070eaa172c00087390f6a1d3c014400180361d540598755000e00040e38003015a089439580090f7a1bd400685c700f201240834009800600040038559006e02b4112800d00760224019804100aa022c18640038eaa071c01381510e9e0082000c7550096001c00080ad0e56137c00180070b96104400e87230b721bd416a845700a1000e0008007078e10440018559006e02b4112800d007600cc046804d0286062c00440018eaa0a940b48063003a019c3aa8007038e1cac1bd840d0b96054439185b90dea0e9400080450a7a0062033c755038e00ec006806500da05dc020803480c7001c2ac80370106024c04480bf070a01ca012c00d00490126053819a80830124058804c807b0034017841d007a01041f2818d07c500fe032800d005e1084035808101421aa42c480aa8063023400b80630061007e00387230dea007c39240098b36168c01f80e8800f006c04b807d016a1d5400383330e4e008c04889bf0012001c011809110d61bd4076826d01361cac2768301114a20d411a8701025a0404088864d0cb2019c0aa409b800e008c05240978eaa001c04d4091812e024204dc0cb02ed0246051858b0136048405d80a9012102d63aa800701670ccc09f87268097032439340318062012a034c11500d100de01b89be812b0c4408a809506e6046409a8436810f10e40c940078036001a034c0750332018c0344003810e000a056c0ad000501b6036800280830104001405980b2000a046c08d000500ce019800280bb017400140b182d6000a055c0db0005015e02b8002815306f400140a5819e000a050c6710005027e1ed80028137098c00140978446000a049c09b0005023e05580028113053c0014083813e000a040c6cb000501fe121800280eb0cbc001406f8562000a034c6ab0005019627f800280c7035c00140558662000a026c4b10005012e259800280931264001403f892e000a01dc1a7000500de280800280630c94001402f8652000a00bc503000500362d48002800f000c03e87550e4e003400486f504c616a400b80070e5600bc4358031083e00dc39287bf111e01ac02585190dbe1f544c680d50d2a052407a403780060ba413185a904b2037c03f85a7032a0f2c0c780550d2a04ec3a240318e7213c4393861b130214d40ab85650e4a148428d80a4805f)) (q (ReplayFast.packedGroup 4 0x1ba005c00100f60072002c003000e00740118005137e004400c82250002106407980fc800b000c0038005003a008c4df80cb00320052002c003137e002c007801d00461c8c37a80110009003e01b8001000e00ec04680bf020a05fc09280e4801726fc007800b003a004400b8019800202ec01d80d300b9005e0038015844a004e0008419015d004600180ca801f003c0058011003a004c00287228027007437b811b085d0046001805e800b26fc00280bb013a0512007c001000626fc01d8037011a02fc044800b001e0c3408680930ad602ec009805b0846004402c815f02120fbc06582b30901004e001800700720cd4072836d0029003e0008007011a013c01680c303c9002e3aa80030015003619980038002009400d800d001e009c0038003114a052c32e890912ba20d41108013026e18b429c81ad13020372007c01d000201ec37a400d800201ac39c800f00020034043887a801f001c000803f044a00ec00680f3078e105403f80fd03120fa41868075024e03fc0cf400381da000600d87550166001c0008003003100263a7800e80071af40138003001222b437a40098eaa009c0a8840d0006156430d8001011a005c39587b308ae01dc39180e1001203fc08987ca802f1d54046800d004e00c402b8017006a023c030809e8007) (ReplayFast.packedGroup 1 0x1b0016000421c8008800300340018001000e0074011802b000a24ec079809908321d3c240801f0e4a038c00987bf07ea08941a9834f0a32)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479641 : (runProg 6 (evenMask 217) (s2479641,get4 s2479641 0) p2479641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h22 h26 h28 h33 h58 h60 h62 h64 h94 h107 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479641 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1141 7),(R u60 Z2235 60),Z3252⟩,⟨(R u7 Z340 7),Z1384,Z2483,Z3749⟩,⟨Z578,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2686,Z3989⟩,⟨Z859,(R u37 Z1911 37),(R u57 Z2926 57),Z4105⟩⟩,⟨⟨(R u1 Z43 1),Z1200,Z2264,Z3319⟩,⟨(R u65 Z415 65),Z1434,Z2541,(R Z3904 u26 26)⟩,⟨(R u94 Z681 94),(R Z1735 u33 33),(R u62 Z2767 62),(R Z4016 u22 22)⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121),Z4136⟩⟩,⟨⟨Z158,Z1227,(R u62 Z2343 62),Z3425⟩,⟨Z479,(R u94 Z1540 94),(R Z2618 u179 179),Z3944⟩,⟨(R u71 Z748 71),(R u107 Z1799 107),Z2829,Z4038⟩,⟨Z954,Z2064,(R u121 Z3038 121),Z954⟩⟩,⟨⟨Z190,(R u121 Z1280 121),(R u107 Z2409 107),Z3613⟩,⟨(R u107 Z526 107),Z1583,(R u60 Z2656 60),(R Z3968 u14 14)⟩,⟨Z794,(R u37 Z1879 37),(R (R Z2881 u64 64) u184 184),Z4064⟩,⟨Z1017,Z2161,(R u121 Z3149 121),Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u71 Z1163 71),(R u60 Z2240 60),Z3261⟩,⟨(R u7 Z344 7),Z1390,Z2487,Z3816⟩,⟨Z594,(R u94 Z1636 94),(R Z2698 u124 124),(R Z4000 u22 22)⟩,⟨(R (R Z889 u22 22) u26 26),(R u101 Z1934 101),(R u121 Z2930 121),Z4110⟩⟩,⟨⟨(R u65 Z64 65),(R Z1206 u22 22),(R u37 Z2285 37),Z3324⟩,⟨Z444,(R (R Z1468 u30 30) u157 157),Z2573,Z3914⟩,⟨Z700,Z1752,Z2786,(R Z4021 u26 26)⟩,⟨Z917,Z2029,(R u121 Z2980 121),Z4149⟩⟩,⟨⟨(R Z163 u3 3),(R u57 Z1248 57),Z2359,Z3446⟩,⟨Z483,Z1554,Z2643,Z3951⟩,⟨Z764,(R Z1842 u164 164),Z2834,Z4043⟩,⟨Z966,(R u121 Z2096 121),Z3105,Z966⟩⟩,⟨⟨(R u7 Z306 7),(R u94 Z1333 94),Z2418,Z3644⟩,⟨(R u107 Z538 107),Z1588,(R u60 Z2662 60),(R Z3973 u14 14)⟩,⟨Z801,(R u101 Z1890 101),Z2907,Z4069⟩,⟨Z1021,Z2167,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1172 71),(R u107 Z2250 107),Z3299⟩,⟨(R u71 Z370 71),Z1421,(R u57 Z2499 57),Z3824⟩,⟨Z598,(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37),(R Z4005 u22 22)⟩,⟨Z897,(R u101 Z1939 101),(R u121 Z2934 121),Z4120⟩⟩,⟨⟨(R u65 Z70 65),Z1217,(R u101 Z2317 101),Z3384⟩,⟨Z467,(R (R Z1472 u30 30) u157 157),Z2589,Z3926⟩,⟨(R u7 Z716 7),Z1758,Z2798,(R Z4025 u26 26)⟩,⟨Z935,Z2048,(R u60 (R u57 Z3000 57) 60),Z4158⟩⟩,⟨⟨Z182,(R u121 Z1265 121),Z2370,Z3489⟩,⟨Z493,Z1558,Z2647,Z3959⟩,⟨Z777,Z1846,Z2843,Z4052⟩,⟨(R (R Z994 u28 28) u148 148),(R u121 Z2109 121),(R u62 (R u57 Z3112 57) 62),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),Z1358,Z2435,Z3661⟩,⟨Z548,Z1594,(R u60 Z2667 60),(R Z3979 u14 14)⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),Z2911,Z4075⟩,⟨Z1058,(R u107 Z2217 107),Z3225,Z1058⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1187,(R u107 Z2256 107),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u1 Z395 1),Z1426,(R u121 Z2523 121),Z3896⟩,⟨Z632,Z1727,Z2753,(R Z4010 u22 22)⟩,⟨Z903,(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121),Z4130⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1223,Z2329,Z3390⟩,⟨Z473,(R u94 Z1532 94),Z2593,(R Z3939 u14 14)⟩,⟨(R u71 Z739 71),Z1763,Z2813,(R Z4030 u26 26)⟩,⟨Z945,Z2055,(R u57 Z3012 57),Z945⟩⟩,⟨⟨Z186,(R u121 Z1274 121),Z2385,Z3505⟩,⟨(R (R Z519 u3 3) u43 43),Z1563,Z2651,(R Z3963 u14 14)⟩,⟨Z785,Z1869,Z2859,Z4058⟩,⟨Z999,(R (R Z2141 u58 58) u170 170),(R u57 Z3124 57),Z999⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1365 u28 28) u155 155),(R (R Z2458 u64 64) u176 176),Z3668⟩,⟨(R (R Z571 u28 28) u140 140),Z1600,Z2679,Z3983⟩,⟨(R u65 Z840 65),Z1905,(R u57 Z2922 57),Z4092⟩,⟨(R u7 Z1132 7),(R u107 Z2221 107),(R (R Z3235 u64 64) u191 191),(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1146 7),Z2236,Z3258⟩,⟨(R u7 Z341 7),Z1385,Z2484,Z3754⟩,⟨Z583,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2689,Z3992⟩,⟨Z864,(R u37 Z1913 37),(R u57 Z2927 57),Z4107⟩⟩,⟨⟨(R u1 Z44 1),Z1201,Z2267,Z3321⟩,⟨(R u65 Z424 65),Z1437,Z2560,Z3906⟩,⟨(R u94 Z694 94),Z1749,(R u62 Z2770 62),(R Z4017 u26 26)⟩,⟨Z909,Z2011,(R u121 Z2943 121),Z4139⟩⟩,⟨⟨Z159,Z1228,(R u62 Z2346 62),Z3427⟩,⟨Z480,(R u94 Z1543 94),(R Z2619 u179 179),Z3945⟩,⟨(R u71 Z749 71),Z1814,Z2830,Z4039⟩,⟨Z958,(R u57 Z2070 57),(R u121 (R u107 Z3039 107) 121),Z958⟩⟩,⟨⟨Z286,(R u94 Z1325 94),Z2411,Z3632⟩,⟨(R u107 Z529 107),Z1584,Z2657,(R Z3969 u14 14)⟩,⟨Z795,(R u37 Z1880 37),(R (R Z2884 u64 64) u184 184),Z4066⟩,⟨Z1018,Z2164,(R u121 Z3150 121),Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1165 71),Z2241,Z3262⟩,⟨(R u71 Z365 71),Z1391,Z2488,Z3817⟩,⟨Z595,Z1657,Z2700,(R Z4001 u22 22)⟩,⟨Z892,(R u101 Z1936 101),(R u121 Z2931 121),Z4113⟩⟩,⟨⟨(R u65 Z65 65),Z1212,(R u101 Z2304 101),Z3328⟩,⟨Z455,(R (R Z1469 u30 30) u157 157),Z2577,Z3919⟩,⟨(R u7 Z707 7),Z1753,Z2791,(R Z4022 u26 26)⟩,⟨Z921,Z2033,(R u121 Z2981 121),Z4152⟩⟩,⟨⟨Z179,(R u57 Z1251 57),Z2362,Z3449⟩,⟨Z484,Z1555,Z2644,Z3954⟩,⟨Z768,(R Z1843 u164 164),Z2837,Z4046⟩,⟨Z969,(R u121 Z2100 121),(R u62 (R u57 Z3106 57) 62),Z969⟩⟩,⟨⟨(R u7 Z315 7),Z1338,(R u107 Z2420 107),Z3645⟩,⟨Z540,Z1589,(R u60 Z2664 60),(R Z3974 u14 14)⟩,⟨Z802,(R u101 Z1891 101),Z2908,Z4070⟩,⟨Z1022,Z2168,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1174 71),(R u107 Z2251 107),Z3300⟩,⟨Z386,Z1422,(R u57 Z2503 57),Z3854⟩,⟨Z599,(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),(R Z4006 u22 22)⟩,⟨Z899,(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121),Z4122⟩⟩,⟨⟨(R u65 Z71 65),Z1219,(R u101 Z2320 101),Z3385⟩,⟨Z469,(R u94 Z1528 94),Z2590,Z3928⟩,⟨(R u7 Z722 7),Z1759,(R Z2803 u126 126),(R Z4027 u26 26)⟩,⟨(R Z938 u3 3),Z2050,(R u60 (R u57 Z3001 57) 60),Z4161⟩⟩,⟨⟨Z183,(R u121 Z1268 121),Z2373,Z3495⟩,⟨Z496,Z1559,Z2648,(R Z3960 u14 14)⟩,⟨Z778,Z1850,Z2850,Z4054⟩,⟨(R (R Z995 u28 28) u148 148),Z2117,(R u57 Z3117 57),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1362 u28 28) u155 155),Z2437,Z3663⟩,⟨Z555,Z1595,Z2674,(R Z3980 u22 22)⟩,⟨(R u1 Z817 1),(R u101 Z1898 101),(R u57 Z2919 57),Z4078⟩,⟨Z1067,(R u107 Z2218 107),(R (R Z3232 u64 64) u191 191),Z1067⟩⟩⟩,⟨⟨⟨Z35,Z1189,(R u107 Z2258 107),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u1 Z396 1),Z1428,(R u121 Z2525 121),(R Z3898 u14 14)⟩,⟨Z635,Z1729,(R u62 Z2755 62),(R Z4011 u22 22)⟩,⟨Z904,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1224,(R u62 Z2332 62),Z3415⟩,⟨Z476,(R u94 Z1534 94),Z2594,(R Z3941 u22 22)⟩,⟨(R u71 Z740 71),Z1765,Z2815,(R Z4033 u26 26)⟩,⟨Z947,Z2057,(R u57 Z3014 57),Z947⟩⟩,⟨⟨Z187,(R u121 Z1276 121),Z2392,Z3522⟩,⟨Z522,Z1565,(R u60 Z2652 60),(R Z3964 u14 14)⟩,⟨Z788,Z1870,Z2862,Z4059⟩,⟨Z1002,Z2145,(R u121 Z3142 121),Z1002⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1366 u28 28) u155 155),(R (R Z2460 u64 64) u176 176),Z3670⟩,⟨(R (R Z572 u28 28) u140 140),Z1603,Z2680,Z3986⟩,⟨(R u65 Z845 65),(R u37 Z1906 37),(R u57 Z2923 57),Z4096⟩,⟨(R u7 Z1135 7),(R u107 Z2222 107),(R (R Z3236 u64 64) u191 191),(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1149 7),(R u60 Z2237 60),Z3259⟩,⟨(R u7 Z342 7),Z1388,Z2485,Z3756⟩,⟨Z586,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2692,Z3994⟩,⟨Z868,(R u101 Z1932 101),(R u57 Z2928 57),Z4108⟩⟩,⟨⟨(R u1 Z45 1),Z1202,Z2276,Z3322⟩,⟨Z436,(R Z1443 u124 124),(R (R Z2562 u58 58) u178 178),Z3908⟩,⟨(R u94 Z695 94),Z1750,(R Z2776 u22 22),(R Z4018 u26 26)⟩,⟨Z910,Z2022,(R u121 Z2944 121),Z4147⟩⟩,⟨⟨Z160,Z1229,(R Z2351 u14 14),Z3443⟩,⟨Z481,(R (R u94 Z1550 94) u126 126),Z2641,Z3947⟩,⟨(R u71 Z751 71),Z1825,Z2832,Z4040⟩,⟨Z961,(R u57 Z2074 57),(R u121 Z3040 121),Z961⟩⟩,⟨⟨Z287,(R u94 Z1326 94),(R u107 Z2414 107),Z3633⟩,⟨Z531,Z1585,(R u60 Z2658 60),(R Z3970 u14 14)⟩,⟨Z797,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z2885 u64 64) u184 184),Z4067⟩,⟨Z1019,Z2165,(R u62 Z3166 62),Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1167 71),(R u60 Z2242 60),Z3263⟩,⟨(R u71 Z367 71),Z1392,(R u57 Z2490 57),Z3820⟩,⟨Z596,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),(R Z4002 u22 22)⟩,⟨Z894,(R u101 Z1937 101),(R u121 Z2932 121),Z4114⟩⟩,⟨⟨(R u65 Z68 65),Z1213,(R u101 Z2307 101),Z3353⟩,⟨(R (R Z461 u14 14) u26 26),(R (R Z1470 u30 30) u157 157),Z2579,Z3920⟩,⟨(R u7 Z713 7),Z1754,Z2792,(R Z4023 u26 26)⟩,⟨Z924,Z2034,(R u121 Z2982 121),Z4153⟩⟩,⟨⟨Z180,(R u57 Z1253 57),Z2366,Z3469⟩,⟨Z485,Z1556,Z2645,Z3955⟩,⟨Z775,(R Z1844 u164 164),Z2839,Z4049⟩,⟨Z970,(R u121 (R u107 Z2102 107) 121),(R u62 (R u57 Z3110 57) 62),Z970⟩⟩,⟨⟨(R u7 Z316 7),Z1341,(R u107 Z2427 107),Z3647⟩,⟨Z546,Z1591,(R u60 Z2665 60),(R Z3975 u14 14)⟩,⟨Z803,(R u101 Z1892 101),Z2909,Z4072⟩,⟨(R (R Z1046 u5 5) u22 22),Z2169,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R (R Z1046 u5 5) u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1175 71),(R u107 Z2253 107),Z3310⟩,⟨Z387,Z1423,(R u121 Z2516 121),Z3866⟩,⟨(R (R Z621 u5 5) u14 14),Z1712,(R u101 Z2734 101),(R Z4007 u22 22)⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121),Z4124⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1220,(R u101 Z2322 101),Z3386⟩,⟨Z470,(R u94 Z1529 94),Z2591,Z3932⟩,⟨(R u7 Z725 7),Z1760,Z2806,(R Z4028 u26 26)⟩,⟨(R Z943 u3 3),Z2051,(R u60 (R u57 Z3003 57) 60),(R Z943 u3 3)⟩⟩,⟨⟨Z184,(R u121 Z1270 121),(R Z2380 u126 126),Z3500⟩,⟨Z499,Z1560,(R u60 Z2649 60),(R (R Z3961 u14 14) u22 22)⟩,⟨(R Z780 u14 14),Z1865,Z2855,Z4055⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2138 u58 58) u170 170),(R u57 Z3118 57),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1363 u28 28) u155 155),Z2439,Z3665⟩,⟨(R (R Z569 u28 28) u140 140),Z1597,Z2676,(R Z3981 u26 26)⟩,⟨(R u1 Z819 1),(R u101 Z1899 101),(R u57 Z2920 57),Z4083⟩,⟨(R u94 Z1117 94),(R u107 Z2219 107),(R (R Z3233 u64 64) u191 191),(R u94 Z1117 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1191,Z2260,Z3317⟩,⟨(R u1 Z398 1),Z1431,(R u121 Z2529 121),Z3900⟩,⟨(R Z649 u69 69),Z1732,(R u62 Z2758 62),(R Z4012 u22 22)⟩,⟨Z905,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121),Z4134⟩⟩,⟨⟨Z141,Z1225,(R u62 Z2335 62),Z3417⟩,⟨Z477,(R u94 Z1537 94),(R Z2615 u179 179),(R Z3942 u26 26)⟩,⟨(R u71 Z742 71),(R (R (R Z1787 u3 3) u33 33) u43 43),Z2817,Z4034⟩,⟨Z948,Z2059,(R u121 Z3036 121),Z948⟩⟩,⟨⟨Z188,(R u121 Z1277 121),(R Z2404 u43 43),Z3545⟩,⟨(R u107 Z523 107),Z1566,Z2654,(R Z3965 u14 14)⟩,⟨Z790,(R u37 Z1873 37),Z2863,Z4060⟩,⟨Z1003,Z2152,(R u121 Z3143 121),Z1003⟩⟩,⟨⟨Z334,Z1378,(R (R Z2461 u64 64) u176 176),Z3689⟩,⟨Z573,Z1606,Z2683,Z3987⟩,⟨(R u65 Z847 65),(R u37 Z1908 37),(R u57 Z2924 57),Z4102⟩,⟨(R u7 Z1137 7),Z2223,Z3245,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1161 71),(R u60 Z2239 60),Z3260⟩,⟨(R u7 Z343 7),Z1389,Z2486,Z3757⟩,⟨Z593,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2694 u124 124),(R (R Z3999 u22 22) u26 26)⟩,⟨Z880,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4109⟩⟩,⟨⟨(R u65 Z63 65),(R Z1205 u22 22),(R u37 Z2278 37),Z3323⟩,⟨Z440,(R Z1446 u124 124),(R (R Z2565 u58 58) u178 178),Z3910⟩,⟨(R u94 Z697 94),Z1751,Z2780,(R Z4019 u26 26)⟩,⟨Z913,Z2028,(R u121 Z2945 121),Z4148⟩⟩,⟨⟨Z161,Z1235,Z2356,Z3445⟩,⟨Z482,Z1553,Z2642,Z3949⟩,⟨Z758,(R Z1839 u164 164),Z2833,Z4041⟩,⟨Z964,(R u121 (R u107 Z2093 107) 121),(R u121 (R u107 Z3041 107) 121),Z964⟩⟩,⟨⟨(R u7 Z305 7),(R u94 Z1331 94),(R u107 Z2415 107),Z3635⟩,⟨(R u107 Z535 107),Z1586,(R u60 Z2661 60),(R Z3971 u14 14)⟩,⟨Z799,(R u101 Z1889 101),Z2906,Z4068⟩,⟨Z1020,Z2166,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1171 71),(R u60 Z2243 60),Z3298⟩,⟨(R u71 Z368 71),Z1393,(R u57 Z2493 57),Z3823⟩,⟨Z597,(R u101 (R u65 Z1698 65) 101),(R u37 Z2706 37),(R Z4004 u22 22)⟩,⟨Z895,(R u101 Z1938 101),(R u121 Z2933 121),Z4118⟩⟩,⟨⟨(R u65 Z69 65),Z1215,(R u101 Z2313 101),Z3382⟩,⟨(R (R Z465 u14 14) u26 26),(R (R Z1471 u30 30) u157 157),Z2588,Z3922⟩,⟨(R u7 Z714 7),Z1755,Z2795,(R Z4024 u26 26)⟩,⟨Z926,Z2035,Z2999,Z4154⟩⟩,⟨⟨Z181,(R u57 Z1254 57),Z2368,Z3488⟩,⟨Z486,Z1557,Z2646,Z3956⟩,⟨Z776,Z1845,Z2841,Z4050⟩,⟨(R (R Z992 u28 28) u148 148),(R u121 (R u107 Z2106 107) 121),(R u62 (R u57 Z3111 57) 62),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1355,Z2432,Z3651⟩,⟨Z547,Z1592,Z2666,(R Z3976 u14 14)⟩,⟨Z804,(R u101 Z1895 101),Z2910,Z4073⟩,⟨Z1056,(R u107 Z2214 107),Z3211,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1182,(R u107 Z2254 107),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u1 Z389 1),Z1425,(R u121 Z2519 121),Z3868⟩,⟨Z626,Z1726,Z2748,(R Z4008 u22 22)⟩,⟨Z902,(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121),Z4125⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1221,Z2325,Z3388⟩,⟨Z472,(R u94 Z1531 94),Z2592,Z3938⟩,⟨(R u71 Z736 71),Z1761,Z2811,(R Z4029 u26 26)⟩,⟨Z944,Z2054,(R u57 Z3010 57),Z944⟩⟩,⟨⟨Z185,(R u121 Z1271 121),Z2382,Z3501⟩,⟨(R (R Z515 u3 3) u43 43),Z1562,Z2650,(R (R Z3962 u14 14) u26 26)⟩,⟨(R Z782 u14 14),Z1868,Z2858,Z4056⟩,⟨Z997,(R (R Z2140 u58 58) u170 170),(R u57 Z3123 57),Z997⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1364 u28 28) u155 155),(R (R Z2456 u64 64) u176 176),Z3666⟩,⟨(R (R Z570 u28 28) u140 140),Z1598,Z2677,Z3982⟩,⟨(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57),Z4086⟩,⟨Z1125,(R u107 Z2220 107),(R (R Z3234 u64 64) u191 191),Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1199,Z2262,Z3318⟩,⟨(R u1 Z401 1),Z1432,(R u121 Z2532 121),(R Z3902 u22 22)⟩,⟨(R Z651 u69 69),(R Z1734 u33 33),(R u62 Z2764 62),(R Z4013 u22 22)⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121),Z4135⟩⟩,⟨⟨Z155,Z1226,(R u62 Z2341 62),Z3424⟩,⟨Z478,(R u94 Z1538 94),(R Z2616 u179 179),Z3943⟩,⟨(R u71 Z745 71),(R (R (R Z1791 u3 3) u33 33) u43 43),Z2824,Z4037⟩,⟨Z952,Z2060,(R u121 (R u107 Z3037 107) 121),Z952⟩⟩,⟨⟨Z189,(R u121 Z1279 121),(R Z2408 u43 43),Z3610⟩,⟨Z525,Z1579,(R u60 Z2655 60),(R Z3967 u14 14)⟩,⟨Z791,(R u37 Z1876 37),(R (R Z2880 u64 64) u184 184),Z4061⟩,⟨Z1012,Z2158,(R u121 Z3144 121),Z1012⟩⟩,⟨⟨(R u7 Z339 7),Z1381,Z2482,Z3746⟩,⟨Z577,Z1614,Z2685,Z3988⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),(R u57 Z2925 57),Z4103⟩,⟨(R u7 Z1139 7),Z2234,Z3251,(R u7 Z1139 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479641 ok2479641)
