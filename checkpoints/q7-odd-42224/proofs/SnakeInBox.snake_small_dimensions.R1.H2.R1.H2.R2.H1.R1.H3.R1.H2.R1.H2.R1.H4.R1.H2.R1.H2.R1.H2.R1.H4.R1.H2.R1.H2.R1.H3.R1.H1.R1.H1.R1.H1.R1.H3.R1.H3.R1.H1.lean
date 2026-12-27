import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2446697 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11543085080) (lf 286725) (lf 286725)) (lf 1062946280693907596) (lf 990909030104334484) (lf 974947)) (node (node (lf 2214731785) (lf 12483723322) (lf 2214731785) (lf 2214731785)) (lf 101167217803412) (lf 8265136760400524181660) (lf 140204511707358)) (node (node (lf 4228128799) (lf 16107044943) (lf 4228128799) (lf 4228128799)) (lf 1859779) (lf 13208400242012121219110) (lf 3359023)) (node (lf 56627600613411) (lf 7315529805) (lf 132507057873125) (lf 3424613))) (node (node (node (lf 10000375941) (lf 92369446043676) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 136904298930377) (lf 8121147495)) (node (node (lf 3422724115) (lf 12482895930) (lf 3422724115) (lf 3422724115)) (lf 1531963) (lf 53332689952801) (lf 3482023)) (node (node (lf 15100813457) (lf 126458870415456) (lf 15100813457) (lf 15100813457)) (lf 117111478853765) (lf 136904835915945) (lf 3547567)) (node (lf 26940786663461) (lf 663631) (lf 9298240007368016167116) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 139648446742556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11216124826914795126800) (lf 68725987057755) (lf 8389615675)) (node (node (lf 116558702747780) (lf 14228676692) (lf 116558702747780) (lf 116558702747780)) (lf 8389091357) (lf 6778806307) (lf 3490065)) (node (node (lf 8338730055520019054755) (lf 138555109113976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 44535120453701) (lf 9150666052578913616040) (lf 3244363)) (node (lf 32438613270563) (lf 101553901283135817486237712) (lf 132507192090855) (lf 3506553))) (node (node (node (lf 112711552868493) (lf 139649252048936) (lf 112711552868493) (lf 112711552868493)) (lf 16174686353) (lf 139103322218715) (lf 2072701)) (node (node (lf 18143888236565) (lf 13893173320) (lf 18143888236565) (lf 18143888236565)) (lf 140200551866543) (lf 1603336999258325028) (lf 3178789)) (node (lf 125906229436579) (lf 876623) (lf 62129722712109) (lf 3359067)) (node (lf 1053944579064430763) (lf 1744981) (lf 62129722499121) (lf 10469212167)))) (node (node (node (node (lf 1597573) (lf 1597464) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 1827033) (lf 811091)) (node (node (lf 5436088337) (lf 1474639) (lf 5436088337) (lf 5436088337)) (lf 1564839) (lf 53332690034719) (lf 1148555359906676926)) (node (node (lf 1318945) (lf 16912449615) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 1071984270166999206) (lf 3309873)) (node (lf 10847144907794593103878) (lf 100344827939109294114897932) (lf 130307900350637) (lf 3359079))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 104576584825608357357961242) (lf 25233924214)) (node (node (lf 15944596496403) (lf 125356808634426) (lf 15944596496403) (lf 15944596496403)) (lf 3959840811) (lf 12986944728738600452128) (lf 3211529)) (node (node (lf 2885984291) (lf 139653010145376) (lf 2885984291) (lf 2885984291)) (lf 125908377182341) (lf 132506789388457) (lf 3342661)) (node (lf 1333091880732508196) (lf 1712335) (lf 1957999) (lf 3457393))) (node (node (node (lf 110512261111941) (lf 11274838056) (lf 110512261111941) (lf 110512261111941)) (lf 11879702697) (lf 53332555767885) (lf 8255266875)) (node (node (lf 153933775577108) (lf 15302418532) (lf 153933775577108) (lf 153933775577108)) (lf 1564735) (lf 15772459235) (lf 3408153)) (node (lf 55528357404707) (lf 1477220814650114056) (lf 109412288176133265261609002) (lf 3457357)) (node (lf 10994736874783114616866) (lf 132506252353741) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 647185) (lf 13087637548) (lf 647185) (lf 647185)) (lf 1482931) (lf 139103053766813) (lf 139105000063196)) (node (node (lf 88521223397525) (lf 131954818023496) (lf 88521223397525) (lf 88521223397525)) (lf 12752191648) (lf 130307766132901) (lf 3211559)) (node (lf 99517145063557) (lf 1679555) (lf 68727060930661) (lf 3277151)) (node (lf 7315267629) (lf 1531274456545771588) (lf 1657386792661942320) (lf 1597447)))) (node (node (node (node (lf 4630585349) (lf 14227767320) (lf 4630585349) (lf 4630585349)) (lf 7449468971) (lf 14564368585) (lf 2056419)) (node (node (lf 11879456909) (lf 15302295652) (lf 11879456909) (lf 11879456909)) (lf 16711622837) (lf 15101321435) (lf 3227907)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (lf 55531042021381) (lf 132506789404901) (lf 3195197)) (node (lf 11745435815) (lf 14832738501) (lf 132507057823917) (lf 3359083))) (node (node (node (lf 319495) (lf 13892812828) (lf 319495) (lf 319495)) (lf 26941189365801) (lf 14832853147) (lf 16712007896)) (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (lf 138001260044443) (lf 1013431976714764496) (lf 3326221)) (node (node (lf 87650737709102135901454371) (lf 138553766936676) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412670170696942895236) (lf 136905372803273) (lf 3375433)) (node (lf 1333091880732491784) (lf 1712209) (lf 69826572574823) (lf 3359091))) (node (node (node (lf 109962438189188) (lf 13892911144) (lf 109962438189188) (lf 109962438189188)) (lf 97318390276241) (lf 53332555702301) (lf 16980599003)) (node (node (lf 50031738724379) (lf 16107724912) (lf 50031738724379) (lf 50031738724379)) (lf 1564859) (lf 15772442787) (lf 3195163)) (node (lf 55528357404677) (lf 7969930299079227113608) (lf 15906726059) (lf 3342673)) (node (lf 129204361732267) (lf 132506252353681) (lf 9372026984762366017742) (lf 3473789))) (node (node (node (lf 647199) (lf 116559775957036) (lf 647199) (lf 647199)) (lf 1466531) (lf 139103322218701) (lf 16980476124)) (node (node (lf 121506572230805) (lf 14227767375) (lf 121506572230805) (lf 121506572230805)) (lf 1597507) (lf 8707908163813707907236) (lf 3408169)) (node (lf 125906229502117) (lf 1925327) (lf 68727060930605) (lf 3408225)) (node (lf 130304007577771) (lf 1531274456545656852) (lf 132507057856689) (lf 15033171975)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16107044888) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 91277957943850287122169894) (lf 16711885001) (lf 1859763)) (node (node (lf 11879587985) (lf 16912908412) (lf 11879587985) (lf 11879587985)) (lf 12416622761) (lf 1144037465621479630) (lf 3326211)) (node (node (lf 10625756950164884652048) (lf 136353669906516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 117111747322053) (lf 136905372803303) (lf 3326269)) (node (lf 15503515811) (lf 14832738445) (lf 139104127590605) (lf 3211631))) (node (node (node (lf 40133852209157) (lf 126454307012636) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672361) (lf 16846119067) (lf 2056315)) (node (node (lf 117108525670533) (lf 1695811) (lf 117108525670533) (lf 117108525670533)) (lf 1126004372998013082) (lf 1013430876934635680) (lf 3260687)) (node (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (lf 12027736546106338197510) (lf 9150666052579048063144) (lf 3490121)) (node (lf 8560118005452542083208) (lf 53331750363153) (lf 69826438324271) (lf 3408249))) (node (node (node (lf 9887797121271134789636) (lf 126455112319016) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030833297) (lf 68725718556701) (lf 17114816699)) (node (node (lf 12483526811) (lf 16913031292) (lf 12483526811) (lf 12483526811)) (lf 2089151) (lf 59930162520101) (lf 3293473)) (node (lf 99517145063587) (lf 8560262142083443753096) (lf 9224444023324234498218) (lf 3424597)) (node (lf 102816082649251) (lf 12470404363979179180050) (lf 9372022478413690945710) (lf 3408255))) (node (node (node (lf 1695889) (lf 131952938975276) (lf 1695889) (lf 1695889)) (lf 101167217918116) (lf 121510330736797) (lf 14093884496544902529086)) (node (node (lf 990879889489084564) (lf 15301640271) (lf 990879889489084564) (lf 990879889489084564)) (lf 811075) (lf 1892455) (lf 3522857)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 59930162339885) (lf 3514795)) (node (lf 97318390243469) (lf 121510330671253) (lf 1085498367919390896) (lf 16912449543))))) (node (node (node (node (node (lf 286739) (lf 1474584) (lf 286739) (lf 286739)) (lf 1062944631225090188) (lf 990910679573102740) (lf 974931)) (node (node (lf 3288473609) (lf 1474627) (lf 3288473609) (lf 3288473609)) (lf 1564857) (lf 9298167940976811278492) (lf 140204511707326)) (node (node (lf 6375612447) (lf 16107823216) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 13208400238163494748198) (lf 3440943)) (node (lf 56628003282983) (lf 6241755205) (lf 139104396091627) (lf 3457381))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (lf 11745452199) (lf 1117015867454554312) (lf 8523800679)) (node (node (lf 5570207763) (lf 13893058618) (lf 5570207763) (lf 5570207763)) (lf 4228341811) (lf 53332555735073) (lf 3514795)) (node (node (lf 123156108116112) (lf 131956428636256) (lf 123156108116112) (lf 123156108116112)) (lf 125907571875973) (lf 128108608430249) (lf 3178821)) (node (lf 22542605918217) (lf 647239) (lf 8855504637150434525356) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 94569274638376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318524526761) (lf 53332555816989) (lf 8523833451)) (node (node (lf 116560313360516) (lf 15033172035) (lf 116560313360516) (lf 116560313360516)) (lf 8388976669) (lf 7181492323) (lf 3391763)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 44535120453641) (lf 1925227) (lf 3260747)) (node (lf 58827831877675) (lf 123709085556937) (lf 140203907735787) (lf 3539321))) (node (node (node (lf 95118293049477) (lf 12081004588) (lf 95118293049477) (lf 95118293049477)) (lf 8855234388183685070992) (lf 123709890977949) (lf 8389501021)) (node (node (lf 2214830101) (lf 116561655005256) (lf 2214830101) (lf 2214830101)) (lf 17114325167) (lf 13134568224772871192612) (lf 3227941)) (node (lf 99517413531813) (lf 876611) (lf 68726792478821) (lf 3178845)) (node (lf 1053944579064422562) (lf 51132995624981) (lf 1657386792662171728) (lf 11274616839)))) (node (node (node (node (lf 1597603) (lf 13422362648) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 1777863) (lf 811059)) (node (node (lf 5436219409) (lf 1695924) (lf 5436219409) (lf 5436219409)) (lf 104465954128038) (lf 69825498701855) (lf 3162371)) (node (node (lf 53328528793629) (lf 16913129596) (lf 53328528793629) (lf 53328528793629)) (lf 46734143692805) (lf 1044962122311188646) (lf 3326257)) (node (lf 96218610196643) (lf 14027432133) (lf 139104127639725) (lf 3408231))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 14967087323) (lf 25233924214)) (node (node (lf 46730922074131) (lf 126456320278586) (lf 46730922074131) (lf 46730922074131)) (lf 94905178124557991190806554) (lf 1585320401457250336) (lf 3227913)) (node (node (lf 3422855203) (lf 126459138850916) (lf 3422855203) (lf 3422855203)) (lf 8412670172896167502018) (lf 136904835899593) (lf 3211591)) (node (lf 10920688686960707141640) (lf 1695943) (lf 62129856929895) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 68725987057749) (lf 8255135803)) (node (node (lf 153933305774088) (lf 15435874371) (lf 153933305774088) (lf 153933305774088)) (lf 69823216705583) (lf 15369789603) (lf 3424537)) (node (lf 24741763391493) (lf 1477224663142154248) (lf 16040960235) (lf 3178833)) (node (lf 10994736881380318601250) (lf 132506252353737) (lf 140203773485287) (lf 3391869))) (node (node (node (lf 253959) (lf 109962706092076) (lf 253959) (lf 253959)) (lf 12550840499) (lf 123709890928845) (lf 16980590828)) (node (node (lf 88521223397517) (lf 136352864600136) (lf 88521223397517) (lf 88521223397517)) (lf 12752126112) (lf 130307497435301) (lf 3227943)) (node (lf 125906229469349) (lf 1794253) (lf 62129722662989) (lf 3318163)) (node (lf 7315234853) (lf 1531274456545771540) (lf 1657386792527724592) (lf 13422362631)))) (node (node (node (node (lf 2483200005) (lf 15033171992) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 16711885013) (lf 2056403)) (node (node (lf 10805715081) (lf 15436513382) (lf 10805715081) (lf 10805715081)) (lf 1515689) (lf 140202833862875) (lf 3252619)) (node (node (lf 53328528777233) (lf 125358553464916) (lf 53328528777233) (lf 53328528777233)) (lf 97926090784102505085681668) (lf 136904835916005) (lf 3244349)) (node (lf 15503532199) (lf 15906480325) (lf 139104396091597) (lf 3391851))) (node (node (node (lf 581639) (lf 116558702215196) (lf 581639) (lf 581639)) (lf 62125695688749) (lf 16846151899) (lf 16712007864)) (node (node (lf 46730922074117) (lf 139650460008506) (lf 46730922074117) (lf 46730922074117)) (lf 855786745484361882) (lf 1013431976714764448) (lf 3162383)) (node (node (lf 11208532131) (lf 139653278580836) (lf 11208532131) (lf 11208532131)) (lf 8412670172895966150788) (lf 136905372803241) (lf 3408201)) (node (lf 128105521160357) (lf 53331750395977) (lf 62129856897071) (lf 3391859))) (node (node (node (lf 24740957888517) (lf 116559507521576) (lf 24740957888517) (lf 24740957888517)) (lf 132503030833321) (lf 68725987057693) (lf 16980598971)) (node (node (lf 50031738740763) (lf 16643981379) (lf 50031738740763) (lf 50031738740763)) (lf 12819325103) (lf 8634112179769926238370) (lf 3359007)) (node (lf 10773096719422698307588) (lf 8560226109437932765320) (lf 16846282987) (lf 3277139)) (node (lf 102815948431523) (lf 8855446076609906966672) (lf 8855513644349823500462) (lf 3506557))) (node (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 12550824099) (lf 123709890863261) (lf 2089087)) (node (node (lf 88521223348365) (lf 14228774996) (lf 88521223348365) (lf 88521223348365)) (lf 565315) (lf 1044961022799544484) (lf 3424553)) (node (lf 125905692565637) (lf 1794243) (lf 62129722466349) (lf 3440993)) (node (lf 95119232770189) (lf 119311307530437) (lf 1085498367919587536) (lf 15301640199)))) (node (node (node (node (lf 10000343173) (lf 16643981336) (lf 10000343173) (lf 10000343173)) (lf 11879702699) (lf 123709622493385) (lf 1728691)) (node (node (lf 14027071633) (lf 17047126142) (lf 14027071633) (lf 14027071633)) (lf 16711622837) (lf 1843297) (lf 3350935)) (node (node (lf 10805813393) (lf 138552693194836) (lf 10805813393) (lf 10805813393)) (lf 125907840344261) (lf 132506789404873) (lf 3162431)) (node (lf 15503581351) (lf 15906480269) (lf 139104127590573) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 131951865233436) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672337) (lf 9224371956933029675162) (lf 8523849851)) (node (node (lf 117110136348821) (lf 1597519) (lf 117110136348821) (lf 117110136348821)) (lf 1126002723126591642) (lf 1859683) (lf 3293455)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (lf 15503794375) (lf 8855486620552901755048) (lf 3539273)) (node (lf 8560118009301034123400) (lf 62127843385361) (lf 69826438291503) (lf 3424633))) (node (node (node (lf 95117487743109) (lf 131952670539816) (lf 95117487743109) (lf 95117487743109)) (lf 11879653521) (lf 105181121531399715726917660) (lf 16846250171)) (node (node (lf 14631010459) (lf 17046683715) (lf 14631010459) (lf 14631010459)) (lf 17114325167) (lf 59930162274341) (lf 3326241)) (node (lf 125905424130211) (lf 647245) (lf 1941613) (lf 3473749)) (node (lf 129205167055019) (lf 1745107) (lf 1974385) (lf 3441023))) (node (node (node (lf 1695919) (lf 136350985551916) (lf 1695919) (lf 1695919)) (lf 101167217918100) (lf 139103053717661) (lf 14093884496544902398014)) (node (node (lf 990879889489084556) (lf 15302516836) (lf 990879889489084556) (lf 990879889489084556)) (lf 1614019) (lf 61029808136231) (lf 3260715)) (node (lf 8412526037914533249156) (lf 1679437) (lf 68726792233005) (lf 3539297)) (node (lf 130304007577765) (lf 990910679573217476) (lf 1085498367650955440) (lf 17046683655))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723864) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1062946280693858444) (lf 14967054547) (lf 1007715)) (node (node (lf 5435957257) (lf 1597620) (lf 5435957257) (lf 5435957257)) (lf 1515687) (lf 1826911) (lf 140204511576254)) (node (node (lf 6375858207) (lf 16643981391) (lf 6375858207) (lf 6375858207)) (lf 46734412161093) (lf 13208400242012120989734) (lf 3178801)) (node (lf 56628003266595) (lf 7315497029) (lf 132507057873069) (lf 3506533))) (node (node (node (lf 13221601413) (lf 12080873500) (lf 13221601413) (lf 13221601413)) (lf 12819226795) (lf 1794139) (lf 2039929)) (node (node (lf 10109185075051814354963) (lf 116560715481146) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 4228341803) (lf 1585320401457348688) (lf 3522821)) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (lf 125908377247941) (lf 136905372803301) (lf 3195205)) (node (lf 26940786663433) (lf 778319) (lf 9298240007368015970476) (lf 3408241))) (node (node (node (lf 92918464454789) (lf 12080971816) (lf 92918464454789) (lf 92918464454789)) (lf 11879702701) (lf 68725718605909) (lf 8523833435)) (node (node (lf 18143619751945) (lf 15033983072) (lf 18143619751945) (lf 18143619751945)) (lf 173726729863196) (lf 6913024035) (lf 3490067)) (node (node (lf 24741763391523) (lf 139654889193596) (lf 24741763391523) (lf 24741763391523)) (lf 44535120437257) (lf 7449976939) (lf 3293515)) (node (lf 32438747488291) (lf 132505178579145) (lf 140203907735783) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 102266124582956) (lf 112711552966797) (lf 112711552966797)) (lf 3959840803) (lf 139103053766869) (lf 1711436586065690716)) (node (node (lf 6241394717) (lf 123158724870216) (lf 6241394717) (lf 6241394717)) (lf 104465954111648) (lf 1603340847750348836) (lf 3309861)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 59930565189677) (lf 3277149)) (node (lf 1417261) (lf 46734814781461) (lf 1657386792662171696) (lf 11543085063)))) (node (node (node (node (lf 13020446852) (lf 647192) (lf 13020446852) (lf 13020446852)) (lf 7449485359) (lf 122060287918278) (lf 679987)) (node (node (lf 82209907429036952849055752) (lf 14228553812) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1515701) (lf 69825364451359) (lf 3187075)) (node (node (lf 53328528793625) (lf 17046683727) (lf 53328528793625) (lf 53328528793625)) (lf 55530236715013) (lf 1071984270166769830) (lf 3359035)) (node (lf 11342766243) (lf 14832771277) (lf 139104396091621) (lf 3424615))) (node (node (node (lf 7231862348606289805445) (lf 109961632350236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715651750) (lf 14832853203) (lf 25233924214)) (node (node (lf 46731190509587) (lf 131953878499386) (lf 46731190509587) (lf 46731190509587)) (lf 105015911211163) (lf 1585320401323032608) (lf 3326217)) (node (node (lf 6644080675) (lf 131956697071716) (lf 6644080675) (lf 6644080675)) (lf 7822338331541218279556) (lf 136904835899561) (lf 3227975)) (node (lf 1333088032240467976) (lf 1827023) (lf 69826572574827) (lf 3506545))) (node (node (node (lf 92368641532036) (lf 109962437656616) (lf 92368641532036) (lf 92368641532036)) (lf 16174686383) (lf 53332555767837) (lf 17114833147)) (node (node (lf 153933775577096) (lf 15436636262) (lf 153933775577096) (lf 153933775577096)) (lf 69823216705567) (lf 15772475619) (lf 3490073)) (node (lf 55528357437477) (lf 1477224663142137864) (lf 15906726115) (lf 3211601)) (node (lf 96218878664867) (lf 123709085524113) (lf 140203773485231) (lf 3416479))) (node (node (node (lf 385031) (lf 11543371820) (lf 385031) (lf 385031)) (lf 12148170915) (lf 139103322218709) (lf 16980590812)) (node (node (lf 121506840682651) (lf 138551887888456) (lf 121506840682651) (lf 121506840682651)) (lf 104465954111648) (lf 1062977070778040516) (lf 3309863)) (node (lf 125905424130181) (lf 1925325) (lf 62129722662957) (lf 3342687)) (node (lf 90673421184014633310388236) (lf 1531270608053633044) (lf 132507192107241) (lf 1695751)))) (node (node (node (node (lf 4630683653) (lf 15301640216) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 15101272265) (lf 2056371)) (node (node (lf 11879456905) (lf 16107602032) (lf 11879456905) (lf 11879456905)) (lf 2039993) (lf 17114603743) (lf 3285391)) (node (node (lf 53328528744465) (lf 126458065109076) (lf 53328528744465) (lf 53328528744465)) (lf 97926681079912863791333380) (lf 128108608659657) (lf 3277117)) (node (lf 11745419427) (lf 13758931085) (lf 139104396091565) (lf 3441003))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 14967070875) (lf 16711876792)) (node (node (lf 46731190509573) (lf 13422362691) (lf 46731190509573) (lf 46731190509573)) (lf 1126004372998078634) (lf 1013431976714698912) (lf 3211535)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (lf 1630279) (lf 132506789159081) (lf 3424585)) (node (lf 6789194545579406164104) (lf 62128917192781) (lf 69826572574767) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 123156577386536) (lf 42334217805837) (lf 42334217805837)) (lf 11879686289) (lf 68725718556749) (lf 17114816747)) (node (node (lf 10404224882845128286226) (lf 16644595832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 17114325179) (lf 1876069) (lf 3178785)) (node (lf 10773348923200854310916) (lf 8560262138234951729288) (lf 16040943787) (lf 3342675)) (node (lf 129204227498147) (lf 6107603027) (lf 9372026984762365821102) (lf 3359103))) (node (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 99517816152213) (lf 139103322218653) (lf 69827243663455)) (node (node (lf 121506840682645) (lf 15033172047) (lf 121506840682645) (lf 121506840682645)) (lf 581699) (lf 1062975421309026468) (lf 3457321)) (node (lf 125906229436549) (lf 1925315) (lf 68726792429645) (lf 3473761)) (node (lf 130303739125925) (lf 121510330785989) (lf 1085498367919587504) (lf 15435874311)))) (node (node (node (node (lf 11074084997) (lf 16912449560) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 136904298930389) (lf 137454121795762)) (node (node (lf 7674638256168252833928) (lf 13087752250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136901614280873) (lf 53332690051153) (lf 3416479)) (node (node (lf 123705863938193) (lf 139652204838996) (lf 123705863938193) (lf 123705863938193)) (lf 112713432342661) (lf 132506789404841) (lf 3277119)) (node (lf 1035923583082487970) (lf 8707854109071898083468) (lf 130307497500845) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 136349911810076) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 1810525) (lf 8389615723)) (node (node (lf 117110136283269) (lf 1695939) (lf 117110136283269) (lf 117110136283269)) (lf 3959791645) (lf 6913040483) (lf 3326223)) (node (node (lf 12013887651) (lf 138554572243056) (lf 12013887651) (lf 12013887651)) (lf 1035941177416278210) (lf 9150634525732254580904) (lf 3162443)) (node (lf 8560118009301034107016) (lf 62128917192721) (lf 110620845065368920025317422) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 136350717116456) (lf 95118293082253) (lf 95118293082253)) (lf 16174686377) (lf 105181121517887267174711324) (lf 16846119099)) (node (node (lf 14631256219) (lf 17047249022) (lf 14631256219) (lf 14631256219)) (lf 12819325103) (lf 1603340847750594628) (lf 3359011)) (node (lf 99517413499043) (lf 745549) (lf 62129722712165) (lf 3490133)) (node (lf 129205167022243) (lf 14698586323) (lf 62129856946257) (lf 3473791))) (node (node (node (lf 13825851536) (lf 138550008840236) (lf 13825851536) (lf 13825851536)) (lf 828761849185206420) (lf 139103053652125) (lf 14093884496544365527102)) (node (node (lf 990879889489035404) (lf 15435874383) (lf 990879889489035404) (lf 990879889489035404)) (lf 1630403) (lf 65427854647335) (lf 3309867)) (node (lf 1368103) (lf 5436448837) (lf 110016382146554406048989228) (lf 3375461)) (node (lf 792728653582860428) (lf 990910679573217428) (lf 1085497268139327664) (lf 10469212184))))) (node (node (node (node (node (lf 1335429) (lf 548888) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 1777875) (lf 1007699)) (node (node (lf 3288604689) (lf 13423247432) (lf 3288604689) (lf 3288604689)) (lf 1564851) (lf 69825498701915) (lf 140203706269886)) (node (node (lf 10551960982613844549658) (lf 16644694136) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 55530505183301) (lf 1071984270166999238) (lf 3211569)) (node (lf 10846892702916925472774) (lf 7315628109) (lf 139104127639781) (lf 3539301))) (node (node (node (lf 11074183301) (lf 102265050841116) (lf 11074183301) (lf 11074183301)) (lf 16040452267) (lf 6376104027) (lf 25233924214)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (lf 4228341787) (lf 1585320401457348640) (lf 3547567)) (node (node (lf 2617548835) (lf 138553498501216) (lf 2617548835) (lf 2617548835)) (lf 125907840311429) (lf 132506789388489) (lf 3227973)) (node (lf 26940786647049) (lf 909391) (lf 9298226494919463764140) (lf 3441009))) (node (node (node (lf 110510650499205) (lf 102265856147496) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849709) (lf 51133398294557) (lf 8523833403)) (node (node (lf 1261025489527668744) (lf 15301640259) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 173731159048220) (lf 15504023779) (lf 3375385)) (node (lf 55528088969251) (lf 1477224663142154308) (lf 7449960491) (lf 3342667)) (node (lf 10994520702001000833058) (lf 114912724066449) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 139271) (lf 11543273516) (lf 139271) (lf 139271)) (lf 3959840787) (lf 121510733455517) (lf 139105067180253)) (node (node (lf 6241361941) (lf 125357748158536) (lf 6241361941) (lf 6241361941)) (lf 12752191664) (lf 130307766132963) (lf 3326245)) (node (lf 125905692598437) (lf 1695949) (lf 68726792478765) (lf 3211615)) (node (lf 3288703013) (lf 51132995510293) (lf 13577312605488510795824) (lf 1474567)))) (node (node (node (node (lf 1409359877) (lf 1695768) (lf 1409359877) (lf 1409359877)) (lf 4228243499) (lf 15101272277) (lf 13651140118577370775602)) (node (node (lf 10805715085) (lf 15033860192) (lf 10805715085) (lf 10805715085)) (lf 12416622761) (lf 12913153249393756454942) (lf 3195139)) (node (node (lf 18143888220177) (lf 17047347326) (lf 18143888220177) (lf 18143888220177)) (lf 55531042086981) (lf 1071983720075411622) (lf 3178813)) (node (lf 127004935774371) (lf 15906513101) (lf 132507057823949) (lf 3506535))) (node (node (node (lf 73735) (lf 10469629980) (lf 73735) (lf 73735)) (lf 1450033) (lf 16846135515) (lf 3080313)) (node (node (lf 15944596496389) (lf 136351925076026) (lf 15944596496389) (lf 15944596496389)) (lf 102816351084699) (lf 123710025212065) (lf 3178765)) (node (node (lf 6644097059) (lf 136354743648356) (lf 6644097059) (lf 6644097059)) (lf 8412634141899923931268) (lf 128108474212521) (lf 3342663)) (node (lf 1333091880732508168) (lf 1958095) (lf 62129856929839) (lf 3539313))) (node (node (node (lf 109960827576452) (lf 11274936360) (lf 109960827576452) (lf 109960827576452)) (lf 11879686313) (lf 68725987057741) (lf 16980599019)) (node (node (lf 1261025489527668744) (lf 16107044931) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1432179320012783646) (lf 15504007331) (lf 3522841)) (node (lf 55528088969221) (lf 8560262142083443769540) (lf 16846266603) (lf 3244369)) (node (lf 102816082665643) (lf 132505178546321) (lf 140203773452463) (lf 3441021))) (node (node (node (lf 385055) (lf 13892943916) (lf 385055) (lf 385055)) (lf 1532083) (lf 123709890928797) (lf 139105000063196)) (node (node (lf 86322065875085) (lf 139651399532616) (lf 86322065875085) (lf 86322065875085)) (lf 12349472928) (lf 1062977070778040484) (lf 3326247)) (node (lf 99517413499013) (lf 1794255) (lf 68727060930637) (lf 3375457)) (node (lf 97318390292645) (lf 12544200348022960848916) (lf 132507192107217) (lf 14227767303)))) (node (node (node (node (lf 4630814725) (lf 15435874328) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 16711950553) (lf 1859795)) (node (node (lf 14026940553) (lf 16644472952) (lf 14026940553) (lf 14026940553)) (lf 16711622825) (lf 17114587355) (lf 3293443)) (node (node (lf 10625473221738958618640) (lf 131955623329876) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 97926681115943859833552900) (lf 128108608659625) (lf 3309885)) (node (lf 127005338427555) (lf 15906611405) (lf 132507057627309) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 14698569883) (lf 136904768684216)) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (lf 1126004372998078618) (lf 1013431976446263456) (lf 3244303)) (node (node (lf 12013838499) (lf 138553901154406) (lf 12013838499) (lf 12013838499)) (lf 12027628456416746422278) (lf 136904835670185) (lf 3457353)) (node (lf 8560118009301034123428) (lf 62128917192777) (lf 69826438324327) (lf 3375481))) (node (node (node (lf 9887797112474236461060) (lf 125355600674856) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16174686381) (lf 51132995575837) (lf 17114816731)) (node (node (lf 120409073885339) (lf 16912449603) (lf 120409073885339) (lf 120409073885339)) (lf 1564847) (lf 59930162520133) (lf 3211553)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 15772442795) (lf 3391829)) (node (lf 129205167038635) (lf 5704933395) (lf 9372026984762097385646) (lf 3383707))) (node (node (node (lf 1433745) (lf 126455380754476) (lf 1433745) (lf 1433745)) (lf 101716973625493) (lf 139103053717709) (lf 14093884496544902529118)) (node (node (lf 720662262378037388) (lf 15034081376) (lf 720662262378037388) (lf 720662262378037388)) (lf 680003) (lf 1062977070777794724) (lf 3506473)) (node (lf 6641602578041397330052) (lf 1925339) (lf 68726792429613) (lf 3490145)) (node (lf 130303739125901) (lf 121510599237781) (lf 8892402629997261095088) (lf 16107044871)))) (node (node (node (node (lf 13221568645) (lf 17046683672) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 136903762026697) (lf 8523817079)) (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (lf 16711622825) (lf 53332690051105) (lf 3449251)) (node (node (lf 15100813469) (lf 125359358771296) (lf 15100813469) (lf 15100813469)) (lf 125908377215173) (lf 136904835915977) (lf 3350935)) (node (lf 1384489) (lf 1695823) (lf 139104127393965) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 138548935098396) (lf 40134926082057) (lf 40134926082057)) (lf 11215841098488869093392) (lf 53332555817045) (lf 8389615707)) (node (node (lf 98966516703364) (lf 14227767363) (lf 98966516703364) (lf 98966516703364)) (lf 8389091373) (lf 7181475939) (lf 3440913)) (node (node (lf 15235113123) (lf 139654083887216) (lf 15235113123) (lf 15235113123)) (lf 1646665) (lf 9150666052579047833768) (lf 3195211)) (node (lf 32438747504683) (lf 101553310987325458780586000) (lf 110621361574202983892762670) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 138549740404776) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 123709890978005) (lf 9372081034554964132026)) (node (node (lf 1286173) (lf 13422420040) (lf 1286173) (lf 1286173)) (lf 17114325179) (lf 1603340847750594596) (lf 3457315)) (node (lf 125905692565667) (lf 745551) (lf 68727060930667) (lf 3539285)) (node (lf 1053937981860438178) (lf 1794259) (lf 62129856946225) (lf 196615))) (node (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (lf 99517749035156) (lf 9298167940976811344076) (lf 14093884494345342271550)) (node (node (lf 2214846491) (lf 15436734566) (lf 2214846491) (lf 2214846491)) (lf 1728707) (lf 13208400242012121219142) (lf 3522861)) (node (lf 25841275035683) (lf 6241787981) (lf 110016824881924623630434348) (lf 3391845)) (node (lf 1062946280693907620) (lf 972894631594852500) (lf 1007735) (lf 11274616856))))))
set_option maxRecDepth 524288 in
private def p2446697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c20583589533193446e890f07c2193c54d498b871e0e34338453982862a6435081a914e2185413d80270c9a05f44c5819f036623bc1f088dd121e282432785390b262a6e53780c08a73193c32686110a720cec28785d5044208ac17346a18c9a2a644a186f50d421efc3174a998c9a29c40d988ef152f0a6c54ac4190c69262e538864d036623bc46e890f141218442cc831b131613d2379c7bd0de5266630a895d82d62a4a366c17104fd1a8e28884ee836719344cc894311ba243c50481b312661664538864f0c2219c44ae894b072224a442084f502d6218431787c10d461b3440f8a91816229ea4ccc64d036624cc53888dd0c2a0a444cc4a0b8c2a09ea4a7c29104f106ce326894f128606cc4b58a7092b70edc256494f8c9a253c430895b14ba207a4adc64d0c5e1efc35087370dea1ee434e877f129e21840d983090c22256c0a189f1103e24e401f81ad069205f419a850a92b729c430a895a929f29c432688dd129e2a520d9c309067e282c0d947418e820d920d9ca910c9a250c26a8a7111ba243c30a827b04fe050c0d985410c5e1ee434e87570efe138430483e9087a19fa548c64d14e22374548894f15222a56538861515270a3c13c4a91814e19344a184d511ba243c50485410b2618bc3dc869d0eae2a341f84a7595221a743dc8a930eb61a843c18a7509c12a4e1f686030c4d2a463ab877f150d2a3e4e68a809303033c4c08756951b10f43384a6b897a1372505c30914e2193446e890f1412185414d863504f609e40538143141625743388929087a2a043ab875b0d3a1a84399878309c212f449c85210a32218449f83b714d60d32505c30911ba156c2c984e5127e1dfc34e8733082e24a41db834d103e282c01f886095170c242724a89889a2a02543c4e10c120fb2542c4190c612a0e08880c895030c241f84a7f8a5a0a5c3194a7d85920a2a53dc11114f300fc0674a7789be29d6300862c94e7188449c4a718c9a226a537c94b0ce129b628b84ee94d700fc40f4a698c4218b202fc05f01f5299e29a85fc94cb06341454743864a13d20a5c14b03611a561b286950e85298e032820494c3184c18c841107f5297e111813b03c5297601f862f14b729540654a598c5e295e0648a558f82294e3bc86cc94a30c8c2794a4f8bd20d1c2d483350a1d2936519816d037213bc2798393003e0cb2525c3b706952576338866b0c9e2572524c4c7067614542854a478cfe19ac1c88a08948b1494319473d876a0ef41b280570e7a1f143574a3788ca28da521c26f05a20ada520c43101b528fe13582788e3b1ae43ce871c947b05b40dc4a3b813201f251cc32507f528de1ee8400946b131c18f851509e528ce0b6832909e5092e125807c9463160426484ec945f0b642838a2d8c221a0a4fcc64d13f128ae130824d00f928a630f8628944f0264110807c8d1b1a3439e8364944b12f426f4a07877a17aa33fc6710cda160c2c98a068347068c09381868cfb19fc2ff867c94471f3c3acc7bd0eb1288603e8a17839e285a4fac29913e9287e18f84ec943b16c42f14a1b8c2219ba50cc73f06c9285e16e82b4942b19343424a138676224a508c1d30575283e329865912892836169807c94030adc50082ba94170a744cb4a098c9e281e3288378940b0b6c03e49af889612b23c4c9af0f11280e0e981fe9403089403e49ff898e13b24fec15d04fd27ee0ae827893f3171434149f78d421efa3e8c7ab0fa127d61278163037927ce18f84f293e312f427049ef8c9a27b616c868293d71e0c3d5875a843f087c03e49e9849206440dd49e792aa1dfa4f2c24900f9278e2f584e513c31e944efc7cd0efd27760ac827893b709b413c49d98b2a19aa4ebc3dd07f91a7e256869f0ee5275633586710c9e25824e9c59104ae0f2c2fe49d18676142a4e7c44d07e11b463e386d0939b12b44cfc99f0ead272e1278163053206d24e4c24f04ba21e24e3c7b90c5927162cd866a93870fb44e0c95f0f712306460800c8f031ef43c0489d913a003237dc79d0df526fe12e85f4937b22442938894937709742fd49b9852218d24dbc6770faa1dba4dac26904f126ce1c88670936309a413f49af8fae1e8a4d6c07506ca1ad43e3873e93570a444d4c4130c690fce30b83f309e5269e2928630934b11ec33649a38c9a19aa4d0c5130c651dde3bc8776933f1f343b8499d92e21e924cdc7d50f451e363de878c9333262c13c47d58fae1f524cbc94f04f12656329861c93271ef43dd4991898e145c284498f92ce1eda4c6c5b10bc9262e0b08175001926261ed861c930f11ec33749858ab619aa4c1c3db081926063e686c88f631ec4307497f817609fa4bec05d04091af6397869b80ea1a6c35e497b88a6129a4bcc11b00f925de18183ec92eb16440b884ee8ebb1a8c3ae49698a6625a24b9c205040204d40f149718f9a1f2a4b7c3d1096925b614c82e692d70a443194969853a18ca4b3c7d70f11259629986328d27001403a868f0f8e1ad2348c0050d261a424b1c7ab0f052586232847706f1257e3e6875692bb1184238837892b7029c13f4959800a0d9434887b50e81255e3e589558f9a1ee2382c6b30f8a1c124a9c16304f10ab6156820092a3047c175494f82b205a4006494d8a3a064c0dd437586ea00324a5c46908fa0de24a4c3b508a212b24a3c31f07f5) (q (ReplayFast.packedGroup 6 0x241bc400d91a200323cac8c500191e4e46c800c8f232024006477991aa00323b5c88500191d86466800c8eab20ac0064753919200323a4c8dd00191d16425800c8e7321a40064737916e003239ac8bd00191cb645d800c8e3f1fa4006437386e6003217ec2fd00190bc6178800c85ff0bfc006436986d2003217dc2fb00190c06180800c8d331c7c34c47198e3e1c62385c71f0e151bbe38f86ee8dcf1c7c37346db8e3e1b6a358c71f0d611ab638f86ac86cb1dac1b240758ed601d2002c76b00091b663b586d88dd71ed437546e38f6a1b8a392c7b50e591c863e38a188d1f1f1c347471b8f8e1c92388c7c70e211a963e286a48e071f1438d40198e42006237cc7210df11bfe39086fe8e031ef439a460f8f9a183a361c7cd0d851ade3e686b6814b1de405246b38ef21aca36fc7790e710e263d583888d771eac35d46dd8f561ea2369c7ab0e6d1b163eb86c488531f5c21446bf8fae1afa098c7d70261041e3eb81068c1f1ecc30745498f2a1522362c7910a911b0e3c9854888531d8421443d98eaa0f62360c75307b10e263a4838886cb1d141b242198e06086235fc701043104c636e81308d771b7c09841078da6041a052c6c501491ade36180a4811b1afc04646b38d82023203ac6bb00e91a9635980748d2f1adc03a40198d4a0062002c69700091a6634c80048e7b0e8439e4a4d80122932510c26f14411cfe1d3873e95530be45544a4785f6291a565c535159513c628b84f092ab0f744aa41a3805e068a50bc26f142d27f613689fc93d30a4c4f449d38a4e274a0c4c0310311061e018818687b30bdc1ec43c187420f0218ac2f3062916f61d385bc8b7f0e9c2df448f874a123a18bc2f3062d0c4e1798312808700bc0214041805e010219cc03306710cde0198336877f0e841df4a27875e289a59ec3ad147527ee13689fa865b0bec19643d387520f4a2e9c3af0ba512661d6849886570bec195432f85f60cba198c2fb066117461d785d08bab0ebc2ea45d7875e175a269c30109a517661d785d8867b0bf419e4acf844e2b3a520c0f114812cee2d88b39897a140259bc33b0a0d2cd62a286768d731ae403a4b2b96560baa599c6790bca08d433b85e5020a08f438ec71d059d2cae16b8add00ba03ec07e80c301ba001c013837716552cc607d8b2f886a0372596c2d905d51a3e34780049657078c0fe4b29808a06d2593c30906912c9604281b09647178c2f585ad047a26b2590c44b16352c7e3df896309c91c363eb870c843f026410f4b1d8996050258dc7cb0cc92c6601380c2962f0e3c04e47b18fae1ec258ac1d305692c4e32d82b4962307540a0473f86ca16f439f87c70f312c3e3ea87b6961b10bc215868496170e5c1cc820095b32b643428191161318541454b0784de196c0eb82b4960b18ec51489570cc909661c683970bf1091e12c824700f92c0e2c884f696030b543434aff95d20fa236ac6d500e92b1603a81170dab1acc3e286d4945b16440b384f68f3b1a34391471d8e3a01d235cc79d0d710ae62e28a2d15890ace15c861505652bf61cb847e95f7050c1024af9885e10c415b433385f60cca57bc2c905d52bd616a82ea95e7146c2e285fa95e304241754aef8b8616142fc4aed940a01f412282ea95d700d41ab4ae98c120f9427044f182ce131c2784ae7875e0eac2864ae583220a2a571c2c915c316a433c4adf885a10ac2064a738c3e29ca56ec2d700f92b6e12d89e495b31a1c34283af0c2a154c14581930ba52b5e30383e895ab15dc2b8892c95a70ddc23f4ad1876e17aa51ec52709d901260248a3c959f15540ef4acd83a60502565c25f1593012c0dd4ac78c7619ea345c7c50d160012393c7b50e4d1eee3dd87bd0f4d1aae3da86aa958b17142834ac3853a0a02560c24f05cd2afe049801b009d2af61ed840095770a6414047478e8e0d9255cc26b04fd2ade1ed841107f92556232843a8f971f2c4aa862a956b0ffc30d827e95670edc317869f8d3e1eea558c77309592abe0c88aad85a20a2a555c5ab12b12aa626184c512b12a9e22583ea954b181c1f54a6b861229aa551c3b706992a86181855b09e92a7e20b86349413060428149f785ca1c1612a824500f908fe11f870500e927563c184dc8fa3044425647838fa21e0a365c7bd0d951b3e3e180cf0d4f1a9c36746b58d6a01d24b0c64d13ee250c487864f11ba06cc48e89611412184c4ea8393153d275632681b3123a237448789d4953f104c1fd49f78c9a207c4fb890f0c9e23740d9891d12c2184c54f8401014e296254fc64d0366247446e890f14120e4c4ea4a9d897a13fa4fbc64d13ee207a537c0bb04f527de326864f0ca2194c46e890f141206cc48e896114de24a408489f694df042448788dd02222104537839b1537037407d49f7881e184c25c838b07f51bd64fb86f4953301d43a587c50d6529c629b8997883218da3bfc28f0eaf064c145469d82c62a4a29cc69d0eae1dfc29c83ea836729c430a864d036621844a5c29911ba265a350c62713ce28920d9ca710c2a06cc33fc28d04f106ce538828d036514e630484de8367193453881b30c2a09ec1f088dd121e28243278359121e23744a58a6f0cfe167c49f823910fd0d6601380c0836729c4146864d11ba243c5048a711316050c35081b1006a06cc477861504f6009c29c8a990726) (ReplayFast.packedGroup 6 0x9e40be814303511d962f58b85077a1ad222dcbf707d61d9422d4c2f8d1e1a4435a85af0e8130b60b78794985700fc0d64c298ca20372613c43f094d309601780cc9843210443f8c2101f9308e0538c1c984327f460fc0630e913076134828d04f5122624484a69837050c4d84c1987420e9c2f4437f86fe0df41f84c178d4e032260ac9930c5d304e17f83010c391f163a3868d0d321c8c13287c5062930461c283f0981f08d43df86dd0f861be401f8c0d876e06bc10a85e8981700dc00b81b08ecb0fac1c183ec88b71a543b2845a9813187c31587c3180f1a9c5f84c058dd20622214c027001903461ea80d1088e2fdc2144c0397ee123a600c0df17ff09a4146827b06b209e25f5c2c917012c8e59180c8966b0bdc17983ec9647044430f862b0f861a9c5d987b70faa2fec3238bef17d21a9438787bf0dba1ee44af8bd10d6a2c8c17b8beb058d2c8e5e88bef07d60fb422484a3093e0bcc5918b350e412ff62cd866e8ecf1d9c2474bfb8c8e040c0644bf9824a1daa5fbc3d5084e0faa5fac03b022a0332359c1150d652fce1ea843f090e10a25f8c03b0195040e08081030cf51b5636a811897df0e9c1d286768d6700ec11e83bd0d652fb61328bec979b191c2458bcc97db051c2608ae90f612fae11c8b850ac215cc3904b858bd617941da8b8497d3191c16585b50cf1286e5e984e5061e1c820fdca1b09e9017e02f885f03f62172063c851018d2f9e0b7828096c70a44319852504d219c44da866d04f616542c185930ca2009c005817883f707ec4224b5b8ad61d02063c00900161d1202fc05f123620744a08b63127a031c44c49978a62265a063c29116b62ee452286350a62146449888ed126e2e54184803f097a13843c387850d4e1b7c3ae834d07e2105c49384a3018d2a162988a8496c7226448d8b6310392f7e11782ee96c70a445ad863516c62e545ef8417124d2f96164867897bf10645ef4be3876e2a3a5f0c87d02de05743c94b6396c624c25efc8ed007e0c241db834d0e66257c4ef8b7c96c726d40ba81610f25017e5b1805f112d2f7651582ea97b716c43118676969b2d3443d4bd98676143a5ebc11117612f5606180fc97a7157425f84de97a30f5421f83ea979f16b42ae85e4979b0b3433d4a3d863628f25e5c9070ce219b42c185930ca2255202fc66d0c9e241c328895504d20a3413d8279004e017a24bc4970d01017e02f80c097930c6c28a84ec80bf0a34134890716c204cc1458add01ba017a030c06112e52f1e4cd85e4978b193c2c3866e978705d40b0877896c72d8c0fd888c9433002450c4bc1807e032a5dfc295177b1c141774bbb852a2a524c6c6710cda156c4c6896097730a543194bb7883223a25a0c00916812ed62ca858b0b3e19b4481865116a6002c0064bb3805e032a5d8ca5301912d8e5b181fb16ce22525d6c3c10e971a343a54b89816211345d68a909537277c39941fb852218cc0fd867117122a6a5d7c78709c12eb63648bab92be2a025b1cbab16c60a5431a88630ce219b43288ba71122053420b8419111e221c18489e29757176c0fd8a9a97471be43538ba295370a4431982690ce219b44da827b0c9e194427480270b460e6c54d80c09753106444f4ba78b32161c5b2c88b16c92e960a684de974709a40d8814304fa029c0654ba18a96174a5cfc9e10bc92e763bb87ac973702c422683ea9733131c28984ee972f05d45284637852218da5cac14313692e4e3238b80936b0a444da4b9182e209e25c7c5070a1608a42ea49e3847215b41db89e2971b08842e94b8b861213825c4c5f105dd2e1e0d9866c970b16b43904b838832147c31b4b818c4616c433c4b7f8e021e9a5bec309150d2d6e05380b1107e2d6c07e802305012d0e0048b4296f70ec42f54b798b2a19c24aac00912a92d364838b5316992dde243848b13592dd601d8b73822a033a5b8c03f036107060e084c502612dbe4798ab196a62ac25b6c86f10f2164c5a7c009169d2dae11c81b096d30f5c1f54b67911619c433685830b2619445b2c00b00121daa39dc6f90e752d8e44586710cda2d4c2c5859f0ca2002c3b541fb8ce219b430a829b05de07ec13c4b61816e1de25a2c8a316892d7e2b68a8a96bb01d43cf85bc96b709ec5acc26d0f252d165a98b4496972d4c5a54b5793f61e525aac3b513592d4e33686710c9e19442cf800896a314643194b4f80161ce2365c111089a1b2c5484b4d8cda19c432786510b3e25525a5c66d0ce2193c328859f1693002c3c84b4786760d425a2c66d0ce2193c328859f1687002c44e4b4180161d5259fc03f14952ac633686710c9e19442cf8a19801623024aac00b0ef1237618583f08d970edc3658ab091b308e42f548d585362252468c3a30d7a0ce2466c4f309de0e4c19646318a3218c2464c14d0361231614d827a917b172c28348bb80ba07f245bc61307f91a4e46188f50fe21a4a442c1d31626002a434c4c90c39212e13983729057035c32e8a4290131fa45858201072a10023f4c397072610023ebc26f0f9b0b7c32c82b48f8f12fc3d847c589821ec23dec27305751ed630983fe8f67186c20047ab85f610023d4c1cf03a61cd403e417b840207f42c28591001600240bd43798ca2255219ec3ab06790ce61d18338866f0e8c19b433985ea0ce219bc2f5066d002e00583788013))) (q (q (ReplayFast.packedGroup 6 0x32be6498874995b095c61c4cab907621e449680fd02e2018c13f826d001932a63f888f5118620d443987410d2203f40928ca780c61e52652cc93123d328e481883b10f232860fc80fc993b18bc3e186a71939327e1ea83e8993b2fc436dc7470db618bc630811914b116e63178c610f6e1f5430f8c9d059616e433c4c9d8daa296264dc7fb11b626b20fcc05d051a2b740fc4c99906a02dc3ca4c0f807e0d2a0fcc28103f20b923cec7c10eee322c3dc895f0f861a9c5ba879d021a303a64bc455192b15bc33246b7847a02242f545af8c5e1efc36e8c870f861a9c5d987b70e1a179435b85af0a8e099407fc10101fe0aaa649c28d04d2324613c8c8f82ea05c4646c1610e71303e3e0877719161ee44af82f70f861a9c5d983f117a2303a645c3a1074a1292607c7c30df226b43468235181e1c8c0d342f785ee0bcc1f4479d966a2f443ce8c88834f302c18a40a58c5e1ee44ef8c3b12be1f0c35387c10f6e2ecc59a86b7046a08f436a80ff14ba032c01b81a709be2f4c272860b0c02182405287c4991329e406783f1006e0c52642c62f0f7e1b743dc89710c8215a4332844508aa3214643c3a1074e178a642c62f0f72277c61d87c30d4e309452c80ab01660f9c26e82f9097e256261dc4c118751ade31787bf0dba1f0c35387b90bd6179404485af01fe297406583bf006e1d3c348826707ae1ada2d7c1190daa1b5c2d787209907131c28a84ee99032ecc59a89ac98ff21b43f28867135931e647c88c70fe626b25c3c1610e89017e02b884700be217c5c3885b188319c433685930b0619440634b878c5e217c5c3861f108a1edc3ea8be90c8e1efc36e88490fc6213c33686710c9e19442ad80c706f6262c2cf884318ea19ec33c84850b5a12d442a848716ee2f3411d8764970f2e1c4294c098942032235cc5ab09fd015e02f805711621ae444c890b164525be1648add0cf612144b74b23851a28ac177414b806e052a35cc81d123618bc3e186a70f6e1f5449e8c790c3e191c35c82cd179a040c33d8927019a121401f84b3082a23b235cc89918461ae20aac6e102a91ae648487f90c5e1edc3ea861f17d2302435c87690c8e1ee44af8b23188231d61648c7498fb185413f4c7b851a2f7a63cc945113231de16c8c75851a0ba2639c03b019931c6265830098df0cdc2814c6d899613d2635c037029e06c2634c11118cf02c452c4c658362049c0d74c63834e0332630c7c30d4e1edc3ea861f17f5317e0888a588c971a6c34b86910982051c5f684e10c92192c187874698bb06240d74c5b8b5e179262cc62109fd286e5e98a1b0ad61c8262bc0ab14b131463cc85be989309a414682d905152f662b5855d09b61d1c34c83d701560fb2558c2150d2d2a662f285eb042a2a641df4a199216002c004879280af017c02b88a50ce2286448b85930b062634328866c943320445c28a19111929f638280fd18920baa50cc6470c3e19c42ad88f111e61fbc3368ab10c2a193c3288871131a08e41bd898b0b32244c0a68a7d145224443db87c30f7212d43ea86f913be12145f481b116e2139433d803700760c4c1668a18970b25843364b4b80ba28125a4c17502c2230253ec61f0c5e1edc3ea8be90f7e1b743dc89df0f861be432388f1117e1fbc61b8a7d17a608bc11e8b770cf60b2461c4a7d97d2191c47888bf0fde2f3c0d481b102fa00ec5bb867b051a29f250cc7270d2d26364798a1880af017c02b8805170e19c430f880f0c521edc3e187bf0faa1be436e866d169620044018b4506f6164c2cc8819102a08e40a68bcf13192d16328864f101e00245a4498d901e2d2c4008c510cda193c30a86710ab6191c40687df100e176c11c85a30bd606c45c2898b010a19ec2428b77096a204a02bc05f00ae228c33686110c9e19444b08b430c3e18ac3df86dd0f861be43388b450ab6164c2cc8865115a22a411c814d131a17945b881a9115616a444f817d17b103462c6866880af034402b8b8688b7313c22d40578c3e18ac3dc89df0f6e015c05980ab0c8e1f545f786710ab6308c3f38883112a31342c185930b2a2d944318425029a139457484df061e0c2425f87c498ab08dc0d84c538076043c0674c518c8e0b2c1188679042a06a202bc6710cda193c3288057176a0af45b64bb58b2a167c3cd40578ce219b43278651189e116c2ad8bb500ae2db2627c58d0b321e6e481800b0012003222dc92d11f6164c00580090ea5015e30f862b0f72257c59a87c30d4e2ecc3db87d517f6191c5f789df0df21bfc0a68a87144a137c18783110c12130425f83eb00ae116c33b867b059616f43cd87a10dd61a6c0c482370351015e5d9843f16ea1c843a386b50d6208c40df805703d9313644a858d1121312e1e584b481a32e1c06880a70162308c412867101fa0e6c623866c9893017456e4c478c9e19445b24c45807606c2068c61f0c5e1edc3ea864717de2fa43df86dd0f72257c3e186a718122ecc5fd869b0eda2c8c62082c90ce2156c0688c43845e0baa620cc030cf503465d9869b0ea21ad459a86470bd617941bf83bf0b5a29e439080d10da92c8e31787c30d4e30245914c3f90c6167c2c58b64987b029c60e88809877051c26f4c39851a0b9261bc143186b09a433f4c33816e2272618c0df01812d26407864f0ca22d22089c11309592e16164828d0516) (ReplayFast.packedGroup 6 0x5746194b2b84ae0baa576c25705dd29f62bb8ba493a70c244dbc4dd0c120fa24bec269052221cc4da827b02ba32624bac295153d25be4db84a492a305d464648fd84f60a04136817102ea1ce23ceca9f10e51c2e41c80b70ec11c2605b87368db70e841d18c1916fe0d2a36bc6d30eb51ade13687788d270ef408a89ae8c9715a401f830908960edc332834d0e021f3a307c29505b20ba22dcc9b506c705bc0ae800c814b131c4ba40018002029444041c984aa25f2052c00100be029431d8c771165029645288a3014a21940e48b2311590a9e25f8ba4839318bc3df86dd0f7225c43db87d50ae208e433285eb08960ec445384b5090a31dc459861f18ea2b1a052c8a30391000600088030002223402f82c100020afc431888b104a029444a825716550296160882511160afc43180a50ab61c1417582d715ba017407e8201040a25cc09a802706e9029631787bf0dba0afc431888b0f7225c416088250c820d8c44782a71136325c44488830fce199422285b90c1e16b40528747014e02ac059869917f203f2307c7bf0dba1edc3ea85e5199e19e2153c2d9054e25422dcc61f11360b6424a8951096a08bc5bd43638f7225c464b888b10c6112c332855f0ad21e740538a7c8003017c00083628afb2c3c33d4363901e0afc0e48800854f0954576400180be000447982bf10e207261468bbc825f02dc460411984ca1304307400180be18bc3db87c30f721f044b386f90dbe1ddc097855b00020b0408c81c9014e198c15f8cab06c60a9c43688f918b205c466042a7814e0b0432082bf0faa0a9c6558c93194232b447d896f123d0a9e32082c112be0bdc15f85b90faa192c153857c8c97029c65582f7016602ac1c084ad021a0454062864b0fda2c8a325c70918f6083432545b98faa1a4a0e4c1190c5e1ee4097855b12be1edc3ea89670c822cd42dc83eb07e20afc30183d506060e140e4857d0d271514325c28d19422f9417445b98cc604ba1f1c26707ae183a08cc62f058204bc3db87d50c8215dc1f180a7194632cc08c8bef073e20bc436890d17ba2d2c07e41198c5e1ee416083e313be1edc320895f025e15dc05387c30d4e046405985750156158c6518cb317da321437c87d50e160f542dc83e909ae136c18487b119420a8c33c8ac7090a123410a864b0076331c0d8464b8c961a4c62587ea842b085410681a88b7315dc153c2a7194104662bb85750ac6190422584450b72029c64280b301561c843a086d706c62fb4348806700d6046461243e3825e15d42b185770c5e1f043bb87b912be1f0c35386f90f6e1f544b3864107c60fac1f88cc50c0618241ea83090d6e0e8c1d3807100e6322c5f784ff11f91ade31787b912be0fac1ea87c30df21a9c6628b3517661edc3a08cc31902318465043e3825e15dc2ba8563089611141f185b9873e2c8c48043e38c5e1ee44af8b35193a3282000c0010ae202c42b48cae86c731dc61040018ade15c42b4855f0ab618bc3dc895f0f861a9c3db89670e1a190459a86630f3a0fac1f882c10c1a0f5418181c917e200020e4c86d11f2316407fc17109e900061f8872106ca1a3436b86fd0e46322408c806f14ba03fc18a8001039104be31787c10dbe1ee44b889df0f861be43db87d50c82199415f82c10896111422a83630b721b6c05380ab01660f9c1f18ca9190a1adc6598cab199a274c3a0869104ca1ec4554812f025a06a462d822f05d62f946504c5b841a1cfa4e9c3a1074621b447c834713a6237a36dc62f0f861a9c5f8862f0f7232cc4af8b350f6e1f546508bef0db523f66408c7f11ea240448688df11fa095c1e58af28b7318bc3dc89df0b72029c1f38ccb18b5333e1178af6999b00cc01787f10fca1fcc1a489d30fd5332e25f84dc8b7318bc3e186a717e216e2659c61f194116e631787c30d4e2ecc1b085b919430a3463b82ef10fe095c49f43638c5e1ee44b886410cca0b0415f89df06c6029405383e70d6e32ba642c8b910ce328441446b798361392052c62f0f7e1b7464387b912e219043328455088a112c160895f0f861a9c3db8967166a296465987210d1a029435b872b0dae1d343cc8723023201bc52e80cb066e0efc01b85e30bd60c542df81a507da1884304850286c70b0415f8c8506c632be0538c5a98f731940d881558d16055262dccaf18b6324c41b4c5b992623ec65045af846a316a1b1c3630c5e1efc36e87b912e219043328455088a112c1608a590d6e31ec2d74c858c5e1efc36e8c870f7225c4320866508aa111422582c113be321425f80a507ce1372664c5c30caa1a02663c0870199331601d83f1019e136c04381b09987257c17b8cc3015602cc348817f84ca051c260817e9987257c17b83eb07e232dc306860907ae136c348817f82fe07140984cc187460e846604c59874e0e8c25d84c718b223f2660c4f509de0c0c293834711bd32fe3a084c10d211f863f08829135932f63a08725066d32ee26781990a1132e640a8b91100132de4ef895f0622053c5434cb5831206aa1ecc69907b11c2635a80750d1e1c241208c6497f3018c5fc4cb38c5e1ee44b886410cca11142258c970f7e1b7436d86b714b132c638482408afb15f41b287968e171d1c3858699005e00c4033806d048206ba153c7d50c82121c5f982a7158d308630f8c209947029c6514cad995a)) (q (ReplayFast.packedGroup 6 0x5945944d3f84de0a2a4e8cadb0326148c69f89d0997b121c65e40498a5e012269fc6190326148c69f4c7f8ada08cc2f241fb865213d40fd84c908ca11dc00449e98a2e31fa4bbc5870cd5092625d860912ee13ca03bc9e90322092403b801d036d2e662638507171e0db42a58b9880ef01dc02789e88373349c02781b8955f09bc5574d6581721daa650c3fb19420ff26b1c7a70e020d341848d618826223254dc2c91535357e23e8670808b096c02281bc9abb0b9c174824912f12736088844d139a356e0588a889ab311342564d5783861b126aac1690f292e2e25e8b8a9aa718ec33b4d51906e02dc3a94d4f8b56070c2a44d4d85de0b9c16d89788daf0c241db86d71501007e00f81b49a9705640b487929a9302f43c847898f12178a6a3c9a9102135160ac8169001906ee0db801d0375350e1388a649a83226415f88629a7f0a2c0dd804b15b926762b4844b0bca267433243d3871e0f4a69ec2c31065277613689dc9a7702dc0b48ac286670e4c1994d398ad234cc3c287810eba1f3c68c4d3792f20b9269ac2d105cd34ce2b48a249a63122c33d4b3b8c462cea697c3af075a1a02696c04b037934ae00f83329a5309c417e4d27836e02540dc4d2581b60aea5a0c4c702da056c17e850a906320c45a0499f933e1292691c9070b0e16644aa4d21920e164c2c189549a3f194c32e8a189a3b22cc16088409a37166c4d149db82c2276a55ac3211569346655286649a2f0fb430484dc9a1b343431644438886121c2534d15876e129265fc4bf197d344e2d885009a23038c07384ac95e706a437a862c93f327e45158af29a1f1a2c39183129a1b279c26f4d0b8b9e0b6c3414d0994ae18aa683c6eb0d2d341610682090a01340e28889fe814b14440524d0188fa33fe2c9866e99fb08140fe858503c517062e084cd166d33ee12e8299036d33e62e084cd0a112bce57983cf140933c604180850bd5289e16c82e9144e0b9a5b5c10914b12c362158b0d16d61a02676c25b0492097414f8a0505d22cf434286870caa33142e94ce9887a33a2642c563028e256263dc0a7019d2f1e5e3867897bb02ac059868e975302a43484b95970216c45e34a9b8faa2e02547c4dd15360d1a4f5c2c902120b924bac97511020a444f58a45115225ac28c88ab097a14c444f8635151e22c420988a5061233b42258a810eb6258c5ca84e093d722041488635175222b463d88a917ba22041488635183a30d4053814319f222941848a8b13d633c263dc88118f632124bac975114d2f765ee888099f326ac4404cf7852a26a266ec11b15ba337267ac297198933ce302866499e32a3c45883f10896105c4534cef85b210243424ced814e2204675c26904f533a6181840099cf16cc2f44ce58b6a16b44d64ce3876e28724bdc11112f52f7654788b10ab615c42b4886517ba22a236bc6d7069914b6296824f02ce06f40e484f7003e013a670c6230b622a7266fc6010c0a2c6a66ec70505cd336e1db84aa97332e64663ccc709d9267e4cf83e899a7190c6694cd9868e13fc4b3873096b715745ad4cd787b60fea66ac5b1170219f43218b7699a719144d64cd1899a1872667c46507f93336322867696ab0ef45aa44e38c12138a663c02b06593316290863299870edc2f44cc18ada1792657c65108ca19b2642c9b5110131d635380cc987b00fc06647898f1213fa5b5c2db0ba52a3e54788049697184c3354a8f9696211c14f89a9114a30f45dc852d115214dc44f8975114e14cc45683b711462d8c4138111089a2a3a5b1c29f13cb2d8c56e89e505cd2d8e08d825b05dd2d2e49b84190826227c4528b4b16d622025a5c295033e25d445388a3195e209c64288a90612220461a8b4b028631d44328b6313c622b2642ccc10cda19c43288c849983228c234847d190a2d0c659c64f0cd532be5dc8975114e2e2445485250d9622b263ac1431772228c21e846908fa2d0c327866b0ab613a458a88a896d700fc14d88a3014e02c463a827b0502209c454861504da050c184866d0cd62274234847d0ab605bc00484e510ca160c3c388ad0df22daa656c41d126d32ae05e889c995310444a34ca38f861a9c53d4ca180520c02523c58d0cd6291c30884ec98eb0a6c63a88c4993b09a44624c8d8da61dd2644c15f02e60dd2642c8a30b0e16645a14c7f898e142a30dc61b07f931ee0ba8161113931d6140813702ea2272630c16b1575316e20883fe98971004275866e9867104c4c14be38e560cda58ac309150227ac272425f8446097a555c2731629097e09d81de8497097c1254937852a18d23afc9750ebd1af628084ff03061af23afc927089a04440588c3312621d7c42f85330a6e24f45f188ec8ebf249c6198931171223b4298893d0a3e24dc08880b115561d7c5cd4aab897a242446b87f90c060f541eb8bb10f1e1e1455584e109ba053c0a3856b0aba2562555c4bd06220c3c55583370e561a3c0a38a1a9557140c27f8181155530ce49385250a5614b449e88ed0d96217a35ec6bd066d1d7e60b875e98430fec1fe8029065d1ed63da8391116d2fe601b80af019d0a9e2b282a697e309c417d4be5863e13cc30b83fe97bb0a6c5c881710502186413684f5005222725bfc6130819192e1db803f0ad2192c184860509ba2a6c1a645cd8b9a1a0a5bdc291153d2d2e13489b504f6) (ReplayFast.packedGroup 6 0x3694487822f185e15dc47d852711c21f2e01f81eb036104f6481836f0ab636d44838ae7027a1644627851109d221bc48588ff06de0dc41b382bf11162d0c13587ca8d430eac1d683af0c3e188448788ff0d0e34bc30882890a1d19fe30f8da2827b23ec4818ae71b6a241c33f855b06de0dc409e8b6d1b4a243c35088ff0a360534470861f07560ebc31687c30f721be44ef8ba50976143c0be8db303591a866d2890f0c3e17c60a686a08b4f0c2458f862c827b23ec4818ae70be236d4483867f027a156c1b883671216169c5ea88ff14d21ee44ef8dbd14492f566d2890f0c3e0eac1d7851b17aa143c25d86270f72277c6de84de97ab3694487861f03322f526d2c3ad075e36925eac8e117aa36fc3148bd506de0dc41d483ad06ce1f0c3dc86a712e2199421e84b50212047c4078831007e039c0674dbf86de0dc41b388f70c4e1ee44b8866508a620c439a806303fa05bc4454ae79b6a241c33f89031b762b9a6dec14311092b9e47d855b07520ebc2fd822f04ae21bc0a68ae71b7a23fa573c8fb10de05341d583af145e2b9c487817d0c3e2bca6decb4711f536ee445828d183a30d44ed88089b6b240c6da88fb1b7314945dc4db58cfe156c4818bb90be2146429888ff11c236d44454db7880e18726dac29107560eb4177880f021200fc6198c7b11e61b244ef8a6a9b6700fc4074db182de057439a4da7986623ca5eac36f06e20eb41b383af0c8218ec5ea8b429b4b0b64343467f8cfe21426d1c957121d2a4e294816b19f5255e3268d2e9013009c39a467f9116078e13485d1152605a439a413d86de01ec1b881e3176a2db422d81e103be097c09e8135027e19fc428814d0ab6202447f8957168f28944cec9df0f7229a233fca931115078e03d83711216078c33f899d10de077c12f813d026a156c3e589579b5a241a3e5cb47121e1f2c5348957185f18ec1b7837107520eb41b38665058610f4418811f09691f2e31188f70f9618ec1b7837106ce1994161844b111620c44bf88f297ab2c044874b47875a0ebc5804a11851a222a33fc37106ce240c47f867f0b4e26760fa8885986a222a33fc3710b22144412f8ae683c701ec1b881e3027a04d433f888a90130eac1d7850e8f93047c23a84b48ba30a644ee43d395161e043d383b70bc50cce14e89dc809b01340e98da5066617441e9473d8f761792325c73d14491746123859704010f4e0e987d706660db42e882d103a6369438281fd02ba04cc1998b0b1012001c116897917a90cce0038a1105a222120cbc14f062236720bdc0a71af1055e2228c2e809b20246d281d3000e284438281fd02ba0134168888501862c2c07e404d800e28440e9870502ae36940fe815d02f6369c40482010666065c13987cd1b46047c4bc811b07a60134169822d155622142d4863906f62254447884503fa050c100855b0c961f7c40a881f1022201c225899d0cca1f243e787d50f022f4c6d58d8d0c0219da325c891111a226c225864b160a221c5a388969b5f04cc6d6c2951acd088611085d4968f10645a34da3800e28440e98da50e0a08040fe815d1b4622626d4c5691609055e0c7815690131c140038a1105a222140e982b31556184c6d488089b5708040fe855b0286137a4f3c9e713e136a6074870505d5369e0af8da104051d0e0af859d0e8536862c48da09b4b001c508806500ba002c32d8a209b47167c2c5800a82f708042cb817a9b4316740054d9f912a2e044494d9d8ad2139245dc31908f20fea0cbc1330276065c45d807c9b3713b46ccc02b05f5365e14e8cc49b2b19346c9c66b072e19b2569c36d15a53646135827a9b1f19443374a1181ae19744258a10996f02cc65b4b6981562da26c6c23d046a2dda2eec5dd0b6a12b4252811516ed362e32284870cee17742524d898c5e361e6bc87b88deb18bc37a8b70980b1a3c6024d858f02264c53b4b9f85a60aca39ec5b1173d07b639e81ec93c70c244f14b2581162c926c1c5fb071e17d23dec1dd0f7936061848d169aff112c1f84d7d9326189a6bdc67b042e19da0edc65b05a6076c15a4d7992be25c468c47bd8cb61ef22c0c58109dd35de0e781fc962715445894d0f8b0619aa566c58f0b0228620abc273099e055c56646178c2e13b2673c4650cd12a660188a9893c705344f14b0d8cae2c3265ec2f51979306632c86550cae2d0a3e2c2f30f892cce5f78b329533306454c4c2f874e30ba296c29f0a592c361bb8b0c99cb0e9c6724b5587422d525bbc3a516ed274614989d0997b0e9465e4ca18c2e32824f2c29313c9326e1798d0e905f243464d47e1905e1f8202bc19f00ad22161398884949b01245264b418a2e2d0203bc29300ed2ca611a8ce6838309940e0425184a22ca2351c4c70d452fce3228bf29793131c5e44a3d8b1e28f2468c03311a12db65da8b6c8b83146c2e04d038b1a340a097c0bb025d2ed62c58bb4989f161c62748bd899a22f25a7c86f169d2d0e4518b4292ab241c4aa4d1f8cb6347a457c975115d35d660f80fc873b243c004839c8d730f541eb86990d7135ce09d819c8d731cbc3a383370d71025e04b804c9ae3162c335439d921e002c3a441ef80b600ac00e81ef03ea0adc04e839d01da036a6b7c2d3057604d40ef4c7b84d20a3463d827a9adb096c6964d6b81721de26b4c30907d9359e1688d3e9653)))) (q (q (q (ReplayFast.packedGroup 6 0xac3514dc39af61cfc33b4b998a262e626e0c15902d21de26dfc46708f22d921d5c9dd04f60eac13c4d2f8c9e3342625cc4b178a34ba6a6c4cf1a9936f600e802b06a5293605e8c1293d318640c98a4d13d136ee23b8db58012002c3c84db386720d22481c031120536c613085fc9b4f0ca46d2c17309e933be3268cee892f195c24b4da399da20f26d0c59d0b1225526b7c00900161d4a515c8211456210a6aec24b129935360cc850a9a6f21a41924a4d8a2e2932697c651064932862678ca09a0f19345134ced88d211f44aa4cdd8b0e13d2654c7a905cd06ee30c81930a1606ec6944c338a2e131c5198c3298eb11dc5c74c3981ae2e3a619c61d13d3064c69489e886df0f841b3836e983311a433648bb87b6104445d4bbf88ee11941ce4bbd814e29725c7c00900161e525bdc2390de92d8e0848c3c96a700240bb4b2387821292192c329064a203e00582fa839307244074a2f8676171428d8a2e960319b46c9846512a92b762c6866a95b7002c39b4a838c5e31d43e1460f85b2183c1738099144e1854145821d00f9289e51389ec91ff255c47f4921923e29ac4904a47922211d441945ed8bb619ac33685ed0b062db42158680947725844e24a2b88d2162c0634a23814e0322510c55b1345284632689a4941b002c17f407987b632a2026c0790099274603c89d0940b01e46d04a0180f235324fcc0791a6d27de03c8a3a83f701e40fd49e580f235724f0c07916c525e603c89e492af01e466e490f80f233b2485c07912f1241e03c89f891ff01e45df48fb80f2291a125c079049523de03c89f683f301e40fc48f380f22c8a45cc0791779002603c8008914701e45a9400b80f2002a445c07915b9087e03c821e910b01e4502424780f2091a437c0791455214603c8a00901f01e4510480980f2283203ec07900f910c62638591143d037607b80fd086203723f6c06503fa2c2c01380fc864f16740b9832709ed06e628b81b88f930fec01483fc8f5301e456d474b88ca11dc4aa473592c613720dcc4c7168229340dc4705898e2f145c746e58b3219ba290c5210a26215a1d7c5210a3e21321d6c64f0ca225521d5c0270ef10e7e300856d17490dc603c870486df246c41f847908ce28621b3c47b08ca11dc418420384d225720f1ca6b13c2178a0cec26f056904f6181835282270ef4089407980f2222a077c02b065d01e60f1807880f715a45904005800a1b940a9407990a2222c1d783ad00f62c0448780790f5230d203dc0790c2a0674330836f06e20d9c451865f05b20b04418888b051a307461a828b016e04cc39a407980f2067452188a3057e222c4378db1186901e61b780dd11160a841d58907101e067409e836704d60b4403c86110c723064158890f14521f0c37c807b0f5225fc13f88f3016e03bc39a814102fa1f240d7803f00760e7c2ad8571040621ba1cfc19d0756241c09e8a290f7225c464b87bf0dba187c45c839f160a2c842f285eb088a0efc2d6874a8f9304f4117823903fa21ba3d4c3ab120e067409e8a290f7e1b743e186f9028636c443782390ae206a42f2817d0b62255c47f407b86de036a03cc36f01b609ac15a813d033e176c03d80790f9226c405b80e90f52098c61c47c980f60dc409a8db103bd0ea66b782b681c7039c07184a6833b28441d4819d11fe255c0cc888b186a202460e419d8756241c09e890b07521934487862f0f6e1f5430a8a231146067c03d84f917260b24145819d026622121d4c80f0756241c4858d2f121e0dbc1b883670c5e1f0c353888b186a30740538027075220c454188f70cda11b406043a9921630d460e8027014e050c09e83ab120e288c451861f0c5e1edc3ea8be90f72277c4af87c30d4e22e43f6839f07520eb43e486a111ee23cc39a8bcd16ea058435a8bd1143623ea511c90b11160b44329826f056a01ec03c8371186a307409a80270f52077a481cd0703112386329866e8cff30ec0c4453182c205d417f43ab901e24dc20c836706de0dc40cf888b12d624dc33f8831027a14c447b83ab075a23843658da68cff0a6c09e85db07560ebc60e89b5016e1cd409989db0272143c20c853a8a632dec44544fd861215a41f48a230cc904c62608130827b04f414a867e827b240c33f83af075204f42f9853310a2368c47d85f904ae21bc0a6851911fe12f429888e1045e0eac1d6880f007e30cc479830909c2222c3be87870f0a1f5437c86df03560d240be84fd09f636941348dad121e0a2c45182c90c8e19e26d1c9030cfe0ebc1d4813d0a4a17ca33fc67f027a240c1d483af0be530be329866a95cf05c455c467f827a240c1d483af0cfe214412e85f89563058c55d467f8cfe241a4abc3ab075e184428746a18176307233fc80f0d4223dc09e890307520ebc573888b0cfe2f54437467f8c5e1f0c61186f90d4e23cc4078b750cfe242c225862f0f7235e42bb8dbb11f519fe14688f3101e04f448188b90fda0e7c1d483af0cfe255c5ff85f90c5a243c3388c35183a19ac07a822f0f6e1ee421e8143004e18e432982e915e6052c3ea895f0e6a228c1648b69024a2f3433c869115612f5612b85f8963f04240644ae787560eb44c1841111c229740538c1d11151a8648183a9027a0ebc2fc880f075a1a8448587c90ce211b45ff888a8d431a8431687b912e21f0c37c825710de) (ReplayFast.packedGroup 6 0x19e408286769d8f009c05f4ec586d60ddc2d14ec38f02264c1cf862899af104c66b4e9b84723a6a669c6770cfa082c6694e358a5238d2050c0a10f6130a63298c289d8338dc61a499d933a27c275fca3502c205d417e4cd18caa33420dec16b0a5206f275ec133026e0a2a75dc269051a0a2a75cc027004603da75bc10101993ad66eb82789d6715a44894e7d864a39f2758ca4d04f93abe0ad81b69603343c5804ead935221c2755c26b053a399c5378dd69d5311a45b24ea7816e1ce2752c8650d3a211a269c26f09a53a3e224843f07ce3a3a751c119062939a619c8e68976b29744764b6d976a2db42c188789c3b0f7c06c843a880b101430e46bf889238720dfc1bf0d7d3a865c7858312451aee627845b0b0624b22a3caa90a02151c35d4e9f828e1a3a09ec0350279252e134894a8aab25cc02e807c844f155411385d29d3b0f541f54e9b829a06a20a2c1450302070274cc83f08e6249a74bc101019136866d0887a9d2b02dc3a44e938aaa097a71dce3b12490cce19988549d232fbc31d89089d1f32fc2704e8d851e092a745c22500f9154632d8550998f05a455d4c85993e32fc2708c8509b9091e031816f048d0e563088a3d1a3d00961ca802489df331c27743c1878219da741c31b1d053a263278d6e993f111464f4e538cda394c338476797de1c843b38dc2901f1f241fd83198632203a743c00d02ba21e22a8c55105753986309864f0ca23982742c46516c93a0e2c784f69d03029c55e4e7f817a1de273ec58f09d939ee05e87949cf3197430e4e77817203f273acdf7080539ce2558c8d069539c605e87549cdf0fec3e482fa9cdb09ac5374e6b817a0032734c4db0691399e140827904da04ba2dcc5b910f1160626485809ccb16c427f4e638c26196c32e8e61864a0fea72fc66d1ca7164c5a247a1806600c428146ef8dde1e82714c57509b9155e17982f909c2231a269c28f04f209ec4ee8e28827f155c09f84d287570eac42e4c1b814e306a721c0090016304a706c56909fa115472941ef86d607ba00cc0af0031361611c8e428bdb19342f6460f852a183a2f8c6210be1353e2b48d848ac315846a74e0184d62e423a8cc8b0ea11ae630186b88bbb3834700430d8b5a177200cc30d003132fe17c8cbe9aeb01346ba4d4f8c92353a000c19f000138ee1348e3a8ceb17fc33a4a2b872e28aa218c51108611d0e265874298eb11b463a4acd8b1a2b326fbc3951bed0fbe30483ee9cbb17942f48381077d396e22a85750cc935f66be87da9cb316742c48b649caf05ac4da4e558ab617ca729c3091a2e137405580b3197d39462cc8b4e95b7002456d4e2b8c9e19444184c5d98ca317255cce371c5a2ae2696c2f305f213725d7ce3704f20a041368e2a80a709e413d89db085100660298151007200645d7424b8a6a092c6968191036d34b629a824b1a5a01f2727c18d036d39360b7815d0ef1392e5c08b0f961e29a2724c16102ea0032723c2f505f213fa722c1431c1d26564ca8a3f1b22009c17f4e43829a39062b6864a9b83370442e4e3f904205a43aa4b8782d62e1a71ec4bd174938de71b816382c605640b487389c6f210c0b78e369c770a444da8c9d0516009c09987949c672774196ce33107d0096012832c9c732d8441e4e3782ba1d123b6c0b30ed938d62c885fc9c6702dc3c944e38612138c332425996160e6412c8e31844e25ca199c3331a761e52372c47d0dc938264fd8e08939b0edc4e64ded90b637b44104829905202dc1784e2f816e0032716c82110860134715c0b70e89305e60b877a95872b0c19989b50d3a009c39c4e29804e304a561c333158605a40b187389c4f029c64e4e2584d20a3c13d43ab84d20eaa34ec2690d390eae14783aa9c4706045ee4dfb939e033c00880849be337c46fd4e218162032270fc029018137162c98670964705d43c847518d362ddc3a88b228d5b084c28043c18b5217da042c3f1095a033c042837f068a0f0402186ad0ea1340e329866c8edb00dc06740d181a23714681448f8eda123a70ec30f07e1386e23e84691b693406680866d0cd611a42c18db49c33334c4d68ce5097e1b0a70bc47d1c2b167c33743878c8a121c33d438387060e1c2724e138a620ffa708c6df069533762648cdc999f0f7466744e38f9e1e043ac84e307d1383e05382809c1b0e9c1d2867c9c171b742f44e09993230b41404e07969e2f1443a4e058726168a701c32309ed38066728cd30cf137fe33e867b0c8a33926fec583131937c66f88b669bf73404336866b08d2160c5b24df98ac22d52501c15d140537ae0a78dea98eb119463a45258a4a23ea6fbc025065d37d60c08af29be710f44e94df188fa311a6f7c4e90cd5265613589949bdb19b46c9866b08d2160c06347358eb6181439a4ddb810e376a5aec3a716b937ae18884e09bd321d4184886a970f05d45c349e794d20c244f34de78692379636987be9bc73754313498f931e189a6f0cc8f1369377e25e8a7c9bbb0c7c293834e9bb7022c2554c27890e309a6ecc191036935560ac8d549baf05640b488c09bab1ddc3e047ab85fe1eaa33ac6050cea14022bec57d0c55374e48f8dd182ea05843ca4247848e08126e7c28b1ae7088c6b94dcd88fa0e726e5c59316c937161c88dc49b9305f45794dc78612277c4af8aff15013716681858d065a)) (q (ReplayFast.packedGroup 6 0x3c244478bff1c123c1442a8f091222249c44780df051a30746838c991252276c020891e9c1321cc7048f0f851a223a704cf09111e300470446ab9e122ffc447404194521ee44ef814d0ada139418782391d861e9c2f587db029a1fc4461861f1452169c3e187b90df2277c0d481b1174a139461d8cf10c0a0c4454c83bf02061d3c355869118ae0102786c0270f293c264478f0918693c2e6e289229e13223c60e89271e12223c32988a7017639ec13b883513f60af44394f09911e30744478e7b04da30d409c89889387270c3164f078b8a1a02782c88f1aaa30d2706c64f1a1d31d663a880e964f21bc1734935899e24d20f5c1eb03ce17924bec31b0a5613b23e9c54b13d91b4e571828a86670c242b487f1118623d431d833309ba1b4c30487cf09fa1d642228e0c866718ec2b483090fa6223c3c286df106a0ccc01f8b27066a3c146c2897c9e0b36cc41a8333183a3c0e14d87810f4e3264267813302ba143c3ce85a91de936ce14d8f048da715a43328459106a111472d83090fe2230c47a8a6b09ba332c30487211c1a1cac3ad86d31e0636ca782c281129e09b464c4f03807e0ccc4474a9f953e223a646c95b191a2cfa780c2d11a6a3bfe174821d13ed3bf60d681e7035d34960e9804d1a493ace48580fa85630dc40fe42af84d6253a156c95f196e3abc5b4895883df3acc48b40ed871a0e5c03180ed06e21fb410282ad039e0ac415781ef00f93bee2458103094d3be6208840c9def09a47214ef5847217925c6c86f05d529b628e81930a15275614c82ee8e6b172416d86868c0f112c18485690e6a181c30489d489f313e45c644d389f2134a09fc4f9027d001e5368006844f13e411341bb8376001a75fcebf000d33466688006974313e45d04ca19942001a318c631000d1dfe3bf80068eaf1d5c00340d181a2001a5cccb99000d2d465a880069a5f34bc00349919322001a4f4c9e9000d248627c89209abb35740034c339866001a517ca2f000d35366a68006875f0ebc00345218a42001a6b9c4f91ae51c163828006886310c400341b98372001a4e8c9d1000d367e27c8d9e9b2f365c0034b419682001a685cd0b000d33d667a8006814b02940034b0d89f22c3259bcb37000d0ae615c800693ff27fc0034b839706001a2e0c5c1000d33e667c80068d471a8c0034cc5998a001a483c907000d2f265e480069907320c0034cbb9976001a45ec8bd000d13c62788006946b28d40034a4f949e001a524ca49000d066e0cd8006831f063c00341998332001a19dc33b000d171e2e380068b9f173c00345cb8b96001a267c4cf000d064e0c980068a7713e429d45138a26001a28ec51d000d145e28b80068a47148c003453d89f214f228fc51f000d145628a80068a37146c00345d389f2174a287c50f000d143628680068a131424003450b8a16001a283c507000d17162e280068baf13e42eb44cd899a001a263c4c7000d176627c85d8867b13e419e494d929a001a288c511000d146628c80068a7f13e429f49a19342001a39ac309089613f439a83e89de7097429485fc9d5f111474e4dcf8e2a0b12041caf3010606b2639c11509591bbe37785be94af044452b419d85a20672539c3bd047a17aa537c7a905c9042e226810a81d303a45cf4a6585de0ba412a880891ff0a5447f4939899624d6138861c912709cc1688a64800f001c449424d9256046c4858809049924ae17482ef04c2202248ac18d1d5d232e4858b9f039e03ac10048ab8b1a19c243bc527143d216631f84410cc920e62b888d88e7f08e40a5401d803a0272087c10f18e5154639f8678875309ac6c88a3f148215441d4481788b236a2126c24d05cd0e7e4ef839e8feb02f4140410b8216129a3b0c44d0fa1134e1348653056a134c6e7470b8f520bba003cc1d051a001c45582d1147e009c75e8760800f30d400380270ec1001e053870b126a205c41c8915051a232c3fa80070182037c77a89dd13f6276c0a18ebd10b221dc49582c905b2222c49c8a7300fe29d43168647061e1edc3e187b90faa1a9c37c895f13be0324153867b0cf2040c5fb8ce5042a1cfa41ccc1d017a1d843508839051a09a413c89fb1ded1c2e537829104d209e413d802718620a4431a863304d209ec13c88390e1625e475e89db1116046c20c88f30a7529be148826904f209ec0138a6f10723bcc3b08ef790ee04cc6b382bd11553bb63c08eec9deb0a0413c826d0e153bce0b7815d0ec139de0318e7694cb0a4c5324ef1973e03ea777cbc5065228dc0044a05940a31b2776c56909b93bae00a83149dd31be43e5c1e90f953b9e08a803b095a022c0d84ce989ca33a45824c5b863e316a66fccdf09bd29b62638a6c9c0714bc701404582da01120ddc51d03761d5a580cbcb1602193c3a54ee58c9a19b218cc3210631173632a85cc9dc70bec17f83fa865f184c328864f08021fa4004832e9dc316cc0c185049dbf08f40d747d388b219943e980b10eba0fc276eccb713be257c6e38b7d01563a3a76dc09506a5237605988dc8f071e0c6ef49d593aa199276cc23d046a26b276bc63d0ac6199276ac7270e9d089e32c82b5044e1a0a769c12f10653b461e785fa9d9f0f6c30e826d1cdd3b364ed8d489cc7398c4c44dbb88ca36ea271c57709c53b2e0eb837104012e7e48581cf173d07760ee82b49d93) (ReplayFast.packedGroup 6 0xe8c1d384fe83e330a403e809901f5075e74b8d308393022406640a58a262ee2020c88f183a223c05280411cf6057461a419783ae196c0ce40f3866a142a052c0f3114e065c494865900820b5455587950d5624440e4883508b203cc4538041014a248c0f8888f02de081c0fc87b91af2156c2b48205123e008457342078162204a0fcc3330c5e24920f8c3710081072607988a7032e24a432c8041040e072407988a70082065c494865905aa2aac3ca8063040e0ac40e781d705521aac33081f103f220ac57e42a992160dc46bb420781e6229c0cb89290cb2010416a8aab0f2a081c0fa87d6840f0104013837100c6232c07e8eb901da2f920cbc197124a0ccc44741f98082018c07e8ef10036035c03e8b17171d065e78786ab1222029449180f3114e01040cb883508b22c1444785691c02247a0cbca6512160dc416982e681e7029449180f312521aac1508f0510aa01044478333124a0b0441a8197123e15a4582843d051a255c00041979aaa223a079c88f00820794199892501e632943558641014a248c4888f0510aa29a43dc8971192e277c3db89670c4223d446187f109aa15a425e8197124230ec33283e309ba1ae422287b10f8a0aa42d586c281e701040528923066624943558641051a09a416c8b5717223aec48f819b0ad218bc3dc82c112e220d464c8665121610f40fc80fc814b154441a80410b0a21cc45380f3008215444888813106a176c3558f0510aa23d446187f112ba0424485820705b624a430f862b0f861a9c3b680c909ae223c052891e89af187c31587b912e2190472d89df12be1edc3ea80ab17da2f74642879907ce0f945828ed709ae16f43d882a30cf10b6e2e3804104ae1aac782885511ea230c3f882db1a16173432b8b8f0eb20dec2cb8a630a3614442fc814311ca247c1d8803f06120d3453a8733016602ac4af89df19092576020825713a62cb449440f38082154441a80f30b0b23fc49240f3911e257449488730aa220d44e9890b0c42189c3dc89df0082079412b8c93123e12f452f858503a208040798c1c94bf01040f28c93123e0a3441a890b05ae297c03180f3050205743ca4a5f84d201046d58a5f0515274e35588730082154412b88351e0a21543308001087a2b4c4478b050ab60a3417282d70aa921ce020855104ae20d43558661009a21cc4478c9913a630b407b80fd01ae11fa616c041009a329a5f2c04101ee3b2c61c49d3808201342cb8c2d14c52576020855104ae20d47878a008aa31aac020888f0582229c12b855112520b5414682e68aa31aac4478333124a244422c863b0c3e154453487b912e2199419989250d563c1442a8a690f72257c3db896708b201040f288f511861fc440980b107e20e14652895f07d6182475783f112e23b5c18482ad0e421d9e0c0872b18dd1546355888f0666249430f863b122211642ed80411186029448f8a290f6e1ee43ea895f12e2396c76b881301623abc6e18767020a01bc2a848738082232c5cf85970b0a30e2113c29305c9062e13782df044d0106447828d10e61aac02082bf114d01060208be5111e21cc3558d6703320b0c64c404197ca029c44789d312220104355887319d20a644ae891f0aee12f46d987b912be277c1618d8109be326447281430a6a35b467d818b00f936ce447833314d224924aec88f19d20a64020825d17ca06f44ae801b1b6d33a6447887319d221526aacdd1186933a63558333124a188431687b913be377c48f8be505863264628c16118692f9e0a1824a97cb307444749d3911e274c350883494b700fc52d862c831f05640c7851d19f52d5e0cc8c48808321cc35582c3106a223c02086a112212b2e1be83131daa0efa020cacb111e355442a8dd3111e0ccc49289230d5621cc2b88acb16ae050c47a88c304723b0c2f880410c5e1f3c3d387c30f7219942f286f913be111410a82a7143631425abc143066624946e8891f15b317fc3028d0c959721cc35582c31596223c64c89b1111d2b2e447826d0d560ccc492892310e615c456581431ba2355409a891f10aa0afc16188a7106a1f344948a2900821ee448889df01760f6c6744acb986a223a4fbc299147d274e35582c310e506ee0c9829304ba2b2c44581ba8eb317342e48d83171d0fce18f8be507e61002199c8130666247c14d89db183a3c3461a4333936a0a6c199887302de2d5a199c9ab12220ccc3ac86ab13a618ec14d862513ee116441a86ab057e3614457824d124527de3558ddf0f021f3c2bb866493a724a431282d91c751d6614d86250d561d6431c863b0c8224a44578d0b05aa0b9c4fb82e88eb326ac48886ab0536274c2b487591b66050c19986330a3e2394184803f15161e1436f8349066a3c0c13d826b1b6e2f9c4ba49d396a2248a3acc9ab12220a6c35584590cca1f3c5c187590f02274c472433390aa0ccc72b891e8667215456c89ab053629c449489110d5623944b2833312452b6642a829b1372259416c840915b12f9e35582bf17ce21ca6dbc26d0f29249e0a68b5e8d57223c3558925124e32ce14d89a917fd249e44786ab124e32cc33686710ca2193c5c7839b1c760b5c6148eb29967249c23e8469171e1aac492888f0c9e19ac2a689b904d236da355c9271c123c24355847d08d22e3c7508cb29e13249c7048f0b0cda19c43288ea09c13))) (q (q (ReplayFast.packedGroup 6 0x22240ec84f3119a00a44d840ff853a2414444800712120e8c1d0862f0f821efc36f86dd068e20e4643830310da156c07f420782ea081a3e6c6db11120764263851702d62334279802918c11b6e14e8905000e1b6c4c7890c8db70a74482833b03b223c428a800712120e9c1d08a2f117a240431787c10f7e1ddc36e85850bc6105424a855b081a185c1ef831b0f29173614e890503b223c400385cd12110b5614e87cd12090a7636d82d511be0764478800712120e8c1d0829d109e269c2258c8b0ee61c0449449a793a61f7236dc9d30fba180c444800712120764478844b19161dc44af8e27154d0b564e98a94853b22240ec88f1053a0b5466241d983b21b6a3ebc4130c6d07660ec836106be0d6c039807100d2222435087e1000e24242298c8b182a1dca318c51b166d0ac60038909074e0e842b485e283b30ac40ec8333092a18c448641f9897a07e23e6c3a707460e8431387b70f821efc4b386df0dba31641a38aa10bc51e3642785fb8bf62032318c0070c6117ee1d183a10aa10cce30f8495121907660ec8888840f058439641d9840e103c19985fb143e289c48681d9087733243ca41d98cae0f7422f8e6f07fa1f5c21d826d0176036403e81d90f9918c66be8e908bf7269c4824333881e0ccc48289b911110cce199840f0bf60cf44c145fb800e0ccc31088f9097a07e43c687db1d2224343c589df040e103c50f8909079612c4020845f0f2a170c343821f15de17ec43685351bbe213a199c207081e287c19983cb0962117c2e087948667081c2078a1f0c622414199861f121a3324516c5c5092e1e52199c40f040e18c44828007143e291c22f8a2d0f2a1edc6648332948f0f6c6104a2d840e103c50f845f0f2a3324514890c943f0f2423584b086ab0f4444240978a2a106c75f831f146a0d541a7816b02ea025a16dc515098e287a103c9010db6222420783db06c20d7c1ad807300e201a44c18207067a188416d8c7900f20c7c235845f07fe1e5405e84c90e5a09b40b088690a9e13d216dc00712120e9c1d183a105b5081e36d8889081e0f6c19d88df144e24345168303040d28b61ff83fb017a11ac22f872d0f2a09b46684a27800e263e48483a5074e18ec490487386763be23ebc4b3013612c236dc90513a626a2355c4951991081e1d183a10d5618ba003c0071112081c3eb89010db6239448288730c46189a472c29b0fbb105c31a47d7840e1f5c32787dc902711c433847d7840e343c47242079112081c2e8872d1112081c0b48c34840f001c1038621131e204c336843d0fad263e5878006840f213c10383a3120a263c48089d3152a203446f8b3f0e621c043ea87a7000e0e941d383a117b6178c510890c93a70a44444498f920a22241488007150a237c1d183a1148a26a447c88f1097a0c241698a8f0c46156c4aec9610cd5081e4ae8905000e18142ff820692bb001c30285ff03f21e3c36f888905220e8c1d08a9511be24a6607880c8eeb0f2c2fe4007800e1b6e486864d11120a3451344d787460e8426b400791421dd446f8889074a0e8c1d08007120a0a6c6cb863516a2213c4808417101a00fc36d8e73045e0424177492591e60484437892391160b9a003c0070c3e050c313861f0f6e1ee43ea89df10262fbc3028911930a137a439c61f0f6e21cc3ea855b102619aa003c88906c20d7c1ad807300e201a463c8007114205d40b08372914330d4444400786c201a4039835b06be01c463c84c711122284427851702d613cc00383930b0e1e52450c77506c201a4039835b06be01c463c88df11120e8c1d088a105362414488880c9143131c44483a5074e276c4ca88a10c8e268448289218c3e247e6be8676922300fc3178de50695241e60a87a691eb3284767477591121dd448288c38a3e25aa3eec6510f2a11c46e247758fba230c33683a5074210f425287750dba1dcc4c9866b0ab6321c31389010c3e241c48648c392c2187c6be88128fbb0e9c1d088c311ca19444b087950c3e11c440986710fba156c2c986dd0bc62402472c66d1b2611843ca48c39112193c335855b0b06161c48088f9190e1e943d389df132630dc53b48a7892a1a023c4c789111f11b433648738f7e1b746434547824201f443785c70bf5000e001854686d70dac73e4855883631d241ac6231cc91c2e149870a8f13106c3c444b78a5228b224dc46d148d108e24d84228247126c09144838936120a240c49b090111fe24d847e8933126c24c4041896e010225ac4b5008112ce2598040896312c402044b989720102090c12100811246248804088c7118c020446188c2010222fc45f0081103e2078040882b105402043d187a201021e6c3cd00810f2e1e58040895f12bc02044938926010224ac49500810f261e4804088d711ac020447388e60102238c47100810f0e1e1804088df11bc020411d823a010223ac475008111b62368040883b1074020411f823e010220dc41b0081204e1d283a70c72193433b890c8fe316645e447d78c56375464547958016002439647898c26193c3288c748eb30cec28546ab9bca0d1a26bc30909ae0d1a2e6cde30b0b112c6454551807e0d2c26bcde50c5910862108040882f105c0204333921a1f5474842db8ad212f43c442d585a629fc47c42d3874e0e8c1d084bd06123362158c041195a2412103c98f03f3) (ReplayFast.packedGroup 6 0xbaa3a3c3db10e51d0618987218e4e0e8a292c71b06250ae62b88b0484ef1a441d0408181021412123c33114fe09dc328864f0a4a05d40b0824706d2031a123c2770a4a0584390817102ea0cc415c824712c2194432786390c2a231414d89a1148a19c41b4879b169e1cdc11c80c10b6211d407a8cc305d22a6c3d14525848e1494446472186620ae413b86110a56366a292c3310a4a0ae43388c47108a22543908d5f08e2221c41286cb10051cf620b89368e5b0af43fe472186620ae4308897c800f001c481471d800e2d6a382c0071db11bd60038cd28db7001c5d646d5800e3b72001c00700051af60038e8e8d73001c64246b5800e2562352c0071c311a6e0038cbe8d2f001c38e4695800e2b12346c0070d7108fe003823e8bf7001c66a45cd800e1af22c2c00717b1147600387648a0b001c36a44e9800e26b226bc0070f8912e60038a1a8877001c6404365800e0d9221cc0070d1910de0038694883f001c39043cd800e1d1a1d6c0070d350e9e00386b480eb001c03a43a5800e1a921d1c0070e810e86003869686b7001c55443318ca2193c1988b650572204c1988897048e22344018d5f18d220921a8c19313210cce7258878866309dc5c3827702e205840ba873906660d44198827702c205d41ad803f0f210d6e146833312c2187c1ad862706c32e8c3e1435f8242222a1adc2b9048e0d6a1a8c2390572091c1a8835b968a0d5e6af8bfe86a3258430f82770c4e1f0c3538e49183a23cc0538b1e86672f0c13b4331866209dc5e18277170e09dc0b0817512c20ccc2938736866705c40b081750286392419985150e6d0cce30f86391c960b2439c8ebb04723722198c27702c20ae43088d9a864b05f475d42b98c9e194426a845b12c209dc274864d0cce16342cc800900160bf438285b10c46166c5a7855b174e2e1c11c82b912d62f0a15cc73d0c4d09de61a86510c9e18445d38b65136613d2123c6510c9e1844192824709ea30d45d34247848e11dc15c827685ab08e437a880285a705841b442478c9e194413b84e9048e0b4c30a80c716ca2d14338836708da0b543a588c505360cae1fb863485ab18bc3e186a7055b308c53d4277848e0b4c3278651064a184c30884d509da13cc156859908b6166c3338143018e381c11c840104ee18cc5a286f51a45091e169864f0ca20c9432686130c22091c27684f3055a16642c686670666058473082fd0e6e1c1420f832b10a9091e3278651064a184416a84f50666091c39b82d5048e18443278651064a13d40b08886848f193c32883250c2213d419983e10662058412343338ca2193c3098027001211dc20043318ca2184c32788550a56149c28a8611064a13d41b4832b92c2188c16986510c9e194c31c8b43018e1e6c1d6871f05e216c45b28171169e08e431587b70f7e1f5436e8bdb17d22f342f285e9090e37e216ac6510c9e1664333800b00123984208873685a7193c32883250c220b4c27a8999174d0b4e0b6815b02d61daa05fc0df017d0ae6274867085632d146dd8a60855b1944327861109da13cc2cc859b053b002c5a942478ca2193c5b2888d08ee19c210fc0b11946189a103c3cd06a107e6003897112be112c5528ed71cb60ab20ecc00710ea1f946f4886b007e0edc76e8733069906f64ab88b8836b125478340ff886e10e430e40738b6608cc2f440718f5225b2034c143050100a66ea84a6800f0a7448280290c42173414e8905005218840038069092a243474887db132607e2034c29d120a00a431080ff11be1e341b0806900e60d6c1af807103b223c414e8905005218841698c7911120e9c1d183a1053205ac16a8901152609740be81bd0a0a00d4708878e81ff105444480ff109e010403e888b03223aea020c3cd02420102025c28f02b206346a1888b0f52012c0da40ff81fe22820fcc29d120a29a401440ff8052222414e89050c42001c484820711f207e43c589df1bbe21b40ae816f0e5900a614e8905005223e407f8901120e0ac207fc02911f20a7448281d911e2001c1d183a1043e237c18483470e621f5407f890d0c3e3a4207fc02911f2087c46f81d911e20c2407f84b90792171424a84970875087e07f81d911e2001c48483a5074e0f141e5858509721dbc18187d50572354c2e08a2d121903fe07f821f048e1b6c46f4247843e00a447c829d120a076426b88f0843f087c07f802911f20a7448281d911e20e8c1d086010c3e0ae448688df0b8a0c2472a8a8e843f00a447c829d120a076447883a30742146c28e88df109e0c241a384b90e66257c12386010c06187c1998a8f07d224342ad843d0b8a12d42fc821f0d0d091e14e85fb120903fe01488f9000e24240ec88f106c20d7c1ad807300e201a41d183a1060612e41ab851b0a3a237c1958331109e03fc1a3839311120534399886d12be091c3f0845907e202c440644b9800e24240ec88f1074a0e84225899f0c0617321abc02903b212e41958d2b082a0cec1ab44b9805223e414e890503b223c41c883930be617f42e285c7121a187c26b88df082a12e459e84b08573146c14e89050c3e24342e2833b0b82125c15c8795110a0f1476d8d828db717341e5851b069f0cec20a834e81ff0a7448281d911e20e8c1d08309068e1ccc4ef84e10c02135a014c4c70db6237c44487cd109e03fc4808511040e)) (q (ReplayFast.packedGroup 6 0x65c076837103e603a4154839d0cba035c778805d00c6212c42842a9809a01943a480270fda006c10281cf071e027403e41f381da01346ba8b9f01d60aa43a4816f113503b6076839710560e72076c0ed06e223c2076c2d101da0acc0f988ca81db035c076839c91970dc446588f881db0134076874891f3013407b80270e9123c60268c1f0409222628984c70a11203601d8ede8fdf1fbc2c1895c8fdf2e143e9c4691b991d8e29789f28be7222c572807c88af05ac2c0444793be257c2b48d1680d301a466f426b8af21594135438b861213746c084e5199618242608013015a0fa434c844708ae0f321abc45907e10d164af89df07d20fc41ea83d7016a2ba4135c1490d6909364af89df136d08de236866883df0b9c0f782e88443091c336412f848e25da04cc4ed071617ca049c28d111101c60388b49186901c6097887100e2024c14682c3057e20cc12688a48127204448d807104420264429807106ae0a6412e826b13aa024c6ae4099923601c4097887101322034617866b114a193c4c68d5f0689026609788710ec608dc1188099123201c448d8221122605341ab87ef117e1094328866d0cd610f421584690ab63c1c419891d0222187c5148ad90f6e1ee43e087d513be1ddc77d82a709ca12b41be84e88ec7026448c8071123608840978871122605341ab85db117e1d8c21286510cda19ac21e842b08d2156c7838833123a044451487c30f721f0437c89df0eee2dc415384e51dce12b41be86da8ec7026448c8071123608840978871122605342ed88bf101a268c3358671123a193c21e8a29131a1f0c3dc87c106f6357c37c89df0eee20cc5b882a71dce0444482467f8db612b2110c5db04410ea6230847113190d5e04c89190752244c09788710be2156c2bb891b0cd6193c328835713190ea6131885284d70a644ea867f0245098e14782691d6908863b1864f0ca22034409898c838711c43344099914201c6097807112320a6c135891b03860264134894f118a009c0bc8133027218d406082631a0e222c20584070236143c697822105dd098e0e1807112320a6c319821d952a14ea04cc07112320a6c173812f03860ba404c8263043a3aea0e1c26b00e2246414d83a9038622921d4c071075224623e2ca1d13362e4a1d4c12f10e20a6c33f8345857a20ca135c12f10e209ac15f88a484d701c448c826b025e21c47558d3c84d704bc0388919053628fc135827b004e05e40998d66838704bc48d8653185e0ea4336407180e2229409782d1051a34d417480990f52098c10e8d3e80e3244c0e18345122e01c442986a591160484385467f9bae399a1a2c913122e070c097887100e20cc416c891c84b309643144071825e21c415f891b00e2214c0978871066224744b089a30fa623c2198ca2904b33b0c3e187b90f4e1be44ef856d029a08e40d884e50bd633c400883451595070e48b8913025e21c440881c310660afc48d8259123a25844d18d930fa6168a12cc12f10e2096431387b913be1f0c37c86a70f6e1f543f78bcd17d20cc44bc8c1d0dda214c0538b7500e90cc62b6897910a617c433f8e9a84b3187c310891d18ee0b643e2890a8387204406f81110386187c48e828d18ee0b6417381ef8132048a0e1c0df122e244c09788710fde22fc31387b70f721f043df87d50eee1b7415f891b038624744b08ee51346364c2d183770901070e4a4856d179a2fa4221851d04761a940e184e8825f1fbc45f8903114a24242ad812f1232243448d86710cd6193c328843d066225844c689130c3e11f4238883303de245c2ae88110222189c3db87c10faa1ddc5e68be91b162d5425641ef921a246c484855b0cd619c43278651131a240c12c417184a6299a097c8a11212156c14d89fb128e04bc47c891b03de05c45c886191c3e13d247cc29b13f624242ad866b0c2a23e44a7497d892a10324abc08f05dd24261b88908928f27ec47c82809213242448c829b13f6251c17382ef11f2023e10281ff011e3a2a484c957121125b61b8806186da0b9c16b80611115255e48188a512ae0b0448d49599c6208024abc9470cd62584338864f0ca22634238847d10660e643128331122610f448188a50fde22fc4088957122e096612b825892af187c08886270f6e1ee43e087bf0faa277c3bb86dd179a2fa4256844316aa14745e9822f15f5251e486891b0b36167c2c58913131a1944336842d12ae246414889fb1182251c48c49578c5e1ee44ef8c370f1b1e3426f494782de26d2494c33b0a81243648188a50582242641981bd851a06f2483c33b15bd12c620a84b0920b12b422186da92070b44146837105cd2406090807c805300a431748f982de2302406c5931bf91d8e48b866b0cda364c2c1880c88bb117421c876291e319343368d931019237e2bb8b46919b0cc456e48bd8b52222c1e885f89143223414d886f05ce0bbc1acc2d7136a32744858358911321bc69a47758a6a1dd2439c4950d0921b614a8f011b59215631d884f9afa2e0224dc49b0cd9034612380d0901b11844c647e1823e23ca3e6c88b00fa1f160cd8eba8f2b0f7422f89468f1f091c56e478d89761e2a29cc93f036614e44ec887e8a7306cc336866b1b2610f42ad858d0b0624cc1ce814d08d2118442081110162032429c86c88e771cec59f478b84d218723b2c12104c2) (ReplayFast.packedGroup 6 0x211235bc5730bc50e6e1cd84eb80e2223206cc29301b20b44537449b871e22921cdc33f073621d423d82210ce22694327849b0b450e6e19f887514220e6c04d8873048e261c2ad86b709d6226c44a83b70c5e1efc36e85eb19c6178c11c85a906a22112275c247130e11ec37280bb11f221c4275897f04da1eaa35bc247130e1b9423d88971a4602ec47c83dd146e1adc625897e90e721cc4bc86a11006225c4488845029a2dea439c33f10e621d623d8b6701760cba439c6a1112921c623d8eef178a28dc5068400865f11ec1108671065e269224dc39319ad0eee1dd85ea873711ec06f811f111e126c32786510736002c00487ab017635921cdc47b0ce2262c1cd8b31096921ae5e886b483bb196c13981dc899b1844266866b1b26168a433c415092a21cc02088848fa3114c3e843ff88da193c3364321864202f41ff486587b6103c1fe479588361e52431c313002a00440674489821a1222421c49f09d216dc6a948239dae19942ba83cc9003039c0728a5881df10043f480ef04fd16fe26e8ccb097a16fa3f2c88f0ce2184c3278e0507f51e7e31e863f07451ce630483d70d9738a435c43798c5a371c3dc408b8bca022c2f1433390de2bda0ecc4551821026e04d828d10c5026e04d81d90d4a210a0ecc1d90e7221fc30f86cb066621ac31387c30df2200404d82d712020de40a18bdf16e11ce6431857d85b215161118eba81370de404d887f05b215f204dc3790f3e3af40ec861f066621ac0a1809b0fca151442186270f72200436a873910c605d443a479f83b2187c199886b06f2050c04d88670fca0b24168888b10ca01fc323854510861e7c09286270f6e1f0c3ea86f90cf22f344008a5d17ba08541d3454586f2067c2a2479f83b2187c199886b0136210c4cd821f10010cce19986cb86f215f675e8739004e307443145459c6e218a199c80105b221fc0ec861f1116026c31587c30d4e0ccc084811b1c42208a199c57d05b221fc16888650c8e222c164837903b20bbc2a282610665151640082d910fe0b44432864703b2187c445807f0592050c04d83e110ce1f944bb8843000210f4431862b0f6e1f0c3dc87d50df2257c4ef86790cf62f345b4848712a221d465b8215074201d41d386910f3e12e42a28c3a8afb1b2c44584150082121416c887f05a2219432381d90c3e0b242be484f804e3072365c801013607641748109023e319c4114379986a218a111ceff05cd03660ce826f1216088c556409b90c6026c75d887110c6307461a81330d95026e43182d910fe0b44432864703b2187c16488710d4218944db87b70faa19e433d85a9090a307443d8c350d96254406c8139026626e443e8379013621e44278929997624a4287409b9116176c4378b6d11e6026c2fc49b990c621c4350882305a20b0443249b783b20b64514887e92ef064c29189768f3b10443ce49b39df61d442dd85cc935b0e141c0834c8117022c11f47358e6a240425a4341897a16c467084dd0682178a4cfc199099e146c3ac49818822100a4b4c4cb0ec521ee14789dd0d9638923cec33b0932260a1adc22f13f10766431835b1086076443c887b1002267c14d879d150a29144358875007e25a408880b11302356a4b4c99f03b221e443d829b04d20f844cd827911e623f61ac8ebc86b721ec0ec896910f1076643d829503b221ac54a887a83b3076443e879d10f60d6c421829f11fa21d43038eac91fb21ec1ad8a7f10850d6e43d8863053626b419f899f1bd22684182830b136620043ce83b711fa276c1ad87611d4e208a1adc79d03b221f4225880110f6219c3f2876f0ee2259c4af8d7916d22f441f5855f06b6180c35a81810a0216c4307887e936726b443d886305360cfc4cf80a711fa37a24d6c87b10c60a6c400803f0f3a0edc0ec887d069a1ccc4af899f0c0e35fc43a80a711f9267e4388cf710f51b2e05e87388a57113405886d683b307644318cb310f50766431887b053614ac43a879d1002267c42186cb10d626b405380bb016e21c439c826d04f2050c0ec887916a22e2c3c2875d150210f433686710ca22db24d6c8010f3a21ec431899f10861b2c14d852b04f60a0430a8143134a19ac60c887103b22db24cfc5d11a761ce2365c87b152e218a295c87b14fe210c43d899f10461e744008295177236e4295887910d626a43658870933f091c335866d08d2267a4d3c2471bde30d24cfc5871ca1266e43188231d4e30723cec87b0f3a0a5443d441d883a24da4ccc961111d26460d085e4931f0b6434286870c2a19542e98229051525f616088ae87572404176402b8756225a00fc02b003d25de149888b0f522b22121c2431bb125762258d38928f103c1ed897c87e714bc1f943c9879212d224dc6530935243639283a2921309741724905908e2084736885291f302f477745bd989a19aa044c089094d15162a285bc91e3204440c8c2f1a06160c6dd48cb817a1e442e887fe811302242524851835e3bf4120484b817a0da21f7c9fb07dd1a9614986a519511fb6149825d0d4a0b9a3b4c2a10001020606480810195089621b876883fb095c67e81fd044a0b9a1f7c75502de1fd21c7c2930326359a154c9db1d2a1d240ba828083e7188425e814d0ada343205ac0b506220fbc6f541979dae30ec332860509ba37ac18786b481db095402d820481d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c6dd88e103ea1cb661a8802865f0f84453809b065e1cb245dc56d11b1229e4018c1d051a27ec6a448899d9a3072418c803033e232c60e47b58f8a258440f866b0cda1ed42a588a68f8b200c39e87c5106230d460e828d0d4a009c44288b902420dc449148858ffe0a3440d88151032187c04d81790ada08e46c285a103323aec6b382c9100a191c5e385a9125114664bb851890db124470e43bb84760eea418c221025e1ed22a3c3cb0a36151a3e2ce530f6a160c2388b450cd51ed623087b48133163c04c47b588e236d239dc61f103e200c16c8545851a1512399c1750a2a2942398c97112be0c3c56b8e5a8e03131c3c542b18c9e0ac237bc9fb01351bd65bc809a8cef2ff404d464387b630ca302c221025e36ea2c8c591013508362f5820d0bc513fe3108a9c898716c41db83b512ce1f5443c84c30cee181432184ff083e2f8a261c5b1076e0ef41da848b0b9a130c5bb8cbd1dc11bce23185548de309842fb46d59b2222ba369c8a1122d057e0af809a8cfb002c00482fc8b43133c1804561848e27120b3c16701350da61b4837308fd15562aa84711d31155650c8475106114ce2b885e48a5b2d542f1452b8986158228cc9e90ead0d461a8819313d21b4a080c56b0aba18bc3e087770dbe1f0c37c87b70faa187c1db803f069a136c5b885df1b1a08f466d867d02021bd227ec7c10eee1ee44b887b70faa11046c5885889f3113c64a430d9d5e089460142579af602241d341af898a06046894051835e22540288519177101460288295153d014614a8803035e22545dc8533108a0c34448898b0fce26a444682570d92014404d88ff15222092028c803035e22545dc8533108a0c34448898b00a2226c271814d130e226212bc9df0daa29ac0a1814d0ab6026c12b895705cd0c360d78db911290c2e581809a835f06bc39e43059b4a026a14fc8b9013506be40180511136262c1db84f9104a14ac0d78845053e0c1444c8cf513ca0b243e2855b0cd6357c6234305835e2114028889b0a56191c27c882519ee22344c5833f0896181c44883050cca25c467b888d00a2226c4c5833f09f220940d788450c0e2244182829f0f4a338c0dcc19303710c162ad85710a5a026a0d7c051113614ac3238cf7111a262c1db85db067e220c3f3803f0aaa112c3038891061a0cd45cc86230b6225bc2d0834d060a0c2c0d787710f4a1a4c6718b2909f906be22583b70c4616c44b784870916257c4b88b690cca157c38286b5030206ba2d0c44b0c8e1cc439987010faa25c43b98be9192e199434984fc861b112c59f8c8d0e661c0408689710ee61e9c64b86651a2a157c18684870e0a330a2aac4f9104a22642aa8891025e091c1108d931d5115564c584f9104a33dc44689e311fe026a295c62510da22ba27ec55f16ed088e16882231acd06be225863b007e06bc37886f70de625c43bb87a7192e19941868cc289f333dc446898b076e04440588c170ec1125e2258664882f02cc055869a88130c2431d856909fa19943048eed0f9d062e184895f13be32dc39c83e880a3200c0288936814b1ed45b24051882e014420c888680a326dc44a840900a2224453f88450472026c05288ff104902964db889500a222442048a7f108a08e404d8d1b1132189405282c1031622ba028c409045e26dc44a83b7067e135427c8cf5108a00fc11c809b092e16a42e785cb0a56223402888250aaa2264326866d1b2a3a122aac5690fa22e742f14051942236fc48582eb1cee2bd444280510aaa017458b85a08a57026c303852b113220943268e171d5219b224bc9b7112a102427c8cf5108a08e404d803f0826125c44686070a562264412864d1ae2385c5b244f9881235844db88950c0e1cec44c87850c9a243c3ae809b1ab608e441288bb108910264db84f9108a102467a473b8c0e29ac510889889f31cec27c8891007e26dc44a83b70f5a2264326898508262234184834d0e6619b44af89df1be51eb62b48ad08e7713e4448803f136e22541db8d6289f302944db889511121eb43bb83b70826223439d8cef1132112c4d784a50212121416c86850caa13e41754889936e225439d85a919851cee01f89b7112a263c44489b902fa0cd439d81ae931f26dc204c2950812263a4dcc4c70a26141a4dbc2d9052a2c9a4d2c2570135266e2c18dca93172eec443498797161e143ae8d5b1be220924bfc47719fd04a609481528b7f16fc2f249699aca20924a8c0891af61d42487cd711b2a19b45868b64832f112c4af89df12e22da442c819689c718ec225814d09c523e63e8844b01623a7477386da91770a7c4878a0090ff278409f47f58d3a026a12fc19f13ba097a3aac2bf0135097e71f87f50ea904fe0cf88250ba238fc61a40ff8526341c06dc94b11350366149826f05a2194c0ce828b01b621fc12f84c901b1036e329819d071e04fc06cc26f0ca6290c06c80ff01b521fe5fe826f05a2290c06c8af901b521f61798721062d07263e086df0f861a9c01e81c9069521ee207898290f3121c66641e783d2079c5124875887e0fa2438c3e907ae0f5435a46ad842e1ab21cdc5790aca257c18482f706890cbe275839b10e20cbc05d888690e313ac23d8871134a0884338864f0632168c05d8b6690e708ec50343198c26193c32883190801056e0ad896890e322ec27546e58be2) (ReplayFast.packedGroup 6 0x26a442cab101351b36366809a864f0c9c04d48679b56026a418caab01350946128809a8e871d0c04d47fd9582026a3cdc95301351e0e644809a8eab23dc04d473b9146026a1b8c37101351cb65b7809a8e372c2c04d469d83ca2b3a31ccb07013518de50b809a8b7327f404d45a593ea026a2d1c9cb0135017602e809a80b7016c04d41d183a2026a0fbc1f7013507360e6809a848b091404d41d583aa026a2cfc1e50b49162e2c5809a8b13162404d459d83ca168a031c0630135074e0e9809a849f093c04d417983ca05e20bbc1e502ed077e0f281de83c307940f0459b92e6026a100c20101350196032809a8b2f167404d45958b3e026a0ffc1ff01350816102809a8afb165c04d44298b2a026a1b1c59b013505960b2809a82bb057404d416f82de026a0b9c1730135094e129809a84ab095404d435b809a245c49e81f906b624fc1b1893b053610a4457829b04d22e443aa4363927624b42be8363013630d40b78e8688530b4451f8d911d7a10a22bec637176e12a442d84e30b710d8e496863b089612a442d84e315aa23a433287830a3d0d6e026893b053615f20fcc04d02f7239449d406993be05ec03441b38896257c4ef8aff1afd062e4af89df07d618245d2404d9032013449e818b036607e425e86210c4e1ee44ef8c35028624420d9c4a910b6245c0c586210c4e1ee44ef87c30df21a9c3db87d5009a24f446787f70c72194c0d982470c9e1944456892d0f3612f465b83e3186a30745ff8143014e009c71784df180e3a1c092855b037e1a4440981d70741062e026893d0316245a120c03b18a9062e1468c35183a341c0a180a7127e187c21484cf02c204cc75e892d1ace0b2445686470c4e24fc3db87b90faa257c4ef8b7d11d20cec029cae10a1d013631784a910b6245c1468269009a014c04d8b91125a233c3fb87c30f721f0437c895f13be25c465b8777048220ec05884590e36062c474835b18be1a721adc30f08b212a442d88cf127e0b045828ed7115a136c1688d6711f223dc0cd89008483013402981bd837a026a029c0530c5d08c615f88ac80a70a34254885b0f861be416182bf00a620ec456892d05a2359c0a6817d03360d6c0d4404d8952216c31086270f72277c0268ddf03f3014c49641bf92ce085411881830d5a06fa029c269051a014a026c09b06c6245c146826901362e4449684a910b6188431387b913be1cb451285750ac632dc25e895f0f861be43db8967119e383c7578c07083e1c1c02681810a0206a410a8240809b245c4af828d1c1e3abc1408269172224b4254885b119e1fdc0fc86b5009a2da2396c4a910b6245c31086270f720a341348b91125a32dc4ef895f119e1fdc0a181471c1e0a040fc871b09b635e4026c9170952216c21e8459107638bc08f804d00011c6e39c83ec8da300fc77e469d892a105419d8b7f10cd158614c8d908953225425482991a8a28fa273ca03013512a62548269112912a614988ad12f220ec15e809b12a62252216c4d1162110663288c18877b158404d435d9abe19ac32786510f35073e0e7809a868b018440e40e1877a17a404384a881ab0f54243864506ba187c48f86270b6a1edc3dc87c10faa2fcc4af87771df6095c5e888751a2a022425383a10e361b4400a80e1013e1a4475180d48667187c2d8891e865f1214199867a85632bb404d4297940a026a143c55b0b360a1c2f2407580ea32c2143c239013507be31383090f720d144ef839b199501863da81f5103601843ff81ef052a2ee45a889a10a3e206440a82b110160a5c3298b4519ee20444f182870136156c4b6429783ea206c0f7829516a220645dc851f101601844d082b1102a1ffc4c28d47050f1ed41db82951516278c3c2809b0eee23fc45c87fd021235620f7c1f5103607bc14a8635050e200c5a285931abe307472983f717fd0a1e0f781f510363404659880283df07d440d8295052e20540fa881b0c66091c3da8221025e364c3358e1b1b6a139c216861d050e07ba14bc1f5103618d4319806109aa106429d406183ea206c14b888503ea206c14b896510321ed431a8bb914fe036467a8537102a16c440583b7082620440f1855b0ada261404d8b45049e01820fac7b50fbe201c39d81f510220cbc40c872d0526036440282b10d3a189c3db87b90faa277c418881f0c8e2fa45e68351102a2224164888b070e01fc25c83a69113064c75d88028d3b1cb407f832f10321ed453487bf0dba1edc3ea89930e5a0364402873b0fbe201c3238be9179a16c45ed88790d3a14ac5aa852d0bd215cc11d8b768d3b026c34e8802910b341c40f472d8e5a200c61a828d13b62c8a418cd07051a200a3cec2391981134e1688653155630d414684d3132a05bc2d0472d865e18944018c35183a0a340138d07103e22144fd8790865f07d44018c1d11e6394c07a8bfe8563050c39641f583ea2054401828d111107d6197879d0cde0ac40fa479d865e1e7472f88188f3b156c26a88a70e76176c7628627114e026c41887ff04721ed40fa87b90f7e277c36e8e3d0bca16a430289ef103d1816339879c865f229c04d88310ffe05340fa87b51b761194327832f0b06152c40c89ed0472207c720879c865f19ac3278dba83eb20c43ff83e10e761ed44058605102a0cbc4028653033a0b4447883b70c4e1efc36e88bb0136)) (q (ReplayFast.packedGroup 6 0x70412f88328e1320940e08833057e075229dc53b164d1b564128c1d18a21a8e0e08e7110651a5670989b08967121420784b284bf0a3c12f42d389be13740a88149193505d60ba82d28c7f1644351463d8c3e2fa22dfc7bf0dba1ee44ef85be87cf029c1f3828102863672300c9df12be2a2c7228d808bf718f42af8b208bdb25c44ef8a7d0aee33ca2bfc8d1167e1a522acc6490f8d146628c81b88a63131c1238c350a621e2a0f5c1eb1a65070641283e117fd046629488fa800712f43dc89df1bd6257c3db89670f7e04645f68c3b04ca06040a383d5150e0e140e080030afe0d943cb41a58faa259c31085b11676130c43c81830bd2287411e81a50aba15ac2fd8eb709d10876268813f052a1564319821d07ee20fc14a8633134e01422acc295134220dc67b88330c66147c416813f1042134441d80510042278c3ee4539814e1b521fbc05100420a5411182bf12e908261dc8c2b16e2082403a4367934a08120eac28d07dd06c60d881bd17fd06c6214866b0c9e19444b086f509a22c04074806082ff0a643cd40e988da0d9c08884770016002417e861f087a189c3e08777094e307424283f71305036e6ed8074818b17b438481111082031449985591135031606280db10c103162f6870909a2250c29c8945021218bc3dc89df113603142ff860114fa0a344d281d4818b13444a18539128a1c242f6810d022a0444420862f0f721edc44d897113be257c3e186f911b61fec0bf863f10b215dc07488b30e7624747578c9f018a2fb426d81ad17ba06c410483a68e770444350884082ff18bc3dc87b71136236c3fd817f0aee065c39d417f92e2257c46d87fb01d222cc32086a1123a112c65b8b691cb63b5c411869902fe20ba39dc6a112391c2644d8539128a1f840498d1c8daf0b443f2429782be0a5a29cc5db0dae247429c88610bda1fbc42081110fd91b5e2f687ef108204444cc46cd817a238430c86cc8d8302f437b87488bdb13442f6889a8c1f05bc3a445ed928618bc3e08c231761156614682a889c302a406444d1852a134431280510126138229dc809024224aa270c409115d134626884e1148a176c20c853b106d106620c86bb0cd6357c74444e189a236e449844d189a213842ac896510bd15664b285db09c201441f08c410ab214846f645598c2a193c3288667118a09e406380271abe0302270c34509c226a44cb853b105a014461a8c1d11e623f4384453b81be32cc028452181be32ca270c051004205345a8803f135222845c587870d4e23cc0848c7a89a326a44504409857e0fae010805087271a4408683a086b3028c36041d5928a18bc3dc897105ca0b5c44582d111660b04420889b0d42247422582bf0cca01742ad859b04020db41bb81d508fe3a5407e42f98952216a177c4d103aa15620fec26907b624d43c68a4d02862aea056c3d7015a0faa047cc8f06c613d2010c29b0dee023c3c88c9d05361bdc04782ef135601c4472816f004228fc0fe881900c22074303891e85df09a4047829b1971023e14d8a95011d0ac6512864b0efa08bc3ea8beb05cd023e4d58c9d05361bdc047870917fd023e14d863306b21bdc4d58071193a029c47282f9129e18541c98a8105de1d6c5a889a50562258c53582e70ab6023a1c9c43d089619b439d42ef85360be44a786150c660d642f688e5135601c437b8c9d014e0e4c177866b0cda1b5c4e6803f10fe28aa1c9c73b08120d6a17cc359135601c4184829b0c6617b437b8c9d014e239431281430a420e4c5408dc70eb61dc43ec896309c2139425d860105f212fc29d88b90e7514ee4ca82ef115e1b5c68a8be90ad600bc01e8b76872723944d5829b0c661bdc0388c9d087a112c39d81bd072514861ac89ab00e20c2414d863311ca1bdc64e80a716a22e2c3c2875d150235fc21e86f50e750d664d5829b06b2189429088d9115d14864d580711bc2239c4728c9d05361bdc6a8844d014e24b408885ed12b61dec353876f0faa18cc29d8a790a4114ee29d8b9305921ff22f6c29b0dee26ac0388c9d0c4a18cc2f6860f1d2a24cc42088f7111225f439d45ed91ca32744d5807105361bdc3198929158617b2494c43d08962e1439d45ed85362a542f6860f11dd17b6312829b11b222bc31988e5135601c437b8c9d12522ebc4108861139a0b0442d85ed0e7524a664e80a7135601c4472803f0dae183c14d89ab127e0d6647989a506b20b9a48fca951015245e0b788c08d7b2f4c2728a8709c215ac35e84c110e1244618880b3150d1ece3d9827f0801235605e816f156909fe2dc827f02de0bfa45cc56906b51cee40e875f0659134e32788b887271cec060435d87260e5c1fd41f187c2013449d81f112790bbe1f0804d127607c646a84d310760d741348c1d126e26d47178ebd0272222c16b811b080e0bbc30e80910cce07c2269c3e11801026e269809a8fcb2cac04d41e583ca1f92487ce590135242e0f28ec4899b079426642438486026a074c0e90135240e0f28d4091ff2f5404d48f99c2a026a47bca3b01350fbe1f7809a82e305c404d48f192b2026a470cda7013503b6076809a91b3240c04d41fd83fa026a047c08f0135232e692809a853b079414e44f189e2026a45ccd71013510c6218809a885b10b404d48ad9c6a026a25bc4b70135229e0f28e929147393404d48899c02) (ReplayFast.packedGroup 6 0x11e409f447d88fa04fa06bc0d7027d03ae075813e8cbf19cc32f44998ce612622ebc6730bad176633985d88bab19cc2ea40698d1201a2340c68100d11a1634280688d071a0c03446878d0e01a22e5c5cb00d10b86170806885c70b8c03445cf8b9e01a216cc2d900d117262e480688b87170c03445c58b8a01a232bc65700d1195632a80688cb31964034457f8afe1412074c46501d10c3659a830c84af3bec12b468d8c121a32319c2f710e102065d980808b9b1e842e644c38c46130a132c4d10c650886132829083cb08840f2473188aa1cc2326c6210a011926324864c8e830bcc3a041af8c4606ba3b7c3d510e91d9631d86788ebb13445e5419582be0652111c28d04451d6e13988ca8e67131c399474989a22c0222bc52908ad094e12988ac8c07132430147398a4e3a0a39ac02111451bce0b68e028de309a43bf46ef89a23482372c84b0fd11b56060821a8d8323ac26888e88927124c03442df85be01a235dc47711f10856323861f042a0b2c33c46ab90ba370455d436d8ab615dc335894086d70db41b544c5898a1402351c3b111fd1a86127805b02ca081216fc2df0c71186e16f806886fb0df41c084e487bf0f7c26b457b8f2a106c18f83cb0a4e0f6c6ee8a3108d619f221fc4110a361d1c19d8485095603341d88aea836b06d4034432f8d7619aa06ac43f01a9098622a857b0cc9048631d861f07a204843b2832f059212d433c843d0b522c142ad826084ff0ff430d827e81fb03f409f4677827e267c5b08c1c8c670a445ff8633128119362b28d568c6738346768bca8c1f0a34492460b879e36c2265c4cb02c227ca13ac6a1027d04de09b8d6b04ea3b1a301c58911c117ce2638a3d063e28c451a829d0aab0f7415f84d71101148630f8b208a3f0f3c3784419926210645ff446988d204fa28cc3dd0ca21e2a136c26d027d135e1378e7888cf119c09f44bb8c32168413d802704f112c614985f288d711ac51c449583361422182c323060909861e882610bf1124624a806888e320ac09f445b892212c21f6c0b11119099637288908033182c133826500321a42060c0c107a711843288c191a0621b21d7c28b033601f21c5c9c712be277c1c5426b82a209aa1d4c14d13cd0d56184830f0622135a158c4d10055047e12e87748183383426880c11a42204c4aa4119897e159426f40c1823e04640cf86710562134423a847108da002c0048b65119a19ac0bc80c118f90ac637a847103622d9208cc119023e204a08cc0c7023e0ac4034861f0f8a18b43dc895f04ba1dd456d86610ce2046421e855508da0ea46b780b11501047e08f82fd8b26002400582fd060210a42c68a6d02f230d44cd411f8b2600242ed845b0852156c5a385f10286031c5b2829904ba09e455d89d50c2a047c44780c085631254158873506aa2852158c9a30b261aac230864d1dee2d92148c051112d086e026889483bf086c0ef426d81be1bca06ecec1108902ee05d813e80470a4401180690a3e341c42f40239356214c01189db10ae09b413d80a704f204cc09c81430c4a14644578647004212ec26882f90fc621241588633075e2d7c184877d0f0a1e043ea86df0eba1e9c47286bf07da2f441e983b70c0616d42d68a4f179a08ec2744023936a2e1c26882f90ffe147c42f89b511ca050c3128519115e191c4d58853004212ec42b81790562009c011827b0c6618541d7866d139a2d7c21e813f0f0a03743bb810912b5147e01086250a320afc45745199b220abc01387451b5e0aba25dc4d105f2156c2b8856d10be215c123866a88df251c034439d87b6316a1cdc31f0f2a0a5a1c5c39b0715078e2d881e285531ab4082808a84bf091c33b41c1852614620dec46f027d06560ca81cd1639031611c857115a101a644d81c1128a031414681bd00d1070640f82a9018a091c33681c1025e1f4c5df839d027e247463484608367277c4af844b03660fa40a78738818b24cc25d82a91296218440f80c504be24fa25dc28d186a1bdc30743ef823e04fa034c2a9129621841468069123a1b0460e42a9855223944a142a9928614844a1829b0042252c43084d1127e04fc1548933029a15b425d80bb123a029c268893f0c66147c4a2860712ba0fba28fc0a7170a2eec21e8b1511dd12ee64e894287df147c477436f85860082034c945051a09a40348933192206f64ed8c1d05520b0c351406980d224fc062881e80d32514146862f06de1ee42b481bd027e1164034436f8f7e1b743dc89df0f861be446d814d0aee0a9c2f682c309ca0afc2258455088a04fc18488b3023e107c29d82d11ace0b943a6893f02fa08bc2f581ab835633c41df425f847215b40a68ec3168e1e9c2f2862f043b15b40a687c30f721be44ef8e9b042a0a9c61d86ef031107061238d92827f04fc0e0882083ab0dc417541c183aa2104412836f10761b5441b821d107a18bc3e186f9038220cc1468c4902fa3a6c1f741d5838220cc41281d50daa20dc1b7883b0ada087441e81c1104a18bc3df86dd0f72277c3e186f904be208474d83311b0a1e7445d8ba502fa16a41db84bb0a1e0cec416473b92021f921b7c82506de07040ea883286df0dbc41386d5104a097c168828d186a307475e8709804e05e21b7c709107e0704419873b0cd619b42c1836e8e7720fc0e088330c9e38ac1b78dc484bf))) (q (q (ReplayFast.packedGroup 6 0x14e631d8441090e1f62240c3ef171909fe05d827f037a1ecc20d85ec881301f408d82ea810302040818a58880f16c453487bb0a650e164bb86f0829725c44af844b1afe3abc5b48d19070a07a42b3814b0d690dbe34984e90ede3bac75742ed8f520bb2195c32b06dd101616c854486df088c45482c105d30a7c08d837112450b9e08d807c848b0b9c174824512010cae11182bf115103c6472836f04ea03c449884d1125a0084195885715aa0a6c4898405152a239a202c44b0042189406287a51af2102429c436f81e20dbc498432b82b226d2078c0f111ca0a6c01084d10656242c4d583990c2a1012195c29b0cd619c430a88c506560e62202c66d1b261202078c26909a224b414d8021118a253c6a881590272215c11c87e908d211f407880f51ade0ba432787bd0cd622a42ad854b080e1a042028634880f0b243238b95126e101c49a47e9929e23140ac8857017619846818057023601f416b854482b305a40ac8752856b196417082b488a31144148861f0c4e1f0c35388031202042419f8077187a21122c9c3dd16c91146228833f0b261712259c2910c3e35f4148861f059212cc56347e188b20fba3eec6550d091f663db87d50f821ddc77d89508943187c2a884a50672121c48643c1876212841e043cf879e17e23e9c2d90b861a0a1fac3f506522fc469b4029822200a23e2c5c505c60bf4367479b8c322e5c5ac45c1968e17044ce43b397f229543174055876601523cbc4910d090f1e30a866c80b700fc5518de50c5d007602d8397071a0074102409d82e6165c0764047808e0f1c04e46cf8b8a1a0a140cbe105010bb616c82ec856b073c15a45ef80ba018c40485ee8d9306f420783ef1cea03f21aec40f06b91a7e23d866c81df185430980ee8ccf19bc327859a8c6311ec05d8ab68c17104447a89070c09160e05d858284ff02ec0de827e8bdf20c43c945ed9bee03f22d0c5a10f2517062bc88628b4305647274583837a2ada267c4cf0b06156c21e80c1160a183c44c45838b061684307854b072e2d922d0c49105b21a1a2c9c33d08dd160e217842b0639143630d8684899f183c148445189221a1a180c0090cfa002c180850e8833361c31542e385c601f21c4c535079626ea1bdc63b16350d4e2f689c6863b0b6434242fd8c22195c32a867d0a0d0a2604289610b8a0a1616c868284cb0c240a68a7481d3187c0c54085810a0cec0748289050a2c9a0c5c69f0c5503a60c58651010a03a428d866b0a1a17bc28584cf0b8e19b4234843d09a20304030811106e601f46de8047186a0d4c1f6830301921b24529895f0f820fc451489188317062c042851b1a9a0cec042418b83160214074851b0182170419d8009078a164c1b3831d06a636f401a8c35052207d41f681110d9e28a20c5c08506ea168431885c70a360bf4305807c81d302140608caf0c0902160428caf010a034406087490c3e03a42c9858315b618b433e800900161f0c2d086a703161eac05380bb1a92044453c837a8317168417f86670f1503a604280d10e9219ac338864f01d20182068cb6708ee1194623899b0cd501562bc845100aa0c1c1c4408584ca134401584190182062c275808501a2187c3cd88910c4e1e5c3dc86c112be277c2ad8d808f37030430f841909d609940c580850ca2034433684690f2e215c12e87c48f2f2a244e0862c883313ac04286510f2e029c058836d983a200a132c18b010a194406880c10cc213ac3cd844d06da02c413284eb0cc2176c20c861f06f205340d8880286db030427586610bb611341b6861f0c4e1ee44af8a8108331064448436d89a20a4449781b1029a0db458a47c7951a371a360c4690ce107be06b8a428317021432880d10bb61b0447388e30c3e07bc3e3884d0c4e1ee444381b10cda19ac21e855b03151f1e12e88870f8b0a644ea8c1d157e25323cdc6510f2f11a433641ef814e307444340859c1a034426881ef036201c40428d6f12aa2b6c184861f0c5a1ee44af89df0f2e156c68b84e5014e050c0a68abb018d1e5e31687b912be2a341bc8c1b15010216330879704ca01c4060861f0b260d9c54685db0c561f0c3dc87c10d4e257c3bb8061043e02c408888dd01091e5e2c98367018201c42ed86c10c3e18ac3e0806101622f5a1ccc27b04f2009c61841ef81a207ba1bdca6d018d0d9e23e867083df0a443f38883111a2d9444388911336187c1bd8671087a0e6423e837903de050c1b3478d8a363b423c2c6290521135e1ee84d68eff1e9c348c99314d119ce0e9867305750efe02e80fa86fb053430f862d0f861be412087bf0dba1ee465b89df0f6e1f542b68b5f04723a6c45d8ad918760df41df8a990e9e040c62b8690802b187c5e6856d04722fa406a851c801f00540078aa28ef702e417f445f88be275a3bac6590eb7186c34142bb83a61d6c06b82ba807321f42748039002a2dca1aec3db06ba291a3b8c5a9090a1a02363cbc10d8e1f54764468989221a02339c6110281120e0328204823b047423184b48247172434140df81be048a240c0df090104fe06f848281ef03dc09f40fb81f604fa07cc0f9027d047608e813e88eb11d409f447388e604fa231c463027d017602e813e80c7018c09f40f181e204fa05cc0b9027d02de05b813e81eb03d409f411b823604fa23dc47b027d0196032813e88f3) (ReplayFast.packedGroup 6 0x25c442c89df032e190427c8665087a027c086844700de332c1818a59014e2602037c14f00de1f0c353841f0e821e6463185be813f18bc3dc89710ad2190433284f90f7e1b74539885913be30ec0cb87c30d4e1edc386832b029e0d7c0d082350b5e179435a8211042e099c155809f01910d7e08a84a3041a068627483a70a4a332a00fc02d1006211412782910c5e1f0c35382d9052606841138109023601f40c88a59019a007c3b5432b8ad218bc3dc897110b21efc36e89df088e1bbc5e98115041a13a214ac29104b722544d2862f05b21f0417587770212046c03e85c9050a1a1c32b8655090a2d94255857d0d4503ae07582b284630a54015421d84ea246a070c40501c1068616c8d42806b060426285df15e5007e0538035003d03860708899005a25842698caf0d762d92070c899111a0a44070822312c21134030831d090a00a2070c21d113200b44b080e105b20c742e5823101fe11a412d40ff987e0d9c5b240e181fe22343108007097a258401682230fce220c40186270f6e1ee43e087bf12ce257c4ef8cb70eee1b7419585db050a0c742d484850c9a060c0c080e1151a156c5d081a1144903865b480e10726129a195c961112a10a41b386c10fa62d92169c46913190876016821d0d41096e173832a843b258401680f709a6368c33641f3858609d209ec44d0715033e49d81f1053618d420986d2815f2504268893c805b101410e8007052207cc016804312c20a2444a856d1d861e9c1af8ef4805b0874016804385862262016c845043a220c3f3829103e6088c0038961051222542b688030c5e04443e087bf0eee1b744a48873005a221c29180cf0c5e1ee44ef87c30d4e296406680af0152010c16986a909821a3a067c62f0f821ddc3e186a70f72044422680b10ec2093406783b1142604f210ec29103e6001c280889904b6240c44086590c361b3c44a85770439096e2808899108a0afc12d88808ddf18bc3dc89df19be128c22344098c3619643ad82310b5214cc11784088d070bf41424501852207cc0038289112a03fc2b6821d8c5e3b0c3d3821d1de910d62e2886f086907ce20281f2875302dc1ba41f3800e0a440f9889911be0b0c15f814d1102211412dc61b0526096a091c86f024507ce1488621000e12f4111896101fe067c3f38883100607cc313889504421edc3e187b90ab615e42b289670d4e257c1d4811117f20a142d485c30a0206041e7888d12fe05645b243cf889a02c4056886a875325841b386c101a22d9427585c30d060ea41e7888681ff03fc42241238c36048c20446ad8cd61d7423486ee8047008c42e43cf85c621bc1e745b3897a1e8210cc95f06121dbc4ef824d0892120a0e2c309076e1dbc5518347007a0ce446887250e3a08320c2c6ad0b6606140e28d0504310596187824c805b0edc66d87710bc5007e0318165003e00b2370c5950dc119fe0a680b114ea0c3c2268b89022218bc3e187b90f821a9c4af89df0eee314c5e881190cfd035e30d80d68b9f1b7445d44478c5e1ee44b8885913be1f0c3538cdf09ca137c22784bf0e42218a15bc453022218bc3e08777095a1ee44b88ed712be1f0c35380b11712111c3988eaf18a61b6a06bc0d7056d08c62e78682844708c44b082228a9719ac6c9854a895f12bc0ea454b8a961672118c2ed04611d4e127878c846308c42028898846308c420288448463001c3ba85770ea60b642488687046217c42e24231863a1964118814d1a9e1e9c15f879d0b520b643418659080a22023bac2d9080a0dc43c682c11102196431b8774888f1164223478d87de0baa2e5c6550b961a0a3bac90105d5143632c850c8ea71014148471b87de0b640ea46a181ee2502340c6a10ed50ad615a807c888f02c4340441793be15a4223841709b91b862c580c68d9716a43ba451b8a361422344c61b10611a062b48d888bdb1ed440e454d8caa170c34441a18b52173c2f2862103422ce2249c4750cd9120e1848d8109ca13746658013098210e4370815288ff1964139876a85c3277c4af860907ae37ac36541238cb20b8409144358a361e346c187c486d30a4c1688227155e240208fc55b023d0bb614982ed05b20a4c48081911612088a12dcaaf00fa046c12d82e483a70fbc16c829314dd03de14a82e8803b017407e80f701ae11fc38d801d03a60da2113c24f044d0cbe657832e877f11ec1ed8ab70c0a02e4328893506e50e661648b9312ed07de02e811b08fa07dc01380fc857715342a58b3684e709cc15d41f78b2a120a07dc0d7077e03ec40481f705650d7e2d48284865710d41b883bf05c60baa0e8c9a503fe08140e8829f80ba01f2111c4910639001e003889082b3194467340f189260c72003c00702b2215a003c815065624c4003828d048a03c449780c1125a30d40a1822304d2067c5bd88e70f120e6423a83ef00bd091614f835f0489001e078892f0bda1a04496875310ae30741468c35014e354437b81430266205409282390c5e1edc3e187bf0faa1a9c37c86dd16ea06a43d48d671d7a22a416c863d0c3e2f34003457f8eee1b7c4ad81150afd1d4e2e88d51198e1d4a3d4c92d0472101446387f30b621bc626185e88d0303c44978c1d11e620540538b6a82b309a414c815904f117b62f680f10c5e24ba2f6c7c30d4e20542b3c11114463072195c28d0655)) (q (ReplayFast.packedGroup 6 0xa42021c04b0522007c14d8019004608e4003814d033e010c2b685db00e2192c4f188ed0c6a30d460e84cd0a8a009c07081790332102c28740238522012c472829100960a6c4d482910046012c0218071012217444da81690e6d024600c82910046012c1db8d97000e00642b681e3003d012e0258091057e22bc148828d183a30d46b381331cfd0246025804312820244049c46d06ba19c2048c019005608e4025804311d6001c2b683b70bd61ebc3538291183a02ec156881a8097010c47580190bb6007c003856d1232012c31d8607052200ac0cf8d85124e0afc2a08781115e0b0c3e787a707de19943ce843d0b520a346b382d11976066c1728e3900fa024407e404b808600642ed8941009600ac0cf8541052230d460e8545004e038465d87788097001c02188eb1232006400f856d0b6212f4535877d0f0e1e044b386f90f4e20d401582390bce0d0c46440438086007c00c804b000e3614057404b808608c404982908087012c161801f12820a4406b878900860a3425d85190c09038600c85db003e152c115864f0ba9035e0258c010521033e0038019003e16c43be87a303d502be4618290812729c4011408d884224da02acb3705761d6411485d48097007c00c829100960154011829b000e36145c140558a6e25aa025c0070032007c148856d0096361411c8c35051a307471c84bb03323af419d8d670a1e0b2445785a90c8e1e745e3839f0f49012e011829913ba38e43554043800e007c00c8d850055006602582c300aa0064021827503f1012e021801900960154026893d08da103c0f240558086183c00c404b8086006405780c102f5010e00c80430096007c30f88190c4e1f0c353856701ad012e02582c300aa012c00f80430c3e00641a28111011a01c406780930c4e02143e186a701c230f447640e1803e044430f86270f821ddc3e186a7087d024e003814d0222007c30f84bd0c4e1edc3e187b90f82259c35386f913be1ddc3d0844317f227c41798092819f217c62084651c1a310423b80c681270a9c71e89f10af20e8c3a08c2b14f606045d4408d8032015402585d11c4a13ac04982bd19550156046804b089a010c00f861f000e189c3dc895f05ee19fc02a408d80960b0c1a24055816204442268a290f861ee43e086a712be1ddc6fd404b8032012c02a808d183a010c00c8007017602dc42988c1029a237c15f88a5051a06646b3408d80320a64675801900aa012c05d80b711820afc44988a480ab007c025863b000e15dc290804280970064025821d09d602ec23d869f0ce20c64077404b80aa007c02580850086001c00c80a7065a063c42f8265133e23b2025c04b00ab307400c404b811a235c0218007003e187c25e83450c4e1edc4b387a10f72277c4af8019014e0cb45e88055029a217c02588ed14d635a41eb826a80ab006419680070086007c30f86270f72257c25e89df12220a3446b861f0c4e1edc4b387a10f861be43dc8c350ba204cc42f824100aa359c458408d8032307400c8043000e30dc5a3855b0ce203d447940558faa191c0a28bcd037e0f8c13b404380aa0b0c02180cf0031015600c804300aa198413a835a80ab24ec14d80af03e213ac34f80bb1415010e02182c309a2006402a8275123101561588019003e010c31d80070aee134424b84e30f9e23ac3c08ddf0ced010e00c80af0e9230043ae84d10d5a193c6d14019811a006444a80c10085006604682c30522001c00f889511320a24441808d0c3e18a43e187b90f821a9c4ef8777100604442218019108a08840a6867f054e0ecc2bc899d187a1d0200cc007003e2264144861f0c521f043bb811108861efc3db84bd11061f9c06c88810c8e038409e8055003216dc32440198c521edc25e83a3086e00643d8835914b10386149888717ce001c00f88990512187c31487b913be1f0c3538883168e04640cb85c10af21c82046c08d0522007c0a88895057e2204240889514521edc3ea8121101102364018291003e054431d80070aee220c30f8b2114522c143db87b90882113c3ea89df011a05342f882a71b860e8c24f849d0e4a111c19c8550811b054415f8881112a2114168829301c100f608a803d07720232108c5b70d85054644a88830fce007c148861f000e2264060828901a212f444686270f861ee437c895f13be05940a88845029a0a9c5d28deb1716156c546880316d209043e087770f6e1f544b389b30c8a1b6c35a84a5030219d20a8c01f112a2264003829101820a24068888d0c3e189c3dc816513be257c3f38197028605444438293049505460a88149061229ac2ad8565151a18ca0b2c4490af205920cbc25d003e187c00382890182189c3e087770f72277c3db8967168e2e2c08c855b0af2221c54685350bfa17d41d885a9094a32f427f40e1955e0b9c48440d784ea013204fc7351869007e202801e80df0c240d9401f81c2088c4018291003e00b4317404785822202016c7c10eee0b044bd8881090a143200fc22301c20a444018007005a0a542b4801f0c5e1ee43e087bf12e21b7c36e885914e6011c02d83b70f5a2cfc183820d0bc601bc31787c30d4e043461e406f91061f9c38285ab11a1011e14882950fce220c2b4862f0f72065c446888700de220432c826f01ae0b7c15a8b6508fe095402e811b008d01be2b4862f0f72) (ReplayFast.packedGroup 6 0x29c3644063916e09cc03140dd8d4a004406e40ef8c261974407406381fa100c03182fa81c3347c2f740d7913211b46578c3f0ce1033e003801f0c3e189c3df86dd0f6e1f544b385690c76004425e85b110aa0aa45ed40af8592089a025c5c703360b740e7822c8027004406e82f90022269400d844b002a007c31d861f000e012c184862d06f22c843dc81430ab6257c4b8820505ee2a043b780a70026208c44286e71006054c6ad812500c61daa025c01500360be4008804b0fea221a025c011134a14d402581bb0896007c31d861f000e12f459086270ab6158c2ba87b70f721f044b3895f0eee1e8417b87d9197a13fc2d485bb0bee2ddc1d88c728097200c0b18e8c80370be400f80150c3e1894008801b1236214c21486f5010a18a43e0877700960cf42118b4b012b2b7c048c4990819012e00886f5087a10a4048817080370be400a80110036217c0d8884480370be400f861f0022001c4e4801b067e18b43dc895f0126207444c804b1ab622140b1855b065a02dc10281ff0276017402785a28127007c30f80070c5a1ee44af8309002210a437a87c7087a06c40a183f1100602c423481d101fd006e00889c905f2024c47688990a6a221414c85a500361682049c01f0c3e004421486f5087a06c43c288870f8205c43bb8091876212b4084870a80a70a4c174404b800e277c0088d2d0431005600a802a80870b44557802385ce089a00cc47d05a5005600880210521004600f80070032008c30f804300a60f8412c805307c2007c011861f000e010c00c86270f7e1b74025801506a605343dc89df07063674153856d187634b43e186f91b0a08e404984fd0e82107c00886e91969014e0038043029a005400c801f0046187c2b6805301ae025440885a70121025600380190ada008c00f861f0086189c3dc89df1a5a08e40a68259015e2bca048c01f0032001c2b68023002a014c06b861f0086189c3df86dd009620e41a9814d0f72277c1c18c3b1a5a1f0c37c8d850472204422284b90dd21d340c481aa80a7010c00a80190046007c30f80070c4e1ee44ef856d1a5a18ec3f3888d00f60242021c01f002a0064011861f000e15b402180e100a60afc1bd82c3012a0a3448240958c4e1ee43f18309088a115420b87fe80a7038400f80150032008c30f80070ada0a64029837b087a0b0c4ee80bb198e1eaa029c0e10532010c00f80150032008c30f80070ada0afc31387b900a6180424d4043802a03840f980e1003e0064003856d0046005406b80cf10a61ffc14687e30c3e0dec22a8a290f72111420b830313be010c15f884705860fbc42684150676359c168819b05ca01f404a8206819f0a6400f8019000e15b4011801501ae03bc16183ef057e033c1c7889e81df0a6400a82c307de0e14067c01f002a18ec00c8023019e1f545c082c905ca08bc20340e1908a008c00f861f002a0afc44086270f72277c021838e81af18ec30f8b2100e1010e00f80150046001c00c81e7080d005600c801f0046187c0038015008605345bd85ed012718b41db85cf0f7d010e021809310be352c61a4093802a0cfc0218019003e008c30f80070ada035c31387b912be277c07080ef0126214a077c5a718363602070c043002a001c00c856d0bb60a642e8860100e20ffc236888f0ce2184c372859c81af005419f80430032007c01185db0c3e001c312856d0c5a0edc3df80530dba178c2d480d70a8230d460e8cbb0e11035e0118007003215b400a801f0c3e18b43dc8043053217441db87bf0dba178c2d489df00a6035c25d8519183a064c0fe884b0c9e0c0206bc023000e00642b68015003e187c31687b900860a6430082628097006400f804b000d014e3df86dd0f72277c3db89670032007c003856d0681005600c801f0046187c003856d002a014c0a682390bda189c12c87b913be2bcc69680af80620df200ac0430032007c00380531b0a02bc3fc88d711da005419d80710822260c30284330c1502be00380230032007c0a6819f0c3e15b41468c35183a07d401380a70c4e05e456c8ec30f863af43d387db0d4e0b2445d8c090cf5014e0218019003e008c30f80070ada02bc426828d186a30740a180270e8a04e40998627168e2b643db87d51d7a0cec1648052815f006401180070ada30d40b481430ba22d1c4e88736809716d463f40438032008c0038043009621140a682d48097010c35288830fce006400f80230c3e001c2b6862d076e1edc3e087bf0faa1b7c3bb86dd19c621cc45d820d0bd6178c422822f0b5a0e3c1498881179a012c18388d1068d012e5bb8dff13d612aa021c01f0032008c003804300960cc43f388830032001c00f802301230df4401404b908a1a94021c019003e001c0218d850fce220c44c8887002a22341df83db0c0a10442328ccf0f9202fa00ac0190472001c0a6801f0046187c2b680d50c4e1edc3e187b90f821efc3ea86ff13be05943bb86dd002a30ec15384e506ca3bd443988bb06221bf42da8ce516ee072c08581ec8087221c00c801f0046187c003856d0fce211444c80d9110228a43db87bf12ce1f5436e8bcd17d221cc1d086eb008605240c38b3b13a1010e0118019000e15b45a389d08047012c148801f0536008c00c8007008636140cf82bf115e0abc6d68d91004e06640bc404380961cf402580431356)))) (q (q (q (ReplayFast.packedGroup 6 0x1435f806d015b007c04f861f000e012c31387b70faa2f345f480d500de1efc36e8011047e2f3c274406d822a2962002c06f108a007c04f861f000e012c31387b70faa004404d8083179a019c3df86dd0f821b7c3dc895f12ce02cc055806d000a049c59d81c513a2221a036c067015602cc00f86470096027c00380d50c3e189c3dc89df12be01b43db408380fe020c752409b802201bc009805310bd020e0418e2d02c627da041c561157101be033809f003e187c31387c30d4e01ec0378bb318461f9a03dc01f013e187c31387b913be220c61b855680df027c0258067002201bc03d8c69010301fc61a809b02ba05bc44e407f91020b4404086530c7220c40f7807d06e21dac0fb8b6480f7004c008889911b222c2037c01f013e187c003804b0c4e1f0c35387bf0dba1edc03381a501aa1ee465b89df12be1be43ea8be9179a00ec25c806f028e16141eb80ab04ce29cc2ac86bf087500ee37483a7007608f462e406f9d3e12e2036cbd315d20d5435e406780c2018e009881c80af16dc2e6403180fe1772009c0130096112c00f8007013e187c31387b912be0bdc01882b70096007c225861f00620b0400880ad134a0dec2ad8803100a139c14682d105ca037c3c8816f01d900c6025844b000e007c30f80130c4e1ee44af82f70f861be41bd85750ac618ec03d805700c600bc018806700da06b442884db0e0e1dbc20f40638026012c2258007003e187c31387b912be0bdc3e0877712e21f0c37c87b70faa0dec2ba85630c7601ec008806f00c614e43ec8ee710462ddc38c82150589015e00f804b0896001c30f80130c4e1ee44af82f70fbe18ec03d837b0aea158c03781b309b61edc3ea87c10eee3bec02b87c30df2004440182c5042a1d4403f808311160c92056c04b003e187c31d800700f60f8410d409f8022027c1484015890e095a009c01f0c760f840258007002a004c30f807a8143012c00f80e31a22121c59286da80af012c225801f0e2a1c5c21b86d9090e309c04481168097012c06482908097012c02b84ea80c7277c4af814f09b2136c17086b90142270a02fc19b0b8e146a02bc057015a012c10d806307de004436b4057815a015c00f805f14521edc3ea806307de004430f804b0002086c26789a50f1a0b2445e8764815b015c00f863b000e017c51487b912e2396c3df86dd13be264c03183ef009615a45828d2d187610f422287690022373c008801f000e1bec21b84bf0b5a15242d781c680af015c02586d50096015c03183ef127a23cc073405780c60fbc02f804b002202b402b80cf08ea235a056c3ef05a218e413680ad051a1d52067c007003e017c51487b90bda32dc3df86dd13be257c3e186f90f6e1f544b3806307de187c0258057087a11d41368b690ff2226445885430c8e2fa406780f518760934602868f0d320c3c40683cd074e0b34081848d01a6041a067c28d0ff2004406780dd814e0a02067c0070ad6007c51487b70faa187c5f487b912be1f0c37c86a717f60fc474e843b0e0a136c62240b580ca0382040c6530c6d017e040805f05f21fb4422405f803e017c0408007145215a43db87b9160a1f544af89df088a1154422800700be15a4696801f00c60fbc0088081044e0da444083990906221a02fc06307de004402586a510be11d433886e101f6017a056c3ef113219c407d8c3e810302d400f80ad0c76001c00880630ad228a43db8b05088a11543dc89df01ba0b14146860107ce02043ff87df1016033c1c24081803e28a43db87d50c3e2fa43e186a70c76018c04040dd800e34b4008801f0e261c543718437097e2f4c66585ad0d8a005c09440ad8022018c056885f110a0a6471940ad88ea02b2031c04b00c62234031804b00e1018e03180c9851a004412240b58c1e0be2056c3d30ce20f1c0bf86e080c7001c07c80c908b2007c30f80e50c4e03bc0318b050f6e1ee419f85630aea259c4af89df016a220c3f38803112a02b40588547097a037207cc0c901ca0be422c801f01de2c1408f884481df116400f80071452200c44387b901622eaa064c5ed003e187c31380b10f861a9c008824506e20a0c57880c880c7116400f861f002203945148b050f6e156c3ea82c1112a22043f2806305920f443b285a911fd039e36a889881cb007c40b800681bb3abc35a841f0ecd035e30f82cb0b761d92052cbbd10c9018e40487e48097012c010c0110522008460e828d0dee39fa025c01100c6037406b806301ca012c20d8011112a039c02382d10c721cec31b845f0149039e008804708360b4431c873b039e18dc1598a4101dd0396008801f037a0fbc08c8895134a12cc175404b80c6035c008804b01bb3074146860f0dee39aa025c625112a011c00889a5110e03740cf82d10e761f94025853d08a1018e00f80d70c760374003861f002215a4072841b01ce06f41f78119100628a43db87c30f7e259c3ea86a70dba018c440863d01ea020405380f9165e1d1a07ac007003e16c45a389911675018e16880630c7203fc4b440e7800e15a400f8011160a10f407388011005039e14688d50dee3b8a072c01f01ba039408c8803110e28a43e186a701ea2f02072c0d7000e15a400f8011160a03940738a590243200c60e828d0dee352206bc0110216035a08cc01107de09fa085c28d048903fe077827281eb) (ReplayFast.packedGroup 6 0x28a43e087770f7225c430f800508a61f441bd8ed70702004a00ac01f009600140088ec11132211422982c105262c144408d670ab609bc0c686810961004e003804b003e001430f86270f821ddc3e186f90d4e1edc3ea8453002618ec008811118be2fe40c58c2508863bec05486b5028e082405040058006001445f82751105001600a8011000a03dc00c847b169900560028003002e005200dc11b0f99005e02b804b003e187c0038005002211ec13a86f50c4e1edc3e187bf0d4e1b7400b87e70036069444a401b8036004413a800508f61bd402b80170fce198444a801f0c3e012c31387b70faa18f45e687c30df2004401d8711058d006e00280110101005e00f861f000e015c02580050022189c3df86dd0f821ddc3db87d512ce1984001801b00d6191c31e8bcd002e12f42d884ff06661e8443c808b0ad6157465e8b7708ba04544ad4017803e187c02580050022189c3db87d500d62f3400d863d05421efc36e87c10dbe189400b855b005e1f8c370808b084a0efc2d6851d109a08fc6788032805f0014008862500d60a8400b858b0b2a156c00f861f00ae012c31387b70faa2f3400d863d0f7e1b743e086df0f861a9c0c9806d11a201bc01783bf14961faa037c04b0022007c045823f0b521474212830080db045467880cc802f001423d80110cde1854327806f049e01b416b8017111501be002801108f619bc328864f0dea031c0328a610a820dc4337864f0c2223c424a866680db0a4c3ab40318096007c30f82c911160e1c018406b800a00440414053817625a200dc6610096004400d82f908f61bd201bc4c3143900160028037000600f600883eb123100de01080058006001448d827511310016002800309d5005e02e859a800b014c0088275003e187c02b80070096189c3df86dd0f821ddc3dc89710f861a9c3db87d5033e18ec31287e700de069444a89a5002e199476b80050ab615d406b80370fb2129c252833f0a7a0f0201bc7e70096007c2438b77022a01b200bc01104ea015c025801f0c3e001c31387b70f7e1b743e186a70fce01bc0d287c10eee1ee44ef87d5132618ec0018441089e005c21c86af00d62b1c6bd803700b201fc3a0803f1d6e13a46ed803c80ff001c25e866309b900de00f861f000e012c31387c10eee1f0c37c86a7002200dc6358eb701b501ae025849f00d9005e025844f0882001c25e801f0c3e189c3dc87b70faa18ec2b185b700d608443b2820f002d01b600f861f0c4e1f0c353843906ca1c8c376806d187a007c0258007097a187c31387b913be1f0c35387b712ce000c65e83130a0627c40c181a3019901be3f3801f0c3e001c02586270f821ddc3dc89710f6e1f5431d807f0026199476b8efb0aea01bc4908d7b01122d72037c7e7003e187c003804b0c4e1f043bb86df0f861be40088485090e01bc1d1803f09421c94734820880ff1f9c00f861f000e012c31387b913be1edc3ea863b00061104227807f0ac612fc61d84df029e02145638d7b002e2f34151855901260f640518a5c8127001c00f861f0096189c3dc89df0f861a9c0018bf50341005e00f861f0c4e1ee44ef87c30d4e0044162870f002e1c0c01f8eb7059d021600f861f0096189c3e186a7090a127c61e806e80ff012c22784410fce007c30f86270f861be43db87d50c76004421b83a3083e1c54392807f1af6370c01d8bcd058901fe00f861f0096121424e83390aa201be3a3888680db00dc066405380223b04029884480d7001c25e801f0c76187c2b185b704220a943b240438526010a00bc003000e1c4c38a8727086e12fc66584df002e0c4a033c003000e1a6c64d84dc80c7046c1b8880900fa073c075820080af015c1b680bb1005015e00188108067012c1db800706962a8c19c830712190066001801580221cb426980188027007c6d48006800b007c31d804b0c3e00440038b051dae0b142ba87150e22005421b4003803e027c30f8013000a189c3dc895f0022000c46b88cf05ee10f437a4003813e012c0018057006631a44014057813e012c0018c6900c5000e00f809f0c3e001c00980050c4e1edc4b380030ff21fdc2d980848007004400f809f0c3e001c02583e10026001400d86270f861a9c3db87d512ce1ee402b803300ce32dc10d807f010a024c3238bcd097a000c1f186990d1e1cbc19b8bf50a06060c1d3406783ea027a02bc01f013e187c003804b07c2004c002801b0c4e1ee44af87c30d4e1edc3ea8967103a32dc44c8269051a019c4588647179a01b425e800307c61a6403586bf17a22dd452e8057079901b604f804b07c2004c002801b103a226449e801100d62ed4146899f065a0a02035c013051a004406e406780220014009893d134a007c04f861f000e012c1f0801b0c4e1ee44ef819f05a202d46b382e502360ebc25e8d7310cd00ce0028013002206c40f84005802201bc00288490fea220a002c06f00ce007c04f861f000e012c31387bf0dba1f0436f87b912be1edc4b38005006601ac3f18ce113a207143f5400580ce007c04f861f000e012c31387bf0dba1f043bb87b912be1edc3ea80d5000a113408880b11736273c0898aa5129218341888efb015a339433c86970426082c1078bcf0bca0f3c26d8130800b01bc0088ec1003e027c30f80070096189c008806f0136020c03387b912be)) (q (ReplayFast.packedGroup 6 0x71e0af8d988317058c0e3408f831a05fc0c5808e8367058c447418b831a058c33782fb07f216e20bac8451006221c02d8894825318b401f8de680db01b425440118022015602881190fad007e1478174802f05940948131036605c40c582ff039e1b942a7859e8023004400b894104d20a340bc801f05b23aec0cc81e311da0054010893d047207aa00fc01504d20a340bc801f127a08e402a88ed03d720740a0c03f06c218ba02ac13b02ca00be0988054803f005413a813b024207ac0f788ed024209a41468179027620740f6853b0f26028c0cc8cbb0282007c01741ef810a213c05441ed807e044454141eb824206cc0f3c1710f250796134828d058605e20f1c269004205940b882ff039e1b9432a859e802f005c008419b8276142c283819b0aa61752001c3f500050786638800283a31e6c001409d813a000a0e7c701000501260248002800b00141b74039800a00e20e5c8ab0005071e002832e838b1ce400141c188d6000a0dfc603000506ee2bd800283730c1400141b38996000a0d8cef3000506b636680028357190c00141a78a62000a0d2c6950005068e1ce800283430e6c001408f811e000a0cac195000505ce0b9800282cf059c00141978f06000a0c7c287000506361b180028317323c0014189877a000a0c3cda100050606278800282ff2384001415f82be000a0bdc25f000505e6648800282ab00140aa41758372000a0b8c733000505be1a8800282db243c001416b934e000a0b4c9390005056e0ad800282cb0b6c001412f825e000a0b1c2470005026604c800282c31e3c001415d8f2a000a0a9c7630005054600285bc829f115c001414d87e6000a0a4c8770005051e3f88002828b05d4001413d8a2e000a09dc4c7000504e64ff80028267320c00141318a2a000a094ca350005049e5248002824b245400141218a22000a08fc297000504662898002822f1bcc001411584a6000a022c0450005044e1018002820f31b40014101896e000a07fc4ef000503ee1ca800281f32f0c00140f799ba000a03cc079000503d6193800281e72a4c00140f1959a000a077c743000503ae30b800281d3092400140e783f6000a072c9db0005038e5a0800281c328f400140df800a069a06ecba70005036e627800281ab324c00140d3800a3132068c30b0005033e4348002819328cc00140bb800a26f205ac589000502b62c38002815313cc00140a582da000a051c161000502862938002813f0c8c001409b800a0c5204bc005062d024e2c780028117165c00140898b32000a042c3290005020e2768002810313d4001407f89ee000a03dc4c9000501be2c8800280db14a4001406b8b1a000a033c16b0005015e18d8002807b0c7c001403b8a5e000a017c5c703c1005e0018269051a07cc6484015986a004e5c380028023226400184c70022004c15f888104de005a009c00300220b64019803b112a21142638013110200542e5801916ca1d0c01782c112d100be02b88648033195c078401580060a4440184c705820054443805b060600645de8abc8033000c2338479121e2d943c184f4802b000c18f82db146a243c0af83dd08ce014c20040138006196426b868900290046019829100762254422862f0f7e1b7430f801104720afc15c8533110210f42d4826f0032221c062801280230a444018033108a00bc0088887007a22040528057858206f201ec003098e0b4431c800307b60f7c207846b16c900be00282910c3e18ec401803300762254422862f0f7e1b743e087770f7225c43e186a70f6e1f543f383e109fa13e4017888700b60edc3e8803d11022f345f480390b5a157c2f1403d80060a444018033108a221c02d8303098e09bc1688639007a25a40af81990ce500f61ed83df080211e45b2403b800600cc263851106d600ec2e286828077000c28884c706d6200c422829114521f0c37c803b007a221c368817d19f215545b2404b857e220201ec0030a2217ca01dc0030f821b7c3e186f90a22200c26384310b2218fc44389ff028600fc1818c2b069205f407940338382000a018c6570caa2d92017c003098e0b6c28a843100a9008600184c70a2217141b582fd1311007e00185110b01006600184c7146a14540a18dc90a11005e32c8988802b243c470876a8027000c263840f1cc50046001879505b6025c487400589aa000e0018005007a0084002c07b0009001e1468c1d017a1bdc178400580060044002888d051a30d437b8916800b0044009804b02420014088801f000e28a43db87c30f7e1a9c36e8c25002a005c61a8c1d051a06c437b816f014e212c735837506e629ec0d2860515b5005e0258007003e28a43e186a7000a04445fc87c10eee110c61287bf0dba1ee44ef87b701a222544a481a5002e30ec00c8cdb010a2aca00cc04b000a044461284e100cd005e003801f009628a43e186a7000a044461287bf0dba1edc0d2855b0202221c025801f14260f6c2088605012a363a00ac04b002204840028111003e001c51487c10eee110c3e186a7184a1efc36e87b70faa259c009861f1d822114068829301b20be44408949179a18f40188227002a2cec2d8817d01162c242ad855d0cde2d5421e80e8802b0a4c002804b0022064c6a1876b04a2037a009c0110242005c0098014802f004444c8be11869004e003801f0096) (ReplayFast.packedGroup 6 0x29417f4005800a04645dc4005802e001400dc0f91869005e0028290801718dc00e807c800f0b445c64005800e069c0024007800a018400381630066006c005801705b2172c18e8485005200640448b64805300a4012c44d1119005e00383ed0c3e18b43e186a7108a2f04443400b800a00cc09d8131028e062400b82d90b96009400c800a804b009400d401f857a220200dc0d10009002e0058009003d005e00b8199024d005e0028033003604c4144813b003e027c00b401f82ee0bec054401b8262063409c81c70265001600d8005000e007c01780471236207442f80b1176a09a416c828d051606640f34047800a079400d402f8c3e007c00381e51236207442f80b1005e296c476402f83ca05c409381990f25006e00d84050009006e00d8004803f064c093801e8037187c134828d003609ec13c80e5016e050c1d4801306e6304c315865f0f860b446b386f905ca05f411781a8802f00bc04140059132001400b82d9004a1e5c32c8046804b200c088800707da296200bc005004a005a00ec255013a030c00e401780ee0b644018887108a02b400c8099002d02b600382d90c5e1efc36e80ad018a0afc10d88810cb21b3a056c62f0f7e1b743e186f90f82001c446844b007e1f9c0568895156604342bf82351819017e137847105be0ad45b2809d08fd009600282d9086a274402f80250032005e2e58016816b0b6432c8796802f0fbc0038845112a2d94239862f00021efc0c58016804b274421a8131067e220c4018845112a18bc3e187b90f7e1be44af89710dba02ac01288810c82125c2ad813102e5009623880248157112c2b8873f107219941da85ff0f3e02d4077402582da03d423f4005800a009403b80071006221c42283ed14b900960028899000e223422c81c316090016002802501560fbc30f8007111a220c3f3889910062204443863b14521edc3e187b90f821f5435386f912be1b7c0b78845007e000421e846308e62c1415f8b6911ba2d944d681810a86225431e80b901c62dc42f085df047a154433c82cd11a1038e01f8155025604b463287b10bbe08f41ea83e50d8e10ea043c61f16e230f404381030a0902e64d6834d0c66178463240ab800e0e3c44682a10c3e220c3f3889910062114443863b145200fc3db87c30f721efc3ea86a70df225c436e80650da2098452e80cd015602cc08180b9024222542b8823905722ccc1dd8c6502ad02e63db87d5020605f409d850b0a120cd42d481c90cf2084c282406588e20b441f7816d0c722d94239806506e203f458c8204804b00141f789d1004a04c40038899108a2204000843d160a0afc0cd402588e20b44137813101da2c4c5b2805707860d3a002c007000a009402a8077832604f403b8293017201f202ac61f0c561f0c3538054804b0014071802482df0a4c0b740e3800a0e3c02f88990542001c30f862b0f821ddc31d87b70faa112c77d87b912be0bdc59086df0f861be43f38803108a221c3e5803f03c60b1410d871303561c940a1833904120d2a012c05f004a226205cc0e31a4d0096003861f0c76112c31587b70faa1f043bb8efb0f72257c17b87c30df2012c01287e710062114440888703c6086c0d5814316e208547738074800b187c0038005026202e444688990c762c84025819b8ab605ce07a8131142635343b540f5813e05cc03f40b9826204ec168805f03d602e459b81270676229c0ce80fb033502e609880210c72286402b80f5017201fa0f5c61f0c762c840e1c55b01db04c409d8a131a9a1dac04f808280bf001c4464005800e001444688990582220431d865d05a2187c1618b211062156c31b837300fa05cc076400588e222640258007084a11c44468377067e187c225863b00be18ac59087b70f721f042af856f0faa257c3bb82f708721c8c401844b05ee187c31d8efb0fce220431e800480bf18ec30f8b210ab6001c09d821b00be269414f859a8113058c04481c283ab30bc681846101b9073e0b18492836b1cdc5bd87908357001c09089a5011701bc0454025960a156c0124099824202620c5c6dd0811060609089a500de0bac57185f482ff118c2398b6482cb0f2c4d2806f0bf902660da813b0b8a026417e40ef88962b5c59040d182c6364c0b1812f0cda11a45b240b58e4e026a056c5c5024201bc4d285f4804b001c0b3824f004a0602017c13b005d022e0688025804a081202ac88d1006221c54888448043022c05a8a18802f186c0ea400780aa001a008c43d0051001e00380111332005c0e78290802f001c00880ef02c606ac0d3818b108a0a1411c85a90c5e1efc36e8cc3031e05944434011800e0044469880711060bcc17a82690042005c45a801f109200fc6f3862e800f02b444181cf000d031e17982f5025222d2003c0ad1106001c0f988d6815b004405681a7052102b600881b3002203bc0b1813b02fe022405680c703d609a428c8e4283d7156c30f87e701a6037411c842509ae18bc44087b70f7e1f5436e8be9179a1472063c0ad0112058c0d5813b108a1464063417f81de058c0d5816502fd073e0b183db039d05fe030813b034e0a24422888702ea22541818b7b02860202077c13b011e058c0bf80ef04e206640af842d0b2624d20bfc13b031a05fc047876a8173057c3c94085810a02e455e41e3876e2c142b7855f0941))) (q (q (ReplayFast.packedGroup 6 0x75400f402586fe1ada010c789000d0046008801b00221014008802118020044010800702c200941468c1d002a03946a48e6b006708e400285b10c42044431787b70f861efc4b386a70dba391c61286f0804b063404781ad03c10086002800702c218c402685b10c420a3460e801501aa039441480b704721c7c31587b70f7e130c70540118522001c0308011000e0084068816302220c74242800514d21f043bb8025094d00460038011007a058c1ed807903461d2c07b8137019d00460038061000e00840688163063a1214008807880430a440038061004200cc01d83ed18bd00ee51487b70f7e1b744c985db0076001431185b112ce391c3ea87e70092010c4224049800a1f9c31185b110f2001c14980d911020e645e6863d0a56350c296876b0ab6045a021c4c3047217a201dc005000e058c0c6817b08d211f400e81b90ed62d9413881950bae0bba019c007004f058c0a84021800e00f40b183db00f2068c208846508ee025400e867d0c3a03dc0138d28802f119400e401382c601ac4bf808302b20072003c013011a015c202800500ae008440e89410c42235c3fc8013000e0cfc00b891b016200cc42f862f051a09a43db87c30f7e05e44b386a70df21b74629803b06b616c411c81af0e7e179472e85730e9e1a3439380df138500ee00980a1079621bc02185fc806700140108941103a005c48d80070162015c31080130076019c14c80330952074413e85b10c4e1edc3dc896712be03a4326817d009230c200bc00500ae00844a08013007a06ec20d8017127a217c2d8810b034a08e405e87930146041c2ad877f0bc9015e01088988087133c22d80f0804300840f280068083001422c863b0c46392c1998a6906f604143dc855f0ade257c058830c806700140a780f3071208a42ec4021802600840038023858202d444040218522008c01980210026001c002863b0c4628a442a8b050f6e1ee42af856f0faa257c5ed8105100622341f6830c80470a440108013000e086c16180228067008400384591119005e14c80168043004c20d815d000e0f6c0e0802103ca00143118079087a00f41488b6506f601ec2ad8033032e0202010c41b07b607040ae846f0922010433e82e30fb9004e5dd8012802f019c0ad80170c2218647584013800e004c4a0881d022222640108c671235004e00381e50025008601e83db00f2068c208832103c21e2c217813f10960e5c0a28106802f019c0a94013800e004c00282911006223408880b10c423422009c007000a068c05382911006295c53440079776004c003801b008e001400a858301aa183c10d8239080e1012003c291113200140098017004218841f7862d0f7e1b740148895000e010a014c0050472101c29986cb0095008619f802100460fbc44187e71006223444a862f0f6e1ee44b3895f12e201940008881087a11cc0bf86410a86325c01482d9006212bc3424029800a2da41998e4b035e041418680b30d320174319402381420592010c03d083606f40d084030ef60fea00bc0050c42004c44187e7108a008400b888d03a618ec3f682f90ae2101c1998e4b14d20dec11d8233020a1a5c4c9844508aa14ac2744017837a005c0ad80528043008c42240138052008400d8013008f0a3401acc1d01ca0cb2009c0050c42112c06a828d186a30740728143109e029c41480130f221c7c53484190f861ee40f486f91bea052a010c0350042010e4818880806b225c010802911320014310862b0f821ddc3dc895f0f861be43db87d50896008c1f0833f0fce200c42288810c822c842ad8035043602ec4d2804302863b9c02b80d7179a011c03a83ad1afe0764605805d8e52026a02bc2d90bea0bac2e482e6808f001422586210c561f043bb87c30df23b9c3dc895f05ee1edc3ea80d7179a01d41d38e2315e500d600286210c822c8431587b912be112c5b482f70f821ddc4b887b712ce264c3498c97008e1dbc5e884890166026c39183a50d1600d40968184808f001431085fb089618ac3dc895f05ee1f0c37c86a70872107c391872b008e026c06f876d021a1c12023c0050896188431587b912be0bdc3db89671afe0fa405983370c1228243464043934a02840ff820501ea017403e81cd0ed5008e01d824f02ce0a4c0db8d6d0322222c011402185220084014802f11320014238862107c20cfc31587c30f721efc4418803108a1be44af89710dba02ac10d80bb0086011c14e8093078a015c0ce81350d3a077c2fb40578c220382023c2d104de077432d81db1626067403e869d0a3d010e23882d104de07145b281dd16261dac04f807e805f0a4c55782e70e15008601483e100420b442388639030e25540318057001618440dc811f0ef10086002802907c218841688471008618e401787f911ae008450c885f00c6002c50780fb0c4e24f43db87bf0b62130c6218e0a805f0014310862b0f821ddc3db87d512ce112c1688639008611c415083e1067e1f9c401884500be05b45b2863b1df6018c02b800b058a1844389808301c21c9405d8d9f066e1a4c7708696805300a4017828d183a0394769402f911a00a613a8899005e00a201bc037000900be017804b05a211c40ee8b6508f201e2019c55b0ae2052444a402f807a047c23380788053014c0d1401d8c22186403d8e42802f056c01e814d0802) (ReplayFast.packedGroup 6 0x58c609400b800209a41468179000e005461a803501ca050c4278161036a0032004c623000209a414681790c760b0c0008269051a05e40038275002a30d40728c1d0c4e213c76987c30f221cdc7748b208007001c476816111d1000602882910002002400280030032001c44c81630182022406e82ed003a08dc29f80fe8013002400080030045002600280090006000431086270f7e1b740e9884500521c6a004c0050002000c0038621001618b43e186a7067a221c4018895007e003c001800107de12442a6800902fe0f22007c46f07da032a005c00300020bb44224009806212443cb854d05c62d941e8811c80030014005819f0006001c00080110bb616c429f862f0f7e1b7400782390bca156c44c8163046e19a4004808908c20072008c0031132030444a400f83122262000c005001628a43db87d50c76003c5ed84850c4221540038967035e005c3dc895f0f861be4353866100060cf43f3888710060044009887b07de2234032888100020b2c21e88dd16d205540434017800a18840638806801f00140058a290f861be435387b70faa000c00387e7110e200c44a803f001e1b4401e8183002e3adc02582c905421a5c0878480802f001421e8007110e18ec310833d0cf219ec27d84850aa221ec1d8888d0fc212d2007c003112a200c0038887001628a43e1800f05921a9c5b187e4801f00144d2806f000e221c51487c30d4e1edc3ea863b0c420cf433c867b0b5212142fc887b07a2222c3c683ed1781002e001800b001e005c00285b11106000c401801103aa2204323801f111a0fb45348e4b12421ee43df8993020a257c36e852b18062fdc0128224803f103c23683db0f9202fc1fe40118fce004444c40178006003c0058013800a000c0c488990c76001c19e880306660104242887b1119003e00587e7039e22640078011800a15c431d8621080e392c199837b046608ec0828427075a123a007c1cf113218ec1f78005108a02bc725400b908a0be4060889900160b0c1f7870a8017001442282f9018201b4003833d00de04044df83030b52002c00288990c761884401862712421ee4242895f10f622341f68356801704541e8888b0ea5000e1488003001e002c06880610222058c16c8685090a001c002888719b61a443b9400f800a002c0038a690f821ddc0078899110e200c1db87d0801f0014005800714d21efc36e87c10eee1b7c3dc89710f861a9c00b85db0a7e000c310833d0fce22644438803108a05d400883b716520c0c02f88810c8213e4007801307c2112c5908423094a156c24280eb0819004e01f80970e521c9c35880590d66004c1d0400f801e297200bc0050016001c53487c10eee0a4c00182d91132221c40183b70fa200bc44082bf02ce093c172810902360b9c4ad89af048610f44468085009d004600288030c42001c44386270f7e1b743e087770f7225c41db87e7110615c4039804b0bc621cc42c861b0cb216a42d58069090a336c252810d089e13a2005c00b02c6004449d806b0cd5004600580030022058c44a81cb00c20a1418e85c3085600140e5806b0c42001c4438b6508ee0e3444681b1043e2112005c00b0521004e08680cc8017000c00980030016226444a81230095002e001800b002700143108899100600b4313400b8006096a004c0ff0722020a001c29100060024005800514d21f043bb8803000e221c1db876101a1002e0138009852200140018623001216c453487b70f721f043df89670faa25c43bb86dd1c8e00142d88623000e1f9c44c8887100600ec31d8c971aa617ec34983b705262ddc2f482351089002600280030c46001c44c88871006112c316837b0f861be400482c3057e1f2c440802f108900260028003000e221c40188990896188c31687c10eee005c3db87b912be23745b4863b0faa3bec3e186f906f6156c3f3888307c2108c0048055108a002c01f888101ae004a00bc3b918e5004e1d3807518ca1a3a005c005000e0cf416884710c72018c0488b650c26002a004c0070952097400f4003911a0a4400280070042000c31787bf0dba1edc0b188830fce221c4018845004e176c2d8805b001214fc0c7830302f6020c35d8016800700140b18007110e000c1db83db02d218bc3df86dd143a156c3b580a501cd000e0b184a900da034c0e5801302b2000a010c88d000e008401580050bb6188c14888830fce22644438803108a05d4534863b076e1edc3e187b90f7e13f419986a712e21b7424584f9006e2ca42af8038805700840028623000e0a4444187e71132221c4018845112a18ec316803f0f6e1f0c3ea86a70df200ac3688183007a10f402183031d02001422784410c76188c5ba8a7903ae210a021c0050c4618b43e086df007e04a41a684fb093a248201ec7cb160900ae00286230522200c31687c30d4e00f44d2806f005500f608880cc805700ac138815f032a0a7c102402b805611e42338b65037e0dd2015c053010a1eaa010c02b00422232015c005033e00ac1498a690f821efc3bb86dd007700140038899110e200c1db8ce30fa215c4174402180da0a4c254825d024a1dac02280c90c3212c200fc167095201b404540079776001a008c1630cda19ac23480da801300142d88042800f001c00881cf0112008400f83d3025e00246188c1c803f00440038189039e)) (q (ReplayFast.packedGroup 3 0x1400488ec800b000c0008269051a003c16c828b002a001424887970d0e195411485d2802b000c16c8001051a1244343886f0b920eaa007c003000223940008269051a05e4161800e8027000c3078000801f000c000860f0006000400d827503f200140008269051a05e420382390029002e008885e80130004134828d02f208e40a0400380021014000828d000600245dc816b103a002c4d4875f00e1002e023800080130fdc001c00300360002001c00900220034001800b001e2072008c1130001003e0f6885e80130024002400380160004134828d02f2001c426880b0066000a006c001186a213c14680e504d2) (ReplayFast.packedGroup 1 0x280030bda00240098011000a000c00088e5001a0d6c42f80071281002600280030bda10740d98941002624f40058007800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446697 : (runProg 6 (evenMask 217) (s2446697,get4 s2446697 0) p2446697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h52 h58 h64 h75 h91 h96 h107 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2446697 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3941 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1126 u94 94),(R Z2168 u122 122),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z339 7),(R Z4018 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1340 u94 94) u122 122),Z2377,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4124,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2616 u52 52),Z3536⟩,⟨Z921,(R u37 Z1908 37),Z2780,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3960,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1165 71),Z2266,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z395 1),Z4054,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1447,Z2444,Z3335⟩,⟨⟨(R u96 Z804 96),Z4148,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1753,Z2682,Z3620⟩,⟨Z971,(R u37 (R u7 Z1962 7) 37),Z2800,Z3825⟩⟩,⟨⟨⟨Z163,Z3979,Z163,Z163⟩,(R Z1206 u32 32),Z2332,(R u57 Z3112 57)⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4086,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R u30 Z1510 30),(R u57 Z2497 57),Z3397⟩,⟨⟨Z859,Z4165,Z859,Z859⟩,Z1819,Z2699,Z3665⟩,⟨Z1028,Z2034,Z2833,Z3863⟩⟩,⟨⟨⟨Z289,Z3998,Z289,Z289⟩,(R u96 Z1228 96),Z2358,Z3158⟩,⟨⟨Z653,Z4104,Z653,Z653⟩,Z1594,(R (R Z2565 u52 52) u58 58),Z3488⟩,⟨Z899,(R u37 Z1880 37),Z2757,Z3733⟩,⟨(R Z1073 u69 69),Z2117,Z2875,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3947 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),(R u107 (R u75 Z2203 75) 107),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z343 7),(R Z4023 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 (R u75 Z1384 75) 91),Z2386,(R Z3263 u123 123)⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,Z1726,(R Z2642 u123 123),Z3550⟩,⟨(R Z943 u27 27),Z1931,Z2786,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1174 71),Z2299,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z441,Z4059,Z441,Z441⟩,(R u30 Z1452 30),(R Z2459 u64 64),Z3352⟩,⟨⟨(R u1 Z817 1),Z4152,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1758,Z2686,Z3641⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 (R u71 Z1988 71) 101),Z2806,Z3829⟩⟩,⟨⟨⟨Z183,Z3985,Z183,Z183⟩,(R u96 Z1213 96),Z2340,(R u57 Z3123 57)⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z4092,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,Z1553,(R u121 Z2519 121),Z3433⟩,⟨Z871,(R (R Z1842 u44 44) u52 52),Z2722,Z3675⟩,⟨(R Z1046 u5 5),Z2051,Z2841,Z3873⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4004,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 (R u91 Z1265 91) 121),Z2365,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z679,Z4110,Z679,Z679⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2580,Z3500⟩,⟨Z904,(R u101 Z1890 101),Z2764,Z3754⟩,⟨(R u30 Z1091 30),(R (R Z2138 u44 44) u58 58),(R (R Z2884 u52 52) u64 64),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3951 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1145 7),(R u107 Z2251 107),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z363 71),(R Z4028 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1424 91),(R u107 Z2409 107),Z3321⟩,⟨⟨Z771,Z4133,Z771,Z771⟩,Z1732,Z2674,Z3599⟩,⟨(R u91 Z948 91),(R u101 Z1936 101),Z2792,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3970,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1183,(R u101 Z2311 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z453,Z4063,Z453,Z453⟩,Z1493,(R Z2482 u128 128),Z3380⟩,⟨⟨Z833,Z4156,Z833,Z833⟩,Z1762,Z2690,Z3652⟩,⟨(R (R Z996 u28 28) u52 52),Z2011,Z2811,Z3833⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z3989,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,Z1220,Z2344,(R u121 Z3137 121)⟩,⟨⟨Z609,Z4096,Z609,Z609⟩,(R u96 (R u91 Z1580 91) 96),(R u121 Z2532 121),Z3443⟩,⟨Z883,Z1866,(R u101 Z2736 101),Z3696⟩,⟨Z1053,Z2057,Z2853,Z3877⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4008,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u91 Z1276 91) 121),Z2369,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z685,Z4114,Z685,Z685⟩,Z1659,Z2590,Z3509⟩,⟨Z908,(R u101 Z1896 101),Z2768,Z3759⟩,⟨Z1106,(R (R Z2143 u44 44) u58 58),Z2898,Z3925⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3956 u76 76),Z61,Z61⟩,Z1151,(R u107 Z2257 107),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z368 71),(R Z4032 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1431 96),(R Z2432 u79 79),Z3327⟩,⟨⟨(R Z782 u32 32),Z4137,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1749,Z2678,Z3604⟩,⟨(R u91 Z958 91),(R u101 Z1940 101),Z2796,Z3820⟩⟩,⟨⟨⟨Z156,Z3975,Z156,Z156⟩,Z1195,(R u101 Z2322 101),Z3105⟩,⟨⟨Z484,Z4082,Z484,Z484⟩,(R Z1497 u94 94),(R Z2487 u128 128),Z3386⟩,⟨⟨(R u65 Z847 65),Z4161,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1791 u43 43),Z2695,Z3658⟩,⟨Z1020,Z2029,Z2821,Z3859⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3994,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1224,Z2348,(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4100,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,(R u96 (R u91 Z1586 91) 96),Z2548,Z3473⟩,⟨Z892,Z1870,Z2748,Z3710⟩,⟨Z1060,(R Z2086 u43 43),Z2858,Z3882⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4013,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1336 u94 94) u122 122),Z2373,(R Z3233 u64 64)⟩,⟨⟨(R Z701 u94 94),Z4120,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3515⟩,⟨Z913,(R u101 (R Z1904 u69 69) 101),Z2772,Z3763⟩,⟨Z1114,Z2161,(R Z2909 u128 128),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3942 u26 26) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1127 u94 94),(R Z2169 u122 122),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z340 7),(R Z4020 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u91 (R u75 Z1373 75) 91),Z2379,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4125,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1712,(R Z2618 u52 52),Z3539⟩,⟨Z924,(R u37 Z1910 37),Z2781,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3961,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1167 71),(R Z2275 u76 76),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z396 1),Z4055,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u30 Z1448 30),Z2450,Z3337⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4149,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z1754,Z2683,Z3632⟩,⟨Z973,(R u37 (R u7 Z1971 7) 37),Z2802,Z3826⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,Z1209,Z2333,(R u57 Z3116 57)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4089,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R u30 Z1520 30),(R u57 Z2499 57),Z3403⟩,⟨⟨Z864,Z4166,Z864,Z864⟩,Z1825,Z2700,Z3666⟩,⟨Z1032,Z2048,Z2834,Z3864⟩⟩,⟨⟨⟨Z290,(R Z3999 u26 26),Z290,Z290⟩,Z1231,Z2359,(R u30 Z3178 30)⟩,⟨⟨(R u30 Z664 30),Z4105,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u91 Z1597 91),(R Z2566 u58 58),Z3491⟩,⟨Z901,(R u37 Z1883 37),Z2758,Z3742⟩,⟨(R Z1075 u69 69),Z2124,(R (R Z2880 u52 52) u64 64),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3948 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1137 7),(R u107 (R u75 Z2205 75) 107),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z344 7),(R Z4024 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u91 Z1389 91) u123 123),Z2392,Z3317⟩,⟨⟨Z762,Z4129,Z762,Z762⟩,Z1727,(R Z2644 u123 123),Z3551⟩,⟨Z944,(R u101 Z1932 101),Z2788,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1175 71),(R u101 Z2304 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z444,Z4060,Z444,Z444⟩,Z1473,(R (R Z2460 u44 44) u64 64),Z3353⟩,⟨⟨(R u1 Z819 1),Z4153,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1759,Z2687,Z3644⟩,⟨(R Z993 u52 52),(R u101 (R u71 Z1997 71) 101),Z2807,Z3830⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,Z1215,Z2341,(R u57 Z3124 57)⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z4093,(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,Z1568,(R u121 Z2523 121),Z3434⟩,⟨Z876,(R (R Z1843 u44 44) u52 52),(R u101 Z2729 101),Z3689⟩,⟨(R Z1049 u5 5),Z2054,Z2843,Z3874⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4005,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u121 Z1268 121),Z2366,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z680,Z4111,Z680,Z680⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2586,Z3501⟩,⟨Z905,(R u101 Z1891 101),Z2765,Z3756⟩,⟨(R u30 Z1094 30),(R (R Z2140 u44 44) u58 58),(R (R Z2885 u52 52) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3953 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1146 7),(R u107 Z2252 107),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z365 71),(R Z4029 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 (R u91 Z1425 91) 96),Z2411,Z3322⟩,⟨⟨Z773,Z4134,Z773,Z773⟩,Z1734,Z2675,Z3601⟩,⟨(R u91 Z952 91),(R u101 Z1937 101),Z2793,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3971,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1186,(R u101 Z2316 101),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,(R Z1494 u94 94),(R Z2484 u128 128),Z3382⟩,⟨⟨(R u65 Z840 65),Z4157,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1763,Z2691,Z3653⟩,⟨Z1011,Z2022,Z2813,Z3835⟩⟩,⟨⟨⟨Z264,Z3990,Z264,Z264⟩,Z1221,Z2345,(R u121 Z3138 121)⟩,⟨⟨Z615,Z4097,Z615,Z615⟩,(R u96 Z1581 96),Z2537,Z3460⟩,⟨(R Z885 u26 26),Z1867,(R u101 Z2740 101),Z3703⟩,⟨Z1054,Z2061,Z2855,Z3878⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1279 121),Z2370,Z3211⟩,⟨⟨Z689,Z4115,Z689,Z689⟩,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3510⟩,⟨Z909,(R u101 Z1898 101),Z2769,Z3760⟩,⟨Z1108,Z2145,(R Z2906 u128 128),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3957 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1158 71),Z2260,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z369 71),(R Z4033 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 Z1433 96),Z2435,Z3328⟩,⟨⟨(R u96 Z798 96),Z4138,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1750,Z2679,Z3606⟩,⟨(R u91 Z961 91),(R u101 Z1941 101),Z2797,Z3821⟩⟩,⟨⟨⟨Z158,Z3976,Z158,Z158⟩,Z1198,Z2325,(R u57 Z3106 57)⟩,⟨⟨Z485,Z4083,Z485,Z485⟩,(R Z1498 u94 94),Z2488,Z3388⟩,⟨⟨(R u65 Z849 65),Z4162,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u107 Z1799 107),Z2696,Z3660⟩,⟨Z1021,Z2030,Z2824,Z3860⟩⟩,⟨⟨⟨Z285,Z3995,Z285,Z285⟩,(R u96 Z1225 96),Z2353,(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4101,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,(R u96 Z1588 96),Z2560,Z3475⟩,⟨Z894,(R u37 Z1873 37),Z2753,Z3712⟩,⟨Z1064,(R u121 (R u107 Z2093 107) 121),Z2859,Z3883⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4014,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1337 u94 94) u122 122),Z2374,(R Z3234 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4121,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),Z2613,Z3522⟩,⟨Z914,Z1905,Z2773,Z3764⟩,⟨Z1115,(R Z2164 u122 122),(R Z2910 u128 128),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3944 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1128 u94 94),(R u107 Z2197 107),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z341 7),(R Z4021 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 (R u75 Z1375 75) 91),Z2382,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4126,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1723,(R Z2619 u52 52),Z3545⟩,⟨Z930,(R u37 Z1911 37),Z2783,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3962 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1169 71),Z2276,Z3052⟩,⟨⟨(R Z410 u11 11),Z4056,(R Z410 u11 11),(R Z410 u11 11)⟩,(R u30 Z1449 30),(R (R Z2456 u44 44) u64 64),Z3338⟩,⟨⟨Z811,Z4150,Z811,Z811⟩,Z1755,Z2684,Z3633⟩,⟨Z976,(R u37 (R u7 Z1973 7) 37),Z2803,Z3827⟩⟩,⟨⟨⟨Z179,(R Z3981 u26 26),Z179,Z179⟩,(R u96 Z1210 96),Z2335,(R u57 Z3117 57)⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,(R (R u30 (R Z1521 u26 26) 30) u32 32),(R u57 Z2503 57),Z3408⟩,⟨⟨Z865,Z4167,Z865,Z865⟩,Z1831,(R u37 Z2703 37),Z3668⟩,⟨Z1034,Z2049,Z2837,Z3866⟩⟩,⟨⟨⟨Z293,Z4001,Z293,Z293⟩,(R u57 Z1253 57),Z2361,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u30 Z668 30),Z4107,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u96 (R Z1653 u94 94) 96),(R (R Z2567 u52 52) u58 58),Z3495⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),Z2760,Z3746⟩,⟨Z1076,Z2126,(R (R Z2881 u52 52) u64 64),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z3949 u76 76),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u7 Z1139 7),(R (R u107 Z2217 107) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z360,(R Z4025 u26 26),Z360,Z360⟩,(R u96 (R u91 Z1421 91) 96),Z2398,Z3318⟩,⟨⟨Z765,Z4130,Z765,Z765⟩,Z1728,(R Z2645 u123 123),Z3589⟩,⟨(R u91 Z945 91),(R u101 Z1933 101),Z2790,Z3787⟩⟩,⟨⟨⟨Z87,Z3968,Z87,Z87⟩,Z1177,(R u101 Z2307 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z447,Z4061,Z447,Z447⟩,Z1487,(R (R Z2461 u44 44) u64 64),Z3359⟩,⟨⟨(R u1 Z821 1),Z4154,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1760,Z2688,Z3645⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 (R u71 Z1999 71) 101),Z2808,Z3831⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3987,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u96 Z1217 96),Z2342,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z4094,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,Z1569,(R u121 Z2525 121),Z3437⟩,⟨Z877,(R (R Z1844 u44 44) u52 52),(R u101 Z2732 101),Z3690⟩,⟨Z1050,Z2055,Z2847,Z3875⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4006,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u121 Z1270 121),Z2367,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z682,Z4112,Z682,Z682⟩,(R (R u96 Z1657 96) u128 128),(R Z2588 u122 122),Z3505⟩,⟨Z906,(R u101 Z1892 101),Z2766,Z3757⟩,⟨Z1099,(R (R Z2141 u44 44) u58 58),Z2886,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3954 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),(R u107 Z2254 107),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z366 71),(R Z4030 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 (R u91 Z1427 91) 96),(R u107 Z2414 107),Z3324⟩,⟨⟨Z776,Z4135,Z776,Z776⟩,Z1735,Z2676,Z3602⟩,⟨(R u91 Z954 91),(R u101 Z1938 101),Z2794,Z3805⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z1189,(R u101 Z2317 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z458,Z4079,Z458,Z458⟩,(R Z1495 u94 94),(R Z2485 u128 128),Z3384⟩,⟨⟨(R u65 Z843 65),Z4159,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1765,Z2692,Z3654⟩,⟨Z1017,Z2025,Z2815,Z3854⟩⟩,⟨⟨⟨Z267,Z3992,Z267,Z267⟩,(R u96 Z1222 96),Z2346,(R u121 Z3142 121)⟩,⟨⟨(R Z620 u5 5),Z4098,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 Z1583 96),Z2541,Z3469⟩,⟨(R Z889 u26 26),Z1868,(R u101 Z2742 101),Z3706⟩,⟨Z1056,(R u57 Z2070 57),Z2856,Z3880⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1322,Z2371,Z3225⟩,⟨⟨Z691,Z4118,Z691,Z691⟩,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3512⟩,⟨Z910,(R u101 Z1899 101),Z2770,Z3761⟩,⟨Z1109,Z2148,(R Z2907 u128 128),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3958 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1161 71),Z2261,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z386,Z4052,Z386,Z386⟩,Z1435,Z2437,Z3331⟩,⟨⟨Z799,Z4139,Z799,Z799⟩,Z1751,Z2680,Z3610⟩,⟨(R Z966 u67 67),Z1957,Z2798,Z3823⟩⟩,⟨⟨⟨Z159,Z3977,Z159,Z159⟩,Z1201,Z2329,(R u57 Z3110 57)⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,(R u30 Z1508 30),(R u57 Z2490 57),Z3390⟩,⟨⟨(R u65 Z854 65),Z4163,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1814 u67 67),Z2697,Z3661⟩,⟨Z1022,Z2031,Z2829,Z3861⟩⟩,⟨⟨⟨Z287,Z3996,Z287,Z287⟩,(R u96 Z1226 96),Z2354,(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4102,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,(R u91 Z1590 91),(R (R Z2562 u52 52) u58 58),Z3477⟩,⟨Z895,(R u37 Z1875 37),Z2754,Z3713⟩,⟨Z1067,(R u121 Z2096 121),Z2862,Z3884⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4015,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R Z1338 u122 122),Z2375,(R Z3235 u64 64)⟩,⟨⟨(R Z704 u94 94),Z4122,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u101 (R u65 Z1698 65) 101),Z2614,Z3524⟩,⟨Z917,(R u37 Z1906 37),Z2776,Z3775⟩,⟨(R Z1123 u94 94),(R Z2166 u122 122),(R Z2911 u128 128),(R Z3939 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3946 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u107 (R u75 Z2200 75) 107),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),(R Z4022 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 (R u75 Z1379 75) 91),Z2385,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z728 u11 11),Z4127,(R Z728 u11 11),(R Z728 u11 11)⟩,Z1724,(R Z2641 u123 123),Z3546⟩,⟨(R Z938 u27 27),(R u37 Z1913 37),Z2784,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3964,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1171 71),(R u37 Z2278 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z440,Z4058,Z440,Z440⟩,(R u30 Z1450 30),(R (R Z2458 u44 44) u64 64),Z3339⟩,⟨⟨(R u1 Z814 1),Z4151,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1757,Z2685,Z3635⟩,⟨Z982,(R u37 (R u7 Z1974 7) 37),Z2804,Z3828⟩⟩,⟨⟨⟨Z180,Z3983,Z180,Z180⟩,Z1212,Z2336,(R u57 Z3118 57)⟩,⟨⟨(R (R Z568 u11 11) u44 44),Z4091,(R (R Z568 u11 11) u44 44),(R (R Z568 u11 11) u44 44)⟩,(R (R u30 (R Z1526 u26 26) 30) u32 32),(R u121 Z2516 121),Z3432⟩,⟨Z868,(R (R Z1839 u44 44) u52 52),(R u37 Z2716 37),Z3670⟩,⟨(R Z1044 u5 5),Z2050,Z2839,Z3868⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4003,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u57 Z1254 57),Z2362,Z3192⟩,⟨⟨(R u30 Z671 30),Z4108,(R u30 Z671 30),(R u30 Z671 30)⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2568,Z3496⟩,⟨Z903,(R u101 Z1889 101),Z2762,Z3752⟩,⟨(R u30 Z1087 30),Z2135,(R Z2882 u52 52),(R Z3903 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3950 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1143 7),(R u107 Z2250 107),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z362 71),(R Z4027 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1422 91),(R Z2404 u43 43),Z3319⟩,⟨⟨Z769,Z4131,Z769,Z769⟩,Z1729,(R Z2646 u123 123),Z3598⟩,⟨Z947,(R u101 Z1934 101),Z2791,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,(R u101 Z2310 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z451,Z4062,Z451,Z451⟩,Z1490,Z2465,Z3372⟩,⟨⟨(R u1 Z827 1),Z4155,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1761,Z2689,Z3651⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),Z2810,Z3832⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3988,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u96 Z1219 96),Z2343,(R u121 Z3136 121)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4095,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1574 u27 27) u32 32),(R u121 Z2529 121),Z3439⟩,⟨Z880,Z1865,(R u101 Z2734 101),Z3691⟩,⟨Z1051,Z2056,Z2850,Z3876⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4007,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 (R u91 Z1274 91) 121),Z2368,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z683,Z4113,Z683,Z683⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z2589 u122 122),Z3506⟩,⟨Z907,(R u101 Z1895 101),Z2767,Z3758⟩,⟨Z1103,(R Z2142 u58 58),Z2888,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3955 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1149 7),(R u107 Z2255 107),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z367 71),(R Z4031 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 Z1429 91),(R u107 Z2420 107),Z3325⟩,⟨⟨(R Z779 u32 32),Z4136,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1737,Z2677,Z3603⟩,⟨Z956,(R u101 Z1939 101),Z2795,Z3816⟩⟩,⟨⟨⟨Z155,Z3974,Z155,Z155⟩,Z1194,(R u101 Z2320 101),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z483,Z4080,Z483,Z483⟩,(R Z1496 u94 94),(R Z2486 u128 128),Z3385⟩,⟨⟨(R u65 Z845 65),Z4160,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1787 u43 43),Z2693,Z3656⟩,⟨Z1018,Z2028,Z2817,Z3858⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3993,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u96 Z1223 96),Z2347,(R u121 Z3143 121)⟩,⟨⟨Z635,Z4099,Z635,Z635⟩,(R u96 (R u91 Z1584 91) 96),Z2547,Z3470⟩,⟨Z891,Z1869,(R u101 Z2745 101),Z3708⟩,⟨Z1058,(R u57 Z2074 57),Z2857,Z3881⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4012,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1328,Z2372,(R Z3232 u64 64)⟩,⟨⟨(R Z699 u94 94),Z4119,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3514⟩,⟨Z911,(R u101 Z1901 101),Z2771,Z3762⟩,⟨Z1112,Z2156,Z2908,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3959 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1163 71),Z2263,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z392 1),Z4053,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1438 96),Z2439,Z3333⟩,⟨⟨(R u96 Z800 96),Z4147,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1752,Z2681,Z3613⟩,⟨Z970,Z1958,Z2799,Z3824⟩⟩,⟨⟨⟨Z161,Z3978,Z161,Z161⟩,(R Z1203 u32 32),Z2330,(R u57 Z3111 57)⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4085,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u30 Z1509 30),(R u57 Z2493 57),Z3394⟩,⟨⟨(R u65 Z856 65),Z4164,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1818,Z2698,Z3663⟩,⟨Z1025,Z2033,Z2832,Z3862⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,Z1227,Z2356,Z3155⟩,⟨⟨Z652,Z4103,Z652,Z652⟩,(R u91 Z1592 91),(R (R Z2563 u52 52) u58 58),Z3483⟩,⟨Z897,(R u37 Z1879 37),Z2755,Z3715⟩,⟨(R Z1072 u69 69),(R u121 (R u107 Z2102 107) 121),Z2863,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z334,Z4016,Z334,Z334⟩,(R (R Z1339 u94 94) u122 122),Z2376,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z707 7),Z4123,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2615 u52 52),Z3534⟩,⟨Z918,(R u37 Z1907 37),Z2777,Z3776⟩,⟨(R Z1124 u94 94),(R Z2167 u122 122),(R u57 Z2919 57),(R Z3940 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446697 ok2446697)
