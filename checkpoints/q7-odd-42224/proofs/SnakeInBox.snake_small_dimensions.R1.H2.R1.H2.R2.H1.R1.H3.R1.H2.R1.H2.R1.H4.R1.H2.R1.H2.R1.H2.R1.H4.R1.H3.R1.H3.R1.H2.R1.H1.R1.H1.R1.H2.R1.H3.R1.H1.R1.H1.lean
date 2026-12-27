import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2486805 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (lf 57177826205734) (lf 1679437) (lf 15638241449)) (node (lf 1728659) (lf 16040452267) (lf 1761367) (lf 13503521126143666995246)) (node (lf 120407060603027) (lf 105015642742935) (lf 51132995575837) (lf 8523800679)) (node (lf 123705863954585) (lf 140200686117039) (lf 1013431976714764448) (lf 3326211))) (node (node (node (lf 11342585993) (lf 3309935) (lf 11342585993) (lf 11342585993)) (lf 25841543503907) (lf 15906480325) (lf 15772442795)) (node (lf 47830836387863) (lf 62126769446957) (lf 999917878962077846) (lf 1974385)) (node (lf 10537361549) (lf 279255615845777434) (lf 139103053717709) (lf 8255135803)) (node (lf 1335331) (lf 35738289045536) (lf 15504007331) (lf 3326223))) (node (node (node (lf 385041) (lf 102266795671606) (lf 385041) (lf 385041)) (lf 1053944578930204834) (lf 16175079633) (lf 68726792429613)) (node (lf 118209782210711) (lf 132504104607917) (lf 123709622493337) (lf 1085498367919587536)) (node (lf 3468267126628559306774) (lf 16979959965) (lf 12913288357382577635358) (lf 8389492828)) (node (lf 15369347241) (lf 14295867589) (lf 1892455) (lf 3244331))) (node (node (node (lf 10805715085) (lf 1884262) (lf 10805715085) (lf 10805715085)) (lf 3288719403) (lf 14698569875) (lf 132507057627309)) (node (lf 14563877015) (lf 12550856883) (lf 14967070875) (lf 549504032302579762)) (node (lf 53328528793625) (lf 34638576148527) (lf 1843297) (lf 572022031244836926)) (node (lf 127004935774371) (lf 14564335813) (lf 1071984270166769830) (lf 3260743)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 5436448781) (lf 7449976939)) (node (lf 14295441555) (lf 8781505959783715651750) (lf 52232641372183) (lf 140203907735787)) (node (lf 837756402579759250) (lf 855785096552431766) (lf 105181121531399715726917660) (lf 7986798647)) (node (lf 123705863938201) (lf 140200551866551) (lf 1859683) (lf 3227913))) (node (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (lf 58827831877675) (lf 8707854109071898083468) (lf 68727060930667)) (node (lf 47832447049751) (lf 62125695639569) (lf 48934106603545) (lf 62129856913457)) (node (lf 1810589) (lf 12819325099) (lf 8265136760400524181660) (lf 16980598971)) (node (lf 441380254091886627) (lf 12953575601) (lf 57731139264581) (lf 3326231))) (node (node (node (lf 1433759) (lf 1490998) (lf 1433759) (lf 1433759)) (lf 59376849494058) (lf 1728595) (lf 110016824881924623630434348)) (node (lf 1253401) (lf 132503030800529) (lf 1794139) (lf 1085498367650955440)) (node (lf 14966595743) (lf 138550948757660) (lf 140202833862871) (lf 16980549869)) (node (lf 1368103) (lf 125358554316997) (lf 61029808136231) (lf 3309873))) (node (node (node (lf 14026940553) (lf 2080894) (lf 14026940553) (lf 14026940553)) (lf 3154468903) (lf 51133264076869) (lf 139104127393965)) (node (lf 101715631349897) (lf 12550824083) (lf 68725987057755) (lf 2007219)) (node (lf 53328528777241) (lf 69823216705567) (lf 53332555735073) (lf 140204578693311)) (node (lf 127005338427555) (lf 1044953874766020804) (lf 57731273498665) (lf 3244363)))) (node (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (lf 101716168335497) (lf 7315628109) (lf 7181459499)) (node (lf 14228324498) (lf 62125695688749) (lf 4353827965996922093590) (lf 140203773485287)) (node (lf 18143888236557) (lf 101717107875993) (lf 139103053766869) (lf 8523849851)) (node (lf 106113677861009) (lf 140200551833759) (lf 7181492323) (lf 3195149))) (node (node (node (lf 9887797121270329483268) (lf 138548666662936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736874783114616866) (lf 1513262256791060496) (lf 68726792478765)) (node (lf 10256777044239291965458) (lf 106114751783085) (lf 1549291054346960920) (lf 508967238281003056)) (node (lf 4228128799) (lf 12953542813) (lf 53332690034775) (lf 16846250171)) (node (lf 1859747) (lf 12953460897) (lf 57181383442500) (lf 3326235))) (node (node (node (lf 2214731789) (lf 1572928) (lf 2214731789) (lf 2214731789)) (lf 1417387) (lf 6107619411) (lf 139104127639781)) (node (lf 17593863946248) (lf 450611) (lf 8255135771) (lf 974931)) (node (lf 12819095703) (lf 35738356244527) (lf 122610245099679) (lf 2089087)) (node (lf 56628003282983) (lf 15503909063) (lf 4353900032388126785574) (lf 3350935))) (node (node (lf 7674638256168252833928) (lf 7449600047) (lf 50583239802948) (lf 1957999)) (node (lf 32437539397651) (lf 65425170161687) (lf 68725718605853) (lf 1859795)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 436900847076114464) (lf 140204511576254)) (node (lf 1035923583082487970) (lf 1044953874766020744) (lf 132506789404901) (lf 3178833)))) (node (node (node (node (lf 1188963496839159812) (lf 3309933) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11879653513) (lf 14027432133) (lf 16846266603)) (node (lf 17044108140563) (lf 35737416605737) (lf 122609976533143) (lf 1080995317913796782)) (node (lf 50579682598938) (lf 101717040758936) (lf 123709890928797) (lf 8523833451)) (node (lf 7084274890716363292816) (lf 35738356162593) (lf 15504023779) (lf 3211535))) (node (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 14027432081) (lf 68727060930637)) (node (lf 118208171548823) (lf 132504104607919) (lf 15101272279) (lf 508966138500743216)) (node (lf 6375596059) (lf 16980074653) (lf 69825498701855) (lf 68727664902236)) (node (lf 15235113123) (lf 55530505150469) (lf 15369789637) (lf 3227943))) (node (node (node (lf 5435957257) (lf 1753174) (lf 5435957257) (lf 5435957257)) (lf 1450157) (lf 14698586323) (lf 132507057823949)) (node (lf 48380659310600) (lf 3959873587) (lf 16846135515) (lf 1007667)) (node (lf 1318945) (lf 35738356211743) (lf 1008928926708973726) (lf 572024230805094494)) (node (lf 56628540203047) (lf 13356277897) (lf 131407143297191) (lf 3342661))) (node (node (lf 369322658980085779) (lf 12819243183) (lf 14295916741) (lf 62129856897071)) (node (lf 10404369013426501148690) (lf 531454995955236886) (lf 68725987057741) (lf 16980549861)) (node (lf 87046201075363972919820304) (lf 140200686117051) (lf 123710025212113) (lf 3195139)) (node (lf 57727649128487) (lf 1794253) (lf 132506789404841) (lf 3227987))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (lf 57177356419080) (lf 5436448837) (lf 16175145129)) (node (lf 10403111059) (lf 12819226791) (lf 52232775720983) (lf 13503584177088541573166)) (node (lf 120409073885339) (lf 855785096552530086) (lf 68725718556701) (lf 8523800663)) (node (lf 123708011454623) (lf 140200686117023) (lf 1013431976714698912) (lf 3350935))) (node (node (node (lf 11342651529) (lf 3342703) (lf 11342651529) (lf 11342651529)) (lf 32438747504683) (lf 13758931085) (lf 9224444023324234498218)) (node (lf 47832447000599) (lf 62125695672337) (lf 999917328870719638) (lf 62129856946281)) (node (lf 14832345243) (lf 549473243359494186) (lf 121510330736797) (lf 17114833147)) (node (lf 2886000675) (lf 35738289045536) (lf 15772442787) (lf 3211543))) (node (node (node (lf 148437157003280) (lf 117659958689846) (lf 148437157003280) (lf 148437157003280)) (lf 1417261) (lf 15101206673) (lf 59930162339885)) (node (lf 819742003801809042) (lf 132503030833297) (lf 14564368537) (lf 1085498367919587504)) (node (lf 10805829787) (lf 105565599924380) (lf 123710025195735) (lf 16980599021)) (node (lf 11544101026) (lf 15369609413) (lf 57731273482311) (lf 3309867))) (node (node (node (lf 11879456909) (lf 1966192) (lf 11879456909) (lf 11879456909)) (lf 3288719399) (lf 981902380739747986) (lf 139104127590605)) (node (lf 101715631349911) (lf 12282388643) (lf 9224371956933029675162) (lf 2056437)) (node (lf 53330676293663) (lf 34638576148511) (lf 53332690051105) (lf 4686022498755334094910)) (node (lf 100617059377319) (lf 15638143173) (lf 1071983720075411622) (lf 3342663)))) (node (node (node (node (lf 1327250) (lf 3342687) (lf 1327250) (lf 1327250)) (lf 12416524455) (lf 6241755205) (lf 7315742819)) (node (lf 14295474323) (lf 1450033) (lf 4353854988144777773126) (lf 140203907735783)) (node (lf 981871590655615122) (lf 855784546461073558) (lf 123709890978005) (lf 7986667575)) (node (lf 106113677893777) (lf 140200551866543) (lf 6913040483) (lf 3293449))) (node (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (lf 32438747488291) (lf 1712209) (lf 62129722712109)) (node (lf 10256632915856673923090) (lf 62126769446929) (lf 53332287348761) (lf 62129856716849)) (node (lf 1302559) (lf 12819325083) (lf 9298167940976811278492) (lf 17114816747)) (node (lf 1368227) (lf 12953575585) (lf 59930162520133) (lf 3162395))) (node (node (node (lf 11678236816) (lf 138550679928886) (lf 11678236816) (lf 11678236816)) (lf 59376849494028) (lf 5839167571) (lf 132507057873125)) (node (lf 18143619768329) (lf 132504104607889) (lf 6376104027) (lf 1085497268139327664)) (node (lf 10671579287) (lf 138551351410844) (lf 123710025162911) (lf 16980549853)) (node (lf 30239321546787) (lf 1630279) (lf 4353927054535982596166) (lf 3326257))) (node (node (lf 11879587985) (lf 4228243499) (lf 414379549934633028) (lf 8855504637150434525356)) (node (lf 7969822190145161576584) (lf 837769598262853778) (lf 53332555816989) (lf 2056419)) (node (lf 35736342732817) (lf 69823216672815) (lf 53332287299617) (lf 140203773386943)) (node (lf 127005875298467) (lf 972891882010476680) (lf 62129454243881) (lf 3260747)))) (node (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 6241755149) (lf 4501501009324950700074)) (node (lf 14228357266) (lf 35737416622121) (lf 4353854988144777674774) (lf 131407411994799)) (node (lf 51129505521691) (lf 106115288604825) (lf 139103053766813) (lf 8389615723)) (node (lf 123705863905425) (lf 7084410014100092207262) (lf 6913024035) (lf 3244301))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318601250) (lf 1513271052884082704) (lf 68727060930661)) (node (lf 100615582834835) (lf 132503030849709) (lf 123709622509781) (lf 4169459615997977296944)) (node (lf 6375612447) (lf 16980123835) (lf 69825498701915) (lf 16846119099)) (node (lf 11476983971) (lf 869299194036617376) (lf 59380406698052) (lf 3178785))) (node (node (node (lf 3288473613) (lf 1736788) (lf 3288473613) (lf 3288473613)) (lf 15906218155) (lf 5839151123) (lf 130307900350637)) (node (lf 48380659310614) (lf 483379) (lf 4501428942933745877018) (lf 974899)) (node (lf 14966579351) (lf 35738356244511) (lf 140202699612319) (lf 69827243532351)) (node (lf 56628540153895) (lf 15436792007) (lf 4353927054535982366758) (lf 3178821))) (node (node (lf 1204243) (lf 4058562945784431853606) (lf 50583441154116) (lf 62129856929895)) (node (lf 50031738724379) (lf 65424633159703) (lf 53332555767885) (lf 1859763)) (node (lf 53330676293657) (lf 106115691405495) (lf 436900846807679008) (lf 140203706269886)) (node (lf 1035927981531652258) (lf 1044953874766004360) (lf 15638257893) (lf 3244369)))) (node (node (node (node (lf 1188972292932182020) (lf 3211631) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 128105521160329) (lf 14832771277) (lf 16040943843)) (node (lf 30238247673875) (lf 26941055115281) (lf 999917878962176198) (lf 1144046262788374702)) (node (lf 50579481247756) (lf 105565532782744) (lf 139103322218701) (lf 8523833435)) (node (lf 8265006124671624773784) (lf 35738289045536) (lf 15772459235) (lf 3244303))) (node (node (node (lf 94568470151309) (lf 100067101294636) (lf 94568470151309) (lf 94568470151309)) (lf 129205167038635) (lf 132506252353741) (lf 68727060930605)) (node (lf 118209782161559) (lf 106114751766697) (lf 123709622509721) (lf 132507192107241)) (node (lf 4228112407) (lf 12953428125) (lf 69825364418591) (lf 8389607532)) (node (lf 11611218083) (lf 55531042021381) (lf 15906676933) (lf 3260711))) (node (node (node (lf 3288604689) (lf 1835104) (lf 3288604689) (lf 3288604689)) (lf 1417357) (lf 14295916691) (lf 132507057823917)) (node (lf 10805780631) (lf 3691405331) (lf 14832853147) (lf 811091)) (node (lf 18144022470681) (lf 69823350956087) (lf 1144037465621479582) (lf 572024230805094462)) (node (lf 10847144907794660253730) (lf 14564335815) (lf 1071984270166999238) (lf 3162439))) (node (node (lf 1237139) (lf 16040468655) (lf 14564368581) (lf 69826572574767)) (node (lf 87421711769747) (lf 105015777091751) (lf 53332555702301) (lf 16980549845)) (node (lf 106113677910173) (lf 106115691372719) (lf 123710025212065) (lf 3227907)) (node (lf 57727112241161) (lf 1925325) (lf 15638257833) (lf 3211609))))) (node (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (lf 468400752277372936) (lf 6241787981) (lf 1080992019110461608)) (node (lf 12013723795) (lf 16040452263) (lf 48934106488855) (lf 13503584176538450182190)) (node (lf 102815008776339) (lf 855785096552530070) (lf 68725718491165) (lf 8523800631)) (node (lf 88521223381137) (lf 105015911309487) (lf 1013431976446263456) (lf 3178761))) (node (node (node (lf 92369178460297) (lf 3228023) (lf 92369178460297) (lf 92369178460297)) (lf 32438613270563) (lf 15906611405) (lf 1941613)) (node (lf 30238650327059) (lf 35737416572945) (lf 1777753) (lf 62129856946225)) (node (lf 1319069) (lf 549473243359494170) (lf 139103053717661) (lf 16980599019)) (node (lf 6644097059) (lf 4362469408) (lf 1053968771944571042) (lf 3227927))) (node (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 59926672416781) (lf 16174948497) (lf 68726792233005)) (node (lf 963857191877664914) (lf 106114751733905) (lf 15101272217) (lf 8892402629997261095088)) (node (lf 10805829783) (lf 138551351525548) (lf 140202833862875) (lf 16980599005)) (node (lf 15302230178) (lf 15369674949) (lf 57731273252903) (lf 3326251))) (node (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 1744981) (lf 139104127590573)) (node (lf 10805780617) (lf 12282388627) (lf 1810525) (lf 2007267)) (node (lf 18143888220177) (lf 69823216705591) (lf 53332690018337) (lf 140204578824415)) (node (lf 127005875314855) (lf 14564237449) (lf 1908841) (lf 3162443)))) (node (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (lf 101716705222823) (lf 7315497029) (lf 7315742763)) (node (lf 14295474329) (lf 26941189365801) (lf 3468384250458863616022) (lf 132507192058031)) (node (lf 981886983818403986) (lf 106115288719529) (lf 139103322218715) (lf 13798732086115580952630)) (node (lf 123705863938193) (lf 140200551866527) (lf 7181475939) (lf 3326217))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (lf 58827831894059) (lf 62128917192781) (lf 68726792478821)) (node (lf 10256777031044749778962) (lf 91882494582086001678942224) (lf 53332287332377) (lf 62129722499121)) (node (lf 2214846491) (lf 9224227823600260169882) (lf 9298154428528259072156) (lf 17114816731)) (node (lf 1400995) (lf 12953526449) (lf 59930430971973) (lf 3195163))) (node (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 6107603027) (lf 139104396091627)) (node (lf 48929945346057) (lf 7084346957107568115856) (lf 6241869851) (lf 1007735)) (node (lf 12819095707) (lf 1564735) (lf 140202833862815) (lf 16980484317)) (node (lf 56627600613411) (lf 21878194247) (lf 4353927054535982596134) (lf 3277119))) (node (node (lf 14027071633) (lf 4228243495) (lf 50583441154130) (lf 9298240007368015970476)) (node (lf 1269787) (lf 1499191) (lf 68725718605909) (lf 2056403)) (node (lf 53330676293661) (lf 69823216672799) (lf 3579091739248066953248) (lf 140204511707358)) (node (lf 127005875364007) (lf 1044949476048404616) (lf 62129454227497) (lf 3293515)))) (node (node (node (node (lf 22541666164741) (lf 3211625) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402121) (lf 7315496973) (lf 16040960235)) (node (lf 14228357272) (lf 62125695688745) (lf 4353854987594686316566) (lf 140203773485231)) (node (lf 51129505521677) (lf 105565532897448) (lf 123709890928845) (lf 8389615707)) (node (lf 123708011454617) (lf 9371810785588751483038) (lf 7181459491) (lf 3293453))) (node (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (lf 102816082665643) (lf 15101206733) (lf 62129722662989)) (node (lf 118207768879251) (lf 106114751783081) (lf 14564384981) (lf 508967238280806448)) (node (lf 2080595991) (lf 12550774941) (lf 69825498701911) (lf 2072701)) (node (lf 12013854883) (lf 1613893) (lf 59380608049220) (lf 3326241))) (node (node (node (lf 2214731785) (lf 126458199326806) (lf 2214731785) (lf 2214731785)) (lf 11611234445) (lf 12470404365078758055954) (lf 139104127639725)) (node (lf 48380189523976) (lf 417827) (lf 14967087323) (lf 1007715)) (node (lf 14966841503) (lf 69823350956091) (lf 140202699579551) (lf 69826975096895)) (node (lf 30239724199971) (lf 14027382981) (lf 131407277777095) (lf 3195205))) (node (node (lf 1812127763) (lf 11879702699) (lf 14564368595) (lf 69826572574827)) (node (lf 50029859659795) (lf 531458844581576742) (lf 68725987057749) (lf 1728691)) (node (lf 53330676293649) (lf 106115691405487) (lf 436899747296051232) (lf 1148555359906676926)) (node (lf 1384489) (lf 876635) (lf 128108608659625) (lf 3293521)))) (node (node (node (node (lf 92919001391241) (lf 3260783) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 15906513101) (lf 16846282987)) (node (lf 47830433718291) (lf 62125695672361) (lf 999917878962176150) (lf 1144046262788341934)) (node (lf 50579682598924) (lf 1531963) (lf 123709890863261) (lf 8523833403)) (node (lf 8265006124671624773776) (lf 4362584112) (lf 15369789603) (lf 3260687))) (node (node (node (lf 112161730035853) (lf 102266124582956) (lf 112161730035853) (lf 112161730035853)) (lf 837765199746654370) (lf 123709085556881) (lf 62129722466349)) (node (lf 100615985488019) (lf 132503030833321) (lf 14564384921) (lf 132507192107217)) (node (lf 6375596055) (lf 16980123821) (lf 12913153249393756520478) (lf 8389607516)) (node (lf 15369314467) (lf 1459212463857246212) (lf 16443547845) (lf 3309863))) (node (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 1941677) (lf 14698602707) (lf 139104396091597)) (node (lf 10268893321) (lf 3959840803) (lf 14967070931) (lf 811059)) (node (lf 35736342749213) (lf 69823350956079) (lf 1144037465621446814) (lf 572024230804963390)) (node (lf 10847144912193109418018) (lf 15638077639) (lf 1071984270166999206) (lf 3211591))) (node (node (lf 1269907) (lf 11745452199) (lf 14832804037) (lf 69826438324327)) (node (lf 102815008792731) (lf 101717107859607) (lf 68725987057693) (lf 16443547861)) (node (lf 123705863954589) (lf 106115691372703) (lf 1013431976714764496) (lf 3252619)) (node (lf 57727649128457) (lf 1925339) (lf 16175145189) (lf 3227993))))) (node (node (node (node (node (lf 141839281831940) (lf 3277151) (lf 141839281831940) (lf 141839281831940)) (lf 57177826205704) (lf 7315529805) (lf 1925227)) (node (lf 10537345171) (lf 16040583343) (lf 52232641470487) (lf 132507192090855)) (node (lf 120407194820755) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 7986798679)) (node (lf 106113677893785) (lf 105015911309471) (lf 1013430876934635680) (lf 3211529))) (node (node (node (lf 24740152582149) (lf 3252619) (lf 24740152582149) (lf 24740152582149)) (lf 58826892337187) (lf 15906480269) (lf 62129722712165)) (node (lf 47832446984211) (lf 62126769446953) (lf 53332287348821) (lf 62129856913489)) (node (lf 14832378013) (lf 549471593488007194) (lf 139103053652125) (lf 16980599003)) (node (lf 6644129827) (lf 12953575609) (lf 1876069) (lf 3277079))) (node (node (node (lf 1433745) (lf 131953610063926) (lf 1433745) (lf 1433745)) (lf 26391299309580) (lf 132506252353681) (lf 110016382146554406048989228)) (node (lf 963870386419851410) (lf 132504104607913) (lf 1008925627905638552) (lf 1085498367919390896)) (node (lf 12819112095) (lf 138551351525532) (lf 123710025195679) (lf 139104664527069)) (node (lf 15302230184) (lf 125908377247941) (lf 56631493189671) (lf 3178801))) (node (node (node (lf 11879456905) (lf 2064508) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 48933972369477) (lf 130307497500845)) (node (lf 12416458905) (lf 12550824099) (lf 53332555817045) (lf 2007251)) (node (lf 35736342732825) (lf 69823216705583) (lf 53332689952801) (lf 140204578824383)) (node (lf 100617059360931) (lf 15638143185) (lf 62129454243941) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 5167947789) (lf 7449960491)) (node (lf 10470228114) (lf 35737416622125) (lf 4353854988144777773078) (lf 140203907735727)) (node (lf 1286173) (lf 106115288719513) (lf 123709890977949) (lf 2056315)) (node (lf 123708011454621) (lf 140200551833775) (lf 6778806307) (lf 3178765))) (node (node (node (lf 9887797112474236461060) (lf 1245208) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831861283) (lf 62128917192721) (lf 59930565189677)) (node (lf 10256777044239291973655) (lf 91882494649641645491191824) (lf 1549291054346977304) (lf 62129454063665)) (node (lf 2214846487) (lf 12953542829) (lf 1826911) (lf 17114816699)) (node (lf 1466531) (lf 12953526433) (lf 59380608049250) (lf 3277083))) (node (node (node (lf 1140957193) (lf 1523770) (lf 1140957193) (lf 1140957193)) (lf 11879686315) (lf 5704933395) (lf 132507057873069)) (node (lf 48930482233353) (lf 8855234388183685070992) (lf 6376087579) (lf 974947)) (node (lf 14966579355) (lf 35738356244535) (lf 140202699612375) (lf 1139548161054703836)) (node (lf 30239724216359) (lf 21878325319) (lf 4058752127208773959718) (lf 3326271))) (node (node (lf 14027202705) (lf 7449468967) (lf 48384216547396) (lf 9298226494919463764140)) (node (lf 32437673631771) (lf 34638307581975) (lf 51133398294557) (lf 2056371)) (node (lf 35736342700049) (lf 96114251527134608856825886) (lf 436900847076180000) (lf 140204511707326)) (node (lf 819750800968704162) (lf 1044953874094915720) (lf 1621357445551800420) (lf 3342667)))) (node (node (node (node (lf 22541666230281) (lf 3228009) (lf 22541666230281) (lf 22541666230281)) (lf 12416589993) (lf 3984911095072614285324) (lf 15906726115)) (node (lf 1237015) (lf 62126769446959) (lf 118211661586583) (lf 140203773452463)) (node (lf 17594132414476) (lf 105565532897432) (lf 139103322218709) (lf 8389615675)) (node (lf 123708011454609) (lf 1581121) (lf 13060772241828668530722) (lf 3162383))) (node (node (node (lf 112711552868493) (lf 1376296) (lf 112711552868493) (lf 112711552868493)) (lf 129204361732267) (lf 16174948557) (lf 62129722662957)) (node (lf 100615985504407) (lf 132503030849705) (lf 119311441764505) (lf 508967238012370992)) (node (lf 4228112411) (lf 16980074669) (lf 53332690001951) (lf 68727732019293)) (node (lf 15235080355) (lf 55531042086981) (lf 15906676963) (lf 3211559))) (node (node (node (lf 3288473609) (lf 131955757547606) (lf 3288473609) (lf 3288473609)) (lf 15906218155) (lf 14430150867) (lf 139104396091621)) (node (lf 396334361072549896) (lf 417811) (lf 14832853203) (lf 1007699)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 1144037465621479638) (lf 69826438225983)) (node (lf 56628540137507) (lf 14564253893) (lf 131407143526599) (lf 3227973))) (node (node (lf 5570224147) (lf 11879702695) (lf 14832804051) (lf 69826572574823)) (node (lf 10404368998033204142098) (lf 531458844581576726) (lf 53332555767837) (lf 1126034062429536434)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 123710025212121) (lf 3187075)) (node (lf 26940786663433) (lf 181426532859980) (lf 16175145191) (lf 3342673)))) (node (node (node (node (lf 10268844169) (lf 3285391) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 14832738501) (lf 16040943787)) (node (lf 30238650343447) (lf 35737416605713) (lf 972895731106496662) (lf 1144045712696983726)) (node (lf 10805813403) (lf 34638576050203) (lf 139103322218653) (lf 8255266875)) (node (lf 8265006124671490523280) (lf 4362584096) (lf 15772475619) (lf 3293455))) (node (node (node (lf 253969) (lf 1409068) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 132505178579089) (lf 68726792429645)) (node (lf 118209782145171) (lf 106114751766673) (lf 15101272277) (lf 132507192107185)) (node (lf 6375858207) (lf 16980123805) (lf 12913288357932669026334) (lf 68727664902236)) (node (lf 15369347235) (lf 1459221259950268420) (lf 9003074085041039229124) (lf 3195179))) (node (node (node (lf 5436219409) (lf 1867876) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 14430134419) (lf 139104396091565)) (node (lf 12416393367) (lf 3959840787) (lf 16846151899) (lf 679987)) (node (lf 35736342749209) (lf 69823350956063) (lf 1144036915530088606) (lf 572024230268092478)) (node (lf 100616656707747) (lf 15638143175) (lf 1044962122311188646) (lf 3227975))) (node (node (lf 1466515) (lf 12819226795) (lf 9003002018649834406084) (lf 69826438291503)) (node (lf 120407194837147) (lf 105015642841239) (lf 68725718556749) (lf 138554908639444)) (node (lf 106113677910169) (lf 140200686117047) (lf 8302034753247350751392) (lf 3285391)) (node (lf 26391030841352) (lf 15705260236) (lf 132506789388457) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p2486805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc002823094e703041824a718dde1dc2537c285075e0c0a536c4d909aa1dc2535c6ef060529a62a4877494cf1a3c3634a6581761282531c6890edd298616584470d8d297e0da86f68f67010c3cb882b0f652976348876e94b71f943e947cd852a0aa41b7c36f0f9a010a3cec81f0f3925e634589791421229e22288a694b319843634a5787920fca52ac5f70d161b22296c10f0a59294e344864f0d8d29462a484b90f061dc2527c3d10935293605a849c94970ed42384a4981761272523c96d0e7924b61828303016e24b251dc3cb1475291636486cb084a18541ff4a4389ae135424d4a41804603aa51fc41f08360fa2460c671118128f61be837b009528ee1da83e892070b144814a398ee61dc4377861d0606079434c4a37871e0e440254a35889611b2519c4430b0928c605d80ea945f18ec3a0488387f6220a511ca230b6528b62258490945717f42df4a298da211b2513c7110e7928962cc8a1094470ed41f94a218c3e08fa50fc2c9143b008410e4a1b860208724bdc6e512f52866372868b0bee177250bc7110eb91f5e41387d6942b008c10e4a13879612423c4c8270f11284634585da941f19743a7490d861a2432506c49f094211742ad4a0b80ca03940124a0989fa1cf23f7c7ef07ed281e22589f0940b17b41034a03895a0362500c1c9061527fe11f832c93fb0b4417c49fb85a60d3c4f649f98a22138a483c307060a0a0c48349f7869a0c2a4fac02307dd27ce2c88593110d27c627a846c93df027c04d877c93db028c38582f693d70afc158804a93d318cc39d47998f32010a4f3c58b0b9527960f2830293c71b3c2d849e1817e0c1a3f4c7e907ed277e0b3839e93bb13dc23649db8dda276605d849e93af158c06949d5839208024e9c013040d274625689cf82e6034a4e6c2990749272e2d886db08dd27263918868938f0a841d249c581760c124e1c34d060527061da8472937f0a9c1d249bd81760c44182489f913e16fa4ddc2c70d9526e630186ca8fd7077c181477f87ee1dfc3f549b7839e0d8417a49b58dda1b8c1e084b508fd26ce37c86eb0b36222c3a749b1860e26be04b80d2935b1cfc4d5c6d50b5d22ce0c088b2935302ec18349a78b320f442f985de934b18ec43f49a38b5e268636a873a933f17a44cec1d30401266e37b832d08b2052c085477783220b1418983b280bb0174100826d00861e5c3bb87f10861266602183710f9b1e7440f87cc932f0524035804a932b0f1c23f49938a921db24c8c64d0d81263e343859f0bb526362a1898b88ba126a4c4c0b70095261e0ac839e930b0b4417b498388b211fa4c0c4e50e790ade15b804a92ff192c4bec59b0b7d25ee0f285de92f31bac3b749218e4624824bbc3c108fd25d616582b9009525ce222804a92e30f44250496f8e7225b636b846c8fcb1ddc3f283f692d702ec48d49698cee14d43af4967905a1de24b2c5fb07a5258e388873a92c30534084419f87a2246c37885de8337066c022819e8ec3112c247475f8ec21b343af495f8e3a0c8a4aec6d50b61256e34782b70d91256627a891492af1c141b282f692ab112424e4953850608724a8c3c50b7d253e1e884a2929b1f9c1fb494b85b20d3c192494987160e3402549478a921dc23c1c6ed09390dde3d483f70f061fba1bac37506ed251629a875c92870ce4433494187120c1249fc24704961834119493d886a161a49dc72512731c9c1ff49378a3e062449ac441098a161a499c3810706012a498c1ab043924be1b98304925b078c025492b811a20d2494c5990b7d249e2be858702920662492c421083e1d3a491c7230e9d2486345876e8fc3207c3f0491f869e0e6a48ec72f0659246e1e8849e92331c44320873a922f1c5c39e491588e21b5c39e49138c76092a488c1df05c60c1a487c37f0edd0dde1bb804a921b078c485c37b0611242613c8907828e012a482c58b0b61240e15a804a920308740d581c491ff0fc41f78419079123f627e811c91f7167447148f9889611ba47bc549093923d6281873e91e70f442ef48f18f4623be41687ac91db20b43df48eb88820fc2474c31310a1239e220858691cb130c42948e38112002a470c4bd10b1237e391876c91bb0b1c36447bb903e1eea46dc5a30ded23660a7810a91af0d943ae48d580860fdc3cc882d0fcd234e1ad839c91a3115c24f48cf81660c12466c4f702da15ba465c0ed0649232622d86f6918f16642fa85dc918b052c04180c29187059c1d248c18a5e1d6245fc457093922f621586b29177115c24d48b98d7a160a45bc6250e7522d6281873c9167064c02548b185a22272457c2c702fe0eca456c04300361e5c415878491571f8c3d0c0430f061e82454c4fd0add229e0198070914b06cc0f948a38306065c02548a18c4a1cfa44ec7091139227e1da846e913b074c17a489b8a3a0d1a44cc173073d225e2238582912b118437b489385320e6a448c11d023200ac447c0f101de1df600380430ef220b43cc477b800e1df43bd488d86fe0e241a1488b8a1a146c1ff48898b1616ba443c00707ee1dec41387e8910b145c3a7488387fa14b2440c44705921b2243fc7170e7521f602182ad0f2e20ac3e3487b831a05f402548798ed61b1a43bc5f903ca087243ac1ad001521ce0ec86790b9921c621684fb0ae921be1e2847e90db0d3c435c2a10739) (ReplayFast.packedGroup 6 0x129425c885908961c0c237846d0dc21d743ac840b09de162c2c683670fcd1ea619f8835095a2b045668ae902d213dc29a8539089e034c08e87a90ae91fd641788530fea214415383a502e6057c0b7816710b620d41ce8341069a0d541a8883f10d227243cc89470f222164254844b15fa2b5c12547f5905e214c424887110d227241bf87710a5e0cf419f8ac1107e20d414e87f510be1be458b874e958312b419f8ac1106921c6417885310e22c8442d871d067a0cfc41f88350fea217c58b86f913661d3c392872707fe10d43fb858310c214bc591c6770e021d6258bc6250cc6194404c84c907fd1fd62f686370b6a16bc35c8abf076e162c2c78b1708621fd43de487190e22c8614e8ad090e3214c41784ad067a0cfc41f883502d213dc43880d3023211b458d80ef01e2112c04c80b10c560dda58fc627163b16342d74b1b889a139c2364b1986d21d7258bc6b1040209bc0ee4a2b878628aa58ac3b508511fde1e185f30b7d1ea6016843301621ea43fb4b138972126a588c01301b12c3e1aa89de961b19c43b74b0b854e2bd2584c0f1064d026655f824b049200b40158098960f092c124802f04521f943c74b058392025c185409985a6089411182290fd21fbc3bd87a1089e03c404c807896070efc580c7d70f252bfe1aa839e95fb11bc008840f005d2bee1aa889895d72bac24f4af9879619c42ed4af78fbe0f342e54af582e60e92579c35d06be1e02578c71d06aa2512577c303060e0544576c07b01892bae060855b09352ba625689dc95cf0a0c0f84ae58e3a2512571c71d13ad2b862ed85df050a1a6a56fc3b50b612b761e88599134e2b6e2ed8ad9850a2b260d581ee958b139c27987ee95770d541ce4ab986aa2a66153839c928b1c0c4a249d78e0219dc3ad431f863e219a447c7810fbe0f3a407c0a3089612b440489d708d90c7e4278ab905da0b644288853105e203c1a6836506c60d8443489c9067a20fc19f8319106a0ecc18f885b128e2164254844b01462b14564846f08da034c27781650f420a2c123860d081a1fba407c82f10a6214416c880f10d2272419e883f111e218c19f883513da227454c885910c22aec345899310b5223e19e883f105e0a7419f88351532223c56bc6250c6e1d3c552c6f910bd203e41788530e0a1c74552833d107e1d74407875a95ab05340aa84e2954b1c74382882f05b20cf441f829d130a028c5528859113a1d6c502820710c219c442f859915952b4e19f883495a30cf441f4acf8a6614e446a4acd802e05c406c4acb8bca2a2a564c70b0952028c56282f901aa07dc1254ac7844a164c0d44321802a080a18fc2d9095a05a427b8a0301a604642368015002e0bbc190831f0db606a2562c4a90896028c236811501a52b0e227809b00f12b060b484f70add223e16c824b049200a4015822513de2614366888f06492afe14d802904952aee0b484f71575217634286b4901f1c1440881cf12ae027c04d82d9113a27b438e875112be0c941148681101e133c40387af0a7a03dc256856102d2217255ec44f08d92aee08c811d01de03cc014802d0f4222443f782250e3e0c8a55cc867105e213c1a789df15462ade41a8ab5868220fa307c60f1567010c41086809563025c4ab4aaf885a2352556c49d08ba0ffa555c0f711e202b2551c2990739217606c80d3002a005c42e84f7154628a417a485d90ba2a6c551c1cf15452aa62978770954f088c3be4aa5802e005416c82f515322a8e0e589ee95430a7435c432193de0d841904a9f8c4a16ba190c09b05b2001c4f7822306420c8c26886d70e3e11b428087ee953b01141674a9b8e0a0bd254cc2d9039e088c17a86cd06452a2634885da93f313f40b68118929b111c2c3491d852e18a446a486f888e1b2a416c6910b3e188a415c73309c520a637e859b0ded209e17083891239209617482e70015207e00f844500e1207637e886e902f0f0421a85150851086e16a82d70ef5085610a821b0605204616882f480bb04c402e48098e162a223e8c72713f1001e3e880068f9f1f443e747cb8fa21f2a3e2c7d10f891ed63e887b48f631f443d847a98fa21ea23c6c7d10f190fde40483f68087202402147f590121fd23cac8090f291e2e404878a901f207c40e470d904e1c323cfc8270f3d11564138454901b209c40b47fd904e1ff23dcc8270f711e9641387a48fbf209c3ef479b905a1e6a3ffc82d12991de641687788ff320b43ff47d5905a1f523c8c82d0f211e5e41587968f5720ac3d547db90561f6a386c8250e191fb6414870c8b2f20442cb479f901e165a3cdc80d0b2d11563fc845487ef1fb41fb40438f3e010a3cbc79700851e063cd8042800f1e0400347cd854e1f32496c31112592a5e2f48888951312a454448738e1221ca457c313115d287e3018a1e93f311644fc495785b2255a543c389150d229613e88a494430a045104a958886012a549c58b0b992a461bf83b2951f1c4445a4a8d8a921602545c3d10bb52a2622580a3091d27d61e889f492cf1e9c3cec79d00851e8e00389670f452a1e39787748ef31de40034a858a5e1dd2484c06b12112a0e37585dc950302fc1824a7f8a06245a53ec54914f7110453cc4b90af929de16182b30095229e00f88a694eb110c2bf47e787ee1a043f3882d10351efe26284410afd1eb641687ad0f7e)) (q (ReplayFast.packedGroup 6 0xe7c3e3c35706b21e843cb87c7123a13a427c8c2d0fde0ab4630c7130c621cea48ec7970f8e1cf43a087130e2a247446a86450559035e25580d698bf13d42568a4698b312a462c4c5d8556247631c891c8a7f201429f4c5b89d213e43ff4c598146035262bc1530185315617c85d1012e0f2c24f4c538a92126c25086ed08be030c0a887709423135452249798d1625e450885e10b420a0c0f746df8dbe1242628c4ed11a9313e1ad87051021313638285df03922042625c677174d312639e873b082213a43f44c47873a0e945e9835702ea23525fcc2a517f114c629b853111a931160b380d898870d341cf4c418a32160261fcaed061129c60a2814914e12db62f68b6c987b13942364c3b89ea289a444c5e7111130e62f68200986f18944b1489f8b32227a61ac35d06be2352619c5eb0cf21ada618c4e9185f1c5439e4c2b8c5230aa616c297123a2354615c7130e7530a633d867511a9309e0b488a8984b0a1c1ca4c2396ea18b44b14c2188ae207260fc49d060e0a0c0aa8394983b18cc4b14c1b8bda2ff24f3c5e70e0219dc4f34c198de2276260bc09702b203aa60ac4f50e8129c653883049827007c0754c1185c607ac1854c0f8bd2162c5d24c0b893e302c24d4c0d883e0f22605c153181301ec0614c078cee275c36a85ca941b128424f8a0d0dea05545394c0586060d343af4c038f2e1e3c0174c0180f6031a5ffc2ab07492fd638c8bf497fb0a9c1004bfb8896122a5fcc17507492fde22b847e97eb1c6c46a4bf38b16074c2e64bf18b3e1bda557c42f155d2fbe38d875897db09ac4cc4beb89ca28d25f4c6cb0d8209ec34f4be789ca15ba5f0c2d117c12b6e56d85de97cb028c0694be38ace124a5f0c35b11392f7e15388d297bb05b41d24bdb82d2034a5ecc1bf00152f5e4e48b4897ab1c9437b4bd386b22f460b1839e979f05cc5014bcd85060a143b74bcb8fba0f325e4c43708512f0e13e8bc2978f03645e2c00f08dd2f063828bc0978706cc11f42b785920ada5e0c2d106b60bda497c2e1125d2efe08c811d026e00c43c88798938707244e14bbd879a1f7c3f448ab8b9a172c0e888aa97770f2c2e848ab91560f325dcc44107e52a562c085870a9a2a525dbc50b0a8a16025dac01501b126261878a3d06060c140f68988963b18bc58e445388a2114c4434bb385c62ec6172800a975f028404e877c975b1a3c2a488a30b092966161843f14b12eae398838914c52ea634a876e96db18cc5b64ba78e0614d43ac4af98e06122c57c8758974b19042d74ba38bbe176c5d0c28503dd1ec6192807506460c9430680f70f621fba5cfc63b0e752e7605f845f123523e625488f8973713d439c4b99854e230a51ac4a914692e5e077815b02312e561e885db0bbe2bac14283fd0d352b961b28ae4972712b44f84b9185b20d9444e4b8f86c60d843c04b8d8e2e2e225c5c6e70b7d2c5e0798b16971313d439e4b87888212e42c34b6d854e2db43584b7596ca2dd25c2c52f142d2dfe1a98b7f073d2e0e137826704012e0621886b696ff04b41924b7d8b221b824dbc2d9136d2d3616c809f16992dee344872b0ed92de60e4830296ef1fa42c7877a96eb2dcc46a815f06be0e7a5b9c29306ba0e725b8c5f716df16840f585dc96db2d9439d8741074a0e74389871509fe057c13888d493970eec4e54b6b8c1223525b4c2d911391f261b2875a855f1f2415746478c8e2d9e1fb881896cb0a945ac4b6386fe0c125b0c13506492d7e27f86390e712d7659783be96b7163c2d74b5982de0e925abc6730b952d560e5820096a715242c14b51879a17425a7c6d70e3e1c8459687ee807300e42144b4d86c60bda4a6cb1f129a18d43ff4b4b83ba08025a4c6f90cae1d3a5a3c29b040d2d1621d85829687005c0b280d89683198c1ff4b3f8cba0ffa59ec4b915192cee220858296730db41b5879894030d345004b3782da0e7a59acb1908da2006596880096670d545514b3186a20e8a597c015040d2cb6236840b08dd20063bf88010a112cae22680f309de2c642694b29963214f256ec5f315b92c9e00b816f01b12c960af8353073d2c86149835107392c6622684cb08d92c5e22684e70a66134a58ac44b089e1e8e3d180b095fb1e5c3cc87d30ef2113c236846f08160efa56bc13102661d720bcc7b302f12b0638e853916312a4e38e83670cf61d6a4a6cb1f0b6a0edc3ff431f863e20da3fac35515c50c7e18f88668f531ee40ee431f863e214c417884f10921fd443187a910d22724549885106362b0414c883f0cbe0d043a788350dd2059c4ef834d0ee21dbc182868f012e054c4e880d30096216c252894c95830e941ce817302ce0d3442d88350ee21dbc4a385450a9a1a24347885907fe012c254844b0cba10ec01a8b1508dd2a4e1bf87710ede14bc338868b0d121a3c560886110b6251c2a2854d10b20ffc4ba804b09521c1c32e886f0ec21d3c2f280970dd21be4185885f03922a4a3d4c7f5105e214c56b828b0f5221441aa829913be2ada438c34110691ea638e8863067a0cfc41f88350f52216c438885f0df2195c3a787250e4e0ffc21d85830d8e1b2c29786710be21d64380886095af1fd456b8abb10a12b5e417885310c60cf419f883f106a1ea442d887110be1be432b89b30e9e1c943938a2b07fd21c638e886305a611042c185870a5e) (ReplayFast.packedGroup 6 0x11943828849019207d41cb831b0e0221840af81670f4220d440188230a0e13241fa84cb099a36b442f8d9f0d021d7c1a683550732213c5bc81fe9b5b115c36686d30dfa16645fb83c70116002c1ff82e303d61bdc1818731069a36ae192884e986f30dc4a84da39b46219a6d3c125011d2f5623f86fb173a0f441e0800b131a0ffc17185a117a9368e6d1870310b21c04430875510b607d406483d1131a369c4318c930bee11041f88d590d9536a62fb844107d1369e5cc8ab91b4b360441a4da38e0621643aa8c238972216a4fbc2e113ed1d5638187050e021d442b08755094a12b46118aeb90c221644248d0b10a6219c37d83d11b3222ec57584df1b432ecc37b4c238eaa12b425287031a16214c51384e509f213a440e8c2310bd367e36689e89997218442c89a710bd2e5643088591092342c42984b51b322e523aac173074a1d546654d9d90a620d429288668eab05cc44c8755080b15bc202857299970a94153829302e622641af87550f2e332c2b94c7f8d9e31fa6cdc2e1060d36662d086f1096a33bc48d4d97897e15f26cac3b507d926f617089bc8fc705d45ff4007800e1f8a6c9c4cd18b9364627c84e91859363e31c8d3a9b1b18e43a04d8b84620c9a6c4c6391b0f14143a04c7998f207726c2c331109d360e57f8d818672213a6bfc5ed0c66268a6bec16d137d35ee3c4801883df163c0d441b3836607ba6bcc333109d35de19b884e9aeb0d3c59b4d73803235c63c487809adf0a6457a4d6d82ea1e826b5c29f11a935a63ff828f053e1e626b3c29904912a6e16c8a9a9acb339c678804a9ac704ec0694d618d62357e430867710d135762f683bb1a1d038e0f5800918220c0c07180c49ab707ac60880df0605356603380249aaf1b7436782f49aab217c431863310cd354e1ee85dd07a5354616889ec9a9f0f04291847e9a9b1b3439d4a9b86ca2a6a6a5c6c9083a1b0a5c5c5fd1715352627a8d409a8f08943bd4d4580862082531c72b14c5350e2f286c29a83190465f4a4d88be293269fc79d0f4e02c269ec63f1a7713e43a04d398bc2176c37585a1121e320c0f74d37861e0c1269ac549097616023d9c7b302ed34ce0b3839a9a630d341a787710e5e213a697c335109d34b611d864f0d0e188a695c4f71a53112c693c4a708d920ae081882a97171bc45c54d2593921bec691c5110e9d34360238d0c91e70c344794c2d855630b244fc5f3113d2cae3908b2a99e70c346794c33894e281a4b5c4bd12d52e8614a8c3294e30e445384b178be62e82563c721162d2b0e16e8ac685b70b6c5614cf78dfa33da3fbc5990fed28ae32c8a2a98db17dc6364c718cae31c2416c72b10592a262cf8a889a430e741d2835102ea1e0268fc4c517712d5e226844f000e2d5a68ec1b303e12d5e3f187ef079a2d5a5fec5eb17f9346e26a855e9a3301ec07549058bd2241268bc34f1309345605184ab17b5344e14e820096d30d3c5b44d118c4a1d02063c045003a031c0754cb18d5a32c2687c6330b69343634c84430b0a15f40c688829a17214c22b88589a130c1405f800a9a0f0ccc4334d05811620d2681ccd1107d34060ef800a99ff21840f283030fd62ec267ecbb3060d33ce2fd81e507a223cc2ef82c5056a33ca1efc3df094533ee568886687bf0f7c24e4cd18376002a479c1e50bf633444794bbd8a6a14cc5de4cd18de607942fd8cd099f318042df4cf7878a25f6300897c96f30b845bc4cf586660c7a679c6f314e728f4539804a99e30b840f18385060533be03d800a99db18cc2d74ceb8b4207842ee47af851e1eba674c45f017e128a624cc8d1891339e1838151060533963658cb70d91338e39783890edd19ce3398ce18452184a66fc4630ded337631b888899b70b940624cd98a1e138a66bccaf104d33560f1838f06051fae17187ea99a7187c1964caf810632ba668c303043a008451e48c187a22a2c460849a8cff1c041ae867f0eb5333e31286b4999b140c2364ccb8fe210ca664c4210791331e33885e0980b14d4663867703923012663c6770e0632d2662c4ad140d330e320887e99830b4c3704cbf8e2e1cfa65ec68f0edd32ee319888899731c1459c87990a721d72659c2e5147a32cc0254cb78c2a1a7a65ac58b0bce1732659c0bd060932c655786ab0c251ebe3ce87af11aa03dc38f8324995f052c0624cad8bba0f7c2f1422d8fd208b43c04cab8a8a1cb43b84ca985c20c12653c2e303d60c1a652c3c907d1328e2818a349943157c2bf4c9f8e2228224f0c2e513c132760de800a993716840054c998dae1d6264bc2d30e2e0c9264ac6511681324e32e864d07fd32462fd83d10bc1323e230807d09c5239e25f88e6991b1c4c316873a991713ac299856e96ef16345bb4c8986260b1415a8a3d0096321e05b8308985f13c46174c858e46319c4908975070225ca641c69707021dba640c311016e03aa63fc5b10b5e10341de4c7d95be11fa63dc2650aea15bc02f813f0f0131e63dc8780910b1bec4424c7784ce098c2e64c75873e025c4fb4c7380460fc2638c5f118df16640c5c6f90b7d05ee0c5817a98db1a1c2cf8a8a98d71a1c2cf85dc82f705ec0254ba18b32269c5d08a8a92e72954633897298d3015c02c86b8944b17c451249518dfa2542633c68b0eda05543b74c6581fe138a065c0cb073d318e31d8962923b))) (q (q (ReplayFast.packedGroup 6 0x25e4391885f1836214c368846d09ca032418d86cf054e17b45c38c390b5e20fc0e486250e9e0d04374883502ce034c4d882f298371b3c37d8517110a18942d785b30bda0ed443184bf1306324a4bcc0cb1b961c8c42888370192169c3ec885312f2129425488590a92251c3b6834d050e275460d88630882195c2fe85850d96096403582cc98371be435082a70d3234cc32888350a3e1d3a4eac8590b820f443408c5292f31f6442986f90e461b4451484e51692248c593846f165a218c3128c950cca0a9c2648cab107e0d34125839b0022045441a8b071b011f6639186cd0da6221464a8cab0a8a1f441a680ed065636aa065cdc11b96032418d86d1106e214442d885302e6317c43380cb10be27445748097106a0bcc1a0883f05321f641cd8861069a17a44ea83088fb305cc14c8c9b0736218c1a6892085e720dc42487090e160bcc430885907a225e460d886281971b442568173178e169c5148bcf09e6005c4e8846f077e1f6406583a504ca04ec3d04dc19b8220da6eac72f05c21bda6e0cdc110b6219c42881730d9a1b4c45b885f074a0a9414c8293107e1cf457d8c8d09f213a441a88d516fe34ba45bc4650d9a22dc430870710b2342c4c08dac916f1b342f98599116e25426e0cdc1106d373e32e84370d8137066e58dc108ae12d437d872310a2216c6e9885f1616218c6e788610e1217a454b8849172a18946e485210a4a1444022844507fe1a243b786c714ee22326e7cb0b10c60f446e789798bee25e26e9c457096a36b46e685210a2221841ff8709105237465d988489b831c8c428885b10b205cc383870b10c237044244dcf82e61c8c6e0cb0b10c624841a6838f1b8137362f9859912a2325422c85111039372e17e88689b9328dc3b8876f0aaa371e347804a9b8b21ec54a41018a9e117408084e29b870a2c1cd4dc187360a2c4b94dbd8532081a686c68b0bb9340e3688173095a2f3c4e88bc7073e1f8c1d2813b04ca22b2679c549128e1db46868a3690ab00440798a5b18fd2116422870919e52116422870b10a933ce3838842923b05cc3f1891d15e9315e62b849a993705cc4e342f1895a034c178839e95f71b3450449e18a3226be22b8dac92f722dc44f44978b32196c4a843f588720fca17ec3f5106e1c14424870110c21c0c42c82fd0bf60f444bd42fd87ea20dc38088610e062164382884915d6125c1fa883705fa1c0c42c870510921c0443081e513c2219c64e885f1232340a17ec49710ce216c38288490e062164380886107ea20dc62f8853135e12942fd82fc892f1c14424870110c20fd441b870310b2125c575c1e50bf612e45ce83d111e7326c2ef44978e0a2124380886107ea20dc381885910b633cc4318497109e2bec42882c711e5125e1fa88370e02218467988630bf22bac382884903ca1c0c42c82e11b7a0c1c37884970bbd33ce6e088510e0a2124380886107ea20dc3818cf310b1370642d8173138e2bec6dbcd77107d2bae575885b095a1c1442483f5106e26be6db89af109d2bae39a87050e021c0c3a88aeb10a536fe19b883e9b7b1c0c42c870510921c0443083f5106e07944f082e10e5236ee64d86f6935f0b841fa88370e0a2124186885102e61c0443081e511320d344d7830a9b730cfc0474db7861a2bec4284db58a2236c629083fe80d301a4037821c89970f4460543f58e06132c42c84b51b620fd443187030996216438088611b6731b42fb83d1117628fc26a83fe9b63132c38088610e062164382884908ca342c1fa8863096a31b42fb8b9d07a222ec6d786e50a0f141c2ef4daf88fe0f045d9800b07fe1684468c4df0ded0fd6468885f19da2344433885f07ea21445eacb8715a12bae43386fb08ca342c424885910c212d4575851717a934b62cf87311a592e563678c7c85fb366417e48d19b5e1394468884f122e2e526d7c703099611946858dad10b13416682800a9b5b12d440e4da3867620d25cac70310b2132c23287050e021d444338b950a2e12d45754b958e0a2124381870110c2132c2d38da310c62e54340885a9b4731c45a483c712752e562b0870110c217cc35087010996119438187050ea22e52468c70110c2166438184cb08ca342c382884910b21bf436682e10dee1ca4398873310ce0ffc4c089b485fb0f4446882fd0bbd33b636785ed19d920ae287845d105532a627a8a2889970fd4368885110a6132c4338ca910b62ba45694b878d9e2e1a654c4cb10ce0fd44288ad10e0a212438188590e022184654868190b2218466584b90d0132a60fa80c90d9e1d544318b878c6e2de62f685ae96eb28a4478c4f715a5200e03a80f711e202c23aac3d1097217dc6368441131a36a41ff83f1083e24f4032802489971b445c9885b0e6a1c0c42c83f510a21b3445a8963144e20d4272818f09962e1c6aa44cb89961c14424870310b21c0443085a719961a065ce850783d6002a265c6d11726216c38184b910b10fd638187551b46216c42c83f510a6258c513841109da2dd46468631107e12e442f870510921c0c42c870110c206fc5ce800a87eb368c36689811b46289c38188590eaa216c38088611b461cd44b1841107ea12cc22b801307a220746aa85f711d50fd63828849019207d41cb831b07ea2bfc1cf80d1109e0d3404b8ca887eb368c5b28b730e0621643aa885b0966) (ReplayFast.packedGroup 6 0x5cc06988c9812e36b242ac599193a2ecc464434788ae12d46a740cb88be1bda061c837019621541a380c31b962a3427287350d9a217c537837f1266212438488610e7e18946aa868b14c129be2728cab14de21642a489470ee61cac1ff85150836214c5148ced094a2eb44314a8d819621546e58a8d06fe0e0442488a30e162cf442c4a8d90aa372c0658cab01860d1c42f8a6f10b215244a3872b07fe12e44bc4a6f8e162124383886119561b3c67688630d1632143b9872b0a9a0ffc4ba843b1a961b1c2f28a9e913f12cc1e38bf68187032c42a8dcb068e1b440618a8d0e561cb41ff889f0ed20e0449988a3087a160c2c284e5094a11b244fc347019621546e58a8d0e561cb41ff86e30dde1bac44f88610e121c1c42488590a921dcc25c8979083628ac2c28a6f0d31227e1a380cb10aa372c0618a8d0e561cb41ff86d1113e15243b9869711462c0c272841b08da12942c24b038a921dcc34b88a31679227e1a380cb10aa372c0618a8d0e561cb41ff86e30da2216438584a9146a21246d384e5106a063c2f98435113e160c33387651a712a3606180c90da21b343698a8d069a0dfc1bc83811266212442788a30e121c2c43088590a921db4192869101da2c0c272846d094a314a581c54916a610f41ff845d09c52a3606185a70da2251c65587710ede21642a68707095221846d38c830d161a4441a804b10c60ffc28e804d006a10f420083c308521894333883f053a11bc1258011160600ba061c0c910a61bf46d988591a1612cc061872b0e5a0ffc1e3851517ed030e2598549093a251c1bf83830702030c4518085151a2edc4148dc18a2a0ffa6d9c8530dfa1c2c424837f195636cc376872b07fe0f1c28a84bf08fd36ce385884906fe32ac3838861121e320c34883ff114624f44294dad97660c2a49ec515097e24f26d3c6d119990d1e42a80cb068e372a61ec4b90b090d1e1a380c910ce217c3918c3d10b2251c1bf88490e1212e44308c5387a2314a61ec70710c21c8c3858849190a2f565ea886293ab1be428d8c3c868f169c17e80c910d2219c39187d910a60cfc41a8347094a12a44ea885910c2251c384837f10910d1e17e88690df20d1c514886309ca13bc49186250cca0ccc41f884f053a02626acc4e5197d34e65b781c2878f0f1c1ff4c858d16243a63fc6fd0a4230f6331892290ab032c368885b187a21524f0c6d10e46278261ecb9315d22c9e5698866960f1b445ba89e193e2219a42ac85b10a621544f04a6d8b3a1bda42ac85308ae0bf443480cb0d9e12d45838867164e218c536885f184221842f48c3d0dc61cbc395872d172a213c1ff84e50a46100441a8a9702d218b447e811910aa16c261ec2fd10d21c24424837f10a62c1c593886314da217c2f488670d9e243c6e487710d1201342228a970a9e0ffc312863f0c820f0441f80370b6210a4291883502d223f40088031160231fa610c3d10d1617dc69c4a6d88ae12d437e85fd1b5a36cc430870910920dfc5368ba11b921bac3958c1b94560ffa5d0c2cb088a2912593c867116e33b442f4b0788ae12d417e88690e46374c37d885f17aa218c64288610e1217a44248b95121e14842888a798d120ffa4f0c85b019621644f082fd10d22164385884906fe1c1c4308a7910c61a2c2fb890f0ee61bbc395872d0ab20ffc0a98d4b075a0c1253cca7110cd278617e886901961c2c424837f0e0e2184255833d067e20d40b480d3012e30440e1494185c225024bcc4350af9226e2208daa8eab12e452743478da230f45eb42cd8a92115c2598517093a160403d8da6819f12e428b8c208197032c6e580c9106e21440678867059a12944bc84a910b215244f0886308821d542be858510c21c2442483470e5e1cac396889b07fd0d1e4a38389024e0d1a4f0c2fd0d9a0a9c5af8a9918562d9439e83a502621394276815911aa1fa42bf835708562e843864979859a033c43380cb1b96032418d8a7910c627844bc885e93c3214c25280c9078a11042fe83f307d22c1c1e984570a92278424e807b011d2c1e6ac8a5494f3214c538cd9f116e217a166c851019e219c41b80cb1b96032436886cf059a217c6cf886314e228a42378b2d164e139428184ed077611046e08441106e17a42d688610d161d5452a885905161c2c4248a790a9a29dc41f8b0719c6213a53ccb3b12121dca538c0cf10ce0b34065885f1b3e218c6e580c9063625e642986cf097e11041798ba50b5e20fc3128dab10c21c24383884910b215242c2857d14e214542858a7714a60ffa179c441097e20dc36786cd0bca17a44308dab0c4a1cfc2d984e5076a239c50583f2859b21440678867106e032c6e582f314521394281883512f2218c2fe844114f211042cc868b1b5629542ee86590c96196c13b83ff059a21ec2a2889692f31b442378b27145213b427f85a7054e2a6461583a502621ffc3f287990fa609b41df801503fd0bce0678867116e214a067c851106e032c6e5872312f2217c60d885305e6129425488590a92251c3b6834d019e218c2208689111615f2067c2a7140a033c1cd42f3906e25e40658dcb0e46217c60d88530da21b3c23684e505e6218c22089b11b8316bc3128dab14f3218438388590a9229e26d5c68b0bee1b024d8c7230bca17a4430868b0eda1b042a28c9285e720dc42880cb1b96)) (q (ReplayFast.packedGroup 6 0x25ee2f6897a8d031c0c38085a70d0125ee153820115722a640e489f7109d2326434885b1192219c4bd8c3b10a525ee01f882f144e25e627e892a9193216c4348851106e0b3441a88a382da0e9457f82991b6d21560e483cb198d141e54c81c9069a36b217ec3d1173a17dc60c8506859b0ce41a0884f166620fa10ccc39153209b46b940c38a9e1dc2030cbb31a1100fe030803f01860bf443482190e0e21842a4870910920dfc18687710dde335453988a3058a2a4210cc061007e0bf443480c301920b342a4821910a90b3642c870b109207941bf830d04320c24181854d19b508660f2837f061a29ac3b84061807e0bf403088690e0e152406186cd0432217c16688671b3e218c25c8603088215f4272873f0c4a19043658803857a20fa166c21910be018443087091092214401f82fd10d21c1c2a480c90da21b343698723059a251c429834d07120e3c51b884f009a0c9419184b9088616142be815910f6139428d850d073620d423883ff04c22e5c07983b70c0e235210cc061007e0bf443487070a92030c4648867116e214c401821910c5259665583fe843317fc36886cd097211042be84e508e21cfc1da86251772086436548039192219c40180c2919301844308709109200fc17e88690e0e152406180c90da21c8c16689d50df2237c4a38853071e2324328859b1246139423883b519f1232634c83ff0a1a2f5a030c061007e2124385885905fa21a406488558972314a246cd9f10cd0bc62f189650bb901866e5806101860794433848d10a60bc437286ff0bea1774345886310072eb46a642f18186079401f8aeb007e030c42c84a90bf6200c42f8d9f10c60bc43458a8290071b44366897a891b219c06181e5007e17ec40182f1091a367c37e885e900712fc375872b0e5a17741ff87650a2a25e2246c2f110aa367c42f42f18bf6218c345844118ce22044ad804a84bb1a441ff4061807e030c5758851007e372c39180c303ca1b4436686d310b20bc442984a914521394596846f076a200c1a68389146e213c191832501da13342fd8021088609741f986e50dce286446485dd10c61dac2c184e302b201841ff839b085219a4150883e84bb1c8c3a78a37009a0e2442783b503ca17ec010844307da0fcc1e5848d0ed6160c0c6825c891b232425487230da232b43b685990a5e151442f848d07fe0eec050809d0cd208b46a3883e91931a442cf8cac90071b4442c8dcb05e2214c254846f076a00fc39180c303ca1dc43b78cab0a5e1534348869707fe012c21e85fb00420fb41e588c909190bc601f80c310060bc212ec25d1119243e348859f0bc5200e51b838f0e46145c37d8885097e17ec0108443152a15f41f9818d0a8a249444684cb8caa0ffa178c723110a189437d86cf0ee21dbc655854d0d221a5c1ff8c9500961074492885f0b5e179425f802107e500fe01f885b10a612b41788b0710a10bc617888610e12212438384811b9600fc429885b095a1b343698a2909ee139c4e884cb069a0e244278325026a200a265c85b007e214c6e582f110c21c244248707018612b44f08c5f10ce07d468188631b920b2422286030ee229c436542f1807e214c42d84ad160e372c42d803f10a621440b984cb05e221223e7c5130a4e0ffa265cc5f10ce12b44f080c303ea340c2658862807f1f3c383803f1b9621845308a6f01861c24424830d18ea243c30186ef0e561cb466a8a7307fe2e844da490f81861c2442484b518ea0b1c6e48603121e008422286cb0d120fcc12e83c10cdd31d642f8867151b32ec4314a6f818600fc3e788610e1221246e5830d06fe1fac3838a6f0dde3422537c0c3007e1f3c430870910920c346e5837f0e0e29bc1638dc9152217fc487877100da1b2c344854f0cb20ffa537cdcb007e1f3c5308a6f10cd022e045800a94c32184384884906fe1c1c39186fb067a243c3b8883f0a9e298442f8cdd10c6324c3448db11245298639188610e122124383845718fe0ffc5d988288e0f216438388608f9f298406487cf1519310e03f82ea97ef153c1ff4bad8c762d4e0e0883e94e3153c6494a61807e372c06188590e1621240f2837f11e70c345d983028f9f030c0f284b5173a0f442fd88f28f9716646d044cb9242319c1c782b712e50dc61c482e1061500fe6e5885110b6298426588610e122d4c3508a71090222dc01f885e855b155424e403f82e6030c0fa82fd0d9a1b4c57a839f0e761cf457d8c49191a0994208864109d21e943f787c50f961f3c156803f00ae0dc406880b1100600146c544cb9b96214442d8a6114e22d4c3458bad08ae03242654bad818607946484b5394de2982538c17301862164383870b0956218442481e514de17e434585dd0de631d40694a6f94e2218a530c8671b961c8c53088610e0e21644288a6f10c61c244248dc901860b243678dd3096a180c010844510be1b2c1f9862516070ed42d94a6f9b96219c430872310b611943838d0b10b21c2443386fb02e60bf43678dd3096a217c2f383a50fc60e7c14b8c7d10ce11942728d9d0a42144408c83ff026e181c4cc87a101e6202c2a08aaf0ae129860648a6114de2a3622b84cb896a132a537c8671b96030c22b86fb096a0f442fd8b9d09362a242a78db11b5d298642888590e16212406181e510b605cc621885110b21c2c424885b0956) (ReplayFast.packedGroup 6 0x217c03988490cce2142080c2fd0e4601cc424870b10b21c24430810110c61a2c3b6854f1926248c1e88c6d0bee28fc1ff410180e6212438588590e12218442882fd0202217c283883f02ee08dc42984790b9e248c329c7cf106908de39184571b6a11fc1e8892517ee22ea0bbc7230d22195441681770ede1db411b815507250406428807310921c2c42c870910c200fc41782fd0d9e214c329883f05422f7441a872307a2269c56e85f3151207844fa87cf124a0ffc080800a8ca7214412186528d9f01cc42482fd0e461c2c6e988588ccf141c41f86538b9e21c2283c6cf0c6e271c150816302ea05b412585b3030a141a2e7c6d102da2f7427b82ab052e0474238839f081e00445df44798cd219541ff854f08ba293a17fc6670ca60ffa12ec92b10a506161ab8297073905de11d882c80e70bf401f882f02ee097405d8569030a01ca156c6ef0dda0c143b4849c830b077c01f882f04ba129425b84bb10a6216c01f882f0da226344ee883480e7078c01f882f04ba02ec1888185003a03ac039822f8326216a039c03f105e09740f18073030b02ec496804b0dea0ab2039c03f105e0c4412e80bb1282213c01f882f062202ec01180eb030a20d4026815903be1b4436686d3001601840398089069a214c192832309ee03cc0778471023a103c008822d0ef608ac11788d484bb00fc41783110d9a1c1c17f886708f202dc059825d003a334438685cf107d0bfe17f885b007e20bc23c80e1007e20bc3838479016e09740598193008e2a5428f851701250bfe01f882f0e0e11e417f80b70166219c12e831103ca334441f86cd143e173e5cf886285ff00fc41782ff0b9e11e2386c2b710ed173e01f80e1105d11e638381e50ad10bfe01f882f0e0e07942b480b704ba02cc42c83110da217ec011806907e60ed417f8853094e11ba17fc7230df6086417f84791b7515a61888cfc8a0f103c0088c0284bb0794496804b0de61a5c17842198fd6002a0bbc851007e20bc17e817704320974283885b017612ec2a4849d08ae1bb46798dc90882064c2c2450785e6097601f882f106e1c8c12e885b0a9212ec4a3838f146e22cc519425d8e461cd4430803f105e02ec3a8850710be17a44f18a9704ba0ed4312840d10c637240268569077612f4222801f07d60f2c386883502da13dc08c85cf107e0a646de8201073600640e881371ae1173e08e804d0c4a1b3c36686d304860b0c01886c70f2a19c440c85cf0c9207240e8860d06e22efc191884e8e1b00fc417804d04ba218c5d9870d107e0a646de8201003207240e8878506161e5c1a6816307351c361618185114d15a6240803f105e214c68584b70df634945ca80890a422ecc00588db07fd141e39188611ba6214c391803f105e02ec3a8825d10c62f5c6e484e5007e20bc36884bd0bfa111400f8a4b07e509762838bfc843300fc4178177017620dc42882fd0432219c2b4885b0a9212ec24e86ed08ba251c3b6838f146e1a4445983ff087a161210cc03f105e02ec391821910b6152425d894711be12741c7869108ba22cc1ff851b1a690866391848105da1d442e087ed0f761b34369825d0432218c34589211b921db41a683890a9e213c6498323043e20b41ff8a59087e20fc3608299044608942f28b4a84bb0bb43a884810b821c3412e87230d1617c432b8dc90fb31b0403786c285e715a4433425d90c60a9c1d28bdd02c620d46908d8082ef214401f882f05fa1b34383817710be09744338d9f10c615a442d82f310a6226c312873f09ca140c49a818910690bce36782f3153e226a2b4c03f105e1b34500425d906e05dc42f87070d9e15a442d825d10c611044d88a9f1b550976369803f105e1c8c36786cd054e17b44f18207076a004c2d784c50c4a09741f583f30baa237c3b78545069a0e241c7884f11662a54191851b043e22da12ec435088628dc12e45698e4620dc0bb87070432218c490834d071e25cc145839c82ef1c1c41b803f105e16642b4885b0fb2214c4ea886702ee218c34585f10bba07b42628441116636ac2c286590c9626d24eac56910b61c1c01f882f0e46275412e8389071e28dc42788b30e46275412e834d0d9a1b4c191821f13c214342a284430b05278664a88b7905a0ffa12eccab04ba1dba3ecc8370ad2216c3ec88b68ad321644f088530ad230cc43345698e0e216437c8a250ad2218a512ca250cae31c41ea8daa8ad3129c2b449e193c222da500cafb0e7a20d427a89f684330a9c5ee885f0bda00fc50089e3074a081c1dd816302ea0862500c835007e20bc4fbc08d10a526d62a283fe8f6b07ac2ef4177854e1b3445a803f105e2a641d2873b16be30ac39e81310c7613b441f87ef037e1ed45d9800b02ee02cc02a89b4916f22dc43349e18e0e00fc417897b89863732496ca371259232601188fe833b011c0ce4831803e012a2b4c2a70e460e9454c834d0ede19c451484e50ad2333c49142fd85fa21a4382884885fb00fc17e8869105e1c04381831110c221640f280bb19f91a0661d883085fb21a442888370e021c0c4308859119225ec433868110be367c431803f105e12ec17e49db88ae25aa340c8690d0223224dac39d140207fa4c6c087001525ee01f882f10d21c0c42c84bb01761c04430868110be25ec431891b0dce12ec1e88c6d131a36a44ed892507fd)))) (q (q (q (ReplayFast.packedGroup 6 0x17942e849b581be021c4e189b492d3037c070896913aa0f4c42f8023062218040de83f100162ecc05980eb00da241a4eac0e110be0c4401180bb01d61b3c0ce89d5011206da367c31101761b3a4eac6010622008c05d80eb05c21ca4483806d07e6024c2dc808181021bda4b4c0df12d2217a4e1c311017624440054969810e32724a1c59b0c45229e33b8cb5138625a2451c44507e11dde05d8a0c81bf037c42d460f8276123a06fc851106e037c046877681bf214c25b883701be21844518835010e2ecc0058d5b069a2a8c41f8335109e1c741698aff02c605d43ad832316e62ae4307467f95fe36da06fc0df10b50b365b987ed073e229c1d240df90a2037c16689dc8cfb02ec22b8bb3183e0c12166c2cd01bd06de17080bb08ae366c00581b70ac50bf61e285fd07d1037e06f884f10a60d5438e883705a62ccc57f82fd02c605d4043875b0cfe010c005895f0cfa1f0c0d082308beb327c41a40df81be17044ea885910a6129c29a85f5128620d24eac0bb13aa06ac6cd4565896e214a06fc85101be214c2b289dd909e0d544bdc08d12ab2cdc41a456581be214c166c837011a20d40b682cd193e219a2b1c7290df61bda06fc85101be03844bd884f0e3a0d545788aff10b21d742b2852f0ac62554236497b906e250c41a816d09ee27344bd883e928730ec4a1497b866e289c433456586aa1c743ae856515fd0e562fa883485fb0bf441b41b58d92218a070c0e110d106760a3819d0729038642d885111ca03840da8465094a238429a85f5106a2ecc188830703be26320dac85110b606d44bd886893ab0b846cd8ae7060925ee47284b79876219a0dac869106e25ec0da883510a612dc42c87071b7e26c24bdc97b136b216419c89b195e2213a4c5c27d1a3925ee25b848c921f01543d948e98e3a0b4c57f8b2116fe1ecc1aa805b073922ee5968bf4914f0a9457947ed82ba05ac3c047bb86be2f423dac53517f51ec62ad84a28f2b06940ee47858486070a3bbc835193e228c433470782da27322fac8cd10a5126632089a2891b214c0dac1b505fb20d40b68aff109e2a3c43382cd866e083e4e6883e836b30ec166886682032d843d840cb8e4a2fc2061c5a10f6901ce17280ca807f00fc039882f01861c1c43087010e1221a4424837f061e02ec18283090dde0b8c3b88bcd03e215543bb804a818700fc4178073036a219c0618187032a20d457d885a81871e5417e810110d201cc06188630d16083c49983a9046f111452a420f841e0eca061c0c310be06d424640c38f2a06d4433803f105e1b4411b803f105e0404434879500e6030c1c185f4841f25d42aa877281871e540da8867007e20bc06184a5096e12ec4298ca910b5030e080886905d61e5406183ff00e60bf41d9803f105e1e142d384810b82332c24c820f11751e5617e807302021e5443445f58b3217cc1e887ed15162a2424c876b13160ffa17ec073007e20bc18788490e1621641cb88e9106e040443481b510ce0bf442f8ced114d12662f983d107860fba061c72d01850bf6039803f105e0c3c424870b072e23a445d42eb8e56297211bc4a5096e12ec42989f110b504060da886700e600fc417870510920c3c38188590202213c05d8bb3060e07ac0058089010e214c53f8834836b00fc41787bb10921c2c4708073007e20bc17e87231906199c3dd88490e1617d40da846510b208dc49982eb016a0bce19f809285d700fc609882e846f17d43dd88490e162164039803f105e0bf43918c830cce0bcc42f83b312421dc419e88630aaa20fc4818b87106d06d642c872310a6342c37d84b7046e1a442cf876f0eda1bdc1bc897b016a126417581b5121d25ee25b891a8beb01cc1d385f4914f308443145f580e600fc41782fd0e46320c33382f3072e23a441b885f12422f52179c5f505fa01cc3918c83007e20bc3dd88490e16216417980b9009600744bd45f58f7621243858859007e20bc17980b50172229c039897b0bea240c498800a92f7212438588bb95ba2162179c7bb117600fc41782fd10921c2c42c82f310b625ec2528b7500e525ee3dd88a7007e20bc17e88490e1621640398723190603ac4bd83830fd925ee1d9877100ce155402548bb807e20bc4bd8852916f18f4016824a914f00fc41788490e162164039839711d22b723ddc07305fa00fc417830f0f750bf601f882f10d21c0c42c84bd00e600fc417870510920c3c38188590176229c17e86d2914f064443bca3d0da521c616586ca90330794644821c8fdb16642f989a71516007c142804a8f2b2164385884906fe00fc3ca882e8f770dfc3cac6d301661da23c2c37f01761b4a3b4cbb3001607ac18146d3861e1b3e5d983048ccf06440bf804a85fb304c51e4101817624ba039c03f00e620bc424870b10b212f417e803f105e01cc424870910c21c2c42c810110b60bcc43385490d9a199c34886971166161469a841b07fe143c5db8835116a214a333c2fd00e6212438488610e162164080885b0a921db43768a4e85e7152446f86910d2e22cc4458d348203040417945cf907e198432783fe8a0f196432583fe82ef1cb42a7876c820301cc424870b10b21c2443082fd0e460404372817710c61a2c633876d0a9e324c28385dd0d821b0c5e6806f0095141e03988490e1211e62fb886082ef040437d88530df2) (ReplayFast.packedGroup 6 0x20fc1688bc10fda1e643d087a50f72202c4ee8c4f03b61aa43af875b0e3622ec241853c83b720dc20b81db0382069442f894d0e361b8220bc6770912275a060c6a100022b040608a010ac20e7414b84168227044c41e4417909e044e54189c281831a840608001073a0e7c0ae805b1596213c38e82d30fea21840f283250eb6044c07981110ce21a943558c29118e105c1db885e95971a84000840695070e7c1ce805b15052b0635080c08da3112c36849f5851e27d255dc03f04311f2e37e87ca93fb0b846b246738c5619ca44fc709113d1ed625387b48da31b445ab4985807e2bda4bdc71112f5228e01f8cc090330c3440c40dd86220372070c70101c119ce38f8672913f17a45f947b58e061ed2408c6fd113d038e17180e28ffb00fc68b4795807e27f23a9c021114514061718d5a892f17c424b44af807e2612207c03f102106ce13e81b2880f2a6441b40c192260004057c33710d620fa018c011006102ae060804a80030d54489882f109e00044aa883712260d54427835b10920d344de8859015e02ac166c2ab022b05ac1d240af85c20c444f28861094a008c19b883f054233741d288a702b202cc07540ab86be0d741aa80ab0732112c4278b2d08da13bc08a88d51b7e18ac12540ab86aa213c1d282a11b7d00061aa884f12aa0d6c153835f06ba0b341d287a502d6000405780ab13ba101c03a8bf50a0211c4207811a80030a9c1d2816b059a00041af835d140215843a884af0896101c3a98bf5092a140444784710b8217ac2068d60880f112c1af835d054e0d54427835b074a05ac3cc88ed059a1ee43c484070bd61e5400181dd03fe003449f8dbe8f2b1ee43c4821b00321b843ca81fe880f0d7c1ae87970fe20a9c1ad8407040e00640018b4a880f0a9c3a885c10cee358455d84070d6d12be3fe84ae800320bc1ad82a706be0d7416683a50f4a05ac45d8ac101562774002800105ae2af459686e109de23542c68afc91771b5c45d4ac186ba0d7c1538355109e0d6c42483a502d61e7440382e1069a28042b08ac110b22ca405d8b230eb20c2c4308671039230e442f859915960802560c35f06ba1e5c3f8844b145a123c5968757111e2aee1538a010ac217ac5c04ab982ce034a489c91310cd12263af8c070db21c6c17b84890a79244e4318c63107e244c4b181c11aa92ace6318b52937f1c4445a83351069244e489886692f71c6438d88018dae2002489c86312261c445138b5f09da0e741cf8ad71859244e41b897b054e0d7c1ae8355140215844278a8f106a26fc3d98051066a244c41f4aab89fe18fc39c4a3b82be28ea54fc2a111852a5662781cf06b60e743ae875b054a04f45594491889612a42484a8993e20d741af8a2716ca323427f8c50950704cc3d94a738646068c0ed4a7189fe3632537c4310d6925ee153835d06be25ea530c6c90d96193434f470d8fd60182183c51b0e9d03760f28bb3060e339c06e870c94bb0f4c47545fb8bf62dbc00545698ad203ac0f188b291d7180c4754a5789da1cf2527c07d065928063a88465072e280251dc16f0f3128ce16c884e817f117c05f849c900320044b64a2984c621f2512cb1b11a9283613685cc94031a0442849f598c235aa4f8c7110eb60e7c5b98b6512c6289c0af87990822182427687fe92f71c441d2816f144e2d7c6158c508f770edc239468190a61eec056885b0d02317c43347bb815a20bc42d885302e62bfc42787bb09ee255619c88348f7702b4417885b10a612b40b987bb11320e944e8856f06b631ec29a87a5157a02c24a2cbd31ad2311a42ac6410e8117260e98bfc896f12dc51640ad815a21a225bc7dd079d037e1508aba815b216c42880df12f6214c05684b6891b0cd441f40ad90a6214406f835b091a032405684a7166e21544aa40ad86b602b41a08954815b0d6c05684f7106a0ce4427871d128a27c2056c5c9015a20fa42ac33913e91726253853506b6215462787b50ebe17244fbc5fb10c127d642789f18e3a0b441ad8bc1064a2b043ae8075099e2aaa4f1c3bb08dd259e1dd8472815b2af41ad8bc1073a2f4c14f828f12ce02b242ac53506b6215462787b50ebe172443049e18b420b9c2b1497b86b625ea070c67701c12156253885493bb112c22780ac93ab10ac51d489585d2225242ac8110f6a21543af483b866a20ea4e1c71d0eb919265b38648891b216c2468850936b058c6b6448d891a037c1ad895481bf037c424448d811a216c41b848d10a1001e00383ce936300040564777877616c22fac789077600621cacc5b0f31086638b8cc081bf037c434419d894e214a070c5cd0daa2c8a06fc85b01be219c2fa8867187627da06fc851136a037c070831103ca15a441a80b302da008c2fd8219043a0d346e140e181be03840ce86e90dce1bec37c89b1072a218442f858b062202ec3bb849d060a0c1c1e581550ab607240f1802300960fe4075806d13aa295a4d8c6fb0df2217c43083110dd226c41e98859180a218c011860311fd26c604389c292d3337443148a7993a217a0cec0e101be0c444b48023136a06741ca83d310c221644ee80b713620b84678804b1146229c43148a38c06228a4eec3111222238a1cac8590a6a214c2538394833b037c18889b50176038401180eb12d2169c48889dd033a01824eec3110176244419b81c493ab)) (q (ReplayFast.packedGroup 6 0x2be5f08488807310ec330803880b7142c6e04027905e00fc3a88397015a009c02d8517011205ac011800b015e218c473818101ce079a057c16b03ea04cc424835b00b600fc3a88397105e02b42b080af109e2bfc54981db022502be02d813310920d6c057416b82662124013803f0ea20e5c41780ad00b6145c260883702d6217c40e86ed17be2d24431416b905e009c01f8751072e02b402d851709821bec41b813310920d6c39a8bdf10c6110447386a502b221842fb87f5073504ce4178027007e1d441cb80ad00b6130404481330622008c00581b703ce218c0b581bd10bd079e30182b7126105ae4178023004e00fc3a88397015a1304044800b062206dc0dd883f02d6337443085fb184a1da20dbc181190105ae4178027007e1d441cb80ad0a2e1304044800b03be2ecc18881b7037620fc66e886113c233c467389fd08b222cc2218ca0826720bc013803f0ea20e5c056805b0a2e130437d8089106e2ecc0058133103a167404681bf0dda20fc551834d070e0d0a099c133004e00fc3a88397105e02b402d851702d6218c4c388e682d7101c099c355109e009c01f8751072e20bc056805b0a2e04cc43188e7066e05641074133869a20dc013803f0ea20e5c41780ad09820a9c044800b0a0220dc42f85ed0d421d444308d5f0c0a162c4f386b713aa16c206ec76910c1016e01f8751072e20bc056856110ce1c4406e884906b6289c02d840f0eb60e7c4b1816b02ba30bc282826f16d503764338027007e1d441cb882f015a04cc01180dd078a180468f8ab310c5037641783110046219c01f8751072e02b401384c110be086c47581e70cfa03741e941e78c0620bc01f8751072e02b401384c1070a079a10dc2d510cd079e4178311007e1d441cb80ad05c2079c4f2886319762182099c027105e24ac41b88670e2220bc01f8751072e02b401384c1021e258c39e8c2f08221394099885f04361bf440e834d06aa022437886f50dda213c0058387835606b44cd830a826700fc6468b73070e30d446a8a1702660e7a1c3c2a502290e161888387070a0adc459804b003a286c07542d59aaa258a10dc711007e258c39e8c2f0eb610443048a991546191a0d2c5f1025f030c0054027804e219c32488530002218c01f8751072e20bc056865713661be426285fd088216fc36586c1076a09ec33888b3126a1614272852f193211c202dc03f11a60e7c207805b04c604ba013c82f007e1d441cb80ad10a6192426285611016212401388370622008c0de800b016615a2013c027007e1d441cb882f015a15844298a8f11d220d438d884e804f00fc3a88397105e02b42b0885310162124000886317660d341aa884f03ce20dc0138a8f144e13b427f81a5137e20fa0f3c4c50622008c4de89e514b9009e1aa884f06ba0d7c1a6803f0ea20e5c41780ad0ac2214c40588490002218c5d98837151e289c41a84e503121efc01380bb010e152c185800b066a079c025804d0f66083a013c85310b2112c01f8751072e20bc0568a8f106a1584474884f0c92169c51384ed09fe009c630848c804f258c1ae8711000200fc3f487ef186a191c3e282a50dc20b5410d8027127d06964b1860b07ee1f0c4748aa316e60a644e6835f186a243c02881ff034a24fa405c711007e0d6c45a840f0eba1d6c1378a828e372a8c246464990a60004431803f0ea20e5c41780ad0c92218438d88370bf2212c262844110161b043648c93056e14340c089349097214c00088630c921c6c41b885f105e219c45d884b109122ee06e886090971c44000803f06b6289c27684ff081e1d6c4698c8d04c61f9a38dc64910c2214c0008863007e1d441cb882f015a1c6c43384c5088217dc40586c11926197c286883f126a05644e6480b8d0e1a34459888b0b0d1fd614582990fdb1b2c3dcc65f107d1c6e42f8853007e1d441cb882f015a1584547883511d2246436c464990be214c0008863007e1d441cb882f015a17042c586490e36008c301844117720ed42d9862517d20fec1e4471b807e0e5c26280ac8c9320dc3248be110911926417803f0ea20e5c0568853106e13142f4858b0b820004431871b10ce1ddc54b85b1076a0edc3dc8937105e02ec41a800110ce1fb41218337109e0d5438e82d3064a0c8c079860d0c911fb641a8397107e0d0c14c82e1040e08040e481d106160d341cd816b1af61fb23dcc03f0ea20e5c41780ad10a60004431844110b20f4c22583eb0026081c14c883f1aee1eb638e88a28e3700fc4298751072e20bc0568561151e2e9441a88e90db334bc41f46ab878e11fa352c5e90b1622c442586a50a2e213c63e871d0892228a352c84b0e52145c4428c7d0cba193422c83fe899f1cc419644898e220d6c01f8bdf191a2a5425742978a1e0ffa000c03f09120a5c000884f15fe1c7406f82d302ce057c4af832515261d6c3ae84cf147619d43d64489852e0d54427448383ca0c2a14bc48312aa0a5a03ac13500ea34fa241c00108ca032420bc10f0129083e1078836837306e42d242978d4200fc4894001807e0002060c83107d5000656080c11402158435080010226244a097c12f0f65044e41a886b06820e7414b8112825f04bc56b86d905ed076e3f687b90fea0b6438e8a7315350306350800110d60e741cf8a9902ba0a5c15580c11402158435080011092) (ReplayFast.packedGroup 6 0x8403840df80ae21f2057c3111481009e17a82f703b2075c4f7400181c621241ad800108ca02bc39a802701be277c6ce40df81c621241ad80270912038c424835b004e037c08bc9df1069038e05780e3107e009c1a08337106a2c3c42740e384860e5c01380c9015e000407180cf10b605cc08b89af1b6a1d3467b820e822f009c1cb80c9015e000407180cf10b605cc42c8af1109e0ce441a8a9f1186277c14f828f06be1e5c08b40cf878a1bec28b80cf097e101c40e86f508b6116464a8cf90636002c0d58aee81c70494071883510b6009c0b98d83015d04960578735000211940718d9d106a037e00080af06720d04427883f01be218c09288e6822f1fc41aa40e381c6216c013816715fe213c0b586a1000202bc0648751066e20fc1d289df053e0a3c1af87970fe2045c0978355895614d42b98405086504be17087290df6119442c8d0b025e36642d24117804e059c1d2829f051e277c1af879911de273457f8001094a12d46228c8b01a62164456809d0056045a0b5c0af004e218c54f8dbe825f1194685856281c7043c42f80af00021bec1cb8517097e038c0978863110a1894649865f08b211fc1da8bb3068616cc2c48562825f02bc0138167153e19fa089c021106d038e25f85170df61bb44bb893a800302bc01388530002218c07186570bfa044c424835b0e0a2804220816b0d9620d41458d328227214c000886301c602bc0898835025e05ae32b86f91366147c515893b1691044e4298113025f00fc500411390a6009c0b3810f0002218c07185fd015e195c37c8397088226cc36586c114560a2c12c8bb306861ca45a484e50a1a0e6c08c83ff069a03b466940e390a6000443180af004e038c424835b0e0a28042208113106a147c1a0883f1aa2216425c85870afa05642a1839b19260d52089c00110c621243828a01088202bc1ad802710be03241cb810f02ce0c5c168839b02260a2c17a81c9025e20fc32f86cb0d8e180c2fb8671106e227c430412f888203241cb889306aa20dc6498a1f0a1a249a089c4a509722ae4051885881c7214c0008863015e009c3a883970226038c01f86810ac2110409788350a3e0d042c3857d107e05642978893073620dc14583550c06324c36485430ce221643b184a912f504be0138853007e0e5c3a880af0d020004431844101c6044c176885f02ce0e6c145816b10b204bc430858b070a31140688097099e20fc32f86cb0bca180c63b85b1106e11a415280750231133e220835519261974326854315590e162c5828b007e004c1c2883f0cbe1b2c36385e50c0619c42e681f7106d0e164498355106e18943018a2282d7009c254816a86ab0a2c14c86cb0c0620da071c027015e214c000886302260d341aa884f007e0e5c3a886810672038c41a435d87960faa071c33708820b8439480c9072e043c0b388c3041e0a2c30186cb19261934286857d0bf6161c493854309c2151c1e980e3008e27fa0b5c44b004e11bc1dd846d165a02bc0b38c45157213bc1cd809d01422ddc3d6884f1b7e015c449828f1159044e252885310be000443180af004e1d441cb803f0d02158425c88590896044c4ef88350a3e25ec1cf875d02b214bc59d4113815e009c1aa835f06ba213c19b883f12aa059c4e688c3188a0a7c4f188ac815f009c057885b02e60e7c1c2811306aa213c2678835066a20fc0b5823b106d133e0578867193e216a0b5c027015e35bc42d4113804e02bc42d817310be0e7c4338919107e02bc42d8355193e34bc41a40af870a02bc013811302d620fc0df89df1a09044e057816b022620fc0e08836880f12fc378859b00b62072089c385097e02bc0b5883f022620d41e28867004e258c513862509ca2e6440e8b8b10c508ee0de808a82d70e1405783c510ce12fc5138c6312c61394431862517162072057c867004e217c48c883f02d621241ad89df015e307441a8335109e0e7c1ce8b25189e05bc514416b82d6009c42f8867123220fc01f8385097e30744ef8863106a110428c8335109e2bfc0ac8b850afd05ae013885f10ce246441f8385097e0d341aa835f06ba213c19a883502d6230c41b8027123220fc60e8863057a180c220884f05c200fc38880c90ea20e5c43e804d144e258c27286250d8a19c43ac852f0afe06640a281430092120c34f823b099d05ae42f816b004d0e16433867d10a60e14355883716a6009c3888a57080d1ade1cf839d02be27d2355c027007e27c21c2c385106e2d4c01386ab02de0a7c1d246ab86ba0d7c38887a114ae0b544b14385951e20d41c28113107d0e160138a2709fe13b44e6816f07091a9662f885a8cfb217c4298867004e246441f803f15120004547883502260cd44278aff05a6057c0b7839d10fa09844af412f87a22e742fb812e8c9311fc1e0c3c107fd1886029811c8b4b0ce4047800905d201f403d86f7093a16941fe86210ab60554196411781f2045a304cadf07dd17ee2208753124d05ae4b18c8d0c7e05aa2b4c8571aa2211a280c6ed0e4a1c9c35544899132216a208c4a3118a138a203c711073e0e740af816f051e1e8416a873a870f13a416a438586ba0d7c63088d485ab191431887ee843719642df41e78e661bda0edc397069504ce0518132836f1984365416b91860a946178c3482671b7c4f6411386aa34ba073c10f011d))) (q (q (ReplayFast.packedGroup 6 0x1b7e00089c9000a0e5c33e80ff8672248c202864d07fe05dc22e854f09c61a3c3b880ff072515a64e4851f06721d6c2b4851f12460ce4202864d0dbe0ffc0be854519560e4c34788de8eb7251c2a48b3d028e237c14383928e6f0b4416988408cfb19f442c46df8a3e248c202864d07fe151445c88de84e7088c13941338e1604ca366c147072500e601c88668d6f00141cf43e380420fb201cc6a50072084e002839f04260e7201cc005073e056433f88590952291c27284ed09fe00141cf8159167615142208587073a0a2c41a86b7107e294c1ff80390cc20f8c365467f8882152461e421382be084c431414d8c1605340028849095e027c33f460b86b6216a0a6c835000a0e5c424867d095e216404b85490972294424e8a7b0dda1474305814c8cff212443181850cfd19f66a888488c171524397882b14f2264a2d5c3890605169632c85fd0d8105362a4814c8b2b0a2c36f82990d8e0ffc327883e8a1310ec33087be85af180c440414d93261a24143839310f6053416b83ff080f117466c4385895a216a1adc00511310b5e28e8b44842729c40978c2c800b001409540fd8a36026e3348922806b24943318c6e800b026c0b9816f02ce056400284a9007e112c07e8001080e272401a834d08ca032441a885b0a3e32ac3b8852f0672213c18f835105a628ec3d0846d0ff21d8447c8b2d169e0ed428486e1099a162419381a7175e278c42f86f9192a33e2106c3050616084c18d409b800a12a401f844b01fa034c06c809b109e0d4416983a5178e11b402b8baf0f422cb45a786e10b2a069c46a84cd064d026e00284a901a6025c1af8849080e0d341cb80c912820dc418d8213041a0ce419b8835107e026c4e38862813700044e487710ede14bc21988cd104e216c2708681192621ba002c001080e27241a68385069a101c00089c9013600140b9885a813712b42d28858800b21642d5809b000906de6e487710a9e1dbc34483ff087e324c06480d3012e2ecc2934005807e101c1a6800106b6034c06c83a504ca015c00287a11a7e266443182d7089e2af44908ac510c21c7c5be400581b2034c1ad803f0c160b4c1d289c700ae1e643d08d3f036e2d3c4768005089e08c430886e08c1700043f18998813716ac203834f06ae0d64069809b163603641d2884f00ae1e6447780f902d625522d5c34d0002101c4e485a5928e216a293c30506160c6c109820d0d9506de0b98001054e06da203c03510cd101632e852712450b0e65583ff0cba146c491425f889a11b2107c1cd158506de3ce8807163603642a08573115a003c23786d70db632c20b5c4f7023100d601a812b800221a2091c15f02de2fb201ac0350d49018621f82c3036d00d61a680350e5e213c1a883530cfe1c3c397884f0e761cf427f803f116a018422588f91982182c2d5812f11aa191c0b789f507490186395872d10c6216441a875b07fd00d601f8061089612a407e8a470a0613b401a88350cfa09941a8884f066a20fc31d84ce82070b84241831b128103f609f860e80c30d342b0803502d60e5c0648859080a03f441b831b16da040c2e08859199607ac0304103872e032418d8549006a05ac25c80bf080e040c1fe86950c3e048c33f812b06a604c4427820f104e0cd408541038d4205ac1a683ff0d32132412f828506060b8442783530cf903f61a68561080a21642a4803502d612e405f810307fa1a5430f81230cfe04ac1a9884f104e03f4085412382d609941a8884f104e03f4461883481fb047c07e812314ea012a081c549006a12e40b58aeb017e101c3508735072e0ffc34c84c904be0a0433e8353109e209c0818cd10695101e01a86a102d60fe41fd84350d32097c0248281080e0d4c42788270216048c08f857e880f100401a816b05da169441a8167080d169620082ed0a3a15fc0ac840797fe00044cc8717074a295c616435b8262358a01ac86302d60d341c284a9148e140c3b786890d161a3c3b8854d128e32ac1cb80c907fe17ec41a868110f610ec01a80e306360c1418482e303e105ae0b5834f109105ae352816b109e1cbc1ad87150e261b5c3668561069a1f144a38771108614bc2548a3514e2183c39b85a50fca30b43f884068f8b0d5c1ac8a710b4b1c5438985a511a90d6e0b5884f06b622d4419873b0c7620ea2d2c16f17fd0d6e1ab8359185629c4097873b11aa31745ac416b909e1cbc1ad87130e2a05ac1a6876f19561a2442485a5069a0d5c1ac87c511a9169620083fe86bf12a45f2435b86b60d5c424435b909e1cbc1a6835b09520e121adc84f0e5e0d340b589470ee21dbc297868b108a0d6c1ac813b0ec20d7a1adc84f0e5e05ac1a688b50e7a1cec27286250ede1a246558681088e0ffc026883506b600d42d2885e82d70d3442389471a6205ac42b47c5809a1a023dfc54d0eca1da653b86c68eb71524355c43b0a3a1aaa38dc2ff107d1b7e14582990d8e198441f46ab8ee6160c347887a8d3f21ec28e88968d031dc43b7854d1b8d19fe097867d985629c446a8c2d16b117ee0648aec8b4b0f0c21440e3856e038a089c28b0532044c038456389c22362267c26b049110ce30f8bc2880f01041388a6e880b216c5348858870b251c42c435f928e210a1adc12f191a23541aac4ff0c7e1d020b5c52f101104be38a8a56824b0b74112895e81c7) (ReplayFast.packedGroup 6 0x1c2c68b414d884a19b2091c097095d016e2a48a7d16f6016a089c0cf03b50416082800a81ff075c3bd40cf81fe001441b8853107e048c37d8525019e189449140cf800a214c067885f02de216c0b985250df61c8c64d88630e9e324c22c814d056e08441a6838f146e05dc089839a82ef1c8c42f860312e60084222886107a6162c58183ec82271c8c29286fb0e9e324c0bb854f0d7a044c3e8421199261c8c3b7877112421a3c35e86bb0a9e21841e9804b0b1616cc1da83e282df001442985250e462214312816f10c60a8444488610422056425f893d176e37141ff838f05d50846002885307360d343b78cab05d61a5c10883fe82df1c8c21e8c930c9a011c2a28296819f00144298525072e032411b8863019e1d6a091c83f10ce05bc42f864102461c3c39d412381fe20fc433816f10be190400282ed0ea2048c0b9887f15ea0e7c39d8c610e820a7c14789990daa1c5427c813b0b661fa43eb83bd001e0342091c397068a219c18e883f0c82001442982ed0ea208b412483a502460e72116c38910b620fc150876f10c61a3c203821190f624f20b7c211106d03fe0b7883f045a216c00288530df6043c39a8d9d10921c8c1cb8c9b10c60ce407f884f13f6216211bc723169108b64248339109e00140a887fc842713944d7416f82de05cc41f884910ce2bd41cf829f0f8d05be41b816f02b20014429885b107e08b4431886b069a084c66e886105d632ac49e83fe845b0564002885310b61464473421390be0846002823b10a508362c58b0282df20dc41f816f138e1294002885b10a6146443184410c06256c6e2416f9092001442d80d302a3214c04b80a310b2342c25988f6829b154c632410383c60e3c185408387121dc43b785630d32020c0814121841a0182071c45d0a9e1272002c001000a21a201cc4df0abd0016002848902a22164254844b0242218c0718005007219f40fb803f0ac205341c48a37109e0134169846d13c62cb40b786e1064a163c2c684cd110e02740788b350ec105be0028b4f080a1e340b380d907360a9c00d414d8dc61ba41cb80c90ee215340a688610bf60c14241831a829b2164254844b007e162c2f3814c8243001401c815101c619f437186e908ca0324433816f10b6131c090884f071224841e98210824305bc42d815110b2038c4338d2b106a0d040904211872e03243b8876f0d1e1a244e88097041a0c14185831b04221d4c1f8804b086e154c1ff416f81c6219c0b7868b11be1514649889a82df15840a888590952112c0718005007219f40fb803f0dc60f4c430858b02de20dc2f4814d0712213c45189df0809053637187710ede14bc338814c82df10f422380210c06365447c414d8dd20532071c21301c61a920a6c48f160a1732071c735007e054401c86e30dd20014232867d10b21bfc21e844b0952169c0268047088e05bc1c4884f0e2e0b4c10c846d09ca13b428184ff106a0534191846f031a14bc2a2876b01c6123c5fd88370142165411b81a70c221e7c11642378b221fa43eb85c316b905be21e8447008a0e5c0648cab0ede1a241ff85fb0cb2149a0a8c0050912054401c816f0a921adc2a481f7007e1b9c43388df10c62184338858b0bce172c1e58b1283ef2a9443341b78096252465e416f8072054413086e3000a216c0b981f71b9205bc1cd828b046d05be01c86e3000a05444338261070a216c0fb8dc9009a1be442f81730dce0e5c430858b088a03644e881b70736025c1c4828b06b6128c1ef816f0c4a1d1c64987f505a616cc27183bb01da006c192878d169d0d6e2a78c9310f107de0b98005072e03244248317179e004c207839b039207dc14588370c060872130c54916f6219c4458a7c82a3084c35280390dc615244c989470d1e0d6c04b8151000a05340b38503095e012c424804d0712213c38b82d3064a0c8c08e8b9707361cfc07982610c1a105446a435b8dce0d6a0a6c03916f61b8c41a814d087a0a5e43d869f052e225a35bc6e70ea919fe22289b88947127425183df07b61b2a083c923192605dc22e854f0d1e138c3b8832b12c2041c1c9460b9212019410e44b9809628dc34b876e887b28dc3404427946a2162203cbab071225921f3c11d082a1cfa183c64d10590b0e4a3854911be0a1c16183070a922dec4a383ff0a1a117419584e2860f1974183435b8972127216bcca310b100e601c81670d6d0b0e1c981470cfd038e59d85450a9a012c15b844705ae180c071868910de109c1ff40398072182a090c38505a6001441f885b10b205cc5e789d11636112c1cd8057013a028459687ae8227047c090811282df0d6c4264039906a0f9c01c851f06720d0449182c30dbe0b4c2b0800113921cd4002883f05420e6c0ac815f02de101c42c844b095228d4596840506460c941148223099a2352203c51f0ac21cd44a38549146e237c2c085830c2a129421e83ff080a232c20346df800a21ac41e42c380720f9c1618862880b1c7c39088008587147c491864d080a0ffc1618a370a8a063444b43e780720f9c41a86df068220fc3adcc9b10b51b7e00089c9000a0e5c28f83390eb619f22b4c4f30f750f9e0008039139200141cb88350ad20e1443184050dbe139428983390e9a11b4224867d072e0ffc3448b7b0ede15541c982790d8e1b0c1ee83e7109e127c42480970ff9)) (q (ReplayFast.packedGroup 6 0x175c43045998d2621822cac5a110c107960f288608ae3175443045278bf22182292c5f310c1148e2e088a483e317040f845098b821a620f9c5c103e5137e2f188608997178443044b78bba2182251c5df10c1124e2ed8860891f1a2c43044898b821a72241c59f10c111462cc886087a717041e9443f8b82181221ec5f110c1108e32586c084bf13b412f42138426245a203c5031141101601180bb070e243433343df8ca233da1cac35306a20e5448b4387897a28c21c2c445008e180c3648cb70cfd0dc61148248864f0b4c193435b8dfa23ec68885be868f17f44a843418c762a8219cc29d165d0b6e38e88d684eb26dc3c0877b01e20b6a126c09f02b6034a11fc24d04ea08fa19bc73d070e1cea003c48f09160274003433582d20362161c5f70d0e1b0a15ec09d096d0aae21183c885530a7412540b588be02d424f429789fa28ba13fc71d064a257c07780f1154d0456197884e81bf30ac6178d8911aa30b408a40db81b6037a130c72b1751095e0e4840e847719e40e885d2840b0aa410242378e3a1f22116c76f04fe188a10dc24f065908660338047088a339210ac2a9052a2352108c7d70fe5082e22286c883831cc437b41b98a6a124a0dbc131121d04e61b4832502721d720d3cc610e8213e43f4419b985e0e741cf815d1859064e01b882e82ef00242d083d119bd059e194827f0479057e02b8202828b0fe41fe866e827b123c24580a9111d048614e8c38822f1d643af826517e9044e2dc86f6820f04f425740ad8326199c05640d180260342081cd450d0503f61ab828f0739037e0a28c08819f13f43a0409b85d2293a041c2e51501016e33484ca806f033c01b8341106a277c0678107006e0014429808310b60d0441a81670e461bec1a687710a5e026c42c84ab00b619545f3892280b7033c0028853020e00dc041885b106e0d3404d885909561c8c3b8852f066e213c1a9835100b6218c1a0883502ce1bec6da89230c4a199442f83a501b20aac456800f0ae61abc2da409b8e461dc43b786fb08ae153c04d861b1b41026e37d8db501360ffa041c723066e0d0437d80fd110a19541ff854519561f4403e896080b7001442986fb0cbe0af44918db50d12180c3614037820e20dc067886700b6218c01b808302ce057c41a8335109e0b4c38b8917064a0e746c9873a8107033c41b810700b60e7c01bc03702ce20d419a884f10ce218c38b89e9022d00de43388630486037c42c80370e5e048201bc0df10b20d34433886304861dc42978177106a020c42d8113006d020e27e84ab0add00de064884f01060d343b7800510a60e5c01b861f104e32bc4a0820b06e1020e170823519ae040a01bc7710a9a012c65580c907fe020c01b882704ae205a0bbc0df10b2219c4318243066a0486427811386a20d4c1698717007e245c1d282ab008630ac39d87c318ba11442668219064e069c11840df90ce218c0028853022620d4090870f0e5e1cb4395884f06a6245c27280de82430d343b889470a5e216c27e83a50ae21ab43a04113800a214c433886302261c3c397872d0e56213c1ff83530a46037e06f885b102227a442f4113869a218c4a3885b066a213c1a980df922e36441d2405b80b6277c089405b90ce0014067811302ce1a84429824300b61b8c376872f0e5a1cac42783ff122e037c27281b880b70d340648005019e20dc083811302ce016c42c877102ee14bc427812110b612ac613412185c21dc41cb80c9087a153420384470cc217ec293405b821e0af41cb805b10b6066c27e8917073e213c1a6872f05c21dbc3b88dc90d12153c1ff8037087e018410a80708227033c41b8107000a214c1cb80c9106a044c090885b02e606dc1cf4121857a0484396872b07fe1984284843b0d8e1d9c35541218a320af4090843d031a111c44b8a530ed6151452c83fe824332ac3b78771087a1a242a6808b07fe2bb41718120836f20d40678335109e1a840028853048606dc37186ed0e5a1cac1ff85230372037e1a98351074a037c06c41b9894a25da0dbc0cf020e20d419a884f022621640bbc35306a21a840678243074a21f40268057087a0364255885a8227001402d885b02e60e7c002885302261b8c396872b068e0ffa089c0cf020e0cd4427835306a2001402d885b02e61a841218dc9009a21f41d24107819e044c08341178382217a089c849066e213c1a78341022d041e424810710b2044c0db8167106a05dc6a841b790ce218c1cf835902ee20d41d28c2f18ba361c61641139092041c1cb80c9062e0b4441b885901461c2c4f682f9069a0d3c0e4884f143e1cbc340885b0956273a083c8671092041c42d8113123a218a0bbc0cf069e34ba089c10710b605cc57a839f0f8e0d3c698804d109e155439781b6820f001442984b30a9234c41cf89df02b2310441a40cf820e033c0898835107e0014429839702ee1bec3918751111a0d0c3b8876f12421a246da892317ae324c22c84e11baa06e441341db878e086a0bbca9f10c505be09b89f882a3106c522405b80b6214a083c8370226033c41f8835153e20d4424800510a60e5c43181510c06041c68a8858820f1bec39181070a2236d4649868916f61b0c2aa82b682a3218c00288530df62124391839710b6054444285170586324c42c84590a8a138c0b7884f06561dcc35e8d9682df) (ReplayFast.packedGroup 6 0x180c1638a448837160420d85849237146c3a7491381e203cc443490f86a62f4247bc1530b0123ae611857c91d3060c0cb804a91cf09fc5a448df88820fc246bc60311151cc64d085b28c9711442d0864b0e62188c35281c310e907a60f488c1898a02ec2ee83d1094207b4460489788a21bf41e288968cc302ec187819501d62ecc2bfc01f147a27120f4c479098a110432f83d107d2177433083f1078607a41ff8831148606042bf48b38882216a1e4c44108f2308c1e8885b07d2161c51f83c890b7065c0c1885a912f28ac4bf83ff0f7f1164285881c8937115c1e8849b08f222ca3d8c16111a9108e2d084228e53115c44b45d394b60ef20bcc03f05a62d3440789ed06be31641b0805502f110e64e0818a878f0004428427f8072214400089c88073235c3a189c90e4e1c9439486f907fe213c01c8849172217ca01cc7250e4e0ffc3a186f90be60f1c19f883510a61c9439388d703ea0ffc3a2874313921c8c37c827f061e00fc37686eb078628ac2df88630bca19dc01c81c90f7e174c024837b04ee0f2c3d883b310b234ac0ca4039861e1bbc67389a90606216401c8a3d075634ac21c858284ff0f1c394884f067e20d419e883f0e4a1c9c46b81f507fe1d143a189c90dde1bac37c8735105e09fc1d7831e84ff0b4c1e18a2b0b7e218c2f2829d1a262cbc10381c9039a005c181834d04fd236621d858691af235c41b41c38012070a46bc93b0e861bac37c83c319f1192669b80b301b914060248a9c878f1c9439383c711ae1c9439386f907fe148428087250e4e272438786ed0a4a17f432484b510c6312c42c48d78e4e1c943758b41031515fe2a3857e91a3137446848d38306012a466c443032e1612465c9970af90fa61e88c2307d1231e22083e8918b117c00548c1897a152c025883108860fc245cc5150b0d22ce22084bf0a860f4432f83c107d122964ba8a449147135426e847e9143111c499489b8a4a11444a8489787a2126a449c58100da15f2447c54916f52236220857c91171104365487b8afa161c0a4819710b7012c4ba85d70d911c0e26281950b0d009e3848026827b1c2c09e41398e3a04e20edc3f903b5192625f8648847717ac11d41b98e0606e22bac6030ae920ae25e882a85b71c1416d45a5886e16922b0c4bf10f502b602380ac898f1584263452b8ac214aa294c5610a51156e2b0855a8ab315842ac455d8ac215722abc5610aad16162c2885a8aff15fc42d45838b06216a2c0c58110b515f62be885a8b0f161c42d4197832e216a0bec17d10b506060c0885a8307060c42d45438a86216a287c50f10b51436286885a8a17142c42d4195832a216a259c4b310b512ee25d885a898b131442d4447888e216a221c44310b51106220885a8af715ec42d45798af2216a2a5c54b10b515362a6885a8a8f151c42d45458a8a216a2a4c54910b510ee21d885a8a2b145442d451d8a3a216a28dc51b10b510d621a885a8a33146442d41898312216a0c6c18d10b5147e28f885a8aef15dc42d44c18982216a28bc51710b5063e0c7885a897f12fc42d48858b422642440c65112a1206637c881890f71bb439287270c9121e61e884a290df27dc1e888fe8aeb0b1c420456f87a2290a02fc5750ade017c2984861886e1b7a3eccb210fb2037a3bbc58b0bd21dda218c0b31281100e14281f28423100c1de821108611a2e4ba868a90af004c0ff46b793ee008c35b484d8dde34da425c2e10b55211e0f2830d143e28f467f4845883e106c1f94843837a238a420c313142920f621e84510ecd20ee247876e9067114437b482d8a061d02415c3d10169209e247876c8bb712d42ed48198cc617ca40bc45710230f44605480b8796172a324c6fb1b6a1922400c5fd11f6254230dc3c50c351fe639284830b42188a35dc6bb08b632723fbc12504fd1fd62ca82e30ded1fce37d87271a451f661a9815d073d0e4e3b7876d0d861f640aa894904f228dc1c94791803200bc3c887868fe324cc3b84123869a048a202c313080908de01f82368fdf22c43e5c3651af11dde3bb87c983a60b4401f82f9116204ec4cf820304ca015c6b947c588ae1bda3dfc1ab03e1126e25a849a8f63276405d84bb0f610f8e301844507c51eee62b849e8f5f1a3c1c087728f1b140c4b745c1853a26721c2c5c1070908662e0821885870b0c430417782ee21823b3cd0d10c112e625c8860860f0c1c4304035806a21823aec98f10c11d6e2e08a60834b0694430475599d621823a9cadb10c11d1e4ed88608e43329c43040cb81962182175c2eb10c11bfe49488608dbf36ac43046bb8f962182061c0c310c11ade40c886085e30bc443046ad8b82262a355c97110c1125e24b88608d4b34b4430469f929e218234ec8c110c11a664b588608d2f3244430469399062182348c5c117d11a3662688608d1725cc430468795162182340cae110c119e663788608cdf30444304661962e218232fcc6d10c1187e63588608c3731c4430460d98ce2182302caf910c117ee5d188608bf3262443045f7973a21822f9c7f710c117c65b888608bc72dbc43045e194aa21822efca1910c1067e0cf88608bbb269c43045db923621820f4c1e910c107b60f688608bb3176443041e183c221820f5c1eb10c10f461e888608baf1a3443045d58d2e21822dcc69110c1168634388608b3f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc2235c4a708d526fe6958852935320d44c1c853129334ac42c445589ae09fc1998455035e310a1f4c44108f20fa24a0c33b107d09f6510823d04fa12da299c53317dd05d60b181750f3124b61388a0c8727183424786c312ea0e4a036c06d1091049638e8325024a244a0c6c17d0319249623e874e92230cfc42848f380d2212246fc8ad06d6009a469c52f01c1231e48188409177145423f44e189c2053c2ac48b3878a149437f48a991d216042c3854d1291229e28b88b3132521ce2288c36906712fc46347bf897e1efa09ec53102791fae43981d906ae355a3e7c35905ed0ca6344862306521dba173c59d05ce1bda3e5c7130e2a1fa23d7c27f08a91e563338831070d1d6e1718a6c8e1b1ebc47485828d9f14843a7460b8b2e1b82302c72f107516de0f5859508f221e22d5c52f0a6a145c271c4bf111907864fb81e0845f131411744558df220ca0e0c483038110c60e98794870b1f2c25742ad81461e520f2c44b0952028c3ca81c91426128a0efc155137d06c6288898282f7112c25385350c0901de03b80a308a9050e0158029017b0b643fb40af99ae2502034c83700d20794057817b017a0114576830d028502f641b81e5017a077c0f1830d055905ee186837f0e19050e5d98b62815f20dc03481b1015e079405e817b105e10c40a185ff02f6214c1e28385147a008422283e309130fcc25a83d2870b077c186800b02f6214c1e281e30e1a0f4c1f18cb28287214c0f181c9061a217c24488670df60cfc19e8333106a20fc4278ac30c06138c1c2875b06220ecc025843702d205240a1893b0fa2324c1ff874f0c0e139408e8119074300ac1d0448983c60c342718311091220d464f886889130cc419d884f198620fa218c83700d206c405781e5017a10c4433833d03c610c4433848910c605ec42981df066626cc41f81df03c608f466e885f04fe05ec42986fb03be16ac3a789431b6916ae13f86fb176216dc37b443190c621a438884310ad70cbc29fcb9f107d10c6427886910c6307442f89a516a505ee21888670a7e218c0bd8869068b2a3c41a833b068a20fa0bdc53f0862219c41781e306fe0c3451c83b30a5e05640bd88e9106a12b4454453f88ca078c186853f152205ec04a453f8862219c41781e318be0c3447483b309c7249451e443188ca0cfc04a43118622234c1d943a1805a244a1a2c63b06620d0e43f884e817b20dc0f281b1017a23ca188c197076502f61868a3d143e0dcc42780bd10c5082625f8586817b0d341bf8ae310d102be034882f015e20dc10480bc85e3052c27140bd906e06c448182bb107e0b1c431830d017a337445342ad9966002a0f2c069015e20ba0d8c069105e06c4057c0af10a106c641b830d03ca27dc67f830d06fa28f44818a1c80db20dc4318069105e01b4057c001006e21a2036c84710a101a641b806910c622ec1568837010e21440348863000221a4036848106220f4c05780230362011429f41b18c062712089c603022502be2ff808710a200044348bb3125a01140574069906e10c45d982ad106e021c0348009131a0d0a034c837055a002c41f8c9d10be337404383450362021c428800110d2077c0368481125a3274178867106221fac2dc876b13ee128c1e5860b00d2244404b834d107e217c31b803f05420d0c3e785830d6a0e842b58be288632ecc0438851000221a418884311a0216aa156c8370d9e021c428806d131a20d44de8d2b05591b3e0048cd08b7715142868582860311e43b3422f86020a0c0258831045d0ab6156800110d214fe5d9892c855b131418889d1016633420dacb2d16321ffc29f41138046131446f40e581e603bc46a40af87c6111415b85ba80db216425e831110b202ec488806d016a002a036c859062202ec488800b149a02bc5d980e508be26a40f2890700da07243678909139e000443482ad0ed6044c42f89d50bca179c0da49d58b1600fc5dd40af90b202ec05749d1803a08be11780ea8d9f1b3c42c49cf810e2142089c60107e616f408941c5848607124e2c2b7120116ee2dd86ca8d6f111c2c3440586fa321a0ddc71d174d021e2028087193a217c35b81bb131910160438093010e327442f86b708ca26f40ddc1ab037615d44b4883e810f101442c8311011202cc429890d0cce270c0438d2b1069270e01184c501d526fe26a8558937b238c42949b9845e060402549b388b6002a1a5c24306952526221804a8d9b1db43b88a3712920a1c36649a7845e110c2c249a18886161a14fc29f051e1e020f0c59503c221e24cdc8790d56072404b8794932f11042c14993897e263e220858693170fe421d858302aa157a02ac05511592626220898790b6160a4bdc4410d8125de261881c880724c420149738452088c46a4971832a0eca342c6850d6525ae25684f512d525b625684f50c6625ae4b68b9a840b005c102496593de03524b0c441031213142c3495b8c0611041f9494f870e02ec0568906928f1bec28b874e82bf040c0af899e897312e402586ef03da0c0a108c5b504221ae249ec76f088e28da49bc68916f615343b4493584860d0a0c6c18d0095067e0e48097033d10662df84190d810b5616a8d3a817b0df405e83088d271514413468b8d261a2a494c50d124f146c1ff454b8306152c2c2492585920e12490c60312b5098613c8260923b) (ReplayFast.packedGroup 6 0x12d440b40d78e222e9a06ac0d503f617940e981c903ea21a4000885101ae217c2f68863055220fc160833b105e0cf4433853108820654262851314221612298c83f0002214464f8da286770bb406483190002214449b833b02b214c429fcd5110b114c643c82ff10a6280c1e4433b8002214416083b3067a0cec1a68867106a327c2988d5110a6126c42c453188ca0f2416b451388821c0a1fcc5a107fd0e4e38883458c821cfa154c0d701aa21a400088510bca074c0e4813310ce0aa442c83d1099619c411b8d7885ff16543788cef0bb50aa60e980d510d2035c42f85ed10c604cc43382d10002214438281f9039e0aa442989110b5620d4199884f06ca1c741918763064a050c11480f30496190c3f342a981aa21a4000885101ae217c2f6886303a61794099886703f60aa417f832f9a562b4a17fc441032a131444289290b0d0aa662c882e8267246442f40d781aa21a40e981cb0392169c099871101ae218c6658b9f10c621a42f2883f0552213c2d3887310a6112c6158392855321a4000832f10a1035e09980d703a60354434800110a20aa417f884f139e213c4348711000221441a287bf07f2214a22ac85b0d96160c2a3897487f323d41fac33110690d1635084c90b4e18c432287e9101a17ba17fc0d510d20aa409980d703a607e42f281cb039e0bfc0008851107e196c160888a85ff255c1b282d90d421c4426485a70e0a257c1928229026a0bfc322824b08261cfa17fc7e90fce1dfc3cf8763100e1eb4243853c85530354434813301ae00044288c9f106a13246c282d10e220d9448b887f12ae13e4080413381ae0ff40e981c910ce04cc4738db50a1a144c2ee89a88267035c06a886910c6219c13f85a703ee000442881d305da1154199833d0c4a213c41f833f06ca20d40a182a881af17940e980d70dfa0bfc0998867192a22ca17fc4510a0e2542099c0d510d21c4406b86fd03a6218c45982ff0a7d035e06a886901ae214c61d886703a6169c06b80d50392332c43484810002124442840d78b4e035443481f90bca074c0e581c901ae214c0998ccb08960d1443381f704fe325433c874f076a1394238434580020d1442843938e220b44382891709fe13b41c9413390a611442d3800110a21c142f288630a0e04cc1ff843b0d960b0441f8a2b199617bc0fb844b102a1c4416886e10f3618c430882488267110421140d781aa074c37e88690bca22cc64a887310cd03562f281d3039207d40998451096e16e406b80d510a61bf425f87bf11660f141ff841d084a09ae1f98a0b0b0d035606a813303a617940e48451096e16e42ea883d10c6035c135439387ee182a135c005105e0e4c13583fe872713144dc83c3086a0e4c1f9426b8a8a34c454c40d783a6179409981c908a203542d38ccb03f207ec25180d7033a214c1e5826a81af1bf4459862508a20fd464a886701ae0236417808d019e20d21fac6fd0e5a116437b81af01162f7441a42ef80fe023a0dfc1bf107d09ae01f8a2d05de0e7206ac1d30bca07240998451096e16e441e85a710a2332c24080d5105e09ac1fa83f910ce124422c8db512ed124619f89a888ab11543a743f98e6a30cc1fc88530dfa22cc33681bf13790fd609981d3039220f443185e508a212dc2dc83ff1032219c200885101aa20bc13585a719961c2c33884a3079607e40e783f509861244298804d085e24cc55486e3199e17ca298c82f11ca13d426184910a621c4c314873887eb07240e981330bca114425b85b907fe0f0c42880d5105e09ac2d38ccb0e16175425185df0c3e20c41fa804a8c3f07240e981330bca114425b85b907fe206443385a719960e0c3b886e30dda17cc212881d0c1b214c0ce8a068bbf2144417826b0b720ffc40c8481079611442f2852f0eca1dac2ac814f0bbe124437e88b312ee023404482ff0dea21d419683488bbf10944a8849190a610560ce8bfa84d7175433385b9098a22a413583ff086a15c41c9c5850a9a20c2135c72d0a8a1fc206ac1c90266169c0e98ccb0e1621442f28451096e17542dc84a30796028c06a826b0922214a135c6fd116612fc3df88a9084a0ffa06ac1c90266169c0e98ccb014607ec25580d48267074c2f281c910be17b44318767091e187c2ef86eb0de2132c1e583d110b209ac417876f0eda18341a68393000a214c0998545097e0f0445d83fe826712ac099426b83a6217c0e485e50bda218c3b3859504d626f21c9c68b10a109ae0e9885f039217942f68863091e132c1e888590ece1654375861f0ede1db413582d51a560cde4c6883485ab110426285450d920ffc48484250b0d035e0b980a301ad09ae3b386eb0725091e63082d4801b003414c8af517f20e745ee826b048d00365fc829915ea0e940b187810f120e743cc88ed001a006216ac3370e2a0b54623400d8006003449f8c610729091e1238249001a10543c849318e123152063cd19018d1f860e987a7867a344c41f41f3926207ca2b8c41f108a15c41f546738a9a1612307c5910ce514de29b860e8f4726e42c2459385b20d944af40b181621e8c3d38593039a1f845a84115822a20fa4edcc8d11a9275e160883e927b28dc3b8464f8d1224f432749d58a42283a4e8c3af0b01273e197883e926f0d9408a464f8c9e24da030c061107d271634786c904f309e43b747f1919a)) (q (ReplayFast.packedGroup 6 0x21a40258025045a11e44e283f30e560f02116c58b0bd208361e98adf07d506c61e3886910a215140d8882f000a214c28584e2836311041e38869023e151439680c9098a269c299857d127a24842858849106e1ddc429411f8e5a1a4a04ac5d70d85019e1208288806b019c08f80350129051e2a188ea80cf0cfc0334035806a14342898066823f019c01a8727128e189437d850d11ce217c25f89930362083430f40918876232c46c406780ce0f1c434403580ce21a41e38c930bbe324c08f85e500ce20dc11680350882229c30f814707921b2c42983ff10b225d428d85130122160c4c583ad105e14bc0a98809060a212201ac11f0bca1be401c8035028e0ffa116c5e500ce1cd42f481f710be11043b388e70d2225d4272851712fe214c1da847308e21294225854b10b1047e19f811f106906661b480e4823f047c32681990bbe20da0ccc10f0c9a1c944a381f515a2070c04941478882182a092cb911091047e64983ff0a36144c28d88e710be0ccc42782d315a20cfc41a840100ce21a44178b1d023e214c0a389cb165604943ff836506ce0da44248799168601a20a3c51b11ce217c0338869094a119c46c87ad0b16187a08fc561128d0396191832504460392048c6e90dde1d3a033c067012215146494091828e024438688a1023d051e3a68067888202440a3819500ce16ec49380910a26051e048814708820664386854d12ea235c41b4199888202440cc88e90b76019c493418d8a1a0ffa0a3c4410122066447485bb03ea1c8c4a38735028e06342bb8cf4831b024403389270e19051e04884410332051c0c641998572299a0c6c04b11d219ca0a3c0910882019c0238197115216ec49340918e4602440c689470332146c21d88d9045a26e40a34261800a2142116c68f04f21b1a0ccc06707fe024439185450a1a160444986cc831b02443b28c928123019c0488545167e1c8c4a384c5028f20bc428800510a502462208090823f1c8c3b840918e461dc4428809100ce047c2988852823f047c02380670cba1ee41ff85bb031a24d4429832b0fa1047e0338723045a214c28b89470982160c32e81470332047c3e883fe845b2144048c005098a20ba033c7230d121db4391864d0d12223c2a6822d0d8e09840258067012215dc19483070c460f4c2cd89ea86531534344864d045a1c8c3b4876f035a059a048c6890c9a08b4363854d0e4625d43b4894712461b94311876f0652059c49a800912c20242116c54d0c9a1c8c2bc84471246012c372822c93df06b411e49eb88fa0faa4f4c0510495279e31d8c1493cb25d44b845e1888217824f0c69310d1018e031803a88df1b6c2d4846e838b00240e2494f83ea071a2bfc3f70f8506262bf894e81c3062441a40c78a6a074c2f580e0803b007406349dd9b0a20d20ddc1bb109d26362c38d1b0b09257e63189ce927f245c08a419b906a037e0c28d8901be0d640cd4937928220d2499c633110924060b88c6901b122f633888bc9177003c101479f80461e7a45bc6030f3d223624688348a33146441a488b82622662442c5031359212e14e88b68ac712fc30f898e852b063c41a4265852a077209fc13f0d62098c132840e84a3180c105409b84a2026a057c84b0d5a02bc196845701061d6c2b181f10d1e2a1a43ac59d068d176e22b85da827b073c09e485b850e26e241fcc230a952096412832c907b05bc4cc427584ea2c5240bcd590af9205628184728f97312469e87ca8f9f151c47d85be815302a43e740fd8532273407e8247936a091a3c6c6410f1920365df8b368fdb273401b45318ea2349429883fe8c231e8c3f6421d80ca01ac1f883d30bc107ce0f9821c8b4719fc66483e2864f0b4c01f86e10c220c9a11cc5a30472188a23ec47d1819193e210842508fd09f6327883e8487090c13e47698ed220fa280c2430a01086e10d883e8387090c0e146a58d4a20fa24bc497107d0536121814c82cf090c0b341458486051202dc05b107d10ce12184328fe32f6441f47e793d620fa3d1ca77107d1e7e1218900806700cc41f425584aa20fa127c24f107d0ace159883e85630ac441f403d848600f211cc239107d19b6121866c8cab195441f425384a620fa335c2430cd50aee15d883e8077090c01d42cf84860b3a11ec243047919a6334883e838f090c0e34241848609021a4c24306911996332883e84b7096c41f425984b220fa128c251107d0afe15f883e851b005c5a3427397060a340e8892d04e51426143850886c3112c5f28d5118b205940ad8361178a22b23cdc4bf0b0109be5c686d8846b08d441f413f84de09c42074107827e041a3a9c3d10ea51e4641581e100150a6e14e829b02050dde226837713b91d9e22085fd0d951d96286854511190abe02182ae8e730f443404721807e2fea382c26d13311a2e151824a88cf1b6c23385b08cb7074c2f58d128cb31bec0d8461f888211e442d460b88f222122efc2c711ad106632c84188bbb15243b945ab88f21a1a2c8c4bf1039151e32d883e83ab0d840ea840e8a6f111400f83f28a6711043d145318df61484491442d8bd619dc217842d0a6614c4070875f0eb2074436a86d70e322fd42e587ff0a6e2f2a298c5eb0cee10bc21685350a7222ac2c88acf177a08ea19ec859017620ac390800a86771104262885b0583144c26a85848553) (ReplayFast.packedGroup 6 0x1a642fc8859003e05ec26284430b7a0fca06bc03910c6169c0fb806310a604ac428812510d220bc06b884f151e0fd206bc03f0e220b4c5c6891709fe13b409c887f18561a8c3bf87e507ee1d6440387d30a7a112c47c8abb077e000c2cb408188860fca01cc1250256214403185e5007202041828bb30016030c2f180d70d360ff430e817681af0dec0248047048604b2040c0390bca0494182812b10a2169c03188690d4217bc40987db079e0204061800a81031144515885910a60c1c04084d709ba035c32b88671876187c4cb40d78dfe002c1ea85f108aa239c33880d710cd0c1e1ff85a10be2002a040c8530f6a0c1c3778080860f11446d040398bca0494182885900c6214c095885108a221a41728307079600e419884610dee1ed4040433188a228ac28383ff0dfe0f54211408188a228ac220842307fe234426c898680730b94092806310a604ac428845110d2218c040846103ce1bdc427803910ce29fc41a832998c62502040c009024a07d404085f30f0a1c6a040c3070bca0494182885900c6214c095885108a221a41ff8329010200e430c88670dfe05ec1da83d707b223a4195830f1a310cae42988f9105d0206092845105ca0202194c1ed0b3212da183c2e50bca0494182885902562144228886909260c1c340861d01010c1e2f28451092619c4515875d07fe118446886f70072136443380d713110c1622883d10d0e030c0058bb308be33a437b88d10c3a306c39c417b8e2217940bd42ad81aa0ab2180c4c513190b5661185430b09063e2228870824b018c2f5886310a604ac42888690bca0b5439a8711031e2e244348441032a1314289858509aa141c522869112ea220c0aa81530662213c3698124831f018c2f5886310a604ac42888690e021794417830110b2112c2548cc5060a213c55d8ccd08da170c41a84e50916063c2978996860b328c1fa4301905e21a438882ef85de213c62f8c230882152c1988975106a101c36542ef8e222e3461184410a9625d436586250a0e1cfc2a184e50af90b5642988690e02219c01a88e715a21394199833f109e20d41698d2b135204941768bb305aa20bc10c84ad02d22b345cb8bb5157a1fdc1b38d3e85ab0c3c0c44219905e12b45ed40638bca018c2f485eb10be218c37e83c512fe0bbc10c88671b6a239a10cc3c505fe21a40fa8219004a200428382d50f7d0bfe24483ec85df018c2f4885f0bca17ac43188690dfa0f144bf843707fe1104144886705ab327c41a808b0b3a30da144c51111cd018e03184bf025621442f282d5112e0a2442f42d580c621a443185ed10be1bf445987bf192a1c6c631886684872ecc2fc4231865a213a031c86902562144031886705aa21a403188670bca21cc09941fd835e022c17740638256179437d806310c617b442f8451116609fc4408c951b6a244422c897705de1bda031c12b10a2186c0fe80d510922ecc03141fd8c3604ac4288333109e21a40fe8a9b1ba107f609588510666213c4348a9b1092018e2f28ad1067e018c37d81fd019621620fec2ff0f89018e39287270e861d1449d83c1086e2f2403186ca81970cfc41a8333109e2b4437d85e513aa032c378845919260ffc2d087f90bc6090a065c85f0df6119406587f50dee0ffc6da858909921d3c3128abf0b660ed423f89bd094a20bc0b480d917b607f4050823085d70ccc54d884e85ab327c49b428990d2187c22088a71326219c272850b0e2229141a289d684fb1b6441a42798366188a120c1af0f0908c61258249005a25ca116c22901c907a6220861f07a2308c0f483f10b0e00942b78ba083cf0b840f3421d8b6e20ac005420d963a221a0d8c6fd0a2a26520cdc1ed096d04b600480c50cdd044639a85a710a202444318d5510fe213c088886b054221545cf873106b20d5c1d287150e26102c4f488d4822321440488863091a066a074c323064a08c4079857e81230f1c43481b100d6024444784bb0a920ffc21d85850afa26e4212868f0d8e24242ee409180d606c41e3886902220ffc21d812d10920244247820d10c2109421084c508f2178446c83f30a6e242407484b8841b15341c8877281230f4c0d8811107fe10ec03583c710d21314048868f137214cc46c854d083e0302048c58b078e21a4096884900d206c408883ff0876216401a886719c6213c54b8abb0c4a190422586c710a60acc28a8090825b01ac42883c710d204b41e9820d069a0d3c427872f022620dc586889e841b04b41e9806b1162044c41b412d836204441ff843b00d60f1c434848f025a103c0e483010dd6209c41d847905aa1b7a096c3c710d221441a6834f0c0a213a088c3c710d20444424812d106e2dec2a682b70bc20f1c0358111109204b441b83d3022504b60968868832717a40e9890511761f22096ca63069a103c45881c909060c02088c3c710d21cac344806b019200d4433885100d2338c13e8a63109e190414c834d146e1c5c1698c97009a0c8c125839b044604b408887b280d706c401a886710a20f1c434882f03260014429806b09ca14541ff888f0d121cac42c820d1092338c13e8d41109d083616889ed01460d3421882ea80d721441e38869032606c4428882f000a214c1e38869088212fc4c9857d0a920524116806b043a01942f085e50b160832116c1f510a220bc0028853078e))) (q (q (ReplayFast.packedGroup 6 0xd461c4886886931cb443443458e5621a21a0c72f10d10cfe25a88be867b12a41b043318db61b42164c2c90b450cae187833c86531c042164327921e34820bcc00502f10c6e00f88fe860f00143bb429b8e3e0c9a133c267053502be27b80ae84eb0b6413a430589360f2206bc71f01ad02a638580a88603131429942fb861e1e52117c2fb045d0bfe29288c085df1ccc44a42eb8df62752128c2c904a1070617081c085bf131433042dd898a269a160c43d084509ce2cd888084df0b2433f41898e4a0622135c30f080908fe32687f8835b06b411f4247924e1d3a0c4c651128506162f585c1109105ce0c28037054221ac12583a506b2014412387b2826f0b4401f834f0e2e245c4a5887f05ee133431c8100813709bc41a405d801a07fa01bc00510a60004434805d0e46026c4a3803718fe19443df83fe806f0174000886904e6253c01b412b84d2077204dc173000221a402e87ed04e5017602e8866811f14141f3408b85262cc2035cc8d17a604aa02ec05d000a214c431808b106a01ac0d8808b106a0004434803701921c1c27e89171132213c1a6872f0136023a035c00110d200dc064839710be01ac57a8a0913be0a9414987130e2a27e469e813711a9022e02e800110d200dc045884f091a0a6457a826a81170014429808b00ba218c0008869006e09ac0b981891ade217c2a3887484d7218c002885301920e5c03581b110bd01760008869006e00144298d7f054e217c585803904d620d40458a99074a06fc31d83410496102402e426b800209ac43442ab950a21a2144c54510d109ce002885301921c8c108c27300023494332882f10be1ee4312800110d200dc232886316ca0a9c58585ed165e0842139c6fb04e60ffc33486ce84e72ad41394283885615b2139c835105e19544a3800110d200dc46182a7166e0d34531886284d72e6401b42419092217c4cf8836825734f4618812a83fb04640fe811c83330b4c01f86fb006a20bc0b4820f0482239c42f85e90b162c7454b8643051a09cc312889112461d3c27588690e1e066446a424189ca36d408c811d0c0e0e820fec02b122506be2c585af0b6617941da8832834f043c1a440af82d20472030c4c508820654160403980721bf403088630bd6114405784590e5a1bdc071c1af08ca26f40fe40af80c2218c2f586fd116600e422883c50bca07d464a871b015e06ac25b85b90cda053420e80e3097e09aa071c0610dfa218c2f588b30e36325401c85e508a202bc0d584b70b7219b420e81a1053a219c31283c510fe213c39782e708ea0fcc00981ff049230c40d380d504d21ea2057c0610dfa218c2f588b305561c6a030c6fd0bca07d41e2897f05060904228859d015e0ffc21b82ff0f0a018401240af8482167422886f30b120a0c41783c503621bf401c85e503ea0a2443382dd0016022c41a816909fa038c42c84ab1a2a0cd44248bdb002602bc17f884f08562aec243856c81c712d403d80e285bb09042ce82ab83ea1e12120c6fd0bca0f144bf803903ea076c1a383ff0482151a141c6fd0bca0f144bf803903ea23ec0ed87cf07fe0906396845904821bda0edc6fd07f6076a13ac34f05e9098e0b18353074507ee48787e305420e741a887a109ce13cc562862b03f503fe07f878084570bd4131817483f70e940b18bf916420dc446a41f982a603aa0d8c6fd0f7e12fc1e285fd12fe0ffc0ed86f1036107be2a488688353008c18982c7116d06266468bf9072a0e7a057c72f0712273c18d80ae82f734ac47041398b1e089416e8b5b035207e4124412d8f0223543bd822905be2c2208fc86910c6047c2e7412b988e0a4c46a40ad85560fb2031c5d70506132a01cc12d106a02b4417803910be17b443185e900c6214c095885110d2179409c884901aa2a6c427817b193e341a0bdc0350a26273c43384e5072504e601f886902f6216441a8d2b088200d4289833b10ce291409c89d682f70c3c0c486f50d3104e6187873506920dcc49780b718762792096c0ad105e00e442f85ed10c6018c429812b10a221a419f8867187604a44b0412581aa2a6a056c0c90072217c2f688630bd2018c429812b10a202b401a83c910ce216422584a9024a213c55d85a9065504964e7878d07e902b6095885100c6214c62f8867066600e442f886900c6214c256803f109e1c74169846f0dc2112c056885881af18bc67040ad80c6214c256803910be00fc095885110d2120462f8867015a0bb4199884f0e3a0b4c566846f0dc20cfc41a84f717b605a44b380d902322e5c13a81fb00ea08ac0f740ad82562144434884901aa0baa01cc0ad0072212406a806310a604ac42880d7106a0cfc09240d7909221a417580d6824b218c434832910cd035e4348a8f10cd02b601c884901aa04ac428812508a2169c03188690bca07d435085ef10261f6c1e780ad01ae21646658ad90d0d035e42987b50882131421185130676291428383ff05161b0442b8570815b049401c88490bca20bc05682ad10b102b622881f50ea500e603188530256214409285a710d2179401c86e903ee1c4406b86a10bde204c3ed83cf015a20bc09682ef10b104b62548a07088204b42978beb130d04b62548720815b00fc434821d0bf2011422280ad18760c0206bc5a7007207dc37386e9024a018c429812b10a2114443485e501ae) (ReplayFast.packedGroup 6 0xc7e14480668297052c2c342f186b21b246a5844705050b7e2198302859306542c242c386e60fea141c0cb007a07b2140c3d7120509860f78400847f0d84311423d85960eca0f6c35907f507161b983b28373025c2ed4153824a177a0a5c1250b0a1b1c26a840906a5039651f8ca4817b0d9405e83b901c905261c783fa80f723a41c0807a828b07bc2024125824a141c42f8139012104960928139078d049626c84d5006a219c3128125109210041a88d59109d049601a88670a16214c26b84d909aa1894272812510b210041a684af012e1274252896e824b13540a2812507cd051628588530896120421684d5006a219c35e8371199a12942c289b900c90496285885309aa00d44338625027204946ac884f07160c0209cc03510ce189427284410272141c2fe81b109aa136426d806110a620bc65f8a35109e216461182d5119a152c474837512ea1b241408824827300d4433862509ca04e40a28cbf022904e642f803510ce1104212862509ca173c1ff8615135a02d42f288370d9217a44ba83050c3e21640a4882f146a214c25f81390b090526220842507fe18542728625006a219c2e789ad0bca1b244ba82b9060204e61c983d680f715ec03d88e8824b098441740cb87060e0402540b58c06110446e40ad898a008c23e895a815700f44f083fe80f70dc41f3406d832a00d451e84470b0a1354094852d098206541b98a3d06fa111c2c282df0811019e1b9840080cb2164254882e807b0d2401dc34507fd002600489c906b20fec1c189750702082c025400988f22b4c004803b1b9e00f401a8c9307fe1c9432f874f0df6260a01ec03b15a62b44199847907fa00f44ba820b0d92012c032806d015a019a036c479006a260c1e8806789960724250406583da17c41bd8066807b1c9c0048ad3006a01940a9814b007a1f4422e898280cb019422c845d099901960248727007600244738ad315a20ccc23c8ad500ca133437d874f0c4a01b403d83cb015600d44278859106e20bc16984ab066a005405a40ad87aa0f6c32c40ab8986199c32c83d907aa03ac1d686c880db22bc036407b807611e426581c90e4e002403284cd0df61d3c31288e7066600d442f8859106e128424985890de6032c2d740658aa21a7a01ec15305e100ee004803b0d7a10dc2d088e715a62b4401e81c5012500f637d89390e9d00ee2d0800915a611e401a803b0cba1d0c35f8065015a00f403d80ab096a11ec07383ed07fe323c0128045083d02ae0328ad30b4200ec32e87430e9200f41ff859f08b202aa05ac16901b2217c4278859106e005c3fb81b902720d9c5d7407b87fe11640738c8f00f601fc2ed841f008a2b540a4802507660fc418c85d9061500f6056806500761afc32e86250bae168400488e715a62b4419984c30cce00f41ff8659103e0ed4121885f109e20dc42481250b6902b6032803b0e921d0c32e8ad308f202b403684c318e501b642382a903ea2b4c01a86a110b201b468a882e815b16841ff85d90b3e11642ba80ab8dee01fc073406595a600d411f806500761afc3a1865d0bae168400488e715a211e401a8ca5059202ac189879e815702ac1ff406580761afc3a1865d0bae168400488e715a60ccc23c80350e6a0ffc05a823d015a0c7c0328cc907d902b60228667106202b4038423d806a08fc56940b5847e329405a80ab8096131c22e85510156104201dc5a10012239c5698ad1066611e401a8735031e1b2c1f183b1047a00ec11f8ca5063e02d625e8982807711e45688ad3001216840c783e3047a1b2c1d88333006a1cd411f898300762f2405a83f1097a0c7a05ac3e5004a02d4049423f87a2260a11ec6fb0e9e1c9c1e083ff007610a2004c4790e9a002404ac2b90129002614184790e9a063c56883330096002411e823f1b69002601a82830a22123421085210e9a2b4c199800907fe04342d082c30be20ea41d88157012e0e14424428389ca2b4c23c8035099a0f4427184bd094a20bc429816908da0364224801301a611cc04b83b50d3e0fb4297828289c7290c51f846089bb2c441f644cd90b22b4c4df8034815702ac34f44b98b2a297a250c84f15362122246c5db091a1ca21f1c5271375082e23c820a862f07bc19f4021871a0adc1c5804b06a20084128826f06b2189432b81f310be162c0108445062e16cc1da83e307e612f41e9449b88f225ea23ac28908e9123e1a883fa880f0d041a88406891b054c21144898ce20fea235c44b08d5121e40584a0857b12a42f6803f04be2a5c5bc894d057a2dda23ac4050a1210021a5c37107f5043e087834a88cf043c49a4461821e14a222fc10f0a55024e0878092807b043c01e403b821e00ea085c10f021504260878108821b043c086417d82fa20d222ac51f106910ee28e8834885b143c41a4033806620d2093c127106904a60948834830f061c41a40fb81f620d2211c7510ab510863a88556883f1d442ae440b8ea21a6a204c7510abd101e3ba8868880b1db443444018ee221a21fdc76f10d10f9e3b9886887af153443443c98b7221a21d1c55310d10e8634a886887170e2c434438d871a21a21c1c38310d10e061c08868871f0e3c4344391872221a21cac54f10d10e262aa886886ff1754434437986f221a21b9c37f10d10dc6347886886c31a244344359891e21a21a9c76b10d1)) (q (ReplayFast.packedGroup 6 0x36e25980db0a2a142c1ff834507920512088c83700ae217c433807b008200c401f81810c6618b46aa89cf109e2d344db8111113e074c2f4815e822312fc088418190be20dc0188a97030220dc42f803f08ca00c42f68d0f163e26b427885050ba62cbc10a89cf169a213a02bc031105e065402b884906e60c3c0e287e707ae02dc426806680af0104433803f00f620bc260883708ca00c41cb885f036a18cc6aa81110b16074c45885e90862267c49682030276015c1574111822200c20dac83710be00c454b81490303218c4d1811f13ae0d646a14149906e217c54b803f006220bc0ca85ed16f22c7c4d686db09ca13c428285810ffe14bc0f787dd0ff621641e784b10915036e0f7831701b6160203dc04110ce214c41b803110be0244431818102921104651885903de308c2be807b0b090606018885f0c821e3444284a50bd204420a4c031105e065443189d70292212418781c4829300c442f85130882012409287690ce2227c1ac410990c602462f689328083010428c8465012200c414a885f106e219c495882f01ba264c43140dd8c8217b414e89ad140a005c00a824b082600bc3c987d7077a16d205cc3f50685010602080910062217c41b886710a6212432080b9105e00ec42c8a35181e0d5447c84e507760af44318479021225d417840b980620dcc14a830f038a00ec2628bb31a6e0c0c05b80b304ee25d406e804b087e0f4c18d4041812200c442f883710ce214c01d88590896010415680b88083190454b882f098a0104095c86302230d641f240418c822a5c2f6829d1aba26b458e8a0509da253402040b98952202458e81070369024649b8030807707bc14a8c23119a16142c080cb086a10b401d840080a30f5c2c0403190a20e14048811100620224428803510c6014442f8cdd1256119c4fb805b00161d541c6812a80a327244a38ab71b7e1954334821107fe0a2405c87d0806300c4088885110a60014417803510c6272442f805109760514247811b925233741e4405181220444428885303ea01a44248031006a218c42c870b0542217c31b8005105e337416880a90492092c028802b0052016c1a682f505ee09a40d180a70ef9016e4e4840107f60f5c095405192aa213c48f822300a21eca018c0910222214442f8853000a20bc01a88631392052401f8849006207bc25d81450802123c338834d125212bc1e480970b16179c2434031800a20bc0a48ab7109200d4431885900b600fc168844b0b161b842f387eb01520b343cb878f1112189c31a88d509de134408d803108e1016e26289c913ee016c202812b07920604494858080b72124168803f13920f5c144812b00b60fec1a682f5039212dc3728483048d090660089c28223217c088809082fb110420888d6822304440a4c1f500d104464338111109104260be83d7132d02e628b84c101120422048c8370172024442f40b990a2217c2f680b902920902127c6fb10cd090615388671392251c3128a9907161ac2048c09110c502e64288853000a02e4417412b898a0dfc1e489b9009624a44d040b982560524428885f007e024423e824110c60a9c05c4241897607bc05d8a65093a1aac1e586ed0b16107c2e540b983de0b7425d8867139205142008287009602e412086aa8293108442f412b90a6217c21084c510a209b442f809108fa2164002812b0532081c100814905da218c66e86371ace2afc5ad85b504d207741dd818d8f7a1e2c00c41498532081c100800510c6212431b82d10152073c2da8abf0bea1e02095c85104da217c048847d10b2112c18a886710c60a9c103820100260524277894d0fba1edc095858b07a610fc304412b83922724176844b007e093c1e7852f031a2fec24a86e908d2025c4ae85b1061636fc36e858f069a213c09583228293004c23883b502920f4c21f83ee8293004c4e4824f07ae06340a489b90096110c3a58586849f101420082dd06fe0e44025418d93920f5c144805b0e9e146c2bc857b031a120c1e483a10c46012c127825500e10c560488863054e081c009886710920c546df884f0ffa305c48f40c187960302210c09108410b7e1a0847b06a20b7c19640418f0e206c00c804100b21a121edc34506c20512024c04907b5123e4e481ef028a160442d8400891b0e84025414986fe05221d0c3a102911226262898e84db09b4214c851070b00dc417426d906e2144214885f012209b41c2847d90be17b443143858532217c07084c5040207244318637070909b6214826d156e20e2136c42910be0244428885f08fa17b4064826c870b17b42d78a970b1212242c38581085607bc35986710709122622a886684db0a9c103820115320e9413681b688fb2adc432447b8682123a219cd7f10bd10a642f8091106e10866bf8862883f19c40a2438b869a1222105c34107160d2a0f1c4790416352c14141838daa24c2056c0ad0a2503161b9830d010e060c47481e3121a0c0c53582e500ce07bc0624411824a15f2204c37f1371100e18789e5034e02dc49743f38a2a263a1f6c30f12e10f9622084790936049443d43e38f061002159c2b30f460f6e1eb830087b30b1c29382f087ab10741f941098b02060408443b98c2e185434343ad804613141d4cd1901250e4e61181ef13350e3e1bc83fa870b354c26f4367819610021a9c4030d85) (ReplayFast.packedGroup 6 0x3061cc822a816b00fc42c83cd0f22172c63b868280d7217c4288041006218cc06781f511e6223409b884e808320dc035804080e30d640f681df080901060e3804100e2214c42889c904222adc02088530df627240188d7d016a1fcc3a7852110c60ffc1b0823911c502d63dc886280e32144020803110be00fc038816d02d634ac6be882f02f602d406086e710c621643dc80bb0d32276424e858b0bd20f2c1c485cb0f4619c436183dd0ed103060b684651392218c42c8dbf0f7202ec427874f01de046c2c585e90b620ed4060843708c2135426b849c818305141fd84010ce20dc41c480c10b9505161a6839107361da415286711155046e1ac865f08f215bc6e783fe816b02d4372884910c6216418380c586b216aa05ac465139221244318859060e1ee423c83d109c61d3a038cab7008101ae01b8850808320dc433885100d600c442f8041070a00c442f8071109e0b4c38b891709f213a45bf8bf91642276a038c85f1afe00c41a0835105c2218c038892b016a17942f487470d4a0d6420384e104360cb412982350d8a10dc1ff84450746012a05ac9a30c7e18b46188bf9166e2f74149816f11a901c61708351068200c442f84990c8217a43a38359080e1384196821f1acd01be025883100e101ae035806910a2214c018885f10ce13d442a84f5122e213c446816d12b20e941db83bb05260a94406406b90be00c44288867106e01064248bf900d500c60188041139200d44318ad100de23a41d5819719ba217a037c0310082272405a806f028a031408d885e828b019c14081c4823727240d7834d15a200d443189c90cfa07bc0a2811b18461602062c06f016a0104018882f010e06540af84c10a2e03142c0415f806201bc020882f016a06544e4815f035f0ecc48183d70801057e0208031105e2b4c0af81ef09762934049415f806202d40378383105e06540438240818b270c1eb81ef180101be01880411392057c03383d705860314130885f15a202d401a806f187e07241428311051620dc23e820080df272403383d7058606540e2827b009601bc01a886313920b0c08d8702832f0dfc1fd415f818a217c020803115a200d44e4815f035e218a0afc0310082057c417885f13920314130833315a6213c5688035032d057e0af80c58062032c0268373069a01041998ad315a200d442f884f106e218c23e8737022102d60208035139200c442f8863018a0e9c05a81af99ba06d205ac031008227241d38261066602d40fa8ad3109e0c4c417830d10b2212419e885282f3213c42c884902f2214a072c859146a214a05ac041006a272401880b506e60c3c1618261105e03145698333075e213c07281af128e1854335841d041106be42f8197906e218c42c8853053a18dc2548b2b013103960208517006201041b980e500f624a2072c0310082272403385790aee0dcc1308035087e0f4c07240b5863202d40afc041018a00d442f883710c6212414e899f00b503160208ad1006101060208866816b0e9c0184041808200c442f80b5018a057c0d783e7032e069c15d83b311d20dfc1b88a8c82bf057c01880b5018a01040d78197109e08b442c8ca310a612fc10a8d55197e13944e8422d8062010405a80c5032e213c2008349068a0ffc6118215086a355440b4215858e05f20d7c04103ea00c405a88f302be0a540d7885907ea213c0bc88530a321e6a0d7c03b0061057e0628041006202d44178313032a0ecc15d815f034e065e1a0840082bf065426281290b01031602081f510be00c4479834d06f2031429f81f511e600ec42782d90e2e069c01f84af02be214c17a832311ea2aac0d182690c5a03a2062c031019602d416e882e816b217c0188041018a085429781ef016a06bc0cb831d034d065e42f8031008214bc0f783d7018a06bc0fa88f305b21c5c32088590e16028c144829502f2214c28c82f9039212fc0cb89930096218c444822c835f190442c81f511e6213c1a0880910a606d41e98cdd035e218a05ac1ef10be00c402080c5042a21640fa88f30e16028c1eb82890a5e2024168885305f207244e7884f0e2e12fc0cb804b045a02d44318d55111102d61b880b4845b27dc0da837f0dd612da0cbc1970886161c272891d1aaa1cfa10ac031018a01040fa821503de216210ac12b11e503161eb8041006208b4018804103de0f5c06280cb105e065c1898240803b0c4c00e40c586e6031410a422d842a0654417421592060ecc189882e84071c5438985d2830311040a5411f816e09ac0f882e31a6d044631b89ab0646212c116407b868a0f241fd405788861c0a020c04100f6219c02b8111023e212442f8641106e119454b818110c60d6423d81a6823f217c0af811e836b12fc1fd840106fe0f241eb828911d2052602583ff088622e2095c34d06f228cc4f6411f906e190401f82d105f203544d1411180ae219c03d81110081042e0ca830f06e60ecc20181a70a020d04170892f05be0c7c059810a822320bc260846510be190441b803102922a5c095405790ce01ec23280410062015c088811f0c4a35544eb84bf08821b1c1b8836111d2161c28a850b07fd047e41b803110be2a5c0c08863023e275c1ac84410d8d060641b885f0bda26b427885050b6a2d6c58f87ff0f6e174c1908265165d057e04b80a3062e21620abc3d702ad)))) (q (q (q (ReplayFast.packedGroup 6 0x48e34383b910f20a142054117895a217c00e80770c6e2c6c2d78901027e253436a8cb880d7217c03b85e70bda179400e863710a623cc41b880f095a21641e8856908de16cc1da83bb022e01ac09186b50856159c26e4117895a00fc08b812d0d4e10bc3ac875f0e320dac1b68a24825b12b458d86b50ae619ec33a81710f61048e338875704ae1a5a035c539095a0a4415186a9159e01ac5fa82270c25045e15186af0d5215cc0b08116823f217c66e807682370f44417848111c22322088c1530a2502f600e80bd10bd0186260819507e601841fc83e480ef0074099811110ce02e400e800110a2218c4298009049e0ccc42780770332046c08f884882432a5c42f411f90a6239442f85e9003a162c3d684490b620ed45d9847f11c636d43a288da82372e4400e407790ce0074000885102220ccc42782d30e3a217c43180090b1600d405c88f306ca046c4178169095e1eb42c98143064a08a408e80f309f601dc3f4411b803a00044288863035220da088c86701720074000885110c600d400481111af2217c2f4858b003a16c41db83bb041e1eb4563844f0419044642f8863006a02e400e800110a2002427b883711e60b440d4882f095a09340578967066a00a446f40b98172217c48c801c8207007c12140d78252144a05cc01d00022c9c428404190a6216468584b5102100c61a483950801007601880d7003a010405c84fd127d03c61b886c281df02a441740dd89060f2425b40d781ae219a06ac03f081e26dc06a81cb0b6a16bc4d583b70b1a03a206bc01d15a2010205cc01d126e0102053c9850fd101e603c8778803b007405c80d710ce00c427e885f0c82029c02089ad0bda218c1ac81e312ea0e0c0f6870f0e7d035e05c801d10be029c02080310012218c31b85ed01ae20bc0b4884b06722d6c5bc85b5163a1b6c06e8ae9109e174c27581fc81af032400e885f014e01040048863053a18dc4e480b900622afc12582490056037442782250446035c0908a05031a077206ec3330081035e31b8b790db604840e785ed163a0a745aa82d1049600ac4258abf13560444489834d06c61004096852f09d6134a05cc04110be00c4053801d01de02e4433882f1986213c1a0837903da218c4b680dc817301044ee80ef10ce217c0188d4904b9007605c801d10be00c443384fd10a902e600e885f01720102060c38f109d007647980ef10be007441780310182214c37d8d151a16216405389c901ae01ec2008db5072a1d3c1ff84b50c9d035e168803f014e0d340dc82f6818334540b484f7095a02bc0b58a03157a259c1268b1b0052006c45688ef0ef2075407c401d808202a40778837014e030402088e500390306053803108ca34ac42c88e1004621ba00ec9c900461e4400e80cb032e100433381f9009502a61898836804f0b645c78026814f217c05480c10152029c020803110be03bc4e485e9007e162c417828d163a16bc66e864310c6035c42482c30ce217340e68d79105e05a40cc81fd11e2214a06bc8b1113e10c4138813b020502a641b885f014e010401880a90172162c433882f0c8213f40b4811d01ae16cc39f802b005a119410140b990ce190405c40d792d6214a054c0a7008200c442f8969139220bc47980d715a6345442c80f101520cfc091840081af0b4441789c9007e162c42984ad101e21642b48b1b01e202a420284010ce20d341bc80cb05ea0bdc427804d03b2027c06b88d481e327241c0834a819f0ae41d940a790be010405380cf19ba20dc078884910c603fc1b8820b058627240d340ff861e0dcc333823d023e012a078c89f11622a5c3178431133e04ec13340cf8082029c067885e81df2b4c02040cf906e2b4c060cc0f10cd00760438191003902d64e482c51206032c03140a790be25a40d4804080371e1c402801b0a8201642b6404180822142031c3890801017e4a981f2808300dc417805f10be00c40208063021e05b44e380a710a6218c23380b50a4e0d643aa88e2816b218c2c586fb1392008c261860300420f4c1f783b50b66189449240a7814e34ac3c88858814f07d447984f7007e05b466e88631a5621640b5811d005600a4010884f123e09d407780f1051e03fa010c6031392008410580a9080101ae456896480c7214401b882f10be017c035804100620304495885103ea23cc05a84af012e103c01f89c910a6180c03181d903ae029c42c88e1019e0dc41b086530152127455686e7141d02a61ca8389192609bc02540a7895e0b440ce844b0152029c4f1877b0ef20a7c0ba839a819f162c4e483fb080a14bc0aa82b70d86189464985af072a171420a885880c7180c429803f06b207b43c8840504a221642978155009606745fd83cb00c5030602081f511e6214402f886300d621ac05ac34f1b4901ae02f804103ea00c442f885110ce23cc42a84f909d232344a240538e1205b427b827502d6047448f81d901de014c43e405f8082017c0fa88f280bf2144018805f00d636fc6ba884e811b11741ca869e80d72adc02fc851006e219c42880410062217c03581f511e60b4401f805f10a60234316863f18621ffc62380c1073e0d3c3e3884f00a623f4446405f80be30542d6895880bf20bc4d1862d0c7e13d401f81f511e60b44618873d0f960fdc3ff86d50fbe208462380b5094e03041cf835700bd) (ReplayFast.packedGroup 6 0x68c1a0819506f201ec200819707ae05220a5c14b10cd00060da814d034600020d2c92b006d068e058845905de07f4005412b836a17ea000c1b508f20004095414d814600da0a5c037017a06a44bc81a2815b01140564141846600da056c4470596052a020c1c3034900de417803710a202b40208ad103be088c0e18db8815b050402082ed10ce23cc21481f506e606ac05680a7029902b61b981c710c62694056884e838f08f41a481ec835701040a080b1036a07dc0cc8459069236820a6c07b03ee06c425f81c307fe053420e80e7052a161a0d0c17b1365050606d822a827b06c4431412b838e0ffa020c04110ce036e0fb817108b2038c0fc406182820ffa020c735008204f41158849085220bc06d8859025601ec0d0883700c200e4431829d040e004c05e81f7035212fc1ea866c834306d409f89f707b226cc0b7814d041103be0778862827b010411581a903ae08e2020c849085208ac0da80b1105e038c020813d1a0a1e144d9829713ee1bdc4318001007904f60d0813f035620dc0308039051a218c0be83391a26363c61584ab08a604f2020c82f08ca05ec6828d15008108f60da8215037908e604881b50162066408b83c1068a0f2413c80dc846b218c631823382f6238a115c22b10cd08b609f8d048457258c31281f683fb1ccc0fe41db8c3a102a000c1db000106c60d88000844f1d6c00041e983d200020c4c189000100e601c800084471aec000421f87be000210dc8fb00010856283800084271fc400042118cca0002106c767000108262c880008407327400041fd85ce00020fcc7af000107de44d800083c7084c00041df84fe00020eec4190001075e3df800083ab0bfc00041cf858200020e5c4390001071e3258000837f09cc00041bd868e00020dcc819000106d62288000835f19e400041a98a4a00020c5c18b000106960d2800083470d6c000419f8be600020ccc71b0001007600e81f683271694000418d85fa00020c0c9af000105f600e8cca82f706fc000417592fa00020b8cc95000105be4a8800082cb239c0004161945600020afc01d16b9056e00e8afc82b300743234155803a165a0a9c8290001051640e800082831944000413f837a0002099c5bd000104b62fe8000824300741df411f8cc6000208bc5bf000104262ce8000820f166c00040f58a8e0002077c5ff000103a632b800081ab1be400040d18786000205ec3c5000102e6300800081631bf400040ad852e0fd2053c349063d029624b80008147210c000409196a60002030c00108a210f40ed8359050612dc0238ac8803b169c000c01d0172000400e8c9f00c1010e0c889068003010c000801c80ef2e5c058406d89ea24fa030c06d00c2214a000c001017901b6021801d000221444e78043003a00044288937008601dc4278091003a0004428819510be01b44248ad110ce04244eb83ed06f60df426282fb030101b6048804305a6217c00e836500da035443380a3006a218a048c043003a000442888f315a2219c49b806d90be140c65f862d0c7e01b203bc01d000221440218937003a00044288043139e217c42780a500ee140c0488cbf105e1894316863f19460074000885110be010c431885913ae0c14220858b0bd21b1c3d68671089a029a052c85f00ee140c65f862d0c7e01b4479407780ee219a051c85f0c6a189c036c2d3003a1c7402183651536164c13480ac80c300741e380a5032a1304051804319f610cc43189d707e60184187806c80c30294051804319f610cc43180c910be21240c98060815b068c07440a5808624dc0528863008602944e7884f014620bc42f803f097e0e5c4eb844101a213942858125148a1b1c2f284790ce2162c2e585cd0b620f2c0e883b507d602b44e940d1888200fc25f81f50ac6264c2c585e9152e16c431283b50d8e19c4505835d0b9502b65cb82af02ca1882052c85f014635fc05240a3803a0f1c051804310be33ec31989cf0685028e051883680db25c451e806d0d6d028e05183c70039028e43180ad10c6010c40188f3105e110425f86030bbe05f409285cf0ac6264c2a1815910b20f4c05180d107e102f649b88508173000442880a5808633ea03bc043003a0004568885080d714041d940558626008c68c82f28087217c03b801d183a0154433801d000221440358d790172010c42f80770c6e0a74125802b04922afc00e82d3044608943fb836918f230e2021c85f00ee18dc14e824b0056092455f884b0bda00741688201135616d40e781cb140a2c7405e82330f821f0c47687890ef6010c1fb8b390032029407a815b020e0502035c07710be18dc090405580aa01a4479883710ce0074000885100ee217c03583330a2e213c1b28cdd01de354425781b910b103be25f882f01de06543c889c311ee0902035c0b900d223cc08f806b01923454154885880d720dc479811f003a0004428882f0f2221645728d7880ab214c433807710be337408b806b00a9046e01183a880ab00740008851106e27dc479811b00aa20ba08dc00110a2065419989c31562213a035c83700ee217c05c88f310a633744fb8d2b10b201ac08d4117906e01dc42f88f310a633744fb801d00022144077806b00ab015442c8c231af22a6c0cf895680ab007442f844b1012354462c835f0952278c29d836b00a901ae429806b022d)) (q (ReplayFast.packedGroup 6 0x1ba42fc804702660202006c4c5000a040c0ca830f1a3200040498005032a075426281a900020cdc5d982430282178c0618177008e02b41fe840a800f0014034800110a60bb427a8007078e214414c8917073a2fe44e6800d02c61c140ff404586e60502019c32b0009004600181a910ce0004002806910a6004401983c710a2023404a886313720a9c54c83a5069a04c40228503122e213c48a83b500ca020626288310102012a032c005016e01043378104808b0014034808d10c60a9c1d281a9012a26e4064800500d222344278b210f66013402580b7008219bc07d800a808302dc0ab4033800a2ecc2628001061e040c2fc81951a32011c02282bf0886024c019806e8023000c433800500d20004429800710a2004469588591afa087443140118002026c42940078002214c002814118760dca001c867000a01a40fa800110a620bc008870f0006001c65188f510b218ec1e8804110c5001e001882f0002214c00280690e1e1b8c3778101085200fc14a81170c760a74631873f0492092c1fa803d00761394427843510b2001c2c140038dda1b8c08084290352001404280dd10c6213c00180a7007a06640cf401190ce0404002882f0002214c0888011194621640be8c230bee07ac0054011905e0004429800500d20404214803f00ca18ec14e8c630492092c1b983f5007610044278859000f14bc112844b095223e4008800680cb04042148295000220bc01f885310c611041fa884f01a221640328a3504be13942c1852f17f61d841e780a1013a1f7447780f708962cb414d87fe81a311040e782d507d203441ff411182020014214882f0002214c088812306e6098416b4123800201b654788528007000438b82d3020220bc0d4803f10a6258c314863900da04bc3f483f710b21f5c22588f90dc204840018154822f06a40da8863088205840e783ff085a23444c34111926e10a2080c82f0002039662f885281bb00140da81e7038206640cf83fe8183070c0494095836a0dfc0cd403785ca084a002c095000a030401b811f0352131402d812b07fe0f2406e813f0312059c04840c1806e03044288867000a02ac431884901be00140608851006e219c05588631092031609b884f111a18ec0b940c190ce03040028095032a00dc00081b50352131406d80c50a5a034421288450836045c00f83d70dc6032c0a540db86920a2416e83668183001404a8195006e02ac43184c5014a24dc31d80c509ca10ec39f803d07fe1c5c1e480c0818b00dc00280570e06032c21a807b07fd0296144842d0b01025601b8849000a06d40d48393035200044178849007e214c0da81e510b100de00283c7012a02940ca8ad30002214c42481a9098a031406d803709ca143442c81710896292c0d740db86661604427852f05b502964178005012a077c06a8001036a029427280e5006e07841e88c23118a036c37b40a5835200141e38095006a077c06a8849036a0ccc3a7884f02460d9429f409590ce1c44000885310920b440888095109e0d9445a891709da040204ac3c712be05241e38863014a11e410a8095000a06d4220820d031e0c040e7897506ea053c1ff81610dd21b8c0d6832c8293212416887110002214c2648149109e0d9445a8917020313fc4ab81010e7505261e3895f078e001443184790676029643183c7000a0004429882f07ea140c05280e48223219c0888149109e269404841498e2215ac1e34111878e218c163800513ee21240008853088208340888125042a20bc4c381470a5e202442c412b83be143414485810812101206ec3c901ba06cc0c4411f83be035408f891a818b06541898001075902ae1ac84410326073c05540a5835207a2046c35901ea126a042c44113ae03d4365406d836a308c34e4005818a00140ef80d5000206d40d481b900da02144c18687014a0f241ff408580da000442984f7018a00140a4819702e2260c046812b03c2021400541498002214c25384ad10b21e4441740a583520f4422e80a480db21240d0806d109e06a4062800503be00dc42c8ad3156e21441a78148834301b442781a9018a00140ef884901222b4c4288429069e1e4442c81498002214c253814910d6218a036c06d0002214c0d08037129101b60008853034213dc002806d1a5221620d0c9550009065e4fb89c1035d04ae22e81f8818b21240da81a9018a213c1b28ae510b20f4434640c5878e0ccc002406d83c22314095800a800b212403688510002214c002882f10ce03140cb88590f2203f441b4197800218320a4c03f036a0d640a4849303920f2c2078bfb069a0aaa062c86700da21441e388490002214c04d800110a606d406f8d2b10c6031442c406d8002214c43384f5109206d40cb806d145e218c1ac847902920724207834d03da1b8c0ee803c80db219c000806d10a5065e0008564829306d41ac8479096d01c6062807082570ba40fc40db893e02143dd40a5836a128c25c812a8003036c0004037836a06a43a940018292000401b810f125500060a480010456065c42880a5034a219c03488630fb2213a0cbc0b1036a0b841a081a10ded0526115800106e600dc0a0c30f17661922000c001029205020a6c1a901b9052e0cb804a829300dc0d3892a8003052c0a0822b0002052442888671092218c31d80df02e505260da80370982) (ReplayFast.packedGroup 6 0x34541164011843e36d40c0400d83be03a4175818b0fe60022003c867004e0094006803d00220654043830f06e6042c05381c5139e0ac415f87e71966001a008c001004e00f4008885300862164225802d001a00fc4248045106e33342f581d3086212142e886d5116900460068027007a009405181d70022212400080a3106e074c0d888630bd6344c1194045804a0654262800d0626046a021c025032a131400681ef0b02106c06d852c8023065418783730112042c0e289cf002100f60128027001a010c036402d80020094431803d005a0f4a021c1b1046900f601284c5001a144c220812d147e0b2426a852c805b04b42208c230a9625d43658139028e0852013c00d082e00940eb802d004e145401e83ff08ee00ee0718152804f0094013800c805b009400687111302009e104845b01cd00964338001004e0f4c012800d10b226fc016830f193e0dcc0218863052e05ec5d988cf001500b6016803909fa212451380430076218a021c21b098602f4058812d037a063429b82150d7a032c45183e68077000427e8431116204ec01989170f9900ce4ce8000805b20dc05189be804f219c0068025004e20dc0168033109100b6000802d10a613f424080c9086222c409d882d0e7a30bc48a8713081a1fa43eb87a513620482013c00d004a02e40118091193e0a5c0138862805b12f40518837005a00ce187801f01762ecc021402d800200e422b84fd1092074c16881830e7900ae0c780cb00c600ca013c0010626021c16381a7041607ca012c867004a0034417885902d212ac64f8be5109213f448b884f184e0d042978066804b0094433401b889a02bc239802b005a006c3ea8120804b0094072882e804b009c0068181096a00ec0228c9f06e60a5c431812d0062117c5d08025108901160f18114807712d405e830d01ce00be0588083017e0df41b988a30845009e000800d09fa00bc417884910a605a45c984ad102a280c36b844f089a034c007809f015e023c08c8121009e1f4c3eb87ab004e03e2017c001001a13f41cb8457096a00bc022803b105e212441b816905a2074c01c8931133a1b5447e82450e7d011600084b508ae327c60583cb007e078c4178849106e0b440e98039113a10c411d8205013e0dba01dc001096a115c4248863106e0b440e9812d01ea00e4498858902dd00be00684fd005e218c5178090805f02e40c0800d058e327c0178031072a0e0c604833e805f054422f400d8002003401784c5052a219c02680a5008a218c49b803b03ea17ac14e899d10920c3c1b981c517660c0c13b82cf0252015a01dc03b098a0a5441b80a900d209040948050809b24dc63180d710c5012e000884903a607fa022c513088204b402488a4805f0004006829510ce20bc49b80450096218c31d829d18c617ac01d899d10b22124053804d10a628d427f88f9165e0a34125815f160200ba026c4bf0a3205142c085870dda0f5c21a8443091a0ffa025c937105e011401f82950362110442983f5109e0b4c38b804d09ca049451a804b0419013600085870b061294611852f04be21645fd8761089602743708b2d13e6170c2e383208097216441f8974808b20dc034804510c618ec116896307ea00ec0bc404580d220dc14a81b10882177c09c82150b06150c1fa8178801b00340c38867126e09740258c3b008a279c431404b84ba212402589dd000222c4218813b012e0d3427a8a2f10c630ec09680c90e2e1cfc31286310c8a063c01983771a4e2164470838907c5012e12e81871866011e41b80230152080c4708d18808b00041b9830f010e033c07f401f861e02ec1c3801f10ed010605c88c6806725d4078804a801b00344338c5f105d003642988671a0a042449b89dd0e2e269439d88630c4a06f2004c10707fd00164dc804b088601ba001c03510c60a740ef80d515a611541e3842901c21d3c31281710512101445e8582800300240208003000a00cc00083c70852016c1a88466800300cc020800500d2000c004803510c60a7400088530666213c022862502e213240538099001a20ba022c00500d207d40208003038606a400481df01aa00043a7850d00162ecc0bb80c28067002400181df01aa2b4c22a83c7085213143a7812b02e10026020800500d20024428870700820014034800910a207d41e380030002214c0da81a903862554427803310c607ec02281cb001606740f5817c808b0014034800910a2010459089cd136a208c14c8263078e000c31281711ace13241148aaf10b900ce0ef81b500e20592004c00110a600240228d2b00650026020800500d2000c0048863053a000442982ed036a20bc256804509ee05a419a81a90396005c00a8625043205ac5748d2b049204d458a822100e9011656980028083000c0ef80d5000a08440208ad1078e10a43a7892900f605341c8822e80830004429804509ee01042148003042206d40d481cb02f6002c0ce882b10b1011655b800280832b4400140118fce001e08680408007219c002806905da06a40018011000e01141e388510156025414c88631372269431d884f073a27341a8813100ca0a64025804d099e2662022c00310ce00440038005008a00360028103061e13140ca8d1903aa06a4040800d0dde17e4023800b0282178c05681da81030014081830f098a065407580b70352))) (q (q (ReplayFast.packedGroup 6 0x1a009c0870022001c0ef800100d207d41a882e1002605b4035806101da2164196804700ca0c2a009c955000f0044043800100d20bb44338089109e001c4468043009a2a8c4e68bf91115001e0438011000201a404482ed166e2f745fc829310790006043802101aa077c0098007000201ec03e84550e9e05c403880a48003004442480210026000403988370d42077c06a802309ca24a43a6810702ea0ed4101804105d2112437b4023810e077c06a874f001a05c2009c0110002001c1508bdd004236940088001109221b4003c01100022124048805c80030044043802110920b444318165006a0004003883700720a6403a884f00aa08040ff8955069a1794009806100a2211442c803100fd001e04380010042218c01a802300c201ec00388588047021c07780d510c603a40b28653024e0d840ba802313221b0c10183e1042e01da000c0110042218c01a8849156e36fc427834f00c60002010c0111092219c01080df018900860088087004221241688863005a20dc046829900ea00cc025884f0bca004c02a8341088201c41a683f104c201b2046c087005700ac431402d8042021c016886280a7021c03e8863184607bc1ed80a508360ffa010c84900a6008202ec073106d014e008886700a6037c044827c8043219c424808d106e0084433404380220a6402e40218022010c618873d0e821c4c07e804302b21034010408d909200440218c310e7a1d0404887130c8a2512017c02f145d005e098801a800b001400b402583f60092044cb8d0049008648a8024800f001c010405393ce0092000c02500a60002043c007078d01260248016802b00544c1408588d60092041c489002d0206003810e80ff0054230407d81c2005a03dc00708cd01e6107800080ef346400b407596d20002039c5c9000101c6262801680df07c4000406d87a6000200fc01f036d01ae0b5802480cf20c400b40658d5a0002031c8b100010186695802480bf2ff4000405b94fe009202bc8b50049015644e800080a3238400b404f89ee0092026c1d10001011e05d8016808b02cc00b404389ea0092011c023002d006600f8018808311c4012403d802a118a01dc5eb000100e60e98000805f140c012402d802e012401682b7024a0832016c0170002110426281130afa07bc1e9402b802e03d4159820c804b214c00ac02b004a0052015c007002e000442883c710ce24ac471802b01be23cc01c82a7059a2a641d2817b02ba18ec689887f03a22662015c13d004b001c012885100561c1c00b80a3106d00ae1198016804b24ac00b401f8192005a00dc0010daa1c5c4968998802f001c2144011800e2142006c00107fa11d2003c011001a005c0038ad315a2006c04380c080370004003800d006a218c568802d002200340ca84c5002e0154003400d8022001c0ef801b010e0c3c006801f15a20dcc1618067008600bc0228490803f000400d8069001a218c2f58011000e0094429804700020c3c00f80bb0cce0644483890b0dea0724469803c804b000400688630cee006c0038025066606ec42c400d80360044003800d15a600ec4c1401b8002001c568802b003600b60c288368037006c015802d10a6001c0088ad31292000401183130172001c0ef80b51082017c0f9828507f500b6000800715a2212400880a3106e00e42e0402b800e006c4318ad3001a00ac4c1401b8002212400d802d0082196c41b40419092013442980070082011e1978858808300040088023062602e40fa801b0cee212400381df0902011c101866702fe0ad4020823700be148c03e807f0461006e00088490022001c00d87ef106d013600080110146003441b8863007217041194045861e02ec17d8285061100be00380d5017a130c451802f0ab1010e0bf806a805f0c3c0ef80d508ae00bc113800a807704b400380e9031e28f4187803a807b12f4524403b803e02ec33383b106120a14361401b90c60004096800701d20c4c01182c706a615d2008c0010022005c0038ad315a220bc01a81df01aa218c4298333109e0b4c00d80690bd60a743d381d1039a183c19c828d040e212c198891300762e5c27284ef0e9e189404c403b82b61e6406680788037000400380110666213c1698ad315a200fc00b8853006a218c4178849030a0cf442c860f00362a6c5a686770e3a0d940ec876302860c94079853d100a201c3ff879d0c7a1a2a00dc00703be308c0f78261119a032a00bc007002b047c0ef81d700c2251a008c00715a6005c417885309ee109c000800700222b4c00b885309ee20bc2568ad1007e05a4240802b10c6006c17680690bd62af406c8333002a213c03b8bda8037000442984f7105e12b40b48849030a034c2368a03013e006a015c00703be03a4096802a802f00040038ad315a20034417886302d200ec42c84ab1a2a23cc01c80d90666005400b884f01a6344c10781d1175d00ee0ef8457030200ec6da402783be035403940118022009a016cad1000d009e20b8ad3000d00460008007001a0044012886310b220bc034853509562b4c0b483290ae500960ef80d508ae0604288852100123682008c001001a0044012886310b221240638836804b00040068011000e218c01285e510921f8441b40258302148428881bf07fd003605e8007025a0032008c007002207d442c882f11e6) (ReplayFast.packedGroup 3 0x1bc005825904b6011400283910615005600a8dbf10cd00560088087000201a400782a70076004c176803f15320b341d281310036015a009c011000e0004034888d109e003c01d82a715322c841d2801f040d003e043802b000f004400080690026213c00a8079000e05b4027811d011600a444840078022004c427800100d2005414c80070076017c3f18a99004a081c19381c9069a1e2400c800f17660214185804710b1001e04380150026001c0ef800110c605940748653020e0e844f7823e802b0044003800100d2008400a80611afa218c0438001025a01440bd800b017e009c1c48395001210dc3084021956e)) (q (ReplayFast.packedGroup 2 0x140038863006a0202001c011010e000403480050532001c176803f001600ec00188670c761ae454c89cd040e016400b873a8017001c03e886300a601b4043812d088201c4041804907e2049403383710d8100160438007000201a40fa8013001e1a8400a884f00b6219c0ef811f001a0ffc1d0817b006e) (q (ReplayFast.packedGroup 1 0xc03d8011010e003c4338007023e007400080690016017c0e486a106820d44170830b008e01140068009007a1bda007c00b000a00bc001400b8006) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486805 : (runProg 6 (evenMask 217) (s2486805,get4 s2486805 0) p2486805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486805 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z992 u18 18) u28 28) u148 148),Z1905,(R u100 Z2689 100)⟩,⟨(R u74 (R u65 Z422 65) 74),(R u71 Z1171 71),Z2170,(R Z2829 u39 39)⟩,⟨Z632,Z1384,Z2347,(R u57 Z3010 57)⟩,⟨Z791,Z1588,(R Z2484 u128 128),Z3327⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3824,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1024,(R u101 Z1937 101),(R u101 Z2745 101)⟩,⟨Z500,Z1197,(R Z2221 u123 123),Z2859⟩,⟨(R u94 Z686 94),(R (R Z1468 u30 30) u157 157),Z2372,(R u57 Z3124 57)⟩,⟨Z811,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2529 121),Z3390⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4034,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1074 u69 69),(R u100 Z2054 100),Z2771⟩,⟨Z538,Z1223,Z2262,(R Z2906 u128 128)⟩,⟨(R Z728 u143 143),(R u94 Z1546 94),(R Z2408 u39 39),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u82 Z903 82),(R u100 Z1749 100),Z2594,Z3521⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z4159 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1132 7),(R u121 Z2109 121),Z2795⟩,⟨(R u74 Z576 74),(R u121 Z1274 121),(R u101 Z2317 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z765,Z1564,Z2435,(R (R Z3236 u64 64) u191 191)⟩,⟨Z947,(R u100 Z1855 100),(R Z2645 u123 123),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u37 Z1909 37),(R u37 Z2703 37)⟩,⟨(R u74 Z470 74),Z1177,Z2188,Z2834⟩,⟨(R Z646 u69 69),(R Z1392 u123 123),Z2353,(R u57 Z3014 57)⟩,⟨Z797,Z1592,Z2488,Z3353⟩⟩,⟨⟨⟨Z261,Z3855,Z261,Z261⟩,Z1032,Z1957,Z2755⟩,⟨Z512,Z1201,Z2227,Z2866⟩,⟨(R u94 (R u74 Z697 74) 94),(R u94 Z1475 94),Z2377,(R u121 Z3138 121)⟩,⟨(R (R Z833 u18 18) u145 145),(R u94 Z1634 94),Z2544,Z3430⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4047 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1098 u18 18) u30 30) u150 150),Z2064,Z2777⟩,⟨Z546,Z1227,Z2276,(R Z2910 u128 128)⟩,⟨(R u71 Z740 71),(R u94 (R Z1551 u90 90) 94),Z2414,(R u94 Z3202 94)⟩,⟨Z917,(R (R Z1763 u66 66) u97 97),Z2613,Z3550⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z4166 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1141 7),Z2128,Z2799⟩,⟨Z589,(R u121 Z1280 121),Z2332,(R u121 Z2934 121)⟩,⟨Z771,Z1569,Z2450,Z3253⟩,⟨Z956,(R u100 Z1865 100),Z2651,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1004,(R u37 Z1913 37),(R u37 Z2719 37)⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1186,(R Z2194 u171 171),Z2843⟩,⟨Z654,Z1428,Z2361,(R u57 Z3106 57)⟩,⟨Z801,Z1598,(R u57 Z2499 57),Z3373⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3958,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1046 u5 5),(R (R Z2033 u36 36) u39 39),Z2762⟩,⟨(R Z519 u3 3),Z1210,(R (R Z2249 u36 36) u60 60),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z713 7),(R u94 Z1529 94),Z2383,(R u121 Z3149 121)⟩,⟨(R u82 (R u65 Z847 65) 82),(R u94 Z1646 94),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3449⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4076 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 (R u82 Z1107 82) 94),(R u57 Z2076 57),Z2784⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u57 (R u26 Z1239 26) 57),(R u37 Z2296 37),(R u57 Z2921 57)⟩,⟨(R u71 Z748 71),Z1555,Z2421,Z3211⟩,⟨Z924,(R u100 Z1799 100),(R Z2618 u179 179),Z3613⟩⟩,⟨⟨Z386,(R u7 Z1149 7),(R (R (R Z2142 u10 10) u58 58) u170 170),Z2806⟩,⟨Z605,Z1360,Z2339,(R u121 Z2942 121)⟩,⟨Z776,Z1579,(R (R Z2459 u64 64) u176 176),(R (R Z3260 u123 123) u128 128)⟩,⟨(R Z966 u67 67),(R u100 Z1869 100),Z2674,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3816,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R u82 Z1008 82),(R u101 Z1932 101),(R u101 Z2734 101)⟩,⟨Z494,Z1193,Z2214,(R Z2855 u103 103)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R (R Z1444 u90 90) u124 124),Z2368,(R u57 Z3116 57)⟩,⟨Z805,Z1614,(R u121 Z2516 121),Z3384⟩⟩,⟨⟨⟨Z293,Z3997,Z293,Z293⟩,Z1056,(R u100 Z2050 100),Z2767⟩,⟨Z526,Z1217,(R u100 Z2254 100),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z720 7),(R u94 Z1536 94),Z2392,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z856 65),Z1731,(R u82 Z2577 82),Z3501⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4144 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 (R u82 Z1113 82) 94),(R u121 Z2096 121),Z2791⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u57 Z1248 57),(R u101 Z2310 101),(R u57 Z2925 57)⟩,⟨Z758,Z1559,(R Z2430 u103 103),(R (R Z3232 u64 64) u191 191)⟩,⟨Z935,(R u100 Z1848 100),Z2639,Z3641⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R u71 Z1163 71),(R u74 Z2152 74),Z2813⟩,⟨(R Z625 u5 5),(R (R Z1365 u28 28) u155 155),Z2343,(R u121 Z2977 121)⟩,⟨Z782,Z1583,Z2463,Z3319⟩,⟨Z977,(R u101 Z1891 101),Z2680,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z994 u18 18) u28 28) u148 148),(R u37 Z1906 37),(R u100 Z2692 100)⟩,⟨(R u65 Z424 65),(R u71 Z1172 71),Z2177,(R Z2830 u39 39)⟩,⟨Z635,(R Z1389 u123 123),Z2348,(R u57 Z3011 57)⟩,⟨Z794,Z1589,(R Z2485 u128 128),Z3328⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3825,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1025,(R u101 Z1938 101),Z2748⟩,⟨Z503,Z1198,(R Z2222 u123 123),Z2860⟩,⟨(R u94 Z688 94),(R (R Z1469 u30 30) u157 157),Z2373,(R u121 Z3132 121)⟩,⟨(R u1 Z823 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2532 121),Z3424⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4042,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1076,(R u100 Z2055 100),Z2772⟩,⟨(R Z540 u67 67),Z1224,(R u100 Z2264 100),(R Z2907 u128 128)⟩,⟨(R u71 Z733 71),(R u94 (R Z1547 u90 90) 94),Z2409,(R u94 Z3193 94)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u100 Z1750 100),Z2597,Z3524⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z4162 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1135 7),(R Z2112 u97 97),Z2796⟩,⟨Z578,(R u121 Z1276 121),Z2325,(R u121 Z2931 121)⟩,⟨Z768,Z1565,Z2439,(R Z3237 u191 191)⟩,⟨Z948,(R u100 Z1858 100),(R Z2646 u123 123),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3757,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u82 Z998 82),(R u37 Z1910 37),(R u37 Z2706 37)⟩,⟨(R u74 Z473 74),Z1182,(R Z2191 u171 171),Z2837⟩,⟨(R Z647 u69 69),(R Z1393 u123 123),Z2356,(R u57 Z3015 57)⟩,⟨Z798,Z1594,(R u57 Z2490 57),Z3357⟩⟩,⟨⟨⟨Z264,Z3866,Z264,Z264⟩,Z1034,Z2011,Z2757⟩,⟨(R Z514 u3 3),Z1202,Z2230,Z2869⟩,⟨Z705,(R u94 Z1476 94),Z2379,(R u121 Z3142 121)⟩,⟨(R u82 (R u65 Z840 65) 82),(R u94 Z1635 94),Z2547,Z3441⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4048,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R (R Z1102 u18 18) u30 30) u150 150),(R u57 Z2067 57),Z2780⟩,⟨Z551,Z1228,(R u37 Z2278 37),(R Z2911 u128 128)⟩,⟨(R u71 Z742 71),(R u94 (R Z1552 u90 90) 94),Z2415,(R u94 Z3203 94)⟩,⟨Z919,Z1765,(R Z2615 u179 179),Z3551⟩⟩,⟨⟨(R u71 Z368 71),(R u7 Z1143 7),(R (R Z2138 u58 58) u170 170),Z2802⟩,⟨Z597,(R Z1282 u90 90),Z2333,(R u121 Z2939 121)⟩,⟨Z772,Z1571,Z2453,Z3257⟩,⟨Z958,(R u100 Z1866 100),Z2654,Z3666⟩⟩⟩,⟨⟨⟨⟨Z141,Z3793,Z141,Z141⟩,Z1005,(R u37 Z1914 37),(R Z2722 u181 181)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1187,(R Z2195 u171 171),Z2845⟩,⟨Z656,Z1437,Z2365,(R u57 Z3110 57)⟩,⟨Z802,Z1600,(R u57 Z2503 57),Z3375⟩⟩,⟨⟨⟨Z287,Z3963,Z287,Z287⟩,(R Z1049 u5 5),(R (R Z2034 u36 36) u39 39),Z2764⟩,⟨Z522,Z1212,Z2250,(R Z2882 u184 184)⟩,⟨(R u7 Z714 7),(R u94 Z1530 94),Z2385,(R u121 Z3150 121)⟩,⟨(R u65 Z849 65),(R Z1657 u128 128),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3469⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4137 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u82 Z1109 82),(R u57 Z2080 57),Z2786⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u57 (R u26 Z1242 26) 57),(R Z2299 u173 173),(R u57 Z2922 57)⟩,⟨(R u71 Z749 71),Z1556,Z2424,Z3227⟩,⟨Z926,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2619 u179 179),Z3632⟩⟩,⟨⟨Z387,(R Z1151 u151 151),(R (R (R Z2143 u10 10) u58 58) u170 170),Z2807⟩,⟨Z609,Z1361,Z2340,(R u121 Z2943 121)⟩,⟨Z777,Z1580,(R (R Z2460 u64 64) u176 176),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z969 u67 67),(R u100 Z1870 100),(R u100 Z2676 100),Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3820,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z1016,(R u101 Z1933 101),(R u101 Z2738 101)⟩,⟨Z496,Z1194,(R Z2217 u123 123),(R Z2856 u103 103)⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),(R (R Z1446 u90 90) u124 124),Z2369,(R u57 Z3117 57)⟩,⟨Z807,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2519 121),Z3385⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4000,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1058,Z2051,Z2768⟩,⟨Z529,Z1219,Z2256,Z2886⟩,⟨(R u7 Z722 7),(R u94 Z1540 94),Z2401,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u82 Z891 82),Z1732,(R u82 Z2586 82),Z3503⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4150 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 (R u82 Z1119 82) 94),(R u121 Z2100 121),Z2792⟩,⟨(R u74 Z573 74),(R u57 Z1251 57),(R u101 Z2311 101),(R u57 Z2926 57)⟩,⟨Z759,Z1560,(R Z2432 u103 103),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z940 u3 3),(R u100 Z1849 100),(R Z2641 u123 123),Z3642⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u71 Z1165 71),(R u74 Z2158 74),Z2815⟩,⟨Z626,Z1372,Z2344,(R u121 Z2978 121)⟩,⟨Z787,Z1584,Z2465,Z3321⟩,⟨Z980,(R u101 Z1892 101),(R u100 Z2683 100),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1907 37),(R Z2695 u124 124)⟩,⟨(R u65 Z427 65),(R u71 Z1174 71),Z2179,(R Z2832 u39 39)⟩,⟨Z637,(R Z1390 u123 123),Z2349,(R u57 Z3012 57)⟩,⟨Z795,Z1590,(R Z2486 u128 128),Z3351⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3853,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1028,(R u101 Z1939 101),Z2753⟩,⟨Z505,Z1199,Z2223,Z2863⟩,⟨(R u94 (R u74 Z690 74) 94),(R (R Z1470 u30 30) u157 157),Z2374,(R u121 Z3136 121)⟩,⟨(R u1 Z827 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2537 u97 97),Z3425⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4045,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1092,(R u100 Z2056 100),Z2773⟩,⟨(R Z541 u67 67),Z1225,(R u100 Z2267 100),Z2908⟩,⟨(R u71 Z736 71),(R u94 (R Z1548 u90 90) 94),Z2411,(R u94 Z3194 94)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u100 Z1752 100),Z2604,Z3525⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4163,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),Z2117,Z2797⟩,⟨(R u74 Z583 74),(R u121 Z1277 121),Z2329,(R u121 Z2932 121)⟩,⟨Z769,Z1566,Z2442,Z3251⟩,⟨Z952,(R u100 Z1859 100),Z2647,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1001,(R u37 Z1911 37),(R u37 Z2710 37)⟩,⟨(R u74 Z479 74),Z1183,(R Z2192 u171 171),Z2839⟩,⟨(R Z650 u69 69),Z1425,Z2358,(R Z3024 u60 60)⟩,⟨Z799,Z1595,(R u57 Z2493 57),Z3359⟩⟩,⟨⟨⟨Z267,Z3868,Z267,Z267⟩,Z1038,Z2025,Z2758⟩,⟨(R Z515 u3 3),Z1205,Z2236,Z2875⟩,⟨(R u7 Z707 7),Z1499,Z2380,(R u121 Z3143 121)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u94 Z1643 94),Z2553,Z3443⟩⟩,⟨⟨⟨Z334,Z4058,Z334,Z334⟩,(R u82 Z1103 82),(R u57 Z2070 57),Z2781⟩,⟨Z555,Z1229,(R u37 Z2285 37),(R u57 Z2919 57)⟩,⟨(R u71 Z745 71),Z1553,Z2418,(R u94 Z3204 94)⟩,⟨Z921,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R Z2616 u179 179),Z3610⟩⟩,⟨⟨(R u71 Z369 71),(R u7 Z1146 7),(R (R (R Z2140 u10 10) u58 58) u170 170),Z2803⟩,⟨Z599,Z1341,Z2335,(R u121 Z2940 121)⟩,⟨Z774,Z1572,(R Z2457 u176 176),(R (R Z3258 u123 123) u128 128)⟩,⟨Z961,(R u100 Z1867 100),Z2660,Z3668⟩⟩⟩,⟨⟨⟨⟨Z155,Z3794,Z155,Z155⟩,Z1006,(R u37 Z1915 37),(R u101 Z2729 101)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1189,(R Z2196 u171 171),Z2847⟩,⟨Z667,(R (R Z1442 u90 90) u124 124),Z2366,(R u57 Z3111 57)⟩,⟨Z803,Z1603,(R u57 Z2506 57),Z3378⟩⟩,⟨⟨⟨Z288,(R (R Z3977 u60 60) u124 124),Z288,Z288⟩,Z1051,(R u100 Z2048 100),Z2765⟩,⟨Z523,Z1213,(R u100 Z2251 100),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u7 Z716 7),(R u94 Z1534 94),Z2388,Z3158⟩,⟨(R u65 Z851 65),Z1712,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3475⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4142,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1110 94),(R Z2086 u33 33),Z2788⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u57 (R u26 Z1244 26) 57),(R u101 Z2304 101),(R u57 Z2923 57)⟩,⟨(R u71 Z751 71),Z1557,Z2427,Z3230⟩,⟨Z928,(R u100 Z1845 100),Z2626,Z3633⟩⟩,⟨⟨(R u1 Z398 1),(R u71 Z1158 71),(R u74 Z2147 74),Z2808⟩,⟨Z612,(R (R Z1363 u28 28) u155 155),Z2341,(R u121 Z2944 121)⟩,⟨Z778,Z1581,(R (R Z2461 u64 64) u176 176),(R Z3263 u123 123)⟩,⟨Z970,(R u37 Z1885 37),Z2677,Z3694⟩⟩⟩,⟨⟨⟨⟨Z184,Z3822,Z184,Z184⟩,Z1021,(R u101 Z1934 101),(R u101 Z2740 101)⟩,⟨Z497,Z1195,(R Z2219 u123 123),(R Z2857 u103 103)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1447,Z2370,(R u57 Z3118 57)⟩,⟨Z808,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),Z3386⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4001,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1070 u69 69),Z2052,Z2769⟩,⟨Z531,Z1221,(R u100 Z2258 100),Z2888⟩,⟨(R u7 Z723 7),(R u94 Z1541 94),(R Z2404 u39 39),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u82 Z894 82),(R (R Z1734 u33 33) u36 36),(R u82 Z2587 82),Z3505⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 (R u82 Z1120 82) 94),(R u121 Z2102 121),Z2793⟩,⟨(R u74 Z574 74),(R u57 Z1253 57),(R u101 Z2313 101),(R u57 Z2927 57)⟩,⟨Z761,Z1562,(R Z2433 u103 103),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z943 u3 3),(R u100 Z1850 100),(R Z2642 u123 123),Z3644⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u71 Z1167 71),(R u74 Z2161 74),Z2817⟩,⟨Z628,Z1375,Z2345,(R u121 Z2980 121)⟩,⟨Z788,Z1585,(R Z2482 u128 128),Z3322⟩,⟨Z989,(R u101 Z1901 101),(R u100 Z2685 100),Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3754,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R (R Z996 u18 18) u28 28) u148 148),(R u37 Z1908 37),Z2700⟩,⟨(R u74 Z467 74),(R u71 Z1175 71),Z2183,Z2833⟩,⟨Z638,(R Z1391 u123 123),Z2351,(R u57 Z3013 57)⟩,⟨Z796,Z1591,(R Z2487 u128 128),Z3352⟩⟩,⟨⟨⟨Z259,Z3854,Z259,Z259⟩,Z1030,(R u101 Z1941 101),Z2754⟩,⟨Z509,Z1200,Z2224,Z2865⟩,⟨(R u94 Z694 94),(R (R Z1472 u30 30) u157 157),Z2375,(R u121 Z3137 121)⟩,⟨(R u1 Z830 1),(R u94 Z1633 94),Z2541,Z3427⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4046,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1097 u18 18) u30 30) u150 150),Z2057,Z2776⟩,⟨(R Z545 u67 67),Z1226,(R Z2272 u124 124),(R Z2909 u128 128)⟩,⟨(R u71 Z739 71),(R u94 (R Z1549 u90 90) 94),Z2412,Z3201⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z1755,Z2610,Z3545⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z4165 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),Z2119,Z2798⟩,⟨(R u74 Z584 74),(R u121 Z1279 121),Z2330,(R u121 Z2933 121)⟩,⟨Z770,Z1568,Z2444,Z3252⟩,⟨Z954,(R u100 Z1861 100),Z2648,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1002,(R u37 Z1912 37),(R u37 Z2716 37)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1184,(R Z2193 u171 171),Z2841⟩,⟨Z652,Z1426,Z2359,Z3105⟩,⟨Z800,Z1597,(R u57 Z2497 57),Z3372⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z3957 u60 60) u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1041,Z2031,Z2760⟩,⟨(R Z518 u3 3),Z1206,(R (R Z2248 u36 36) u60 60),Z2878⟩,⟨(R u7 Z710 7),(R u94 Z1528 94),Z2382,(R u121 Z3144 121)⟩,⟨(R u82 (R u65 Z845 65) 82),(R u94 Z1644 94),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3446⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4062 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 Z1104 94),(R u57 Z2074 57),Z2783⟩,⟨Z564,Z1231,(R u37 Z2291 37),(R u57 Z2920 57)⟩,⟨(R u71 Z746 71),Z1554,Z2420,(R Z3205 u128 128)⟩,⟨Z922,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R Z2617 u179 179),Z3612⟩⟩,⟨⟨(R u71 Z370 71),(R u7 Z1148 7),(R (R (R Z2141 u10 10) u58 58) u170 170),Z2804⟩,⟨Z602,Z1358,Z2336,(R u121 Z2941 121)⟩,⟨Z775,Z1577,(R (R Z2458 u64 64) u176 176),(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z964 u67 67),(R u100 Z1868 100),(R (R Z2668 u36 36) u60 60),Z3670⟩⟩⟩,⟨⟨⟨⟨Z158,Z3795,Z158,Z158⟩,(R u82 Z1007 82),(R Z1931 u166 166),(R u101 Z2732 101)⟩,⟨Z493,Z1191,Z2211,Z2850⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R (R Z1443 u90 90) u124 124),Z2367,(R u57 Z3112 57)⟩,⟨Z804,Z1606,(R Z2511 u33 33),Z3382⟩⟩,⟨⟨⟨Z289,(R (R Z3996 u60 60) u124 124),Z289,Z289⟩,Z1053,(R u100 Z2049 100),Z2766⟩,⟨Z525,Z1215,Z2253,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z719 7),(R u94 Z1535 94),Z2389,Z3166⟩,⟨(R u65 Z853 65),Z1729,(R u82 Z2574 82),Z3500⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4143,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 Z1111 94),(R u121 Z2093 121),Z2790⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 (R u26 Z1245 26) 57),(R u101 Z2307 101),(R u57 Z2924 57)⟩,⟨Z754,Z1558,(R Z2429 u103 103),Z3231⟩,⟨Z932,(R u100 Z1846 100),Z2632,Z3635⟩⟩,⟨⟨(R u1 Z402 1),(R u71 Z1161 71),(R u74 Z2150 74),Z2811⟩,⟨(R Z621 u5 5),(R (R Z1364 u28 28) u155 155),Z2342,(R (R u121 Z2945 121) u123 123)⟩,⟨Z780,Z1582,Z2462,Z3318⟩,⟨Z976,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u100 Z2679 100),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3823,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1023,(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨Z499,Z1196,(R Z2220 u123 123),(R Z2858 u103 103)⟩,⟨(R u94 Z681 94),Z1461,Z2371,(R u57 Z3123 57)⟩,⟨Z810,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121),Z3388⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4014 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1072 u69 69),Z2053,Z2770⟩,⟨Z535,Z1222,(R u100 Z2260 100),Z2889⟩,⟨(R u7 Z725 7),(R u94 Z1542 94),(R Z2406 u39 39),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u82 Z897 82),(R (R Z1735 u33 33) u36 36),Z2588,Z3519⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z4155 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1129,(R u121 Z2106 121),Z2794⟩,⟨(R u74 Z575 74),(R u57 Z1254 57),(R u101 Z2316 101),(R u57 Z2928 57)⟩,⟨Z764,Z1563,(R Z2434 u103 103),(R (R Z3235 u64 64) u191 191)⟩,⟨Z945,(R u100 Z1852 100),(R Z2644 u123 123),Z3645⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R u71 Z1169 71),Z2164,Z2824⟩,⟨Z629,Z1379,Z2346,(R (R Z2998 u90 90) u124 124)⟩,⟨Z790,Z1586,Z2483,Z3324⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2686,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486805 ok2486805)
