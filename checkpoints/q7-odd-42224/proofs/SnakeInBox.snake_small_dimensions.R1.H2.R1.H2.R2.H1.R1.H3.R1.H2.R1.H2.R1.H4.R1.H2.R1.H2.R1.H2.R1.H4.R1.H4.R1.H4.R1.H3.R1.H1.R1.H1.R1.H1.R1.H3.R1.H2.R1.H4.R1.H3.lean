import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2226074 : Store4 := (node (node (node (node (node (lf 1204359) (lf 131407143526599) (lf 126456722931776) (lf 1204359)) (node (lf 10805829787) (lf 2039929) (lf 10805829787) (lf 10805829787)) (node (lf 4362444829) (lf 3473761) (lf 4362444829) (lf 4362444829)) (node (lf 14430150867) (lf 105563585773596) (lf 14430150867) (lf 14430150867))) (node (node (lf 1302673) (lf 16712016103) (lf 13893173320) (lf 1302673)) (node (lf 15503646887) (lf 17114718399) (lf 15503646887) (lf 15503646887)) (node (lf 105015911309471) (lf 3449251) (lf 105015911309471) (lf 105015911309471)) (node (lf 999917878962077846) (lf 1597484) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 46731190542357) (lf 138554371817676) (lf 123159530176596) (lf 46731190542357)) (node (lf 12953460911) (lf 16980517057) (lf 12953460911) (lf 12953460911)) (node (lf 112163609419970) (lf 12483354682) (lf 112163609419970) (lf 112163609419970)) (node (lf 1810525) (lf 13893025846) (lf 1810525) (lf 1810525))) (node (node (lf 1253401) (lf 8892402629997261095088) (lf 136354475212896) (lf 1253401)) (node (lf 855784546461073558) (lf 3522841) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925315) (lf 100065759117336) (lf 1925315) (lf 1925315)) (node (lf 140202833862871) (lf 116560715481146) (lf 140202833862871) (lf 140202833862871)))) (node (node (node (lf 188423) (lf 1071983720075411622) (lf 139650862661696) (lf 188423)) (node (lf 12819095703) (lf 17114833147) (lf 12819095703) (lf 12819095703)) (node (lf 1423205655862673436) (lf 3424613) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 51132995510293) (lf 116558702215196) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 1695903) (lf 16712016073) (lf 136352864600136) (lf 1695903)) (node (lf 15637733513) (lf 17114833137) (lf 15637733513) (lf 15637733513)) (node (lf 4362592313) (lf 3219847) (lf 4362592313) (lf 4362592313)) (node (lf 136904298930391) (lf 14362001452) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 10537345173) (lf 69826572574767) (lf 136353669906516) (lf 10537345173)) (node (lf 1499315) (lf 16711950529) (lf 1499315) (lf 1499315)) (node (lf 7896134315035445444742) (lf 1695879) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332555767837) (lf 12214632502) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 720660063086346376) (lf 1728691) (lf 16912449636) (lf 720660063086346376)) (node (lf 66524816023577) (lf 3473729) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906480325) (lf 116558433779736) (lf 15906480325) (lf 15906480325)) (node (lf 1585320401457348688) (lf 126456320278586) (lf 1585320401457348688) (lf 1585320401457348688)))) (node (node (node (lf 1368199) (lf 57731273498697) (lf 14362894422) (lf 1368199)) (node (lf 35736342732825) (lf 16846250171) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356211743) (lf 3408241) (lf 35738356211743) (lf 35738356211743)) (node (lf 990910679573217476) (lf 126454307012636) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 10805715081) (lf 16040943787) (lf 15034081376) (lf 10805715081)) (node (lf 11745452199) (lf 17114800353) (lf 11745452199) (lf 11745452199)) (node (lf 581699) (lf 3473789) (lf 581699) (lf 581699)) (node (lf 136903762026697) (lf 16107044908) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 47832447000599) (lf 9372026984762365821102) (lf 126458199326806) (lf 47832447000599)) (node (lf 12282388627) (lf 3416479) (lf 12282388627) (lf 12282388627)) (node (lf 12101532530700077006856) (lf 1106020) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139103053717709) (lf 138550679928886) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 102815008792731) (lf 991319) (lf 139653412798566) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 3195211) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 126454038577176) (lf 778319) (lf 778319)) (node (lf 15101321377) (lf 139650460008506) (lf 15101321377) (lf 15101321377)))) (node (node (node (lf 13490135177) (lf 66527500738633) (lf 16107724912) (lf 13490135177)) (node (lf 106113677910169) (lf 139105000063196) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117051) (lf 3506545) (lf 140200686117051) (lf 140200686117051)) (node (lf 1761367) (lf 139648446742556) (lf 1761367) (lf 1761367))) (node (node (lf 10403111059) (lf 68727060930661) (lf 16644694136) (lf 10403111059)) (node (lf 16040583343) (lf 16980582641) (lf 16040583343) (lf 16040583343)) (node (lf 1859779) (lf 10470088732) (lf 1859779) (lf 1859779)) (node (lf 136903761928345) (lf 102266795671606) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 118209782161559) (lf 13577312605488510992432) (lf 139652339056726) (lf 118209782161559)) (node (lf 104465887019174) (lf 3326223) (lf 104465887019174) (lf 104465887019174)) (node (lf 1679555) (lf 16912539772) (lf 1679555) (lf 1679555)) (node (lf 69825498701915) (lf 13087752250) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1286173) (lf 1040439) (lf 138555109113976) (lf 1286173)) (node (lf 8389140539) (lf 3490133) (lf 8389140539) (lf 8389140539)) (node (lf 1827023) (lf 139648178307096) (lf 1827023) (lf 1827023)) (node (lf 195720318353509) (lf 116561118134336) (lf 195720318353509) (lf 195720318353509))))) (node (node (node (node (lf 1597587) (lf 1071984270166999206) (lf 131954281152576) (lf 1597587)) (node (lf 12819112095) (lf 206716307046456) (lf 12819112095) (lf 12819112095)) (node (lf 8389140525) (lf 3490145) (lf 8389140525) (lf 8389140525)) (node (lf 14295916691) (lf 13087506460) (lf 14295916691) (lf 14295916691))) (node (node (lf 1433745) (lf 15638257865) (lf 117661166649416) (lf 1433745)) (node (lf 127005875364007) (lf 17114587327) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551866551) (lf 3473785) (lf 140200551866551) (lf 140200551866551)) (node (lf 999917328870719638) (lf 13422362668) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 10268876947) (lf 1957999) (lf 14227898452) (lf 10268876947)) (node (lf 12953460881) (lf 16980385985) (lf 12953460881) (lf 12953460881)) (node (lf 1630279) (lf 12886007872) (lf 1630279) (lf 1630279)) (node (lf 53332555817045) (lf 116560447045686) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 10330428900450345598996) (lf 2056419) (lf 138553498501216) (lf 10330428900450345598996)) (node (lf 35737953558553) (lf 3195197) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925339) (lf 102264782405656) (lf 1925339) (lf 1925339)) (node (lf 8265145767599913156766) (lf 117660227125306) (lf 8265145767599913156766) (lf 8265145767599913156766)))) (node (node (node (lf 581639) (lf 1908841) (lf 13423370312) (lf 581639)) (node (lf 14966579351) (lf 16980599019) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 3457381) (lf 1564735) (lf 1564735)) (node (lf 186923151433796) (lf 117658213859356) (lf 186923151433796) (lf 186923151433796))) (node (node (lf 1695919) (lf 15906726115) (lf 138551887888456) (lf 1695919)) (node (lf 127555161342088) (lf 17114833121) (lf 127555161342088) (lf 127555161342088)) (node (lf 4362592305) (lf 3391869) (lf 4362592305) (lf 4362592305)) (node (lf 136903762043081) (lf 15033172012) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 14295441557) (lf 110621361574202983892762670) (lf 138552693194836) (lf 14295441557)) (node (lf 1532083) (lf 1144052860462170336) (lf 1532083) (lf 1532083)) (node (lf 8486430125394151096454) (lf 14228185172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68725987057693) (lf 126456051843126) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 972865490711134356) (lf 137454121795762) (lf 131956831289446) (lf 972865490711134356)) (node (lf 1531963) (lf 3342663) (lf 1531963) (lf 1531963)) (node (lf 15906611405) (lf 117657945423896) (lf 15906611405) (lf 15906611405)) (node (lf 1585320401457348640) (lf 131953878499386) (lf 1585320401457348640) (lf 1585320401457348640)))) (node (node (node (lf 1630343) (lf 62129454243913) (lf 15033983072) (lf 1630343)) (node (lf 53328528777241) (lf 16846119099) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956079) (lf 3441009) (lf 69823350956079) (lf 69823350956079)) (node (lf 990910679573217428) (lf 131951865233436) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 10134659219) (lf 15772442795) (lf 1695844) (lf 10134659219)) (node (lf 12819226795) (lf 17114800321) (lf 12819226795) (lf 12819226795)) (node (lf 1614019) (lf 3506557) (lf 1614019) (lf 1614019)) (node (lf 136903762026649) (lf 16643981356) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 84023517546408279781031942) (lf 9372022478413690945710) (lf 131955757547606) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 3514795) (lf 12550824083) (lf 12550824083)) (node (lf 119310502125705) (lf 15436144742) (lf 119310502125705) (lf 119310502125705)) (node (lf 139103053717661) (lf 139650191573046) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 102814874558611) (lf 991287) (lf 136355548954736) (lf 102814874558611)) (node (lf 1126002723126591642) (lf 3391829) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 909391) (lf 131951596797976) (lf 909391) (lf 909391)) (node (lf 15772475619) (lf 13087801408) (lf 15772475619) (lf 15772475619)))) (node (node (node (lf 13691388045) (lf 136905372803303) (lf 16644595832) (lf 13691388045)) (node (lf 106113677861009) (lf 2089087) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691372719) (lf 3539313) (lf 106115691372719) (lf 106115691372719)) (node (lf 119311441649815) (lf 12214255660) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 7748434236364146507923) (lf 62129722662957) (lf 16913129596) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 16980582625) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734412161093) (lf 1105964) (lf 46734412161093) (lf 46734412161093)) (node (lf 8265118743802991411352) (lf 105565330604086) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 118209782145171) (lf 13577312605488242360368) (lf 15033204832) (lf 118209782145171)) (node (lf 104465887019158) (lf 3326231) (lf 104465887019158) (lf 104465887019158)) (node (lf 1794253) (lf 17046757502) (lf 1794253) (lf 1794253)) (node (lf 69825498701911) (lf 109963645616186) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 990879889489084564) (lf 843863) (lf 139654620758136) (lf 990879889489084564)) (node (lf 3959791645) (lf 3342687) (lf 3959791645) (lf 3959791645)) (node (lf 1958095) (lf 10469343260) (lf 1958095) (lf 1958095)) (node (lf 1603340847951945796) (lf 117660629778496) (lf 1603340847951945796) (lf 1603340847951945796))))) (node (node (node (node (lf 13020315782) (lf 1044962122311188646) (lf 136352327729216) (lf 13020315782)) (node (lf 10671579287) (lf 16712016089) (lf 10671579287) (lf 10671579287)) (node (lf 8389140509) (lf 3514795) (lf 8389140509) (lf 8389140509)) (node (lf 14698602707) (lf 109961632350236) (lf 14698602707) (lf 14698602707))) (node (node (lf 1302663) (lf 136905372803273) (lf 13422592072) (lf 1302663)) (node (lf 1368201) (lf 1148555359906676926) (lf 1368201) (lf 1368201)) (node (lf 9371810785588751483038) (lf 3506553) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136903762043093) (lf 1695788) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 10537312403) (lf 69826572574827) (lf 126458065109076) (lf 10537312403)) (node (lf 16174817457) (lf 16712081633) (lf 16174817457) (lf 16174817457)) (node (lf 98531217821735768159698950) (lf 1597575) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332555767885) (lf 117659958689846) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 10330428900450345598984) (lf 2056371) (lf 139653010145376) (lf 10330428900450345598984)) (node (lf 66524816023607) (lf 3350935) (lf 66524816023607) (lf 66524816023607)) (node (lf 1053962173398220994) (lf 105563317338136) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9371954918371161129118) (lf 123157785346106) (lf 9371954918371161129118) (lf 9371954918371161129118)))) (node (node (node (lf 1122439) (lf 62129454243941) (lf 1695939) (lf 1122439)) (node (lf 14966841503) (lf 16980598971) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 3506533) (lf 35738356244535) (lf 35738356244535)) (node (lf 186923151433748) (lf 123155772080156) (lf 186923151433748) (lf 186923151433748))) (node (node (lf 927837191354318982) (lf 16040943843) (lf 14228774996) (lf 927837191354318982)) (node (lf 15704899755) (lf 17114833089) (lf 15704899755) (lf 15704899755)) (node (lf 4362592289) (lf 3416479) (lf 4362592289) (lf 4362592289)) (node (lf 119311441666201) (lf 819244) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 14295474325) (lf 140203907735783) (lf 139652204838996) (lf 14295474325)) (node (lf 1466515) (lf 1144052859925168320) (lf 1466515) (lf 1466515)) (node (lf 8486466157489704943750) (lf 14362402902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68725718556701) (lf 131953610063926) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 972861642219094152) (lf 1040505) (lf 136354877866086) (lf 972861642219094152)) (node (lf 855786745484361882) (lf 3424585) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 663631) (lf 123155503644696) (lf 663631) (lf 663631)) (node (lf 1585320401457250336) (lf 136351925076026) (lf 1585320401457250336) (lf 1585320401457250336)))) (node (node (node (lf 40133852274697) (lf 66528037642341) (lf 1597540) (lf 40133852274697)) (node (lf 53330676293661) (lf 2072701) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405495) (lf 3457393) (lf 106115691405495) (lf 106115691405495)) (node (lf 972894631594852500) (lf 136349911810076) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 10403094675) (lf 1941613) (lf 15436734566) (lf 10403094675)) (node (lf 16040452267) (lf 17114734785) (lf 16040452267) (lf 16040452267)) (node (lf 1630403) (lf 3408255) (lf 1630403) (lf 1630403)) (node (lf 136904298930377) (lf 16912449580) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 100615582834835) (lf 1974385) (lf 136353804124246) (lf 100615582834835)) (node (lf 1458324) (lf 3547567) (lf 1458324) (lf 1458324)) (node (lf 12175328519692063703106) (lf 16107233392) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 8265136760400524181660) (lf 105565599039546) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 120409073885339) (lf 1040487) (lf 138554572243056) (lf 120409073885339)) (node (lf 4362559533) (lf 3424597) (lf 4362559533) (lf 4362559533)) (node (lf 1712335) (lf 136349643374616) (lf 1712335) (lf 1712335)) (node (lf 128658297348290) (lf 109964048269376) (lf 128658297348290) (lf 128658297348290)))) (node (node (node (lf 9961593105864873607174) (lf 16175145191) (lf 16913031292) (lf 9961593105864873607174)) (node (lf 8265006124671624741008) (lf 69826438225983) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691372703) (lf 3408249) (lf 106115691372703) (lf 106115691372703)) (node (lf 999917878962176198) (lf 12482723884) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 1220629) (lf 68727060930605) (lf 17047347326) (lf 1220629)) (node (lf 62126769446957) (lf 16980582593) (lf 62126769446957) (lf 62126769446957)) (node (lf 55531042054213) (lf 12214919222) (lf 55531042054213) (lf 55531042054213)) (node (lf 9150593986187843240088) (lf 13087719478) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 118209782210711) (lf 13577312604388730732592) (lf 126458870415456) (lf 118209782210711)) (node (lf 100617260679318) (lf 3424537) (lf 100617260679318) (lf 100617260679318)) (node (lf 1925325) (lf 85772107743256) (lf 1925325) (lf 1925325)) (node (lf 69825498701855) (lf 12482895930) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 990878240020267148) (lf 843831) (lf 139654889193596) (lf 990878240020267148)) (node (lf 8389091373) (lf 3408225) (lf 8389091373) (lf 8389091373)) (node (lf 62128917192777) (lf 100066027552796) (lf 62128917192777) (lf 62128917192777)) (node (lf 1892455) (lf 123158187999296) (lf 1892455) (lf 1892455))))) (node (node (node (node (lf 73735) (lf 1071984270166769830) (lf 138551351017536) (lf 73735)) (node (lf 14966579355) (lf 16712007896) (lf 14966579355) (lf 14966579355)) (node (lf 8388976669) (lf 3391845) (lf 8388976669) (lf 8388976669)) (node (lf 14430134419) (lf 13892812828) (lf 14430134419) (lf 14430134419))) (node (node (lf 1433735) (lf 16712081641) (lf 126457259802696) (lf 1433735)) (node (lf 1908903) (lf 17114833145) (lf 1908903) (lf 1908903)) (node (lf 1581121) (lf 3539321) (lf 1581121) (lf 1581121)) (node (lf 119311441764505) (lf 14227767340) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 14295408787) (lf 69826572574823) (lf 131955623329876) (lf 14295408787)) (node (lf 1080969475564880016) (lf 16712081601) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 127008023060679) (lf 13422878792) (lf 127008023060679) (lf 127008023060679)) (node (lf 68725987057749) (lf 123157516910646) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 10330428900450345582600) (lf 1859763) (lf 16643981412) (lf 10330428900450345582600)) (node (lf 66524279136281) (lf 3440961) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832738501) (lf 13087473688) (lf 14832738501) (lf 14832738501)) (node (lf 1843297) (lf 12483067962) (lf 1843297) (lf 1843297)))) (node (node (node (lf 1237127) (lf 66527500755045) (lf 14228676692) (lf 1237127)) (node (lf 53328528793625) (lf 17114816699) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356211759) (lf 3342703) (lf 35738356211759) (lf 35738356211759)) (node (lf 1531274456545656852) (lf 10469802012) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 10805715085) (lf 16846282987) (lf 14362992726) (lf 10805715085)) (node (lf 12819243183) (lf 17114800369) (lf 12819243183) (lf 12819243183)) (node (lf 11806208975238511067168) (lf 3441021) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 136903762043033) (lf 15435874348) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 954848893111279762) (lf 132507192058031) (lf 14362116182) (lf 954848893111279762)) (node (lf 12550856883) (lf 3350935) (lf 12550856883) (lf 12550856883)) (node (lf 12101532530700077023300) (lf 15033491552) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 139103053766869) (lf 136351656640566) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 972865490711134344) (lf 991335) (lf 138553901154406) (lf 972865490711134344)) (node (lf 1126004372998078634) (lf 3457353) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 647239) (lf 10201366552) (lf 647239) (lf 647239)) (node (lf 1585320401323032608) (lf 138550948364346) (lf 1585320401323032608) (lf 1585320401323032608)))) (node (node (node (lf 10268844169) (lf 62129454227529) (lf 15436636262) (lf 10268844169)) (node (lf 53330676293657) (lf 208915598770268) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405487) (lf 3482023) (lf 106115691405487) (lf 106115691405487)) (node (lf 990909030104334484) (lf 138548935098396) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 14161191059) (lf 62129722712165) (lf 16107823216) (lf 14161191059)) (node (lf 12819226791) (lf 17114603713) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 10201653272) (lf 1728707) (lf 1728707)) (node (lf 136904298930329) (lf 17046683692) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 100615985504407) (lf 13577312605488510992464) (lf 138552827412566) (lf 100615985504407)) (node (lf 855784546461073558) (lf 3211535) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1695949) (lf 16644104312) (lf 1695949) (lf 1695949)) (node (lf 1826911) (lf 12482797626) (lf 1826911) (lf 1826911))) (node (node (lf 981871590655615122) (lf 1040471) (lf 139654083887216) (lf 981871590655615122)) (node (lf 4362559517) (lf 3473749) (lf 4362559517) (lf 4362559517)) (node (lf 1695943) (lf 138548666662936) (lf 1695943) (lf 1695943)) (node (lf 1603340847951945796) (lf 13893107776) (lf 1603340847951945796) (lf 1603340847951945796)))) (node (node (node (lf 1187975) (lf 136904835915977) (lf 17047249022) (lf 1187975)) (node (lf 12282355879) (lf 1720444884026638398) (lf 12282355879) (lf 12282355879)) (node (lf 140200686117047) (lf 3424633) (lf 140200686117047) (lf 140200686117047)) (node (lf 972895731106496662) (lf 12885426220) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 46730922074131) (lf 131957302051020) (lf 117661971955796) (lf 46730922074131)) (node (lf 62126769446929) (lf 16980517089) (lf 62126769446929) (lf 62126769446929)) (node (lf 117111747322053) (lf 12482723847) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070875) (lf 109963377180726) (lf 14967070875) (lf 14967070875))) (node (node (lf 7895918115861830975622) (lf 16175194289) (lf 131956428636256) (lf 7895918115861830975622)) (node (lf 104465886920854) (lf 3490073) (lf 104465886920854) (lf 104465886920854)) (node (lf 1925327) (lf 10200907800) (lf 1925327) (lf 1925327)) (node (lf 105785658223678075989245982) (lf 13893058618) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 4228112407) (lf 712759) (lf 4228112407) (lf 4228112407)) (node (lf 8389091357) (lf 3440993) (lf 8389091357) (lf 8389091357)) (node (lf 62128917192721) (lf 102265050841116) (lf 62128917192721) (lf 62128917192721)) (node (lf 128108608413863) (lf 12885721152) (lf 128108608413863) (lf 128108608413863))))))
set_option maxRecDepth 524288 in
private def p2226074 : Prog := (q (q (ReplayFast.packedGroup 6 0xf6c0a4814f034a04f41f040bb8356020613b83e280cf028413c83b8802b07b403383008017064415d82a709ca06ac0d283db07c2054415d83e505720fac15383f1032213940d583db034a0f8415e83d5035e0d8c04b801504ea002a033c20f017d002e1ee83d7067e019c0be81dd03b6020417480bb0016053c1258313017f096c05e839c8177044c05d812e81030204107814f04b602ec005406782fa07740ed8247049209140058155038a04ec0f784f1029d00560be8097017e0054033825b053a12240a8c13d07cd019e18d831306320b54125830302a2019a0c8c2a7050e0fc4110827507d106060c0819089f3012406a44f783e609aa12cc23b04b113d6243818c893b05f4020809303921272279c09300c513c6040830089df123c1dc44ed81f213b20cec1a5033902c605880ac81a7034c03980f0896f033c25b4219823a036406d80a304310b5e16b82fe89db040c1ce44eb87b201fc06680d4896b0dec253c18905c9128e02d8187096907ee18481fa883f0e44022831685b70b6c17d441d808a0ca220dc2b504da0fc216fc0cd066d08de08f80da83bf0e34022834a82e3033419d408f83be08dc0b8407f808a0f62032c08f00fe0b7a004c045066d001e004800700c9106615682c308c9105e251840882e70aac154845e82db05b40b9825a882b04dc09c826a882701141a44237846e07e20e1c1c30319104613b8454881b0ef422e43f3833603721dec041039206320ecc1ab043e0a1a0aac1d903ba05521d0c2bd054e10221c1c04506890d9e11d84ca831303341b3415182a206240f742d980060c520b7c2bd05760ff2005c16f05b2002a1aac34f06a30dec07a837e869f03dc080839c82d70b3c17d416982d605a40cb434d8266065a014c025005100161aa800486970d3c206434986b20fca1a2c35707790cee19e83a086730d0c1c143298696129a190c34d06510c5e1a98320862b0ce418b42ef86a20c52176c35b05dd0b9619d82ec837f05dc0df41658692059209ac013026905360bb814c829305dc0a4414b82ee052a098c34905c9002e0b78131001505961a281648007000c0b2400588320012206c41300090fce20e8004877b106c00243a1877a00121c1c3f300090ca620880048643105c00243178706001218ac41500090bbe20f800485db0e8400242e5881a001209ac135000904de09b800482b3056400241338266001209cc13900090b6e17282da85c70ca4171424b86420bb2107c3170629020618b82ee805300a404041df841e07e20dfc135037d05c60b9824a828b05c40ef400b80160512029c00900a5138e09184ea80bf003c02f41e582f207920a0c133028109460bd825083eb04e40fa41e382f2078a0a6c1350299052609a814884a705ec129414b826a052a05ac0b509c5021e0bc808689d70a3c15244e980b6036a02ec05d01b50386007801101c1139e00b806880ef01dc07844e587ca0fc40ed83e2823b047408d802c89c708c40564185833e06840c281e489c311c413e83d289bf116413f83d289bb0e64196c101076d08d608183b68383070411a8298861706c418540b781ba036c05b832c81af029406b41f7827a07da198c1ab061708a414342e1852e0cc418542dd85fe135a16bc32105b90b5616a82e0803b0b5c00e44db809a0352269c0a101b10996144826508120a341f880f5076d09961448265057a134c23d426584ca0a2406a841f06b6001401980dd014211c415e826f08f5136601980d4891305f404b8151025e122417644d782fa07ba26ac05b01b9134e13983d2893b12740c744d180b2067a267c229099b06e414344cb827a085c0fd43058392063e09e818e85bf0a0c0318325060a0b7a264c0c901b9093602c80dc81db03bc0768293010a01da10cc0570059082e10c820b072508661418215071d082e1418219070a082c136826f04e209cc1cc839107160df412681470142081a10cc28304320e3a263c0bf02fe09720dfc14d04460522043c087037e079217ac32f02430c8417a407180e2048407844c5848e095a261c3770983040c1af44bf81ea0fba059c46302060eaa041c0c901a9020604080f101e6020c05944bd820e11e225dc12301b50d9e02280d4866f0cdc1b3800488ff0d3c209847e881f103c1a5847e89730e0c19c847e896f045406d40b3816600b225ac147033d12ce08083b286630c5c19842f786160c5c17b44b186ae106c23f440b813e046c06f432d810600b2188c311060f0cb418342d1860e0b44188825c868f102c1a3847e895f0d5420c847e895b0fcc1a1847e8957033402180d4893b07bc179c49d05e512a61d0833b08ff0014066847e894f103c00244a588160d1c002430986420c221ecc3d906820012251c2ab07f90bc606280aa835b06e40d6845482ab00740aa82d706520bc2250c0d901ba022402f4303860a0c0a24fc1b3050d0cae195849d865a0bf224dc181033d123624683108933033402380d4892f072404a81ea892b032406d4493851a09aa18fc321063d12460ed81ea891f032405080d9040a081c0f980b904a106760c0819c85d707340c642d985d60b3e00e82cf05b10be60d7842285a70b4c17c448d865a0caa245c31f09130c841734487865a0bca242c21d014202aa0b0c1610009120e1e48215079912061f680f5076511fe06a80430009) (q (ReplayFast.packedGroup 6 0x6fe026841c8013012400441a38832105a009c013037d052e009814a8017002c1f6405180a213ca0c9c43d00060bb20c7c18905d9045e0798117015905be06883448293045406780d8817f004c0a44095851a0a62023c167008e0924189404782ce0e7c19c80bf05be011c04a816f03d608ec06680d50312126401e818f03260c1417b84ca82cf038c1958101073502561e680e30805011e12a82c70572059c0238313012a06240c781050401063e1be80e30701025619d80e304c5011e04a82c5044e02fc14381bb0572011c0a8c4990691011e064825501aa011c0268263020a0c5204ac2270102054404a844d01920ca402d80dd014202ce13a8444812b0ae4040809508fa03241a4805b01ba028404fc27508dd02561638081012a08d42044095812a042c24a805b0459025605f80950192129402d80dd014209d4213409585720b1404a82550166071204ac2c7012a0cd424381c70192035401e818f07fe040c1d64095858a089c12a8081017e027c1218143045a0004068818700b6052c0d181d7010e00ec13a803d05b2025420f422d84aa06c4131409f844e020405f829f03ae09d404f814306a6052c18b8191830e016c0d1409f84ea097c0c880c90546027c129822f045a09ac0c383168547032406e805b062d064611384850142032414380dd00b6066c0c8414382860a1a0b3c2b906ee0b1c0b341eb87fe038c1e441938786038c1fc4081854e0acc040837702cf13041b240a7830604da042c1950326059c0a040818102029c04241dd801e004406e40a781920acc15380a701ba136415140858102088415882af05660a9c14d808503ba038c1e64085810a0c4a040c2b3054e02fc040831305e60922042c0bf05be09240718085078e0f241e5817d0472085c16881ea86270f44071840685e7038c1c342df87ea038c1df4081850e0acc15380c90546020406a42a38672096e1a481b182060b92040c2b10002011c01b8033037612540c282a30102068a09dc03901e1017e05080dc807300e402f4089811204ea05fc33103620dac12d827706f1025604a81c9017d0a8616f80d484b706c41598365054e130a0d8c25b03620e8415082b3082611f2150c249063506c612d83310362073613b83fa836308a41e28287036a0a8419883e1030a0c4c0d882f308ba073422d42f384ee071c179845087c309dc1f043c584b60f1420d831b05660e8423e441b878a096c12484138566091617680cd048a03521e2c331041b09e413b83c4836306c410643e183120c8212dc33104b60f82179c2f3089d0f8619083a9031204041c5425b81c6096c15383d707a20ed406482a701aa104c1edc101072d0f5e08281030969096e093827704b6032406a82ed076e0114080839882ab0a340aa432b86fa062419d42a185420cac13b81dc86570f5c19583db02060ec21edc3d706560abc11a43d784ee0a821c3c10307350a86198845305720a8422b434186620f12150c3310542040c1d4432b86560ae4157847c865711d4153847686370e842034319876a0a9c1db431385660af423e827708ad0c062268277087d073617981c7039a077e0ef808285fb09dc22842f384720b840f542e985d20b1c15e847485d3100c15c840683bb077420482af08050b6623582c708010a861fd82c708a50a761fc82bd08950a1619c849907f109fe24c82ec84c70ce4163800484bb110424c834a810b038c042425b8812038c1e9424b820e077a124c339073e033408380d5008a0e02122c3b705da041c022839881ff03fc07e84b4841b0e2408383a68403041c1cf40af83b602ba0fdc45704fe0f42057c093015d07ae11c81ea83db09e41b041eb841a07e20f4c27706d502fe05f81ea83bb0acc1638476838b0ff4163845e810b0e6c05e83cc80bf021402f419f81420884100819f0322097c05541ab81a213520cfc26703e6036415082508287028411081430406066c13380dc832300340508221027208120c2c221050e028406480dd001e06140cf819b0321067e05080c901ba003c11084a1099a05240c8c20504c610520c2c0c90142136406e4155819603c20a9c38705b1030e1f880ff0731030606180c1023a00b402b80de8227044c275835482270f5408983ef00160fb41f382c1042a0faa089c11307d6002c1f6821507cd044e089800b08360fb203fc00b05060fb2005c39d001601fc1f74151834a0a1a03fc10702a201fc1bf4151819a0f620a7c297091a13120a6c21b050d050e110820682770a8405c8124822713b41ea40bf89ea0bf2054c297065607a2046c0a900dd01760d0819f030a09a4046805c8017002c1f482a704ea0fc2057c1c9077a0bcc0f5407f80fe0352040c14d0356052a005c00b054e0ae415e83d501020f6c10f828703720d8c07180bf0772054c06480a10156036406e80af01120492040c06707ce0e7415c83eb042e020205fc3df01c613ba05dc0a10991020615c83eb057a0f5405e82bb07ca05f4153823b04ba0c4c18c830301020f8409e81fa81030f940d981a506c6139404b81ec80cf0884143400b83220a9c1f8806700160ae41f5821707cd00560cd82048017064414282bb057a0f5415c82a707e20fac1f2800b002a025c1b181af0101005600a817d00cf02ec1ed401583da0bfc12580150486091c1f480670682081c0a183e70176) (ReplayFast.packedGroup 6 0x6cc185800e804b0094207805c80db009414d805d010e112403681a7040d021e02e80250176021c05940bb836601b202ec02505360da41ba84c106ee0aec04581e8804b0a6c13a8279004a02ec1ba402584f209dc13a808d0536049c02e814d004a0ae409b405d84f209dc13a808d0536049c0a68025026e017404384c280bb059406081af050e0b14112814b00b904de064837308a604dc235414d83da0f3c0ff81f1079a06bc0a6408d84da02320aac0db038a016c20a40b9846607d204fc28d019603bc0aa809f01aa071401a8160813f02c406f408d82ea0234048c279079d023604f808d04ee09e41958341057602441df83c7077a072405c417582ea06541ca84b302eb032412a829b04ea05d40d280790106107c11080a100ce0fcc0bd41a5830a0686133839082eb0614060409f84aa09b413c829b024e027c0ff81f1079e088414f82cc813f09b413a829b013e081c2368125814206ac1a2409f84aa0a6c09380bf05360f5c04f408d83de09b413c829b011a07fc0f881a1079d023604681ef04da0a6c093802502ea0694092834e82eb07bc14d808d04da09d40ba408d83de09b413c82750536023405dc0bb040d02360f7829b024e02320f7c26d04f20a6c1b08165030a0dd20bac127004a04940058127004a03240ba80f703dd021e0438066817711b41e780590175023604681ff034207c2046c1850182023412141ef84120e4409bc1af050e00c409b81ee817f02fc16642a3832a0e520c0c18109f1084e2588374834b05d41ca40478426011a045c1a5011507be0d781ee817f0b1405f4071819e01c204dc09b09cd05c60648170801300240c6406381220104031429f83520a1a145c22b03e909a6019834483af075c1cb426782020eba12cc0bd04b1098e08183ae826f010c09b40bf8442019c05f817a84c302dc0c68037026d01de0b1829100ed097e1bb80e908f1095e07a83b483cb0f5c1da81d707b5073e0818376833b0114002418381aa060606682e481bb002c0aa818d006a0d12042c0730689012e25582ec803305440c684ec801f012c00c800f03060212045c0dd0662067424d808b03ca056c0e781410301090e0d78287044e0b32120c4b90482094c276424189560d22117c101076908b61cb822382060dea10fc1030765037606e8286842f0e14198838a832b06241a2419182020b920afc23b017a085c1b340f9876a03e41ce4133843e1332092c0cb051a064406a40b78196124a036c019016e003a00cc019001a012c0538084801f012c036800f026e04cc0ca40b7808601540364025801e00440128027038a057c092406b84f60fea02ec05900b900c602c806d00d600c405b421980860ce201dc03b0689084604180430641080609b834c8077034401d4191808610520c3c043068902e609082dc810f02841008221017100ee0c3805b0076021c0c8420d851613da104c39904ee0e2a103c41108f500ae050802a81330a3c069402d81360264016420388ee09dc229409f813e11f20f1c1e3054907fe270827504f20f2a0fbc40904f20eea0f8c20d09bd07b60f68378834306bc033408d836e019c02c8331050e052c26881a104d207c4046824c81bb0884114814a81730814103826701ba036402a80b9033d07be12681ff09a107360e68408818303040f5c27505f905961bc827506e1004e1048013040504d613380a1040a034409a400382ca000c09941d1819e12ea0e2c00f0022037a0e0c1c103d50306060847083830b241598464818309ec22c402b8056030202ec02b00b9062e0158218800700ac001411d8056047205bc02b016d05ee015848e805b00ac0164015802a03720bcc449072a074c23c415383a6073c0e8815282bf033c06e415788da089c235402b805610e40af827504f210d40c583c0805700ac21d817b04da0f7c21e82ad02ad031e110849e808f011c18882568157031c0554177838207ba0afc02b042210ea0abc26307ed04c606480d8805704c40bb8439048205dc21c802b065e0c242198157038900ae015815f052e08e4219415f82f210f40af83f7038e0adc21841c5805605dc21c82150472071411181f7084105e60bb826d087105de0af83f702f205dc164843082f3057c1fb82b3087905de0bb8277085d05de116802b02ee05e40ce842d086608bc1988420829f05f410981c7029d08be11c822e845b10d40af83f7056610f40c582790781062e0508221038905ee0bc817b04da09cc116843c822f045c07841758092020a09ec0cb09b5031609e823903160bd414b402b886e00ac06282c707ed031601584370572057c21d402b84be10ec0bd8175005610dc121826102be03141fb426381ea0e9212fc439086e0aa4136843c84a7032c27c4243887210dc10e824184de10d2098c42d093204c211ac04d0105013e0278082845f071c170804682af09bc139815682bf040c1d24157886a02841e0402b874a057c0ab8241086e00ac11783df058203d41fb422f851a032c0798131006a0352116c4e3078100ae015815f0159085e10b817d05a10846153843c817f06d40d480be840306bc0dc80be83d7102415883fc803701ec03e802f0035063606580d4807f00fc0c64075852601d407841d783120d220a1c221028507160bb817b040d02de0ee80b6808f08440fb402980c2011a010c0210051))) (q (q (ReplayFast.packedGroup 6 0x6a04cc1fd0181004e009801a812f031c00d4095833e006a048c1430035023e0c2801a8103076400d407f8316006a03ec0a3003501ee050801a80f3088400d4071840a006a02ec1fd03e9009e0f9801a803f121400d4011838e0312006c07106ae01e403d800d0442006c13e805c801b009c00f8011001a02aa03dc05d00f609e41ad407b80e20acc1ab407980e201ec1ad801500f20d0a03dc071055e0d5a03cc07106ae089c008800d05e101c6139805d867a05c40ee401b80fa11bc02e840100f6006c0e981a0803701ec03c807d08de01742008353012a01fc1c880710036029c0b4401b80f201fc1c8805d080201c400d8073062d01fe02e8267080101ee02e807b080101f602e8263080101ee03e844480f30fa402e840101ea0eba02ec3af00ba11b415e846f020e01e41c8405d80ba09cc1e5407983120c5a02ec0c900fe01741f481150106036c019831680bb017424c831680bb01ec1b8807f00f211bc04182ad08e20204222841f0586114422e840d01260724090805c8103020c03f808107d2045400e83168103107c07d83ae80ff100403f8445046a068203fc40100fb00041b8807b89560c5a03cc0fd075d01c60268049088a00041b8406580a61012031c21d026a134a02ec2ff0921014e12482e88063086402982a7039a07dc0d780c90061014e203839f052a041c0128253070100fe148826a8073056c0b1823e805f00541d982bd073d00960488407073e03f41ea402189320b9200ec0d109d1001e00382a70039001e0038064803b0094003c01d054e0074144829500f20004093806108920ecc0bc82ab01ea002c02680cb00ba0d1401080070139007604880010196062426d8328800f01cc0174001800200ec26e803b031e000601d80610002038c07481670192001c07b81050016007401f81d0800f001c00580f50969001e09180ba800300e41aa806300f200041558007012e077a003c039000e014c03884a680a7000403182a900a501c607a80bd022604bc245807e807300ec000826500c6048c03080cf01e2055401c40638002018c0388097055609cc1e3407180e2018c003825500f604bc173831f04e6120c141407b817a01d6139839a80e3000404f806280030004147807104ae0fba038c001051e13b2000c00100cb0384082822280030004048402f80fa00bc03d40018196000406a80cb008a1052000c00103620d62031c1e5054e0654012404180820baa029c19d0105001e01d8007065a001c01d839900a6020c02282ec80a7001c01d83d708fa099408583d3021a0fc406982ec800f04a4003403f81aa0a9c134401d8102097a003c1e5000e0a9c00e810b04e20e5407b80dc803b001c13881e5054e120408581e5054e02641a2400780760794132812d07ae0aac03880070196032401f83b900160f941bf83dd067e0072003c071000e0e2c08083a8800f042c0f28007007604da003c071000e00fe07b810d06f900760898041021e044414180bf063a0c9419183eb090e0c0c10781c3092e04f407c400783ca00ec155807100ea02d41418327063a0c9416a84870606001c1e3837d00820724031849700ca070c01f805305b60512003c1e500760f5c1558071025601d405a812d04ca0aa4141832705aa0c742438325060604940478323041e05b4003810f02220eac09e801d059e0b8c17d81090082125c0e18144811f0a0c191820f025605b4096832705aa001c1928303063a0c1c01d826502020df41c6810f022204f4167830f071e08ec0478258824b05cc1de8392816b027c10a83ad02020e3a04fc273013d01d6153802480e3079403880f5021a05c408583a9007604dc1cd40718076042c0f28265024a0324038815507c501c609280c90076042c0f282ab04ca01d4038813f016a078a09fc10b024a032401d81e5026f09940aa4125824a04da09ec17f02ee131a09bc00b04e60ee2092c10b03ca0264153812504e60cea092c03b06ae0994065841481f305ac0a240e1845e0e5a05ac0cb016a03ba04fc2a9079900e601c809e817f0aa41f740b1846202c205dc0cb01c202ec07880ef031a036401a8161016102ee1478291052602ec1ad8399032601140ac40bb851e020c1e9409181f2021e08184be810b12ac18a825307b100ee1368014804b12cc1ca4015810a02cc0428091004a021400a829b04ea081c05d846c804b0214224808d08e6021c00a802500c20a6c15f81bd04ea11b40a384b3072a0e0c01d40bb89460d12043c087010b021419880148117126412d4085853607c40c281ea800704fc0014015810a005413a827908da04941e74085802a104202ec04d010a01ea00ac05d002a0a6c15d808b00ba02ec00580f704ee03d41c5804d030502ee09e849900db064418a405d802a017415c80bf001601b405d808983120ca2036c127011a01b413a80c908d6050c269808900bd02fe0c680bf074e06fc0808388817f02340368275030a11aa02ec0150572017205dc0f7071102ce24c8344802b0054043c21f08f101b60468279079900561eb8151010e0094030829b024e09d413c806d037602cc22283c3002a02fa059c27904ea02341eb846f07a211d400ac21b0142050c06480150356093c0cf4087858a09d402e81a900db0a1c0338445011a055a02ec29b06020234101402580da024402e8025001f) (ReplayFast.packedGroup 6 0xa61ff808d00be00a41dd803d00d6019c04c805100c6031c020405180d6017c0098053093a041c0e483f5080e02041d0805107f501ae04b833100d502660228338812f09d41fa805307fe0704008831a811b03540668338800f074c0034045808a001a024c049000d01ce039800681130a6c071404b854a012a03ec0d1009501de08c804a80d3047c025405d8246012a02cc2a90095015e153804a80ab0acc025404f851e012a01ac035053900a60b38028809b00d41fc4029877600a40738404808f035c02540358112001c018c101002500be05e804a8037031400d402d809a001a00fc2b300370214002804b0502005400d82bd0061006e016801b00960a0400a806100be034c0178281006a004400f828704ea01e2017c035002608ec1408457035e133c215817d005e00de1238046806b01bc009828101fa041c02a800a805b006c042804b005a06e40d780dd0026001401b8425089e11a40be81db038e08f4054402d899e00b40258281002a034c018402d80ce006c027804b006a00b4212405584a6001a016c02d029d013e2348037857a0a040258015006100d604280048037103c00d804a805b08f4009401b84ea025a003c0bb000e0e540348035003600dc1bf80cb005a0e0404680e50732027c1be402d806e0dfc016835d000e0e54034804f019604540a484b7095601f402b80ed00ee02b2016c03706fe006c0348007072a000407380550701006e009801b072e001c1ca803504160c7411e8307005a0e3a02ac05d06f900d601a8381003608b201ac393006a0ad41cc40378036015201ac00704da0e5200dc05901d6006c0008008803701640348381051a032c0c68315006e00d400d811680b30d441c0809906fe0d4402c838081330b041c94069800e09bc1ca400781420e3c034838101320a0400a8399000e0d741c4809b099e0e1204dc085072600441538396813301a41c08281002a03141cc406981a6026404280690725026615e8396810b0abc1408255058e0214029409386ee0004225408f87ea0af4215407580ea110a028c09309220b5c028406d80da0cda020c00100a60fd420383390472132c0c4830d07020b4c020407580ea0ffa042c0150095001604c8393000a023c23a40058146021404d8403051a032c0c68005006a00dc04e8116813712bc04d8372813f048c04f4085810a11d404c808f07250216051828d031a001401a80370109026e000809a81470fac04c839301f6004a04cc1890009023e0838012810b032c05b80a301e5009e0138035022d00ee06b80bf06f200ec1b2407f831a002a03ac00106dd01be0cc81fb04f6023a02fc03106c9016602c839501a6016402f8397072a01a6050838f0712004410b82b304ee0e6202fc2bd0729016602f805581fe0e5a027c27306f900fe156804a805f019c23c402d842a07e2010c19702d20502009c01300ea008401683b7019208dc02782e4805b09b4009402b84ea027a010c02b00420e9a015c4a901d1006e013803e80270ecc009801b056600b200dc4b500aa004c015809300b20ed40e583b300360edc1d883330606135c248802f074501560158059076a072c00d83b1052e08e41d6402f86620ea2016c055073d004e009835e803700b41d940138766004c113822907620e8c1d6801b076e031418c8011001e0e9a00dc2750035004e1d9802f003601a41cf801304fa0e6a034c3b5075a0ecc0158015076e0abc24f83b1074e004426783a280370eb41d9806900360e8a034c3b3012e0e9c0158059076a004401683b080570ecc06280d3005501661d9802f854e00bc1db4055802a001c1db402d855e0b1c015c3b7002a0e7a011c07b0261005e1088013095a005c07b80f503020dea00bc059002e00ec02581d10739005e08080848027004c137802300b2102c00b802d00de01a40d78186804700ac02a80230689010e07d800a8057008c22a816f046e09dc23d4017814a005c05580de80470acc04c8012803f06b417c8428802700ac00f807b00fe008c064809f0086093408f80b501720944009407f819201fa05dc3890143126418a409b8176111a004c08506ba00241b1405f855a09b41cc405d80f60522027c0330105012e0258379009e000407c404f831e102404d804f08fa030c04184b700660bb2027c09b0192012c13f804f0106099401b803300be068c13580a100ba0a640ae80e08137026c07cc27f0899026e025837900020f4c122847d074209cc23d40438086015404d40e182c60382074c35f00020e7a071c1e7059503860f381d4817b078405e40dd836e02f206bc2ab0179034e16480bc81a30adc05e40c7857602f2062c2b1017902fe16180bc80c706d405e401f80c6007a05ec0bf017a092c1d5409b8192102c04d802d0156035c03440c18192017a05ec0bd01820ff400a846508fe001c1b640c1817a118415e8462817b11fc05e83fd06da000412e40bf81aa03341a540bd88c60ab4136846480c7018c00b80aa81771264002400d801a0982053c00d014d00ae006802a805b0034016407f801a01fa05cc00d027102d600681608157003408e406d84b602ac0068001065208040df806c81570034000832902c206440a940a383fa02e200dc1330035018e031801a814307f4145405f80be006a04fc4d30035019e033801a813b083400d402b8056)) (q (ReplayFast.packedGroup 5 0x2c00080150052034c00680410066000c0068009002203f408380068013000400580150052002400783bf019200ac13b811b084609d40338079018201ec048819b00b60254038400f84f20002006c001002a00a400580d300020054014800b001e00040058015001200d404780010006002c00a8029006605f40068067057a01bc22b81af06ee12740eb400d8066000c11d80370001002e059800b020e0a8a005c4790002005401480bf08920024214800300660a8c24e821280130034000801500520024005800f857a0542004c00d0016000400a802901a600040058009002a00a400f8331057a112c1bb80af08ad003608380088017002408384790012000400a80290016010c146818d019600340138344801709d4000400980020054014800b001e00040048331002d001e003807e802f09dc07e807f008a0c82007c0010006002412a82950111002e06982a280130a8c0eb8001002a0af40144003800600161368000800700140018107010a0a8a001c001000600541608064800f011419440018002004a001c479010a11d2000c0030012001c000800b020e008c13983d0800f00040058023000e0022005c26f0013000c000800900aa12f2004c05508f203f4005804f00ee032c07880730689000e01f800180a200c4000804b0005000600180130002014c003c27306550006026800101ea0022001c01904ca004c00b802900360954007801d0002017c0268007005a0a6401c80a7032e0084001822b04d5007601782a0801f00a4019800f096201340af803c8033004c00e8025020600640494025802600ec00ec047095a009413983bb00c6017400e8338808f00a40458046801f003c25840478052004c0268001039e0904014403b809200ea01ec4cf068d00ee0c68086805f0114036401b80ae0164239401780fa011c00b808b005d005e023802f002e01340098001020600ea00bc013003600f400b401b807a006c23c403d820600be02384ad00c201a401780c9007a0092034c02500c7033c02e804f0276018a030c02904e60eea01dc03b06ed00a6014840480670184233806900c2119c04182ef006609bc060406984e60f22011c06900450186177801300c211a406680d5020e0112030c061057a0ffa030c01302020182031c05d01b50186031812700c2035201ec04f00ba00f407780b101b1018e00980cb01ea0f9a030c049005a01d200bc27104e6005c1e8405f80c20334036405380260324080802d01a90066016801880a300a4202804b84e209bc13983fb07760ce403d81aa808303f4083802d00fd00f6027805d009500a6142806b011a00a419c80330181) (ReplayFast.packedGroup 0 0x13000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226074 : (runProg 5 (evenMask 217) (s2226074,get4 s2226074 0) p2226074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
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
  intro h26 h30 h44 h58 h59 h64 h82 h84 h90 h92 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226074 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z2632,Z4074,(R u65 Z25 65)⟩,⟨(R u71 Z733 71),Z3052,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u30 Z1514 30),Z3761,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u121 Z2093 121),Z3965,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z2682 84),Z4104,(R u71 Z320 71)⟩,⟨(R u84 Z952 84),(R u128 Z3246 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1591,Z3861,Z1591,Z1591⟩,⟨(R Z2221 u123 123),(R Z4004 u86 86),(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨Z453,(R (R Z2804 u86 86) u114 114),Z4133,Z453⟩,⟨(R u84 Z1213 84),(R u128 Z3305 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1761 u66 66) u114 114),Z3908,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2329,Z4040,Z2329,Z2329⟩⟩,⟨⟨Z546,Z2908,Z4150,Z546⟩,⟨(R Z1393 u123 123),Z3439,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u101 Z1899 101),Z3943,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2414,Z4056,Z2414,Z2414⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2646 u123 123),Z4078,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z748 71),(R u121 Z3132 121),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z3778,(R u30 (R Z1525 u26 26) 30),(R u30 (R Z1525 u26 26) 30)⟩,⟨Z2135,Z3971,Z2135,Z2135⟩⟩,⟨⟨(R u71 Z331 71),(R u84 Z2693 84),Z4111,(R u71 Z331 71)⟩,⟨(R u84 Z1006 84),(R u128 Z3292 128),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u30 Z1607 30),Z3868,(R u30 Z1607 30),(R u30 Z1607 30)⟩,⟨Z2255,(R Z4009 u86 86),Z2255,Z2255⟩⟩,⟨⟨(R u90 Z478 90),Z2815,Z4137,(R u90 Z478 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u128 Z3309 128),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1813,Z3920,Z1813,Z1813⟩,⟨Z2342,(R Z4044 u114 114),Z2342,Z2342⟩⟩,⟨⟨(R Z593 u92 92),(R u121 Z2944 121),(R Z4156 u114 114),(R Z593 u92 92)⟩,⟨Z1413,Z3617,Z1413,Z1413⟩,⟨(R u101 Z1937 101),Z3951,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2456 u44 44) u64 64),Z4060,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2650,Z4088,(R u71 (R u65 Z126 65) 71)⟩,⟨Z770,(R u121 Z3149 121),Z770,Z770⟩,⟨Z1559,Z3827,Z1559,Z1559⟩,⟨(R Z2164 u122 122),Z3975,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z2742 101),Z4119,(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R u128 Z3296 128),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3877,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2263,(R Z4013 u86 86),Z2263,Z2263⟩⟩,⟨⟨Z503,Z2856,Z4142,Z503⟩,⟨(R u121 Z1277 121),Z3331,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1844 u44 44),(R Z3928 u114 114),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2372,Z4048,Z2372,Z2372⟩⟩,⟨⟨Z628,(R u59 (R u57 Z3002 57) 59),Z4161,Z628⟩,⟨(R Z1496 u94 94),Z3663,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3955,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u128 Z2471 128),Z4064,(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2661,Z4096,(R u84 Z187 84)⟩,⟨Z790,(R (R Z3209 u94 94) u122 122),Z790,Z790⟩,⟨Z1583,Z3831,Z1583,Z1583⟩,⟨Z2170,Z3979,Z2170,Z2170⟩⟩,⟨⟨(R u65 Z424 65),Z2764,Z4127,(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R u128 Z3301 128),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3898,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2269,Z4034,Z2269,Z2269⟩⟩,⟨⟨Z529,(R Z2881 u64 64),Z4146,Z529⟩,⟨(R (R Z1389 u92 92) u123 123),Z3390,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u101 Z1890 101),Z3936,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2385,Z4052,Z2385,Z2385⟩⟩,⟨⟨Z652,(R u59 (R u57 Z3012 57) 59),Z4165,Z652⟩,⟨(R u30 Z1504 30),Z3713,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3959,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R (R (R Z2563 u18 18) u49 49) u58 58),Z4070,(R (R (R Z2563 u18 18) u49 49) u58 58),(R (R (R Z2563 u18 18) u49 49) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2642 u123 123),Z4075,(R u65 Z32 65)⟩,⟨(R u71 Z739 71),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u30 Z1515 30),Z3762,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u121 Z2100 121),Z3967,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z2683 84),Z4106,(R u71 Z321 71)⟩,⟨Z961,(R u128 Z3247 128),Z961,Z961⟩,⟨Z1592,Z3862,Z1592,Z1592⟩,⟨(R Z2222 u123 123),(R Z4005 u86 86),(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨(R u90 Z469 90),Z2806,(R Z4134 u114 114),(R u90 Z469 90)⟩,⟨(R u84 Z1225 84),(R u128 Z3306 128),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1765,Z3910,Z1765,Z1765⟩,⟨Z2330,Z4041,Z2330,Z2330⟩⟩,⟨⟨(R Z569 u44 44),(R u121 Z2939 121),Z4151,(R Z569 u44 44)⟩,⟨Z1400,Z3599,Z1400,Z1400⟩,⟨(R u101 Z1901 101),Z3944,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2430,Z4057,Z2430,Z2430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2647,Z4080,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z749 71),(R u121 Z3136 121),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,Z3780,Z1553,Z1553⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),Z3972,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z2732 101),Z4112,(R u71 Z332 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u128 Z3293 128),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u30 Z1608 30),Z3874,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2257,(R Z4010 u86 86),Z2257,Z2257⟩⟩,⟨⟨(R u90 Z482 90),Z2832,Z4138,(R u90 Z482 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u128 Z3311 128),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1814,Z3922,Z1814,Z1814⟩,⟨Z2345,Z4045,Z2345,Z2345⟩⟩,⟨⟨(R Z595 u92 92),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4158,(R Z595 u92 92)⟩,⟨Z1447,Z3651,Z1447,Z1447⟩,⟨(R u101 Z1939 101),Z3952,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2458 u44 44) u64 64),Z4061,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2653,Z4090,(R u71 (R u65 Z127 65) 71)⟩,⟨Z771,(R u121 Z3150 121),Z771,Z771⟩,⟨Z1562,Z3828,Z1562,Z1562⟩,⟨(R Z2166 u122 122),Z3976,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z2745 101),(R Z4121 u114 114),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R u128 Z3297 128),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3878,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2265,(R Z4014 u86 86),Z2265,Z2265⟩⟩,⟨⟨Z519,Z2858,Z4143,Z519⟩,⟨(R u121 Z1280 121),Z3337,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1853,Z3930,Z1853,Z1853⟩,⟨Z2374,Z4049,Z2374,Z2374⟩⟩,⟨⟨Z631,(R u59 (R u57 Z3003 57) 59),Z4162,Z631⟩,⟨(R Z1498 u94 94),Z3708,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3956,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u121 Z2525 121),Z4066,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2678,Z4098,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z801,Z3211,Z801,Z801⟩,⟨Z1584,Z3832,Z1584,Z1584⟩,⟨Z2205,(R Z4000 u86 86),Z2205,Z2205⟩⟩,⟨⟨Z436,Z2766,Z4129,Z436⟩,⟨Z1191,(R u128 Z3302 128),Z1191,Z1191⟩,⟨Z1723,(R Z3902 u86 86),Z1723,Z1723⟩,⟨Z2271,Z4035,Z2271,Z2271⟩⟩,⟨⟨Z535,(R Z2884 u64 64),(R Z4147 u114 114),Z535⟩,⟨(R (R Z1390 u92 92) u123 123),Z3430,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u101 Z1891 101),Z3938,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2388,Z4053,Z2388,Z2388⟩⟩,⟨⟨(R Z701 u94 94),(R u59 (R u57 Z3013 57) 59),Z4166,(R Z701 u94 94)⟩,⟨(R u30 Z1508 30),Z3757,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z3961 u86 86),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R (R Z2567 u18 18) u58 58),Z4071,(R (R Z2567 u18 18) u58 58),(R (R Z2567 u18 18) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z2644 u123 123),Z4076,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u71 Z742 71),(R u128 Z3095 128),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1516 30),Z3763,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2102 121),Z3968,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R u71 Z327 71),Z2690,(R Z4108 u114 114),(R u71 Z327 71)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z3263 u123 123),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1603,Z3863,Z1603,Z1603⟩,⟨Z2252,(R Z4007 u86 86),Z2252,Z2252⟩⟩,⟨⟨(R u90 Z472 90),Z2808,Z4135,(R u90 Z472 90)⟩,⟨(R u84 Z1226 84),(R u128 Z3307 128),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1791,Z3914,Z1791,Z1791⟩,⟨Z2340,Z4042,Z2340,Z2340⟩⟩,⟨⟨(R Z571 u44 44),(R u121 Z2941 121),Z4152,(R Z571 u44 44)⟩,⟨Z1401,Z3613,Z1401,Z1401⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3945,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2432,Z4058,Z2432,Z2432⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2648,Z4084,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z751 71),(R u121 Z3138 121),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,Z3782,Z1554,Z1554⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),Z3973,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z2738 101),Z4115,(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u128 Z3294 128),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u30 Z1609 30),Z3875,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2258,(R (R Z4011 u86 86) u114 114),Z2258,Z2258⟩⟩,⟨⟨(R u90 Z485 90),Z2837,Z4139,(R u90 Z485 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u128 Z3314 128),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1817,Z3924,Z1817,Z1817⟩,⟨Z2348,Z4046,Z2348,Z2348⟩⟩,⟨⟨(R Z596 u92 92),(R u59 (R u57 Z3000 57) 59),Z4159,(R Z596 u92 92)⟩,⟨(R Z1494 u94 94),Z3654,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3953,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R (R Z2460 u44 44) u64 64),Z4062,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z2658,(R Z4092 u114 114),Z159⟩,⟨Z774,Z3158,Z774,Z774⟩,⟨Z1580,Z3829,Z1580,Z1580⟩,⟨(R Z2167 u122 122),Z3977,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z2753,Z4123,(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R u128 Z3299 128),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3882,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2266,(R Z4015 u86 86),Z2266,Z2266⟩⟩,⟨⟨Z522,Z2859,Z4144,Z522⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z3339,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3932,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2377,Z4050,Z2377,Z2377⟩⟩,⟨⟨Z635,(R u59 (R u57 Z3010 57) 59),Z4163,Z635⟩,⟨(R u30 Z1502 30),Z3710,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3957,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨(R (R Z2537 u81 81) u114 114),Z4067,(R (R Z2537 u81 81) u114 114),(R (R Z2537 u81 81) u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R u84 Z2680 84),Z4100,(R u7 (R Z317 u5 5) 7)⟩,⟨Z809,Z3231,Z809,Z809⟩,⟨Z1585,Z3859,Z1585,Z1585⟩,⟨(R Z2217 u123 123),(R Z4001 u86 86),(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨Z440,Z2768,Z4131,Z440⟩,⟨Z1197,(R u128 Z3303 128),Z1197,Z1197⟩,⟨Z1726,Z3906,Z1726,Z1726⟩,⟨Z2272,Z4037,Z2272,Z2272⟩⟩,⟨⟨Z538,(R Z2885 u64 64),Z4148,Z538⟩,⟨(R (R Z1391 u92 92) u123 123),Z3434,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u101 Z1892 101),Z3939,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2392,Z4054,Z2392,Z2392⟩⟩,⟨⟨(R Z703 u94 94),(R u59 (R u57 Z3014 57) 59),Z4167,(R Z703 u94 94)⟩,⟨(R u30 Z1509 30),Z3759,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2028,Z3963,Z2028,Z2028⟩,⟨Z2594,Z4072,Z2594,Z2594⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2645 u123 123),Z4077,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z746 71),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u30 Z1520 30),Z3776,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 Z2106 121),Z3970,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R u71 Z328 71),(R u84 Z2691 84),Z4109,(R u71 Z328 71)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u128 Z3291 128),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1606,Z3864,Z1606,Z1606⟩,⟨Z2253,(R Z4008 u86 86),Z2253,Z2253⟩⟩,⟨⟨(R u90 Z476 90),Z2811,Z4136,(R u90 Z476 90)⟩,⟨(R Z1232 u86 86),(R u128 Z3308 128),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z1799,Z3916,Z1799,Z1799⟩,⟨Z2341,Z4043,Z2341,Z2341⟩⟩,⟨⟨(R Z572 u44 44),(R u121 Z2943 121),(R Z4155 u114 114),(R Z572 u44 44)⟩,⟨Z1404,Z3616,Z1404,Z1404⟩,⟨(R u101 Z1936 101),Z3947,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2435,(R Z4059 u114 114),Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2649,Z4086,(R u71 (R u65 Z125 65) 71)⟩,⟨Z765,(R u121 Z3144 121),Z765,Z765⟩,⟨Z1558,Z3825,Z1558,Z1558⟩,⟨(R (R Z2143 u44 44) u58 58),(R Z3974 u114 114),(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z2740 101),Z4117,(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R u128 Z3295 128),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1631 u64 64),Z3876,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2259,(R Z4012 u86 86),Z2259,Z2259⟩⟩,⟨⟨(R Z488 u66 66),Z2839,(R Z4141 u114 114),(R Z488 u66 66)⟩,⟨(R u121 Z1274 121),Z3328,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1839 u44 44),Z3926,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2361,Z4047,Z2361,Z2361⟩⟩,⟨⟨(R Z597 u92 92),(R u59 (R u57 Z3001 57) 59),Z4160,(R Z597 u92 92)⟩,⟨(R Z1495 u94 94),Z3656,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z3954 u114 114),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R (R Z2461 u44 44) u64 64),Z4063,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2659,Z4094,(R u84 Z184 84)⟩,⟨Z777,(R (R (R Z3179 u58 58) u61 61) u64 64),Z777,Z777⟩,⟨Z1581,Z3830,Z1581,Z1581⟩,⟨(R Z2168 u122 122),Z3978,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z2754,Z4125,(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R u128 Z3300 128),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3896,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2268,(R Z4016 u86 86),Z2268,Z2268⟩⟩,⟨⟨Z525,(R Z2880 u64 64),Z4145,Z525⟩,⟨(R Z1388 u92 92),Z3384,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u101 Z1889 101),Z3934,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2382,Z4051,Z2382,Z2382⟩⟩,⟨⟨(R Z647 u69 69),(R u59 (R u57 Z3011 57) 59),Z4164,(R Z647 u69 69)⟩,⟨(R u30 Z1503 30),Z3712,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3958,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R (R Z2562 u49 49) u58 58),Z4069,(R (R Z2562 u49 49) u58 58),(R (R Z2562 u49 49) u58 58)⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),Z2681,Z4102,(R u71 Z319 71)⟩,⟨(R u84 Z948 84),(R (R Z3235 u61 61) u64 64),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1586,Z3860,Z1586,Z1586⟩,⟨(R Z2220 u123 123),(R Z4002 u86 86),(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨Z444,(R (R Z2802 u86 86) u114 114),Z4132,Z444⟩,⟨Z1202,(R u128 Z3304 128),Z1202,Z1202⟩,⟨Z1749,Z3907,Z1749,Z1749⟩,⟨(R u101 Z2317 101),Z4038,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z541,(R u128 Z2894 128),Z4149,Z541⟩,⟨(R (R Z1392 u92 92) u123 123),Z3437,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u101 Z1896 101),(R Z3941 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2408,Z4055,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z722 7),(R u59 (R u57 Z3015 57) 59),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u30 Z1510 30),Z3760,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2031,Z3964,Z2031,Z2031⟩,⟨Z2630,(R Z4073 u114 114),Z2630,Z2630⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2226074 ok2226074)
