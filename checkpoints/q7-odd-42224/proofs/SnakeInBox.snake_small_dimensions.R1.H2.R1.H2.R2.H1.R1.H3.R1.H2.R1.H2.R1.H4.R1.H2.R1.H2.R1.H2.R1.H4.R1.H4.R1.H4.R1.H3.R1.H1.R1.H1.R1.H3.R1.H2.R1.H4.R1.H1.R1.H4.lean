import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2301389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087752250) (lf 57349) (lf 57349)) (lf 59926672416781) (lf 14698602707) (lf 16980598971)) (node (lf 12013707411) (lf 1482805) (lf 139103053652125) (lf 3244303)) (node (lf 10478164982626875768844) (lf 9298023808193998979228) (lf 1892455) (lf 3408225)) (node (lf 29140078338083) (lf 15369543813) (lf 140203773485287) (lf 15301640199))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 103367511432038389123694614) (lf 139104127525053)) (node (lf 12147925125) (lf 11437512784544503578646) (lf 140202699612375) (lf 3326247)) (node (lf 6375596059) (lf 106115691405471) (lf 7449976939) (lf 3309935)) (node (lf 12148056197) (lf 876621) (lf 140753327751344) (lf 13892812828))) (node (node (node (lf 112711552835717) (lf 14362001487) (lf 112711552835717) (lf 112711552835717)) (lf 11879702701) (lf 6376087635) (lf 9445881521099734106302)) (node (lf 118209782210711) (lf 105016045559979) (lf 141302345474209) (lf 3359035)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 68726792429645) (lf 3391869)) (node (lf 15503581351) (lf 14027432133) (lf 2056371) (lf 123156845821996))) (node (node (node (lf 3288473613) (lf 138553498501216) (lf 3288473613) (lf 3288473613)) (lf 3959857203) (lf 68725718491165) (lf 3162371)) (node (lf 120407194837147) (lf 103916399599773) (lf 1876069) (lf 3244363)) (node (lf 15100813457) (lf 1153027620231053472) (lf 15906480301) (lf 12080021511)) (node (lf 129204361732267) (lf 1827023) (lf 17114783927) (lf 138550545711156)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 6936768500368374268044) (lf 14161584277) (lf 16846250171)) (node (lf 29139004465171) (lf 1387137825643986964) (lf 69825498701911) (lf 3227925)) (node (lf 121508719763613) (lf 69823350956091) (lf 108203214782563847118798886) (lf 3375461)) (node (lf 55528357404677) (lf 1630279) (lf 17248936173) (lf 16912449543))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 999917328870719638) (lf 1139548160517701820)) (node (lf 12147990677) (lf 105015642742935) (lf 9371950412022486253726) (lf 3326257)) (node (lf 10805829787) (lf 140200686117047) (lf 7449960491) (lf 3391859)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 1007715) (lf 126454307012636))) (node (node (node (lf 647185) (lf 15435874383) (lf 647185) (lf 647185)) (lf 12953460911) (lf 14832853147) (lf 9408965512754617893054)) (node (lf 10738647188) (lf 9224227824150620029098) (lf 9445746397716005126304) (lf 3350935)) (node (lf 10625756950164884652048) (lf 175926223028272) (lf 13429720636300764741676) (lf 3506557)) (node (lf 11812520100) (lf 15906480325) (lf 1126035161941164210) (lf 139649520484396))) (node (node (node (lf 11879587985) (lf 139653278580836) (lf 11879587985) (lf 11879587985)) (lf 3691405331) (lf 139103322218715) (lf 3260675)) (node (lf 120409073901723) (lf 106115557138589) (lf 59930162520101) (lf 3539277)) (node (lf 1335331) (lf 680003) (lf 139104127393965) (lf 12482723847)) (node (lf 102816082649251) (lf 1712333) (lf 974953) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 139650460008506) (lf 1335443) (lf 1335443)) (lf 8707709974640019669132) (lf 14094467220) (lf 1711436586065690716)) (node (lf 12147925139) (lf 103366241173668) (lf 105784551419033653416149022) (lf 3326235)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 1108016365720846534) (lf 3539301)) (node (lf 12148056227) (lf 14027382981) (lf 16040730801) (lf 94568469331996))) (node (node (node (lf 319495) (lf 15301640259) (lf 319495) (lf 319495)) (lf 12819226791) (lf 9076798001593970114710) (lf 14093884496544902529086)) (node (lf 10256777031044682629126) (lf 1107989974220161190) (lf 6510338081) (lf 3473717)) (node (lf 12819095707) (lf 105015911309471) (lf 15906726059) (lf 3408249)) (node (lf 56628540137507) (lf 1794243) (lf 679987) (lf 100067101294636))) (node (node (node (lf 1187975) (lf 17047347326) (lf 1187975) (lf 1187975)) (lf 12953460909) (lf 14698569883) (lf 17249067233)) (node (lf 1310868) (lf 9224227823600260169882) (lf 6913040483) (lf 3506497)) (node (lf 15100813471) (lf 106115691421873) (lf 139104127639781) (lf 3408255)) (node (lf 1441958) (lf 15906480269) (lf 974935) (lf 12080144436))) (node (node (lf 1204243) (lf 12148170915) (lf 15101305037) (lf 3350935)) (node (lf 981886983952629915) (lf 139101174472861) (lf 13134550210374361710628) (lf 3227993)) (node (lf 11208532131) (lf 1728707) (lf 13503516619794991923246) (lf 548871)) (node (lf 837765199746654370) (lf 1712273) (lf 8389615723) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 13893107776) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 6376054867) (lf 208915598770268)) (node (lf 12147925139) (lf 103366241058964) (lf 123710025195679) (lf 3178785)) (node (lf 2214846487) (lf 69823216705567) (lf 1108016365720617126) (lf 3211631)) (node (lf 125906229436579) (lf 1622212) (lf 140753462198448) (lf 105563585773596))) (node (node (node (lf 1630343) (lf 16912449603) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 6376104027) (lf 115457101795695841518534718)) (node (lf 12282224791) (lf 1531963) (lf 141302345490653) (lf 3408183)) (node (lf 14966841503) (lf 140200551833775) (lf 1941613) (lf 3539321)) (node (lf 11745419427) (lf 6241755205) (lf 2023635) (lf 13087637548))) (node (node (node (lf 1433735) (lf 138552827412566) (lf 1433735) (lf 1433735)) (lf 1450129) (lf 53332555816989) (lf 17249050817)) (node (lf 50031738707987) (lf 139101174472891) (lf 15772475619) (lf 3227973)) (node (lf 15100813469) (lf 106115557105825) (lf 15906676941) (lf 10469212167)) (node (lf 32438613270563) (lf 778319) (lf 8523800631) (lf 117659824472116))) (node (node (lf 1812127763) (lf 12282388627) (lf 139103322218653) (lf 3547567)) (node (lf 15944730714125) (lf 139100905906333) (lf 129757741858980) (lf 3211615)) (node (lf 11476983971) (lf 1679557) (lf 16040943791) (lf 14362001415)) (node (lf 26941055131685) (lf 12470404365078690807826) (lf 8523833403) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482895930) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304812916909) (lf 14430134419) (lf 17114816747)) (node (lf 10403111059) (lf 29140480991253) (lf 9298167940976811278492) (lf 3293455)) (node (lf 88521223397525) (lf 1564735) (lf 61029942616103) (lf 3490145)) (node (lf 55528894275619) (lf 15369609413) (lf 140203773485231) (lf 15301927012))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 118211661586583) (lf 1153060609606910172)) (node (lf 1220741) (lf 11437512780695877238806) (lf 140202699579551) (lf 3195179)) (node (lf 4228112407) (lf 140200686117051) (lf 7315742763) (lf 3342703)) (node (lf 15369412773) (lf 745551) (lf 1007735) (lf 117658213859356))) (node (node (node (lf 112711552966797) (lf 15033172047) (lf 112711552966797) (lf 112711552966797)) (lf 11879702701) (lf 14967087323) (lf 9445881521099733975230)) (node (lf 7896026205551422750854) (lf 105015911211163) (lf 1153045214564942032) (lf 3391803)) (node (lf 35736342732817) (lf 9371806279240076607646) (lf 68726792429613) (lf 3416479)) (node (lf 15503646887) (lf 14832771277) (lf 1859795) (lf 125355869110316))) (node (node (node (lf 3288604689) (lf 139653010145376) (lf 3288604689) (lf 3288604689)) (lf 3557187619) (lf 12839366271999406604316) (lf 3195139)) (node (lf 102814874558611) (lf 139100906021037) (lf 59930430972003) (lf 3260747)) (node (lf 15101075617) (lf 1153027620096835744) (lf 139104127590605) (lf 12080701492)) (node (lf 102815948431523) (lf 1958095) (lf 16577781975) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (lf 8707709976289488486564) (lf 14832672917) (lf 16846119099)) (node (lf 29139004465157) (lf 1387137825643986964) (lf 69825498701855) (lf 3211543)) (node (lf 6936696433977169445004) (lf 35738356211759) (lf 108203214755541699262988326) (lf 3391845)) (node (lf 55528894275589) (lf 12027664488512300269574) (lf 16040960209) (lf 16912539772))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 1108007568553951382) (lf 1153060608667254972)) (node (lf 12147925125) (lf 135802505322647) (lf 1843297) (lf 3375413)) (node (lf 10805829783) (lf 140200686117039) (lf 16040960235) (lf 3539315)) (node (lf 125906229436549) (lf 1679555) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 647199) (lf 16912449615) (lf 647199) (lf 647199)) (lf 12953460909) (lf 14967070931) (lf 17249067261)) (node (lf 10738647188) (lf 9224227824150620029082) (lf 1153045214564843680) (lf 3375425)) (node (lf 10805829789) (lf 175926223028256) (lf 15906726117) (lf 3539325)) (node (lf 11812520100) (lf 13758931085) (lf 2023543) (lf 100067638165556))) (node (node (node (lf 14027071633) (lf 138553901154406) (lf 14027071633) (lf 14027071633)) (lf 3959840803) (lf 16980353243) (lf 3285391)) (node (lf 120409073868947) (lf 139101174472885) (lf 59930430971941) (lf 3342675)) (node (lf 2617548835) (lf 811075) (lf 9298226494919463764140) (lf 12483354682)) (node (lf 129204361715875) (lf 123709085556881) (lf 25233899624) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 120960373522580) (lf 208915598884972)) (node (lf 1220755) (lf 103366241173652) (lf 105785658223678075989245982) (lf 3391773)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 1108016365720846502) (lf 3359079)) (node (lf 15369281699) (lf 13960265924) (lf 17248919761) (lf 98966515908636))) (node (node (node (lf 581639) (lf 15302418532) (lf 581639) (lf 581639)) (lf 16040452263) (lf 794711) (lf 14093884496544902398014)) (node (lf 10671546515) (lf 1107989974220161174) (lf 6510321697) (lf 3506485)) (node (lf 14966579355) (lf 140200551866551) (lf 16040943843) (lf 3424633)) (node (lf 56628540203047) (lf 1925315) (lf 13651140118577370775602) (lf 102266124582956))) (node (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 11879686289) (lf 9224371956933029675162) (lf 17249067201)) (node (lf 1269787) (lf 106115557187765) (lf 15504023779) (lf 3522881)) (node (lf 123708011454623) (lf 106115691421857) (lf 130307900350637) (lf 3441023)) (node (lf 1441956) (lf 8707854109071898083468) (lf 974903) (lf 13087703092))) (node (node (lf 1543675923) (lf 12148170899) (lf 16980386013) (lf 3416479)) (node (lf 1286173) (lf 103915996946589) (lf 13134568224772871192612) (lf 3342681)) (node (lf 11476967587) (lf 1859779) (lf 13503584176538449985582) (lf 1597575)) (node (lf 1053937981860438178) (lf 15101206673) (lf 8389615707) (lf 123157516910646)))) (node (node (node (node (lf 2483134469) (lf 117660629778496) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 6376054807) (lf 139105067180221)) (node (lf 10537312389) (lf 1499191) (lf 140202833862871) (lf 3178789)) (node (lf 4228128799) (lf 69823216672815) (lf 9076870067985174806694) (lf 3244399)) (node (lf 12148121765) (lf 1704134) (lf 130857723101360) (lf 10469531676))) (node (node (node (lf 95117487743109) (lf 16913031292) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622125) (lf 6241869907) (lf 141304358756543)) (node (lf 14429708439) (lf 11585104751532957909034) (lf 123710025212065) (lf 3424567)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 68726792478821) (lf 3187075)) (node (lf 12282290339) (lf 7315497029) (lf 2023603) (lf 11543371820))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 12953460881) (lf 68725718605853) (lf 141304224555201)) (node (lf 10404368998033204142098) (lf 103916399665325) (lf 15504007331) (lf 3211591)) (node (lf 106113677893777) (lf 869299194305052832) (lf 15906676909) (lf 10470088732)) (node (lf 58827831877675) (lf 909391) (lf 7986667575) (lf 123157382692916))) (node (node (lf 5570224147) (lf 12550824099) (lf 16980353229) (lf 3383707)) (node (lf 51129505521685) (lf 7084401006900703232156) (lf 125909249589412) (lf 3277151)) (node (lf 15235080355) (lf 15369609413) (lf 17114718439) (lf 14362402902)) (node (lf 59926672416811) (lf 1761491) (lf 17114833147) (lf 139650191573046))))) (node (node (node (node (node (lf 1106053) (lf 13893058618) (lf 1106053) (lf 1106053)) (lf 130304812884133) (lf 14832787653) (lf 17114816731)) (node (lf 7748434236364146507923) (lf 169328347856932) (lf 1826911) (lf 3326223)) (node (lf 88521223397517) (lf 35738356244535) (lf 61029808365607) (lf 3514795)) (node (lf 29140078338053) (lf 13758931077) (lf 140203773452463) (lf 15435874311))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 122609976533143) (lf 1153060609606910140)) (node (lf 1482901) (lf 11437512784544503480342) (lf 8265145767599913156766) (lf 3309867)) (node (lf 6375596055) (lf 106115691372719) (lf 7449960547) (lf 3482023)) (node (lf 15369281669) (lf 876623) (lf 974947) (lf 123155772080156))) (node (node (node (lf 918820095555379332) (lf 15301640271) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953460911) (lf 14832853203) (lf 9445881521099197104318)) (node (lf 10805764245) (lf 102816351084699) (lf 1013431976714698912) (lf 3440955)) (node (lf 53330676293661) (lf 1581121) (lf 59930162339885) (lf 3441021)) (node (lf 127005875298467) (lf 15906513101) (lf 1859763) (lf 126455380754476))) (node (node (node (lf 5436219409) (lf 126459138850916) (lf 5436219409) (lf 5436219409)) (lf 3557187603) (lf 12839492372788972978204) (lf 3227907)) (node (lf 120409073885339) (lf 139100906021021) (lf 57731139264549) (lf 3293515)) (node (lf 123708011454609) (lf 565315) (lf 139104127590573) (lf 12214255623)) (node (lf 129204227498147) (lf 1712209) (lf 16577781943) (lf 102266795671606)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 8707655931444491223180) (lf 14765670596) (lf 2072701)) (node (lf 1243008891726479364) (lf 169328347742228) (lf 69825364451415) (lf 3277079)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 131407143297191) (lf 3424613)) (node (lf 10773348923200854310916) (lf 15503909063) (lf 16040960177) (lf 17046683655))) (node (node (node (lf 882795696851353733) (lf 15033172035) (lf 882795696851353733) (lf 882795696851353733)) (lf 12819226795) (lf 1108003719927611542) (lf 2089087)) (node (lf 1237015) (lf 135801968320663) (lf 6510338141) (lf 3391797)) (node (lf 12819112095) (lf 140200686117023) (lf 15906726115) (lf 3252619)) (node (lf 8412526040113556504708) (lf 1794253) (lf 1007667) (lf 139648446742556))) (node (node (node (lf 647215) (lf 16913129596) (lf 647215) (lf 647215)) (lf 11879686289) (lf 16846151899) (lf 141304359002337)) (node (lf 1228948) (lf 9224227824150619963546) (lf 1153045214430625952) (lf 3408193)) (node (lf 106113677910173) (lf 1441187619047604256) (lf 16980484331) (lf 3359103)) (node (lf 11812520100) (lf 15906611405) (lf 1040503) (lf 102266661453876))) (node (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 12282405043) (lf 14832853149) (lf 3293443)) (node (lf 837756402579759250) (lf 106115557073053) (lf 13134568226422340206660) (lf 3490135)) (node (lf 2885984291) (lf 1614019) (lf 1957999) (lf 12885426183)) (node (lf 129205167055019) (lf 1843409) (lf 2056315) (lf 12214460470)))) (node (node (node (node (lf 1597603) (lf 13087801408) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 14765555860) (lf 208915598884956)) (node (lf 99516339626131) (lf 99517749035156) (lf 123710025195735) (lf 3490077)) (node (lf 1302559) (lf 69823216705591) (lf 1071983720075411622) (lf 3424615)) (node (lf 99517413499043) (lf 13960265924) (lf 17248919729) (lf 100066027552796))) (node (node (node (lf 1237127) (lf 15435874371) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 23086235734) (lf 14093884496544365527102)) (node (lf 12282159251) (lf 1107986125593821334) (lf 12986944728738600452128) (lf 3522869)) (node (lf 12819095703) (lf 140200551866543) (lf 16040943787) (lf 3449251)) (node (lf 10846928735012479320070) (lf 1925339) (lf 2056439) (lf 105564659515436))) (node (node (node (lf 1433745) (lf 125358687682646) (lf 1433745) (lf 1433745)) (lf 12953460881) (lf 1810525) (lf 141304358772929)) (node (lf 32437539397651) (lf 106115557187757) (lf 15772459235) (lf 3547567)) (node (lf 10805813393) (lf 141300197744817) (lf 139104127639725) (lf 3506559)) (node (lf 1400875) (lf 663631) (lf 8523800679) (lf 12080242740))) (node (node (lf 1812111379) (lf 12550856883) (lf 15101304989) (lf 3449251)) (node (lf 18143888236565) (lf 139100905971885) (lf 130307497435301) (lf 3244381)) (node (lf 12013838499) (lf 1613893) (lf 16040943847) (lf 1105999)) (node (lf 1053944578930204834) (lf 6107619411) (lf 8389615675) (lf 125356540198966)))) (node (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 3154468903) (lf 52232641470487) (lf 141304224653533)) (node (lf 12147990677) (lf 11437260579116744491030) (lf 123710025162911) (lf 3211559)) (node (lf 6375612447) (lf 106115691405495) (lf 7047274597) (lf 3260783)) (node (lf 11611185285) (lf 1704132) (lf 1153052362329948336) (lf 13087506460))) (node (node (node (lf 95118293082253) (lf 17046683715) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 8255152219) (lf 140203773386943)) (node (lf 14429905047) (lf 11585104751532957909018) (lf 141302345474257) (lf 3506487)) (node (lf 1318945) (lf 7084410014100092207262) (lf 59930565189677) (lf 3219847)) (node (lf 15503515811) (lf 7315628109) (lf 2056419) (lf 13892943916))) (node (node (node (lf 927837191354318982) (lf 125359358771296) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 68725987057741) (lf 17248821441)) (node (lf 10404369013426501148690) (lf 103916399665309) (lf 15772442787) (lf 3227975)) (node (lf 123705863938193) (lf 1153027620231151792) (lf 16980484301) (lf 11543085063)) (node (lf 10994736874783114616866) (lf 1712335) (lf 17114783975) (lf 125356405981236))) (node (node (lf 10134659219) (lf 12550824083) (lf 14832738461) (lf 3162383)) (node (lf 10478164982626875818004) (lf 9298023808194401632412) (lf 1062975421309026468) (lf 3318163)) (node (lf 8338730055520019054755) (lf 1876165) (lf 16040911023) (lf 15033171975)) (node (lf 59926403964965) (lf 1794259) (lf 16980599019) (lf 105565599039546))))) (node (node (node (node (node (lf 1204357) (lf 117660227125306) (lf 1204357) (lf 1204357)) (lf 130303739076749) (lf 14832787605) (lf 17114816699)) (node (lf 1220629) (lf 169328347856916) (lf 69825498701915) (lf 3178773)) (node (lf 121506840682651) (lf 35738356244511) (lf 108203214782563847118798918) (lf 3539297)) (node (lf 55528894341157) (lf 15369543813) (lf 9372022478413690945710) (lf 15436144742))) (node (node (node (lf 11074183301) (lf 1597519) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 1108007568553951430) (lf 1153060609606779068)) (node (lf 10537312389) (lf 100617327796375) (lf 9371954918371161129118) (lf 3178801)) (node (lf 6375858207) (lf 106115691372703) (lf 8255299691) (lf 3359091)) (node (lf 99517413499013) (lf 876635) (lf 974899) (lf 125354795368476))) (node (node (node (lf 918828892453707908) (lf 15302516836) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450159) (lf 16846135515) (lf 9445881518900173848766)) (node (lf 10738647188) (lf 7010609527555859234970) (lf 1153045214564941984) (lf 3522875)) (node (lf 53330676293649) (lf 35738356162593) (lf 68726792233005) (lf 3473789)) (node (lf 8486322024707295297670) (lf 14832738501) (lf 1728691) (lf 138550008840236))) (node (node (node (lf 10805715085) (lf 138553766936676) (lf 10805715085) (lf 10805715085)) (lf 3959873587) (lf 15101305051) (lf 3252619)) (node (lf 102815008776339) (lf 106115557138605) (lf 59930162520133) (lf 3342667)) (node (lf 8265006124671624773776) (lf 581699) (lf 130307497500845) (lf 12214919222)) (node (lf 129205167038635) (lf 15101206733) (lf 16577650871) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 14765670548) (lf 68727732019293)) (node (lf 10537312403) (lf 103915996881045) (lf 69825364418591) (lf 3244315)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 135805189808295) (lf 3457381)) (node (lf 11611185315) (lf 8486466157489704943750) (lf 17248936145) (lf 17046757502))) (node (node (node (lf 188423) (lf 15033983072) (lf 188423) (lf 188423)) (lf 16040452267) (lf 1108007568553853078) (lf 14093884496544902529118)) (node (lf 47832447049751) (lf 855784546461073558) (lf 6510338129) (lf 3424565)) (node (lf 14966595743) (lf 105015911309487) (lf 16846266603) (lf 3375481)) (node (lf 1368103) (lf 1925325) (lf 811059) (lf 98967589650476))) (node (node (node (lf 9961593105864873607174) (lf 17046683727) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450157) (lf 14967070875) (lf 141304359002305)) (node (lf 1310870) (lf 9224218816401005428890) (lf 1859683) (lf 3440961)) (node (lf 12953329823) (lf 175926222913568) (lf 15906726061) (lf 3383707)) (node (lf 1360036) (lf 14832738445) (lf 974951) (lf 105565196386356))) (node (node (node (lf 936845490254913676) (lf 139654889193596) (lf 936845490254913676) (lf 936845490254913676)) (lf 12550840499) (lf 139103053766813) (lf 3326211)) (node (lf 981871590655615122) (lf 139101174472877) (lf 13134568226422340206628) (lf 3211609)) (node (lf 2886000675) (lf 1630403) (lf 69826438291503) (lf 12886007872)) (node (lf 129205167022243) (lf 15101206673) (lf 8523849851) (lf 13893025846)))) (node (node (node (node (lf 873787397950718084) (lf 12885549120) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 1761367) (lf 1711436586065690716)) (node (lf 10537312403) (lf 846776247694688404) (lf 140202833862875) (lf 3522845)) (node (lf 2214846491) (lf 69823216705583) (lf 1108012517094375590) (lf 3309933)) (node (lf 125905692565667) (lf 13960265924) (lf 140753462198480) (lf 102265050841116))) (node (node (node (lf 1368199) (lf 15436636262) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 1794139) (lf 14093884494345342271550)) (node (lf 14429642899) (lf 1107989974220062870) (lf 123710025212113) (lf 3359031)) (node (lf 14966579351) (lf 140200551866527) (lf 9224444023324234498218) (lf 3506553)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 2023651) (lf 11543273516))) (node (node (node (lf 1302663) (lf 126458199326806) (lf 1302663) (lf 1302663)) (lf 1581233) (lf 68725987057755) (lf 17249050849)) (node (lf 50031738724379) (lf 106115557187741) (lf 15369789603) (lf 3178821)) (node (lf 12953329821) (lf 141300197744801) (lf 16980484325) (lf 3539327)) (node (lf 32438747504683) (lf 647239) (lf 8523800663) (lf 13893009460))) (node (node (lf 5570207763) (lf 12282388643) (lf 139103322218701) (lf 3514795)) (node (lf 51129505521691) (lf 139100905971869) (lf 129757741859012) (lf 3277149)) (node (lf 15235063971) (lf 1459208065340948484) (lf 17114718443) (lf 1695879)) (node (lf 1417261) (lf 5839151123) (lf 8523833451) (lf 126456051843126)))) (node (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (lf 7449468971) (lf 47834326425623) (lf 141304224522429)) (node (lf 1286293) (lf 11437512784544503578662) (lf 140202833862815) (lf 3227943)) (node (lf 2080595991) (lf 106115691405487) (lf 1925227) (lf 3285391)) (node (lf 15369347237) (lf 647245) (lf 140753461969072) (lf 10469629980))) (node (node (node (lf 95118293049477) (lf 17047249022) (lf 95118293049477) (lf 95118293049477)) (lf 1369121227842879504) (lf 6241869851) (lf 9445881521099734106334)) (node (lf 118209782145171) (lf 11585104749883086422042) (lf 123709890896033) (lf 3522871)) (node (lf 35736342749213) (lf 9371810785588751483038) (lf 68726792478765) (lf 3375485)) (node (lf 12282355879) (lf 100344827939109294114897932) (lf 2056403) (lf 117659287601196))) (node (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 68725987057693) (lf 1157564759124213952)) (node (lf 102815008792731) (lf 139100906021045) (lf 8634112179769926238370) (lf 3195211)) (node (lf 12953329809) (lf 1153027620231151776) (lf 16980484269) (lf 11543830572)) (node (lf 102816082665643) (lf 1695943) (lf 17114783959) (lf 126455917625396))) (node (node (lf 10403094675) (lf 6863008549520194945170) (lf 16980353181) (lf 3211535)) (node (lf 10478164982626875817996) (lf 9298010295745849426076) (lf 129757741613220) (lf 3342687)) (node (lf 1351717) (lf 1613957) (lf 17114718383) (lf 15033491552)) (node (lf 59926672416805) (lf 1728659) (lf 16980599003) (lf 12482797626))))))
set_option maxRecDepth 524288 in
private def p2301389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6450ac30f0691284e2cb859b0982096412380c90166017243bc5750f3a1d6c00b81bd0a2616d42dd85dd0bca1eb43ca88770b2e166c29b86570cba093c0ea81ef0f561e643c887970a860c3c13389d913ba236e46d86c090ef1e743ad85390a6215342a7817d0f561e4443b879304be231c508c8b713b9283e2dc85c307fe0ff400b83b7037a15d42894a0d89a60df427b85590a9622c41db8a0b87fa10324fec7a50f421e743ad87a90a3a1e9c1f689fd071e28261be839293fb14744fe87a6940f064c27c4a05850e280e3a6874f0d552806452873e93ff091c02e49fd8f4a1e743d083fb06fa103445889fb8a9627d626a84f69293279c3ce875b08661e8c1fd89f50f5214743d3894913f30df44fbc0a3082127d61fd879d0eb60e342f18971016e27cc00b84db037a145a4f9c37f073127c62bd81c30a25225644a89ee91ef17ec47b48798b7e21e423889ef86f210324a3c25b128d27b61f8805c93d70e3421749e98b9a17aa4f3c5eb0b96173c2e885d30f521e8c3ca83fb017a0e3421649e584c20a124f1c4d109dd278639e866293bf195c32887ab0bde1eb24eec5ef0c25276e39a8744934b18ac313854d0aba269231bc38d12e2170c28b46358c6e168c31a49d98bf20aea4ebc5a70b5a18ca4eac57f048e167a4e9c15702b22072114c233045207424e8c5d9062a0a824b0c16312c1273e2d68614939b1a5402e80df06620b2a34ac1df0d29272e11881d093930df427b48fd8c9e23f24e3c0e3123d271626b84f893871b7c1d44695865e0b2233bc6770d29270648c877e937f0cd419b805c937b126c2ef864291d309dc47449bb83c60b3a4dcc09f08fe26de1fd840e92ab0c7c4aa49b5891218ca4c8c2cb059e04b44c849b3848201724d8c2e50c4d26be19982b2935b06fc19782ae9357170c2074095812a0a4a4d4c3e70999269e2fe89a58bfe0eda4c9c09f018d11e623c8159124525a634b875b0f561e941f68151130625a44c9805c934723c439f49a186560cb402e499f83a205c40e9499d863a0aca4cdc1bb056926660df805c932f091c0e84995849e067c0e94993848e250a4c8c22d00b9263e0c981ce931b134c27b498b832a0a5a4c4c56509f11a4e3a18692930f14e42cd49858aae13e24c1c24f0abe16824c0c19b12ff093c0e9497d8bc20cec159497b87920f1c31149798386073a4bbc2f5052125d62bf805c92e717ec31148f78af61902356c28d11ee1ab24b4c3ed07360f7c02e824703a2074c119896892e30e342f1842c91ef19cc47b496f8bde25b62a1861292930df44a48193002e25ae04983ff082124e649c89588da71b4c1a7496987da166c27a839c92cf17d430a49658b6e13e24b1c2b30e8f16d416547258e4a1d1a4b0c65b06c5257e4ac881e92bb0df427d495b837609dc15a428984be0a224acc4d10a3a13c24abc93f002d227644e84f087a3082410583d100892556190805c92a716ec15b4951837609dc157494f844e2536096805c929709140df81d08d2f0f741ef839a8cf319e434b488383820172385c8830e1525261be892109f5251e122805c928b1d0c385494383a607440b881ac92830644148493f86da0dbc1cc493d87fa103a490c5c309ae2484208493b87da19742d049398e1619cc398892a91770e341cd46d38da622ec2f54937849e073249ac24f04ae1ed2465c8cb0e1524ce43f86cc9263024c06646a38e7a1a8a497c49908a524b61378290925714742f5492987da0e6a493c4f7124b170c206492387da1332490c093002d247e1ff8084923b0df41cc470d8e6a1c32400c8010ed6005a48dc81f02c6217248cc163019d245e12b8598922b106c31949138a0618c2488c0a5019914162828630921f04cc077490d814a16ec149490b862a18ca484c04f075219fc39e86de920f0ed424149058696240e45382a0920313d420848ff88fe189a47ec5fb0c4923ee456834e91f31b44381c7050e051c063a087430e0123de366834e91eb0fec21648f384e6026414948e191c21d3238ac7350e291afe33c86be91e31d3c3a648ef8c021722476c7350e6523ae242862e91d309e400b48e787f610aa472c47f0c51238e3a986bb8e6a1aea470c74f0d95237e33c86b491bb0fec21348db8e9e1cfa46cc09307fe103a46bc17f03a523560b0805c911b0ca444647278e4e16ca469c257029e0d82468c4550c31233e16d8685814a0a62338c04f0ce21a12466c6ad119719cc39885ea919300f403748c7830e0a12462c179038d230e0d781cc9183054c0b2805c917f095c0e548bd8e5e17aa45dc6790e71223612b888c917309640e848b78cea1d1245ac161099522ce13082869163119c23883b6915f0d2c456c6cd11571d0c3a048a983460a52389c74f0e25229e36588a58e9e1ada451c34b0e661cd436748a18006013c331873d0cfd199e00186658cce199244fc4ef113b1ac444dc7250e1d226612f8286912f19e4369489588d611ec1db4893815a0a82448c0030752199439686e0911f11cc311488d83a2074c0b881c68ceb19d4357488b8bea184a444c3f304b2167a337c0030ce219ba443c6130bd622163a088838e861cc2440c73110ff1d0c356487d849e166243dc04f047e19f439d86a690f3180c30283b690ef06440d0801690eb070c0e843b38766005a439c37d081921c63f884330fe5) (q (ReplayFast.packedGroup 6 0x5a354c6c90d511a8636486a08d231b2434843a98dfa0ea2027c6fd009d000e37e80028cd31c7c33446eb8e3e1c72374c72d0de11a7e396869e8d131cb434446dd8e5a1b72372c73d1385198e39e86628cfb1cec33e46818e861a02361c7430d851a0e38286ec8b671cac2d946818e5216ca1fcc6eb07f10efe37483be87531b941d4404f8d06013a33ec67d009d19b6340804e800719b400146698cd2000a1eec3dd127d273613a89cc8dbf0f6c36f492186e6248231bc5e30c6d258e13a89629257173c4954a618bba1612521c163156d278e1fe8a428423155410848798c9621e24e8c51d13c51a5613a8694935b09d44d6496984ce27420dac031036906de01881b687f30da41fc457387b615ca2b8c3db0ae1124e1ec849289230f64248437786ca0dda1c5c033071502c601780b087c70f8c53143e187c225a2061c0350185231611588c4838f00dc0e344a787c2129a26fc37309bd12a61f084a8894b0f84252438f86de0e3a2c3c3e30b0d08be1178a60957f0ca43298360957b178c1c6851095770e341cc4ab98162278600189e10d152ade32e8922956b070411b46638cc6000a3a7c1d50a72082a36ac96701a61d2c15e86c78daa1b1a360c74f0d81253e034894e956716bc277466180060634330873b0d352ac61f684c28b23164432247278e9e1c9a4d9c25313652abe0f182c8955b1824164468f849a0172332c0030cca1a3a555c3ef09891b7e1d485710dbe1cf438c43cf87da1312037c8f10e5d011e05c80ce804701bc06883cf0046011a159c485084d03062f380c105652aa60ce81c8954f29ac02e8275006a00dc1574a6b900a29aa552c27513b718240f382c88d5f276c3574aa38aee1902550c5ef13d222143084a9f86520ada54ec51d103d2a6e2ad84fe9533182429585310c8216ec164448f8c5e123c2468908952f06bc0e84a958ca615ec2cc46998d32013a549c08701911a6633e873b0d310d0e02a8053068510be2c08640885310a42dc842e95230a1c459825f0fc927ae2f189ea951f02b406542cd83be0b1e16685c1058d2a3629c8610944317345104a8b82fe07324edc9db12cd2a262e885d30fe12a1e40488110912201a464c3f111912a1601e810a94db17bc12f8a6c950715ec2cf4a818aee153c2ce4a7f8bde185235ac5d30bd61ce436a86b511311cd605b842a8e6717ac39987350e8a18624ccc2b3056202e44cc4a7d82fe13fa53dc25714f3074c0bf828494ef02d40634a698bde29a249fc59f0b420f34295893f076d11162228443084d286e2e68a1a91d715b44754a75810e0342539c3c7073129c6193832500b9191e2cb84b70c890cee19c833b00b9191632385b50c8929be1f6849b099529263a28a4887bb0f8c1ee859e8b0b07042c2851294db29a41434a6b8ed60172534c6af13b61852533c3750739299605684850855298e26984d50b0d298629a81f294bf063c0f1820894bb078c0be4a5b8bde18ca52cc73b0cc2000a36cc72d0db1295e2ae862294ab10b42178401094d294e2fa8a5188be1852373c6e70751293e1fd8410949b14ac2cf4a4b84de0b6c14b4a498a721862523c25f0545291623f840e948711ac2294a4188ea10524a6c2b5056608c44a64a3f8822171c14b4a3d852a171c2084a3b8e1e13ba51cc25f050910c6056848508611c96276870f8e4a1c3a35bc3c9081919fe33f804e8cf71adc33d86cb069528de2688506946b02942074a3385d628c60528292945f16fc2074a2d813e103a515c0a9052528a62df840c944f174c2f54a25816e0212511c1a3052102fe05f82b49443174c3fd46e18dc20ea250fc0bd085928760cf84f89437173c4364a19913a279250bc0bd0565269e32b886286f70dec27b48958bf620fc42889a70bfa16fc44a46f7817a25c2371c1bb056119ae37b83a90cd61b8a509c86d015a25c24f7c5bf13dd084617181e7042123560a888d4941f00bc01882a2934718cc4d18614941b13bc4fec5a90c25279e144888191020a124a4c46b1291277e22480ee934b057c12a8360925b0b4c4964969825e01a402e468780060234330873b0d0d25261fe8412922b134c4ae48e9834a22c61c384fa8513279c4a4828890f315dc3a0474d8a9a15d42cb47418a9a165a144c7a513fa0a243d1838d125119ce24a850f8802109a144c9fd0bd21e943d0879d0eb60fb41ce837906fe283c14484d909b622c433942898eb61e743d087a507da0e741bc837f141e0e6c506850f11620edc3a0874d0f5a0a243ca85e511d2144c0e882b50afa096405c805c8e9b17742bd88790ca2125c31f42898f4a0fb43d0879d141a0e6c1ce837f0eb60de4507850f116225a43cc87410f4e245418782890e9e1d324b4c65d02c6133248ac7a507da0e741bf87a10f3a277c2f785f9099a1eac3cb8161134a0b7c4b442898d560a242074877827a0d2a144c087014a1e4c144817f030e073412787908e9b1adc3a6863308360a8412f840f014a1e4a3a0c79d0eb606f4339c0170126103a287c7a70f421d6c2ba88770126143c28981af038607043ca86730b3e194432e89df0f5a1e6418787410b36195c33d85390f561cfc30947418d6e1d3448a82a48ce7096402e815101a1143e04985750f421d6c2ee85e50a1e103c3d6879508aa11cc3d585ef142614e430887410ce61b340e8823904ae) (ReplayFast.packedGroup 6 0x15d426c8512829b053402e4ba78cba0fb42cf4a1d89a6156c50e49ed95062e7c4f64ba582ae0d8a5c2cb850c252e8e2f58ba18ba61f942e88807071a2cc25cfc57b0bba18fc09c864097372014238846715891a9e0d781ce8cfb0c2c18686710cfa1a9c5cd845708ba1b9c11f8b9d8be214fc3094b9b8cfa1a9c30a86190be217cc4848547047d2e6654b82a297070a1c5c18614972f09c41398800972b25142764ad58bb2145c28881af0ada2b543c14b93813e1052524c4f70cea29225c8c5b908212e3e22b8b8d8be618525c5c6150c260ef422b86e097130d241a78b490616051c4844b87928a2da25c2c5a909d92e0e0438455081d2ace5598284970313b42d4861096ff14ec3704b7d80d60e525bdc08705192de61ba841296ef009c0e74b75915618625b9c3fb10e52dc6043840e96df1c3c30c4b6d93ba0c3c4574b6b814a28f25b4c37509d929561738ae2818310a42168a550b8e04e40604977833625da51ac3fb14692d9e05680ce96cb0fec2064b6389b217225b0c0a301992d7e235840e93ef0dfc4fb4b5d828a12d25adc5ff08d6189a5acc18705192d5e04085c8969b028c0498800958f2d5c563855516992d5e312862b0bfa2d36402846b16992d560d0819110012d2e14a8a3d04e609c45a54b538e26142a5a8c4d30a2d2d3e2e3840e969b11ec5624b4b870e0db25a4c30d02820d2a5a3c231046619025a2c22b16892abe13d8aae968b05e40f949ff84b227fa5a1c25f061e0a825a0c19b119d267613a899c967f121409e84c6967b0fb41ce4b3b919a0a1a516c47514592ce623889a8966f1ee41e38a2e966b174c18782a1166716b431843f784da0ad21fac3f507ee2242598c5e7017a23d2597c27704f20db2596c37d09f62cae2e1841091f723ec30c4b2985d21e5a2ebc5d7091218ba593c2bd00f2036e15d82bd0a46036c34886e68df71e4c17687ae8a4b09b414a43078a4a1c9a08bc307022e0d2a351c6a30e3215c2375c4910ae21bac37d4117822e0af2592c21b0dbd2c8e2bb86030c7d2c863ac879b12111c5e26a84fc838b179426d81c50a25152618a8630875315241d487168cd72174328886888c719ac2314b1f85d20b9c3c84b1d823e0af258dc2730e592c6626984f8962f0ca44de4acd86c62b341af4b1584ce0a82589c4d709f9213642680150016004c39d4b118aae188a423c557108d2b6e2ae8818908f211c2ae801500162b6a587c5570f852c362ab87a6961717f42ff87d68ebf1d7c3da4b0984c20af2583c14506952c1657982670fd12c0e17582f70f312c061368292934f192c4d34aff85ea0bdc3c84afd86e20dcc2e44afb8cae210a57cc6590c96209257bc11b023a18ca57ac3db07b218ba579c36906d61c9a578c56d0a25069e0d3829895df0c243194aed91c20d2a566c327128d206640c8acc95d322cc1848ae895d724cc1a44ac380162b0a574c93306952b9e18883130cd92b962b185510fad2b5e2fc830913691f5e3eb8ad68fdf1fbc00a800b00261cb2571c26d052126d62eb89b4958b002c5624ae1826204e42294adf85de157c3154add8f7a1574565c00b15952b6e00986fc95b31f5c31586270a9a15742ff8ad7802a004c0058728959b0054009800b0e551d7e31385ff0c5615a42aa8819159a00543af4ad591c618c2563c805158d2b4e34886fe95a31c842b8419584e206541484acf84e21cea563cacd158d025613980948d4b14a4001c0030d4a0772566c6270c5617f42ff856900152a1e54389d69597004c00a86ec9593170c2134ac78c4e18ac2fe85ff0ad22b1600a801310012b0e00a80130e092b062ec829e8b0317742c08510956f0b8401e8208955b20b4421877d11412a9e1f9865109992a3e0d78a8f05452a4e2f7872f0e721cc447888971156296c1a583490c2a047421c849100c619c437f4a7784be1cbc39c88a511be1e2c14380ad1525298e266863b098928961268241154d278e13a81e3031e06ec0be85b7056a0ac405c832f00ba09340e449db812629da4e6c24b06b5270e0f18aad002924fe13e89db002524be12f878b050e21fc35c48c590c62236219885a907f13542e4483b84fa09ec1d8483781262892419c26304ca199a417c3cd0792104a415c6070591209e1fe860b01d2119c49747478b761d1a40ac27d123d039e13e83ff0166039c04247eb8c32184c22d84610be21b823bbc4490c161ddc3e9c27b059d1ee62df84108f3b171c209478b84be0a823c1c25f053d1dde30583b10eea09f416745158a2a16dc28c477581d60ec234dc5c704f60db42094025804a01120c6ca590cce1a6c370854103191dce40c81e7001620640f181e70ebf004c395475b865622323a1c2e11399005e3bf80168e771e2c39d472d8ece1cb2395c76f0e551ca63b187288e3f1dec38f471d8f0e1c72382c75b0e091bf63c186fc8de31e3c37846ed8ebe1bb239ec5ff13c50ede3bb83b68d931dd4364436f80720dba1efc03711890e3e1ef838e87170f5c1b3838a876f1dcc1db4015802a0eda005c00b076d004e00983b6802f20bc00b473b9076005a396c7eb002d1cae40a80168e531f4c00b471f9056005a38ec837002d1c163ce80168dfb20cc00b46f1907e005a376c7b9002d1b26413801687630ec400b436f86de005a1b8c371002d0eae1d5801686db0db400b437386e6))) (q (ReplayFast.packedGroup 6 0x1754188856f0c612d360d281d287930f242d04b3d83220684378494184e2250258bc60104de0b7c1654ac783420a62562c6a90dcd2b0e3a888ab0c212a7e338853b0a821b9a53bc40f081a02641b64a598e8a25ba0f9c53103e52896195857f0c81268e139872a93070bcc14c4975915625ba4a9c147068e0aec0b68215114124ee24289a2911309dc1b748058bde294205fc279017d1e8626981a503260dbc28b475b8f422b0a157c953055d1466300860b109905f6116823102f909fe00a801300160edc13f8afc89e317c429d861288630dd420a42b788621ff427885d311121f9212ac255048a29c402e80b9056d13c621887fd0a3220243ad84f08ed702d4498475b88621ff43b585eb0e72237c3ad880f04be0a140c387b305de1964563476b8eb6203c21887fd100a1dac28e880d0cb2095c4b087e51276074435581af038222943c18303134a234c02e496184ae21d2444c5cb0b9e17442e6880d100e20440e180bd153d13c627887e48ccb199406e475b88621ff412b84310ffa146440489610eb5220e0c1818b011206323adc88308be2224402876b0c32185429c85ef1022194c3ad8599134a234c4ba44f1900a1dac2198807017a13c4067815f14e1220e22f888311131d14476888892c31464404845f08621ff428e880d04ae220c3a588df1277095c0e9887502fe28e43f248838c32185429c85ef152a204236bca3b12dd146621887fd0dae24ec32d8519100a1dac44185ea92771b5c21887fd09c220143b588890a3a20341f6865d04ae24ec5d389610aea15f42b588c1079a13324b0c7fd100a1dac28e880d07da197449d8ba70a9e15f44608b9b099922265d185ea8daf1da43ff88030e721cc446f88ab0dae203c47b81830316222414380890cce1fac2a0853b0dc2116e22d8b8c911316b44e78833111123de14682850112022c2d68263139e199c444c61308b611845bf4885830e150c14285ad0c251b5e21887fd100a1dac32d86d71107147440683ed04ae2e9c49d85750afa157456288c108d2133236bc4310ffa196c39889450e72237c36b87b3030e0a1414685af010e13bc29c8473145e188a36bc2ef0496258228cc5d10ba6173440387e51022225458b44e78bf62e7c2ee88f7128e0cac4f644e394b21b5c1bb448f910a2772218c8050ed6123c0bf81870f66138c4068431101210cc273880707e20e342f1824f11ba23d40e68137110510c6247818303161da43ff817f09c620344bc87e504be061c3d98431050e02243338087174214642f5872f0e72229444b8a2510ee29da28cc17f100a1dac3ff880309d6093c1f681cd1306070440788d50fd6280428c443192f21f945d088050ed61aac452824f039a06bc0e08783061e20442bd8b3d08620174404865111112cf65df8bc289c7123c0c387b30316060c0bf84e30ed21ffc40185cf0a3a2cf440485eb0e5e1ce4452889711be28942e785eb0e72225c5d98348944b20143b5830317721f945a681c90482289446a8046969b20143b581bf037623545a680d0977320143b587690ffe200c12f830d061e0c2c1438811010e0224333866d02860d3c11c83ed0ca207344ea88d5151d2cf62e7848f0316060c0bf87690ffe0514495872f0e72229444b88df06960d3c18182390866201c27887e504be2d2414380890cd21a34058880191860a8a278c0bd019a24c44a880a31001123e2788bb909e2138c079851d101a1ac444d86ab11e220143b587690ffe200c5e08ba1178627fc218880907da2cf41cd8375071a13cc40385390b42166c32b86510ada15f4407881100ba17bc2a0853b0c620c4402f848e88631aac47888a50866201c273838d07e22cc453587e5038210c25e1cba10d5623c4452876b008e1f9412f85190126028c4ab81bd178620242198807017618da5e1c3ed167a102c1e784cd090a127c32b8811101e0c3c52d4bc18a3a20345df851d101a20143b589ff17820fb459e88d506ea15f44c384f297830d14404816707e2139a5dfc151025e20242198807071a178c46e45198ed620145dd87e50ba6032454780ad05420c0c18788110af617742898519175216f44d5838d0c922e6c221813709492ef6068812b01992eee0e181d101a2033409589fe89e3138c402876b0ed21ffc142828d04ba097c131826501161f9452c86d709e2147440681c30bca0ad40e880b913fd13c62d385eb0e62251427884ef07760dda5dcc87f119a1cc45d1c5cf1746203244ec40f081a021c1ba889d05192ede34f866c9767173c2f5872f0e721c4c44b88df069604fc0a18b850cda199c4198bb2970b086c10b85089177070c2f282b089c7134440684cf09c6202421988070bc60e3428b88f513e606f405b88008e9b192c2ee88f689c70fb4271880f09a22034402865711762e143a68ac4970b138c4078657068a03cc140855d08ee18ac4c182fa9177138c407834501e6260c23485ff0cae0a042d2c2fb0c4d139e21988bb100d138e2d485a50c26138c2738b848b4b16942d7874b0e8a237c476828509ca17aa5c2c4d1101a16bc5d187390e62237c4a288ab050a13a45c249838cae260a5dac183031620cc3318bb381120a1a5d8c285175f16bc2784bad8306199a5d5c187047d05360ad814c966b15d426c8abc8863178c28a85170ada15ec2e18811061e2cd421886349753) (q (ReplayFast.packedGroup 6 0x18fa652c0b7019926260cf89889947055402e4ca18016004c00a86fc993f0b8c3124c9d93fe21d2464c47f172522d61f688b484a7094c0aa88c880db165c036859899372e6c19d8998931f06ec4c74c9980aa059a41fc83f18f5254e0a08952992f05540684c95894a19225bbc1c3055e21d45bb894f018d324e06780cd129e009c0e44b258a422c92648c13d1895323e2508642991b17ec326863e9917173c2e888569913192c3134c8788f631f2642cc4d189d30961fd8c24990711ac4284c8188061722444c279111131fe0058013002a1c7a63ec0130016005400b4c7b870e0e0c63cc3b718ef004c00a836c98eb004c00a800b0e3931ce23d856312e531c662b86f089ff0e0c2b384fe98df096c636c3f107b9317623e8c5c935f09d44d74a0d941a0a12635c37f08292b6e2a68ada98d3192c5884c678aba0fa42cb4c65806a00e42164c638676190c32084a318c315fc02e4c5f806a00dc15748ff912a23fa528c57b0a251a5e23d8818880b170c20284fc85670e3415945a38b4629420bec69702f9002634b8008840f1a5c103410f8d2e043a12ac69704a909fe34b827e93db1a5c4f640c18d2e03025ddc6971775053634b814c89cf1a5c27349ff8d2e27fa566c6971599002e34b800a80271a5c009493f8d2e24fa4f1c69713c5005634b801494e31a5c538494f8d2e253a19dc697067526fe34b89be93431a5c4d049998d2e26624d9c6971365253634b894c928f1a5c4a348d58d2e2352460c6971181264634b899092ab1a5c4aa405d8d2e017244fc89f050931760538c5b870a105262cc47f189a079c3c8468f85ca1a3a62bc40d0052103a62ac06d03a1314e040827b0e59113622685c894d329a41424bed89b218245f64c5186fa1052627c7ab08fa11b44264c4d88fe11ac23d875a98970c241a54c4984ea0ad2623c2e30c5130d617b8c34988b0c141a44a178bce09d450b4c438dba0e2a4e6c157139931060d08c2c987f02940684c3d8e721cc446f88ab170530ee2f78886915309bc4544c398c261d1447685cf0bd522860b588a0986f118430c4c1b98360a3261ac09d160130ce1fd80a5082130c622a8a7e985f0ffc1b84c2d81420a62615c0b50569292e0cd8a4a98530c145834c2785be0a4a564c1831121146e564851a96d705fc1ba8b6a981b06746064c2184ce3082609c07305452d2e11e8908958302945a548cb8a3a232a532c25f061e2b0252fc6e5047608f433f4a5d98261ac24ddc8df13c9232e46589d08fa70b7c1484743847207322d3c4550b5a0a1c0438414854b1b0c35c417d97662f1402e400985c2003c00489bb03c605f400a87430fa50a7615285a705392836358867511361d1450649c394ca18ca0bec00f001226ec170804302fa270a4dac1bd14b92206513825f1101123e24789e8821f078c007800913760b8408789c3058e010c3a1c0df001e26cc52f468f8c0223fa087c00f02fa30a44a78227021e04c434743418bde26d2087c1e3001e00244dd82e1021e1f4c23e8014840f154c613417d83c6003c00489bb05c209ec021803d002a25544df84dd0fa618240988743068205f411a82070a6d30a60f1800f001226ec170827b031e297c55b8043002a13743e9817d02620172613c567002930961bc847d0819308e31283cd0c4d308618a8ac0983f21fc45589cf050d241e1d78906983b11ac23d87ee9837022c41949bb85c20394305883b137520ae191882a983301bc4da4c17863e0b1a60ac5c114490f162cf83c50b31304e44d89d0857f098439787390e621b0446f88ab057e0a140fe861294b319d452c4c11944217aa145c2610515303e2a6862a981b00fc1094b1b84e22c6a605c26f0525302618f81ed0591301e0d0872c9547180c5514c0582ae300e04f80d0980307b416347d38c121f4a5ffc54b09f12ff623e846d0fdd2fee0ef820897f315343124bf784e20a4a39ac4030e692fd62a0845d0c311a662ac854b1099052634c814894bb09ec26d818f14b92fce59b8518968717645a14af1835e2bc25f8c5610a9e21325f7c0e502212fb60f3854f17d715d429b4be9965613da5f3c9c906fa2caa5f2c89517c711ac3114be1830e1f224f1c00f13c523ae2f188ea9787170c5e144e386ca138a273c64b09cd0fd61b483f496431e7c59049c384f6270a4a6cb9b12991a6e13e869a97bf09345544a258ca6289219cc5e10671287e2f38a1e972f134c1bd4b1f8ab20dea41bc403106d2b762af8adc817f179c05f4b0f8aae263237dcb1f0df52b7e2af8b0e9597196456f458189b216023dec7bd1595039e04980e68a33182428c43cb84de2e5a012c3cb00490e3e01c838e97bb16d42db822d046a14da5e4c2e10226043401f80e30de12146428800b17912f6e05081a105292f665b08bd7977a030a5eac1e7059d2f4e0568b9897a30df42084bcf8aaa189233dc67b0f052da65b4840c979b22dc30c4bcb80a6030c0674bc990a2005400986f0945b16e45164bc786fa27d25e2c275037e0cbc1584bc3881a103c014807d06e52f062e38426977f136c0de851292eb25d43a84bb989e22e2a5d9c2b5026a0ac2145c18705152e8e1ff8ba10b8e0a525d0c19103420dc25b7c411081e0dd422a8b6f09d92e6e01a803705690ce60df833905611b8e13b86e2971b070c15a48eb871a2af4475842696ff) (ReplayFast.packedGroup 6 0x121e33f866d176a023200dcb070d961b3436788f110fe23b467e8087050e006c25689d680372c1c366887f050e0994131814515d20a3436887030d9e23b434986cb11e21fa43b28cfb090e122c08080fd0036199267ec3fb0822103c1be8c1d0fea33e659a8cf899f733444eb84b502fe0a1c1f2808707362cb41c687f519f324ac3fb4cf78bde0c3c576c1150c2a12b42598aed14b512c65de805c822b1cfc3a588f1112e12c452d4069861e03cc0a28b070cf61b2c36681af114a21fc5a18a39113202b4039817f003a05ac04380c90cc607343458069016204540b34a378a3a28da67ac17f147133ce4a088f318821caa678c3db07b218d2677c30f0e5e1ce4452889711be29941a48a39035e08e45454ceb834a33aa676c09119492fee1208bfa980f06446034ceb83261cb263ec54d18f929b6411809f14da117c3cc4a6d810e29b2597c093165d270e45288f113861e2a674c4dd1995339e2f1882099cb0a744ac882099c7178c66b4ce1853a208266fc08f021e1caa66ec8390bde2bca62cc2e30c02171c1fe83ff198231640f386290ad21d6a660c2c919820b3a66bc4db199709ec4774c19851230643d14c99828a117c64c429d92e20e3414e4cc1826203ba0d3c0a1034d238e2fc8c2111c618ca65ac2f705f21eba5eac27d01c62f540094b33842e086c599829e869b08f41a64cb380560e624f5c8f1114a0e344f5829d815a0a7228dc223053d0a762f1829d054206bc2d689d70c6212142b6851a978316ec5e0408f811e0212643c46b190d32664578a7e992f00bc018829c992731ec209408584fa0212613c26f184d021605b80848acb15946454c43861e0c243f240858806021205fc0bf15ce23125d0c01d02d61a1a4adc0ad198102fe05f87ef84da0304356c0a5019a0a545ed803503222e841b684108183024405a80cc817f02fc3bf80c10bca070c4ad87ef0d59256e3bf809f17751ab664c80ce8703093c46b42ad8126028c00b40c1817e217c3ed877f15ce0e3c48e885d0a3a17ac39c88df018202d405c83808183033449880870146005c4598cb3101102fe62180c10bca336405f86ad0bca027c4ad80b908661f6464b897901a201740bf813d178a24cc40340c1855a03041c78c930866215c665891d0e8a2154476892a992703041c7809f19ae03345de80350701256e04f80cc8183179c05e8cc90182256c49880a306dd0ab61568c4395ce2d86219881a965f028c3954ae78bce32d2156cae7165e0ab23d0c1c30bca1e844bc4b2f8bca336405f86ad8866070c2f287a30fb205144bc81d102fe08e449986ad100e021c13a817d00d20342573c2ad0bca33640e185e5013e11fc52289ab0b8e144c5d982b1046a325c02e40bf8386179405e80c1017e32ac4ad8c9306dd0ab621982ac870327fc4f98cda855b310c57383810bce215c3d1851d028a17ac39c889706960d3c1818239165e0ab40e84b2f96c22cba621c3810bce0e3c48e8cd4965f03344a880930e3d2b9e1c085b9148b027c5224381996a25341c08b2f196a336466684d10a3a24ac39787390e26225c21988410ef220a43d18953028a0adc1a5827506060ac44cc81af00be142c6218ae699b7267c4ab4c99989232641574b2f8702138466c809f08fe23246638c9701a2103c1bf85c71332253c4a1494d88661f621c0ccd9196a0e3c66a806b931e0e6c1cc838112ae2cbc05a80cf00d6253265ac0bd12b602f44988cb499b300d401b805700b2317c624833e99af02d404780cc99ab10cc42a489f8b5a16a444f4cd385c61eba668c34b0d961b34478887f13ae0a12667c3f10735030605e80c096f72dec208469788d61a5a663c09f0abe331a666c43310ad254e39c88df1166254c4f24c319862103a60dc0df1835332e42c88050f45332605e80cc998f11fc17c8a2f0c510eee1dd84e2998b0dfc0164cc38a6231fa660c13d019132fe397873911e2225c31984b189620d2a50fc5c71112287a499c933189532f638c85729977063c4d981c8993304b464c833e997306fc0e44cb78322068400b4cb186960d24031823b0291026e04d8cb0996726b43bf81bb12a20cc445c805c9963023c00b4ca38322068438f4953803a098418485f90e5e1ce43608897057a312c4a98348993f052c6514aef8bf22bba5a9c1af16a5322e3008c9e9837052c0854a85801a038c542805c96c715743eb4b31828619c247fc2f911fd2c9e09f81430cd92c762ad885c811b306c14240018002023256bc55f0c5124ce49989e491c32c1c4708ad6938f09d405a89c695132c74593499b8bfa2d8a37bc09901562bf212ac2551916173c2e987f70b96143e05e8b3112620334051888913361c7212ac5d304aa143a042c0e3010909560e182550b9602f437b42559962172c544832918be0952544c5d11962206c6598cab18be1fbe05c8c9c8a1f172c6588a89071a2aec2c0839b07821fbc250850e8def0ad42e386f6996b02f45988b6106dd32ce1818333100e070c4bc81d102fe08e457589e492a701d44a94cb18ba217342e58a2110b602f43c781c316ee32c25a8c1c316ee2d42658c0bf056a09dc3784b5196a2222415a4caf87e22a0a647c605191d10be301842e84ab070c12a81d0947728ec3094cad8c0a128432441a9870e06a427e4cab83860aba654c15f029e0172653c6050942)))) (q (q (ReplayFast.packedGroup 6 0x2db220ec751115630c20f0c01b00d2218440e80bf0fe6078442f841d0d561b2c397873f1472285451389dd09d607fc42e8a1d0f81107618788a511e21e2c52d80ad083a106c429441d87f625c20f0c77d10860784355872f0e7e226451389dd010e147429c8be710b907862f7830f114a23c40f084b10f16296c5bf85eb083a2a4a282caf10c6112c612f830f114a23c4393850514c9078618788a511e2244c5324069817e006c3f981e10fb601a44048267103a029418780d1019a04f40568904854b0294139827117b2005a0f0c0bf00361fcc40e825f061e12c440485f919de289c4c9885d0a3a217c36887a5054a279c127855f03ca005c46c8c870bfa07820f2c18f037a07320f0c77f09b215d429b859b03aa07940f083f113b2005c02e86c1012602cc3658c9101910a9612f830f01460dfc4fb841516561ee42dc8c87175215342ba8537035e075453282a513b11b46140809f148a23240bb85c30b7216fc1ff837906fe2b5413f8ba9037a0dba258c01b103a02fc3f986010da21e94438899310ba147442f84b113ce0b8c56b855f190e13640f38bea93cf2174140830f0efa210c3e0818714721aac33a88a50d9e29941a4834b035e08e410b823d027e073433681ad0d3e05a40db44b18efe028c1bf89f7082a0e742dc8c8707e22ea40e084b093270df448e8993161e217a4c9c501071e0fec4398557178e321a438c25f061e289c440872f0e72229444b88df0f1629941a4834b050e01cc0b58217027e018c0458aac8da3180404f847f05ca05dc314855d18f9110604e82f707f323cc14eccb705310936139809105290456479801680d30b7c137894111e62f6c00b401b80d2006c03dc69316c101a605f801b0fce1f3c08a843314da097c40d806906060c5403d87fc82f72964463407b87f61dbc208840f13ee0df41bc8455103e01ec66f84830892111c41d883705a2078c1b6407b90461ed40c38a6880d3208c40d83fb14da17bc3b688130822103c4fb837506fa0de422a881f02f6093466f87fd12ce01a439f818b03062294478807b19c10936411881b0bde1db440987990906201403484430e7e062c0c189eb00f620820bdc7b5030e01a208ac01b022a2d820bbc3fd16bd04561fd80bf00361f9c08a80870126028c39588990d5621fc45288f10e6217ac12683150ffa05dc0e781bd02f620844ae8a9c82ef0fec0c98177103e332c28e8ce6849b1e0c14e81af1042073c28e8193103d045600d89b907f602fc3f38411081e0dd4235847b103217f44fb837d019a2ef440f80b701de04543958303062a1ff40f7827b05a1084626b8a06822b105c3b6881300d205fc0c58183030e1ed402287fd0bf201ec41085e3071a136456a407b84be147426885eb0e5e229447887270f1618cc03d84410cde0fe2022c55505c6079c108820b049a0112034c25f050a1aac35888a511e2226c672401b817e006c03482b310e2021418780a5022a244453f803508aa2e8c20742b3814a0fec208840f187e0f1c15981090906110c67686ad04e22f044fb836e85670fec2088299052623cc4a081a10b7631941b64069803602fc034894d10e20c3c21988590bde326408a86d11832277442a809f0a722f9a042c43310b101a605f801b00d21f8467b87ca80d302fc00d82b3061e105c0428c9910721e240344085861e02142f78aec82f302b409e8992810b212c3c4883902f2027c1fd8c25081e27dc2088c4f06fa219c042880f12a624ac59a886a810b021428c873b04f6002426e85c90f8e178c0c3886b091714744404311833a00fc66242b387f61d9c3fc848b0f2a117c0a2880519321d2c3a2874906260c4444b88df11da1c0c1a782b30fea2f441be89f90126248467584fa856705143f687e90eca121c49580650fee12d42f182b2891717bc1fd809f17a21fd424589ab17260dfc1bc86d11886021439680090f6225bc0c385430e7e232c47888eb0fed1b462f78cbf022a17ac4ee8a7f09d612cc2568cd089171fd422a8bfd14fe1d144768cf88037006c0528c270d2602fc245830f12220344056813d06961b2c45288f1054225a45434693814a0fec2088ced0d5a16ec1388c6513ee0db2332c8a30511122e43883fb122227dc05b8b1b0d59006e05f801b0f961d8c187848b0f260514219834b0fb21b2c36783fb114a23c447689f7053a1f7c49587dd06fa21cc49084f708d62b92245c01b1372253200dc48b003610cc3bc882900d205e452288c9198e16e41fe83ff06fa0dfc1bc87bf0e3e215463f81871102147442b81bd1751122e4dc83fb00360c3c0bc8145160e19ec36586cd0d9e00c445288f110fe23b451c889902fe021c245829d165a20d449588308917105c034417984be1d643cd828913ce1cbc39c88a511be29945a1889900e62e8200dc0bf02f221c41fd89b90f2a05144fb801b06260c4462182e30f62122c39c85eb19fa024c39686650fea147467187f68ccb33ac26b895c89171d9c3f687e90eca225c46f834f047a19b4243808d0fea05fc4c2837d124105e605f8871017e0fec4dc879513ee006c18183130622310c300848b0126314c39682c902f207bc0b98c1d0c4e18a42ca81ca89171e540a283fb0822103c1be8c1d0fea122c39c8cfc89171e543f687e90eca225c46f834f0472121c02f823d004a1ec42a681e7041d) (q (ReplayFast.packedGroup 6 0x1b842f98b8a9977061c51c4c698bf631a2453c34b114e1e2a5d6c18b175932b610384fc80cf0444033810c95bb153456e4ca788021284215402d833a00b264dc44b095131861f885a0943b178419d8c608963157450e40e18bbe12c44b984810a9a09fc57884010942114c2bf864301c20cf264cc25f04c21f92423c54d108d04b6096833c94df194453742b186660ac2457c8af0c250a464c18290992715743ad44818aba12044b94c91876e004c57e490990822422630c6510c86190424f8c60921f113c4874af583360a5a484c8290ef2242229ac53516892b162a38618847f21ec11f8771158909ae57a85ef1095076613581d913b1322e11186309913043c38e4c35807224a2489c5ef0e961d5c4ee89130c612c5e3ef838d0fb11dd644c86ab0cea229447886cf19e2325c2e683490696050c09f8b3310f511e632b847880ff317c61a82df184e2c5c479894101421dd403f80b901dd03f606980fc990f16bc2794c79851e2962635cc57081a0de463c4a5f8f8a043c52f871c8e5b1ec40878a5f0e5931962e184db14ed318e2fe8b1a964b277453f83bd08722c92629c9dd14fe2e741de8462989f151c29f86e68daf061c36b4c478ab213da618c60b18f514162ec8504984b30942074c2d814e044a53bcc5714ed30962068c57012e0db2515c26f05ba28aa5ffc30f19311b5e2a186d689ab13545ff46d186fa25743688b2c983318046234bfd93fe267a5f8c0a318d52fae32b8b1097c30e1c5f049278a7211544934be1814610525ecc02b06d92f5613a8a171176279a5e8c4eb13b92f3604381769793028c0684baf850a0dd45d74bc388fa11b452f4a9381221c124fcc1a113f100ce01980310a151a8613388a50d8223c461089d90c62088c2948a930ae21a843914b058ffe17e45824b8d8bca2e32441c0e30e3901fe30082df04de0b2458b888305220a4c4a08c5f004e01fc1d9488391062d141574afd8016005457e4bc192821c1257bc11915ee16b41504a9384ce17e45498c20976b034c07f411d86960d24031811c856708ec15942a584da0a9215fc5f5057d238e2ec88e296a317945a8417d84ea05f25cdc5e11935270e12a89c2942716dc50949059736241233dc2550cf501161d7804491c70c544714a8585c22a125d0c5e118c52dde0028b7682fb2e6c0be4b83821e2f22497c255125d238618488e096bf003c65d450f8bce143a465c5cf1195271e04b89c694bf0b8452f4b4b8bf63222063c15f018d2cae01a8bc28f1709543c5478384aa1e0a58dc473190d2c3e2ef8cac95e3177c65349af8bc226ba217c5dd085d2bb6175894095cb157c5f846998aae1a6256bc26d16352626269898895ab0b7c669452d8abe322a26fc52d09bd2ab6372869d036d158e2b187bc953b17f42ff875a823b04740a44a9385762a1e0b781b694db0d941b584ec94bf2f54304801294b327fc0e94a1d88ee188a509c5bd09b62f6c57e4a078a7227424fcc1910e750d360a1834c93d716dc29b49e7871e24a205fc19b017d1c3e4b785430e1e27424d8c8d5018d264e0d08704930f23cc4c1c19b032206843764505914a23c42828c208fa709bc3e949138ada261a482cbb313fe0722462c94105320a4c0d0819b114309cc376488384da25da349c36b06ca13cc41845698aba18aa27dc60b01ca20ec16544b18c0226c2159cb9d1695078626a84f882f315a4314401b9692006a05fc09d1305006e52f8b888013006c0f080090fc60acc46240098036209405f87fb10c60784437884f107a1e3412f800902f2117c22e84570f5a231425984fb07f621a4258830b060a204417087c9118e19d436787450f7105e6004825f109e20f43c688c507f613ec43488710d261f240bc830510220b843d68883125621b44da8abb12e202dc1bf86f09107097c43887390e62237c4558c1f14721864278845b110505e61fd817889630d2c36586cf114a23b43c5892b142505e63c58179015a1b3c4b888ed125621b20bcc4b106961e2c0bc87ac8d271ae4452887f11561cbc482400990c6002422a845f0f5a027c349400989f621a412f8863118a21c43e488a100121b34367887f115623b4482ca390c3213ac2f548a184be21c43e483fb13ee0c1440888a10e6224ac43689b512e202dc37848a1860a2044181825f10e21f24427883d0f1a21fc4558a3917061864278818b030617b42f9818d155e01c603886f080130fec4fb8b0706961eb409e809f184a032405680b70f161bc435c80091156259c4084871918e150c5e648538b7e182c3048c928f732d245ce8b4b171113ee3c788c507f627e41be8921082213ec04981930de101a600e878b00e601a2349c9b71189078600d81e10fc6218c219869310b51dfe4a088f3167a30b437846d1814624820f0c0bf00361fec412886303c21eb425888c5060a20443d681450f1e0fec4fb86d10cea21fc3678731069e08e43bf809319b51dfe1fd817708220de41be885110d224ac59a886c8da328e444c817f010e05dc208837906fa2144434804517c112c64318b070d961b3436788c5114a21fc47683fb0f1628e444c80ad02fe021c4b88b2d10da24ac43441e1803626e4462406986920d2c3c18063042e228200dc0bf00362074034886103c21f6c159877f014a2e8c3f982a508220df414a80d110ba066c09e87c10a86) (ReplayFast.packedGroup 6 0x10e688880d00461f7c42488350f0a027c0218491165a219465d88b7011d124601187df04be212441a878502fe0a1433a87450866215c1fd808f10ca24045f3408f99a6097c2a18871088e11743dc40438f8a010c2488433033a023c42b40438f8a0b843c3803f007a010c52f89bf09f51246170809f0f0e2fbc60d89b3042615842a78c748047124442f802304de02943568929194a0e3a248c02304de029414a8491086633b442b46eb8c9625ca011c80d0dd6008c42f46ff814a28ea011c0a5004620843f787f71a2221ac2398a3a8dd7008c41087ef0fee2034688886b0ba60c1413387870956286c2198857014a177c4dc83fb02ee1ea42088b0718ee1b2c45282a1015a21e41c888f4888f17cc22b861087e717e448540238dfe0b4c40682eb10d617d43f787f704ce0b9c3e282e90f521e1c223885f02c6174c011885707e621b418a81210e7e18542c8c455146904862fa86c111e22764090821f057a296c31881db01ae1baa1f9c49b0b21008e587886d0f0e1bfc17482e7088e217c32e81630b22127c4a3836113420fcc0118aa6961f105c1c7844710be1bfc17387c505d621ac169880d0fde1fdc587886507da2822587c3150ba617d44b7873f11e2095c318856d174d111e37f82eb10d60ba425582e70f8a0b4c40687ef0fee1e1c2198857014a0fec2078411120e0df41e38c770ad621942238443161e21b432985df11ba190c1c883510b41164632e84cb07e626842c88360961f174c2fa83150d421cfc4b74a9f8bfe17f463a49c58bea17bc406832310d91bfe479894118821c72122c24506b917a62ef864088130ff42048cac8b1f18b450d4589814a0a52248cbdb03221c72047c08f1911094e30385df0606128458786430b1e192c4358303161e15fc21b81f70bbe212441a87870f0a329c05e80bb0fee0174186830b00be094c1ce87a906fa117c0a2886510f62a7c47d43cf8bbe153c2b08c7509422c3c2c48642874f156c4e2421b8c5a17a41a2800909560d1c09f8143027a17bc42f85e910921e1c3c28b250e7e23c452d8631090a086c33886ff0e4615c428f83a70922105c1c783ed079e0e4c2338c76964b04fc2f78849106a1e1422d86150c2611541de853905661f145928757138a237c43284f11a2527165f088d90e3a065c4e24d138f8a212441a8785075202344c087de964b17bc52d8b250c61344642488350f0a2ab62fa830504ce236c3a586150c260ef410e86b9114a1b0c36582bd05760d2c21f8523096603dc231421d8bea174c46d874b0c2618541de830504ce0a7c5db86cb0d820af415d843f043a05bc2918aac976f0c1413385d3053e0a842fa86130c2a0ef4622834b042e018c08c84b310f6052422d82b291b70c1413385d3112e1afc3638c4506960a7c15d8117042e018c5db8a868d470af446d861283bb1a8c0ee4c2d807e30b2618c6571562125463b85fd0a9a223a50dca1b001114be2df840d075e0eb43c38c7687070e0c4068b13186234421c1c52f070634462df85bd081a2dc61e684f68a5f14bc5b88bc718e92dc62df844710e514be2f685bf0a7214bc3098c750e96111c46f8b7111652c4e305860918e923261be88c8840f081c5894cad8b860ffc65683709a1f21b400485ef08e621aa686c50f10ad342e21d8680948311f41bc8b928ce70df4520440184aa1004213867309420022201c403016e10b2684c36306ba057c4aa4b3b82be0d8a0b6c2551675048e151829f024602c2001c21f003a276415e86310a5205b403a80028d4b087c00e831512d230844ec863100e605ac3524d0799320a1263bc37f06f231da64dc90f058d3246368891d11d2064c1b74c79835e1e0a5f5c7c312721f1251dc40f13530ffc2e386ac8e171c2c2f5497b88e625ec4d483e7081a2d9464d470b8e1613b23c7c473112a195c44784b10a9a0edc3c78176876f0edc00a800b00260db41b8840c8f1f225432b847307da130c24b878f099a04bc3138c7908e60ff444a8657111e157c1f684c3092e2fac3c78c570cae11cc1f684cd098604bc4ff8942941b16e4648489f941a227c2d78a3a8a9317e42a44d0582fe061c681c93503a5340618a892e99ff0fa41ce498b84e2262a67ec1f7126a303216ec2dd0f3133ee45b88c6986318246184cf98be214ec3084cf787e2167a677c30919cd33ae30485c8811b13ac29d8541011a1b82673c5ef0b9a1cbc39c873111e2225c4558a5b0c622c941a44c2f89a6245443988e9032630ba5e8c6ab0e7e2f441424c9b89861dd60978c9a86330c3c3ba42b18bc20ac2090c319057a04843194ce584c2231a60bc2e1029a077c60b4ce3828a0d3a646c4971919321e2a1896f0e961d1446f870d190e0a1266dc25504c217d44f288b314a6184c0c581830d0e13a466d431791722e6a10fc3170576087c3184a518bba29425ebc6010c4d2b8e1d683b50ad527c62f089f0927717341f984cd0996115449d4987930e2b8a5a3c247168e072255fcbd70199287638e851d0df907ee2fa85eb110e1cbc39c86c1112e0aec08b8349042a07ec43d48c184ae2afc0b288c1143a170419c4ce1824a1e2a66fc1611952002266dc0770e4d334e185823b06912fbe2368bee83c3154c0f04cd183361492665c493096922b61828a53115a2c1a623cc7b188d331e4b388b7116533160c981ca997f))) (q (q (ReplayFast.packedGroup 6 0x8c04683010f5208d43fb817380461f7c23c886b0086217c0b98865033e156c1c18a9b074e10144b284f908ce171441f417380461f7c021885f106a1e140b9874b11be226451c808b0112060c494866f071e1bcc20b843482e711e4435804310be212441a845b09e224a41c78417086a1bbc37486e50a821faa074c6070c82190c074822f05920b1c13e890e81d3004413d890f059502363d4808d0f8a084401187df08f221ac021885f03d21fdc12f80e910ca05ec43689290c0e19444de838e81d31ea404687c50436008c3ef82110086217c23c886b0f0e0e0c07488d904f6135c1648173059507a63d4808d0f8a084411a417382e607a448788d5098e13142c984f88437084410d87f7046b010c5ea885e843711e443580230fbe010c42f847108ce31d422a825f10e2219410d84d504a621b210dc6510aee152c323421180461f7c021885f0f0e0c0c108886d066626fc3fb825f04361154238846718ea008c3ef847910d6010c42f887110ca194412c85770a96166210dc04310be05841f78a62842311e4435821b0d9a22ac4b78a7f13ba219422a8539042203a2046c7a90086217c3c3808d075e08d423884b1059a161c2b0887c859b26fc0b083eb14c508d6021885f0f0e11c42978aaf046a1c74049827d05920b2c0ef8083136108d60518c5a81d32f8446c871c811b07dc3d4804310be1e1c5898235059a12c425c886d011a0c3c3fb82750d2a2a9416588d518ea03a42338aab00b912e6021865110bd12c618181f70086217c328808d88f221ac01187df04aa212441a878510da17bc67385eb04361b2c36688f110fe22ac318845b14fe27742908461011a0ea210dc0230fbe11e4435883519ce095410d85ea859b08d423c886b00461f7c3d48255106a121416683030c7621b46738a5b0bd61d5c44b821b8696086c1a442cd846a010c42f84b916261e1c264844f08960b2c62b883a846b010c42f84b10b4a08d426482cd08ce058426642358086217c1a280230fbe11e443582550f0e0c0c09c89b3046a0584266846718ea2a044368d0f127508d63c3805d046a167a2d2c04307da217a166c04310be1e1c2648827089e0b3402e44c998ea24fc0f38c9a8963010c42f878709620fb426584c311aa054423381df127e277c16344b18086217c3c383ed1562132c233894f07b911e6021885f0cae11e4021885f0c02223c23987870962153463a83fd081a30c44f34479868a010c42f8023101a215c0fb84c908f216d42398a2d0b491326021865710bd11e6406885703ee008c1a2804310be132423c82fb08e618aa264c0230fbe203442b804310be09543c3854d0aae157463a886508d233940c386ab11e2132443685f9061224cc59f8632899311a424b8c8d0afe162c46a84c890af215c43687c50086217c32685fb0abe223a42bc7c500461f7c021885f08e6195c2af8623153e28bc59c8087027a2ba22c3c2350b0d1a86043892e8cef17e435240038bf2000a2f4c551178d124620580d084b70bbc5e740e185c20382118cbad0dc10386087810d185a220a04bc35f06c6096c4aa408f88d62b72021c49110d6023c3fb8023012e010c410825701c2138411882ef0866215c1fd89f7128508c601187df04be09543c38d0906ba0d8c406815f19522684118886d0bf20f7c355858f95160a1227dc2f11749124627d87a9011e1fdc01187df012e097c021882104ae03840ab8ba509220d8417689c512da1f1227dc08f0fee008c3ef809704be010c410825701c21e1c22f88710f8a1244529880d05aa3422248c0230fbe1d2c46f8a78812f008c3ef808f0fee097c07080431042095432c865310d621b42f7817b0f8a05341ef880d09220b5404b87a88923023c3fb80230fbe010c410865310da1964435825f01c2117c6828a6887bf0c54350414d84aa1cbc5e885ea812f208412b8787012e053460b85610a9e039463a4097821e0f7c38e80e3012e2f0c08643df99fa30b42b0854f08da31d21e7c1bb198905360a68c1703be041410740e181c21ea404f804310420a8e0ab80d084a705fc53440e181c22192106c08701460a344908a4881c3008c3ef804310421e1c07086590ca621ac43685ef08be1854219874b0da2215c46f837d07f605fc5bd40e18086208412b80230fbe1e1c070825f04c21fdc406894b063a32a41b040e18086208412b81d1035e2d344cf871d03a605fc01187df04aa0a1435588a501c21fdc07ec2a3015a24c2070c787129602d465480ce8087010c3fb808f88663432021c0230fbe095441a878504be023c02186cb0d9a229443f8899147210cc043801d02fe2cb44328cbb03061f1412781cd035e0a7c151830d00e62ae2047c3450956163a021c29b00460d1443680430bf6192c04787a908fe0384666408f8086192c2fd8b0706061e1c21988570bbe17a43218577094231d463b8cfe8087008c3ef8b4904be212441a87870f0a21ac02187a919c6117c583808f047a21c433e88650e961b4446f8cf4811f1e1442480230fbe21ac68887a9028a10cc42b830b0606117c406860704be0a6c3e283cf04a603f4047817f10f60a140ce818f00c21acc38e867704fa2ed441b40fd80461f7c04380a301260a1c38e86b304f6078c33b80fd05a1023e3e28239095621243c2887b00be07341ef820d004a0e7420a83e90905) (ReplayFast.packedGroup 6 0x1e0c12b8a968557239415587f304be095426e85eb0e72237c4638285129621724b2c5390aa200d442e49579636196412b859918de234c2bc805c89bb2c6c203851d10ba211c5e344078cb2095c2a682cd0b310aae2038b1b0822024c051801709ba09dc2e48957064a0aac490495792a202e4062877b06b6187c1b04407880e03442dc85c710ae057c19287c4924720744728923128f196463e862292472074472865914ad23962df85fd1636103244ec48110c2207417786590abe2b2c631862490eb0b944724481868a0954430887512ae1f0449187a5001211fc32586eb18d2120463e885d07fa13440c3851d1139248e4ab8345050203cc49182fb128e2d2c32585fb17f22c6a491c9570f820d1412a80090c5a259442e84d1030e14744918b1b0dd6157463e83fd1139248e1a282550012192c300854d03df15dc2cc8923107616dc2dc80e70a6e27dc0f7882092cb218c2ab8c69178e2c6a4b0c2550a3a23345ac4957849e157c4a3864b0dd62c6c2bb859890eb21841a288750abe095400489558c9617ec4ab4875868a21d412a8955163617f4004864b12af094c494495584aa1bac0044875868a09542a6855d18fa2c6c43a80090bfe0d14140864b09b213545a5883b05f6253e2c987ea90eb157463e83fd0a9a2c6c43a834504aa06f415c86730011252e0bf86d0928f0d1449dc255001124be26c84d50fd620ec2c9492980ae248e320863f0b3201b409c87eb044e0cec19e44b18a3a12c2490c857019d245616c8882921f2d9c497435586aa1dec485c0b9055d01a605c805c801f003c03449018022078c0878cc08d6f0f3435b40e1830e232a002c00501c1025e0028096841b00141064409800a1022475c00519bd008e002802291ab001463b48c1800a327a45dc00517b122d60028c90910700146844879800a2bf243ac0051849191e00286468da30014368486d800a2ff2435c00514ed21960028a588c570014315485f800a2e8a035c00500d5215e0028ca88b0f00142c34849800a2e822bac0050ae91bde00286f6907f00145604513800a144a286c0050a19134e00284d2907700144ff4835800a2b32413c00510751a6e002869a86db00141b64373800a0dca1d8c005076120860028956876700141d94371800a0dc23bbc0050eed0eae00283aa901b001453847f7800a253a19dc00506751fae00289be8fbf00144d047c5800a26623d4c00513650f8600283e08f4300144c84787800a25523c2c00512410176002805c8ef700144a3476f8e6222ac2fa861312ce0afc21f8c4e8ecf1f9c60287948ec700141a285cd0c5a00241d583b107661c723a6c2df17ad1c7625586f396360eda1cbc3f1072d008e61780228b0b161401146ef93e2008a280c50117d519ce52880228a0b1414011464798ca008a31bcbbf0045137e28084de8c57284c01145e7971a008a2f2c8bb0045178e4c4802283cb079401145dd99ae008a2e5c7a1004516964cd80228b2732bc0114587993a008a2c0ccab004510be21780228afb2aec011457b96ee008a2bacb510045156e5f680228a5f26d4011451791d6008a28ac9610045144e4f680228a232af4011450f931a008a286cbbb0045139e59a802289b72ea401144d98e9a008a26bc979004513565cf802289a7139c01144c9972e008a25ccb19004512c654a8022838b071401144798b02008a214cab500451016530802287ef2a0c01143eb922a008a1d3c63700450e3e4b8802283830704011438d8a1a008a0dec1bd00450e0e1c68022865f15f401142cd8aea008a15cc4db0045070e0e1802284a7177401142358bc6008a10dc5e50045071e28081c683d3145401141738a26008a046c51700450166288802280af15ec011405189b2008a021c4d3004500e6280838e806f21d4011403584be231c0c38a5c801f04641a5400d919600842764005806e015c01c800f000a00d40068c35002e10cc3bd83fb11ea10a44b885df094e110c4db8b73010e029450e86b50ec500de3b3805900860ae401b85e100ae014419f8c5e80a31d9c01b85e700a100de01b876f02e601463bd80350866270201bc767068a336402880370ece00d41fb876304aa00e45cd85c5055e0c0c28b808c82e700143b38037006a287c15a40438ece016402b805114d6010c01a80371891010e3b3805700a2016453585e500860c0c18e85cb001e0034002872b011b00e40078005006a0034067813d06961b3c47685eb123a2872021cc5f0ecd008e021885f011a208401184731485008e021885f011a20840b1865d12460234410804310be197401187df10d6058c22a846703d2095c0b9836101961fdc18189c5015a1854500878a83d3021c021885f08ce115404688210cba008c3ef886b02c6095c1b089c50c2a1d2c46f817311321fda0b9c08d1042010c42f81630cba095c1b0878711820c9c2878a71095222d2070c2d9012d0236021885f08f221ac046880d1a221fdc57389e6811b008c3ef847910d6010c42f808d02b205cc4368475013e105407083750f8a07a44328211830e321a0f4c08d0086217c04f867282e7010c42f808d02b2010c42f892914de0e3a046c02308f221ac1a2804310be1e1c3d4808d060207a418181730fee0ccc197833110da235402e85ef096224ea0b9c08d068a11e4011830102e61ea20f4c34508f2)) (q (ReplayFast.packedGroup 6 0x19c01e87df101a218c3f980fd08aa043406981310d460af402e85390d8a08b433a820b02fe279207ec2610bea09544b38cc714d21cfc45286c111e21a92033c2610bea044c08584550da9005e03387a10219002601180090569003e12f82550bd622040b6872f0e72229444b800f05410026011824f03a609541a28009053a008c0bf818f033a005c1fc87f304be28e435588a503a206bc07e43f9816a26ba1dac99500450a7614e835392fe008a15ac9810fb50a7608a8809068a008c421882d0efa05fc0c7819b033a067c00b87db10ba095400489e50d5619d443f88a50d9e1d1439885eb176e14743f982530386048613c8c2a813b010c4e44083857206f4339402380461f6c05287c1022a027442e85430105027601187db03460a542e288b10539020e01187db0242008c3ed809d010607d43a2870d01a22ef442b877b054a13444e884ed02fe0dd451e42a583820742145c15f01a107d628e865304ae07442c981c10fbe234c02e408383ea008c3ed809d056a1fcc08a8843105a1df440e82a50e961d1444b88ed144e1474129821d1012181c13780cd01a22ef409e883b0696074c0e88303196e07ac041828b05a10a9608a85d30c2616b40668bbd015a20ec5cc429384ae220a0fac6b900461f6c4558121822a217c468840e813b008c3ed82b50fe6174c00481210f4a0274151412180461f6c4318121014a0ad40fa8293049a2afa149c11500461f6c3e0817f03461c3c42e41f58242045407980230fb60ad43f985d300121834052885f054a103c35680d10526241c008835310ae0d6416981f5045308a42144121822a008c3ed88630bde0ad43f984170b22185439f83b5046a04840f586ac82431f0408a80230fb6174c12e826f10120c5409043b5822a008c3ed88630bde1f042c886150e8a1c3415a87f30ba600241da885d0a86100c4e843b580461f6c15a87f30ba600240d183f8856b008c3f787da85172d1429a83b51929008e3e0811504aa008c3f982b510c6002436b863910ba25bc1e1874b0436160446f899d101a20240638087051518e601187f3056a09540048639029e011a31cc023056a1fcc12a80090c721f0401182b50fe6218c12a800912621b5e08a80b5017214541e1885d0c731dec1e78b4d002d0f0e28e84d10dad0ad601187f307860ad42c4c0b90b0d0ad61e180230fe617840e182b50b8a1bba1e1c0230fe604543e083c3017a0b0c42e8543030e147426884ef0e2226bc46f8ce510110f0e01187f30bc21f0408a8039078612062a181870a3a227a1e1c06b10b908961128572875f0f1c1e1839c80470ebc01182c386fa1b4448e8193034a00e441083fb01261042011c3af022a010c161886300ae094c31b88e9002e0ffc011895d06fa11540bf820d08210b0e1d781150bde0b0c33a87450c2a115401142c385860c3c40e825711ae28e21d7c7c10586217408a83030a86061c12f88c709ba19d43a286cf0d62226c421882d0efa2e74309817b10e217b42d485f310c613cc19083b90ca61b9c231881d061a0c2c1598b31069d0b0e12f81150f8209541d782a10f0606bc24084dd10ba0b0c0bf8589103a18e43a183488c731b3443f861d850e021c59645898f0606bc45f42c3822a1f0412a825f075e0a843c181af108620b43be8a390cea1b3c3a282c30922207226ec5430069124612b81d0890306bc12f811504aa20b42408863092219d4142817f117e0022248c5ef04aa1d143a98c8b0881120612f8115108620b43be8253090219cc42e85bd118e19d436787450586207412b8653144a144a240c0430ce5110612a85ef14b618c45ce8a7f13ba10e41de86de875f229436587c1022a110440e825f0d7221fc14288ab069207fc1d786188883097c35c887f14f5100e0bf83f984ae074a1d7c4550f82097c463885d050e021c628432184a6015c32042d7878a15aa161c3490696334c5ce8063023219c4658845b0dce313c61b415b8f4a1e1c0ad8321063e0b5c087803d075e042c54282c3002e067455b43af8f4a043c04d433d8086172214ec27104e6005a147c14f0ef507ae1c1840283af015c31f411583d60ebc3f985d30012075c3ed8861022a0b7c14e8cb7051e0fe419e80cd01a22ef405b81670072333a19ec64b0bf6136426a833d1076272a1d7c1d70fb60a740608cb6853b075c3ed858903ae1f6c430811505be07ac2e285bb0b8209b413887f30ba600243258b47075e071c0e7411583ae1f6c4a088f3022a0a721fcc86103ae11043ed43af89b21354202833c83d721840eb87db05d62bb40f5811583ae1f6c050811483d7075c3ed886105d60fe20ebc861090222740f587c1103a11ac2ff82550cb2189c3118b1105b214e442e8809030e098467286ab0d62229436088f111362744269851510c61fcc2fc831518420af44ec80d303ae076c543873d0d3e121438d85710c710c9658d8c6a83d7227424081eb10c10aae2fe8051059a14da0f5c2ab11aa207420382ab03d613743f941eb903a0ebc32c840b064a17f4312861d0922033442b8359016a06fc0f588bb03911876248885706a60d640df8579046d0c9629585310c3a188441a8bbd10ae1dec19281bf046d0ebe2fe83af128e207226ec5fd075e20744a387c112ca20744ab830309b90aae3e0881d0556248a26ec25f178e217446386ab114a) (ReplayFast.packedGroup 6 0x1ba086c1151096067c422852b085a04343ea813b07da0fe41fb85a1109e14e42f7826b0ea222ac30943f9849e1eec2168115109620ec2018592821b14ac216819f108a0454425810d0a3a0fb41fc82cd0b3e20ec12784030f76164e427897504d50fe61f6852b073a2354221844b07f221b4435459187da0e6a29ac3ed092a0e0c27388d507250436295842d033e21141f685eb0a6a1cbc42787130806043441d83f6821b13440864581814a058c068419f8a560df44fd8549033e0f6c4928b1e8a93110c225840c8a6b0454037c26b00de27a2216c3a507460e7c026804b009217342e8842d109d068e0d1883e8a5714ac28283ed06fa12644fd8467033d14ae08a852b0b9e211428e84d1021a1c543a9826b109e14141f684990012119c0cf85770c8a1fdc2cf452b822a212c28283ed0932002422a8467033e0f7427382cd0fee21042cb86450ba214e442785ef158609aa282c3b507b6126226cc1a307d5130e1fd813b046a0f561c18426822b045426143258bbe0f7c5914175864a07d42a68622822b045409d87d507aa05d440b43d589b2045409d87d5074a0e8c1cf804d009601241ec83d5137202945738b21136e1fb4613814508aa200c25a88f9185113de219884089b3210421984c2899b0d4c265c3ed0931130e08a813b0faa0d4c37f447987da1682216c3df1211045621681150fa910b621685b9046a2104052840f08660d4a216c479085a210405284c3102e05dc1d283a3073e0134025804913522914207841113ee2c841a988d511c20f2c2d2442d88f218b41c183fb085a237409b80a5136e05dc2518352898f0ae40de808c87830e6c1cc83c1001511e642780a502ee11e44208433099511e61c183fb08f2131a265c3531475131e46a84108987130c08a87d505d605d40fa84c586a6189a0bac2eb074a0e8c1cf804d009601240ba44c3822a1f5417583a507460e7c026804b00920a740bac4331212029451988f307f60a6420881751175130602e877b097f0cbc2cf44bd82c6125a25dc5d90ced087e2fc821e8237046c57b43ad875a311a25bc1f718b112ae2ec854887e717641f944a780aa23aa114c65904511296255865e82cf12ac0b344838956120a251c4ab094d127e25584a48013132c004449d898a002224dc4c7001112662618008892f1334004416182c200220b2c165001105460a8800882a7054c0044495892a0022234c469001111de260800888cf119c004416382c6002223ac4bd001111ce25f800887df0fbc00443ed87da0022238c4bb0011114625b8008885312740044403893e00221fcc49900110f9e24b800887bf126c00443db88e200221e8c47700110ed61f38008874f1944004438788ea00220acc159001105760ae800886af1974004435388e6002218ec65700110ad63268008855b1954004429d8cb60022116c2cd0e8108a632586571275067e00a801300161b2208ac115001208a43f6822d102e0a744018305033e30a43cf8433137221020cfc13b0d9622943c1878b086606bc0cf429d822a08b409d893b053a1364325894e853b136419b883a845b08b4401823185b21964149422d84521fb409d83d909a6095c4278a9711c508a609d85150276070c08a8009127617ec21988410c9622e4424420384ea17920cfc0ad074e210208ac78f0276045428a865b02c61fb448c80d1000a02b40438d011005045640b878f027611cc0cf85b90436103c3f6808704be281408a419f895607d42398bf111b21b24316813b05022bec0cf41f58b7e17f42ff8324833f18dc239897b111e189c295871d07fa177452282fb04060792046c235070602320afc19f097104ee09d84d1058621120adc8bb09ed04ee12a82c3108a14740868713117904a606f84a3017604ea08ac30f19e104361eb83db0a0d042e61186270aaa320a07ec3150a09034e13d872a818f08c41d440bf87221042033c37d0f0900962e283870f3a13f422a8a8c804732e442b400980ce00944048023001220741da885d06a605fc0cd87db04aa279443f873103ea17aa04dcc61140e164a033c023018e03f43ed886300ce1e9408a80251012210c416877d01a61fcc2ec82670bea02fc04d814c81fb260401140d38012207401180d30fb6218c012880900ce1e94004881d022a210c416877d017e147428a40d383ee0b9c4c340bf84c217342fa888702da27a42a0853b0116022439c873111be22ac4f2845b159100960118009103a092c16a80250a5e063c0f1827b1056082c43185d5022a14e40118c3b0a3a2c72012c009103a008c01287db033624b2012c009103a008c16a80bf004a0c7413a80d301fa01743e285b50d2903f6095812912c5034e004815f103900963f980bf0012207401182d50496220c0a7885702be0d5c0ef82c7004a21fc39880d30451009601181df0012207416a825f00ce092c44c8285010e05fc5fd83d1004a001c07789df08a2104a069c255004617ac28e80c7932a217205fc009103a008c16a824b06b6002440e830306460c743c388630fe60ab412f811504aa002440e8023018e2654056885d054222940a6409b8a3a0f7a033c0230012207417680f3049604544e980bf139a1f6c181815b101217d41308067010e026c459818f0d5619d4360874505761d3c445406784c204542fa830300460bb40fb882d0efa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c144c980a10ca1025e3d582890e6222ac39788f10d8222942f7824b0f261e6c2198a7f13ba0ef40a4879902c60d5c04b831504ce25a41f9848d0755025e3cc879705ba025a1adc0a1152505261448739112e1cbc47888a50bde1d643cd85d3061e339c50a86650c6215bc08d80630291092e3ac879b08660a2427d87ab04961d443cc424b82c6174c144872f0d8223c439c88df0e6222ac2b2825f0c5a0a1c4ee808707c61e4412582d506b60a2c3c343e38a720a2439c88df04be0a140bf8cbb0f4e0d5c12b83e30395159612f87590f361e5c18a89e51166222c4ec81fd000513ee144873911be1cbc452825f0aca0d14118825709f630840d7858e8acb0a2439c88df112e1cbc47886c1114a097c3ac84330ba61e641878b43015e1dfc2b28797043e1d522b2c2290aca1df23bfc759089a1e423bec2290f4e32ec3b7c52d0f211d5608e83f28ea70c3c67342dd8ea60b4c16e475396521ff2077c013002a03ba27dc7fd0f2e095c32c84fa8d870d5c36147518e5e23c445285ef0b9a0c3c532863119ce140c007474f845214b23a1c2290ac91c562a187148e830d5c48b473d84e6320238ec47d08da2142085c8950216189238ac187113d1c3e12a8a468daf0fb40ac849689c71fec573888c81cf1834073438184aa17ac44387310b5a16a44a288ab02da13b430c80890772138a073c25510de20f43c687150f920e0406386e70bd6147407386d70e1e1bc2373c7390e62237c45583f8818f150429d825509d617ac39888ab08b6031c132808902d90e0643783810dcd1c560c385430dcd1c461c6859a8e1f093c0f246d786fe1b7c1cc84330706216a073c6e70a861f2429c82550e1e19d443f87450e6217ac28e824f107a1e3401b87fb01ce204452985b508f20d5c41240e78126095407386d50dad1c3e12a883d0f1a279414283f91022097c3a287fb11da17ac073851d0b0d1b9e46586e7050a0a3412f80870a1a1fea373c6b10cea226c3a286130c3216a422f84f307da299a372c5430c311b8623488508dbf0fb41ce46d781a2129c02e46d58382265a352c1c309b502ce3f780b288e70e7c65e40b394421b5c41281a310d21b540cd87c9167a1dfc0528911016623640688455027a0424253816706a6119c239847710de1a9411c83dc8daf029436a8b3d122202dc068885b0866058a36ac0a510be093414a827113ee1bc2010c021003e0a322e5c3530c4515d62ba80b50b95167641d859c8d930c1400746c382c60d8227cc45d08ae118a1f1c4f90b3208cc1f146a58a8623ea351c17f10c9164e12b83dc81af028406840d581aa035c2954523865a1dea19fc32f00ae0cfa259c19b038624da1d2c30504ce17d436586cd0d9e1b0445588ed0576116c30a8a270a460ef428e83a481ef099c2fa8305043a164c35c88a50e961b0c365861505760af41a583bd087e148c25980f70745111611a838308891a562e68a5a8cff1ea42ce415382a6059402e4495892a1262086c3ed021919f60758b108cef150c465467187de00220fdc2670ba617ac1828739112e31141a5806303f519b62ef83df0c85197e41d859e8cbb28e4358867511361d144fe84f28cb7117c534407784aa2eb427482650e4e01dc1434657877a14841d240178c16039400b44a9819602e4254465587da13061ab816502a6130229ac3fd08ce21ca213c37d16e627ec1ed846710a107ce1fd8235070614d421341d784a6075a077c0ef1982016c0f943d5846a0fec1ea465185d60a62326c45d0c730ddc36c818c8bb326dc46c8abe8bab199c09d4049809232fa063c049018d16d60248aac801f012400745b180922eda2c9c04911b50876024821c8a9301243b741fb809207ea297c049189d14ae0248890847f012411f44f78092314a08ec0490239121e02484868567012415944c3809221ea00dc0490035118e02487b8889b0124658444b8092254a216c049164d05260248148883b01245dc43f9809223da1fbc04917150fd60248b8887af012433e43ab80922a221d4c04907e9036e02480da874b01241d443a38092118a1cfc0490dc90dee02486e6837b01243384199809219fa027c049009d063602486e082770124336411580920632075c1150aae03ac2ff85fd0b7a004c00a815a822b155c2de837a821b04f424b40eb8b7a261204cc19901320eaa062c47b0825023640c8013002a002c3b1406f88961132026c3ef02ca0022025c0c50529012603784f70092012c08685c3082210342e285bd0b6e04ec261805107060e3c2a48a7300fa21e2025c0490b8616dc02587d502760ae40288383071e0f5c595404b86fe03aa024c11500de0e941d1839f009a012c024843312120dfc07587d5027608d404681eb037a1b22075c0eb19da1ab21ecc2350706139c1ebc44511a909ae1bf85b907fe0ff41b888d5033f0b3431b411580de0e941d1839f009a012c0248433121215f409d810d8faa01bc1d283a3073e01340258049086630cc48440eb84e609c4364406f821a01bc1d3884e80df01bc08a85cd04d61d54341875111561d5c46f88f110960f641eb819f0faa04ec4ee8a7f0a72115404e884512de2f4427587bb0b62097c130828d049e1fb44018087038614bc2ad841513562aa436488d5011a03ac4208815015a10820cfc1150b9a09ac42580a510be1072037c1150b9a) (q (ReplayFast.packedGroup 6 0x1b041a2816f0f9217ec325805703ae255456e83e715e20aa20b7c2670956087c4ec852902de077208fc7f70011036e0e787b1060a099c04a86cb114a1d743db80790f8e174c14f86cf11da23c42f5851d0a061f0c25587c90c960d5203cc5d3060a099c36588a505421b3445586c10bea087415e86130c2a047c03c83a5087e0ef406d4095839e1ec404a87af060a0d2c086c13d187d02560e787b1012a1f1c3db875d0b6a1b2428e82c30f8502560e787b10f6e1d740868c290f2211fc04a86c9013e23245f88b93127a103c46c87c30dda23542dc851d033d02563d780a9196a0252086c3530219069644980ce821b0c740e787b1060a04341a54095812a161414b41938326069204ac7af012a0eea2c4ca2b0f5d161651f827104e60dfc376457584e222822b1c6410272127a08ac08902291546114867c8a2b119c3de450d8be217cc0c6426984d2304a283c485093912a61f6800887c701f437643bb93061eba1aac67d06fa11ec23589fb0f790d061fd83e285f7193c16c8c22839f008c0e7428195ba1ef423d86228447198c36d869d071607d6283850b044606d20e7c1cf05f506960d286ec839f07d40e7817d8436070c45c817c839f004420b850d04aa147401c85eb0e721cc446f89450502073a010c28517622acc131826500420eea0e7c1cf073205fc5d742818ed6004420b8039037627cc37641f583ea1f1c14082fb8ca21f0a140c7b30bea1ed400884170a1a098412a82810ed61f24184814d11e20d0431885910dbe15b401c837f038a1bb2140c7b30a1a098412a82810bd605b439c808711be2ef435189e4850314740348259006d07d6008843303ea14341408011082e145411484c505f6027c1aa815902ee12a228ac2b5098a1df417d40c58b7e17f42ff88d5018a1ef2047c5fb0c962d2c047862489970d4c2e5893d15b91226242848906a60c7426544d987da136401c8a088a1b1fbc3d744a7874e0c821f1c383071e0f8c46e448780a233aa225c3ff13050f8e09b84a2879f15442b1439782721e7a1cac46b14150d560ac838709350d461ab815306c10cee02885368627252457142b186fe2df45e442a795fe1eaa11dc35302c310541ba89388243129c0b340698386086c5cd833b0b8a0abc2c280688183004420b823b007204840b08093018108ee2c4823a824308ec05c81208477058405180930e5206ec06782af0fee07420b0c1bf177a03440b08121824201720dfc433002104860df883b03a103064f9839b0e5206ec62a406b804e074a029c8a30bd500a60b080ce80232b9c11d85e100d6215418983750052004413b81bb0562201c02984d10a3a24140bf8ca314321f62029c02904ee06ec11d85e11766161a014c3130476178401481211176073a014c31301820db40148053054e0332029c23b1736014c18980c111762192060c23b04f202d44be80c110c90c5e049891e818301ac003831703ee03040d643178ed60c4c45d897f0f7d0c4e11d831317360c5c1cb803903850c4e11d85c50dde00e41cc406b847617842ba803900d508ee1a8823b0f46027c189851d0a190c4e11d87a30046206c42d809f0fde1f642e688290ef217ac39c8731023a237c4a2880706261efc0c38715156621645f9853910e9047613083090bf2173439787390d8223c444b844b0c66087c08e4313813e0c4c4e382e1021e02e438f87a9007e31740ce8c0d04122fbc661423b84761fbc3ec423b84760d4632888548477008c40d885b0476021c1a8880704c22ba40b6813d0a3a011c2c3423b8046206c286851d04750d4618980b9010e02941a887d913c61efc2c38961131e2152189c9af135a216c2e680cd06a22544198835500b908ee3b5885b04aa17ac07a88070e72225c1ca80b904760d44068813d094e1b4c02e8239037e2f140e488bb172108ee12a85eb01ea201c39c88df112e1cbc47888290ef2278c3df83e30da60d2c11c823d04760c4c24383cf10a90f8e0b4813d01a2021c143828d0b5a09940c28b7f07c503d639c88df112e1cbc3608c4b064e03d44594395872a2544181834b027a033a1cac35101990d5625380ce864f17e41848b088483090465c40bd919a231a011c023064e1dec0e8402380461eec28a80bd007206ec05a88bb07310c9e193890a855310cc3df402380460aa4067435181261e92154c351037e0d54154435186aa008c41a81c90ef60d4448542a981720aa44d2805c80470a3c011435586aa06fc3e080b900ba1e8405a87b903761454051841700720db41ca843307dd1f061aa87bb837e24823dcc355037e1e8442b81bb019e02d405e87a581461c7a3d0c857051601a4065435586aa07223cfc443093d1e3e051873a8f0b0b8400b477f82c2054402e477d82b2300a328cae7123a00e42ba43f984aa17ac39c88df07f2062c0c186508eab0ffc1b8466583ee0bea09dc23d047604ea328c0c70701163e10b84c28adf02b43874565951e073227dc6750d9e1aac452878b0f0602bc1a4834b042e018c26143f392b60d2a1f1c6670859092e1f7878682930fb424b40978866092c3c9809702921e64144872f0e72229436088f1112e0f8c1f983ab13250fce18787590fa61e5c61083f30956088c08e43e3861e1d640c889410fa62bfc3cb844d0bf2099c08b43ab86a623620a4c24b0f26025c17588f315da) (ReplayFast.packedGroup 6 0x2e02169c6150fc10af6133831513b10aa61f6849502e90946128808e852315345b1428b85aa023a122c45f16b908ae22f814511f507760ee885706560912113c35f06c60d0c09a822700b9088611781f1045605ca10fc2ef011d083651888f3014a09c44c9829883e7008c3ca41ef96060bbc3c98ce5011d07761af852306c5076629e8545073d05060a08147033106d611081b4839f15dc2b18b2283271354129805712521dec2cc40d58bf20af40ec80d482bb187c11487cf147608a405287ce82671dfc06840fd8bfe0eda062c0110fe1030e2fc80fc800b0a3c002404d809a1f7a04ac3ff07f6030a047c0950f5e023c3da80c50b0104a61f6853507ba2dca062c0950f5e10cc3df8129018a23cc148412987f61ebc062808f0f6a1bec17582d30f8e1ecc52987450e1a02944db8295082205fc1ba837d07b225643e140c58b8e0312063c44f0266127a062c57501570dfc0558410813724d42cc4095812a1f240e787b104be023c3da85d301361f1c32780c506fa31cc06385eb0d6a1ce404388df12920a141e787bd02fe1c5a063c37d0bf604a4287825307d6010c1e7819307fa2d5c4a440c581361f1c04a87c9011e1ed43e180c50a3a134a062c08f0f6a073c3d8825f0ba617ac35a872f0e72021c45288df050a05fc5de80cd0ef602b4400409b812a1f24062809b011e340a04dc7c30c1a073c3d8825f011e1ed42e9817f050a24d4358887f0ca6226c398809b0bd61f7c28e84b1085e015c16b40c5839e1ec412f837d0da205fc14286750e8a031422a86190a7208345f440c590e60ffc0c94095812a1f1c062862d011e1ed4094815d08661efc1fd80c7098e11140bb8c5707c60e3a0aec65906a619540a44129811e1ed428e87c30cb20d52063c2350681031604a87c7039e1ec412f808f0f6a174c3db875d018a11ac1a9847b0f7a10cc2fe87bf0bd61ad41fd872f0e72021c45286c111e2237c4fb828509760a2c3d98bbd00ba033416c8c09016e09ec37640c5818e1ce446f80c4818f073c51387b0818b02543e381cf0f62023c3da8899010e03144db87bf08660a742654095812a1f0c0e787b104be0b0c02183eb139205fc29c8a11050902562f7860d0c5a073c3d8825f0ba61edc3ae814d11e2031c3df83fb01f6147404a823506820e3c26384451656145a07dc14d0bde27a461d87390e6214ec2a088df11560a1453f807709d2342c0c640c78bde18340e787b104be174c3ae8433012a27a461d87390e6214ec2a088df050a062c0c184e907521a0204ac4e1011e1ed428e835704ae0fb423c84c115c6164c0a4408f839e1ec42e987b70eba023c3e381dd0f8602543e4830f0bde03ec12f800f029a147445288f1018e1e2c52d841b0f7d031e1fd82351385025604a87b3018e07cc2c484330f7e057407981dd0f86073c3d885d30f6e1d740f785eb0d6a2204397801d02fe060c452868704d206bc0e682471076230409441f3818e0e1c1d386d682bb031c04a87b306061fac0f9815d07de0e1c24b863b093907ce06381dd0f8602543d981cf0f621edc3ae84330f7e16240f7800e81f7031c04a85890f65031e063875d039e1ec40ee87c3011e1f1c3db8791068a174c07d814517fe1f240f785eb00a61b4c398830d061622ac26183f900be1ebc61f89110256059a0f7c5df0a3a0e0c0f5805713e618dc37640fb818e073c3d881dd0f86023c3e387910ba60fb40f9851d0bd61ce43988897115607bc3e4830f01f629fa0f7c3a707be07bc28285150931031e3df80950f66031c2df86090c161ef421983db18d5031e3df81cf0f6207743e1808f0f8e174c06386cb0d9a1b3c44b88f1115623b42f584330a3a0fb436f821f055211542338a7f0c3223543e485390aee0e9c2cb42a9839e1ec404787c707da174c14087c914b6244c24282470efe1272140c3ed074e27543bf8148843f073c3d88303061e129c3e440c78f221d740e787b103ba1f0c04787c70f6e02543d985d3018e115422f80fb06060c3c3e483a7064214742f5873111560fe43d7826f11b21ab207dc1cf0f62023c3e3845f07da11542e9834b027a03ec0a4849d074e12143e48a5b0eae237c44c8c3f0f5d031e3df808f0f8e1d740e787b103ba1f0c3db8433043e0d241a5813d00c604fc2618217187e1ebc27d878314721ae40638b74843f073c3d88303061e1f241d38321043b00e42c841ef874e0c920eec1dd10e623642e188b483bb0df40f781dd07b61ef44fa81dd03de0f6c2a587bc83df077404784330f7e0df41fd8b7313ee1044033809f16e2120a0eec53507fa10cc3df8873058611120ebc527060d067e185851a82df0c34150408f812a1ecc047831d04521ebc56a843304de1efc1fd80a5052e26dc208817702fe11ec3de8375039e1ec42e9837d0a02139a06dc0a50829023e04a87b30d1e1e4430081cf0f62023c3e480db15ba11ac3138ad5179a0c6206dc1cf0f62023c3e4830f012a1ecc34787910c021edc3ae86250b96188c56a8433028a2c1c235825f0f7e19ec36686cf050221fc4768319050a022c044816b0cc224ac273408f812a1ecc300862d011e2f9414080950f6618041a281ee811f02543d9808f0c0214e456f8add0c420ff4497892b0a3a13443988b870819025606d875d0f6e073c3d8809500f21f1c18282670ba61b2c452829f11e2))) (q (ReplayFast.packedGroup 6 0x136c64286fe85b71e6c3ac82a709660b6c3ca80790f2d03a619182ad01d1131e26381eb104110be2e685ef0ada0cbc318830306a10c86190842f0c0a1d6a2a9c2b900b114be1d38057064210bc32286050eb6100c1c983b50a5d153e12982350f5a025c3d1419384520e2c0c941a7833609340d38bc08a2f093c23c450d8d921e5a1a1c35706850a0612b828089770e2c17a86250b8212ea103c197040d049609284928993086c352442787da0df45048535084e27ec42880390ab2132220ec30d0616097c2618cfb07ad10261a2825f0ecd05be20e8bf50a1902be057816e85a70b4c0e8422584aa14742f58739112e13441a48053170a018c5d541b5844a06d428443138a2e23cc0d386fc84b7102443941f78bfa096a077c1f701dd08860fb8220848307dc189408f8482023a2a5c97f011d14f6525808e8a5f19fc047417982f2023a0d4c1a9011d042e085808e86230c44047452d8e86023a294c74f011d12ce259808e834f069c04745279202023a0afc15f011d1026204808e832b065404741e583ca023a12dc25b011d148e2ad808e8a3f21f404740e983ee03a228dc1f715c5145e4c5808e8a2b2bd4047450f99a2023a016c02d011d141e296808e83c3078404745059302023a280cc19011d13fe2f1808e808b011404744b7896e023a27dcb5f011d13e647f808e89bb13fc047410f821e023a26acae5011d134e5c1808e89972abc04744c197be023a25eca55011d12ee4bb808e8963233c04744a78ee6023a24ac93f011d122e4f1808e845f07dc117448783ee250a01ec03d011d00ee01d808e8487090c04741e783ce023a239c555011d118e2a9808e889f07dc2b5403f807e023a0f1c1e3011d0be617c808e83e307dc0f8420f841e023a020c041011d11362b3808e835b07dc0d6420b8416023a109c213011d0bf60fb82fc85ff07dc17f44478a9e023a1c9c561011d0e2e2af808e840b081404742e385c6023a16dc2db011d06760ce808e831f063c047424f849e023a0cdc19b011d0bb6176808e85c30b8404742f385e6023a173c2e7011d0e0613780a510be1044207848708ce2352113c37d14fe249c4ee40cf8b8a18aa002c005044e033a1b3c0b70195077e5a0808e8367077c0474005800a2452093c12719c10126245818b0a3a09542f587311156251426884f100921864276844714da1932024c51d04aa17ac39888ab091613c40c5818302fe1374047825f0e5e2294507873911be1c4c219854106ce1a1c07d804904d21b7403b81b3071617cc239839286cf0d9c0d7893684471cc44a2873911be008208ac4330fe20fec4fb844d0fd21d9412a82230ff20b0c3fa851d090217ac047872f0e721cc446f88ab070204543ca809f14822d3c66d87e50f0a1cb208ac2550a3a17ac39888ab0902117c2278cf9183e186422d8183031604521c0c25505861fd428e85eb0e6222ac3fc84810fd21d9422a846319f2259c0c1818b0fca12543ca8381183e116c08a4495948211b4396446384aa0b0c3fa851d0bd61ce446f87f909021fa43b2844f0f2a2904236872d1a0d113e12a851d0dce17aa111c44d08661fc43b282551372113c60e85e90fea14742f587390e62237c4a2802104aa14742f5872f0e2613443ca87e90eca05fc0c381830316023c0228c9902da0224111444f84aa2dcc5b289b70fea0dd4043851d09a217ac49c87390e62061c46f8945011e13b429c8c191521113621984450fe10826104808e888b0e0c11a84c703d627cc410443f86da1042206c0110fcd0d9e1b3836b0a1501f6067807d01a1019e2e189f700cd0fe62ab85ca840f081c04743ef90aa219c4dc87a687c70f6c42642a986a60fec15442f585ea023a1ecc3df023e19b203cc267060a17d403c834b188a018c1e782bb022e085610a84c2879f1b1436086bb0e7e16c21ddc92b0e62251439c88df0a3a0ede0c38020875315342ae808c823b09641f7859a81eb03d408e42fb904e1722077c2d911fa1804191864f05f603a454c8bd70b761d1c23580ee874b10cc3d143938b9e28da18cc3ed06310dce18e85ca86ab03043e5434d87da13041a1844300110d0e1f684bc868317bc2a18616864b097c32d4197832e023a183c0150016004c1b743018d5e279215cc2b906e50b4e4cf81c68503058c156836082370d2411e8b9d089a06f422d852f186e0dea04ec2d30f9e0c1c219873f11e2105c04e828107b6119c3eb81f70c1a0e1c180874b112e0fb408d87e3074e15dc1ee8597047231141a487cd06062a6208dc2d30ba61f3c183876108661cfc4788417013a0a041ed84670fae147c1c387930e96225c66988a5061e17bc3188b6d069a046c02785910e4200e42b842818ba60fb414087e3061e2db452d813d0a0d0c1e1698433082e02744ee86190fc61154140409d8a72150c3ee809d06fa0fb401c839285670d2c1a7830d05650b4e3e787d10ec21f6418387390e62225c4558cd305a613e439c88970e6222ac1698455068227743f183df07da0c921a0c54316e61f72192c3a709310b4e669860d0fa21d8453f861905a61f8c29c85470bda17cc2ef8463074e0fb41ef864300121fdc2d043078ba617ac18385d30fb217ac19281eb162e131c4f98728864b0c1c11a43198efe0022183c51d05861f72177ccd305af118c22e8ac485ab1044207837508aa) (q (ReplayFast.packedGroup 6 0x25bc3d5801906121e5c300807f0f26038429c837280ff1e6402087a7001a1eb400d82890e6222ac4b787ab06121e5c1878795060601fa04cc79900821e9c00687ad00360a2439888ab12de1eac0368353128a1ce446f80190a3a173c3ac805306120c743cb874d076e1e4a036c0410f4e006400d875907761e4c00685cf014a30fc5de8120801b006c02087a700321d64006809905121cc445586e50f56036c29c8129190a192c2bb83bb0f26029461f806d177a059a06dc0410f4e006c1448731128a0064268851d01c213bc2768b6b0f250266006801b00821e9c00c84d10a3a0a24398894511561b943d5835302520384276879306ea036a006c455013204a400d80410f4e0064268851d0f360a243988945115613b400683b906ee18e436c86f5173a119204cc43d086e115400c80410f4e1474094809918721eaa04cc64b013104a600d80410f4e14e42a186eb0f5502664b9854d192501161d381488037011400d82a7034d011600d80410f4e00642e7804508aa029404c817f08962de449c40998036029400c80410f4e14743cc8759096214943cb81fb0f290126052850e808b006c052801b05121cc445586150bea14f43cb401b80821e9c00c84d10a3a173c3cc879b0f260a2439787390e621c4c46f88ab0252006c04c84f1008a05bc5c78bf50d3e0dec1cf86a90e3204d453f89cf050a060c1128049036904d63ac879b05121cc402087a7115605bc4a2873911be1cbc00c851d08aa04d4307815b80ee008209ac0410f4e0a2439889450032134428e843109d9011602087a70f260a2439888ab003613c409489450032134428e879b008a04d4276861907720e8a09ac7930252006c02280410f4e0a2439888ab09e21e6c29c8541074629fc3d683a70a2d011604c82890e6222ac02087a7003213442e785f30c2a115421d86810506058200dc793008a1e543d5879905121e6c3ac838b0a5208a43cb80f50f5a2f9444a86eb003617846428ae7039d01163d581290eb2006402087a70a3a1e643cd86c90f2e12dc1448731128a10444fb837506f205dc4ac875b02fe0112094c2890e72237c04388b30f2e026429487aa81330a2439888ab0e72237c397871300821e9c00c84d10a3a173c3cd87590d6a05b414684f10b5a098c132818b175a198c1fb869d03ea0e242c8408393ba17bc31886950872195a034c73111561eb403483a709b20fb41ec812880d316f42df85ed0c0a180c309861518f61d6c29c845509fa104c0d580988087115451a84d880830b0c00c401b856a172a00cc01b0f26020c020801902fe061c0af40198f2604d41448731128a1ce446f879b0eb22794142828d0f2e09742d7826304ca021c02187ab0c0201a4114815b0c46313400c85a482b71e9c29c855d0a9a13cc3ad8375048101a63c982890e72237c4f2879700861eac300828504ca098c12e828d026a1e6c3ac833d00331d5400c868680870a2439c88df051a021c14285ad04ba27943cb81350e6222ac44289cf0c261e9c22a85390086214c2e484b907fe056a020c01b0f260a2439c88df00d227943cb817302fa1e9c00d879305121ce446f806913ca1e5c041873111560a1414689cf010e1154291840f0b5a184c29c89cf08aa1e6c3ac83fd0eaa1d6c00c8385008220cc1e9816f076905f600d879305121ce446f806913ca1e5c09a80830e6222ac021817d0f560a14146825d0b5a273c043861308aa214c29c85c903521d52034c17f00d2057e1f587a680d3063c3d6806902be006c3c982890e6222ac39c88df0e5e22943cd8759049e064c3d586130c3216b42f68455050e072c04387951356095420286730a2606bc1d38269175a05ba0c9c5fb0325063e034815f0f32006c3c982890e6222ac3cd875901ea1e5c4ee817382e61eaa0afc17f0a7213ac25c87a680d305fc00d879304aa1e6c3ac818f0b8a097403487ab036e057c3ca87a701f61bbc3d64069831e020c3cc801b0f260a243cd875903c21e540e1827504f21e5c38280f50f5a130403441e180361e4c3cc879b0eb21b243cb82290edd063e0e58795026a1e6400d87930f361d640db87ab09fe1e9c0c7850c836f006c3c9879905121ce446f889902fe1cc4455872f114a09543cd87590ea6057c00787ad0f4e0c0c18581830a5e06dc0b741cb838605fc12781ca826b086c09a41b78d3e2eb40db8268831f1eac25b82890e6225142d288ef189a133c280853916d1057e041801b0f260a2439888ab04aa010c0af84ff03c223a426e85390f561d6c3aa8c3b0c26222c3d685ed0f2e094c17d417d803614b43c940838f32006c3c980830f5a05f43ca821b0d4a07142b682db067e063c26b433f85121cc4455873911be1cbc4788255067e16b42f788c70f5632142a887a6867f1e6c2eb862f0912123427b87aa85b71e6400d879302fa00443ca417d81061eb4144872f11e21e6c3ac854f0ea2025c31b87ab0f4615b41fd84ab0bba1e5a0b9c38b0c1a148c6428500826b153c3ca401b8f321e6c3ac820d05b604d413782df0f5605cc3ca854f05121ce43988753112e22ac3d68b9d0c0e020c37b838111522e3c3d38bf5003505ce0be81358f32083416d879705fa18342598795043609b42f281c30bce1a9409a833f190a191c0b9438f87f60e3a259c60d0a9e0c1413385d305121cbc452829f035e) (ReplayFast.packedGroup 6 0x246c0684005868a246c011815102a618b4433829d0009038612b80e082a7301400680230fea1f740a8825f04ae074c0bf865b01c30d5c07041518012194c0ee413580461fd412b849103a6267c0d7817f025a1f742438a39004e1aac06688a50add04b60d08ced0df904a642386248227044c006412188de003208dc46d0019043e233893c82170cbc2cc40ef838207a2026c04d063a0ff423488d918ae0ec40a4815110d903ae1f685910b3e0e340e8404d809a0c741f68353029205d424c82a90ee903a623c8247107610a418c40e182c60d8a026c0e1009a0f4437540e7802a002c009836f0b2103862ae804d809a0c7426683e70de501362bb831d01c2191402685fb063a03842bb854d0c8a189431f85b70a6e0b045ee85e1025a12a2070c54d0aee0c74201859d0a9a114437540db88a2167206cc7cb013a1f82054c0a9001902ce35c88a511561b2c669834b027e046a051c34d0b2501fe2738235070601fc20083c0813f008c3fc409982b2003203ec07d179501a622a845f082a006e04f800c802f0bb40064009802e002421388688013005c00d80b30fc601a4437800901ce00340ac8255107a1e341ab86df104a0dd404c85eb0a3a16d4408809f070e134c0c385430cb9026612f82550e5e1ce445288df050a2264463817f010e093c2b2409786fa25ac45a400981661f8c034886f002e00240ac81510efe003441d80e710d20fb436f84790b3e13d411981cc8013005c1f686df0012125c22183dd107604dc20580c880d3005c4d3806910d2006c14d809710fe1cc4608851d07da1b7c11680990932125c097877f107612fa04cc3c70dc1025e44a801b01661f8c65d838b0b9501fe11a84c680d303ac00b80b30fc608a41fc4017802e01a2038cc050019005e03f873911be225c00b886f003602cc3f1825f118e01c4412822909f2042c00682e31852204203fc01b05363044219851d00fd01c600b886f043e1964085401781661f8c03480e7001a027c00b82a31049005e04b801b01661f8c03480e7001a20f43c6809f06222904038851d00f2093c40881e505c2148c378871d10a209f400b4071803602cc3f180e7001a097c41e878d110205b40fd818b03062044343810f00e1025e03480b30fc610cc240807f888a216a034c8690866216c16184448037138c3fd865110d201a443f873101661f8c00d87fb04aa17ac28e89a706a60fb401b814909321b541f0406981661f8c43487fb00d201fc40888b313ca021c0bf808f026501fe034801b0c020b8c1a981790a0211cc42883fd0ff6122c1d58c7080d302cc3f18ce510222d6404380b30fc6061c3fd801b01661f8c12a823b0266086c5e2401b81661f8c437801b10d2039c021c77d0019006e32887fa80330e1c006c00d03e6006c3d680970f460fec00c820d0f26097c03485ef187a0a2200cc0430f2e006c3d680190f4e0a2439888ab001a0b64145896f0f55010e00c87a705121ce446f800d068a010c3d581ef00d300343d5865900d21894313854d190901a600687ab0cb217f454e8c850ad1010e3ac879b05121ce446f8731115600643d3801b0f5a010c3c9896f03361d643cd82890e72237c39888ab00321e9c00d87ad00861e4c2fc872f0d820034309896f0a72094437d84bd04161e54022c1d50579010e2e6826113ca222c27580fa808301dc0b7401b80360e942ef800d0ca6010402185cf00d22a8c02285df191d010e020800d04ae177c329805715e2010c1e281c306421e542e9806985121cbc452800d06060c8c1948797162a1e52020c5df07f602b4215800d0ca6177c056804115461284022c75b11aa33fa020c00d04ae194c3ef80410c7a33da021c00d04ae0f1426d875a8083177c473401b85121cbc452800d00361e542e9804106060c8c195879702a6099c0d240418502003200dc00d003617841948351182a0ce200dc25700190066144873911be010400c87ab001a0d14581879300361e5c130828502fe1872020c0190f56010462680eb09c22c34314401b80321eac0208c4d0036003407787ad00461e5404b8b730f45010600c85e90f55009614e85ca8033006400dc37d0082006c208401985121cc4455802511161e5c0218019001a18644ee84550f5a03a42dc8872804b010c00c8289001a1e6c3ac85470a7e0d5c0128793008a1e5c149800c808b1cc4455873911be27944b38549057e06140c083a301b219ba012c04300320a2403485ef004a288a021c01905121cc4455800d068a011416e85f500861852022c37d0f260a2439888ab0e72237c02286130b4e1862022c01900fe1eb4144873111561e4c39c88df0a7201144e78a7d0509011600682ad08aa01141ac847880ff0a2439888ab044d00961448731115609c4139835b0e0a06ac012406d87b621ca020c5c307fa0ffc103870503521134231875a803700340d1879306fa0a2439c88df010e028c04988b30e0a1e5c0cb820703c60a2c3bb825a80330a2439884330f460df40d183fb16e610443c98455010e307a006c0410f4e00343d6801b05121cc4455896f0f5601b400c831d00fe1ce446f872f11e2173c04c863313ae17b42fc84c50f2e0b7c4638792813300343d6806d013204f402087a700360a2439888ab12de1eac18e8353090a126a03fc06d0f3201043d3800d0f5a006c14487311156)))) (q (q (ReplayFast.packedGroup 6 0xea431440b1821a1f741a2841707de063c0a288310f0200443fa830f001e19ec583850303621b2c36688a511e221fc44c86350112022c09389e10161011608685cd008a1e0441887dd1016098418485f908660fbc42a8145160e0fec57489330d96225c043808b0d8223c44db8411064e0aec001817308aa0dd407c81db03fa12bc1df80d4831f04dc1c18235080101160df8045011b04543e54045808a10cc046801b136e103c20a88070ef220a43ec80f5125609aa046c433188617340a2834b00a61b2c366851d114a1b044788b0510fe111464b88070fb22794459826119ca000a022cc430b9a0d1423d846b051202340a2834b00a61b2c28e86c1088a10cc0c78807008a1fc2160cb0700990436086804d068a029461f82c110be103c0848bbd0c3e18840cbc19702cd0b064a088f3014a2b1c3b1427f8fde1fd2086c27f0b9a0434029830f0fde1fe213fc8670a3a09240f6c433088a216204ec35300da0f6c233884d0fc207b428e82cd04fe093c04e41ed8b9a20e43c485eb01ea203c28c82af0ff204cc2bc8bc503da27aa157c30f001d09fe02683db08ce2134166827f02b207040e2427f809a0f6c233884d059a01b413f8741104509fe02683db08ce213416684c90ff20c3c04e823906921b3443f8cbb04921f8204ec06d0b3211d42cd406d8062013429c810b08ce135434c88670442208c1f683cd109a17341ce8375081601b428e84d10e1501b6026824909921f843fc830f19761aac33a88a50d9e0fcc5a140318032042c29c84550bde18443a288ed13d21cfc4788467079a01b411080310a3a207c5bf806d0f02164401c841715ce10d43fa86e9085a2db2018c06d0a7217bc308874511da27a439f88a504fe206440f844709921f9c0188249013909fe036804d01ce111c26482490dbe03641ba802f042220c403987f4849330fc36a877e84430fb423383570b25042e0ac822103de042c110858d07da05641ee422187da056408fc59f07da056432f823b023e09020f1c151036e096200ac1b503c5004e23380a500160054009820b86e210fa0f8c20d041601720e5c0d108161b7a0e2c1cf04b2091c22881390cbd042e221831881fb072c0e08ca080b3073c2de81cb03820c1c02c405180a2073c32c889500ae091c106877b041603be67b805c80a3196416082d9043e0bac07e8c6701de0144085891680a3086c0e2805100160c1c009855280a30144110818e8217013430d854d04fe002c0098015086608d438f40ef81fa1964085877b19ee167c02e81f101dd042e1fe85ff02162b8416141f187220e5207ec65902160b340f883e90b1603f431141f187360e34248410b8582196431081f10492042a0f8c04d08d604dc23d82c1043e0b6416781f1031e0aba167c46b08f6101c00a42c38cb2234a160c04d0cb22d6c160847b058618942a682af026f0e3c09b83d485871964160847b16b601342fe80130016005421984450e3d0b065ad8c0f0c4e235451442af886631fa0e4cad908f611ac58582910c49034e12b815706c5011e0dd84fb039202e402387f7055d020634d808101a50afe00d8019081d0af600d89b6856b046c49e41e383c2091a072c01b0032105201dc11903c600ec07282ce84b7293c40d4137826e096a156c0a9053a2312155c1ef048d0aa60f7805c825f0fb40a48499025e061441d8a4d11a90a9e0ac80570b2d03ce0798664854703cc17e416781e6059a14fc0f30905044607982fe81e303cc07840ed81e603b2006c11100190a76179800c85270be4006414b8296003201ec03d00190426084800c807f00fc00640a7814e0032081c103001905560aa800c82af055c006428988fe0032143c2e500190a0e17b800c85030bc4006427985d20032131c47d00190396072800c820f041c00640df81be0032082c1050019038e071800c84bb18b4252425b8c5a128a004c6490011096631f800884a7190c00442478c820022120c645001108ee2018008845b0ab400442278b060022112c3350011085e19b8008841b0cb4004420b86560022103c4a1001107e6191800883eb0ca400441f38c7600220f7c57f001107ae2bb800880af015c00441e98c7a00220f0c33300110776329800883ab192c00441cf84a600220e5c605001107063018008836f177c00441b58bc200220d5c607001103ee2e680fa83530c6c599417584ce05d2057c5db015d069e1b28638834b17bc31841a38b9e24e20afc60902bd067e12c8cf6807709ec293402d807600b20cbc25918c1064e11a81ea831f15341554097809a208a033c067012d06161f3800882fb022c044852a82f30ed41e44031830e28e445b8340805f00bc018870f0ec902c621980b1168505d6182829e82e717345774141941e0a7c10b814082d717d41828267079e31142d882bb0e9607e44dd41618d72229445586cb171e0bba08cc2e1001902ce39c874b0b4617aa041c0ad0d4101ce2f785cd061e00743a5875713ba18543188695077a020c290843900e612b405983a280e717bc2e6830f0c62097c3c1819f0a06110200ec30f112e237c35f8a150696226451c878b0f06018c039801d0232085c0b585d482bf079c19d4159874e0022036c53506fa0fb450489fb060e0eb42e1806c829b09542f78727029905461ef8008800b001462081510122250437e4151868a) (q (ReplayFast.packedGroup 6 0x640a5815500ba07bc41d813d07f606dc0b0842b11ea1214103806f03e602640398539017e166a04cc01b01221f7412a8415169e2fc41c888d50b3614c411b81af037205d437e880b01c60c5a039c0910fba0014433801510621e0422a82630212041c30c83070e96225c0b58c01101501be41d85990cbe14e41f2839100d2186438084b48033058412f8255151e032405680bb0f1620ec18581cd02fe28e433a86cf0e8a2e3c16b4017813200643358148802b02443ee80170086001443388310f020054078803b80e60aba00ac00510ce00544058017008620c43c0843300f2035200ac119002a05540a5805d044a090c0d584cb0366018c163827d020e0414081879d1176082200bc81f002e0014433809102a5005600d80d0800b02443ee8229000a207c048804d01be183401b8895016a01bc3fa81b5007603cc13a81e1002a094c50b86e3018e08bc168406f8c1a001440f8037112a024405a80df00de03cc01d40b596b604a201dc04d0c1a00ea037c005103e0244026860d006e22543ee806f028a10cc42a81b707f602d41818217044a229c02e80ad033e07a421540b58c1a001440f8037036e2254123825303d6081c65083af0169037e04887dd0452001440f860d006e225456f80df0c4611ec65081eb0a3d03c60df87f4807710cc1f740058cb20012012c27b007500160488005086621541fd802504ae045a012c005004a10cc42a83fb0d6e087c2398b5b1941001600282d9101603c404887dd0046058c3fa831514ea243a078c025000a188401181630756126c0a8823b17961dec0f88360804b024407885fd03ee009412b843310aa0fec08bc9f7090d03c606f8ca108f627bc31140df8bfe2f8a06dc77b16750246048881f0b021414048881f01af10cc09a8854816b225442381d50c45024637f8455016a0d4c433809114fe1d2c44b80a50fde1fd4187887701a1024605a83db01fa02942338ca106a6035c048834501b60fec0db81510e6a104406f827104de22ec151829881b702d41ed80fd08ce3284036866b03d6036c10e81ce81b7096411d80da81bf0fec2e485330cd6078a05ac0b504fe029406b8433115a2154405826f052a064409640b5814a035c4338037184e202c05a87f504ce0c142e98c290d96229415080ad122102d6235847b19420294613889510be09b42928b01036a172406f861f0a6602d448f8247026203c206bc0d70152217c14a82bf032210cc096885481bf06840c886fc81af02a413882730dfa068414c80d702122d3a048c1df101602444188781009201e43fa40a18356085c06f406383560894031409190ce0bd408b80a10122065437e411790ce0bd4189410d83aa12ea06fc11901be0b2a07cc065028e06ac2428245096a10cc08c845500d22154265837917e2081c24a882081eb00f402e40b181ea1ce407c803701621e0441884c9003a1fd207ac0f501f3207c16684e7103610cc02680f9104503d601b80f50c1a0b3408684c904ba045412f817b088e147a086c2cd01f30fb436f83750422111c127859a81eb095401b85eb0f0220c403984c90fe9035600887f481631cc445589dd0a721ce4166896f02be02c43b88cef0ed102c606a87ff003a13243f2408f839e015c0f88059011d02be2e885d300221fe2053c23b063102564fc81d280971fbc61f8067122202940958867012a10440558375014e068c0bf804a814f09cc567400d88ce0f8a005c03f014e171c0ce824f042608244178447058a002c08d800c813f09f413d8728813b015c123408f80ae0774123406383660b22027c2a510ad011e12a88670bd61ce446f80371046011c142825f013d011e4118187008b094446b400391e21b0418a8002806f173408680450f1220e443387e101ea203c01b85eb055e1fe40088417008e027401c8789044605fc0c3876b011e122c3c7873b177a0ac402e40478fc21e2441c8037055e1fe42e685eb00a604f44ed822301a205fc0c380470f1d00de07a880f0fc21e241a2851d00fe216404e804f0eae225c46f86bf06960d2411c8063006e1fe412f80af0f0632ec2c7409d86060c3c10187f8809f1f8428e834500fe216407a880f0f12173421983ed0b220e2407c834b069204f411c8063006e1fe402786310c6615b4058859a809f097c2e685ab0bee013c35c86bd10fe1a0c44c8087013a032424e80ad090a1082027c5cd015e0a840d4841b009e2b4431a40f98d961b34452887f01f216b44638285049e05fc01b81cd18f21fe207cc5cd0c6218cc2b6841b0162166c5a1811d10761fe4198827504361f1207ac7e110721e242e68345061217e413080f50bd6147403f885908660fb406a875702e618c420c80b10ada16cc2cd84e504722bac14240d584c217e4184889711be1b1c6258349022e231c4ec8063042902c603684850836126424e8595027a00dc45387f880df0a241438626808b01340868045016203e44a6841700de004406a406f87f627dc09b83d5032608d441382b900dd035607c87cb061e0d1406a81450b9a147402940f9868a03540a2843301f2049c0d880110eca063a0d8c0110fd1049e2e6830f114e049c029418f868a03540a280f9022a0c3c00788a7024f1474056838e81f30d1406a8433037e1fc41878b070d9a21fc65d8528816302c466a40d58c020a2400d82b5050e) (ReplayFast.packedGroup 6 0x428e824f001600f4020814500ae093c4568059002a14e429d85410b360f94219802100b61d2c3a488970cf21c0c5838b4900120d3a02dc45f0ba610cc5c789cf06f60e7c34886f900b61c1c1228493024a2d24186890280b72e3c456814508be225c33c8b0716920d3c1eb8061020203fc03a80dc802b08ac00a874b0e92225c33c8703160e2d24004c3030432002426140598ec2077c3b44009828a117c0e7806500c209140808485010e002459b8058807b020c12a845f0a3a015c14d825f007a14e429d854109d6166c51c83e50d561acc33a88a50e061b3c3a28433005e2d245c78021011500f645682b703560a6c02b81cf04560054219873f0e961d2401088a5112e1c0c0178b070606107400480650121002e28e82ad007a1d841aa87d100f2002c3e682630236148c3eb403d8a3a01dc2758083049e015c03b85390b360f942a0853b04aa0a6c12f803d14722e3c35586b30cea229438186cf005e2d24219802101ee016c045c39f07ea1be404e8cca80ef01dc041c4330022045203bc24f007a222c30c805b88aa006c219808b1356016c403403d8536095439f874b114a237c0178899147210cc0bf818b0306005c3438021888a20a200bc8c304d1000600b85410a760004010803d008314141aa403d828a02cc44b834f160e086433c845f144e22b45a487310e6e22ac3818b8f047e019403084b5020203fc219807501ba2b4c24940218166237c22f82550bd61cc445580988003005c29c824f055a00f412a85eb0e5e1ce439888df128a22ac04f860f0082000404187e880031c4c452825502de1a24000817f09d201dc017803309ad00061428021051a09940004041914a095412f8a39141e2bcc020409f802e14e4156803d04aa17ac39888ab0e72237c04cc9cf050a05fc2a54017813e005c22f80990e65027e12a889f0bd61ccc443818b0e62117422b85a90be2069c5ca403d849e1d841aa81fb0f9a002c0d5811904c6046c3eb81eb03ce00f200ac45f0c31002e00d87cd02320054005809e814301a41ba865c813b0d1c0a040998b9e17442e984450189005e156876106aa07ec51387cd0e622514455801681231214122408b8232006c5a7801480530014014800c80732fdc4d18296805300a40cd80a5052a093442f802d84e227dc395402990461f3c01688130eda017c28e805700522d82016c7cf005a00e2041c1d30ed601a4040c99f117500e601c80810bd610cc28e806380fe206a016c93503560464016826302362064253844703d600f61078537007a171403140818e6222ac39c88df0e5e208c409876d19b61ff2016c119003600540058080802f005c00d82d50b8e1d54031837f005901f63128b5b15b501ce02b806d072e0962036c1cf0139016e02b851080630a4c312862702422b72012c43304b50056012801480530e0c288819313e60ae2012c15500c5004e099808300510036009800d04ae1b0a009c013001a07c40b2822d0ce1006615b87cc802700340f8815103ea059403e400d809a0014009802506aa00640ac800d02b2061c33b80308027029442f840f01a2004c3bf847708e20704113824104b201b45ee4025804a0a6c00c80d902b2016c006c00d0115016e14d800519761aac452802f0cea1d1436786b11136061c2a18cd309e2186430986930cba17cc1dc83a305660e7c0a180728033016c0ac8018811f0a74054851481170fb408f405b82b2016a039c13f0331016e12783ed00b611e2031c1190142018c02e403187da015c08f402582b2025c018860d07da009436f865f107605e40f5844f08f100c6018809680bf095402f40398ba2174c206403182b20fb428b8031088e0e4c01c881880df015c28f405f8bd6017c39886e71156060c0c5845b09e214ac0be826502d900360ac804d03d607bc3bf800d0291017e23085410e65004e1ed801280b7042c26a8039830a1262012c05b014d005e0d58024802b028403180f502250016002803901ae01ba002c039000a005c078400580be00144338091002a054c037811104ae07740fc89a511a6017402185b9022d01be048800510ce1f7400a803902a6117c128828b1016235c180405f807206fc04887dd103e00e43c08831000a219c00a87f500be10cc0b080730cea226451c8089011601ba039c6cf0e8a338c583823d07ad01be12f825502fe0604331868b0d4e048a02fc7f501221f7402f889900de28e202fc039000a207c433843310aa06dc00a88ad101606ac3c088310d6619d438186cf0e8a2c1c67183d70606017c07c88e7001202ec154406f81221f7400a808b0112021c40f80390f0220c400288670fea10cc42a8445036e093c456880b03561984037816900aa016c11281ef02ce00240658425016e27cc37e406f82fe19840e68169038d010e0d58225055500ee0ee8cf7078a023a01cc03b15ce164436f803906fe086c0e1858711122eca01dc03b0fea005c1a2891b03960d0a01dc66b000a219c2c883ed0dbe0de407e803b007205440748031093100ee1f68057054e071409740198a2e00c409786de802b010c0df87f5002a01c400bc0910fba001443388310f0200ec40f401581221f743fa825f000a219c00a825510621e0400d8071103e005c0b0843310aa00640a5883b17a60054038881f1062001443387810866215404887dd0036))) (q (q (ReplayFast.packedGroup 6 0x7941b68093001a02c40878306801b1b7c1bf8007049e00140068001001617342c8838906ea004c0078505002e07941b6809306f20d543e8876100f21f34291810f0fad005e268851d034617ac0bf872f16a60732007c6df06f2001c2828001049e1f3c00781e501622cbc08788188027001c127854b0ed6020436f400f8fce204c002851d0002173426889e90e5e1c4c019825f01f500360068000801311143ec4007800e003c0048248801f001428e84d1000a003c2a1800900021b7c4b783750e49003e0008009001b00dc04b800b84420d0a004c007001600240068005000220143a2870d0a86095c00281d302fe2744025400d8c1a00f2004c007001200341758aed188223cc052820a801b095c052843310b2033405b80948013000401b80070016208c679815d0011002e0058007001e00340548b01000200144b78c0b11e6243414c873f019e2d540618c06801f02a442f800e801b02a4002851d09a2150c00c400b800e002c006827901520a640ab843310b20d9c4fc400d84f21964069400b800200dc003801b1045001e003800b000a000402687e112de1d14476800d13d1002e0058005000e0004009860d078625bc39f88f1002e0d5c0708257022210bc361824b0b3d005e0008005078602c44b7874b11be061c108828d06ea021c20a83db08ce039a009c007000200dc04b800b0046038412b804d0ff2044436183030f0e0c7c0094007802e001c002800112de1d1438680410a86001412b81d3090e10cc0bf802b0fb227442be4007802e000401b87cf0fc2002c21987d904ae008c11880510cb212440e98029090e0b4c11988d306ba001c013802b0b3203b406683990522188430d8423084a114a00bc00b002e00140c380010062201200bc017000200140c385cd007617ac39c88df118e097c2f5873911be0a340438433022a33243bc80348077001428e8257008601ac2434017800200dc00281870b9a1db401a80050a3a005a005c04f0076002c00285430c1a0004247800d800a14741f6800d01b20d5c0518342809f002c01d8071008318340df80d88077002c00080370f9e1f8432c82810391002e005803b000a0004108837501c900ee0058001000a25bc0c380318e96237c51c80828017000401b800b00620134411835704ae03aa018c00b00e2005e00080370081003610d84d7002e06b42c380b90af5002e00580230812001428e80010b9a02f2005c001006e208c005804c80030034000802304a20d140ee80310922074c01d82d30466081404d403b80ae094401d404b814a010a006c001001a015c12b803a808703445de877b009d00c6018835d051e0d7a018c20d01b607c2012c729016e24c2006c005001a000401184d104ae0774248802503a600a4169899f035e053c0bf835d03de16641e282410a72137c28e85cf13a21c24389850b0712010c17581a10a36113c24f81c100620eca021ccb3090d00c60db873c804b095c0ee802906c1007e2228b608003003400f807b000100260528c3f02ee2ef456d81968003007c000800d000a1f3c00480591045002600f87cf00120004006889503aa00940e7805700fe01b40cf825900e604e402e822501e6189a012c01f001a016c002800d0002007c3e78009006214e40ea8895030e097c46384330d62206c44d807d036e0fec4af862301e627dc1ba8697004a33a404983b2806b088c2f54031806a016a00fc00d0002002400f8031007b029461f87ef177a17641d7883b02ce0a7c0e8805507e2333c28d82d30e2100c60ea80a5187e217c0bb840f177a20ec63681668053272c169401f80020034002803103aa225400680050012000401481c901e6007c0e7805700da010c10b883b01dd007e1aa85d30fa21d840068005001200040a284d10a3a24ac02986d30e5e1cc4185830d047208f43898945027606640de86d90e46007c0bf818903fe073427681af06ee14241d08572803f24ac39c8679028a232c0d18545040207641bb8459003e0402014c083030e075444a8a39110219d428e86cf00da0c0c160401b850633ca00bc1bb04ee2ecc436400980120a2400d889503aa188c2ae854d002e006c15a88d48033217c5b74009801a000400280310032012c61f86d500110066002800d000200c4054885f007a00140068001005200c4054885f0a860a6c61f89f7027a176400c8109079628c2018c03100c21e241dd807f010901860418543030e097c050887080530184054802880c30034411800500021f3c02cc05900b710cc20640598a8600d4020c43300c500f661f89f7081e2b5c0848a308063030406c402990be33cc207810901a1006618285f5115d003e61f8109081d000600680050002003c086838b03aa01bc018892b0a0e1ce400c8897185200a2018c1d5112a00c2014c08306a9005e4a4879d141a104a00ac19b0d09003e0008af907162254311869703d6026a005c289057a2d82004c15502960172000c029001a00140008009049e002c0f6892b0e72225c614880f001e077c3f0400f92561cbc38988a50a3a134405788390f12097c44086b5001e05fc0c5818301120c2c33386690e361a340e681af0e1e048c2858509083e075c2b9400b849e02bc41c8789055a1f840f6892b0a3a1cbc44086b5114a05fc0c58183002e1a1a004c1bf0ff10006014800d000a) (ReplayFast.packedGroup 4 0x42e680050012004c28e85eb0e6222ac40280468027000400584330012001c2228859008a0c92007c00b001e10cc40d83fb0f9e0294003819b049a00b414a400f801610cc003800d0fb2001c248854b02e20674012400980160004002807100120da41b58813006e003c3e8814d04be020a004c00900320024003829b0025006614d80830015005e219800a802701241aa400980e2001c00080090c1a0a4c14480370ebe08a41c587cf0c521704047400980260014004851d09a201c400b800b000217342f58aa100d22e1c398401380e2005c00280090a3a00042e68013000201c400b80050a720024005825d0b9a001c00c82ad049e24ac3e5872f061e23c40d2856d0b3100660388539000e1f3c49a80a9053a066c01c803f04250026038801700160064004801f001600044ee873f0e962294017801d010500660388017000217340048019002717ac39787390e62229446f8945115600bc0098a7e8033001429c84eb002e0004005825d000e147c2b6843300c6006403f87f0803317341878a3914060692004c00b000e0ab42198008802f000401b8822802b002c21980208027002c22e8457000217bc002853b02b60632007c0070559003617380148007000c0b6400b800e0004002824f001617342c886df07120dd41bc837f002e)) (q (ReplayFast.packedGroup 3 0xc40980230012000c40980010b9a001400387e9001a1f4412f800b0a3a17ac3978b0504623372005c009002a000a004c0170022003c005808d000200240058037002e003c3f883fb0c1a029451a80ab08222b5c1e3829f089220dc356400f800200dc0048bff0015000e00580030536016c01180038016001400780130eda1f9c219881b0032208c00d87fd00061474222401b800e14a200cc81b0eda0024002805f0a3a01fa009c00f001604540078013000217340028009000e006428e85eb0e5e229401780030a520ada00cc00f00a2004a001c0010b9a17ac39c88df0e5e097c003800313c9004e00581150016) (ReplayFast.packedGroup 0 0x670012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2301389 : (runProg 6 (evenMask 217) (s2301389,get4 s2301389 0) p2301389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h100 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u120 (R u100 (R u84 Z2692 84) 100) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2301389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4052,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1092,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R u65 Z421 65),Z1288,Z2375,Z3385⟩,⟨(R Z678 u30 30),Z1552,Z2594,Z3759⟩,⟨Z869,(R u100 Z1754 100),Z2843,Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1146 7),Z2196,Z3204⟩,⟨(R u76 Z480 76),(R Z1364 u28 28),Z2420,Z3506⟩,⟨(R u7 Z720 7),Z1582,(R u37 Z2703 37),Z3824⟩,⟨(R u84 Z904 84),(R u37 Z1876 37),(R u120 (R Z2911 u116 116) 120),Z3970⟩⟩,⟨⟨⟨Z292,Z4116,Z292,Z292⟩,(R u84 Z1209 84),(R u37 Z2287 37),Z3259⟩,⟨Z538,Z1475,Z2477,Z3589⟩,⟨Z768,Z1604,Z2770,Z3874⟩,⟨(R u84 Z950 84),(R u101 Z1932 101),(R u121 Z2941 121),Z4010⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4151,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1242 57),Z2349,Z3317⟩,⟨Z629,Z1534,Z2541,Z3665⟩,⟨(R u76 Z802 76),(R Z1657 u92 92),(R u120 Z2795 120),Z3903⟩,⟨Z1053,(R u101 (R u71 Z1999 71) 101),(R u121 Z3038 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1123,(R u106 Z2152 106),(R u121 Z3149 121)⟩,⟨Z446,(R (R Z1312 u28 28) u58 58),Z2388,Z3415⟩,⟨Z694,Z1557,Z2616,Z3775⟩,⟨Z883,Z1765,(R u120 Z2887 120),Z3935⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1165 71),(R Z2218 u108 108),(R Z3209 u122 122)⟩,⟨(R u106 Z485 106),Z1384,Z2434,Z3551⟩,⟨(R u71 Z733 71),Z1586,(R u37 Z2716 37),Z3835⟩,⟨Z909,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3975⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4122,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1217 120),(R u101 Z2311 101),Z3263⟩,⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z1495,Z2485,Z3613⟩,⟨(R Z780 u12 12),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2776 u56 56),Z3878⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122),Z4016⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4157,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1251 57),Z2358,Z3323⟩,⟨Z641,Z1538,Z2548,Z3679⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z2799,Z3907⟩,⟨Z1060,(R u120 (R u100 Z2049 100) 120),(R u60 (R u44 Z3060 44) 60),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1127,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u76 Z469 76),(R (R Z1336 u92 92) u122 122),Z2404,Z3449⟩,⟨Z703,Z1562,(R Z2641 u116 116),Z3783⟩,⟨(R u84 Z892 84),(R u100 Z1845 100),(R u120 Z2895 120),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),Z2222,(R Z3233 u64 64)⟩,⟨(R Z515 u12 12),(R Z1389 u92 92),(R u44 Z2442 44),Z3568⟩,⟨(R u71 Z745 71),Z1591,(R u101 Z2736 101),Z3859⟩,⟨Z932,(R u101 Z1898 101),(R u57 Z2928 57),Z4000⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4131,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u120 Z1223 120),(R u101 Z2320 101),(R u120 Z3298 120)⟩,⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),Z1499,(R u57 Z2490 57),Z3618⟩,⟨(R u76 Z791 76),Z1634,Z2784,Z3882⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R u101 Z1941 101),(R u60 (R u57 Z3002 57) 60),Z4020⟩⟩,⟨⟨Z387,(R u121 Z1270 121),(R u106 Z2366 106),Z3328⟩,⟨(R Z649 u69 69),Z1542,(R Z2565 u58 58),Z3727⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1703 65) 101),(R Z2829 u56 56),Z3911⟩,⟨(R Z1070 u69 69),(R u120 (R u100 Z2056 100) 120),(R u57 Z3110 57),Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4069,Z35,Z35⟩,(R u7 Z1137 7),(R u44 Z2171 44),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u106 Z476 106),(R (R Z1340 u92 92) u122 122),Z2412,Z3469⟩,⟨(R u7 Z710 7),Z1569,(R Z2645 u116 116),Z3820⟩,⟨Z899,(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R u120 (R Z2907 u116 116) 120),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,(R u37 Z2278 37),Z3237⟩,⟨(R u76 Z525 76),Z1447,Z2464,Z3574⟩,⟨(R u71 Z751 71),Z1597,Z2753,Z3864⟩,⟨(R u84 Z944 84),(R u37 Z1910 37),(R u121 Z2937 121),Z4004⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4145,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 (R u84 Z1227 84) 120),Z2333,(R u120 Z3305 120)⟩,⟨Z618,Z1530,(R u121 Z2525 121),Z3635⟩,⟨(R u76 Z797 76),Z1646,(R u120 Z2791 120),Z3897⟩,⟨Z1028,(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57),Z4026⟩⟩,⟨⟨(R u1 Z398 1),(R u121 Z1277 121),Z2371,Z3339⟩,⟨Z657,Z1546,(R (R Z2589 u116 116) u122 122),Z3752⟩,⟨(R u65 Z849 65),(R u106 (R u100 Z1749 100) 106),(R u120 Z2836 120),Z3923⟩,⟨Z1077,(R Z2086 u42 42),(R u57 Z3118 57),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1117,(R u121 Z2106 121),(R u121 Z3142 121)⟩,⟨(R u65 Z424 65),Z1296,Z2379,Z3388⟩,⟨Z679,Z1553,Z2601,Z3762⟩,⟨Z873,(R u106 Z1755 106),Z2847,Z3928⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1148 7),Z2211,(R Z3205 u122 122)⟩,⟨(R u106 (R u76 Z481 76) 106),(R Z1365 u28 28),Z2427,Z3519⟩,⟨(R u7 Z722 7),Z1583,(R u37 Z2710 37),Z3825⟩,⟨(R u84 Z905 84),(R u37 Z1879 37),(R u57 Z2919 57),Z3972⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,(R u120 Z1212 120),(R u101 Z2304 101),Z3260⟩,⟨Z545,Z1487,(R Z2482 u108 108),Z3591⟩,⟨Z772,Z1605,Z2771,Z3875⟩,⟨(R u84 Z952 84),(R u101 Z1933 101),(R u121 Z2942 121),Z4011⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4152,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1244 57),(R Z2351 u42 42),Z3319⟩,⟨Z631,Z1535,Z2542,Z3666⟩,⟨(R u76 Z803 76),(R Z1658 u92 92),Z2796,Z3904⟩,⟨Z1054,(R u101 (R u71 Z2000 71) 101),(R u121 Z3039 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1124,(R u106 Z2161 106),(R u121 Z3150 121)⟩,⟨Z457,(R (R Z1313 u30 30) u58 58),Z2392,Z3424⟩,⟨Z699,Z1558,Z2618,Z3776⟩,⟨Z884,(R Z1787 u36 36),(R u120 Z2888 120),Z3936⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),(R Z2219 u108 108),(R Z3210 u122 122)⟩,⟨(R u106 Z486 106),Z1386,Z2435,Z3563⟩,⟨(R u71 Z736 71),Z1588,(R u101 Z2729 101),Z3841⟩,⟨Z910,(R u101 Z1890 101),(R u57 Z2924 57),Z3978⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4128,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1219 84),(R u101 Z2313 101),(R u120 Z3292 120)⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z1496,(R Z2486 u108 108),Z3614⟩,⟨(R u76 Z785 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2780 120),Z3879⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R u101 Z1938 101),Z2999,Z4017⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4160,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1253 57),(R u106 Z2361 106),Z3324⟩,⟨Z644,Z1539,Z2554,Z3706⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z2804,Z3908⟩,⟨Z1062,Z2052,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,(R (R u106 Z2168 106) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u106 (R u76 Z470 76) 106),(R (R Z1337 u92 92) u122 122),Z2408,Z3452⟩,⟨Z704,Z1563,(R Z2642 u116 116),Z3784⟩,⟨(R u84 Z894 84),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2899 120),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2229 44) 60),(R Z3234 u64 64)⟩,⟨(R u76 Z520 76),(R Z1390 u92 92),(R u44 Z2448 44),Z3569⟩,⟨(R u71 Z746 71),Z1592,(R u101 Z2738 101),Z3860⟩,⟨Z935,(R u101 Z1899 101),(R (R u57 Z2929 57) u58 58),Z4001⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1224 120),Z2325,(R u120 Z3299 120)⟩,⟨Z599,Z1527,(R u121 Z2516 121),Z3619⟩,⟨Z794,Z1635,Z2786,Z3883⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z1957,(R u60 (R u57 Z3003 57) 60),Z4021⟩⟩,⟨⟨(R u1 Z389 1),(R u121 Z1271 121),(R u106 Z2367 106),Z3331⟩,⟨Z652,Z1543,(R Z2566 u58 58),Z3732⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1704 65) 101),(R Z2830 u56 56),Z3914⟩,⟨(R Z1072 u69 69),(R u120 Z2057 120),(R u57 Z3111 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4071,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1139 7),(R u44 Z2177 44),Z3193⟩,⟨(R u76 Z477 76),Z1341,Z2414,Z3488⟩,⟨(R u7 Z713 7),Z1571,Z2646,Z3821⟩,⟨(R u84 Z901 84),(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),(R u120 (R Z2908 u116 116) 120),Z3966⟩⟩,⟨⟨⟨Z285,Z4100,Z285,Z285⟩,Z1184,(R u37 Z2281 37),Z3247⟩,⟨(R u76 Z526 76),(R Z1469 u30 30),Z2465,Z3575⟩,⟨Z754,Z1598,Z2758,Z3866⟩,⟨(R u84 Z945 84),(R u37 Z1911 37),(R u121 Z2938 121),Z4006⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1228 120),Z2339,Z3306⟩,⟨(R Z621 u5 5),Z1531,(R u121 Z2529 121),Z3644⟩,⟨Z798,(R Z1653 u92 92),(R u120 Z2792 120),Z3898⟩,⟨Z1032,(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57),Z4027⟩⟩,⟨⟨(R u1 Z402 1),(R u121 Z1279 121),(R u106 Z2372 106),Z3341⟩,⟨Z665,Z1547,(R (R Z2591 u116 116) u122 122),Z3754⟩,⟨(R u65 Z853 65),(R u100 Z1750 100),(R u120 Z2837 120),Z3924⟩,⟨Z1080,(R u121 (R u106 Z2093 106) 121),(R u121 Z3132 121),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1120,(R u106 Z2148 106),(R u121 Z3143 121)⟩,⟨Z436,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2382,Z3390⟩,⟨Z680,Z1554,Z2607,Z3763⟩,⟨Z881,(R u106 Z1756 106),Z2850,Z3929⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),Z2214,(R Z3206 u122 122)⟩,⟨(R u106 (R u76 Z482 76) 106),(R Z1366 u28 28),Z2430,Z3524⟩,⟨(R u7 Z723 7),Z1584,(R u37 Z2712 37),Z3830⟩,⟨(R u84 Z906 84),(R u37 Z1880 37),(R u57 Z2920 57),Z3973⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4120,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1213 84),(R u101 Z2307 101),Z3261⟩,⟨(R u76 Z573 76),Z1490,(R Z2483 u108 108),Z3593⟩,⟨Z774,Z1606,Z2772,Z3876⟩,⟨Z958,(R u101 Z1934 101),(R u121 Z2943 121),Z4012⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4153,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1245 57),(R Z2354 u42 42),Z3321⟩,⟨Z635,Z1536,Z2545,Z3668⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),Z2797,Z3905⟩,⟨Z1056,Z2011,(R u121 Z3040 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1125,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3158⟩,⟨(R (R Z462 u12 12) u42 42),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2394,Z3427⟩,⟨Z701,Z1559,Z2639,Z3778⟩,⟨(R Z887 u20 20),(R u100 Z1799 100),(R u120 Z2889 120),Z3937⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4089,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u71 Z1169 71),(R Z2220 u108 108),Z3211⟩,⟨Z493,Z1387,(R u44 Z2436 44),Z3564⟩,⟨(R u71 Z739 71),Z1589,(R u101 Z2732 101),Z3854⟩,⟨Z915,(R u101 Z1891 101),(R u57 Z2925 57),Z3979⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4129,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1220 84),(R u101 Z2316 101),Z3293⟩,⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),Z1497,(R Z2487 u108 108),Z3615⟩,⟨Z787,(R (R Z1631 u28 28) u64 64),(R u120 Z2781 120),Z3880⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R u101 Z1939 101),(R u60 (R u57 Z3000 57) 60),Z4018⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1265 121),(R u106 Z2362 106),Z3325⟩,⟨(R Z646 u69 69),Z1540,(R Z2562 u58 58),Z3722⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),Z2806,Z3909⟩,⟨Z1064,(R u120 (R u100 Z2054 100) 120),Z3105,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1132 7),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z472,(R (R Z1338 u92 92) u122 122),Z2409,Z3456⟩,⟨Z705,Z1566,(R Z2643 u116 116),Z3787⟩,⟨Z895,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R u120 Z2900 120),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4093,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),(R Z3235 u64 64)⟩,⟨(R u76 Z522 76),(R Z1391 u92 92),(R Z2459 u64 64),Z3570⟩,⟨(R u71 Z748 71),Z1594,(R u101 Z2742 101),Z3861⟩,⟨(R Z938 u20 20),(R u101 Z1901 101),(R u121 Z2935 121),Z4002⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4141,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1225 84),Z2329,Z3300⟩,⟨Z605,Z1528,(R u121 Z2519 121),Z3620⟩,⟨(R u76 Z795 76),Z1641,Z2788,Z3885⟩,⟨Z1023,(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57),Z4023⟩⟩,⟨⟨(R u1 Z392 1),(R u121 Z1274 121),(R u106 Z2368 106),Z3333⟩,⟨Z653,Z1544,Z2586,Z3745⟩,⟨(R u65 Z845 65),Z1712,(R u120 Z2833 120),Z3919⟩,⟨(R Z1074 u69 69),(R u57 Z2076 57),(R u57 Z3112 57),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1141 7),Z2183,Z3198⟩,⟨(R u76 Z478 76),(R Z1362 u28 28),Z2415,Z3500⟩,⟨(R u7 Z714 7),Z1580,(R u60 Z2649 60),Z3822⟩,⟨(R u84 Z902 84),(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),(R u120 Z2909 120),Z3967⟩⟩,⟨⟨⟨Z287,Z4101,Z287,Z287⟩,Z1196,(R u37 Z2284 37),Z3257⟩,⟨(R u76 Z529 76),(R Z1470 u30 30),Z2475,Z3578⟩,⟨Z758,Z1600,Z2760,Z3868⟩,⟨(R u84 Z947 84),(R u37 Z1913 37),(R u121 Z2939 121),Z4007⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4147,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1235,Z2343,(R u120 Z3310 120)⟩,⟨(R Z625 u5 5),Z1532,(R u121 Z2532 121),Z3645⟩,⟨Z799,(R Z1654 u92 92),(R u120 Z2793 120),Z3901⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u121 Z3036 121),Z4028⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z1280 121),(R u106 Z2373 106),Z3382⟩,⟨(R Z675 u30 30),Z1550,(R Z2592 u122 122),Z3756⟩,⟨Z859,(R u106 (R u100 Z1752 100) 106),(R u120 Z2839 120),Z3925⟩,⟨Z1083,(R u121 (R u106 Z2096 106) 121),(R u121 Z3136 121),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1121,(R u106 Z2150 106),(R u121 Z3144 121)⟩,⟨Z440,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2385,Z3412⟩,⟨Z682,Z1556,Z2615,Z3764⟩,⟨Z882,(R u106 Z1758 106),Z2858,Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1163 71),(R Z2217 u108 108),(R Z3207 u122 122)⟩,⟨(R u106 Z484 106),Z1381,Z2432,Z3545⟩,⟨(R u7 Z725 7),Z1585,(R u37 Z2714 37),Z3833⟩,⟨Z907,(R u37 Z1885 37),(R u57 Z2922 57),Z3974⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4121,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 (R u84 Z1215 84) 120),(R u101 Z2310 101),Z3262⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z1494,(R Z2484 u108 108),Z3596⟩,⟨Z778,Z1614,Z2773,Z3877⟩,⟨Z969,(R u101 Z1936 101),(R u121 Z2944 121),Z4015⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4156,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1248 57),(R u106 Z2356 106),Z3322⟩,⟨Z637,Z1537,Z2547,Z3670⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),Z2798,Z3906⟩,⟨Z1058,(R u100 Z2048 100),(R u121 Z3041 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3166⟩,⟨(R u76 Z467 76),Z1331,Z2401,Z3445⟩,⟨Z702,Z1560,Z2640,Z3780⟩,⟨(R u84 Z891 84),Z1817,(R u120 Z2893 120),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4090,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),(R Z2221 u108 108),(R Z3232 u64 64)⟩,⟨Z512,(R Z1388 u92 92),(R u44 Z2440 44),Z3566⟩,⟨(R u71 Z740 71),Z1590,(R u101 Z2734 101),Z3858⟩,⟨Z917,(R u101 Z1892 101),(R u57 Z2927 57),Z3999⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4130,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 (R u84 Z1221 84) 120),(R u101 Z2317 101),Z3294⟩,⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),Z1498,Z2488,Z3616⟩,⟨(R u76 Z790 76),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 Z2783 120),Z3881⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R u101 Z1940 101),(R u60 (R u57 Z3001 57) 60),Z4019⟩⟩,⟨⟨⟨(R Z386 u68 68),Z4167,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u121 Z1268 121),Z2365,Z3327⟩,⟨(R Z647 u69 69),Z1541,(R Z2563 u58 58),Z3726⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),Z2824,Z3910⟩,⟨Z1067,(R u100 Z2055 100),(R u57 Z3106 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4068,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1135 7),Z2170,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u106 Z473 106),(R Z1339 u122 122),Z2411,Z3458⟩,⟨(R u7 Z707 7),Z1568,(R Z2644 u116 116),Z3816⟩,⟨Z897,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R u120 (R Z2906 u116 116) 120),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1177,Z2276,(R Z3236 u64 64)⟩,⟨(R u76 Z523 76),(R Z1392 u92 92),Z2463,Z3572⟩,⟨(R u71 Z749 71),Z1595,Z2748,Z3863⟩,⟨(R Z940 u20 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4003⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4142,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 (R u84 Z1226 84) 120),Z2332,(R u120 Z3304 120)⟩,⟨Z609,Z1529,(R u121 Z2523 121),Z3632⟩,⟨(R u76 Z796 76),Z1642,(R u120 Z2790 120),Z3886⟩,⟨Z1025,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57),Z4024⟩⟩,⟨⟨(R u1 Z396 1),(R u121 Z1276 121),Z2369,Z3337⟩,⟨Z656,Z1545,(R (R Z2588 u116 116) u122 122),Z3746⟩,⟨(R u65 Z847 65),(R (R Z1734 u36 36) u42 42),(R u120 Z2834 120),Z3920⟩,⟨Z1076,(R u57 Z2080 57),(R u57 Z3116 57),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1145 7),Z2185,Z3200⟩,⟨(R u106 (R u76 Z479 76) 106),(R Z1363 u28 28),Z2418,Z3501⟩,⟨(R u7 Z716 7),Z1581,Z2700,Z3823⟩,⟨(R u84 Z903 84),(R u37 Z1873 37),(R u120 (R Z2910 u116 116) 120),Z3969⟩⟩,⟨⟨⟨Z290,Z4102,Z290,Z290⟩,(R (R Z1205 u20 20) u56 56),(R u37 Z2285 37),Z3258⟩,⟨Z535,(R Z1472 u30 30),Z2476,Z3579⟩,⟨Z761,Z1603,Z2762,Z3873⟩,⟨(R u84 Z948 84),Z1931,(R u121 Z2940 121),Z4009⟩⟩,⟨⟨⟨Z334,Z4148,Z334,Z334⟩,(R u57 Z1239 57),Z2345,(R Z3313 u124 124)⟩,⟨Z628,Z1533,Z2537,Z3663⟩,⟨(R u76 Z801 76),(R Z1655 u92 92),(R u120 Z2794 120),Z3902⟩,⟨Z1051,(R u101 (R u71 Z1997 71) 101),(R u121 Z3037 121),Z4029⟩⟩,⟨⟨(R u65 Z418 65),Z1282,(R u106 Z2374 106),Z3384⟩,⟨(R Z676 u30 30),Z1551,(R (R Z2593 u116 116) u122 122),Z3757⟩,⟨Z864,(R u106 (R u100 Z1753 100) 106),(R u120 Z2841 120),Z3926⟩,⟨Z1089,(R u121 (R u106 Z2100 106) 121),(R u121 Z3137 121),Z4051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2301389 ok2301389)
