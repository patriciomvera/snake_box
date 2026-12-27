import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2354729 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116560715481146) (lf 286725) (lf 286725)) (lf 161631296610338) (lf 14832738501) (lf 1144045712696983758)) (node (node (lf 1302663) (lf 138553498501216) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 1253401) (lf 106115288604825) (lf 123709890977949) (lf 3326271)) (node (lf 18143888220177) (lf 1153027620231119008) (lf 1859683) (lf 139648178307096))) (node (node (node (lf 4630585349) (lf 16913006716) (lf 4630585349) (lf 4630585349)) (lf 828759099802157192) (lf 1712209) (lf 2023635)) (node (lf 14026940557) (lf 97318524526761) (lf 123709622509781) (lf 141304224555201)) (node (lf 10404369013426501148690) (lf 102816351084699) (lf 9298167940976811344028) (lf 3178845)) (node (lf 123705863938193) (lf 125907571875973) (lf 1108016365720846534) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 15034024032) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 14698586323) (lf 8389615707)) (node (lf 14161207443) (lf 417811) (lf 6241869907) (lf 3227913)) (node (lf 51131384602653) (lf 68723570810909) (lf 123710025195679) (lf 1376391)) (node (lf 11208532131) (lf 119311039013061) (lf 16846266603) (lf 98967589650476))) (node (node (node (lf 95118293082253) (lf 16913129596) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 120960776315090) (lf 68727731888189)) (node (lf 83418980732527781374738436) (lf 32988905898004) (lf 53332555816989) (lf 3178789)) (node (lf 4228112411) (lf 140200686117039) (lf 436900847076180048) (lf 85772107743256)) (node (lf 125906229436579) (lf 1925325) (lf 130307497500845) (lf 13087703092)))) (node (node (node (node (lf 1204357) (lf 15436562490) (lf 1204357) (lf 1204357)) (lf 783718705347707014) (lf 14832738445) (lf 909421)) (node (node (lf 1695919) (lf 17047519358) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 9076798002144061472918) (lf 141304358887647)) (node (lf 396334361072549896) (lf 105565532782744) (lf 123709890928845) (lf 3227973)) (node (lf 10625473221738958618640) (lf 1614019) (lf 15369789603) (lf 102265050841116))) (node (node (node (lf 4630814725) (lf 1695939) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 123709085556881) (lf 2056371)) (node (lf 11879587985) (lf 97318390276241) (lf 123709622509721) (lf 141304157438144)) (node (lf 102814874558611) (lf 1126004372998078618) (lf 1826911) (lf 3244383)) (node (lf 123708011454617) (lf 7822338331541218279556) (lf 1108016365720617126) (lf 1573032))) (node (node (node (lf 92919001325701) (lf 17047289982) (lf 92919001325701) (lf 92919001325701)) (lf 33538124898341) (lf 14698569875) (lf 8523833403)) (node (lf 29138736029715) (lf 12148170915) (lf 14967087323) (lf 3211535)) (node (lf 121506840682651) (lf 1564735) (lf 140202699612375) (lf 1572999)) (node (lf 12013887651) (lf 936859236700815496) (lf 9224444023324234498218) (lf 13423181868))) (node (node (node (lf 918820095555379332) (lf 123159530176596) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739076749) (lf 1761367) (lf 68727664771132)) (node (lf 2080579607) (lf 101167217918116) (lf 68725987057749) (lf 3227943)) (node (lf 10805829783) (lf 864796144299262110) (lf 123710025212121) (lf 102264782405656)) (node (lf 99517145063557) (lf 1925315) (lf 1067481769849749676) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 1638592) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 663631) (lf 60480387940400)) (node (lf 2214731789) (lf 12819226795) (lf 48934106603545) (lf 9445881521099734106302)) (node (lf 972878685320454294) (lf 4501284810151336230938) (lf 123709890863261) (lf 3293511)) (node (lf 123705863954589) (lf 1613893) (lf 130307497435301) (lf 10469629980))) (node (node (node (lf 11074117765) (lf 1867971) (lf 11074117765) (lf 11074117765)) (lf 102815948431523) (lf 1008921229322190992) (lf 1126035161941164210)) (node (lf 1204243) (lf 864788446912512144) (lf 119311307448473) (lf 3227907)) (node (lf 120409073901723) (lf 33539064504365) (lf 53332690001951) (lf 3309923)) (node (lf 8265006124671624741008) (lf 21878128711) (lf 7315742819) (lf 1695912))) (node (node (node (lf 110511187435657) (lf 14362992726) (lf 110511187435657) (lf 110511187435657)) (lf 3984766962290204688420) (lf 51133264076821) (lf 16980599003)) (node (lf 29139004497941) (lf 837768498751226002) (lf 16846151899) (lf 3277077)) (node (lf 990879889489084556) (lf 69823216705583) (lf 9371954918371161194702) (lf 1695879)) (node (lf 29140078338083) (lf 647245) (lf 8389501005) (lf 117659287601196))) (node (node (node (lf 647185) (lf 139652204838996) (lf 647185) (lf 647185)) (lf 1062946280693907596) (lf 396364601467912214) (lf 141304224653533)) (node (lf 10256777031044749778962) (lf 4228177943) (lf 68725987057693) (lf 3309867)) (node (lf 12819095707) (lf 141300197744825) (lf 141302345474265) (lf 10201194520)) (node (lf 125906229502117) (lf 6241787981) (lf 1957999) (lf 15436513332)))) (node (node (node (node (lf 873787397950718084) (lf 14362869846) (lf 873787397950718084) (lf 873787397950718084)) (lf 828759099802173604) (lf 1712335) (lf 679987)) (node (lf 3288604689) (lf 16040583343) (lf 6510288981) (lf 9408965512754617893054)) (node (lf 1269787) (lf 105015911276699) (lf 139103053717661) (lf 3244363)) (node (lf 88521223381137) (lf 125907840344261) (lf 125909249589412) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 1638479) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 5704933395) (lf 139654554501334)) (node (lf 1812127763) (lf 3557187619) (lf 1008925627905540248) (lf 3293443)) (node (lf 981886983952621714) (lf 68723570860077) (lf 105785658228184424664121374) (lf 3187075)) (node (lf 6644080675) (lf 8486466157489704943750) (lf 7181459499) (lf 1867944))) (node (node (node (lf 7379454313395251101828) (lf 1867983) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390292645) (lf 414379549934518292) (lf 17114816699)) (node (lf 46732801155093) (lf 32988906012708) (lf 9224371956933029675162) (lf 3195163)) (node (lf 2214846487) (lf 11732696719070832476190) (lf 9371950412022486253726) (lf 1867911)) (node (lf 99517145063587) (lf 1486246157188972620) (lf 130307900350637) (lf 138550008840236))) (node (node (node (lf 1187975) (lf 138552827412566) (lf 1187975) (lf 1187975)) (lf 4228259887) (lf 119311441649815) (lf 139105000063196)) (node (lf 711652314142883974) (lf 4161060886) (lf 105180088500219139439820828) (lf 3244349)) (node (lf 14966841503) (lf 141300197695649) (lf 9445746397716005191840) (lf 123155503644696)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 140203773485287) (lf 13087752250))))) (node (node (node (node (node (lf 286739) (lf 117660227125306) (lf 286739) (lf 286739)) (lf 96218610196643) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 1433735) (lf 139653010145376) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 8191327264458147414166) (lf 69827176546366)) (node (lf 3246771085906328846344) (lf 105565532881064) (lf 139103053766869) (lf 3350935)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 194620672466978) (lf 11275567132))) (node (node (node (lf 2483134469) (lf 17047224446) (lf 2483134469) (lf 2483134469)) (lf 1400875) (lf 6510223437) (lf 2023603)) (node (lf 10805715081) (lf 106114751783085) (lf 119311441764553) (lf 141304291885280)) (node (lf 87421711769747) (lf 138001260044443) (lf 9298167940976811278492) (lf 3277149)) (node (lf 123708011454621) (lf 125908377247941) (lf 1108016365720846502) (lf 11544100908))) (node (node (node (lf 145136608681988) (lf 1867976) (lf 145136608681988) (lf 145136608681988)) (lf 1053944578930204834) (lf 14295916691) (lf 8389615675)) (node (lf 12013756563) (lf 3959840803) (lf 6241869851) (lf 3178765)) (node (lf 51131384569877) (lf 68723570745373) (lf 140202833862871) (lf 11543830572)) (node (lf 11476967587) (lf 114912455598217) (lf 15906726059) (lf 102266124582956))) (node (node (node (lf 95118293049477) (lf 17046683727) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125901) (lf 118761551708356) (lf 68726792364093)) (node (lf 83418980840616371454885892) (lf 101716973740197) (lf 68725718605909) (lf 3195173)) (node (lf 4228112407) (lf 140200686117023) (lf 436900847076180000) (lf 11275534360)) (node (lf 99517413531813) (lf 1794255) (lf 139104127393965) (lf 13423247412)))) (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 1035923583015338118) (lf 15906480269) (lf 7449976913)) (node (node (lf 927837191354318982) (lf 16913318012) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 9076798001593970114710) (lf 141304358887615)) (node (lf 396334361072533512) (lf 1531963) (lf 139103322218709) (lf 3342661)) (node (lf 10625756950164884652048) (lf 1630403) (lf 15772475619) (lf 12886179868))) (node (node (node (lf 9463472261) (lf 14228676692) (lf 9463472261) (lf 9463472261)) (lf 96218878664867) (lf 123709085524113) (lf 1859795)) (node (lf 14027071633) (lf 106114751766673) (lf 119311441666201) (lf 3162371)) (node (lf 120407060603027) (lf 1126004372998013082) (lf 53332690034775) (lf 3277151)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 1597608))) (node (node (node (lf 110511187370117) (lf 14227767375) (lf 110511187370117) (lf 110511187370117)) (lf 59926403964965) (lf 8043744303020015894674) (lf 8255266875)) (node (lf 46730922074131) (lf 12148170899) (lf 14832853203) (lf 3244303)) (node (lf 121506572230797) (lf 4228341807) (lf 122610245099679) (lf 1597575)) (node (lf 15235113123) (lf 972888033719779464) (lf 1941613) (lf 11543371820))) (node (node (node (lf 918828891648401540) (lf 15302557780) (lf 918828891648401540) (lf 918828891648401540)) (lf 792728653582860428) (lf 47834326425623) (lf 68726725247036)) (node (lf 5838675991) (lf 12148162724) (lf 53332555767837) (lf 3309863)) (node (lf 12819112095) (lf 1144019871287591070) (lf 123710025212113) (lf 12886147096)) (node (lf 125906229469349) (lf 1925339) (lf 1135037413930401964) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 1572943) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 647239) (lf 1007699)) (node (lf 5435957261) (lf 16040452267) (lf 6510288983) (lf 9445881521099733975230)) (node (lf 972878684850667656) (lf 4501284810151336165402) (lf 139103322218653) (lf 3342663)) (node (lf 106113677910169) (lf 46734412128261) (lf 129757741859012) (lf 13892812828))) (node (node (node (lf 13221601413) (lf 1884355) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 1728595) (lf 17114783975)) (node (lf 1543675923) (lf 1466419) (lf 123709622395033) (lf 3252619)) (node (lf 120409073868947) (lf 33539064504349) (lf 69825498701855) (lf 3342691)) (node (lf 1335331) (lf 127008023060679) (lf 7315742763) (lf 14228455508))) (node (node (node (lf 110512261177481) (lf 15033172047) (lf 110512261177481) (lf 110512261177481)) (lf 3984712917445207425036) (lf 414379549934633028) (lf 16980598971)) (node (lf 46731190542357) (lf 1482805) (lf 14967070875) (lf 3326229)) (node (lf 120956816408716) (lf 69823216705567) (lf 8265145767599913156766) (lf 14228185172)) (node (lf 29140078338053) (lf 745551) (lf 8389500973) (lf 123156845821996))) (node (node (node (lf 647199) (lf 123159664394326) (lf 647199) (lf 647199)) (lf 1062944631225090188) (lf 423386749323493398) (lf 1153060609606910172)) (node (lf 87421443301523) (lf 4161159206) (lf 68725718556749) (lf 3326251)) (node (lf 14966579355) (lf 141300197744817) (lf 141302345474257) (lf 13892780056)) (node (lf 125905692565637) (lf 6241755205) (lf 8523735147) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 15033958496) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 1695943) (lf 67076786634802)) (node (lf 5436088337) (lf 8781505959783715651750) (lf 53332287332377) (lf 141304359002337)) (node (lf 50031738707987) (lf 105015911211163) (lf 139103053652125) (lf 3260747)) (node (lf 106113677893785) (lf 112713432342661) (lf 1062975421309026468) (lf 15302098972))) (node (node (node (lf 1237127) (lf 1695944) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 6107619411) (lf 2056315)) (node (lf 3025491222364862709779) (lf 3557187603) (lf 1008925627771322520) (lf 3326211)) (node (lf 1286173) (lf 68723570860061) (lf 105785658223678075989245982) (lf 3219847)) (node (lf 2886000675) (lf 119310502125765) (lf 4501501009324950700074) (lf 1884328))) (node (node (node (lf 9887797112474236461060) (lf 1884239) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318390292621) (lf 119311307530437) (lf 16846250171)) (node (lf 29139004465157) (lf 32988906012692) (lf 1810525) (lf 3244315)) (node (lf 4228128799) (lf 106115691405487) (lf 1843297) (lf 1884295)) (node (lf 125905424130211) (lf 1695949) (lf 139104127639725) (lf 139649520484396))) (node (node (node (lf 1302673) (lf 139652339056726) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 122609976631495) (lf 140754468831452)) (node (lf 963853893275631750) (lf 106115288703145) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 8191210140627843104918) (lf 141300197630113) (lf 9445746397716005126304) (lf 15302066200)) (node (lf 8412526037914533249156) (lf 14832771277) (lf 131407411994799) (lf 13423296570))))) (node (node (node (node (node (lf 141839281831940) (lf 123157785346106) (lf 141839281831940) (lf 141839281831940)) (lf 127004935774371) (lf 13758931085) (lf 1144045712696787118)) (node (node (lf 1433759) (lf 1884388) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 9076798002144061571222) (lf 69827176415294)) (node (lf 396334361072549908) (lf 105565532881048) (lf 121510733455517) (lf 3178821)) (node (lf 53328528777233) (lf 9445602264933327044768) (lf 15504023779) (lf 94568469331996))) (node (node (node (lf 2483200005) (lf 1638595) (lf 2483200005) (lf 2483200005)) (lf 32438613270563) (lf 6510223377) (lf 2056419)) (node (lf 11879456905) (lf 106114751783081) (lf 119311441764505) (lf 141304291885248)) (node (lf 102815008792731) (lf 855786745484361882) (lf 9298154428528259072156) (lf 3162463)) (node (lf 106113677861009) (lf 117111747289221) (lf 1071983720075411622) (lf 12080971828))) (node (node (node (lf 84122371432581) (lf 1884360) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064422562) (lf 14698602707) (lf 8523833451)) (node (lf 14161240211) (lf 3959840787) (lf 6376087579) (lf 3326221)) (node (lf 3394345040695296950284) (lf 11658617006051033448476) (lf 123710025162911) (lf 12080701492)) (node (lf 11476983971) (lf 972891882211819716) (lf 16040943787) (lf 12886310956))) (node (node (node (lf 112710479093893) (lf 17047347326) (lf 112710479093893) (lf 112710479093893)) (lf 97318390243469) (lf 120960574963908) (lf 68727664902236)) (node (lf 1237015) (lf 101167217918116) (lf 68725718605853) (lf 3227941)) (node (lf 6375596055) (lf 140200551866543) (lf 436900846807679008) (lf 94568200896536)) (node (lf 95119098552453) (lf 1925327) (lf 1135037413930598604) (lf 12080242740)))) (node (node (node (node (lf 1597573) (lf 139650460008506) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 8707854109071898083468) (lf 909393)) (node (node (lf 1187857) (lf 17047535742) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 1777753) (lf 140203773386943)) (node (lf 828750302635278472) (lf 67624059232283) (lf 123709890928797) (lf 3211591)) (node (lf 88521357631641) (lf 1728707) (lf 15504007331) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 1008921229322191048) (lf 1859763)) (node (lf 14027202705) (lf 106114751733905) (lf 123709622493385) (lf 3187075)) (node (lf 120409073885339) (lf 1126002723126591642) (lf 69825498701915) (lf 3318163)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 1925227) (lf 1638568))) (node (node (node (lf 110512261111941) (lf 14228774996) (lf 110512261111941) (lf 110512261111941)) (lf 33538393350181) (lf 1744981) (lf 17114833147)) (node (lf 29139004465171) (lf 12550824099) (lf 16846135515) (lf 3260687)) (node (lf 87971467575436) (lf 4228341791) (lf 140202699612319) (lf 1638535)) (node (lf 8338730055520019054755) (lf 972891882211819656) (lf 8389501035) (lf 13892943916))) (node (node (node (lf 918828892453707908) (lf 15436775508) (lf 918828892453707908) (lf 918828892453707908)) (lf 1062946280693907620) (lf 423386749323591750) (lf 141304224768221)) (node (lf 5838659603) (lf 12349513892) (lf 68725987057741) (lf 3326247)) (node (lf 14966595743) (lf 1144019321196232862) (lf 141302345490653) (lf 13087473688)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 1695936) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 778319) (lf 1007667)) (node (lf 2214731785) (lf 12819226791) (lf 53332287348761) (lf 9445881521099197104318)) (node (lf 7969822190145161576584) (lf 4501275802401721630746) (lf 139103053717709) (lf 3162443)) (node (lf 123705863954585) (lf 178125984538628) (lf 129757741858980) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 5839167571) (lf 17114783959)) (node (lf 1812111379) (lf 434227) (lf 1008925627905638600) (lf 3260675)) (node (lf 837756402579759250) (lf 68723570860085) (lf 69825364418591) (lf 3285391)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 7449960547) (lf 14362673238))) (node (node (node (lf 110512261243017) (lf 15034081376) (lf 110512261243017) (lf 110512261243017)) (lf 3984766962290204688396) (lf 414379549934632980) (lf 17114816747)) (node (lf 29138736029701) (lf 33538661834789) (lf 14698569883) (lf 3211543)) (node (lf 120957017759884) (lf 8523341871) (lf 9371954918371161129118) (lf 14362402902)) (node (lf 1315075282931302404) (lf 876623) (lf 68726792233005) (lf 15302230060))) (node (node (node (lf 647215) (lf 15302574166) (lf 647215) (lf 647215)) (lf 1062946280693858444) (lf 122610110881991) (lf 140754468946156)) (node (lf 118207768879251) (lf 4161159190) (lf 68725718556701) (lf 3178801)) (node (lf 12819095703) (lf 141300197744801) (lf 9445746397716005191888) (lf 116558433779736)) (node (lf 125906229436549) (lf 7315628109) (lf 8523735087) (lf 139650057355316)))) (node (node (node (node (lf 1409359877) (lf 1867968) (lf 1409359877) (lf 1409359877)) (lf 828755251310133384) (lf 1827023) (lf 2056439)) (node (lf 5436219409) (lf 3288719405) (lf 5973385241) (lf 141304359002305)) (node (lf 10404368998033204142098) (lf 138001528610987) (lf 9298167940976811344076) (lf 3293515)) (node (lf 123705863938201) (lf 125908377215173) (lf 129757741613220) (lf 15436316700))) (node (node (node (lf 1368199) (lf 14228717652) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 5839151123) (lf 8523849851)) (node (lf 10403111059) (lf 483379) (lf 1794139) (lf 3350935)) (node (lf 51129237069845) (lf 33538661785629) (lf 123710025195735) (lf 10201653272)) (node (lf 6644097059) (lf 110514274869385) (lf 16040960235) (lf 16912810108))) (node (node (node (lf 86321394720901) (lf 1884367) (lf 86321394720901) (lf 86321394720901)) (lf 130304007577771) (lf 121510599237829) (lf 16846119099)) (node (lf 46732801187861) (lf 29140413874196) (lf 53332555817045) (lf 3326235)) (node (lf 6375612447) (lf 106115691405471) (lf 53332690051105) (lf 16912539772)) (node (lf 99517413499043) (lf 1679555) (lf 139104127590605) (lf 102266661453876))) (node (node (node (lf 1433745) (lf 15302656096) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 122609976533143) (lf 2089087)) (node (lf 963857191877664902) (lf 106115288703129) (lf 123709890978005) (lf 3326269)) (node (lf 1318945) (lf 869299194036617376) (lf 9445746397715736690848) (lf 15436283928)) (node (lf 1368103) (lf 15906513101) (lf 140203773485231) (lf 12482895930))))) (node (node (node (node (node (lf 1106053) (lf 15302344762) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 15906611405) (lf 1144045712428351662)) (node (node (lf 1695903) (lf 16913301628) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 9076770979996205891734) (lf 69826371108926)) (node (lf 396330512580509704) (lf 101716906541208) (lf 139103053766813) (lf 3195205)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 15772459235) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 1597519) (lf 4630683653) (lf 4630683653)) (lf 58827831877675) (lf 123709085556937) (lf 2056403)) (node (lf 14026940553) (lf 106114751766697) (lf 123709622509769) (lf 141304291655872)) (node (lf 120407194837147) (lf 1126004372998078634) (lf 9298167940976408625308) (lf 3211615)) (node (lf 123705863905425) (lf 125908377182341) (lf 1108012517094375590) (lf 12483625018))) (node (node (node (lf 92918464454789) (lf 16913072252) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 14430134419) (lf 8523833435)) (node (lf 945853788618670227) (lf 12550840499) (lf 6107586587) (lf 3162383)) (node (lf 88521223397517) (lf 11658900734477227884572) (lf 140202833862815) (lf 12483354682)) (node (lf 12013854883) (lf 7969930299079227113608) (lf 15772442795) (lf 13087637548))) (node (node (node (lf 112711552966797) (lf 117661971955796) (lf 112711552966797) (lf 112711552966797)) (lf 130304007577741) (lf 120960776315076) (lf 68727664902204)) (node (lf 1677910035) (lf 12349513906) (lf 53332555767885) (lf 3211559)) (node (lf 6375858207) (lf 140200551866527) (lf 436899747296051232) (lf 98966247473176)) (node (lf 125905692598437) (lf 1794243) (lf 1135037413930598572) (lf 13893009460)))) (node (node (node (node (lf 1204359) (lf 1597632) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 1695823) (lf 909361)) (node (node (lf 1140957193) (lf 139654889193596) (lf 1140957193) (lf 1140957193)) (lf 11745452199) (lf 5973401685) (lf 9445881521099734106334)) (node (lf 972865490711134344) (lf 4501284810151336230954) (lf 139103322218701) (lf 3227975)) (node (lf 106113677910173) (lf 1859779) (lf 15772442787) (lf 13423050780))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 129204361732267) (lf 941365585509941392) (lf 1728691)) (node (lf 7674638256168252833928) (lf 797232803100295312) (lf 123709622493337) (lf 3195139)) (node (lf 102815008776339) (lf 9224227823600260169882) (lf 69825498701911) (lf 3228003)) (node (lf 8265006124671624773776) (lf 1630279) (lf 7449976939) (lf 1376335))) (node (node (node (lf 92919001391241) (lf 14362001487) (lf 92919001391241) (lf 92919001391241)) (lf 59927477723173) (lf 51132995624981) (lf 16980599019)) (node (lf 46732801122323) (lf 12550824083) (lf 14832853147) (lf 3178773)) (node (lf 120957017759898) (lf 8523341883) (lf 140202699579551) (lf 1105999)) (node (lf 1351717) (lf 972891882211803272) (lf 68726792478765) (lf 116559775957036))) (node (node (node (lf 385041) (lf 138552693194836) (lf 385041) (lf 385041)) (lf 8707655931444491223180) (lf 423386749323591702) (lf 139105067180253)) (node (lf 5838725143) (lf 4228276247) (lf 53332555702301) (lf 3244331)) (node (lf 10671579287) (lf 106115691389105) (lf 123709890961617) (lf 13423018008)) (node (lf 99517413499013) (lf 5436448837) (lf 1135037413527748780) (lf 15302295604)))) (node (node (node (node (lf 1597603) (lf 14228652116) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 909391) (lf 811091)) (node (lf 5435957257) (lf 16040452263) (lf 5973401625) (lf 9445881518900173848766)) (node (lf 972878685320454280) (lf 4501284809600976371738) (lf 121510330736797) (lf 3195211)) (node (lf 123708011454623) (lf 117111747322053) (lf 1062975421309026468) (lf 117658213859356))) (node (node (node (lf 882795696314450053) (lf 17047249022) (lf 882795696314450053) (lf 882795696314450053)) (lf 102816082649251) (lf 6107603027) (lf 16577781975)) (node (lf 5570207763) (lf 3959857203) (lf 1008925627905638552) (lf 3285391)) (node (lf 981871590655615122) (lf 33539064438813) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 2885984291) (lf 8486430125394151096454) (lf 7449960491) (lf 15033761888))) (node (node (node (lf 7379382255801213173892) (lf 1867855) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3984766962290204639244) (lf 396363501956268052) (lf 17114816731)) (node (lf 46730922074117) (lf 33538661720085) (lf 16846119067) (lf 3227927)) (node (lf 2214846491) (lf 8523341855) (lf 9371954918370892693662) (lf 15033491552)) (node (lf 95119098552483) (lf 876635) (lf 139104127639781) (lf 15436447788))) (node (node (node (lf 1216014783430770704) (lf 15436791894) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1433647) (lf 122610110881943) (lf 140754468946140)) (node (lf 118208171548823) (lf 3355754518) (lf 68725718491165) (lf 3195197)) (node (lf 14966579351) (lf 141300197695665) (lf 8302034753247350751392) (lf 117657945423896)) (node (lf 6641602578041397330052) (lf 6241755149) (lf 69826438324271) (lf 12886425658)))) (node (node (node (node (lf 2483101701) (lf 1884352) (lf 2483101701) (lf 2483101701)) (lf 828759099802173576) (lf 1958095) (lf 2023651)) (node (lf 10805715085) (lf 1369121227842879504) (lf 6510288921) (lf 141304358772929)) (node (lf 10404369013426501156891) (lf 138001528610971) (lf 8265136760400524181660) (lf 3342667)) (node (lf 106113677893777) (lf 117111478853765) (lf 131407143297191) (lf 138548935098396))) (node (node (node (lf 1630343) (lf 14362935382) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 14430150867) (lf 8389615723)) (node (lf 12013723795) (lf 417827) (lf 6376104027) (lf 3178761)) (node (lf 33537319477269) (lf 68723570810925) (lf 140202833862875) (lf 10470088732)) (node (lf 3615787041520735256611) (lf 114912455614601) (lf 15906726115) (lf 17047027838))) (node (node (node (lf 95117487743109) (lf 16912449615) (lf 95117487743109) (lf 95117487743109)) (lf 95119232770189) (lf 990910679573217476) (lf 2072701)) (node (lf 46732801122309) (lf 270245118056103956) (lf 68725987057755) (lf 3178785)) (node (lf 2080595991) (lf 140200686117051) (lf 53332689952801) (lf 17046757502)) (node (lf 125905692565667) (lf 1794253) (lf 139104127590573) (lf 12886376500))) (node (node (node (lf 1695889) (lf 15436873824) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 135804653068439) (lf 69827243663423)) (node (lf 963857191810515078) (lf 101716973658265) (lf 139103322218715) (lf 3277119)) (node (lf 18144022470681) (lf 1153027620231119024) (lf 9445746396616225063072) (lf 138548666662936)) (node (lf 3154436131) (lf 14027432077) (lf 140203773452463) (lf 13893058618))))))
set_option maxRecDepth 524288 in
private def p2354729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9aa523c231039929160eb81e514870064094814e9483260c16d4a3f887614ac2364a3d8c7a1a1251dc0610332055251cc7390d560012384c7370e1128de0758106946b015410f46c18e6e1b02519c487091211142aa4a31881201a2517c0dd1407280c16d4a2d8c8628ae278866894530bec1764a278e3e0f62512c2c705d5288e15a82f69443128c4b44a1f887e128c2304a1d8a06136250dc33512792866231862f05d5285e31585aa942b0ba43178462942703640854a1182160b7402081cf042d283e02a83ca941b13a422a4a0b876626942d0858b07d928263098454940f0ad44dd48ad81d2039c45648b7866a22da502c2dd1407186422a4a018cb619741f649ff81d60bd24fec19f12511bd615582a301150a7e14f86f500ed25660c18566914f1934432864f106e225443888a712b2189c4fc49fb86660b6a364c6c900ed27e61d1846493ef0c0441149f58c4e119248bc64d10ca193c41b889510e2229c4ac8627122e27ce2018464912b193444a882293e305cc09c49ef8bba275a44ac64d112a1efc31489ed85f60b9a4f5c4eb08a927a621a8454926f07ac49b49e383e20baa4edc62905d51c6638c83d8939f157408249058722116244ac64d0fea20dc43289590ca62034327862513b622544f18823139e27a40e78905111127a615b82d905ba0cc406c87db0f02019c4f3c19b02a927961538274939f193441b8865139e25624f1c64d109127860e782dc93bf019c0aa49dd81b2115a4edc64d0fea194c40682b70f420ccc4ecc0dd05b5275e1cc859293ab036416e49d3833619ec4e8c40b02a9273e2ee8888939b178c33d49cb86620b6a38dc7230d6f0f6435b871a9393019c13a49c7851e071412249c5874216624e1c23504e5267e2c2899e9383269c0f6821d0b2a1664201802f075126fe2c286370766169a4dec63d12c526ae28189aa93770cfc16c49b9899e04da4dbc2c705c926d632c86230c660c9c194823502e6180c34a46ff8d9a1cd437f49b383da08724d8c00501c21aac39c86ce935f07cc0ef8018935b0e8c22f49ab888211924d4c5851269269e0f683a70b31268e32685850bf2175c2d186910b921654102820706be079c11e49418f321e744a089a30f2d269629e84450901268e31b83b3091a1e4c3c6873f0f361e0c2c285a7040a081c4d18795093a1d8402a83cd079610ac1d0808b003215142238480934710fc464839d08be15ac1e249418f3a1e3439f8497091e1d843ca879b0f0616141ce894103da16624d0c1cf05b1267e0ed8594933b161c2c9499b80960e7c1e5499981520a340454715872a1c5439c87048d5b1ab438a83d8932f18f433349958b7a181414c8293064d264e0b984d30aa9264621a846e931f097c116815503320634045498d85b6186422b498b8c920c3a4c4c6150d09261e1a782f4927306a449c4985896606724c1c6150cd125be116896e9303136c232497f854a0df414a821e92fb0e742c9497b8c4a19e2472c69d11c925e61d9848a8e2f1c5c1ec49778a8e1a4a4bac12502f525ce1b28367011525c632986590d4525be092808a92db13a422c496b84620cb24b4c51912cf10fc230419d833a043a35ec6bd0e3d0b7e19982de92530d6c4944965920e21ba4b1c52f0d092536194832d02d625324b0c2a10115257e258810e92bb18ac230495b8336067440d49598c9e19441f649578d3a0e044aac36106c6022a4a9c21f038208824a8c4e90acd253e16782cd00312536148808a929716142c9494983ba0baa4a3c5df0b29251626c83ec92870ecc31b8486928312c41ce892303b6006449fc44308c524f632186689277187419449398d420e1a49bc2fb05c924d61ce85989267075c1508203043524c600c892f87120e2c1e5492d856a0b72495c26b04da102c034492986ba022a493c28b02d6022a492c41908360f32491c39d12261662490c2a50115247e0ec82e4923b0d7c194491b85920b9248cc44108c10eb61e683cb07f20eb248bc6750cf6193c45349158352043a489c62b08c5244621a8456921f1b5436cc73b0db1243615381e305f6085a485c5df0ce924260f3821a920f13ac24c8458920b0e642cd490383c61f52480c2ff06021f7a415c82b003123fe3a9884d011523f621a848f08ad23ee22180c691f31fe43a380188d371a6c40d48f7903a06a443e48f5896606a408a48f38962044a478c2fd05fe1ea2477c173026d23b61a7868491d701dc1ec86c90e761c5a22dc62b08b61662474c50d08c1239e28c867691cb193433a48e3887e121a470c2cb05cd237e08c831091bb194c31848db8b0a168a46cc16f017a03e246bc52f0ac52356294868091a710fc24248d18a3219e2467c17109b12336288850107d9232e24b883e919310fc24048c78b96199a462c44308c1230e27a86688d7f01dc02186c70e721afa460c4db0cc922fe0308274917b0bfc17648bb838a082a45cc39108ad22de15b82da916b09d413881c3048922ce17d837e9163112431848af8012004c0fc48ad800a01dc357873b0d9122ae00286b38d661ac2454c2b505b5229e281851507d9229603d807d06d1228e00283d90d621cdc38c48a187d6149244fc6430ccd1bd636387390de9227618d8270913706840c8808a9133068c1c1489787d2006244ac5070a360fb2449c46f0c320bd2448c39d08bd) (q (ReplayFast.packedGroup 6 0x298e24e8a1b0ed1248615a82f5143603943b480d913fe11544018433128620222b7c2b509b6129c2b883830692286c3b489ff10050f1620c841b0ee6127406c845508b210d41c88851094e0f12244c501034612242b78929113215cc53588cd046a196c19283270296253c0f2826a891310ac244456f834614042b78571070624a4244c053152d0efe1df865f089a29cc24489210f4526d62fc869092431f343a184b309b60a94156830100aa022c47a892101ee15cc3e88a63079d122632f844d14e60ad43d1830100aa23d4072837d06920bd21dfc3bf09120a9c15a89850f0512261df82a70f622a941df82a705460aac244865f089a29cc0808a6d159125de34f8659136a25da536c13b15191226259865f089a29cc1b9836f09122aec450c41d083215f2244c03b007223d21dfc3bf0912197c2268a7306fa0e0c180869f11420ad4536863d0ab6136c3348341128129b63d0898586822762450c65f089a261445084db152629b2244c10102762a3c5468488951f197c2268a73077e2af2531c3911509122632f844d14e60efc44c857306fa0c045314483890618842444a638f6212cc53584b3119a08d432d8325064e052c4a7826b005a00d41e743bf8966197c2268a7314c60efc547803b0072043a547c65f089a261445089551252136c50d8a8f101a0d0452a43bf820204ec1df46e383aa1b9c39d86e2877f2a341df498587b60f8c29243bf89b6286c32f844d14c60d242598a73156625544948a99101a14a415a82f305ea18f434181fd01ca17c44c2811110120dc440385850afa0efc2d24ab38692107420c857d056a0bd41b880e50221298e2598a730856014454b84c90afa0dc408b497194ca15ac26d8971154e298c3e5876501b224b422a84590c2610dc01486650b9a1c562e8871507b12ab606c845494c7197c2268a9d0a4226f45318ab5031e2ab415382a30e82022a556c9bd14c62ab45598740955b26f45564ab5937a298c26d8a1b0cbe11342908a9d156a0a9c151874115892ad64de8a6305a60df41838aad156700e401e89090eb1298e32f844d0a420b4c0cf82ab00c22acc55a49bd954e197c2268a9d09b60d2445a8a6312520d7c3a787570e7a1d7c15a82f305ea03644de4a638692286c3a38769100a1ff44aa80d9056a0bcc17a880d137b281422c863d0d0600a40da86650c1617d44a88187115922d632f844d0a4201f40cf82ab00c20534267851d07c2101c44e88b492e3197c2268a9d0a4229942b584db14e6298c3a187d3056a286c3e189bd157e2b1c3d182a5060201540458381024a1a8c4b883250652188c166810d149a05dc34c4ac7855a1e8a55fc4db14ca1f4c15a8a1b0f8626f432f844d14e60df455bc3010f4526f61a489bd05e61f440fe87d7137e1f52531c65f089a15ac5398a63156e2afc15382a3158d2b26561808a958f1d0426d8a1b0cbe113454e8521158b022c3d38ac3824a2b06192825b02992afe2b5865f089a298c539837d06021d0455f46ff86b21bfc03b46cd8e6a1b3255fc65f089a15ac5318ab714e62a8c55ec37d06022a9626d8aa495730fec2184a638cbe11345398ab715720a9c1b78abd0076298a55ec65f089a2a7455dc4db12522a9255ccab7157200e455b865f089a29cc54e84db157200ec3ab810f09561d5450d874706be1d7c2978a989573197c2268a73153a136c49489550d460e1c1808aa4956f197c226852114e60aac0288061156b02bc1fd851d099e0532559c19f00a62ac6183837c955f073c5024aad8cbe113455384db14360cac3b480d9125a115422c81cf0c260e443328aab8b961674403432b8a422a745518149031e022c1168325865618a41924aa98b961992553c499093a1de24dec34906be26f43ed4aa394b6148454f8aa3080e1472552ca1b0f4d2a8e54e8a5b0a422a7c28e8409029a2a864b78270953f133c266814d00c6253a266c4cd099e0ca254ec3db07c6147254dc805101a14bc4014a99869228f43af892910192a5e057840900c2149254ac0d90ec12a4e1a08a2e95230d7c1c14a8f8ff223343c44a8d807600e439f89850e792a2e18083869513025435f4a8781ca0bda2b5c56b0f512a1621a848f08a52a0e32d894f064d2a0632d83ec94ff0e442ce4a7d80c6052c4a7832c94f7184c3324a7581ea12122b5ca7509b615ac3b580d9125a115422c81cf0c260e4440e866514f3172c2ce456b94ea207c02a8a650f8a1d2440a880f09b6113432f856b103210d42298391103a29de0f38a0b8b0a16622cbc1e70b0a165a2b5c56b141529d63a48815101e1264247849d103620643b580550ad6207a539c19b03521482538c0e50219299e0ba808a941712ac31b83b314e214744d2c4cb099212022b5c4b30c6e0ecc4d28a71079a282c1f6856b085617ec533848894e310041fd83c491ab18dc1d985850b4212242f888d492430e041c38175124129be313868e94db1eac466878294d70e241c583c494d30ab44904a6781ee022a532c4db14b11a5e02780ae8d2b1a5c30e869491430f844504a6380720432530c66914bf184c2294a5d886a11c252dc3dd07ce147252cc33f14ad149e10385ff0b45148629383df0a4126ce02689b294af174c3354a558c7a19a2529c7470115294607285290909293e21a89dc949b171411f4a4b83da1652524c1d70462) (ReplayFast.packedGroup 6 0x22d2054c0a9124d084e109810c916b13a4334489b94fa1daa379c6f30e3f1c7c0aa46db80c20552355c00503aa1aac39c86e08b6313cc2718335056e0b6c06f80cf089e0cd432182b70c36199c16c81b90b62228a358c4f512e1097612e89bd0f150c7615a834105b5097640982d302761ac4182825d0b721fda12ec76b0e922054407832b063a22d436d8155101e20543a486db01b2127449681cf04ba09cc116889b103613a422c83910b3a207212ec815101e0974192812d140220724a2c2a9011522d63b580d9093a1d2440a880f065624b40e786f30b961c7c1358155045a226c40d872989d229ec506471f80ce2a0a379c26d139209d4118823500c600641f6894f02521974194431d8e922054407832b063a0a2c45a808b00c202a40aa431d86921dac18e817d01b2127415a82f303fa28443d4431d8ed60d2406c849d056a1d2440a8813101e0cac4ff82f305ea24b407481cf155e019c0308973104618f43418a3d0a520c7427486e8863b199422a85cb086609b418d831d046a2512374c283036a138c29b86bd8e521cdc37482008d6304ec35e86b10fee204c2dcc3350c860ad416d8a1b089e16e430d46b1901e20543a4896f0db61ac4054818d01160a843d446db80ce096c0318a808d630cac0aa45b9916e033c06f82b5066a0b640dc80050d621cdc36d86bb0e061c7c32184e309e61bcc1ec834d0b72047418a496f92de2a843fb4ab581ca07f417b4aa1866a190c15a8a1b05b6037c067844f0c36199c16c81b90b9a1cce00285830d761c0c3994451916e114450d496f8e922054407896f03320634045822d064a051c094826b135e2072532c231064d263e5328a3b131e019c031825f1501263e550815092df1d2440a880f06562ad44c7896e956b0cac51d496f92de019c532896f1507018c1318a81929e0c94193812d150125be0a8896f04d5299613a806114c9263e0a78155131e04b4033806315060fb2559c65b064d299613a826d1392018c1168231046a253c045801907da04940798449018d1af635e834902760cac53287f71557286c27186f2954b13a450d4a6585161d2440a880f116a2aaa500c5e10bb20fb245ac16b02e20544033825b00c6253c500832c8de70cd432182b505ea0c3c18888b705b206dc05c815f01be1ace08e80050d661b6a35ec6bd0de6299235ec3491026091c27184f30de61fdc15a86bc8de71bcc3a488150656197c51d89730d491af635e82f28de71ea419586f3116a156c5528a64916b1bcc1a48749102a206c24c8a1b0fee22d40be81990ace25cc411863d0d06182c33248b586920ad440d82f303fa1bcc50d87f70e922054407832b089a2914557806100c625cc411863d147a14bc33288190b96207c40e89bf11692abe0a8831b04d51bce1a482b51026091c19584e909c613cc17986bd154a1fda35ec643066a0c3c16c8667036e09ec2d9822907b21af43794aa592b6206c1a48749102a2a942948179147a208c1b28aab9476022a552c5790af612cc51d815500ce10ba551c48f093a1dda54ec407081209c2539c49d14e5294e3ff8a529533015408b4a978cb608d41934a8d8c7a199253ec0d905b529ce06c8a0494cb286c3fb4a5b809204324dec341077f0374454432b877e299419587c88ad7196c2de85c30ad61a42490c1c70c6123361a083350f1115ae311832689130d7c34a432b89b612241df832b0ad6233415a8a8d15261e3a466c4db119a1dbc3fd80d9066a2902466c4db10761dbc3a68825093a036449088cd046a196c53e8aaf04d525c606e8a40891315ac19583bf09b6122450d87fa89130ad432f844d14e612244c2878e89131d3441d897105460aac244497190762094466874d12e217644214971919a08d432d8a7d04e10cae1df8a6506561f2238ac37d070e0d7c351432b877e136c50d832b0ff51b7e2c4859a878b0f1403b432b877e15ac32f844d153a148419586df137a1d3415582a30116063c56446df8e9a197c2268a7305560a8c2908a9d0dbe2b22195c3bf12e215ac32f844d153a1c5425d832b007600fc04087570e7a03645068433086a1d542418487099218d42aa432b8cbe11342908a5b05a61b7c195819f00c20df454f814d060e14740948a49080e27240f280188e2b15ac1df871492e3126442047158e9a1c5245ac9c90752167238ac65f089a14845398a5b0dbe2a8c54f80610a3a05341fd8129152e01142038019046209c236fc65f089a2a7445a89288ad70efc408418980ee06241e2c6c70e721b7a1dfca6509b615ac4b883bf078a1f2c3e387cd0eca127406c8a6d119a16b4502845508b2184c21b80290e2a19921e2c4db078a29b4547c2b5151b12744c2876094db2a4c3b080d9140a115422c81cf0c260e4433285cb14c716743cd43c5878a0a9c3a082a70f622a94490c2ab0546068c244c08b12522b0a1e2c4db078a1d2c3a8873d119a127406c8a41066a1d1c502823508aa073c136861315510f160d184db05a60f14183838706fa1a7c2b887b10912248244cc07d00f60db2244c1a309b624a40308489093a1e043b6863d119a08d42b7caa904e1122626d814d0636227413585cb039e1994502863d01b21e021e2c1a309b6113432f83c5091215bc49088990d3e298c535ca1b0ed2203406c863d140a116433281cf07222aaa490c3491242))) (q (q (ReplayFast.packedGroup 6 0x284e32e882b0651270e32c8326923b196448e497785460aac41b493b8c4624ea45dc2cf11f520de494808b024a0c9241ac66b0cce139427b863f0e3120ce166832c9063189c231482f822e043425280fe905b18bc23245a9856a0bd22d2c5a50c3e16a2415c13307cd20a600a873e904f18bc166882587121192407c03300d11f1e40a8235001a20541188235002a1d4a3d5c08712ed00663ab80188f1b1d743e3476d8e7a1db23a9c7490f551d0e3a2878c8e7f1d4c415473b8eaa1cea39cc75b0e711cde39f87368e6b1d6439a47318ebe1cc2397c7410e5d1cb63a1872c8e4b1d3439247e18ca2270a1f6c75107d91c0e3a78702871700fc1c5468b85321a2a3a5c03d11750ee620d83b8876b106c1da43b788360eda38ec7510e390ec620983b087db1d2c1f64017802e0fb2006c00d07d9005600a83ec803320bc00c47c7906a00623b6c76d00311eae40780188f1b1f8400c473b905a006239cc83300311cde3c680188e6b20c400c4731906e0062397c7ab00311cb63e380188e4b209400c471d90520062381c82700310f9e1f3801887170e2c00c438d871a00621eec3dd00310e261c48018871f0e3c00c46bb8e061aea380c7030e011bf638186fc8ddb1c0c37646dd8e061b72369c7030da51b1638186c487b31cb41ec40058e5a0012388c72d0e211ad639a86b48d8f1cdc36346e58e6e1b9236bc7370dad1c3e39b870e8e2f1cec38b46af8e761aba383c73b0e0d1bde39d86f680ef1ce403b46cb8e721c922c1c7310b051b1e397858287b31c741ec40778d8e01da35cc6cb00ed001635c80048d6b1ad400246bb8d760012345c68b0b7a1812507c3e7153d25de1af8976938300344e049a38c66268a4cac48f13d124be20f8994875b24bc1d6498f8922263a500c49d1425274e28d89d28a4f18cc29349c3888228724cdc4b1133526662ed89c292930b244a44987857a261a29dc4150a7514de20a85368a73105429c499388322ae246cc41f13310ea61c483a880b300e402c40578072015a217c419085d10c620c8430885b106421640ff807603fa07cc03b01f103f601d80fc91770a3c45d4603883e180a104c03d0411082e01e820a8aab10742aa444b871a112a1d5c3890755180620f86008c0b107c3024607883e181a2acc41d0ab1154e20e85528aaf10742ab4551883a15421dcc38b07710ed61c583b4876f0e2c1db40fb807603ea38ac29314991ba620e89928b7300ec46c43e9883a1064564425d87d209742dc46db941219a2366c69f07091ac634f85430af116e646686b10f2216e43c4425d87d209744de879284bb1ba41f48a8f07d21ba412e87150b620fa43d086e90ec2036449681cf0d9a2a3422c85cb0722298a366c2b5158618f406c892d0b621e4427487990db60d543ce878f0f3628043cb84a70d99280607588fd020a041c0148a88935f18dc1d985a0931f10d44a7c0eb08dd1c562d88a910d3e1e642748a6c8dd30fa412e87150dd125061d98a0e8e2b126415a898512821e3a374c5b10f060ad4180837d069224a417a804f14e11b364df8ab511a9179636680768b6313d454944518872186a1f4c3e9056a1c543b9849d04ba0cac06c813b081e16e43ff892d08a2215420e84190af61a7c4328ac3039e20a436d834902aa018c2d88231148516c6414894f0ee6106c20e8325064e04a446c86250c4e187400c848b039a21440fe80eb05ed11460e78829141a184c55785cb04da09d4118806314850fa61f48aa107d216c438a825d06561794228825d07061a7c09d8ac5158e1c54195876901b224b40e7815500ce018403186e8926729fc22c47f98b0a165238fc20705351ba63fc87fb1012201c3748a01131e09b2374c769029e1fe409581270032022c4998205008226fc08380eb10051b6e06c863d056a0bcc17a8683147a27fc0da80e70506080437486e708b21cec01486af8d5e00122f2c6db0bc91bce19a88068bcb0d242ad813b0bca114624e84510ed117965628aab0c7a1a0c20b82b5158628f4179876901b227fc49686e914d50fa638a825d06560b4c38f837d060e0cac12e87150e3e197c379838f07120f741f4876d01b205540a7892d00c204940e7808b045a09b42cc85e48b631c5412e832b154e2b2c2d887f90ed2201406c896f141a073c3098aaf0b96272413a826d100e01844d745b1954a286c42985b08db71b6c4aa4acb85a61c7c1be8307154e1bcc417876d09d203640aa814f14e611540308125039e022c116861304da29162e58aae8de72914379471f8db624a238ac25d06561c5438f4ac98aee215238ac40f02761c542dc87fe8e2b106420e871512e315dc259883a8e2b197c38a83010f611c7e12e832b12e20df4180871f15412b1e1a78aaa935f018c4c7c14f135e263c0454ac590c616e44064aa195421e9a561c35705ea059451e49af824e048c1f68019135e2afe119826c931f08bc11583ed0256006238fc71f0f56263a38fc7ab0e3d2abe274866492e30974195834912e20adc3218335157925c64b88aaf0f4d2af646f814e9577190c19a8666955f28ec4aa897106920c0455d814f023205c41b6829104da079c557880695770554134814f02e20db414a8218955f0adc321833506212a0e0fe8a81856a0bca53dc65f0d4528462ad86a292e328ec494496f89d2126450249278c86) (ReplayFast.packedGroup 6 0x2c744038803153616143fc8bd917d217743388219043a02941bd8b4e8e8f1ffc3a38be50d421a74402880d163a1fec40388031536076c0f688f917d22f9c10f82a5055a0dec0458bcd0ed22fae079810c97cf01545f34be986022f9e3b48bcd81d62f34309846e97cb2e2c40346fb8df6079c40346fb8fee0a9c1238a4f10161ff410c821b060201043b482b517ca0bdc17a8109020e0a041a4817d02b603441c183470d421bec40281870bc92f96153821906021da40758b1d1005293e40388090ff61e9c3fb8bdd0f86079c4d48801054e16143fc8bd90b3217641c88a4f040e0814122826b17ca1f745e1893697cb1fdc3ff8747119a09740308be3831e022a527c1e7135220041538909043226fc02a82fb10061da452787dc97c3053c0a6840900d52f7e2c289bf16ba26ba5eec33f16fe1f725edc1eb05d92a2e0cd8a8a97b316641d087fa97af025c04a856497ab0ad45914bd38c2a27fa5e8c5f30c212f3e31f85cf0ccd2f36237847316be18641d785f105ee07f42d2880897970ad44ff4bc980fa015a29cc7270a712f1e075810902b627fa5e2c17701f12ec65d8866897870b2416588f8978318642384bbf8196035c3574bbd9506169a5ddc62108c52ee626f8bb78c8219a25dac6690cce0fd426f8718976705dc07f4bb189b611825d7c98314f92eb62e6863f0ccd2eae2fa85f311d52ea621a80d914192e9e00f810a83f7161c0fd4b95972a164a5d0c64517412e9621a846c974710fc22f4ba18c8e23aa5cfc58b0c612e76281846097370e7c2314adf884a2b7a5ccc0eb092a27fc30c846e972f0ebc2394b95806a0ea25c9c2b514f92e4632885030ced2b5e56b87c2971f067c5c6c2ad070d2e2e5c586770cf619445c34b8b8ffe141c28d8b8715aa2e263278674970f1ffc2eb85dd15a92e162c285a69707039429483b6970318bc2304b7f83d628a25bec4a308c52dee258846296f30bac31682cb0592166c1d3838896eb0a3c5ba4a65859a29925bbc2cf02520ca25bac1c5047d2dce324880a96e3078c4db4b6f820a29442b14b6d8c5e23a25b5c0bf01fd20c6418840115852da606889fa96cf18543414b65857e0b043574b6381d60be25b0c5fd0d212d7e297868095ef11b457b868096bb0a5c1044b5b862202e418783110b66047436e8a2696b3174c3334b5783ea1cb2488c491122127a624889e896ab126c212818712a12bc61a78af096a71124165863096a30ce452a4b4f80d605525a6c841076621ca45fc2ab117d2d2e21c8456963b201c4df87fa88a322ac2e6871882b305640b28562858b0b1422848c38c860cec4614b098e2e2c7458488ea969313a45464b4780c605525a2c3350fbd2d0e1a7831696830c54187816102392cfe21b84528bef17dc3414b3d8372186a38dc5f30d0513e638d84f89677057c1884b3989e62cde2e88664966b104420a856096670d3c17949058b96198c482859a9663215c4754b2f8f4e1ef459787b90cee19ec57d86510bba2c0a597c7bd0f521a7435087b70f5a1ee43dd87bf0c922bac3da834f12c52cb61a7868292f318dc4bc4b2b80c600da594c18302090d3607482bd069a0bd2593c5f10b912c964308017001a00543c64b2381a20b6a414c84d10512c8615b8a7c963f225433b4b1d86ae0d543644b1b82c6041225fc4bf08aa13ee1f984fa96330b2c1754b1786120bb234dc69b0d3a1a84441469b8d36208a1c7c38d071e18c2391c42309ce15821f9c45507e6115a27dc6b70e4613ea390c4bf00ee1794390872b0a6e10d447e845507e613ea373c6af0dcd2c560a08454962712fc29b4b11869e0c42575c63715d52c3e2ef8678897f10dc25f8454961b01dc36487050d5e10e422a845707e60e521e2c15b02ba1a120c5c3c5031514ce20b84150d010d4e324853306a52c2e3248351161317d4341497b92f6166a581c7b116052c1e2f885a2960b07bc1764b03801a005c00a872e96030d241be4aff886e137422a435386a61a1257ec1190a521362158c08500f60ac257dc64f0bae19e2414c00d10512b8640a8ae095f310d44f54ad3801a2b4a57bc3af0be2168257ac5dd0bae2b8e3f38ae293d7126c06989ea95e703043184af18c92258a577c1f513890b960f882e495db16842d382970c092bae1d98585137e168414b8605041216f40e0859495d313742738a268d731ae438783b095ab003456a4ae782e205e426c4a17942e122a05dc43901ce02ea56cc00d15b12b9621c845495c7005c00a800d0e852b8600b8015001a1d4a56bc7ff15ad2b6e164878c95af2b6c56b4adf884623aa56ec5b70de30014378822895b719dc33d864f0ca2178c0064ad9802a005c396490f8172047448780f095af19dc33d864f0ca2178c56ac017002a23e2569c017002a1cda414c01710512b462948562959f1cac29b4acd93fe263c1a485290d252b2e2cc859508060ea2564c6330bf21682563c16f017a03fa562c06104d52b0e3138460957307f417b80e51567043c10a8110955717e42c585c895430a9c180837c953f08c45598016952f0b3c54b801494ff29fc42a4a938eda125c39d4a8f8032127c3b64a898cba136253fc49310a1232e465876e94db127c3b743b78906121431b83b694d7161c3184a63859e0b341f34a4d85720aec4554a4393e62a741388a1d880a11924f9c40713e5)) (q (ReplayFast.packedGroup 6 0x21324fdc2b713f504fe09f8b14994b10fc2314ca38ca619e2650c1e103ea327e221838c838b07141044c9d89e2326e1a18a54993307c45124bf386822fca64bc2fb11c228a448f81e90e3930c60f18a2897ff07740f7871c914306a44504be98c4a0cb2599c0b305ed0dae33e836a958b068c2bd4489883a107c2444a438c662ffa50bc637142d25ae15e8b3292c31a840d185130af520ce34e86948c030bec48f42998532181a2b7cb8f125230c2134c56f04d10a6e43580d90ef509a641983e1002208c413482cd17d225dc4e18a9d0c02290c1188269002225dc13581c110662a7414d86fb02a920ce13482310022002c4b58017106604944b08ac4948f0cac40b456f8ade27f43d4456f859a08c41348011001625ac6458a4712ee326464b815509b615ba64cc9c30c7a222264bc011001625ac118897713fa09a4645894504e2172c52381a30df60d6c532863b10fa2abc3d94c95886a03ac2384c938cb619643024a5194a21a12648c28d0c09323e0868c8d81ca16a2523ca4717d30044005896b046209a4645881c948f0044005896b046209a4645897704e232344434a439252067c0aa49c18a2e0552134c011001625ac0338269138127f61028a46928b08c4008800b12d625144e0832500ce04944b08c910022002c4b58945138208c45328627148525860088a49055225824a2c269002227f45f48171191e25145244c9192ee1ea2647c2690022002c4b58231158b322c3dc49fd802202a456289fd0f51322e0ef858f04e52fa61188011001625ac0a888330a2e005a2c7c5d9191509a61188011001625ac166806700c2005c49489730b1e20cc32d817106d62fa414c82690b912b161188011001625ac16681d714922b1403380170b1e20cc5f48171011532362f185db002d322e2f0801699130e5c28b845e990f19d42038676990b053c0a9809f00d5320e16382e69903177c328867892d704b432e8a6312d531fe19c866693870d7c4e14c7d86b60c9263dc3a7105931e615b833f062a0b64125866698ef08ec4194c7580d6049c0a84c7383c20baa638c685050a1a02637c35b04720c9a419c65b106531b6116826a98d71974096832898d3067c02e815498cf136c5464a6785920b9a052c039070e0e0414580a514cd29d62238a7498cb13b43354c638bc2166a523c2cd0b1a075c5234b0783fa2c1a630c12d02a50cbe32d85c3065d317e0968a8898bb18ac2c94c5b8602013c08640bb819602ea099c00f0265316632c86550cae2b5262bc03d007e169260fc41b083e16922f7c4e914a9179e2f383e10bdd2c262998b088e43105439044bf882a12fa5d5c2b513a9105e20b8baa95bf104456f4a9f83da307a3c8c79111d527061668a9e8f5702143d549b3936627025eec33b14592ea619c8bdc8937126c5d44b69856e2da205dc2c10175209e167882693471a744d14abf8bb22afa099c65d0265275e2c289d698ab123c4c84aab8caa2aaa564c58b15912b663e68ad895ab1ffc56a4bed8cb62fb25e1c2c71785203e202880e877300fc1dc4abf83be2afa629c61d0c3e0a4414c85c898a305540a7806302521cc2602c865001a3012627c22d064d313630f8aca9897028c02c4c49846a0cb2623c39d08c531162ed8674988703ac24a8b289883172c3354c0590ca005c00a873088fb0fe4217440d8bb619ea02fc05f001200d4016825904c20ca4057840d029204da1e3c47d08ee0f1a509c35b065a070c11f413382660b3c009800907d6284c602832c987f026c04c8610987b187c2ca4c1f8742307c608859c97fb0ab45fe4c3b873a26724bdc3a70b3625ec2c385030a2a003245cc5d70ce916062c08617117216621dac03f076930e65fc8057043930de28d867a986b18bc2404c33855a011c1104c3186fe0e0415286fa985f163410285a2985b0e442cc4c2b8252054a614c63d0d0130361f08c0c984f01740a648bb825222ea612c46308c210041d54c2385960ba2610c1e50441307e02683a10791306e60d87f3183b0cc43ec4c1b866a0ce43e04c1983a222aa60bc5d3132d30560268c1383da0882608c3fd0861303e0ec81e90e61247e164891e981b0fac28f4c0b8e2a1a625f7c65317dd302626d8676980f0ecc1e54c05852208fa601c5c3047d3006165875297ff107c20e868e8923124440c4bfd80a608825fdc4b108cd2fe610c80a504392fde06e80d10ee92516145894497eb0d044104bf38c7a28aa5f8c58503da076c1c585a697df0b1c1944ad38f262b4a5f6c6530cba2c925f4c291052a07325f3c5df11c929be20d841d083e18d4537848a9237078448d4be585962f8e17e82e685a3005c1684bd9856a0b62168c015001a0fb4168838e979b03744ca4bb7941219925c5c4e10a5a158a5c3c1fd042d2906278834101a2290254dc63315352d3e2728bb692730c041538938963b0d044cb4a9b8bfe0d843484a4f89d628ba3a3c11702d2044a37dc19f17c5155e3d388090fee293c40586fb03fa081c10287470fba2a041a488070aae079c106820f0f860df419e8789031e067c52945578b0a16543fd85990bbe175c2ee8b8707421f0c32888f9067a11243c48b8b0a0e04ac350869d09b218144d7855700f6063c5a746fb8fee1bec3ee8747945207ac40346fb8fee293c40586fb0f860cf43c4874717ca1a8434e8805101a) (ReplayFast.packedGroup 6 0x540068017003125c619a82d883ef00340fb4961802a005c39c4957874e0e8c1f68955802a005c1c44951802a005c0068738929b1a7447349458b1218c220ec51708391c9600b8724927300ec01f8486925321a42898794924b220c28987a091e7141c41448a183820822432c51515c121861d3873690bb0b3c00c4859978a12022b7c8950cda2b0c43843e9887e0fa203fc07f0add09a603f8268814b01fc052485580fe29a22c7c07f0b1d214603f8c8a909b01fc4a2483b80fe25ea168c07f05a11bee03f86fa801b01fc006401580fe005241bc07f152d1bd603f86f4906701fc4bb481580fe20da00bc07f002d02a603f80a88fff01fc4b947e780fe25523e6c07f14651ec603f894c8f2701fc4ab477380fe24a2045c07f01150e6e026839b180d1d463ed85bb867e223a25bc14d02aa133c09c448980ce2a740aa441f90420cfc3e2441d874a119a20dcbf50f1510665f8821887e3161457d8aec87d3128c44843e5888a317a1f1c39d08cd0f6e2b183f10ac9082e437879f0a2e141459241038a32140c28a8ad280ff01fc40a40878be616ea03fc08710ca01fc430864d0d3a290c42e4087820619f41058851010e1f9c1a485a9150203940fe84b681130cf445440878f62022404382fb19060db2105c07f10c2021c081867d01120db420e8419041625843c986a106920f8c3b980eb0b520f6c20d87e687c701fc430841d083225843c986a107d222844a887e7095e136c3a8420b88d2040c1a4885514fe258c297861310ba11bc075877307d21f9c20f8a808207082c31183e302061dcc1f2885108361f9c31c80eb056a0bdc20fc1fd183d106e4f687b087cb325c105410387c6040c43243e380fe218420e841f1065040e10583e30ffe040c0fe848887c7187431183e5064e0ca41f18b7509110f8e3d8830100fe21841f18087154224e40be819b10aa1e4c09b80bd0836214453f852f0ac620ec275805511e5106e20d841d090612ac41d43db80fe0f6c5f68861058e19dc3f384db0a161d465e6884c8c171aec38944b7942e2172105c20b0913106c20f85a510b9103e0cd8aa087d30fa43d8420b83fa082c08187fe862707a4176420b84161d2c4928858841701fc1ed8bed0836022420f83270c5a0b342d0820a820701fc43082bd162a0bca03fc07f102a1ec40818643081e182c3b986690cce066c26d88590b96174c3e682a703ce2a84136814f0692088c08c83128207040c432881518b218cc42e407f891221540818865102a1ec43c9807f17ba1dcc3ff8c591482188c3f382fb136e23845ff89c2881f122442a84b7109a20543d88751081e02241f2830b0c86182c5d686690cce13b426f88590b96174c51387cd054e079c1368b79048a1f9c0d988b70d47032406a86ba8c1720543d88335187901fe2448855096e21340818865102a197c3d883e300fe0f6c3c9852309e22f743ff8c590c42329c3f3834117b219ac0e785cb0ba611943e6880f13c9122625b884d0206219440a869f09121dcc25788a08913040c432881509121ffc15e841d083e1a541a489ff05ea21440728a6e896f040c432881512e212dc0818865102a1ec4043861d0c6a214421a848f0d461ffc244835f0d3e2154506860b0ee60c044f5879301ba329c3f349eb83362ddc07f81108c17040c432863510a210d440a86a30ffe122434f885506be18744f5849b0f261f9c5bb8cac896f11340818865102a182c35187ff18b2122431a869f096d25c63518c58924b106c20f8cbe8d47190c40a87b111861e4c35186651436174c3f38c310f991c760f182ec8d47040c43288150832107426d84e910aa1a7c562460b90b2182c40a87b106021a8c5ed87e68d472154274810310ca205450d8c590c3e18d44288cb5185a2a12305c10310ca205434f8cb912a20cac3f34103902a197c20c841d0cfa182c3518103035224943f3871d109a0cac4b84925902a1ec408183e986022f6c42c410390b220543d88cbd0e3a21340818851086a20ec3b9849d0836106406c89dd07220f240208a368207106c41d87730e3a213424e867d0cbe182c3518815083a129c241892501ca01041f4817d0346040c0698792997f16142d043e9909a216433e865f0c161a8c2ad88150f620fa41958cbd96fe1f9a65dc2a704b932e640a8b7f0f61182e40a87b10c1630f265bc5d31519254620c841d035215ea305c2b5196e0cac4c2879312a2182c3b94951996e18f440a87b1083210740cd857b10aa2abc2e987cd054e2a2a305c63d196e26143c98cb9102a1ec43a8849d14fa0cfc3e682a704ba0dfc0be81a3069221543418aaf0c16254265cc63d102a1ec43a883010ee6127406c82b505b6261419f87930f9a2ce4153825d02fa068c082885501d22abc5aa8aff0b9a2c2265bc71d1099325e31b885c987b325c3f3471d90ba216431e88150f62106c20f85850b42269c60f86230c3a07f4102871d196a30f42e58667126e1f9c1a0833515021e4c3ff834916ed32d63d881cf03d6079c3f38a070f992ebe2748bae996717443354cb180c6054a657c4f5151931661f283e307b62b5420e841f18b20d7c34c4cad858e18741758bff064d32ae13e86f097ff02241f281c317fe08fa654c371136d284e5098328942f106c20e841f142d329e1638be2962b107420f8349069e20cc43248f391e6)))) (q (q (q (ReplayFast.packedGroup 6 0x19545cf4d5f8886110409c4d5d894a32926adc1650b513566075887898c314146304d578bb233da68cc1e707892fe65fc8d190431293628b850512e5010e52682db0192350a00fc01f008535560b5836896cf2d9c33c49d193a219e26a9cc870cea16f46a846038b8a0a4c3014d5187da354221bc43708a9354600a838e9a9b1e7c2888880963709f4011415b82b62c6a66dcbbf16cb2d9466d861a91d7213c47548ef89a623ba128c1c30e29016e2798d4c80470954128802300b5353e2e28b749a9b17543354cdb837a0bda1c9c0d7072532ce2798cb28a67190466d42c38a6618f442f4225858608944c542038406073269dc65b1a75312632d8c48985730ac0338ce88e431a0c34282830e4134162028d04972b2e542ca4d4b88720baa6a4cd431a8f037c6a2c1d305c1350e4558a4d03a226ea59fc4e3167d350600780070ed9235e24a88d69a7f14bc5cc4d3d819202e40824cf38066055246eccf311b934ee2e1832c9a730af44ff48dd91ba34de167838a9a6b17542e78a2694d7196c5354d338cba255a5e0c0eb1781337626184f88f8f19243e3898697832f044ff444b8756055217cc0eb0896337417c4d318ca62c3a697c035071134b6313865b0cba255c22f4d2b8cba005a694c61905b1349e28b850519d1309602a80491849341e0f48d069a4b04a439c4b6789b627a20f1c1e31449112e5b389fe818b0314225438f801a005c1c74cc7998e1f0a691c1dd05d90e4e1c98458998f20244a3880680bf0f7c02f4c798c8631e24a6c64d129915be326856e80bf01ec02f44fb8c7a13ea628c26918a1031e0038cc6808f0b3c0634037808e00da4a0c4ab128134862588b9a99c3194c1944c818a0e320262dc1a518b528de2ad8ce0922f142c51b456f8ade245a4dac63313692c563198b149a3f0bf417643ab880a0eaa0e2c28f0389251e2c2894699eb33d468087d49a3b1e6c58787849a37033c15dc2bb05b53466150808a8e3b0bfc38e44fb8c8a191c30984fa9a2f17842ec8ae29a2b177456c4725802a003439249cd8a1e2732689c51319fd344602280ae9a1f07bc5124d0b8252342c0a74d0d8cba2dda685c5010a2233a6674865b0029012e02581169a13013c08b4d0783b21e3230fc61f0b91336e2718668898f1e0c0f48736887307ac66d4121898e10e409041dd83ba078c0ec81e90e5907763d181ef03ba1cba583c96b160e1a0a682c0330751340628d8d0089f713ec5044d0385961cb256bc6770ca62b5a1f2c50707c934062ee867899ff194c33b4cfd97ae042267dc5db046a09b267cc4e70846159a67bc5870b2933be28d8ce38bc619e2296c6470a5a1a12670c49f154e1dd2664c6270cba196c6704ca183ea0bb2607c8e1181e0bb250cc39d143232842314cb194ba1c341d84c898c5a0ba2534c1d7040a086a1e2c58714d10c4e17f831284e718f4409810119c609cc297849317e60f1426d8cb108cd09ce671881919120d3c3fb88210c7a2fcc139878a99130ad44108819087e32243a48cee991332242314b9d88822e72658c81119130e7440e4b83825a141c658491f91c233241764313923e238418987529697033c5a54a51854231b2426ca510b511f1e5c1868484e710fc410846108c62ec426d85170a0a107c33287c7109a172c139484d991221343a9427380c600d4139441d909a18bc313844108860e34193841d046a0032675c32719d60cb267acad915f61f52679c58d19e30b3446e4cef85ea2e0c51e459d87421672676c435087203c2572c0cf15c933ae0b8813691630b3c4584ce9859e04a4624801499cf01ec03543ad875a00d41e54ce583c207d439c4b2b80962caa61ac623186928de2818a3699c712c44084ce192ae11921d5c0330755322616780f51911182e30583b0997f04b465f41c18b4e16840e08b5c99bf0b1c46e409d8bbe325a04cc099013933762f881fd0b49031e0948b770c4e031a66dc1f503c21cba644c44719112cae1d081f31655336602a839d0795335e01c811299ab161c2e44cd3886611b2432c50310c9334611181cc999f058c237444b89aa112a661c1251985027604e8564999b10f40598470999707640f48018999307640f4873e998f0124663810d031a022a412c38d1049331e0278199021931c62838972878b31c42b18561078a026c0c44cc589d62f32661c18d0299330628d8c04997f141c0a74cbd896e05c40a64cb98a5e3152388c7110dd51ae620986b8996b018c39f4cad8a3601940aa4c978ca619d2648c5a70b4a162c6484b5b8882317a59dcb3b16b5322e01680350791322609480c697b7003400b8bda98b301140cc810e987b0e9c23149b58caa26d2616c0a5022d307e32c8b76980f0e9c5ffc1f30b352fd60d281930115251e0f3894692d312944b44bed873216625edc0150ed92f16088811701ee013c0454aab801a005400b8734941f08d4555405d941e317a01bc1ed00ba00da5bcc045022d1ac625081a30a1a1ac25a2c49d10792c562fc858b0b552a5e1698a96958b21e419a8802953b21bc19a8800952f20845a287f694ff003c00380110ea529be19e82da94d3175c2cd4a4388c20eec2324a378a2a25ca519c44d0206082a50bc585073a25f44d585d70bba25da506c9570b3127ae21f84a319112796223863092f71a746434977801a005400b873a92e7) (ReplayFast.packedGroup 6 0x222c1a0833f0f3a1f5c62784071a6221b42828da992a217644424d3180860fbc3f8832b1115313e021881f07de36a43f8409d80860fbc3f88c4f013a207c6988da991160d0419a833f06561e7440487d71a4e21b2698c043103e136c1f787f10d9621b453981cf1b52146c204879d067a1f5c692c275054e1eea365c5151b51027602184070d96254462783ef0fe20274445834106561e74282886c813b010c20386cb12a20fbc3f88c4f0a0e1e7419e83330fae027440446cb8086136c40f86cb1116175c4424c4f9a4a313c4454d2580860fbc3f888a918c70fbc3f880d101b221b428c879c813b02744424c4f903e28ee1f787f1175e21b402184db14821e7450d866b1012172c2e98d270fad0306134875b0181274e4e98db8945b0fbc3f8875b06820cd419f879d10121f5c0cd8a3b029e1dcc09286f506f9010e02188849457066c1808a0980aa12ac08b49fb83ca29422c1c64d1b79010e1f787f11a62222c021879d0682160c51688088b070fbc3f88d311116010c3ce8341103e27ec436875b1992160c23283a70746209c5158d8d0c7a01dc3eb888d1386247453282351411160e3ce862b0c5e11042218d8d0fae33ac11882350e7225444ab81f318c5010e40f8d31111627ec43683ef0fe2216c422839d17f620b4232877d0866189c2c18809189e1f5c19f85d3008631d46b74c4f8eb634940cf86fb0ee6313a2c1c2b714360cd4321897109da137c5d6861b07b206e42c14d3193f621b44fc8afb0cf217744a889ab073a21124fcc62713f2025a60acda5025a32124facafb19022c3c4ab89f493f71eec4fd879d09320fbc3f8875b1b8e1df406c881f1b9637044048c15111613a45db833f0b961f5c1538dab197530566e08809103e27ec3ce8afb1a62194c6808cff12a232fc096837b06f2321460a88449b830fbc3f88dc70efa03644fd879d125a073c6e5881f066237043eb888b054e2bec2ef8c81139225426e5cdc70efa0fbc5c987f09b8f371c40f498d81be263401482e09b8f0fbc3f889fb0f3a1d6c0cd83011b8e043407285a9069237260a7837d02de21526e3c055108937166a18d9293f712641f787f109d627ec3eb8dbf867a28ba4fdc3ef0fe20374275849913f628bc40483411b7d370e02a8301044137061f78aa50fe136fe698888a9b7b1a7433b49cb856e272a6ddc4e914b136e604b86769b6f0e1c1c082ab0ee536d61f787f10cee33fc33d80971012178c19887d69b670fbc16d87f09b630fbc45487f09a4f09a43ad8d270a2e141439c895100c635aa692c269029e2d1c6924971856e25c2670c773011604946704daf8602362a6d6cd27029d304e0248c128183018403180670ee61ce40608b769b571bec63e822d028e09c26d4c0970ce9369e21f84a508c1351615b83148087010c06a8d449a1712c449143ef87de207a630c3df18c204b40188c8499cb0b2c47d4c758c82137c3324a0990562542476c64911d927be3eb895986722d62449c07d010a06b2382c2c713851b2e2e58665151a190c40480770ad622322fbc50f09fe025c45c89508a77172c546415d81d204140ad815d11250fbe4f782fb0f7505fe074817f0209025e328864f12a101de321863d10120d7c446402189d61274069810b020a241c57f8a090ac6256404b80e900420fbc1ca87050d9601dc356853b06aa17da608c2c7126d2cae1a18996953f18d434849ef910a0bb44708ce492c335cc3eb495989d625624a9c88b067e0d0419a881f0fae1e744048639834614341348b471a161ce21e7cc7d02a10ee62e589968183197432d8950806f1eec2ad80370182207c1dc86250ca227bc4a843b992c201543ad8301033634044a8850707721ce40ed895317fa31d442a43b982563212060c7bb00aa1d6c32785d70b0e26742ca81db1a5e207c180819b11ca045c08684ab017e030431c8630806f01541d081ed006e16746088a9f079e12ac1dc4961990233bc59589609b4b2bec1d389ab0019368e2c786de9b430b240ec82ea9b3f1f144a48b1703de1d4c18488e09b3b073c5ec4d9b887e311a655ca1b0c860adc5d682bb0cce174427c84c3062a32ac18842bb81920aea6ccc48f1749365e54b841f04d205540a7806302521d4a6cac0550439364e5e7805b0a661c624f8c4d313e1364615b86490c35363e22380f5090d36362788d7299130e9c0fa8c890b35362e1c3837f034a1dca6c4c69d19fd361e17b82f302c603c256ec27f004a2b726c2c27f004a0d3c56ec98712d6262c34180b3036a2b724aac39f072e25525b0c65516c133664918cd9134e076c1c54d838d4219da6c0c3ed002e003400a8389071a117a6bfc6211aa135f61a787c6965b19245964d7b8c86186a6bcc0d1188535de04a818a9aeb0d3c2d44d338cb634ca6b9c5d3068619aa64fc585135222444d381db193d35c6297847299a30af4179830f03fa33426b7cbcf0cd613b438c4d6d86620b626b5c235106609c263ec6fb045a31f26b4c5dd17b5112e25681a30895307619a8c1c86a308ec193427f86a20c3c13f86829acf17842ec8014848718942c38243047e0a441944d6587be0fac2f4460b891e10d462a846d01da182a077c46f08da03bc35c4cd78076335a6afc1f51ac9339e0a781551abe00c46734d6583c20e326b1c8210f8a0ce43fb4d61935207840fa838a973f)) (q (ReplayFast.packedGroup 6 0x1ac618087408c3f00e401d861e8c6f02cc237461f821e066c3a445f7810200fc00880070076003c246861f0bee006454784930eaa238c24186350aaa13246d345f78c3e123400880070076003c31b85f7152518de0088007001e1d4c24680390076245230fc48d00720044003803b001e1cfc24c849d0eae1cf448a87488bef1d3421f84c1928600da1f7c8a70022001c00787310d3a239433b8c870bae140c1f642778d42344a122c25f02a9085e31b803683af00fc01d89ff0eaa128435884830ebe14a451e40c1802e091204ec34105b101de19d889e806f0fbc060886d00ee17dc01b887f0fe2027428983bf0f39027601b887f103e01dc350809d018221b42fb83ef0fe233fc4e988090f3a0adc4ec40c1806e21fc40f81d700ef222c06086cd07de1fc42fb82b511520b6401287bb039e0fbc3f882b5098200dc43f809d103e06a43ad83011572085c03b8111009e174c072808b05ee09dc0da86e304010306060886d006e21fc30f850d0f3a136c44589610c3e136c1f787f1111617dc40f803710fe286c52a88090f56223230fc3ef0fe2222c2fb84c1006e21fc04e881f03521ce4446863d0c3e202415b86cb069e22dc56e82d88d97187c404888b006e21fc40f809d0352130439c888d0c7a256230fc03710fe207c04e81a909821ce4446888b0bee0d7430f8c170fad187e01b887f013a207c0d48aa10f75030644583ef0fe20cac30f88090d961f5c06089bd0f391b2e01b887f103e02740d484c107de1fc419586cb0d9a1ce444685f7182d1ce634f85470af11b3640f875b10aa1eea365c03710fe027440f81a907de1fc43ad825d0fae174c3dd830100ef17dc01b887f013a207c0d48667132e01dc366888c8c3f190c4f783ef0fe200dc43f809d103e06a43ad861e8bef00dc43f83ef0fe217dc44589530e7221b22fbc03710fe207c35086cb0f75130604e803710fe0fbc3f884a9095e21dc43685f709821ce4445874b09b6144c5e6879c8e971ce46da888a8e730fbc3f8832b067e0d0419a87d70f3a030440444c18bee027401b887f095e21b440f81a907de1fc43ad86a10ae2222c19f8a2d09821f5a365c09d103e0c0401b887f03520fbc3f8875b070e0e0442a82a706ba1f5c19888088bef0fbc04e803710fe12bc436881f03521fc43ad85f711161a843dd863910120adc16d80dd0f3a144c4e946398602362c1c082ad0ee517de1f787f1091a027401b887f095e21b44c6881f0352216c3ad85f70fae187e65d87ba8bef346c6e240c1806e21fc04e881f03520302204c2db01be033c6e243738cb21a4434983730e2a0c9c19282cf11dd0dce00982cd11de0ca204ec81f0bee222c1f787f1013a21b401b887f12a61df445480d10f3a187c3eb83730812202230fc3ef0fe20274436803710fe17dc4a987bb11521df4068879d03461434445814f02321d6c2e98b5918f2265c03b8809111a049434f88550705181e32189588bef0274436803710fe075e28586a1110a27e433b409d813a075c3eb44c186ee097204ec09d11161df41f787f1067e2e4a0ebc77d103e00dc43f83ef0fe2036424e809d111613043ce81a3116e202419580c18182055204ec03710fe1df440f86a107de1fc42fb8885013a075a2fbc03710fe207c3508885006e17dc43f44c1868213d45014409806e18e443f437387de1fc43be82b70c8636cc06880d5089a00dc42d89710cce19a45d685d109f2130430d81b919550a661a5820083f70cfc60b41d7964233fc404409d806e21fc2fb8db4806f00dc3dd40978c92361201bc0371109010e3248adc806f025c4458043006e140c28a89510bae30ec4224037812e222c01b804309b60fbc3f8886d093228bc3ce85070a3625442eb8587133a16541c881cf1a52114a04bc04309b60fbc3f880971436202204bc0370086136c04b8a570fad025e40f809d0efa025c0eb81e71109075e15383010eb607ea04bc0370086136c6204037813a1df41f787f1006e207c445804306821e740cd833510120cfc3eb80c1029a133c661826902521ce404b84071b51025e3ad86f50182010c2ad8d2704e209d428e822d005a0fec057808a806f010c26d83ef0fe2207c01b851b0a2a1024203879d10da0cf424c80dd0fae28140e78d24806f207c04e877d0086025c26d83ef0fe21d6c01b813b067a0ccc3eb880903ae2544281886d0932037450281cf0f760c041538d8b0ce207ee136822d0e962fd410b8aa1009e1dca0ebc0430ab60fbc60685db046a187c36581d70532004c0fd429987d633ac31685c90532181c1928085137107ee30f82350bb60fac004883705320dcc2e481fb19f5075e11a85db06020a9c67d82710062075c5188739034a013c167810d017a312230fc69d06be15ac472456786be15aa01bc79d013a1df444280371089025e1f787f10ca6025c404851b06661e7204ec81f013a010c2b38c631476222a2b3cdb1013b010c26d83ef0fe2313c631849f0ace21b45398459039e0e4404e879d0a0e146c4a883c51109027604e8043189e318c2b3886d030619b43388b6710b600822b3c09d0086207c627849f07de1fc434e888d0cda318c33884db0a321454281879d12a20cf41998183171616b43eb8809020a159c2b188d7046a211407281590a5221dc56f843f094609dc24286070c3d313e02183ef0fe2) (ReplayFast.packedGroup 6 0x4447c84530e6e14344b38755033a350407589870e921cc40d1869f0af227c40a7419d807200ec0ce4453807a1d1400e80390022001c01d800f16d21cf4257810f03521d4a0d6c5ab006d00f60088007001e00f43a9403f87fe10ba01ec74116fe1d6200ec011001e001c241873f0032157401e801d007e1d1466285a2807f29fc008800f000e120c00c855d027617dc311862f17862f743ae803f08a61d5201fc011001e001c39f803f0076122c29488ed0e6206b44728549080e147a229c55d0022001c007801917ba1d7453f84530722120c39f801d00f200fc01c846915e212d40d68993079117de53f8be30079114e008800f000e1d4c008800f000e120c39f80190aba13ac01e85f7007e00e401d8a850eaa241c22980dd08661d1417e82e7021a188c0be8ad109151576003800f002215743a945a38eaa12ac3a6456f86e20c9a2aec007001e004439b803d033600e401d852b8d620432241c01d007a12c43a6445188a205540a78067025a0fb2228c5050a2e0fb21f7c75d010201e40418a530ca62c3c3ac42bf92f200da0d6c011000e003c39888951b7900f60d68755003a0afc25d803d0eb20d2e4df8036857f06b43aa801d09461d320fcc3b10e2208020d6c011000e003c00c85f7035a35020d7c39d08c906b60d681af0e6106c60c38cfc835f00fc01e875b0c662e143ac41ad81d614bc237861316be17c462b875a8197168c01b401d8022001c0078019035e350400e80cb0c5218ec0d687310ade19643ae88f90cd2286c19c87450c3e1cb20d6c03f0c4e00ec30e84870eaa06b4041808100f214bc578898f14a623fc32e883107d906b60088007001e195432d875f15e223e2065c01d0bee00440d78d41000e003c00c8081007e00ec0658755090614a42b1817d03061cdc0d8874503f218d40d641f9807e0044003803b001e238c243873f08662ab20d8c007001e004400c81af1a8217dc00e803f0076120c294856303061cdc3a4817d010206b431a84870c5e0b9c17d8740835b1ba42aa84c9029d032e01b87490022001c0078019035e350400e81ad0e8a06c4398846900f2020c04080cb11fe2f2c1a48633007e00f458a81f90aa60fb4349869d0eba290439b85170eb20e8c23341f98022001c0078b9d08821d7452087370a0a11820d8c5f7179603ac15a82f7050214bc1ab856108de184c21d8b5f0be62b7a0d6c0790106020406588ff002206bc6a080eb003a17dc003800f003206b43af852f15e234fc1ab835511ae15842378a5317860d240c1843308760ca439b8461099e145c1f685ad15bd06b603c80830102032c47f8011000e003c00c803f007a06b43ae81b10e6e07e428b850507da091658a803683f3004400384610c5e0b9c175861f05f607e41f1874c8363020c0408079000e003c09d8bdd14a62f0c1af8329026e26e448c41ad8cfa0fbc3ac40cb802206bc6a080eb003a001c007801915f227a44c784350e6e1d2429785310a561cc40d680cb0eba239428d850707da175c3ac40cb81b2032c06b874f03620bd417b828116aa091437f41ad8022001c007898f0a5e1cc457c89e901b21d2429580cb01ae36f43ae81ad0362038c56641b18e9e185415f82bd1306199445586bb1a6a1be41a241ad8e9227a40088007001e263c29787311b7a1d7429585310a522be439b80cb01ae10d4075874f16aa06b44ff8615057e199459c8450835b1d240088007001e1cc406c87451b7a1d741a481ad0d3206c4122c0d70e9e0d2c3218cdb0d9106c6041808100f200440038a531786270c17382eb0e2a0de412241ad8022001c007873101c718cc01b401d8bee00440d78d41000e003c00c84db0d9a1d543658603003a06b43108461036100760088007001e00643aa80eb09b6020c040807913fe2e6469f8bcb057e0b0415e855d0e621d145298109003a1ad436886e311fe038c48c813b09e204dc3ae8bef06be1d22371c4db0022001c007801909d21d246c4875c8c07136c0088007001e2b0c39f84e9131e1d742978894835b0044003800f003206bc6a086cd0eaa136c0d6891903631cfc274898f0e921d7429786770d3a1cc20d6c3490022001c0078019035e35042fb86cd0eaa1b2c07584db010201e42a981ad0362180c37181550cf2102c1f685db00d51b8e0408011000e003c39b813701a22fbc3a246038022001c0078019035e35042fb84db0d9a1d5407580810aa606b40d883490c061d720d8c34901020044003800f11f204e44c387490e621a4c34e875d17ba053c39b41ad802206bc6a085f70d9a02042a98349000e003c00c87550d9603ac26d808300f21d3c0be81b1035a042400e86e311f204e415e898705ee1cc4349869d0eba054c27484ed09be190c47f895908ce118439684050c5e10cc30f82d10c361d142d681bd0192228a371c0810aa60d243aa84db0022001c00780190c061d746c4875f0a5e35c41ab835517ae1ae2301c4db0106020403c803f007a0044003800f09d223fc4ae84610c5e10cc193846f0a5e1cc434c85a70c051b3626d8011000e003c00c86e30e7e13a43a4875d0d9a085c49c46e3807e00ec10b88e28d97136c041808100f203ac365810511fe1574237843308c11b36040803f007618843138dbd0f991b2e4c780eb139d187e4f18758835f00e401d810f19ae020403c861f035e))) (q (q (ReplayFast.packedGroup 6 0x364326889310e630244f4489381b222a432681010c6a2a7c349854f0fce23641c185fd1126179443e48d987061bec3cc833d0fa62f9c43e4211827e22043bc87b711b21f9c0c982ad06021d6c10848d9860221a4545879911b20efa108c211110523661998825100917966808c710ced162e3b98692827f1edc46c877910d22a9c06c88810d360ad45c9892d11b601040838a0101d203ac09f85f506aa03645c9813f125a214c2c5868116261cac2f28c3f049e238a2c5c5f110e6085c43e80110b1600e2471c8810fa61af6368887c8beb1a0c34282f30bea2c4c0da86bc827f214c309813f09f5236e3db88d911b623643bc82b510d207f417b80eb1102206c439821701b224b40e7869d0b1621f446ec52b0ce20fc246dc8690ef2036449681cf0f6e206c10d81cf06ee087246cc88104221a6a46bc10d043f0d24646421190360c0410f862d0c4621f410889b30d6a17c459688d6842318b418081fd040e1fe446c80550422012456548d9856629c417b48d7900a2176166885c91ab04943f3421f90360c04434884110fa015436887d311aa0cc419e88050f32256c4bf886d055a0df410f83491505235640d8055056a1b4418083bf05b21e640e7895b145604343668bfd158e0e845f0489f86620ccc3e987990bbe242c61b8c810c9e25ca44ec0eb130d225e43b882503261bd2101c2cd046e080a446c2ad0d2d004e009823104d233aa2f3c2470bcd222e2978d3f110b03ac1aa8357036311cc0d886b88c7310fc10b8630800f001c31c487f800e372243bc0071b6d21b60038ce090b7001c6d74859800e36aa1e7c007079d21560038d6a806f001c01b4845800e357a41ac00718f920ce00389549057001c6be4827800e34ba412c0071b15207e0038cba902b001c5fc438f800e0e3a3e3c0070f8d1076003841c9013001c50c47ff800e209202ec00700b91fe60038bf48fe3001c5e2407f800e01fa3f3c00710a91bee00386fa8faf001c41547cd800e298a37ac0070de91eee00388268713001c1c443e7800e0f9a3d8c00712611eae0038896871b001c1c6479d800e20ca1eec00707b91e4e0038814876f001c1db425d800e0972054c00701511df600387fe8ee7001c3f3475f800e23623aec0070f611d6e00387928eb3001c3b9408b800e022a3abc28904111d56274866a8e9f281c454883503a603346a144c3840a01e2191c3310c86199c50d8c79098634d202fc00707f6101c031812502921bd42448275113a08b4191832100be022a3a6c4a309011d2e0688b288e93001c44b8a3310491d16068831c8e832164243473d85f60e1a01bcc9f006d1ce66b080368e3f2e7c01b471191ba00da374cb07006d0be617c80368dc730bc01b46d1928e00da366ca0b006d1b2e53480368d93324401b41c1838200da35ac8db006d1ac650780368c6726d401b461f94ee00da301c941006d17fe50b803687370e6c01b4419883200da1f8c3f1006d17ee4fe80368bf32e1401b45f797e200da2d5ca9b006d169e5de80368b4b26bc01b45a195da00da2cfc94b006d165e5ef80368b1b2bdc01b458b969a00da2c2c9d7006d14ae3fc80368a4f2b2401b44b795d600da241c71f006d114e293803688a3165c01b444b91aa00da206c99f006d0fbe4d4803687db268c01b4207840e00da1d9c59f006d0816102803684ef0ecc01b41d78bfe00da0cec5f9006d020e2fd80368103163401b40798b4a00da01ec5a7006d00e62d08036803b162c01b40118b0a00da007c2c71239001e206803d0e8a007403c8011000e003c3a4848300721cdc2298341067a24b43ae872d039e1a8432989cd00d226641f684ff0ced00e60078011000e00f43a28483003a10343a480790106020401c88ff04ee1d7419f872d03460ad40ce8d4103ae0d241f784b706f90fbe01e8745056a0074206874900f2020c040803911fe09dc3ae8011033a35040eb84830346003c003833f0e5a0d2401d850d060e0ddc1f784510cb608d4193882d0896079c2ec826c87df0074206874900f2020c040803911fe09dc3ae803d0906003c00880070e8a0cfc396819d056a35040eb83490a1a068c2288ac311d208d4317832680770e0c1c082a7060d00e600e87490346120c206803d0e8a0044003800f0072036449681cf00761a841f7875c886f138c21b403b807a1d1401c80d9125a073c00e87490346120c206830b0022001c007803b07df0cac19f814f02aa1cb4096806707da08d41f7826d096f0a9c3a043ef8bb21d6201dc749034601e4003875d0a2619ec0aa840b07de01aa01cc01d0e92068c01c803b096d120e3a4803d0e8a0ad400e80390022001c01d800f05b6114c39b81a3090614ac39f4483807a1d1400e82b505b61d2420684830022001c00784530e6e06746a081a30a1a053c096815500f2119c5618967080a1d541f6806b179608d41a48b6d064d0676257819c88a7020c0408079007200ec06e80d111fe1cf42578914881b00f43a28011000e003c47c84530e7e1d2420687370b470ccc1df440d8022001c00788f9007a1d1400e81a30b460cd420686a10eb9168e008800f000e114c39f803d0e8a00e401d852b972612de295873c881b068c0088007001e23e40408335066212dc3ae872d00ce144c20683ed0abb194433b445388a60074241c4ad0e99114e00e8007001e) (ReplayFast.packedGroup 6 0xf541e983d100ea01cc038848d0926329447544118f22105420984110ac2136c2328433087e11b442748e9873a20e246cc1a90221235622088b389fa11823e5c4ad10111e461f6885f07aa0f4c1e8807500e601c441c84ad0f5e2cc401b83ef09b614340f387911ae61f2a446c01112f90b0e1f682c28e9b09dc3a640ab8af202ac2ba48838a1e19ea409c1e914510fb641c83ed1025220620a84131b3121f6419846290d3150c34747e58f3a1c0e285867687db0fb43f283d507a60f4403a807300e21ebc598893703d6180400882cb138a1c0a010c183004109fe324827e90a7214c47f485d8a0a3182429c51913e90fde18083f6903712ac4404805834a22323cec4ad0f391aa62828b5a8ab7142c49444b58ab612d225dc55b0975148e2ad85228a3f156c28f451d8ab6147225cc55b09711a9e2ad86a68afb156c35444318ab610c2216c55b085915562ad85548aa7156c2a945518ab61542290c55b0a4100162be80048aef15dc002457b8af600122bcc579000915d62ba80048aff15fc00241a7834e00120d5c1ab000906460c88004832b06540024197832e001229ec53d00091406280800489ff13fc00244fd89fa00120d4c1a9000912862508004895312a400244a7894e0012259c4b3000915ce2b98004885310a4002442b885600122a2c5450009151e2a380048a831504002453f8a7e00122a1c543000915b62b680048a13142400245118a220012287c50f0009109e21380048a1b143400241a183420012289c513000915a62b480048ae315c400244af895e0012285c50b00091a7e34f80048347068c00246a18d420012256c4ad00091ede042807b0f250fb61f687ae8ee3175c4be43ed9072215c40783ed15f61fb43b888e910951dc6409883910ae203c1f68afb0fda194400887711b0600123b8c415082612645d2884f042e09dc33b869d0b410fb641c8857101e204c26d88051096214c3f683ed0bae218c29581cf14e61dc43db881a90a720e442b88051096136c27f881b8ffa0012407c5dd0b09201600883ef073a269c28a850303b6238c00a87028ffb126459a47ed802e005400687028f6f1a8441c8055060206a447a800701ca35d43fe479d8c4e193c46c4799842e09dc01e477983ce14aa24ac49501d611ca38ec8a905b200940ea441d883a11822e0c39d0962244a154c62d074e20b42cd84db15510a8617e8b0484b31e74135413f831e1bec37a8c6c827b09643ce401990ee063c37d86f506b60dfa002c0050f6d002615482a10115001609f80190f320024402833b0c86206c002824710a6199c2e885cd0cd22d3c38c86e510ba0cec3218971116e036c09e85c103a917d615388b28013206c00280090fda0bec5b840098bea206c00282a70e3a216c0c987f9034a0dd41168325000a08b440d82b5027e00643cc8341054e0efc16c8869039e2944495880f001204dc4dc84d508c91c7609f80190e3a1e622fac81b000a00643cc82a7027e17d442d871d8e8a1de22fac13f00321e641a0881b000a17d45508bd50ef117d648b881a8033206c38e8805003217d443e87ec8033001413486fb106a04a40a389fb003121f609f800504d2206c153825d10d221f400c81e500c62d1c1358235149921f60948dac8e3b001440d871d10bb30c43f6471d827e2aec09f83350c861c743bc8005103604ec15388530b96217406c887d03ce09b41118d450cd217442e68cdc90bb22dc09f471d800a206c153895b0e3a103c54587ed122e201415b813f066a190c1a48a1b09b62af23e9c00900c632f22e0c1b71a89001600287ed0b821edc66582cb05ce0bec40d45c1827e00143f687d30ba6170416388050d87190c63f45c1800a0bac3f6447b8be206b2204c2bd1af50fde0d28d08853b12c4404427b8c7a0af419c834f1186261c4cb853300b62cea12ac33f0811001612a8779027e1f4c0028349056a0cfc5038a7d0576073c0e981d110d21aec09f87d310fa1edc2e9833f0cbe214c00883ef0a56269c2cc84030bd6265c19185bd0b82220c40280e30a4e2174535869908f60ed212ac13f0fa61edc2e9800506920cfc429881b0602199c3a786430f322014335819b09b602ce1be88d5029d001615a87d305ea00145404023860228d2002c13f140e04fc15a833f03a6074416d813f0ba60cfc42980b3000a28e437586c3040201bc14e827b0e9e095401183f70cd5248e1ce892308b6119248bc13f06be29ea48ac0110c610f3e3ce86f504b604941e7489f851a0aba374c34f0dd104fe09f87b6910309dc6c7413f827e206a420c4a3098104fe09f87ed0beb0bec4708ccb05d904fe440813f0bea227c2818651108219e247fc50307be3052420c3eb07be17a442088e9873a26aa44fc5f50fa604fc440889f122e25cc43e83a30bba317423248e38bae167a46dc33d17a9236648b8460913f193c15a887d0bae14ac0e782d9067a23443cc48938bae30ea439c04f02291af62588cd88beb220435e87b68bcb0adc19982d8842312c401b413f903604fc3db415d8eb20ca209fc211027e21a4440815d10e60d7c5c98805113e21f20aec2b5093a036444188a9125a05742f2863b0ca620141a6834f0be9179606c892d039e12746048459072221f448583c50bca1f4c19e879882bb127442980eb13d205744ff8105020e0d540a08d7690e7)) (q (ReplayFast.packedGroup 6 0x24c1a7852f092606140e782ef04ae11b43d387690aae1f7416d8025198e1fec40381d11a16182c400446d81260d3c0d88185039e095c29783490ac218242c6846d0fbd16362978093030a0d240d8834f039e095c2b086090b1a18343f781cf108601546ca8dc303fa081c1538a230ff21f54072811503a60744258860b10d518360498349030a0d3c0d881cf04ae14bc23485610c1219f42c6865300221b442cc852b0bba0e442e585d70c1a185c68589a712ae0ed409987cd07ce24bc2614617802220f44148d95042204cc307c20507cd1836249809306aa14bc21a8ba50e462a1407783b109ba0264212870d17a218ea304c1cf0f4a1eb43dc8011101e16642958d0b0742175c3d98b03198a1f3463587828b1b0c04480846d839e204440e86d11a161f1423688168ac3073c3b387630ede1dec36883ef0eca1dd4236c1d303a2182a12bc257136e0bc6478876b05f61d8a12bc7a714521fda0c2c09306aa0d5c2978493030a2d7c30986470c8a11b435c809b07621c3431d83db07ea30fa0c2c4930a5e024c0d8835506ae061435c81bf947e13ba0c2c4930a5e024c1a786090c1e02440c287a70aae095c6634185892614bc04982ef0cfe17c417882f70c1a15940c28091011a158426d86090c1e03b423483490ca606fc11183270c5a188c31782cd059e00e42c683b5071610d452187b310d608460f689c4837f194c249852f01260bc417781b1069e0d2433e82531a3a2b5c5bb86a70c3218b431182c7059a00e42c6838b0c2e10d400d81bf136224b410846198ca60c9c635886d045a33d204dc09b0ac50bc60fe82f1172e01e2277c5f3082e2b7c1ed856109de06220d8c09306aa0d5c297849301d606c2177c61905de11ba336cc830ed10bd602a84b1022d08463f787e90ece1e9410887e2812714bc24989630d0e262430985f105e611b40fe83af00f1024604880930ac9026e04d8560813314bc04c418b820a062c08341658c7a28f434182f50be605943368ace8e5713cc271834f093a27fc1a68a3d165a2c4c2f9866d0e551d46257850d08cd1cc632f833506821d44406805d0f410f5616589e4825f0b3c0ae812f01150c6e2d480e518b5097e1a08bd880bb09a402e83e107d633a4398806310aa1764444405d80ba09a46288835028e04a409f873103e6222202ec979106a097c2038c050996132402e83d50299097e4bc883504be22fc3ac8ac112e5097e18d8979064a097c4c14979825a25e46024983827a21640a6497984d204a402f873092e709a44e4827504da018c11a87311a1a3012244c50719810c6e411875900c20d6c37d835d0dea053418d812d091230124b0cc430041257641182fb181d25660d4882288270bfc20946739a3635221fcc50b0ce50f2e1e683f9079506860d0808a92ab174c595495384f619da481c8ff0f6522e613d88b891ff21ac41e890303d623fc174495185fa252e48d88e119421cfa4a3c4db0af5250e3ac8326928309ec33a493989fe143c41449318a1e19ca494c35f032d247e1b187730fce06ac1c3491785f6247a0cbc2fb06fe0e040cb87e6914f07c4295416b84ea09b404f816b114d240e17d881691ff18b416582c9138a1cfa47ac21704ee2692475c1970356022a474c0eb10cd22b60d18382914f0a4404548a38c6a150c3494891839e265c2e5852b10d5220e134814f02aa04a465a4881892e219a431c4d30aa9217e22084fd1121215e06e8906909f321450e8152909709ec57d8d0100291dc61ce8771135600523a6c13719d6021460143f1858e194c69d8a1319520ca216fc217087e1d320c5c095031509ee16f83f10c9e19445708585102101c6038827a84ab01c412a402180e20082191c07106451d3e038874e907301c46b747fd80e2364a3f6c0711a691e4603888a289f701c427d471980e22e820c4c07103110a7e038829e8e2f01c457446ff80e22ed235fc07116751ade03886fe831701c40c546ad80e22c3227cc07109f10f6603883d88cdf01c4356466d80e21ada31dc0710e2d18760388a2689af01c438c441180e222b21f6c0710d7d0b7e16f83ec880b06a42bc43ed87e21044328864f0c4a005400b88270b250b7e33782df0822079c0e783ed0ca610143f488010f9e0adc6b64405880a0fc431287910b2510161f888a707da194c31d861d0c4a19b406c8593080a100437484d713ce1da2336c2b513c2104216fc3f107da19bc20881cf0ca61e943d387b3056e19b461b878301ba0b7a336c411039e0fb43d986530f4e0adc3f6866d056e179416c87830662066c4ef87a28fdb27543b147af8d42220a337c41103c207ac1f886510c9e194c312865f0b26209c00a8401165d0fc6326866f0c3a194432785dd002a003400b838b07e11e461cc87e28823194432786250822005400b800d0a4f0e242cc44d7900203743c444d597ee10563ca8a7d0ec1104631285dd0b290fb6327865112ae189c31285930cde11920fbc01703ed0f56030875887a7135426b863087a307ac48142c3894e01540d48115070a03dc3f34075885606ac0024073894e1202038c85710721ebc1ea83d307a201d40398071082223ac10b8277069608141f684a70586218c293854309021114223838d07361fb2208c4111102212a209c1eb18450fb6208884b07da217c27487fc8823215c47484110f22) (ReplayFast.packedGroup 6 0x307c39680c706021f12059c65f083e066c1af8301065602ca0b2c63f0c82135a0adc2b305d503ee1608b32812b158c39487a30f8a185c04a80fb0fb6158c0b2876502b61f0c16389370fa905963e287a3012a0f4468f415b857a1cac54640fb85f61a7c49481970f861dcc19d8b8f0f09025630b87c50f46197c3e08c1b06821f0c3c281a30c3202543ed869f0cb20d7c1c18b7711461f9c07d854712e9025630c87650c2e158c3e08bb70cc213cc21b834102ca056c1aa818b012a03943e887c90faa129c2254165856a2f2c0b246198f8224b40e786170f8a0d043c281a3056a1e8c18087c905e3365455a82f08c2f183445487c08c1b1e8c1e88a290f8916be0758a228b1b347c3e2456585f60f4417645638f461f542e585610f820ad416d892d0cc6073c499456187a214aa2adc27b1229010e4b88043116d12fe21f84a3097d14e635087028a5f136c63d44ef89422e8a270c1ed0e59137e0f08b56898f162449a43c5893203645398459039e0e441e287d4897f09dc2608473119109464ff876480a31f240e1805104a2038c3ed4251894609443e8405180a21f6c12887d10946070a128c1c3012612b20e1c8090fa90146163865900a2070c3488251064d070e1af87c480a30b1c42e84c7190612fc25684b103860dc402881eb0611070e32c8329064e04940e18553181512fe163885d098e20240288c1f097d131e21f89eb0e3e2b6225fc659058e01441948327024a070c413871508ce1a640d3850c80a3320c1b3877d00a203f445d81dc80a30bfc0288199115e03fc4af447d872229e2239c1770aa911be13d86750cee141c235c5d71a2910f625788d888771a8439e416f82de1362212c4a112cd105e00e85c887db0f4c26c43db8bba175c00a435789fe15ea1a2c63b0a710c6e0248c2085e301542598114834f13242a940a788ce11f403d80a7021e23146d380fe832b069c0ca808a8513110c1c642538ce61ff2125cd510a362742100c42b011506fe04082050f3106f60fe85f1042e1ad209fc1fd020f0394511409b8126026c3b080eb027e1e1c2d4835706aa1e0c04a8795144607f43cd878f073a12b41f784631776110c2fb4095892e03ac21a89dd01b224b40838105005202541f6413f81361d8407589870f120b1c09f878a83130b1c09fc9ed0f05026e04d878a81db12bc28588c48137026c3c382fd11c21e0c30084c7145102de2598a988137024c3c1809b0f3e1e2c05b81a901da0cfc3c28aa106920c6c3ac40ed860206a405b89970ba61e1440f82a70f2a0df425783f70eb102de15a8789119a0d3c4b888b71576262c125804281371e0c049809b0f2a156c257878b03521a842bc80070a5223b43c4409b8cbe1e0c049848f086a1e2c0d486a1000e1e244768987165a25ac6c88b0b01da17cc0de84bf0402037c3734093892614bc049835706aa02440238101027e2fcc04d84ed09be02dc0be81890ac902de249852f01220ad40c2804702020264226813f18522fcc049835706aa026c27684df016e136c0df8d970f1506fe249852f01260d5c1aa8091056a011c080813f17e6026c0c28099089a30a427684df016e0cfc26d834f069219f40d7867d14220e0c2ab8783079e1e8a0d8c43d01da11ba05bc0b705b106be1808a11070102de16d8997004a16bc30e86d301c202dc31b413f827e06140498821008e0404249835506ae14bc0be819b0ac60f6c2b2879f09c20626297842509de1c645af413f830a024c4108047069219f4508838101df0c043de409b813606242b1409981220ad4249818501260d54297809910de03bc24984350a5e2e9427384dd027e0ec45af870d0c8a18ea09fc67f0689026602381010122124c049834f0a5e30a45f9858d04a6205c3ca88010136066c26d88830f9e281c19f8890808f124c0498047013218643ba40998b1a0262046c433035d011e249852f012206c43b78093013230a45f982530136136c3b5834f0ed21d84046828909be0d240df80e5008e18f41aa8357027d0a261d78cd3148504fe2f882d300f204fc2b2817d029e04940458289040e2ac209fc42115be16bc333833f0eca09a43b68c8b168e018c09f425386aa0d5c297860d031228fc1ed8416837f124c29780991852024c2378473087618341d8809b0e1e13b42f984d68133124c0c280930c321dfa048c4930a5e02644c78093069e15840df818506922e9462a809101ca2084405879f0efe011c68f8d070f7902662b0818501260d3c24986170132094c33680eb012235c2129cc8310021fec17384b10c5e2e6c5e1409981261584249861905e1024629784931852024c177863d037e0d541a7860d0136024404c84ed09be094c23583458c3616d41d8870f09ad094e17b83b10e1a1c4c37b863b0dda16dc2d78667068a094c0da82008c3314bc44241bf8ac20614049834f037e13c430bc82110160b1c17382fb0f7906fe2b08493030a024c1a7852f0ac6060c0df8c291042202c653877e837f024c1ab84930a5e0d5404d8563030606fc306c35506ae1ae2305cc830f4d15862b087e28c130a943fc4561830a1fcc2c687e90ac21fba2c6c09306aa0d5c29784e909262e9404d86b88ac306143f980110ac225f426d853a8ac30e742498bfb11161d9a236c011134e130c1f34257802a005c3a640ef813610d407741858362))))) (q (q (q (ReplayFast.packedGroup 6 0x1304240853d014a01441a08785156e031a028cad90fb21f3c30b82c30f86196c3e28095093a1d940d487c100a20bf416388ef0a4a20940ae80ad0afd0b0e0a087c506760cd40288784814b013400787cf02c61f6410b81c304ee120426087c50c2e025424e87650352109c2bf832b08021f041e382fd0149070e3e2800f0f9e058c3ec8617012a12743b281a9009a05043178627088a070c3c28051065630742bc857f0f861514213842b011631bc56c41c3812a12743b287c5137a2f8c3e0416388d2003c3e781630f0a070c3b287d50042138a0e1c1630f0a05040e187c30666137c3e042518c4a007433a8c870bd1070e02687c50f46060e42d8609000d058e026846e818f1f140cd8c2c801f013400780c711ce193c32889eb15b1031e0a0800f03860b4c60d87c3073605043e281c305a6306c3e187d906920d7c3ed863d0c6e070a007c43f009a05043c2800f0c5a188c1ff87c106820ccc3ec87c319fe1f9467882cf09b61cb4690876501a2127c0c18b6e801f1e140268141001e1f0c19d83330fb21f043f282510ce5003e007865d0cb6031a007c785087e01343e2839f0f822e6c161800f065a05741d681ab085601d42bf816318ee171c396863108fe33921d6c4bf11ea259a1cfc04d02820d043ec8cff0cea321c2818ad90b7e18e2161c43f0f8a2f8c2dc84c0809b05043e282c3009a1f6c34e87d90c2e1f3c21f83ad0f0a0cec1a087c30f821c14007865917360e7c2e381cb0fae21f21d6c2c30f8a01343ed869d0fb2185c3e7814103860cd43e1835f073710fc1cd8c6b173627ac56c865b16ee0c9c11d872c87370b341678b9b0e5901363d1804d0f86192410b86e9130e18ac235404d8cfa0b0c5088653042e09dc0df866307361cb402681ed11b90e6e13b8217088e04cc26084730901013616183cb037e09dc10b87c50e5a1d041cd804d0c5618bc1e683ad0f3216942188d4f0ade2ff21e5c1bf04ee085c3e2860310360154180872d104e0f2c1e68c33086111ae07284c085871f14350869f04ee085c3ec81410f8a1e8c3ea8011069616942d082071a9e16f425b87c118360d043e187850f2610ac02983cc82830b0c3e0814111510fc61038022828305043ec86410f9e025424787d10f9215843d1414182820b0c3e082b50c821f3c3e287d504f60efc45482d917261e140e787651a02066c04b87c3197e11ac67b8ad882831f6c32087cf07e21f44247809502810fc63ed83f102831f643d186410f9e1f1434e82c30f820ad416d80dd01b21e143b2819b060205022b0c2c30f8219043e787c501ba03643c28a2b0ec910162538543114601d43b943f185861f0432087cf0f8a0cac04a8617091a127434f8543080a1d92161c6410f9e1f141f887d9012a185c3e4848d093a123c3b287d105fa06a42b087db0d3e150c03a877305860e1444f86948ac30fc43ec867d0c821f3c04a848f0fa21f2435f85cb0faa12de2b084b68d7f0fc44cb87d88b1b1afc4c343f18c821f3c2c686b90dce1f1434e87db01261f54010827b0f0a34041f886790a0e2b642c386f70f860af41a78649061e2cb41118b268def1f1416389370f450fc6320858d0d721f14373869d0fb6024c3e780210f0a1f5413d87d10ce211ac22286ed0f8604b41f846ed857a0d3c324831115fa23b2373c6410b1a1ae43e7846f0f0a1b4e069896088df11bc3ea46b98faa138e3e286a109c62502343c4b30352045a2c6c76509bf1f145f2858d09be1f5233fc443087e03fa177cb6305de0bda339c7db01261f44331cb9d097d0ffe3178b9b07fd190632086628cdb134c0b985528cc707743e24647895a119a128c7c50b0623943268c870a062b642df839f04a218ca1cfc635087e18c41ff839f16f909463e28363069223942c185030c9a321c56c85c30e0a1f0c15e85bd0e061f440d3868f0c462f8c128420191d615e42bf85470401190615a82d9039e1f241f787d4897f085c25f463f8d421f9231bc43f042e213230cc48f0129185e24c80948b6b12b442f456383fa2dd4540853386920c92271c46b09fe254a270c1db09c1070e0e187c083bb1f040ee8a290f4507763e081dd059627b43d141dd83ba1f02028c7c10346138c3e784ad0a1a119c5c08461072e0bac0288ce689c7068c3e08095093a1d9417e80b70f45114e0ce8698828705cc4314141971e1d6a082c14302820412227c589059a18c2225c0110bd6166a1ffc2c91a050b5e42282ea8583029c2bf41638a1213f456c40c790622b62059c09712e1025630687c1012a03743c280d90eca033c06f82b501661f6c31e87c506562ce40cd814f02aa031c4b887c3025a058c45582c1089e13a4271861b09ae16d42d6868115b214a41ff857709661f22160c0950c1a1f0406780df02c61aec38580b30fb618f459c86650b9a1e441ca8b3e82c7025430687c101661f6c15a80c70c1a1f044b887c3012a03743c280d90eca1f140cd832b029e04b40aa812903661cb40328ad90cb631a43ac8125011608e4193862d006600c42cc87d4818f18f459c80cf01be0b5c2998bad14aa1e442278b3c81671e8c30687c1012a03743c280d90eca0ad406382d912e202cc3e140c781ba1e1406c8765019e037c15a82d70a6632cc5d6879109ae06cc0da81b90dae1f545408a2300220d240b180e519da114c30d86430f86) (q (ReplayFast.packedGroup 6 0x115c1f98029009913ee27d87208c7f0cfc15a82d917720b6c0e880c90d461fb4063461980ca270230bc0e501ee16a43f38b0081730d3c05c460d84aa182640f800e88df11bc00745f3860202140c987f0845b08b400742858d3a0a92141c283050a2a020b3c1671ab509ae135800e8b8f085c40d827700aa06fc4cd87b08b730e24231458d8c8a1c6a2c5c7311045016602c800e8b070ffc3b3457f85fa252c5f2891b099a0e9c1c4441d883a003a2b7c76101d61e5a20ec6f507050166286841c805f01640178913180d159e48187e88ac3368c00744cd85fa2854422846286b721ac43a888712d21e6a172c2fd12a22f9448d8c890ffd07761648c728397158429282e50ef6072c2ee840111ca0774008859b07aa07840fa876c8397072c3bd85610a4a2f6c2eb858711ca07741ea835b087e18c4164876d03ea20ea1adc1cb0ef62f6c2eb88e50f020d6c3b4834f0ac2161c29281dd07aa133431782c90eda2bbc25d87c6899b072c3bd8bdb0bae239429285610b0e07741ea82d70c610d6e2b0877b0b0e14942eb88e503ba0f5416382d719bd0b960e585610cf21dec2eb8d688397072c2c1877b0a4a07741f5876f002209dc2d041cb8ac2149428184cb03961da42b3869d0f021dec0ee8011122a2d4c164876d15de12ec41541cb899e132c1f58561058e133466f832d06b6072c11f82e50acf159c3bd42e5858e0dc4172877a8acf158433b8c8711722f6c2658011122a2d4c164876d15de1dba0cbc69f032d158613d877a88f725ac34181fd08f5065e48f81968a4b1494350876a885310a42bf45258ef6254c45c85248a8b07ac5f6452589fe143c5ed44e38b96174c2cd81f183e2003a270cb0f001d095e472865306be1a744bd83730ad633fc311893b0a06095a03ac4b300e9079e0f38dc289bf0cac55783cf0b96216412e44d584d214345a38c2b0e69131e26384ed16a1131e19c834f057a190c3618bb90b19131632785bd0ce912fe0758bbf196112de280827888ff068c280812d029d0f8e453800e83bf077c007438f988e0f8c31784430882101c1c7447d802e003400a838a878f1a7c32b853f078d11ce43d888906962122237c27b121511ae0f3800e86b30f741f3851c84f309e42878d4c84f32c942898ad280df31d45e786670cd6184c276861d0d8a1c04235835900de09e458d446b8a62333a01bc0370f4910c6250850b12cd10462768b3687ff12743f484970fd610fc3f1848d188e1fba1f2c6590efa1a621ebcbff001d0f362888ae2879719641af8690878f01d42c543c589aa0b6a1cdc8e50c0230c42c1840716fe28a417381e905961eac2f442a586020e6c3fc8361054a0dfa1d6c381070e22640ba828b01150e7e30e81b30d750a3e17e81a90d420e0211ec715047a0a3c065439b87020e1c1b187e6872f19dc622810286a310fc250882a861b09ec2898b0e84970fac1f08afb1172147c34d41a1893213a44b781cf176e11f44b640c79072199c6a1861503a60b6205dc191034102960888c4b0225026604c8519001e0294408894d1092210c13d80c715f634043f180bb1b4a255c642885302321fec1988227856e1924588416385061042052c09902c618fc40e879d0c7e14642da80a482c7058c04c822704962072161c1db098d089e04c8163044e092e1ce80ba844f02641138a2110e9089e4a68093111107763c081c3808e1dda0b1c0990386058c0ee83970a32191a0eec6a70c9a340440e41c382c625341cb83e107be1464232882d0c5618843138443049623440c783750816054c09c892f064e2dd406541638a32239c33d862713e5055e2de8078813302640ab886a813321ac40b869d10e21a8441e87b302c60264433821704ee0d2c10788dc82c7004448b87e90d3a21c4350809910ce169410b827706960a5c46e81fd041a1bec5808a8082c30264433415784f6254c68088b911e502e63248331056a261c18882250d0a0d4c16c80b9098a074c3594141856e0f5c113864b1a8a0c3c0b086b2823f024c3f540c784f6234428c8afb1a02369405d8c8512ae164409582eb05921ffa05dc5191b4a2bec4d584651096005c1c640a59a022bec57040958c921ba2007c00f0f91014632d82cd06a1003e306800f0fa2029404987db00a21f640a087c106821e1460d87c30f8a0d7c60f80950f9e1e8c3ea84e107dd029604a87cf00a21f640a084ad0faa1f2c3e083410f0a143401b87a2812b01443ec800f0c321f42028c00f0fa2014404986b880a3025400787d100a21f3c30687c1014a136c2898bcd0f0902963e287db0d3a014458f87ce812b1f143ed869d00a21f3c44a860d0f8219dc643846f02821f143c2851f0666133c26487c306be24ec34940518c1a1f0400787d102821f1431f80930fb61a7432688e5129a19dc64387850a060ccc56c85670f85003e3e281dd001e128c3e784ab0eca129c234805100421e12028c00f091a128c3e780950fb212ac3b284a70f8a014434e87db0faa02941a7821704ee00442d340a5812a1f640a0813b0faa09ec68080d915fe1f0c1a386fd014a187438b8723078a14a41f28ad8814b16b432285f315b21a0429483e480a3003c24684a30f9e025423787d8809b1e4430e80bb0dba0c3469e8157023d003e0a087c5009a003c3e781630fb2185c04a849d0eca070c10b82771036) (ReplayFast.packedGroup 6 0x2b4c2848cc885cb01bc04387950f961e3a122c24900de1e2c1b9878903aa1e1c122833903e2276c3c5806f04920dcc0ea8787010e1e543c48245067205940f8864300220b942f085d915a61104241863105521cda172c0870f2a05943ec86c50e6d091603780870f2a1e2c124837303aa1e1c3e587890c860044334866709b6172c1fa842505ca0ed42b782bd175a138c17b84f9074607f425e824515a507560ea878886e71a7c1b986590b5610520eac0870f2a25c40e783ef0f1d01be037878e8007009455d8643000602d40ea87d70dca1bfa130c6df04620b346998943055609b2037c06f010e1e541ce845704c2119222bc0870f2a18ac22084430ac21cdc3e385e10bb22b4a130c06f010e1e5432f84db0f16115c29184cf099a172c54686650f42190c3c4835f064a09841f744cd810e22343ca44578bc21612037c0870f2a01bc24684930f1e366c3cb406f8f1601bc19c833f0f12115c3c3406f8ba601ba241c2c9128901be043879500de1e5c33584db07370fa43c7406f8f1e181c3c5809b010e1e541cd878709061d842e9866700de2f4a241c39d096224fc266439b810e1e5431f8a070ec2073c68541bd888621120d2c43f1081062615381e6810f1e6c04384830f12026c596896b037a1e5a043c7a10f1606943c381890f12021c3c182fb032d021e043879f0c860e6c0d28787155e172c1f1879a882b0d7c32c869f11d61a4c20a8a9089071e2c0c4c1a503121e1a22bcc110f050dce1af869f06e50e6e043879f0c0e06943c3878b0f120b1c1cd82fb0f050e6e0d282e70f0d094e02a81bf10361ec20d2c0870f3e1e2c0d2878304a61d840d4864484a71e0c0d280870f3e1e2c24e80d9056a24b412a860d039e0a9c0be88eb0216081c020821a834b1e0c043879f034a1e8431e879b0f1622d419f88cd14220a9c42d8a9503410696043879f034a1d8424e80d904a613a45d7896d176e0cfc3c183910f36172c2284253834a1d84043879f01b222dc3c486590f160d7c071869f0d26228c294898f0f2d0696043879f0f161e0c18081a503521a7c30487db04a506963c58783056a021c3cf84e90c1a286c12a81a50ff21e24153877303ae0e6a20ac5470de90e6e1168482872708b4045424981c6085c3d0816381361e5a043c78307361e2c0438183050a1a843d081850f2e1e6c10b865302c607b40ed8737059e111c48a41638022085c29585d70b4209dc3c7408787361e2c0c48787056a1d8406c82dd093a113420a87830f36073c1cd86d10b021b340e981d1049e09241c88b4b08b2115c35d84db0c2633fc34e86a10f42021c38b40e98b5203a424e8a81036a163427d852d009a2c2434184e70726058a1cdc7890f160e6c3d083c581361e5c10b86490f360044374439b878a1e0c3cd870b06620e6a1e2c2bd0d3a11343c182a5078a0e6e3c382fb07351fb633e8a10837306e435547db867e1f1446640198ff600643c7456183be15823ecc7c70c5a1c620b2c2cb0e31031e0638bcf1a86059437f449b8f6a1d8c24d87bc8faf16cc6a247d58d8a1f5417e82a117860b9a3eac7530f861fda3d1ca450b35163e2aa848a88bf07c41e887b883df20b423286c505d607bc144429185161a44146829304d50a2e148828b04d5101e32787a284af163c2ca402f8806101c22f400f805e003a123c24704ad079e0f3800e89bf137c00744d589aa003a18dc31b001d08f6123823c8fa7345c00747d1848e359204cc2470131094612382508ac7091c2b1444b848e112a186c30d001d0e5e1cb800e83c7078c007405d80ba003a3e7c247109d1f26671800e8f8f301c007416b82d6003a1e7c3cf001d006600c800e8f8b225c00742a18542003a3e1cd0f001d004e009800e84b3096400740098012003a3e0c7d3001d04f609e800e8beb17d400741f7848e07da3bcc779001d187e30f800e88a3114400746cb8d96003a2fdc5fb001d1e8e622800e8d631ac4007403b8076003a3cecb47001d1e1643b800e86e7091c1b9405f80be003a3bbc855001d090e12382428ecb091c5f0475b9ace003a207c40f001d1d3e1238d628e9b294400747419a32003a39ec815001d1cc66ab800e8e5b3124007472b848e353a368c6d1001d1ca6677800e8e4333ec007471f9706003a20fc247083d09a6134800e8e373264007471993c6003a2c7c58f001d1c5655f800e8e272994007470f90a2003a099c24702651c2e5f3800e8e0b091c5ba4703917e003a380c837001d1bf6550800e8deb1bd4007425d84ba003a37bca49001d1b9e12387148d8b252400746bf9212003a35cc90d001d1ace495800e80c30184007422f845e003a131c263001d08ae115800e84cf099c007426584ca003a12dc25b001d0a8e151800e80db091c0364235846a003a119c233001d17ae12385ea8bb7176c00745d98bb2003a2f6c2470bd90986130800e8bd3091c2f4406380c6003a118c231001d0a9e153800e80d7091c03542af848e0aba11fc247047d0906123824084df09bc007427184e2003a033c067001d17862f0800e8bc7178c007426d84da003a13ac275001d177e2ef800e83cb079400741ef83de003a0f9c1f3001d0aae155800e8d4718d44344673855a1d62331c3410e9d05962ea8d4302c9192e04980208c8f12a42bc4645903e003c320c33f04a5013606c86130c8a))) (q (q (ReplayFast.packedGroup 6 0x11d40d642f1858e0b3c1488259027a1e920d3c0910d3a069a00dc2cf0522096409e82c70f4a00b404c82cf0522096409e801b059e0a4409e87bc803714a4317801b091a1ecc0d8c62f1a4230f4421401b867e006c5dc87b30f72031c61e81b1094a1ed209ec301009204f2171c50d095e118212cc2591021069e31481a684b31ea431682111039069e2b58674827b045c08684771765012e259804a81231df402fc319184d00b60318291005a017c17885db0eee325c0aa85130d621a9a016c063198602440458259005a0a440aa814d06420b1c0f282cf0c5e14346908619105e10b4181813d015d017e0318cc30522053419081e50122022c12c8155058e0c64016806300be069c121c7df148e20820d3c13d083a15cc057405f899e017c28e409180c60a440aa814d099e0c8466181e50122003402fc05f0f5102461488063029a0c840d385db0121069e314862d05c61722048c06319860a440aa814d059a0b3c12c88270122000c0f984db0b962a34443409187c201f419084cf0c52188c31685fd0122090c1bc85c9034e19c46ae851c84b3018c148814d0642330c0f282590f510eee546882086f301f4048856d0485079600481e504d50a46148819b0c5a2074108881085e318a438f872900190b8e14682708523066c3d442438efa2d8208ec1e50e9902462fe83e4808f0af429b87270db218ec08e85b7168500563de829100061ee402382f105c607840f8843903ea327403783790f4e04a400a824317d100561bc87a7193a01bc16980910f6a111c09981290c7a0f5432d801507761ecc1e2c5d3155d0eee28b87ce86f3327426342f1808e18f41758a2503ba18b431782cb0f4e1cbc15487b30f460b4c04887b5130e23b40728529090a122c1dd84ba808f011c10b87b48523038c3de87a905e20f143d38bdd00de0fd43dc845f16321c640ee86290e5e018c0a6837905221bea1fac7a9078a1e9c5ee806f07ea1ecc3d38643155e172c3dc845f163227c4381877316321b1438c872f0c52018c349837704e90fd61e287a70c861b143dc845f02ca1c64154872e878b1c6c3dc42f18f7a3634178806e87370ce449342f18f7a181c3d3835f144a307c21c87b885cb181c3d342dd887e128c62342c181261ed2145c5b30de109a64ad806e8467178c55541a3958e0cb4192817516d50686153838680b32a5c02c841a80ff174463240598a1a09a402c84610512018c3ce8467017600d4145400391120684001878103461fd415a807f01b20b6c2c5888f0d36254c237833d124901fe44481a110e201fc1608233111d0b060d187f50b16222403f88710342000c3c082b505b222a415d802501a201bc286842510f603ac51181b50d5501fe43881a100061e040d187f5056a01fc2dd82d91152073c068806f0a1a248c424407f83461fd407080030f0222a4068807e8343068c3fa82b50f7e222442481a110e20fbc0e7846b05b203842dd41a180061e04424888900221efc0d187f5056a036453e82dd0342073c44785990da2203c1c8852b13960cf448885d7101a01bc2398c05025a158a129c27b09c1000e00187be80bb178c3d7400385820174352830104a6068c3fa888f0b16000c15a82d9039e0bc442442c180ba223c001825307ea0e6c02a83c510e2208c18082e509b60b021e2c1a30fea0ad41e243f584a6017444781a30fea000c15a84af10e20f1630688228737094c4fb811686e70e843014323873a1af42218b7a84a7000c4ac405d80ba2222125c33d077d0176001805d0d36254a0f3c4ab042e094a02ec0030a26142c27f850f04963012001c8890006223c0d187f5056a017443881e7013201bc19e82d9039e342c424430d86fa0d243ac8247809e323a0f3c88900061b44447405d8006223c444827b03461fd4226830d0722215c0378323048e1ca4207819b054e01743e081e707510c8e0d187f50006223c444830d0722215c037844d04f6208c180819b06e6340457d84db150a21ec515861714b60ea2186c30d00de208c001888f11120c8c47183738006223c444827b1a02066c18081a30fea1224602814f02aa32fc09387e706fa0d2444c8c8f009201aa191c27b09c21d04244430d8006223c44481a30fea03741df892d067a073c2ef852a81c30cf403fc09900dd000e0d187f5056a162c16d82d9004a2ee432f81011422208c1808bad05ca13c4276806f0cde01fc367880d0c0e000c27480e085cb068c3fa858b0cd6286c2e987c510190926286806e848f11bc353830c848b126451742338bbe208c13d8232834725743df4163834601ba081c30111e21e9204dc33b127901be037879a810f0d241af875906ea16a450880e5095e0c04439406f810e1e54122806f0f3e040c3c589530d3a1e8404d83c50f11026e037879f010e1e54122810302c61e2c12387a101360e6c3cb42458f1e01bc3cf85d7099908ce35083f882c7058c3c141d584661c3a0b1c06f0da21e7a08dc97114360c8c63c81d303a213e408d86ba80df09143d0863d0022021c3ca82e500de075431c816283ab021c3ca82c905961cdc0fa82a880df09143d0878703aa07ec17280870f2a01bc31784410886115c009886080df09143d0863d0022092403780870f2a113c31882cf0e6e026c3e383a70f2e172c46084ee85cb01bc043879505ca1e1c0ea865b0cba) (ReplayFast.packedGroup 6 0x11820d3cb450202232c24f8430830b14244d64169803a295404d81690cb61fea0b4c3410676160c3fd82c70c7103be24f848d0d3e03bc2a18169168a06140d384fd0a121c920d3c69f015615e43b988eb03ae1a520c2c655033a1a8a0b4c49f01de150c31a81850d3e12742468169078e189c32686550902069c26d847d0a1221bc2b381af943620020d3c575084e360441440ef8202125c46580ef093e069c2da8874834f123424f869f01de040446581a704020d84319883308cd069e08081a70b06125c0c2880301de127c26d850b143621e20d3c4970202232c077849f0f9621d20c2c49f0d3e125c246810106be196445180ef119606bc4e181a7030906be34f865906be228c31782cd059e2e6c39d4185938606bc3108184835f1a7c1e582930dce10520d3c051046e080446a8509002d0616623887482d31a7c202414b87420f5a0a1c249084904f617e8380820714f432340ef893a2202056c0d301a21fa204cc331164102462a088ce810b08140e6407d82d2109407e40758dc6130c10b83b480cb065425487f080bf142c49c404b8a1612bc6c040458cbe136c27f8279127200ac5e68ae2805713fc287897680370bc43ef4005803604a44ad814f000a247426d8cb70005006e3a9802b194e006c3a1402d850e08fa00dc641003500ae3a9801b12b60c2c01587d50e85006e1c487510e7d001616682cf000a1d4c16782cd000a006c01682c70e8618bc171873f12b61904015c32b005500b61ee87ab07ce04ec3c6827906f22b82015c3cf04b9006e1668005059e1cbc16382cf059a00143a183890c5e04ec00d873f0ffe1d2423184db094a1cec04980030ea60d7c52c840e80370b3c1668005003600ac00180930e761d4c16382cf059a00143a1838b07ce18bc311819b081e0c0430b835d0b1d00ae00d82cf059a00143a9835f081d006e1668005059e0acc163874304aa1e3400d8003050a1d4a00dc2c7059e0b34002874307ba1eac1c583e70c5e188c33e8ae1030a066c180873b0c2e122c2aa8085009500163168291005a006c0028cbf195a0264006844d008a019402f81a7000601f41808049005601d4086821101ca32e443a407d800606143da87ad095609dc61a4075945600aa032c045000a0a4465f8cad001a006c03288b91039019631486230d4e02442294045800a0a4465f8cad001a144c67f8afb0d422072015c30100920df408681170fce03dc25a400580ca0a44002814300361aa4016862f1a420b34171802b0c32003402f82cf0c52188c34986990dce17f421687b7064a1e4c0a58045015e0ddc4174065805a0a4400d80050c5e0b8c015814300be000c0d7806508ba06c2032cd5d058100ae16387df083e208409e800314aa14bc40e400580360a44163800500ca00ac02f824280570b3401686290c46006c01586990dce0a44002806500ea0b1c12187b7064a04b40a5800d07f601f41bb8d1103ae022a03ec2c70522006c00280650c4600ac3148243059a00b434c86e70f6e18b41be87e70eae0a343c9804516f204340d18479007900ae148801b000a019403a82c7048602b4015807c815b0c04148801b000a019403a82c700fb01f45088501079901f6148801b000a019403a807d1422020e09d84b680fb0cac3d940658c5e317c0aa8065001901d60168291058e0acc041805f07020c043d982c7005a0acc1fa87a4809708fc3db402b809206bc08681170ae221fa002c291005a006c12c8003058e01f405680050b9600ac02587e3006200b2015c0050b960a44016801b04b2000c056802b00630cfc4cb402b858e040a002c0ad00fa001403a8291058e18a431685c90642053c0a68571005600c401981170b3603bc081c1030fbd03be195886a815b01f4410829101de012c423407d800a0a44016801b04b22842002c075052200b41f583e10c5218b4002851d02aa053c01880330642106a002c29105660b1c016808300be0e0418087bd052200b400d825900060b3415982c70106017c1c1838106021d5c03a86230c5a01f400284a909660ed40d640058522017c1c083010706006c0168005015a0aba03ec3e10c5218b403e82390b92172c18c8c670af10c662598a8d085e251a03ac02d058e0acc03a80838fbe208412a881680eb020c166802d0522006c12c83eb07c2188c02f838107060c041468209055e31a4056851d000a01d425483b50d91020e2de8083110e0c640f687bc863318b42ca4083852200b400d82590d4a000c04184db196d020e166802d0dce31a4041879284b30b1c16686290c46024434986990dce17f412c87df10420bc6320881684b30fac1f0869f0f261474634414399e620b209ec6290c4602442be8692803700b414882cf058e096409e801b02860bc418c83798d4233fa18cc0030f7a18f42e987a5067e199a178c29104b2050c00d82cf027a00b426d8513000632dc3de405f80be1d620a1c01b04b20a4416786230122150c2a3869f01fe22b41e5828d011631642b48c6880370b3c1488259027a00b4314862d00361134178831906f20494096832102860f946348155011601940188033001a17f420dc5c90b32179a1fac2550f790f9619587bc86f3053c0a684c900ca147218cc2cf0522096409e82cd0c4618b465f8cad001a069c0a185550aa2053404287b702ee00ac10485c5021e)) (q (ReplayFast.packedGroup 6 0x20820abc37303cd023602a83010d0d00064438011108e1e6443c80230f7a1dfc04687f3000221bc16189a7095a0a24623400181d6125c008843501b20fcc47e8c95075e0ec401e870d01c61c1c17c839506aa288c00081f8811b00440f585450b3214ac41082fb0432087415383bd02ae17aa011c8470f7a221c00882dd0f3221e4011877f011a07ac2cc882105f6087404983bd01c600f2046c4930fe635e404980eb01c617e435a83af033a2974238820b011a21ba011c0110f3221e402a85550126208407183010ff2008c6ca87e717d617da16ec8470f7a221c0fe8207040a0b7402a85590fe6208418087f914e2288a2acc41302d61e3216ec8210efe1ef442388870ab20b745bf87f285bb1dfc16e886f040a081c0fe8011056a29f45118a8101ca03ac1a488790b4a1574108878c8abb0b4c0fe8447057e15742b0880b12d60f941e7808b033e00ea2b0cc93059e04a4194455d86621cac405812906490b760fe83ef03d61fcc16e85af10f115663de88870da621bc1f781eb08d6236c3f945558022081c3cc88790126038c0eb86b487e30fc43fc45498a9213e22a8c4730ced153e04988028a9b23d416f4549875605522a3c129029d150e0cb83ad083515065a2876e8a7f038c20a453d893a2eda29bc04f0a4514be0f585ed07a1148e1b1836101150ede23e83b509960eda290c3cb078e2aaa28fc0e30c4a0f2c1e3847d007105be0bb816e8a371c1437380ca8103020449044c38c4a18b46a942df834a130c16f4519825a05740cf814e8a2f0c040cd83868a27114c33d45118f9a18e21bcc43f09420eb40cb8379076d143e03081508a1b14a407282be8a0f01840aa425b82a2096c1924461895e0924230450586ca0822280c5cb0ba611ac2ca44fb8362246227cc24908cd13be2e1827489c308c4009812d0659137e092832489ab19b400144cf973a10ea266c487098705dc21d44b782521d4a244c453091112d6094872c818b031431844a9825a053a062c0c5065102be029842b00c202ba1b5c47509b202441b582a4892310ac057448d80ce09d2244c20115c111fe13b8491075e09dc64a8818815715e40558191011511ee01f8154827704ec28f414d82761482036c13b00d901a609d8068826f04ec09b4135827604d2037c14d00dd05460a8806e82a7054c0374191832201ba23cc51300dd11de288806e88eb1404037418d831a01ba0c7c18f00dd0186030806e80c7018c037419f833e01ba0ccc19900dd066e0cd806e88e71464037406780ce01ba22bc51700dd114e28d806e825b04b40374149829201ba093c12700dd0496092806e8247048c0374147828e01ba095c12b00dd04a6094806e887b19f4353436d8cfa0db221dc67d0aa910c633e8604884f19f42ac40038d32000a20dc68f0005105e3498002882b1a44001440f8d2a000a202c54700050fee34f8002833b067400143f98a9a000a1b2c36500050d9e1b3800286c70d8c001436186c2000a1fac54900050f962a7800283af075c001435f86be000a1ebc68d00050f3e3448002879b1a7400140e381c6000a1e5c65700050f1e32a8002875b18d400143a18cb2000a1bcc4a311a50dde3268002818f0cfc063435d856a1c7202cc41f00b1012e13d804a84c3077c130425783be095a16bc62f05ad0ce631e868286470b742ff43218cba22c20d0c65b03410a361e8828c83ab0fac0ea4013859a004a0b5c01115dd02a6054816a85eb193c17a42598b0e0962122c4ff04890c6610b881a814307b42ce403f814200fa177c49701d60bba022c50b00890bd62eb8cd481ff03fc5b58af285c7170419141d985b219ac0e781d8855f08d419240bb817601ba152c53f00050a3e28a87c8850b036c0668790848b1a842ae4043856e0cd402141e99a8e346c60c82d883b3172c295415f82be243a0d0c235082d065e2a1800282eb12c42e3400790260c62002c301000e065c0018175000a305c2b2417591ee0c044438601051e10ec47087e70e6a05d452d4005800e15941a1833900de201c68f81d903d20012003c8f70fde06840038887067e0cd41a08609100e01bc435847f09a9001e47b83010d42001c1c3821f900e0cc415341a18fde23dc1808113010e19f444386a1000e0e1c1d682a7087a0b8c15740878fde044c15a8301010e01bc4c2886b17e623dc4cb85d3087a087c37e408782261fbc0cd865f132e174c37e81a10c1202cc4358087100d044e3f782b50602000c14288870226066c306886b05ea210a089c2a50d3e0a14443806f02262f744034113908601bc152869f0fde0a1444384f1048a21ac2588055056a0c0417a83f702261d1c1bd87f90cfe0b646c6822d1a42073c35943198c02238439a42e398b60c040cd8a8b021a1f9c1c0804902e21d920d0c30103410a4631e8bf305210abe03783bf10d50a4626f806e851b0a9c1354287888212bc459415582aa01ba0a7c14f00dd04be637812e84f316240f0893484b317643e34239838a1722052c0f5014908de04988788403141c0374083810601ba0d8c50500dd069e35c82a7138e09aa025c3f90bba175c02541698c4218ac324847a81670ad419a80b3116d03be40880ef0006127c5a282010a1a01bc0d884fd0e4a136c0d38847020205a44654201968a0404465849f084906c62468b450202232c21f849f0a12) (ReplayFast.packedGroup 6 0xe1c1c083630de901460288807015620741fd80070fde0014059888680a302f4089886b049220740b18007021603c4118871300a20c9432e812515561bd4033837d0dee0c1a085c11310d6092440e8163095e2b0c5c08114817b044c4358249015620741fd816306920dc40af80bd0ef60014443863d000e05d43f740bd849212bc27c810b022e04440a783c3017a27c42bb415f8a0e1d62089c81d02c6044a0aec12504b5045627080f1829e0554094815c815720740b1811510d6092407883830dea0a8c0a7815502e615ec05584ad007d042e12484af0a9103c600387ef000a221c40e816301e2201c08a886b0492042c1a4864302be1dec0bacbcb10ea128431b415f849212bc27c8579029e05540bc89f109a60eac18c8426822b2074089c005110e001c3f786090f71042e1a48005110e001c3f783350c860adc29188df0a1d03c640e8163000e03c4085886b0492141c3ac83830dea129c31784610075042e40e8785000a221c00387ef02160e0c15387b882170dbc12e40f182c6197432d8aab00ce11dc0a8831f024a1072014c4170706007e20286f4800b207400387ef000a0f34350801f00520cf45ea877b056a024c43a87b906020174435843f094a087c16c405d8932293a014c01f000e001435083cd0fde00a424f874b01ca024c325887510d606944214029800a0f34350877b0f72024c43a801f005221ac0ba884280530a9c3bd80070fde126406e84eb140a073c6e18842803f001435083cd000e1fbc15a809310ea007c02e80f105b6272c014880681e3040400387ef04660a6a014c65301e219e410080070fde0014350805d003e038406c892d093e136c229845915ca2aac2d6802881e3007c00387ef000a1a841e6805d01c2210c049887504ee19c404b85e90816100c1fe83c9008228040be8154812f16fc2de85a480bb1dec00283cd0d42024c3dc8301033621d45048842805f0c040cd814f024a1f9c186401f800a001c3f782b5079a007c0178a7d05b621ac02e82d9012e201a074c2cd09c1007e00283cd0d42024c43a80070fde007c435805d100e19241a786370946210a02ec4730ca6328c14785db155604b4010819f0eba0b743e6401f800a001c3f786a1079a00bc24f865f01b224b400f8807069e25ac4c380e9036a039c0c38ba70d55007e00387ef000a1a841e6802f01b224b40e7849f012621d432f830b0ca60d1c37c86c10f720a9c390805d15561114100812d09b2328c294802102fa042c5eb801e80bb178c246402f800a0f343508093000e1fbc15a865f0ef60d6c02e802f100d017635083cd012619241a7896b130e0d4c585852d0b1a057c18b81bb04521bbc36b86c7058a03c2017c0050d42001c3f783cd01261dec0cd88750f720c0437e83490eb216a4027884301ca12ac08a4021825a143c0a8875904c60c92002c0070fde1ee4002802100ba044c5ea877b0306201c04985a310ea21ac12781130042001c3f780050f7201745ea877b0306201c2d1886b080e024c43a843f094a00bc2ed8b91155508ce2398a1f1085085653e886a80bb101c10a805d0ef60084002864b0225085600387ef10d603845c885db0465044e0108005012621d43dc84070226210c1288277042e00f401c82070b7a10c2089c4070bb6178c55586510981008610a886b0042044c3bd80070fde0ddc15a8677164611ca10ac1130ef6001c3f780d911520086089877b000a001c20387ef042a0cf42ed85e315562e444358333004108561bb8215000e1fbc43580e1072d08562aa80070fde0cc4403835f02261dec06c8377000a1ee420385cb0fa20ccc43a83ad125a157420b824d0be216f426183e5108618442f487e70842100c1bf82770f3208541e4433381b2127c0b3c0eb0a26273c4c74113800e1ee4089805d8f72060c40380070fde0ccc0b340058f72001c3f780050ef60ad402e8a7d10d61f94421405d80ba001c3f78331067a201c2b1c47919fd15761af84148a2703644f4442389fe06a408142838a46105a127c3010202001c3f782b708d2129421f85e5043f22a40e7802503a203343578c250be61b543f38b871b0d059e00387ef0306087c28b40298052001c24e87ef15fe0744126824f0f22108c3918cf90c22059c0c382830d59101e5c4851310d6101c55585150cf5144e2038aab0a26325c40380070b461fba203c6510ce90176122840700ba2aaa2acc4790ced001e00387b88aab0ddc2604007903a0bec0034455824a053a21bc3a101c6105a0c0c2c7004505fe22b806702a9023e461808e82bb018c39a414586be0c9a090c15d024a022a047c63d093a13d40698a8d0b9a17440bf843708aa2c2430e81810dba042c090808f028915160cf808a8a8706ac5c644ef855a148a1b3c3a106ce129a011c3a106ca008a260c6750cee321c2ed82011555129e0928328892f18b4577847185962b6a1f9c4050fcd0e360cb841686e713bc13542dd8c520a3c23980630cf2054c2ed812d0019082e16782cd0e8506b6071819d078e08e40d641078022038c29585eb033a0f1c01c8543076902360318154804708b41934001910e00443de8847004602343bf800103fa081410587f30b5e21e4253821d020e130210ec44704220e32105c7bd03f302340008205108e221c0f5816b10421e3417d8c22811b211c3de8023011a)))) (q (q (q (ReplayFast.packedGroup 6 0xfe00280110f4a14045464037807e050c12480370226181c0f7830b0f5907be3d287dd02bf0d7c0af4113800a0fec080824900fa058c0f783fb0202044c01d87eb0fba0d2469c4143800a038c08080110286181c13e89a706161f741d0835f04160ca43188327025a0a2411d81db1419050e002830d0f4a1f8c1ce861e807f001416e824902c6050c2e986c3007e0c2c3d3814f058e04a46a5403f800a092401b80110f4a1f744d3820b05be0ed43f582f90692053c6648155024a04a40968327007e109c3a1823b0aee10340ed801708b627ca16fc005002212846968638806f00143e584ad006d050e00281630492050c16f81ef82ca0c2c0ee81ef074e1cba16fc0050f4a1fac3bc889d0fa600843ee42dd8202024c16f84c704fa0c2c3f582dd0fc50b7e16f87e3061b00540d342df800a22341f782dd0bc2176416f430b96fe001213ec27d0f490b7e3da852f0fd50b7600282df03620fa2138c1b115a9051e0c7819f0dea1d64045822d028e09c216ac7a50fd6045e08b87e282f319dc100817882bb057437a402f89b600ba162c155029e018c094873e81cf10bc2bd4047913a0d344c388ed165a039c02341e383c61fda009c65b00250abe56180e9055d0aee22a86f4856f0c0405b42af82aa119c0a7806302520e22151c155029e018c25b428f851e1fda14dc4cd09010a4e045822d06490a3e44e835110310a3624e8bc1075e0be208bc9010956045a145c293086109fe2d280970f320a5c218426f84ee09ba13ec0150c1509be1a788ed130e05a4286425b870e0dfc0cf875884a309dc0e0424f88ae0e940f742318362134c0a7422f875a0f2c1fa8416834f2384691401585f600520a3c147064902a611782ab04621bd2051c5230701027e1e882a705f617d41c3835f0a4602a404f80a3051a170c0d3401d81c600740ce80ca80cf066c3f9830100ce1bf2126c2a70a2d08ce1e683770aa1045e02a8233022d091e0c78544846b0e842ae42338e8e1f9c1f842318a46063c1c0422f86fe0e1c0cf852282db0e841af855d082e0e041bf816d0ebd08ae423883d04530cfc3aa421f83360c041e6838109de145a10ac2c9071107964d5882d1afe11920ddc2cf096906de071844507ea09dc245418d831a049c0a7415982b214c44c841998332063404541b59b42300417541a5825a054a0c0c1d70a7d05f63f38405082d057e1fd815f07e604f20bccc8705a105d61d6838c82e70a9c09e415f87f610da0a4c4db029d04f60b18382826f1b0c3ee411d81c60f1c0ce841481570fec0d482fd0155046e1fd83a1058e105c3188329080a0a94221813680fb12840cb837900fa15e200fc3fb06be06044758383003e10da08ac35f0279044e1fd835f0075042e152857a81fb0f4445e402384d20d9c011800901160184215869681e328943fb40c9938e09ba05ec2d50cc2186a043c33b0fed00d6292877e800f0e840744005806a001444380070fde021c3a2877a810f001c3f787b9000a221c40e80350682021a028c5d30cc500d602880070fde001444381fb0069014600387ef000a221c01a80510ef618fc05e80c90f71035636185d50b9e046a064c81d0492058c1fd8005110e207401a8607100e0d7c0a78383024a1f9a05ec0070fde1dec15a8005110e00d419f821480a32074028803480cf0d24123852280a3001c3f78005110e0cfc089403580ce00d402880050fd9019e01a80070fde001444380670166201a033c81d00ce067c0c7808b0dea066c0038759045a0dfc1928129028e0c1c08e86f70e69019e0028887006a18f400387ef00ce201c15b8335017a1dec16c8a5505b6136c06480d504fe265c0a7811902e60c5205ec0f11039019e01a80bd103a0014443878500ce057c3ac836f09b606c422b8aab00c208d429d827080cf20741c1810b0dea08c426f4035903a00d405e8051000e1fbc002888700ce066c1ba837b033e063c3bd808b01fa201c15b8643066a22dc4b8841117720aec5d680d50f2218740db86dd168103f61d08713045a008c19282cf0292051c416882704d5019e0028887000e1fbc07e8067116e201a07ec81d00a2001c3f78005110e019c40382b70c860cd4078877b05b2032406a86691772136c276814f02322eb418a81b70f2103c60028887000e1fbc19a811280cf207405e817f0a420144003835f0e2603c40d8870115561cd411a8063064a0c9c09286230c5e1bd40f2837d04e209ac18385bd104e000c23184a50aa500d640e8115033e063c04586f50a46066c0028887000e1fbc01a8807066a0adc05e82d9039e2aec2e5827504da051c0338063045e0a4c11585211556103c39a841507ea188c07e88fa822b001444380070fde00d440383350c860adc08a877b05b219a416d802509b603240a7811915760c4418a827d02e706dc1454115800a221c00387ef006a201c19a881d0227021c3dc4035817a20741d0835f0e26042c0cf818f0dea022c1168023064a0b3c0a481470e6a20b401a826a821702f440e838301e206c422b86f51556049415740bd903a014443580bd000a221c31e80070fde22d414886f2817b21ac40e8051000a221c00387ef065602f45528806817b0144002888710d613a400387ef07420d7c05e877b053629cc29e81cf0b961ee430482a7033e063c1c9826c817b1c4c0cd80f08157) (ReplayFast.packedGroup 6 0xad4066825f8772050a118c0ef006e003c139422d839e26ea077c037001e208406d81fb01dd06ee0e78a0682ff172c01840ef8ed62084077810f880e1ea2077c63d06f60a3c3a28249084a0dc440c80e917960a8c1a480bb045a0c9c15487ba81b7024c40c80ef1021003e0078000814f153450f40198022050c14e85bd04e217aa007c019006e0ad400780a7039e26ec066c1cf03be07cc144809d08c1029e0fd837b095e18f400880a70682108412c88a901b603341438a55169e2ec419d84f7051216b41cf400f806e0ad400c8231039e26ec0e7825f0336024c15a81df03e605fc08782d9066a003c4bb880303761cea007c1f303be0a2420384a5042e03bc14d8463071609840074231806e07ec01b8bf3012600440878119853a0d4c19d410f833606c410d8da7029e200c5628119044d003e252821701ea29d427d810f087601ec00740198032000210dc441025a08c45444019803207ec01b401980320002091c65d07b1006601b821b039e00641a08b1d0ba2173416c82e1169e0ae41424019843600640ef81f30512172c1308412803300dc169821b080e0c1c0ef84150022093c41380190492058c212814f02aa0ed4095812300c209940e0833b0116314c1be421b806e105410d87ac88430ee410a401985a60c1c3f680b3003110760a387848437004417483ed054e0f941a985cb04360e2458e80568833004419080950ff5086e03a86cb179210c202bc3e506a60cec153801105d206c4095814f031e067c02b808b040e086a20ac03f07860dec2e581df03e60a24209c981151910462058388800b1404002440f892e001210ec21d0009055e0ab8004820f041c002404b809600120a5c14b00090bd617a8004881b31ec00241d983b2001213cc279000907760ee800482cb059400242e385c60012205c483000907560ea8004801f003c00241f383e60012203c46b000906260c4800487ff1c6400243fd8bbe00121f9c6d100090fc6237800487df114400243ed8ef2001212bc2570009077e0ef8004871f0e3c002425384a600121f4cc4700090f9630f800482d705ac00243e38fa600121edc3db00090f66227800485af0b5c00243d188960012161c2c300090f262ad80048787223400243ad9172001213dc27b00090eae2da8004874f11b400243a58ee200121d1c3e300090e76449800484230844002439998260012154c2a900090e5e407800487271ad40024011802200121c6c59f00090e1e2068004870b17e4002437b87de00121bbc59700090d2e1a5800486eb1b340024371999200121b7c84500090286050800486cf1d6c002435b8e7200121a9c73100090d465ca8004869b10e40024347959600121a2cc3d00090cee4ab800486470c8c002433388320012192c71500090c7e6268004862f1604002431597520012188cafb00090bfe482800485f32bd400242ef94960012174c9a700090b7e35f800485bb176400242af8bae001214ec5990009076e0ed800483db07b400241f583ea00120f0c1e100090a662f0800484fb1774002427187460012130c591000909661d38004849f164c002423b8b2a001210ac59b000907ae0f58004834f0e64002403f873a001201bc037007e069c3bf41bd800a00442cd81ad12ad069e3f9809b108d061604a880a81370a74002403f830a00dc01f876b0f5201de0028011134e0bfc0f584130b320854174403f830a00dc0de803f000a0bf40d38be305da07d42e986c3178500fe00280e3002200fc2e986c300ee1da201fc005002206d43b4803f17ba026a0dec005030a00dc22681bd047612bc2bf423b830a00dc11d81bc814b1294052423b8126082e00282fd089a23842bf81dd05da12940fa873a83e3001400889a703d6104c3008526837b0c2c3b141b58e3600120c2c0370ece1e9400282e30fc504460028217094a0c040cd85f302221fc43f380f5040e10620a1c52b0009046e002846b054e0c0411085370709029e0d484af0492053c46282af13e2029c2bb40ef800a004413f888c806f00dc41087f301de1ef2089c3cb054a13f422083ec820b0014008810481df001400889a703d60bec23882e8806f00dc07787de8203181c3fb40ef8f52001400889a703d606d204dc00503ba07c40b2871901de190c04d82a909b61ffa077c0050e322f0c12c87d918f6178427e8ad480ef001416383a105d606f4318403f800a07740f881650e3200fc32182a90ffe0e2426d84e30cc900fe00287190e3605940ee88f904b231ec1278270806f00140088037007e038c07783fb00ee04042e983430226046c33386430f4d046e1af811a822700143e5801103d604162cc83a3020d040600283fb020200440f8809f003e05943d38643067619a433384db09ee13942e585cd09c60d3403e87d907b20e241a287b50dd606cc1648cd105320bba03bc00507f6038c00887a507fe269c28080770fba0e841af820b02ea105c31887eb0a5210cc4a740ef820203bc00a8d8d034d03be00287a50fc60e746c6861e807f044c01f89550aca00143e580ef02ca050c3da889d01d61e9c3e1872f04c2172c5468105132d050e00287cb0022128421f8351042e06143d387c3058e1cbc31c8a6b1a5500fe00280110f4a0ffc01f89a70a02136c4cb80770fba041410580eb05be1faa089c10109e200fc00a8c9d034d)) (q (ReplayFast.packedGroup 6 0x332040c00f0032038c03e810f014e0f3413d8011007e0ed4077827d055e0b44220803d807a0204066403f806e00fc00740a7879a09ec11a84c51722029a087c00f079a038c01b827b00ae00440f882e305d2060c10f83b5190e00f40368039085a0a5c402819d0a46022c16883f9082d01f60078019079a038c13d805708d2082c03e80ef04fa0abc16880f58a06369a077c00f04f619d2068c01104a20dea03ec01900fa003c008827b00ae12941e680e3021e08d426280a7990e2c0a03ec057094a10fc1a2800f08d2082c1e680e3006e09ec1718183043e321c216806d100a148c117811d05a10066007827b0a7201f41608057094a029c03e801900ae129421f882b0f4d027641587dc80fb0064007803700ae1134171807d01c2027413e82af01a2024c41f40d180ae07c413d84a5042e2e74168409d80fa36740a1407d80ae07c408f84a500fa2e7417c407d842e015c252801102860e1c127882714ea17cc2674019801e09ec29c80190582003c13d8539003200dc02b801105c60ba40c183b500fa09f41578671085a027403688050eb20344049897681a300441748037001e09ec09987cd074e0a2c193409d84f6066c0f2821b067501f600882e904f6015c1c38679049e140c22e838906760fdc167812e8033015c00884a5042e10fc08783450031013e21e83f0806f003c1fe83c307e61eb200cc0570022129410b87110535003e04e87a9013a208400780d1006e013c0718057140e01f40e781950032028e103839280fb0044174805705c612bc0718a07039e006403e829d07261b8c1da838901ea2aca04ec00f01a2027402780a305ca1ef2051c05703520fec18085430145027601b82d301a2013c00780ef0f5203bc008805701c612bc08783a107f606a41af811d082e060419d8405013a022c284842881a3013c00780d1104200dc08885d3022504463d480ef8742038c00882e901de00640ce81db051218c43e682cf06760f742f5824e81df004401c805705c60ba437180ef07690346000804f001e038c068803705ca363402b82e3002204441da803903760062068c04f001e038c1af81350f5a0e840718057002212c41e1837b038209dc1f4838f0c5e034209acd8d00ae0c041718011033604441be83b5070a00e4106801882330a6416e8b24809f013c000410f88820c84091834507cd013e01b800f009e043c3d48011000a044e55d87f6821f013c07187a900220ba420383e50bf604641908388820b0a9427e8578817f073c0a1402987f60e841af8028809f013c05f87ac81df34dc31c40cd802200f45ae8038817f015c258837b019a11041f4404f81c6015c008830105d2101c15381190442086422083cb009e081c10286310a46022c3fc83e7018602fc1fc817a81d309f41578d5081a30e840ce84d5065d02760fb83d080b307341e9826302a1015e02c8057013a1d8c3b7801105d20e5c16183a50ed90276226809d01d2038407780d105a600fe01f837b072e0e744d581f681df113407080e301de034645480d104662042077c01105d20dec16181cf05120b6415983c881d3038c07480ef0f5a09ec00882e903d6050c1ba82af067611045a9841081df038c3f180e980220dec074816b04f207ac14481c107920b2c1ad40e9878600fc4d582f8813b0ff41e1881100eb0f341f8405780ae000202cc0ef00b201d428583c3075612b41cb82af1b0101fe188833a80eb09ec29c881080b303bc02c807f0f590166077805900ea073c2268093013a03845ec409d83b607ac00882e904f61d0c3f582170c720b3c04a87dc80ff024c191407581de0dd4008823b055e0cec1bd82e900b201d43f1844d01c2140c220827b0022024c376883f0a221fea03ac375002208ec157833b0a060ba413d8075087a19da03ac2fb0c0223841c4405980b2117c0e783fd07861dbc1f987a5125a094c068847280b300441fe823a80af197c01b80590376015a02cc057039e016401b800f080e01d41698307056a20441fd809d015101d61d580cc80af0164007803705a6015c03a83050f520dec071801105d230e414e820504e20a241c4807d076a0ecc1bc851f017e18c203ec0e30022006401c407580ae016400783fb06f6041202bc037001e016402b837b1021015e1698057068201d445480d10ec501d61fd80e300220ba408c83cb0882044c27e82a50f9a105c26c8363018604d202bc3fb06f6038c0088249015201f418383b505d20f9402b803d040a0e2202cc03700b201d40e78a07021d01d601b82d300b20c1400780750c7e1daa03ac0370ed61ea4520837b00220ba461c8119040a01fa02cc037056a003c0718059039e281c16c81df03e60d0403a807f019b07cc0ef840701c600440e0838b06ce093c19d83c7033a02c611c801c80ff0a241e581b109f60f9c25c812b07ea136203ac1f303be0a242038011007e0f0c232829905ba07040d8847c80b300dc007801106f60164503833f0c7e074c5dc8763018e0ba4058876d003201d202cc05906820cd41bd8a6d01c6004403f829d023209641e584410c621f343d3407f86f6004417483e500ae04641c483cb01d2155a02cc2b500b213c40ec405986f62ee45d6807f0cde1b843d6837b00220ba402b83e506ba06cc1c4400f801e20840778037001e08c42578059056a0334116825e819b) (ReplayFast.packedGroup 6 0x36a026c117023d00ce005806907fa0abc13e803d04f6024c026811f038625dc02e80d9040224b44e581cf100604b428c83750f9a00cc0a9404d801601a404d83fd055e09f401e84990fc601740088217012a1dbc39287fb01b22e4c25e8445040204b4496812315120744026851b0a5214cc3424069801601a4160800b00d201f601b87ac80d300f41c3838d00220bbc1c48143039e01a418083f304f6003c049807d023e0ad402e82d903360cc433c880308020b3c09483510652015446b407d871a09ec007801106320d44200867880d301a408f8bab038501a60088217088e02541e482cf0fba2eac3b4403d801e1fa40b0803d013620f201ec00f056a1ecc1f9814301c22682005c00b104200f400788170c7a2abc2e5803f0f5100f6007881710421f7c3d4863d0c822abc2e583ec8017000401e85cb00160b4c007863d155e159a01ec03d000100fe0f58142807b002c008863d007a0bf401f8aaf17ca299c2e9845f05420e2410a403f85a6003c2b3403d8c7a002c01e8aaf0ba60c3201ec00f1206002e007800b01a2002c01f803c80af05fc000403f8b96003c040809b045500f6005800f017200f4005800f007e21bc3f9805d03361ef418087ed104a19cc1c0403f801e00fc19f85ef0f662fcc0178a54807f18f400783c50fd100f6007800b007a21bc3bf87f301b202fc496403d801e18f41e280c30fd1002e01e800f007e029c005805700fa1eb4025c00f080e0a9c18083ef0096086468283e10191015e03e80770f7a003c02b82911079015e03b87a4801700f4007800b007f172c14c82dd02322a3427488288017003c04e800b00ee00fc3de8a3700ae13a42f78a1b0aad015e059880080170274007803d002216941a5829701d2015c1bb83e100160754192851d0fda1bd41558069031e00ec0b8814e81d3101c15383ef04da069c2e280c0813b01f44238077060e1f8c5f987ed083901de0078407054e01dc1f7407d87da00da01ec3df07d601f42f5807d0b9600f400787ed013a05845a48236813b026c04e809b0b96003c01f80e9108d02763e283010f5901f601e800f00fa0274068c11f02c208dc19f85ee813b027400780b9807e0344437880b00ba02e2068c33f17e617bc05c8800813b0fac02b809d01a2211a02ec33d00b903b632e844515ce064c07b854b026205ea06dc3990c1e0cca068c63d067e2fcc0cd812d029219a203ec00f00fa029e08f8161046e17bc19a82910a9d012e0c4804a80fb00f41f583df00ae1eb4025c00f054e0c04025403f807e1f72025c3ef07320ea201fc2170022025201ec03f09b600f42e58a8d000100f600780110096029c10b803d014a030c0c2403d801e012c053803f07be04cc04e80db00fa00f204ec00f0fe6174c040407d801e02840df8358809700fc26d800f00fa012c0e1811f013a21bc289887880970fac02580570f59027626d832b035d01f6007803f029a051c1f683070fda1e1201fc3eb07be00fc2f5807c81031fa45a487f280fb00fc2e5800f0102111404d807d0976197404e40818b9628dc0e1811f010200840748236804304b4010819f031e1d64149407d807e172c007844500fa026c25d809d813a0344074c63d132e2abc54e409b802209fa03fc00f0022101c13f834680fb111410b87ed001e004431883d90f9a01fc1838377097601f437a825b0fc62fcc3de407f801e00441f28211072234143f1807f034900fe01f809b014d036e06187bc81a320ac40540c38c8218fc3ba40a78386047c31f8236813700fc00783df088a026c268865d014a003c0088351069604fc15f40a58fd21fcc03887dc8137003c1ef8011013600dc1a8409b842e0044222863107be003c0a18387049e0d440f683890b4a1f3406185f109b214a43408c2916e502065f98d590e9501fe5fb8bf312c901f62a5816f090901de682827480af00442d2834b052e004421885a480970fac0078011080e0a9c1f7827504da341414585a4807f0fb416083ed07be00dc01ec011001e0d4201bc217002209dc0e08142803309ec074400f809600640078057006e00f404d8077076a0294432805700ee0294071803f067609ec23281e508860dbc13e81bc807f09ec00884410a062d4c1e4840b081a0f9a01ec0370096038c00c800f04f600fc1da807d00fe00f428a80a505a200340408d50814b004415781ac807b01fc025800f01c600f4317827b0cf20c4413e8d50807b00fc025800f00fa00dc1da80e304f600f203fc03f0096003c03e8037076a038c13d8441007b004401e407d8032012c007803f006e0ed4071827b00220ba41c28039040a067414483c900fa0cec1c6827d01020b4203ec04b01c6003c00882e9006e00fc1da8385040a0a241e4803904f6140c1f380c30fc20f3c33b403f80ae0b8c01f40378096038c007827b00ae0044252843f068a00dc1ea840b0b7100de02b800f0022012c07180f500fa129421f834504f618e400c8037010201fc28a82d1055e06742e480a7035a072418180a50715029e0088387047901fe03f8ba281030b34167875280fb015c17180d080970064007807d0f52015c07680110102012c0a18387104e093a040c28700ad01f600c80da809709f41578ae08033003c02b8019079a01f425781a9020a012a03ec01901c6015c03e810f0102026c5f182c9076a))) (q (q (ReplayFast.packedGroup 6 0xca012c00f0c1201dc54e88c68047003c00887e90ece1f741a7828d012a085c3f5401b8016001c00d802303f6211a011c0070fc5006e0b1800f054e009403b4007801e002c01380310fbe001c01181570002006c54b82b5001e205c3fb8819086a0b6c06f80cf081206e44b84023952e0ad4007889b102d001e0088043000e0004007801a800f0154259800700460b3c10887b080871f7c0078817056a010c20f889a8087003c40b800700822a8c3ef88210ed6101c15a881701b229f440c8317125a265421a80bc8083038c008819704ee087403940318016009c02780bb0002057c01885d3026e0ad412a800f00670354400403187f60a9c0b980af0a45009e007800b004e1f7c41080310fee0d3c00d80428063003c3ef8821048600c4134801b0bf60a8a018c00f102e00443b58821056a18f412a80331032084403f83ec804f002c0b1804d004e0104018404d82c60ada020c041000207ec3044041801e00444008775069e2f2c433821704ee169a018c7dd0fe6003c01880a5031100c631e800f0fd21d9c019802d84de1faa013c00b004e00c402b80310016009c01687f301361fac0b1863d00660adc3b34033891e10d4075898f051a297429a83550762062c38680d716ca12fa018c00b004e00042e980310016174c0b18a8d09b602841c385470e8500b6007886f03f61fa2013c163001e0fb4153802585320b74000802107c60974414402188ea008200bc0e300220e84318800f004d0056071800f00220e841af8145018a07141a5400b8016038c00a8017004a1ea401f82af04fa09ec008831315c220443b58b53001e205c0b5847f0ea608141c24025804a00543d4402783ba0b5c2238129018a0cb41b28505003a08fa012c017002a07ac0078817002200b44104017801e005440b800b00221f7c00b802501ba01741fe892d120e073c1c88214804b1ea4408804f0fbe038c0088211072e0fcc0078817004a1dac0cc81571032009c5428391049e0dd415781db09122b843a9812b029d009e0cc83f3056a003c40b849909b61374273831115c212a43fb833103d2346c4c68bd909ae07440a04025801e205c00880d908fe272c1c280390fee07f41028a810ea60d242b04017802a003c3ef82b5102e004441087a904aa101c01640158016038c0078011004a005413d83cd0616240c33b83ad190e005c09d8b5309961324205841707ce0d8c0b5804d01f2072c25d83b7090e2be441f4017802e1eb200ac027004a002c00a87ac805f117c2e58142805b0a7411d83910b9600b200ac0e3002205ac01e8499005e005401981e103820ddc3c683af10f229745f280eb0efd00ce20782ea802b0e6c5e182e705fa0052017c01108be0e8c14e85cb072200b420783fe805b12642748a5f155d009e18580258016009403a800f004e0ad4016802f079a09ec1d68c870cee0804581402f80ba1eca00bc39704f60eb433b820108fa005c066402d879a01d413d800f0022321c0168351055e00bc02e883c805f0f3413d8c87005e19dc100800c805b01d40078011042200bc19e802d17ee0b6a016c301005900be1e6827b190e013c07183ad0cee05e4100835f046a05b42b0847d002e0e141c4820f06e9009e0058027004900b602787f901c600440ab8055021a0f3413d80ff06c605dc20b40278f4a003c3f483cd04f6038c0278c87004e13ac36987670ff21f8c180800f0fd209ec008821102ae0b5402a8a850722093c1ba810d05f2076c07f80f307cd009e13d83ad0cee08045714025804a1ef400580250f4a009c3d689bd09d2286c15a825506561e9c1af800706ee126c0cd815d04b9009e00787b3004b002c012802f0066009c3208000804f126402780110fe61f8c01387eb09d20e6c18a8343150a26540ac83a106be0e442e98aaf0c2a093c02087670602066c02a837d021a0ab40d181210b860724016404196aa27fc07584bf0d6e07fc17b40338932013c020803310f23314033877f01b2059a027c0e303ae028a020c7f30fd613a4542839107c9009e24c87f309d21ff402d8a610db61c240138394805f00bc02087e31b760002020c011037e16940eb800109d2174c6c6866b04520c541af856104221d0a017c499005e010403b85cb009e16c4000404f800212642748609176e066c06c876e808300442d281d7000200ce2d882470c1100be3f987e3069607f41f685cb07c62abc0db8615150d0096007886f001e1fa415a800b01c600bc433849300660cfc5038bb905b6009406380fb199a07f41d783848067003c41e82a7001e219c071801103121dd44ff88e905ee07f414082df070a032c02083af077a17c45e38109092a0fbc0c3855f0b960a7c308402f801e00cc31f85d3067e1dd430386630cd600bc4004033856a003c1f6829905ba20a441e834b156a06da005c03300161ea401f80931032026c408400b801e00cc40b800b04f61f7c027805d087a19dc1d68488809b0bf40fa82ec806701340194037813600da026c30b05820c2c026809b0f590136185807c807b003c3d94033801601a4019803d002201343d6827f0581013604983fd055e09f4008804d00ba02044bb8201107e066c180821100aa25fc035807b17fa0ab40ed837d0e7604cc1b6406b80d6022c0938150810301740088217012a055c18087250ff6106410080ed0fce) (ReplayFast.packedGroup 6 0x2634d80e304f6105c08e82a505a1001e34d827b06be05f41c140038016000400180070fbe1ea4408800f056a205c32f80110422004c00487f7069e0cc453e803503ce206421a822705b602d406f8d91044a16343994013801e205c06e8a6e80130044108839704f611e41888cff0cf22b84099812d0f9a0f9c19481db04061a2c1b586210dc5001e00580010006003c0098007000a1ecc004801b066e0efc3d240098d4209ec64b8cff190e007a003c65f001200d40d48003072e00dc25980050d42003c3d9800700360af41a78649066e25ac59688ed061e07f42f88529044601e42bc82f509fe11f2003c6a119fe001c1d6848f0055002600487ac800f00143508cff000e0eb426d8dbf00bd004e00580010d42000c007827b0022321c00981a903060c0405b8351055e06a400286a1002e006c19b801f077e0d3c350827b05f2108c00a401f855e13fc392401b84961f7200bc27b001e1fa4070805f10522004081834f002b0ed40b486ec8027002c00080030a4a004c0078005015a02243f140138a4a0026001800f000a02b404480070fba227401640078d42325c67f84ff05f10016350827b0ab1000e1f987a90d420fc2000c001001e001400580070012005440b800309ea35cc0058005000e002400a80130007002c00280070006002400a801b002e001400580070006002400a81010035005e16380168037117c0da81650d8a1d4c1348063011a01bc23a8477027200341588372802b0fec0d480ab022a174c17e8be514ce0bb436181f511f100260058005000e000c00483091b3e181c58b82e703ea2f0a004c00f1206005427a8d73001e240c27a801108be007c004854111861da40698bb705fe1b6a004c6c5001100563d6816b0036174c3618bc3002a1e9a00dc16307f6038c00880090592095c1e983cb054a11d4287828280130e8c14c801108be0a741a9816b01c603341c4847d07962d4a001c00503d622f4007800b000a001c0048817007e00440f5829d08060e4400184f5150a206400d8ae105ba025c1a1854114c1006e007881709ea00440f5829d0722038c1e58445081618c402082c70a82021c5304003801200fc00881eb053a100c071801b0bd606741e3801d0dc600e40fe8021076a065c001834902b60bca010c01103d60a740b58b190711006e02780bb007e00440f5829d0806038c1a98ae1079611d45a9801b011a0f9a00dc03f03d60044164820500b1002601f801103d60a7420183fb05f6027c0838bfd004217aa003c00700121ef2009c00f102e117c46180f080130014003800912aa00f427a802f15190026002800700161ea401e80090ba6058c009834d00e22a343d384db0a8d004e0048071144a1e9a004c01108be0d4c11d829d0b96100c004845f0c7a289458187630f4e12f454684f3008d002622f8d1e800f00140fc8005000e003c01f85cb195e23fa003c00500160c2c00788170c7a00fc0f58011053a100c2e5800701fa0d4c3b58ae1077612f4279804703c5001e01f85cb03d6265c512874e800b001400380230036001c002800f0016004c43780dd0112003c437804f01c6168c41080091015004e0058341077e01440078817009e23ac1fd811b0025006e00380050036008e3de800f137a1eca00dc001001e001c002801b137a205a00dc007000a006c0fd82a7080e003c0088013060200c200dc007000a25540c4800f00272fdc18e4007800a002c3f980070fbe0fec071800f0fd213d446187dd07420d7c6b98181001323ac01440078f4a00143f9800f0fd213d464d800f0fbe1fa427a8007151a172c03b40078312023c3b34005800a1ea40048007000a004c00d87bc8043148c08e401b801e19043d940138016058c1fd800f01520c1c01080230026006c2bd84b308f5008e23a847701060cac4144021802206741e382dd0161006e0b183fb0af2004e0b183fb080a141c37a85230279001e00287ad000a1ea40048007000a07ec3de4009800a1e92003c00500161e943de800701661e9a003c163000e0cac15d825c800f003c0088009000e11d423b88290342004c2f8833906921c040a5873e800f003c0048163000e050a004c29905ba0084414400783be0b12002c00b000e006c01187df000a208400782f0800b20843ef801100122a5c3fb8643000a199a004c7df009e02ec0078009102d008e005801b009e02ec071800707f6008c180824d004a0ad403283b5070a07f417982f706920394109837e8047002c00d815f000e003c0118025056a009c43780350132202a013c15f004d00963f9860703dd008e005815f07f6013c05d82a7080e00ec03b852305320b74030826b018211d40aa401b800e003c005801b102e008c13480250fbe19044104025804a20843ef80b30fed0096007881710421f7c004c2430011008e007801b102e001c005876b10420c143ef8243056a190453e8407152e00240c880bb040e1cf2004c00f04ba002409281511a0a099c1f7401b800e003c005801102c6006c0118301004a00cc021880b069e0cc45ec81cf012a323c024831e808707ec019c301001e0044153840700630c6c1a340258fe61f74303830102c6012c15384070dfa0f8c10c829506da11d40c640238036001c0058023004a00d4405834f00222f2c43c82170129009615a8163001e18f4012802784aa)) (q (ReplayFast.packedGroup 3 0x7ac51240058d420c2c1228013075a2c0a001c00b0002000c00287a90d36004c071827b0022013c003800906d222946aa84050836067416884ff012215ec2bc8449085e08441e083e703b60dd2003c69b0ac60fcc007881704961f7a002c00b0002000c00380050f59004e13d827d1261001e00580010006001434d80e3072e001c004852306c206ac2158013041222840e38143003213fc085401380121a6c071827b0022007406582d107ae0d5a003c69b04f60d7c67f83ad02ea0112002c00500ea1a6c071827b001e00440278c8711d6001c00483630a461f9c0098351055e0b4427f86768027084403680530921) (ReplayFast.packedGroup 2 0x58001000600143d4800b0002000c002827b00220fcc0f5803f06ea09f4157800701c61a6c02780090482003c009838902d6003427f82a5082e22946aa80e6802709ec5a983da801f07ac00882c9010900261638cff09fe0062003c00b0002000c00280110626149400387f7012a227410b8818800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2354729 : (runProg 6 (evenMask 217) (s2354729,get4 s2354729 0) p2354729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h27 h28 h32 h33 h52 h56 h58 h60 h64 h74 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2354729 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z940 u3 3) u20 20) u51 51),(R u101 Z1936 101),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z327 71),Z4151,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z546,Z1437,Z2359,Z3612⟩,⟨Z769,(R Z1655 u94 94),Z2488,Z3959⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4077 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1022 u116 116),Z2011,(R u121 Z2937 121)⟩,⟨(R u71 Z364 71),Z1209,Z2250,Z3306⟩,⟨(R Z625 u5 5),Z1490,Z2378,Z3742⟩,⟨Z799,Z1754,(R Z2641 u116 116),Z3979⟩⟩,⟨⟨⟨Z141,(R Z4107 u36 36),Z141,Z141⟩,(R Z1073 u69 69),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨(R u65 Z428 65),(R u57 (R u27 Z1251 27) 57),(R u37 Z2281 37),Z3353⟩,⟨Z668,Z1519,Z2412,(R Z3900 u20 20)⟩,⟨(R u65 Z840 65),Z1855,(R u101 Z2734 101),Z3999⟩⟩,⟨⟨⟨Z287,Z4129,Z287,Z287⟩,Z1109,(R (R Z2166 u74 74) u122 122),Z3168⟩,⟨Z462,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2333,Z3488⟩,⟨(R u7 Z719 7),Z1588,(R (R Z2456 u64 64) u176 176),Z3939⟩,⟨Z899,(R u101 Z1892 101),Z2798,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z964 u91 91),(R u101 Z1940 101),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R u71 Z332 71),(R Z4157 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1161 71),Z2221,Z3245⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1445 u91 91) u124 124),Z2366,Z3635⟩,⟨(R Z779 u32 32),(R u101 (R u65 Z1692 65) 101),(R u121 Z2523 121),Z3964⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),Z2052,(R u121 Z2941 121)⟩,⟨(R u71 Z368 71),Z1220,Z2256,(R (R Z3316 u120 120) u124 124)⟩,⟨Z631,(R Z1496 u94 94),Z2382,Z3753⟩,⟨Z803,Z1760,(R Z2645 u116 116),(R (R Z3984 u20 20) u32 32)⟩⟩,⟨⟨⟨Z181,(R Z4113 u36 36),Z181,Z181⟩,Z1081,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨Z443,(R u121 Z1270 121),(R u101 Z2304 101),Z3384⟩,⟨Z682,Z1553,Z2420,(R Z3910 u32 32)⟩,⟨(R u65 Z854 65),(R Z1867 u116 116),Z2748,(R Z4005 u36 36)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4133,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1121,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z499 27),(R (R Z1338 u74 74) u122 122),Z2341,Z3501⟩,⟨(R u71 Z736 71),(R Z1600 u91 91),Z2462,Z3944⟩,⟨Z904,(R u101 Z1899 101),(R Z2802 u120 120),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4067 u32 32) u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u7 Z336 7),(R u71 Z1169 71),Z2227,Z3259⟩,⟨(R Z595 u74 74),(R Z1470 u157 157),Z2370,Z3649⟩,⟨Z788,Z1712,Z2586,Z3969⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4092 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1054,(R Z2061 u120 120),(R (R u121 Z2945 121) u122 122)⟩,⟨Z387,(R Z1233 u120 120),Z2264,Z3321⟩,⟨Z641,Z1505,Z2389,Z3773⟩,⟨Z809,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R u37 Z2706 37),(R Z3989 u20 20)⟩⟩,⟨⟨⟨Z185,Z4117,Z185,Z185⟩,(R Z1098 u150 150),Z2130,(R u121 Z3137 121)⟩,⟨Z452,(R Z1282 u91 91),(R u101 Z2316 101),Z3417⟩,⟨(R Z702 u94 94),Z1568,Z2429,Z3920⟩,⟨Z869,(R u37 Z1873 37),(R u56 Z2767 56),Z4009⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4139,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1126 u94 94),(R (R Z2194 u59 59) u171 171),Z3198⟩,⟨(R Z515 u3 3),(R u27 Z1358 27),Z2345,Z3524⟩,⟨(R u71 Z745 71),Z1639,Z2473,Z3949⟩,⟨Z908,(R u37 Z1907 37),Z2806,(R Z4029 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4071 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1018 u116 116),(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨(R u7 Z342 7),(R u71 Z1175 71),(R u60 Z2235 60),Z3263⟩,⟨Z599,Z1485,Z2374,Z3665⟩,⟨Z795,Z1750,(R (R Z2591 u116 116) u122 122),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4103 u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1064,(R u57 Z2074 57),(R (R Z3050 u91 91) u124 124)⟩,⟨(R u1 Z398 1),(R u57 Z1244 57),(R Z2274 u124 124),Z3325⟩,⟨(R Z651 u69 69),Z1509,Z2406,Z3866⟩,⟨(R u1 Z821 1),Z1817,(R u37 Z2719 37),(R (R Z3993 u20 20) u50 50)⟩⟩,⟨⟨⟨Z190,(R Z4121 u50 50),Z190,Z190⟩,Z1103,(R (R Z2143 u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z456,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,Z3443⟩,⟨(R u7 Z710 7),(R Z1577 u32 32),Z2434,(R Z3928 u50 50)⟩,⟨Z892,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2786,Z4015⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4145,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1137 7),Z2205,(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z540 u91 91),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2351,Z3601⟩,⟨(R u71 Z751 71),Z1651,Z2484,Z3953⟩,⟨Z913,(R u101 Z1932 101),Z2843,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4057,(R u1 Z15 1),(R u1 Z15 1)⟩,Z944,(R u101 Z1937 101),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z328 71),Z4152,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z568 u140 140),(R (R Z1442 u91 91) u124 124),Z2361,Z3613⟩,⟨Z771,(R Z1656 u94 94),(R (R (R Z2511 u33 33) u50 50) u51 51),(R Z3960 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4078 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,(R u56 Z2025 56),(R u121 Z2938 121)⟩,⟨(R u71 Z365 71),Z1210,Z2251,(R (R Z3311 u120 120) u124 124)⟩,⟨Z626,Z1493,Z2379,Z3746⟩,⟨Z800,Z1755,(R Z2642 u116 116),(R Z3980 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z4108 u36 36) u50 50),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R Z1074 u69 69),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨(R u65 Z430 65),(R u57 Z1253 57),(R u37 Z2285 37),Z3372⟩,⟨Z671,Z1520,Z2414,Z3902⟩,⟨(R u65 Z843 65),Z1857,(R u101 Z2736 101),Z4001⟩⟩,⟨⟨⟨Z290,Z4130,Z290,Z290⟩,Z1112,(R (R Z2167 u74 74) u122 122),Z3178⟩,⟨Z465,Z1316,Z2335,Z3489⟩,⟨(R u7 Z722 7),Z1589,(R (R Z2458 u64 64) u176 176),(R Z3940 u20 20)⟩,⟨Z901,(R u101 Z1895 101),Z2799,(R Z4022 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z969 u91 91),(R u101 Z1941 101),(R u56 Z2862 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4160 u51 51),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),Z2222,Z3246⟩,⟨(R (R Z572 u28 28) u140 140),Z1447,Z2367,Z3641⟩,⟨(R Z782 u32 32),(R u101 (R u65 Z1698 65) 101),(R u121 Z2525 121),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1050,Z2055,(R u121 Z2942 121)⟩,⟨(R u71 Z369 71),Z1222,Z2258,Z3317⟩,⟨Z632,(R Z1497 u94 94),Z2383,Z3754⟩,⟨Z804,Z1761,Z2646,(R Z3986 u20 20)⟩⟩,⟨⟨⟨Z182,Z4114,Z182,Z182⟩,Z1083,Z2112,(R u57 Z3123 57)⟩,⟨Z444,(R u121 Z1271 121),(R u101 Z2307 101),Z3385⟩,⟨Z687,(R u27 Z1564 27),Z2421,Z3914⟩,⟨(R u65 Z856 65),(R Z1868 u116 116),Z2753,Z4006⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4134 u50 50),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1123 u94 94),Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z503 27),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2342,Z3505⟩,⟨(R u71 Z739 71),(R Z1604 u91 91),Z2463,(R Z3945 u32 32)⟩,⟨Z905,(R u101 Z1901 101),(R Z2803 u120 120),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57)⟩,⟨(R u7 Z338 7),(R u71 Z1171 71),(R u60 Z2229 60),Z3260⟩,⟨(R Z596 u74 74),(R Z1471 u157 157),Z2371,Z3651⟩,⟨Z790,Z1730,(R (R Z2588 u116 116) u122 122),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4094 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,Z2064,(R u121 Z3036 121)⟩,⟨(R u1 Z389 1),Z1235,Z2267,Z3322⟩,⟨Z644,Z1506,Z2392,Z3774⟩,⟨Z811,Z1799,(R u37 Z2710 37),(R Z3990 u20 20)⟩⟩,⟨⟨⟨Z186,Z4118,Z186,Z186⟩,(R Z1099 u150 150),(R (R Z2138 u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z453,Z1288,(R u101 Z2317 101),Z3420⟩,⟨(R (R Z703 u74 74) u94 94),Z1569,Z2430,Z3922⟩,⟨Z881,(R u37 Z1879 37),(R u56 Z2768 56),Z4010⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4140,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1127 u94 94),(R (R Z2195 u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z520,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2346,Z3525⟩,⟨(R u71 Z746 71),Z1641,Z2475,Z3950⟩,⟨Z909,(R u37 Z1910 37),(R u56 Z2808 56),Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4072 u32 32),Z35,Z35⟩,(R Z1019 u116 116),(R u101 (R u71 Z1997 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u7 Z343 7),Z1177,Z2236,Z3293⟩,⟨Z618,Z1487,Z2375,Z3666⟩,⟨Z796,Z1751,(R Z2592 u122 122),(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4104 u36 36),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1067,(R u57 Z2076 57),Z3105⟩,⟨(R Z410 u137 137),(R u57 Z1245 57),(R Z2275 u124 124),Z3327⟩,⟨Z652,Z1510,Z2408,Z3868⟩,⟨(R u1 Z823 1),Z1846,(R Z2722 u181 181),(R (R Z3994 u20 20) u51 51)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4122 u51 51),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1105,Z2145,(R u121 Z3149 121)⟩,⟨Z457,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3445⟩,⟨(R u7 Z713 7),Z1581,Z2435,(R Z3930 u51 51)⟩,⟨Z894,(R u101 Z1889 101),Z2788,Z4016⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4146,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),Z2207,(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z543 u91 91),Z1431,Z2353,Z3602⟩,⟨Z754,Z1652,Z2485,(R Z3954 u50 50)⟩,⟨Z914,(R u101 Z1933 101),Z2845,(R Z4053 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4058,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z947,(R u101 Z1938 101),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z330 71),(R (R Z4153 u50 50) u51 51),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1443 u91 91) u124 124),Z2362,Z3632⟩,⟨Z773,Z1657,(R u121 Z2516 121),Z3961⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4080 u36 36),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,(R u56 Z2031 56),(R u121 Z2939 121)⟩,⟨(R u71 Z366 71),Z1213,Z2253,(R (R Z3312 u120 120) u124 124)⟩,⟨Z628,(R Z1494 u94 94),Z2380,Z3750⟩,⟨Z801,Z1756,(R Z2643 u116 116),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z178,(R (R Z4109 u36 36) u51 51),Z178,Z178⟩,(R Z1075 u69 69),(R u121 Z2102 121),(R u57 Z3116 57)⟩,⟨(R u65 Z431 65),(R u57 Z1254 57),(R u37 Z2291 37),Z3380⟩,⟨(R Z674 u142 142),(R Z1521 u32 32),Z2415,Z3904⟩,⟨(R u65 Z849 65),(R Z1865 u116 116),(R u101 Z2742 101),(R Z4002 u32 32)⟩⟩,⟨⟨⟨Z291,Z4131,Z291,Z291⟩,Z1114,(R (R Z2168 u74 74) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z493,(R (R Z1336 u94 94) u122 122),Z2339,Z3491⟩,⟨(R u7 Z723 7),Z1594,(R (R Z2460 u64 64) u176 176),Z3941⟩,⟨Z902,(R u101 Z1896 101),(R Z2800 u120 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,Z997,Z1957,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z334,(R Z4161 u51 51),Z334,Z334⟩,(R u71 Z1165 71),Z2223,Z3257⟩,⟨(R Z593 u74 74),Z1457,Z2368,Z3644⟩,⟨Z785,(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121),Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,(R Z2058 u120 120),(R u121 Z2943 121)⟩,⟨(R u71 Z370 71),Z1225,Z2260,Z3318⟩,⟨Z635,(R Z1498 u94 94),Z2385,Z3756⟩,⟨Z806,Z1763,Z2700,(R (R Z3987 u20 20) u36 36)⟩⟩,⟨⟨⟨Z183,Z4115,Z183,Z183⟩,Z1087,Z2117,(R u121 Z3132 121)⟩,⟨Z446,(R u121 Z1279 121),(R u101 Z2310 101),Z3386⟩,⟨(R (R Z699 u74 74) u94 94),(R u27 Z1565 27),Z2424,(R Z3916 u36 36)⟩,⟨Z859,(R Z1869 u116 116),(R u56 Z2755 56),Z4007⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4135 u51 51),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1124 u94 94),(R (R Z2191 u59 59) u171 171),Z3187⟩,⟨(R u27 Z509 27),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2343,Z3506⟩,⟨(R u71 Z740 71),(R Z1605 u91 91),Z2464,Z3947⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z2804,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4069 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57)⟩,⟨(R u7 Z339 7),(R u71 Z1172 71),Z2230,Z3261⟩,⟨Z597,(R Z1472 u157 157),Z2372,Z3661⟩,⟨Z791,(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R Z2589 u116 116) u122 122),Z3971⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,(R u57 Z2067 57),(R u121 Z3037 121)⟩,⟨(R u1 Z392 1),(R u57 (R u27 Z1239 27) 57),(R Z2270 u124 124),Z3323⟩,⟨(R Z646 u69 69),Z1507,Z2401,Z3823⟩,⟨(R u1 Z814 1),Z1813,(R u37 Z2712 37),(R Z3991 u20 20)⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,(R Z1100 u150 150),(R (R Z2140 u58 58) u170 170),(R u121 Z3142 121)⟩,⟨Z454,Z1293,(R u101 Z2320 101),Z3424⟩,⟨(R (R Z704 u74 74) u94 94),(R u27 Z1571 27),Z2432,Z3924⟩,⟨(R (R Z887 u20 20) u50 50),(R u37 Z1880 37),Z2773,(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4141 u50 50),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1128 u94 94),Z2201,(R (R Z3206 u94 94) u122 122)⟩,⟨Z523,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2348,Z3545⟩,⟨(R u71 Z748 71),Z1642,Z2482,Z3951⟩,⟨Z910,(R u37 Z1913 37),(R u56 Z2815 56),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4073 u32 32) u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1020 u116 116),(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121)⟩,⟨(R u7 Z344 7),(R u56 Z1186 56),(R u60 Z2239 60),Z3294⟩,⟨(R Z621 u5 5),Z1488,Z2376,Z3668⟩,⟨Z797,Z1752,(R (R Z2593 u116 116) u122 122),(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1070 u69 69),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨(R u65 Z424 65),(R u57 (R u27 Z1248 27) 57),Z2276,Z3328⟩,⟨Z659,Z1517,Z2409,Z3896⟩,⟨(R u1 Z827 1),Z1848,(R u101 Z2729 101),(R Z3997 u20 20)⟩⟩,⟨⟨⟨Z284,(R Z4123 u51 51),Z284,Z284⟩,Z1106,Z2154,(R u121 Z3150 121)⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2330,Z3449⟩,⟨(R u7 Z714 7),Z1582,Z2439,Z3936⟩,⟨Z895,(R u101 Z1890 101),Z2796,Z4018⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4147 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),Z2214,Z3211⟩,⟨(R Z544 u91 91),Z1432,Z2356,Z3604⟩,⟨Z758,(R Z1653 u94 94),Z2486,(R Z3955 u51 51)⟩,⟨Z917,(R u101 Z1934 101),Z2847,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4059 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,Z950,(R u101 Z1939 101),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z331 71),(R Z4156 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1444 u91 91) u124 124),Z2365,Z3633⟩,⟨Z776,(R Z1658 u94 94),(R u121 Z2519 121),Z3962⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4083,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1032,Z2048,(R u121 Z2940 121)⟩,⟨(R u71 Z367 71),Z1219,Z2254,(R (R Z3315 u120 120) u124 124)⟩,⟨Z629,(R Z1495 u94 94),Z2381,Z3752⟩,⟨Z802,Z1758,(R Z2644 u116 116),(R Z3983 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4112 u36 36),Z179,Z179⟩,Z1076,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨(R Z436 u74 74),(R u121 Z1268 121),(R u37 Z2294 37),Z3382⟩,⟨Z680,(R Z1524 u32 32),Z2418,Z3908⟩,⟨(R u65 Z851 65),Z1866,(R u101 Z2745 101),Z4004⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,Z1118,(R (R Z2169 u74 74) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z496 27),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2340,Z3500⟩,⟨(R u7 Z725 7),Z1595,(R (R Z2461 u64 64) u176 176),Z3942⟩,⟨Z903,(R u101 Z1898 101),(R Z2801 u120 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4066 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,Z1958,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨(R u7 Z335 7),Z4167,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1167 71),(R u60 Z2226 60),Z3258⟩,⟨(R Z594 u74 74),(R Z1469 u157 157),Z2369,Z3645⟩,⟨Z787,(R u101 (R u65 Z1704 65) 101),(R u121 Z2532 121),(R Z3968 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4090,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1053,(R Z2060 u120 120),(R u121 Z2944 121)⟩,⟨Z386,(R Z1231 u120 120),Z2262,Z3319⟩,⟨Z637,Z1499,Z2388,Z3769⟩,⟨Z808,Z1765,(R u37 Z2703 37),(R Z3988 u20 20)⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,Z1094,Z2124,(R u121 Z3136 121)⟩,⟨Z450,(R u121 Z1280 121),(R u101 Z2311 101),Z3412⟩,⟨(R (R Z701 u74 74) u94 94),(R u27 Z1566 27),Z2427,Z3919⟩,⟨Z864,(R Z1870 u116 116),Z2762,Z4008⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4138,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1125,(R (R Z2193 u59 59) u171 171),Z3192⟩,⟨(R u27 Z512 27),(R u27 Z1353 27),Z2344,Z3521⟩,⟨(R u71 Z742 71),Z1637,Z2472,(R Z3948 u36 36)⟩,⟨Z907,(R u37 Z1906 37),(R Z2805 u120 120),(R Z4028 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4070 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1017,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57)⟩,⟨(R u7 Z341 7),(R u71 Z1174 71),(R u60 Z2233 60),Z3262⟩,⟨(R Z598 u74 74),(R Z1473 u157 157),Z2373,Z3663⟩,⟨Z794,Z1749,(R Z2590 u116 116),Z3972⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4102,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1060,(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨(R u1 Z396 1),(R u57 Z1242 57),(R Z2272 u124 124),Z3324⟩,⟨(R Z647 u69 69),Z1508,Z2404,Z3854⟩,⟨(R u1 Z817 1),Z1814,(R u37 Z2716 37),(R Z3992 u20 20)⟩⟩,⟨⟨⟨Z189,(R Z4120 u50 50),Z189,Z189⟩,(R Z1102 u150 150),(R (R Z2141 u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z455,Z1305,(R u101 Z2322 101),Z3425⟩,⟨(R u7 Z707 7),(R u27 Z1572 27),Z2433,Z3926⟩,⟨Z891,(R u37 Z1885 37),Z2784,(R Z4012 u51 51)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4142 u51 51),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1129,Z2203,(R (R Z3207 u94 94) u122 122)⟩,⟨Z526,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2349,Z3599⟩,⟨(R u71 Z749 71),Z1650,Z2483,Z3952⟩,⟨Z911,(R u37 Z1914 37),Z2821,(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4074 u32 32) u51 51),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1021 u116 116),(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121)⟩,⟨(R u71 Z362 71),(R (R Z1203 u20 20) u32 32),(R u60 Z2242 60),Z3300⟩,⟨(R Z623 u5 5),Z1489,Z2377,Z3670⟩,⟨Z798,Z1753,Z2639,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4106 u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),(R u121 Z2093 121),(R u57 Z3110 57)⟩,⟨(R u65 Z427 65),(R u57 (R u27 Z1250 27) 57),(R u37 Z2278 37),Z3351⟩,⟨Z664,Z1518,Z2411,Z3898⟩,⟨(R Z833 u145 145),Z1851,(R u101 Z2732 101),(R Z3998 u20 20)⟩⟩,⟨⟨⟨Z285,Z4128,Z285,Z285⟩,Z1108,(R Z2164 u122 122),Z3158⟩,⟨Z460,(R (R Z1313 u58 58) u154 154),Z2332,Z3469⟩,⟨(R u7 Z716 7),Z1583,Z2444,Z3938⟩,⟨Z897,(R u101 Z1891 101),Z2797,(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4148 u51 51),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),Z2215,Z3226⟩,⟨(R Z545 u91 91),Z1434,Z2358,Z3610⟩,⟨Z759,(R Z1654 u94 94),Z2487,Z3958⟩,⟨(R u27 Z928 27),(R u101 Z1935 101),Z2850,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2354729 ok2354729)
