import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s1661248 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 175926222913568) (lf 3457381) (lf 141839281831940)) (node (lf 1286173) (lf 2089183) (lf 1286173) (lf 1286173)) (node (lf 12282355879) (lf 139654017663150) (lf 12282355879) (lf 12282355879)) (node (lf 103366241173652) (lf 17249067261) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 11678236816) (lf 15570878660) (lf 3416479) (lf 11678236816)) (node (lf 14966595743) (lf 15772442787) (lf 14966595743) (lf 14966595743)) (node (lf 11068262641749675245580) (lf 2023543) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9224227824150620029082) (lf 3244303) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 29139004465157) (lf 1794259) (lf 1867876) (lf 29139004465157)) (node (lf 12953329809) (lf 197919140266084) (lf 12953329809) (lf 12953329809)) (node (lf 1450033) (lf 8389615707) (lf 1450033) (lf 1450033)) (node (lf 139100905906333) (lf 3178801) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1499287) (lf 9224371956933029675162) (lf 1499287) (lf 1499287)) (node (lf 15369281699) (lf 68726792233005) (lf 15369281699) (lf 15369281699)) (node (lf 3959873587) (lf 208915598770268) (lf 3959873587) (lf 3959873587)) (node (lf 106115691405471) (lf 3408193) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 13221601413) (lf 1153027620231151792) (lf 3482023) (lf 13221601413)) (node (lf 8117288054694580748428) (lf 17248788641) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127555161342116) (lf 1007667) (lf 127555161342116) (lf 127555161342116)) (node (lf 11437512784544503578646) (lf 3162371) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 5436088337) (lf 1925325) (lf 3359103) (lf 5436088337)) (node (lf 1318945) (lf 1062977070778040484) (lf 1318945) (lf 1318945)) (node (lf 8707709974640019669132) (lf 8523800679) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 106115557187765) (lf 3293463) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 10537312403) (lf 1531274456344330260) (lf 2064508) (lf 10537312403)) (node (lf 8338730055520019054755) (lf 8255283307) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11879702701) (lf 17114833147) (lf 11879702701) (lf 11879702701)) (node (lf 35738356244535) (lf 3473717) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1228948) (lf 8389369933) (lf 1228948) (lf 1228948)) (node (lf 11611185285) (lf 139104127639725) (lf 11611185285) (lf 11611185285)) (node (lf 12148170899) (lf 1139548160517701820) (lf 12148170899) (lf 12148170899)) (node (lf 105015911309487) (lf 3195211) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 1155085) (lf 1613893) (lf 3408249) (lf 1155085)) (node (lf 8117414157133615890572) (lf 140752388227232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1400875) (lf 2023635) (lf 1400875) (lf 1400875)) (node (lf 1107989974220161190) (lf 3318163) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 1543675923) (lf 7315628109) (lf 126454307012636) (lf 1543675923)) (node (lf 12953329823) (lf 61029942616103) (lf 12953329823) (lf 12953329823)) (node (lf 3154468903) (lf 17114783927) (lf 3154468903) (lf 3154468903)) (node (lf 103916399665325) (lf 3178789) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 12147925125) (lf 135254024700054) (lf 12147925125) (lf 12147925125)) (node (lf 55528894275619) (lf 16040943843) (lf 55528894275619) (lf 55528894275619)) (node (lf 106114751766673) (lf 17114816747) (lf 106114751766673) (lf 106114751766673)) (node (lf 35738356211743) (lf 3408183) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 32437539397651) (lf 139103053766813) (lf 32437539397651) (lf 32437539397651)) (node (lf 15369281669) (lf 1135037413930598572) (lf 15369281669) (lf 15369281669)) (node (lf 12550824099) (lf 14093884496544365527102) (lf 12550824099) (lf 12550824099)) (node (lf 140200551866527) (lf 3457357) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 112711552966797) (lf 15369543813) (lf 3187075) (lf 112711552966797)) (node (lf 6375612447) (lf 15772459235) (lf 6375612447) (lf 6375612447)) (node (lf 102815948431523) (lf 2056371) (lf 102815948431523) (lf 102815948431523)) (node (lf 11585104751532957909034) (lf 3514795) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 12013707411) (lf 14832738501) (lf 126456051843126) (lf 12013707411)) (node (lf 1319069) (lf 9076843046387410583718) (lf 1319069) (lf 1319069)) (node (lf 12819226795) (lf 25233899624) (lf 12819226795) (lf 12819226795)) (node (lf 139100906021021) (lf 3195179) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12282159251) (lf 14967087323) (lf 12282159251) (lf 12282159251)) (node (lf 55528894275589) (lf 68726792478821) (lf 55528894275589) (lf 55528894275589)) (node (lf 3691421747) (lf 16846119099) (lf 3691421747) (lf 3691421747)) (node (lf 69823216705591) (lf 3440955) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 102814874558611) (lf 1135028616763637916) (lf 102814874558611) (lf 102814874558611)) (node (lf 1324114368627269666) (lf 69826438291503) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 169328347856916) (lf 9445881521099733975230) (lf 169328347856916) (lf 169328347856916)) (node (lf 9371810785588483047582) (lf 3277151) (lf 9371810785588483047582) (lf 9371810785588483047582))))) (node (node (node (node (lf 1335429) (lf 106115691421873) (lf 3228009) (lf 1335429)) (node (lf 10478164982626875768844) (lf 17114587295) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15503581351) (lf 1007735) (lf 15503581351) (lf 15503581351)) (node (lf 99517749035156) (lf 17249067201) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 1187857) (lf 15570960582) (lf 3441021) (lf 1187857)) (node (lf 10671579287) (lf 1876069) (lf 10671579287) (lf 10671579287)) (node (lf 11068532859376786243596) (lf 1040503) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9224227824150619963546) (lf 3260687) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 1946329093) (lf 1728659) (lf 1884262) (lf 1946329093)) (node (lf 2617548835) (lf 15638257893) (lf 2617548835) (lf 2617548835)) (node (lf 35737416622125) (lf 8389615675) (lf 35737416622125) (lf 35737416622125)) (node (lf 7084401006900703232156) (lf 3375413) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 10738647188) (lf 1810525) (lf 10738647188) (lf 10738647188)) (node (lf 125905692565667) (lf 13429720636300764741676) (lf 125905692565667) (lf 125905692565667)) (node (lf 12282405043) (lf 1153060609606910172) (lf 12282405043) (lf 12282405043)) (node (lf 140200686117051) (lf 3440961) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 11074183301) (lf 1153027620231151776) (lf 3359091) (lf 11074183301)) (node (lf 8117414157133615939732) (lf 140752388325584) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15570616484) (lf 13651140118577370775602) (lf 15570616484) (lf 15570616484)) (node (lf 11437512780695877238806) (lf 3195139) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 11879587985) (lf 1925339) (lf 3383707) (lf 11879587985)) (node (lf 35736342749213) (lf 1044961022799544484) (lf 35736342749213) (lf 35736342749213)) (node (lf 3288719403) (lf 8523800631) (lf 3288719403) (lf 3288719403)) (node (lf 106115557187757) (lf 3326235) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 12147925139) (lf 135254830104774) (lf 2080894) (lf 12147925139)) (node (lf 1351717) (lf 7315742763) (lf 1351717) (lf 1351717)) (node (lf 106114751783085) (lf 16980599019) (lf 106114751783085) (lf 106114751783085)) (node (lf 35738356244511) (lf 3506485) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 1310870) (lf 8389369885) (lf 1310870) (lf 1310870)) (node (lf 15369347237) (lf 139104127590605) (lf 15369347237) (lf 15369347237)) (node (lf 12550856883) (lf 2089087) (lf 12550856883) (lf 12550856883)) (node (lf 105015911309471) (lf 3244363) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 42333143965709) (lf 5167947781) (lf 3424633) (lf 42333143965709)) (node (lf 2214846491) (lf 140752254009504) (lf 2214846491) (lf 2214846491)) (node (lf 10994736874783114616866) (lf 2023603) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1107989974220161174) (lf 3350935) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 1812127763) (lf 100344827939109294114897932) (lf 1277980) (lf 1812127763)) (node (lf 1319071) (lf 9076870068535266394310) (lf 1319071) (lf 1319071)) (node (lf 7449468971) (lf 2023655) (lf 7449468971) (lf 7449468971)) (node (lf 139100906021045) (lf 3211559) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 810733704834072708) (lf 135254830006422) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 29140078338053) (lf 16040943787) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953460881) (lf 17114816731) (lf 12953460881) (lf 12953460881)) (node (lf 69823350956087) (lf 3424567) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 50031738724379) (lf 16980353229) (lf 50031738724379) (lf 50031738724379)) (node (lf 125905692565637) (lf 1135037413930401964) (lf 125905692565637) (lf 125905692565637)) (node (lf 12550824083) (lf 14093884494345342271550) (lf 12550824083) (lf 12550824083)) (node (lf 140200551833775) (lf 3490133) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 148437157003280) (lf 125358017388676) (lf 3219847) (lf 148437157003280)) (node (lf 2080595991) (lf 15369789603) (lf 2080595991) (lf 2080595991)) (node (lf 129205167038635) (lf 1859795) (lf 129205167038635) (lf 129205167038635)) (node (lf 11585104751532957909018) (lf 3547567) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 10403111059) (lf 15906611405) (lf 1490998) (lf 10403111059)) (node (lf 12953329809) (lf 9076870068535266164902) (lf 12953329809) (lf 12953329809)) (node (lf 16040452267) (lf 2056315) (lf 16040452267) (lf 16040452267)) (node (lf 139101174472885) (lf 3326251) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1237139) (lf 14832853203) (lf 1237139) (lf 1237139)) (node (lf 10773348923200854310916) (lf 68726792478765) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 3959857203) (lf 2072701) (lf 3959857203) (lf 3959857203)) (node (lf 69823216705583) (lf 3522875) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 120409073885339) (lf 1826911) (lf 120409073885339) (lf 120409073885339)) (node (lf 11745419427) (lf 140203773485287) (lf 11745419427) (lf 11745419427)) (node (lf 169328347742228) (lf 9445881521099197104318) (lf 169328347742228) (lf 169328347742228)) (node (lf 1581121) (lf 3318163) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 10872832132) (lf 106115691421857) (lf 3309933) (lf 10872832132)) (node (lf 121508719730837) (lf 17114587355) (lf 121508719730837) (lf 121508719730837)) (node (lf 15503646887) (lf 974899) (lf 15503646887) (lf 15503646887)) (node (lf 103366241058964) (lf 17249050817) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 2214731789) (lf 15570960580) (lf 3473789) (lf 2214731789)) (node (lf 12819095707) (lf 13134568226422340206628) (lf 12819095707) (lf 12819095707)) (node (lf 130303739076749) (lf 974951) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224218816401005428890) (lf 3326223) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 3557007381) (lf 679957) (lf 138553901154406) (lf 3557007381)) (node (lf 6644080675) (lf 1908967) (lf 6644080675) (lf 6644080675)) (node (lf 35737416605713) (lf 8523833435) (lf 35737416605713) (lf 35737416605713)) (node (lf 9298023808194401632412) (lf 3391797) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 10738647188) (lf 8389369947) (lf 10738647188) (lf 10738647188)) (node (lf 125906229436579) (lf 139104127639781) (lf 125906229436579) (lf 125906229436579)) (node (lf 12550840499) (lf 1153060609606910140) (lf 12550840499) (lf 12550840499)) (node (lf 140200686117039) (lf 3522881) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 13221798021) (lf 1153027620231053472) (lf 3252619) (lf 13221798021)) (node (lf 8117414157133615939724) (lf 122060556337312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15570698406) (lf 2056439) (lf 15570698406) (lf 15570698406)) (node (lf 93696104730988573316399126) (lf 3227907) (lf 93696104730988573316399126) (lf 93696104730988573316399126))) (node (node (lf 14027071633) (lf 15705260236) (lf 3441023) (lf 14027071633)) (node (lf 35736342732817) (lf 1062977070777794724) (lf 35736342732817) (lf 35736342732817)) (node (lf 3288719399) (lf 17114783975) (lf 3288719399) (lf 3288719399)) (node (lf 106115557187741) (lf 3522845) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 10537312389) (lf 122059885166742) (lf 10537312389) (lf 10537312389)) (node (lf 29140078338083) (lf 7449960491) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953460911) (lf 16980599003) (lf 12953460911) (lf 12953460911)) (node (lf 69823350956091) (lf 3522869) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1310868) (lf 68725718491165) (lf 1310868) (lf 1310868)) (node (lf 12148056197) (lf 139104127590573) (lf 12148056197) (lf 12148056197)) (node (lf 12282388643) (lf 14093884496544902529086) (lf 12282388643) (lf 12282388643)) (node (lf 140200551866551) (lf 3293515) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 95118293082253) (lf 15369609413) (lf 3449251) (lf 95118293082253)) (node (lf 2214846487) (lf 6913040483) (lf 2214846487) (lf 2214846487)) (node (lf 10994736881380318601250) (lf 2056419) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1107986125593821334) (lf 3416479) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 10134659219) (lf 14027432133) (lf 1409068) (lf 10134659219)) (node (lf 10805813393) (lf 9076870068535266394278) (lf 10805813393) (lf 10805813393)) (node (lf 12819243183) (lf 16577781943) (lf 12819243183) (lf 12819243183)) (node (lf 103916399599773) (lf 3227943) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1237015) (lf 6376104027) (lf 1237015) (lf 1237015)) (node (lf 55528894341157) (lf 9224444023324234498218) (lf 55528894341157) (lf 55528894341157)) (node (lf 864788446912544912) (lf 17114816699) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69823350956079) (lf 3522871) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 10404368998033204142098) (lf 16980353181) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1368103) (lf 1135037413527748780) (lf 1368103) (lf 1368103)) (node (lf 1482805) (lf 9445881521099734106334) (lf 1482805) (lf 1482805)) (node (lf 140200551833759) (lf 3211615) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 1302673) (lf 1892551) (lf 3375485) (lf 1302673)) (node (lf 6375596059) (lf 15772475619) (lf 6375596059) (lf 6375596059)) (node (lf 102816082649251) (lf 1728691) (lf 102816082649251) (lf 102816082649251)) (node (lf 7010609527555859234970) (lf 3162383) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 1220629) (lf 1712333) (lf 1523770) (lf 1220629)) (node (lf 1319057) (lf 1908841) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 8523849851) (lf 12819226791) (lf 12819226791)) (node (lf 103915996946589) (lf 3457325) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 12282224791) (lf 14832853147) (lf 12282224791) (lf 12282224791)) (node (lf 11611185315) (lf 68726792429645) (lf 11611185315) (lf 11611185315)) (node (lf 3557187619) (lf 208915598884972) (lf 3557187619) (lf 3557187619)) (node (lf 69823216705567) (lf 3350935) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 981871590655615122) (lf 192420910940190) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282290339) (lf 140203773452463) (lf 12282290339) (lf 12282290339)) (node (lf 103915996881045) (lf 9445881518900173848766) (lf 103915996881045) (lf 103915996881045)) (node (lf 175926223028272) (lf 3342687) (lf 175926223028272) (lf 175926223028272))))) (node (node (node (node (lf 2483200005) (lf 869299194305052832) (lf 3285391) (lf 2483200005)) (node (lf 6936696433977169445004) (lf 17114587295) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11812520100) (lf 1007699) (lf 11812520100) (lf 11812520100)) (node (lf 11437512784544503578662) (lf 141304291885248) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 3288604689) (lf 181426532859980) (lf 3539325) (lf 3288604689)) (node (lf 12819095703) (lf 1062977070778040516) (lf 12819095703) (lf 12819095703)) (node (lf 6936768500368374268044) (lf 974903) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9224227823600260169882) (lf 3227927) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 3556941829) (lf 761877) (lf 139653412798566) (lf 3556941829)) (node (lf 2886000675) (lf 1908965) (lf 2886000675) (lf 2886000675)) (node (lf 1369121227842879504) (lf 8523833403) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1564735) (lf 3424565) (lf 1564735) (lf 1564735))) (node (node (lf 10738647188) (lf 68725718605853) (lf 10738647188) (lf 10738647188)) (node (lf 12148121765) (lf 130307900350637) (lf 12148121765) (lf 12148121765)) (node (lf 12148170915) (lf 1153060609606779068) (lf 12148170915) (lf 12148170915)) (node (lf 140200686117023) (lf 3547567) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 882795696851353733) (lf 1153027620096835744) (lf 3375481) (lf 882795696851353733)) (node (lf 8117414155484147122316) (lf 140752388325536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15570698404) (lf 2023651) (lf 15570698404) (lf 15570698404)) (node (lf 855784546461073558) (lf 3252619) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 1204243) (lf 7315497029) (lf 3539327) (lf 1204243)) (node (lf 1297054836638056464) (lf 1892455) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 7449485359) (lf 2089207) (lf 7449485359) (lf 7449485359)) (node (lf 139101174472891) (lf 3178785) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12147990677) (lf 135254830104726) (lf 12147990677) (lf 12147990677)) (node (lf 55528357404707) (lf 16040960235) (lf 55528357404707) (lf 55528357404707)) (node (lf 11879686289) (lf 16980598971) (lf 11879686289) (lf 11879686289)) (node (lf 35738356211759) (lf 3359031) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 32437673631771) (lf 16980353243) (lf 32437673631771) (lf 32437673631771)) (node (lf 15369412773) (lf 139104127393965) (lf 15369412773) (lf 15369412773)) (node (lf 12282388627) (lf 14093884496544902398014) (lf 12282388627) (lf 12282388627)) (node (lf 140200551866543) (lf 3342667) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 95118293049477) (lf 13758931077) (lf 3539321) (lf 95118293049477)) (node (lf 4228128799) (lf 15504023779) (lf 4228128799) (lf 4228128799)) (node (lf 102816082665643) (lf 2056403) (lf 102816082665643) (lf 102816082665643)) (node (lf 1107989974220062870) (lf 3449251) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 10403094675) (lf 14832771277) (lf 1474612) (lf 10403094675)) (node (lf 12953329821) (lf 8781695141208057757862) (lf 12953329821) (lf 12953329821)) (node (lf 16040468655) (lf 2023607) (lf 16040468655) (lf 16040468655)) (node (lf 139100906021037) (lf 3309863) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 152834129715218) (lf 6241869851) (lf 152834129715218) (lf 152834129715218)) (node (lf 55528357404677) (lf 1941613) (lf 55528357404677) (lf 55528357404677)) (node (lf 1466419) (lf 16846250171) (lf 1466419) (lf 1466419)) (node (lf 69823350956063) (lf 3359035) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 102815008792731) (lf 139103053652125) (lf 102815008792731) (lf 102815008792731)) (node (lf 56628540137507) (lf 1957999) (lf 56628540137507) (lf 56628540137507)) (node (lf 169328347856932) (lf 9445881521099734106302) (lf 169328347856932) (lf 169328347856932)) (node (lf 7084410014100092207262) (lf 3244383) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 1433745) (lf 14027382981) (lf 3391869) (lf 1433745)) (node (lf 12819112095) (lf 15504007331) (lf 12819112095) (lf 12819112095)) (node (lf 1417261) (lf 1126035161941164210) (lf 1417261) (lf 1417261)) (node (lf 9224227824150620029098) (lf 3211535) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 3556941843) (lf 1712273) (lf 1572928) (lf 3556941843)) (node (lf 1581217) (lf 7047274597) (lf 1581217) (lf 1581217)) (node (lf 16040583343) (lf 8389615723) (lf 16040583343) (lf 16040583343)) (node (lf 139100905971885) (lf 3522861) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1302679) (lf 14967070875) (lf 1302679) (lf 1302679)) (node (lf 12148056227) (lf 68726792429613) (lf 12148056227) (lf 12148056227)) (node (lf 3557187603) (lf 208915598884956) (lf 3557187603) (lf 3557187603)) (node (lf 106115691405487) (lf 3375425) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 981886983952621714) (lf 1827035) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15503515811) (lf 131407344877742) (lf 15503515811) (lf 15503515811)) (node (lf 103366241173668) (lf 9408965512754617893054) (lf 103366241173668) (lf 103366241173668)) (node (lf 175926223028256) (lf 3391845) (lf 175926223028256) (lf 175926223028256))))))
set_option maxRecDepth 524288 in
private def p1661248 : Prog := (q (q (ReplayFast.packedGroup 6 0x6d408c8015024a0672001c1b5000607b408c8015045a0494187408d8476023200cc1370601005600181ed036a006400a81d4827312440ac8452824b01dc052c149024d005608c800303da06d40b88019002a08b40ef847d05420c3c1ab80a503d607e409c813f024a0b521acc1d90565010602083b085db0704176834d06d107b60da807b06b211cc0f6433f809e01b2194c40105290c4606983b0861f0d5c18742f986b201ec0d042f58486104a057c311015d0bc619583aa84c301ec13042a786360a9a114c2f104520bd20eac17107b9063e195818e837b100c21a418b853a062a0d2c05101da060a08dc11b0349059e19481d505f20db206fc16701bd065e0de8184831f05840ec818c81e303c40708004827b065c0c74139827204f406442d9867e0b641ae42fd865a0bf2133c267090d0bf617e81e506ed125619b848c876b0ed400d4191820a0cd40c842db867e0b6c1ae448786820d7a241c00d021511fe1b48315055111ae02a806a883705c4235441982e601e40d043c5865601140e983d0875705640e981888363039c0b281b102fd0a4e1e2817883970a3c1498283083101d60cc819b059601d41d583ee8127072c04981fe881b0d0c23240938126066a202c48308850b8e0ec836c844f0b8c113840485870a5c16182a8801f005c007440985d608b2203c3810895100e176844081330bb41b44097812e02641b742e586960b941b443fd8842073423781fe83af07540eb801a87f70bac172822c87e304dc17f43ed8636093a1f4c31b04950ace195818683170cb417d82b280cf03d4033818a84ab0cf42078417082210a41f2841f092e07fc0fe835f0132095413e802707270e4c1fe43dd8232101c11643d182b20b740bc83c107a109861ac8260876305740af838c84db0d841ae826704da0cfc1f5430f82e2069216ec15903110aee0ac8186856f0adc18782ba81b712541c683b107d60b7406d41eb836a07aa1ddc3dd07750eae1ee83aa844f0fec11343e7881a100a1dac40d07690e9e20683a6877f106c1f443a187ce0efa119c40907e208ca113c3ed044d006e1d0801a83d705ac0f5431386660c4a1e3c32d078d0ba61748486852b0afc14a411782d6045a215c16108fd106611f802087b70ccc10e82b287af08741104389867a056412984328347068c00d425384d6094a0a7c3e707b5029e0538020826b10ac1eb402b805604d20a4c14f0291000600080db071210641d8449b8936108223ac05501ea062a235c119033d101e1ab819e814f029c03543af847e0a3202ec05d00d50e8e030846a873b0184126439980c211d2031c04d00c50c4600d839d08320eba129c04506e50936126831104a50c66199839880cf015403341a3880e0e8a0cec1a30632067224ec0cb0211021e00a808688ef0cf41af441586ae08b2209c05b049d096e19c8413082a108c1b041938326064402e847680a7002c029425984b6096412544478646111a24dc03d00d90ea611c822083eb054c1d441f383e607d4010437d847e0a421bdc28300410c361be830d06f508ae114822a89330b7c22043c782060bf415a437382f20f1c1b9835e824f037408c8126892f0cf41b7449588320e24000431f865a0a7c18f43ef87de089a1d6c159031506560ca8193027a0eb2249c15902ed052e0a8814b00411246193833887d70fac113407f807601fa247c1c70321111e1928446891b01840c9448b8692112a244c215054d01fe051807e890f06dc08d8128816702cc1d2448580c201aa241c2970666087416182b888a7114c0bb425d84ba01f2236c1a908d9038e07980e300090fce13f83cb8482092a1ccc21d04a50a960ad8176852b0a541524373882a108a189c21d06260c6c15c437186e60c0c1b84397868e0662124c3c707960e5c1cc842307e6092223fc32b03b206220f5c117004201dc0f581a0822f045c23f448185360aa21f4c3e9044d11fe0f4819e88fb07bc0f8802088f70a04197837883db04640d241e1817201920efc1df03c105260a48020824707b40c941158242048c165811488f30d2c1a6822c83cf07940f3802088ef04040104475817201aa239c17302e20012238c2ed05510ffe082810a86c71124225834905da0d8a189c21d06660942183c34306bd0926124830706bd05b618782a881fb03f40b6819483c3078401041978626065a09ac135075b027c010439b87360eb21dec40907790ea60a6802081bf037c0bf439187220ea210dc223044208d410d418182d2012c0c04395872a0ffa237c3c107c10ee620d83b888db05940bf446b817e01aa234c2b106d9119e16380ef02150e7e00d8227073e106c1f443d587360f52214c42b085110b620a8412881710b41e9c41507a50f361cd83cc86170c2c1af840b08561072232c26b06bd118e065810e874b02f4010439380360e4c1d243c5878a0e561ca84110671118607a810688bf03540bb445d88ae108a210c15b02f1107e210841e879f0f7c1c7c42b079d0e2e000801b0716106c1cf438d80020e3c1c644018812100222dc15902f10f961cd83e4803f09bc139822c803b007400f81f688b30004113838d081a0faa115c22b04f1115e1cb83c688ab0d0c1ae445388220f0621083c4828f006c0a3839d08320f021a9c35106a608b2228c0df01da0012227c1050219113622082bf0885) (q (ReplayFast.packedGroup 6 0x1e607482e880d30b4c09d82fe80bb010422c404784d20b841b040418682099200cc0fb019100561ab811a801b0064004800d087a0b1c00a843701de119c03480f5021e10ec0a08295025100561a381cd0646056c022842107fa0f0c22b80ad015604d421483e303360e5c1b781fd00e604ac159400d8012006c16382a30446039c21b800d037a10d410a817f0532007a006c019064600240068339008210ec0fc83c502920f0c22b8095015a0e3c21483e3014a07f407a812d080a068c00a82b107f20d1413e83708083049403081e90539003620b83e5001a04bc0fe4019803600241518019037a0b1c219843504ea0704075847e8033002400d8019086602e40818437008210f41a3815b01da126a020c275069e06e41b481d507f500660e381cd03a610ec21e834f02d610cc13a81b904ee0b9417c822c802b0c8c10c833903060f0c1ef81f903010046008804701a605ea008c38d076203340bb400d87ca0f340fe81ff0082050c0c540098882003400d8019002200241918433086a02e413a81c1018610dc07c8339057a113410e812704350026006801b003200441918433017209d400a844300ba0ce415e8333043a07ac1f9821b009a00240f08091011206e403f405d8646103c20b838f08520f940ff809702ad0036008801b0032005422182c5001a10dc02283c508b601541e1838f014a03d4189400d83f6003200ac323057e0ce4207841701f20e3c1f2843703fe02a4035806d00aa012c2158451002a10f200cc43b088200441b583230032103c2148417079a0f94034805d073210ca02ec437008a07f40ff817b02f202b4055810d01aa0c240b3844280330ce419b82bd089a01f4082821d003100460e9843b039a10f422081c70036058c02e843702d60d3c0e383230866064405c827503720ce40cf8079082e044406a83cd074205dc0bd803f02ba00f4023838d0122075c0088145024101760e38255008a02040b5832303220ce420b83cd02f6035402e8434832306442264255838e058c21b4079886610d405c8419083601e4026800480370c8c00d416382c612520b3c167028d05fe1a7817e83ab09fc0ea4097812a025c1848188842f0edc1c8805681bb050c06e402b866200aa0f5c2c507ad060e083818280f306d403c4087836a021a0dbc10707a101ee0da807a83430b140f54077864a01da0cec0bd06f9065e0e0819681e706d4079419384e20bb20c2c10705b9057e08382ba82470cc409141178546067203ec2bd089e113201fc03f02be05e202ec16b069e06dc08b81a10166064c02e803700fa008412e825f075d006e00d844881f3103c20b838f07ca0f3417881ff08b60614249401b81f210dc00d847704c60cf4232843306d607ec1c380b90446085c19c82bd048e0a3c13d8497085e0f941e681fd02f604be0a08462803703e421b833d083a109c21483e5079a088c1b681fd03fe04bc0138097015e006c0a3825306220102111c1c7039a074c21e81250875085e19e840f08520db420b83e503fa04bc12a40f9867a03e42328103086503e607c842708460f942168339057a085c228810f028207f207cc1d300d210ea03cc00300f1022e1df83b301f101e6045809100f2005c00241bf818e03e2079c41501e5061604a8030820702e419f400d858a08741eb82230436003411f80510906043c0c28103037e055215bc05f00d50a76059806a832702cc03640e781de0052034c33700c201a407e81928187039c061426584ca0d7a072c0e5090100560b2801484ef09dc14e42b3872609f20eac27103a90a76175836881bb0b6c06e422185320aa20cbc27705de0da2061c04f032d00c600382dd006207f40ff82bb004e04b4061418383a60e3c2148469014906060e981ff02ae025404b840b05e105a60b4804b030503b61e18457026a0f8c0498156811f0564129407b80f609c404740df81be060407680048433074c2078417071e0f941e680a503fa124c07a81410939085e025821682e7086415640f382e601e408d822c81330d3c0dc809904e209dc00b80f305d208b20a4c045029207fa006c21b001a0882047c04d011d0a561e7811883f3011422d400f843203cc007419380960144002406980c201a20abc1ff03fa009c0a180ae810f01e40438020821b041419a82c507fe0434065814102ee07f40ab848e831702ac056801a808301040bb401985720adc14e8018820f062c192844706420c9c21c80610502041c222824f063a0c0c18282530862064c0154107850201841278317070207e423d813f020e07ca0c5c32103160a5211ac37b06f1062e10e82c507ae062c1118235045a0a141e542a1816a019214ac3230895098605d80b10041085e02d8068801f0134007421581d611c20f6c2150555064e05c8303060a08fc14681ed03c1041e059837c805707cc0c9400b80d601a4015800b020d07e61a4838106e9048e0b5812283db098c01e837283d7085c1eb41d5848209820cec1bd089105fe0db8368825307240fe4125866e05ac24640ed81da0492061c0c30715023e00b808e808301040bd4127802e0134048412580a2061208cc16106b103760a2839e80ef0afc03b40a582b2074c159408d86520f2203bc395052900560d9817e8007000c0da8119002a0494093802b01ba0294094807701190526237845a824b) (ReplayFast.packedGroup 6 0xa0417a800f086609ac0228089087a027421d81f90076115c12484230422055c16b80f10559003e001801b089611240838001000e0a041978339057a003c1e183c908ae0e3c1de83e30846010402380c905b60f9c1f783bb002210f41aa809d087600ec04b82a30582005402a805f030a036c0e381d101ea03dc1bf80dd073e080401180250042045409b849c802b02e417a824d049e019418d804d000a038415482ab05ae087c1b0826305190046007845708460f8c1e1838f0172000c00d844b0892041c000800705020cbc19c82bd01ce0c1c22a843b04c60b5c24c8061073a031c146400f8172003c24d843c801f000c22480010022032421383e5083a0e3c05c80810036112c083800705020cbc19c82bd023e07ec1aa809d0876056422d8493012e00f40658067021205040fe8201038e0744057837f004604dc0aa4007882e10441e6841f00220322000c0070002018421d4007800e10f4000843b0006006c091844a800f000421d806100061124007815b0686094c21980b9000e018c002400f82b6000c224834304a610cc00d844b009200aa003c0030036112c000843b0662018407e400381a6000c00684068007003422582810006112c0fd832f08f60dd40168007051d000e007844b03f605d413a828108f6000c0ce843b08fa000408f81c2801f112c1b3801f065e0a041ba82cf06c900261ba8379000f07cc23e813f00f9000e140819d03e611ea000c435002a002415181f90866000c21e8421054a00c401f80cb057a0004224813b032e064c048822c8003001c0ac8327068600040628247048a0c2a001c01503f210cc00484350006005c00d844b00d2003c0024017800604ec04c8197032603cc0024009802a0c9c220803b0672104420f8009089205640bb80d901a2116c16c8041007e0172004c03b006210f421a834f00fe10cc0018009089601a4002807b002e01e40cb822c80ff00540fc406986aa06d4024841908fa07bc0f880b5010d00ee15e80f9007603fc18d8241048600140a1814f045a0024090844a807703e4092810d04960a04004844a802b0f04208832706720f0c214838f086a00540e982f1014a015407a812700d20db41b8833d04f6112408b803a80d303d415e82f70562043406a403b857a03ac10a816d07d900561e08411064e0ce41e1838f086a112c1978281002a00ec0348449080e0d8a01dc2bd01f204941f4803a80d3115c21183e307860e3c073843d086a0a8c02082f500d200140018433011e09ac0ab80450592089c117824880d303ac00780c308660b5c0ab403b81f6052407a805501b50056225828107821044193833908ae108c1f183c3071e10d41318095080e0a2422480e706c20d7c21e82d706760cbc15e8159064e005402a8189038e0dfc01d80f90242054c09283a9045900ee07180eb00d2030c239819f034e06d401d80a304b9005619782bd00fe09340a8812500ca09e411680f9010a005204ac26308960a0419783c108220c9c19c845708460f8c1e1838f086a05a422480e706be10f419d847b038e11f40c2815f03fa07fc011812d012a051a0b4c44b057a122c139826f06ea08b409082d1042a03e2093c2bd01f2049a081c14d04c1035606a810281b7041c1d6405d81b60172008c03f002100c60e4803082cf02e40364163838e0814101806b00da01540be8461031905760e4816106860f7c1f083e3026a107c216819904ce0d7c24882cb04620afc1134153821a049412c407785be01da09dc47902760c540a5c2c7091104ee1a6834b081101660a981f5029a0a1c0a58058827302fc035820d00be07d2060c23f01820a4208dc0ef02d100b6147802d051503fe08d80ff01f500de1a3803680730d1c01c40a9865602a207dc10d024a03ea071c0eb027502c60d580b0802b00540718090821f0b1c087403182b2041c19c8139015a103c20b838f07ca00c40c4405d8926034400382d906c209a402e40cd81fe03320a8c239046e08920a5c30d06a2054202dc12500b504760e381b700aa0794130806a817706bc05d40ed88d606da063c21f054e093a018c0ed006102c606380bb0162052a00cc171023a00620abc26b06c1054615783f080d30abc03440cd819a110a0a7c1a10885052618c8442828b0bf4221414387b6110a09dc2c3088504ce1e38442825f0c7c22141278626110a07fc0ff0885049610e844282430bec221411b853e110a088c32d088504361998442820b0b142214103856a110a07dc2b9088503e6157844c81ab0a5c221408d82b2117c06a808c81db02540ff40e9835e02ec105815303bd034e006848a818f083c105815103bd016619781e7046900ae02c816f054200aa045c343064e034c213835d06be08c40e48161030e039c1ef81350336066412b8131018e0b2c04540e783920584193818703120d0c1ae835f046204a40ff812d004e02540a380af04ce0372069c1c902c20c9c1f283d5029e04a40ff81870332024c0968027076a06fa02ec03f00b90336162810a81930b6c023804107d5030e163817280b7090c02d82508177083c10480bb03bd02b60838292815702fc03640a9868e0b8a04ec061024500e60ee819b013a0dba01bc1db033204cc1b64015806e00e400a4097839e050c0fe409185ce0882044c30708ba108203fc241050a093a03ec09f03ed))) (q (ReplayFast.packedGroup 5 0x11040fc83c3017e01ac055838f006a014c0054019802a10dc000843f000610d40588015086e000421f80090706112a00ac003004e0d6c0018011023e0074228801f000a0054114846d053610fc00c801b057a0034059844b0046043c1798155045608fc140828c803f000c0b281a4803b00bc08d844101f20044219800f064a0ce403b841101ae033c20f838d04d9005600a801b864a003c008843304d6096a00ac2bd01ca03e2007c00305ae003c21b8165002a10d424c811b034a001416380e4802b06c4001400f802210cc000843f074610ec00780f904d607e422b8423002a11dc225400f800210fc1d1843b02b202b4008804508650026000843f074610ec008838880070074224801b086e10f40048161002210cc0228179078604d41c7800f00060084225834703b20464215801f033604c40df806f00e2085a010c3850692047423d401d8012006c21b843d002210cc1a1808e8037000c00780ab009601442288013819a0012007c01b087a0024007844b03b20d1c0b08327000600442198385089209ac206841d084e10941c7813508520e6c00f819b007200dc054836f059a01c4039827d07ee0fd41fc83a707720efc0d180570026063c07b838d0226010c10982e1010600a4119401b887a0024007844b03b2000c0088433017e006c21b804501d9006e06f8003087a00240b08327002210cc0dd8449081a10741c78163027100561c18281002a0c541a9814b047a08ec145400f8006003c001838300b20082007c3830036079a004c43b0746000e21f8001086e037c21f800d0896003c069840700060cbc140847b06ea007409f8009014d003e21f8011087a11240e2811f001e000c21d401182ce013c21b8001087e02dc0158011040e0adc0fa40118056059c0278437000210fc1d1843b02b202dc01e8085035a05e421e83c3071e01ac02a842b08960e0c008814d004100ae0e38167009e10dc000843f074610ec05b803d01d9009e0d88434802f005c05d402580d600d4036400f82c207241a1800f03fe04a401380250332024c0958146804b0f6409a83d3083a039a011c0ef03d9006e14080c0800f0e0c003801b06f1008605f83830419007e0b081d9072d006e14181f4802f040c0744015850211ec06081e6802309840e5400f864e07240b083df071e06241f0841f026a0d0c045819b06ba0d7c04d803302ba095c118807480170b1c03584750215001e1c182610419000e19b806101fa000c0028485066e01840038495027a0c74080824f01420e92003c00b013e04041d24003866e01840b78485017a0652000c1070006112400d844b0002001c19c82bd065e) (q (ReplayFast.packedGroup 2 0x34225811106aa04bc02d8004800f000421b80030352037a000c00b0006000421f800f089200241aa81e302220e0c0a28006801f000400740098012112a005c0030016112400884370366037a008c00100161124007c003087e0e1400b400b864a0044219800f002a10dc000843f074610ec0ac8019011a) (ReplayFast.packedGroup 1 0x18001086e001c21f800d0896059406f81a5000a0c6c00084370016041409980b300da00940be8012800b000421b800302ca06940058007087e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1661248 : (runProg 5 (evenMask 217) (s1661248,get4 s1661248 0) p1661248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h76 h84 h92 h100 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u42 := (R (R (R Z4136 u56 56) u106 106) u120 120)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u107 := (R (R (R Z4143 u43 43) u56 56) u120 120)
  have u112 := (R (R (R Z4149 u48 48) u56 56) u120 120)
  have good : Claims4 f s1661248 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3780,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z652,(R u112 (R u107 Z2414 107) 112),Z652,Z652⟩,⟨(R u84 Z948 84),(R (R Z2856 u103 103) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u112 Z3293 112),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u100 (R Z1868 u68 68) 100) u108 108),Z3875,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z740 71),(R u121 Z2532 121),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1097 u30 30),Z2999,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1496,Z3385,Z1496,Z1496⟩⟩,⟨⟨Z457,(R u121 (R u107 Z2102 107) 121),(R (R Z4154 u56 56) u120 120),Z457⟩,⟨(R u112 Z804 112),(R (R (R Z2670 u20 20) u36 36) u56 56),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1182,(R u57 Z3111 57),Z1182,Z1182⟩,⟨Z1546,Z3545,Z1546,Z1546⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z2325,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u84 Z894 84),Z2773,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 Z1248 57),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1582,Z3615,Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1654 u92 92),Z3830,(R u65 Z68 65)⟩,⟨Z700,(R u112 Z2477 112),Z700,Z700⟩,⟨(R u84 (R Z1019 u68 68) 84),(R u57 Z2925 57),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R Z1364 u28 28),Z3317,(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1892 101),Z3880,(R u7 Z343 7)⟩,⟨Z758,(R Z2589 u122 122),Z758,Z758⟩,⟨Z1127,(R u57 Z3010 57),Z1127,Z1127⟩,⟨Z1527,Z3428,Z1527,Z1527⟩⟩,⟨⟨(R u76 Z467 76),(R (R u42 Z2142 42) u58 58),(R (R Z4163 u56 56) u120 120),(R u76 Z467 76)⟩,⟨Z859,(R u37 Z2708 37),Z859,Z859⟩,⟨(R u84 Z1209 84),(R u121 Z3132 121),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1554,Z3568,Z1554,Z1554⟩⟩,⟨⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),(R u42 Z2346 42),(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108)⟩,⟨(R u84 Z902 84),Z2788,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z1271 121),(R Z3209 u122 122),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1590,Z3663,Z1590,Z1590⟩⟩⟩,⟨⟨⟨Z247,Z1712,Z3859,Z247⟩,⟨Z704,(R u112 (R Z2486 u108 108) 112),Z704,Z704⟩,⟨Z1023,(R u121 Z2937 121),Z1023,Z1023⟩,⟨(R Z1389 u92 92),Z3326,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u1 Z389 1),(R u37 Z1913 37),Z3975,(R u1 Z389 1)⟩,⟨(R u76 Z790 76),Z2601,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1141 7),(R u121 Z3038 121),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1531,Z3488,Z1531,Z1531⟩⟩,⟨⟨(R u76 Z480 76),(R (R u107 Z2220 107) u108 108),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z873,(R u101 Z2738 101),Z873,Z873⟩,⟨Z1222,(R u121 Z3142 121),Z1222,Z1222⟩,⟨Z1559,Z3574,Z1559,Z1559⟩⟩,⟨⟨Z605,Z2365,Z605,Z605⟩,⟨(R u84 Z906 84),(R Z2801 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z1279 121),(R Z3235 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1595,Z3675,Z1595,Z1595⟩⟩⟩,⟨⟨⟨Z293,(R u100 Z1754 100),Z3866,Z293⟩,⟨(R u7 Z714 7),(R u121 Z2519 121),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1054,(R u121 Z2941 121),Z1054,Z1054⟩,⟨(R Z1469 u30 30),Z3337,(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨(R u65 Z421 65),(R u101 Z1936 101),Z4045,(R u65 Z421 65)⟩,⟨(R u112 (R u76 Z797 76) 112),Z2644,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u71 Z1169 71),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1536,Z3519,Z1536,Z1536⟩⟩,⟨⟨(R u76 Z522 76),(R u101 Z2304 101),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z884,Z2758,Z884,Z884⟩,⟨(R u57 Z1239 57),(R u121 Z3150 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1566,Z3593,Z1566,Z1566⟩⟩,⟨⟨Z631,(R Z2380 u106 106),Z631,Z631⟩,⟨(R (R Z940 u3 3) u20 20),Z2824,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3260,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z1604,Z3754,Z1604,Z1604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1634,Z3795,(R u65 Z22 65)⟩,⟨(R Z678 u30 30),(R u112 Z2418 112),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u84 Z950 84),(R u57 Z2919 57),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u112 Z3300 112),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z334,(R (R u100 (R Z1869 u68 68) 100) u108 108),Z3876,Z334⟩,⟨(R u71 Z742 71),Z2541,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1102 u30 30),(R u60 (R u57 Z3000 57) 60),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1497,Z3386,Z1497,Z1497⟩⟩,⟨⟨(R u42 Z458 42),(R u121 (R u107 Z2106 107) 121),(R (R Z4158 u56 56) u120 120),(R u42 Z458 42)⟩,⟨(R u1 Z814 1),(R u100 Z2676 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1184,(R u57 Z3112 57),Z1184,Z1184⟩,⟨Z1547,Z3563,Z1547,Z1547⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z2329,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨Z897,(R Z2776 u56 56),Z897,Z897⟩,⟨(R u121 Z1265 121),(R Z3205 u122 122),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1583,Z3616,Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1655 u92 92),Z3833,(R u65 Z69 65)⟩,⟨Z701,(R u112 (R Z2482 u108 108) 112),Z701,Z701⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u57 Z2929 57) u58 58),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨(R Z1365 u28 28),Z3319,(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1901 101),Z3881,(R u71 Z368 71)⟩,⟨Z761,(R Z2591 u122 122),Z761,Z761⟩,⟨(R u7 Z1132 7),(R u57 Z3012 57),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1528,Z3449,Z1528,Z1528⟩⟩,⟨⟨(R u76 Z469 76),(R (R u107 Z2217 107) u108 108),(R (R Z4164 u56 56) u120 120),(R u76 Z469 76)⟩,⟨Z864,(R u37 Z2710 37),Z864,Z864⟩,⟨Z1210,(R u121 Z3136 121),Z1210,Z1210⟩,⟨Z1556,Z3569,Z1556,Z1556⟩⟩,⟨⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),(R u42 Z2348 42),(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108)⟩,⟨(R u84 Z903 84),Z2796,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 Z1274 121),Z3211,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1591,Z3665,Z1591,Z1591⟩⟩⟩,⟨⟨⟨Z262,(R u42 Z1730 42),Z3860,Z262⟩,⟨(R u7 Z707 7),(R u112 (R Z2487 u108 108) 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1046 u5 5),(R u121 Z2938 121),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1390 u92 92),Z3328,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u1 Z398 1),Z1931,(R (R Z3976 u56 56) u120 120),(R u1 Z398 1)⟩,⟨(R u112 (R u76 Z791 76) 112),Z2641,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u7 Z1145 7),(R u121 (R u107 Z3039 107) 121),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1533,Z3500,Z1533,Z1533⟩⟩,⟨⟨(R Z491 u106 106),(R (R u107 Z2221 107) u108 108),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z881,(R u101 Z2742 101),Z881,Z881⟩,⟨(R u84 Z1225 84),(R u121 Z3143 121),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1560,Z3575,Z1560,Z1560⟩⟩,⟨⟨Z609,(R u112 Z2369 112),Z609,Z609⟩,⟨Z909,(R Z2803 u120 120),Z909,Z909⟩,⟨(R u121 Z1280 121),(R Z3236 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1597,Z3713,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1763 u97 97) u106 106),Z3868,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z716 7),(R u121 Z2523 121),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1058,(R u121 Z2942 121),Z1058,Z1058⟩,⟨(R Z1470 u30 30),Z3339,(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1939 101),(R (R Z4046 u56 56) u120 120),(R u65 Z424 65)⟩,⟨(R u76 Z801 76),Z2645,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u71 Z1171 71),Z3105,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1539,Z3525,Z1539,Z1539⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R u101 Z2307 101),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z887 u20 20),Z2762,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z1242 57),Z3158,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1568,Z3596,Z1568,Z1568⟩⟩,⟨⟨Z635,Z2382,Z635,Z635⟩,⟨(R u84 Z944 84),Z2843,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3261,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z1606,Z3756,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1635,Z3816,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z697,(R u107 Z2420 107),Z697,Z697⟩,⟨(R u84 Z952 84),(R u57 Z2922 57),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u112 Z3306 112),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R (R u100 (R Z1870 u68 68) 100) u108 108),Z3877,(R u7 Z336 7)⟩,⟨(R u71 Z745 71),(R Z2563 u58 58),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1121,(R u60 (R u57 Z3001 57) 60),Z1121,Z1121⟩,⟨Z1498,Z3390,Z1498,Z1498⟩⟩,⟨⟨(R u42 Z459 42),(R u44 (R u42 Z2121 42) 44),Z4160,(R u42 Z459 42)⟩,⟨(R u1 Z821 1),(R u100 (R u84 Z2683 84) 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1196,(R u57 Z3117 57),Z1196,Z1196⟩,⟨Z1550,Z3564,Z1550,Z1550⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),(R u42 Z2335 42),(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨Z899,Z2784,Z899,Z899⟩,⟨(R u121 Z1268 121),(R Z3206 u122 122),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1588,Z3619,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1657 u92 92),Z3854,(R u65 Z71 65)⟩,⟨Z702,(R u112 (R Z2483 u108 108) 112),Z702,Z702⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u92 92),(R u121 Z2935 121),(R (R u84 (R Z1021 u68 68) 84) u92 92),(R (R u84 (R Z1021 u68 68) 84) u92 92)⟩,⟨Z1367,Z3321,Z1367,Z1367⟩⟩,⟨⟨(R u71 Z369 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3883,(R u71 Z369 71)⟩,⟨Z772,(R Z2593 u122 122),Z772,Z772⟩,⟨(R u7 Z1135 7),(R u121 Z3036 121),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1529,Z3458,Z1529,Z1529⟩⟩,⟨⟨(R u76 Z477 76),(R (R u107 Z2218 107) u108 108),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z869,(R u37 Z2716 37),Z869,Z869⟩,⟨(R u84 Z1213 84),(R u121 Z3137 121),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1557,Z3570,Z1557,Z1557⟩⟩,⟨⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),Z2349,(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108)⟩,⟨(R u84 Z904 84),Z2797,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z1276 121),(R Z3233 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1592,Z3668,Z1592,Z1592⟩⟩⟩,⟨⟨⟨Z287,(R u100 Z1750 100),Z3861,Z287⟩,⟨(R u7 Z710 7),(R u57 Z2490 57),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1049 u5 5),(R u121 Z2939 121),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R Z1391 u92 92),Z3331,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1932 101),(R (R Z4013 u56 56) u120 120),(R u65 Z415 65)⟩,⟨(R u76 Z795 76),Z2642,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z1163 71),(R u121 Z3040 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1534,Z3501,Z1534,Z1534⟩⟩,⟨⟨Z493,(R u37 Z2278 37),Z493,Z493⟩,⟨Z882,Z2748,Z882,Z882⟩,⟨(R Z1232 u120 120),(R u121 Z3144 121),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1562,Z3579,Z1562,Z1562⟩⟩,⟨⟨(R Z621 u5 5),(R u112 Z2371 112),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z917,(R Z2805 u120 120),Z917,Z917⟩,⟨Z1288,Z3258,Z1288,Z1288⟩,⟨Z1598,Z3752,Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u107 (R u100 Z1799 100) 107),Z3873,(R u71 Z320 71)⟩,⟨(R u7 Z720 7),(R u121 Z2525 121),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1060,(R u121 Z2944 121),Z1060,Z1060⟩,⟨Z1494,Z3382,Z1494,Z1494⟩⟩,⟨⟨Z440,(R u112 (R u100 Z2048 100) 112),(R (R Z4061 u56 56) u120 120),Z440⟩,⟨(R u112 (R u76 Z802 76) 112),Z2647,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨(R u71 Z1172 71),(R u57 Z3106 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1543,Z3531,Z1543,Z1543⟩⟩,⟨⟨(R u76 Z525 76),(R u101 Z2311 101),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z891 84),Z2770,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u57 Z1244 57),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1569,Z3613,Z1569,Z1569⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R Z2404 u39 39) u43 43) u48 48),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z945 84),Z2850,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1331,Z3262,Z1331,Z1331⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3757,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z1653 u92 92),Z3823,(R u1 Z43 1)⟩,⟨Z699,(R u107 Z2427 107),Z699,Z699⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u57 Z2924 57),(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨(R Z1363 u28 28),(R (R Z3312 u120 120) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3879,(R u7 Z342 7)⟩,⟨(R u71 Z748 71),(R Z2588 u122 122),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1123,(R u60 (R u57 Z3003 57) 60),Z1123,Z1123⟩,⟨Z1499,Z3425,Z1499,Z1499⟩⟩,⟨⟨(R u42 Z460 42),(R u44 (R u42 Z2130 42) 44),Z4161,(R u42 Z460 42)⟩,⟨(R u1 Z823 1),(R u100 (R u84 Z2689 84) 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u57 Z3118 57),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1553,Z3566,Z1553,Z1553⟩⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z2339,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,⟨(R u84 Z901 84),Z2786,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z1270 121),(R Z3207 u122 122),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1589,Z3620,Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z1658 u92 92),Z3858,(R Z87 u68 68)⟩,⟨Z703,(R u112 (R Z2484 u108 108) 112),Z703,Z703⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u92 92),(R u121 Z2936 121),(R (R u84 (R Z1022 u68 68) 84) u92 92),(R (R u84 (R Z1022 u68 68) 84) u92 92)⟩,⟨(R Z1388 u92 92),Z3322,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z387,(R u37 Z1911 37),Z3886,Z387⟩,⟨(R (R Z780 u12 12) u48 48),Z2594,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u7 Z1139 7),(R u121 (R u107 Z3037 107) 121),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1530,Z3469,Z1530,Z1530⟩⟩,⟨⟨(R u76 Z478 76),(R (R u107 Z2219 107) u108 108),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z871,(R u101 Z2729 101),Z871,Z871⟩,⟨(R u84 Z1220 84),(R u121 Z3138 121),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1558,Z3572,Z1558,Z1558⟩⟩,⟨⟨Z602,(R u112 Z2358 112),Z602,Z602⟩,⟨(R u84 Z905 84),Z2799,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z1277 121),(R Z3234 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1594,Z3670,Z1594,Z1594⟩⟩⟩,⟨⟨⟨Z290,(R u100 Z1751 100),Z3864,Z290⟩,⟨(R u7 Z713 7),(R u121 Z2516 121),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1051,(R u121 Z2940 121),Z1051,Z1051⟩,⟨(R Z1392 u92 92),Z3333,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1933 101),(R (R Z4030 u56 56) u120 120),(R u65 Z418 65)⟩,⟨(R u76 Z796 76),Z2643,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u71 Z1165 71),(R u121 (R u107 Z3041 107) 121),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1535,Z3505,Z1535,Z1535⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R u37 Z2285 37),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z883,Z2753,Z883,Z883⟩,⟨Z1235,(R u121 Z3149 121),Z1235,Z1235⟩,⟨Z1563,Z3589,Z1563,Z1563⟩⟩,⟨⟨Z628,Z2375,Z628,Z628⟩,⟨Z932,Z2806,Z932,Z932⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3259,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z1600,Z3753,Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R u100 Z1845 100),Z3874,(R u71 Z321 71)⟩,⟨(R u71 Z739 71),(R u121 Z2529 121),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1076,(R (R u121 Z2945 121) u122 122),Z1076,Z1076⟩,⟨Z1495,Z3384,Z1495,Z1495⟩⟩,⟨⟨(R u42 Z450 42),(R u112 (R u100 Z2055 100) 112),(R (R Z4075 u56 56) u120 120),(R u42 Z450 42)⟩,⟨(R u112 (R u76 Z803 76) 112),(R u60 Z2649 60),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R u71 Z1175 71),(R u57 Z3110 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1544,Z3534,Z1544,Z1544⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R u101 Z2317 101),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u84 Z892 84),Z2771,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u57 Z1245 57),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1581,Z3614,Z1581,Z1581⟩⟩,⟨⟨(R Z651 u69 69),(R u112 (R u107 Z2409 107) 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z947 84),(R (R Z2855 u103 103) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3263,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3776,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1661248 ok1661248)
