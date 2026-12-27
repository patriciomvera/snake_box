import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1191667 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 68725718556701) (lf 3375457)) (node (lf 1812127763) (lf 11585104751532957909018) (lf 16040911047) (lf 16912539772)) (node (lf 121506840682645) (lf 106115288670369) (lf 8523833403) (lf 123156845821996)) (node (lf 11476983971) (lf 132506252353737) (lf 3326235) (lf 1966280))) (node (node (lf 73735) (lf 106114751766697) (lf 139103053717709) (lf 3424633)) (node (lf 117108525703317) (lf 103916399599773) (lf 8389500973) (lf 123155503644696)) (node (lf 10805829783) (lf 1630279) (lf 139104060407996) (lf 139650057355316)) (node (lf 98967590576290) (lf 120960574849172) (lf 3309873) (lf 123159530176596))) (node (node (lf 24740957888517) (lf 169328347856932) (lf 123710025195735) (lf 10200743943)) (node (lf 1261025489527685140) (lf 35738356244511) (lf 132507192090799) (lf 117658213859356)) (node (lf 35736342732817) (lf 1794253) (lf 3252619) (lf 13423296570)) (node (lf 32438613270563) (lf 123709622509769) (lf 3408193) (lf 16913399932))) (node (node (lf 1187857) (lf 101167352037526) (lf 123710025212065) (lf 1105987)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 974931) (lf 14362673238)) (node (lf 106113677861009) (lf 15906480325) (lf 3211535) (lf 16107700288)) (node (lf 11068532859376786292748) (lf 14832853147) (lf 3424597) (lf 11068532859376786292748)))) (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 123709890978005) (lf 3514795)) (node (lf 29139004465171) (lf 855787295844155546) (lf 7315742763) (lf 11275534360)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 68727732019293) (lf 139649520484396)) (node (lf 29140078338083) (lf 5839167571) (lf 3178785) (lf 14228774996))) (node (node (lf 1122439) (lf 132504104607917) (lf 9298167940976811344076) (lf 3187075)) (node (lf 116560313417877) (lf 139101174472885) (lf 139104127639725) (lf 139648178307096)) (node (lf 12819095707) (lf 1035941177416278150) (lf 14093884496544902398014) (lf 1638582)) (node (lf 127005875314855) (lf 12618104422856248672278) (lf 3391797) (lf 123159664394326))) (node (node (lf 95118293082253) (lf 103916265447573) (lf 140202833862815) (lf 1376263)) (node (lf 84122774184073) (lf 11732696719070832476190) (lf 140203773485287) (lf 138548935098396)) (node (lf 53330676293649) (lf 5436448837) (lf 3350935) (lf 117660227125306)) (node (lf 102816082665643) (lf 123709622493337) (lf 3547567) (lf 102816082665643))) (node (node (lf 3288473609) (lf 101717107974313) (lf 1013431976714698912) (lf 1695879)) (node (lf 119859250970779) (lf 140200551833759) (lf 679987) (lf 16912810108)) (node (lf 7084274890716363292816) (lf 663631) (lf 3227925) (lf 14227767363)) (node (lf 6936768500368374268044) (lf 53332555817045) (lf 3408215) (lf 6936768500368374268044)))) (node (node (node (lf 1409359877) (lf 35737416622125) (lf 121510733455517) (lf 3244399)) (node (lf 29138736029701) (lf 103366643761306) (lf 1941739) (lf 102264782405656)) (node (lf 4228128799) (lf 581699) (lf 1711436586065690716) (lf 13423247412)) (node (lf 3557138469) (lf 51132995624981) (lf 3195179) (lf 1884367))) (node (node (lf 1122313) (lf 132503030800529) (lf 9298167940976408625308) (lf 3416479)) (node (lf 118209782161559) (lf 103915996946589) (lf 139104127393965) (lf 12215091228)) (node (lf 14966841503) (lf 936859236700815496) (lf 17114710238) (lf 14362787926)) (node (lf 6789194545579406164104) (lf 122060287959238) (lf 3522869) (lf 139652339056726))) (node (node (lf 253969) (lf 103366442524836) (lf 9371954918371161129118) (lf 12080021511)) (node (lf 7969822186296669536392) (lf 140200686117051) (lf 132507191877809) (lf 1491112)) (node (lf 123705863954585) (lf 7315497029) (lf 3547567) (lf 138550948364346)) (node (lf 129205167038635) (lf 977398781112287384) (lf 3244363) (lf 129205167038635))) (node (node (lf 10805715081) (lf 101717107875993) (lf 1892515) (lf 14362402902)) (node (lf 10478164982626875818004) (lf 1581121) (lf 8523800663) (lf 102266124582956)) (node (lf 8265006124671624741008) (lf 1712335) (lf 3375385) (lf 1966147)) (node (lf 8707709974640019669132) (lf 51133398294557) (lf 3178845) (lf 8707709974640019669132)))) (node (node (node (lf 4630618117) (lf 106114751783085) (lf 123709890928797) (lf 3391859)) (node (lf 46732801187861) (lf 139101174472891) (lf 1941613) (lf 10201194520)) (node (lf 6375596059) (lf 5704818693) (lf 16980476092) (lf 123157382692916)) (node (lf 99517413499043) (lf 1531274456545656852) (lf 3178801) (lf 16913129596))) (node (node (lf 110512261177481) (lf 3959840803) (lf 69825498701855) (lf 3359103)) (node (lf 963870386017198214) (lf 7084401006900703232156) (lf 1648378493627121710) (lf 13423050780)) (node (lf 35736342749209) (lf 630851) (lf 140203706269886) (lf 16912924796)) (node (lf 828759099802173576) (lf 122060220711062) (lf 3277119) (lf 139653010145376))) (node (node (lf 1302663) (lf 105015777091735) (lf 1585320401457348640) (lf 12482723847)) (node (lf 32437673631771) (lf 140200686117039) (lf 1085498367919390896) (lf 1638568)) (node (lf 123705863938201) (lf 14027432133) (lf 3178765) (lf 116561118134336)) (node (lf 26941055131661) (lf 6241869851) (lf 3178833) (lf 26941055131661))) (node (node (lf 14027071633) (lf 864792845495894168) (lf 892965) (lf 1884295)) (node (lf 86322065875085) (lf 1441187619047604256) (lf 8389615707) (lf 11543371820)) (node (lf 10699336765825203077155) (lf 1712209) (lf 3522841) (lf 14228717652)) (node (lf 4228259887) (lf 53332555767837) (lf 3244383) (lf 4228259887))))) (node (node (node (node (lf 155655) (lf 12819243183) (lf 68725718491165) (lf 3408225)) (node (lf 1220629) (lf 11585104749883086422042) (lf 130857387475110) (lf 17046683655)) (node (lf 121506572181645) (lf 7121298999747529801888) (lf 8255266875) (lf 15436447788)) (node (lf 1368227) (lf 123709085524113) (lf 3391773) (lf 16913072252))) (node (node (lf 188423) (lf 97318390276241) (lf 121510330736797) (lf 3449251)) (node (lf 117110136316053) (lf 139100906021037) (lf 68726792233005) (lf 15436283928)) (node (lf 12819112095) (lf 1468216364241534982) (lf 2089087) (lf 12483739706)) (node (lf 161631296610310) (lf 1761367) (lf 3326257) (lf 15436775508))) (node (node (lf 42334217805837) (lf 169328347856916) (lf 140202833862875) (lf 10201653272)) (node (lf 1261021641035644936) (lf 69823350956091) (lf 140203907735783) (lf 123155772080156)) (node (lf 53330676293661) (lf 1794255) (lf 3260675) (lf 12482895930)) (node (lf 58827831877675) (lf 123709622509721) (lf 3440961) (lf 17047617662))) (node (node (lf 1140957193) (lf 855785096552431766) (lf 123709890961569) (lf 1638407)) (node (lf 102815008792731) (lf 140200551866543) (lf 974899) (lf 15033761888)) (node (lf 123705863905425) (lf 15906611405) (lf 3244303) (lf 138551351017536)) (node (lf 11068532857727317475340) (lf 14967070875) (lf 3490133) (lf 11068532857727317475340)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 139103322218715) (lf 3457381)) (node (lf 46732801122323) (lf 104466222637226) (lf 7449960491) (lf 94568200896536)) (node (lf 8117414157133615939732) (lf 869299194036617376) (lf 1711436586065690716) (lf 12215287860)) (node (lf 3020202019) (lf 6107603027) (lf 3277089) (lf 14362001487))) (node (node (lf 1237127) (lf 132503030833297) (lf 8265136760400524181660) (lf 3219847)) (node (lf 1237015) (lf 106115557073053) (lf 139104396091597) (lf 11275567132)) (node (lf 14966579355) (lf 1035945575865442438) (lf 14093884496544365527102) (lf 1491023)) (node (lf 127005875298467) (lf 12618104419007622332438) (lf 3424565) (lf 15436791894))) (node (node (lf 112710479126669) (lf 101716973625493) (lf 140202699612375) (lf 1376391)) (node (lf 119307280507017) (lf 106115691405495) (lf 8855513644349823500462) (lf 139648446742556)) (node (lf 87046200935750735069642768) (lf 6241787981) (lf 3416479) (lf 123157785346106)) (node (lf 129204361732267) (lf 119311307448473) (lf 3227975) (lf 129204361732267))) (node (node (lf 5435957257) (lf 101717107974297) (lf 1013431976446263456) (lf 14227767303)) (node (lf 1286173) (lf 7084410014100092207262) (lf 1666398940255895602) (lf 17047027838)) (node (lf 8264866511433774596240) (lf 647239) (lf 3211543) (lf 14362001475)) (node (lf 8707709976289488486564) (lf 68725987057755) (lf 3424599) (lf 8707709976289488486564)))) (node (node (node (lf 2483101701) (lf 35737416605713) (lf 139103053766813) (lf 3285391)) (node (lf 46730922074117) (lf 106115557187765) (lf 15906726059) (lf 105563317338136)) (node (lf 6375612447) (lf 680003) (lf 208915598770268) (lf 12080242740)) (node (lf 3557072901) (lf 1531274456545771588) (lf 3326251) (lf 1966159))) (node (node (lf 1188959098322862084) (lf 3959857203) (lf 1826911) (lf 3441021)) (node (lf 118209782210711) (lf 139100905971885) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 8191210140627843104918) (lf 972888033719779464) (lf 17114710206) (lf 15033876576)) (node (lf 828759099802173604) (lf 999917878962077846) (lf 3359035) (lf 15436873824))) (node (node (lf 9961593105864873607174) (lf 103366442524820) (lf 9371950412022486253726) (lf 12080701492)) (node (lf 7969822190145161576584) (lf 106115691372719) (lf 132507124990160) (lf 12483625018)) (node (lf 123708011454623) (lf 5167947789) (lf 3178761) (lf 139650460008506)) (node (lf 1053937981860438178) (lf 1794139) (lf 3260747) (lf 1053937981860438178))) (node (node (lf 11879456905) (lf 101716973658265) (lf 1925283) (lf 15033171975)) (node (lf 10478164982626875817996) (lf 35738356162593) (lf 3080310) (lf 105564659515436)) (node (lf 8265006124671490523280) (lf 1695943) (lf 3408153) (lf 16912449603)) (node (lf 8707709976289488437388) (lf 68725718605853) (lf 3195229) (lf 8707709976289488437388)))) (node (node (node (lf 2483200005) (lf 132503030849709) (lf 139103322218701) (lf 3252619)) (node (lf 46732801122309) (lf 103916399665325) (lf 8389501035) (lf 13892780056)) (node (lf 4228112407) (lf 117111747322053) (lf 16980345020) (lf 15436513332)) (node (lf 99517413531813) (lf 120960776315076) (lf 3211569) (lf 17046683727))) (node (node (lf 110512261243017) (lf 3959840787) (lf 69825364418591) (lf 3383707)) (node (lf 1253401) (lf 9298023808194401632412) (lf 1648386740299874350) (lf 10469629980)) (node (lf 53330676293663) (lf 745539) (lf 3187075) (lf 17047142526)) (node (lf 828759099802157192) (lf 123709622509781) (lf 3326271) (lf 1966310))) (node (node (lf 1433735) (lf 855785096552431766) (lf 1585320401457250336) (lf 12483354682)) (node (lf 32437539397651) (lf 140200686117023) (lf 132507124760752) (lf 1376335)) (node (lf 106113677893777) (lf 14832771277) (lf 3195149) (lf 117660629778496)) (node (lf 26941055082509) (lf 6376087579) (lf 3211601) (lf 26941055082509))) (node (node (lf 7674638256168252833928) (lf 864792845361676440) (lf 565285) (lf 1966087)) (node (lf 121506572230797) (lf 175926222913568) (lf 8389615675) (lf 13892943916)) (node (lf 11208532131) (lf 1513254010252525584) (lf 3195163) (lf 14362935382)) (node (lf 7449485359) (lf 68725987057741) (lf 3277151) (lf 7449485359))))) (node (node (node (node (lf 286727) (lf 11745452199) (lf 105180088500219139439820828) (lf 3440993)) (node (lf 29138736029715) (lf 105016045559963) (lf 1925227) (lf 17046757502)) (node (lf 121508719730837) (lf 869299194305118384) (lf 8255135803) (lf 16107536428)) (node (lf 1400995) (lf 132505178546321) (lf 3440925) (lf 17047289982))) (node (node (lf 319495) (lf 132503030833321) (lf 139103053717661) (lf 3506553)) (node (lf 117110136348821) (lf 139100906021021) (lf 139104396091627) (lf 16107372568)) (node (lf 14966595743) (lf 127008023060679) (lf 14093884496544902529118) (lf 12886392896)) (node (lf 100616656707747) (lf 52232641470487) (lf 3309875) (lf 16107864148))) (node (node (lf 9887797112474236461060) (lf 1387137825643986964) (lf 123710025195679) (lf 10469212167)) (node (lf 1261025489527685128) (lf 69823350956079) (lf 132507192058031) (lf 15436316700)) (node (lf 35736342700049) (lf 1925339) (lf 3285391) (lf 13893058618)) (node (lf 10994736874783114616866) (lf 119311441666201) (lf 3506497) (lf 139654889193596))) (node (node (lf 3288473613) (lf 104465886920854) (lf 1013431976714764496) (lf 1638535)) (node (lf 120409073885339) (lf 140200551866527) (lf 1007699) (lf 1884328)) (node (lf 123708011454617) (lf 14832738445) (lf 3260687) (lf 139650862661696)) (node (lf 130304812916909) (lf 122060556427418) (lf 3539285) (lf 130304812916909)))) (node (node (node (lf 1327238) (lf 16040583343) (lf 123709890977949) (lf 3359083)) (node (lf 29139004497941) (lf 104466222637210) (lf 13355992209000642732074) (lf 98966247473176)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 208915598884972) (lf 102266661453876)) (node (lf 3557072931) (lf 5704933395) (lf 3424547) (lf 15033172047))) (node (node (lf 1368199) (lf 106114751733905) (lf 9298167940976811344028) (lf 3375485)) (node (lf 10256777031044682629126) (lf 139101174472877) (lf 139104396091565) (lf 94568469331996)) (node (lf 12819095703) (lf 119310502125765) (lf 14093884494345342271550) (lf 1695926)) (node (lf 8486285992611741450374) (lf 12618104422856248573974) (lf 3473717) (lf 16107880534))) (node (node (lf 112711552966797) (lf 103915996881045) (lf 140202699579551) (lf 11543085063)) (node (lf 6789122479188201341064) (lf 106115691405487) (lf 9372022478413690945710) (lf 11544100908)) (node (lf 106113677910173) (lf 5436448781) (lf 3449251) (lf 15436562490)) (node (lf 102815948431523) (lf 123709622395033) (lf 3162443) (lf 102815948431523))) (node (node (lf 3288604689) (lf 106115288719529) (lf 1013430876934635680) (lf 14228185172)) (node (lf 10477894764999764770828) (lf 9371810785588751483038) (lf 1040503) (lf 98967589650476)) (node (lf 8265006124671624773784) (lf 778319) (lf 3227927) (lf 15033172035)) (node (lf 8707655931444491223180) (lf 53332555816989) (lf 3359067) (lf 8707655931444491223180)))) (node (node (node (lf 4630585349) (lf 1369121227842879504) (lf 123709890928845) (lf 3482023)) (node (lf 46732801155093) (lf 106115557187757) (lf 1958123) (lf 10201096216)) (node (lf 2080595991) (lf 1613893) (lf 139104127525053) (lf 13893009460)) (node (lf 95119098552483) (lf 1531274456545771540) (lf 3391789) (lf 1966287))) (node (node (lf 92919001391241) (lf 3557187619) (lf 69825498701915) (lf 3506557)) (node (lf 819742003801809030) (lf 139100905971869) (lf 1957999) (lf 105563585773596)) (node (lf 1318945) (lf 972891882211819656) (lf 17114579134) (lf 1884342)) (node (lf 792726454291169416) (lf 122060287959190) (lf 3391803) (lf 16107962464))) (node (node (lf 1187975) (lf 101167217803412) (lf 1843297) (lf 1490951)) (node (lf 7969822190145161560200) (lf 106115691372703) (lf 132507124990128) (lf 12886278208)) (node (lf 88521223381137) (lf 7315628109) (lf 3211529) (lf 13423345728)) (node (lf 1053944579064422562) (lf 6376104027) (lf 3293515) (lf 1053944579064422562))) (node (node (lf 14026940553) (lf 106115288604825) (lf 15705358498) (lf 15033491552)) (node (lf 10478164982626875768844) (lf 175926223028272) (lf 8523849851) (lf 11543273516)) (node (lf 1335331) (lf 1827023) (lf 3424537) (lf 17046683715)) (node (lf 1433647) (lf 53332555767885) (lf 3244381) (lf 1433647)))) (node (node (node (lf 4630814725) (lf 106114751783081) (lf 123709890863261) (lf 3375481)) (node (lf 83418980732527781374738436) (lf 103916399665309) (lf 68726792478765) (lf 116558433779736)) (node (lf 6375596055) (lf 13691846853) (lf 139104060407996) (lf 16107601972)) (node (lf 94569275629730) (lf 120960776315028) (lf 3244337) (lf 17047347326))) (node (node (lf 900803498022609030) (lf 11289668610479358230546) (lf 105784551419033653416149022) (lf 3408255)) (node (lf 18143619768341) (lf 1564735) (lf 132507192090855) (lf 13892812828)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 3195139) (lf 105565599039546)) (node (lf 1400875) (lf 119311441764553) (lf 3350935) (lf 16913318012))) (node (node (lf 1433759) (lf 104465954168998) (lf 1585320401323032608) (lf 12886007872)) (node (lf 50031738724379) (lf 105015911309487) (lf 132506990543024) (lf 1695912)) (node (lf 123705863938193) (lf 15906513101) (lf 3326221) (lf 123158187999296)) (node (lf 59926672416805) (lf 104576584825608357357961242) (lf 3342673) (lf 59926672416805))) (node (node (lf 1812111379) (lf 1531963) (lf 7315431461) (lf 1966215)) (node (lf 88521223348365) (lf 106115691421881) (lf 8523833451) (lf 116559775957036)) (node (lf 11476967587) (lf 132506252353741) (lf 3244315) (lf 15034024032)) (node (lf 4228243499) (lf 68725987057693) (lf 3318163) (lf 4228243499))))) (node (node (node (node (lf 286739) (lf 16040452267) (lf 105181121531399715726917660) (lf 3490145)) (node (lf 46730922074131) (lf 105015911211163) (lf 7449976939) (lf 85772107743256)) (node (lf 121508719730829) (lf 869299194305118368) (lf 2072701) (lf 138550008840236)) (node (lf 1351717) (lf 132506252353681) (lf 3522845) (lf 14227767375))) (node (node (lf 581639) (lf 106114751766673) (lf 139103053652125) (lf 3539321)) (node (lf 98966516727957) (lf 106115557138605) (lf 132507057873069) (lf 138548666662936)) (node (lf 10671579287) (lf 963883583378350214) (lf 14093884496544902529086) (lf 1491011)) (node (lf 100617059377319) (lf 12618104422856248672326) (lf 3375413) (lf 138552693194836))) (node (node (lf 9887797121270329483268) (lf 169328347742228) (lf 140202833862871) (lf 10470088732)) (node (lf 1261025489527668744) (lf 69823350956063) (lf 140203907735727) (lf 16107405340)) (node (lf 53330676293657) (lf 128657491869900) (lf 3293443) (lf 116560715481146)) (node (lf 96218878664867) (lf 123709622493385) (lf 3522881) (lf 96218878664867))) (node (node (lf 2214731785) (lf 106115288719541) (lf 1013431976714764448) (lf 1105999)) (node (lf 102265185861787) (lf 140200551833775) (lf 1007667) (lf 1966248)) (node (lf 123708011454609) (lf 8707854109071898083468) (lf 3326223) (lf 1638467)) (node (lf 130304812884133) (lf 1810525) (lf 3359063) (lf 130304812884133)))) (node (node (node (lf 872488965) (lf 1450033) (lf 139103053766869) (lf 3211631)) (node (lf 46731190542357) (lf 855787295844155546) (lf 16040960235) (lf 12215058456)) (node (lf 8117414157133615890572) (lf 565315) (lf 208915598884956) (lf 12080144436)) (node (lf 29140078338053) (lf 1744981) (lf 3326247) (lf 1884239))) (node (node (lf 1630343) (lf 132504104607913) (lf 9298154428528259072156) (lf 3391869)) (node (lf 100615985504407) (lf 139101174472861) (lf 132507057627309) (lf 98966515908636)) (node (lf 14966579351) (lf 972891882211819716) (lf 140203773386943) (lf 14228570196)) (node (lf 97318121824393) (lf 119311441649815) (lf 3506485) (lf 138552827412566))) (node (node (lf 112161729937549) (lf 846777897163456660) (lf 8265145767599913156766) (lf 11543830572)) (node (lf 7969822190145161576596) (lf 106115691405471) (lf 132507192107217) (lf 12080971828)) (node (lf 123705863954589) (lf 6241755205) (lf 3514795) (lf 16107651130)) (node (lf 129204227498147) (lf 1008925627905638600) (lf 3195211) (lf 129204227498147))) (node (node (lf 5436219409) (lf 106115288719513) (lf 1925351) (lf 14362001415)) (node (lf 85837127537679366701088780) (lf 9371806279240076607646) (lf 974935) (lf 12215222316)) (node (lf 8265006124671624773776) (lf 909391) (lf 3277079) (lf 1884227)) (node (lf 8707709976289488486540) (lf 68725718605909) (lf 3490139) (lf 8707709976289488486540)))) (node (node (node (lf 2483134469) (lf 97318524526761) (lf 139103322218709) (lf 3359091)) (node (lf 29139004465157) (lf 106115557187741) (lf 16040943787) (lf 13423018008)) (node (lf 4228112411) (lf 5704884293) (lf 16980476124) (lf 117659824472116)) (node (lf 99517145063587) (lf 1531270608053633044) (lf 3522861) (lf 16912449615))) (node (node (lf 110511187435657) (lf 3557187603) (lf 69825498701911) (lf 3539325)) (node (lf 963857191877664902) (lf 139100905906333) (lf 69826438324271) (lf 10469531676)) (node (lf 35736342749213) (lf 972891882211803272) (lf 140203706269886) (lf 1966262)) (node (lf 828755251310133384) (lf 118761685827734) (lf 3211583) (lf 138553498501216))) (node (node (lf 1302673) (lf 103366241058964) (lf 53332690051105) (lf 1491079)) (node (lf 1269787) (lf 140200686117047) (lf 1085498367919390896) (lf 1376323)) (node (lf 106113677893785) (lf 7315496973) (lf 3326217) (lf 13893107776)) (node (lf 1417261) (lf 6241869907) (lf 3342667) (lf 1417261))) (node (node (lf 11879587985) (lf 833265998702641304) (lf 892997) (lf 1884167)) (node (lf 121506840682651) (lf 175926223028256) (lf 8389615723) (lf 13423181868)) (node (lf 2885984291) (lf 1958095) (lf 3490073) (lf 1638479)) (node (lf 3288719403) (lf 68725987057749) (lf 3277149) (lf 3288719403)))) (node (node (node (lf 1105927) (lf 132503030849705) (lf 139103322218653) (lf 3408249)) (node (lf 99516339658901) (lf 139100906021045) (lf 8389501005) (lf 117657945423896)) (node (lf 6375858207) (lf 14228750533) (lf 139104060407996) (lf 138550545711156)) (node (lf 98967322140834) (lf 118761551593620) (lf 3260721) (lf 117661971955796))) (node (node (lf 24740957921293) (lf 1482805) (lf 105785658223678075989245982) (lf 3441023)) (node (lf 10330320810210796666888) (lf 35738356244527) (lf 140203907735787) (lf 116558702215196)) (node (lf 53328528777241) (lf 1695949) (lf 3227907) (lf 12482797626)) (node (lf 32438747504683) (lf 119311441764505) (lf 3375425) (lf 17047535742))) (node (node (lf 927837191354318982) (lf 104465954168982) (lf 123710025212113) (lf 548871)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 1007735) (lf 14228455508)) (node (lf 123708011454621) (lf 14832738501) (lf 3162383) (lf 15436611648)) (node (lf 11068532859376786292772) (lf 14967087323) (lf 3391829) (lf 11068532859376786292772))) (node (node (lf 5570207763) (lf 11585104751532957909034) (lf 195720318058532) (lf 16912449543)) (node (lf 103914654638229) (lf 106115691389089) (lf 8523833435) (lf 117659287601196)) (node (lf 1351843) (lf 123709085556881) (lf 3277083) (lf 1884360)) (node (lf 7449468971) (lf 68725718556749) (lf 3342687) (lf 7449468971))))))
set_option maxRecDepth 524288 in
private def p1191667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x258e2f3861c90b300ec42c496185b214d24afc37706e2136a4adc19112b5257628784e50725256e1f385a887570e241d5495984be251e015800c8b53251c12085a90b5618c4311861f0c6613cc26f850e886321bc43b442d88620d04216495784ba069c02f80af04bd25560d482609273138c270893892932524121495389ea13b4437850e92a313a427087e6929f00ac01783b8929b196c02f494b928e1f9c12184df129316ac0b9850e928f138c43788d2928b125c0e94943832a07340f44941846200e40dc493f89ea14a249ec03b037124ee11083049273090c404c809072924de279861f0c62177c04c891f0fcd24d627d893387fa143a2ebc5d7067924c604a892c925f0a6c12b492d925a031a2bbc5770c121894279492d8aee18242d782429257103c1f2412384c2097c104812290df21bc31744d7892e135a494c0db09e5249e15e8264924b025406348f587ee0e52479c32511e623d2491c4e5072924862d485df048a247e274839491af235c1ca482f834a20ba435c2270432017a2bcc86b0aed15d631185748aa315442bc491d8ac2014a407c80f018d246e052825292330dec02985d90c52157a48bc1a904b917462e8833c922b04f417b480d901a177a489c0b1076d24460a380c0921f02c412f490d857a0972485c0b104e2097a484c095072d1f9e3f384f2920f069412e45d38bee151619e85450ba5241602681f2920718242bb480582a22012480c0b104c1209e0a388270a1923fe04a82468bcf18ec2f348fd86c6124c1a342938526094247dc0530592159430985b891f312fc25284d291ef13b427948f588de0d1a479c441076123c609a82f6843f087c02f48ef8d8a23b632388eb88e20032474c2d7110d239e1c2805e91cb12ac1a348e3870e11aa2e6c325076114ee29d85cd06792386058888091bf18ac29e43e389ea14320b9c6230c6505b60b6805702e504ae09583e308a114b61c483a88a5714b426f852a91bb140413f48db89c6139c29448d9898e087c26d48d78c66178631185e08c2b185412b48d5839a0a2a469c4e70a1d232e465805f11a3038c16f828c9197072446548c38392230a144c289029a072402f48cf8b9e0cf2466c29b0519232e16e828a9193112429a454b85f621ec2e084e10a96177c1cb42e585c60b9402f48c789c213ca462c4470a69230e071805e9183038c14848bf839a0a4244cc0a111310b3e27184f2859b0b3416748bd886e14a245dc7fd051522e610b805e916f109445ac2a50a3522ce25085129163107c28d428f839a0a3a457c41f115b0ad428d48ab80d221ea40cc643103122a6445831e914f0af412f48a5884a0abc28d48a3883e056416dc381079a11b216cc2d905b6017a450c1b902f606ea44fc809072d22760e681ea91370a941464899884a0e7244bc473068d225627786e5064a1b822c1c6310b05148625685209127089425684dc9123177c2a5861f111f13bc279488d833608940dd488b86c20d7c28b4889835206da422c19b1089221e2618532910b12b428b48838f9a0952440c325076d21fe27a887d894214322cac5950c3d21ee2a682fa90f3100443bc4fb0a1d21d61fc80f490e7139428748718b5221be2a5861f09e521b60d2800c859f0b3c02f486b8c1218d2434c2030247048c02f4867834a09822c3c5510b0d219610e805e90c706ec0dc817b034121860cb82508a9b170c19ac54d0c4213ca199c33506660d6418f485f87120e5a42ec38109b9216e256851890b30c9419a48578ad62156315857a8b2b18c42ca48538cfa0032428c3e70739213e4278221044a1d82427c6f3045e1c12426c6530019212e3eb85c09093193c006484787f20e62422c2b304a1210e1c08334908319b43c4805e907f1974006483d8cb6003241dc2a90a3520e60b2846c906f111c29846019036180241ac35f063920ce0bf82509063014c19e85610c56173a417c25d04c204b405b482d88320e72415c4250a3520a62198534904f1fb417d482588b2208e2e286078c12181a410c4590c5e18c4301481f87f2050c22c481d81ae0a0240dc63b0c7120663e68250902f188c310481581ca0f922f5c63f0c4617aa409c41d081a0d1a408c5510b61203e2d4880d8c6215ca405c80b0c6615342d585e1048211ec1c9480b8a1e144c273847908ee09041c988098a9e16ba403c4010a1d20160b1805e8c2f185c2754803806203122a9c0530066157c31485529003029412b47ff853a095a3fec1cd0019159e02481f28a93014c2a485668ff70ff422c47f9809201ea3fbc19104811fd60a9816700bd144624c85108bc7051c17b454f8a9e178a3f9c233048507560f981ef02fa075220ac409082a0d1a3f8c7ed05ed1fbe0a382f70a1e1fb62e087eb8c6218ba3f4c38708d118560cc800c8c17039c1f240db85ee036631086230b85010607a80f10082036c06c85418012014c29e862b0ac114fe00485410a7d16b62d686150c151f9e30f854b0b52090a3f2c2330481171e2a885c68fc70b5c17082b88fc318c42ef47df80120cf429f861b0ba11f7620b85168fb715342d547d9870e08c426d47d78c6216a23eac06d0b33014c10a855f0c5216623e9c19b04a10a1e150828703dd053e0ae814f00bd1f46155815f06111f3e26385328f9b065c00647cb835206e23e4c17d00191f1e2098427068d) (ReplayFast.packedGroup 6 0x23ba14ac3df0a690a26313861f0b9218c42d885df050f247c121415f87ce057c0f7c56512921aca0afc15f0a0e0e3c197842d052a1204217836306ca07bc0e482210fea0c22114c9490d950886015802d04c9057e1f382d7059615944c2410984e2255a080c099131103ee03c83e712921ad207bc8d70a1d01e610683e700f203dc15580fb0452089c083810107ce04240af826f060d040607d82290f2a04020f6c0b10765040615583e701f608a411381070201072e02f8173805600b412d410785ae232408341598e8a253207dc0fb0fa1042643b86370b9216c43f980950d4904061a1874e81f70af4155815f07ce040411984fb10ee18b431b863b0b9216cc2d882810fe6035c04180950212012407d869b0c8625ba083c37112dd040616582ab081a0f9c3a2865b12de01240808691012a0a1c0c381f311fa07a2080c2ab02be03ee137830c81ef03dc4ad884f0da903de3b080f700f21d5c409820d07ce129c07d82a1020e1cf411988770c6e17242d88241030e07b424b89530a661d9207dc7571026129c1f3810101f61cf40b985aa81f71d5c40984a70cba040439e82330fe6090404a81870d2607cc0f58159009203ec0e5849700be02bc099845f09b103de03c820d0ec20af43ab88130cba0f9c25380f70eca088427a82a1020e143c39e862d0c6e08cc31d85c90b6616c413f8241037a061c0f642218eae0f9c080873d046613ec43b862d0c6e18ec2e485b30b6209fc12081bd030e07aa07bc97b12c901e603c83e7051203dc11482210dcd0a26016802f0cfa254c3428679033f130c24140f7841a01e407b82ab07ce067c144830309da10c436943038a0e0e3c23183e70612055c0ad814d0606017c3e7828f0d490c0e14786a885130aac1368304833f0aac283838f08c60f9c4b7815b0092252c2d48083030e04240f981e907c223f207bc2ab07ce0e3c28382cb090210a41b180f7005600b433e825b045209bc482864302fb061c04a828681ef141c1c782ab08c603dc11388ca81ef141c1c782ab0596120411f80f7060609b4155842906ca0d8c0f7890502fa067a143c9210c62187c27984e309c2202412241038542232a03cc3e70c5e0a84106880b0eca13b427a85070ec219741c7846307ce13cc30e86210c76188c31c86330a16126414382a109da13d4283838f08c6040c03c848108520d6c4ba42878456086c02f82df051101e615082bd05ba0b7c293805f096a012426c8079050d202e32e820d07ce22ec317c73d10ee18bc318861f046613cc270880a91770a8417088ba92f70e1c4c149498132252a464c9530d090b46168829511922602080c81303a207bc150897a81ef056c08080f6841b0834394458980a6157c3148588850f0a1c08448c3899214ca3fcc0991291159643b86370b9216c447780990fe50dc64a9879c868725f4409433f89ea143a197c33f068610ba16cc37506e211aa147c09512950a26071828e841b1c944ad820d0e6d09de30985648207040c279420d871e141c11f820d085a0cbc37782290556230c01482d904ee1fe4144427782b600e413b830285b30f9c10686ef118600a4283838f08c60b64106832f0dde230c283838f085a0aac114823f02b600e413b830c918708341978507071e118c21683e7047e08a415588c31316263413b8304851308a4144498d8a0e0e3c21688c304520f9c3fc84f30512187c01686430c6206d404a818712411fe6276873b0a23221c39a42898a0e0e3c21682ab07ce13cc31086230c6621dc081872301ef10b415584630ff203dc14441038c3e18c42ef86210c4618cc1f38083020624841ca818709ca14440f9498b8cae0b62461c22902b60bba16cc2cd05b2230c4bbc4ed0e750cbe377820d12ee00a401b832f0a0e0e3c0ab842d04520aac184498592a61d4a4bbc6ef041a195c283838f085a055c11482ef05560cbc184428f851e00323fcc4810ff20d8c214432f8176141c1c7846305b20b3419783e7118713cc31086230c6621dc391417382e621da3fcc463085a120421483650212230c0f7448187c20a32231c33f068610a2230c4ef0e610bbe1c287f8841b0e3c1c0846112ee2614240898d04520f9c1c78507047e09dc231820d02be262c4a5420d84520c2c186846b02620aac14a83df05de10bc10684af09b1118e1f38463061a0aac4a5895301321b2a4c6c2290702141c0ab83cd08d60f7c4ba4481930a08a41c084dd094e120401d898d13130f9c4a54481845226141c084dd06c60e3c4c483c1063e1204198498d9026262e04c80950d0d120626d802f09020caa4c4c31f066d25de23089770e11118623086ee92c3130c26d4461870208a44c1898507ce195c40984610d622584398898789de24da4c2c22912bd260e25f84a709b125861e0896088c311840b387f505b2131c29b498185b2017c10c830892ff0a844bec1d1051525ee07d829092f30e241ca497787ce254a450c8a106bf19e4006432f89da13bc4b8879d0d521ec41af832e92eb136c26e8363091e0d1a0abc15702ca10b24b9c12d00bd0cbe1e28325065e10a41ef83b092e313b43df48f381560ea21afc3cd064a23cc197c35f06b60cba4b7c2d505a6017a4b0c44712c211aa4b6c02d005e120a4b5c447076125a640986aa90cb08b4432496790da09724b2c2e705d2017a4b0c38312c1)) (q (ReplayFast.packedGroup 6 0x25d2122c091113e031c2b987d70fc2091400e8908913f004c00a889e92eb06040e9421f8462087a4b4c19b0536094244fc89f0489257e219813508cd256e07880f5022e011c246891c92af0e0419b435b88ce11b4224835a929b102422184668a8709ac13044f189e210dc292448984fe0a0424480df0a86175a3f7c3f70fdd25262008952928b128437849218092043a13cc279049d040608085288497092c0f9491f857a231247ec1fb020d23a625f853091cb191435b883091af111c46b48df8936143225bc4b70a4d20ee341877510611be60a282fa8deb1b1c15887048ba71b0c1588700880b174c20246dd86260c3c1c946d581861bec418460d8df2193437a88308a6f1b4c36f86890dd21834367809504661b9c29b86d50fce13b437586d111d21b9229bc233012a1b7432582ef0fae1f9c2e084ed09de1bac37086d10dca130c2998537057a178c371463185ae2312306c6e70c1a23dc31386250b8e161c40886070c61183641d86d50dd6146c28b82b509561294355863d0dca04f426185310a66112c22182bd0dc21b8c17b83890c19235e1e084668c8f0b0c06dc0db11ed18c631888d70da918c617786cf0c6218bc32346318dd6146c28b82b509561294355863d027a245431882bd03fe1b8a46bc83b05de1b3a467c145089d14de22387e912ca14da465c4e50a0614142f885d6919304e417b48bd828e0bea1b3c04d06cd22ee16b825c8f331e641a347898f120d1a437c37d08d121a625684b10f2b1e541a3484f89de14b240ec38108d118262e084e10c11204e055825e901716942e8480984ce09420bdc17b04b91fe60a182f68fa30664482834687bb17c41ee47cf83f6149a3b2c3e908b10086011802101891d5e0c382568e5b0d2c1a483988cd30acc15a86ac8bef10a422d436986d20db422d45f1872a0d3c1cb43dd8a8a17dc20343b38cd2014c13b85f10bf60ecc1c4885f072a0d3c20340dd871603741f8866907b91c5633483b28df70c4c18783968de704e416082f6823b04e408e80c08cd30e2c1ea8394847708ec334438d886e02b2197c389071a0cbc05646a98222044c294469b86de0db4292466d8626055a334c38d02ad191e45686aa8c7b1b741a3463b8332164231cc0ab018118c604783f901e2116406b843307c918be16189148c531fcc16186288c57212c17a40c380460084061462990960bda311c2b70a3d188616282c7089d186e38a83468c330974130812d016d185e0a3813d0d85184e39683468c1b1704304c7e10bf917fe2f385708bfb023c1fc83948be714042f7c4f1117917b637d88e50e09177e1c683948bab0f6c06f45cf811a090a2e5c095048517263de84710b2116f635185bb88e2163a074c0e9021916d640e810a8b670af429a45b18db61b5c2a045ab870e11b22b3c2a10acd16a627a861d0c4e187c40d85c70fd624fc17b82f50a1e044c1ea83b300da15242ff437386e6158c2a045a5846a08dc29f45a385c20a2a2cfc5130a1a0fcc20184f70ba1165e0e481cd0aba017a2c9c67500191646340800c8b1f190c006458d8cae00322c5c66d00191606338800c8af7191c006456d8d0a00322b4c64b0019159633483468ac7199c0064561803e00322afc02f00190dce330800c86570dcc195432786e60c9a194c37306511576334800c86470dac18883228ab716f42dd45578b7a168a2a9c5bd0b25151e2de858e8a8716f42c0453d8b7a1572285c5bd0aad0cf62fe833c801317f400444458c261112275c61b0ad9133630d85688997186c2e544bb8c56233a12dc62b04b512e631585f2891b18ac2ad40538c52014a245c5c90b2d05e6311817888c718c423144518c121142229c63b08a50f7631d83dc88c7186427544538c1a12321eec5ed07b911462f783dc867b175419e423d8b4a08f20bcc58d02f1014e2af8052889f158c02940098a8e0022222c543001110fe4af8974820f0dbc083443d8042154a218c6dd12d110be0b282da83470dbc25d4025804a068a1bdc36906f510b61b784b888530db421f43b386da10f2019c02100650c8e0138322815b008c056403d805200f205bc02b016d02d601580b4835b00b40d6437786ee132a1bac37508a10e0e1ba845286e30dd4227436586ee133205cc02b0171081e103894482570dd4095435b8706017a1a1c2d7061509de13b8052865f002446f856a861310043fc430389e61884311863306030fdc28742ef812a1fca12dc53d001108a62da86310c7904ce2228132844f21bc28642198c7616ca03bc07710d1083623b839683ff110c29a41ef888e072e1c083c108c906be115821b00bd057e1c881578c76185a0a9c03705dd041e19e84b90b9e18ac3074105927e040640d861c81f7167c309858a80f3256c10680790de603ec08086ac81f70f9c07d828f0d1503ee1f380eb01f60e3c283815704de0c2c18381050c9e1bec283838f02ae1b34137822d043a017c05780cd035e096a07dc6fb0c9e1be432682bd05ae0b2c4b787090de2018427a84ed046621dc316863b0b6618e446e82810a4e24fc24581ff02320f6c02985610c5615ec2c880df000e071203cc20d07ce01e407d81ef02be0f9c283838f085a08641138107065e08a40a9830103950b46059825e8453141c1c7842d065e057c11383e7020e0c0c11082d104510c0e1f384ed126e) (ReplayFast.packedGroup 6 0x23520f8c17f03e107a60f4800b13e604a40d7820300be088c37349f3839a0a8414841e9912e0734150817f03d1225e45f8896931312c44c44897809a225a1b1c3630a3127c626f850c91a71f5c3f588d3048527be04b85a4917f0a8407288be8bbf021c2ef424b8fb618cc43e40f981f2092a2a0c8f70a82187a0c7c18f0b4927b63ed863310fd0436072810c93d7129428e42018a52080429249af81ca0a324b9c493051501ce014830d060e080c03989728adf09dc2b780ac93031f5c3f58247048226bc0db48df93be23aa2c4c589029508261048264894f12bc2538798881f103c28b486b84da237a406c08f10191f460058980865f0c4c19743b386da0eca1ecc36907b10d6e155886a85b30b641ad456185621f4206ec50501b90dce2b08372865f008c197483b8f3620ea472c6bb11c916c632485b08247277c091482f801620ba4d4c2e9135126fe25789be8b9f08cc2e745ed90d217b24f4c09f0b1d21a625488688e8b1d141a3432b805e0caa194c02f0651279e17a82fb057e05242274957879a255a406c4011019279614f851a8f3b1e741a3493b90c215b2193c02b005e0eda16ec02f064d0ab60d382dd04b90876156893a829b0c14183821d0299278e0e18452807b1af401e49b3832e0d7a0dbc16b136500f601e81b6825b0984096825c86cb13741b284da90db21b41304801874620024f0c8610b21257620683e4906b1f843f5895c873f20d41cf49df805600b413049dd834e0b9c12e49db892a0dda436c02d10d921760a183f910b927660a1868693af065c2c749d590c2164a4e7c1970b0127360cb88489397100407b49bd853e0a324dac6b1056a26961288995832e1632400c681130216421b0c80104b90c7e1b0831e92d7155c2eb4941832e164246fc2d704ba0c2c0d3814c90bb265422c4801834a16421b2c48f06c915063f5887e837700e40dd417782920bcc13f817703ee1502093c127016d1af60d98073036d196e04c808d0d3918e61fe88208b3f1af41a344c5864a120a25ec00d0b02157c24dc02b07710fb6158880084c7131c26a416b89ee237a090c3ed086a1162054c0b1077e0eda032c0a90da6019439e80eb0e8a196c3a0874d0e9e1c8c117826d03521f2c4a0803b12de0c2c131812102d5100e1fe808d129502a605486d300ca1cf43a0874d0e9e0e04117896111ee1d4a054c6590e7e1d0c313861f10221fac0548751097a06340c984030486022429f859f093e126c2e883f387e626d2201c4e711a6169420144bd848e0904044809709ce08d4469853f080714341f98403134902a631388110da6019439e87450cb61d043a6874f070208bc44989bd10ba1bc425e84c5095606441a387f5048e102c2368099078e1d1a032c74d0da601943a380990e8202a4348813d12d60b3c27982f70c4e1c8c15e8551035218e4132496b813213bc27689390e921d4c1fc83250e960f044b540a98e8202a427787490e460c9449bc3c5122502a63a0803b00ca1d1c075823f101e1d2c1e680a91395203e1fc893680cb1d0440781870da61d34032869100761c8c444c2711111019640786d30e9a061c046813d059e0bec10789cd00ca1f9a4e6c4e3125a1c8c01888e1835206d2167c5c10b861f5c40b82cf0485019640786d303221d3409e82f705f607e410782bd011a064c0c386590e7e08dc2d287230afa16740d48265036a02ac01880bf0ae6160c0328214901f27343eb861f0fb6170c2d789030e8219643a189cf11c21a4409e82f705f623dc060880f03f2046c4e9c06911f523863a688e110e1034e13880af01a523861e584ef0e92238439149cf8e9e1d3436987410e8a196c041808d0d220f2c01d89cf0e45274609a82fa939f09c40d481b901aa0344090821e93971d1432d89cb0e4609c40d481b900ee03524e6c7410e8a196c123808d0e461a44369874d0e9e09c40d4803b04c206e4057821e87b307e422e845900de047c227406580a2050403280ed01ea0f64070492785ee02ac49349cb8e4627260d4827104b924061388900938f06340c985a504b6022412149c5831a14fa4e1c1910429270621384ab0a3d056e2618836829b056c0a649bf844a24120a6c14d00bd26f61c084da91cf258447388f5898614c4098853280cf01ac033845a90e713dc24e850c907b20f412843598fd61f841fb887311e90c761ac831c9377051c4dcc3f708b11806294860108b126de043809304b526d627c850e9367143c286835507d61742407c08d027a203c12349b1848e09044d7c0910b4926b648e844f04b616940428242935702dc12f49a98242097a435c15b029a25bc43549a787ee0a3a4d2c49b0ba1268e16282c710612086410850e8ff704fc3fd4995932a180a404c39d07ce143a153c2a7101121ae4358304816b0edc05a83b0825f12c428f40b5825e02d2411c82308b5268602985590089266e27e899a933f0e241d3499d82920bea4cdc4ff10612666207839c932f0644378436386c6146a4cac7e10729264e1f3851a9323056c116830c8bd30e241ca83a70fc217a24c7c095131b0644123498b8132091a4c4c4a9068d203609e8395101a03024c2c3a90bfe03024c0c269105d20f60cb883c92f712542994835906a0e72445c88b063925d639184fb0e7124c609d82f6913f051c49842098412082c2994205840a))) (q (q (ReplayFast.packedGroup 6 0xc2427480f6800f01d406f80070d461cd40bb819f84e202c4433835e82ef1b9403ac857033e06a40bb8901033e06a40bb8075000e1a9426184c50d2d067e1d8817780ea13bc003869f0dc209c40d488bb09de1b840d480070d3e01d43ad8177057a0b843a48483033d05de00384ef02ee1a7a054c55f01510ec61d886d9112a24da241c1a904e200ec44481b9030e083c31587e482ef13bc4e486e080fb01f40bb447f81c6017a226c46f068d054e0a98102888b0e144b043b5889614c21d8c0070b750ebe33187670eee271422743a185461462180c4df06010cde10f87ca865b06a41388260864f09c41934153845605540a942d180be2594168432793be2594084432580760cca0bbc13b02ed00de01b805e8557121c47e424583e2163a003c007055628d412280df0c621cd216ec4410f390aae00384e3048a037c4b8875f05561e8c04a85cb12721f6c1f385c30efe231450188d68557091439a800712e2037c2238a2307760ec419383b5065202cc1558381043e1194204843e855709143dd415b82b61cda0cfc2dd033e1eb2122c075048a001c22385cd0a62130c3c0424589de288c40487ac836b0adc0a784b306ba11a203ac4ed141d001e5118a35000e01d439a82d704da02d6483835e80eb02d4003c007128e1eca003c00700ea1e8c122875e80eb0aac2778007146a288c0d48075143a09143cf8779098a130c3d2407594460aac0d484ef146a06d403a82450eb61d5419284c511d614bc24d4075946a0aac0da82e705d2288c0d484ef000e08fc3cf884100aa1e9426180748557001c39282450e5d06d651a8887036a1d84122c4e109c6172c2d787db0b86181c4818147113e282c17d824506d20bdc0348a14836b28d444380070f49063608f88fa827f104c2138612817f088c2588566800f28d451184df09c6001c05f87350f660b5c136813f0f7a28bc3dd822f060a0aac381824b0fed04fe511873504da0b5c27188a50d8a023409f82430b5e240c4c840df89de1eaa05fc007016b28d442b8a2303520b5c5024007946a001c3af8761098625b4475400781be02d43d9877f028e13bc3d5878f0ede19dc27684df09c6001c0418091010a02fc3ed8241031a11e400484450a7e27c441385a10bf618dc31a85c70c0e0bdc0fc83d913860fac028806f0bed02d605d81b5065a02d4394432d946a0cb42618a23036a037c0d4888109061df40a389270106051c26f86630ece1ddc1cf83af04ca0af417b85c10fd6260423c850c865b155c0dac0df09de28d451184610f161dac3d481a908061b043d680070986020c237848305ba06d42088a2a836b0e7419683a081bf13bc51a8a23047e037c3af875b0e4a1d8c0d48761098625b403ac47100e9037e2778a3501be06d43de87350f561dfc51184e3077a0c9c226823100720e14449833709ba1c0c18a8499032209042d6847e836b288c51a84c312da06d439988870a6223d415e8433043e208a0daca23146a2024261896d047e06a423884c50f0601d6226823109b6135403a84ad034206d2404c4c312da11840d48887090623d417382dd043e239a06fc0df0f76155e44087808aa70b8413241c586360d1a06fc4ef0f5902fe1de84df0c662022003c14709da137c27182430b4e16bc3ed82191206170c31988bd05ee143428787c7036e05ac0fc835509420fac27585d70aa6155c2ad821500a201a416480bf015a037c00381c4924f138c12185af0fb6240c2e18927018102d61de80b4946b13b4507897094670f042354a31855e22c2517c7bd0f6628b620186c49457108c1a34a29897e0d1a513c47713e128961c08a248b9b0f042e649f582b60ca230cc44713e906ae0d58618944b130c2694a238dca28862388568889b259429a8533089a287e263805e85b3053c16c4a1d8ec61d6404a83f71271286e28d84a908261e2250cc85b0ded285e0fc89ac942b046c0fc843c9047136c1bc814710460bda415c2b71055284e0c886cc942307a42c6493383d215a23e3c4df126515762ae87c6829b15740a648c18aba2302039c55d00e521962ae8864882b157420a41f18aba07c20f4c55d03d121ae2ae886a86b715741ad48e78aba239a10fc55d043d15862ae8560868f15741a3496f8aba25ba03bc55d00ed25962ae896485cb157417241098aba04220d7c55d035d048e2ae8122900b157440247f58aba1fd2081c55d02050b362ae82cc80bf157402f414f8aba053a2c8c55d03d21642507c4710ad92836110800c94170254488488b91160e6a504c4710b15215e238858c816b0c9405a40df8102037c42b80ac928f11c42c9434b88b20d2c22d488188e20ef44a38880940f0a8c28f49fd856a27f2502c26d04b9280e15e88f0838b071414149ef93de091a4fec09f13f906760bf819c940326dc48e49ff8c4e13ca4fec26b04a527ee0a3887a93f3107c152851c93ef0a7c129499d842626724fac3bb07611ffe05287fe93e70ff44a94991902603024b4c2c305ed1e4613489688abb1e44238855c9313084c4184943827a21ea40ac14712510a5e2098814829b0a5c4c882cd0299230609682ad00bd22fe17a87ed10fd225e08d80c084071e9438e86a5134e1ed20f8c2a1117e073444b81f11312080a45cc6dd0116096a0f8c1cd112e0a840f842038dd223040058943044622e20f4c2a103d2) (ReplayFast.packedGroup 6 0xc94020836e814327b43fb40478546146a020c041004e011c064873913e60282064c3bf0e4e1ce439884f512a613cc21b83fb07d6187430f881b0fd613c408383e2808f011c0208123079609cc0644047804e011c385409782ea186a023c041004e0f2c02388990d62050c39587270caa13cc494887b0c4e0b1c162810110220a8c37782130111011e01380410796226402386b08113247422789c709b5011e0a1872b0e4e19542798089125221ec313862500fa0b1c16288110b0e181c090899308ba0f6403784db04ee014c2bf855901c203c40798097069a076c02343cb804e01041e5872880830104013872e86df009c39240418082009c1b7449b9282093a1e2c4830e3d0dbe2418738840310e424d41f186de0db42954175854a0802020c0270e4a1cbc09183c503e21c2c1398041108a1bba020c639020209cc4da814307f21c8c2808601086e1cc421c804105f21714303845d06f21ca442c8734808326541fc814304e61cac39386550422084c02985d90b1a09540ba8083008216142c185e10c06211c22e831706f507c601387250e561c9c32a8507101e17dc47b86b103e21bba1e2c02702460f14377863f0e1609cc422463f8e4a1cac39386550a0e203c47b86b103e301f439181f10b190f160138725024617dc3858273136a050c1fc863902021c8c2808601086e1cc41e287288c7309cc14f89a48bef1c9439587270caa23dc31385c7102216b422b82c5032209041238235046e026c12d899d1239115e31385c70b5a187440d82f505ee0844109844f123a17dc1fa8457133614a22fbc61f0fc2189c4088289013622e4290c5a5031209020b7c4a5068d028635880a102dd0ade15b85208be7146c1b18519082612943c445ef83d2214a2f6c2b5056e1bb22f5c1e91099116e25285ec879f216c39b43b1833222721d6c89d0b150ea60a1892881b3036447b4335866a18fa1d0c06b08b90e7e46a858c866f1fc419f432d856a246a192c0270e6508c649986cc8403039431c417785420e842588a1a82ab01b41e74123804e1b42084c4830dd104061618722804f009c50787be819709c4064c1090245009e0138a2301960404014810911d60322084c03b073d03260658a23020200ec1948913004e1ecc01a802901921e8c08482bd04e20d7c0d28867118202ac100874c819309c42c088670192209a080c027144609c406581230bd60402091c0a301a2095401587cc82031dfc0658a23114a0cac19940cd84e2087c11880af0246034a013c027128e009c3d940a984e202c443380a8804f288c013875f0eaa00ec3be4027864a288c0658027114a03342f985f6819b055413880a1019a02ac08087af02df21444a9415584e21d8419680ab020317bc30e88f6804f0c9451180cb066e0404013803b0efd009e0aa843702ee23dc30e85e7004e0ec416282c70c4a181c313881104e21e7c05580af07520eb4274836b0486020c06a813502de116c1a5806112311e7e138879e82ef1abc0bb871e8f3f23dc45383b082ab1ebc4f986c082030c9419b8a2304e2032c4ef8889019a02bc0aa80350201055606680af014209c406a81550203017c1568100819b028413880cf019a048a3b0c7610f3d0cde51182710196227a192ca2304e20c9432e875f0eaa00ec19b477d8cba09c419bc823015e0cda2f7c4370bce206c1d484e50bdd17de0d482710d82050c47b86270b8e17da2f9c437144609c40d485f311ed0c96511832504e2237a192ca2304e20c943be89df04e21b1444181430c4e171c17b82bd12cd1df65118271064a02c443380a90ef90c96511877f0196229444c832b06492296138889f8162244c2afc8670abd0e7e051839e912b11bc30d48898f46120c3de4883911e1eaa3bec77d0f4501f631388110fe601f43f2488185361c1a436c70310af07a41af47658306098239ec29f04a110d63f9873c879f01bc22d43b18c4e171c30e881b127e0bdc0a186c8844710d43b24217876225a2065c0cb079e1efa0cac1950362085c111805e879f0f3c06587b290970bdc17a806d04221622413c9cf04a9208e1388867107d0f3e1e780cb10461dfa080c101086e1eaa411c3cb0f4501f600d82330586140430e86270432171c140896900fa0bd2066c03502aa03323b0c4830f5d0f3e1e7876101960f1405587ab086e202642787db92c613ca3bcc2cf05e91d863bc8760879f0f3c3b0477d8e36203c36243cf871e0f3c058877984e221b2080c74d0a020b0c08084f280eb100403a42878fae1f84143477780c2040a3b3c6bf13e61e9a013c023004e0eb23b0c0cb0dc91d6e10982fa806f00a401b466f8956186a0c0c26503020a2a31cc413021518c613589df110518ae0a186388bd709ac46f40cb8bd6288413881a904c2277c09680cb066f0cdc3b045f7921a0bda2f9c61d0bce206c2f784e511e609822f5ca2109e6189c2e385ea8bdf06a448685ee8bd706a42e6827104c2277c09680cb066e1e022e6c271035200ec0dc820f121a0bd22ddc1370282113a044c23701121f9a1f4c45906960fa425d45ad858e24c22abc023004e0eac337452d89fa174226dc9ef0481036606c87f8820f121c083449b82761162241c4f50605080621b85f30bd614b20bbc14302ed041e10081070a490ec642587e486131644383417789ea18e203ac09909ea)) (q (ReplayFast.packedGroup 6 0x1a340a384f30c4e161c06d82c300121c3415182a510f61bb435781db011e21d2004c2010a460bc41c780410d9e009c34684f30c4a181c30f87e10c4e161c2a8814706c21c7c00a8187057a0b0c163870d0e160a3406b80190d5e00cc37680090182031c009818b065e096a004c2010a460bc41c78041002a061c1b0871f0d9e0af4161870d0e16009c34686510e2613cc31385510b0e187c3f086250c0e0a3406b80190d5e00cc376812b028e088c30e870f010e024c05f83f50722062c29f8009047a14b40ab40bf8d9e0af4161870d0e160a2c0a383370e3900ce146897d017d00660a3808f07f203bc4238019006502fe32980e5020602fc30d425b88f60e5a100c20101b608041b08015030e148c178838f0082009c353832504b60bc4291802704020d84353868907521a1c18c82690d1d08061b080150a460bc401382c304020c4c08082690da50c4e1788523004e00541b08201057a061c18983ad053e095c0418147002a13cc313861f0c4a15443f08607018e004c4c98033828e00ca1d6c73904d21ba2189c2f1004e0c4c353420185860af40c383ad0d221b4c3a88101028e13cc1c6862704aa094437885c70b0e020c15a82fb0402076c43a43ad8e7a0e8614486e886c30fdc4a94199804615ba00ac52305e20e3c00a4109833215a2029c5eb0d5d00560138041002a0f140848053057a120c144c73904d20d82090c5910d91042600a810880a7036c090401580a6005414488f70c4e171c1d082b5053e1b0c317874a86f70dec39943a180a6005439983958dc60dee13489d482470f744914053802a014c091828886f304b410f81b082470ad414f8201011e051c09182bd0586040427986270aa21b4c060829784d2204a091c3f9011e051c0914201828e191c35941238ff20a5c2e28607028e0804091434d8dde2844358423184621aaa14bc5c30b8a15d430383a1018d080621c82010c02180c3f089228247117411185bf0b82170c40d87e10aea00840f883990e5a0c3c1a6405386f20a240a38015052e0dec09183f507f20f9c16282c705860af40a384f30c4e18942a8848b0c0e0da44fd821300a615641e580c7072a0efc1d643cb85860af40418093008a0efc08086d304a709a412943bf8516147c0de849903c50eb608086d304d220f21cac00f1341048e1bd828906f2051c14b8123028e13cc312860708b210dc1b4861f0fc2177c3138551058a0b1c31084eb015a2444062809308790dee4c98289028e0a5c1bd8378871b09a4422437b828e13cc312860708ba0dec037887a86f7051c27986250c0e0da416282c70b3221ea1bcc28901b7051c06d436f8f9e16621a6c37b0bb6176425d805309fa12da14bc5770041005614480410e32051c47b86270c3e18942a885870fc2181c00a80db05861c3415286af011e0fe442380f5003200ca00ac0410e3a010438c828911ee1894303861f0fc2189c2a88147052e1abc04783f9108e031c00a8032852f010438c828911ee189430386cf028e036c15e82c30e161c34145889b02560cdc1f389eb052d0cde32988d1043e11741bc8297094a135a14bc2971382186a18cc2b510c227a2144c02700821a34350868906320a24161868f0d2209a414f881885131a24144808309e6187c3f0861d10360e5427283890a4e1a7c25a86970d4613140d4868e8633009c344868d06320b0c347869104d227da18cc0270d421a3418c8325856a276406d43198d121a344eb825a86270a7c14581850b1d0a261fc868713d211c4351425b84ae1a32020c0410eb2096c013875d0d26269c3b1425b8082009c3ac8693012a13cc3138811086a1d7412d83e707f222d435a425b804e1a4c04a806b851213ca019c45d018e01ac396837b0066142c2ee424590e626220e8c7eb10e60742115c6c30c2e100419b4229820608ac2b341d18fae234c12183ef1015063e15285f280fb146c1b1807c82eb172c0c788fe829312a40e881ea821b104c086407d890210aa033c9c102dd0106013804100ce1a743d0866b0ed21e1c3d3814711ee21ec3b386270c3e189403e820f0b8e20442a887eb0c0e1d1c2d685e307c6052424c81dd030e1bf415083ac80cf010401380670d421edc04a87e709e613a4313861f10221f843f58247121211f41f140678242269c3b9867f00cd048624186a68083009c02086a10f1a1db433987a1012a13cc30e86270c3e206c2e388110aa21f84177874b0fce091c14484e90e6617c4484801d0b4a048430b82f710f6031c0348620824317d433a86730f1a141c075840707aa236c0c886210eee1c02020c02709e6189c30f86250b8e20442a887e10c0e010408385ad02421a743c381470bc601f443d82c50e8e05240ba86bf011a1f9c063823502ef01a400989ac82eb06440bb86fc8293051c1208247136208d411b80910c42096c03481550ad60e340624121804e203c03381210d0d019e27986250c0e187c3f086270aa220440a389250b96019c505412189e6009c34c807d0d2205240c881208293009c279869900fa1a4431388110482091c11a8237013614fc0a4812182421a2a0a4c4f308ae18840a48123842621ea033c4e9046a08dc484831904b615542b5803300a20e3403341218a0e0912083c313061e1da448486948083008c3358a0b0c81009e01380410e75032611488dc8083) (q (ReplayFast.packedGroup 6 0x1ba43de85cd0f0503ee27684f50a82149c17a82f703f601b4354821501f6052a0a9c3090d910196119843c808325242e44037806e0af4397869d00ea054c2ed4037808201d401b810100ca1c2c1d481738e6e13b404c872913fe0e0440882470da2064444986ee80cb0cfc080403780820b0c15e807504e600dc0b9874f0e1a019435988a30e8105ce03a82bd008209cc2ec8173066615dc45186aa86670af4199417389da0af40b98099066615dc1cf8871048d0e7e50982a3095a25f409783c50a390cce37389c90f7505ce15e82c3006e1c742bb86ce80bb1c74357841f054a27e44d789eb0cdd00de1fd85910b5a13b4279861f0fc2189c2e3861d0bce0fec3a7826b02e616142918381079a0ccc1f3841b081625e43a28083094a00dc02e84c107061364235820f13a10cce1e683fb0e9e0e0427684650866267c3698321066509ce276804105860af403a86910d4a0dec34682730d0e196c4ff83978d4a1a5c1c08811048e1a240c888930d1509ce15289f9135e12ac1a3841f13d508f64a883968083010403ac4ed0a460bc401380090d39010602085c50b7a0af403a872f02a71b7c2bb87a480eb0af403a870b02021ce42a0839e80eb13b41ec82bd04e608f416180750de21d3436981a904e2089449e4075857a15dc36780750c961b340a986aa84e713b41ec82bd0a8208f62bb86e880830e842e285bd057a010439786df09e21e8a020c4ed07b201042a086ef0da209cc01d888c80830b0c15e85a904d602bc020823c873f1bbc03a839e8bb716b434e45d9857a16b22e2c2bd0d2e1ca42d6c77f13921b621d0c2bd074108f627886d2808309ac020823d12920e2a2d4c2bd09da13cc30f87eb10fe167e3de84f10dd1164634885850e9116263a4829d0d811616135890e8aff0a7c28f457d841e1372244c08f10b9032617b82f50de60514064443b887612222bcc6ab05621b321dfc38b0d5e0a84376438b853a0a6c356433f853e0efa155c3e3067e0d541ea82aa86fb128c24e85d681ef0fbc1c580f683ef09a41be40c98b3207ec0fb80c90a4d122643f8191117e18dc10885790b8e232221dc2c5058e21fc0c886370af2171c40882fb13620c9208cc43b0466001c27a85bf0cda046221dc13d011a18a208cc2330586001c27a85bf0b82086440d87d70fd60a0449f87f307c621dc08c83db010a1222189c9af062610ec482457990fe084c31b844f102226c21bec29d12350d9e1be84af06cd034e0a880d28aef0f34138803b1216245c111456f83121f7a1b0c4ad06c10e7e1cf86b08ad7241c429448986aa1222057c4ed015e1b922b4c09f11d90cce1e683328abf00ec1e688428aab06a41324115822a02040cc452d89ce1a6a1f8c2c70116023c09e81750afa188401f80ed01ea03861f880e08a17066c12b44ff858604043598269056a20f227ec9f704d20a7c4ca825689e309a448b44db84d2255226bc29f098b09a44308958896f09a412f44a9833624ba253c14f1241124e00a824e8907101c36e445187161142238c6390e150fe615282a30d59044e17b82f500da044a199c03b066506d620f81b487bb13d41ee439f85420e7a187c30f07f10fa61b483e88667032c19943f5800e0fd21bcc9df06f1115e2778942808309ac02041ed84d607b207cc24901f110f600387e6831f22dc0c7419580160652086c2a502190526151814887630a6c1d8443b895a129a0d8c0350361022e0458439846e090a21ac6550e4e1cac16382c5011110c640882c7058a1b5c04443fb853e09ac14581730f921cf21fcc4db04b6090a1fac13d12510f8609e808f01810f661ec87c08083010411e43d98ee21e4c33d83d909e6091627a861d1036149c30f87eb0c4e171c0048455048a0bd40fd85a8848b0cfc1f783ff09ea13cc30e86271036171c49f852705ea0bdc21d81fb048a1f521ecc94909e61b1c30f87eb07b221fc38243dd89fa13fc091c4e502450f662f782c30e9d0f2e2488474803304e400c43c5881618f2097c41b025d0efe15e8101137a0a2c28d851906c60f84249861287530cbc358439185661bda1bdc29f0a32146c1b184a508160d1a1b0c41f0c450cde205859e865f107c45a422b827a023c11588068227044c2c443258272233a18cc7270975014e02986ec862726bc3cc425b803a169211ec01504a108ae2bc80c083771fb440341a7843e06ec0d381b28377087c0dd805e81a3106c28b40b1879a00ec42180d101620caa066c3cd00760e0444980cd10c5088e1958842815f00240f6877f0656088a01bc3cd100a033c06a80af006d07b6058855f03d9088e1e6803b0403210c3dd41ed8786244a084c3c303d903be0d489df025a087c4eb81b281b70fbc28740bf92fa10c2020c29f1101005600a819b1399005608486cc8013002405f852305e20e3c0208719002a1edc01386a1056a03bc2a680da802b00241788523004e1a841c780410e3202fc07780150e021db4339878d04560a743a5895309e60ffc1f786270c3e171c3f582f50de6062e108824481df1b8c15e82c30e961ccc14f829d04d21edc361861709ea1004047850f0c6e15444c8401585360054161874a81b7185c17b40bf80121b8c29182f1071e01041bd8718806707ec2cc4019828a247200ac2b3056208ac3db40098a460bc41c78041004e00541b082010e3e) (ReplayFast.packedGroup 6 0x1632083c16b0c1902be11f8081077e13b4279861d1036017408780e1058a0b1c15e83d90c3e1fac31385510b8e0bec0108107041e16640418061015e0f8c24c81130dde09a424941138336093c0f58269119a0724358865708fd043e34d84f50f2d038607084ed09e6187c3f5887f00ba1ba2070c08100ba13b4279861d1036054c27a869b00ba020415e8113026a054c4a983e7047e0efc0708083009b1aac36689af12fe043c026863c81c313b402e808102a6254c1ff83ef09e6187c3f58627023a0b1416387e10aa20382089c4ed09e6189c2e38081057a047402e83d90c3a206c17d820f015e13d434d8112823b018432586ab0da2040c366411389da13cc31385c705f6154401082c5058e1662083c4ed09e6189c2e382fb041e0af4040805d07b2187440d80af01f613d434d40fb92a60ffc27684f30c3e1fac31385c705f6154406380690fc21bec16282c7001211541ee80f701c305ac36a40af847e0efc364870712fe18ec189408180ba13b427986270aa2171c09e894907c20bdc05582bd0e7201d625b86e880bb13b4279861f0fc2189c40885c70c3a206c10c800908aa141c02e80750102025c161850105de1bcc0f882f505ee149c328870f015e01b40fd817d020e280204bc74f0d661c341b0899711fd020603a805d09da13cc31385c70c5e03ec0a4870c80eb01d427684f30c4e154404080970186191432a80830225025e27684f30c4e171c02e8075010213fc17a80090c3a206c17b806d0272115404b80e1042207c4283861f0fc2086400c84b901da047419c833b0905047604189b7020e1acc3918113856a094a083c23903822372076c1f10df605f2070c1f10cd2216c378864d0a020dba04bc06d09da13cc30e881b03e2141c30f87e10ee219ec3a786c70a020ad429381fb02fa020c12987368103017403a84ed09e6189c2a885c7027a0f8417b80ab057a12dc080405d80ea141c27684f30c3e1f8431385510b8e187440d800908aa0e3c05d811d0226020402e81f105ea0bdc0368135027203840768211012e025408380c302f9025e0f8850708aa194438786af02fa107c15289f9010627ac255809681c313b4279862710221dc433d871d0e0a05d4108844e80bb0204089811d00ea13b427986271022002415e80e101da263c02e40ed87f204dc37640e1858a13b427986271022171c3b8867b0f261c7438281750c420c943ad4081823a09f403a84ed09e6187c3f086270b0e154440885c7027a023c1f080fb05ee0bec01080c701560af416382c500d204bc2aa80ed01020524389891d022a21540708978829313b4279861f0fc2023c37d86270aa204f401085c705ee161c408861d1036172c29683f081db023c07681db11fe1c6a097c4350e15044e08e80750a0e13b4279861f0fc2189c2a88811001211541c780bb03ae0a8c07d80af012a041c09788ff0b960a1c11e80c3003a16941a785f5080e0f4c434811281f713b4279861f0fc2189c2a888110b8e04f404782f705f6008406382c7058a01a410a85990b3a03ec389411d80ea141c27684f30c3e1f8431385c70c3a206c0048455053e052408e81730d8e1dc433d87930e0a107c2bf814b05ea0bdc108806d027205f404184fc82fb13b41ee83b30a51052e14f82bd051625cc39b820504d209720a4c29f071a0f3a03ac4ed09e6189c2e38009071e01d428380bb02921aac369841f058623c429b41498c5e1b4a03ac4ed09e6189c40880090292052c37386cf131e01d20b9c5190a360d8c19783088297052427684f30c4e15442e3813d011e0bdc17d8021018e01a436786db08610526276800906f61b9a08ec29f09da13cc31385870b8e04f404782f7057a26f406b899301e100ce2768527006614a203dc03900f500ce08e80328283072425385968227044c3634137825e0cbc356412f895a089428e812f07ce05f2057c0af0e39044e20f8a0681f70264187823c81df197c25d40cd88e60d1a058c5210a7d00de01b8a090f4502be35783610dd901d636683610d55010604c843c806f00dc020868f09da01d439b86d1015e1ac427980b111461ca2058c7390e4e195439584ed048902be27689490e7205cc23887230a0202bc19a8526815f1cdc25a8729070200ec269831f12ad0106077804109da00dc03a84f30c3a189c40d85c7102203ec0578137016209cc06640b189da0bd417b806d011607c422a81910422091c12080830136139c11a88db0d52044c2d8866304e21734058412f87f204bc0a4851d13f20cda09bc4ed0132262c12182f505ee022c0c9819109ce050409b82730a4e07ec1d740cd8d720d8437b40af815e033435788a30e2103364fe86c513fa1aac2b48630815f189c2e3861d1036179c05786cf0ca609c40668710815f07c417a82f7041e04d405782db0702102c21f40af84d613b436c8663029607b4108877b0b76132c19180af075602ac26d4309894a0cda139c381079a0bd417b820f026a0b6c235840b086614ac25a845b09b1052e1c88a1881f713b407784f30c4e171c37387bb0b9a1e02077c04109da00dc03a84550c821a6435280ef0d1a13cc30e86271036171c40880fb0d0e107c15b868b0322212c17b824109ce1aa207dc0750cb60e5a077c6a50d461a2413480ee808301042de84ed006e01d422a84f30c3a189c40d85c701f6))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc0a28139027a09f415e8033004a0e8c27784f30c3a189c30f85e709161fac2ab805310e6001447d81fd009a0a7435b800e809b13bc279861f0fd6001443980530c4e122c0a2813d006601343ba800f8bae14f4250800e809b075c00b4025800204f4012829d11dd009615e8033051600940c2856c808b13cc4b884f10dd500960008147057a0a3405d80250e62049c0c08580804b0af41458011030a164a011c7b309e21b8a008c28b03ae111c0088538800b0ffc00240178a660a2c008c185040d003e0f081df002e0112000c0010802023c011800104fa00cc0fc806d02360132002c4a30a250006000800503f20bec43d85c109be1fac43e4005800200cc00282fb10f617042e184df09de1fac2ba850d0a1e0c04029827d057a02fc1be855b0592014408d809301810016000827d057a00cc109800f0c5a18dc31986350aa2122c2f088170c0e008447784f311f60a7427184df09c213bc08b811b023e001406280c1137600440418087017e00941ff84a307260d4c0404025851606f406b849d03ba0df43ef81790a8e009206bc28b037a038422981a30c1e123406d400f916621cc029827d057a0ffc007811b023e038c04980c11206189427984a113e1024e1ff83f700a6020c04980d681c713bc40440d790e6035c05f887d09be1424279859501c102fe05f876c81c314ec2ac80db808a020206bc27d053a162436588c50d85020614581bd0eae078a007c2c911f603bc2db4001857a000404085c1001e07e417d40818802023c01987e106b225e4040400f801e0002040c4010b0603c406b88cd015d003e200808f001e008e17d85c10fc21fac4918806801f01b40118401011e020431b86330aa2161c2f080c701ea0e64034800f06a6256a040c06d0046100404788070a26248c2f285510b0e031c07a8069001e0d5c4ad406d84561394406404d8802023c16485b9010215cc01080c700d209da000c2bd000207e417d85c10fd602ec43d84df060227c428783e7009a020c23b854a809b0bc406d804c80bb0d6430189b8800b13e41f78450800703dc2f88830800301b4000811b018215cc48187e10fd6189427984e1041a27c2000c06d04fa0af401982c90b72017413b800100060014326864503d20dca02ec23100ba21ec17d854b0b821fac513405d8716083c03480c70ae6240c3f087eb0102189437d805307fe13cc477854513e226bc242805d0932158408940bf8eea23143b540818fd6014c3f0850f0a2620d436e84f706a21512036c2bd00da014408d811f0106020406d84df07160bc405d80e110421b3437180bf0099038604182f101760f9c1fb804c81b70e2c285805c810300cc05d887b09e6187430f86250bce181c42789b901c2036c3f580530fc2020428786dd09ee0cf42d082148103020c17883e7009b0e2c35580810dc6057402640db8fd6036c070c3ff062e20d206dc08300a60e2c10a859b015e066c127816b04d20c62057c7090e02231437f406d84fa0af4019806d11f6195433b84f10c9101b604182f101760184036808187161aac366864b0206005413c406d81060af4254805d8dde13c4381405389f2036a019c08109da13cc31385c700a60bdc09c813d05ea01b4019861d10360174087861f0fc2086400484550cfe1d443b985010a4e14a40fd80ed064a006404380930a7e215411c85d50501020627684f30c4e171c02982f702720bd4036861d10360174087861f0fd613d44a983e30a4e0fbc1ff81fb090e21fc2cc82150cbe25aa029c03309da13cc30e881b00ba043c30f87e10c4e204416182c50cb21cfc3a8894900a61c3404a85cb047a03ec083832480a700cc1618101057a1b4c278874c806713b4279861d10360174087861f0fc2189c2a885c70012115402982f505ee01b409e8139010202bc33f871f0ee6038404a821107ba00ca057c08109da13cc31385c700a60bdc09c813d05ea01b430e881b00ba043c30f87eb0fc2154427a895307c6149c1f783ff03f6121c36a8095015e1944387818a8103017404086e900ba13b427986270b8e014c17b813d01021b2414e867f02720bd4036861d1036187c3f0800908aa0484383821101da020c1d6849a810313b427986270b8e014c17b8139027a04d417a806d0c3a206c02e810f0c3e1fac3f08551001213d44a983e30a4e0f9c1f783ff093207ec24386d511ca020c14e810b01c621fc14e820f0b32183400a801f028207aa029c2c7058a02040708949058e0b14040805301c313b4279861d10360174087861f0fc2189c2a888110b8e19fc38f8773012a23fc2e5823d046a007408389ad064a0bec034892480a7020416282c709da13cc30e881b00ba043c30f87eb0fc2189c2a8895307de0ffc029887301c2051436a80950ca21c3c4d140e192a60ffc1f784ed09e6187c3f583e30c3a206c02e810f0c4e154440885c705f600840ee818b11fe1c3a029c4ed09e6187c3f583e312a60ffc1f784f501020b14163861d1036017408787e10c4e1544408800908aa03840a280af0df6030c36a832504ee121c2fd85250e2a0e2442f815700a6041e12d88fe81c313b427980810c3a206c02e810f01f602be04a805281030af402e80e10512150404084ed09e6017407082c5058e0f6430f87eb015e05140a9895307c60fbc1ff8499020e08941d881138f22) (ReplayFast.packedGroup 6 0xcc011803f0f720e3c15e80010f8a01f43a980e90dd6131427882b512e21b2c04782c1057e051c01180330eea1e6c34184f310f61874313861f0aa21f8448880c700d215240cc88cb047500fe011803300021f1415e80e90f6200fc02185150066000401187c5008a1f0c25282dd03961e12022c4ab0f85010e26286ea807f008c01980010f8a22bc365808f057a03b43a9813d05820afc07485190a2e0acc1f3841b08161c243ce8485007e0114063403f8ae215cc2c187e101ea0374021803f1075011601180330f360af403186270089018e047813d0aa2161c1f080f101ea018c08a40e98066008c39d407d937a0a7c03e80e506c603a428c40ed853e146c1b18519081603a64b9879c81b7106c25885168187146428b841f0571003e0038095018601d41b5836d001d01d604a8007006601d2011c023012a001c27986270c3e20443f088ff08f608f203ac4f3087a21ec313823303f2154407789d31249008e0198023071201d406d84ef01d21c640a3888f10f6187c3f085fd0d5e223c31286070c3a07e4076870f0ca21c4c15e85350a6610cc25a815508b223ec48e83e707d2140c28d85170bda12644f140e9804601d406d82bd03fe14cc38e84bf01a2186a071c4ab084e145a06dc0e301b50386299851b052a0382071c2bd0a6a10cc07182bd0a6602ac12f826504d2082c0c181ad110e1b9a070c3630a32123c1a340db81c2036a03ec29f00f9036e1c482bd0a6a14cc219873301b6122435840e1857a14cc0ff8737097e034430940db856a22b428c848f027d01d601180010e3e03a415e80db00020af4055807481271f0429984c30f79008e15e810b01261c5c39887ad0a6a14cc21984bf01c21b0408087a90046207a080c1ff068e034625580d081c30ad408940938216024c08082bd01c21c72080c2bd118a043c0a38617056a0402087c2bd021e0444462827d00020e3c17880bb022e05b429b83e70a6a10cc01184590dc5008e30186050fc2205c01188ee822f0ad437381139382146c29982951451040646281010f690446110826912cd008e0838022821f144439b410b80021c7c00083a0820f231c2fe40e980021ce2049c2bd000203a408380930f821c743d6874f053e0a2c29a853306c6112c24b83468127000415e811101260af407082bd071e042c15e80010b3d041e15e800101d20e3c08787c10e3a1eb43a7829f051614cc1b185b30a36125c2258106821f0af4000810f0221042e14f85350a66146c1b1810a82231ebc38b8749053e146c1b18519090205ba087c2bd000203a43918001057a0e3c39c870b053e14d4299851b06c6112c25f813f0855042e22584bf020f157421541018a6a14cc1b1844b145103a646287af0e2e1eb41bd8748800300cc00080e90e420404081c23301f5040601980e900021c8415e875301fb00cc4d387b9012a001c3ba879b0d06252c07d84f307ce0fbc1ff8401046a08dc313861f0d9620443f088ff047a007418a81d10fbe1f0c384848506ce0a844d7879c81f7025421e40f9934e19cc3b686750f1a0254003838f017610f44a584f309ce08cc1ff84010c4e187c3a586c310221f843f588ff047a14340c3801d093207443808229040503a607480f7812a001c21e84f309ce189c30f88110fc21fac47f823d08fa143205fc36d017d030e1d185570bfe030a05cc11f017103be088889681db046c08f80e281d3000438e8001057a038629984c30e35036e41480e281af1c2c4d387328173044408d8984816f1b8436684ef0942089a057c14f083a1fa202ec449016d000615e803300021cec019804a80a309a43e9404b8dd609a4483856c80030af402e8001057e0b0402584fb00a2187c3f5850f07ee008a028c4f300461384180814707ee02bc31b86330c6a20842a885e10c0e0db4010839308ba0d2403789188097012c37382690ad5012e27d8221071e02ec03688c50a6a14cc0ff8433098612fc06f84f30c3a189c30f85e70b8e1f843f5855710f2143c28683e707fe126405f80b905f604d42d583d100961b04355829701c5012e09a8053070e088402580e3001e02ac05e831104be217c0408269062a1b341b3863c8097015c1a386e10096014205fc36b133e1e2a05cc3870af902be0a388bd10f617043f5830080030af4000874f012714cc261874c80f714d4219844901c6017c055820880db14d42998449143d017615e805d00da01ea02ec001057a247c23084f30c3a189c30f85e70b8e1fac2ab807b09f60afc160887900a6143c393872b0d620ffc39b80810dde0ac402e40878d620ac432b819b044a26fc12b825103d607cc07c858d0172073c0e380fd00920d1c099805e80bb14d429981ff08920172040c87303161be4418407b80021c8a036c4fb0e66051c1fb88291041017632b84c7097e06bc02f8613009212bc0ea4051843e01ea001c4fb038607044db8002809b107402580e880030af4000836d009a1e340a380510d76023c02e4051809a1e3414e828b028e199c1b6805d01061f2412b404d80661e6c1b6836b118a1e2c1c4804d0d76023c20089cb09be17a2026c29d002e0a7446a8562804b1fac40b89f109e5003e27787db133d000615e8001027a003c1c5828d017601341d181270716009437781811091013609e8147006602bc1c5802591aa28342c6400f8002)) (q (ReplayFast.packedGroup 6 0x106c1bf846507821e02030c8c505ce111c4ed853080a301b40688061098601442984061800603ac02e806d00c203441c780bb065601d41c388f9068e102c22184650fd20f44038806a80eb018406882f1003201640b4807511d20374205856480eb03442218565094a23e422f851680c3034422388e9068e231417082e900c101b600180290d021f0402e801900ae01b403a84450f0501d600180290f7901b6340821f0dd100a609e80010092137c014406b91520cc2030c40b088e182a02ec003027a01d4230804880a311bc2218346809b034422388e9118a0d1c20583e5050a146a024c001125100a60dd82f68007000c4774025854a0b840704003804a025400380510052009400188b502060122025c00709e501263a58147009100a64778003065e0134012805d0b4e16bc2a7832f08aa0254003850700c200a43b887930e9e1eb4119838902ae140c28281228053107c28b838f0176038c035885f062a05bc22185310986133c025832b08ca00a419883d080d7107c28b84a501c619c41a3810112ca110c0ae87e880c3107c28b88b10746231422382e70a62123c030867d0369018620f85170096002c25e405d847e0bbc04b404d804a025400380030d620134028c3e700d5013600388b5009a21c42e5404d84661c8a024c09500020122012c025009a1c640a386af0006000438e80e305ee170c40b888f0e2e1c6c26183b51129013601286af00061c7420f85170ca6038c252861b088614c4025c4c7099e053c234402591de000c15a88ad0a320d8c209801789220d1a001c0010006005c364871f012a00943db814700930b3c17b40258e3e1ce43e08095000e00942e585a70b5e179c2a786e90d021e0c1c088d9029e01243d7838910be25e418a83e708d210cc22483a700be0c8401c8330804b08cc3a882e10125005e0018017004a012c07c8718804b000c01280f70e39009602680f700021c445128381093225841078024809b03dc38d40498702111c519403f8e36001c2a6401992ca01b200bc00301ae1cdc39486b100020e0400b86270c3e171c3f087eb05ee0bd409a8139041e1c2c39386550e560254147823d007e0f9c18a86ef103a0d9c4c184430c25005e27980070e150046170825c8007004400b80030dd20eb405d80010d920a743a882b10e0e20043e0868113ba1ebc168805700c2087c00c87b7028e1e5c17b85bf0b8608642ba881709e6138c26f827f05021ef40df811510061f2a00cc681029e111c024400391de0ac414e80010176000c1d184ef09e61874313861f0bce171c2a887e10fd6155c17b82f50272006427d850f07fe01342bc87d1109101361d180bf028a04e4029855710e608440c586d5062202f41d540198e7e1d0c01f86f080070a7400c86f50f5a1d3c27d80f50cf61b9c3c9877104d2277416880610005006607a804b009a01443d486e304d2277416880610ba6012c339878d0eda13ec001c87d09f6000431686370c6608642e385e1102e0bdc17a86f309e6084427184e10032000c13f405181ea01440858965088e14bc3ec86e080a302ec46286e104d214d402e825e809b0a74025874b0b12111c0858534802f1ce447780010562005c1d184ef09e61874313861f0bce171c3f5855705ee0bd409c87270e5600fc3774017853a013439b80170e6101360258732802f231422382f1106e12fc263865705d6053c094807d12ba184a008c011075a278437440118022012c0438395000213bc27986270b8e0bdc09c82f5074618742f385570c3e1fac026801701d1013635b86bb0d5600fc02886ac802f03d400084ef09e6189c2e382f5041e0bdc09a801705d20b84085896501da110c2978387068e124426c4017800213bc27986270b8e0bdc09a80bb074603d400b81ff00f614cc02b804d097e02bc31e40878096021c1ca404b8002012a043c8ef010e1eb446280f5088e14c4173849511d60dda076c341009903a6373826910c2214a043c0bb01d20b9c07680f10ce2021a078c94f01e1042e07880f593be09a432540f185ce021e043896481db111c37087d10b0103a629a81ff0442112400b853300da12fc0ae804d068d02be13489aa802f168c3fe80168023004439c4087829e01263f4840d015d004600883a300020e3c05d84ef09e61874313861f0bce171c3f5855705ee0bd409a8139028a051c10787270e56195c3588733007e1cdc377834d12ea1434287849907ce1b442cc819b03ea07cc024808700be04c406ec81d07a2119a008c7390022000427d87ef0e661cc403ac15b0e69004639180750021009617a85c1004a170a03ac2e300021ce432b82e500ea012c39940758e621ac432b84470a6201d439b40af8a6212fc1a3807d883a21ba03ac14f0fd210340578a288023000439c87310022012e0a387ef05ee137c2a6401185161ccc2c681cd00221bba021c5c70fd60bd401fc00500a6062a011c0ab0aea0f82007c2b500c5000601f80330046012c3908001027a003a000c0230066012c390809500021f143658075054a010a025c02300661cec0198023057a012a03ac0330002008c3e2803f0a360f9c448897880c709a449d403f804600cc01f87210f361a0c031814700e9018e0118033007e1c843cd868300c604f403a40638066008c3dc809500021f14022c6cb065e010e0328752807f) (ReplayFast.packedGroup 6 0x19e401080a306be1b941348197034a00f43dd812d034d008600487b300421a8c1e480cb0dc900863af87bf00421ef447b86270b8e011436282b500610116317874d053e00c612986e480431d7c3df89710f1e1dbc33b88f70c4e187c03885c70fd61d3402886c5027a254c43d82f707e60f8c1aa81f9058e0204044870280131d7c3b784550062148c2768009004e1e8c35180450f7a13cc01080710d8a1d34028c1f70dc90116372875f0062115427680090f4609a419686c506be065c39e874d05860362018c75f0f7e011401886e5064e00d413589b306be06941bc87ba80631eec3df86a30dca01ac00087a3009209a40a3809f095612941a3803100a20ba4073892a813f1efc28b840f07ce10841a388e912f610cc15e805c808b1d7c3de80450d4600043d1802100921b12022c0450d8a1b9404f826b13660952022c6e513661d7c3de826b02860ff4372832700ae00d41af8907012e018415e82e1041e0be43f680448043008402fc05f0ff102b612880ab93661b92053c17b06bd02964b280b4812f09c40d281b1064d02560e58441038a12943ee40938c4e20443f982330c3e1fac287861d000e057a047c2710169022614d86790c29021e42b874c80fb04f4046800711ee0fd421e887b0c4e0b1c1628235102215441238177018d019e161874d058a0b1c47b8627102201ec30f87eb0aa2187440d8001000e1e3c3b786770f7602143628067031e1ef427a83e312a605ac24f840507aa1494216807d0c21019e33b876f0f1e23dc31388110aa20b1c16280850d8a1eec161874d057a01ec30f80010f46021c3de889b054a109407280670a3d021e3f584f5036e003c4c04085800e023409e80891156031a03ec00f136101ee042843880ef189c40882330b96014e30f87eb0c3a13ec119800710ee05ac2868355080a0f5c0ab400590e6001402985d0802f0c341828161059900361e38417073a003420b87dd078e0e6c18d8016801b105c1e38345068200343ee851b09660acc151882b0f86110c4a6892b014e0544073400d878e1f7406884a5068e26641e3841707021194221873b078e105c1c0846508861104342851b00ee028c124800d03561efa03bc3c7082e1f74256838108ca110c342851b08da01dc37583c7082e0e042368465024a01ec13880a680f7087c431803b014d01de07f882c80eb0e141b24071858601be27a84ed0c3a189c30f881b0b8e1fac49f852705560bd2036c2330fed01ae17084d680c7110c2984061834a0652010c14707fa017c4a988bd03f20184313861f0c4a15443f58607004224d43fd845d06d2047c03788fa80c301840eb805f117a07e41fe814709e6137c3e3862b0c6e18d41b6811f0aa2181c010845d00de1662030c05f117a07e41fe8953028e0184109806309e6223c27184df0f8e18ac316863706da047c10c85510b0e008413b88fb0bf610a41ed828303b203ca031c05f117a0184109814703f20ff44a986270c3e18942a887eb0c0e008449a87fb06d20632030c2bd08061bb438186ef09e21b3202fc5c10b861fac40b87c709e5012602489df001a0124052817f04a9012600a80491159005600a8049014a0e741de82690db10056134801500be06743ff405f80be00561f681d70029017e13486d30dd213ec05b40498822108c22680cd06bd0116287851309f62512001c00306e10066117834302ce0062019c4470c3223a420a81ef13e900a60a3800709e621ec313861f0c4a084c10885c7102215443f586070bc621cc019844f11f600a404887f28067051c08f80ef069611640198091010a0fac2b7404380de02b40aa845d09d60f542fc842880470e041e38419004500a62d280288067051c12089b109ce17441f588208053090c04280b08047236416c400f83262712001c34508e900060198003001e1c8400380610f72025401487c500020fd4022400f8066000c3758033000600a43e280010086003c365813d00920bdc4b885c30046136a021c033000600a43e2897700c201243dc813d115e1b2a014c03300061bac001803300521b2c342879b0d0600040318721000e025407d877909e6012402184e70466083c313861f02720514384873b0ea620443f5859901fa23fc28681f505be061c24c856700bd018e001803300521b2c342806b00c60ac4384804311d625c2021c03300061dd43cd8683000213cc02486270c3e04e4021406b8066000c39d4061828e012202ec82505ed0146225882f079500c648383ca8007000c018805d00a217042e180610fae15d41f080ab00da01ac44382e10e960bbc38c84db0dc501b6018800300a20184399405d827a000402e87b480d7000c02887b300c3170c40b85c10fc2041a028c0510005017617b86090091014609e800105ed00c603680510f7601c4018840b08de1e52018c05100ba01b43dd807100ea0b843a780610f5a0e24001808f027a03ac28d851700d614c424784b30566079c0f2871d046624b401888e10dcd01ae27784330886261443480ab00d61b9a03ac1ff11861e52038c05d00da01443dd80610f5a13bc1c4867d0006023c09e80eb06c6106c06d851706ba1b9c0d4806b01562614219853508d2259412c807700e206e2035c55509b61f8a030c00301d6111c462853105d20b8403084c900d61e54205860a80d7231433e8965088e))) (q (q (ReplayFast.packedGroup 6 0x1043624013801e004a00cc0030f66003c3af8017003a105c00c842f0f75006600e80030f660014007875f002e059420b846d063a005c00187b3082e00141cd401780061ecc00e800f0ebe05943dd801905b61b643dd801d00061ecc007875f02ca00640028839070e19e413a822f002d006637280030f66006c3d184090f76001439a800f0ebe000c3d9801d02ca08bc13a830b0cf2006416a819f12de0e0c011401b8f7a003c004871b00f2004e00280030f6600743af816500261eec41c82db070e1b6400187b3003a003c3af81650cf209d400bc30b12de1cd2009c7bb001e1d7c11786e4800b002400e80030f660f243d1800f0ebe059438d8679000a1ef437280110e9a08cc21e809914621b12008c2750532005c183822d05990016004871b000e007400187b3079213cc30f87e10f46189c40880130fd60f0c3d5878f0ede19dc01386c5000a1c0c42b80110e9900160458004802313ec049400f8efe007400187b3001e0f24372803b0e6a02a41958200801f003c381801d0176000c3d980370f7e1cd43bf83cd0dca000c3d9801d04e2006c0698010801f00843de800f0e9a13ec004871b049601b2013c401130d003e39a8027001e0072013c2bd004e1efc1708734804f00843de876f004b01bc47b402382c6238a010c0210f76000c3d98417003a0f24372839b111600ec04a822280431eec00187b3003a02ec01b87bf0046013419580030f66008400e4023804a008c0eb800905e2000c06187b2804b1eec004871b0e9a008c00e80bb00061ecc0038679094a12ac1a3840b00da06442d3881b004a1efc01b85010586085c29483c912bd0096205844300c6131c267880508d1008e3dd80230f7e1c0c00187b3095a007433c8025100a009c01484dd07020ca40104029803a000c3d98679044a06bc26886d908920f34235402789aa134c11283810db1009610d826280471c0c00e80bb00061ecc01b8417110a1eea00ec01d0f7a00c401287a2803b00c43d186770ede1e3c004871b0d46009c3af801d0d8a008c3d580030f661eec019807d0f7d008e046800708ae10f427983f503f213a431380b910221544042401d806a1c0c04380350f760024013875f003a09ec01887a300061ecc33c8029004500d63dd80090e36009c3af801d04f600c43d186a300061ecc3c7876f0cf219dc21d80238f7e008c3bf40318d4600043af8027803a1cd413686e4803b1b9400e874d00121c6c3518007004e139c279843d0c4e023440886c50fee21b2013c01d0e9a009c3de80090e361a8c003803109421c0c42b86c510e2023423c82468063009c3de80090e36001c113401d804e1ef4004871b003a000c119838f0d46001c3c7876f09e610f40468052805313ec004871b04661a8c003878f0cee046416180c8804f0074012c0030f66105c35180090e361eec01c8627102200943a6832f0a361b14151808d131a1c0a012c0090e361a8c00187b30b9e1f943628361007900763d187bb0d4600043af80090e36001c11788710d4600043af80030f66002438d867905de1cd43a682cb055a1fd4185400380061eea00dc2710cf200d40524013813608f400e8246800b02c400240038dca1cd43bf80030ebe08bc33c801b0f7e21ac00480030ebe09b4009801b0f7e08bc1a182d71352241c33c81a7004a1ef43518a2d0e35009610e81a08037004c35180030ebe09b411780090e36148c00d8027060a00943de82af05321b143a6808d00c9009e001830b0ebd009600986a300121c6c51680030ebe09b4004871b0cf205341ad874d0e0608cc050401b80061d7c117867912de0b4c03a40138efe000c3af826d045e00ec450400380121c6c1788455000e00c40018523004e1a8c03385e2800700e431286070c3e189c2a888110062002438d80070f1e1dbc33b87bf00061a8c000814700f6004c3d182f710f602340fc86c500361d3411986f30fca01143de84fb005216640aa8069018a010c1d2846280371a8c3df873500121c6c3c7876f0cee21b4014802480071cd400d8002804b00943de401b85c2003e04786e48007000c07580bb0072187c31388110062002438d80070f1e19dc3a682330fe61f9400d803f05f604ec4f384cd001e1e8c04e804500fe1ef427d8462801f002438d80390c4e20443f2876f0cee022c007403f80121c6c01c862710221d343f28187007e1cd2022c0090e36109415b803c80071b1401887f90dca1cd415e8455064e067c1388057120e000c29a403f841e0d7c04b86e4807b06443814013848608d41238007028e030406382f710f6046c0348013142d00e6004804b0e3500c601f800980121cd2010c6e50abe1dfa004c009004200c43a640218042002413387bd055202b2010c4fb0042037c01e84f30c3e1fac00482a70072143201ec4fb0042037c279861f0fd61434372819b00731284381403184ce0b2c053829280430024133835f006200843b2403186be00241338832804302cc010835f0012099c12686790dca069443281b280430024133803080131d7c00487a300021a8c13580210dca0c9c4d9835f034a1af2018c0ab04a90046030835e8013008433c804900121b9413489dd1366094412a80a306be1f440d282d1002204b401e803900c20aea004c0210a4600243d9800d0efd00863df875f00421e8c00080368043) (ReplayFast.packedGroup 4 0xb432b802b000a0bc413e805b00b20044009c2ed04c9004602a8657064e192a007c0050d0213ec32b802f0016003c32980070022162c009883f0002190c01b856d060619d422381088027195c016802b0026190c13782608027002c008858b000a003c0818652802300bc01583b7077a1992007c00504fa195c02d805900aa00bc016800b0056150c13289df0b1e0af4133883f05da000442086190092164c02f857a800b195c02d805900aa00bc016802b02b2154c3428265057a13b4002800f0d020ee447b84330209003e002802b005a154c0058265059620fc15e805b00b20154017800f0b1e000442083b707760ee40b8812b06ea0d041a283df008e013c0e9810d052215ec14f83f50ca50016015802d0aa61a140058265059620fc15e805b00b2015433880050d02003c2c78001108200442bd83f5027a194c4f283e7082e164c21b805c80230014340805500b60164005802b005a0994165883f001e163c00088b71081003e015802d04c20026138864a800b00ac01685530d0a002c13282cb107e0af4330802480071b94002808300061ecc007875f002e00740b280090e3619e400880650e990016007875f003a00141378734800b002438d800f0ebe005c00187b3003a059400280d5019e01cc14c874d046600643d18013083e)) (q (ReplayFast.packedGroup 3 0x62c580010012190a003c00b107e003c00286570cc2199c00f864b01ea09c4329858f000e08cc21e814709e60234048887b0c4e15ec2e3881110561bcc17b87e50c9e0afc0c482131359003e0028681001e197400886530466001c27d8657005a002c015826513be0af417f82fd05ae09bc342858f09e610f44a9861d010602341f382190b6a15ea008c65704ce277a007c00f0ce21a0432b805b00b20154016800b005600442c78001108213bc27986270b8e005c329826513be0af400a89150af5005e33884ef0016163c27986570032164c00b88148033189c40880050b9e1984333845500ed005e15e82208023) (q (ReplayFast.packedGroup 1 0x9b43254001800a09f432b805b00b200b401580010a46004a000c657005a00ac130800b107e195c000800f000e19d40068664800f002c41f8657000e) (ReplayFast.packedGroup 0 0x88eb00050006000865713be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1191667 : (runProg 6 (evenMask 217) (s1191667,get4 s1191667 0) p1191667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h113 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s1191667 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u7 Z1149 7),Z2348,Z3758⟩,⟨(R u1 Z398 1),(R Z1470 u30 30),(R u113 Z2632 113),Z3936⟩,⟨Z691,Z1649,(R u57 Z3118 57),Z4010⟩,⟨(R u65 Z849 65),Z2054,Z3449,(R (R Z4110 u36 36) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1219,Z2372,Z3860⟩,⟨Z479,Z1534,(R u50 Z2771 50),Z3953⟩,⟨(R u71 Z736 71),Z1765,(R (R Z3210 u122 122) u128 128),Z4033⟩,⟨(R (R Z915 u66 66) u114 114),(R (R Z2168 u105 105) u122 122),Z3550,Z4133⟩⟩,⟨⟨Z264,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2409,Z3895⟩,⟨(R (R Z569 u28 28) u44 44),Z1556,Z2836,Z3972⟩,⟨Z772,(R u101 Z1891 101),Z3322,(R Z4053 u36 36)⟩,⟨Z1028,Z2254,Z3615,(R Z4163 u56 56)⟩⟩,⟨⟨Z334,(R (R Z1391 u89 89) u123 123),Z2465,Z3913⟩,⟨(R Z625 u5 5),Z1592,(R u57 Z2921 57),(R Z3991 u20 20)⟩,⟨Z801,(R u101 Z1937 101),Z3384,(R Z4075 u56 56)⟩,⟨(R Z1100 u30 30),(R u101 Z2311 101),Z3710,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1172 71),Z2356,Z3763⟩,⟨Z446,(R Z1494 u89 89),(R u37 Z2710 37),(R Z3940 u20 20)⟩,⟨Z699,(R Z1656 u128 128),Z3166,Z4016⟩,⟨Z869,(R u57 Z2067 57),Z3469,Z4115⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1223,Z2376,Z3866⟩,⟨(R (R Z491 u66 66) u73 73),Z1539,Z2788,Z3959⟩,⟨(R u71 Z745 71),(R Z1814 u97 97),(R Z3234 u64 64),(R (R Z4038 u27 27) u36 36)⟩,⟨Z952,(R Z2193 u44 44),Z3564,Z4140⟩⟩,⟨⟨Z287,Z1326,Z2418,(R Z3899 u20 20)⟩,⟨Z574,(R Z1579 u27 27),Z2843,Z3978⟩,⟨Z778,(R u37 Z1906 37),Z3328,Z4057⟩,⟨Z1051,Z2262,Z3620,Z1051⟩⟩,⟨⟨(R u7 Z340 7),Z1422,(R Z2485 u128 128),Z3920⟩,⟨(R (R Z651 u69 69) u73 73),Z1598,(R u57 Z2928 57),(R Z3997 u20 20)⟩,⟨Z805,(R u37 (R u7 Z1962 7) 37),Z3415,Z4085⟩,⟨Z1123,Z2330,Z3718,Z1123⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1184,Z2362,Z3821⟩,⟨Z454,(R (R Z1498 u89 89) u125 125),(R u113 (R u101 Z2732 101) 113),Z3944⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),(R (R Z3183 u30 30) u58 58),(R Z4022 u36 36)⟩,⟨(R u50 Z882 50),Z2124,Z3519,(R Z4123 u51 51)⟩⟩,⟨⟨Z141,Z1227,Z2381,Z3875⟩,⟨Z529,Z1543,Z2799,(R Z3963 u27 27)⟩,⟨(R u71 Z751 71),(R Z1867 u116 116),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4042 u27 27)⟩,⟨Z1017,(R (R Z2217 u105 105) u123 123),Z3570,Z4146⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1336 u89 89) u122 122),Z2432,Z3903⟩,⟨Z596,Z1583,Z2895,(R (R Z3982 u20 20) u27 27)⟩,⟨Z791,(R u37 Z1911 37),Z3339,Z4063⟩,⟨Z1058,(R Z2273 u124 124),Z3665,Z1058⟩⟩,⟨⟨(R u71 Z365 71),Z1428,(R u121 (R u113 Z2529 113) 121),Z3924⟩,⟨(R Z675 u30 30),Z1606,(R u57 Z3011 57),Z4001⟩,⟨Z809,(R u101 (R u71 Z1988 71) 101),Z3432,(R Z4095 u56 56)⟩,⟨Z1127,Z2336,Z3742,Z1127⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1210,Z2368,Z3835⟩,⟨Z459,Z1530,Z2753,Z3949⟩,⟨(R u7 Z720 7),(R u50 Z1732 50),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4027⟩,⟨Z895,(R (R Z2143 u44 44) u58 58),Z3545,Z4129⟩⟩,⟨⟨Z186,(R u57 Z1253 57),Z2392,Z3880⟩,⟨(R Z543 u73 73),Z1547,(R (R Z2829 u51 51) u56 56),(R Z3968 u36 36)⟩,⟨Z764,(R u37 Z1874 37),(R (R Z3263 u123 123) u125 125),(R Z4048 u27 27)⟩,⟨(R Z1021 u116 116),(R (R Z2222 u105 105) u123 123),Z3610,Z4152⟩⟩,⟨⟨(R u71 Z327 71),Z1373,(R (R Z2458 u44 44) u64 64),Z3907⟩,⟨Z602,Z1588,(R Z2909 u128 128),(R (R Z3987 u20 20) u36 36)⟩,⟨Z797,(R u101 Z1932 101),Z3372,Z4070⟩,⟨Z1079,(R u37 Z2285 37),Z3689,Z1079⟩⟩,⟨⟨(R u71 Z369 71),(R Z1445 u124 124),(R u52 (R u50 Z2554 50) 52),(R Z3930 u51 51)⟩,⟨Z683,(R (R Z1630 u30 30) u64 64),(R u57 Z3111 57),Z4006⟩,⟨(R Z833 u49 49),Z2011,Z3439,(R Z4105 u36 36)⟩,⟨(R u7 Z1137 7),Z2342,Z3753,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u71 Z1163 71),Z2349,Z3759⟩,⟨Z440,(R Z1472 u30 30),(R (R Z2645 u116 116) u123 123),Z3937⟩,⟨Z696,Z1653,(R u57 Z3123 57),(R Z4012 u51 51)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2055,Z3452,(R Z4112 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1220,Z2373,Z3861⟩,⟨Z482,Z1535,Z2773,(R Z3955 u51 51)⟩,⟨(R u71 Z739 71),(R (R Z1788 u36 36) u51 51),Z3211,(R Z4034 u27 27)⟩,⟨(R (R (R Z942 u20 20) u27 27) u51 51),Z2170,Z3551,(R Z4135 u51 51)⟩⟩,⟨⟨Z267,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2411,Z3896⟩,⟨(R (R Z570 u28 28) u44 44),Z1557,Z2837,Z3973⟩,⟨Z774,(R u101 Z1895 101),Z3323,Z4054⟩,⟨Z1032,Z2256,Z3616,(R Z4164 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1392 u123 123),Z2474,(R Z3915 u36 36)⟩,⟨Z628,Z1594,(R u57 Z2922 57),(R Z3992 u20 20)⟩,⟨Z802,(R u101 Z1939 101),Z3385,Z4077⟩,⟨(R Z1101 u30 30),(R u101 Z2317 101),Z3713,(R Z1101 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1174 71),Z2358,Z3780⟩,⟨Z450,(R (R Z1495 u89 89) u125 125),(R u37 Z2716 37),Z3941⟩,⟨Z701,(R Z1657 u128 128),(R (R Z3179 u58 58) u64 64),(R Z4017 u27 27)⟩,⟨(R u50 Z871 50),(R u57 Z2070 57),Z3472,Z4116⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1224,Z2377,Z3868⟩,⟨Z493,Z1540,Z2793,(R Z3960 u20 20)⟩,⟨(R u71 Z746 71),(R Z1817 u97 97),(R Z3235 u64 64),(R Z4039 u27 27)⟩,⟨Z958,(R Z2194 u44 44),Z3566,(R Z4142 u51 51)⟩⟩,⟨⟨Z288,Z1328,Z2420,(R Z3900 u20 20)⟩,⟨Z581,Z1580,Z2855,Z3979⟩,⟨Z780,(R u37 Z1907 37),Z3331,Z4058⟩,⟨Z1053,Z2264,Z3645,Z1053⟩⟩,⟨⟨(R u7 Z341 7),Z1423,(R Z2486 u128 128),Z3921⟩,⟨Z652,Z1600,(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z3998 u20 20)⟩,⟨Z806,(R u37 (R u7 Z1971 7) 37),Z3424,Z4087⟩,⟨Z1124,Z2332,Z3719,Z1124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1196,Z2365,Z3823⟩,⟨Z455,Z1527,(R u101 Z2736 101),Z3945⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4023⟩,⟨(R u50 Z884 50),(R (R Z2138 u44 44) u58 58),Z3525,(R Z4124 u56 56)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u57 Z1242 57),Z2382,Z3876⟩,⟨Z538,Z1544,(R Z2802 u114 114),Z3964⟩,⟨Z754,(R Z1868 u116 116),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4043 u27 27)⟩,⟨(R Z1018 u116 116),(R Z2218 u105 105),Z3589,(R Z4148 u51 51)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1337 u89 89) u122 122),Z2434,Z3904⟩,⟨Z597,Z1584,(R (R Z2906 u116 116) u128 128),(R Z3983 u20 20)⟩,⟨Z794,(R u37 Z1912 37),Z3351,Z4064⟩,⟨(R Z1072 u69 69),Z2276,Z3666,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1434,(R u121 (R u113 Z2532 113) 121),Z3925⟩,⟨(R Z676 u30 30),Z1614,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64),Z4002⟩,⟨Z810,(R u101 (R u71 Z1997 71) 101),Z3433,Z4099⟩,⟨Z1128,Z2339,Z3743,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1212,Z2369,Z3854⟩,⟨Z460,Z1531,(R u50 Z2758 50),Z3950⟩,⟨(R u7 Z722 7),Z1749,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4029 u51 51)⟩,⟨Z901,(R (R Z2164 u105 105) u122 122),Z3546,Z4130⟩⟩,⟨⟨Z187,(R u57 Z1254 57),Z2401,Z3881⟩,⟨Z546,Z1550,(R (R Z2831 u51 51) u56 56),Z3969⟩,⟨Z768,(R u37 Z1882 37),Z3318,(R Z4049 u27 27)⟩,⟨(R Z1022 u116 116),Z2250,Z3612,(R (R Z4158 u51 51) u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1388 u89 89),(R (R Z2460 u44 44) u64 64),Z3908⟩,⟨Z605,Z1589,(R (R Z2910 u116 116) u128 128),(R Z3988 u20 20)⟩,⟨Z798,(R u101 Z1933 101),Z3373,Z4071⟩,⟨Z1088,(R u37 Z2291 37),Z3690,Z1088⟩⟩,⟨⟨Z386,(R Z1446 u124 124),(R u52 (R u50 Z2557 50) 52),(R Z3931 u56 56)⟩,⟨Z687,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3112 57),Z4007⟩,⟨(R u65 Z840 65),(R (R Z2034 u36 36) u56 56),Z3443,(R Z4106 u36 36)⟩,⟨(R u7 Z1139 7),Z2343,Z3754,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u71 Z1167 71),Z2351,Z3760⟩,⟨Z443,Z1476,Z2700,Z3938⟩,⟨Z697,(R Z1654 u128 128),(R u57 Z3124 57),(R Z4013 u56 56)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2056,Z3454,(R Z4113 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1221,Z2374,Z3863⟩,⟨Z485,Z1536,Z2781,(R Z3956 u56 56)⟩,⟨(R u71 Z740 71),Z1799,(R Z3232 u64 64),(R Z4035 u27 27)⟩,⟨Z945,Z2183,Z3560,(R Z4136 u56 56)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1312 u28 28) u58 58),Z2412,Z3897⟩,⟨(R (R Z571 u28 28) u44 44),Z1562,Z2839,(R Z3975 u51 51)⟩,⟨Z775,(R u101 Z1901 101),Z3324,Z4055⟩,⟨(R Z1046 u5 5),Z2258,Z3618,Z4167⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1393 u89 89) u123 123),(R Z2482 u128 128),(R Z3916 u36 36)⟩,⟨Z635,Z1595,(R u57 Z2924 57),(R (R Z3994 u20 20) u51 51)⟩,⟨Z803,(R u101 Z1940 101),Z3386,Z4078⟩,⟨Z1117,(R (R Z2325 u105 105) u125 125),Z3715,Z1117⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u71 Z1175 71),Z2359,Z3801⟩,⟨Z452,(R (R Z1496 u89 89) u125 125),(R Z2722 u49 49),Z3942⟩,⟨Z702,(R Z1658 u128 128),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4018⟩,⟨(R u50 Z873 50),(R u57 Z2074 57),Z3481,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1225,Z2378,Z3873⟩,⟨(R Z519 u27 27),Z1541,Z2794,Z3961⟩,⟨(R u71 Z748 71),Z1846,(R Z3236 u64 64),(R Z4040 u27 27)⟩,⟨Z966,(R Z2195 u44 44),Z3568,(R Z4143 u56 56)⟩⟩,⟨⟨Z293,Z1331,Z2427,Z3901⟩,⟨Z593,Z1581,Z2858,(R Z3980 u20 20)⟩,⟨Z787,(R u37 Z1909 37),Z3333,(R Z4060 u51 51)⟩,⟨Z1054,Z2267,Z3661,Z1054⟩⟩,⟨⟨(R u7 Z342 7),Z1425,(R Z2487 u128 128),Z3922⟩,⟨(R Z673 u30 30),Z1603,(R u60 (R u57 Z3000 57) 60),Z3999⟩,⟨Z807,(R u37 (R u7 Z1973 7) 37),Z3425,Z4089⟩,⟨Z1125,Z2333,Z3733,Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1205 u20 20) u56 56),Z2366,Z3830⟩,⟨Z456,Z1528,(R u113 (R u101 Z2738 101) 113),Z3946⟩,⟨(R u7 Z716 7),Z1712,Z3204,Z4024⟩,⟨Z891,(R (R Z2140 u44 44) u58 58),Z3528,(R Z4125 u56 56)⟩⟩,⟨⟨Z184,(R u57 Z1244 57),Z2385,Z3878⟩,⟨(R Z540 u73 73),Z1545,Z2806,Z3965⟩,⟨Z758,(R Z1869 u116 116),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4045 u27 27) u51 51)⟩,⟨(R Z1019 u116 116),(R (R Z2219 u105 105) u123 123),Z3591,(R Z4149 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1338 u89 89) u122 122),Z2435,(R Z3905 u27 27)⟩,⟨Z598,Z1585,(R (R Z2907 u116 116) u128 128),(R Z3984 u20 20)⟩,⟨Z795,(R u37 Z1913 37),Z3352,(R Z4067 u36 36)⟩,⟨(R Z1075 u69 69),(R u37 Z2278 37),Z3668,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),Z1437,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3926⟩,⟨(R Z678 u30 30),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3106 57),Z4003⟩,⟨Z811,(R u101 (R u71 Z1999 71) 101),Z3434,Z4101⟩,⟨Z1129,Z2340,Z3745,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1213,Z2370,Z3858⟩,⟨Z462,Z1532,Z2762,Z3951⟩,⟨(R u7 Z723 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z3208 u125 125) u128 128),(R Z4030 u56 56)⟩,⟨(R (R Z913 u66 66) u114 114),(R (R Z2166 u105 105) u122 122),Z3547,Z4131⟩⟩,⟨⟨(R Z189 u66 66),(R Z1256 u27 27),Z2404,Z3882⟩,⟨Z547,Z1553,Z2833,Z3970⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),Z3319,Z4050⟩,⟨Z1023,Z2251,Z3613,(R Z4160 u51 51)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1389 u89 89) u123 123),(R (R Z2461 u44 44) u64 64),Z3910⟩,⟨Z609,Z1590,(R (R Z2911 u116 116) u128 128),(R Z3989 u20 20)⟩,⟨Z799,(R u101 Z1934 101),Z3380,Z4072⟩,⟨Z1089,Z2299,Z3696,Z1089⟩⟩,⟨⟨(R u1 Z392 1),Z1447,(R u50 Z2560 50),(R Z3932 u56 56)⟩,⟨Z689,Z1633,(R u57 Z3116 57),Z4008⟩,⟨(R u65 Z843 65),Z2051,Z3445,(R Z4107 u36 36)⟩,⟨(R u7 Z1143 7),Z2345,Z3756,(R u7 Z1143 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1171 71),Z2353,Z3762⟩,⟨Z444,Z1487,(R u37 Z2703 37),Z3939⟩,⟨Z698,(R Z1655 u128 128),Z3158,Z4015⟩,⟨Z864,Z2057,Z3458,Z4114⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1222,Z2375,Z3864⟩,⟨(R (R Z487 u66 66) u73 73),Z1537,Z2783,Z3958⟩,⟨(R u71 Z742 71),(R Z1813 u97 97),(R Z3233 u64 64),(R Z4036 u27 27)⟩,⟨Z948,(R Z2191 u44 44),Z3563,Z4138⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2414,Z3898⟩,⟨(R (R Z572 u28 28) u44 44),Z1563,Z2841,(R Z3976 u56 56)⟩,⟨Z777,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3325,Z4056⟩,⟨Z1050,Z2260,Z3619,Z1050⟩⟩,⟨⟨(R u7 Z339 7),Z1421,(R Z2484 u128 128),Z3919⟩,⟨(R (R Z646 u69 69) u73 73),Z1597,(R u57 Z2925 57),(R (R Z3995 u20 20) u56 56)⟩,⟨Z804,Z1957,Z3390,(R Z4079 u36 36)⟩,⟨Z1120,Z2329,Z3716,Z1120⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1182,Z2361,Z3820⟩,⟨Z453,(R Z1497 u125 125),(R u101 Z2729 101),(R Z3943 u27 27)⟩,⟨Z704,(R u37 (R u1 Z1666 1) 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4020⟩,⟨Z881,Z2117,Z3506,(R Z4122 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1226,Z2380,Z3874⟩,⟨Z525,Z1542,Z2795,Z3962⟩,⟨(R u71 Z749 71),(R Z1865 u116 116),Z3257,(R Z4041 u27 27)⟩,⟨Z1002,Z2205,Z3569,Z4145⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1335 u89 89),Z2430,Z3902⟩,⟨Z595,Z1582,Z2888,(R Z3981 u20 20)⟩,⟨Z788,(R u37 Z1910 37),Z3337,(R Z4061 u56 56)⟩,⟨Z1056,(R Z2270 u124 124),Z3663,Z1056⟩⟩,⟨⟨(R u7 Z344 7),Z1426,(R u121 (R u113 Z2525 113) 121),Z3923⟩,⟨Z674,Z1605,(R u60 (R u57 Z3002 57) 60),(R Z4000 u27 27)⟩,⟨Z808,(R u37 (R u7 Z1974 7) 37),Z3427,(R Z4093 u51 51)⟩,⟨Z1126,Z2335,Z3739,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1209,Z2367,Z3833⟩,⟨Z457,Z1529,(R u101 Z2742 101),(R Z3948 u36 36)⟩,⟨(R u7 Z719 7),(R u50 Z1729 50),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4026⟩,⟨Z892,(R (R Z2141 u44 44) u58 58),Z3534,Z4128⟩⟩,⟨⟨Z185,(R u57 Z1245 57),Z2388,Z3879⟩,⟨(R Z541 u73 73),Z1546,Z2821,Z3966⟩,⟨Z761,(R Z1870 u116 116),(R (R Z3262 u123 123) u128 128),(R (R Z4046 u27 27) u56 56)⟩,⟨(R Z1020 u116 116),(R (R Z2220 u105 105) u123 123),Z3608,Z4151⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1339 u89 89) u122 122),Z2439,(R Z3906 u27 27)⟩,⟨Z599,Z1586,(R Z2908 u116 116),(R Z3985 u20 20)⟩,⟨Z796,(R u37 Z1915 37),Z3359,Z4069⟩,⟨Z1076,(R u37 Z2281 37),Z3670,Z1076⟩⟩,⟨⟨(R u71 Z368 71),(R Z1444 u124 124),(R u52 (R u50 Z2553 50) 52),(R Z3929 u51 51)⟩,⟨Z682,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3110 57),(R Z4005 u36 36)⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z2000 71) 101),Z3437,(R Z4103 u36 36)⟩,⟨(R u7 Z1132 7),Z2341,Z3746,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨Z88,Z1215,Z2371,Z3859⟩,⟨Z478,Z1533,(R u50 Z2770 50),Z3952⟩,⟨(R u7 Z725 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z3209 u122 122) u125 125),Z4032⟩,⟨(R (R Z914 u66 66) u114 114),(R (R Z2167 u105 105) u122 122),Z3548,Z4132⟩⟩,⟨⟨Z261,Z1288,Z2408,Z3883⟩,⟨(R Z567 u28 28),Z1555,Z2834,Z3971⟩,⟨Z771,(R u101 Z1889 101),Z3321,Z4051⟩,⟨Z1025,Z2253,Z3614,(R Z4161 u51 51)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1390 u89 89) u123 123),Z2463,Z3911⟩,⟨(R Z621 u5 5),Z1591,(R u57 Z2919 57),(R Z3990 u20 20)⟩,⟨Z800,(R u101 Z1936 101),Z3382,(R Z4074 u51 51)⟩,⟨(R Z1098 u30 30),(R u101 Z2304 101),Z3708,(R Z1098 u30 30)⟩⟩,⟨⟨(R u1 Z396 1),(R Z1469 u30 30),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3935⟩,⟨Z690,Z1638,(R u57 Z3117 57),Z4009⟩,⟨(R u113 (R u65 Z847 65) 113),Z2052,Z3446,(R (R Z4109 u36 36) u51 51)⟩,⟨(R u7 Z1145 7),Z2346,Z3757,(R u7 Z1145 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1191667 ok1191667)
