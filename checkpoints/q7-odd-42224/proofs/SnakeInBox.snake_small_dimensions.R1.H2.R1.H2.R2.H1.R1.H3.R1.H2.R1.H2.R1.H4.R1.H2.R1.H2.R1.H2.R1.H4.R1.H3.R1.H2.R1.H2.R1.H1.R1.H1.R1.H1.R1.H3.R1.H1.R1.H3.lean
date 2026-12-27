import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 155653) (lf 8486285992611741450374) (lf 1585320401457348640) (lf 3440987)) (node (lf 112710479093893) (lf 1387137825643986964) (lf 7449976939) (lf 11274616839)) (node (lf 118207768879251) (lf 44535120453701) (lf 25233924200) (lf 12215189544)) (node (lf 6509830169) (lf 5839151123) (lf 3522845) (lf 15436562534))) (node (node (lf 1409359877) (lf 102816082665643) (lf 7181459491) (lf 3539301)) (node (lf 5435957261) (lf 136901614280873) (lf 8389501005) (lf 14362001415)) (node (lf 119307817394327) (lf 745539) (lf 140754468831420) (lf 12483657772)) (node (lf 87650737709102135901454371) (lf 136903762043033) (lf 3440941) (lf 16643981379))) (node (node (lf 13221798021) (lf 97318390292645) (lf 13208364209916567371814) (lf 3482023)) (node (lf 10403111059) (lf 139100906021037) (lf 7449960551) (lf 12215058456)) (node (lf 120409073868947) (lf 7315496973) (lf 3326211) (lf 109963242962996)) (node (lf 55528088969221) (lf 68725718605909) (lf 3547567) (lf 15033172047))) (node (node (lf 79791760605864921497911300) (lf 26941055115281) (lf 7047258153) (lf 3391869)) (node (lf 46732801122309) (lf 46734412161093) (lf 811091) (lf 12215091228)) (node (lf 121506840682645) (lf 1712209) (lf 3326223) (lf 1491028)) (node (lf 125906229469349) (lf 123709890977949) (lf 3178833) (lf 123159664394326)))) (node (node (node (lf 9518817198302440767492) (lf 26940786647049) (lf 141302345441489) (lf 3277151)) (node (lf 647185) (lf 103366442524820) (lf 15906726059) (lf 12080021511)) (node (lf 7895918115861830975622) (lf 57729796874249) (lf 141303956185273) (lf 109962437656616)) (node (lf 123705863954589) (lf 1531274456545771540) (lf 3178789) (lf 1695811))) (node (node (lf 2483134469) (lf 129205167055019) (lf 13134568226422340206628) (lf 3506535)) (node (lf 3288604689) (lf 1116994424628740264) (lf 59930162339885) (lf 15301640199)) (node (lf 119309428072601) (lf 1794255) (lf 1007711) (lf 13892943916)) (node (lf 93469629776035) (lf 136903761928345) (lf 3391797) (lf 13893173320))) (node (node (lf 319495) (lf 95119232770189) (lf 7047274597) (lf 3391859)) (node (lf 46730922074131) (lf 139100905971869) (lf 7449976937) (lf 10201194520)) (node (lf 51129505521685) (lf 13758931085) (lf 3482023) (lf 117659824472116)) (node (lf 88255274378863047984037892) (lf 68725987057749) (lf 3211591) (lf 15435874383))) (node (node (lf 110512261111941) (lf 3288670225) (lf 8121032777) (lf 3506557)) (node (lf 99516339626131) (lf 55531042021381) (lf 2040039) (lf 109961632350236)) (node (lf 8117414155484147122316) (lf 6510223433) (lf 3227927) (lf 15436529766)) (node (lf 125905692565637) (lf 139103322218653) (lf 3391829) (lf 138552827412566)))) (node (node (node (lf 1597573) (lf 128104447402121) (lf 9445746397716005126304) (lf 3408225)) (node (lf 1433759) (lf 101167352037526) (lf 8389501035) (lf 1523719)) (node (lf 18143619751945) (lf 8560262142083443769540) (lf 8389615707) (lf 117659019165736)) (node (lf 123705863938193) (lf 1761367) (lf 3309863) (lf 14362001475))) (node (node (lf 4630814725) (lf 26941055082509) (lf 129757943210148) (lf 3457387)) (node (lf 10805715081) (lf 12617998506) (lf 139104127639725) (lf 16643981319)) (node (lf 7969822186296669536392) (lf 1053962173398220994) (lf 17249042680) (lf 125355869110316)) (node (lf 55528088969251) (lf 104576584825608357357961242) (lf 3522869) (lf 125357748158536))) (node (node (lf 1368199) (lf 8707709976289488486564) (lf 8121032807) (lf 3424633)) (node (lf 29139004497941) (lf 21475229728) (lf 1657385143260479568) (lf 123155503644696)) (node (lf 10478164982626875818004) (lf 1695823) (lf 3211529) (lf 136351522422836)) (node (lf 125905424130211) (lf 68725718556749) (lf 3375433) (lf 16912449615))) (node (node (lf 1155085) (lf 97318390276241) (lf 128108608659625) (lf 3408255)) (node (lf 99516339626117) (lf 918844288368394372) (lf 1892535) (lf 117658213859356)) (node (lf 10671579287) (lf 101553310987325458780586000) (lf 3424537) (lf 1597626)) (node (lf 1324080283297005574) (lf 53332690034775) (lf 3539285) (lf 138553498501216)))) (node (node (node (lf 1597603) (lf 8560118009301034107016) (lf 7181475939) (lf 3539297)) (node (lf 1187857) (lf 101717107875993) (lf 68726792478765) (lf 1695751)) (node (lf 1261025489527668744) (lf 8560262142083443769480) (lf 1711436586065690716) (lf 136350717116456)) (node (lf 2617548835) (lf 1540278906820018198) (lf 3457321) (lf 15301640259))) (node (node (lf 11074117765) (lf 90673421184014633310388236) (lf 1892455) (lf 3375473)) (node (lf 1543675923) (lf 103916399665325) (lf 139104127393965) (lf 85772107743256)) (node (lf 155037179535378) (lf 5436448781) (lf 3227907) (lf 12215287860)) (node (lf 24741763391493) (lf 1810525) (lf 3440961) (lf 688207))) (node (node (lf 22541666230281) (lf 11879702695) (lf 66527500754985) (lf 3539321)) (node (lf 46732801155093) (lf 811075) (lf 1657384043480219696) (lf 138548666662936)) (node (lf 103914654638235) (lf 909391) (lf 3162383) (lf 1597622)) (node (lf 99517413531813) (lf 105180088500219139439820828) (lf 3195211) (lf 15301640276))) (node (node (lf 86321394720901) (lf 3557187603) (lf 136904835670185) (lf 10200743943)) (node (lf 1252013892092182534) (lf 98530627489893313900199942) (lf 25233924200) (lf 136349911810076)) (node (lf 2214830097) (lf 5839167571) (lf 3244315) (lf 1523796)) (node (lf 127004935774371) (lf 12913153249393756520526) (lf 3490135) (lf 136354877866086))))) (node (node (node (node (lf 286725) (lf 8486322024707295297670) (lf 12986944728738600452128) (lf 3178845)) (node (lf 112711552966797) (lf 169328347742228) (lf 7315742819) (lf 11275395112)) (node (lf 100615985504407) (lf 40136939708425) (lf 17249018089) (lf 12483625000)) (node (lf 6509830161) (lf 46734814781461) (lf 3178785) (lf 16644522104))) (node (node (lf 2483101701) (lf 102815948431523) (lf 1876069) (lf 3359079)) (node (lf 2214731785) (lf 136901614280857) (lf 8389500973) (lf 14362402902)) (node (lf 119307280507017) (lf 876611) (lf 140754468700348) (lf 11543273516)) (node (lf 11208532131) (lf 136904298930377) (lf 3457325) (lf 16644595832))) (node (node (lf 7231862348606289805445) (lf 103915728511147) (lf 13208337187768711561254) (lf 3506545)) (node (lf 84672462880915) (lf 139100906021021) (lf 909419) (lf 12483493912)) (node (lf 981871590655615122) (lf 14027432133) (lf 3350935) (lf 12080242740)) (node (lf 29140078338053) (lf 51133398294557) (lf 3178821) (lf 15034081376))) (node (node (lf 84122371432581) (lf 3288703017) (lf 66527500738633) (lf 3416479)) (node (lf 83418980732527781374738436) (lf 55531042054213) (lf 811059) (lf 12483526684)) (node (lf 6936696433977169445004) (lf 53331750395977) (lf 3178773) (lf 14362787926)) (node (lf 125905424130181) (lf 139103053766813) (lf 3244369) (lf 125358687682646)))) (node (node (node (lf 1106053) (lf 10920940892388331929636) (lf 141302345375905) (lf 3318163)) (node (lf 148439304372230) (lf 101167217803412) (lf 130857723322538) (lf 12080701492)) (node (lf 7896026205551422750854) (lf 12101532530700077023300) (lf 1153058409375531192) (lf 11274936360)) (node (lf 123705863954585) (lf 1531270608053633044) (lf 3195173) (lf 1695939))) (node (node (lf 4630618117) (lf 129205167022243) (lf 13134550210374361710628) (lf 3539303)) (node (lf 5436088337) (lf 1116994424628641944) (lf 110016824868412175078228012) (lf 15301927012)) (node (lf 6789122479188201341064) (lf 1925327) (lf 909407) (lf 11543412780)) (node (lf 1351717) (lf 1117015867454570696) (lf 3424565) (lf 13422461000))) (node (node (lf 581639) (lf 130303739125925) (lf 66527500755045) (lf 3252619)) (node (lf 29139004465171) (lf 139100905906333) (lf 7449976913) (lf 13892780056)) (node (lf 51129505521677) (lf 15906611405) (lf 3514795) (lf 123157382692916)) (node (lf 88255274414894044026257412) (lf 53332555767837) (lf 3227975) (lf 15436734566))) (node (node (lf 92919001391241) (lf 401449) (lf 8121032745) (lf 3539325)) (node (lf 86321931657349) (lf 97926090784102505085681668) (lf 2040023) (lf 10469629980)) (node (lf 8117414157133615890572) (lf 53331750363153) (lf 3277079) (lf 16644489336)) (node (lf 125906229436549) (lf 139103053652125) (lf 3424597) (lf 125359358771296)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 9445746397715736690848) (lf 3440993)) (node (lf 1695903) (lf 101717107974313) (lf 7315742765) (lf 1523847)) (node (lf 1261025489527685140) (lf 7969930299079227113608) (lf 1007723) (lf 123156577386536)) (node (lf 123705863905425) (lf 52232641372183) (lf 3375401) (lf 14362894422))) (node (node (lf 10000343173) (lf 59926672416805) (lf 127558718357668) (lf 3539307)) (node (lf 11879456905) (lf 12617998490) (lf 139104127590605) (lf 16644104312)) (node (lf 7969822190145161576584) (lf 5436448837) (lf 17249009888) (lf 126455380754476)) (node (lf 29140078338083) (lf 14832853147) (lf 3350935) (lf 126457259802696))) (node (node (lf 1630343) (lf 8707709974640019669132) (lf 7047274569) (lf 3449251)) (node (lf 46731190542357) (lf 565315) (lf 1657385143260479536) (lf 125354526933016)) (node (lf 10478164982626875817996) (lf 663631) (lf 3227913) (lf 138550545711156)) (node (lf 99517413499043) (lf 51132995575837) (lf 3424585) (lf 16913129596))) (node (node (lf 24740957921293) (lf 97318457409680) (lf 136904835899593) (lf 3441023)) (node (lf 702645114753925252) (lf 1026932878448541828) (lf 1761463) (lf 123155772080156)) (node (lf 1318945) (lf 123709085556937) (lf 3490073) (lf 13423296584)) (node (lf 1324114368224616454) (lf 6510338139) (lf 3359063) (lf 126459138850916)))) (node (node (node (lf 873787397950718084) (lf 1400875) (lf 6778806307) (lf 3391845)) (node (lf 1140957193) (lf 136901614297257) (lf 8389501029) (lf 1695879)) (node (lf 84122774184073) (lf 8560262142083443753096) (lf 208915598884972) (lf 138549740404776)) (node (lf 2885984291) (lf 1540282755446259734) (lf 3522857) (lf 15302418532))) (node (node (lf 13221601413) (lf 11068532859376786292748) (lf 61029942616135) (lf 3408241)) (node (lf 3422740499) (lf 103916399665309) (lf 1067481769849749676) (lf 92369177608216)) (node (lf 102815008792731) (lf 6241755205) (lf 3252619) (lf 12483723316)) (node (lf 55528357437477) (lf 53332555817045) (lf 3473729) (lf 1695828))) (node (node (lf 40134926016521) (lf 11745452199) (lf 57731273269289) (lf 3187075)) (node (lf 29139004465157) (lf 1614019) (lf 1007715) (lf 92369446043676)) (node (lf 121506840682651) (lf 1712335) (lf 3211535) (lf 13423263816)) (node (lf 95119098552453) (lf 105181121531399715726917660) (lf 3244363) (lf 15435874388))) (node (node (lf 95117487743109) (lf 1482805) (lf 1117020816129425576) (lf 10201653272)) (node (lf 10256777027746147745798) (lf 98531217785703672605851654) (lf 25233924200) (lf 138548935098396)) (node (lf 53328528777233) (lf 6107603027) (lf 3277083) (lf 14362820694)) (node (lf 100617059377319) (lf 1843297) (lf 3539287) (lf 138553901154406))))) (node (node (node (node (lf 548869) (lf 1384489) (lf 1585320401457250336) (lf 3277149)) (node (lf 918820095555379332) (lf 101716973625493) (lf 7449960547) (lf 11543085063)) (node (lf 118209782161559) (lf 44535120453641) (lf 17249018041) (lf 11274838056)) (node (lf 10625756950164750401552) (lf 51132995510293) (lf 3277089) (lf 16912957564))) (node (node (lf 4630585349) (lf 129205167038635) (lf 59930162274341) (lf 3408231)) (node (lf 3288473609) (lf 136901614182553) (lf 7315497005) (lf 15033171975)) (node (lf 119309428007063) (lf 12175328519692063703106) (lf 139104060407996) (lf 13087637548)) (node (lf 11476967587) (lf 123709622395033) (lf 3522861) (lf 16912449603))) (node (node (lf 73735) (lf 130304007577771) (lf 13208364209916567142438) (lf 3539313)) (node (lf 1220629) (lf 103915996946589) (lf 909415) (lf 10201096216)) (node (lf 1286173) (lf 15906513101) (lf 3416479) (lf 13893009460)) (node (lf 55528894341157) (lf 68725718605853) (lf 3227973) (lf 15301640271))) (node (node (lf 92919001325701) (lf 3288702993) (lf 66527500738601) (lf 3441021)) (node (lf 86321931657363) (lf 46734143692805) (lf 679987) (lf 10469531676)) (node (lf 8117414157133615939732) (lf 5436448841) (lf 3227925) (lf 15033876576)) (node (lf 99517413499013) (lf 139103322218701) (lf 3342673) (lf 126458199326806)))) (node (node (node (lf 1204357) (lf 10920940892388331929608) (lf 8302034753247350751392) (lf 3342687)) (node (lf 1302673) (lf 103366241058964) (lf 1941613) (lf 1490951)) (node (lf 1253401) (lf 12101532526851584983048) (lf 1024123) (lf 13892911144)) (node (lf 88521223381137) (lf 12544200348022960848916) (lf 3211559) (lf 688195))) (node (node (lf 2483200005) (lf 1053937981860438178) (lf 13134568226422339960868) (lf 3359083)) (node (lf 5436219409) (lf 1116994424494424216) (lf 139104127639781) (lf 15435874311)) (node (lf 7969714099905612644488) (lf 1794243) (lf 210014909087838) (lf 117659287601196)) (node (lf 24741763391523) (lf 1794139) (lf 3473717) (lf 117661166649416))) (node (node (lf 1122439) (lf 130304812916909) (lf 57731273498697) (lf 3375481)) (node (lf 46731190509587) (lf 1135011022027194524) (lf 7449976881) (lf 10201235480)) (node (lf 10477894764999764770828) (lf 15906480269) (lf 3547567) (lf 125356405981236)) (node (lf 95119098552483) (lf 68725987057741) (lf 3260743) (lf 16643981391))) (node (node (lf 110511187435657) (lf 401425) (lf 7047028777) (lf 3359103)) (node (lf 99516339658901) (lf 97926681079912863791333380) (lf 2039991) (lf 13892812828)) (node (lf 10805829787) (lf 5436416017) (lf 3326231) (lf 16912924796)) (node (lf 1368103) (lf 1008927827197264028) (lf 3473749) (lf 126458870415456)))) (node (node (node (lf 1335443) (lf 8560118009301034123428) (lf 9445746396616225063072) (lf 3490145)) (node (lf 1695919) (lf 101717107974297) (lf 68726792478821) (lf 1105987)) (node (lf 1261021641035644936) (lf 8560226109437932765320) (lf 1007707) (lf 125355600674856)) (node (lf 1008894837821505680) (lf 1540282755446358086) (lf 3408169) (lf 15033172035))) (node (node (lf 11074084997) (lf 11068262641749675245580) (lf 129757741613220) (lf 3195245)) (node (lf 7674638256168252833928) (lf 103366643761306) (lf 139104127590573) (lf 16912449543)) (node (lf 7969822190145161560200) (lf 6241787981) (lf 3162371) (lf 136350985551916)) (node (lf 55528894275619) (lf 14967070875) (lf 3375425) (lf 136352864600136))) (node (node (lf 1122313) (lf 8707709976289488437388) (lf 7047274537) (lf 3473785)) (node (lf 29138736029701) (lf 581699) (lf 1657385143260282928) (lf 126454038577176)) (node (lf 10478164980977407000588) (lf 647239) (lf 3178765) (lf 1523894)) (node (lf 125905692565667) (lf 68725718556701) (lf 3457353) (lf 14362001492))) (node (node (lf 9887797112474236461060) (lf 97318457376912) (lf 136904835899561) (lf 3506559)) (node (lf 1237015) (lf 1630279) (lf 136354878636214) (lf 125354795368476)) (node (lf 18143888220177) (lf 123709085524113) (lf 3522841) (lf 1523791)) (node (lf 1324114368157466630) (lf 6510338135) (lf 3408215) (lf 136354743648356)))) (node (node (node (lf 1089541) (lf 58826892337187) (lf 7181492323) (lf 3424613)) (node (lf 2214731789) (lf 136901614297241) (lf 7315693645) (lf 688135)) (node (lf 119307280507029) (lf 630851) (lf 208915598884956) (lf 98967589650476)) (node (lf 3422855203) (lf 123709622509721) (lf 3195179) (lf 15435874371))) (node (node (lf 11074183301) (lf 11068532857727317475340) (lf 61029808136231) (lf 3441009)) (node (lf 10134659219) (lf 139100906021045) (lf 1135037413930401964) (lf 94568200896536)) (node (lf 102814874558611) (lf 5167947789) (lf 3285391) (lf 12080144436)) (node (lf 29139809902597) (lf 68725987057755) (lf 3506497) (lf 14362001487))) (node (node (lf 40134926082057) (lf 1450033) (lf 8121032805) (lf 3219847)) (node (lf 46731190509573) (lf 1630403) (lf 1007699) (lf 94568469331996)) (node (lf 121506572230805) (lf 1695943) (lf 3244303) (lf 1491023)) (node (lf 125905692598437) (lf 105181121531399715324264476) (lf 3260747) (lf 16643981396))) (node (node (lf 95118293082253) (lf 169328347856932) (lf 1049465172316979368) (lf 10469212167)) (node (lf 1252047976952643590) (lf 8486466157489704943750) (lf 3080313) (lf 94569274638376)) (node (lf 6509830173) (lf 5704933395) (lf 3391773) (lf 15033909344)) (node (lf 127005875314855) (lf 53332555735073) (lf 3359067) (lf 138555109113976))))) (node (node (node (node (lf 286739) (lf 26940786663461) (lf 1585320401323032608) (lf 3211615)) (node (lf 918828891648401540) (lf 103366442524836) (lf 109412288176133265261609002) (lf 11543830572)) (node (lf 6715326495144419672198) (lf 44535120437257) (lf 16711884985) (lf 13087604776)) (node (lf 88521357631641) (lf 1531274456545771588) (lf 3457315) (lf 13423370312))) (node (node (lf 1409392645) (lf 102816082649251) (lf 13134568226422340206660) (lf 3424615)) (node (lf 5435957257) (lf 833265998702641304) (lf 68726792429613) (lf 15033491552)) (node (lf 119309428007061) (lf 1695949) (lf 1153060608667254972) (lf 11543371820)) (node (lf 11476983971) (lf 136904298930329) (lf 3375413) (lf 16913031292))) (node (node (lf 188423) (lf 103915460059301) (lf 1908841) (lf 3359091)) (node (lf 29138736029715) (lf 139100905971885) (lf 7449960551) (lf 13087473688)) (node (lf 18143888187405) (lf 15906480325) (lf 3449251) (lf 12080283700)) (node (lf 55528894275589) (lf 53332555767885) (lf 3342661) (lf 15302516836))) (node (node (lf 110511187370117) (lf 401453) (lf 57731139051561) (lf 3473789)) (node (lf 99516071190675) (lf 55531042086981) (lf 1666398938913718322) (lf 13087506460)) (node (lf 8117414157133615939724) (lf 6510223437) (lf 3211543) (lf 15302312036)) (node (lf 125906229502117) (lf 123709890863261) (lf 3375445) (lf 136353804124246)))) (node (node (node (lf 1335429) (lf 10920940892388331913224) (lf 9445746397716005191840) (lf 3375457)) (node (lf 1695889) (lf 846777897163456660) (lf 7315742821) (lf 1491079)) (node (lf 13745439023113) (lf 12101532530700077023240) (lf 8389615723) (lf 11274977320)) (node (lf 123705863938201) (lf 1531274456545656852) (lf 3227943) (lf 1597524))) (node (node (lf 4630683653) (lf 1417261) (lf 130307766132901) (lf 3391851)) (node (lf 10805715085) (lf 103366643761306) (lf 130307900350637) (lf 15436144742)) (node (lf 7969822190145161576596) (lf 1925315) (lf 141304224751841) (lf 123156845821996)) (node (lf 29139809902627) (lf 6376104027) (lf 3506485) (lf 123158724870216))) (node (node (lf 1237127) (lf 6936768500368374268044) (lf 57731273498665) (lf 3408249)) (node (lf 46732801122323) (lf 401441) (lf 7315726385) (lf 117657945423896)) (node (lf 85837127537679366701088780) (lf 8707854109071898083468) (lf 3178761) (lf 126455917625396)) (node (lf 99517145063587) (lf 68725987057693) (lf 3342663) (lf 16644694136))) (node (node (lf 110512261243017) (lf 97318524526761) (lf 66527500509225) (lf 3383707)) (node (lf 99516071190661) (lf 125907571875973) (lf 1892567) (lf 10469670940)) (node (lf 10805829783) (lf 6510223377) (lf 3408153) (lf 1523779)) (node (lf 56627600613411) (lf 1826911) (lf 3490133) (lf 136354475212896)))) (node (node (node (lf 1597587) (lf 8560118005452542083208) (lf 6913040483) (lf 3514795)) (node (lf 927837191354318982) (lf 136901614297269) (lf 59930565189677) (lf 13422878792)) (node (lf 1261025489527685128) (lf 8560262138234951729288) (lf 2072701) (lf 126455112319016)) (node (lf 1335331) (lf 1540282755446358038) (lf 3424553) (lf 15033983072))) (node (node (lf 10000375941) (lf 11068532859376786292772) (lf 1062977070777794724) (lf 3285391)) (node (lf 1204243) (lf 12550750362) (lf 130307497500845) (lf 16912539772)) (node (lf 1269787) (lf 7315529805) (lf 3195139) (lf 138550008840236)) (node (lf 29140078370853) (lf 122060556427418) (lf 3408193) (lf 138551887888456))) (node (node (lf 22541666164741) (lf 11879702699) (lf 66527500755017) (lf 3506553)) (node (lf 46730922074117) (lf 680003) (lf 1657385142991847472) (lf 136349643374616)) (node (lf 10478164982626875768844) (lf 778319) (lf 3195149) (lf 1491011)) (node (lf 125906229436579) (lf 68725718491165) (lf 3539273) (lf 15033172052))) (node (node (lf 9887797121270329483268) (lf 3557187619) (lf 128108474212521) (lf 3539327)) (node (lf 47830433718291) (lf 56630687899719) (lf 2039929) (lf 126454307012636)) (node (lf 2214830105) (lf 1008921229322190992) (lf 3195163) (lf 1695930)) (node (lf 100616656707747) (lf 6376087639) (lf 3424599) (lf 138553766936676)))) (node (node (node (lf 872488965) (lf 163830185680930) (lf 6913024035) (lf 3457381)) (node (lf 3288473613) (lf 101716973658265) (lf 7315693613) (lf 1106004)) (node (lf 88520954929289) (lf 745549) (lf 208915598770268) (lf 12215222316)) (node (lf 3422871587) (lf 119311441666201) (lf 3391789) (lf 15436636262))) (node (node (lf 13221666949) (lf 11068532859376786243596) (lf 13208364209916567371846) (lf 3457393)) (node (lf 10403094675) (lf 103916399599773) (lf 1957999) (lf 98966247473176)) (node (lf 120409073885339) (lf 7315628109) (lf 3293443) (lf 13087703092)) (node (lf 55528894308389) (lf 53332555816989) (lf 3522881) (lf 14362992726))) (node (node (lf 79791760533807327459983364) (lf 3288703017) (lf 7047258185) (lf 3375485)) (node (lf 46732801187861) (lf 1613893) (lf 1007667) (lf 98966515908636)) (node (lf 103914654638229) (lf 1827023) (lf 3260687) (lf 1695926)) (node (lf 99517145063557) (lf 139103322218715) (lf 3342667) (lf 16912449620))) (node (node (lf 95118293049477) (lf 169328347856916) (lf 1117020816129196200) (lf 10470088732)) (node (lf 100615582834835) (lf 1646665) (lf 25233924200) (lf 98967321215016)) (node (lf 2214797329) (lf 6107619411) (lf 3440925) (lf 15302344804)) (node (lf 6715398561535624495238) (lf 1585320401457348688) (lf 3391835) (lf 6715398561535624495238))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1504004487185b223e2432c46910c90bce43882f28a9f01142a748318e1a20c20c9c4b10325213e037884e83eb01240fa41f1809207c207cc04701f107ce02481f285db0b4c17643f986ae0fe2175c2d305d50186022806080bf011402f42fb80960bea17cc04b05f10dc61a9837081fb011c07e40fb808e03ea16ec2dd10f10bc616d82f086ef0d6c1bb4109809e0422085c04f02150806028820083ff01440ff420380a2080a17ec2dd05f922fe0ae88be820f013c0834947898a105c220455f8abe022a4a2c27904ee06f429c49438156135a29bc537001125062718428927f10a427182808c8f19bc32348b584460ac2328c375081917a6328850d116916c632c864f0b82198c2d885e910d721ac13f45ef8a3a17bc14148ab9156147249ec04f00a20a4249dc2bf12730894158493787ee213249ac383070d160e2c1808a92670ffc18083948b07156432d85829263143428e458b8cba162a31bc0550259157e31b855e925f06fc398492d87660aca495c77d07ea1dea494c07d02c5249e06c86b890b30de442c84fc924b01fc0ed8252870713841c1842a92470de41c4492188a211a43d9491f838a06dc38a48318e0e20c436d491d923a11bc22b8716923b1c2422c87b2923717cc326491986f20e6248bc46b09f5245628689138a8a147245ac8b50a39244611181a8921f01f40c6816a8a6b196c29a80088b8b192c2e2490d88ba13e2485c6510ca618f22a9c64b0aa5216642c838692130a8414745938c46164a483c27f120b152c1c445df89fa193c33185e901be21ac40443258bbe0c92481c2b9051924060df8461041d198624685248a8b1514330486586d21404432865091ff036408c486f86f20b8c1c5886f084d23f615d828691f70ea423c806f062d23e620e841f102523de1e4838891eb0e8c28548f389ba0e22471c2e311c523c6140886b89ca0e222ccc8c110d61662455c8ab071115d628d884509b115c632985708a9b15342ba455b8ab6022a477c26711c923b617b88eb882e10fa2a3c25f0a8d230e46184fe9107220c2cc45498a921662474c08b0bc2196c2ac48e78972232a472c17d0b5522be1bc84ff10b20e222cbc597041d20760f3828c8a8f151c4574597903a165a2edc5db0649238e20b842691c30b8c22f842c91bf060408948dd8796236246dc42b09c20e2a46cc2e3071d235e13382d091ab017408c48d3810605aa468c0d90715202640484fc86e70e941b948cf90121402466c1b9041d1776302853d864a14f42ee48cb81060952464c5010226231e32b85738c2e15ca462c81d0ae1064e160822504a5062e0c581929013202413f48c3901209f2460c0d9050517ce33785f2917f02fc45ec3b3028522ee22e849b101d22e623a81e3042d158e00480e30a6a196c2b148b784da0dbc26c48b58ca61992459c379072d22c606c827f09ca0e2a457c46f0a0122b63a881bf0fe922ae33285eb8ca617aa454c4c70a59229e26f851c914b228c44d80969147088415848a186f60f041c645d98bb20c9244fc50d0a3505860f0828a82bf057c0b0889d8a66148a44dc13b056515fe2bf814c91330b0c291489783f60a4244ac2a508f222522bfc8110afd209607482888b7f0b4420ac5bf104a13f21b9c373082922561d4850a9127074410b489183ce223e25a8430911b074c444457d8cc615f22a2c5450c9e13f2445c1d911130b1c1434881874e215a2d4c283110216a2443c3a5073e1f5c43187e08b9b15ac31b85cc910b1314220461f8c3e13ec441c5490ca922062a285b705a1151e32885470b720b4243fc50d094e146a2d5c5ab05a121f61e5815690f7137428e487989d213ac17e48778946202e11f880b0a3521d620b844b085521ce00d887185b60b7418b486f8c3e19042f6486d83ee0a42435c5490b5916062a685809017199c2d1c6410b45186e405861a90d318ec433c6630c350d0e0e7828685e70c6418b834305e5219620385470c25218e1bc838a90c3151c32884fa8b5716fc41284fa8aef19742bb459f8cc6167a2d0c5a10b55217e07382888b43194c2d04847908e17a242ec4b50a41216e40385b68b3b19742ce4859902e193a411c8230af91e3e3c7801a90af14bc285485587521f72429c45109f51dc634f87bb012d1876329861c8d271dc4349801a90a30ea41cf87e6909f11dc14f81e1042d213604583250ab619742ec484b90420b4230ac6170c2921262008661108f198c3084845903e18ea421c66d0c71189e329862690830f2c41fc17d080119b6337866c907b194c328410782e20304083483b898a134a41cc25f106f05dc168483587de14b2419c6730bef194c2fb483187ce0f8419845af8a9a16c22a5c54b0b5d20be1ea851c8327064c04b46478c8e139a2a7c08b00c2156432d854e905b01f412a45618b9e150e04585430ac120ae1e78400905306dc13e4827838a09f2412c54d0cb117be40886648a97152c2f748238cc616da410c5b7103f198c33046238cde188a40ec6530b7114ee004808b0a6e19742ad4539801214ec29c481b8c82187a40cc54d0b7d205e33185e8902b0314146481380120c9429c864b0bb520462a385aa901f146c27d880d8cc2202e331864e9013193c403c6630b5120160c88189012d200e0d2822d065f0cbc00d43f1877e0fc4200480188a21da23ffc45d0ecd) (ReplayFast.packedGroup 6 0x158421f4949903220da2b0c56105f1125e24b894893b308ac0d449d781ee14ea425c84b0a3d275644f884509a5274e1fa852c91eb146c42284d091ab034c0bb88d488e711cc47a49c58dee03c44e249d18dc203c432045d3858a03a4146430f86a60d544c185d3061d20de1358836939f212c28e49c188d627024e6c81f0a39272e1ea8914939319942f58386938f0f2448949b18f8226c24e2c6f701d218c24e0c8390a1a27024e1c37d0715270641c87790d861404327881f0a3a0f441e0851b0cb220643ba876f0d2212444d7884c929310644a449bf81e203a431a49bd86e2135a4ddc5db083614e24dcc67d0dca21324dbc867102e0ba40e088da936b156c4d9c1af0a6d26c63528795109926be13485dd82fe0b421ecc5dd07b126b637980e901e2006a4d5c3d1094214624d4c35306ae0ffa4d3c2d705a60e1a4bdc97b05d926561a9835909a1233620d89948f8b255c4ba884c8f331c9c342872310991aa63e287990d52213241cc8390e051306260843e80af015c466483990721e124d2c17f0a7d268e02b81c1041d268610781990419267e0fa820c933b12742478425064a15041be80c90715266e26c88e991d20dc249fc7d30032004400b8652907320e43bc440d86c2103232ec7bb0cb920e63618839127e258a4ccc25f131d24fe23585010cb2193c2d7881710ce148c4cc873b01b2233c46084e5035606fc0db88d10efe1c8416f893f0869266623582c904d6263c371417580b205d408c48399072258a49fc48d096a1dfc0df893e932f19fc2ed4995836210a24c9c0e901e21a4a41cc6c310721cec27e86590a9a03644b985af0eea1dbc34889918f1623044c6c27704f206f429d48398d8613f432c8819131a0b1c164872110721b8a4c6c6c309fa19642cd898d018a0a340d5846b04d6083c08885aa931b13dc29983fb08d613f432c854d12e61954300864f102e166c3ba86910cc226324c7c1770b55263613584d909a62604262826b0a7e150c2c785e506e201743cd820d033207d2416c4d9105a0dbc2ad43db86760f6a4c5c0e901e2192a4c4c3bb0801261e1fd84f70a6526160238045022d260e1a9835909ad260619a8333071d25fe1a98357080925f6176886292f7015c018820e8a7b0d9c1e383fe86770e2419d838a87b714f430283da8c0725c4045855f0c0618241fc837910c60e2419d83da92f300c429b858c92ef25c41fc497585ae0b4c1c5497380b205fc08c497186f60ebc1c4496f87f614ca4b6c3f501f915761bd83bb07e615724b5c08b0ab6170c29b837d07120e2c19d82ec92d30d641ab852c905b136426983671059259e38680110032005c30b49658b1e07d24b1c8c50f052586262852c92bf123c20c842892bb0dec1dd838884eb130c24784d2811b0244046827492b712b4292465d802219724acc2c90a451c960088724925f06dc4974957808e011408a49558596148a4a9c2df06c20c524a8c67f0a7d253e25a85248baf105c227842886cb15042f242e5898a0bdc1bc85d70bf618ac187830d072a0e6421f836505ca0fdc07b8870929b0604168494b896612b43c9c7450f2525260dd842891f306040bb86f291c31d7c00c8011002e1902462c4ed0ea921a643484d29027033c0708812906714b44198394914b0eec1e3832490f3219c31d883a8f3f0dac1b1879e905b130c2ec47a7879605f420347a38a7e172c17d45d38ba618f2233c46705c6236a01cc03902d51cfe008873e8e0f0044383479f87e621323cdc05d08da083a3acc0110eb11e5e1be83888f27006400b80110c7d1e3e07880e90c911e2e06c827e8f0f127c4704759802e0064305434d869a12ea39fc019002e1a4a392c019002e18ba32ec0190cb91c1e00c80170c910bc62198431068e0bc2373c8c502311b1e3f584650e251aae38587050a751a8e0b880c102151a7e3ca87c10d4a14ea34bc49110991a1e15f882c8447088c0e681f703511a0e14884f10562088c100467f84ee09e429c467b8db606fc37a466f82820cb2331c7bb04460894008865d802e18d2042c22104460cc404b403b8076021232dc2bf1149006e353801a8ca71adc329464b8cf6192a324c6b30c91190634786408c7f1a2c31f46358d3e1e3a319c6a30c6918c635786328c5f19fc318462d8d5618ba30bc6830c59182e34386168b671a5c30542dd86ba0b7217ec35d05f90cc634d85b285f70d5417d42f986aa0be217dc2d505f50be616a82f880330064198401180220cc200bc0170661006e3cb801a8ca71e9c00d464b8d8e006a324c7a3003519063ac801a8c7f1cfc00d46358f26006a319c79f003518c6373801a8c5f1e6c00d462d8e0e006a30bc7250035182e3c3801a8b671e2c00d432d865a006a16dc2db003515062d985408adb16cc2b640098c1600222c7c64b0b1d15a632585688acb192c2b245cb8c96172a2ecc65d0bb114de32e85368b83197431a45578cba155a045c65b0115166e2e0859a8b4b17042d245d38ca6174a273c66309cd161e33185868ab3198c2ac45f98c2e17e22fec6410bf9068632081a08c03190431f45d58c821752243c66f090d1576337855c89cf192427344878c5a121a2ffc633090d17f631884868b0f18bc24343b18c020ec22aec5fd076115662ff83b08343161c0d0408b8ab2022a29fc55d0115002629f80088a83)) (q (ReplayFast.packedGroup 6 0x12f629783e90a450d1e55d84e90ff6180c3a9873704ce131443487f703a211d42188433068e12f44ec81f70ed921a624f886895770aec5094869950211244344ab99502187431e8449093e099c41d4a1385420d0a485c7170e32131427d890b09a521e643c8a12956f09f41418ab581c219fa559c7f3037e1d3a558c3c10d51175e23088790bad2abe4d380cf0a6d25964b2853e8c070afc45a41f983f2180a556c80d09f52aae2628a6e95531fd424d87fc8c3f187c5094aa784d61bfa552c26b0e252a8e38987090e22189c38b4aa19542118422a87f295431c542248716953f118423687b0953b03440bb85a882d314841a58522815f05940b480af010d229e403881f114e09fa54dc2d1050609f41348a998a7e2a5e06d867e936f035c4db4a9581921e5a441c95b0a4a12cc470479b88d61404441879a9527070c33f4a9185c6109a547c13f02cd2a360eb828c9517205c478424f8442093a53ac13f0565122624482b094e7157c2b580fc943303b45364911837a06bc29c45838b060612301c1cd12210ede09f83b68b97012430142e588a60b921acc3c90a1a147432f866d13a617cc1bc83f5072a19942f583870cd2185449988b306b2011c20083ff015614fc2e584c505f5266e1368a1892d725d44b546039306266a1abc3570c0529364bf8a4c8f3f0d5c3cf4a1586b228524ebc04713ad24de1ab8936868b078c1a249e5889229d24dcc51513c90c2e229830a93171bac4dc46ab8d021aaa476c44911d9238e22688e2906711dc5394759854a20ca2aec5150ab905c627681708e7f03b44c547078e521d621a4c7770e7d0b763e7870680770d2401d405380a60b7217ec05305f929a6437880305610be61bd837d0a820be2260c1a704010be62e7832505f2130245cc81714d1080e03288b9043209641014a8985e627ce07781df051526ce11282b4869f00842b1424789621482071c27f04fa036c4d9402d805a038a120c7410c4e1d2203dc2cb0962149a01ac07b001a010401a82470482092c15980b5069e056c0a144378be6188c4f98398868b11dc1778a73068a10da543c4f302112a162568520950718545024a81838a127c509462788a61314313416188ea07840b08a7f85e200fc219436b86d6060c2034a7d86d6101253dc2bf027a05a253cc50d0a5929de40b88dc94eb034c185421581d20a2a059c215016609ca4f1c9e3073129ce03482ef062929c6251889e82130304084484589360f2426988450a310dde1c380e105d90d161a2837693c305f41e589e090af0e8c42b44cb87920fd428686650c2619cc28c83ff0996274a537c49b13a929b615d828894d7034c1ea88aa94d30b7c4314a67857a2312532c2bd056524260ef890894c70ee41e589590dc129861dc852294bf099c3964a5d84ce1caa52dc2670e65287624d8a1d0936284e20b8a1293c327842004a59858a0a3a419c47900de08623c1c2bd0f0505c627983f50fcd04260b881088167085405982168e4b1bb4392462785ee0fd431384db09c220ca0ffc1ff09e2080252bc7cf095a12cc383461b83ae0a1a27fc71f036e1c02253c4a7038a13fc46144278716138421344ff89c6186c27f43bf877e0fcc2004a2986d20ffa4ddc41913750f161e28a2894ab082c44184fe901b203444f461b8c3610a2529c3cb0bbd29460bc89fe949f0a64081813282df04d40b78130949b101c056853e949705e429f4a4983e2163c29f4a478cfe2902522c26d0a7d290e0da81c70cfe14dc520c0cb04fd28fe0da8538947b06fc2164a3b814a029c26c4a39814e028c2024a3788b213ea51ac1b312a1143e28784990a35264e14381cf132521ee40f8817079221ec47b469784da128434b4a3383020f242004a31822a28be06480d70a6d28b61e0884c94570b141434a298a221472513c51d0a360cfc1de85da944b060c4264a2382e604aa510c28304fa035433f4a1f8792241606c89050cd619942d785eb10d5241606c88a70a3a1e2c26e8904943b1874332889e942311845084991903216bc4d78990943706ac14149e586fe0fdc26289e4942f124450b4a198d2e213450bc50f0a352856261884c9093212428e4a13889210a24f7c1ed088927864f78610928b09fc4a282828b3316644f040b9817203e2508c1bf041523ae22484c511d5251e224894691db13144764a0f85a213640bf837093fb06044fe4951941e254413f4a0f818e14ea506c9af0a7d282e07a8173026528261e789308d2713144ea41d583aa07a43494a0783560a32502c3690809280e0db820e9403022c2aa807493ff09b41684847908e0e1a4fac51313e927f613582d093f70de41ca45d18c4617424fcc0bb01f127de0c182d093eb145442649f389c210fa2ebc1bf0bad204e1dd83c71025216e0be80df05a2216c13f49f1893e134a4f7c817071127b60db89eb90520a0c4f4c27904ee038429d462981a20a0a313c43f0c52189c2fc8673072a13744e949e7906e1b8a4f2c2f71065278e2fc862882c30a840b049e184d61e6a2cbc59705a1152e2a5827e93bf0a844ee46e781aa16a416880230dcd17b612d85ec90df04f415945ed834e08b2185c2e3082e0bdc43788630bce17b431185d5087e132c18549dd83b20ae414345bd900e205c45845738ae616f441b49b5837a26d24edc54d11a915ce2b988d48ac3) (q (ReplayFast.packedGroup 6 0x2c3e38883590e1d2c3604c809696170d6438d4b0980c6025a583c0e501d6194a582c0e501d618ca581c0e501d618d2497c7dd06b224ba580c6f915ff1d443ee8af786f22bda4fbc81913ee27aa0b1c6b30c060f5c324818d00fa04f40b149eb836e169c4f5492f925e1ff255bc50d0792147433585af156d2bf60e781df0c912b3e1a18289159e0a1a57dc13d01852be60e2872e95ef037c4f04af587be2382565c01100322b2a579c08f10992bc61f5890e95bf03ac031818d02592b6606288aa959f00f4324488f83ba223a565c0170c952aae0c6809695330b0429046998db61a6437e4a8781d60394324489383ee224a03cc1e300f2010a530c063141d01b60368a0e948b01b404b4a0f831a04d24b2c105052107f60fe8290925f0b0c4b1491f89720fac29248058026002c31847d387c60fac47047cf84e212e434347c787c60fac16e47c389720b7221ac4ad08691efe24684a30862077439a47bb85860aca3d4c011002e00643194789802e004400c801a8eef01244b2474584d61d123afc2cb129d1d1623585aa8e531f5c1f486ee8ddb148c25886cb87c6197234cc3e30962259a32dc1ed052117f6133894c8bbb06dc2cc453b85962172268c91f125e1bf21a3c1c3146901a60348346802301a4008401780d2005a00cc0690031062e034818a87af01a432d409780d2025a1afc06910090d7606c88de86b714cc530435185821492123c52307ca0f7c12382dc86630bbc16d432b8e56253c3ec40c188020cd4202409385c62342034cad90f9e13f43af83d700d21d1404980c10ebd0c9e012854e81830d7c3e980c106560c9c149888b0eee0af4292828703c212ea189c2c915d9024e03487450eee0c4c394835f0fa60af4060809303b2240c45f82b286270d7c3e982bd045e2b2a0cec5330a41025629584d080d319643dd80690b5e20641af87d30f121a641a8877705820b0c39486ed04ce037c168827f050605e40ce8279038614ea034c0690f7e13cc3af4085918213940ce838b0062254413685dc80d31eec1bc835f0eee193c40b86590b5e19543e987890d320d44042838906760e2c1dc8095150e1ca445a894f0f8e01a4174833110de0ac4376821b078609fc14184df09c619fc21285db098617f2034c3790c9e205c1c582e308ba0cec3e187a906b60d7416f80c100d20c4c1d286cb003a195430086590b5e20643c4869906a209fc141867f084a178c5228a0e950f0b7c32a86010cb216bc40c87890d320d44133827f05060b440ce8279035600c40e285350a721f1c2e184350a7e0bb424680ab08d2136204ac5af10321e2434c835104fe0a0c047819d04f200c429d40858eee037c37680cf01b20212047c18313fd021636580c506be0c9c32c88190c9a17cc3e98095011e0cac1588a8705a205cc54c87c3010a0fa4116816b001e021a54cc69906a20fd40c188b30a7e15a405c4a8786be0ac436587d30d320d44133826d0e5214fc04285690f8603e407147cb83da1c3607a82908d370da426b458588922aaa060c0c10e1910461338ade86bf1d7c27887cb06be1f1c24d8449155a0f5a1afc4f10f960d7c44f8665107a214c1ebc4ed0f9d0d7e060870d091a128c39481dd0862124425084c50a1a030438687890d320d4422384750f9e13ec32686590c9e19543368819103e18044b0851d075e1a5c426894305a1030613580c10a1a2b643e7851708d61e2434c835106b60d7c2988917101e196432784a10922206440f82d10a3a05cc1dc84110f860ef45124349858a2bb2194c4a107ae147a122c24505610616543829081c70fd445940c18fa62b643e7846b0ebe030428086550c02196440c832b06520c9c54c8acf04d620dc39283e90a4a123426984c509e21f2a060cad90f9e11ac06084fa810b1a6c049808f07d2063c4378aeb0109030632a86010cb216bc40c832b06520c9c1a48a9905620acc56783fb15b21f3c135846b05a203040bc80ab0e4a13641f4866081831b2c1958329064e0d2410287890d320d4404a80930a7e157c2ad8585030a05140a18015016e03041168683052a1d1448880e3152f2a5c1414a9986560ca4193834915b21f3c135846b0f121a641a882bd05860b043a287250e5206dc27d8659103216bc1688283105205e454c4aed81da2b42567cad90f860ca419583270a660d2457882b305622b3c576874495e32b643e7826b08d60ca41958327058623943924acf95b21f3c23585010cb216bc40c87c304d61e2434c835105a2060c29f87bb159e06f4488867f019e09fa577c48d0a412bb604985230a422b2c45f824b12052bae03f80eb02d52ba626e896095cf28e44264ae5942223340fa4ae388aa09ac5554ae186f20fd44f04adf8946275256ec24b05192b6e25285028c73143431c863b0cda207c29683af0a392b66276875e95af03d41cd4ad5945e156a569c1b705052b4614a8288959f1e2434c8351156f2adc29f4acd815a2132565c09501260cac15882b3045a22fc0d2828c95930af41444ac78a7e2b1613289f69587079c4814ac18306150a55fc3cf12292af60ed803704a9238e43388e295770a4c4ee461f8896187a4ecc1770b7d21a614982868b43168411b450384be06dc11b434787d60f8c00c40b3868e13b43af860305860acc158813f034a069c1158227003205a428285030165) (ReplayFast.packedGroup 6 0x14ac49a8269128616aa49ac4fd0cb219342d7862308b214fc4268583083a16fc32384410cfe081c49a4b0d922a0f0427e864d0cda17cc286852d161a22ca552c129154a2c9c592cb25157f1bbc55f87de954b04a45528b7896f70f245a04b798ea6271c3a34aa582522a9438d89c70e1d2dd6513856901752a9627984fd0c9a17cc55286a107ea2dba552c4f1025213cc5528145021a2d125b3ca39041d2d7616a82d70f220fd41ca4b4589fa193c40f864d0cda17cc3ed87df0faa1ee43c6850d12620fd459f89d3079a0ef41cb8b0d898e17642b380ba954b13f432685f3165204344e387fb0fd21f443c286b716a21164563873716820afc30183b9160e289648783d692a7143c5128b4e91b327d4323412989e204a402780ff023a23643a587c10f2a1a9438984fd0cb216bc59e84fd0cb2166c40c87130fda116435287c1021a05145bb877d0e5e0b0c1eb8603121e006c1f183eb1276004246cc953025204145ba8129020a03d42788aa509e204a40828953161a040c02780f509fa19342f98b6111b20fd416088a316de025c04c84fd0c9a17cc5b083f5073622cc16a8355168a1bba586c10d16cd254e094810501ea254c38883f509fa1c3c32685f31165254e094810501ea13c44a98aa58e9e1d2422c83f50a0219342f988b30e8d254e27e864d0be604a408e8105009e03d44a98aa516521a72552c64d0be62a943bd892b11661de2552c2cb021a0f5c48783b907c60fac2358b2f12762d0432e495389fa19342f9810d12a60804594853a92a72d74390453b89fa19642d285af1032193433685f3028a0b0c10082b104362c34071872c825313c4094874b0f821e54352871309fa19642d78b3d0e9613f432a86010c9e219c32c859b10321c4c3f684590d4a1f0427b810d028a1df4161889b09e60bf45bb872f11460eac4948533154a14ec26287eb08f6135c0df895310e92dde12f81b7169e083c5b6c0a30b0504a6279812916da2dd658886fe96db04a427984f1021a2db25b9c6f705ee1ba25b8c5010cb216bc3a486a10f7a1e4437880cb11ca2ce459d4b6f808e012c1cd4b6d89ee0eac27e82ff0cb220642e687470dde1ee434e878d16d705f41688269168917365b38b6109fa193446c85f316522dac2e6874e96d70b0427b8b5a96cf13f432c881916ce1bbc3958b6982fa2d3a5b3cb6107ea13f432685f3165227ec459835516c61d3c38e86df16cb116412f88e496c7294c56386dc96c31d243788a530fa92d7e161889c825313cc094870309ee13c408684fd16ba1c8416587810ef61a445ad877896bb13f432685f30e761dd4495877b0d221de4383cac7116504a627b812900d30b0c158822b00d2227234cc9f50abe0cec2b580b884030b0c383874682530b0c44d84f309ee043410086ff0e161a04387871106f20fd427e864d0be60e5c56386fd11461a0c37e82c3028a049c09480130c2e01fc0b5819d87d61a640ce4ac789fa196440c80bb0ad22b1a116c26505a1080616184f1045a29141008290948b0a4412d82b092530134522422d89e213f432a8601024e04a411682c31136228c00984f70f7624ec09f819d091a12e4008846b04d6134c26286308027004c09e8929012d08b62798129024e13c427e82c3113613dc086822d0d121d3c3a3874916b7116458fc35b168108b627e82c3045a1c1e58f872a845b0b0c158821b0f7604fc43786590b4a16bc40c864d0cda17cc0a28b29161a1ccc3838459045208b2586c1b704be2d3c4148503050608d40c184df01c20d044b48a008e0f182c4098706845b0ac432c85af045a122429283b9168218cc0058b0d13d92d0632b8615135219342f983f5115e22cc20080b903062d0246cc73b11b21de25acc62f0c7e294c31a4b57878a143c5a7832502f2150a5aacad116a70af43be4b518fd2038c3ef4b4f84be0b425a6ca970ddd2d2e587871a96930a5450c4b4781d618fa5a2c4fd0cb216bc0658b390a7d05ee0bd8a7c968702ec5a0c55f0ad52cfe27e86590b5e13941c0880904fa06f40d78562967b1bcc0658b39149616fc59dc2690a7d2ce648888dc819709e40658808966f0b044a74b3586f213f432686570be618544fcc9fb11660bec2e485cf0ada12144fc81830f4527e620080c107761762242c66d0a26274c24289f90c8d2cce58885cd16461bba2e6c4fd0c9a17cc52985cd0de12bce48a889f15e629e22e6c3f513f622cc17d85cd017702e407c80bb10112cc61618b2905fe060c3d189fb165e27b24fdc3f513f527b63c889ec8f470d543d149ed8f7a27b43964b2f8f7604fc49d891f0f512cb625c852496570f5c009800b0c652ca6023804b12321a82593c753157e1b7a592ca53152f271c37d48dd952e09f246cca530dc506c61e5881711ba236406680dd036214e2591c17d0e892bce1de83cd09022bca590c07f0c692c7e27e86590b4a16bc326866d028a097c0db88290b7e0a0c26f818312d20ac410d8503046a0d04013869d140124d6070828288cf0b8c4338817037e119a409c3eb010302040b544678856236423384190836204a46cc2e310ce205c49a88d8963b12b40ce4b1b8f0a271e28689c696332bf41454b1781ce03bc324484787ea0de41ac86fb0f6e1fdc0be83cb05c6211c2004b1586b21eda589c7e315ee1bd2588c7110e1e1b6c57bc3f515ed)))) (q (q (ReplayFast.packedGroup 6 0x10ee01c84f1159a2ba4281402d82f60514016874f0e821d2422b82f709f2246c1cd402d89fa193432c864f0be619b440c881f16ba00b435687c915e61fea016c4fd0c9a17cc5ae86570c2a193c40f866d14fa0e5c1cd84e509ba0e041aa82f70a5a1edc263843b144e230c4678565005929f63de87e90d421eb448a8a79079a0ef4263884d030629f2574c39f0faa1f6c3ef83f50a1a13f4326866d12c12b3601c84f1161e03d408287d50fb60fd4429864d0be619b4541cae9072d05ee0bd87b30dee05f427e8a830cad05ee27e864d0cae17cc336861516ba05ec5b78397073613741bf835516e614b40be84c70b7e10140608acc82f71eb4378817d02f62bb2587c03900e213c4281839f0faa1f6c3dc869d0f1a0fd427e864d0cae19b430a8779161e1bbc0be83bf0b7e101406088a9815a27d4454884c961f0a6444b82c311361dc4090886d16052bb6060897f0d421bc44fa8543077e14b42638324907f0ee441f412180d606340954039807204843fe835910d5048601c84f102422a5e4e387fa824300e4281839f0bee288c1fa812101ea22cc48d88529447271c3f445f796c22a5c52983590ea50486038806f0532048412bcaed0255048614c886d01c7271c583403980e20a64278850300de288c07a804f01fe040c08e812101c61fe442883f515fe22cc37c85f30bee183c339896305862c3c04b81fb0562089c12b82290c92084c3e38038961f0fd435887a10f9a026458740e3944603d4281839f09e22d94429864d0be62d540718b6096ab140c511804f01fe040c278839f01ea2d944298121023a2d541fa877b05861eec09f85330a4205a424487a896ab19342f98b551166025c3bd881385861eec158813f044e08a43d488130c652d963f28b6387ea22cc48d84fc96ab026432686570be619b430a8b5d165222cc3de8b0f92c214f44fa4a2380e2140c0378299144621440b88aff0df22c3c09580e501d621b43244a2380e2140c037839f053213c40868a2316c20fd41bc8b4b02e6060c0be812b0dbe19f437584fd018a14fc32688090ad217cc13c80f9072d2d2e5b083f503462d545298b4b0dc52d5636f83cb0802184c41e885296970de41fa8a5309fa19f4375864d0cae17cc30a839708022d8c1dc82c11139288e038850300de0e7c14c810d02521cec348877b0eea24ac1bc84fd0c9a193c32b85f3102e18541cb8ac70e420b2c44e83b9071210040628a2282530a64161889b0252063409582c30f762cf60ae889c961f0a64576c18d030e04a649e812883471d3c52986f68253225c04b407189da04a438984f100e21f5c3f787ed08b214040d187f10c9e207c49883d50de62bb415d877c95db207c49883d515da1bca0d1c29516aa039c077811d00361df415e81a3052117a627987e0825304a42f484ed0e3117a6094870f02522cf438d83c9161e13c41cf891d0bd213e259ec12900e20c4c36d84f30e220fd41bc89e1018a2b4415e8702825313b40944aaf85ee27ea094c07109e204a45578b3d0fba0fd41c884fd0c9a17cc3368b5d16de1f6c3ef87b908b229e448a84c7079a0ef44268269030616aa59ec12909e61f52557c7dd052a2bbc58a8ad1058e2aba593c25f0e412c5607380ef0c6a22345574aef86261bba557c7db16ca1caa094c07109e204a45578aef161b0d643fe4aef87220a5408684fd0c9a17cc59489c70ff61e1422c8a1916820f2c37d4aaf825221ac4e38aa589e61fa20d1c1a3050d04a6038829509e20c4c09486f910d60fd41bc878305122a8e06289e090d713cc3f34129862613f432686590be6206409483f51166158416382bd0e422da4371456181ea0de41fa8313052a0a2414380c501ce03bc4f0862f03460a42094c4fd0cae185432c88190c9a188c2f98313052a13cc1d58b290f7a1f9437882ff08b205f447283cb169e09a4200872d0a5622240f38561082e1f8a038c12900e2090627687ee80e304a427880710ea21d3c1d083a9048101c609484f100e221ac4a1c4ed0fb923de31387e690d723dc1d08b4b11ee0ea41d0886b13ee250c58a49f786b21fea4a1c3a10752189c435c6a10f7a1e443d687e9079221ac49848f78f9a1e8435887190ffa0d641e4885112621ed4435c6650cd217ac30a836b0b3f2adc2ad853f035e06f44888aaf06fa23da038c12909e201c438c83a107522a8a038c12909e201c42cf88550fba0e84552459f89da1be40be83cb01be121430884010a060fd4428450389e60eaa242c807102e21aa038c12909e213cc038885515de0eaa038c4f302522c341d48851125e258c428837909e20ea43fc86b10f421f34086802792861cd443787bb0562086c2ac8027090a00740348648804f04dc0db825f0b3e201c11a85030506009c24680c500e2056c292455984be19dc33689f6890b0fd412f83790b6e17d416888b3030627ac29f85430ad219fc24280b9114a241a038c1b704be0fd42cf8807046a140c41480710682137c13b827902d6274c2a083b9098e156419249438ff214cc135885d12852c3627683aa8983096c2604aef87422154552c7d50fb6189c3d549438fea2bbc2eb4935921e025a094c12909e22a943a587c10f2a1a9438987f109fa19642d78b3d0e261fb408684f30fae1f843e086a508b213f40a2850d0caa18044078915067e1e541bc83c1161a) (ReplayFast.packedGroup 6 0x22cc17b80f50e1204c45228928820b13f432c859b103213cc13d810d08b210f45b0843b025e04d402780ff00aa018c396825f1405018e1eb860300c618ca013c0270fba04140138778820b009c14a8747004e041438740c182fa0fd427e85bf0c9a195c3368615080a03041f888a886ff0fd427e89150c9a196432b83cd077a19b440c861514f2131c426818305a2081e0568404820b009c0828459146e19642d7859b069e03143778a370cb216bc141864d0cda188c22c880909be138c13c896911ca09a4103844300960b544da434f821a05143c68b030c060d3c3954105804e0a5408685d1009e041441f80f5146e195c30a86590b5e193433685f308b22dc45ae83f516de0e6c1cb835509ba0dfc1c089d3098e2cfc59c817d0182176a41fc83f028a10e40868698869f097c0db8829041e0a0c13b8279008a0d3a41fc2c30f760ac409f82c3052a08043318af107ad174601385d1107e28dc32c88190b5e193c40f86ef110f05f4168826914121f443d286b5153614fc0de8a47167120fe2e8803908b228dc32c88190b3618dc27988870582195c30a8459004e0a545b883f5113a20fc37748878dba1a14393872316d5174601385d1028a10e408684f30d331a745a2463784be06dc5a7820f02e618da2e8c2c311360a5401c82010c06228c3b8818d025a067600980630c69009e0ce8963052a06743a88719004e129c37c84f302e22bfc3f344a78d621e843e680eb01ca19243018735094e01a43fe419d852a04340ce873b0b9b1c0c21e856589e61dea0cec295004e067437f89c714a61c6c36d80eb01ca01a430b419d852a009c08685650b9a06742798b608b9b0a5407580e50c7e01a44e387528acb0434529843d0aca13cc3784565821a10f44e384fd0cb216bc013856509e601a45824565818a2c1c29dc60315a61cda253c50d079214743358819036e2d3c0c18ab6804f129c1fa8295021a009c580819d87ea0e4421c84fd0bee193432b85f30c2a27ec42082f70b9a1b6a013c4a706f20a5421c810d033a1f343d086b10e3224bc3a8896306b2009c3fe419d894e0fd414a810d09fa19342f98b6f06b2067437f873b0ea611641618b1e833b13f432685f313f60d541ac83f511662dbc0a2810d158e10f437e871b0596067444e443d89fa19342f989fb06aa0fd44598b6f07222d7432b86150c9e205c32c859b0cda0de422c8b410a760f1c1dd843d14721a642b2884c887b0eec1e3845905ee0d541fa820f041a06fc0de843d0a5a144c45285db0ada171405c897c8a7709a45a144a789e61c443f38a23094e03d414a8b610ef60b0c3a486a1165e14ea253c2950fce1c443bd8a2316c20b0c44d84fd0cb2206421d8039025a0134437806910262c24319443b82e606345a7872d0ef6180c59543f387e62622091c5d1061904760e6821304de09c404b409f926e258201cc4ed007101c63a68b130fb100e603882990072027c09180ff023a04841454123813e00e403882990246039c077886d0035048e01c84f100e2027c3f787ed05320a2c0ec81e10e5e1fac22584f90c9e207c43f87f116a60a22090c1cf03be006a04fc0390fde1a943ca87c109e21fb4038874b09fa193432c864f0be620642d78581102e048407a810501fe047409182fd0fc210ec3eb837911660fdc25386f301be032c4048283110e09dc01885390d3e15e4525813905a2027c0a644a78efa0a641a2844708961fac449807900350d160a284fd0c9a1a943e08299021a0d1400d81f704461cbc25382130352097411385bf04e602642c144a783a206943f582b1094e0b0c3f843458c461a943ca8205003a14ac29480790fd6105c323844104ee09e4513407985de01e41a2443b8fc21fbc27e864d0f5e115c17b84c5086d04863f784fd0c9e205c32c85af0c9a188c35287950f821fb410284f30fc204840628a7d05fe221c3eb837907120cec09582570de6032c1e188090506138c13b80310a72150429b85db0b8e163426382ed03e2112c220425781d6095a095c29910d904863f087ef09fa193c40b86590b5e206432686230d4e1a943ca87c1053229f403787d702560de40b9889702421bcc06f85df05a2221c404828306760f0c12e803109c619fc0d582910432176c0f68447098e1102090c121087529f63f087ef09fa193431182990f5e115c17b84e113df14ac4f78290944f14dc2c681f084af039400d4039807201c414c825701ea041407f811d16320a644288b63051621560e781df0c6921461458503839e077c3194257807201c412b850310aa21441fa88cf12c618bc58648cf86262c3212bc03900e213c4279850304ae1f943c083f50fb60a6450c862f13ed095e03884f109e60bf412b83f512561f54037829914321bc40be83cb144e1fa4286851d0cca19a42f5883d0c2a13e4203844708960d8418a87e305be0784467838e944f0a6415e8ad10686039c077863284af01bc12b8852919f031414542578cae185446782570dc621043bc4257853203b412b48cf8cae1854327881f05322864467862f12361f7c50486ee9237195c30a884106b21bea317c299057a2b441a180c501ce03bc317863506f22782467c7d510821bc232dc7330fe613e4327881f10fe1e0415e87fa89c317cc311839509c2196c221443b830e025a01cc03908761f722b2c4c713a5)) (q (ReplayFast.packedGroup 6 0x17cc5b78013021a1c1c3bc877f0eea22cc23b8ac7111e1c82383c3f50ad7004c037812901ea2a0a0afc4f30e0e13cc27e864d0be6195c30a815f0fb61f943d983f50ad61e04409c3b916bd057e27984fd0c9a17cc009815f023e1dec3bc8aaf0ee5047e035804d09e60a64161889b012e225c07a80ff0236047c40983f50735057e27984fd0c9a17cc009829900721ea41fa839b01ea04c40af8132825304a4009439b91660e6c17b87aa9057226c0998a4515551ea63f1877b058622741f183eb163a1ea2240c7510e9e1d0424087488f631f9439681c510e9120622582f707ea120427c47078ff223dc3da469b96c21f9a03cc29900de18dc23b889310e613cc07582fd00f118de07f80e50261164e1fa84fd0c9a1dd434887210ef217cc383453b8fc61fd43f987b107ea138622b84fd05ee12061de864c888b164c222401389da004a22cc6ef16e627ea1dec5f315ae1382013c2c10e39004e009802709e21fb20c6c8cf10d5058e40c85af07e1004e009802709e21fe2009c6370026009c0b180ed09fa195c30a84f10dee1f6c279884107ea1f920b1c013031a058c48b8459169a2de4327881f0cb216bc40c853b0d3a1e343dc87df1606227c4988603067e0ef4240453b818a271c29d80e2879b2a5c3ed418d922e0f3448b865909e6004c0628027021a20ac34d8747031a1bba34dc64d0be62d841fa8b6f16ba195430086570c2a193c40b895d06f2210419d86df166609a42358a1504d61a6a0d1c1a30fb520ae07580e509e201a431848058cb213ea34cc4f10f01004e0098637804e13c438b456b86f224cc42c4013922e004c32c88190ad6058c14a831305121b8c163817d0ba32d3c390456b80260f36279873b021a19342f9877904d22ca43ba892b0ef6157c459856b017509a613481830b7d058e58d87788027004c27e829509e62b2432c864f0cae206440f8615079a05f40b183f510562d3c14485cd85721cda0b1c14502c50f36327881f0cb2206414a8ac90512286415c86fb0dba24545a7850f077a0f340c1898a8903254c39540139646004a22cc64f103e1164504875288b3193c40f86590b5e2064443418d8b5e20643dc869d0f1a0fc2009c917004e173422c864d0be6193c40f866d004e004c08684f107222d741fa8b6f0f921d3c4fb87fb0a1a227c53c8b3f09022dd41cb4013804e19342f98659103216bc2cd839109e20b0c44d80390e9e1f6c5b280f50ba21ccc30188a3100a0f5c0c68adf002618c22e8c039169e18dc598891c88b3009c22c85cd89e21bda22cc4590ac313cc3a4445988b21582031c4f307ae018c507456189e6129e51187d488b3196427986a10b5e20643ea84590e5a2d3c0c189ec88b30b0c5974027804e1df401387ef094e031438984590ac21d2c07686f30fae17a445783b907aa1fc415e889c8ac3116435287950f82043451b8659103216bc2cd83f10de62ddc12b86030e5d129e3be871308b21a943ca87c1094e1d2c14a8ac90fe2143427d86590c9e206440f8b490de6203c498833f16ae1cbc15c8288894f116435287950f82043451b86590c9e20642d7859b103e0fc43798b770e5e158425387f08ac30afc353893107722892253c2bf0d4e0f5c48783e307d624ec3c443f184c22ce413c8a4084c3292c59d82d0840309845b3419d90322d3a0b1c7e914121bc2082c17d12fe0302013c1630ba2058c082802712c613cc3bc810d033a039c0778703062615841638200833b1c0c3bd843d0e75058e08280c5021a058c1f887dd09e606743f3875107ea0de407684a687e3058c082810d09e606742e6810d07e203b41a78b0b0e210d3e22c84fb14460fd448d4163820a031427981630fce1f741fa8379069e0c4c253c9e10df10d3e3ee83f50e321d4457f84a70df1058e21c802709e6041434c870f08b2140432c85af0b36058c3a38b1515dd058e387845902c60d3c3774699804e13cc08280c50d320c4c15e80e701de15843888ae10db51586189845909f6193432c85f3103220fc1fa8561116520fe378863302fa22345a7872c8d3313cc08284fd0cae185434c874907ea210436f80eb01ca01a431f469989fa19342f98b29021a1a643858b110e2203ac07283f51166185c56386030df91a6627e86590b5e03140868459087a2dc4582860315a61cb221dc2bd050d041601381050876174627987790f0a0d643bd443b821a13cc0ce838109e610ec2e6c7b90d3a1e343ea837f0fbd10ee279810d07e213cc27e8a2307ea286448d43f18d121bfc3a4875308b22dec27e419d833a0e063ee87fd06b21f9a0cec43902c6067434c870e833b271c511843d0e3504160138039020a06741c087510f060a221c0c73b06260a241638703040311643718b2711c90676564875115921d1c27986ff0e9228dc1fa864d0cae17cc30a88b3108203d436f8131025e0b0c02681870161041608289630ef204342e6410584f613cc08281630fce0fd457f4163828a09ec5298b610f721a743c680c0820b00e4013827b020a1f7438786ef0586080444d88a30c061dc40c6819d0269041601c802709e604143e687a10d621c6435986f90fce0b0c44d83f5016203d445985fb0be620641c0873507ae29840b14381969e060c4f540b1826204bc52280b1012d041627984fd0c9a17cc08286db0e220b0c44d83f513f6) (q (ReplayFast.packedGroup 6 0xb409380e701de186c320402d801200b438f41598402125c426403983ae00e2009c0090eca004c004812b87421d8c1d4875b09d2189c3b44129903216bc5a7827d0506060c4f440138012004c380412581d6039430b4013802600243aa812514321ce2092c0090ed61d8427e86570c2a19342f9875d0eae1a34086811f05fe0e7c3b183f506f210f44fc411f8eaa1dac3b089c70eda0b0c27e864f0eba1d5c346875b08de119c3b3811d913a2c743e9411b82022bea009c013020b00243b240ff85ce216419f842c81c702ac2c140c3885e1482009c507002502c625a8a98815302a41034013802610e4004810d01620e441fa83ab05fe1dac34687570eba2cd43b040c183ca0a32058c013001213bc3b1407985d210aa009c00900261da2026c53314c5004e00480130e020aa4004810d0eaa1dac346876100e20aec5ad84fc802700243b4800900261d6c1cf876280270494093800905520134380801305761d52038c76b0ec2271c3b6401388b6004c280876a8027193c4338012809b002402682a8809f07ac0eb8616809b1d5415d8afb05620a340d2803983d61902016c2c71039004e3b587610ece0b8c5038874801313b42788013005a01ac00482990072013407380ff018604bc144816d02b20652026c4f300de019402a804f009a01c406087e680e30a6429d807900e21f6c31887b3039e0d0c231828b0cb603b4445884680e30fd422584e100e101e63f287d50f5a140c225828b09f20314076864f14ee1bc2027c06f00ca0a640f082f10516084408d8290809b1fbc3f687d70f5e1f843f5844b05ee0b8c27c830d0baa1952016c4f10072004c14c8009009a013c27982fd13e601442238477005a006c3f587ef0fda04840fb8343098a084c0d4885304ba090c32a872f0c0227c2016c2fd053227cc0288477088e013401680c1016213e403c87da81830fd414c8afd0fba063437c828b06f22a8a058c3f50532013427c864d0be619b403c8635150607dc38640798c9a195c30a85f307ea0a64459884101ea04c4076891b0c5e1b8a028c299009a0c5c1798299109e224c177805105b500b617f8299009a1f9c3de86a10f221f943ea87e3082e112c016885109f21bc406280ef0c9a193c32b817d079618cc31188170c2a0e3c0cb8389080e0ccc17482f8809f00e4009829900120134279804f0fde1fb43eb87af0fc2048422b837905ee0a2c27c80ef0c9a006c2f981f70e1a0e62027c4f300f20fd405887f90fb61ecc23484f90cae20f430a84cb1082013a058c2990c4e1ed4228807080f31f9c3f287d50f5a214c1b4802d0cae1bc430a87a680e30fd43da87ab09f2193432b861510821dcc50c8104809f1bdc18987fa809b039c07f8130805b0a64076863710a1002627684f1005a1d2c02686f30fda1fbc35287950f82004c10287d709fa193c40b86590b5e193431180cb01be177c404828307a60f0c27184e504ee0e2c01885350a82002433f8589064a164452584c703e216fc220853f089609940e4404d8072004c27982fd005a1f843f687ef0e961a9c3eb8379009e01c402680790fd50136037804d020613f432c85af0d4e0a6422580b1018a095c14181f7023a2be2058c06f053218dc1a2877c80e300e4009802d0fde1f5c027837909fa193431185f305321ebc22b82f7073203d44f7404d85320132027c4fd0c9a17cc14c84e111661ebc07a806f009b04c40958256805b013c01684f3070100b6278804f09e600b42fb8b250e8d00b602784f300260a6401c810d01620134035806f005a03d444b8097030e04bc43680708163013c27984a7016203d41fa83cd09fa19342f98b5d11662d445b787b906fd00b625383f5005a2d9427080c08163013c0098299007221b405840c18f6e271c3d540b1826201c60718b02809f13c4279804f023e01c402784f300260a6434d81a307ea112c27c864d0be60ef45ae8b6f06aa030403884f3009e068c22584f90c9a17cc0098299016201bc34d83f5007204345a58a0b116501c602784f300e2047e3f38171160104163748b7308ae0ef2038c04f09e60bf400982990072043434d81a300e202c40378477062e224c1778b5901fe04cc0b98b4b0d3a1e343dc80c181821bba058c69b07ea068c0bd804709fa193432b85f30c2a11645ae8104809f057c027896300c714cc16185230a4212243e3404f809e13cc031874f0e92112c27c864d01621cea031c4f30026013c03782990072018c3ed8b650f0203d416186af1055018e27e864d0be6004c027806f053200e4086844b00c60fd405887790b2622cc165889d01ea0ee409880c5115d02c61fa866d0be615aa031c4f309fa193c433877b05862cbc540872c809f13cc0098299009e1fe43da87e70fba05c422682f712c60b8c1bc83bd0586179c1ad8386809f13cc0098299007213f43278817009e1f6c3f287b305c62d943c0886301ea0b0c44d80c501620134098404f80260a6427e864d0be6112c02783f507360ef407a82f70ee6047c094404f89e6004c14c848109fa193c433864d0be600e43d6877b0faa047c171863702521ec40278603160a018a0afc4f305fa004c14c803902be01bc31b883f10e61c1c34583310e991c1e27987070f5121ce35987f5066311dc18b8893066120fe3f98477062e224c17786308e0f13f4326866d07ea) (ReplayFast.packedGroup 6 0x60447f878b11820d742df820900db024c0f440358012204c3614013801213f432c864f102e05bc2a6815b0cae18542c085af135200d403686cd0dde060406585bf077e004a036ca53124e16c201ac00909fa193c40b816f0cb215340ad86570c2a26a42d7806d0d9a1de40c082c30b7e101c12e8a4d015a0d843dd813f006a1cac1a38a2080db002427e864f102e05bc32c854d02b6195c30a89a90b6201b406c80e10d86080435d81c103061af416181a903c5060e0d985390305070600484fd0b62036432c854d02b6193c40b816f0cae18544d4806d01c2080435d86c3058616bc13e867f0306070435e41838a7e060c101c2650b7d080627e86590b5e09a429f89110cfe09f20f4c4e504ee09e446880250a6e14d42b385c305da0c0c4fd80fc8127139413b82790126234417485370aa2159c030896d1471078e49d87bb027e2cb456540359136228c3b88603127621bc158865d0c6a12e401a8686838322740d4c60307d60f8c0948acb0c9612c4112892482df0b5c169878d11a21b120adc0470d3a0d7433c410581da2962020c0cf0a960102007c00f02b50026004810482b711d4152820282a711c421940db8ab614fc52188dc8027101c52680ad11ba157c045857b0aaa04e40a8815301b60ce41188076801300243b0815b002600240d4412b854a284c095885f0c81056e009800900e10566062828e82631d4c4e38750825703bc484411d819e0562085c29f016707841434041819e270a009c01300120474020873901ce2312032c1e30381010608e80090ec201943708af7008101960048013023a04ac28b815b00ca190405988c480cb0a9403280eb02de04c4275810a830f076c0e6864082b7056c462411d80121d8400981e900121dac347801314a60474370871f05961d54301815b0c82076c075807f03261f4c0b5890f030e025c0fbc26f049d07a639c875501cf0a7c15e8343159227cc073864083a31b840e882c9104a075e0e781df0c81074637082c9050d04763b5875d0eae1a3452984fd0dc2196440c85af0eaa0b0c08e8767038a09f4141827704f2038429b8ac50ab507060e88640802700240098764832b079419740138012004c38040fb86f20df407d406d819e1e5a009c01300da00243b08043032906c60d282b0832b00240ca81a98eda0d640204195832a1ce41518755057a2b24158828701ce03bc0d1c1a50c8106561e5875d0eae1a340be80df02c61864201826b06de216c4c685a8831b0b24165871c82b70b0c4374129827a26cc00b40678586253c1f183eb00fe07a40c98010802701b400487610dc2004c004804387ea01062758762805b190407582c30d1e0ac43dd8225044204ec3e989348027004c004802d0ece1d540ad875505860104033873880831d54161846104d61d743ab868d037e01041dc83c707761494246882d0c8a18ec321859b10ce1854480895f15cd01060df875505861184135886f0eba1d5c34680410c3218442d7859b0252205c43388f112021c7c062838300aa180c1c3864105be01fc02182b102db0b0c112824b0fa61492020c1bf0eaa09ac3ae87570d1a100402081830e3e14fc094858f02da18842ca817188c2127c5408ae480cf03b415182888083180c1658401008205cc32080e5027a0ad40b282250fa5010603f80eb059610041ff8a2902e60d843ad816b00ce1f4c09a84b103262a640208509063500b60048755005a056e0ad873901da0a8c536415b8eda0f24286875d0eae1a3428e88490cca060c2f5859e82b30df4483402d8eaa04340ad82c30e7200b43b1818d06f21d54161886f08461d743ab868d02e2183c30c86110be6205c4598389019e038405c85670a6e065c0d7864102521c7c0ac894e82e30de429e84011452060c56089f50b9e171c0b885f50ce227ec4b082fa82e3205c1bb8484805b1d54161815b0e721d743ab868d005a1c7c27f85590252186429e8171031b0ee4441817b827e1eea0b8c75d0eae1a34200818313ea2584277876882db201c2428ab51051057e0768ac282b703b415182c9051e209401c402d896a0b2c301802d0a4a19040acc7d303d201fc0c9411b870a26ec215406d80da00240a2876b0ec2294c39c89cb0eda046c3aa411f851a039c077864082370af444e892d024d01e60e0807881370794316406d80121dac34687570eba1c043b086e109fa193432c864f0cae166c433861501360fd41ac876d0eaa0b0c03680ed051a06ac43787bb056200e409b81a50ece1574320846501fe07940ac871e80db0b0c437806c8137002403880090ec61d84380876b09fa195c30a864f10ce19642cd85a50c9a1b843ae87570d1a1d54161802d00da03b408d828d0f760ac43b381ab026e086c0d284650aba190400e81e50e3e097c24b820f023e10b411c82e70136280208fc48d09521494192884d07722b04053840680db00243aa82c30ec21c043b584fd0cb21a3c3ae87570d1a004c1548739023e057c3b381bf02521c7c45a864100ce03ac0b7813500da025c11082af02b622720afc7550586047208dc0ed005a00e4146402d81ca046a009c10500121c04004812b001201c4009802c824f0fb42998168805b00243b5868d0eae1d743b086e109fa05f452983cb0c9e195c39c861510820fd43b1839f0eb611bc1b5853f03621d9c2a3871f058e))))) (q (q (q (ReplayFast.packedGroup 6 0x231453282b100ea05140d080bf09da03cc38f81e5006e277c143808d0a0a148a046c92d117e0fb4046834b04a906860f48ac9051a1c7c12585050a4101d61588a6500ea02fc276871f116a274204ac15d012901d60f48075051905b636d86fd0c0603a40788616824f0b4c012826b142a0b8403040758e3e05b43704063836a06040ff8233024e06841e5807500c6258a03ac3c707960ee40c084fd0cb2195c2a685a50c2a25fc0f9826504be022c2aa80750232080c16b87550dc60abc3814075818a035c03a82d70eaa1c0c149828885af0ac4292821b091a08f2157c2930553264c1444203803e28020d0c127036a07fc0d0876b12c62994140871904be080a140c293159202fc567420394ca04dc0c0820300c609a6168882302a1080e069806380c61be20d0c1810466080c0c084fd0cae1854200852b07ea101c4bf864f102e2a544d386590a9a193431186550a7e156c2b4858f01fa237c08b80d7145e07cc12f854f060e1e7c1828309070e087421081a083e706042df41a1887e13940f981a0824f0d6c0da8181046607fc04389630e6a24e4532889d07661f1c093425b8526222a043c18109fa195c30a897f03021d14127406d810e01b2119c6b1130a231c27e41ff846606d4009874b03021d440ff85bf0e760b04133871c83ff004c3a581b50ea207fc12bc7430d1209461ad824f830213f432c86570c2a193c40b854d0802101c54a886507ea0dbc29f856901fa045c08980210a9d090e1f183b68467004c10841ff802607fc108c4ed0e7107fe0da80130e9606043a884fd0cb2206410986df031a0842034c7390e760a4403482b104b607fa0c6cb4f0319084e27e864f102e19642a681810e861a2406983cb02ea2b840898a9514e50846009874b036a06043a884fd0cae18541f986550c0208143a1873d0d1208441dc8aa70a6611ac293848d1059084627e86570c2a060420083f50e9213cc39c4207818a0e241bc820189e61b3a0dac009002606cc0da41e9852e0a220dac0090d7e14cc36182bd14ca148429181690766122456540a589661492009c013014900761e089b08027004c00e80928327056c0d781bd030e227c33588190b5e26bc4a8418781b21284248817b0b6e26bc4a8884d10220f04332893082f7201c453827f0782265a0adc50d01b223042d4881102fe199449889ab142e28b200ec013003a078c50f80a989da1db200ec01d014b004c2768760803b0074049801280cf03642be8807090a05343c588c107720f0c1e9802909be138c13b82790a4a14e42468066812713b43b2408f8f162a4c460408989620894128406d87c62a3a00ec01300120804462801d05820b0c0c080d900da16dc2b78611011e17f40ad88df12fe14fc36e8569012501b606c84850796025200ec20103020364004801d0cee19c433a88190b5e153440b85f90c2a056c46f811902de205c0c080d9090a0b443c583c704d601b200ec0130402060446280d90012007404485b70ade1844047815b11be25fc29f85690126025627686e081272bdc1e580a4811303644038817090a1e2c460816f12ba0ee41e583c709be138c27285250cfa1bac15888d1091a086c018867f00cf06d42ed401d802608040c088c501b221bc04485b70ade184431d894d011e17f408c897f04ba09ac103860309da1904380801d00ce01fc0c3854f0ece09541b48a0508be123404a40898402060406c8009100e205c24280890f1623040b783c70bfa07142da85b90be615c40ad88df03d20462044c013011213b4346408980260804462886f0012205c0b780d9015202241038603123e13b4320801d00fe024c0d5819302f62382049c81712ba201c049828107720f1c26f84e30cfe149415885db091a086c0dac4c30b0d02a6462886f01b2205c4ae82070c0608442768641003a019c3b381b50eba205c29f855b0b3a267410f853901520f1c54a4211902e2574403809305020ee41e384df09c6149450a82b112d2123410d85871099081e276871e8403004c0f1c0090365072627586ce83830f2c0a8857d0b6e235a0d9c4ed0d8106a60db82670a7e19fc41485ad0b4608d456d8a00815327d44268a150832161a049c8071515004e004801301261b343eb869d0f1a1ee43ee87df030213f42df8abf0cb2193c32b825d0b5e153440f86150ef2227c054848d046606ac39582bf04a21a1c110889b0ee1024e009800901261b443e087950d4a1fbc3f8818381b2202420a890509fa139413b827907820f4432c864f0b5e205c40f828311a2227c01884250cfe14d42ed85890a1e28340e440938196287c06c87a50d6a1ff427e8093078e16c2065c6d7138e1b62009c0130fba1fbc4b180cb07720f2c5af86f88197002400986d70fde1f7406c81810d6212142db856f0c220b4446f8401149a0fd42b480a581fa00d613c811c8027002400986d10f821e5435287d701b213f432c864f0b5e153440b877d10120a0c2d884e511a200c433f881311f216fc08c80a50a7d004e00484fd0cb2193c32b85af0a9a205c30a815b02de004c1dc80350d9a1ee40c085bf0ef202a45af86ef01a2202408c82770047029401189508153060413e8283144209dc13c80d50a7e14dc05280a90ace25b408b40358012294c1e38093006a1ae2049c4fd0cae185432788170cb215342d7864d0be6) (ReplayFast.packedGroup 6 0x10e4e58194807305fc2ad401d801200dc36880130e961df400e82bd05720aec3f8872f0de623e42868042803b00e40d58013006e1d2c3b280090da213b43f784fd0cb2193c40c854d102e207c031872f003a06e40d6828d113a03141dc8973152a1a7a031c009006e004c3a587650efa13b43f786d1007201a44e580630fe101a60d586f30c0626b41464039806e1d9401c82408087097c1ea89ce807300dc01c87f10efa002436880130e96272c27e86f30cb2193c40c881f0086007430189ad158500763f8872f122a26bc28783d10039010e004803700721fc436884fd0c9e207c43388170cb2153428682050f2a1a943e086c70fd6010c4b988db05ce14741e0884d083212542144043801200dc01c87f10da213f432787eb040a1b1c4db88670f2a1a943e080c900860f441e0811a808700dc01c89150fe100de0098009008601c401b87530d7e0604043875109fa19642c080690e760b0416185bf0e3a1b7c11880d310f901a601b801300e21d4c03480090d7e021c12b875081af0acc49c868b027e0f5c3e7879280d3004c03880370ea6002435f80870ea213f432c88190302084c36f818d040a0ab42a6804300d203d406b4087802600dc10840758b8a25ea026c6fb042a0a3c1a181c10df500de03880430356004c0048075022e00dc36189630f0a1d540c084fd052619643818819010e0314069828d031a1b8a01bc009008601c403a811702ba06041198037011a0af40ba82930eba1dac026824e82eb060411987190e160942049c13f12cd02363b682930e3500de0218071001201d40ae81ab02ea0af414680c5010e0d6c0d582bd051a03145328137030200dc39a825f04d22cf437c4037857a0a3453280bf040a227445a80930c9200dc046417583561ff404380c501a61bec15d828c810f060427e86590a9a021c08c415d8356002436c86c10dae0af427e828d0c9e205c1ad8206822f06ac08b815d0d86258c38187850eaa060427e825b0cb20a2c14387211032160406282c905a21b8c118887c82bb10ec38d89dd0369045e0d581170d86258c3c2818109fa196444488190ba1045e0d5843b0ffa1db427988fd09e20d3c3fd40d7822e021e10485be80eb06ac462808705420a5c3b68701057a299414680750dc20f2c0ba407583560af41468a65028a04fc0ae80751106035a0bac70104d6031409b86c1030209a437040d783761d9a043c1ab050e0af40544071802601c41e48087122a1d42043c013042201c606b808700e2010a07ec28d02da0a4c38f86e10c06174c4e8407182ea0f2428b891500e21f3414980fd0e3105d615082970eba1c0407ec18107920d64498866b0cca20642a685eb135e253454a8209008e045a06bc3c9001203f40438009052e1b02043c04301ae021a098c73501261be206bc1ab01ad021e04383c9001203f648a86d6810f010c0d5808701af06041e4850d02620a2c4bf8a33080e03141fa887b115616dc2b7837d129a237c0568046810f00241ac81c8808700e404380430151018615c81e7050d011e0238a728087078c04383c90a1a004c1088181008604c42038061015a07a2030ca3307ea0f240c0840712fe14340ba851d0cd6199440c854d0b4a17ac4a68985134e2a5412f853f0ab6154c2b480fd11be045c06980d7145e01841b1879f0406126410e823c82eb28cc1fa84f712c605d40f989dd09d61c420baca3307ea05d40f9c4eb0e5905d613584f712c60ae414381e702ea032e276876680870f240658297008628ca0f4c51d104225320f1c1e3010d04c61e480cb8a1a273430840938c061e3a043c009002600e40988093010e08bc06581b5079224c433588190bf906d635b87fd0eda1e1427e82930c9a17cc27987e916a20fd407a891b112e0aec47e8a69007a0a22043c1b5030208cc04381e90e6a258c55d876a83d30f24286820509fa19343368969049d021e39b80870eda1e140ec83cb05260ae437d828f0c0603a40e0c0f10ca506d636c86d70d7a1b0436189cb03b20a4c15c86b903430a3c301873e8127002401c80930195067e02e846f041d024e0c0823301261c6c38c870b0792093a043c1810466021c3fe409381260f24498866b103227f20bac3c90a1a126c2308519108a19a429586151465048627884f30fc9024e0c087450ff900e601c8093003502961f580a4803700e40ff8b5300721fbc0da84fd0cb220640ff801b02ee1df4031872f169e1c4c532876505262b2414380bf0241018e3f784fd0cb21534069864f102e1a943e0889d07722a5449180630e26096c3b2406382ee044c0ba8a72803700e40da81ff00c61d9437987ef09fa193c43388170cb2166c2d2854d0c9a1a943e081950e26097c3be8a65027a0ac410d801b12e608dc11a848d0682149450083b900560e3a00dc7130d4a1e543e080c501ae032414681a5003607ac3f586c714aa083c1c180590d3e233420d819f095223620cac293068626b4144409587b623ca031c0390e5e07fc3be86f30d4e180c44e891f135a0f8c14687890252065201cc1ff007206d416482bd0dc6034c3aa8ae10ac900e603181b5030207fc0d088c514ca04dc01c80d3038100e61588a65007202fc04a84ed13a2148c0d28505050d00e60f48ac9051a1b84150826710de1c0401c8767093e118443c84e90ed1068603181ff0012)) (q (ReplayFast.packedGroup 6 0x13a4009852f04aa09ec135807915662a7437b4079802614bc12a8079019609ac0df85d7153a123454c86dc80f309ac0db8175153a1bd2027c0870026000c08688c50a5e095412c85230a4205a41ef827d042209cc258801700220ac40798adc8007021c009852f00b60e8c274800308e613b436082a30e7205b422a87688007021c009805b09d20bfc4628aa10a5e095414280cb009e000c36e86f7153209ac24685d6800706fc06f82830b5a180440d854904d6240450885a9130601140bc8a4b0aa6163c02f800300f2105c0fa404f84be05c402786f682e306dc06f82830b5a20442a4881b0c0216e412f81b7041601244c182610b1e05c2142c52f04b2148c290816907be09f4108827309622b2c15182b1049610ea13ec22f04e7122425d4259857a0b043a68aa70e3a118402784e90e9d016e1398013010e096402d852f04fa231412a80b10ae6177436e427d8b3215cc268867b07d2255212cc25904e713b43ad425980b6021c009825909da15cc37082c909790966297810d0a2e15cc36f83e9113220e212bc41b06c906ce3a488ed05ee048a061c2c70e3d016e00980870186016c27481b3074e13b43ad846d02db004c297875d0d1a1d5c3b484c5118a095437080b10e3e06dc135801302c6037c32286770b52134c26b817302f212941b089f5106a104a02dc4ed0eb62a7c29784ed07f61d7434687570ece06fc171805b0c42231451e8787091a2a6438f405b84d620642cd816303c6016c48040c38026021c276816d0d820e9c297873905462314285843b057a030a0b6c4ed0026021c36084e902d9084638e8a990a4605a4258821084ab0fa444c421187be1e4a0b6c47d11020a8c39c401b8db61bf4162823d02da084400d42518e3e093e1628a75049d015e2cd825f00ae20642a6859b135e26842ad89d71461093e37082bb0e3e180c10381e5050a1904108c21114f6020c09442158dee085439942419342267a11ec6fd02da240a118c49b04d6143428d866b10320b444d786650c3a17ac2cd8461119a15d41188777041908c602281111302061a10fc60302d6059403f813d0c7d07fe37a83490e61021e27480868393201c40f827d142e265a043c087015103a653a893e810f072400983fb010e1a04382870b0e2e03a437f823102b71314286815b04da14fc11e81ff0d2e09b42ad859d04ce266c2ec865f0cd6107424385af043e09dc3c5423d81b20f0411e85ee82b7056c0ffc3d11209056e06c815b02fe0b442db86e703fd056e0ad84c50a1a14fc2a185e5047a21342488a1713aa199c229860106e2135211ec0d90782147433586650b5e17ac3c588a1046700c433f42318d760a7438040e9852e1c02051c2d10b5216dc0de817a810f07240748087053a028c35687c90f3a1d3c36a819384d6064a051c1c901d2021c14e80a31189087622a826b041e061e02c805d11d1028e286826b08aa080c0c380a2840725a44218982830f09ac22a84c503e6061c169873d02b216f431241f38096011402484450419061e1358455098a27540c3826b08aa13144ea850d03e61044101893b057e1284248868b043a16dc40f851d0782213404c83d6843b131422a841104d62754286820303e61284248801305a226bc0b9884d075a0f041bd879307ce020c56c816a840709ac38e87230d0a1c9c0c340a384d6115426289d50942124428686bf0cf21b1436480a30b6e16ec40f86010a3a135c1e0884d0bb602ac05382030b2d03a6151829701d21da210ac603138a240c0f2821390de18c2108c3e107ce04a2104c6f70c06271456140e98a1a115426286c1082207a4074871e840f1b842e989d1120503a6370826b0b0a23143b38603158603a44e841c989da1db4276870109da0724043c76904d61154262868d0eba1d5c39c89d5030e1d743468757039e1b84262845504d6143400986c1074e063c05185b50b6e16ec336881f0c022584043851c814709ac4ea84a10922073c00983fb05a2078c05580a309ae191431d86390b36176c1078203837a244406781fe83931da41358455098a104438f858503921d9a0ffc81f142e05ea0f9c50d03d209ac36f867d0dd61b944ea818782b606f40d7818683d320dc410882e83c709ac2c182d083bf0f9c0b541cf8a1a058c335882e83930184462418d8a1a0632082c50d14e220bc38f81050dc1070642f801a80a711e403780531511042e1d381e108ea05843ac843100a601bc427825902160c6412681b986ea09ca0dac1b1093e238c31d41b184ce27c20d6c4530ff103960728b46832b07940e98648825f0e940c5812f026a040c494418d87aa27244174051874a01bc23b805080870af421d885f008505d6227804e820b0764082415d84d6045a0acc2d505b210fa08dc1ab02b1045e17b84c508a626e426b84d3087e0cdc1b6841d10990326270845705ee14ac27c84370c99021e26b83ef07721032038c06503ba02fc07282cd056501a60d88b1680c71b0c36c8ac9057a299401e82b1017e0694325404f8376127c43c404383c2013a01bc2bd0b99007636182b90d79006e00d81d9039e077c305401b8dfa07940e98616802700dc00486d100261d2c00d877d0eca0af415d87f10de614341ea80d30a3a19942f589230bd1006e01b801d0e26004c3a5877d0eca13b414987ef00861fc400d81ab0875) (q (ReplayFast.packedGroup 6 0x1c2c38c8183009e1c0c00187190e161c1434080130d76028c13386fd015211a438480cb0db6063c15f893b14ea20c41b989668153143427d880f0c9e1a5c40f83c11261028e02786bb0e06000c38c8013014611a438483a5015205cc28684fd122a193432783b90cda207c207889f07de132429640cb8006272c38c40a9800616fc38c40a380061c6428684fb101e196432784a31032207c37e82d1105e24c40b986db07720afc301893b14ea259c041812502d501e6286801307f613142288078813b038c26b404f8a1a000c135804f01b2027448b846b155a105432c864f040612442508905135e153440b83c10f8902763d086b10f9a064a027c26b0a1a004c1fd804f122e11ac55686590c9e195410184910942128c40c859b103e1804168882f1262042c1e0820d0092038c2c184d701321314120858d0bb21a54372872307ae1dba027c26b0a1a000c00983fb0f421ac43e68963039e1be40278583013a02640518735036e21da051c6b307ad016e0418a8702d5013e135850d05a216dc40f8a17126226ac05183c101c2033c2ed89110391003e07483e711a50016002800f00b5001600180050e321bfc4e584fd0c9e207c53886fd01521434001871911761c52002c0050a1a003c13580cb009e245c23586590c9e080c40c854d102e207c28689ab14e207a408687451262285c4d7817307720f043e289c113161e6406282bf1586087a065c0cb122e19643278819103e14344d589af1176245450b8ab08197000c00983fb0fea1f3411840058006001438c86ff0d761c0c38082951432272c36d40058a1a003c009826b0196013c48b846b0cb2193c10188190b36207c002410f842a1e02002c42307f60012038c071043d001628689ab14e220bc13582d11262285c1e0810b041a083c4d081f50b1a162c2ec80050395042e0228b6c8197003c027846b00c31434407849b03321d9a027c0030ff213c43b5400f8006004c1fd800f009e018438d86b50f4a1f443fe845504d628dc26286590caa2064300803989ae134c19b80c30a2614542ec803905a1030e262845504d628dc32a860109a6135c19b864f102e19642cd88190c9a19b44b08187134226bc41b8ad506ad018600184c500c21c6437f84511396104437e80a98e06079c11e4061898a1434001845504d607cc0f484110406018448b864d0cb2193c32a86231032207c30081591356134c24889af145a24c2030c7510e6a258c0988ac2809f003c00185310026013c38d86b50f4a1f443fe86d90ea611541358a37098a1db432686590caa0a5433688190c02135c269878506c20cdc0308a190e6e1bec5a7849302f205cc4fa884d12c20fdc1f787e9073a104a027c00f009e1c04262850d0006004c22a87390ed6104427d871f0c9e207c41787550dc2093c030404f898a000c02787190dfe1aec228829508221bf40308702809f1314286800300260fec22a826b03e61044101804f00f313ec32c864f0caa206440f8601105e135c07182d080e30f9c3c9404f8ea21b5c39a829500c2258a007c00f009e10e4550800300260fec38d86b50f4a1f443fe87f704d613ec262864d0cb2193c32a86230cda166c40b89b70c02251c26b84d303de0cdc0388515133a0872038c33712c20874212899d06f60ebc1c3404f88722a842868003009e1fd438a880f122a1d1424884a1078205fc354400f801e1db421c8aa1009e1d9a007c4391542000c23d8013001e1c6c3fe87f70db21d4c13584fb098a0a540ba864d0c9e1954311881710ce18044a384d703da1e141b0803700e225943f4407191d60bd41bc88ed0f6e0e9418882df10ea046c1c5400f8006003a027c4c514de09ac043400f8a1a10e455084c5001e10440278071101e272c24d81fe80e31c6457187f4809f1b5c45d86d2801f1d4445d874c800701e40098003009e11d4007852f111e02a427680710d82036427587630e3e099c46282550dc205dc54e82d1035616dc45c843280e30a94440400f8186000c0b6800f0026000c02780a904f610e427582fd09da11d427587550d821d6c1d3889500de23ec18c82ef081604cc09a86a300e202f415b8217034e1902007c00f018702a400983fb09da1db43ae868d0eae056a007c2ff0872000c0278475098a114c276876d0d82104438f81dd001e0bc2054c003009e004c05484ed0e720a840618160815313ac0098003009e13b4054876306f213b43aa876d0e72143415081e114d623f437040a989da1b040858738809f032c03c80a9009e004c276852f118a004c55c871f15320b0425884b915ea148a027c04f00f1014e3a784f10e71013e054805309d6000c00984ed009e1ce4150875b018711e442b404f89da000c027844d01860a844f281d0809f1d2426282a1009e222c39640c385ee0de417181b311da0c2c08789e280a7004c00180a909da030c36087390eb60e9c15280528187000c27686c10e721314095804f018502a605480ca833313c43f941718cfe25444d289fe82db0a9414d86c0815302a40018079040a021e22484c50936143444f8a1d0b0a23d432f826d06a6188c4a380490332292203cc4e909da1da202dc7fb09e21db2027c4530369000e00184ed0e01000e00980870a5e016c001810d009e11cc27682a70a5e299c291852102d20f7c25688e0809f2314043804f0006) (ReplayFast.packedGroup 6 0x9fa040c6b10f9a14fc06f84c512c61e8416882670e6a0b0415982b1026e086c05d85f1009a020205dc5af0b02237413f814d005219fa040c0df0f9a1ac43d0833b07120ee41e1894f109a1fd420e80db091e121c2d3400180061b5c4b1876b001e1d443e686b10f421acc00983fb00021be41f487bb031e0b0c09e813b027e0ac410d8081012e026429f81e30b6e201c4a280c501c2243c0d487348103089c1148a870c92020416e4069867a0552003c3b9000d000600186d712c61dac007875101be00042db8807090a0a0c1dc81b7115a001e59b87348003000c35887cd0dae258c3b5800f0ea21e840b186450be2037c13583f104c20b442d3856902f2013403480f901f6001c0008279023a0cec32383c3109a285420c848312d611b4269404d89ba0132034c0030d621f3413589630ed6003c3a882d102f21e840b180df10d6000c3e686b10116178432285fb0be209ac1bc8919072e0cec1c5852b00d21e8c236830109ad01a6322862b04d6000c3e686b10f42004c1fd845502ba26f2007c783052a2b440348286800b003c01b800500061ff43e887a50d6a0212046c48d09a5021606c84fd0c9e205c32c85af103202144044005801e00143a9404d867627d2002c005001e013401b405b82ee034c089404d80061ff427e86550c02193433686230be61f4435a82050f0a1db404684f10ff613142288aa500b614b41fb809d0df60aec4ee873703621fdc0f0804c813b0de427e864f102e19642a6864d0c4605dc06988631192046419d80f707260094438843e806f001400786d900061ff43e887a50d6a081400987850eda13cc14c87e909e213f43fd864d0caa11442f986230cda180401b8753010f014402dc4c509b614a422087cb1505014627e86550c02193c40b86590b5e19343118451098a0de400983fb00a6038406780df009e09b429f867f0a72107c273404f813a16aa01bc29909e21fec26284f305fa1fa43e887a50d6a081401882670362045c26b87f70f6e0d844198050806300dc065400f801e1434027805b021a0364404890509fa13941e8864d0cb2193c33685af0a9a205c40f89691182255c0b7838b142e00c40bd405b809e003c00280870176227c538805b091a126c38f87690ece077423884308177151402740b382021902043c54500b624c41e0889f142e14344d5801307f613f432685f30cda25a405483250bb2021c2b685c90c0e11a426480bb05f614b448c83f8815313c43ce40878a1a151402d84fd0c9a19b44b485f300e219543008659103224c41e08a1713560c944cd884d0ada0b4405580bb09ae14ac459812080f313c436a405b92620f0450b850d1356004c1fd84c508a213ec32685f30c4619b40ac896912c2176430383f907222ca44cd8078809f003c00280030a62004c1fd87a10d621f3402786d702b61fe402d889f155211c43df405b8f9a1ac43d0866b0cca20642d785eb0f16230402d80311161016e13b8170809f258c001876b0d621e841028013053213cc27887e70ff2021c3fa804f0e6a088c0ee80a900b602cc22384530f6a01bc10c8431049a091202dc50d105e24c437c83b9031e0afc49d8a7500b60b72059c4c50cbe19ac33286230b5e17ac02940a9818a037c37c807f857e0072029c37904fe0a0c271827704f211040f889790715013e262850d04ce29c425184110cbe19ac33384530cda206430087b512c20b4426a83a507de05cc1b08412805f25c43e2401d8c061acc53a82b110de0884112864906be013c16e400f801e001400e89cb09fa193c40f8a71005e1d5439d86e30e420a4c0ec8a2a805f0014007801d09fa193c40f8a71139600bc228807f00a5028e278874e80ff01fc40087ff0e3e07e40f0820680ff2aec2788732805f0014007801d005e1cf4344850d09fa193c40f89ab0c9a19b44b48915142e02a41e085bf02fe2132027c07f03bd00be28684fd0c9e207c4d58a710c9a19b44b489cb040a24541e0802f03b20ae407e89dc805f13f4327881f142e1a143918799133605fc2df401d8a1a0814001875112c61dac149801d0df20aec27887f9010e02cc3fa401d82ee20bc335881905a2099c4ee8734801f00140018531001e00bc286801309fa193432c864f0be619b440c881f14e2028c48a889f077201c402784690992133c29682d107de05cc207801d0d860e943b9401d80c200741d284f11241007600e86be80e313cc5944061840a018414c80cb0dbe1c740c78a75044624ec07280708197070414340618d7e1ae435e829303b20682027c4fd0c9e207c538850d117624541e0804f0e761b8c3bf872105260784515404f8c9e207c50b850d135629c4326866d12d2018402740a38d821ce414f810480c309b44cd898b0d521e6439e815f0d89013e327881f14e21434326866d12d201e403084f10e9e0824399402f800a272c007c0030f421ac43e687510dae258c3b584f30fce0de400782b905761cd437c826714e2128c1ea866b1096169452583d50a1a0634455802f019a051c29c880b033608ea007c293050e217c57e4005800a013c00740958a26145404a400f8e36000c3fe846b09f619643c2800f0025025626e8094801f1ad43e887a502c6166c40c89910df61f4435a83fb0db22ddc0c787370c0624ec15f8b07001d013e00280030a62000c02786810e0a)))) (q (q (ReplayFast.packedGroup 6 0x21c378404f87f613c44c182d101c6135c26c84c5091a1bdc1f4852480630b0416186eb0dba1bdc13384c5009d002e35c82c310de29d444d80310d7a228c45a893b0c962b2c00581db0972025c13888ca80631b2413382d101c6135c2628078801f004c007803109e21b7c3a784fd07d20b0c26284510caa018453a8601036201243a64043800e0004002851700260fec02186c30d2213f437187030cb2195418988190b5e166c300873b08d601a4040408d87d20f941ef86dd12721c92024c94b0a49010e0008013000a001c04884fb0cb2166c02486550c0216bc40c804300d20232048c46b08ba1b6c38a83e90f760b0c052895b0125023628b83fb01021b6c1f487bb058604fc04682670dfa24ec48f8966811b1b6c161870b00bf017c168408184d6260c1688b7701c6042c26b84d913422404106820f098a130c0fa81bd0b1a14dc2e0831d095501a6067806384f209fa021c0070002001400983fb008613f432c8655103218040288aa70dbe1bfc16883e908d61d0c36f82c300bf038c33084d880a30c4c034404387f61afc36486b90d760af41f4826b08d6149427d848d0cb2195440c860105a2038c26c40078002001400386c10eaa010c073873909fa196432788190b5e205c52880df04fe13943aa868d0eae1d7429f80db019623743b3867f071a070c1dc8b370e3d010e34687570eba1d5436080130e0211ac02184fb0e72196440c80550e3e2d3c0bc805080ab0af41588a65116a047c11282bd0d1e079412586410cde14941f2801680a31d74346853f0eaa1d5c38080430e720af4158821b14ca04dc23584fb0c9e205c32c859b0b4a160440c864d0cda20f413586c100260fec168817300a21d8c1ce8053018a03740668147051a14e40d581a5134208d402a871f025a0794059405188d613ec32a86010c9e205c1bc805f0676018c1c440078002001c06f80810eea1dbc348804309fa19642d7827f09be13c4279878100a21dea040c001000e020427984fd0c9a19642f9881900e2294427884fd0c9a19b406f86590b5e09fc26f896904ee193c40b8623040a14fc2c781f1011a114405487e50196218a046c0df04fe138c04680cb10c622143f2408d85aa110c054408181be001427e864d0cb2193c33688190b5e166c40b827f09be25a40248a510101012602280490d0209ac235820c8103037c2d7827f04f209dc27282830a7e020438286ab01b6032c0e18715071a039437e408181be058c0db81bf05a60c7419083230e461aa4072838c808711ac0b18804800f0004002801307f6001c02187750e761dbc348825b09e613c4390877b0f02099c27e84510b56193432a81790c4618040404043801e0a6427984f100621d243a784fd0cb2206452884fd0caa1804326862308a21d0c344873d00260fec04082cf0085020604585e1098a045c26984d7066e0dc2021c6890e86156c2ab853f0ad213f432788170cb2160440c893d00260b44133871d0582228c15981370056031405c812f01921d02015c37910c60cec0a6802b00ed00c614c84f1040a145c15e8043087627cc1a1803110be18b40d58631093e187a007c6bf0526003a003c001000a001c381873b04d611ac27d86591032038423584fb0caa180432788170cb22064361829509e61dec13586910ede1dd429f808100be0b42040c3790d221dbc3ba88af067602041e18721109a0b1c446888904ea217c0ea809a80bf15a42a984fb0cb2166c32685f300bd001e0a28001000a001c03486ff154e11ac27d8659103203840a2800700d21d0c344853f0ad2154c0a280690dfe11ac27d86550c02193c40b86590b36206432685f30d121cf4168808d0e3a0b042b0805f06f21d0c344873d115e0cec1dc83c3129e213413a874c811b15a42a9846b09f61954300864f102e19642cd864d0be61d0c344873d0ac2020402fc0dd019a052405c853910b224644d0830300bd02061bc88af06760f0c50a884d0926134a034c2bd14ca0a5456882b110be24f421d80ef034a0cb40a1809102061a0c401406387720f0c2928a15011900762af8609009a25dc296801d142a0f4c4c0814f06821362003c6bb08d613ec32a86010cb22064326862304d60b440bc800700f1014e2af8609009a25dc296801d142a0f4c034838e803b0dec1e183b0801f145c031843a800f1b2433c808b0bc209ac362801307f6131426984d7066e0dc40ae82008003001400180130dae258c3b5800f0ea2000438c84f10ff2001c37c83e90f760b0c09f801d0e6a2ae43fa8a570a49007600e8223150d001e001871912c61dac14c84f10ff2131427982fd0fce001400787510d621e843598013028a037c00385b50b6e188c4038817050606ac0298447035a1ed41d2806f0102085c18c821903f606e2003c00312c61dac007875109e21fe427987e714a2001a070c17905a1020603782990582228c159818b025e293c05f8143012e22f41da8650800f000c35887cd0a7e037c1bc87a101020b3c00384df13ea0f4c48340078d621f342ad857701be0de44b187a101c2179c2f8866d0b5e16044b088dd01b609fc1fb87f504f219fc09c80290386001c0aa40e587722cda070c0df0f9a1ac43d0833b07120e2c1dc83c30296213420e80cb0b4e16b432385a30cfe03841748735166e1fd2070c493038608fa065c8dd0466) (q (ReplayFast.packedGroup 6 0x34c00d85b7100e09fc13b84e309be01a4460857d1032000c3e687a10d6205dc00280350e6a0b0415882b3043604dc0a6815100520ee41e983c30a82253c19287f50986123c2ff403580d2034c0bb808f0af214fc039814d02ae0f0c09c401d80061d4200dc00102ee0b4400186b10f9a000400787510f4205dc00282670e6a0b0415981370562086c033856f04da14fc00080d302ee02ec33b85f10a8618342ad85570aa6099c00983fb009a0464089801b12ee011c296803500820f0c093401b81a60de4431833b009e009403b857e801f001400d801d001e1d54371829305920aa2007c01b001e1c0a00ec01b007e000427e86591032003c00281770e06007412d8754803b235c390401b803a006c00282bd007e000427e864f10ce205c32c854d0026003c53282b1007a13c4347875d0dc21d5c1f48a7510de04ec330888303ae1d9c3ff828d018a27442138055032e089c174809709de02644eb876280ab232408a8427152205fc1934053852607f200ec001007e13f432c854d00b603d40bb8819000a299409b8053003e1d7400e8005000200fc27e86590a9a016c07a8053003e1d7453281370c9e205c0698177130a16044ec826d04ce156c2ab802a80a7006c007803d89e21c0200ec04305a1006e002803f000213f432a86010026003c086801d057a13dc532801b007a13cc02b86e1020e017c1f4826700ba149201eca65021213d400fc2bd056229941498055050e0a241a1893d007a02fc197401b857a13dc36d809107d229d4292801b091a099c485401d803e0e44000803f09fa19642a6864f102e034c4ba81770232261432a86010b021934336801307f620f40028a65026e13cc3ae88010ed2131402184d7014e0072021c00109fa193c40b80d312ea19642a68177130a1604326866d00260fec41e826d00a5007e000803f09fa19642a6805b01ea05dc0698119130a001415e858114ca0ac409b804300c209b4133814d02a2007c1dc83d30a4a01dc244855500aa1d7404540618002276401f405d857a0ac4246848900aa200441d876880ab096c14985ed0521010e01f800109fa193c40b80d312ea19642a68177130a001415e864d0cda13dc007870b0e221c5c49184c508a20ee41e18525013a12344b0890b04da013201fc03f09da0014007871912c6010c532400f800a00040868205001e015427b82ab00af1d5453282bd08762b24158803d017e068a02ac00f007f000c3b54039886a00fc146400f89e20004002800f12c61a443c084fd00721964164881913cd003e279800e8067127c11b400f800a0af41588a65026e004c276800104d601540078423006611ac27e864d0cb2193c32a85f30a9a166c40b86011652260c01c812106f2015c06280d3051a1bdc0d281eb0425015e4b9838b067601d429f403988d609ac00084fd0caa18044c186590b361534326862300260fec0028517098a056426984d701860cdc03089f5035620544b94033800a000413587f9098a115401786f902ee00cc0698525077209a2019c26b091a134c4a48644805f0fa453a80a512b60b72007c055040a001415e82b100020bf410d801307f613b41358aa108f600cc3fc87c902421fcc27e864d0cb2193c32a85f30a9a169440b88670c0209d400780c501a60a3408781ab093e295411c80ff09b202842e5400f86f225cc19d802f001e0e52019c00500260fec276800104d6145c26281f3006613f432686590caa188c40c860102b2260c01c4033857a0ac453287f50f6a05d439a88b5048e24e40198903032a092c0a0852507ca0b72019c0bf0c9200fc019831508120c5a02ac205000a0af400084ed04d60bfc23f8055112201740d5879b0d62015c3fc405d94fe0a3202bc00108da09ac02e830f0f421f9c39a805705c901560008005057a13b413580550ff21fcc27e879b037619644ed821480ab0004236826b00ba0c3c00983fb09da001428b84c503e6019427e879b0c9a196432781ab0c46153440b828d02b223540628055018501963f387f511da0bdc171812280c30d4c10e405f84a21b82025c25b009501161a9804480ab143404a404f85a6032a025c2cb01ad0116022818680870af4140404184f20102018c2cb123d00b61608088804f0a5442f400f80961e8a005c2bf0251001e15e80268003001400983fb0002001c00586c10eaa1d7434686e107d2063c161886f001e1c0427e86590caa206430080310e3e099c01682d108d21ffc40085830eb6019405281530132220c177806c806321bc45a8aeb0c8100b6133805e801f11ac27d86591032166c37082c310de1a343ae86c107f6003c39c8b770e3e22d4016400f858629d40c783e900aa03b4292888302d612241a6400b800e000400280430016003c2288698801f1b0c37183130e7613f4326866d0c4617cc36182990d221dbc3ba820509e213cc3c080870ef5002e021800700020014009800b08a2117403c829909e613c417e89210dee0e9403782c310de20fa005c4fb0c9a17cc03884fb0caa180432c88190c9a188c007820500260fec005829909e624f42788031009e0974133808d00c221bc0358727010101ae0c78223129e0f5c035890f00fa02d40758b0506ea18c431688ed0b65020613384fb0c9a19b431185f314be296c391808680c313ec326866d0c4617cc37286eb0dee) (ReplayFast.packedGroup 6 0x1b60d7827711850046050808514ea0042020c06d008100be01780408013002402040338066010200dc01b0081005e117801680df01bc02040bd845e2972038c071008102ee473804080ab015402040af845e02ba05cc1f7008101360268040806300c402040b5966e0102058c0b1008102ce1a88040805b00b402040ab84b60102054cac3008101ee03d8040814f198c02040a392720102050c93b0081027e4658040813b0924020409b844a010204cc4b10081025e16580408107020c0204095896e0102049c4b9008102461608040811f076c020408d839a0102045c1d3008102260f28040810f09c40204085857e0102040c85d008101f6110804080f300743a34077800a114455684fb0942124432686590c9e19b440c881f00ba258449883af00f901d6235800480e70774020406d807a1d7a034c06d00d1013e29180a5150a1b2a025c4f300061f5201bc4fb0caa1804326866d098a099c26b85ab09a60cdc05584930102027a019c6030065008e300881b085a016c26c401d806e2974395801d0fbe128c002802b08a21a4a00ec023000a00ac228800f006e1cac3bc82bd009e2b24291861b095a26fc00e88ef0ddd008e002803714ba00ac228872b0f1a008c3ef80850b561b340bb804a804701dc01b8a5d000a00ac228800f0e561e343b08293052a1c3c36680230fbe148c0b48521095a007432e88ef00ea1bba011c98f004501a6039806880ef0af43bc407587c62562028c3cf1225013e15e8520803b01dc03a865c801f00143b087d908ba00dc395849f0d3a1e3452e801d0e1e014433286130c7a19cc26c84d30002009443f88ef116e06041b3852b0dde003c03c8400803b00dc52e87790fb21174395849f052613ec3278655103e180443f84d30fbe1314564843b003a02f442a402588ba13ec02886590c9e18f42cd8867093e06ec131820f085a136451d8025060e016a01bc779057200dc3ef8087125a148a01bc0370fb2001422e804e806f0ae434e878d005e1bbc04580890e1e00dc3b0408b8cb2193c40c881f00b9013e002804f1559022648b8004810f0ae43ef852102d212c432e4079863e0eb43ef83b9000a11ac0a28779010e000403c860509f60f7432c8181033901e612f800508d61a743ec81bb09f619642cd820f00f2016400040878586256c052865c80672c0c04340098c060afc4df8a75001200cc31a40878c0605940b5813d1641021614a876080c701dc03a80108047008c031406180460182025c02300950176011805c8103008c4fa407f8046058a03ec02307b101e6011855e8033008c29f40178dde1b344cc872a8023005c00c801100cd007e135879a801f265400740138026007a036c18900d901de1ef806c80eb0f940364073832201b201ec3e900d9008e00187b88017060427e86591032195c30a897f0a9a261400581810b7e099427e86570c2a25fc32c854d130a16bc01180d5007901c6138826f00d101be11284af04a5016e19982eb00b60dc2031c9170cb22064131846b0006018a013c0ef004d01b600187d680a704dc532401d80a60072035c4f1003901a6001877080cf000c31a4065904e071424f8940801f2854007402384fe09dc14181810232008c2df4063969e012e27d86550c02193c40f84a3142e203c28f84d90a220ff4025406182ee034427e88090b7e196413b85af0a9a0a0c011811880bf031c031405d942e0f14194884d1336038202dc5c50bc5015e0be82d080ab02fc4d9405188c22182018c2cb00621bb4290404f89361f62026c1dd0869012e19a83d88093071c51f401f856613cc084801e806f0764434403381e20302013c1eb0519002e29f89a50459002653d80830015000600483fb000a000400186cd0fb21de43b080130e8e009c39486ef05860ac410d80370e560714395845d09f619642d28a5d006500de44d88a3116a1dc4581890e804f000c00087610d9a1de400987470fb21e3434e87b9000a117427d8659103216bc52880da80270a5449e8313057a2b245328051004e0d0c077866f003e040c0a140098012004c3664001806e001400087df008f143445d4037806e1f62021c2bd0a490106001872a807f000c377403d946a288201aca211222031c4a2402f8c0626fc561402b8fb613c43b0401d80061f6a00dc603137d003e4fa852c800b000c0028760800f000c36640059286000e001800f0e76001c4b1400380060014003c00109fa19642a680d912ae0434327881702de16bc326866d0f1600740424005800e001400786df0e720b0c437801b00561c74301804b03b618fa015c003001e001400980070dbe0fa4161873914ea01243a6845d09fa195430081b1098a028a00dc003001e001400386df05861ce415982b1000213dc086801a805304ec0b34003800e00140078001021a004c00187510df2036416182b1056600bc10d87f5005200d40158735038a127c2d0828280570b0c53a886f0d660f5c301807f127209c40154035858629d4437825d04ce1cd4301807f127200ae32487c3157900a63b5801b855a061427884c0800f0004069801b09fa193c40b897502ee19642a689850c9a19b400380851012007626f8968800f003c3a18001003605dc27e86590a9a261432788170b02034c00285bf04da099c2ad80070aae0acc09b802b0085006e007801d0002))) (q (ReplayFast.packedGroup 5 0x1427b878d002e0b0c00e874712de013c00080310016001200bc005007e005c0008021082a015a00bc03f000a13dc3c6869d00c225bc03c40138fbe1de415e800d0e1e004c3b0400f802e02f40078747001a1c3c3ef80ab0ec1003e00780170042000400284f70fb21e3434e827b12de09b4011803f010200aa011c7df0ef2003438780210fb2001448686590b5e008c013825d004a024405d8a750cb900ae002890d0cb216bc00c805f00920a0a013c091000206ac046808f00ce18a401f813d056a01f404e806902cd009604880990a49008e13d8021000209743bc80270fbd003e00b8021000200143ec825d0ef21f7c0078079017a243432c85af00460094013c0630e5200b40408a1a804b005c3ef80bd0ef202442914023802e008400080790fb200143ef80bd0ef2024448686570c2a1e3434e818100c2101c202803f07720fbc03d85270126090c32e402184ba003438787df0ef2001427b80bd003f02c405a8073005a25bc0314017802e006e00284510055005e00284fb0caa180426b84c50055005604882b0801b1f7c3bc800500ea00343ec84fb0caa180400a82bd04d6007c012801709b2135c24684bf0a4a018c04d848a802f1f7c3bc800500ea00343ec800109f619642c0864f10ce1954300801504d6007c01280170b36268c3c6869d003606ac044808b033e083c0338059016e016c1b882570855006e3ef8779000a01d400687d9000213ec32c85810c9e219c32a8601002a09ac15e801f004a005c2a6828d018a006c01f8177008a046200bc2bd093a136419a8339002e06ac14680c5003600fc0bb8053029d007e00a801d803a261c002401786660cdc21640158e8e001427b800d0d3a1e3403a84fb0cb201fc01f87d9037e193c433859b0b5e195400087df0ef209ac032801f1202268c018805912de1ca40508022801b01d400287df09ee1e3434e800d0e8e13ec32c88190b5e166c03f803f004201b2006c7df000a1de427b801d057a25bc006802f0086256c259865d14ea1f7c3bc82bd001a009c00a8017151a019a013c2870c3607ac0334017801a1d8400a829501e500563ef8779003a001427b896f002a0af403a8027002d00be15e8063056208ac31a81eb0071005615e80b50146018a006c01d000a13dc4b787df0ef20af400680b501520154031400d8fbe1de400e800509ee25bc006803f002a02fc53240158ef21f7c15e8075000a0a243b082951332001a006c015001a0af401780a5137e04f401e80ae812f203427e408181a603443a3406d812e02044b780408043097c0368020814312340594021836e2b4c4148b4f041e008413c81110ac5) (q (ReplayFast.packedGroup 3 0x1e2003c00700021434002878d0d3a1de400d84fb101e193432c864f094619b440c881f0ec214741dc80090b5605cc02e803f010a00ca004c00109421244286878d0d3a09b4266852d126e012a000c78d0d3a00043b08005009601ac22880368003000400987468003002401f87790fbe0244005800d0e1e001427b80010fb20cac039801f00c6021c026803b00dd0006002827b001e1e3434e842308ba00040bb80810b5602b401540098ef21f7c048800500160034387803d00820cac004845d0e8e13ec32c85af004e005404180bb017201c40348028802b1de43ef8091002e029c00a401794ea1de2005c7df0ef2) (ReplayFast.packedGroup 2 0x600140008007008e1f62003c0050002001c2518096800f1a743c68001000e0024005870f00e600143bc850d0ec2003403b806a801b01440c0803f0b7e0214008825d012a027a005c005122e196440c85af135e00d400c4009800a000428b84f70a62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h44 h56 h58 h63 h89 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z966,(R (R Z2458 u44 44) u64 64),Z3737⟩,⟨Z291,(R (R Z1312 u28 28) u58 58),(R u37 Z2703 37),Z3899⟩,⟨Z523,Z1819,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3982 u27 27)⟩,⟨(R u32 Z777 32),(R u57 Z2080 57),Z3458,(R Z4060 u29 29)⟩⟩,⟨⟨(R u1 Z37 1),Z1051,(R u57 Z2506 57),Z3783⟩,⟨(R u7 Z338 7),Z1435,(R u56 Z2767 56),Z3923⟩,⟨Z579,(R u37 Z1882 37),(R (R Z3206 u122 122) u125 125),(R Z4001 u29 29)⟩,⟨Z833,Z2259,Z3530,Z4097⟩⟩,⟨⟨(R u65 Z71 65),Z1103,(R Z2616 u59 59),Z3830⟩,⟨(R u65 Z424 65),Z1535,(R u56 Z2807 56),(R Z3943 u27 27)⟩,⟨Z644,(R u37 Z1915 37),Z3327,Z4022⟩,⟨Z880,Z2335,Z3620,Z4118⟩⟩,⟨⟨Z164,Z1194,(R u56 Z2660 56),Z3874⟩,⟨Z460,Z1723,(R u57 Z2926 57),(R Z3963 u27 27)⟩,⟨Z691,Z2011,Z3390,(R (R Z4041 u27 27) u106 106)⟩,⟨Z905,Z2359,Z3689,Z4140⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z982,Z2478,Z3754⟩,⟨(R u7 Z306 7),(R (R Z1337 u89 89) u122 122),(R u101 Z2736 101),Z3903⟩,⟨Z541,Z1837,Z3096,Z3987⟩,⟨Z788,(R (R Z2140 u44 44) u58 58),Z3488,Z4082⟩⟩,⟨⟨(R u1 Z41 1),Z1064,(R Z2563 u58 58),Z3791⟩,⟨(R u7 Z342 7),(R Z1442 u96 96),Z2772,Z3927⟩,⟨Z591,(R u101 Z1895 101),(R u63 (R u31 Z3227 31) 63),Z4007⟩,⟨(R (R Z859 u89 89) u113 113),Z2269,Z3564,Z4104⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1108,(R u56 Z2648 56),Z3835⟩,⟨Z444,Z1545,(R u56 Z2860 56),Z3949⟩,⟨Z665,(R u101 Z1938 101),Z3335,Z4026⟩,⟨Z887,Z2341,Z3644,Z4122⟩⟩,⟨⟨Z183,(R u32 Z1199 32),(R u56 Z2664 56),Z3878⟩,⟨Z472,Z1732,(R u123 (R u121 Z3027 121) 123),Z3968⟩,⟨Z703,(R u56 Z2028 56),Z3425,(R Z4045 u27 27)⟩,⟨Z909,Z2371,Z3708,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1006,Z2485,Z3759⟩,⟨(R u71 Z330 71),(R (R Z1388 u89 89) u95 95),(R u56 Z2755 56),(R Z3907 u29 29)⟩,⟨Z557,Z1865,(R u57 Z3111 57),Z3991⟩,⟨Z799,Z2170,Z3505,Z4087⟩⟩,⟨⟨(R u1 Z45 1),Z1088,(R (R Z2589 u113 113) u122 122),Z3806⟩,⟨(R u71 Z365 71),(R (R (R Z1495 u89 89) u95 95) u125 125),Z2788,Z3933⟩,⟨Z596,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4011⟩,⟨Z868,Z2299,Z3570,Z4108⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1124,(R u56 Z2652 56),Z3860⟩,⟨Z452,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u56 Z2880 56) u64 64),Z3953⟩,⟨(R Z675 u30 30),Z1958,Z3352,Z4031⟩,⟨Z894,Z2346,Z3652,Z4128⟩⟩,⟨⟨Z247,Z1220,Z2677,Z3882⟩,⟨Z483,(R Z1760 u106 106),(R u123 (R u121 Z3040 121) 123),Z3972⟩,⟨(R u71 Z742 71),Z2033,Z3434,(R Z4052 u29 29)⟩,⟨(R (R Z938 u23 23) u27 27),Z2383,Z3715,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1022,(R u57 Z2493 57),Z3764⟩,⟨Z334,Z1428,Z2762,Z3918⟩,⟨(R (R Z572 u28 28) u44 44),Z1869,(R (R Z3179 u58 58) u64 64),Z3996⟩,⟨(R u1 Z814 1),(R (R Z2194 u44 44) u59 59),Z3512,Z4091⟩⟩,⟨⟨(R u65 Z67 65),Z1099,Z2594,Z3826⟩,⟨(R u1 Z389 1),Z1531,Z2799,Z3939⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u37 Z1909 37),Z3321,(R Z4017 u27 27)⟩,⟨Z876,Z2329,Z3616,(R Z4114 u106 106)⟩⟩,⟨⟨Z158,(R u71 Z1161 71),Z2656,Z3864⟩,⟨Z456,(R u37 (R u1 Z1678 1) 37),(R (R u56 Z2885 56) u64 64),Z3958⟩,⟨Z681,(R u37 (R u7 Z1974 7) 37),Z3382,(R Z4037 u27 27)⟩,⟨Z901,Z2351,Z3663,(R Z4134 u106 106)⟩⟩,⟨⟨Z284,(R u57 Z1245 57),Z2693,Z3895⟩,⟨(R (R Z514 u15 15) u27 27),Z1787,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3977⟩,⟨(R u32 Z772 32),(R u57 Z2067 57),Z3445,(R (R Z4056 u29 29) u106 106)⟩,⟨Z947,(R Z2404 u15 15),Z3722,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z969,(R Z2459 u64 64),Z3742⟩,⟨Z293,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2706 37),Z3900⟩,⟨Z525,Z1822,(R u123 Z3083 123),(R Z3983 u29 29)⟩,⟨(R u32 Z778 32),Z2126,Z3469,(R Z4062 u29 29)⟩⟩,⟨⟨(R u1 Z38 1),Z1054,Z2541,Z3784⟩,⟨(R u7 Z339 7),Z1436,(R u56 Z2768 56),Z3924⟩,⟨Z581,(R u37 Z1883 37),(R (R Z3207 u122 122) u125 125),Z4003⟩,⟨(R u65 Z840 65),Z2266,Z3531,Z4098⟩⟩,⟨⟨Z87,Z1104,(R Z2618 u59 59),Z3831⟩,⟨(R (R Z436 u89 89) u105 105),Z1536,(R u63 (R u56 Z2808 56) 63),(R Z3944 u29 29)⟩,⟨(R Z647 u69 69),(R u101 Z1932 101),Z3328,Z4023⟩,⟨Z881,Z2336,Z3632,Z4119⟩⟩,⟨⟨Z178,(R u56 Z1195 56),Z2661,Z3875⟩,⟨Z462,Z1726,(R u57 Z2927 57),(R Z3964 u29 29)⟩,⟨Z699,Z2022,Z3412,(R Z4042 u27 27)⟩,⟨Z906,Z2365,Z3691,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z992 u28 28),Z2481,Z3756⟩,⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R Z1338 u89 89) u122 122),(R (R Z2748 u113 113) u125 125),Z3904⟩,⟨Z545,(R Z1839 u44 44),(R Z3104 u122 122),Z3988⟩,⟨Z791,(R (R Z2141 u44 44) u58 58),Z3489,Z4084⟩⟩,⟨⟨(R u1 Z42 1),Z1067,(R Z2565 u58 58),Z3792⟩,⟨(R u7 Z343 7),(R Z1445 u96 96),Z2778,Z3928⟩,⟨Z593,(R u101 Z1896 101),(R u63 (R u31 Z3231 31) 63),(R Z4008 u106 106)⟩,⟨Z864,(R Z2270 u106 106),Z3566,(R Z4105 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1109,Z2649,Z3854⟩,⟨Z446,Z1546,(R u56 Z2862 56),Z3950⟩,⟨Z667,(R u101 Z1939 101),Z3337,Z4027⟩,⟨Z889,Z2342,Z3645,Z4123⟩⟩,⟨⟨Z184,(R u56 (R u32 Z1200 32) 56),(R u56 Z2665 56),Z3879⟩,⟨Z477,Z1734,(R u123 (R u121 Z3028 121) 123),Z3969⟩,⟨Z704,Z2029,Z3427,(R Z4047 u27 27)⟩,⟨Z910,Z2375,Z3710,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,Z2486,Z3760⟩,⟨(R u71 Z331 71),Z1422,(R u56 Z2757 56),(R Z3908 u29 29)⟩,⟨(R (R Z569 u28 28) u44 44),Z1866,(R u63 (R u57 Z3116 57) 63),Z3992⟩,⟨Z802,Z2188,Z3508,Z4088⟩⟩,⟨⟨(R u65 Z63 65),Z1089,(R (R Z2591 u113 113) u122 122),Z3809⟩,⟨(R u71 Z366 71),(R (R (R Z1496 u89 89) u95 95) u125 125),Z2796,Z3934⟩,⟨Z597,(R u37 Z1906 37),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4012⟩,⟨Z869,(R u101 Z2311 101),Z3613,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1127,(R u56 Z2653 56),Z3861⟩,⟨Z453,(R u37 (R u1 Z1666 1) 37),(R (R u56 Z2881 56) u64 64),Z3954⟩,⟨(R Z676 u30 30),(R u37 (R u7 Z1962 7) 37),Z3353,Z4032⟩,⟨Z895,Z2347,Z3654,Z4129⟩⟩,⟨⟨Z261,(R (R Z1232 u96 96) u120 120),Z2687,Z3883⟩,⟨(R Z488 u106 106),(R Z1763 u106 106),(R u123 (R u121 Z3041 121) 123),Z3973⟩,⟨Z758,Z2048,Z3437,(R Z4053 u29 29)⟩,⟨(R (R Z942 u23 23) u27 27),(R u63 Z2385 63),Z3716,Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1023,(R u57 Z2497 57),Z3776⟩,⟨(R u7 Z335 7),Z1429,(R u56 Z2764 56),Z3920⟩,⟨Z574,Z1870,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3997⟩,⟨(R u1 Z817 1),(R (R Z2195 u44 44) u59 59),Z3515,Z4092⟩⟩,⟨⟨(R u65 Z68 65),(R Z1100 u30 30),Z2600,Z3827⟩,⟨(R u1 Z401 1),Z1532,(R Z2802 u120 120),Z3940⟩,⟨Z628,(R u37 Z1910 37),Z3322,(R Z4018 u29 29)⟩,⟨Z877,Z2330,Z3617,(R Z4115 u106 106)⟩⟩,⟨⟨Z160,(R u71 Z1167 71),Z2657,Z3866⟩,⟨Z457,(R u101 (R u65 Z1692 65) 101),(R u57 Z2923 57),Z3960⟩,⟨Z682,(R u101 (R u71 Z1988 71) 101),Z3384,(R Z4038 u27 27)⟩,⟨Z902,Z2353,Z3665,(R Z4135 u106 106)⟩⟩,⟨⟨Z285,Z1288,(R Z2695 u120 120),Z3896⟩,⟨(R Z515 u15 15),Z1788,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3978⟩,⟨Z773,(R u57 Z2070 57),Z3446,(R Z4057 u29 29)⟩,⟨Z948,Z2435,Z3724,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z970,(R (R Z2460 u44 44) u64 64),Z3746⟩,⟨(R Z295 u69 69),Z1328,(R u37 Z2712 37),Z3901⟩,⟨Z529,Z1825,(R u123 Z3085 123),Z3985⟩,⟨(R Z780 u15 15),Z2135,Z3472,(R Z4063 u29 29)⟩⟩,⟨⟨(R u1 Z39 1),Z1058,Z2560,Z3786⟩,⟨(R u7 Z340 7),Z1440,(R u56 Z2769 56),Z3925⟩,⟨Z582,(R u37 (R Z1888 u5 5) 37),(R (R Z3209 u122 122) u125 125),Z4004⟩,⟨(R u65 Z843 65),Z2267,Z3534,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1106,(R Z2619 u59 59),Z3832⟩,⟨Z440,Z1543,(R u63 (R u56 Z2811 56) 63),Z3946⟩,⟨Z652,(R u101 Z1934 101),Z3331,Z4024⟩,⟨Z882,Z2339,Z3635,Z4120⟩⟩,⟨⟨Z181,(R u32 Z1196 32),Z2662,Z3876⟩,⟨Z467,Z1727,(R u57 Z2928 57),Z3966⟩,⟨Z701,(R u56 Z2023 56),Z3415,(R Z4043 u27 27)⟩,⟨Z907,Z2369,Z3696,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z995 u28 28),Z2483,Z3757⟩,⟨(R u71 Z320 71),(R (R Z1339 u89 89) u122 122),Z2753,(R Z3905 u27 27)⟩,⟨Z546,(R Z1842 u44 44),(R u63 (R u57 Z3106 57) 63),Z3989⟩,⟨Z795,(R Z2142 u58 58),Z3500,(R Z4085 u106 106)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1072 u69 69),(R Z2567 u58 58),Z3801⟩,⟨(R u7 Z344 7),(R Z1446 u96 96),Z2784,Z3929⟩,⟨Z594,(R u101 Z1898 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4009⟩,⟨Z865,Z2276,Z3568,Z4106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1117,Z2650,Z3858⟩,⟨Z447,(R Z1552 u96 96),(R u56 Z2863 56),(R Z3951 u106 106)⟩,⟨(R Z673 u30 30),(R u101 Z1941 101),Z3339,Z4028⟩,⟨Z891,Z2343,Z3647,Z4126⟩⟩,⟨⟨Z185,(R u56 (R u32 Z1202 32) 56),(R u56 Z2666 56),Z3880⟩,⟨Z478,Z1735,(R u123 (R u121 Z3029 121) 123),Z3970⟩,⟨(R u71 Z733 71),(R u56 Z2030 56),Z3430,(R Z4048 u27 27)⟩,⟨Z917,(R Z2377 u106 106),Z3712,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1018,Z2487,Z3762⟩,⟨(R u71 Z332 71),Z1423,Z2758,Z3913⟩,⟨(R (R Z570 u28 28) u44 44),Z1867,(R u63 (R u57 Z3117 57) 63),Z3993⟩,⟨(R Z808 u96 96),(R (R Z2191 u44 44) u59 59),Z3509,Z4089⟩⟩,⟨⟨(R u65 Z64 65),(R Z1097 u30 30),(R (R Z2592 u113 113) u122 122),Z3811⟩,⟨Z386,(R (R Z1498 u89 89) u125 125),Z2797,Z3935⟩,⟨Z598,(R u37 Z1907 37),Z3317,Z4014⟩,⟨Z873,(R u101 Z2317 101),Z3614,Z4111⟩⟩,⟨⟨Z141,Z1128,(R u56 Z2654 56),Z3862⟩,⟨Z454,(R u37 (R u1 Z1672 1) 37),(R (R u56 Z2883 56) u64 64),Z3955⟩,⟨(R Z677 u30 30),(R u37 (R u7 Z1971 7) 37),Z3372,(R (R Z4034 u27 27) u29 29)⟩,⟨Z897,Z2348,Z3656,(R Z4132 u106 106)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1233 u96 96) u120 120),Z2688,Z3885⟩,⟨Z493,Z1765,(R (R u123 Z3050 123) u127 127),Z3974⟩,⟨Z769,Z2055,Z3439,(R Z4054 u29 29)⟩,⟨(R (R Z943 u23 23) u27 27),(R u63 Z2388 63),Z3718,Z4155⟩⟩⟩,⟨⟨⟨Z35,Z1030,(R u57 Z2499 57),Z3778⟩,⟨(R u7 Z336 7),Z1430,(R u56 Z2765 56),(R Z3921 u106 106)⟩,⟨Z576,(R u37 Z1874 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3999⟩,⟨(R u1 Z819 1),Z2256,Z3519,Z4093⟩⟩,⟨⟨(R u65 Z69 65),(R Z1101 u30 30),Z2613,Z3828⟩,⟨(R u65 Z415 65),Z1533,(R Z2803 u120 120),Z3941⟩,⟨Z631,(R u37 Z1912 37),Z3324,Z4020⟩,⟨Z878,Z2332,Z3618,Z4116⟩⟩,⟨⟨Z161,Z1182,(R u56 Z2658 56),Z3868⟩,⟨Z458,(R u101 (R u65 Z1698 65) 101),(R u57 Z2924 57),Z3961⟩,⟨Z685,(R u101 (R u71 Z1997 71) 101),Z3385,(R Z4039 u27 27)⟩,⟨Z903,Z2355,Z3666,(R Z4137 u106 106)⟩⟩,⟨⟨Z287,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2696 u120 120),Z3897⟩,⟨(R (R Z519 u15 15) u27 27),Z1817,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3980⟩,⟨(R u32 Z774 32),(R u57 Z2074 57),Z3452,(R Z4058 u29 29)⟩,⟨Z952,Z2450,Z3733,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z971,(R (R Z2461 u44 44) u64 64),Z3752⟩,⟨(R Z296 u69 69),(R (R Z1336 u89 89) u122 122),Z2722,Z3902⟩,⟨Z540,Z1831,(R u123 Z3088 123),Z3986⟩,⟨Z785,(R (R Z2138 u44 44) u58 58),Z3483,Z4080⟩⟩,⟨⟨(R u1 Z40 1),Z1060,(R Z2562 u58 58),Z3787⟩,⟨(R u7 Z341 7),(R Z1441 u96 96),Z2771,Z3926⟩,⟨Z588,(R u101 Z1889 101),(R Z3210 u122 122),Z4006⟩,⟨(R u65 Z849 65),Z2268,Z3563,Z4100⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1107,Z2647,Z3833⟩,⟨Z443,Z1544,(R u63 Z2817 63),Z3947⟩,⟨Z663,(R u101 Z1937 101),Z3333,(R Z4025 u106 106)⟩,⟨Z884,Z2340,Z3641,Z4121⟩⟩,⟨⟨Z182,(R u56 (R u32 Z1197 32) 56),Z2663,Z3877⟩,⟨Z469,Z1729,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3967⟩,⟨Z702,(R u56 Z2025 56),Z3424,(R Z4044 u27 27)⟩,⟨Z908,Z2370,Z3707,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z996 u28 28),Z2484,Z3758⟩,⟨(R u71 Z322 71),(R Z1340 u122 122),(R u56 Z2754 56),(R Z3906 u27 27)⟩,⟨Z548,(R Z1843 u44 44),(R u57 Z3110 57),(R Z3990 u106 106)⟩,⟨Z797,(R (R Z2143 u44 44) u58 58),Z3501,(R Z4086 u106 106)⟩⟩,⟨⟨(R u1 Z44 1),Z1076,Z2580,Z3803⟩,⟨(R u71 Z362 71),(R (R Z1494 u89 89) u95 95),Z2786,Z3930⟩,⟨Z595,(R u101 Z1899 101),Z3302,Z4010⟩,⟨Z866,(R u37 Z2278 37),Z3569,Z4107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1123,Z2651,Z3859⟩,⟨Z450,(R u32 (R u31 Z1614 31) 32),(R u56 Z2872 56),Z3952⟩,⟨Z674,Z1957,Z3351,Z4029⟩,⟨Z892,Z2345,Z3651,Z4127⟩⟩,⟨⟨Z187,Z1209,Z2667,Z3881⟩,⟨Z480,Z1754,(R u123 (R u121 Z3039 121) 123),(R Z3971 u106 106)⟩,⟨(R u71 Z736 71),(R u56 Z2031 56),Z3433,(R Z4051 u29 29)⟩,⟨Z921,Z2382,Z3713,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1020,(R u57 Z2490 57),Z3763⟩,⟨(R u71 (R Z333 u69 69) 71),Z1424,Z2760,Z3916⟩,⟨(R (R Z571 u28 28) u44 44),Z1868,Z3158,Z3994⟩,⟨Z811,(R (R Z2193 u44 44) u59 59),Z3510,Z4090⟩⟩,⟨⟨(R u65 Z66 65),(R Z1098 u30 30),(R Z2593 u122 122),Z3823⟩,⟨Z387,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2798,Z3936⟩,⟨Z599,(R u37 Z1908 37),Z3319,Z4015⟩,⟨Z875,(R (R Z2325 u105 105) u125 125),Z3615,Z4112⟩⟩,⟨⟨Z155,(R u71 Z1158 71),Z2655,Z3863⟩,⟨Z455,(R u37 (R u1 Z1677 1) 37),(R (R u56 Z2884 56) u64 64),Z3957⟩,⟨(R Z678 u30 30),(R u37 (R u7 Z1973 7) 37),Z3373,(R Z4036 u27 27)⟩,⟨Z899,Z2349,Z3660,(R Z4133 u106 106)⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1244 57),Z2689,Z3886⟩,⟨Z497,Z1773,Z3052,Z3975⟩,⟨(R u32 Z770 32),(R Z2061 u120 120),Z3443,(R Z4055 u29 29)⟩,⟨Z945,(R u63 Z2394 63),Z3719,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1044 u5 5) u23 23) u29 29),(R u57 Z2503 57),Z3780⟩,⟨(R u7 Z337 7),Z1434,(R u56 Z2766 56),(R Z3922 u106 106)⟩,⟨Z577,(R u37 Z1875 37),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4000 u27 27)⟩,⟨(R u1 Z825 1),Z2258,Z3528,Z4094⟩⟩,⟨⟨(R u65 Z70 65),(R Z1102 u30 30),(R Z2615 u59 59),Z3829⟩,⟨(R u65 Z418 65),Z1534,Z2806,Z3942⟩,⟨Z635,(R u37 Z1913 37),Z3325,Z4021⟩,⟨Z879,Z2333,Z3619,Z4117⟩⟩,⟨⟨Z163,(R u32 Z1193 32),(R u56 Z2659 56),Z3873⟩,⟨Z459,Z1712,(R u57 Z2925 57),Z3962⟩,⟨Z690,(R u101 (R u71 Z1999 71) 101),Z3386,(R Z4040 u27 27)⟩,⟨Z904,Z2358,Z3670,(R Z4138 u106 106)⟩⟩,⟨⟨Z290,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2698 u120 120),Z3898⟩,⟨Z522,Z1818,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3981⟩,⟨(R u32 Z775 32),(R u57 Z2076 57),Z3454,(R Z4059 u29 29)⟩,⟨Z964,(R (R Z2456 u44 44) u64 64),Z3735,Z964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
