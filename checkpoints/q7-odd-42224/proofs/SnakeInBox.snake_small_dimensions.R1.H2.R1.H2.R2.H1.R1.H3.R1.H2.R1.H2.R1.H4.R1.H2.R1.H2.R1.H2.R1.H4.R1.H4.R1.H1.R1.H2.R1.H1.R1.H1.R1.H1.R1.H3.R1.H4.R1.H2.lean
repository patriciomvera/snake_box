import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 286725) (lf 59926403964941) (lf 827491) (lf 3318163)) (node (lf 14027202705) (lf 171527639564312) (lf 59930162339885) (lf 10201096216)) (node (lf 119307280490633) (lf 13758931085) (lf 16712007896) (lf 17047683198)) (node (lf 55528088969251) (lf 136354006204568) (lf 3490073) (lf 55528088969251))) (node (node (lf 11074084997) (lf 16040452267) (lf 129757943210180) (lf 3506535)) (node (lf 29139004497941) (lf 16980123821) (lf 1957999) (lf 16644374568)) (node (lf 15944730714125) (lf 132506252353741) (lf 16980484317) (lf 15944730714125)) (node (lf 99517413531813) (lf 53332555767837) (lf 3309867) (lf 99517413531813))) (node (node (lf 2751602697) (lf 106114751783081) (lf 7584161893) (lf 3252619)) (node (lf 99516071190661) (lf 565315) (lf 132507192107217) (lf 2031798)) (node (lf 14966841503) (lf 102762974726246480931749908) (lf 3195139) (lf 14966841503)) (node (lf 783718705347707014) (lf 139103322218701) (lf 3522875) (lf 783718705347707014))) (node (node (lf 1302673) (lf 3959840803) (lf 15906726059) (lf 3506559)) (node (lf 100615582834835) (lf 1477237858288304136) (lf 1007667) (lf 15302516836)) (node (lf 123705863938201) (lf 6510288981) (lf 3162383) (lf 123705863938201)) (node (lf 128104447402121) (lf 53332690051153) (lf 3178833) (lf 128104447402121)))) (node (node (node (lf 1597573) (lf 11611185293) (lf 811043) (lf 3490145)) (node (lf 1812127763) (lf 11585104749883086422042) (lf 139104396091627) (lf 138548666662936)) (node (lf 972861642219094152) (lf 663631) (lf 8389615675) (lf 972861642219094152)) (node (lf 55528357437477) (lf 104576584825608357357961242) (lf 3522845) (lf 55528357437477))) (node (node (lf 13221666949) (lf 8781505959783715651750) (lf 1062977070777794724) (lf 3309933)) (node (lf 29139004465157) (lf 1564735) (lf 7584210991) (lf 12215287860)) (node (lf 14832345243) (lf 696403) (lf 70927023595583) (lf 14832345243)) (node (lf 125906229469349) (lf 68725718556749) (lf 3309873) (lf 125906229469349))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 136905372803301) (lf 3375485)) (node (lf 117108525670533) (lf 1613893) (lf 1085498367919587536) (lf 16644522042)) (node (lf 53328528793629) (lf 119311307415701) (lf 3293443) (lf 53328528793629)) (node (lf 22542605918217) (lf 6510338139) (lf 3547567) (lf 22542605918217))) (node (node (lf 1187857) (lf 11363716797751741530148) (lf 62129722712165) (lf 1490951)) (node (lf 819742003734659206) (lf 1925325) (lf 13651140117477859147826) (lf 125358553464916)) (node (lf 123708011454617) (lf 6510288921) (lf 3293455) (lf 123708011454617)) (node (lf 1044931881915957384) (lf 106390194929469984315408416) (lf 3424597) (lf 1044931881915957384)))) (node (node (node (lf 873787397950718084) (lf 4228243495) (lf 107598678076773038304280644) (lf 3424613)) (node (lf 84672462880915) (lf 12953542813) (lf 139104396091621) (lf 116558702215196)) (node (lf 32437673631771) (lf 1958095) (lf 8255135803) (lf 32437673631771)) (node (lf 55528894341157) (lf 122060556427418) (lf 3522851) (lf 55528894341157))) (node (node (lf 319495) (lf 62125695688745) (lf 196819964198950) (lf 3441009)) (node (lf 86321931657363) (lf 106115691405495) (lf 132507192090799) (lf 1491011)) (node (lf 6375858207) (lf 679955) (lf 14093889002893577273406) (lf 6375858207)) (node (lf 8412526040113556504708) (lf 123709890978005) (lf 3473717) (lf 8412526040113556504708))) (node (node (lf 756683911430455428) (lf 106114751733905) (lf 136355549880548) (lf 3473789)) (node (lf 7822230220957885309074) (lf 5704818693) (lf 1085498367650955440) (lf 16913006716)) (node (lf 53328528777233) (lf 118761551593620) (lf 3482023) (lf 53328528777233)) (node (lf 89464347826474012186542088) (lf 8523604059) (lf 3424585) (lf 89464347826474012186542088))) (node (node (lf 5435957257) (lf 11363716797751741415444) (lf 59930565189677) (lf 15301927012)) (node (lf 84628054144109948558278664) (lf 7315529805) (lf 7852564565) (lf 125359358771296)) (node (lf 87650737709102135901454371) (lf 5973385241) (lf 3522835) (lf 87650737709102135901454371)) (node (lf 32438613270563) (lf 123709890896033) (lf 3359063) (lf 32438613270563)))) (node (node (node (lf 4630683653) (lf 11879702695) (lf 107598678076773038304034852) (lf 3359079)) (node (lf 29139004465171) (lf 12953493677) (lf 132507057627309) (lf 12215189544)) (node (lf 10404368998033204142098) (lf 7584096337) (lf 14020102025499227619420) (lf 10404368998033204142098)) (node (lf 99517145063587) (lf 68725718605909) (lf 3375401) (lf 99517145063587))) (node (node (lf 1122313) (lf 62125695639569) (lf 7047258153) (lf 3391859)) (node (lf 117108525670547) (lf 9371806279240076607646) (lf 62129856946257) (lf 14228570196)) (node (lf 10671579287) (lf 102762974726248130400632900) (lf 70927023841377) (lf 10671579287)) (node (lf 10846892702916925472774) (lf 121510733455517) (lf 3359035) (lf 10846892702916925472774))) (node (node (lf 42334217805837) (lf 8855234388183685070992) (lf 7449976939) (lf 3383707)) (node (lf 1677910035) (lf 125908377182341) (lf 958547) (lf 2031683)) (node (lf 106113677910169) (lf 1540282755513466902) (lf 3547567) (lf 106113677910169)) (node (lf 92919941079177) (lf 140202833862815) (lf 3195211) (lf 92919941079177))) (node (node (lf 10805715081) (lf 12819292327) (lf 68727060930637) (lf 2031751)) (node (lf 84122774184073) (lf 14832771277) (lf 2039991) (lf 139653278580836)) (node (lf 93469629776035) (lf 136903762026649) (lf 3375385) (lf 93469629776035)) (node (lf 1053937981860438178) (lf 1013431976714764448) (lf 3490135) (lf 1053937981860438178))))) (node (node (node (node (lf 9518817198302440767492) (lf 11068532859376786292772) (lf 7181475939) (lf 3375457)) (node (lf 7674638256168252833928) (lf 1531963) (lf 68726792233005) (lf 125354526933016)) (node (lf 720660063086346376) (lf 15906611405) (lf 8523849851) (lf 720660063086346376)) (node (lf 55528357404707) (lf 136354476007576) (lf 3522841) (lf 55528357404707))) (node (node (lf 13221568645) (lf 12819226791) (lf 129757943210148) (lf 3539303)) (node (lf 46731190542357) (lf 16980123805) (lf 7584211051) (lf 138549740404776)) (node (lf 10477894764999764770828) (lf 132506252353681) (lf 16980476124) (lf 10477894764999764770828)) (node (lf 95119098552453) (lf 68725987057741) (lf 3522861) (lf 95119098552453))) (node (node (lf 2751668233) (lf 132503030849705) (lf 62129454227497) (lf 3449251)) (node (lf 117108257235077) (lf 680003) (lf 132507057856689) (lf 16912924796)) (node (lf 8191210140627843104918) (lf 102762974726248130400518164) (lf 3227907) (lf 8191210140627843104918)) (node (lf 819750800901554310) (lf 139103053717709) (lf 3211583) (lf 819750800901554310))) (node (node (lf 1433745) (lf 3959840787) (lf 16040943787) (lf 10469212167)) (node (lf 100615985504407) (lf 1477237858288402440) (lf 811091) (lf 16107823216)) (node (lf 106113677893777) (lf 729173) (lf 3211535) (lf 106113677893777)) (node (lf 792726454291169416) (lf 106390194929471084095537232) (lf 3342673) (lf 792726454291169416)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 1876069) (lf 3514795)) (node (lf 82814444134824463330082835) (lf 104466155389082) (lf 132507057873069) (lf 92369446043676)) (node (lf 972865490711134344) (lf 778319) (lf 8523833435) (lf 972865490711134344)) (node (lf 29139809902597) (lf 14967087323) (lf 3178785) (lf 29139809902597))) (node (node (lf 13221798021) (lf 1450033) (lf 196819964199010) (lf 3285391)) (node (lf 46732801187861) (lf 69823216705583) (lf 69826572574767) (lf 16644472884)) (node (lf 10537312397) (lf 6107603027) (lf 69826438225983) (lf 10537312397)) (node (lf 125905424130181) (lf 51132995575837) (lf 3375413) (lf 125905424130181))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 132506789388457) (lf 3391869)) (node (lf 117110136283269) (lf 5704884293) (lf 1085498367919587504) (lf 15033958496)) (node (lf 53328528793625) (lf 121510330671253) (lf 3326211) (lf 53328528793625)) (node (lf 57727649128487) (lf 69825498701915) (lf 3178821) (lf 57727649128487))) (node (node (lf 1140957193) (lf 11363716797751741530132) (lf 68727060930667) (lf 1491079)) (node (lf 1253401) (lf 1925339) (lf 8389566565) (lf 131955623329876)) (node (lf 123708011454609) (lf 729113) (lf 3326223) (lf 123708011454609)) (node (lf 1044931881915941000) (lf 123710025179345) (lf 3473749) (lf 1044931881915941000)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 107598678076773038304280612) (lf 3457381)) (node (lf 1220629) (lf 16980123835) (lf 132507057823949) (lf 125354795368476)) (node (lf 32437539397651) (lf 1712209) (lf 2072701) (lf 32437539397651)) (node (lf 55528357404677) (lf 1810525) (lf 3211559) (lf 55528357404677))) (node (node (lf 1122439) (lf 26941055115281) (lf 1908841) (lf 3457393)) (node (lf 99516071190675) (lf 106115691372719) (lf 1144046262788374734) (lf 1597622)) (node (lf 10805829787) (lf 1744981) (lf 14093884496544365527102) (lf 10805829787)) (node (lf 1368103) (lf 139103322218715) (lf 3506485) (lf 1368103))) (node (node (lf 756688309476966532) (lf 132504104607913) (lf 131957033566376) (lf 3506557)) (node (lf 7822230220957683957892) (lf 6778560517) (lf 1085497268139327664) (lf 15302418532)) (node (lf 53328528744465) (lf 120960574849172) (lf 3490053) (lf 53328528744465)) (node (lf 89464347826477860678582280) (lf 8523603999) (lf 3457353) (lf 89464347826477860678582280))) (node (node (lf 5436088337) (lf 12148056213) (lf 68726792478765) (lf 16107044871)) (node (lf 84628054252196339615170568) (lf 6241755205) (lf 7852564533) (lf 16644833376)) (node (lf 11208532131) (lf 6510288921) (lf 3178773) (lf 11208532131)) (node (lf 58827831877675) (lf 123709622460577) (lf 3408215) (lf 58827831877675)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 130307766132901) (lf 3408231)) (node (lf 46731190509587) (lf 12953493661) (lf 139104127590605) (lf 11274838056)) (node (lf 837756402579759250) (lf 6510223377) (lf 14020102025499227553884) (lf 837756402579759250)) (node (lf 125905424130211) (lf 51133398294557) (lf 3408169) (lf 125905424130211))) (node (node (lf 1677795333) (lf 11215841098488869093392) (lf 925801) (lf 3424627)) (node (lf 117110136283283) (lf 12953575601) (lf 111225898279995991999184976) (lf 15033876576)) (node (lf 12819095707) (lf 102762089264516544363790356) (lf 70927023743073) (lf 12819095707)) (node (lf 100616656707747) (lf 123709890928845) (lf 3391803) (lf 100616656707747))) (node (node (lf 9887797112474236461060) (lf 3959857203) (lf 7315742763) (lf 3408255)) (node (lf 2080579607) (lf 954875284410613892) (lf 958515) (lf 2031811)) (node (lf 123708011454623) (lf 188022394601494) (lf 3383707) (lf 123708011454623)) (node (lf 128104447402149) (lf 1144037465621381278) (lf 3244363) (lf 128104447402149))) (node (node (lf 11879456905) (lf 12819292311) (lf 68727060930605) (lf 16912449543)) (node (lf 88520954929289) (lf 15906513101) (lf 2089143) (lf 16644964464)) (node (lf 1351717) (lf 136904298930329) (lf 3408153) (lf 1351717)) (node (lf 1053944579064430763) (lf 1013431976714698912) (lf 3539287) (lf 1053944579064430763))))) (node (node (node (node (lf 1204357) (lf 11068532857727317475340) (lf 6778806307) (lf 3408225)) (node (lf 1543675923) (lf 11585104751532957909034) (lf 110016382146554406048989228) (lf 131951596797976)) (node (lf 7969714099905612644488) (lf 14832738445) (lf 8389615723) (lf 7969714099905612644488)) (node (lf 55528894275619) (lf 1794139) (lf 3326235) (lf 55528894275619))) (node (node (lf 11074117765) (lf 16040452263) (lf 127558718357668) (lf 3441003)) (node (lf 29138736029701) (lf 16979959965) (lf 69826572574827) (lf 12215222316)) (node (lf 10478164982626875818004) (lf 1008921229322190992) (lf 2089087) (lf 10478164982626875818004)) (node (lf 125905692598437) (lf 53332555702301) (lf 3457327) (lf 125905692598437))) (node (node (lf 79790579942186610048679940) (lf 132504104607919) (lf 7047258153) (lf 3187075)) (node (lf 117110136316053) (lf 811075) (lf 132507057660081) (lf 17047142526)) (node (lf 1318945) (lf 121510599237829) (lf 3252619) (lf 1318945)) (node (lf 1384489) (lf 9298154428528259072156) (lf 3277119) (lf 1384489))) (node (node (lf 1433759) (lf 1482805) (lf 130857723322538) (lf 11274616839)) (node (lf 100615985488019) (lf 12175328519692063703106) (lf 811059) (lf 2031695)) (node (lf 123708011454621) (lf 5973385241) (lf 3244303) (lf 123708011454621)) (node (lf 1044931881915957412) (lf 106390194929471084095537184) (lf 3375445) (lf 1044931881915957412)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 59930162520101) (lf 3375461)) (node (lf 10134659219) (lf 12953542837) (lf 139104127639781) (lf 12215091228)) (node (lf 972865490711117960) (lf 1712335) (lf 8523833403) (lf 972865490711117960)) (node (lf 55528894308389) (lf 14832853147) (lf 3359011) (lf 55528894308389))) (node (node (lf 73735) (lf 26941189365801) (lf 1612349146718289958) (lf 3375473)) (node (lf 46732801122309) (lf 69823216705567) (lf 8523735147) (lf 12483739706)) (node (lf 2080595991) (lf 5704933395) (lf 14093889002893577404510) (lf 2080595991)) (node (lf 125905692565637) (lf 68725718556701) (lf 3391797) (lf 125905692565637))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 136904835899561) (lf 3416479)) (node (lf 6641530511650192507012) (lf 6778626117) (lf 8892402629997261095088) (lf 15302393956)) (node (lf 18143888220177) (lf 120960776315076) (lf 3350935) (lf 18143888220177)) (node (lf 31338833174537) (lf 8523620447) (lf 3375433) (lf 31338833174537))) (node (node (lf 3288473613) (lf 93091568007182266614972436) (lf 62129722712109) (lf 1597575)) (node (lf 13745439023113) (lf 1053962173398220994) (lf 8389566549) (lf 16644735060)) (node (lf 8264866511433774596240) (lf 6510288981) (lf 3490065) (lf 8264866511433774596240)) (node (lf 1400875) (lf 123709890961617) (lf 3490133) (lf 1400875)))) (node (node (node (lf 872488965) (lf 7449600047) (lf 107598678058756990325784612) (lf 3506533)) (node (lf 15944596496403) (lf 16980074677) (lf 132507057823917) (lf 131951865233436)) (node (lf 50031738724379) (lf 6510223437) (lf 114852675792889672658419804) (lf 50031738724379)) (node (lf 55528894275589) (lf 53332555817045) (lf 3227943) (lf 55528894275589))) (node (node (lf 1237127) (lf 62125695672361) (lf 7584161893) (lf 3482023)) (node (lf 117108257235091) (lf 106115691372703) (lf 1144045712696787118) (lf 1491023)) (node (lf 10805829783) (lf 51132995624981) (lf 140203773386943) (lf 10805829783)) (node (lf 2751782947) (lf 123709890977949) (lf 3522869) (lf 2751782947))) (node (node (lf 24740957921293) (lf 132503030800529) (lf 136355549880488) (lf 3539325)) (node (lf 7822230220957885309060) (lf 97926681115943859833552900) (lf 1007733) (lf 16107044931)) (node (lf 10625756950164884652048) (lf 990910679573102740) (lf 3514795) (lf 10625756950164884652048)) (node (lf 89464347826477860678565896) (lf 105785658228184424664121374) (lf 3490121) (lf 89464347826477860678565896))) (node (node (lf 5436219409) (lf 12148048020) (lf 68727060930661) (lf 16107233392)) (node (lf 84628054252200188107194376) (lf 7315497029) (lf 7852433461) (lf 131956697071716)) (node (lf 11476967587) (lf 136904298930389) (lf 3211543) (lf 11476967587)) (node (lf 10994736874783114616866) (lf 1013431976714764496) (lf 3424599) (lf 10994736874783114616866)))) (node (node (node (lf 78582687194285503361908741) (lf 11745452199) (lf 128108474179749) (lf 3424615)) (node (lf 46732801122323) (lf 16980123829) (lf 130307497500845) (lf 116559507521576)) (node (lf 981886983952629915) (lf 7583965201) (lf 14020088513050675347548) (lf 981886983952629915)) (node (lf 125905692565667) (lf 68725718605853) (lf 3457321) (lf 125905692565667))) (node (node (lf 2751537157) (lf 11216124826914795126800) (lf 7584161833) (lf 3506547)) (node (lf 86321931657349) (lf 12953575585) (lf 111225898279995991999184944) (lf 15302312036)) (node (lf 12819095703) (lf 102762974726248130400632852) (lf 3162371) (lf 12819095703)) (node (lf 100617059377319) (lf 139103322218709) (lf 3440955) (lf 100617059377319))) (node (node (lf 918828892453707908) (lf 3557187619) (lf 109412288176133265261609002) (lf 3441023)) (node (lf 10256524826167014998022) (lf 1026932878448541828) (lf 1007715) (lf 16912449603)) (node (lf 88521223381137) (lf 188022797303830) (lf 3293449) (lf 88521223381137)) (node (lf 97318121824393) (lf 1144036915530023070) (lf 3293515) (lf 97318121824393))) (node (node (lf 14026940553) (lf 104465886920854) (lf 68726792429645) (lf 17046757502)) (node (lf 119307817394327) (lf 14832738501) (lf 17047683254) (lf 138554572243056)) (node (lf 24741763391523) (lf 136354476007636) (lf 3424537) (lf 24741763391523)) (node (lf 1053944578930204834) (lf 1013431976446263456) (lf 3359067) (lf 1053944578930204834))))) (node (node (node (node (lf 1335429) (lf 11068532859376786243596) (lf 876643) (lf 3440993)) (node (lf 1812111379) (lf 11585104751532957909018) (lf 132507057873125) (lf 16644243480)) (node (lf 972865490711134356) (lf 15906480269) (lf 8389615707) (lf 972865490711134356)) (node (lf 29140078370853) (lf 6376104027) (lf 3490077) (lf 29140078370853))) (node (node (lf 11074183301) (lf 16040583343) (lf 129757741613220) (lf 3457387)) (node (lf 46732801155093) (lf 1135009372759752860) (lf 8523751535) (lf 16644407340)) (node (lf 10478164982626875768844) (lf 1080978823360118928) (lf 70927023726687) (lf 10478164982626875768844)) (node (lf 99517145063557) (lf 68725987057693) (lf 3178801) (lf 99517145063557))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 7584161833) (lf 3219847)) (node (lf 99516339626117) (lf 1614019) (lf 132506789224625) (lf 12886425658)) (node (lf 18144022470681) (lf 121510599237781) (lf 3260675) (lf 18144022470681)) (node (lf 26940786663461) (lf 1826911) (lf 3350935) (lf 26940786663461))) (node (node (lf 927837191354318982) (lf 11363446580124630417428) (lf 1941613) (lf 12080021511)) (node (lf 711652314142883974) (lf 1794253) (lf 679987) (lf 2031823)) (node (lf 106113677861009) (lf 794713) (lf 3260687) (lf 106113677861009)) (node (lf 1044928033423917192) (lf 106390194929471083827036192) (lf 3391829) (lf 1044928033423917192)))) (node (node (node (lf 1597603) (lf 7449468971) (lf 59930162274341) (lf 3391845)) (node (lf 10403111059) (lf 12953542829) (lf 130307900350637) (lf 10469531676)) (node (lf 1269787) (lf 1827023) (lf 8255266875) (lf 1269787)) (node (lf 29140078338053) (lf 14967070875) (lf 3391779) (lf 29140078338053))) (node (node (lf 188423) (lf 62125695688749) (lf 196819561496614) (lf 3408241)) (node (lf 83418980732527781374738436) (lf 1432179320012783646) (lf 8523735087) (lf 1573046)) (node (lf 6375596059) (lf 745555) (lf 14093889002893577404478) (lf 6375596059)) (node (lf 125906229436549) (lf 68725718491165) (lf 3424565) (lf 125906229436549))) (node (node (lf 684626317392527492) (lf 132503030833297) (lf 136905372803241) (lf 3441021)) (node (lf 7822122132367603810436) (lf 6778691653) (lf 1085498367919390896) (lf 2031808)) (node (lf 53328528777241) (lf 120960776315028) (lf 3449251) (lf 53328528777241)) (node (lf 89464347790445215167578120) (lf 69825498701855) (lf 3408201) (lf 89464347790445215167578120))) (node (node (lf 2214731785) (lf 11363716796102272647188) (lf 68726792478821) (lf 1695879)) (node (lf 31338296188951) (lf 5436448837) (lf 8389566517) (lf 139652204838996)) (node (lf 1335331) (lf 53332287332377) (lf 3391763) (lf 1335331)) (node (lf 32438747504683) (lf 123709890961569) (lf 3539285) (lf 32438747504683)))) (node (node (node (lf 2483200005) (lf 91277957943850287122169894) (lf 107598678076771388835266596) (lf 3539301)) (node (lf 29138736029715) (lf 16980074669) (lf 139104396091597) (lf 16644276252)) (node (lf 50031738740763) (lf 7583965261) (lf 14020102025499227619436) (lf 50031738740763)) (node (lf 95119098552483) (lf 68725987057755) (lf 3309863) (lf 95119098552483))) (node (node (lf 1368199) (lf 62125695672337) (lf 860261) (lf 3359091)) (node (lf 99516339626131) (lf 140200686117047) (lf 1974385) (lf 1695926)) (node (lf 14966595743) (lf 51132995510293) (lf 70927023841393) (lf 14966595743)) (node (lf 3154452519) (lf 139103053766869) (lf 3309881) (lf 3154452519))) (node (node (lf 24740957888517) (lf 132504104607889) (lf 1925227) (lf 3359103)) (node (lf 1237015) (lf 125908377247941) (lf 958563) (lf 16107724912)) (node (lf 106113677910173) (lf 188022797303890) (lf 3522821) (lf 106113677910173)) (node (lf 97318121824421) (lf 123710025195679) (lf 3162443) (lf 97318121824421))) (node (node (lf 82209907429036952849055752) (lf 105015642742935) (lf 62129722662957) (lf 2031623)) (node (lf 88520954929301) (lf 14027432133) (lf 2089209) (lf 16644866148)) (node (lf 11476983971) (lf 123709622493337) (lf 3277079) (lf 11476983971)) (node (lf 837765199746654370) (lf 8302034753247350751392) (lf 3473751) (lf 837765199746654370)))) (node (node (node (lf 10000343173) (lf 12819226795) (lf 130307497435301) (lf 3457383)) (node (lf 15944596496389) (lf 12953428125) (lf 9298226494919463764140) (lf 125355600674856)) (node (lf 1286173) (lf 101553901350691461298487312) (lf 14020102025498824900700) (lf 1286173)) (node (lf 125906229436579) (lf 68725987057749) (lf 3522857) (lf 125906229436579))) (node (node (lf 22541666230281) (lf 132503030849709) (lf 860201) (lf 3539315)) (node (lf 117108525703317) (lf 106115624206496) (lf 111225898279995991730552880) (lf 16107618416)) (node (lf 14966579351) (lf 102762974708232082422267924) (lf 3187075) (lf 14966579351)) (node (lf 100617059360931) (lf 123709890928797) (lf 3473723) (lf 100617059360931))) (node (node (lf 9961593105864873607174) (lf 3557187603) (lf 16040960235) (lf 3473791)) (node (lf 87421443301523) (lf 1477237858288402500) (lf 1007699) (lf 17047249022)) (node (lf 106113677893785) (lf 1777753) (lf 3178765) (lf 106113677893785)) (node (lf 128104984289447) (lf 1843297) (lf 3342667) (lf 128104984289447))) (node (node (lf 14027071633) (lf 31339638497305) (lf 68726792429613) (lf 12215058456)) (node (lf 119307280507017) (lf 15906480325) (lf 16712016089) (lf 16913465468)) (node (lf 29139809902627) (lf 123159866671256) (lf 3473689) (lf 29139809902627)) (node (lf 1417261) (lf 1013430876934635680) (lf 3211615) (lf 1417261))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10c2e4461f83e210242b440558466015410345c9888e0752063c00d0b9102de06380b70bf1168627a80a704d50f7623b83dc83eb16840fa460b801e00342fc454583de1512300c42508460bfc028425980c2096203bc055063601da12ec25d04be150a024c049010517f6345818d0d2512ce28484b2802319d400845f98cf217e22eec66b0bb9172633885c88b8f19f42e342ed8cde19b4176400f801e0bb2004c00905d9003600682ec80231b5c00845f98db600422eec6b30021172636980108b8f1b7c00842c7858e00422a5c5c70a9516162e3858485cb1804172405f8c02017a001c60100051576300855c8a8f18ac2a345958c8216522c3c6470b0d150632385408aaf19142ab41718b9205c2045c5c9011500762e4801c8b3f17242cf45a38b92168a2b8c6430ae1174632185d08adf19342b745658c9a15922b0c64d0ac116ee32685ba80ef182c03b45498c1615222eac60b0bf1174e30585d48adb18d42b642178c6a085a2d2c6350c65164631a861e8b1f18d42e943898cb20e222b4c6590ad113a631e84e88b1b18fc27445718c7613a22b7c63909d11176312845c8adb189c22e43898bfa0e22172c5dd05c9085e2d2821682e316440b845698b1a05c22b2c58f02e1022e2b8808a8ac315bc04540778ada01da02fc56900bd155e2b0805e8aa7159402f401d8aae00722a4c5530039000e2a480028a8f151c001454b8a96000a3b8c36706ad092e030824a8ea70b143c9471989e21e52259c4ef0ee10f76278878687ab13bc3d6432789de1d4a18fc4ef0e3106e601881b881bb00bc06e430986160f5216ac2c105a90116016804485b70c2418f4051858e0b6a019c03300a1013e019804e861b0c341934325861a0c92073c03501cd03a601a80e8838300dc0e041c3806e070a16ec2c705b90c4618884b2861f0c3c1ee43db861e0f6a25ac3110969014e0198052844308843d7476d894e1db23e0c78f0a311efe15b82be8eeb000c3ba85748a7b14f415745418a82000a31bc04903c517062e485c08b7319642dc424f8cb218da11fc24f047e019a3c6c78d04d51d463a885188f7b0f4c1e8864a8b17017c2b086450b151eee031806105711ee628185188a7b14f402f47b780c205ac147824a878b047c1e247b58916133a3d9c329067916be28185ae8f330ad415980668a9f1e642a782688e8709443a147b1809a020a3b7c32906b516be2d7876f0a311ebe23181f88f5b096c13743c9865e0f241ab473f8a0614e429845f58e7e17d23d5c4970a451ea638986488f4f09ac3d2c72506791e8e22785008f430e9c28c45df8bbe0b923b1c4db0ec51e7e0c6844303a916b607a85ad04d51df627a877c8f3b0edc1c8479b86360b8a3ccc4eb09c2139428e87978c26104a3cac32906c60b3c19f874b08211e4e20384090e111e46276839f06791e3e26f833c8ef70b3c3bd478d89ce0cf23b2c4ed0a3a1d463b2833c86871134212423b84760d0c02f46138ea2184a1f4c37307d11dfe1b9877e8b0713ac23a85168afb190c2be45598ab2160a2b1c56300bd1e2e2d680f48f131004215459d8e1a09ba2a8c5510b390c06180842687d30c641f445db8bb60b922bfc0f50b3a18d42bf4787859e110420c478386da1e0a3c2c2cf0e791e0e167833a8eff053c3bf478185920cea3bfc04301e91df6053833e81f703ec0f145818c1616022a7c5af0b62153c2a8864f0c26147426e84128e43096c390477b88021042125c06304960ae415f47558826137428b45f189d61d522e2c6590be115ce27782688acf059c12882be8a7b159c31585c4815f000c057853d0c8a15ca3bcc1ab05b21092121c24300cd1dde06183508baf095c12280668a7f14fc2eb82e48eeb191c2a047738a06145a3b8c25b04de1c6c28b476f8c86193a1acc32906b101c6170807105bd1db6200842c8ed7143414247698e1a09a2365c6ab031a1bda0b0c15f02c21b2a3b3c225043607a23b2c64f0bd3190c2f4476389c214622ecc4a70975161e2ec82e48aab15542c34761832e05e22adc55b0b720a1a3afc3cd0a611cce32b864882e707a40b981ea8c331ccc30c475d8e4a0cfa3adc6ab09ea1bb23acc49108451d5e17f82fd0a451d56281847f0a2d1d4e28485188ea318d4328474f82d20dec085474d8e1a10523a5c6130c6a17aa3a3c1bd0e8d1d260dd827c8e8f0acc13e4745848206f40f445898ab216223a1c24100cd1d06317860f8c9a183a39fc54f0c0d1cf6194833e8e770eb428e47398176024239bc1a503c5184632186108de31b340b486f08e6b113428047338cb218b2325c05f05ca158c32385d88c13182c30443e587ca1816325864d0c091cc638b862e8e5f195c316461d8c86187232bc6590cad1cb630e86430cb91cae1e683e48e531974393c6430be916d62ac85b48b5b16b4326857a8e4b17b42d946378c6e13a22b5c25302b20afa2a6c05f0a9a15aa391c3a707c91c860c382688e3f0644134471d84b61474135871b8e0e193a2f6c5550bd91c6612d826a8e2f193432547158c1a1c4e32c86188e23112c12a81eb00fa134a2a2c00300be150432385628a87000c2a285428e1f104c386c5b10e1718d430945e78c9a179a384c00305ca150c32085da8e0f153c2d747058a12145a381c32304aa13422d3c64d0b590d0e2b086450b4d0cee19d84d90685) (q (ReplayFast.packedGroup 6 0xe40498108838707ac10c81c28f870de400284f90186012c3e187ff8ffe03a2423c6130a392116030804d01d2042a421c3b10776003a420c4f305a6065420a483f820e042403c803289b70bdc1864271880210dc209426784ce136c138483d88761f662e287130fb20d6a41dc43b0859032606485f890730b3c19f4637834618da41bc27f0d5520d63a281bd048220d401081e4906b018c0278744906713cc0c88477103920c6354882f84fe1a6240dc43b094e14ec310481780521092399c7330c75205640a865a8ee717141ab462b886e18aa381c0cb04e9130616682d30e11088e16784f1082905ce338844f09ee094c28084f902e6088c26584d105f60c94112c0630e05088e26084d30ee6018c11282228ee712d417483250e0701f440d44c188be130425a881700c6088e3b3877303c905ce129817303ca07a4010804f00c61c0c19184b508be134a0b9c253102e0fcc19182bf0446070c003804f02e515962b2861a89d31754274445d894607cc22e482d86520eb405187649057175430a482988ee06442ce881c88b7147432785e90c22116a413c19104dd1dee278877a903f0d441a782fd05b918a623a87c5103d18160f2802103d1147e04683528a3718a41ad436f8a3e135428d413986de096c302408f811e04e2302c0a7073e1812412c1ab03d5208e27584750f9517fe27585fe9017028c1d6875189da1d422ffc4750bfe207a302c4f5101609ba1acc36f079a18143e98358904311fc3b2481f89d611d440ec401086a104a40dc1e902e6070a40cc46709a5205e26984d1044a117c25a48158e2e17c2409c4a70c921c4c20084350859204627d83cd0e0104e609c80e6901f00cc085480d820e007c085480b8b661c1c2f6864f0f8120261d686e284db0dc4222826c900f0e9c1f247a18a061e82310c367079a188426e84e30c692016373848d0936182a24bc6e7092e122430540f580860dcc07a4301860e0c023d3c1870d3116a627a87a68807100c2d448038f2e17c23f7c39d0fdd2006071810a8fff043409a81088ffb026413547fb830a150a3fcc18d0831055e0b1815681bf037c081415782ae019a364c7f30d911fde31483568feb1c5c2f3833909be14723f9c4f90d591fc60a282be8ee7008402745ff8c261dca184c5ff06111fae12684950842108c26981ad05ee014232cc2d1067d0ae609e82b88823104432c82de8793141c1e487eb0a311fbe28385188e5b129c39647ed8e2610c23f5c7170be517d62fa83e28f4b16442f5478d814e1e9432a864f0b6a17a43c647a5814e1d8c28c85a109be1e92136c2cf04d91fa629b87728fcf0cbc1e884a70c691e4623585050a2d181619480a70f210f961f285188bb3181428c41e7804600ac0f34319863210ec2ec47a9836610c22e8c041063a1f942e884be8e5b18c439684308f1311d43c487a90ee5021604280dc8fcb10ec17147e38a2a18141f145f58bea0d5a3f0c4350f111db621a876c8f13129c3c447df818a09d22c6c6d306b9103e2c6824f0b6a1794324826f0682103c28e43e786320f9a392c63109ba10aa2afc7250841016e2ab855f00b51f76085810d011a03a23edc3570fb3138c21547c381860d4401181088f07138c20b44c98c1a1004389842a8437112421082f709a6132410d84b48eff02843bf466d831a19b2392c02b00a1072621b84010391186630c842a839317cc2fb860f0b1e164420a82e1039210ba310c42b0c4218742ea865d06ae137c3e145d98a76176206ac7250f050346068800501a91f5e1d087d586520cf41ab87d38bce17ca3aec74b067109b6053826c826f04dc1874759849e16aa38cc3790a011b4e2ea86208d8f0a74363425588961d62121c255048512e616784f108020dc438c873d0bca17ac389858f085612e416f426d89e209fc0c686d309ca138c3ae826c8da713c40c686d28fa300a416e47cf87760c841ff47cd865e0cc4384472f8a5a1cbc25d47cb8ee61cc639884bc8f9315f430347c78c8611fc3e2c70b0ca2145a3e1c3cd0a591ebe28b873109751e7e38d83268c8711fc3214585859e111422dc41109c60ce208cc285050e116c08c85850bbd1cf61b2873c8dc70d943d946e18222051c0924395822a0e52258c4b1099d18a6271842e8b53176c2028542847b16a411e4485890a0b943144181880a0602063c58b018d1a5611981d48b17124424d86e3001e00240068010818f1bd43708497001e002406343cb8d2a124434941818302104a179c33d05e60cfa1c4c32b022a0e6c1c4832b070e0cf21cac32b072a0f2c1c441558b16055236dc2c3058a093a1e7c50d079e1b6a255c50d055612ac29747958cbe1644215479389f21bfa3c3c4f90d851d0627d87008e530f1c36fc4a70a5911a6234840308251b6e15685308daf13e435c46d3882a185c30a85b50bda09b4273877c8d6713e435e467f89f21afa33ec4910a4517262d885510b9119d627c86a48ce313e4357466f89ee13e4362457f84fe15fc3cf466d880210e420946598c1e173a326c5eb0e161052323c6170829191638584128c8706242094641811a039a31fc6b7001e002400685dc8af317142bc463d8e8212f231dc50d0c6118e627c867e8c6b14b4319c72906ad18c6253852e8ba31744318462b880210ba305c0090c15189e15086a68c4b0f2c1e7864a8b93) (ReplayFast.packedGroup 6 0x70a084c7ff0211227e09a80e683ab06340ea47db8bf6188c3ed40bd86a202f41a7489d83360792404c47f0ff7064413847d3832a1fea356c0a309da20222c5c25b0d59031e2c580c709121bd23acc5090eb105f60be81b50c3d1bce32387d3111105760ae86a68adb15b437948658752219244dc26103e21daa44cc2d105c1157e2af8422912f112c265475984b61d6418f441789ca105a395c3690e5501b60368126888313bc3d080a1088121de281858290af02843c548178a020d14210478b8f16099a065c0cb017617e21cbc3970bbf120c23985de8ea30e6419587508bc306443c445578aae178416d480384ea0d2421247fd880e10aa05cc34f069a00a405c82c6870f0e1c19783568f1313ac23f88028ed302d43fe475d837e09f216cc2d901860d52316c4a7087610aa30ec02b058d151e12d86c884bb151c12e4479894e140c389861d0c5a197425e84bf0dbe11ac23c831d06151bae24b85228c2713ac21c8401082a184c28c40c1818206bc13a463d806210ba04fc8170c01007604f801c8aef13ac31e446d846a15da201c53910ed01ae2788402805b10dc0354015805a005222ec46d08b90076169801c87930e5c1e4463d88761e222bbc4390c79100e1b1875c80d713c42bb401580d60052162c2c508050d861b086ea8a1f13cc3b4445d8a1e11723d0c5390f41214e27a88528f9714e442b478582ce1f2a38dc4e30681191e1b1878484370ba410d41d38086074a220c71b04cd064e26884d3091212d200ec057032600ec00e86468833007c0f141e7888210620e1c1c303cd225618b830a9127193c448c6110ef51f160198102883313b416784750f8a1062447c1b3039d223621f86a091170b14215488986520d8c1ab4849886e21223f3c4a7086a1f9a443c47b110b129c288463d831211dc31e487590ea1a823c7c0b70d2d15e624a84d280b71dbc2bc80f2802b005402d44d589aa1e3a216c21108591c9625387130cae1c92441c81b0d7d16be27785ae90ff198443f865e9103217c13a487f8b2217543fbc367087e1fda36dc6dd0a061b6a3fcc4f30ff121f627786fe90f7067c0d785f88faf1f5c357485f903e00ac1a848438322099a3c2c4f10f09090e227824303d11ff606185f88e1f13cc27084dd0e1d0bb62e2885f05d91f5e27c86ce8b1b18ac1b3858c82ff05fc12f87fc8ec70e9c3b147a5880218de21c86368ebb0ca416787a50fc11bae27a80ab0fad164e40d86ea89bf15042c981b885db195c2e2871306ae137c2718531108610ba01ac03505da09f2348c3330eb5072627881c88aef1004167875d0829072616781c8843b1a5c1bc869082ef08740bb425d8aee03720bfc17f04b921e6017876e84bb097413440b3816603042fc48778a060e9c27783e4806f13bc01b48758332069c2fc48738072040a022c2e100e201123bbc2d90eed21c614886c88f2f1e5c28b41ad85b206b4213449d82ce05640334499821a0d44011881e891f1a9c24c848b0c150ee624984870c150b5e0d5819b0bf1057624e848f0c1502f61dc82d68163057408180bd016217e2398c7310a2d032605c80c890df1234213470d8e1a105a176c1bd00cd0b5e16c82d705da003400782c68eab0e4c19340378eaa09a201ac035006e09f2436c77b0e961292322c5b108ce1912435c0d7108706cc154827c894b0dc42524743877a1d5a35bc6b70e851e6635b884282af1adc0ab42438d6e090a004c6b70011003635b800c801f1adc00747618d6e1e6211fc6b7047d175e35b85d680cf1adc033470f8e1e09a2124c2490ec217e2434c02305b900a61a68029069d1f461db83c30c151d5e1a6834f0eae1f423bec07d010207a22d7c5af04d115b627c86ba894b0b3c3be40a5894a15b204bc097014a152a433c04f03c5219623c836e90c711e41d7836e90c311ec28b408f811e09f212ec25d04cd217e06b835c90bb061c133485b86a6107401582dc8dcf0f341ae46b78dce13e435b4769831a1da4336463d8c7a20723aac5b10e0e1c2c327875490b3110c31e866c8eeb029c3434085815a02743ba808490af140c3af4447888e111437a441988ea10623cdc0410f351d8e27785a70e2e1d8c1354855876e0f0c31f425d81520972082c0330209214e053833c8c4b08e411886248c7b129c31e42fb89a20bec265485184b6190a2adc10f0ab5213e23f884d859e116a413c6c109ee1b1217ec42705fa01420c5c47f0322062a411c4870845062e28484ef07aa1c6c28e417f831605fc2a147f588c20a2a3e5c04d0205130611c84c08437124c10d466d89e619b21cfc39f09da14e428185190c9217143dec3290ba30f343b8440f89da103a22dc4ed08b5130622385d085830b04260478d89da1e32185c30b0f79161627885848f8f13ac3e345118a6e1f2a1c4c5110711189618586248fcf14dc411462989d618a23e6c4ed0fe9142e28587e685870b0c3e644b9887612e203bc15100ed17fe29b85fe8c8713bc413463789d6190a1cac5110729187e130861e8493092431b477b886e1dea408c4f9102120de41b86a08b1712342c5460b8dce182a10fc21f044e11923c0c67d09220e4c3c0842082ef05dc0e0484b87160c3a424c40109e20ca41b182cf085e1e963d2833e84330d8c19484f1080210dc16784150c1a18542e285d30bda0d6c170833f01ae))) (q (ReplayFast.packedGroup 6 0x17418286c68167012c07d88c3021600d41bd88ba8037012c07d88c3021600d41bd83770dda012c07d84fb1172230c081810b06be00d41bd8377013e0aec0f584330562175c1548093037606cc19486d90cee1c0405980b10d92129c355875b0d2e1434218825b0c46186c2da85c10bce15bc1378287067e0bcc20484070036045204fc09303660afc0ef809f0dee2124376404b917203ec02681dd10a900d612088c3117206cc07d804b03c200d415485d7057601343c2810b03d6024c1be844f043e212437a4035918622e407d8567057e00d40ee84f906fa20020f0c8c3117203ec27c837d021620340f086008097012c45c48c3917206f446248b9917219e415d87fa809713e407d81bd03761da4461804b0206231607182770ace019a461c24101f61bec2fc80e104a61e1442a424189f2230207dc24101f522fe45f82be918313ec40d8700917f200433c4531875a14c21eec0ab07b922f638085370dfd22ee1bb86ec9173078c07d804d10a90bc617a82f105bd1b1e173832107f6050418742418482127214ac2950d8d22de0b482be916b1aa4459c29b0d1900de23f8036860f020c269830700b901461908050806f064401b48b1800a02ec16e83528993133c25084c904e122be3378700915b0ef42914725894e1c4c3ec872510d610c2455c2b501ca09f206fc03301bd22a61e08522914f16e42a241158226045438448a58dae1bb211fc23f099d22060ad887782d6019a1f9c32307e6215238ac47f0e291c76284871c90af018442b477f8a121a923bac0c51101172605085c88d6b0ca41b1833c890b1ad424245458d6a15121cbc6b5072d08c635a82308bbf1ad42ef47098d6a1c222abc6b50aad005635a8014858b1ad4162453d8d6a14f211dc6b504750b0635a82c085871ad416141198d6a04620aac6b502a9192e35a864a85cb1ad4172453f8d6a14fa2c3c6b50b0d153635a854c8ac71ad42b1405f8d6a017a2edc6b50bb5154e35a85528ea71ad43a9425d8eea1bb2096c02f025a097212cc06504b1172613f85c88ee7056c0334751818a0de4440410782d2041a1fac32107760fd238fc6b50ee511e629b84788c3314dc30c451784fe145a107c50d041d04be286812e89bf00c426f45778a6e15da372c27f0efd12a621e84a884d313bc134456d89e61c7a1efc53710ed0df61ef837c82db0f7c0b6438387be0e0a1bfc3df06fd0c961ef832487b70f7c1ed43fd87fa15b21fbc3f70ad90fee1fd856c87f30fe42b643f587ea15b21ffc3ff0ad905ae0b5856c82b7056c2b643b5876a15b21d9c3b30ad90ec61d8856c87df0fbc2b6416982d215b21f5c3eb0ad90fc61f8856c87db0fb42b643f387e615b2191c3230ad90f661ec856c87af0f5c2b64321864215b21ddc3bb0ad90f061e0856c877f0efc2b6437786ee15b21dec3bd0ad90dee1bd856c86eb0dd42b6416582ca15b235ac6e509f21ad2242c7510909033600580070199227623a8443031a00da404c36b0fc903ee24e81bd01f61d1a185c4ef10110bb621d847b0a061fa425388850c921ebc11782370e260bb418b830a90c302ac1d685a88fdb13bc382473b89de1cea0e3c649038e1fb242bc0e30931213e1d6884e8a8b226c2a248558bae0afa3fdc0e304f91e8614986c88b93061c11a85c910b91d863b7882b0ef51ade27987fa8c67143415584af0c6519ae27787a08a371714389851a84730f3411c40fd8cd603f230ec66b0c3902e633580b8848719ac121449d8cd6127233cc66b0d6d055e3358156858f19ac16345d78cd61d8211fc66b047d138633585d680cf19ac03344d5875a13b405584e104de16cc38385ed0c9e135428e44e189c2139c3b245c79036171a335c66b09f219e2185c7fd0615211e27786aa904b04fc24c4815827a1262407c50910c1089e11384b48f9f11ec3f447b7868a0d2c086406f80de0b8a16ac2d50032006c13740fd893a03f43a347518fa6176a283c5070ea11e6627788a684d3096c1344795809620923a7c1bb11391d2e12d82888a2f0dcc0218856805709d41a8802b083a207a1eec74b07b90e5e28c83970a2d029628681f301491d0e2f285c50edd1aee12d850d049d1a9627587430f4918ce3ca853309c618ca2a2c50d050e1dac08881130a89087e452867f043e1b5a24cc80d101d0ae629c88150f95087e1bc84f709f214043378433089212640848093018602d406286990d1a1aa42ee86bd09e605bc20082b90d86140c45386bb02d21f3c16e834d07261e643a7821f0d491d3e31b874388fe211a15cc6bd08021ad4334874305421d5c35d86a510aa0d9c1e684570526162c3b9421f8f6e09342458033057e1d3c147821f0571042640f8351000a0422453c7cb0cb61c5c3d04499817e057c24c47158c561c5413848a5914a1b5a3cac7950a6522961bc84f90f461afa3b9c4f303221d3413782cd05a616ac16187728f2f162c134470f88021d3201bc4eb006e1c3c2728796895312a4451c1b7086118662538511097a135c30c41d3887e074a326c64d0c8d22862e286e68e9b13cc3a6826e8473053c201410980460422118c2390462192a3e0c47b06dd14c627685e70e2e1f02097c2ad050e04bc29847fd89461ff238fc25b0e3d083e1558285041e14ba3f0c7150fc11ffe17382eb093d1d2e3a586468af3112c2bc41c38046) (q (ReplayFast.packedGroup 6 0x19141ea41a3834a082c37b823f0aee1bea01ac77d00fa1cdc01a41998d4e06641d380cc82e30ac415b86a705520e4c0d1819907260adc380850305621b242eb82b505520eec1d8816b0c1607ac19386490cae05c429786fb09420c8c3da41eb8e0214dc37d832303c30c3c1fe41a387261a9c2eb82b70e020ac415a82a9068e06641dd83bf07620fb408e860b034614dc37d848b047e118c124827b0121068e15b87010a060ac436482a9064e192432b81710a5e1bec25087b483331b243808539064e192432b88110e7d033614f869680471aac0ad86a7051e1b2412d827d0d0e13ec380829f0d2e02840cb80cd0346066c1a882c9004606620cdc3ef057d008e011819a834709f406686ab0d0e1a5c050828f0d92096c1a982c901e200140cd819983c607a40bd81a508661c3c37b40f1913e0afa066c0cd011a17e40d184188073065c050850904b60d742fd85f70e4e16d42ac858f0cba09bc0bd81e503c610cc01c863305c60b84078807305de051c2ab85370dbd065e1b4823882b7211c34386770db207fc0ad86f703320ac427d870103c21bec29b819683c3023c145844b0c0a07a43a7804f0442018c3be81f90fea13320ccc15b0dee211c35586c903320aa42eb82b70e02075c0ef86fb089606c43a783830f961e6432d86970e2e1d5405c41df8e66203a0ebc7010a7214dc37d81b188960c8c0d5c4d109a6117c113419983fe144c0cc80cf0a721d020ccc15b0dee211c0cc844b0c0a07a40cdc04f00f20afa0ccc6870cee1b6437d84fb0e02065e1b582ec82e30aa415b863b0e01056e20581ff02b605c415482b705721c020b8c27d057e227c002800b0362078c03c804e82b713ec355819108fe102c0ff88470a261c042ff86fb02760ad42eb82b1057a0c8c15383bf086e0fec26487ff061d04ee13e82bf113e05ac002800b0362219a067c2bf02ca0a9a00fc6a10d9e046c27d8701003e05ec0d081a910ea066435386f7019e1bb4065828d053a1b2437f850d09d611fc2ff86fb02761474327861104e104ee37b829d0dfe13ac14d869707260e9c1a7835311620fcc17f84370991033e35086cf003e06a437b81a10d4e13ec38080fd0d0e0d94194829b0d2e028c067413386ca11fc41640cf851a0a7436486ff075a143441040b7853a1bfa00fc6cf0d42046c07e81e3026609d408186ed053a1bfc27d87010d0e02dc3c7801f019e22ac046874704fa0d9419486ad00ce0aa42f2807900fa171432b838106ae1f2c1e383fc82671b3c27d86a101fa002c0038179053209d4146829b019e04cc0fd806501ce1d1a099c0070016046c35086cf03c6079438082eb08c2118c0998749056a175c15e830f00fa133c37d84511036109c1a483fc8267046c35081e301fa039c030804e82570dc4427411b845603f434386a10d9e094c123867904a21bec35382b5087604ac3558133115609f406b813f026a0dac27d8701094e206c41e860d10661bdc16b811b0276136c186849b084d04ee1fd83fd077a0e02099c253048e1a9c1288679045606cc0eb81df0df610ec09984fb0e02206c253815b0862186c30788330dee04ec26d830d093610a209dc4230a4220141eb83fa82671bec21d86ff10fa11ec442874082571a8436782530df610ec12386a7045613ec380829d02371bfc23d86188207032c13a40ff83e205c2010c4f3004103f635080110d9d03ee24d848d001903e600580650382024409d827c81ef04cc04840b389ca137414340b18646020a024c32307fd00d61918450804b00940244027856a1fea010c25b1051006e16684810821004e0b483770219004600d817b038a009c06b80e101c619e4010835f01fa004436c867710ea1aac16b86f7080210dc05984f30dda0ddc00985f902de065c35387bf0e020f34373858d0be617dc307858f0b22104c185884105e210ac23886ff095e0b0c151829309be0874364825f0132044c2b0401380221d04008801b03461a9c009802102f6009c06b835f01c20b5c37b80b30dda0ddc0e288750d5619dc36c80fd01c619e437385fb0be61704307830b0dfe0a8c14982bf043a1b2415485d704b601a42a24011804e008407f80fd01c619e4070801b06f61efc05880350356066c2e38010806b009c071802101fa03fc05886790f7e0dec1bc835f01ae006c0bd804b006a02ce3b7882b013d02c633c824304ee0afa04fc401086e088a010c4f90041012e37c881b0de90086010804b093a1d1401380f702be05a4070801b038a21d434b86ab09f62044380836110361bb437d844b10bd008601380e1003605ec01080f909f217e40cd86f7103e0864376404b804e09ec45f40278e8e1274025810b00361d1c24e802704fa075c15f402789f2027c1bb86ed0652006c3a3849d0096040c27d87010cee1b641af809302f60aa42eb82b100d21b2401386fb00d61bdc0d481a503361aac3ad86a70162096c34b826f0b5616cc2dc85ed0cb21512013c5d704a2006c3a3849d0096040c01383f30f62082409581dc813f13e400d8747093a012c08184fb0e020df440d83470ed202fc05a86fb032e066c3a486a70dee0aa415a82b105720f6c08d86ff0f3a1baa025c01b03b201342eb827c806b164c377401b81f6230c02581030126042c45c81b3006a0dec1bb809f057607ac00d80b30df6112c42486f683bb) (ReplayFast.packedGroup 6 0x14243378537094e178400f87890fce00e43d7866704220ab40c1807501a303440dc410789f21a32081c2a100ad01162c78591008903f61ab835d065e036c32540fb865a0cac38440b9842a10b2022c0b9008a15742cb40f78a1a0a1c44d811481df099441b868681cf0a8c3eb40d5803a1b02068c5950aa5032625e80c9097503361688708819301d411d40bd90c61fbc0bf87910bb502e6215842f042606e2052c50509461cc203fc36b070e0d6c1ab858701b60c2203cc40b08a5019e1db875680b30ef43ab40578cea1a9a01dc4910892086c2af403586ee041a00fc53703bd0076350811b0d9e007c0de801d09f61c0401a8881007605ec0d081d903b606a40d386f7016e17fc15f86fb0bae0a6c191830680771b3c350801f037a00d427d801d0376046c07e868711021c0414e86ff0a06040c376836506520a6414d86a70d2e04cc405882d0dee14dc23382bf0df61c442eb403589f61c0400e86a1003e06ec367829d0dfe00d4081839f0dd900d614e86ff036605ec0d081a90d4e1bdc2758714803b13ec00e40258f5a1b2200ec6a101fa046c367801f004a1bb435581bb037a1a1c3808035003a112c13c802300ae00ec33e819307860c9202bc02308961c0401d82bf00fe064a01dc6ff0a0621f4343836b07060f3429c81970d2e032414880bd01721b24411839304b605ec3dc83e50b5e192407788a0803b1c0435581b30cee1b6437b84f300761bfc15182a105261a5c35386c90142064428687ad0b56187c05084f303221eb42d8870b0b6615542d585b904b6100421b86b7003a039c23882f5022a0a24143820105521fc4091403b88021c040de80570a720164047803a80b30dcc0a78811080500d6350811b0d9e00d400f405784f2008a01cc81307bd009635581b30d0e1a4401c86ff004a1bec27d8701117a0dc405386770db2141c02b8697053e1a9c438847b094e029c0ef880f05560ab432786510bd2169437183a900b2192c11b843b0979016620380a480af140c25380a70a62202c30d84e31075009627d870100721bfc34386ab037a0e7c3808503014e220415f85d7056206c419186c90dee096c2008371086e0b3c01280e7075a00ee06686a6804b1bdc167843704b6009440c845a80731a4419986ab037a1a1c01d82a301a20a84353805700460adc01c405789f6029c14986c905421a9c02b82a30d2e0ccc0de803903260afc03f8067026a016437b8491084603dc16b40598742064406a87ac80af096c219844b0dee100416780e680731c0414986c905461a5c33b86d90552175c03480390dee112c33e849103260be42af403b89f600d60de82790df61c0440d8023806a1dcc15f401f8d42046c36780fd003e008c37686ab04ba1d6c02c85d70d0e03ec15482b705621b2415086a700d201e4355825b0e0219dc36c826f0b5616cc15185b90d2e151402b82d10076152203cc6a102361b3c00f86ab00461bb407e825d0eb6016434380fb024a1bec1b882a9056e0ac43648701094e143412d85d700d219dc36c817b03c601e403e82a10d4e063c40d82a30d2e15142de85bb0bd2196c29983c707f6049c1c984e310a5049e1948570824b0ac4364825b0bae056c37b8401086e0b3c073862681f71aac15886c904b60adc2eb82a90dfe0dc407d81250dee100421b82cf0e9a05ec0b581e4824b112c0d881d703ca05ec09c40fb8dfe1c0437d88bd03be18ec353865b0a620332047c4370bc10166343827d01ae0d9402c82a10dfe0a7c34b87430d590166194868706ca13ec380808f0d5619dc36c86a702760afc07d81450726214c15182930bca17bc34b86c90d7616d42c48409080e1eb40938125031e016408a413b89f61c0437f850304fa035c355868706b2023c15f86a70dfe1a1c1b2889f02ca002c34b82a7105a04cc145846708f61bdc11088970df503ee27d827d0d560afc09a889f0526148c07d867d0276125c1ed839081f71b2400586a70df6008437b80fb091a0e440fe831107b608a443b416b88661bdc20082cf01ce1a9c15086ff004a0eb406640e783221d32012c509086619dc36c86f708a210040c582cf096e103c22d874d06560cb4237847d0909008e00f86a10d9e046c07e868700461bfc01280e702d503c6078827c82d709f415f8135113e019c3208005106a013c0f1816b077a22b428f82ff10b505ae09a82a302d9039e34380250dfe00d4030827d02d60e0c32080e7000a207a0b5c03502b6230437d403582d60afa012c6ff0d5619dc36c82a90bae0adc15880690e021b24012803505461a5c15086a700721bdc0adc44b09221df426940398142096c20084f3032210dc137801d114e16aa01ac2b70e02206c37d402585621b2412d82b70e0214342eb82a902d60a8c15086970d4e028401a81e303d2009437d80210dee106c45640258646020c01281dc806b0ef4380807d07fe0fec1af83c7115a119c01a86fb0cfa1bdc27981910b3a1ada01ac4a70a66198432f85d50b2207e41ab4023803e1aac35086cf023603f434386770db2211c0ad86a700460aa415a85d7056e0acc15880690e021b242818171033205ac14f8697006a0fec05083ff078e0d7c18782eb007212d406c80db0346079421986330aa608ec0f5857903ae1bec25384790c6a07e6271862c83d710cc33b86d90dee114420087d3099e)))) (q (q (ReplayFast.packedGroup 6 0x19bc01680290a7204e40dd84cb09421882014c05b0dae0dd427c850108921af4338805b0dae13dc1ba8501089200a41df839308661e8c27c866f005a13ac20080c303fa00ec09381df02661b24095847d0d321a340c680a10f5a1d343ac85ab05a61c4c10a412b89d6143c38e80a10d15030e28186a50d3100a61a6802905ba0b9c19083f5026e0ffa02dc02d0cde140c338805b018605ac27c8437025622d20b5c47f059e13b40538191018e129427384e30e1a190a063c19108fe17bc2f585b50e16105c32140c380b60b3c205867106e200b4276866f0a26005c0fe803b02d6049c09980a70d92191c2f285ef0b8a1b6c2da887907aa02540b985fc80b7031c199867100b607ac02d81fd024e05ac01d86710272031c2808371005a19bc2818693065220b443084670186077a02dc6b3018e0dc4199802d0cde140c27b821b0abe119c02d882d0359016e02d843f09f205b434c867109f209940ef80a709ee086c06383330abe121c280802d0cde140c289817e80b719c40638501066600b433785030a2613dc0c98265014e05b435984f90436157c233848703be016c0bfc2530d1a18fc1488165076a1b242c580cf03560c7c15483eb0b56156c1c8405b814e0dc427686690d1a1e9c0bf863f06520a443cb805b070a1d9436485b301b20ea43ac85d311321d4a0efc01702e620c20b6c0a70ce2031c2808371005a19bc281816d0d5a20b42f784670b6a1af4061825303be1a7a0b6c02d06e20ccc337850309ee05b20c9c193035b19c409384f91165064e063802d09ee13e41b883330cde140c35e816d8436157c233882c818f1124359844f08660dc40168671059e031c13680a70d3619940b6816b02661a2c04a86c882db029c20082cf032211fc3a684e710d9031e167844f08660dc4016866f0a0619c409381fd08fe1dec30a85d30256031c0adc29b0d15031e02182e081870fcc269403b8ce207f40998547024d00b63c3867102da00ec20580c3002e072427c805902061b5c016809f0c2a17b40ad80c682db05b427c8699002e05ca016c191005905b601d844502da030c1ba86d7002e072413680a30802049c0fe8189035905b627c86c30ce2031e151868c8077030c27b86b3089213e4280837500761b0a061c0c3018e1e1c35984f70075031e3c380c3018e140427c84490d79031e061816d032612dc33882a3002e031c081852309220f2c1118682818f030c25b83b7068a031c10f4223853a049c0edc18703b5087e27c84ff08421af20c9c69f042619f424888168187030c10f87870dae08440b6c671002e13dc227825309f20a8c09a818b035605b40c9421f81860ccc00b837f0f46084627c8698841715b436440c3802e18e427c86710186049c0b7c29d0d8505ae03a8670818706343c380e703b6041a00bc4f7002e112427c850106f61c64337803b0dae0e7c361404588fe1352016c29d024d001600280330119005e25b801706f619c43d18501086600b445b82a9043e01142eb80c30d7a1a64093820b03f9011600b837b0ce205a43d18501005a22dc02284f706460ff442583fe8187175c35e82110d3101160308814805b05a427084c7024a0ff200bc0eb09ee030c0b586c909f21b1435e86990a1a100421b87a306be0de436b84f1059e0ca41e6802d11121bcc0eb80170bee0984022416b8ce213dc099828d0526049c27c86c50d7a1b0c200816e818705ac093866f0ce2030c3f9813309f21af420082930d8605be29c808e82d719c4061828d0fe5030e33784f90a1a1af43348401086e0d9c1e6816b0d720de43a88109024e024c06180b504b613cc0c6874d04de17740eb82cd05a616d40b782c3095a1f6a0b5c36702d508862e280fc843b02843b14219887e10aa10ac401087218f4315842b036a116416142138892113c34f4211831a00b2105c189005b027c30a85d30c1a1714167821906c60ca4444837b05be0f8401641ab83560afa104c1730039000e00185b684030cb404d833c81eb0fa43e480f483ff13ac20a41fd83b219c20d6c4f1059e193202bc1ad00ad033e0ff80ce83f708fc02b41f983fe09620fbc1ff0ffd07ae3f5805683d3092c02b405d83fe01720f2c1ff093d078e1528056834307fc0fb419583fe0a9a089c48b00ad03ee0d08056807f00fc34a409589ea14241d6833b0bde17a42da864f01f61eb2045c26302260254198808b0bf60d6a0c2c37b07fa0fe417c830c81f703ec206873a81f717a432785e5030a065427a850904b61cec127846f08fa03ea0efc27f10b9077633f86fa83b7053c28b410d858e0d42046c10b011a04320ecc29900ad06b60d6803280bf017c11e40bd8e2e02f200dc3150035075e274835682db018c032816c839318e434341bd8896157a0ddc49500ad06e622286f68363140c29c814f079a0da440341a789d6140c23f851c833b067402b41a58f3e09a20d1c235110d06660d28056831f134417d818b844a0c920bfc0430d3101ce203845c80df01cc0374171824e1aaa0b5c1c90f79056e051864682b317d41f184d90bb104ee3cd85628273093402b413587861eaa099c28f00ad049e27c86a8824b01840ac8824824711dc08dc29700ad007e23a84eb0a1207142008435003e160c32486510e26195c2d2866f094e14bc255863d055a032203ac29f00ad007e21a840108ea) (q (ReplayFast.packedGroup 6 0xc3a0c0c3d9115d03e615b88ae814b14d4457408588d60292017c02f0109036621e81a28117036404540e581ca03e20bfc3651059048e2768122825b0d8c3b04089811204b2092c27f024905ce00b848e82db005c1dc407583fa01d2002c4f7000905ae246846482cb19dc00b867282c71a1c00b868482c31b6400b86d482af02a404c870882ab13ec457413d8142039a092c0a110b9048e1d484830a29037e0c4840503e209840c085690396080a063c4e104ae037a04fc377012b0ec41a7407583b21b3a026c87b02f217e2022c447002e06e2015c017005616ac02280ab00b61b3c03a8291041501162f286468057005c16780250dfe19dc36c804507260ed402d80ab00561b3c09986c906c60252015c0ab09d611fc0c8802b018e16c41a0870b0f05011600b809f0d0e171402686c90fae05a402280e98522016a022c017004a1bfc02283c7111101161fc835f008a04ca026c0170d9e096c00b80250dfe13ac026856d04d602ac083404d802e009437f82cf009a0644074411b89d60ea423e851c81d316cc2f684eb00ea016c1d680ab01d1027e00b826d01a901362d8870b013d009602683b30fae0a7400b811b020619f4151805b0eb61bdc0b886ed032202ac32385ef0b6a0a4c012411b809a0ecc33e811b06ee019a08dc7d7009a0a4c151805b115a119c1d9829d0206005c33e81c90dee05c436480a109e606443d685b10e161ada046c01701de09fc046410983e207cc384404d802e1b3c00b804d0866125c084825309a60c8430588ad086e046c37b4109802e2234026c2a3009a016a047c88107e212c2026c08f0212013208dc48905d206f2084c489115a005c1b186ec81d30ca41a0404d8f420a740478489115a005c37681710eb602ac02686f7020603a43d6817b030e095435040e98912148c1c985b30bda1eca026c08f091222b4081817104b6005c37680ab03220132047c0170c160f043d5408d84121b0203dc0a3071101e610886a080d7138445b404583220112026c2cf09e609bc3a685b309c617b441c402b8156210a002c017000a077200fc5b50f590016015804d115e007c002802b00f21b2403d81e300b602ac035407b880213c4419860d06521aea03cc02b115e007c00284f10506048c08d87e1103a064414a8126809b049c025c29d0fad00ae457881b000a005c1bd850100f200ac04786d0805722bc00283df0c9e11d40028891003d001600b81dd000a05541bd4005802e077445780050a6e00ac281801f094e012c36680170a02114c00886f106520d8c31a83c7030a0134046884480cb0a6c02d404b915e129c29b8503003e005c21d804b07260eb402d81610ce21cd427c83ff07f20c4c1e38125061e1cbc173847b061a04cc0f4404b89f21abc4578537003e13b4281804b078e1b7c32d87170a31012e0b484f9002e06141fe806100fa1f72019c87100b500ae00f8005073e22ba002c8af000a206c0ad40218546016a002c7d70f0e13e400287350d7900160b48017020600ac01980e9011a0084002403380ca04f40fc8022805705a424c810b0043018c03d802305261eea00fc8a506f2007c0e28017115e19c401984f91105007e45286710056005c0ee801f02060a4c364802106f2005c0ee88af103600ca010c37909f2005c39a810900b2024c010804a803f007c351808f80221b0a015c3790055007e4578017003e0de42c9837a803f1f5c457815702b614dc281801702d200ac277801f09f200cc3e18735103e02d44228185078e1b7c32d87170a320e4c1a684db07fd007e0b1802b04ca22bc0ad85370d3a1cd4374801f08021b24047813282c7055c0e286d7006713e42808169002e114c3bb8163016a00cc08580e900c204940c240338066018403e83ff07fa0ec4187416382d2004c1a780330762018403e81e08057140409388a5018a00aa0adc01703b9055e00b81dd02ab206c4574137862a192a095c6510b4a0c6205fc0bf00b5041e03a805a81cf039c02d40fd877e016a05ec4ef0b4e02f2061c16500b7041c34b404f8296192a01dc4eb0a6e11b2016c44d09f21cd41ba83430c02001c0e14029836e055200bc0170c7219bc0168029009e049c0cb802d0cde00a401d8671009e049c02d84010a72023c09986c90186005c0b9868a8187096c21b837304fe0634287844104d211bc23e86630d1e16ac2d983cd0b8a174c31980c280b719c4016866f007610040148539009e049c0478074809f19c414d802d0052013c1d38106809f00b401d81fd08fe19c4275866f005214e428185150c9e194c30886090f4a013c0a2814f00b6094c0ad405b857e0aa415c404f8cde00b401485390e5500ee27c866f005a00a429c83730a0619c401d8213009e0a6c346869904a6063c25083cd0362136431a404f8076084c337802d0052049c35e804f032e1a32027c5010052005c1bf86990ce213dc10d801704a61de40c7818b0356055c0b1804f0ecd00ee21f866f005a00a429c83730ce21af401d805b07460e9c346829105361b2409381df04b6061c2b986690d6216ac2d983cd0c4217142e98633095a030e3cd80fc80b700ec0148671087e19bc016805b024e0a6c346814f0a720dcc28186690d620f3431081590e5612bc256831506360884301405b838a14e40ed882f030e1a342d782910b1500ee3388449087e) (ReplayFast.packedGroup 6 0x40c37f4001821a0004096800d00760052006c12d0002043400a85030a6e100421a800d0e26195c31e876d0c621b7c05c81310c521f9c0c1823701a1005600a801b003e0dd427c80590d85007e0868001002a00140e480ed1149006e096881b0001005600a8001025a043401d80d4802b1f5c37f829d025a1f5c00a86ff003600841de80d5038a000425b817f039205a41bb83f900ce1b0442b818480371f5c37f8197021a000423b80d5046a04b429d8858802b0004096810d0dda0054281853701aa06240f340158dfe00540258170802b000408686ed0dfe050c073400d821a000409684eb08ee19243f4400183ba006c00a800102ca1f5c006812d0a0604342008437003e01e402187a50d4a183430a839d051a1c4c2e986c902fa0dac0c98219011612b4160401f802e05ca00cc18507f500560d18000801b1f5c00b86870002005400b8019001a1bb200cc00100ca006c096810d08fe0eb444981a6802b0434096801b002a13ac00c81b102c5006e3eb8001053a06b200cc019000a1bea00cc12d021a005c00a8019035a13ac2818539074e146432485c501aa01143e384e30ba100663eb829d0001005600080650fad00060ad800102e2005406a81c50df604b4281810d08fe05940b087d70f4a1a9400c8617074e0eb436485b50dda0494343818102d20ddc089400182b606b40b88015021a0644279816502c204b43eb86fb004a0a4c20086c90a1a096c06a843906ce0f3400d81d7065e0064238801f000207c40da85650429007e0ab871e803304340c884f30cda006400f861680330264054825b025a143408681910cda183430b85b902fa168c090854300aa07bc2a282ad0aa500560ad811b02e206e408681ab038a1f5c3768015018603bc23f850f04b600ca00ac10d038a04b429c801501de111401b4015821a04b429c85f10302193c30886fb08fe05940b087d7008a18dc3fc82cd021a11fc09685390be2193c30887f902be03ac32a859f0b46192432b85b9032213cc07486c904b612cc1e780df041e0064057808701660aa415f822b09c2081c0138015111d046e0b881b9025a140c086847f035613cc0b287d701d21b2402282cf0ff2183430b86110b6a193c428811b0a3a0274056833507320b1435d41b98fae00840d6c6ff002e1bf20d5c15b01a9048610281210511060636080170d7d05fe35086fb0b9205c20b9c1c501a904b633780fa825316cc2d885ed0e1604a2061c0fd01860ddc05f812d07fe004c17b886882db041c3eb414383220f72094c10d09e20114167871b03fd044e42b82b100d5043635986f6819b0eb41b8878c80f70dac04583290b5616cc38386bb0bda01cc204807b0e7a0bcc066407f86d6022c12d8329087616842d485ab0b660e6c1d5807f0d7617b43a982d10e7904062bd86e480b7016c1ff400387f6000c26740a5800a1bfa02dc00307fa133c1c58185014900ae013806a8007005c367800302e2005c0804003804a005c37f802b02da1bdc27581730006119c1c98191086e153a015c01707621bb4001805b03761bdc3eb802b010707640b8405b85d6009418181e50fae005c01286ff00060e4c0dd816d0762016c376808302e2040600480fb82aa1b02041c4ed0156003c2d985ed0d69003e42e80d48013005c007800907160ec404186c08013003c004807907260094086400983b20c0c012825300ca03ec1e28101090e002207dc02505d607dc07d8112801f0e4c0128017001e22941d880d5021b005c37f80170a0605b437b86a502e5003e2338025002e12dc007816d00ee016a007c017001e10dc37b400f801e119c1c98025002e1bfc37b85031099003e25b837102c500361bb877480130ec41bb80c50012003c006810c8227112c3ef87950c0103ee0d481e501f50406012806502020ddc1e2410180ca1dd41e240038006005c36040f9838a0072001c003038a005c00e409b82d203e42eb82b5064605fc1fe4083860600940ec8065078a0bac1c681f702aa030402e808300d6038c04d408382d2175c15d81ab0646020c20d83fd020209d204dc169028601aa001c0170d9e005c350811302d2005c33b86d9004a1bfc075846707261b0409482a901f2175c158850306461b240c083fd06be0ddc37684ed065214743b286490c9e16e42f486110b0a0ce437b8019037605b444d805b0156026c0018280830304a407c82b502ff0e2c0c2412982d2009400b86ff06060e4c45b806b027213140718129071606040b685030d4a1bda094c3fd02860ddc094838d0789044e2338025002e044c1d8805b0dda1b040bf81548357175c15982bb0646062c2684113802e0c0c089860a8347005c03286ce8227044c243801701de0e4c01286ff0dee05c435086cf051a1dfc364417f802e12dc03bc6ff02c6140c0bf4041808208cc03b4197853a05c20cac3a10041064e1b582e0810b140c25386df0c6204c41188084825b02fc07e835481eb0dcc021818d088614ec27980a1029e1b942bf80f50af615f41d2860f0c0e11a431283e6810b10f40e98085097e06dc18e864a81db11dc3bd86150ba60b3c21d8371097204b407682e080ff171438987fd00fd04b623b812c823f047c0ca40d3823e034a02ec11f00b9047608f811c80b70ed402d415f82be016a094c12900b5063e29284fc8317149425a41858a4a))) (q (q (ReplayFast.packedGroup 6 0x1c4c0be85d311121dbc01b8089050e0aa429587a90055000e12d83630652041c0c3850302d203ac04980ad013a006c2cc85cd0bca192401482a90566175c15d80690646000c1ab863303ae17ec2f984090b8215042a582870ac6045c3a985df07520b2c3e6400386c60ca428183c707a60f4400f83fb00060e4c0c583390a3a115c16581190c9604242df822d036e085a014c169116e00ac035822b0366038c43981ce803f140c25784ad0a4e1ee4091833700e2192a00dc3630b8a05f4444876f07a600ba006c02110fa1bfc0b48377017e03f404a80a5003614dc21d800c803705a437d83f907fe06141918141027e15ac082400f82e2000434386c1003a003c37f8025020600842e486fa801f05c4360801d108e003c06c8537094e140c343801d008609fc21f86d90cee041c05e861b0b9e196c296836b00362022007c6c102e2007c34380a10df60004423801d008609fc21f867706d600a40c3800f0f1616cc2d88147029a174c2a8819305c6074417781b70aad00a61b580a1008609fc019813902661b2412d831f0b5a16ac2d98147029a1c4c2e9819305c60c4c17784cf0aae1284451401f908e1a1c0b88001003a010c13f843f0db219dc1b58107030e007c3c582670b6616c42c085d30aa203cc03781d101b600a200fc18706d6010c13f80e90d921c842d585b30b6205f42e98551012e064c171803f0bc60bbc16d400d801a041a00dc4c10ffa12a444a400d894e140c23d80610fd20c4c32483f70cae1ca2000c6c102aa206c000836d02e21b6433b800d0d22040c0108195052602ac364825b0a1a006c3608011003a22340c387ad0b5616cc2dc8713072a05f42f6820106760cf416582d109c604242a1874b00820a1408880b90aa5006e0b886c904b602ac37d836d0d0e02340ed85a10d4216cc00f85ed00e90036000839f0dfd0006376800d031e00e400886770db205c406a8367111a206c1e686fb0002008414981030fa21b240c3825b0c66006c25087db0b6a170401385cd0f36013c04387ad09ae136410c86d306ad021e12d80a9013215142a082ad0ac5013e0da840901fd009e2e2871306ae138c10c401b826a000400d801101a205dc01384e1099e0c9403e806302ce1edc0d08175010d00e6006868702e2037406a400d8dda037c02780eb02e221f405a86770db21bfc06a85030a7222341b383cd0c420f2425784ad0072161c2e1800d0d9203a43cc840302920aba006c5030a720f3401c8621095a12bc1e4800d01cd00e624183a3062a1f8a006c25b0c4212b425783cd0b0e14fc2ba85cb007216ac2e6800d0f360b8432581cd10fe0f3a01cc3cd0b72171432b812f06ae00e437340e784b6061c29c8721034a16ac2d983a30b72195c2e98587025e04ea05ac17110fa19dc36c86ff0a0614e44468367079a188425784ad020e0e9c2018159079205440a48136809f05c405a80df01de21f433b86d90dfe1a1c06a85030a720dcc021888d01ce024c1c183cd0c420f2425784ad069e0e4c0ac83e5062a0c6c02740e7830e099c3c585b10e0e054c0a585510c9e07441cb81b70a9902d606f817101de1bfc34380d50a72041c10e8100807b02d401e40df81f2063a06ec02103b6040a030c47b0f5d012e02588a8806f0b4401b405b80c20c8c12b805a803f007c0ee40018cfa0002068c16b000101360268000805b00b400040c99006000202bc0570001030e0cc80008183057400040b5833a0002057c7350001029e0608000801b003416a40a585b2000204dc87b0001021e437800081070bf400040758f020002036c3010001019e212800080bf06bc0004059833e000202ac4930001012e24d80008093107c0004045883a000201ec423000100ee2138000806706ec000401f8896000200dc491000100560d48000801b102c000c0010fae040c00686d9000a1a0400081fd024e1b743588045003500363eb800102061f5c0068005021a000401d81d902e2006c0c6803d025a04340b185ff003d003600087d7001a0434000812d0fae00ec0ec81710036063401980150a0614e41d3866b0c26192432785c50e261844336847d05a60f3410a8770808b04340c68033002a04b413f8440807b0434000812d0fae00ec0ec817100360634019801504fe110433d80f5035900ee09680151036060201cc33101b900de01e82e0803f02943444015802a2294000810d003e07f409380370392029c25c815a806f001400fc7d70002003400f80d4806700040b6401f800201d40b887d7021a13c436581330d92041c05583ad02521eb200ac7d7006600140b48377003e000400680370df604e400a801f000200cc002800d030200de096800103b2001436585ff021900ce0008083006600040834033821a007c0c68045025a00cc28184eb000200dc0b0816502c609fc050804304ce16ac2d985b10b7215542a8870b03aa074410681330d9200e41d7839d080209c40da884108de045417281f50e9500e6370805f029a01b201bc10d003e00cc0e2812d0a6e2274077827f0c7100ce000800d09f200040194035816a038401a401f8002007c3eb801b0067040c361401f83560004096810d08ea14dc3eb801b03b205c436081330fe6162c3f68435094e00e43f386490ca200c410685b90cae169409780c8803713e400e4015916e175c04d8048801b) (ReplayFast.packedGroup 5 0x35c27284e306ae0f1c29580b30ed6043c0f68739009a026c2fc81bf04ea22040078009069600ea007c0050002002c1fc83fb0192131c1f94007800a002c2eb82bb057a02c2002c00b02aa002c27c800f002a001400a8003074e000400585390a06004403c80a7087e0d9c1e6881b0c420e7c00381590df6128445286030c920c4c062872306de09d40a284670136031c2674015801613e400080b70002002c0328687029e0dcc06a85030a720e9c39580070c05004e036805c801f02dc000400b904e002c0b780008017002c0c0843d00021b040fe800d88f608d430c400b8016000403c8015005a1b02005c53900060e9c0c0800d00161f02006c1d90001000e03280018002000c337400b88f604aa001c003000a0002001c1c9000213e40068001024e000c005800f002604f40108017003220bc35c86690d6200b427a817b05261fcc03d87ac8033002c0008127001a003c00980210b921a6400b8001024e000c00584a7001e004c010813d087600b40bd82670b561c4c334888b0d7213d4149807f0fe5005e0058001024e0034001800f002600842e48375015e1a62009c7870001003e006800b0876129c0008003024e144c28184ef0a6e11ec3e78061110a192418e822b045e1c4c32b86df0c620aa409880cf050614f40188430801b072400081030f0e0004001800f024e003427c882e801f030c016400d801614dc0008127001a041c06686d6801b0724000800306ea041c05784f90206002c09386c3105e10ec27785370d32010c33486b1017a0dac30d859b0b9e18bc32d87fd0a161f9418b80848017056c0004003800213e40014007879a171438986570fee0d74435875e8007000400b8882800303ec0b886d90cee000400786c1003a10fc00184b7094e001c0c3800b00420a4c364825b001a1bb43ad80ab0f5a16ac2d9870706520d8c2dc85d30bda01cc3928027006e0bcc29480f6801b012c0b48377077a0ffc186807d00c60204085827b0045002e37f887d01b1001e00884b708aa129c00e843f020604cc37f887d0d9214dc00380350016024c3b4803d08ce1c1428881c70965002e04f80130182015c023803d0bf1001e29b8503094e007421f86d90cee1bb419483630c6a1304392850b07a619243c888650c960aac0db872c8007003c3608011000205a40b886fb004a000c006811f056222dc015806b048a095c0e080e310ae002c003837701a61f12006c02502d200cc09c88b705660ad42eb832300b607ec1bb818b05d20bac1e2801880071bec01286ff0a0621f400e843f01d61b6433b800d020e03a437681870d920d8c12d800307aa16ac2d985b90b8a)) (q (ReplayFast.packedGroup 4 0xc06c81dc800b13b437640038a06001c0048001000a000c0b480a7114a13b41d6832906c6003404982730eca1f5423383c70076020c02883fa801b0014000828d02d2000c0058011014e13e413a809b01c2031c072883f01220fcc08e838f071a0fea004c0050002002c06287df06ee00d41a880590c39001e0058155001613e4343800906d6001a004c0d5087e00040ec800d0df5001e06a843f0db219dc343800103b2000c28984b7051a1b2404580070dda13b403b80a3075a1ab43ea848308e617942f583d10bb605f42c780370a85001e000800700be1c0a003c00101aa1a1c021843f038a014c00781b3002e17340c982c9001209cc05d803b0026019c00384c30029005e000800b051a1b242dc85c5001209cc065817903da004c003827d01ae1f641ae835b0a56139c3b540138002004c0ec401581e2002a004c0050002002c0ec8275013622ac270801500120eec1d8805d0c16001c04782be802b002c0008275000a0d3c1a983f3008a0124269400f801603540e28053000a00043438043087e076400785990b9a064c164801504e6032c05d803b00ce0154261805d000e008c15f889f0eb90056002800103b209d41a8817b039e08ac1a983bb03360174003400f80020014005828d0d92035421f85b90b8a1c4c28d842f0862) (ReplayFast.packedGroup 1 0x7d700020a7400187930015000e00581550016000400384f9001200140ec801100f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h32 h36 h43 h51 h60 h92 h94 h100 h122 h123 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1086,(R u57 (R u51 Z2490 51) 57),Z3756⟩,⟨(R u71 Z370 71),(R (R (R Z1417 u27 27) u32 32) u60 60),Z2772,Z3946⟩,⟨Z587,(R u101 Z1938 101),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4166 u60 60)⟩,⟨Z868,(R (R Z2273 u100 100) u107 107),Z3437,Z868⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1171 71),(R (R Z2588 u113 113) u122 122),Z3791⟩,⟨Z452,(R u94 Z1541 94),Z2806,(R Z3996 u60 60)⟩,⟨Z657,Z2051,(R u94 Z3204 94),Z657⟩,⟨Z901,Z2342,Z3524,Z901⟩⟩,⟨⟨(R u36 Z160 36),Z1213,(R u36 Z2659 36),Z3854⟩,⟨Z480,(R u37 (R u1 Z1666 1) 37),Z2888,(R (R Z4047 u27 27) u60 60)⟩,⟨(R u71 Z751 71),Z2142,Z3319,(R u71 Z751 71)⟩,⟨(R Z966 u115 115),Z2369,Z3596,(R Z966 u115 115)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1253 57),(R u101 Z2736 101),Z3885⟩,⟨Z522,(R u36 (R Z1842 u35 35) 36),(R u57 Z2925 57),Z4121⟩,⟨Z797,(R u43 Z2224 43),Z3382,Z797⟩,⟨Z1006,Z2437,Z3689,Z1006⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u94 Z1119 94),(R u57 (R u51 Z2503 51) 57),Z3762⟩,⟨(R u1 Z398 1),(R Z1472 u30 30),Z2781,Z3958⟩,⟨(R Z596 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57),(R Z596 u92 92)⟩,⟨Z877,Z2299,Z3458,Z877⟩⟩,⟨⟨(R u65 Z70 65),Z1177,(R Z2593 u122 122),Z3816⟩,⟨Z457,Z1553,(R u51 Z2813 51),(R Z4017 u27 27)⟩,⟨(R u94 Z688 94),(R u57 (R u43 Z2067 43) 57),Z3221,(R u94 Z688 94)⟩,⟨Z905,Z2346,Z3550,Z905⟩⟩,⟨⟨Z179,Z1220,Z2684,Z3873⟩,⟨Z484,Z1712,(R Z2906 u128 128),(R Z4062 u60 60)⟩,⟨Z762,Z2158,Z3325,Z762⟩,⟨Z973,(R u43 Z2383 43),Z3620,Z973⟩⟩,⟨⟨Z334,(R Z1310 u30 30),Z2754,(R Z3905 u27 27)⟩,⟨(R Z545 u107 107),(R u101 Z1892 101),(R (R u57 Z2929 57) u59 59),Z4134⟩,⟨Z803,(R u43 Z2230 43),Z3388,Z803⟩,⟨(R Z1021 u92 92),Z2461,Z3710,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1146 7),Z2562,Z3778⟩,⟨(R (R Z436 u89 89) u105 105),(R u94 Z1529 94),Z2790,Z3971⟩,⟨Z602,(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57),Z602⟩,⟨Z882,(R (R Z2325 u105 105) u125 125),Z3486,Z882⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1189,(R (R u51 (R Z2619 u35 35) 51) u59 59),Z3828⟩,⟨Z467,Z1580,Z2836,(R Z4036 u27 27)⟩,⟨(R u7 Z725 7),(R u57 (R u43 Z2080 43) 57),(R Z3234 u59 59),(R u7 Z725 7)⟩,⟨Z915,Z2356,Z3568,Z915⟩⟩,⟨⟨(R Z190 u100 100),Z1225,(R (R Z2694 u100 100) u115 115),Z3877⟩,⟨Z489,(R u36 Z1727 36),(R Z2910 u128 128),(R Z4077 u32 32)⟩,⟨Z773,(R (R Z2167 u105 105) u122 122),Z3335,Z773⟩,⟨Z994,(R u43 Z2394 43),Z3654,Z994⟩⟩,⟨⟨(R u7 Z341 7),(R Z1314 u30 30),Z2760,Z3928⟩,⟨Z568,(R u37 Z1908 37),(R u57 Z2954 57),Z4147⟩,⟨Z833,(R u36 Z2238 36),Z3410,Z833⟩,⟨Z1028,Z2476,Z3716,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1161 71),Z2567,Z3784⟩,⟨Z446,(R u94 Z1537 94),Z2795,(R Z3982 u27 27)⟩,⟨(R Z621 u5 5),(R u36 Z2028 36),(R Z3181 u30 30),(R Z621 u5 5)⟩,⟨Z892,Z2335,Z3508,Z892⟩⟩,⟨⟨Z141,Z1201,(R u51 Z2651 51),Z3835⟩,⟨Z473,Z1605,Z2862,(R Z4041 u27 27)⟩,⟨(R u71 Z742 71),Z2138,Z3267,(R u71 Z742 71)⟩,⟨(R Z938 u27 27),Z2362,Z3589,(R Z938 u27 27)⟩⟩,⟨⟨Z267,Z1231,(R u37 Z2703 37),Z3881⟩,⟨(R u43 Z497 43),Z1758,(R u57 Z2917 57),(R Z4097 u60 60)⟩,⟨Z790,(R (R u43 Z2193 43) u59 59),Z3339,Z790⟩,⟨Z999,Z2418,Z3663,Z999⟩⟩,⟨⟨(R u71 Z365 71),(R u123 Z1385 123),Z2767,(R Z3934 u60 60)⟩,⟨Z574,(R u101 Z1933 101),(R u123 (R u121 Z3029 121) 123),Z4157⟩,⟨(R (R Z859 u89 89) u113 113),Z2265,Z3432,(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1072 u69 69),(R Z2484 u128 128),Z3722,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1098 u30 30),(R u57 Z2493 57),Z3758⟩,⟨Z386,Z1447,Z2773,Z3954⟩,⟨(R Z593 u92 92),(R u101 Z1939 101),(R u57 Z3106 57),(R Z593 u92 92)⟩,⟨Z871,(R (R Z2274 u100 100) u107 107),Z3439,Z871⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1172 71),(R (R Z2589 u113 113) u122 122),Z3792⟩,⟨Z453,(R u94 Z1542 94),(R u51 Z2807 51),Z3997⟩,⟨(R Z673 u30 30),Z2057,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z673 u30 30)⟩,⟨Z902,Z2343,Z3534,Z902⟩⟩,⟨⟨(R u36 Z161 36),Z1215,Z2660,Z3861⟩,⟨Z481,(R u37 (R u1 Z1677 1) 37),Z2898,(R Z4048 u27 27)⟩,⟨Z754,Z2143,Z3321,Z754⟩,⟨(R Z969 u115 115),Z2372,Z3608,(R Z969 u115 115)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1254 57),(R u101 Z2742 101),Z3897⟩,⟨Z525,(R u36 (R Z1843 u35 35) 36),(R u57 Z2926 57),Z4125⟩,⟨Z798,(R u43 (R u36 Z2225 36) 43),Z3384,Z798⟩,⟨(R Z1017 u92 92),Z2456,Z3696,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z1120 94),Z2541,Z3763⟩,⟨Z410,(R (R Z1499 u89 89) u125 125),Z2783,Z3960⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z3117 57),(R Z597 u92 92)⟩,⟨Z878,(R u101 Z2304 101),Z3469,Z878⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R (R u51 (R Z2615 u35 35) 51) u59 59),Z3823⟩,⟨Z459,Z1568,Z2815,(R Z4031 u60 60)⟩,⟨(R u94 Z695 94),(R u57 Z2070 57),Z3231,(R u94 Z695 94)⟩,⟨Z906,Z2347,Z3563,Z906⟩⟩,⟨⟨Z181,Z1222,Z2686,Z3874⟩,⟨Z486,(R u36 Z1723 36),(R Z2907 u128 128),(R Z4072 u32 32)⟩,⟨Z765,Z2161,Z3327,Z765⟩,⟨Z977,Z2385,Z3632,Z977⟩⟩,⟨⟨(R u7 Z335 7),(R Z1311 u30 30),Z2755,(R Z3906 u27 27)⟩,⟨Z546,(R u101 Z1901 101),(R u57 Z2951 57),Z4136⟩,⟨Z804,(R u43 (R u36 Z2232 36) 43),Z3390,Z804⟩,⟨(R Z1022 u92 92),Z2466,Z3712,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1148 7),Z2563,Z3780⟩,⟨Z440,(R u94 Z1530 94),Z2791,Z3974⟩,⟨Z605,Z2011,Z3158,Z605⟩,⟨Z883,Z2329,Z3500,Z883⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1194,Z2647,Z3829⟩,⟨Z469,Z1584,(R Z2853 u115 115),(R Z4037 u27 27)⟩,⟨(R u71 Z733 71),Z2117,(R Z3237 u59 59),(R u71 Z733 71)⟩,⟨Z917,Z2358,Z3569,Z917⟩⟩,⟨⟨(R Z191 u100 100),Z1226,(R (R Z2696 u100 100) u115 115),Z3878⟩,⟨Z491,(R u36 Z1728 36),(R Z2911 u128 128),Z4092⟩,⟨Z776,(R (R Z2168 u105 105) u122 122),Z3336,Z776⟩,⟨Z995,(R u43 Z2401 43),Z3656,Z995⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1331 94),Z2762,Z3931⟩,⟨Z570,(R u37 Z1910 37),(R u57 Z2955 57),(R Z4150 u60 60)⟩,⟨(R u65 Z840 65),(R u36 Z2241 36),Z3412,(R u65 Z840 65)⟩,⟨Z1032,Z2479,Z3718,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1165 71),Z2580,Z3786⟩,⟨Z447,(R u94 Z1538 94),Z2796,Z3985⟩,⟨(R Z646 u69 69),(R u36 Z2029 36),(R Z3182 u30 30),(R Z646 u69 69)⟩,⟨Z894,Z2336,Z3509,Z894⟩⟩,⟨⟨(R u36 Z156 36),(R Z1203 u32 32),(R u51 (R u36 Z2653 36) 51),Z3837⟩,⟨Z476,(R u94 Z1634 94),Z2880,(R Z4043 u27 27)⟩,⟨(R u71 Z745 71),Z2139,Z3272,(R u71 Z745 71)⟩,⟨Z945,Z2366,Z3591,Z945⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1242 57),(R u37 Z2710 37),Z3882⟩,⟨(R u43 Z500 43),(R Z1760 u100 100),(R u57 Z2918 57),(R Z4098 u60 60)⟩,⟨Z794,(R (R u43 (R Z2194 u35 35) 43) u59 59),Z3341,Z794⟩,⟨Z1000,(R Z2433 u107 107),Z3665,Z1000⟩⟩,⟨⟨(R u71 Z366 71),(R u123 Z1386 123),Z2768,Z3935⟩,⟨Z577,(R u101 Z1934 101),(R u123 (R u121 Z3038 121) 123),(R Z4162 u60 60)⟩,⟨Z864,Z2268,Z3433,Z864⟩,⟨(R Z1073 u69 69),(R Z2485 u128 128),Z3724,(R Z1073 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1101 u30 30),(R u57 Z2497 57),Z3759⟩,⟨(R u1 Z389 1),(R Z1469 u30 30),Z2776,Z3956⟩,⟨Z594,(R u101 Z1940 101),(R u57 Z3110 57),Z594⟩,⟨Z873,Z2276,Z3449,Z873⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1174 71),(R (R Z2591 u113 113) u122 122),Z3805⟩,⟨Z454,(R u94 Z1546 94),Z2808,(R Z4000 u27 27)⟩,⟨(R Z675 u30 30),(R Z2059 u100 100),Z3211,(R Z675 u30 30)⟩,⟨Z903,Z2344,Z3540,Z903⟩⟩,⟨⟨Z162,Z1217,(R u36 Z2663 36),Z3866⟩,⟨Z482,(R u37 (R u1 Z1678 1) 37),Z2901,(R Z4049 u27 27)⟩,⟨Z758,Z2154,Z3322,Z758⟩,⟨Z970,Z2380,Z3610,Z970⟩⟩,⟨⟨(R u71 Z330 71),Z1288,(R (R Z2748 u113 113) u125 125),Z3899⟩,⟨Z531,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),(R Z4126 u60 60)⟩,⟨Z800,(R u43 Z2227 43),Z3385,Z800⟩,⟨(R Z1018 u92 92),Z2458,Z3707,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1135 7),Z2548,Z3775⟩,⟨(R u65 Z415 65),(R u94 Z1527 94),Z2784,(R Z3963 u27 27)⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57),(R Z598 u92 92)⟩,⟨Z879,(R u101 Z2311 101),Z3477,Z879⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1183,(R (R u51 Z2616 51) u59 59),Z3826⟩,⟨Z460,Z1569,(R u51 Z2817 51),(R Z4034 u27 27)⟩,⟨(R u7 Z716 7),(R u57 Z2074 57),(R Z3232 u59 59),(R u7 Z716 7)⟩,⟨Z909,Z2348,Z3564,Z909⟩⟩,⟨⟨Z184,Z1223,Z2688,Z3875⟩,⟨Z487,(R u36 Z1724 36),Z2908,(R Z4073 u32 32)⟩,⟨Z769,(R (R Z2164 u105 105) u122 122),Z3328,Z769⟩,⟨Z978,(R u43 Z2388 43),Z3652,Z978⟩⟩,⟨⟨(R u7 Z337 7),Z1312,Z2757,Z3914⟩,⟨Z548,(R u101 (R Z1904 u69 69) 101),(R u57 Z2952 57),(R Z4137 u60 60)⟩,⟨Z806,(R u36 Z2234 36),Z3397,Z806⟩,⟨Z1023,Z2472,Z3713,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1149 7),Z2565,Z3782⟩,⟨Z441,(R u94 Z1533 94),Z2792,Z3976⟩,⟨Z609,(R u36 Z2022 36),Z3179,Z609⟩,⟨Z884,Z2330,Z3501,Z884⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1195,(R u51 Z2648 51),Z3830⟩,⟨Z470,Z1585,(R Z2858 u115 115),(R Z4039 u27 27)⟩,⟨(R u71 Z736 71),Z2124,Z3257,(R u71 Z736 71)⟩,⟨(R u51 Z921 51),Z2359,Z3570,(R u51 Z921 51)⟩⟩,⟨⟨Z261,Z1227,(R (R Z2698 u100 100) u115 115),Z3879⟩,⟨Z492,Z1737,(R u57 Z2915 57),Z4095⟩,⟨(R Z782 u32 32),(R Z2169 u122 122),Z3337,(R Z782 u32 32)⟩,⟨Z996,Z2406,Z3658,Z996⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2764,Z3932⟩,⟨Z572,(R u37 Z1911 37),(R u57 Z2956 57),Z4154⟩,⟨(R u65 Z843 65),Z2261,Z3424,(R u65 Z843 65)⟩,⟨(R Z1046 u5 5),(R Z2482 u128 128),Z3719,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1167 71),Z2583,Z3787⟩,⟨Z450,(R u94 Z1539 94),Z2798,Z3990⟩,⟨(R Z649 u69 69),(R u36 Z2030 36),(R Z3183 u30 30),(R Z649 u69 69)⟩,⟨Z897,Z2339,Z3512,Z897⟩⟩,⟨⟨(R u36 Z157 36),(R Z1206 u32 32),(R u51 Z2654 51),Z3840⟩,⟨Z477,(R u94 Z1635 94),Z2881,(R Z4044 u27 27)⟩,⟨(R u71 Z748 71),Z2140,Z3317,(R u71 Z748 71)⟩,⟨Z948,Z2367,Z3593,Z948⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1244 57),Z2722,Z3883⟩,⟨(R Z514 u27 27),(R Z1761 u100 100),(R u57 Z2923 57),Z4099⟩,⟨Z795,(R (R u43 (R Z2195 u35 35) 43) u59 59),Z3357,Z795⟩,⟨Z1002,(R Z2434 u107 107),Z3668,Z1002⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1388 u89 89) u92 92),Z2770,Z3938⟩,⟨Z579,(R u101 Z1936 101),(R u123 (R (R Z3050 u107 107) u115 115) 123),Z4163⟩,⟨Z865,(R (R Z2270 u100 100) u107 107),Z3434,Z865⟩,⟨(R Z1074 u69 69),(R Z2486 u128 128),Z3733,(R Z1074 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1102 u30 30),(R u57 (R u51 Z2499 51) 57),Z3760⟩,⟨(R u1 Z392 1),(R Z1470 u30 30),Z2780,(R Z3957 u60 60)⟩,⟨(R Z595 u92 92),(R u101 Z1941 101),(R u57 Z3111 57),(R Z595 u92 92)⟩,⟨Z875,(R u37 Z2278 37),Z3456,Z875⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1175 71),(R (R Z2592 u113 113) u122 122),Z3806⟩,⟨Z456,(R u94 Z1551 94),(R u51 Z2811 51),(R Z4014 u60 60)⟩,⟨(R Z678 u30 30),(R Z2060 u100 100),Z3219,(R Z678 u30 30)⟩,⟨Z904,Z2345,Z3545,Z904⟩⟩,⟨⟨Z178,Z1219,(R u36 Z2666 36),Z3868⟩,⟨Z483,(R u101 (R u65 Z1692 65) 101),Z2904,(R Z4050 u32 32)⟩,⟨Z759,Z2156,Z3323,Z759⟩,⟨Z971,Z2382,Z3613,Z971⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1309 u30 30),Z2753,Z3903⟩,⟨(R Z541 u107 107),(R u101 Z1891 101),(R u57 Z2928 57),(R Z4127 u60 60)⟩,⟨Z801,(R u43 (R u36 Z2228 36) 43),Z3386,Z801⟩,⟨(R Z1020 u92 92),Z2460,Z3708,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1145 7),Z2560,Z3776⟩,⟨(R u65 Z424 65),(R u94 Z1528 94),Z2786,Z3966⟩,⟨Z599,(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57),Z599⟩,⟨Z881,(R u101 Z2317 101),Z3479,Z881⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1186,(R (R u51 (R Z2618 u35 35) 51) u59 59),Z3827⟩,⟨Z462,(R (R Z1574 u27 27) u32 32),(R u51 Z2824 51),(R (R Z4035 u27 27) u32 32)⟩,⟨(R u7 Z720 7),(R u57 (R u43 Z2076 43) 57),(R Z3233 u59 59),(R u7 Z720 7)⟩,⟨Z910,Z2349,Z3566,Z910⟩⟩,⟨⟨(R Z189 u100 100),Z1224,Z2691,Z3876⟩,⟨Z488,(R u36 Z1726 36),(R Z2909 u128 128),(R (R Z4076 u32 32) u60 60)⟩,⟨Z771,(R (R Z2166 u105 105) u122 122),Z3333,Z771⟩,⟨Z993,Z2392,Z3653,Z993⟩⟩,⟨⟨(R u7 Z339 7),(R Z1313 u30 30),Z2758,Z3920⟩,⟨Z552,(R u37 Z1906 37),(R u57 Z2953 57),Z4139⟩,⟨Z811,Z2236,Z3403,Z811⟩,⟨Z1025,Z2474,Z3715,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1151,Z2566,Z3783⟩,⟨Z443,(R u94 Z1535 94),Z2793,(R Z3977 u60 60)⟩,⟨Z615,(R u36 Z2023 36),(R Z3180 u30 30),Z615⟩,⟨Z891,Z2332,Z3505,Z891⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1198,(R u51 (R u36 Z2650 36) 51),Z3833⟩,⟨Z472,Z1586,Z2859,(R Z4040 u27 27)⟩,⟨(R u71 Z740 71),Z2135,Z3266,(R u71 Z740 71)⟩,⟨(R u51 Z924 51),Z2361,Z3586,(R u51 Z924 51)⟩⟩,⟨⟨Z264,Z1228,Z2700,Z3880⟩,⟨Z493,Z1755,(R u57 Z2916 57),Z4096⟩,⟨Z787,(R (R u43 (R Z2191 u35 35) 43) u59 59),Z3338,Z787⟩,⟨Z997,Z2412,Z3661,Z997⟩⟩,⟨⟨Z360,Z1384,Z2766,(R Z3933 u60 60)⟩,⟨Z573,(R u101 Z1932 101),(R u123 (R u121 Z3026 121) 123),(R Z4155 u60 60)⟩,⟨(R u65 Z849 65),Z2262,Z3427,(R u65 Z849 65)⟩,⟨(R Z1070 u69 69),Z2483,Z3721,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1169 71),Z2586,Z3789⟩,⟨Z451,(R u94 Z1540 94),Z2804,Z3993⟩,⟨Z652,Z2035,(R Z3184 u30 30),Z652⟩,⟨Z899,Z2341,Z3515,Z899⟩⟩,⟨⟨Z158,Z1212,(R u51 (R u36 Z2657 36) 51),Z3841⟩,⟨Z479,(R (R Z1657 u92 92) u128 128),Z2884,(R Z4046 u27 27)⟩,⟨(R u71 Z749 71),Z2141,Z3318,(R u71 Z749 71)⟩,⟨Z954,Z2368,Z3594,Z954⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1245 57),(R u101 Z2729 101),Z3884⟩,⟨Z520,(R u36 (R Z1839 u35 35) 36),(R u57 Z2924 57),Z4102⟩,⟨Z796,Z2223,Z3372,Z796⟩,⟨Z1003,Z2435,Z3670,Z1003⟩⟩,⟨⟨(R u71 Z369 71),Z1408,Z2771,(R Z3943 u27 27)⟩,⟨Z581,(R u101 Z1937 101),(R u123 Z3086 123),(R Z4165 u60 60)⟩,⟨Z866,(R (R Z2271 u100 100) u107 107),Z3436,Z866⟩,⟨Z1076,(R Z2487 u128 128),Z3752,Z1076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
