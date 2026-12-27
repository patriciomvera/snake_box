import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2398611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543371820) (lf 57349) (lf 57349)) (lf 125905692565637) (lf 12544200348022960848916) (lf 8255266875)) (node (node (lf 918820095555379332) (lf 15302516836) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 53332555767885) (lf 3277079)) (node (lf 30238247673875) (lf 12685107373) (lf 15504023779) (lf 3539285)) (node (lf 8117414157133615939732) (lf 15637979273) (lf 17114718439) (lf 1695879))) (node (node (node (lf 1089541) (lf 14362001460) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 48934106488855) (lf 8389500989)) (node (node (lf 3288473609) (lf 139652339056726) (lf 3288473609) (lf 3288473609)) (lf 3959840787) (lf 139103322218709) (lf 3211559)) (node (lf 7896026205551422750854) (lf 1499295) (lf 1099005867797004452) (lf 3539301)) (node (lf 53328528777241) (lf 1925315) (lf 1007699) (lf 10200973336))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 128105521160357) (lf 48934106603545) (lf 1040481)) (node (lf 12013707411) (lf 1396180759362289702) (lf 69825364451415) (lf 3506485)) (node (lf 7969822186296669536392) (lf 581699) (lf 9076870067985174806694) (lf 3252619)) (node (lf 15100813465) (lf 909391) (lf 2056403) (lf 100066027552796))) (node (node (node (lf 9740061023700435124228) (lf 15033172035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 129205167038635) (lf 123709622493337) (lf 3482023)) (node (lf 29139004465157) (lf 11585104750433446281242) (lf 106389051217826615441096736) (lf 3211591)) (node (lf 1286173) (lf 14295801989) (lf 7315742763) (lf 3441023)) (node (lf 29140078370853) (lf 6107603027) (lf 7986798647) (lf 102265856147496)))) (node (node (node (node (lf 286739) (lf 123156845821996) (lf 286739) (lf 286739)) (lf 1026915284114751620) (lf 121510330785941) (lf 16980599003)) (node (node (lf 385041) (lf 17046683727) (lf 385041) (lf 385041)) (lf 16040452263) (lf 68725718556749) (lf 3522841)) (node (lf 47832447049751) (lf 139100906021037) (lf 15504007331) (lf 3277149)) (node (lf 2080595991) (lf 1044953874094915720) (lf 140203773452463) (lf 15033171975))) (node (node (node (lf 4630585349) (lf 16912449588) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 103367511405016791359471638) (lf 139105000128700)) (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 12550824083) (lf 139103322218653) (lf 3522857)) (node (lf 10330320810210796666888) (lf 17114292407) (lf 1099005867796758692) (lf 3457383)) (node (lf 123705863954589) (lf 6241755205) (lf 679987) (lf 10201194520))) (node (node (node (lf 319495) (lf 116560715481146) (lf 319495) (lf 319495)) (lf 1044936279962468488) (lf 6510288981) (lf 3187075)) (node (lf 7748434236364146507923) (lf 12416639127) (lf 140202833862875) (lf 3424567)) (node (lf 32437673631771) (lf 1630403) (lf 7047274537) (lf 3449251)) (node (lf 11208532131) (lf 1958095) (lf 1728691) (lf 10469629980))) (node (node (node (lf 10268844169) (lf 15436636262) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 6241869851) (lf 3178761)) (node (lf 117108257235091) (lf 9224218816401005428890) (lf 123709890896033) (lf 3162443)) (node (lf 85837127537679366701088780) (lf 8412670172895966150788) (lf 1126030764498763946) (lf 10470088732)) (node (lf 55528894308389) (lf 14698586323) (lf 17114783927) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 139649520484396) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 9003002018649834406084) (lf 17114816699)) (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 105181121531399715726917660) (lf 3326235)) (node (lf 100615582834835) (lf 16980091037) (lf 57731139264549) (lf 3408225)) (node (lf 1302683) (lf 876621) (lf 1949928) (lf 15436144742))) (node (node (node (lf 9463472261) (lf 12214460470) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 8191327264458147414166) (lf 139104597278908)) (node (node (lf 936836693155217544) (lf 138553901154406) (lf 936836693155217544) (lf 936836693155217544)) (lf 1387141674136125460) (lf 139103053652125) (lf 3309867)) (node (lf 84122774184073) (lf 17114259615) (lf 108203214755541699262988326) (lf 3178861)) (node (lf 88521223381137) (lf 14832771277) (lf 2007267) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 58827026571307) (lf 12691792317210438565912) (lf 3252619)) (node (lf 46731190509587) (lf 12416639129) (lf 140202699612375) (lf 3359035)) (node (lf 10404368998033204142098) (lf 55531042086981) (lf 1908967) (lf 3187075)) (node (lf 8338730055520019054755) (lf 123709085556881) (lf 16443547861) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 90673421238059478307602444) (lf 14832853203) (lf 3244303)) (node (lf 117108525670533) (lf 68723570860085) (lf 1013431976446263456) (lf 3293515)) (node (lf 86322065875085) (lf 15503909063) (lf 13429788191944845590604) (lf 425991)) (node (lf 55528357404677) (lf 1744981) (lf 860249) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 1597492) (lf 1335443) (lf 1335443)) (lf 30239724199971) (lf 9003002017000365523092) (lf 8389615725)) (node (node (lf 927837191354318982) (lf 123159664394326) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 139103053766869) (lf 3522845)) (node (lf 118209782161559) (lf 1532079) (lf 13134568226422340206628) (lf 3391845)) (node (lf 1826975) (lf 1679555) (lf 974947) (lf 17046757502))) (node (node (node (lf 10000375941) (lf 123157516910646) (lf 10000375941) (lf 10000375941)) (lf 57727112241161) (lf 9076798001593970114710) (lf 17114718431)) (node (lf 1812127763) (lf 1499191) (lf 9298167940976811278492) (lf 3375413)) (node (lf 119309428007061) (lf 1515681) (lf 9076870068535266394278) (lf 3342703)) (node (lf 123705863938193) (lf 990906280989720716) (lf 2023651) (lf 139648178307096))) (node (node (node (lf 22541129293829) (lf 1695939) (lf 22541129293829) (lf 22541129293829)) (lf 10994736881380318601250) (lf 15101272279) (lf 3326211)) (node (lf 46731190542357) (lf 33539064422427) (lf 9371950412022486253726) (lf 3350935)) (node (lf 120409073885339) (lf 11953940561512599404548) (lf 15638241449) (lf 3441021)) (node (lf 55528088969251) (lf 1712273) (lf 974935) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 14362992726) (lf 95118293082253) (lf 95118293082253)) (lf 103365704188044) (lf 9224371956933029675162) (lf 3490067)) (node (lf 954848892909928580) (lf 33538661785629) (lf 7181475939) (lf 3391829)) (node (lf 121506572181645) (lf 15638077639) (lf 13503516619794991923246) (lf 12483354682)) (node (lf 125905692565667) (lf 48933972254741) (lf 8389615675) (lf 100067101294636))))) (node (node (node (node (node (lf 155653) (lf 13892943916) (lf 155653) (lf 155653)) (lf 774711505958748292) (lf 12544200349672429617172) (lf 8255135803)) (node (node (lf 918828891648401540) (lf 15435874383) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433771) (lf 53332555767837) (lf 3326231)) (node (lf 30238650343447) (lf 12685107357) (lf 15772459235) (lf 3359063)) (node (lf 8117414157133615939724) (lf 1044953874766020804) (lf 16040911023) (lf 14227767303))) (node (node (node (lf 872488965) (lf 15033172020) (lf 872488965) (lf 872488965)) (lf 96218610196643) (lf 52232641372183) (lf 14020088513050138345532)) (node (node (lf 5435957257) (lf 125359358771296) (lf 5435957257) (lf 5435957257)) (lf 12282388643) (lf 123709890928797) (lf 3260711)) (node (lf 1253401) (lf 2089143) (lf 1044961022799544484) (lf 3359079)) (node (lf 53328528744465) (lf 1925339) (lf 1007667) (lf 100065759117336))) (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (lf 828755251310133384) (lf 6510288983) (lf 1024097)) (node (lf 10403111059) (lf 1396180759362289686) (lf 105784551419033653416149022) (lf 3522869)) (node (lf 7969822190145161576584) (lf 680003) (lf 1908841) (lf 3375481)) (node (lf 15100813457) (lf 1712335) (lf 2056371) (lf 102265050841116))) (node (node (node (lf 10268778629) (lf 15033983072) (lf 10268778629) (lf 10268778629)) (lf 837765199746654370) (lf 14564368537) (lf 3514795)) (node (lf 46732801187861) (lf 94905178115550791936065562) (lf 123710025212121) (lf 3227975)) (node (lf 51129237069845) (lf 15369543813) (lf 7449960491) (lf 3211649)) (node (lf 24741763391493) (lf 5704933395) (lf 7986667575) (lf 13087604776)))) (node (node (node (node (lf 9518817198302440767492) (lf 125355869110316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026915284316102788) (lf 121510599237829) (lf 16980598971)) (node (node (lf 647185) (lf 17047347326) (lf 647185) (lf 647185)) (lf 1958063) (lf 51132995575837) (lf 3195163)) (node (lf 84022336846697872777953286) (lf 139100906021021) (lf 15772442787) (lf 3211615)) (node (lf 6375596055) (lf 1044953874766020744) (lf 9372022478413690945710) (lf 15033491552))) (node (node (node (lf 2483200005) (lf 17046683700) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 122610110881943) (lf 1139548161054572732)) (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (lf 837769598262853778) (lf 139103053717709) (lf 3162411)) (node (lf 10330573015638421454868) (lf 17114292399) (lf 1892455) (lf 3539303)) (node (lf 10805829785) (lf 7315497029) (lf 13651140118577370775602) (lf 13892780056))) (node (node (node (lf 581639) (lf 117660227125306) (lf 581639) (lf 581639)) (lf 1044936279962452104) (lf 53332287332377) (lf 3195139)) (node (lf 1220629) (lf 16577388695) (lf 140202833862871) (lf 3473719)) (node (lf 32437539397651) (lf 1728707) (lf 7047258153) (lf 3473785)) (node (lf 11476967587) (lf 15101206733) (lf 9224480056518695862450) (lf 13892812828))) (node (node (node (lf 11342585993) (lf 16912449603) (lf 11342585993) (lf 11342585993)) (lf 59926403964965) (lf 6107586587) (lf 3211529)) (node (lf 117108525670547) (lf 1548349) (lf 1013431976714764496) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 59930565189677) (lf 11275395112)) (node (lf 55528088969221) (lf 14295916691) (lf 16577781975) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 12214255668) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 8117540287063797563540) (lf 16846250171)) (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 123709890978005) (lf 3440925)) (node (lf 118207768879251) (lf 139100905906333) (lf 59930430971973) (lf 3490145)) (node (lf 14966579355) (lf 876635) (lf 1949904) (lf 16912449543))) (node (node (node (lf 10000343173) (lf 13893025846) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 9076798002144061571222) (lf 2089087)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3440941)) (node (lf 119307280507029) (lf 1144016572148727966) (lf 108203214782563847118569510) (lf 3309933)) (node (lf 10805813401) (lf 14832738501) (lf 2007251) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 138550948364346) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 123709622509781) (lf 3260675)) (node (lf 46732801122323) (lf 12416524441) (lf 140202699579551) (lf 3391803)) (node (lf 10404369013426501148690) (lf 46734412128261) (lf 15638257833) (lf 3219847)) (node (lf 1351717) (lf 14027432081) (lf 2023543) (lf 125354795368476))) (node (node (node (lf 24740957921293) (lf 14227767375) (lf 24740957921293) (lf 24740957921293)) (lf 846771849111306380) (lf 14832853147) (lf 3260687)) (node (lf 702645114753925252) (lf 33539064438813) (lf 1013430876934635680) (lf 3342667)) (node (lf 121506572230805) (lf 8486466157489704943750) (lf 13429788191944845393964) (lf 1105972)) (node (lf 55528894275589) (lf 48933972369477) (lf 206716105719896) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 647220) (lf 1597587) (lf 1597587)) (lf 56628540137507) (lf 9003002018649834291348) (lf 8389615677)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 3691405347) (lf 121510733455517) (lf 3277089)) (node (lf 118209782145171) (lf 1532063) (lf 13134550210374361710628) (lf 3424613)) (node (lf 1318945) (lf 1794253) (lf 974931) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 125356540198966) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 1777753) (lf 1148555360443678942)) (node (lf 82814444134824463330082835) (lf 30239992635415) (lf 9298154428528259072156) (lf 3391797)) (node (lf 6789122479188201341064) (lf 12685090977) (lf 8781695141208057757862) (lf 3482023)) (node (lf 15100813469) (lf 663631) (lf 2023635) (lf 92369446043676))) (node (node (node (lf 22541666164741) (lf 14227767363) (lf 22541666164741) (lf 22541666164741)) (lf 129204361732267) (lf 123709622509721) (lf 3350935)) (node (lf 29138736029701) (lf 67624059232299) (lf 1843297) (lf 3547567)) (node (lf 837756402579759250) (lf 14295867589) (lf 15638241449) (lf 3473789)) (node (lf 29140078338083) (lf 15101206673) (lf 974903) (lf 94569274638376))) (node (node (node (lf 112710479126669) (lf 15033172047) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 1810525) (lf 3162391)) (node (lf 954848893111279748) (lf 68723570810925) (lf 6778806307) (lf 3424597)) (node (lf 121508719730837) (lf 15638143175) (lf 16040943847) (lf 1105987)) (node (lf 95119098552453) (lf 12544200349672429731908) (lf 8523833451) (lf 102266124582956))))) (node (node (node (node (node (lf 286725) (lf 116559775957036) (lf 286725) (lf 286725)) (lf 1026915284316102818) (lf 121510599237843) (lf 17114833147)) (node (node (lf 918828892453707908) (lf 16912449615) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452267) (lf 53332555702301) (lf 3408153)) (node (lf 47832447000599) (lf 16980091067) (lf 15369789603) (lf 3277145)) (node (lf 8117414155484147122316) (lf 972891882010476680) (lf 17114718383) (lf 14228185172))) (node (node (node (lf 1409359877) (lf 15301640244) (lf 1409359877) (lf 1409359877)) (lf 100616656707747) (lf 103367511432038939215151174) (lf 139104664395965)) (node (node (lf 9731940489) (lf 126458870415456) (lf 9731940489) (lf 9731940489)) (lf 12282388627) (lf 139103322218701) (lf 3375401)) (node (lf 48929945346069) (lf 2089135) (lf 9003056068993060733092) (lf 3408231)) (node (lf 10625756950164884619280) (lf 1053962173398220994) (lf 811091) (lf 102264782405656))) (node (node (node (lf 73735) (lf 12482895930) (lf 73735) (lf 73735)) (lf 1044936279962468516) (lf 53332287348761) (lf 211114689265760)) (node (lf 12013723795) (lf 11437512780695877238806) (lf 105785658223678075989245982) (lf 3359031)) (node (lf 7969822190145161560200) (lf 811075) (lf 7047274597) (lf 3408249)) (node (lf 2886000675) (lf 1695943) (lf 1859795) (lf 10469531676))) (node (node (node (lf 11342520453) (lf 15302418532) (lf 11342520453) (lf 11342520453)) (lf 1053944579064430763) (lf 15101272217) (lf 3547567)) (node (lf 46732801122309) (lf 11585104749883086422042) (lf 123710025212113) (lf 3260743)) (node (lf 51131384569883) (lf 125908377247941) (lf 109412288176133265261609002) (lf 10201653272)) (node (lf 55528357437477) (lf 102157552558725185994768402) (lf 17114783975) (lf 11274936360)))) (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 121510330671253) (lf 17114816747)) (node (node (lf 9961593105864873607174) (lf 117661971955796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055115281) (lf 68725718556701) (lf 3244315)) (node (lf 84023517438318590189256710) (lf 12684992669) (lf 1876069) (lf 3244383)) (node (lf 1319071) (lf 1044953874766004360) (lf 16040927441) (lf 15301927012))) (node (node (node (lf 4630683653) (lf 102266795671606) (lf 4630683653) (lf 4630683653)) (lf 127005338427555) (lf 122609976533143) (lf 139104999932092)) (node (node (lf 14026940553) (lf 138553766936676) (lf 14026940553) (lf 14026940553)) (lf 11363464594523139899412) (lf 121510330736797) (lf 3195179)) (node (lf 10330573011789929414664) (lf 17114292383) (lf 108203214782563847118798918) (lf 3359083)) (node (lf 123705863954585) (lf 7315628109) (lf 2023669) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 123157785346106) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 5973385241) (lf 3219847)) (node (lf 29138736029715) (lf 9076626847213796245654) (lf 123710025162911) (lf 3506487)) (node (lf 50031738724379) (lf 1859779) (lf 15638257893) (lf 3506553)) (node (lf 12013838499) (lf 1712333) (lf 16980549861) (lf 116558702215196))) (node (node (node (lf 11342651529) (lf 16913031292) (lf 11342651529) (lf 11342651529)) (lf 59927477755949) (lf 104576584825608357357961242) (lf 3162383)) (node (lf 117108525703317) (lf 33539064504365) (lf 1013431976714764448) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 12027664488512300269574) (lf 68726792429613) (lf 11543085063)) (node (lf 29140078338053) (lf 14698602707) (lf 16577781943) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 12482723892) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 9003002018649834406036) (lf 16846119099)) (node (node (lf 1302663) (lf 138552693194836) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 139103322218715) (lf 3473693)) (node (lf 100615985504407) (lf 1135011022429847708) (lf 59930162274341) (lf 3514795)) (node (lf 1302679) (lf 12175328519692063703106) (lf 15973810384) (lf 16912539772))) (node (node (node (lf 11074084997) (lf 116560447045686) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 9076770979996205891734) (lf 14093884496544902529118)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 8265136760400524181660) (lf 3457325)) (node (lf 101715094462601) (lf 1548473) (lf 131407143297191) (lf 3244399)) (node (lf 123705863938201) (lf 13758931085) (lf 2007219) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 139650460008506) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 14564384981) (lf 3285391)) (node (lf 15944596496389) (lf 101717040758936) (lf 8265145767599913156766) (lf 3440955)) (node (lf 102814874558611) (lf 55531042021381) (lf 15638257833) (lf 3391869)) (node (lf 24741763391523) (lf 1843409) (lf 1040503) (lf 126454307012636))) (node (node (node (lf 24740957888517) (lf 14228774996) (lf 24740957888517) (lf 24740957888517)) (lf 103365704237220) (lf 14967070931) (lf 3326223)) (node (lf 954848893111279762) (lf 68723570860077) (lf 1859683) (lf 3195219)) (node (lf 121506572230797) (lf 14027382981) (lf 1957999) (lf 12214255623)) (node (lf 95119098552483) (lf 51132995625029) (lf 2056315) (lf 139649252048936)))) (node (node (node (node (lf 1597603) (lf 1695796) (lf 1597603) (lf 1597603)) (lf 56628540203047) (lf 1761367) (lf 68727732019293)) (node (node (lf 1140957193) (lf 126458199326806) (lf 1140957193) (lf 1140957193)) (lf 3691405331) (lf 139103053766813) (lf 3359011)) (node (lf 118209782210711) (lf 2089147) (lf 13134568224772871192612) (lf 3457381)) (node (lf 18144022470681) (lf 1925325) (lf 974899) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 53332287348821) (lf 1040509)) (node (lf 10134659219) (lf 65424633159703) (lf 9298167940976408625308) (lf 3424565)) (node (lf 7969714099905612644488) (lf 12617973920) (lf 9076843046387410583718) (lf 3359091)) (node (lf 10805780625) (lf 647239) (lf 2023603) (lf 94568469331996))) (node (node (node (lf 22541666230281) (lf 14228676692) (lf 22541666230281) (lf 22541666230281)) (lf 102815948431523) (lf 14564384921) (lf 3416479)) (node (lf 46730922074117) (lf 11584825526706189451290) (lf 6510321753) (lf 3178821)) (node (lf 981871590655615122) (lf 15369609413) (lf 1908905) (lf 3359103)) (node (lf 55528357404707) (lf 1728595) (lf 8523800631) (lf 11274715176))) (node (node (node (lf 95118293049477) (lf 15034081376) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 53332555817045) (lf 3211543)) (node (lf 1237015) (lf 68723570810909) (lf 7181492323) (lf 3473749)) (node (lf 6936696433977169445004) (lf 15637995657) (lf 17114718443) (lf 1597575)) (node (lf 125905692598437) (lf 12544200349672429731860) (lf 8523833435) (lf 11543273516))))) (node (node (node (node (node (lf 548869) (lf 117659287601196) (lf 548869) (lf 548869)) (lf 1026913085091496068) (lf 119311307530437) (lf 16980599019)) (node (node (lf 253969) (lf 16913129596) (lf 253969) (lf 253969)) (lf 1433767) (lf 68725987057693) (lf 3490073)) (node (lf 47832446984211) (lf 103916399599773) (lf 15772475619) (lf 3359067)) (node (lf 8117414157133615890572) (lf 1044949476048404616) (lf 140203773485287) (lf 14362402902))) (node (node (node (lf 2483101701) (lf 15435874356) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 103367511432038939215151126) (lf 139105000128732)) (node (node (lf 10805715085) (lf 138553498501216) (lf 10805715085) (lf 10805715085)) (lf 12550824099) (lf 123709890863261) (lf 3457321)) (node (lf 48929945346057) (lf 2089119) (lf 1099004218327990436) (lf 3424615)) (node (lf 10805829789) (lf 1679437) (lf 811059) (lf 13087473688))) (node (node (node (lf 188423) (lf 13893058618) (lf 188423) (lf 188423)) (lf 1044928033423917192) (lf 5973401625) (lf 3162371)) (node (lf 12013756563) (lf 1396180759362191382) (lf 123710025195735) (lf 3408183)) (node (lf 1269787) (lf 1614019) (lf 57731273498665) (lf 3424633)) (node (lf 87650737709102135901454371) (lf 1827023) (lf 1859763) (lf 13087506460))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064422562) (lf 6376104027) (lf 3383707)) (node (lf 86321931657363) (lf 12550758555) (lf 123709890961617) (lf 3342663)) (node (lf 85835946946058649289785356) (lf 125908377182341) (lf 16040943787) (lf 10469212167)) (node (lf 29139809902597) (lf 14430150867) (lf 17114783959) (lf 13892911144)))) (node (node (node (node (lf 1204357) (lf 138550008840236) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 134705007206549) (lf 17114816731)) (node (node (lf 1187975) (lf 123159530176596) (lf 1187975) (lf 1187975)) (lf 1369121227842879504) (lf 68725718491165) (lf 3277083)) (node (lf 84023517546408279781031942) (lf 16980091053) (lf 57731139264581) (lf 3318163)) (node (lf 14966595743) (lf 745549) (lf 15973810384) (lf 15435874311))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 9076798002144061571270) (lf 1139548161054572732)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 1387141674136125476) (lf 139103053717661) (lf 3260715)) (node (lf 10330573015638421438472) (lf 17114259631) (lf 108203214782563847118798886) (lf 3441003)) (node (lf 15100813471) (lf 14027432133) (lf 2056437) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 125356808634426) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 6510288921) (lf 3227907)) (node (lf 46730922074131) (lf 12416639145) (lf 140202833862815) (lf 3522871)) (node (lf 10404224882845128286226) (lf 1613893) (lf 15638257893) (lf 3539321)) (node (lf 12013887651) (lf 15101206733) (lf 16980549845) (lf 117658213859356))) (node (node (node (lf 6198790635083801870468) (lf 17046683715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90671650296583557193433100) (lf 14967087323) (lf 3211535)) (node (lf 117108257235077) (lf 33539064504349) (lf 1013431976714698912) (lf 3260747)) (node (lf 85837127663781805736230924) (lf 12027736546106338197510) (lf 59930162339885) (lf 11543830572)) (node (lf 55528894341157) (lf 14430134419) (lf 16577650871) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 548916) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 9002984002601856041108) (lf 2072701)) (node (node (lf 1433735) (lf 139652204838996) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 123709890977949) (lf 3490077)) (node (lf 118208171548823) (lf 1532087) (lf 13134568226422340206660) (lf 3375461)) (node (lf 14966579351) (lf 1695949) (lf 1900752) (lf 17046683655))) (node (node (node (lf 13221568645) (lf 117659958689846) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 9076798002144061472918) (lf 17114816735)) (node (lf 1812111379) (lf 1387141674136010772) (lf 9298167940976811344028) (lf 3326257)) (node (lf 119307280490633) (lf 1548449) (lf 9076870068535266394310) (lf 3285391)) (node (lf 10805813393) (lf 14832738445) (lf 2056439) (lf 138548666662936))) (node (node (node (lf 13745036271621) (lf 1597519) (lf 13745036271621) (lf 13745036271621)) (lf 10994736874783114616866) (lf 119311441764505) (lf 3293443)) (node (lf 29139004497941) (lf 1531963) (lf 9371954918371161129118) (lf 3244349)) (node (lf 120407060603027) (lf 11953868503918561476612) (lf 1908965) (lf 3416479)) (node (lf 29139809902627) (lf 15101206673) (lf 974951) (lf 138548935098396))) (node (node (node (lf 42334217805837) (lf 14362001487) (lf 42334217805837) (lf 42334217805837)) (lf 103365704237196) (lf 14967070875) (lf 3358995)) (node (lf 954846693886673028) (lf 68723570860061) (lf 6913040483) (lf 3375445)) (node (lf 121506840682645) (lf 15637995717) (lf 61030076833839) (lf 12214919222)) (node (lf 125905424130211) (lf 46734814781461) (lf 8523849851) (lf 11543150636)))) (node (node (node (node (lf 873787397950718084) (lf 14227767348) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 48934106587159) (lf 8389501021)) (node (node (lf 2214731785) (lf 138552827412566) (lf 2214731785) (lf 2214731785)) (lf 3959840803) (lf 123709890928845) (lf 3457315)) (node (lf 6715326495144419672198) (lf 1499311) (lf 1099005867797004484) (lf 3506533)) (node (lf 18143888220177) (lf 1794255) (lf 1007715) (lf 94568200896536))) (node (node (node (lf 13221666949) (lf 138550679928886) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 5973401685) (lf 8523849825)) (node (lf 10403094675) (lf 1396146124410372118) (lf 1826911) (lf 3473717)) (node (lf 7969822190145161576596) (lf 565315) (lf 9076870068535266164902) (lf 3391859)) (node (lf 123705863905425) (lf 778319) (lf 2056419) (lf 10469408796))) (node (node (node (lf 9739988966106397196292) (lf 14362894422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129204227498147) (lf 15101272277) (lf 3449251)) (node (lf 46732801155093) (lf 11585104750433446281258) (lf 6510288929) (lf 3195205)) (node (lf 981886983952621714) (lf 15369674949) (lf 1925227) (lf 3383707)) (node (lf 55528894275619) (lf 5839167571) (lf 7986798679) (lf 100066832859176))) (node (node (node (lf 112711552966797) (lf 15301640271) (lf 112711552966797) (lf 112711552966797)) (lf 3154468903) (lf 51133398294557) (lf 3227927)) (node (lf 17044108140563) (lf 11658900734477227884572) (lf 6913024035) (lf 3490133)) (node (lf 8117288054694580748428) (lf 14027366537) (lf 16040943791) (lf 1105999)) (node (lf 125905424130181) (lf 12544182333624451366932) (lf 8523833403) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p2398611 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xacc35e86bf0d82197c33086630d261c7437f89710a86146c27b85510fe125c63ee8971127525ce1ea838d081a13ca4b8c7e70fc6258424387e90fe625be18785cf0c5218c430388e2890f0bf4243816e9297155c4a5496d8b9a25a618789349297016402b879d0ed61f8c010894b0fd21744231835f12a6147a4b1c1c10279254e2e885c50a0a254c20b494b810e022402b8059043e00a401287dd004e0aec15986c10cc61bfc4b0893b927e1fb2481c3df07fd1aae35587dc857b179c2194243804201540118029004a009c02b8059014203f410680870112087c15e82bb03a2240c121893b0f3e252c3d982b30d7e198438e893d00ae251c02b8027005225a42a2896292d3146c27b89638c821ed42c8895f8b021ee24a3c7b1127f0f542cb493d8a86155428d84f70f6924ee02a820d05a618762ae824884871e8430e893b0485240e48186ab85f20ab413786ab0d79240e4a387a08d571d24359461d904a156c49f438f92ae17ca0e8c38f03a2187402c8057011224f4043821f0576009c0128029000a000435587dc8c3b022402c838f03a2021c02b821f0576187402b808900b224f401380250052001400086ab0f4118760448059071e07440438057043e0aec07e861d0112016449e820d004e009401480550042001400082430d570acc35f86610e3a1aaa121c2d30fee090c0fa88190ee6258c40f461d811201641c781d1010e015c10f82bb057a083407e8027004a00a402a861d056624ea355c51b0a3a158412b86ad0c9a1a842a282208c3b022402c893d010e015c10f82bb057a009c0128029000a000c00086b90d7e1b0433386610cc61cf438e86ff0a3a158412b86ab0d5a192432687310cfa04341ef8903080218742458572927b001400084f709f2088412b895f0d4124ee16982490a86155441384f70a361c6432e87450be610ec22481430382208a16cc65f0d2605ba0e8c38f049a021c044805700b2087c15d820d013e009c0128023004224ec49e87e30ed61f6c3f7879d12d21fa42e8846306be0acc35e865f0d260b640b7847b082217142e483eb003e07e40e842d985d60b6417e87e10fe625ae305862892d30acc35e865f0d2625a423d848d0fe61734187863092d305bc17582d905fa1f843f9860b12cf1734314493d80ae0e3c1068055127a1e7c3d9894b83fa252a49ec38f041a03f402a8021127a25744b2c96503fa07dc40287ff0ede007c169894d88c625324b2c80b0f1a219444882d303ea258e231801f129b03a40a0493d9276021c044805700b2087c15d820d004e009415986c10cc61bfc07e8025005201544a6855b12792536169894d12c3120c224840292bf1d4c356495d85a6090a49dc0590fba0e3c10680551275255e46f8744927724ec412894b8ab6091a49dc82503fa1fda1c7c057071e0be43d0820d00b201544a443938112001435683931275217642e801e92730f541c5438f841a021c044805700b2087c15d8001071e028404f808b004e00940148023000e00144a582ad12721af435f86e90dd6197c33086490c9a1a4c359871d0e621a840b78271044215844ab895b89ee151428d49598f0a21d404c49578c3e15c24aac3d509e5254e074801e92a30f7c4a8494b80b2083402b80551295254621f83fe929f210c3bc801e8d5f1fb44a086ae929b228c1c886af88ca050a1c8c1c111450e3e050809f00b2015c0448087004e00940118055000a000c1c78391129a0bcc0a982590d1e1cdc357494d92960ab435e865f0d261acc0b783ad04e1252e3d089498fba251e2ae893e928b11940e081429287155c412494183821fb249fc7dd127b0b4c12443938726053412c493b8dd61a2c0458087000e000c0a98255072924e617c82ad0d7a197c34986b302de09c41d684690ac20e5210fc00500060004085821f0d021cdc351467b8ea219ea337c08d072a19bc3a986ea880f17142038524926f12bc31549358c0a18a2499c4a108291c4e38a871292630f9c21a47278e921c9a367c6650d9d1d763af875c8e8f1d243a3492f8e4614ba496c8f30e8524ae280853892531d243644927842e14ba492c2790152165a491c4a7092e0e92490c6650d85247e1f3842e8d0b1aec3ab8684923b23fc36048d18646234248dc73d0b5524660d580988cdb0234030866d0ea219a248bc5e10a5e169c162491580f209e2489c6e70ceb023432d867492230784157490f80f202c2486c1ef055d242e0db8098921306bc0e18098920f1b0c2f986650e9d234616983270132019c468490583d20aba481c3df0b552406467875891ff198c37f48fd85260ac247dc27904ee072c13348f98926127c1d247558eae1d5247bc3db09dd23d6478874291e71d7c39148f18ebe1b12477c16f02d601d40a5814911db002c046864b0ea619ba475c00b0c9f194432748e98d7e239e39d871c91cb0a4415848e3893212ac1d248e18762165a46fc7570df1237624a84a50749236e1a888d980160e5432787410dd9235e250862691ab1d142f948d387b6070c27848d18492092c0e48234919f197c35e46598016196c32c48cd8eae1d12465c327013123263a288c78eae1aea462c60d0c1e0e92461c553045609221d0c3a1003d230610b852f0b4e0b0245fc49d09620e9245ec4270b520b0a45dc443089e1eba45cc88d0886223a45bc35f0821) (q (ReplayFast.packedGroup 6 0xc7c3e042438526015407e82d31276028402b809b0116021c01380250052008c01080070006000415a86bd0d82197c33186b30dfe08a411187bd04de095433f844912a20ffc201810d07c2120434183950cb61bca114c46308ba1f344a887ce84471b0433186ff0d7e198438e86bb0cba1d14169893b0f961da40a181ab01320c7c3e085db0cfe11244a883ff0be61f3c1ee8543131208a4372410b85a6008402a80230052009404d809f01fa053c02c810b103a1dcc4a2891910461fdc11181f508c6117440f8821090625440b4c2bb02d107d60fa8142844725144118773103a20541798243103e118c0a181ab01321dcc40c881f129a007c11189488217015408580510c39059e14982ef0559042e010805500520094013809b01fa042c17582ef05f2059c12c83c3070f15742cb425983ea0cf210fc31912f907d60d583190131059e42387fb02ce02640d5833c82cf2514426831f105a259436086630dfe2584424855d03ea263a085c02100aa008c0148025004e026c04f80a101fa053c02c80570112021c00280030002059c34986950cbe198435e86fb0d6a259415a810b043e0a4c33e864d0d5a1a2c12c8387062e1fe2345c847105a0c7c4a28099109a06ac4b0814308c621220a9c16702a60ada156c167055a054e4678692829f016439187dd00b2015c391879d02a61eec07e8055036626ac3f4868b0dfe198c360814e9357118c076813c84b309bc138856104b11c8e39180570f42054c3cd814f0d82198c37f868b0f5a26ac0dd845f094625524d7c3cb09e526b63038609074926ae3d886410c861ee43db89a98c0a269e2e784af12e70c44315472381fa026c02a8723128320743b982d3128a208c3208485105524ee4a287d08e47054c07e809b00aa00840a786c10cc61bfc345867f85a6121e24381d10ca2118c43a8785111e19042428896890f1f1c3b487cd129a121c00f46518366050a0a7c15300ae021c0138025000600044b282b302160a4c33f814f0ca21a3238dc4a90e2306d437ec3d508ca13ca345c15300ae021c0128029000600044a8810d0cfa1934345815108d611a420046e58faa256c3e944878aba108a242c3251195108e12481c904950e4e48e83fe845307f412541d188ca06d40a1415382a6150c02c805704521e743f387e303a203f405180a1013e022c0438027004a00a40118055000e000c00087dd0aae15443f787f10bae13dc4ad87170e321c6c38e86670cba197c33087230e221a4c35986bf0dfa14c44b2810b0fbe19f434082d10c9a195435786e512c2121c1b687e90fe61084211896f09c21f6c0b28485072609ba0a9c055004600940138059013e03f411480570f3a1f9c3f187dd1276118c0a987db12de1fcc17e82b70d7a197c34984870fda25044b9813c9277008c014802500b2027c11487dd0fd224ec12182ef0c8226963f0831d0fe924ee11480591275268e4648964934311ec313499f8766189a4cec6050c4d266e21d846508ba223c4818898933318144cbc5cd0c4d265639b86e4932719843a5498986e217ac21a42bb8df61d2434942298aba015c15d8025004e07443d08229059e26243d1422980ae0aec4ca805500520094013809b03a21e843d587650492092c0fe87b3045202644c483210f4526262ed89928453089c11487a313121ed24cac05705761e840a9879e8eb71cec3ad498b8ba20d7c29241f583ea088c1234225844a0a8c166497792420aca4b2c29105650aee15d81d101fa027c04d8027004a00a40118055004224641c3c55d05a609a4125824903ea01441c38965131e262c4bb895908ba22342ec8993064220d24c9c29105661ae44c8c6670d8a0b024c5c2270452262a4c7c463129a007c4c6c34706920e224c5c83511262626148898789ee15144c2c2b3130323a428d438785a60924028824b03fa25141f8898112ee10ec22e83870132261444c83df07fe1bfc33186c1056e0bbc18d884c930b090c4b082ef0dee0c8418d8667105a1b144c1c5db10b30a441604387872e21641e183c506d20e1a4c0c2d312ff0a1c12449198aba0b4c4a2824b049207d40288819103a208c00f894d103e090c1758919067925f618d809892f71c7439d86fc92f3063404c4977828606ac4bb8098844f089c124497787860f141c542438486258234cc6650d312466143891892971cec35a42bb81fa027c012802900460154010894b0aba0aea466c8cd0e310aee3fb82d3128a20243b787ff12ee143415d8965100a1744231835f12a6149215dc2d302c20fc44b084830df6197c349816f090e0bac40785cd057525de16982d8929703f404f80250052008c02a802102a60b4c4a5855d05b125d63ab8718929720642ad8773128a208c12581f7003e253440f894b0b9a25c63218828929705841f8896109061bec32f869302de190c17582bb10510e3e224838f12c10aee19e85970c5218c40e083cd0c1212d20a9c1d10142027c02b808b010e009c0128023000e000c00082f9056e1ae435e86670cbe1b1434986b302de09c41378469075a15841ca83930dde193432a867d0d1e042c08681530bc60aea16cc24b0492072410442bb85320b02121c6fb09060b620e8c1d104860aea355c38b07120ebc1b442bb80b2015c0438089043e0aec050809f004e009401480230d561f6c3ee894b0fde) (ReplayFast.packedGroup 6 0x181c2fa80e30fb222fe45f88dd8622000a2fac5af0c0a181c30588550c620a4c2fa46ef879a165a333c8dd038211944d745f587be10fc2ec85f50b7e16bc15886b90d761b04333865d0cc61cf43a286ff0b5617cc4a8850f0a860d3c28f88ae8c63222c43882eb05de1f6445f863083a31814438888b135a181c2e085af03a119561ca86550ddd24f610982c0927717042d7835b08aa1042343c7150d0d24662e685bf0a062374313465f8d7a1afc32f86610eb21c74311859f0a31242e32188a891f30bb446bc2931221234e08c82cc919714042f583710a9e14f243cc5e1042e0b02391c30d067a0c9c48547038a8e085c11d46fb800618a41d989ac8dd7232415746e981be0ada105c75f0e050816102801104151b9617d82ae88e702fc239815c8d6b17440ff83670a491ace265863a8d5f045c21946ad8c7a1f5a351c5810b2912062a1893e813f12043e883d5013e1a5e2a185968d2b15ec2c7467d898e0fb4217465b87ce247c2e8835f082213941c1464d83a60aba324c3e9082118b6281851e8a3b03bc20b44d380c60d841c441d191c60742240c09f090219043ec44818a861f2c3b482ad0b0a165c213c3d911950ab62a1859084df0f642ca42298fb20c8c3e0409f813e176c3e085d506461f6204fc7cb0f8e17cc21d809f0fb2190431e87d10fae08a4156879b089a111c3e687cf0b9e12841f384c70822059c1ad826e855b0f54114843b0f961f1c3b481c109e6128446e84a50f9a10fc3e784cd0b26165c2b3857f0aae157404c8069016200e40428369061e0e1413a842d040e04f400c80f8807300e401d813d085a0e12137c607074908a621d82290f9a12841ea84ea845310ec226879b03eb0f540e084f083a30d6c208409f8be6027c3e784430fa210fc3e684470f3610ec3e587c707aa070427988f902d315f42c941678b9e235a04fc43b0f961f1c3b4809f0fa2112432187cd0fae0f9c302816709a613440b4857d064a164c1ec809882d3173c47183a5133e10420b3c6050b9e179c3e587c70c7615f44718626813f179c265843b0f961f1c3b4809f118a18ec2c2832711a602620a7c3db09e1027e21d83cf09e213ac0e0849f0f3611343e640898c921ba41ca408789ee146202cc3711312171429e405787be109a013c5ff05bd009647482ae80470a2412440078bba0b0a002c1c10679000e31685af0c61000602c80070ed61f9c04d87dd00021fcc00182f103a1000e012800700b21f7400087f300aa03f4013814f00ae1e7400182d10fbe259435c86670da20a4404d876b0fce07442fc82e08007190c3574001800e01643ee80570f3a1dac3f387e3029e03f404f809b0112021c01380250052008c02a8005000600040b481670f7606cc188821f05a226ac3f087df0fd20a4c2ed89650d721afc36086670cc2198c362871d0dfe254408686810caa1a8c160822112b61fbc2e686290c62181c45f41678ed61f9c0b381d1843e1f820b4c76b0fce05a43dd81d10fda121432087f482d31dac3f381670d5e1f840b487e908c607d2003c55d000d054e1af851e821717441af81fd0a51022e2c08590800f015c08580070f6e190c4a3400780ae042c0118025004e027c0a787a1000e0c1418887a502ce1e6a003c0570216008402a8029004a009c04d87a10f561d94003821f0f4a0a4c04585550ab61ed44c387b281171d943d5821f0f4a0bb43cf815301161eb20a9c3f102a61e6c3d587a705260bb43cf82b30d7e1b0433086630e3a1bfc4a887af0d2a08a432d843b080611ec31841538f561d941778152800f015c0858029004a009c04d87a10f561d94003855b0f6624f438e86610d7e0ad41498153843e1e92003c10b00ae008c01280270136027c0a787a102a61e6c3d58765043e1e9414982b50d721af435f86c10cce197c33086630da21acc38e86ff000e1eb42e784af0c5e17d4170408b8f561e9c4b7400780ae042c0108055004600a4012802701421eac3d3814f0116021c003800300020fc44a8810d0f5e19f432686eb0d2a1204114879f04e209bc2b082ac845307f4114448180ae00a401289510f5e0fc4045802700aa008400387b30cb610ec22c840307fe1ec423e84810b4216941ca82e30ac2147234ac5ad0b6217343d9865b12b611643da87b106e219044af8536855b0ab4170469386e210e2345c6eb0729196e3d387b30d56256c1b887b48577198c34b416992c2120c0b4410b81fa026c02a810b128203f401380250052015415d82d3036626ac0a1878508ba1e1c4a886ff0cc61b044b287770cb619fe18b87788cb70a4c15a83ad85d60cf215dc2d3004201540148025004e026c07e82bb075a0bac328c1b30679121e41682ed0ff10eb61698465075a121c320821f063a222a196c32b065a0262243c87d043d0eb62328161090e0eb437f86630d820ad4149884708032134242864110a90eb622e8463133625443208879090a228215dc2d300aa03f432842ad8b42180c20083ad072908a629085bf0a0622fc317422381da12bc2e783e70829042e07e809b004e0094014805502161da43e587bf05a6088c3e181f504521bfc33186c112ca090e18b87c084471f2c3b480fd0136009c012802900aa008412182ed0f7a088c11486ff0cc61b044b287c104b30c7c190809884470b4c3e587690286088c0d589650132))) (q (ReplayFast.packedGroup 6 0x1446321863d115214442ed85f30e8a1d5c38c85970aba15443f688a503d21cf431080868a23150c2a285950b022292198c9f70bb618f419888af07aa165c2a183d50522165c2ae85510fea22cc27b821710f2164c36585750e761ca429743318c2e0fc428883d513ee176c198843b087e17c436285288a230e5c1cf85110c37058425d452987aa14a44fd861b09e2132c42f46c5889a0fc404780970eca27cc4f3461b87aa05a4491829113f61af43e782fd01c6165c158855d0aa21ae43f5889d0b261d7c10b84f70aea24ba294c78d113627ec294433187aa05a44fb829108f60cc4432878d110227ec35e889b07be248c3e9851385fa038c4e4433187aa05a423d85130a220cc43be89230ed114461ea83c70d8a1f2c2ae830d03760cf4278846505a90cc623d851307aa05a44fb89fb0662004c00e87c7061a0c74192848504ce01e4058827300d6081a198c9fb08f6144c1ea86bd0dfe0f7c28880df066211bc24b84f108ca1e6a198c3d50522176c2cb83a50a8615742a884a70be60cc43ea87430e7a13dc3af861b12351bfe1ea86ff0b2d144e17e80e30a251bfe2ed85430aba15442f987eb113a1d140f4873d0eae18844be46bd88b214a2289c2910bb60ac435d86bd0d821d5c3a487150e8a1d6437f85f307fa100c2d085130c4527ee0e1848493f30b4c19e473d8522176c2a581e90dd514461ef82910bb6255c1fe86f70dfe1d7c38a873d0d820acc15885110c3616aa4fbc63d0c8618c62ab85970d8a24fc1ec878b090a22a2064c19501910fde2d283f70a350e461c8863093eb0f7c1fe463188f6190c31e88a907aa165c17d85430aba155c45789f10c6127ce0d981c1096d27be238846f085d25062ea894093cb0ecc1d883828a53132c4f784f0897b0d3c1c14391897a0c8c4f2852907220a44149831d1059210e18187c08a530f544f885570b2d0e4625e88430a520f5417d848109b611ec15786bb0eae1d1449f855713e61ecc1c888ab08ca13c42eb84cb0be610fc44d45298aa214a2318c56d0c62197c15749f38ada197a4f8c1ef03c21fba294c5810bca27cc29489f093e70144029853e93e31a8c4f7c3db090927b6148891086631f8c49187ba865f0cbc198809893d704640a149e984161d0a4f3c43b087e13c41e384cb099e1e1c04c49e593c212f24f1c3c90b2527861ea838693bf16142c9492b8b5a18ea25ec64309791b161e4852987861652291c5290b62148a25ec8430f6211ec25e86c50fd91b262ab851e8d8b0bec18e8323109a20e414c85f911f2176c35c86bd0ebe1d243628759058221e4311820d114a15b42f288a30b02153449544bd8c2e0fc425b81b310fa1e2c17d847b05a60c8c41c85db05220c741928327109a02642fc8067067a05ec09d80fd05861b2436287490ebe1b543ac86b905be188c13589b4896f12f41cd84b69087113406f884308f60bec4ed864313be0ac44d68291109a0c5c41c49df8c7a22a443e878b0d761d5c3a285f30d2e2776192842693b716742cd89c89087037c226847b10861aec36087570e2a1d1437f83fd0b36276624085f2918b14044e8484385f611ec15882b7135a16742d4829103a607bc1fe86f90eae1d142f9863d0a86165c1e183db079e13944218799043e2152421c843118a18ec2c2831d064e275e3bc8098918b16e42d685e90a4220ea421c611108623122c5c5010a06162a4eac29305e20ad23a8c0790362061a323c7510c8e002a4e9c06d049127462f285810a6d273e2e085b30c5127362db85ad0c4d272e21a843707da135a4e4c2b1123a0ff24e3c3b701011bce3798394938b0ac43428128938704bc34282b093830a4416249bf85de0ac24dec49908f125e6166828712f1106e06f812e8827104c2d9841a8c63168c2d386230c6214624ddc06d071126e627e84ff11b126de2d083fc936b0a4437249b38206040447649b183d225924d6c2f111f926ae15988e38b520ff23adc1e9115d1c7608285e305851a262ba85928c631d6c38e41d18c0a17d444b81d10c0a18c445485f508be225a332c6650d1118c6302882b0c0a222c43885f5112e26b41ad86051116181c43885f5112e238c4d685c10b5e106406586310cbb150c37746318c0a26ac3dc844f0c16215414985af0c0e21c444589ad0c620ac435d865d0e8a17d444b88e30be6176449d88a0935f13dc29649ab8c0a17d444b846303a1266e0f786eb8dd617ca4c9c5c10b5e13cc1d78410931f064c0af46a793261a9a330c6610d4d261e47a85f292fb1c6404349578bb20f7c2f9895707f925ee2a6852092bf257c32e87450be616642cd851b12f60ffa4b7c5db10811bb6376839492bf1be438c89469293046421a49478a3616941ff48bf869e100a2fac60510e2222c30388bf0be925062eb88b28ccf0c4c001466381be0ffa2fac6050bea22cc2a8860510e2222c37789ac8beb1814415860b10aa1f6417780e305260ac435d865d0e8a21c444589ad0b7e16bc2eb85f50f7211342f985430a8a250445745f58c0a20ac2fa88a10c1621543ec82ef01c60a4c15886c10cc61bfc438888b135a199c3fa845d00da251c4548961069e0f342ae838c928f0f2c1c346678bae181441587d90c16215417780e305260ac435d865d0e8a21c444589ad0c0e15242f984490cce22a24a0c35d0a3d17d630288711116) (q (ReplayFast.packedGroup 6 0xff23f3c29f03b213ec1fb864e8dbf1f9c009801d00361b7a39fc30f067911f61f0847d07f91b261ae86c88e3f0d742a7851e8ceb181c317466380261cfa32bc51b0e421c7c49088ff056616a433142e382960b8a07fc0df0526094c12782550dda1bcc475867507c6052c07f86568d47004c438404783c21a8a022c047008a04b208ec11d0869287e48e8a14943b19e435f49b989ee151c28c481d903a26e250dc1e50a31286607e812c942f20cc00e801300361ca208ec11d09ae10ba50ac44b01b2120c1fe4a138bc2085c2a384f70a6122de00988b694230c3c00141a380ba068c0974a0f84a613fc0e34a0d80b608f205dc3e3020202ea138c28d00e609c24d9c013136526f61f183fc9373007400d80130e291ac606f82b084af03f4003400b80161ac412b49b38036007436d48d1803a006c39648b7803a006c4a74871803a006c37a473f803a1cfa434c21310d121b612788ec90d3083c01c45dd8bba0b02432c8a30a961fb2431c5af0b82105242fc3db09e521761ed859690af161c2838568905f1cb4223870e9033007c227872c8fff22ec44c84470f611f8e148853f05621f1e46386c68f4f174428185ca8f0b01a41ec80b08f03174445b477d852a0a5c47547698baa250411786e28ebf13e432747578ba2149a3a9c2a705d11d063dd81e90fa514fe14882c28a7714ec2dc853e8e7f006c39b473b864a234221bc847086d00c622e8030803f1e2c00f472f8f2a1cba396c7650e591ca63bb87288e2b1dcc38a47378f0a2172387c7870e1d1c1e3c887068deb1da437a46f18f1a1bc2371c7990dc51b7e3b586de8db71dbc36d46d98c1226f21d2c78107490f163bf86d88693014c1a44373878a0dca1b7c3bd06dd0db61de836c86df0d041b7436d86820db21d2c77d0749007600e83a48027004c1d2401b80360e9200fc863003d1cbe436801e8e5b1e9c00f4729905e007a38ac819003d1c3e42f801e8e0f21a400f46f58f8e007a378c865003d1b8e438801e8dbf1f8c00f46db8ffe007a36cc857003d0d261a4801e86970d2c00f43998732007a1a3c347003d0d361a6801e8d6f1b6435b46918db21a421cac70f0729002e387800a8ca71cdc32946d38e821b8a1f2c75307c91a2e3a9868a8c971d4c32546a98ea61b7a34fc6db0d5116ae3ab85aa8d3b1d5c36946578e2a195a338c73b0ce119e639d87288cef1d7c33b446d8ebe11b20e3c75f038d02ee3af80ba8b571cfc2d545658e5e159233bc72d0ac911b6383846c87cb1bd41f243958de20e520e3c69d038d19c634f81c6817719dc05d46578cf202ea046c6710119002e32b800a8ca7194c00548ef85e623ba01cc047136500c60188038931b0d144dc4957887e255a37dc3470df5196e22c865a92a70d344a946ab931a1aaa336c0450cd9106e226841a9327127c4c94919869a246202cc5eb00b1282e25888dc9413070437e49bd87d226f2269c46309a5021e2a28086800f0a640034227859e089a45cc557127d0886024822087cb0d0c1f24359867e0d622bcc3c10af113161df84c489870efc2614357867e0d5a030c04500c1017e022805e86df012c1b7436d80960db2087c047021d0436023810c8b170f242c5406f809a01ba090c04f0241047e027811e84670144119423580a208d22f8c5f11171135e1e384d689b30f1c26c44d5878e13521b9c34906e511ce0b98472940f13dc2974a05899613b24ddc5eb06e214da39cc371137519ce339808c8d071a0c36c87388c97192c0054a0384be09d2500c2e10d721b463af86d09237169c28c475989961a361ea845909d5193e3af891a8a2701a4289439782a2002c327868c87230b9c139433187220cc41cb86f9864622021cbc3310eb20e5a259c43f089a1eba1cbc4b3072d1b0e3a787450db61d5c36186f913ff238c15844b7876e09da1cbc61707e20e5c25b847b062e21f418b83230c7a1e643dc885504b2113406f83db13b626b435dc6bb0eae1d144f9c6970be512ce1f8861713e60b444b78397096e12cc12c496f802a013c006804d01f204ea3acc3310eb225ba4fec63d0f31275e42389d68eb30c8c31e888b06461e6418b830d0eb2096403c83db0b26159c13b49e780da05124eec1d304e925f63ce81e90f6525be1988643125f18f419188a892470ec42c9490f87b6164a440c63d102121f617e82f10f851d66186892310e21214192807911f51d2610682488d7b07f429145bb8aea164225dc09301220cca21bc7790d7a212a218c4310b7610da1cfc5eb06e210da1cbc397073e12ea259c46513e60f5c03484b308de13c238cc20d042e232c40646738e6e19ca37fc5d512dd1b16224844d0f611a8e0f4880a8c630a4443c45f1889210fc44c45298bb2176c41b451387b2243a259c0b1076e01e425d4369868e0da2198c47b0c8618f41988841105e1ddc41988390c6227ec1ea816910761af449188370f8217641ef843f01c60ff437c87570e8a12cc288c5510d4512ce41e85450be50cc631e8643072211ec148833110221dbc401880913f61af440383df087e12cc28987bc89670f5440187ff02d2248a198c63d0c860cc43c5887d1152277430b83f1096e0c34321863d115227dc451887d0f1605a4288843b087e113444c87b113e614a4259831d064a0edc47d4529861a0cf42f3847108de10cc2428135121d) (ReplayFast.packedGroup 6 0x173433a48578c1a215a401c8031365211e42388b686e7014c1b9488b85060a2c2b4442d9116004c2164ad58b6e16b42dc899708f622fc28f4ad388de1362568c26105d12b3e1af8416888b04142228a6e959b124c24f801c885b222c00e801b0dc510ae216842b07092b2e0cc847509ad0dee21c837b08650f26115855507912b261af855b0c592b1e53b8258958b181c3144ac38822105401f80bd06992b062e4842e957f0cf419281a6956b0e7455a4ab98c76066426a46b58d6a0d9c55c8503095a126c0094abd809e01441664abb848a00d41244ab98d6a03c42e28418956f2adc41482ed101d2ade17882f50fed0f261e4824900d60962032c06503fe092a55ac3a309690f26026805104910f1e1e483c70c752ace036824a956319cc347866f02a218041704aaf8b9a1bec31485bf0a4d24ce2298932955b04fc0198142806f00dc1b44aab891a2942553c2a306912a6e0078019040d030e1d1856705d2030c0ae47cb81c6035c3d646a38f961a8a54cc2eb08f62722545c2930bf228043724a678c1e179c4434a3985e60b824cdc8790e3a1ed2155c01d0555264600d801301e525560f087de928b0a442ed86ea8557006c00983a505561952425c0e312ad1de622f89548d2b07a414b80cd056510062ce85a70d2a17ca02fc05f0aba10022a9c55301151bf62ed829105f2266a21bc1190bde115c498442785a60c3c002405f8fc2152c0f4805f0f4a035c5458853086e109c2f9874f0e8a248446f82b705660bac37e85a910920ff4353c47b0005109e3f0854b03d2017c3d28427109a2a2c42981610876113422388491096173c25086fd07ce2a9c20a841109ee0d8442880f3017a262221bc5db0baa2a62213ca8b10a6113c54d80d70e9e1d1449088df056e0acc37e85a9142a212202fc05f0fc108ee11d86a70be5017e4238779086e21343208855084e214427b85d703d2152c4238779090a0c8c04d882d0522085c43c89910d8e23c44ba87430a32256c2f983ab00bd109e1928426919b173c31346fd85d6299a1abc6470dba0d5a34ac8cd0a3110de0e0854b0d2a0bac17e885314ce212407186fd14ce212423281c1108e1de423d84a5092a255c45b884b086e0f5427881990b2625142bf83328d2b211c5458853147221442a883d51412129424a869494732a2c42981c114722124554c4a10df928e627b85d703d2152c07182b70d72231c47987450be610fc42585d7108e1de41ea8593128a15d451c4aa78b9e128420a841101960d3c4c082b68d2b1a5445b4aa5855e169c28d4aa383be23aa550c54d153f140454ec5cd0a3d2a6e2f986410bb62a6642a83231059069e0db81a6937715ec28389ba952f15ec2c841a7834e026254ac3d50b2929b62e68a6c884f109c2884a9388f62842200c597108e1de41ea83d9080116ee2ae85ba952306cc4fc4a678b9e299a462c54d1189054e2e88152951f0794546ca87010d2a2e5458643127e2132545c63d10aa190c42688470ef2150c2ae83d50a221f8442885d706460c944168909042e2a2c2788437087611942f987a50e86041447882c6951718f442a8a898c72164a543c97511a923b6109820f11d92a160cb811e886323c447982c50a6203f41b58434832b132c217843107de065408f491b92360aba541c435085e065c05e811e87670ecc1b449cb886206644e54121828a02f40904a81902a07a44274a7f87be109253ec3e7082129ee0778417006e050253cc499082926e61b0851c920b07a44dc40fb8522241207ac0f5001e03ea53bc1b7067929d606f87e294e70904103465781be195a0c7c18f09b129c61b3803d0a45299e31480030c0e211c24c8a6694df06840954a6d8c521bec2df851e94d7172420a4a6983a2265a533c4ab116d299641685f9107d298e340810c94c3166c1ef83e30a62192c370836c94b707cc159465783d2195c2d385a507260aca32bc1e90cad244e297852d042a244c1b64991847a2644352494585a2046452d894494bf124c26484ec81ab016c06a812e937f035c4df4a458ad6291252ec2a3054a0d1a52dc06904b10a6e14d829d0c95017e014844f0892017c1ab86a90cd50f4e1e985928a4b17441af852514b316c42e2841694af0c3419e4a558aea14b2348c2890465158617080b905be0b842b081510d221bca529c809061a1f42481c11b07de2622220c4411205294622089f4949f05240ce816a949b16cc28f4a3390f628ca525c8a9114229261ea845909e5291e1b88898948b13e450d4a438afe164a520c29f09f616aa51fc2a107c616aa13ec28104fa08ea49ec299127928f614c8103058528ee2be860d0c7528e62978217105928de4ba88df06aa07ac4a34a35853221e2519c78910c219ba518c18905c128be1a1833f07f528b60c482e4945704bc201805b06b11a8627d86a0910f0fb42e546938bd61a4a434c2c110d20b0a43ac5050a4d1eae443801d0026006c397466390ea198a248c6090c0e1eac009849094530a3411f4a27879e13ba02bc5d900ad28961ea84ee9447181c304881c94430a4c35848d186460b52384c5db10251a860ec851889231eac303860911a10ea61d4849089ff13fc298465586960d342e543a987fa0ea41ff44918caa1c24248446d8c961a82233c3e1029a11fc233846c8987119c26148718b9a18ba233c3e108ce)))) (q (q (ReplayFast.packedGroup 6 0x1b8a119c3710b0215441194b1787b2165a54cc59b0b3a18142e68a69153218a258ac055070927462a189d096270d842094b1188b20dc445b8afd06b610b2443c8b70f32173455085010d920d8c2168a5d110d2c3e0278053086924de0e88936961b22a425487d88a73160429c4b0b8bc220fa584c9f1008e1f6a542ca85085d2c1e187862895ff128c532c3e715fd0f0e1e18a6484bb0f0c12e43c987860f2255fc3c3157d0a2e1e1828a959b0f0c5664aaf87862aba4c8c3c313210aae1e182aa8d6b0f0c35a435787860d5a4e5c3c31395069e1e181a694db0f0c53640138786004a00dc3c3003500761e1801c84b30f0c12c432f87860cba196c3c3065927ee1e189fa92f30f0c4bc46fb87861bea48cc3c3123124261e18908890b0f0c242421f8786087a39dc3c30e7502661e18098960b14040a94b0390220bec45a427380fe09cc25b803d030d2c061e181a70515233e18588ce930b104401f84148b3316642ce8411082a032c1a7898495ff11543c04afd8aa20f541c14afb8746126457b4af9882a00fc52e4af7912a1f5c256849b0f552bd6257849909561a8a507c5090b8a0dc422a8989123e0474027846f141d2bce22685f295e30c143144aef85f22392576c6590dcd29d60828a7495d7038c4d8426583d2099227dc4fb038d2ba60f082b695cf12a4185800295cb035c15b4ae3842e0afa2eec2990bb92b8622b891e95bf0adc53bc47b13c70bac00143c38786278a0cac5e7032929ce48389be881f103c35f429d853a0404162402583d200944824a65860629dc10f46d59122037c3d9425d860e097436a8276946f22ac0f48826858f1c0c41a42bf858e167415f46858d0a04aa4eac5a70b320b024bbca2f01a6192a48ac97512b5233e30588338b9e24da391c2910e391b5600b8079043d19361ad84ad082118be0c08185014e020a243c4990956285a16ec3130c1218ba145c30d030601e4242426588020aca12fc0df07f905ce06e8a36819f033c4de407b875e104a00cc01900f6000c0b9883e839b174420c8557149905de321883e80f705dc18e8841003201ec508863d107d05de00c807b142220fc3bb883302ee07340c34177905a006403d8a11107e204c178829314ca1ddc41980cb135a05dc0e6c07904bd05de35c86d10306051c170407b803209940e6818700f602a4145884102ee05a450b417784ca00640e681870152060423b84ef05ba05da207c8e7010d0a2e00c863d0515073640981cd05ba2b8a0e6c2dd107e1fe417d80cb04ca006418e882d14ca0a4c4d686b90da20b840a381830152164c31c81cc85bb006400142ad92ee1d3a132c01904ca0a2e001883e84cb20cc3bb825f890a2b820bbc177107d08160ac8182839b13bc0bb41cb8516164a00cc8130396275400c41cb894620e4321801882e706ec0bb4019907e12a4258849d142e204c10285cd00322b7c2d785b110721ddc4198641108215f4192831d0ad2121c12f84850e4624545398590803320fc2548839040a12742588a170b5e16b42d8881302e614ec3bb88330afa0c9431d8569034e09340cc831d090a20b42c98293015205f40a3815f05ba006436a8263119e193413c417388f6032c0e581731026103c18e848704ca159c0e6883f095212bc41c88350892276c36182ad0be5103e207820515c720fc570c63d1081081624e84b1040a18a2207c8411026103c41a8331107e12a4320883893571d3c3a289211203237c4d54265850609923a9c5570a4108163038a16839b204c4ea84a302ef190c41c41739026072c3fc8173019611ec0bb81cd106a12bc07880eb081a2b8c41f87290a16081441687530eae20ea3a9c2fb0ada07bc48042058c261d4a0e6cae103961fe40b98833095212742588aaf1072285c41d860703de18a42d885b50ad20ba42bd857d105a121c224883d12820a4c2a286ea82ef072c0bb803d039a20fc257849d09620cf450b86070c521734102820905a6006407b41cd902607344ea8ae3895a126c50b41cd9026072c3fc82fb019605cc01e81d302ee11ec0e6882d120215b441d833d15c607dc409833105aa03b441a4ae3807a204c39480eb13ab0cc441a41cd8c260ba40e682a90e5124062fc89d51202188a0e5cae302ee05e413b827903961ca407380eb106a204c198883f093a12c419e8a1705aa159c120c2410b212b8e0bc803d04f12b86198883e95bf0bac56f800f0eee20cc0018a0b093a285c409848700fa09dc13c825b007a069c0be819102bd2b7e00184a910720c7429dc641108108ce2f2853b0a6e1424191832504652b76265845b09d92b6e2a384f70bc2085c4d88a1d0a612b6624180e307be10f44e44a4d8b8a293252cc5d114b2147a56bc15306be118c52c4ac983a2173c530c4990c4d04ee169806702750d0e1a18a60941f16c450740bb819e02ea499c3e712652b1e02880530a7529862d28a60878f0f1c2424ac38aa2022a45ec5e3117923b602488ec9183178446044678c06119a1e4c2cf0791030e30980c2941f17145614357859e2b1a19fc33f06ad04762f7811c92f32af44bc46b58ba21ad24dfc293137d26ee14f8a0e81770a7405d49b38ba22b22032c55b00c924ce2e789328d67179c35949498bde25224bdc50112f51c7e280871e922b0c3448a4057887e015a3b4c7690dfd22de2a889ba8ceb) (q (ReplayFast.packedGroup 6 0x1734567422f8bda08ba57dc3f115f52d0e06985a1852e0ac21d4c5fb0bfa16841d448d38bde234a5a0c2910d612cfe30386090d452cf62528002844312a433341c5838a088259dc1550302125c25382a98552184c00d4b3980ce051259bc465029d24e62ae8938868b0d041a2852c92470f7c21f83fc896f173441243b7805e100a08dc3ef023610ca142c4b7076e248c14288fa87530ea44db44bd897a0fea59ac6d705fd236e0ef88da966301541234b298c160c2c3144205893a0812480c8c712011b1622786c50f592b5e0a98ad701de254a592c54308452b3e281852694f3173c1f48a78935f15144d7439381ca0d541c989bc923b03941aa89bd123a100a4dec0e514b505760ae82e8854f0a9c567419181a626f20aec19102b9168e2d1887885530aa40aa8ad10035281e10b8a069647085c2ee4af983d62be2565c5470c6213dc36388c712ea26c41fc851a8a9f17342a7439f873e2b2c4c4454f86e217ac2a785010d221d4a560c5bd158114a624c85289623038c4724b0f86ca106257ec60b0c552bb6576836e8d2314f429b81c90d2123b616082c3020e23b257cc3550a352bde0f782b694670f641c5448f891e28ca0a0c35f0aae0e0a055c5ef0232050409f80ab12f12bd62ab8ad6867f0eac19f4acf8c16173c2e54acd8ba22b3a55dc1e5010d17262e480c712912a9e2a1874894cf190c4584a31893a2a62184c60b061127fe46388df13fd287e31e8894941f120c42549f5896210b232dc04d0cb5257e24180e313e924de02f884e910f173c18989368ac3247415b455394621582117c509045d031606285d70bb620f41918940818b257c06285db110e154c3ef49db8f6225ce32187b692bf08dc59280c4910f0c8c062475b861e259a28ec013003a1d6a1b3c5d106cd03162ea86ff018a1ee43cc851d063e06aa28ec5d5018a1ee42ec88a108ba175406287b90dfe0b442ec88a10232050c3cc8321063e196a1b3c3670a391e9e1ec85108eaf0d9c1008756835706f40d580988447115c111475b80361cb2353c13f028a045c03380988a27004c00d801d0de10c261848628836306c4289467d918a2a841ba8510845f08bc29e465b80d20262326c4530376128c50242ab89260aaa00cc83f0f820c4400c463780321f022e3c31106ad031606285d70bb6171c41e42bd8bae176444e40c5857a154c06245c786460af22cec5c7045614f455d80c68a5312ac54c43d187e22bd457b42bd818a1bfc1e48940854b0f9c22a864c846312ac24c842c818f0a9455340c58baa03143fa85db06461f7a062c5d30d4e031c06282310bae176c19883230a5220f441a84cb09260aac30685870c750aae24f8453159a004c00d8349123d08c635380c506460c942ed85290eee132c48488f7090901ee03d84f2818b1a9c11885d50bb2228406288af0a9607a44a0875b0d4d08c62ea85d9114225042e9845304620dc433e42318baa17644508b111281031606386a70462176c062860d0c1e18dc1918327064a14a43bb8a17013224244b983d1106a0cc4277411f9322105a062c5db0d4e08c406381230ba6047c1988b230646031208fc5db0d4e08c41918327064a14a43bb84cb121223dc04c40c5906a0f9c22984cb057a2c3c2e88323064e0c74192811f121203145028a5f0f4e127c155459b830e05fc181815e8463031c35385d50b3a225c06f844d0662166c3ec81bb0baa08c22cec5d50ba625042ec88a10a9e0dc432d459b8b36167444342318bb2228422c85d50bb222844a086ff0f3213cc27684cd11960f5c1188098818f1a9c4af80c692e7114c4c9495f8bb62c8c2658323064e0c943bb890901320f5c2ccc45909e1031e35380c70baa250445a88af0bb207a42a588a10b321d6e44b80df089a257c1b88459069e2bf22ccc4a10b9e0f9c2298598818f176c3ad80c70c0a2ca20adc2ef0fad031e2ed8b290bb6175c2e985cd121625cc59184cb0c760c8c193831d107a14042c38a17092a0fb45338479018e056a4b9c5cd094a2672387c01300360074387490b895225ca3adc5d90baa174c3cc86ff1282228445a850103a217343ad889701be113448589db08f629a2485c1d105d6259a3adc4a107ce114c2e58af914f91a9e2cd859d141e037c22686a70eb6190c3e88887891a0bf44e4475b8bb61d6c59685d7141e1a9c485888701be166c2ce8a370faa287c1594a998036004c00e801e92171d6c507844d0bb62ca406f85d51531221e592875b8d4e283c06f85d50b36167445488b50fb228543808921110e1d6c15946a78d4e242c2ec85d7166a2cc44524b358c861a9a485c5d512151a9e5078b37166a113406f85d70b3616744588a3706221a9a59acb2516692cde59a85db16520c442e68934966b283c22680df0baa166c2ce88b50622221c45781e90d4f0acc36088ff0d4e097a443ca0f128217542fa85d911421bfc2e988869667190c44a4b3184662262597c01304052cb6191883886cb0d9c1b28b2b874a2c7600d801d068d283e58e8a0e96530c8c41f4b1d8bb6175c5928b1c964f006c00e80130e0d2c961198b23864614a2590c5d1163f12ac4ce4b1d864620f258dc35f1541283e2ea88a9112e283c0e88b18941f17544548a0f1633190c45a4a0f8baa176445089410dfe174c2e783e7141e11541b885cb120604741518499130a) (ReplayFast.packedGroup 6 0x1ed441389eb117e20343ea81e115c927ae01188a5160e0c3c59e8a0693c306ec52b49d98ab224fa4c9c5cd09be1ed4226882701be1d3c361892108f621c651080f510a11b663a289d88c8f008c4f088a48c5f1f541e18850807b061c01e8a968c1b008c45289930c19137e01188a505d62e344f144dd881610340a241118f2204421e3c1b305a601b422e814487230c3c43841c782b218ba0b8c06d05a6092a07ac3050b9a2bf205fc45d13d500f607a80bf02e203dc01e839082db0a4c17882ae8047209c01183c70fe207a406287910c8e214414981c70faa0bbc32188b1055e1b0446382bb0e8a152c3758b8f0876110c22484df09ba1ed4320889d112622cc1f385cf064a12140d583d90f0a01c40b6816f028e032c36c841702d20bda0e3ca67078e1fc4011854b104e191c428829303d203143c888bf112611242f986eb0e9e0bb4490880d0566037c3da81b1090a071a45fc3110e0f12bc00146dd862e0b52323c31d038d18fe2e78628878f19044598791131a121211cc3111521071e32088b2804722ac0e38022844f263412c41c7904e071c45885cd01fe25ac3ea82ef10a1071e41382f110a20c7431f88b2822301e410f40239156008c3ea8a6701ff173450583111715008e45588271106219c3c7855700461fc408887b5089e035c32181a1168a22c42e68a6d12d60c3c428880d052626fc4e186b90d82190402d805d04721a1c15d88b314d211ec0b5816f16ae053403b80ff1126054c5648b21172503fe47f868703c20a4c0d080d7142a28ac07f85a50dba071c323411180461fc441385570f22044444980e30892190c32088b111661734536896d12d62034428829311f22b64360889d11fe11744b088bf064a0d3c0d5851f0a0a080c01e8063066a0512088c5570f22118c1af8ad68047209c01182910526019641e831710a1008e2ab8b9700461ed4036824900ca108c383811112fe08d2088c06d104e1e441138111035625340a1889308ba2b6444e4023972e209c2ab8791089e035c32181a1116217344b585970b22263442883cd0526281c4e180550c82008c211824911660f1c2f48234972f155c32188b1066a29b25cac30f155d2d1641380c50be61d3c49082b1056e0a4c0f0864310a220345a288b09727140c5934b918aae054a49cc54b12721fc25c7c54b09812e362528b8b940e18a25a7c3d508be0502095c103033a04aa4fdc9fb0b31281e3048607164d1a3645882eb05f60bf4178880d0faa21440dd84a304ba1a3438380eb140d1a3603e8b4e82cf1a3426382f70c0e059a5bfc4a10c7a22c254bc3070dda060a306c60f0c1a2c9a155c4cb16fe0aaa08fc49f0926047a2d0c551152d033606685a0931f11dc4c7472380760ed41b446f78dee23c43914b89818a0a4c2ff864e970f0c445574b8587de044c21a4b83867a06f410f486d8bfe0b840138149029621b258ec1bd06790d8633882ae85ef0d841ad8b1c82b70bdc43e815a85ef20a417b87be96a304145a84b81850615a258ac74f0d3e1d0c4798217142608f41b58b1496ff132c51d49a3889a037c4d185f296fb0cfc28d4b7b8bb6152c48389b096f3155c5364b778a9617ca4c0c98105692bb63ce82eb061e1e7c3d0829303c21baa4b5c30512d52b4614981ef05da0aba130c26104ed1bb618c81a68a73036422244c1889e17ca214c5e50a71030605f80c115a1109634f870286df114c53e4107887e0f7c21284c10dda2364369810706de10a2212c43f07be015c212810715d92dd6250841096e71c5c35c82b707f22a925b8c5590b2d2dbe307860d0036057a5b6c7070de31514378418b831614fa5b5c1e9047d1d6626585e714760aac3ac46d989a21b62342c68511c9042e2ae810a96a72d4c3954b6986ca147a47bc63911ed2d7e5af88e4954707cc5514aab8be623d438e4185830a029c0c044b7896e20a2496c92d0be5289e06c8aaa931b0f641c348bf94d2148c23d88be8ce30a44149882c8ac7263429785630ce116661ea84cb0b31129e2538a26933f267c54f440188021baa32ac3a50ca92d9e1f083fc8cab006c32a4b658fae129c4534b63890605aa5b0c6050c22214a53fc3bf14fd2d7e082868494ff0ef453f887686a703741a94253853e094c0134ad18c262b425aec609092a265a5adc0e503da0ada5acc8eb0efa076c3724b2b802a003439640ad85820b0c10e821b007101be4c2841106b62caa01ac35f07120e0c056806f006a00cc2924b57819a02e40954b478b82181c3048b4696ab181c2944b5392420ada5a8c0d70fc52d3e0788186969b03ac078801e9697140c2904b1381de2c4a5a4c041068d2d1e1b28410967703ec547c7c70c6125de281815292bf1a74170404980960124298493980da119449c46558026007432a48ed8cb60e121a9c35308051ce607289768a8f175c2a345bd8bc216f221ec43d12bd17de2aa873885bb173416e45e38bc623b21d4c5f70751151e2a38a8e95170bd454549cb8bde272a3f1c0c50fc51bae06286ea940f0c1c59d45bd8a8e281a2cec5bd0b3901ee24f807a8e73117439c4a758bc629d259bc1bf166d081618582049373118c4dc47538b9a1d4a154c3070551101e2e88406960b153458242dd893a0b7209dc1bd027514fe062853e968b1734184411b8bde046a362c4db0d8914a62508528959f))) (q (q (ReplayFast.packedGroup 6 0x16b42d9843480cb1ddc03285e90f3201ec06083110eee01942f487990b6e16b4320862b09521e2a060c0c1002e003400a86f503260bbc3b94193801a005400b86f50ee61ddc0fa80c100ca17a43cc85ef0f0e005c0068015052609ec0c9826705561d3c49083390ed623e437586db0c7a074c0f48795172a1e3219cc05103ea013430e42ab8eee01942f787870326099c2e985f284cf1ddc03285ed000a0144026826684f71ddc03280c100a207d42f680050bde174c0268017001a0054595882f137e231c3a285f304cf150c2a482490ed507d63bb80650bda00142f785d30182005c0068015059e0b443b9876b165620bc133415d887e1e1a0a7c4ab0749019600b800d002a1ddc0a78017002a0034032815d0eee07d42e186090c0e2af41d28335167907d63bb81f5002e003400a814e83eb07d40ae877700a2013c13d876505a20704166896f0b6a242a13dc77703ea17540608051009a09ec3b582cf0c3909ee00b8015001a1cdc226877301be0a4c45c878d0a9607a415685f283eb1ddc00b800d002a07d400f8641029d099e2a48a7283eb057425085cf0eee014402781f5059a170c31583370ef107d60ae84a1066a000a0c9c04d009e10ec221814303821e2a0aec7950eee005c00680150c7a053e19186e281ff099c13a40c18cfe1dda03dc63d0f290196320801e807b23c438e87870c9a27f2011c01d04cd0016032880d00f622c4508803d00462294032880d00f622c421387f113d61734455854b0b9e224c41385b30b5e16b42da830f167a0704062847b092a12a459387d501c6212c44e845b01fe0014168883d052226c435c88f105860f5449f80fd09e2164c21a81990afe159c1be8333027a03040ae40ff807a008c4528791090a132c59b407b8046229441387910c7a22cc07f83311126124c24f8b270afa243c2424065904e01ec449806511620cc407fc02305562292032c14f104e019403d889301c603fc3ea414f904e019403d889301c61f5401188a5029e22c418884a90005053e0a7807b06de224a0a7c827115607bc03d8893113a064c45882fb0ada008c452803d0382209c31e843f029d064e413806500f6224c07187d50196008c452803d03820c442548181030e119401188a5007a07043c884f309da02a423b819301320c9426c407b80f622c450381f480f701940658023114a00f40e0846100f618f4459860d14be2c9c2be86b306e62d3c0fa414f9166053c2004065807a008c4528a09004622941e188ab007a01941b98939113a07d4449847b12ad07d645581f504f50aae504803c84f700f401188a5104e07bc0e088b10d1a15b431e88b3029e0c8c41e89b50672197a032c023114a00f40e0845b00ca224c15581f5807a008c45281c1155101961b788b100ca00f401188a508b6107413481c103ea12fc266827b07b613cc25284a90f0a00c4042427b904e0f0c45581ef007a048c062879104b2087c04c883d0ce2214413d896505da17fc35c87e30da21d7417082df0c6a02e40c482550af21a0c08641f5804622940fa803c80cb00f401188a508b61e4445984cb00ca12121b7c023114a00f40e088270c7a0cc456e88b2855722c431e88b30bce0aac502433988f628220b2c2d3060a2e0a0a7c03d0046229449c859906e501960df814e807b019419c88b3007a059419d863d000622c201ec339116600f4449802316fe229219cc023114a00f44498065104e1ed4062879106720c74242832310a219c41ed883d0eb22274223871d0d8e23c44638743137e17cc3ea8543094623dc2ca41658046229401e8779112500f60b288b10f6a209c062803d0c7a22cc22685f30a86008c452879110ba1212088c4c9144900f60b288b10f6a113441380df0e9e1d144908167135a1f544288303022200f4406411182ca22c43da8065104e0bec5a086e9107a078416787f0807b1ed401188a5104e037c226816511621d140b387d503761d3c49089ad10a20cc41f88791022200f20b2c36f0f6a209c32381650b9a137c43841658c8e0dbc3da88271156284440681ef13c61ba205dc8df07ea16ac2fd83a911b2059405d464786de008c45287b5089a209c06f80c51106219c3c7847b094a12542548b270faa157c4df8851060a191c45586d9117f237c480840316ce06440f988da8c8f008c45285cd17190dbe41387b5089a031446387450be6150c011893f1149019632387f1104e1ed40328893089a03141b785f30a9622ac1e1c023117222921b7c7b500ca224c226882701be1d3c3a2892107860dbc45843c38e9e24843a287b500ca224c226882701be191c3f88993146e0f0a317c54b0be61d3c3a289210787240453b86e886df059c1e187d482cf0bf424689fe80cb18bc2e8862f0c8e059c4588023114a019445f8543169e0d7c1b9836f093e124c4bb8b2680cb1d3c49088270046229432381670d1a1ed41e187d501ae26fc47280648787008c45286470fe2209c3c883c310a223e44f0880c8c5f209c01188a50c8e059c34688b10fe21ed43c888ab146e152c45f874f12420adc0b680d70c5d22fe41387b50046229406287910be618f422388b313f622720b3c7f1104e1ed401188a5018a1e442e784a1117e231c3a28a071156152c2f98447113a059c1b74a078046229425085cf132e117c5a348bf8b9e008c45284a113c6) (ReplayFast.packedGroup 6 0x29721a3c00d068d0d36006834c874300341d0434b801a0d2a1ccc00d073109660068258865b0034196459b801a2422242c00d0909087e006821e8b3300344a940c1801a030204cc00d01311626071848d087e0f7c4e4458785e621b22c1c5c902320b4455644ff86da13fa2c0c2f915d115ee22a842e8aab035c5374551818a1c522a7ca850869153625f86348a8300343968347069610ec22688190e6e173c5ba40058b420012214c429000914f64cf80048a6f1a44002439f873e0012295c54f00090af629582bc8a6b2c6c00245118b3a0012284c7a70009141e29589408a0319f4002423384660012117c22f0009137e2fb8004894f27440024481960a00121e4c3c9000910e63498004881f2b0c00243f58a56266a1edca9f00090f3e45b8004878725ec00243a5954200121b9c90300090dc6523800486df1c7c002408b8116001219cc857000909ee288800480b3016400242679196001211dc989000908b61168004846b14d4002422b86e20012104c583000907d62c48004832b161c00241818af600120aec5090009053e11580048223179400240f78bd60012060c52b0e75025e2aa8004812b17b4002408f8aa2001203fc52b046901ee2a0800480cb14f400240538a6e0012028c5810009013e283800480871404002403d8a560dca00bc8c3000900562a68004801b005c006801500861e54321878b007a013c02883a5093e01fa028c0430f2a190c3c58017001a005403d404f802a00f402187950c861e2c00b800d092601fa01ec04f00ca176c02885f30e9e24843b980430f2a190c3c5800d002a005c01e86f500ca0a4417e827b0561013e02187950c861e2c504804e80a3010c3ca864300a1013e02187950c861e2c00b800d002a18f437180650572014c21d8195105d0136148890d03de103a021c043009a181c508876f0182189a021c017002a0034027878b09421cdc23d804d0abe00f437a80650bb61dec3bf80430ee603e413d808f10961e1c1338b2b089a17cc3a286c3120222fc17c81d30f1a2e5436d408f809e0146240878a809f013430383a3007a019404b8053002e0034027801509b6190455a86e30b9e15f4583893512d61dbc17582630ee615a42dc850315721e34028893103de10ec4a2404d822201341d24051802e003400a854301ed013600b8015001a0134028873708de125400f86410dc608ec2248095007a11ec37a8065012e023c3b9829101c62724177831d13ad044600b8015001a013402887370762129400f86410892074434b8597022215743b54111801a005400b803d0dea01942ed85f30e9e248408886290b9a1dcc575878c822301941758b110ee5014624c814e809b003400a8017007a1bd403285db02221e64320878b14221dbc060877304f60be402888e5118e1d140ae85f30a8601343c68b5d12322da20aec1110f3219043c58051002e003400a843b02ba2824417415d80a6013c4e6893080a3003400a8017007a1bd4508876f0ee60be413d80650bb61cdc24080f911ca24843a785f3087e11343c382670ec901362a18051009a005c006850d0a960824123876a8183003400a8017007a1bd4032805300a216c42d685cf0b9a1dcc39b878d05f203040f789450a8614f45b640c1887610fc06087868223266400680171422082408881f50ed50446032877313321e34508876f001a005400b803d0dea0be439e843b133a173c060815d0e6d00f600b800d002a00f400f86430c821e5437181d1062204443b283390302000a19cc053009e0e8c2be89350b5a16cc55c845d086904460888017001a005401e801f0c821b8c321879513521cdc224831100ca176c3bd877f008617cc3a7874512420ce423d81810abe24d42e687730f1a037c45f4339802e005400689a90e6e019450889990ede1e343b9830781be07bc4b24181893a12c41d24111802e003400a803d003e190c3ca83110c821b8c2a18a6d01ef2db42c08ac6807b00f400684a90f2a005c00a84a300ff1cdc1988772807b005403f800d002e00f4088863d04421e5203fc0f7007a005c00680150cce1e5403dc63d0dc60f540b4403d807a06ec04a808f001a005403d807f02be03dc0c1839d010501fe03f8795002e003400a863d02231b8c0dd811081ef01fc3ca8017001a005431e86e303760e941e78a89094d01fe01e800280f706ec03d800d002a01fc3ca88cf0e3603da03fc017001a005431e831d0dc500f618182eb037601ec0658065002e003400a894f05320c443ca877311ca1ae43888b2b007a03da03dc095011e003400a807b073a0e8c03f87950cce020c0c3817f0616057a03fc07b07460e7404a808f002e003400a863d0dc601fc041859a80ff025400a830d03020c740af407b802a01ec03f830d0302263c512407b80f623743ca407b802e003400a807b0ede18f4371830702220e92183c017001a005431e86e3129e0bd403283cf09e610ec3b983070f1a07bc4a2854301162db2183c06500a6231400282ab16e21daa155c1e10a92251203dc31d15ce01ec3cc407f860e01fa13dc0cb012e0254047804d009e038c06b89590eca11844b140c180a6013c0604267809a013c22d89628477014c02783dd07be099c3c340a18476028411e407f830e060403f81590749099e2f3843883eb0144026855d048d064e06d8a5a8183)) (q (ReplayFast.packedGroup 6 0x19bc34d83a7034a2a644778607134104ce3f685f30a9214d443240898b9e23e4099404f87da2024453801101de1fb441c82910082229c00883ed01de1fb4000c0c50d7223c4453801107320ebc426893d07da202417686bf12961984368829103c21e24430887b039e177400385ff041e009c170824d04aa02e40c4804f15320e9c50587d1029a2364044866f0e6209c4000828d0ae2152c11f404f8c0e013c0c08568839f173c45481d1133a044419280510a522ae402783390b8e073c13143af8b9e25aa1ccc29107da2024453801100821ae409bc8f110f104ce4b5884c808323e4488884d05f20102077c8090b9e03bc1a7813315320d941d788a303de165c505896b012e1f44426895b11d20dc2099c0ef0266181c2e7862905a601b419b84dc8267181c46640ef901204cc09b8529095e1f4417c80ef10720a44169806d1366228c48686b911e2260c2ae8748859715144d988a28547025c0c0859081df118c077422584a6161a077c2250a520b4c2e7841701d203bc00f850b0546172c18f8259059606ac0338142844b0b4c2028409073e05140338258826f2024466813385a6173c06285c10b6e181c305852915322134208841905da10ec09980cb01d204dc0778399044a20e447288c70e8a2c942f94439825e04b40cf803887db004445383c3861e173c5088b550c510dc614982ef055d0b7621d86ea859b26cc29441358b9e182453040ff84ba2d32020c8cf0fa1004644780c5114e04d406f844d00221fb4020883916f6228c2e685ed12ca02543608af30aae23fc2a48ad507b60f0c021834f0a6e11041b84041802204d402088a6812b1d3c490874515be2402020c7ed111e113406f80c50bda01043a282dd12021f4423d88dc80831fb44478af30a86152443280950b9a29b41b783db0786010c2fb8627062212d4020859d08e2172a008c135111e229c0088500802f053c04a8511002e0b3402a8a188023031406f844d0b762bcc2a185eb11520a443c4886110f616442ba801111461734536896b05d60c3c188884d168220243e885ff0d721b0453a87e30da21d7447f81030202094c16f863508ce0954261870d0e1623ac345848b06a5004606280df089a16ec57985430b2215d42cb85eb115215140c08209131a0f3454c8011101207bc4b286b90d8223c43ae88ff01fe0bac182884d0bfe001c53a863501fa226425f83ed087103fe001847b08de11c4528821f1132213412b843880230c3c508849d043e23ec4e3801103f603fa2ddc78910c221ec3a1874f0e8a248446f896511ca074c1758aaf114607bc4048a1108f609d445f8403136e093427c85150b7619da2f5c98d0909170e4f48af286eb1ae4478871c826b229c3d881350fda0dd4280c22710710fe6323839f863e06aa1bac2d304721f441cf83751152223c58886b911e21404182884d0bba08341fc450185a60cf40d5828707f301b430e439f85d60bbc2e1884c86eb223c11c87d101c60b4c062832310720a4419281ab090a0cf403382eb0fc62c4407e86b9118e050c478874508760b0455385f28407151420741c985f22bda09ac7b1111e03144538237026a07242f8820310ca17cc207874311e218c45964203913218cc2e68a690a0217ac23d854912ad0726302832503560c8c41c82030392228c2e683350c51072619281ab090a0c8c41c85ed111e1434207845d0f0a0f640348723070a0dac0e44203852217b419e82eb055e1ae44788631081d07262a580c5162a284c56d85f30e4a0fe448a41358bda08dc3d8888f018a22a40e488a310ca080c2f9843b087e17c41ba83110366191c41c865115960f3c1b88135109a199c4048a11141628c209ac08f073e087c09a8a328ccf199c47c46518ca21ec2323c2d106790dd606282370f62072443282030be617c4447843f087617b445188a90fa2038c32386b90d7e239c1ba884d0cce20e408c89cb06e2256c27b83f31711199e35c88f10bba001c547820d01fa023c02c43758f6217b406282370392219410185f30be2223c3e880e30c8e10fc451831710722a3c0478371060a10ec447800312d616b42d9837513ca12d2326c8f10c610dd621d846f085e2b2c1b842038f6207242f6888f0e9e1d144908975040617c432380e306ea1f42323c965056620e4306c2930bf70c5c4264375862217b445183f91416256c1e78a310005080e16e82030fa10b763a789210e8a17b4071858112022a4c40442038622282c001849d15321ec40d9874311e20cf416888390c6200120e4c5ed046e223c2e6896b109a0a4c16e82af0d8223fc2ab8a6d061e0c443e880e306ea0f0c1d2834f0082254410188990392099a1bac5ed0b9a25ac42682dd05260abc2ab8a6d06221ae447888a90a921bac21d85f10bee189c2cb83cd096a11bc1ba8b2310710dd608c85ef13960dd452684328bef17342df86090c0e1b2454c45ed83a607a40f088a3172a202215ac2ef05690b7617582ed05de20243e8896714160b743038a988bd7038c3e88311141612745628a988b8f0f9c07b85ca801b00342e34165801a0592113c00d044d17a600686ec8bcb00344fd45d3801a2a5a17bc00d05ed17260068b488b8700345c141ab801a06aa2dcc00d0d4d0cbe006832e8b57003458045a1801a2afa145c00d05150d5e0068356834f00340d3459d801a) (ReplayFast.packedGroup 6 0x1514062801f11e61d0c2f9872b124207bc568884515ce25ac3e485cf05f22dcc439413381fe21fc2a280c5003e23cc3a185f308761cac4908889039a21cc0e788850c8600040ed87c902660c8c41841db8376128c42f848482670bf447280fb0196035c3f287a905a604cc24241cf818a03fc43f8545003e23cc3a185f311120734439872b124207444d385cf0f920c8c4188291039e2c1c40041cf85f224320e6c449087e00042f2887681ff03fc08d87e4823f18f4442411b8ab2046c3d489d90002190406088888237046c3608713023e2764000411f877e0eec22786410c86222444285cd133224d423d831109c206843e4411b93b200043208643111222142e6893512d60c4442289bf0f9103fe0628549003e23cc3a185f3087603fc3d484c115e6111c000887310ee17442ab835f14ca2bfc1f3862d023d03fe2a480c50be610ec11b804110e603bc079c03d006503be1f383670aae04040a94041889200ae45c8000803f0ef41e0852c8003000402080ef039e1fb4079802b113203fc10b8839039a10ec2ab8a6506be2e4452c8a710a0a007c08d846f06420c8c26b41cd9046073c3f680f3005615242eb85f30e9e248407f8217107203bc44c85d1039a076c079835f01dd076e00080ef07ce105c06589ad0c7a213419488a8839b226422a80ee81ff00ac44c80ef08aa073c3f680f30a9203fc1b580ef0067155c1af8b91071200d452c8033020103fe079802b0bae2264077855706be2e4422a852314b213d441181d3019603fc5a98530805703cc0e787ed083a177c2a4800101de00ac2ab835f1722148c41181d3040204043ff85f30e9e24840b6884d0b2e0f6410f410186be118c2cc40ff81de00ac00082fd05e21f4407f884c81e703cc45188391046000431e88a9039e1fb40f48001063a21340b687c7039e04043f64147860217a419e40ef828e03bc0ed87d1111e00ac134800114a606cc41181cd06620444028831d064e1214145875107a6039c5b7898f0c75051e41181db111e07343e8832310720a440e787ed00560004198831d064a04042d5884d0d8e051c2fc82f112bd03be015826903b6294c3e881cf01de22a446885a083b7208c0ed888e83db150c2a4808a83b7000417e80f310722c4414885890c7a226445481cf0fda2a3c11941cf8bd6073607788a8838f03dc1158a82834b15742c84185851201fa0b1c55d156500ae015882282a3155c4c54133837a2ce208ec33d037a1212080c31d10f20a64426402b805620e4079c92f000103be31e800081c3038c24689c880570004015863d0bd622a205cc2fb0ada013205bc2d313a50106207863d115100ae0208983041a0a44000880905f61fb40f089ed10f218f445480b5114621942b6802b0cbd02d600a804308510106020884d0522000440482fb0d8e231c48887ed0dca074c48688a3056215640b880cb0f62035c3e88303016a037c44740b58ab217445a586b5016a0e6c24d81c6816b2a641b284ad039902262e8835f0a4a101c20c40418002202417d82910d8e231c15880cb12221fb437281db03da074c48688a30eaa1a7443d88610f1217e416f82e104d6095405b86230cb211ec23486f3074e122444785d10ab22d2c54c83e906be1062015c0010c7a22a418e884d0bf2121414882b910120bec23d802b0d8e231c34e8361121a244415882e103a6228c3f680cb02c6051c2ac87d1036e06140bf8335014a092a015c09b109a000431e88a90c2e0a4415c80c510120b0c4c1820d011200ac081818913b62a2c0e981e10fda019c4ae402b800221342fc82fb10f621843c4808d008200ac2348a008113084c10e87ed009f025c0454041800221342fc82fb10f621843c48673011a1a3c01586b90da20b7c17082550172123c0a8402b85f60d84158802b016a2d62000c001104500861158b84802f115c055401180a218ea000c8a7002204d4453801107da20240278017107200843f6829100020102010c83905221ec42e783f1018a008404489a70fa20be406b88e50d72231c47886d111e61d142f9843b0ffe111c2ae83e700de0a8c4b589b30b22213445185750afa13dc29688a917120db42ff80070dc228e4080814d07c9022641c87b10c0e182c2948a99109a282c17687d116a224ec44c40218a86008430386ef153100862e780211146151415185290c4d00862a189970b2214a41658180802f1ec440480c500421fb416780890ffe00343e880d701c21b0446386870e8a17cc2a180170a8a228c2fb82cd132d03863d880d710120be430682b081131ec42e783e701121d3c49080e10fa212bc1888317109a0a4c1768ad10562228c0658675161d03864df85fa81130f9c16787b1018a003418b87d1109a035c4df86b90d8223cc3438089087601bc1e4855d13660b2c4c6859111460cbc2ba84f7023a0dac296408987ce17cc2a180170a8a228c22a89b300df173c294806e804308dc2e780c50f12218443d8323062e096419088a9109a026c26b829311f20bb435c88c70da21d141ec813308761ffc1f385ef023610bc2cb837714fa105c25787d101e60084112404f87da202445380110b9e1e24430887b024603bc3f6804f01121ae436086d105760c8c18b831f04b222a442681ab013617fc14982ed0c8e0b8416f82530622093c12a87d1044a05240a680e10ce6))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c0e0804286c722bc2a5836307d217ca1b1c2670c8601c43dc843b06c6225c26dc43f1142114608c82d10382050c1b9c06904b10d8e21d82670c8601c43dc82d103820cbc27283c1075e0c7c190865b017e1362133c64300e2210437f826709b627dc45787b9038210ec19783c106c6225c12587d906e620ac20fc4f7042e0a440f482fd004a0abc30c86b911e2193c20f82c486e71ee40e0843b065e0f0444b824b0fb21144382882b132a0a440f482fd06da0abc50e8a1286c7070421d836284cf190c0a9c32f011e165a021c08f0086054c1b9889680e3099c038863d07d2136c2f985430a9622bc021815284cf18f444b8267115e152c1f48af289bb0cbc04783890456082423a83c10716279401b42678c86099a1f4c0c51055099e03884db0c7a0cbc13389f286e70cbc1b1c363078108260e181af04110d8e198882a84cf00542ec86ff11420e24133847506e60d8c3b44071889a01c427143b987d20ebc3c0407180e21744223844f0c7a22842ab819d86be2994316812984e20ebc2164071888e1134227843b09c613742a485070c7a1e5c45088af065e0f9c27b84e5077e0b3441581e900e2092c13887d9085a035c17e82b70d721b0435f88f30d0e239c28d8593069e15d42bf85bd0a5a0264420836b013617bc1c28435094a015407e819d025101c641581231496066c0e181bb01321f6406b82fd056e1b0435f82bb11ce146428d861f069e164c0b784130afe01c41dc899089cb0cbc09983c508d200041d781af085a290c04c44e38c7a225a26ec447089e18f4450847187ce03dc115857b011e11c226dc5490a0e17ca26ac8b507b720ac26688970b9e074426a83db0fb2221c5948833095e204442a82eb14d2078414988af09af152c37544d583a2173c22784cf8402189a1edc0c5099a225c26788c70e8a17cc2a185490a9622bc1af83da899f035c26688970b9e16044df881106122152266c5f5089a1334408830f12ce22bc2a5882b018a037c0f484ce899b20ac22680df099a037c0f080c5089a133e04a85f2899b17d42a185490a9622bc4cb8b79008611ec17584388223038c4b0870112421734062838f0a8629b44b582eb11fa2152008c1110021132e2e78968899324ac31444c784e20ebc50b437585260dd415844398b9a2a74290834f03a61584201401f803e10e205dc01f0175041e00f81068013007c00444c3803e2362056c01f01590ea600f83a88973007c2f144b5803e2ac2254c01f0aa5129600f89128947007c43444a1803e19ba1cac01f0729127e00f868a811b007c0464039803e00e2249c01f0cd90d1e1a38b78855b037c1568af2868f181c3048347092608dc187848b0b7e1734364449784c60f02247c2af056e0a4c24744938b7e17343648492892b07041e54493868e182430385bf0b9a006c00e86df0b92156428f435d8baa261c59143478c12181c2df85cd06ba006c00e8013068e149a1aec5bf0b9a0d74293448f9092038c3e1448d8f9a1ac43cd448b803a2cba05ec5e705160e64217401f803e02f2244c1af013104ce19c81c30001047e14583c4817b04cc19780bd023e09ec444447584560e241c14133817a04ca238c32f03b60efc11583cf05ee0e0a208c46f08ea1042234c26304e20f12057c3cb015e0f1200fc01f103511962f3828b1475073e0e7862688c309ac001445f865e0f1222dc32f0b2d02f605e881a88b3073c229c2010c55082604c82090b2911061b381c1078100260048562815b17840564429802a022a070c2fd01c1109e0f48aca80df076c03744098aba02da010c45d0041073e0ed81ce8357024c0d5415b85ae056a203c5590d7910162318b1287db136c25c43e589b612d21ebc4db09ad0f5626d84d4800313c400043d389de00021e5c4ed00010f162758000878313cc00041bf837e00020e1c1c3000106a60d48000835b06b400041af835e00021dfc4c700010ef624b80008777125400043af892600020e0c1c100010e9e22980008733116c000438988b200021b3c46500010d96274800086c3139c000433987ae0002197c3d500010ca62728000859b133400042cb899e0002146c4c900010a2e265800084e3127c000426b894a0002131c3cb0001092e2518000836b06d400041b983720002117c4a9000108962718000844311840004201894200020ddc1bb0001076e22f8000817b007c047801f0402000411781db0fca03141ea823f152a08242cd824b044212945058225142228243e4887f16121ea405e80e30c5d092e24a8b5d1412292443f87a9017a29fc2a585c2847f06042c7422f803e21cc10080010942023c3bc859b04122a52112c5cd06dd088600e801b00260f120edc1db0002007c100c40f0c8222220edc01f012e24fa05ec43b0f521134223887310ee173c25080f704560f9c4998931130a071c05e822f0789073e2e086070c1201ba0e6c0f70456019208dc0c50be503fe07d8a1d0b79007e08d80010266007c27b887f039a21cc2ab811b000211242d384f501fe1d4c53687e503a60bac2a486ea839b007c27b887f09ea2e42099c6431109046e00f84f7117221fa07fc01f09ee046c43f401f818a03fc43f8545003e23cc3a1872b124217cc099811f0c8200040e68801061e0f0c11088730f92113407187a90382109c32387e5136220c20e6c0ff10fe) (q (ReplayFast.packedGroup 6 0x11c3fc841f0a7b13a43ed441f8bb6107c39e44998932203c32181db082a0cbc0a0803d0901065e07b819688d318f429e441588aa0cbc145846508d2163c1e243a787ce0e9c20a43b9889202d21dbc1db077106460c8864b0e720edc4b245bf865e00022ddc545150e256a12bc2570ff516ae4d3880f0c8614a2213c7f701da201406587db084e202c2d580b50b7d16ae06580ed0fee109c40580470ff22014224843f100e1c644c186c7118e16ac2dd45bf8b6e203a2ddc7f701da20145c382e70662203a213c0470ff220142868b7b089210fc21384dd100d16de2e681188b430c4416986410b4220422d5c0470ff2074c4b287f68b3b16d4535459b837a02c22ccc2fd0fed163e1d78802899f179c26740b58fee02d407187bd01be1e7c321823386620b9a05ac64309d2011c3fc85db0fb6190c31e8811016a1ef411985f30e8a059c3fb42338a8615240288390816b1fdc31e8811063a1fec32180470ff21f6c2ed8b7b135a0cc440586b9118e23c43a285f30a9202d411982e7041a201c3cf8105040916262ed8549125a15c62ed8549124d154e1978367000110de02387f916f61fda023c5710646204431e880f16f20c8c408863d101e154c2c487f705a21e7c06f80c5059e1f6c21b880b008e18ba2c4c5890646162e32088108b130c7c28885710679161e283880a8ae310dc191831704b220442b887fa8af7070419e44378aa610ec2268449086d15c63fb82eb0baa154c14982970c820c443de833901c61aec15845638aea15341e945618402070424d44998b9e141c2ab835f0956126431688028aa7201419188110df214f64078641039f173c10081ce832f0f9c22a81968a5306ec125849a89ff173c57844d7864a14441e944578b9e200c19fc4ab0c4d0a5e31e880e805b0abc552891b052a0a5c016833e871b14141c64437887e1e7c2288806832f08ac11d891f032e0f5a143c217040904661a383110c51031e24c8648805f046422b84370bde0f9c53d8433018e234c01782870332196a0dac1b50442092c1e544cf874e24c20a4c55d029112be14683bb07a511d64ad834f0a51053631e8828829301b41b384f2828705340a484a080cf019c0df8142829f00f40a7435b86b6213a15ac29305690f56036836702850e6e23783d486b7017c3e1418f8736098c1ad83c1078a11d40c740898ab602220d6c1bf035a02621f5c3eb0695114e2e78452895b0ce404c449b83b60fee19783c08727066426c41078f420bc43db40e581ca1e6c082809f0e8623c429f87be81cb03943df40f586ce279a072c6ad01ca1eec04f874f12421d0c4788291024619040e0816505a6126c19e85dd05d60c3c10682af0f7a074c56882450ab21f4a072c09f0e8623c44c1820f0c6218f43eb84ad01ca027c3a188f10a7e04241ef843f0e9e248414887c501ea28443e987bd07262b4425c87c30136087a072c3df087e027c3a288df0e86082c3b387c50c82176c23d826b0776248c1fd86a301ca0d3c2af83a50fa60d4408344ad8c821f3425786ad0ba212b2257c09f0e9e24843e980fb1362032c17582210d5a08042e788630c550e46197858e81eb0d1c1c880f50f7a23e43e144ad868e133a24dc7e10f4a08e43e1440b8b2201b40c2c42303090aa630b82f105fa2c0c42a81550fb1036e0f380db12c909860828103011a00e436984fe84bb0d442614155860209740aa839d07460aa4371807d04c10f6e0e88628861307ac5064205818a2702006c20503a2269c188889716f222bc41580c507b620440f783090fea00341518239108215144d187b886130744188882b16f222bc06289a7112e000c11784490a9617cc3a188f106110f6e102831116f222bc002854511ba12bc44b822f089203142f9874311e223cc20583d9043e215414983090fea157411c85910f72159c4ee82ac86130814188800507b618c4184440b840a00141888b79115e0e1c2c987f50aea0f6c2de83098f720fe442042e7865e06d41b383c084e7112426b420591ba12744fa41a78876069c4578643116a07442e780c50c4e08c410288c70e8a2e3c2f987f50a8a0a8a102c1d10c520bac06b89bf056e21540f783091021069e32188b5068e173c06b80c5087618a431382eb0462102c2818acf153a074c2a18907056d05660ed81290781055612e821f00f20c640d38301040a0b9c0aa81590dc609cc21642058ba620ac102842d095a12c429e4205840a126c29ec8b50662225a1c6c55b131506ae2ae832f071900be05f8119035625e2016c02f005a0ada21cc503087100562a4854b002a22ba29bc5cf099d00560e885cd14d2005429e83bb085a14d6197823e8363225c29a8237103e0bac18e884905de0bb419287cd100a069c19e848503620b5229ac81f167620d2294c32f070906e60dc809889130e2424445218a421644144858a8a4f0eec1358662835f06bc166800089130cbc1458133064a12240004525813602b20a5c14b029a130a275c48510f20ce413d40a784f209d4053818c823f10ec08f418d831a13aa08fc6c5023d148e07b822b13dd147e1c483c48a2306bc0e180988a0f0d1c4cb450183de26d2279c32f071513c619c800089df0ce42c944ed85da2122275c283013113a62ae845a89cf01ac12344e58602138e19e81c3043d0fa6223888c86c7190c01583628087) (ReplayFast.packedGroup 6 0x10c62c4898d0fb9109e10684e6884710ec2248132881f175c4d74297865e0a5a128c5cf163d07f62bb82510ac905c62ad81fd02e10f1e31e88ac877b0ef416343b98c820eea1d6c47109b90e6e18780a6871b0cbc22041f983f2003a0aec15d06990d762f0843086af0a4c1778ad8860307f4007407f884601fa163c2c704d62d92163c7ab045e1a8a152c2cb00010a5e0d68000804f0a64013427f889e113440f81cf088e2084227814d091220aa12bc73f001d08e61ce83a3008e266418883e484070c8c18e8813038f28d440a411d85a604720dcc30f001d065618787bf15a2003a096c9bf126d046606b81c881770c041878852816b15ac2b7849e815b15241ae406b835206e202cc31100b1018e0fb838c80b31c1c188800f00b2095c1888b791122151440f81ef00d6018c3f48357131a20d411c82910d8a087c27686ea80d707bc04387210c82248444b8ad1063a2122031c31116f222442a2881f018a018c2f986410d8a0fe40d8406386222de44488545103e07bc3c1874f0e8a248434f897515a200b4424826d062e0b1a02cc3111416000c24e80050cc5011e3038966803f0bb4375400f801e203c440800f101e016418e87fa801f003c40387f700c62014023864100d602ec00f406b808e1904035880b0a9614f2035c11905d62de2023c11905d6204402382030159011e035800f100e018c402843f008e1fe43fb85db0be61d0c05a80bb88f608bc42587bc816b23c40358811008e1fe43fb8291001e201c38e879f06ce0c9420a406b82320bac0018063100a011c3fc87f7001e201c408806b0b9a202c1018a0f0f7a176c21f85f30e8623c42fa82910e3a1e7c08c82eb0962127440180b50c6208e43ed40b5832a0c9c1cd84c880d7204408c82eb1269018e08c82eb0b9e018c32089351021018e2e78458801f1fdc00783890232018c3de82ef0ff6190418e881080c70584007843b08aa201405a880f08ba1e7c1c485b71016018c101858a80c7037c02387f9052202d408c85db0ffa1db457982ad0e861d140f981df11e21b4446f847d00c6033c4db8aa30dae0bfc51e83970c822044148848513060b0c172809b04fe00e2031c0b5101e29dc08c401f93c60462007c00f101e007c440405982320bc43fb401f838e2014007880f07721222007c0630f3e011c3fc85db038e201402c87bd025a003c2a28af30e8a237c06c844d02320bac001847b0806007c28a80950fed007e0e3880500b21ef4031879f025a003c27b8545008e1fe42ed8af30e8a25d428c81d30a2e0d541a888df0e860a5c3ed80d9089a04643fe876d0fee0a440ef801f142a0ff4244847f0176204200fc0470ff2176c579874f0cca1d0c47980d9089a1ff43b68343041a087400f855d1661003e14b87db038e01643de8063025a143408c82eb008e03dc11580970fee0bbc3fd89cf0a9e003c10f806b0d550a5e0e3880500b21ef4031879f025a03642268436825b046417580ad96f2202a031c0590f7a071c402811905d6011c3fc8b7910161fdc17780e30ff605943ed8b7b1362112454784dc80b3011c3fc81c70fee0a442db880b100a176c031879f01be113402c80fd05861b3447886870e8604b457980550a86080c2a2881104561904279405980c61e7c08c82eb04ae011c3fc85b71016071c3fb880501be11345bd87db0522176c3fe86411022080c26082ad0e8607cc47882c1041a016405681ed8136121202cc09700b1018e0d981ed00c60b4c2d083d480c706cc08c82eb084e282c09e806900c6020c0c3822f0c82121440841ed838e1fdc07e81ed05a61f6c2db880b0a96011c3fc8291100a046417585db058623c43a185f30892095e117800283db06cc1d68118838f046417581c703da20cc2e786070c12095a0f6c119038e2adc3fd81ed0b5e18543098257854a200a0f6c5ab038f1ef408c81c70ff60bbc3fb41c78f7a07b412b81c683db04642e781ec84af046430581ed8b32203a0e3c7bd0fee046417582fd0c52203a08cc1ed052e011c3fc87f70522071c4028119087e201c12b8b1111ca0abc3de83c70b6e2c2212bc1c7100a0464224844d0f3e070421d80470ff21fdc35c88f104ae1f6c19783c104d60eec40185970b2600142ab857501fe202a12bc1c7100a0464224844d0f3e07040f680470ff20b4c0b2825707a904660f680470ff21fdc08c873d0fb619042744119808e1fe43fb81c7100a202c08c840f0e9d046640585cd03da011c3fc87f7038e20142ed85f30a86141c320811908f609ac1dd87bd1006038c21c41ed808e1fe43fb8291038e20142ed881103da201c21f83df016a203c23487bd01c62c444e488c708f61d142f982030b0d11a60e3880503da201c21f80b5101e1fdc02387f90b6e202c39e87db047229d43cf41ed83da2042207c9210b9a046458887bc83db103c407848903da17ac3ed43c78fee071c40280cb01c6037c3de83c70f3d07b602387f90fee071c40285db08921cf440585cd02321ef424180e30d8607b42f9445782661212207c7f7038e201419880b5077210ec226828b092a1e7a0e3c40f0fed065e1f381c714f2065a20fc523032d105628883cb07820b2c256440f88d2204420a86050932202c02387f9081e2b2422b857d034a2cec3ed441588d22044207880f0c8614a43de84691022105440384991016))) (q (ReplayFast.packedGroup 6 0x22ba025c0ff0066012c28680ef9286116a025c0350066070410180ff009620941b3832f071a0004237863d105603bc13881691039080e41080ff809600f41018033006a0d9c19781410c9a00cc01a82b90e2e1d0c31e8267040a03fc3108904840b0cbc1c683af04e205a42894203828e080a080c5d10b8a26e40804203824a22440198035024f0cc41c6404b807a00cc01a85490bb6012c44f882906ce0cbc0a388ad0282049c44a41478b7a1cac3678630824f10fc1ef85f30e8a0d9c197838d0aae237c23d84bc8097012c019832f006a0d9c31981c1071a00041dd839281e70494412404b809600cc0e8853701de03cc092c033005503ce0198537006a152444888250bb610fc2f9874f124203cc00182e705d62c443e940f388f608bc42587d281df0ae427b8589087e06c2025c03303a214dc446804b0c52000c2e68821045e226c3e785bd01c61cac49089b0809700cc025802b1135012e17580ff104100ce11b80f30876112422186430c82012c01e888d113e0744410863f05d603fc019889a809703cc224843b006a012c09280ef103d0496025864101e6190c224843b006a085c2a482370bb6049439585710a6613d41b58b91112e22543a985e712da26642e682390d9227bc245412585222484077889501c22de2025c64101e6112415c804b03622242025c64101e6190c221843b006a15242ed812501fa049c025834106d60db437081470d8e1b2c46386790ae216f42d388af115a179c2e78485123e06f43c280a5015210ac41280e10df5051e10b85490bb60b1448b820505361cac39288250d3e25d40f5823d0052256a093c2170a661cac36782c5040a049c14c8b61102a13fc41441258c8203cc21d82170a92176c09285330e561b3c09386310405049e318882a824b0f9c10b836b086a179c45785bd0e5620ac367885881e703cc14141078c8622b2070c2eb061e244400740358a92176c01a8127005600d410b85490bb603840a3828d0d4a1d0c5798283088e0ad42de872b0d9e0bc442d881f020e08140928ada85e315242ed828d0e86038401a814715e60a0c22382b50d721a9417881cf113d0bc62de872b0d9e152410b84470bb60bf4435810705e2092c3eb827f01ae2b6a178c32f0876126c1e283bf0a220c2417884128613290c17b42fd8402173c1d382f1819626c413f42b5915a073c448428d91e6152447888c0850715242ed85f2828f15242ed8127898203ce2a4874311e223cc46040e1806a038431e864301e609fc2c4410786120a74025836d0dc20a6c32582c503b2049c11e40f3842e15242ed84f7115e03cc3a188f113a9038601a80e101fe0a4410b8549046e176c15c863d0c8622bc07987430e9e23c44798921058a14cc5a088e501fa04141b58891024a133c21140f38be6111c244889a81c30a441788621026e1c5c3a1890500e20c7442740358f4200d407087b3020e03fa070c283028e00d408387b70f42152411b85db0c7a1ee407086b90e8623942f987cb0876122407940e1806a1edc31e87b90506051c08387a10522085c2a485db11e223cc16285710a6613d42d2828d0dd603840e981510f590a3624484210f5d051e01a81070f6e1e8414882b9046e0b543cd863d0f7206ec19e830d001e244424486b90f5e23c41fa41078f6e1e8415c823705aa041c17d82fd0f4a003c0a3879a850725cc01ac2170a9208dc2ed806f05061b2c47886790e8616f429985f30f660dac21d86c50aae00d2141c6310f410946037864106461ee2063c3bf079501be03587b904a21e8414183050f4a0a4c1758a11001e141c3d981ef09d21e742a588f90dd61ae435f843b11ce0cbc1e08511041213dc4ad8b89069e0f741f985930f5a15fc03785cf018d0826197808f04110a0e00182518f420cbc2208251047f023c11f4251845e1e6c10087cb00d61ee42ea87ad065e09ac24884e90f3a1524128862912d62c1c17587a5001e235c2ff829315da078435c85970aae1ecc27b898107e6193a128c2010f5a08bc3cd847b09d21e742a4884b0f5e1f2c19784410b5a16cc2e686250f6625f41c485930aea15fc288833d05aa0b2436e84350f4a0dac15a811f943a103a035c32f0b2e181422f806b0afa26742d885ad0ad228ec14182cb09de0262035c45f00d616b44ce406b8c0a117c2a1811f002218ec2eb85850b1a14dc4ce800307a61eb421b82eb00d61164191879b0e9e1e8c4908b10823f181422f89970a8618cc145828d0f5e14742ec826304a2047c00187a109d20bac3d6897d0dd6117414980950f4a038c185879a88bf150c23d822f0f3608043d6844108ca1ebc42587a0823f047c3d6445d8f5a1ee4197845b0a8617cc08fc4b3023e119422044598be610ec22f4441877609ac28e4431924a003a10cc2191305108e44d8821106e1cf43f54203890a0f6421187a1040610c42ca420384fe0c8c40985db0a8615742f987dd0e8623c41014423890a0f645448485084610e61b38132884712141ec8439090a0c741918815102614242ed829909ee151432188290c0a110436588f10cf21d0c2f984230886207c41085e715c218ec1b58a548883176c1608879041a10243ee44318aea09fc24283d9086210e64a18596886313dc19188130862121221bc5af0b5a0c8c40984850022185c25b84f70b9e207c31d85750846) (q (ReplayFast.packedGroup 6 0x15142eb87c3003e1eec053879b019e0b3c3df8293055a074c0f7823904ad033e3e187d3013e1d3c49080cf038e03fe56887be819f007c3dd85eb0fa6007c053879b089a1f0404f874511be11ec06787c30bae1d0c4788a3d0e9e2484368829909ee15143e287670fb217fc2ee864f04360f843df85ff0532064c1568b4115a20e5c0e982eb05ca093409240a78f761f0c11382d30f7e027c3a7892115a2071c0dc811d067a12ec0c680a7026203fc4e3401f803e10ec224844d087e1e6c3e78451065e1f043448032803f1f0c00f87d906461f0414c809f026e1d0a00fc7c30fa615142eb80ad0f82050400f810f0f7e094414982ac803f1f4c0a087bf0526007a004c4f70e8a25d457c88df0e8623cc3a58a410fce1a8414f821103b20f844a383ab137600242b983950e6505060f487be821f0b441cf82568073075c01c407190fa0c7431e82a8807b01c401e8b1880e300f445a802b115e13a43fa854b00e21d3c3a2892112ea20ac15481e912360adc0b6856d01ae21540aa87d8819b07e443a403d819a225c26687f5007a00343ec81a109d1033601e800d0fb206840cd8201093500f6415803d055222d400687d905de21540e882eb0c52173c44b84cd0fea02764c6821e807b00f458c800d0fb2035c06687f5007a0a044378797029e1ae4360814111e21a1c15d88ff112e155420d8b6312c2120c21e8b57031200a40b7809d00c2124c33586690c9619ec10c810e829f035c4df88e510aa0c5c420414183a2031436088c70d0e1d142f98141115e265c4d98230828300343ec81a701ae048c2a283c91082065c22288a0819b00f432184d4807b0a0401e889701be13a43fa84cd116a01c43a787451242059c3748a210fb207840aa8854807b0fc414080c510de1e5c1978141115e053c01e841d08e2151427b85f30e861d3c3a288f3124225d4066802d03be07cc32586e106da14b42ba8594829f03143cb85430aba17cc3fa874f0e8a07a4094c92112ea00b201ec03d0746050445781db065e0a0406281290e9e09f4332892111420a045af8841056e04bc0e981e900aa1fd41c5814f048d04a60a088af065e17cc2a2820902b100f60ed803d0a6a04a40c7842c807b050445781db065e0a04062803d07060d3c2dd81e9050905060ed832f0ba2155c1af8141076e0674316842d007a0dba140c44f088e113445088970502155c0ce4281889e113444b81cf116a0a04227844d112e14a43ec8283118e1d141b1828589d21fd2141c8af11ca0adc09681c9108207a411182cf0fe90a06227844d112e09f606b85290fb106762e8819c84f3003445a4277852219c4421863684eb037c1ba407f80fe0922134c559169507561f8805903a900fe206803f076509862e6826b1339096e2ed8aaa81a30f8c06883fc81bb0d5406e894680f7181c0fa403b84d200ea007c07b001d05c60b8800e84730e6c007405984d2016205dc0bb001d08b6142800e82ab0554007422b84d22ada111c4e5001d08163ab800e814f029c00742038786003a0fdc269091507d6583800e83c7101c007410b8216003a0eac887001d0736501800e838f2844007417784d20b6203cc079001d05a612d800e810b09a4042407d80fa003a0aec313001d051e47d800e826309dc007412584ea003a08bc279001d044e134831481ff07ec00740a1861a003a02ec05d1451016e2ed82170a922bcc3a188f10e9e1a7c4798033089a03fc11e80a104fa016c1308ae281ff085c14e81e303aa192c37089d5057e14c4082836c81ef149410f40f381b2255a074c0c5137e020e4648af28077104c1e0803b076a02a4041407b868e1d6a032c2811305014e32687428043110c22784490f4620dc41a83e70042014c4dc402180ca1f7c010844f0f461904420855d01810196032864110822c5c2424065889220d4221883707ce113c3d1843b00f60194394811301d204f44a6833b02ee173c37d841680cb110c41b80f300f601941bc8377089220d42218837089e1e8c07b839d0c86190441f88410996121411180850b3503de224883501ee121c0bb4065804215242248835088620dc22787a30876247c07f834f06be20ec27b81e90a361c843218641124220fc420806509a2142c17b40ff88760e142218837089e1e8c21d8449106a24c408b891f01ee27bc1eb83d9090903de2248835088620dc21d805314f901ee221883700f603ce2f3853a80f70e041be8449106a110c41b83e7089e1e8c21d89310262105c029c5cf02ed00862248835088620dc1f3844f0f4610ec11580f70476008408b80f30e52057402981310cb608b40e6807b070207d420f841281e7023c2694053889e1e8c221883701ee00840ae808f00a501961f38223054e1f041b8882c80a710ec22787a3088620dc224883507ce08ec08b80f704560e2c029806505120f6404c404b84fe1e8201ac221049603b41e0841306fe04f2019c0ff006a00cc02583990bb603cc2de872b0e4e1b3c3b08125105607041978001097e168c31a412581e616f439586cf01fe0492079c0ff01e5049618e81c681ff051c09280ff006a00cc0e0804b073216fc2ed86310d9619e42b8859f12521d842a64125806a00cc0e0829100960e6410b85db05160f2c00083b110f20a2c2f385490d9619e4299836b158210bc4f785b30b82119432a40ff824a) (ReplayFast.packedGroup 6 0x225c41580b7000e038c020803d116a009c3fa801516f610ec224843f114206e40e080c108c210b2060c3bb018d02de01e8278808320ac01e88b500820be400680068083029402080b7115d029601e88b5004e1fd400680a5000d010602188971056009c3fa81e1002a0a4402086ea816f010c44b882b004e1fd40f0801505220abc139873d087e22840e08a4b1056009c3fa86b911e200f445a8015077609ac067842c808700f445a80270fea005441583f1008622bc05b803b0e7a03ec35c81d111e2030422188a1119a08c4067c631079d030601e88b503a214da05bc03d116a173c053c1b907b5010e0808b90807b009c3fa801510560ae413382a90e9e248407d89f7115d009e27480151056190c45a8027115e00f446386c70ab202dc1068982807b15644158a6d05d6003400385070b9a00541488b11055e225c0e982690461009e01e88970892190c45a801510560314006800701c6120c0b2885506ae0bbc4508b110d861b042f988ff0a8a009c4b0403d8c8622d401e81b905a6143432188b50086150c2a282a3046201b42028176808720ac00a8643116a075400382d30b9e143437e8443114201b42ae83e7137205da01ec1d10c7d00ee17c803580b2001a00bc24b000d005600a87f5044e210200ac841002a0c5c42a4015807620ac00b8015052600d445a8363007a1d3c3dc892105a207044d680cb04b201a40a2403b9056005c00a831710aa0a4c01a88b506c600f43a787b907f2248411080a1135a225c0718006806b20ac06281d10372043c00784530f7222bc44b81e90a960ab200bc0150c8600f445a810f0f71005600a8007002e190c13c4017802e00be01e87b8802f005400381bb05a200bc44b80ed049600d411081b50b3a00ec00b811509b211dc0bf402f802a00bc1688007062215ea017c015000e22d4119882a802b058401e87b9005e030444b80a7002a15242a588b5008622ba060c3f90ac20c5c089402f905600f43dc83f905a20be40f08643116a0294182885505261bac2248443112e22842e7802e814f20ac06280e3014e241c2c040a78876136a052c82b0a92152c00a88af074a12041a78111112d027e22480e308f9022e0ed820907f5007e0dd80068023017c40a400b80be07a41b84007803e1f64005863d000d002e00587c3003e1f6418286ac8017002c3e9809f0e9e248400887d7032a001e3eb80070f9a173c31487d7000e1f3430383d100050046008801f803e029400387cd0c22022a052c7c30c861f5c30280070f9a173c00587d3013e1d3c49080ff03e9022e27f87d70c86007a038c3e708aa10ca00fc01f09d21eea00fc31d0f860c8c3e0829906461f0404f874311e213aa005c00b13ee1f5a005c0070f9a174404f874f1242185c1a3800f0a0e25ac31483d10f7e0bac3e188f905261eec15781d304d1001e00f800b0f76025c003808b0fb1001e00386ac80171efc00580070fae007c21480118c7a1f62005c09f0e9e248411b80070fae1d040b687c300e20abc1488242800f001c12187bf003e029c05287d90022001c005854b0bb6027c3a289750e9e24843a1875d11e20b5c30b87c50ece0a4407d89b1137a037c06989830a7e083c10988eb0ca61b5c39a868105fe0434522818b0af218d42cf85fd1436015e2b784c28023007c053800b013e1d3c4908743041623c4003860b0f8a03943ec8011065a12fc04d805702121efc14889bd0971029e3e980a5001608dc15c801f0fb2039429587ce814b0c740034027869e137a005c7bb0f7e0a440038305013e1d3c490874311e2007c10f89830a7e083407e800b0566074c55780970fa6091c0f780a5022d002e06580df02761e6a003c7bf0f860a4c062800705d60fc40dc809f014e1d3c3e08921004e27b424682b10fb21eec06580f701fa04ec24240078f8603043df85cd0fa6007c04f874f12422b4400387bb038e0a8c116804f0d460ee43ec40078526027c3a7892115a21d0c47880c50a9607a415682af05661e6c067800b02621f64003814082630c8c07b87c0819f152c3a289750e861f9c09885ff0451002e0628293013e1d0c0f4874512ea152c3a7892105660fdc09b80d3055a1e6c4de8ad10016033c0a0c10f0f81002e2a5809f0e8a25d43a186d111e21f640058323127a1f0209bc6010ebd002e3e28767026e002a07bc09f0e8623c4161400b8f8a1d9c0058a2d01ed04de2cf860304ba146a098c74512ea1d0c3f3820f05b613ea07bc7d90f8a1d9c47581ed0119033e04f874311e2031449e81e90e8a25d42a582930e9e248415983f701a60ab44de8ad10da21f143b385ff1712039400387e709f2002c3298a2d14c503063e189350fb2030406787c10f7e009e14c801f0f8a1d9c176809f0e861d3c47886d112421774013825312222d6c5a1824f08da0712067c0c10f86029c3df40c1838e01ec1168b3f0c51007e3df80c10f86007c3eb863d063a1f62060c09f0e9e248400f87d706620fc40ad8293091a190c1c640a785da027c3a7892111ae089c3dd401f8f7e029c3e1801f001e0bb414985cd07e2027c3a78921091a0abc46b81d30f760b4c2ac80c10a420912053c01f0b9a25aa00fc5d70f8a1f4c2a2801f0f7e029c0b283170f361f0413b809f055a1d0c0f988f101ed029e3df801f0f76027c3a188f1062e18c43e0401f8fa6)))) (q (q (ReplayFast.packedGroup 6 0x240a6408180120f1a027c49d000d011e05b8006803b1d3c0948744801f20d441b8a270f45002600783bb065e00241df851e8013003c1dd81cf009e0034023806f003a001c03585d5038e141c30b808109d2000c1828153004a17cc3a789210cca04b40228817104a207c3ee881503ca17fc0044081889a0fa2035c0d901ae207a02bc0830dd1011e00783bb071900c604b832f029201b42ca8235049100262a2844d15e603943a187450ad6237c00d8008805f06b41cc85b8801f003c2a1845a804b15142a487ee801f003c01784e9009e00340378013008e06e418282eb0baa007400386070a6e157c30b80250fba207c40b877104fe205457985ff0e861d1446f801b01de0794004caf30e8a25d446f84f70a8e03740048a3f00ad0096027800d00de175430b87cb006207842c080f30d721afc3c1885b10921b4433085ff0526017401582b5004a15bc0704031821a1fa2017c00f00260704007801d008e06e41ce802f07320cbc0d780010b2615fc04c878500620212017c00f00d60704027832f06ce0c84017406b809e00343038537003a001c02382eb060a06e403585d5010202f407186710562231c3a285f3087e13a43f540818c0e14dc27487e880d701ac040881f109227b43e38b228103020440a8821087e02b2040c0e3151e1602035c237102620d441b867112aa10fc3754047803a001c3038537009e011c001862908f616c42da84e900b20cf44458081012201bc1fc836700d60ccc0cc82968123013c00685d502460b5412c8321062e0ce4017843b0be61d3c3a2892111be04b440f882101b22942040c00300b20cf427486070c5216cc2d6847b008e00740038537009e0034040806f05aa096416483170672164c2cb857503020dec1c484bf086a0dac048881f1122047c09640918baa03642268af30e861d143ae88df136e18d2040c6070c5216c4001888b0b6a007402783f9073201ac19985b30b5a0b34357406b80b2087c18d83390b26159c06182e900d211cc09e40598a220d945214035838227e200ec22f11b9004e197823e801f013c00685d50182003c0098003060a0cec40e881504c6125c2ff83d30b2610ec25f85750be61d0c3ae863480370364233401384d62072007c06b046e013c00685d5006a071c0078203037208bc13580d3018e144c00e8013003607a41038369069203cc08b806f010202a41cc8093012223b201ac617006a0bac17c82c7000500d603581e10182013c00685d5006a0164079806f03820cd40018461045e03fc42380f78f0a087a079c44d15e6037c04a405980b2031c2838003060a0d6a01ac06b03c208dc14986eb087600d403781c101f203dc135801d0026006c0fd8513069a1d4a01ac29300d60784027800d0baa0ab4079803481f31434060806b03820b4407b826b0402034c50b8b3b09b903de21d83fa81e7030407480c700060cec1fd40c78402149a060c04f001a1754060826b04c611845058507060a001c063806f01e604b446387450be610ec19b849681e7013c00683050baa205402585ff0be61d0c3ae83370ac6164a070c2df1472093c0a140c784d60e32060c06b003a004c00d80c10a0e071c001851305d60c140f28847103a0a4c375838d0a81030606081c10402149c30b82c7045e004c00e801b06920d2c40e80f901c6034c1cc8949027e285c07e833d05d61f8a060c2010a4e185c163847b0036004c00e806b009e00342ea806f0a8203642f9874f0e8a248446f83fd0b522074070890101d2138c5bc8a8080d701ac05ec4e90fb901ae07b826b0a0e282c0038461060a0bac0e384e90fc227c414982dd04d6125c0e0806f01d2073c3f4404f865e01ac0e086050a6e031c30b84af01e611ec13582c70a4e0074009801b103a15441a5834d0692038c05e80c1087e248c02788df0dbe1d142f98549094d013e40e801b00260074113811d16e2013c50b81b90a261bc437e40f3871a01ae302853700d603cc197810900060c1418880070b2e13a42a187e90fba043607487e082130cbc4ef8511095e03cc063826b01ef13a436f40d38c2e11ec1dd82c70a4e034c06040f380d608dc3028537018e0cbc244827b057a277c28884af01e6198c293881f111a09842308a0b038e111c2a485f3007627c4182874f1242123a079c32f13be1444257827b09120af403586330c2e03dc21d802b0b26165c2ba854301e608940e3899d00060c1418880070c8a1d8c06c8af30e861d3c3a288f31242237c4ba8345025a12dc40a8abb08ce02d207fc013010903ce063861709ae11ec16380f3018103de19789df01ee026428882a481ef122419780c70c2e024c0e184150b2e12bc23d826b058e03042a180d281db1514072c5d71519034e425881c818f18142be80c70c7616b44ce80d306c2164a069c0c708ad033e0d887e8818f15f42c982cb0c0a0ca419c899d013216c45c040c1877609ac38740b782c20ef2052c0c50e1102861f38455159901ee28087dc8087169428783fe808323240e4403d818a2dda017c3c115a60002013c0ed000d00560508006801b00bc02080a50086225c01e88b5004e1fd400a882b018222bc05b839d074606e403d80030b6611ec0068b0d01c6212c45089b101c62dec21d8291018a1ae44788631047603f4161400d801a0f92060c041007a003c45a40b78086) (q (ReplayFast.packedGroup 6 0x1462f9874f124201ea012c081001e15b407a8025013a151c19c80510b25009604980f301ea070c08e856d00b202ba007c069001e02c4000c10d021203d43f087df03860ce414c80010b26014401280c707121faa058c13301e9003e03481090102152c09180f5038602c40738107067204cc04e859300020f4c028847b0296207c06c8389001d04ce19c80f30b25016621d832f00b1039e00a80e70c6d02c607a81c3021a152c09181e90ce20b5419e82eb0dd6041c223809d012620da04ec43b026501a6034815500d204e4034814f010202c40f2854b0ada01a4086810902ea0424409809d080102c603480b1029d0556084883e829f04243ef40b180d202c409cc1090f4502c604081390161052e07c84c68273152c0868109105a204c177829303d2027437540b1802a042431b406980d202c40378127810200dc1c640b180d2020408387dd0172052a057c54702a901a604081270fe601bc034806f1052043442982ef0e7a027621d809c80d3070407a80af00f210e419480690161049e09381070f3a088404ec1c1023a027407a4127820e1fa43ee81270f39027619c809d01260162073c18309dd02be00a801f021a03d408a833d00f202140a780e70272263c057414b80a2052a0b1c2d102fd0486036836702420f5204ec1bf09e1025622681e9012a00f2037c06f0f6d020604e808082ab023c2c8403f807e0e32040c08109d204240aa415d84e20fea0aac7ef1076041e0c1817a802f005c24d409d813a041a0a4c0df0291015e062805682931bdc528409d8312181c04e85370c8204de07c81768193074c0b1409d80122244224809d104a03140b281370be603243a180e311e204f41fc883b02be18c43f741378a86009411382d308161022064c8910892057404e818b03120e8c1ce8825018a17cc04a86c303a60bac00183f902aa20ec03e815f02cd02764488825018a1ecc36a844d001205740a4813713e2032457986c305da027442740c9801203240c441378012209409b81888293002444887b3104a062c0c483a3073a06e40e3815500fa074c09bc0d3019319042a1809981f2164203ec5b30b6a0734092811702d2052409b807900fa026406483a08317062430383a3073a18a4313813d02aa00220c4c18b1122173c0c485130956189c04081d083170624289813b02b2002424184490cba209407180c50be61b0c177810d109d06260ac88250012013c0628ac91122038c2418449021a03d442782ef0d8617cc2a18b16830f2c5c07a405980b20f020c1c575006601420c0c5db088e04142f988f5058905fe19e814304b105f619780510b2905ee197859282ef03d41ec859282eb20fc17a882c823f26fc02340e180f2087a048c2930522214c02ec317107d0166000859308de047c0794037802600dc004832f02f602f4344816a806f00243db832f006e05d444a838904e20ebc3d58059000220a4004805d002e00dc44a405d80121edc00984f70fe607942a5832902ee175423d82f90122035c35c86c10d7e231c47982bb0cc21d1402e85f3088e05e42c9857501c2293c023417b801200dc44a8271075e1eac0ed832f02ea1edc0e0800102ee066408f41798fe62cec41f417781f2164a0bac0130012227c3f98037112a005c2a285d7088e17cc3a78921012220a201bc009002615142eb847b006e10ec1b383890be61edc44f874507be237c12f8828806f0fc419780130a1a05dc01b836b09d205d20bbc32f0aba05dc1b5817582ea1ae447985930aea103a0bbc0090aba1fcc0f2832f0a8a175c0ba86bf118e1984473874508ea17cc5798055087e1edc11e889f042e02f441f41758b2600243f9857502d620a40b7c8f9008f0c5c429403793ca00da009c0090a1a11ec00988950296060402383ad09d2227c3f9854b109620a2009c00904e20ebc00987aa82db07042a940cf819e2242007c5d70be61d0c3a288f111be003c10b88e3058105ae3f98033107d03d608e8115013100fe1b3806d01ea00fc0d54145801220a2055c3f903820024084825906420ce4000846f023e160c05581450c3608840e0810904b20c8419c8001017a047a0b3c9f112ca00ec463844911a905960ac815b80a2047408a815b013100de1c18037071505862e780030956288c314404f827a013c001415f85a6050419e4007800e045c54d815e827704f409d800282bb11ec241813d0005056e047826e82b31904004415781ca024c038414f80f2053a0a5c08f072102be1e580af029602620aac16107c9054e0b083ec82270584089400782fa001a0a7c183000d05360ae8006829706a4003407980f2001a0a4c179000d01f603e800681e303c4003414582f6001a0a1c1b7000d05060d98006827f0c0c003413d8622001a073c0e7000d03ae0758006827712c4003413782ea001a098c157000d04a63198332823f18cc26c400d8656003208ec32700190456192800c82231344006410d863a0032084c323001903fe2c2800c81f315f4006405180a20032079c639001903be307800c81cb179c00640e180921292069c0c501e5031e223825a8153120c05440c389fa07f2060c5cf067d02f61b38450816f05ac0b78075029502a606c81a102dd025e07e80cb0fc5024e145800c8123035c2c040818c820202046c08d094223ac12a82a105c502160c380068107) (ReplayFast.packedGroup 6 0x193c1ef889e8033001c00085d501020044004806f0fe6006c11380188037007c004854503de0a4415680171129001e003801100121fcc1698030800f000404084f7000e09dc00c8011001221ac3f9815f004204fc486804d10a61ae42b785ff171223c4368853f05c211ac25440118c820002003c141044e0b443f9813d067900060178001010200441f8802310521e4c06280070036152c0f4801d089e068406b8033171d00760aa882902b6085c27b82910f6e152c0298463007a110c44f80e507ce04341ae86b90015006e0088023000e20a400d802900360204008802310520314000806b0981006e00880230f6e004401187f3044e0b4c0ad806d081206942ae8184800f0044011801b000e00740aa823705720b54016401d8036004401187f3000e0004040815b105200542a287b7018a130400e82cf107e0a443a188f110d61d3c4908193009d001e00d8011004e00ec0a0801501ea01e40428afb000d008e2e7801b014d0046000808100460044414889500821edc033800101021fcc0348073844e20fa034c86b0f2601a4035c54502b501a62258483052224740a481a101c603142f982ad0e9e1d143a681df1242199446f8713032204bc095809f00c10106414804100cf152c0f48050808320a43f982d302b61fcc224848301c603142a285f30e8a032448040338e9e1d14490866512ea1a5413282b301aa169c14a8b7c8023008c01980010d8a0204008881f0f5a03140b285450be600a63a78921021a04b2008c109000202040b280a509061b142a285f30e861d3c3a288f10cca237c51780110f42204c03581a1025e28541c780290b52013a008c4830d8a02942a285f30f960042019c01b0046043c033804110260594019857502ed0106033801b0082043c0b280010102152c0f48051019d019e00d8041021e000404087dd0fd2019c0b2404185a60102033c4830892038c2a280a50be6004636182ef021a0042025c0e3151e26c2020c257037a03d2011c01b000202040118895089220a4062886b0f26012c3db80410a9607a432b8057055a0d5402cc2930efa2cd2020c0150fe60074167815b105220fc14888950f6e03142a282ad03a60102027c52501e9010600a8041022d012e224803b0fe601242a5811b107e014c0ad4049802a058a01dc01502bd00b600a801c804700b401182370036005400e810905a900b60168022800f006c00a810d023a03d403c8006805b006c0878015013a18da011c1650076074400d8081005a1f743f480590f3a01a40e98015038e0454086807d0276013c0118124805b074400a8059038e0454086802d028e010603c80f4805b0054016801c8077024c09d804f015d00b603e80f90481008617582fb02be1fca00dc01b02b5007619e814301e9006e01080010102006c4b885d70a8a190c3db84c10e9e2484568810d10a5006e00d801d013a0424409401d80420004040802d04a2007401d402d83ca175c2a284f700ce00b45c7403b846e00841288096803704240008021010200ec02087a10096204c039801b021a205200dc5d70a8a13043a687130e8a237c3a786650e8623c43ee881703a228f400d881f0182012200dc1a1090614e406c8961003604bc1aa80b500c101ce0408001004200ec02088130bae1e842a284c10e9a1c4c3a2897511be1d3c33281a10096205c3b8808703ba07c40398815060a058440f806b090614e4068847d025e04ac325806080e707440408001004200ec0208771102e012c3d085d70a8a130427b874512ea145c04381dd03e21d0c4788813147a01cc40f80c10fba01262ae8591026a0122039c2f30e8a237c3a786990e861b443a381a1090602a406c8351003602dc4db807301860232020c5d70a8a026422780d7008217ca04cc1d10a8a1e7412887a30dfa1b1406081350aba026428e403b80761f742ae813b009e1644024c0f9103900ee2eb854509ee07bc05884c100d200b63a1874f0e8a00ec479892112ea012401640b1827a0744128863701620bb408687a4816307bc2a289450c7e1b12051c3cd0f55025658e80f48043028c04a8109003a0274409401d810207942eb854500020be402880b100421dd400e40b19676020204ac095014604243ee80810a8a00043ef80b90dfa1fcc22481d1019e04d406080af826e1b7a051c0950212000404080a312e2151427b81ef04ee02bc21d84490886008405c87f3112a227c10b80e507ce0d7435286b90e2e1c0c07d826d143502be0f785d70a8a03b42f986eb0ada1d3c13687f3084a20fa051c13d0c6e025c3ee809d830605da04bc13d0c6e07440008081012e112431f80ce812f07bc2eb85450be6251402982ed1349025603682d3044e157403f80ff0b21024e09e815e80f7157403d407181fa01c2030c66b0e16018426280a309c1007600e85f280f725fc03f40698a8a034a033c0df012901660a6862880a3112407184831356046a017c643000300240004025873200bc04b8066801f070c41f889f16a20484037400189d2042403480010fe602042a5883f001e176c2a5886b021a03d4429809b013a0a642f980c70e861d1444f88f111be25d425182c303d6037407e81571129003e41f85db097e024c44f8447020a17cc3a188f1041622f2000c069001e00940a780810002176c04987eb088e01442a1854502f9))) (q (q (ReplayFast.packedGroup 5 0x1edc414883f16161fcc1488549042e13040c0874f113e248400080cb0046010c0144033800a10642e2803b07d5006e01a8643004600cc00d83d0806700d400580050066106400b83ea808b023c22d864102b5010e14881e105650006050800080830c04000403f82e2000201ec101000100ae015800080770814000403783f2000201ac063000100ce044800080632e44000402f82a20002014c0cd000100960f180008043042c000401f95ea000200eca650001006e4d98000803307dc000401783fe0002009c5570001000e001835880231414000400f8a060002005c35f0001001e2ad8000800b174400040038a1a00060088001000a000431e8003003e001c005800f01c203da007c00b0006001c024800f003a05b2007c38d0017002404080190a9601bc22680010baa17cc3a2874f0cca000c4358145010207a42a580010baa001c226817301be0ab402b804500b1000e0008003000b00140048a1e8007004c00580010baa0204037844d01b2005c2a58af30e8a000c0a281e91201000e005806f0002175400b80810a962bcc3a7892101b21134003847b028a2dec074812d0176000c02e400b80260204005854b028a0e3423d884b001e002441f80bd113d003e00280810096002426e889e8017000431e800900361fca002c0010c7a002c0e08221003208dc004815d071a0cbc1d787ab0b2600142ba816b05a202aa005c0010c7a002c00380208017000431e800f000e080c19781db00de020400c81e90a9600042ea80d7004a0c5c005805f0d721afc14982ef11e6198447386eb088e227c1d685ef09ee256c1a785930aea14bc207821506d60db449883850dce03f402a86b7138a2dac0cf828e804b01bc00382030102006411b82d5004a088c223805f05de020444f817907590096040854b02361d3c49081e9000e0dc409680bb09c5008e07580f10e5d00861018828803b00040cc8329039604a200dc2d3038200fa00cc0010c7a005e00484e90fe5003e00f8016800f00040088083000218f40078007002201bc04080010baa0464463874505f2002419784e90fe600dc2a5803d15e610ec44a83c10116144418f8178801f000431e8011000e049c17c8227006a0b4c004883f02260c6c10f8319004a003a003c007002718f40004007800e00040ac8828800f000431e80010baa020400380110026007c2a5823703de002401b80190936225200cc00900de0ab4149804704ed004e0038011046e049a003c00700320044004806f0fe6004c1e4883e8027020400980090122006c0458894803700244358001010207bc2ea844d01be0c1c15686b90d8223fc1d48043075a) (ReplayFast.packedGroup 4 0xaec47f871302060f84054840300ea01dc03086a90005003e0008041004a006c1a786c711be2582005c045107e113c43587f302d6152408d87430e9e23c44908665050e01944b280db034600e2002c01d08aa002c00280010f6e20a406b81a1089e001c32080e500420be40078685082201c2007c8e102a5000601580450002005422480170c8620a400782270fe6152408d874f124205ba007c0450002005400b86431052112441f801f0fe60aac176800f10a5007e000804500da0b4c03d401985a20dcc05f4017808a000401f80110c8605ac2ba80130b2100563218895004e007a000c001002319040844001801e000400a80450022011422485d7000e190c3c9886b0f6e20a441f885301be19c41158a2104ea190435c86c1113e23c447f8a3d08fa006c00c80170e5e008c2c8838701f2028a011c04507de02cc51086c111fe1ae436888f101de044409880f5009e11e44c1809b08f608741a984b48037001c07a842713050056022800f0002112400a82d50c8620fc3f98853015a00b200ac041000e0054320843101e90046321879310d61edc41f805b0fe5003e320810c80032ccc022801b0002190c3db88290fe6175c22785490be61d3c490816f001e004401b802e801f002c011803307a2003c0184001808a006c00580050c86)) (q (ReplayFast.packedGroup 3 0x24843a2800b0fe6152408d400b90520004113803f15de20fa003c00b000500160018643000a0e7c00c4005808a20a43c98001107e002c44a84490906038c00287f30a92085c08d80510e861d140f381d711e6237c1a183fc800b0004003806d007e1904002400b807a00c2002c04505a6089c04a8113001a01fa001c0450006000432187b7113e20a445d80d7000a1fcc005854902361d3c490811e800b20a40008005112a120c0a48072800b20a40008005002220fa002c0d703422d7c17c80208007190c00880010f6e20a406b81a1089e107441f8291001608dc0028895090619040078aef05f21b0434289c31392) (ReplayFast.packedGroup 1 0x200243208013030d000601580450c86001444f8443000600044148007112a10f4071870111be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398611 : (runProg 6 (evenMask 217) (s2398611,get4 s2398611 0) p2398611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h58 h60 h64 h88 h90 h95 h96 h100 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,Z909,(R Z2142 u58 58),(R u57 Z3123 57)⟩,⟨⟨(R Z295 u69 69),Z4121,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1148 7),Z2340,Z3427⟩,⟨Z496,(R u96 Z1528 96),(R u121 Z2516 121),Z3715⟩,⟨Z701,(R u100 Z1860 100),(R u120 Z2837 120),Z3920⟩⟩,⟨⟨⟨Z35,(R Z4026 u90 90),Z35,Z35⟩,Z940,Z2179,(R u64 Z3173 64)⟩,⟨⟨(R u7 Z340 7),Z4146,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1254 57),Z2367,Z3500⟩,⟨Z545,(R u96 (R u95 Z1585 95) 96),(R Z2589 u118 118),Z3783⟩,⟨Z771,(R u101 Z1899 101),(R u57 Z2924 57),(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1011,Z2227,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u65 Z421 65),(R (R Z1363 u28 28) u31 31),Z2394,Z3569⟩,⟨Z596,(R u37 (R u1 Z1672 1) 37),Z2646,Z3854⟩,⟨(R u96 Z803 96),(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121),Z3963⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4089,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1058,Z2262,Z3335⟩,⟨Z457,(R Z1470 u31 31),Z2457,Z3644⟩,⟨Z652,(R u100 Z1753 100),(R u37 Z2710 37),Z3883⟩,⟨Z875,(R u57 Z2070 57),(R u57 Z3014 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4010,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z915 u90 90),Z2150,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z305 7),Z4130,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),Z2346,Z3439⟩,⟨Z512,Z1535,(R u121 Z2529 121),Z3746⟩,⟨(R u7 Z716 7),(R u100 Z1868 100),Z2850,Z3925⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4032 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z950,Z2194,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1280 121),Z2371,Z3515⟩,⟨(R Z567 u28 28),(R u95 Z1592 95),(R Z2593 u118 118),Z3789⟩,⟨Z788,(R u37 Z1910 37),(R u57 Z2928 57),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1021 u88 88),(R u60 Z2235 60),Z3318⟩,⟨Z436,(R u95 Z1373 95),Z2411,Z3575⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60),Z3861⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),Z3969⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4094,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1076,(R u37 Z2285 37),Z3351⟩,⟨Z470,Z1498,Z2476,Z3661⟩,⟨Z674,Z1763,(R Z2748 u118 118),Z3898⟩,⟨Z879,(R u121 Z2096 121),(R u121 Z3038 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z2164,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z320 71),Z4134,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1239 57),Z2353,Z3449⟩,⟨Z522,(R u96 Z1542 96),Z2545,Z3759⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 Z1876 37),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),Z3930⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R u65 Z62 65),(R u65 Z62 65)⟩,Z961,Z2218,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R Z386 u88 88),Z4160,(R Z386 u88 88),(R Z386 u88 88)⟩,(R (R Z1311 u28 28) u58 58),Z2375,Z3524⟩,⟨Z574,(R u95 Z1598 95),Z2618,Z3810⟩,⟨Z795,(R u101 Z1933 101),(R u121 Z2932 121),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1027,(R Z2245 u36 36),Z3322⟩,⟨Z447,(R u96 Z1426 96),Z2420,Z3589⟩,⟨(R Z621 u5 5),Z1729,(R u120 (R u100 Z2679 100) 120),Z3866⟩,⟨Z859,Z2052,(R u121 Z2980 121),Z3973⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,Z1102,(R u101 Z2307 101),Z3385⟩,⟨Z484,Z1507,(R Z2486 u128 128),Z3668⟩,⟨Z683,(R u100 Z1799 100),(R Z2774 u56 56),(R Z3903 u90 90)⟩,⟨Z883,Z2117,(R u64 (R u60 Z3069 60) 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4021 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z928,Z2168,(R u64 Z3160 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4140,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1248 57),Z2361,Z3458⟩,⟨Z529,(R u96 (R u95 Z1581 95) 96),(R Z2563 u58 58),Z3776⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 Z1890 101),(R u57 Z2920 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,Z980,Z2222,(R u95 Z3257 95)⟩,⟨(R u1 Z398 1),Z1341,Z2379,Z3563⟩,⟨Z588,(R u96 (R u95 Z1638 95) 96),Z2642,Z3825⟩,⟨Z799,(R Z1957 u118 118),(R u121 Z2936 121),Z3959⟩⟩,⟨⟨⟨Z153,Z4084,Z153,Z153⟩,(R Z1049 u5 5),(R u100 Z2254 100),Z3327⟩,⟨Z453,Z1455,Z2434,Z3613⟩,⟨Z635,(R Z1735 u36 36),(R u120 Z2686 120),Z3876⟩,⟨Z868,(R u120 (R u100 Z2056 100) 120),(R u60 (R u57 Z3002 57) 60),Z3979⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R (R Z1128 u88 88) u118 118),Z2325,Z3408⟩,⟨(R Z491 u90 90),Z1517,(R u57 Z2493 57),Z3708⟩,⟨Z696,(R u100 Z1850 100),(R Z2829 u56 56),Z3908⟩,⟨Z897,Z2132,(R u57 Z3112 57),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z911 u90 90),(R Z2143 u58 58),(R u57 Z3124 57)⟩,⟨⟨(R Z296 u69 69),Z4122,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u95 (R u71 Z1169 71) 95),Z2342,Z3430⟩,⟨Z499,(R u96 Z1529 96),(R u121 Z2519 121),Z3716⟩,⟨Z702,(R u100 Z1865 100),(R u120 Z2839 120),Z3921⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4027 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,Z944,Z2188,(R Z3183 u58 58)⟩,⟨⟨(R u7 Z341 7),Z4147,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1276 121),Z2368,Z3503⟩,⟨Z546,(R u96 (R u95 Z1586 95) 96),(R Z2590 u118 118),Z3784⟩,⟨Z776,(R u101 Z1901 101),(R u57 Z2925 57),Z3943⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R Z1017 u88 88),(R u60 Z2229 60),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u65 Z424 65),(R (R Z1364 u28 28) u31 31),Z2404,Z3570⟩,⟨Z597,(R u37 (R u1 Z1677 1) 37),Z2647,Z3858⟩,⟨(R u96 Z804 96),(R u101 (R u71 Z1988 71) 101),(R u121 Z2941 121),Z3964⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4090,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1070 u69 69),(R u100 Z2264 100),Z3337⟩,⟨Z459,Z1472,Z2462,Z3645⟩,⟨Z659,(R u100 Z1754 100),(R u37 Z2716 37),Z3888⟩,⟨Z876,(R u57 Z2074 57),(R u57 Z3015 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z916 u90 90),Z2154,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z306 7),Z4131,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u95 (R u71 Z1175 71) 95),Z2347,Z3443⟩,⟨Z514,Z1536,(R u121 Z2532 121),Z3752⟩,⟨(R u7 Z723 7),(R u100 Z1869 100),Z2858,Z3926⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4033 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,Z952,Z2203,(R Z3207 u128 128)⟩,⟨⟨(R u71 Z365 71),Z4153,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1282 u90 90),Z2372,Z3517⟩,⟨(R Z569 u28 28),(R u95 Z1594 95),Z2594,Z3792⟩,⟨(R u96 Z790 96),(R u37 Z1911 37),(R (R u57 Z2929 57) u58 58),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4057,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1022 u88 88),Z2236,Z3319⟩,⟨Z440,(R u95 Z1386 95),Z2414,Z3577⟩,⟨Z605,(R u101 (R u65 Z1703 65) 101),(R u60 Z2662 60),Z3862⟩,⟨(R u65 Z843 65),(R u100 Z2048 100),(R u121 Z2945 121),Z3970⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4099,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1083,(R u37 Z2294 37),Z3352⟩,⟨Z473,Z1500,(R Z2482 u128 128),Z3663⟩,⟨Z675,Z1765,Z2760,Z3900⟩,⟨Z880,(R u121 Z2100 121),(R u121 Z3039 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4017 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z2165,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z321 71),Z4135,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1242 57),Z2356,Z3454⟩,⟨Z523,Z1546,Z2553,Z3762⟩,⟨(R u71 Z746 71),(R u37 Z1885 37),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,Z964,Z2219,Z3211⟩,⟨⟨Z387,Z4161,Z387,Z387⟩,(R (R Z1312 u28 28) u58 58),Z2376,Z3530⟩,⟨Z576,(R u95 Z1605 95),Z2619,Z3816⟩,⟨(R u96 Z796 96),(R u101 Z1936 101),(R u121 Z2933 121),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4063,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,Z2250,Z3323⟩,⟨Z450,(R u96 Z1437 96),Z2427,Z3591⟩,⟨(R Z625 u5 5),Z1730,(R u120 Z2680 120),Z3868⟩,⟨Z864,(R u120 Z2053 120),Z2999,Z3974⟩⟩,⟨⟨⟨Z261,Z4114,Z261,Z261⟩,(R Z1123 u88 88),(R u101 Z2311 101),Z3386⟩,⟨(R Z487 u90 90),Z1508,(R Z2487 u128 128),Z3670⟩,⟨Z685,Z1817,(R Z2777 u56 56),(R Z3904 u90 90)⟩,⟨Z884,Z2119,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4023 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z932,Z2169,(R u64 Z3162 64)⟩,⟨⟨Z334,Z4141,Z334,Z334⟩,(R u57 Z1250 57),Z2362,Z3472⟩,⟨Z535,(R u96 (R u95 Z1582 95) 96),(R Z2565 u58 58),Z3778⟩,⟨Z758,(R u101 Z1891 101),(R u57 Z2921 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z992 u28 28),Z2223,(R Z3258 u128 128)⟩,⟨Z410,Z1355,Z2380,Z3564⟩,⟨Z593,(R u96 Z1644 96),Z2643,Z3830⟩,⟨(R u96 Z800 96),(R u37 (R u7 Z1962 7) 37),(R u121 Z2937 121),Z3960⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,Z1053,Z2256,Z3328⟩,⟨Z454,Z1456,Z2435,Z3620⟩,⟨(R Z646 u69 69),(R u100 Z1749 100),(R u100 Z2689 100),Z3877⟩,⟨Z869,(R u120 Z2057 120),(R u60 (R u57 Z3003 57) 60),Z3980⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,Z1129,Z2329,Z3422⟩,⟨(R Z492 u90 90),Z1518,(R u57 Z2497 57),Z3710⟩,⟨Z697,(R u100 Z1852 100),(R u120 Z2833 120),Z3913⟩,⟨Z902,(R Z2138 u58 58),(R u57 Z3116 57),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z912 u90 90),Z2144,(R u121 Z3132 121)⟩,⟨⟨(R Z298 u69 69),Z4128,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1171 71),Z2344,Z3433⟩,⟨Z503,(R u96 Z1530 96),(R u121 Z2523 121),Z3729⟩,⟨Z703,(R u100 Z1866 100),(R u120 Z2841 120),Z3922⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4028 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,Z2191,Z3203⟩,⟨⟨(R u71 Z361 71),Z4148,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1277 121),Z2369,Z3508⟩,⟨Z550,(R u96 (R u95 Z1588 95) 96),Z2591,Z3786⟩,⟨(R Z783 u32 32),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4054,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1018 u88 88),Z2230,(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨(R u65 Z427 65),(R Z1365 u28 28),Z2408,Z3572⟩,⟨Z598,(R u37 (R u1 Z1678 1) 37),(R u60 Z2649 60),Z3859⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z3966⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4092,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1073 u69 69),(R u100 Z2267 100),Z3339⟩,⟨Z460,(R Z1473 u31 31),Z2463,Z3647⟩,⟨Z662,Z1755,Z2722,Z3896⟩,⟨Z877,Z2086,(R u121 Z3036 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,Z2161,(R u121 Z3142 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4132,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1194,Z2348,Z3445⟩,⟨Z515,(R u96 Z1540 96),Z2541,Z3753⟩,⟨(R u95 (R u71 Z739 71) 95),(R u100 Z1870 100),(R u120 Z2891 120),Z3928⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,Z2214,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4156,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1309 u28 28),Z2373,Z3519⟩,⟨(R Z570 u28 28),(R u95 Z1595 95),Z2615,Z3801⟩,⟨Z791,(R u37 Z1913 37),(R u121 Z2930 121),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R u60 Z2239 60),Z3320⟩,⟨Z443,Z1391,Z2415,Z3578⟩,⟨Z609,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120),Z3863⟩,⟨(R u65 Z845 65),(R u120 (R u100 Z2049 100) 120),(R u121 Z2977 121),Z3971⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4100,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1091,Z2299,Z3382⟩,⟨Z479,Z1505,(R Z2484 u128 128),Z3665⟩,⟨Z676,(R Z1787 u36 36),Z2771,Z3901⟩,⟨Z881,(R u121 Z2102 121),(R u121 Z3040 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4018 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z2166,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z327 71),Z4138,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1244 57),Z2358,Z3455⟩,⟨Z525,(R Z1551 u90 90),Z2560,Z3763⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 (R Z1888 u5 5) 37),(R (R u120 (R Z2910 u88 88) 120) u128 128),Z3936⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,Z2220,(R Z3237 u31 31)⟩,⟨⟨(R u1 Z389 1),Z4167,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1313 u58 58),Z2377,Z3531⟩,⟨Z580,(R u96 (R u95 Z1633 95) 96),Z2639,Z3821⟩,⟨Z797,(R u101 Z1938 101),(R u121 Z2934 121),Z3955⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,Z1032,(R u100 Z2251 100),Z3324⟩,⟨Z451,(R (R Z1444 u90 90) u124 124),Z2430,Z3593⟩,⟨Z631,Z1732,(R u100 Z2683 100),Z3874⟩,⟨Z865,(R u120 (R u100 Z2054 100) 120),(R u60 (R u57 Z3000 57) 60),Z3975⟩⟩,⟨⟨⟨Z264,Z4115,Z264,Z264⟩,(R (R Z1124 u88 88) u118 118),(R u101 Z2313 101),Z3390⟩,⟨(R Z489 u90 90),Z1509,Z2488,Z3699⟩,⟨Z687,(R u100 Z1845 100),Z2806,Z3905⟩,⟨Z891,Z2122,Z3105,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4024 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,Z2170,Z3166⟩,⟨⟨(R u7 Z335 7),Z4142,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1251 57),Z2365,Z3477⟩,⟨Z538,(R u96 (R u95 Z1583 95) 96),(R Z2566 u58 58),Z3780⟩,⟨Z759,(R u101 Z1892 101),(R u57 Z2922 57),Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z994 u28 28),Z2224,(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u65 Z415 65),Z1361,Z2381,Z3566⟩,⟨Z594,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z2644,Z3833⟩,⟨(R u96 Z801 96),(R u37 (R u7 Z1971 7) 37),(R u121 Z2938 121),Z3961⟩⟩,⟨⟨⟨Z158,Z4086,Z158,Z158⟩,Z1054,(R u100 Z2258 100),Z3331⟩,⟨Z455,(R Z1468 u31 31),(R u64 Z2447 64),Z3632⟩,⟨(R Z647 u69 69),(R u100 Z1750 100),(R u120 (R u100 Z2692 100) 120),Z3880⟩,⟨Z871,Z2064,(R u57 Z3012 57),(R Z3981 u90 90)⟩⟩,⟨⟨⟨Z290,Z4119,Z290,Z290⟩,(R u7 Z1139 7),Z2330,Z3424⟩,⟨Z493,Z1519,(R u57 Z2499 57),Z3712⟩,⟨Z699,(R u100 Z1854 100),(R u120 Z2834 120),Z3914⟩,⟨Z903,(R Z2140 u58 58),(R u57 Z3117 57),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4009,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z914 u90 90),Z2145,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z304 7),Z4129,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u95 (R u71 Z1172 71) 95),Z2345,Z3437⟩,⟨Z509,Z1534,(R u121 Z2525 121),Z3733⟩,⟨Z704,(R u100 Z1867 100),Z2843,Z3924⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4029 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,Z2193,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4151,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1279 121),Z2370,Z3512⟩,⟨Z555,(R u96 (R u95 Z1589 95) 96),(R Z2592 u118 118),Z3787⟩,⟨(R u96 Z787 96),Z1905,(R u57 Z2927 57),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1019 u88 88),(R u60 Z2233 60),Z3317⟩,⟨(R u65 Z430 65),(R (R Z1366 u28 28) u31 31),Z2409,Z3574⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),Z2651,Z3860⟩,⟨Z833,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z3967⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,(R Z1075 u69 69),(R u37 Z2278 37),Z3341⟩,⟨Z467,(R u95 Z1487 95),Z2472,Z3651⟩,⟨Z673,Z1758,(R u101 Z2742 101),Z3897⟩,⟨Z878,(R u121 Z2093 121),(R u121 Z3037 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,Z2162,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z319 71),Z4133,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1206 u32 32) u56 56),Z2349,Z3446⟩,⟨Z519,(R u96 Z1541 96),Z2544,Z3756⟩,⟨(R u71 Z740 71),(R u37 Z1875 37),(R (R u120 (R Z2906 u118 118) 120) u128 128),Z3929⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,Z2217,(R Z3209 u118 118)⟩,⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1310 u28 28) u58 58),Z2374,Z3522⟩,⟨(R Z572 u28 28),(R u95 Z1597 95),Z2616,Z3805⟩,⟨(R u96 Z794 96),(R u101 Z1932 101),(R u121 Z2931 121),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1025,(R u60 Z2242 60),Z3321⟩,⟨Z444,(R u96 Z1425 96),Z2418,Z3579⟩,⟨(R Z620 u5 5),Z1712,(R u100 Z2676 100),Z3864⟩,⟨(R u65 Z854 65),(R u120 Z2051 120),(R u121 Z2978 121),Z3972⟩⟩,⟨⟨⟨Z188,Z4101,Z188,Z188⟩,Z1097,(R u101 Z2304 101),Z3384⟩,⟨Z481,Z1506,(R Z2485 u128 128),Z3666⟩,⟨Z678,(R Z1788 u36 36),Z2772,Z3902⟩,⟨Z882,(R u121 Z2106 121),(R u121 Z3041 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,Z2167,Z3158⟩,⟨⟨(R u71 Z328 71),Z4139,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1245 57),Z2359,Z3456⟩,⟨Z526,(R u96 (R u95 Z1580 95) 96),(R Z2562 u58 58),Z3775⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,Z2221,(R u95 Z3253 95)⟩,⟨(R u1 Z392 1),(R (R Z1314 u28 28) u58 58),Z2378,Z3551⟩,⟨Z587,(R u96 (R u95 Z1635 95) 96),Z2641,Z3823⟩,⟨(R u96 Z798 96),(R u101 Z1940 101),(R u121 Z2935 121),Z3958⟩⟩,⟨⟨⟨Z152,Z4083,Z152,Z152⟩,(R Z1046 u5 5),Z2253,Z3325⟩,⟨Z452,Z1447,Z2432,Z3601⟩,⟨Z632,(R Z1734 u36 36),(R u120 (R u100 Z2685 100) 120),Z3875⟩,⟨Z866,(R u100 Z2055 100),(R u60 (R u57 Z3001 57) 60),Z3978⟩⟩,⟨⟨⟨Z267,Z4116,Z267,Z267⟩,(R (R Z1126 u88 88) u118 118),(R u101 Z2317 101),Z3401⟩,⟨(R Z490 u90 90),Z1510,(R u57 Z2490 57),Z3707⟩,⟨Z691,(R u100 Z1847 100),Z2819,Z3906⟩,⟨Z894,Z2126,(R u57 Z3106 57),(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4025 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z938,Z2174,(R u64 Z3172 64)⟩,⟨⟨(R u7 Z339 7),Z4145,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1253 57),Z2366,Z3483⟩,⟨Z540,(R u96 (R u95 Z1584 95) 96),(R Z2588 u118 118),Z3782⟩,⟨Z769,(R u101 Z1895 101),(R u57 Z2923 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z996 u28 28),(R u60 Z2226 60),(R u64 Z3267 64)⟩,⟨(R u65 Z418 65),(R (R Z1362 u28 28) u31 31),Z2382,Z3568⟩,⟨Z595,(R u37 (R u1 Z1666 1) 37),Z2645,Z3835⟩,⟨Z802,(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4088,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1056,(R u100 Z2260 100),Z3333⟩,⟨Z456,(R Z1469 u31 31),(R u64 Z2454 64),Z3633⟩,⟨(R Z651 u69 69),(R u100 Z1752 100),Z2700,Z3881⟩,⟨Z873,(R u57 Z2067 57),(R u57 Z3013 57),Z3982⟩⟩,⟨⟨⟨Z293,Z4120,Z293,Z293⟩,(R u7 Z1141 7),Z2336,Z3425⟩,⟨Z494,(R Z1524 u32 32),(R u57 Z2503 57),Z3713⟩,⟨Z700,(R u100 Z1857 100),(R u120 Z2836 120),Z3919⟩,⟨Z906,(R Z2141 u58 58),(R u57 Z3118 57),Z4004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398611 ok2398611)
