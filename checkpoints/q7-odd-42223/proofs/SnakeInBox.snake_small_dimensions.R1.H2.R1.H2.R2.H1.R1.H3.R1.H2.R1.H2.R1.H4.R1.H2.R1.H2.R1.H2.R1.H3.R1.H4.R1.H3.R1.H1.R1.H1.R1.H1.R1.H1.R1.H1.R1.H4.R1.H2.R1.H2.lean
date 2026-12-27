import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912539772) (lf 155653) (lf 155653)) (lf 55528894275619) (lf 98531217821735768159698950) (lf 15638241481)) (node (node (lf 385041) (lf 139650057355316) (lf 385041) (lf 385041)) (lf 97318390292645) (lf 12396576851988690042896) (lf 1153052362329948336)) (node (node (lf 84022336846697872777953286) (lf 123159530176596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12349513906) (lf 2056411) (lf 141304359002337)) (node (lf 6375596055) (lf 12953575607) (lf 6778806307) (lf 3227973))) (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 128107668906183) (lf 1941613)) (node (node (lf 1187857) (lf 13893107776) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 6107586579) (lf 2056371)) (node (node (lf 7896026205551489900678) (lf 139653278580836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 100617327796375) (lf 16980287693) (lf 3293443)) (node (lf 35736342749209) (lf 9371810785588483047582) (lf 57731139018789) (lf 3277139))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (lf 15503646887) (lf 1794255) (lf 15906480301)) (node (node (lf 14027202705) (lf 15033172035) (lf 14027202705) (lf 14027202705)) (lf 1450159) (lf 1761367) (lf 8523833451)) (node (lf 828750302635278472) (lf 12953526453) (lf 69825364418591) (lf 3277077)) (node (lf 123705863954589) (lf 581699) (lf 61029808365639) (lf 3252619))) (node (node (node (lf 10268844169) (lf 15436447846) (lf 10268844169) (lf 10268844169)) (lf 1044936279761125512) (lf 13758931085) (lf 17114718383)) (node (node (lf 29139004497941) (lf 138551887888456) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 119311441764553) (lf 69827243663455)) (node (lf 1286173) (lf 8389140509) (lf 53332622835744) (lf 3260711)) (node (lf 8265006124671624741008) (lf 97926681079912863791333380) (lf 9076870068535266394278) (lf 1105987)))) (node (node (node (node (lf 1204357) (lf 11543969816) (lf 1204357) (lf 1204357)) (lf 11611185315) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 647215) (lf 12214460470) (lf 647215) (lf 647215)) (lf 792728653582860428) (lf 14027432081) (lf 1007699)) (node (node (lf 100615582834835) (lf 139652204838996) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 15101288661) (lf 141304358772929)) (node (lf 10805829783) (lf 106115691372719) (lf 15504023779) (lf 3293511))) (node (node (node (lf 4630683653) (lf 11544002588) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 1639378441399517260)) (node (node (lf 5435957257) (lf 125357211287616) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 14295916691) (lf 1126035161941164210)) (node (lf 18143619768329) (lf 7010591510958326464662) (lf 1135030266031145164) (lf 3211529)) (node (lf 35736342732825) (lf 141300197744825) (lf 468429893160960036) (lf 3244383))) (node (node (node (lf 1368199) (lf 12081004596) (lf 1368199) (lf 1368199)) (lf 11208532105) (lf 1925339) (lf 139104127393965)) (node (node (lf 5570207763) (lf 15436636262) (lf 5570207763) (lf 5570207763)) (lf 1450157) (lf 51682885648406) (lf 16980599003)) (node (lf 7969822190145161576584) (lf 864792845495992472) (lf 123710025195735) (lf 3277079)) (node (lf 88521223381137) (lf 1630403) (lf 495453140528414790) (lf 10201653272))) (node (node (node (lf 7379382255801213173892) (lf 105565196386356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 163830319898658) (lf 663631) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 14362001487) (lf 46732801155093) (lf 46732801155093)) (lf 12148170915) (lf 119311441666201) (lf 69827176546366)) (node (lf 88521223397517) (lf 173731159113756) (lf 15101321425) (lf 3178801)) (node (lf 6644080675) (lf 117111478853765) (lf 9076870067985174806694) (lf 1105999)))) (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 57729259986953) (lf 7449960547)) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 1062944631225090188) (lf 15101206673) (lf 679987)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 34088551858214) (lf 14698586269) (lf 1157564759124213952)) (node (lf 12819095707) (lf 140200686117023) (lf 15504007331) (lf 3244363))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 647245) (lf 139104127639781)) (node (node (lf 10805715085) (lf 13423370312) (lf 10805715085) (lf 10805715085)) (lf 16040583343) (lf 1744981) (lf 16577781975)) (node (lf 17593863946248) (lf 9076653869361651826838) (lf 1135030265628426396) (lf 3162383)) (node (lf 35736342700049) (lf 869299194036617376) (lf 1062977070778040484) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 1597612) (lf 40133852274697) (lf 40133852274697)) (lf 15637880999) (lf 7315529805) (lf 69826438291503)) (node (node (lf 14161240211) (lf 17047249022) (lf 14161240211) (lf 14161240211)) (lf 12953460881) (lf 135804250415255) (lf 2089211)) (node (lf 87421711769747) (lf 104465551409306) (lf 140202833862815) (lf 3178785)) (node (lf 123705863938193) (lf 46734412161093) (lf 495452590436827174) (lf 1409159))) (node (node (node (lf 112710479126669) (lf 12080242740) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 1712335) (lf 17248936169)) (node (node (lf 46732801122309) (lf 15301640271) (lf 46732801122309) (lf 46732801122309)) (lf 12282388627) (lf 123709622395033) (lf 140204578824415)) (node (lf 87971467575436) (lf 69823350956087) (lf 15101272225) (lf 3277117)) (node (lf 11476967587) (lf 8412670172896167502018) (lf 7047274569) (lf 14362001415)))) (node (node (node (node (lf 873787397950718084) (lf 13892780056) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369347237) (lf 360328107062231048) (lf 15906726059)) (node (node (lf 1433759) (lf 12885450816) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 6107603027) (lf 2023635)) (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (lf 279253416822489110) (lf 15101239453) (lf 3227907)) (node (lf 14966841503) (lf 17114325167) (lf 59930162520133) (lf 3178833))) (node (node (node (lf 882795696314450053) (lf 13892812828) (lf 882795696314450053) (lf 882795696314450053)) (lf 12282290339) (lf 1695949) (lf 15906676941)) (node (node (lf 11879456905) (lf 14227767363) (lf 11879456905) (lf 11879456905)) (lf 11879702701) (lf 46734747664404) (lf 2056315)) (node (lf 119307280507017) (lf 101717107974297) (lf 69825498701911) (lf 3293455)) (node (lf 87045020344130017658339344) (lf 9445602264933327044768) (lf 1062977070777794724) (lf 3211631))) (node (node (node (lf 9731907717) (lf 14228488276) (lf 9731907717) (lf 9731907717)) (lf 15637880997) (lf 15906513101) (lf 17114718443)) (node (node (lf 29139004465171) (lf 117661166649416) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 9076770979996205891734) (lf 8389615725)) (node (lf 10671579283) (lf 137450900242586) (lf 9371954918371161129118) (lf 3309861)) (node (lf 123708011454617) (lf 55530236715013) (lf 135805726941383) (lf 12214919222))) (node (node (node (lf 112711552966797) (lf 123157382692916) (lf 112711552966797) (lf 112711552966797)) (lf 11745452195) (lf 1712209) (lf 17248886961)) (node (node (lf 30238247673875) (lf 16913129596) (lf 30238247673875) (lf 30238247673875)) (lf 3557187605) (lf 1008925627771322520) (lf 9445881521099197104318)) (node (lf 6375612447) (lf 69823216672799) (lf 9445746397715736690848) (lf 3277119)) (node (lf 12013854883) (lf 1630279) (lf 15638257893) (lf 15301640199))))) (node (node (node (node (node (lf 286739) (lf 17046683655) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 127008023060679) (lf 1908965)) (node (node (lf 647185) (lf 105565330604086) (lf 647185) (lf 647185)) (lf 97318390292621) (lf 123709085556937) (lf 1153052362061512880)) (node (node (lf 84023517438318590189256710) (lf 125358553464916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167217918116) (lf 1794203) (lf 141304359002305)) (node (lf 6375858207) (lf 12953575599) (lf 7181492323) (lf 3211591))) (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 128107668971721) (lf 68726792478821)) (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (lf 12819243183) (lf 102157552558725185994768402) (lf 1859795)) (node (node (lf 7896026205551422750854) (lf 138553901154406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 14295867549) (lf 3326211)) (node (lf 53328528793625) (lf 1581121) (lf 59930162274341) (lf 3342675))) (node (node (node (lf 581639) (lf 126454307012636) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 1925327) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 52232641470487) (lf 8523833435)) (node (lf 972865490711134344) (lf 106115288703129) (lf 105784551419033653416149022) (lf 3326229)) (node (lf 106113677910169) (lf 680003) (lf 61029808365607) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 16912842876) (lf 110511187435657) (lf 110511187435657)) (lf 1044936280432230536) (lf 1941709) (lf 140203773485287)) (node (node (lf 46731190542357) (lf 139651399532616) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 119311441764505) (lf 69827243663423)) (node (lf 2214830107) (lf 8389042205) (lf 6510329888) (lf 3309863)) (node (lf 1335331) (lf 125907840344261) (lf 8781695141208057757862) (lf 1597575)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 12148056227) (lf 1646665) (lf 7449976939)) (node (node (lf 9961593105864873607174) (lf 13893025846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907620) (lf 15101206729) (lf 1007667)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 16980386011) (lf 17249050849)) (node (lf 12819112095) (lf 106115691372703) (lf 15772459235) (lf 3342663))) (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 8560262138234951729288) (lf 15906726117)) (node (node (lf 5436088337) (lf 126456722931776) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 14698602707) (lf 17114783975)) (node (lf 18143619751945) (lf 9076653869361651925158) (lf 1008926177527169180) (lf 3227913)) (node (lf 53328528777241) (lf 141300197744817) (lf 130307497681093) (lf 3277151))) (node (node (node (lf 1630343) (lf 12215222326) (lf 1630343) (lf 1630343)) (lf 15637733541) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 47834259308566) (lf 2072827)) (node (lf 972878685320454280) (lf 12819194011) (lf 140202833862875) (lf 3326231)) (node (lf 106113677893785) (lf 1728707) (lf 495453140528414758) (lf 10469212167))) (node (node (node (lf 1207006482650996740) (lf 12080144436) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 163834346455083) (lf 647239) (lf 16040960233)) (node (node (lf 29139004465157) (lf 14362992726) (lf 29139004465157) (lf 29139004465157)) (lf 12148170899) (lf 123709622493385) (lf 69827176415294)) (node (lf 10805813403) (lf 1564735) (lf 17248821471) (lf 3211569)) (node (lf 6644097059) (lf 125907571875973) (lf 1908841) (lf 1695879)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 44535120437257) (lf 4501501009324950700074)) (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (lf 1062946280693858444) (lf 8265082710607389065360) (lf 67076786634802)) (node (node (lf 100615985488019) (lf 139652339056726) (lf 100615985488019) (lf 100615985488019)) (lf 34088551858198) (lf 16980336797) (lf 3162371)) (node (lf 14966579355) (lf 12819292335) (lf 15772442787) (lf 3260747))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 10847144907794593103878) (lf 745551) (lf 130307900350637)) (node (node (lf 11879456909) (lf 1695811) (lf 11879456909) (lf 11879456909)) (lf 8781505959783715651750) (lf 46734814781461) (lf 16577781943)) (node (lf 17593863929864) (lf 9076653868811560468630) (lf 1826911) (lf 3211535)) (node (lf 53328528744465) (lf 1153027620231119024) (lf 8707908163813707907236) (lf 3178861))) (node (node (node (lf 9739988966106397196292) (lf 13423181896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12416589989) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 945853788618670227) (lf 13422420040) (lf 945853788618670227) (lf 945853788618670227)) (lf 1581233) (lf 9076798002144061571270) (lf 2056427)) (node (lf 10671595675) (lf 137451705614506) (lf 140202699612375) (lf 3277089)) (node (lf 123708011454621) (lf 55530505183301) (lf 128108608413863) (lf 12080021511))) (node (node (node (lf 112711552868493) (lf 13893009460) (lf 112711552868493) (lf 112711552868493)) (lf 11611234467) (lf 1695943) (lf 17248936113)) (node (node (lf 83417800140907063963435012) (lf 15302516836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466531) (lf 1008925627905638600) (lf 9445881521099734106334)) (node (lf 1302559) (lf 69823350956079) (lf 17248821409) (lf 3326269)) (node (lf 12013838499) (lf 7822338331541218279556) (lf 7047258185) (lf 14362402902)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 12148056197) (lf 468414498119122952) (lf 16040943787)) (node (node (lf 1695903) (lf 13087801408) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 5704933395) (lf 2023603)) (node (node (lf 6715326495144419672198) (lf 139653010145376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957927) (lf 16980385997) (lf 3252619)) (node (lf 8191210140627843104918) (lf 17114325151) (lf 59930162520101) (lf 3211601))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 15503515811) (lf 1679555) (lf 15906676909)) (node (node (lf 14026940553) (lf 14228676692) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 5704810516) (lf 8523849851)) (node (lf 119309428007063) (lf 12953526455) (lf 53332690001951) (lf 3326223)) (node (lf 87046200935750735069642768) (lf 1153027619828400288) (lf 1892455) (lf 3285391))) (node (node (node (lf 10268778629) (lf 14362706006) (lf 10268778629) (lf 10268778629)) (lf 828759099600830600) (lf 14027432077) (lf 16040943791)) (node (node (lf 46731190509587) (lf 123158724870216) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 9076798002144061472918) (lf 8389607532)) (node (lf 14698143899) (lf 1126004372394033306) (lf 1843297) (lf 3326245)) (node (lf 123708011454609) (lf 55531042086981) (lf 135805726941351) (lf 12885426183))) (node (node (node (lf 918820095555379332) (lf 125356405981236) (lf 918820095555379332) (lf 918820095555379332)) (lf 15772016811) (lf 53331750395977) (lf 1153052362330144976)) (node (node (lf 30238650343447) (lf 17046683727) (lf 30238650343447) (lf 30238650343447)) (lf 3557072917) (lf 549490837693284378) (lf 9445881518900173848766)) (node (lf 2080595991) (lf 11732417495893667069982) (lf 1859683) (lf 3350935)) (node (lf 15235113123) (lf 56630687899719) (lf 15638257865) (lf 15301927012))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046757502) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1315079680977813508) (lf 7896134315035445444742) (lf 15638241481)) (node (node (lf 385055) (lf 12214362166) (lf 385055) (lf 385055)) (lf 95119232770189) (lf 15101206733) (lf 1153051262549885104)) (node (node (lf 84023517546408279781031942) (lf 126458065109076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148162724) (lf 14967070875) (lf 17249067233)) (node (lf 3468267126628559306774) (lf 12953575583) (lf 6913024035) (lf 3227975))) (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 125905692565637) (lf 8560262142083443769540) (lf 68726792429645)) (node (node (lf 2214731785) (lf 117660629778496) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 14430150867) (lf 1859763)) (node (node (lf 1253401) (lf 139653412798566) (lf 1253401) (lf 1253401)) (lf 135802505322647) (lf 16980287645) (lf 3350935)) (node (lf 53330676293663) (lf 4362592289) (lf 486445941139456068) (lf 3162463))) (node (node (node (lf 1122439) (lf 138548935098396) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 1794243) (lf 139104127590573)) (node (node (lf 1204243) (lf 15301640259) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 47834326425623) (lf 17114833147)) (node (lf 972878685320454294) (lf 12416622745) (lf 105785658228184424664121374) (lf 3211543)) (node (lf 123705863954585) (lf 811075) (lf 56631493189671) (lf 3219847))) (node (node (node (lf 13490069641) (lf 17047060606) (lf 13490069641) (lf 13490069641)) (lf 1044936280432214152) (lf 1679501) (lf 131407411994799)) (node (node (lf 29138736029701) (lf 14227767375) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 123709622509769) (lf 69826438225983)) (node (lf 2214830101) (lf 173727132581916) (lf 53332622835744) (lf 3195179)) (node (lf 2617548835) (lf 112713432342661) (lf 9076843046387410583718) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (lf 15369281699) (lf 44535120453701) (lf 7315742819)) (node (node (lf 1187975) (lf 116560447045686) (lf 1187975) (lf 1187975)) (lf 8707655931444491223180) (lf 123709085524113) (lf 811091)) (node (node (lf 100615985504407) (lf 125358687682646) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 15101288605) (lf 17249050817)) (node (lf 14966595743) (lf 140200686117047) (lf 15369789603) (lf 3162443))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 30239724199971) (lf 8560262142083443769480) (lf 16980484331)) (node (node (lf 5436219409) (lf 138551351017536) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 14430134419) (lf 17114783959)) (node (lf 17593863946260) (lf 9076653869361651925142) (lf 1135030266031145116) (lf 3326217)) (node (lf 53328528777233) (lf 141300197744801) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 1122313) (lf 12886310976) (lf 1122313) (lf 1122313)) (lf 12416589991) (lf 1679437) (lf 69826438324327)) (node (node (lf 3025491222364862709779) (lf 16913031292) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460909) (lf 51682885550102) (lf 17114816747)) (node (lf 1269787) (lf 12013887643) (lf 140202833862871) (lf 3195163)) (node (lf 123705863938201) (lf 1859779) (lf 468430992672604198) (lf 10470088732))) (node (node (node (lf 95117487743109) (lf 13087703092) (lf 95117487743109) (lf 95117487743109)) (lf 96218878664867) (lf 778319) (lf 17248936173)) (node (node (lf 46731190509573) (lf 15033172047) (lf 46731190509573) (lf 46731190509573)) (lf 1499315) (lf 123709622493337) (lf 69826371108926)) (node (lf 10537361549) (lf 35738356211759) (lf 15101321377) (lf 3195197)) (node (lf 3615787041520735256611) (lf 125908377247941) (lf 7047274597) (lf 14227767303)))) (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (lf 12148121765) (lf 57729796874249) (lf 16040960235)) (node (node (lf 1302663) (lf 138550679928886) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 1728595) (lf 2056439)) (node (node (lf 118208171532435) (lf 125359358771296) (lf 118208171532435) (lf 118208171532435)) (lf 30239925518358) (lf 15101239501) (lf 3187075)) (node (lf 12819095703) (lf 12819292319) (lf 8634112179769926238370) (lf 3293515))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (lf 10847144912193109417990) (lf 876623) (lf 139104127639725)) (node (node (lf 14026940557) (lf 1597519) (lf 14026940557) (lf 14026940557)) (lf 1450033) (lf 5704925252) (lf 16577650871)) (node (lf 88520954929289) (lf 106115288719541) (lf 53332690034775) (lf 3244303)) (node (lf 53330676293657) (lf 1153027620231119008) (lf 1044961022799544484) (lf 3244397))) (node (node (node (lf 9740205138888510980100) (lf 1409103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879620745) (lf 14027432133) (lf 13503584176538449985582)) (node (node (lf 29138736029715) (lf 13893173320) (lf 29138736029715) (lf 29138736029715)) (lf 1450129) (lf 8191327264458147414166) (lf 2056411)) (node (lf 10537361555) (lf 137451705614490) (lf 140202699579551) (lf 3178789)) (node (lf 106113677861009) (lf 55531042054213) (lf 131407143526599) (lf 12080701492))) (node (node (node (lf 95118293049477) (lf 116560312827956) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 1827023) (lf 17248919785)) (node (node (lf 83418980840616371454885892) (lf 15436734566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1466515) (lf 1008925627905638552) (lf 9445881521099734106302)) (node (lf 2214846487) (lf 69823350956063) (lf 123709622460577) (lf 3211583)) (node (lf 15235063971) (lf 8412634141899923931268) (lf 15638257893) (lf 15033171975)))) (node (node (node (node (lf 872488965) (lf 117657945423896) (lf 872488965) (lf 872488965)) (lf 15369412773) (lf 468418346611163144) (lf 15772442795)) (node (node (lf 1695919) (lf 109964048269376) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 6107619411) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 126459138850916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 135802505339063) (lf 15101173917) (lf 3260675)) (node (lf 1318945) (lf 140200551833775) (lf 59930430971973) (lf 3342673))) (node (node (node (lf 73735) (lf 117658213859356) (lf 73735) (lf 73735)) (lf 12282355879) (lf 1794253) (lf 16980484301)) (node (node (lf 11879587985) (lf 14362001475) (lf 11879587985) (lf 11879587985)) (lf 11879702701) (lf 14295916741) (lf 8389615723)) (node (lf 119309428072601) (lf 106115288719513) (lf 69825498701855) (lf 3195157)) (node (lf 88521357631641) (lf 1597507) (lf 61029942616135) (lf 3309935))) (node (node (node (lf 110511187370117) (lf 15033794656) (lf 110511187370117) (lf 110511187370117)) (lf 1044936280432230564) (lf 1679557) (lf 17114718439)) (node (node (lf 46732801122323) (lf 125357748158536) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 9076798001593970114710) (lf 140754468946156)) (node (lf 14698111123) (lf 4362510365) (lf 53332689952801) (lf 3211559)) (node (lf 8264866511433774596240) (lf 55531042021381) (lf 131407143297191) (lf 12886007872))) (node (node (node (lf 918828891648401540) (lf 126455917625396) (lf 918828891648401540) (lf 918828891648401540)) (lf 15771984035) (lf 53331750395921) (lf 1153052362330144944)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 29140413874196) (lf 1827035) (lf 9408965512754617893054)) (node (lf 6375596059) (lf 11732696719620923834398) (lf 6913040483) (lf 3178821)) (node (lf 8338730055520019054755) (lf 98530627489893313900199942) (lf 1908967) (lf 15436144742))))) (node (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 1315106069256880132) (lf 8486430125394151096454) (lf 1908937)) (node (node (lf 647199) (lf 13087719478) (lf 647199) (lf 647199)) (lf 130303739076749) (lf 123709085556881) (lf 1007715)) (node (node (lf 87421443301523) (lf 138552693194836) (lf 87421443301523) (lf 87421443301523)) (lf 12349513892) (lf 14698569883) (lf 17249067201)) (node (lf 10805829787) (lf 17114341567) (lf 106993846205060452603936802) (lf 3260743))) (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 7969930299079227113608) (lf 1639370194860933196)) (node (node (lf 3288473609) (lf 123158187999296) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 14698586323) (lf 1728691)) (node (node (lf 18143619768341) (lf 139654889193596) (lf 18143619768341) (lf 18143619768341)) (lf 135801968320663) (lf 16980222109) (lf 3178761)) (node (lf 18143888220177) (lf 35738289045536) (lf 486445941139456036) (lf 3211615))) (node (node (node (lf 1237127) (lf 139648446742556) (lf 1237127) (lf 1237127)) (lf 11879637157) (lf 1925315) (lf 130307497500845)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 51682885648454) (lf 16980599019)) (node (lf 972878684850667656) (lf 12953526425) (lf 105785658223678075989245982) (lf 3227927)) (node (lf 123708011454623) (lf 1614019) (lf 61029808136231) (lf 10200743943))) (node (node (node (lf 13490135177) (lf 100067638165556) (lf 13490135177) (lf 13490135177)) (lf 1400875) (lf 1695823) (lf 140203773485231)) (node (node (lf 46730922074117) (lf 14228774996) (lf 46730922074117) (lf 46730922074117)) (lf 1482931) (lf 123709622509721) (lf 69827176546398)) (node (lf 144131132739452940) (lf 173731159212060) (lf 6510215200) (lf 3244331)) (node (lf 3422855203) (lf 125908377215173) (lf 9076870068535266164902) (lf 1695751)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 99517413499043) (lf 44535120453641) (lf 7315742763)) (node (node (lf 1302673) (lf 117659958689846) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 14027399313) (lf 811059)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 16980336853) (lf 17248821441)) (node (lf 10671579287) (lf 140200686117039) (lf 15772475619) (lf 3195211))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 8560262142083443753096) (lf 15906726061)) (node (node (lf 9731940489) (lf 139650862661696) (lf 9731940489) (lf 9731940489)) (lf 16040452263) (lf 8043744303020015894674) (lf 17114783927)) (node (lf 13745371906056) (lf 9076626847213796245654) (lf 1135026967093543068) (lf 3195149)) (node (lf 53330676293661) (lf 141300197695649) (lf 1062977070778040516) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 1409091) (lf 40133852209157) (lf 40133852209157)) (lf 11879637129) (lf 5436448837) (lf 69826438324271)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 122610110881991) (lf 17114816731)) (node (lf 1270064574955225115) (lf 16845725851) (lf 123710025162911) (lf 3277083)) (node (lf 106113677893777) (lf 1613893) (lf 495453140528185382) (lf 1409031))) (node (node (node (lf 95118293082253) (lf 109963242962996) (lf 95118293082253) (lf 95118293082253)) (lf 11745468587) (lf 909391) (lf 16040960177)) (node (node (lf 46732801187861) (lf 15034081376) (lf 46732801187861) (lf 46732801187861)) (lf 12282388643) (lf 119311307448473) (lf 141304358887615)) (node (lf 10805813389) (lf 35738356211743) (lf 17248821465) (lf 3244349)) (node (lf 11208532131) (lf 125908377182341) (lf 57731273498697) (lf 14228185172)))) (node (node (node (node (lf 1597603) (lf 10201194520) (lf 1597603) (lf 1597603)) (lf 11611185285) (lf 468418346611163204) (lf 15906726115)) (node (node (lf 1433735) (lf 139650191573046) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 5839167571) (lf 2023651)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 34088551759894) (lf 16980386005) (lf 3195139)) (node (lf 14966579351) (lf 17114325175) (lf 1876069) (lf 3342667))) (node (node (node (lf 13221798021) (lf 10469629980) (lf 13221798021) (lf 13221798021)) (lf 11745419427) (lf 12175328519692063703106) (lf 16980484325)) (node (node (lf 10805715081) (lf 1695939) (lf 10805715081) (lf 10805715081)) (lf 167129056133136) (lf 5704925204) (lf 1144050110474928310)) (node (lf 119307817394327) (lf 12416639157) (lf 69825498701915) (lf 3260687)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 1062975421309026468) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 1695916) (lf 84122371432581) (lf 84122371432581)) (lf 15637815461) (lf 1712333) (lf 16040943847)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 12953460881) (lf 9076798002144061571222) (lf 2072701)) (node (lf 14698127515) (lf 137451705548954) (lf 8265145767599913156766) (lf 3227941)) (node (lf 123705863905425) (lf 46734143692805) (lf 131407143526567) (lf 12214255623))) (node (node (node (lf 112711552835717) (lf 117659824472116) (lf 112711552835717) (lf 112711552835717)) (lf 15772000427) (lf 1958095) (lf 17248919761)) (node (node (lf 1237015) (lf 16912449615) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1008925627905540248) (lf 9445881521099733975230)) (node (lf 4228128799) (lf 69823216672815) (lf 141302345441441) (lf 3244351)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 128108608659657) (lf 15033491552)))) (node (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (lf 15369281669) (lf 468418346611146760) (lf 9224444023324234498218)) (node (node (lf 927837191354318982) (lf 12885549120) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 5839151123) (lf 2056403)) (node (node (lf 7896026202252887867526) (lf 138553766936676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015642841239) (lf 16980385949) (lf 3285391)) (node (lf 18144022470681) (lf 140200551833759) (lf 59930430971941) (lf 3227987))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (lf 15503581351) (lf 1925325) (lf 16980484269)) (node (node (lf 14027071633) (lf 14362894422) (lf 14027071633) (lf 14027071633)) (lf 12953460911) (lf 118761551708356) (lf 8389615707)) (node (lf 119309428007049) (lf 12416639129) (lf 69825364451415) (lf 3227925)) (node (lf 106113677910173) (lf 565315) (lf 57731273252903) (lf 3342703))) (node (node (node (lf 13490004101) (lf 15302230116) (lf 13490004101) (lf 13490004101)) (lf 1044931881714614408) (lf 15906480325) (lf 16040911023)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 3557187603) (lf 123709622509781) (lf 2089087)) (node (lf 981871590655615122) (lf 8389140533) (lf 6510329936) (lf 3227943)) (node (lf 8265006124671624773776) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 1597447))) (node (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053937981860438178) (lf 53331750363153) (lf 1071986469257216176)) (node (node (lf 47832447049751) (lf 117661971955796) (lf 47832447049751) (lf 47832447049751)) (lf 101167217918116) (lf 1794259) (lf 17249067261)) (node (lf 4228112407) (lf 11732696719070564040734) (lf 7181475939) (lf 3195205)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 15638257865) (lf 16912449543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc4a494c69b0601 0xdbc495c4c90d22 0x132a496c0ff0a76 0x111c00c492f81fa) (w 0x17f41208262888f 0x82c10d80189263 0x24d60e983b69267 0x7060e881c1013d)) (q (w 0x1da249bc34b051d 0x22c15b87310f86 0x24e6164867c8ed3 0x97a49dc39b013d) (w 0x1c94391493d8176 0xb543414723800a 0x7541dd493f8922 0x1c643e087909283))) (q (q (w 0xf6c4a1c005086e 0x142c28d844a928b 0x252616d82fc928f 0xc4a4a5c6370db9) (w 0x1c6c38c494d81ee 0x1f143994719800a 0x1c6e002808b0e2e 0xb5413280bb0d09)) (q (w 0xd041d9494f8c06 0x254e037829292a3 0x98a4aac21d0605 0x16c24abc2d500c2) (w 0x27a4acc63b0446 0x9124adc1c703b6 0x1bc061495d83ee 0x22c392873a92bf)))) (q (q (q (w 0x25861a283068e77 0xc524b1c34b02e1 0xd524b2c5cb0d1e 0x1f0c393496782a6) (w 0x25a604580550e62 0x12da4b5c04d0261 0x75c04f496d892e 0x25c617382fe92df)) (q (w 0x112a4b9c4a509a5 0x1a124bac51d0a1a 0x18ec1678293016a 0x25e625284d692ef) (w 0x158a4bdc5330dcd 0x33c08d497d8a72 0x6bc2b1497f831e 0x260e17583009303))) (q (q (w 0x1b724c2c4a509b1 0xf3c25f49878d8a 0x1e3a4c5c4a51313 0x22c21b87330f8a) (w 0x263e0c9815e931b 0x1a0a3b0c7bb0ec1 0x874130499185a6 0x19f24c9c605068a)) (q (w 0x1f94499499585a6 0x12a406949339162 0x1fbc473809e932f 0x15f42f685a89333) (w 0x2676245842c9337 0x12ea45dc8bb0031 0xd1c434499f8046 0xb1412d49a1868a))))) (q (q (q (q (w 0x1f143b249a3868e 0x864302825e8ecb 0x269e32286dc934b 0x26a616482d31099) (w 0x135a3a6c7c50e99 0x1c3c34249ab8d5a 0x18ec16689ad8916 0x26c624b84b8935f)) (q (w 0x50a4d9c6a3097d 0x11541fb49b583b2 0x1b724dbc42d0856 0x82c17f49b98c7e) (w 0x98c0f782289377 0xafc04f49bd84ca 0xafc11e8262937f 0x270e1c483289383))) (q (q (w 0xa8c4e2c18b013d 0x8e41778328938f 0xcc634d83309393 0x270e11e89c30712) (w 0xbfa4e5c385013d 0xfdc21449cd85ca 0x10e445b847108e6 0x274616d8310939f)) (q (w 0x274e1e383c90855 0x1b2c1aa49d58032 0x27664d4826493af 0x276e11c82ef065d) (w 0xae44eec23704bd 0xf9c2da49df8412 0x278e1a0830093c3 0xcb44f2c69506a9)))) (q (q (q (w 0x100c35884d893cf 0x1e1e3dd878693d3 0x9824f5c60710dd 0xe7c19649ed8482) (w 0xb2413249ef8d5e 0xdc437449f1842a 0xb2431f868493e7 0x27de31b85b093eb)) (q (w 0xc124fcc6450b61 0x16242d749fb841e 0x27fe106826093fb 0x62500c2a9013d) (w 0x992501c2f505e6 0x218a502c2c90432 0xd7c4124a0786be 0x282e11e809e9413))) (q (q (w 0x992506c3810659 0x27a0f7c26303de 0x112a507c38f0722 0xca2508c6c70d92) (w 0xcb2509c23d0726 0xae404f4a15872e 0xd640c58a00942f 0x28344264a0186aa)) (q (w 0x14e43754a199096 0x272e1c189ca9437 0x1d2c21b87250f2d 0x54c1ca89e68e4b) (w 0x1b444934a1d85da 0x7340a14a1f8d96 0x288e13983589443 0x1bda512c153013d)))))) (q (q (q (q (q (w 0x1c04513c54d0d5a 0x24ee1cc893a9453 0xcb2515c21512e1 0x17fc4554a2d8d5e) (w 0x28c61c98352945f 0xc12519c78f086d 0x9bc04f4a35842a 0x28e620184dc946f)) (q (w 0x16ba4c3c703130d 0xab41314a3b87ce 0x28fe15f83b1147b 0x28c2512c26f1449) (w 0xe541aa4a3184de 0x28c404f8a4182a6 0x291638589b89487 0x98a510c4f11441))) (q (q (w 0x1baa523c2af054a 0x2a420b4a498d16 0x125c2644a4b8836 0x64c2828558949b) (w 0x182c30885a4949f 0x29c05283a694a3 0x27a435185e4814f 0x17fc2024a538806)) (q (w 0x1f1438b4a558812 0x29662be85a694af 0x1c5638a878d086d 0x26fa52dc3470771) (w 0x181c34249bf85ae 0x297e34e86f494bb 0x298602e83e90855 0x18ac531c58b0b5d)))) (q (q (q (w 0xb06160809e94cb 0x299e2a484ab09a5 0x135a534c3870de9 0xfbc2da4a6b821e) (w 0x84400c4a6d843e 0x2f404f4a6f844a 0x29ce10f826094e3 0x29d639b87bb0ef1)) (q (w 0x296e0ea82d114b5 0x29de23186190895 0x29e6176838106a9 0x284636e845d1421) (w 0x29ee01f80410629 0x25ba53ec111065d 0xc41f9496f838a 0x9842d885b508be))) (q (q (w 0xa4253fca6d043e 0x1a1c2d34a8184ee 0x2a1607b812c9507 0x251a543c3eb0b69) (w 0x1e414949478b16 0x2a2e11585cc9513 0x1c7e21b871f0f25 0xcaa3c9c70b1235)) (q (w 0x4d412d4a8d8472 0x2a4607482fc951f 0x2a4e088833f0659 0x16c254ac0e90971) (w 0x18142d84a978bf2 0xf3c25d4a998d3a 0x2a761ea84ba9537 0x12e254fc5330ac1))))) (q (q (q (q (w 0x2a72550c5a90d1a 0x6d40964aa381de 0x2a9e2be85a4954b 0x10da554c4970969) (w 0x45c19747918f22 0x88e11183049557 0x2ab610e834105fd 0x1722557c2410655)) (q (w 0x1ccc0454ab18afa 0x2ace32586808e67 0x27a55ac1ab0acd 0x173255bc2cb0576) (w 0x3f41894ab987f6 0xbf434884b69577 0x2a9e1ea8aa6957b 0x2afe07d80f90e35))) (q (q (w 0x112a560c689096d 0x100c53385df0b1e 0x2b16033842a9587 0x4ca563ca851385) (w 0x1a9c25f4ac981d2 0x1b4c53c4acb8606 0x2b3e1738304959b 0x2712568c61b0cfd)) (q (w 0x2716197832d055a 0xc52569c47f0839 0xd7c4574ad585b6 0x1e5e3cb843695af) (w 0x1ea56cc341060d 0x12ac2ac4adb88ca 0x270a56ec4d909b6 0x13fc53b49c38676)))) (q (q (q (w 0x2b7e34f83cb0dba 0x2b86355865d0bbd 0x2a0e36d82fb1505 0x1f043954ae3896e) (w 0x2b9607b84ca8e57 0x6e2573c06704c5 0x1e02574c0e901de 0x1c4c00247818f82)) (q (w 0x1aec37547138f86 0xb54032826295d7 0x2bbe13981fc95db 0x2bc610482730511) (w 0x9fa579c21f0b61 0x162c3344af58c36 0x14cc26b4af78b12 0x16245704af981ee))) (q (q (w 0x2bf607b84d695f7 0x14b2539c05f14e5 0x124a296c531087a 0x19f4340860108ae) (w 0x14a2298c09f0cc2 0x11142944aff8892 0x125c2654b018876 0x2c1634484b49607)) (q (w 0x2c1e23b84710d05 0x16c2584c0450281 0x180c315c62b0b16 0x2c361a383ba9617) (w 0x1be2587c0ef12d9 0x30a37cc6fb0d2a 0xfec26546fb80c2 0x43c04f4b11892e))))))) (q (q (q (q (q (q (w 0x2c5616883ba9627 0xe7e1ce839f013d 0x26fc50785510df1 0xf1c1e48424962f) (w 0xe2c1c4809e9633 0x117422b84249637 0x199458984da963b 0x2b0c2258569091a)) (q (w 0x100c5338b1d085a 0x1322332c4f10d62 0x13f42694ac381ee 0x2c742948b1389fe) (w 0x2c7627486b10806 0x2c7e0e581d90a59 0x1a1423186150895 0x8f41954b218d06))) (q (q (w 0x2c9630185b89647 0xcb4195810d1415 0x2c9e1c083b09417 0x2694145826f12b9) (w 0x17b44d488a90432 0x2ca642687dd1156 0x16ca332c6651639 0x16742bd88a90432)) (q (w 0x125c25a8693079e 0x18845948665114a 0x12c436b86bb0db6 0x21343ee88a11136) (w 0x1bf22cec0670bd6 0x123c29484fd1276 0x197433f848b08ae 0x17ac3ee88a11352)))) (q (q (q (w 0x1bea2d9c6ab0da2 0x19dc04f81c900de 0x1bf437983990736 0x1974317844b09fa) (w 0x1f74450889b1352 0x118c35586d1109a 0x12dc077882f0b66 0x1b5c33288a5092e)) (q (w 0x1f74450889b0962 0x2ca22d9c0670bd6 0x22ac2f688a90c76 0x19c2ce88af0b66) (w 0x167644182db109a 0x22a436d86210b71 0x7fc2d08689079e 0x3a44a484b70976))) (q (q (w 0x220c2f5859d101e 0x169c17d84b68b3b 0x188436d86870d12 0x168431d88a88b43) (w 0x42c26b45a1909a 0x13a435680190b67 0x125c1ac88a504e6 0xf3c1f584b51406)) (q (w 0x1f7444d82190b72 0x12cc2d446658da2 0x166434944b38d1a 0x12cc57184b50db2) (w 0x13f4332467785f6 0x12d429484950a06 0x8642dc83cf08ba 0x1a2436d46658962))))) (q (q (q (q (w 0x12ec25b85a315c7 0x19de16d86771292 0x203c58ec0e90975 0x8642dc8665079e) (w 0x213436b86771152 0xdac1a946658b42 0x112c07b82770626 0x3bc417850d1442)) (q (w 0x2ca616d88a11136 0x1d40b68a0306b1 0x112c13b82911657 0x7fc417851d0a1a) (w 0x228444d894906c6 0x85c1484b2d8fba 0x2cc65018b2f80ea 0x19c2258b2904ee))) (q (q (w 0x20bc407851d0a1a 0x199459680ef01d2 0x1f74450889b0da2 0x2ca2332c5a1109a) (w 0x112c13b86d31662 0x228444d851d0a1a 0x3a440780670fba 0x640ca80d29653)) (q (w 0xd5413782730742 0x280c24a850306b2 0x11741f584b50a52 0x8642dc8a99079e) (w 0x1b5c59486771152 0x21343ee889b0962 0x19941b1882f0b42 0x16e2332c8830b3a)))) (q (q (q (w 0x19dc25d88a9079e 0x1684332894903fe 0x167630388830b3a 0x283c29881bf076d) (w 0x123c29687f71236 0x18043428b07135e 0x10b2298c2cd0c76 0x198437c45a1809a)) (q (w 0x15b40ed895b141e 0x2a663038b208ccb 0x2c1a594c0650185 0x2a62596c2cd0c0e) (w 0x2c5a54cc85710a2 0x25d432c8a9905ae 0x215c3e888510a1a 0x19743414a998916))) (q (q (w 0x28843e44b178bf6 0x2cc602380450f9a 0x1994599c387076d 0xb3407780e91662) (w 0x24d44204b318e1e 0x1a2436d83870b46 0x2af425b84bb06c6 0x156c36f85311662)) (q (w 0x1c3c16686d70962 0x20a2298c70f165a 0x14c454c8b3186c6 0x1e043da45318e1e) (w 0x1664078862707c2 0x2aa434984b708a6 0xdac1db4599892e 0x14cc2a786eb137e)))))) (q (q (q (q (q (w 0x166442d84e50af2 0x74c4ba86db0c12 0x1c3c20583631052 0x1f44428884f0916) (w 0x212c16d86bb10ae 0x1aa22a7c53110ca 0x176c2eb85999406 0x97c22284ff0a02)) (q (w 0x1bc143806d0a5e 0x76c03286690186 0x175e231808d0122 0x1ed658c83f7085d) (w 0x14042ea85d90b31 0x12c590840909fe 0xfda2ccc6830792 0x166421443f7878e))) (q (q (w 0x12c43da84e507ee 0x122c303868508c6 0x47c4e5819a8b33 0x256c04f857909ca) (w 0x140c27e82af068e 0x85c590825f04ca 0x16640048007001a 0x1a0c4d7862f0bae)) (q (w 0xb3459686070d0a 0x1b5c258870f0916 0x15c44e583b6823f 0xac415583568ae3) (w 0x140c27e857912b6 0x15c458c8b210a02 0x114245870f0d06 0x1a0c31785d7023e)))) (q (q (q (w 0xb3424586070d0a 0x1b5c258870f165a 0x1194037852e823f 0x2c6459045718186) (w 0x2bac40289ca8b33 0x47c2a745d586d6 0x1bc0b8411f8a62 0x654067809f0a63)) (q (w 0x85c4e780190282 0x212a2a7c607140a 0xec41b5854f13a2 0x7bc1158049147e) (w 0x181c1a3826304ca 0x2c7c580852d05a6 0x123c4af454f8dae 0x10e422085288baf))) (q (q (w 0x140428183548bb3 0x5c403a8a028f6b 0xa3a4adc5030f6a 0x14a42328171144a) (w 0x1764580852d12b6 0x26be231852892bf 0x2c04296895b12be 0x12c408f854e92bf)) (q (w 0x73c2eb454f80ce 0x7fc4a449cf859a 0x1f643e4825f01d2 0xb3430389cb0092) (w 0x28fe31086da944b 0xd461ab86a106a1 0x5ac0df809f04de 0xd5e29685d912be))))) (q (q (q (q (w 0x2b8254cc6d70962 0x2af252fc65d14be 0x2cb60748b1983fe 0x2a6402487c904be) (w 0x14b44e782cd0c0e 0x273c51286d70962 0x1b5c25885d90a5a 0x16e24e7c11f0a9e)) (q (w 0x18842d1885f0c02 0x12ec34483cf0db6 0x3a44a481ff096e 0x273a512c84b1012) (w 0x272c2a78a2500ca 0x11436b84b10bb2 0x47c2a78a25139e 0x1941668a98966b))) (q (q (w 0x28944e78045166a 0x1cda08fc11f0a9e 0x29d4045454f8f76 0xec24e7c37d0e6f) (w 0xa0c0b84a25868e 0x24da53ac15306a2 0x5c4281852908c6 0x14b40e782cb00de)) (q (w 0x51254cc6d70962 0x100c26d4b3581ee 0x1a6426d4b378d62 0x1a2451f44d589aa) (w 0x9dc25b81ff0516 0x1f244ba80e9157a 0x27c4e58a7489b7 0x29d616582bb03a6)))) (q (q (q (w 0x22a208fc11f0b39 0x16762f586030cee 0x1ba459cc64b0cf9 0x5c259dc8af0e22) (w 0x27c0378b3d926e 0xdac59d839b0732 0x115c2b84b3b8fba 0x257c4ad80610a52)) (q (w 0x17645808b3b12bf 0xa3a59dc52d0fba 0x5bc0e481bd146e 0x1b6c3108b3b02df) (w 0x1b5c29687dd0bb2 0x18ec10c85b8946f 0xf3c1ea88a91677 0x167451b8689096a))) (q (q (w 0x1d422cec9a90962 0x22c0dc87310f86 0x27c08a80d28373 0x9bc1398a030032) (w 0xa2c037816d00ea 0x14b42ec8b010526 0x18844d486d70962 0x1a2424b86db114a)) (q (w 0x252425b81ff092a 0x22742ce880f01d2 0x167608f87dd1106 0xc4c04f80f71611) (w 0xdac1c283831532 0xb6c58f85d90762 0x272a3a8c6d70962 0x1b5c25885d91532)))))))) (q (q (q (q (q (q (q (w 0x2c7c580895f1407 0x257e36b84b10a5a 0x257c3ec83470ea1 0x85c00c47518b3a) (w 0x55457884631512 0x1bc4ad81710a52 0x2c045018357039e 0x257e36b84b10a5a)) (q (w 0x136427e86ad0ab1 0x125424b87f309aa 0x2543e480e9096e 0x13e44af80470096) (w 0x1b5c25885d90ea2 0x1674162811f0b3a 0x19de2f986768b3b 0x1d462af840d098d))) (q (q (w 0x98a1abc1cf06ad 0x180c18880610456 0xd1c1d8836b1396 0x217c16d87d10bb2) (w 0x213458f88530cee 0x213416986d70962 0xbcc57a86f492bf 0x54c1a883550d36)) (q (w 0xe1c1618707137e 0x18845924a038da2 0x12dc34486db146f 0x7fc429867710be) (w 0x3a425d83cf1292 0x212c4af884b1012 0x12d22cec11f0b3a 0x17cc1ea86778966)))) (q (q (q (w 0x5c40aa8a6f1152 0x1f7444d81ff157a 0x257c317829092bf 0x73413b86d31656) (w 0x22741b1882f12ea 0x47c44d88a10fba 0x1c3c5864a6f8b3a 0x11c43404a99859a)) (q (w 0x2cf403789cb08ee 0x2a62584c2cd076e 0x2a6636b84b1163e 0xf544ba86331241) (w 0x1a2435d84b511a2 0xa3a59fc6210db6 0x25d413b86d31656 0x2cd659a83129683))) (q (q (w 0x29be5378a990b39 0x2cac3448a3f0521 0x9dc36984b703fe 0xd8c4178975157a) (w 0x22843ee880f01d2 0x2a66537859d1136 0x2c2449a8387167d 0x136a49ac1d30e1e)) (q (w 0x136e16289350fc6 0x16e41ea860311e5 0xf5436d88f30c42 0x12ec0ff8689079e) (w 0x20640748abd096e 0x2c6414444db89b6 0x25d413b86d31656 0x1f9445880e914ea))))) (q (q (q (q (w 0x136e26d88d5102a 0xf5436d8a371081 0x12ec0ff8689079e 0x20d40748abd096e) (w 0x2a6426d8363100e 0x47e537811f0b3a 0xd4a26dc3870df1 0x1840a049358d36)) (q (w 0x280e5018b32946f 0x272c37484911565 0x26a438783b706d6 0x219435d86db0c42) (w 0x215c0e987d11406 0x47c426859d0e1e 0x186449a86f48b3b 0x2cc249ac6d30c2a))) (q (q (w 0x15c208fc11f0b3a 0xa4c00c8457005e 0x29dc0b581550a52 0x1ed4167806f04e6) (w 0xe5c521835306aa 0x176458082ed0da2 0x167631d85b88ae3 0x1b5c2588571023d)) (q (w 0x2fc59e45718fba 0x27c325806f0d02 0xdac1c983950dd2 0x5bc074880e94df) (w 0x2a240ff895f157a 0x29bc3da852908ca 0x1c443ee84b10bb2 0x188408f82ed0dae)))) (q (q (q (w 0x15c445786bb0db6 0xaac334416f9352 0x2c84340828f0bf6 0x14a421f845708ca) (w 0x17645808a6f0f6a 0xbb435d86d70962 0x18840b7889d1352 0x1b5c38887dd0db6)) (q (w 0x47c2b888af0d76 0x15c619d83b082df 0x1b5c258838106ae 0x3a455e4357858a) (w 0x2a2459687c88bb3 0x12419482cd067a 0x14a42318357008e 0x1b5c17683810f6a))) (q (q (w 0x5be0b7811f0962 0x1f74450889b1681 0x228444d89750c5e 0x196437a435782de) (w 0x25d613b835292bf 0x29d61768a6f8da6 0x15c21abc9a906ad 0xca22b8c1d30702)) (q (w 0x29de17680470092 0xb142b84a99813e 0x5be08f816f06ae 0xd5e0b78363105d) (w 0xcec1d885730765 0xe0436b84b10a5a 0x201435783328ae3 0xa3a559c0470092)))))) (q (q (q (q (q (w 0x1bda580c46308ca 0xcb2584c50109fa 0x15c258cc6b50232 0x47c0b78357058a) (w 0xe0419d83b282df 0x15c619e83b086af 0xe0436b84b1163e 0x6fc563809e963f)) (q (w 0xcec1d8819d039e 0x2c8629984d2958f 0x2c7c40480e9158d 0xb4c1c088570fa2) (w 0x44450c4ac79662 0x213419e83090d6a 0x2b1c4264a1985da 0x1ee208fc11f02de))) (q (q (w 0x10dc329878f0f8a 0x1e3e163809e82df 0x175a3dcc3cf0969 0x1b4c1a945d780c6) (w 0x2c7e1398352958f 0x12da50bc2cf142d 0x1ecc3134ae395c6 0x189e21b878d0f86)) (q (w 0x1b6a3c6c1170659 0x1a3c2d347b38d76 0x2cf6320828e9657 0x271a59fc69d0bc1) (w 0xf5420b40bd817a 0x2d0613a828a938f 0x125a1c05904b5 0x8fc15947178e2e)))) (q (q (q (w 0x2d1e34b85b6968b 0x1bf21bdc73706f5 0x2cca39bc6af0da2 0x295c3a24b338e0e) (w 0x153c0454a57800a 0x2b125a4c7490a9f 0x3f42644ac58806 0x177a5a6c4971697)) (q (w 0xee25a7c6b10806 0x25fa5a8c38d0e0e 0x11d4527497f808e 0x2bd61558af4949f) (w 0x19a2203c3c9080d 0xf24202466988ee 0x10261e48408880b 0x16522abc4750aad))) (q (q (w 0xf1c1fa4595879a 0xfc61e383f087eb 0x1562257c3cb095d 0x124122455988ea) (w 0x2576153895c848b 0x46a090c0470241 0x11c091411b808e 0x476023811c8247)) (q (w 0x1a2249c4710925 0xf1c1f94069808a 0x1cde1cb873687e7 0x40a57bc47715ed) (w 0xfc0824103807e 0xff602183fc820b 0x10021ffc04307fd 0xf402944018086))))) (q (q (q (q (w 0x15601e805480a7 0x15121efc3bf07bd 0x11b42a1454588da 0x151e23685468a87) (w 0xf82329c46f0ca5 0x11a424043e1877e 0x195623786548903 0x128a2c3c3c50b0d)) (q (w 0x10411a44a38786 0x8ce0208232846b 0x264a080c03f0201 0xcec4e0499380ce) (w 0x28163018a049383 0x284a4fdc2e913f5 0xbb45184a1385da 0x29561e48a549463))) (q (q (w 0x2a0252cc5ed14b1 0x13bc5304a818c6a 0x2bb63038aec94c3 0x279a599c2cd1665) (w 0x1ac452949e785da 0x251e1e6894694a7 0x26da4b4c03d12d1 0xf1c50849b793a6)) (q (w 0x5be237816e93a7 0x290a332c70f0cc9 0x3453f4a1185da 0x29fe01f8abe9487) (w 0x282a2cccb070b31 0x2ccc5014a0b867e 0x256e222895a9407 0x1238ec71d0009)))) (q (q (q (w 0x1cd404540058e42 0x1cc6398808a8e43 0x10da045c7390115 0x1e8425144378f2a) (w 0x1ce63d184a28e6b 0x161a251c79f0945 0x1f0c3d245878f62 0x1cc63e187308f2b)) (q (w 0x1cf2397c7c50e5d 0x1f143b6473d8f8a 0x1dfe3e2877e8edb 0x28ca38bc7c50e2d) (w 0x1f043c2479f8f8a 0x1cfe3e0873e8f0b 0x1d5a3a3c7c10e8d 0x1f043af47578f82))) (q (q (w 0x128e3e084a28ebf 0x1e2238ec7bb0e39 0x1eb400247898f5a 0x22e3d6808a800b) (w 0x1cb221bc7ad086d 0x1dec3a1472d8ef6 0x1d2e3bd874a8e87 0x1dca3adc77b0eb5)) (q (w 0xf3400c47738ef6 0xf1e1e38018879b 0x6221dc43b0031 0xef400c43cb8796) (w 0xf261e48018877b 0x62222c4450031 0x22d400c477b8fbe 0x1e8e45b80188f43))))))) (q (q (q (q (q (q (w 0x623d2c8b10031 0x234400c47ad90a2 0x1eee46380188f63 0x623e0c8330031) (w 0x22fc00c47c39192 0x1f7e43680188f8b 0x62419c89b0031 0x204c00c4851910e)) (q (w 0x21b646680189027 0x112a00cc8c30031 0x342254015802a 0x5e00b844a801b) (w 0xff2225c7e30895 0xf041ff43fd8782 0x10061e0840087ff 0xffa1fec46b07f9))) (q (q (w 0x11ac20043ff88d6 0x1e8e3f587a28803 0x1012203c473080d 0x11cc204440588e6) (w 0x1f8e024895c8813 0xf221dec7e10779 0xec3bd43c98096 0x1e863f487a08ef7)) (q (w 0x2952225c7eb0895 0x1f943d2488788e6 0x1eb63e887ac8f4b 0x1eea3d8c8050f61) (w 0x1f343e047bb8ff6 0x1f0e3fe87c28f83 0x22ea3e2c7f30f89 0x1f543ef47cd8fde)))) (q (q (q (w 0x1fbe3ee88328fbf 0x204a419c7d910a1 0x200443648138f92 0x663fb801890a3) (w 0x1fba436c7071405 0x22841398277002a 0x226e4508277001a 0x1d543c88625040d)) (q (w 0x1ea389c7130e32 0x1e8c04f48b1806a 0x1f3245ac26f04e6 0x9dc00688b7802a) (w 0x111245dc8e704e6 0x1a5c2f348bf82ba 0xbd41ac45e38bc6 0x179e36a8445117e))) (q (q (w 0x48a461c2db0625 0x231e0a5814109c6 0xd62464c69f097d 0x1b542f388cd85e6) (w 0x54c1a845e78a06 0x34a468c9cb013e 0xbd4254810702b2 0x257617a8996820f)) (q (w 0x1cd439185810d25 0x14dc29c87970e3e 0x279634d89e49407 0xaee15d82cb11a1) (w 0xd4a519c0590185 0xbb41cb8a558da2 0x1b5445f8354957f 0x1b540ad8a789667))))) (q (q (q (q (w 0xb7416f871896a7 0x18c24780c296ab 0xbd4179844496af 0x2d6e2c586a896b3) (w 0x135426b86b1080d 0x54369835496bb 0xbd43da852302aa 0xbd4537801496bf)) (q (w 0x9cc563801696c3 0x28961628a2496c7 0x5045098061013d 0x96a5b2c109020e) (w 0xe4c04f8061058e 0x1a5c197832b021a 0x9cc104823903fa 0xae454c4b6785da))) (q (q (w 0x1e8438d4b69858e 0x1cec3d743bd877a 0x1ebe03782888e37 0x48e0c780cf0245) (w 0x1bda1ebc3d70975 0x2aec5a6836b0a66 0x2db6299856296d7 0x1f0245bc017116d)) (q (w 0x204a5b7c017002a 0x134a5b8c017002a 0x5c3d64b738d46 0x1ef43294b75802a) (w 0x343f74b778116 0x1f7a5bcc017002a 0x2dee00b8015001a 0x1eea5bec49b096d)))) (q (q (q (w 0x345ba4b7f802a 0x2e0642b863d16eb 0x2e0e24d80f90199 0x2e1629b853d1319) (w 0x1732550c3d51541 0x1e141ff4b878afa 0x11ec5c24b898e42 0x38c25b4b8b88fe)) (q (w 0x3400a8832971b 0x20fa5c7c88b002e 0x4ba5c8c1b50352 0x21cc5bd4b9381ee) (w 0x120438a879896f7 0xdcc1ba8720972b 0xfc01e812e972f 0x2e6e24286849733))) (q (q (w 0x2de25b7c00d16dd 0x3dc1994b799142 0x22de00688b6973b 0x12da5cfc74b0f39) (w 0x11e42b24ba18932 0x2e7e5cf84809747 0x2e961e183c50d25 0x2e9e237846d0dcd)) (q (w 0x5e60bb81790dd5 0x125c24d8a570209 0x6840c0812c9753 0x2eb63d385429757) (w 0x1bfc4574baf8e2e 0x1c2c4764bb18e1a 0x11a423685649767 0xf2c1e686a8976b)))))) (q (q (q (q (q (w 0x2ee622784ba976f 0xc023c9c6ff0f25 0x4c25ddc2e5066a 0x2dc25dec03f007a) (w 0x2dc640c86c70d92 0xbfa5dfc17f0259 0x1cca5e0c2e5066a 0xcb25e1c37906ee)) (q (w 0x1b245bd4bc581ee 0x18dc42f4bc78d8e 0x5c0068b7e9793 0x2de25bfc8f30c7a) (w 0x18dc5bf4bcb8c7a 0x20640068b7096ff 0x22da5b8c6c90d8e 0x14cc37548b791ce))) (q (q (w 0x3400a8850979b 0xe25e7c8f9002e 0x18041f94bd180ea 0x28e63588a3897a7) (w 0x26325eac4ab0d51 0x2f5e47888c50ff2 0x12d25ecca7b0fad 0x157a5edc3c3077e)) (q (w 0x28b25eec46908da 0x193c3744a2d871a 0x2f7e24c84b48c9f 0x263221bc4370f6d) (w 0x1c623dbc7cb1062 0x1bca5f0c7910b02 0x17325f1c6590d9a 0xa640b74be58d1a)))) (q (q (q (w 0x2fa624d869297cf 0x2fae0ba81810ac5 0x254a5f6c49b0971 0x184434942cb8596) (w 0x2fbe4c187ac8c23 0x12d25f8c2270f59 0x1b9a5f9c5a50d1a 0xdc43754bf58a72)) (q (w 0xf9c4d985b497ef 0xb84171871697f3 0xbbc17883c697f7 0x2ffe13e81fc97fb) (w 0x2322600c68b0dd1 0x122c21748c988ba 0x4b457c85629807 0x301e3c28790980b))) (q (q (w 0x1cbc3994c0987fa 0xbb4506406b80d6 0xb6c1b883128e5f 0xb0616a82c0941b) (w 0xd52605c1f704fd 0x2c7a606c2f502aa 0x30344288b1f85e6 0x304610182fc981f)) (q (w 0xff2605c2a71815 0x126c2e687170f06 0xfbc1e34c13892e 0x305e27784be982b) (w 0x2b624fbc60313ed 0x14cc5ae4c19843a 0x16242f24c1b81ee 0xbac1748c14983b))))) (q (q (q (q (w 0x16e2565c3031596 0x1a742d74c1588ba 0x307e31b86dd13a6 0x1b72610c1ab0259) (w 0x73c58a4c238d8e 0x30961fd85c8962b 0x1a1433d82a50cd1 0x19ee1f484be854b)) (q (w 0x1aa2613c6c30dcd 0x1a342e44c298b1e 0x13415a825a9857 0x30be5248310985b) (w 0x2c62618c497098d 0x136456e86a70332 0x6740a44add89aa 0x1a1c36d4c3381ee))) (q (q (w 0x4060638100986b 0x158a61bc22b0b9d 0x3a425b4c398356 0x263261ec4971877) (w 0x169261fc37306ea 0x6741d84c41986a 0x1a6425f4c4386d6 0x16242c68244988b)) (q (w 0x35c0738716988f 0x312e07e8b109893 0x158a626c6910995 0x65c08d4c4f836a) (w 0x314e1fd84cc98a3 0x1a0a62ac0650851 0x2942b24c578c0e 0x66437a4c598152)))) (q (q (q (w 0x316e32e86ab0de6 0x31762a687050de5 0x2ce257dc5f515f5 0x16c259cc6130c0e) (w 0x317e2c4863b0432 0x31860b8846500f9 0x27a4f9c6bb13e5 0xb245444c63837e)) (q (w 0x195c2c785e098cb 0xb4c1a0825c98cf 0x195c2c78b4e98d3 0x318e0e78c62969f) (w 0x1c624fec5f513f9 0x1c2c4fa4c6b8402 0xa6414b85ca93eb 0x51c0c482c098db))) (q (q (w 0xcfc12082630296 0x52c0c4814698df 0x31ce19f893098e3 0x31d619f810d0291) (w 0x159a4f6c33f13d9 0x138c4c24c7782ca 0x2f8263cc1110d6a 0x8ac12d4be18afe)) (q (w 0x1cd4360869298f7 0x14dc2b14c7d8f22 0x12e434685a498ff 0x134c273811a8973) (w 0x1f142a686ad09ba 0x5400b83cb0792 0x1ab45ea4c818896 0x19144c34bd58d9e))))))))) (q (q (q (q (q (q (q (q (w 0xaa415681fc9907 0x1b2c36a8bce990b 0x29c60c38a70990f 0x2dba194c3310651) (w 0xb9c1aa43319072 0x8341e485e49073 0x2aaa5b7c589043e 0xd744564aab85e2)) (q (w 0xa8c3c74c8986c6 0x3bc070881a8547 0x97405c82608f1f 0x323617783c89917) (w 0xcba2e9c5d3080d 0x4ca647c2ef0486 0x17a2648c0e5009e 0x472649c5e10842))) (q (q (w 0x1a742db4c95831e 0x274e31b89d30dba 0x99264bc06504c9 0x44c1964c9980ce) (w 0x327630a86689937 0x327e23b84750de5 0x1fba64dcc9b013d 0x2c6c64d4ca185d6)) (q (w 0x198437a4c9b85e2 0xe041d94ca3871e 0x329e154827e994b 0x178a654cc630761) (w 0x117c1fb4cab8c96 0x20e63658838995b 0x26ea657caf50df9 0x86c3d849bb85d2)))) (q (q (q (w 0x87c1324cb18416 0x1ba265ac05f1967 0x9fa65bc3730ca2 0x27c468818f159a) (w 0x8e465482c505a2 0xe04196832b047a 0x33c64a418f85da 0x17c1f58428959b)) (q (w 0x2f965f284ca992b 0x992546c2ef1519 0xb1c02c8cb9842e 0x97401782629977) (w 0x8f41ce832a997b 0x11c024832e873b 0x12fc22e83f4997f 0x330e0aa895c9983))) (q (q (w 0x3316105821b0795 0x12a466286a70605 0x332635d86e6998f 0xcaa665c19909b9) (w 0x131a666c32f032a 0x333e29c8a1b0d12 0x33461e983d91285 0x2ae62f7857d1571)) (q (w 0x159a669c47f0ac9 0x137266ac47f036e 0x2e1a66bc4ad022e 0x38c54e4b878bde) (w 0xed415f8c6299b3 0x1a9c2694cdb8766 0x8f41c9832a99bb 0x2c6404f4cdf85da))))) (q (q (q (q (w 0x1a44e04b199636 0x12c2024ce18122 0x3384017825c880b 0x33864e0823d057e) (w 0x2c6a60ec5f91839 0x298a671ccdb162a 0x18145394a638c0a 0x14e429b8c0894e7)) (q (w 0x137421084d69813 0x339e35a8acc99cb 0xcaa5a1c2171685 0x325a674c38105da) (w 0x1acc60e4ceb85a2 0x1a5c2d84ced8482 0x30ae61584ca99df 0x11245998ca706b1))) (q (q (w 0x57417a80130012 0x30c0b5815e9667 0x24017828106aa 0x543d84ca780da) (w 0x16a2678c8fd002e 0x5a1ecc3d90406 0x3082679c5090a2a 0x18d436e4cf581fa)) (q (w 0x33e61f384be99ef 0xc0a67dc27706b1 0xf542d44cfd8436 0x300a67fc57d0bde) (w 0x346784d0189e2 0xac430f4cf191fa 0x340e34a86970552 0x1a5c01a80330b6d)))) (q (q (q (w 0x2d061088b409a0b 0x1022203c04b080d 0x12c44344098096 0x22c623088b0910f) (w 0x174a643c6d3190d 0x215c5ba45d38092 0x2f2631f8bc896eb 0x2d3a4fec63713f9)) (q (w 0x1ad466b4b4f8bf6 0x2aae35a8aaa99af 0xc125c0c63f1701 0xbcc5ff4d0785d6) (w 0x2a5e2c48a9697ff 0xe7262ec6ad18b9 0x1c1c651439d8d5e 0x32d63028cb49947))) (q (q (w 0x2a9a64ac6051929 0xb1c5a14aa78bde 0x2cce36a8b329687 0x2e0a5a0c6331681) (w 0x1aac52f4b8385c6 0x31963208c6494bf 0x2dba670c33b19c1 0x29cc5214b6f8bf2)) (q (w 0x271665f89c49487 0x2d9a539c2f316c5 0x20dc3db4b63867e 0x2d9e01f8ba88f6f) (w 0x338a5d4c5f518bd 0x3c64d4c5f8676 0x63e19d818e9937 0x2e12604c46d1811)))))) (q (q (q (q (q (w 0x1dec1de4b8588da 0x1dee19f8b64877b 0x33425b2c46d1715 0x17f46374b8b877e) (w 0x304e3468c1298df 0x178a501c46d1405 0x178a668c47308ee 0x2ffa671c0490096)) (q (w 0x3c5994bff8b26 0x2e0e06b8b829667 0x2d9a5b1c01116c5 0xf046044b678786) (w 0x1dee007877a9813 0x280a609c3c31825 0xd1c51b4a03974a 0x342e31f88649a13))) (q (q (w 0x34361f384ef1365 0x187a687c9b30b5d 0x344613b862f0cae 0x344e320862f179d) (w 0x65c66080090235 0x2bba68ac4a512e6 0x2bbe17985910412 0x219a68bc33d0659)) (q (w 0x12b42d94d1986be 0xbc4dd84468b67 0x346e02283071306 0x2e3a68ec62d0db9) (w 0xe268fc5130c5a 0x18645634d2187e2 0x348e10d8306958f 0x1b54692c15706a9)))) (q (q (q (w 0x34a613782889a4f 0x347a695c2590cf9 0x14445c74d1f88c6 0x308c5c74d2d8a46) (w 0x1c3428985271a3e 0x233636988cc9a3f 0x2f4a697c6c7171d 0x2f4e2db85b108ba)) (q (w 0x2252698c2d30775 0x1a9430f4d1f9a3e 0x272c13d83530c5e 0x1f64445884b0da6) (w 0x2234696865b0122 0x34ce68f83a3023e 0x9dc147806f11a1 0x34cc42582cd0c5e))) (q (q (w 0x222c08f888d1a5a 0x234668f83a30fb2 0xeea4afc6cd12bd 0x9ec1a94d1f8682) (w 0x22c3de4d2d8706 0x1bac14f86e69a67 0x34de10a884a9a6b 0x2b3a69cc0750525)) (q (w 0x34dc56c4d3b8436 0x23464688d3d90ce 0xec269fc2d3076d 0xf5425c4d4185a6) (w 0x9f446644b98be6 0x1a0c22c867c9a87 0x3516173830088b3 0x17226a3c6a11945))))) (q (q (q (q (w 0xe0c1a84d499812 0x29561c38a549a97 0x25d26a6c0d716f9 0x2d64511497585ce) (w 0x2bfa511c1570daa 0x118c36e4aff887e 0x192431a80169a9f 0xac4143861e9aa3)) (q (w 0x64450883a1190a 0x24ec2c988cd0da6 0x1e403780171396 0x440058a2305e6) (w 0x2824405428784e6 0xb6c55d4c85836a 0x233429180169aa7 0x9cc008800b1446))) (q (q (w 0x321664283a69aab 0x2bc26abc6bb1435 0x446aa81910546 0x7fc2d342a3850e) (w 0x355614782890c42 0x54c0088a1715e1 0x29cc1a880791ab3 0x440058a230546)) (q (w 0x8ec57742a384e6 0x1e41438a729ab7 0xa1e008800b1446 0x402539c35f1105) (w 0x295e07880dd14ae 0x9cc14382090521 0x35746a88d129abb 0x3546008800b1446)))) (q (q (q (w 0x35765ed80dd0e2d 0x24ba57ccaf90dd5 0x15342024d5f892e 0x358e08f88a29ac3) (w 0x23326b2c68b0621 0x9cc14380171ab2 0x2336008800b1446 0xa1c10484630521)) (q (w 0x2cf2143c8cd04e6 0x54c63048cd942e 0xa1c008800b013e 0x333466f809e9447) (w 0x2c544e58cda967b 0x149c2898016962b 0x33462fe8cd098c3 0x336e1af830510e5))) (q (q (w 0x22826acc7b311f9 0x359e1768cdb06ae 0x35a617180f90629 0x356423a847709b5) (w 0x336c173887289b7 0xd7c4394d6b86be 0x35be36f83a09adb 0x27326b8c1ff14b1)) (q (w 0xb941804d73866e 0x327a6bbc3371aeb 0x235264fc6c50dfe 0x8746344d7987aa) (w 0xdc41884c698c06 0x9345834d7b85b6 0xd7c4504b0784a2 0x18fc6898d590e0e))))))) (q (q (q (q (q (q (w 0x3566310844110ae 0x28d26bec3371455 0x36064398d7f85ce 0x9126c1c8571ab2) (w 0x2c1c04e89cd1376 0x11c434185fd0496 0x22824e6c2c908ee 0x27441b58cdb0766)) (q (w 0x274445824503f2 0x17f41258b070456 0xb2423b84710d06 0x92c4e688731ace) (w 0x11c423b8d830d06 0x110431f8d130592 0x2b3c43941f990ae 0x22824e6c1ff1ab2))) (q (q (w 0x7fc4e68d6b09b6 0x334447a862114b2 0x344c0fc863b11e6 0x7e642b84410c7e) (w 0x14e450d8c430ac5 0x83c11087a289b7 0x1f9c233837a841f 0x131626285cc939b)) (q (w 0xbec0ff8ad910e5 0x2c1e1ea8a9d1336 0x1c5a621c21515b1 0x27345e185cd045e) (w 0x157c0bb80ab081a 0x280c5758d350ac6 0xbec349899b0192 0x310c43983d905f2)))) (q (q (q (w 0x1ecc312862310ae 0x228445987e708ce 0x1e8a17cc6bb0afa 0x260c56c89bb0436) (w 0x82414549cd8682 0x26c04987a3116a 0x136c4754cd18fd6 0xb6c445833b19ae)) (q (w 0x136e35d847308ea 0x157c0bb80ab0e65 0x280c5758d350ac6 0x119c3d986250c46) (w 0x80438b86bb0fce 0x1f9c06284db05fa 0x85c69c44db9166 0xcc426d8cd10fcf))) (q (q (w 0x21cc1ec885706c6 0x10e458382f9139a 0x15f445084410886 0x1c3447e88ef11f2) (w 0x235434087070e1e 0x181c16988f311ea 0x11dc45086030bfa 0xbe62f581f908e2)) (q (w 0x136e42b82151ad5 0xbe2445c1b70e75 0xce418044db89b6 0x235616486809143) (w 0x35b247acb730bd1 0x206226dc2f909b6 0x273617281b51142 0x23ac66b820f159d))))) (q (q (q (q (w 0x11d44e685630a72 0x327a107c8ef08e6 0x83c47e49cd8d5e 0x22d2107c8f9139a) (w 0x19e436e48b580ea 0xa2c45a8292960f 0x335c1ae83310592 0x24c22184750872)) (q (w 0x1fac23984410136 0xf6c392409383f2 0x12d45f588f30202 0x239c3518bd3096e) (w 0x3dc627899701a6 0x1a2436086c30992 0x554606836b1436 0x22cc23380750f46))) (q (q (w 0x9cc14985390d96 0xcc2233c1f90516 0x10e4233872586ba 0x23ac58384410886) (w 0x1b2c18481f90126 0x23bc4e688fd05da 0x113c3a88b9e8127 0x239c55e8aa90202)) (q (w 0x157c0ff84c90a4a 0x1a241d286ea88cf 0x6bc0d2833108ce 0x110421c8563036e) (w 0x23bc47585390886 0xccc128832c88cf 0x158c0da846684a3 0x23f418488eb0a72)))) (q (q (q (w 0x119e04988ef139a 0x84611282110f45 0x1c923a8c0e91549 0x10e42ec88e70a4a) (w 0x12d2392c4410886 0x135424a84e91af2 0x31e408888e709ba 0x84447987251032)) (q (w 0x7fc2338cd70d6a 0x11d410788730126 0x1e8a049c8f908e6 0xe846068b1f0fce) (w 0x27404d86790dfe 0x215c04983a303f2 0x136c47c835d0662 0x10e4220844305f2))) (q (q (w 0x7e4238847711aa 0x136c47c86cb10ae 0x1b72049c8571b02 0x7e4385809b8d96) (w 0x24e26d88f90126 0x215a04ec16d06b1 0x11c423b867f0592 0x2282049c09303f2)) (q (w 0x424197416d85ca 0xb9419c830283f3 0x84607b84cc841f 0x260217cc58103d9) (w 0x12a41e544398a72 0x110e0b284b68883 0xec2233c5391499 0x339c19444718396)))))) (q (q (q (q (q (w 0x5942b144738656 0x11de1fd84c688eb 0x81226dc06904b5 0x2892392c0050eb2) (w 0x1c8c3c547598396 0x1fae3b983668f47 0x2a4a40cc0ef096d 0x2a5242bc6b505da)) (q (w 0xbb4197487387aa 0x143c29083309143 0x14445e748b38a4a 0x22d648388450a46) (w 0x20b246ac7470209 0x239e44a888d0a4a 0x248c431858f1a21 0x18ec43148eb8da6))) (q (q (w 0x143c45a48ef9792 0x3dc39748f38892 0x163c3698d1091f3 0x14442918b7911fb) (w 0x265e1b1882f109a 0x273605d80c104c5 0x149445982771051 0x2b5e56b89269527)) (q (w 0x3224422835f105d 0x2dce503884c960f 0x22525cfca4f09ad 0xd7c4554a7394e6) (w 0x24c0e04bd39246 0x27e049809e8383 0x28424e5c0931395 0x24c5004a118126)))) (q (q (q (w 0x25be049896e9403 0x26fa4a3c093128d 0x24c56f49bf8126 0x271604989c495bf) (w 0x2a6250bc093142d 0x24c5054a998126 0x175604985d49417 0x1992436c09310d9)) (q (w 0x24c50746658126 0x24ee049893a941f 0x2f21cfc093073d 0x24c58d40bd8126) (w 0x5e04980169637 0x2d8a15dc0930575 0x24c5b44b638126 0x2ade0498ab696d3))) (q (q (w 0x2d823bdc0930ef5 0x24c5af4b618126 0x56049801496bf 0xb02006c0930019) (w 0x24c60f42c18126 0x318e0498c62983f 0x2b72637c09318dd 0x24c62f4add8126)) (q (w 0x2c660498b1898bf 0x63a64dc0931935 0x24c640418f8126 0x274e04989d29903) (w 0x32a2538c09314e1 0x24c1514c9f8126 0x32a60498d508547 0x2332668c09319e5))))) (q (q (q (q (w 0x24c14348cd8126 0x288e0498a22850f 0x2c5259ec0931679 0x24c6304b158126) (w 0x314662884d28127 0x12f635184bd0b6d 0x1a8e2528d1509b1 0xca2630c52116f1)) (q (w 0x4c266dc22b06d6 0x147c4234ce782fe 0x18b45e54cf39236 0x344600b87a49797) (w 0x285268ac04d084d 0x197462e4a1585da 0xfb432385b89a73 0x5c00687c29aa3))) (q (q (w 0x5c1e34d59802a 0xfbc1f6844b002a 0x35ae240855e9acf 0x5400680170031) (w 0x5400b87c49adb 0x13942bc4d79801a 0x541e489729b03 0x145426f8cd1001a)) (q (w 0x32361788c8c99a3 0x22d26c1c23d013d 0xcca6c2c4b11166 0x35b26c3c39705da) (w 0x32f46464d898a42 0x362e35282410bca 0x33a26c6c6310b6d 0x63e19d818f0092)))) (q (q (q (w 0x363e163864912a5 0x36462898527171d 0x364e451835f120d 0x3172468c8d11059) (w 0x19742f14b3f967e 0x33426cbc5fd1b2b 0x221c2f04cd18a12 0x17f459f45e18bd2)) (q (w 0x149442345e98cba 0x203a443c8af06ba 0xfe46554a099412 0x16c0a34b3f8456) (w 0x362c05e81409957 0xcfc1208329065e 0x7240a54d9980b6 0x3676031809e9b37))) (q (q (w 0x359a031c0631b35 0x8e44ff4d9f96b6 0x32fc1cf8a0a93ff 0x90e12185e49b43) (w 0x24c22ebc1c90bad 0x346404da38582 0x5400b87ba9903 0x72404f4da5801a)) (q (w 0x43c030809e9b4f 0x204a6d4c1450296 0x8644fc4dab802a 0x24e62fe893893f3) (w 0xc625f80311981 0x36b60ea81c3013d 0x36be1f782250b6d 0x30326d8c45d0a51)))))))) (q (q (q (q (q (q (q (w 0x155404f4db38da2 0x36d62478b168aab 0xca26dbc3ef097d 0xcba6dcc33f0482) (w 0x9046cc8c1d191a 0x7240a14d99867e 0x2ec33f4dbb80ae 0x36fe293800c9b7b)) (q (w 0x36aa324c6491af1 0x14846d5c00d002e 0x15562aa86f69b83 0x14e20d8a4b00a5) (w 0x27a6e1c15501a5 0x1be434f82ad14d6 0x1c1469c85e9127e 0x139c2a6865d0bfa))) (q (q (w 0x29ae10087168bd3 0x371601780370851 0x34a121c5910485 0xbc42568117173e) (w 0x34c5278cd6973f 0x2712527c4ad022e 0x149c1f84dc78392 0x4dc6e34dc98072)) (q (w 0x34d40b786e69b8f 0x243421c88409b97 0x333409c8da29b9b 0x1794352832f1b9f) (w 0xcfc12086b30bfa 0xfcc01b8a969ba3 0x158a4fec9fd0c6e 0x19dc54e4dd3834a)))) (q (q (q (w 0x281c4244dd587aa 0x323e3598c8e9baf 0x1b0c1ff844f180d 0x333c554855f0d82) (w 0x1fc2603c5391436 0x376601f80431606 0x376e1e08ccf1179 0x30c25c4c46b1711)) (q (w 0x1e243b14ddd8a72 0x3360a780cc8f13 0x373a669c1ad19a5 0x1acc17688a1197e) (w 0x17826e7c33f0482 0xdac325832b0d4a 0x9043598a1b0dce 0x2b0c4504ddf8a72))) (q (q (w 0x1f7a561cddf0d12 0x32fc59e81091686 0x212457782ed1142 0x2bbe19f82410d66) (w 0x14e412086b31585 0x119c4834ac3914a 0xac42f04de19222 0x378e1ae88288bc3)) (q (w 0x19146f2ca170525 0x1f041ae87de9bcf 0x37ae3a38b969bd3 0x27a6f6c63d16f5) (w 0x14c600781550a62 0xd4a6cec0451b39 0xa9e1c98329054e 0x153c25b87490201))))) (q (q (q (q (w 0x37c61ae883c9bdf 0x10c2664df390ee 0xfec41a4df5807e 0x36fa6fcc8431bef) (w 0x6f40b84dbf8a26 0x2fd42e086929bf7 0x22f429c84c69bfb 0x158a6ffc3c10786)) (q (w 0x6e2700caeb074a 0x157c0bc8e038156 0x3792702cd350ac6 0x144c6b64e078c76) (w 0x3772705c62d1c13 0x110c7024e0d87f6 0x287404f44438ac6 0x371c156814100c2))) (q (q (w 0xcfc65f832d065e 0x383e17681110d6a 0x1841e58ccb013d 0x8e4156814100b6) (w 0xcb41978dc7149e 0x44435a833f197e 0x12c470784f2855b 0x160c3288bd69997)) (q (w 0xe42e685cf043e 0x12d41e7840d07aa 0x14f423d84dd092a 0x158c2b385330a6e) (w 0xd7442145838be2 0x20d2707c87d1b8f 0x383c2c1886f06ba 0x6744e280a10162)))) (q (q (q (w 0x332c6f4805b0282 0x8ac6e78407149e 0x44435a832f0472 0x160e19f84b109e6) (w 0x1ba465b864d1709 0x160e17685829997 0x12543448bcd09b9 0x38460ce8562979b)) (q (w 0x360e53b8d830651 0x1c008897d0f89 0x384e509809f001e 0xcfc0ce81c9037a) (w 0x19c0a0858309d2 0x50270ac33f0b06 0x19446f74e178392 0x1f2c41b84c90dda))) (q (q (w 0x25f40d281b7035e 0x37ca6f7c4970a72 0x37bc1d28e1992fa 0x49470a8df31c1e) (w 0x160c2748dcf0612 0x99401987c49bdf 0x181c1608b5703de 0x386e5268e1580ce)) (q (w 0x386c70eccdf013d 0x385404f4e1f867e 0x387c29c833f19be 0x243e233890e9c3f) (w 0x55c13d85271af1 0x27c13dc35506a6 0x2a6270dce1b149a 0x14e419f827b1c2a)))))) (q (q (q (q (q (w 0xc9434a869b1c36 0x13a407b81371c3e 0x37bc0238109021a 0x37ca54cc33f0b06) (w 0x160c2748a9908ce 0x27a2c1cdef01ee 0x215c1ca8cbf146e 0x1ad419f82ed1426)) (q (w 0x293a51bce110222 0x28dc2794a4f85e2 0xd8443f4a378962 0x37be583882b1533) (w 0x14cc26e86a7055a 0x13cc35a8111146e 0x160c2588dcf080e 0x38561af87de946f))) (q (q (w 0x386e00380111002 0x5046d3c1bd1b4d 0xcfc710ca131c3f 0x386e70d80671c47) (w 0xcfc70d800f1c41 0xd7c4224e1b80ce 0xd7454c4e219056 0x2442713ce211c4b)) (q (w 0x38ae43b8e2986be 0x14e470d80f71499 0x28dc2748e271c56 0xbb415645838b06) (w 0x385e0308e16946f 0x333a70dc3fb0835 0x14942794e2787f6 0x38b66e78407146e)))) (q (q (q (w 0x21d4717c35d1075 0x1f12719c4e31c63 0xe544e487a51c4e 0x11402d8061013e) (w 0x502713c33f1426 0xcfc7138e359c22 0x38de4c087c09c4f 0x272471b805b1c69)) (q (w 0x389e19f8e2706d6 0x20f271ac9811055 0x38de0ce835d12fa 0x38d47138e398ef6) (w 0x160c7168e3309e6 0x24142928dc69c4f 0x160c6e78e2710fa 0x14e47198df29c4f))) (q (q (w 0x389e2c18e271c5a 0x284c50e8e171331 0x13bc43a8e2f067e 0x37e2713c5831c4e) (w 0x37c42668e2d86ba 0x14e46f94df19c6a 0x13cc2928df11c5f 0x282c0198b569c77)) (q (w 0x98c0f783270f9a 0xdac30382c104ca 0x132434486eb05da 0x38ec27788ff0a72) (w 0x42408681370272 0x389c07b80470222 0x2d5e2c1833f1b9e 0x360a51bca371c65))))) (q (q (q (q (w 0x389e19f8e17143a 0xe5404f8aeb1001 0x385c5098e2706d6 0x2c1c71a4e33867e) (w 0x38f61af89229c77 0x38aa719ce331c75 0x28dc7198e3b8a72 0x2d5c2c18dcf080e)) (q (w 0x38ce6c98874946f 0xd7c4704e3f89de 0x38a426683fb1c83 0x314c43b4e2997a6) (w 0x38ec714887d10de 0x28dc07b81111c53 0x160c6e78b571c7e 0x389c1ca809e8b07))) (q (q (w 0x28de19f8e171426 0x215c1ca8e17013d 0x1ad41768cbf1426 0x20644174b57867e) (w 0x1ad45e68b571033 0x2d5e6e784e9080e 0x387a5e6c1bd013d 0xdac42b4e1f80b6)) (q (w 0x18dc33f4b5796ae 0x27c2eb89bd091e 0x181c70f8a1d0582 0x2bac32588ad1426) (w 0x19c3ee833f0dda 0x160c3ee8a368baf 0x138c5ab88a2937b 0x38ee58788a496af)))) (q (q (q (w 0x1a343758cdb0b99 0xfec66dc4c70d12 0x228c277889d0be2 0x20bc5ab88a51c76) (w 0x373c455833f137a 0x22924dec58310d2 0x314c44e4b57949a 0x22945ab88a309de)) (q (w 0x22ac4de80f70222 0x20624dec5831b9e 0x13743538495055a 0x138c27488a3080e) (w 0x14e445286b50222 0x160c43489bd0a66 0xb9415645839b9e 0x160e0b68582855b))) (q (q (w 0xc1c105821b0f89 0x82c10d87cc9033 0xd7441f49bd860e 0x2d5c3fb8a3696af) (w 0x2f3670b8bcc9c77 0xd7c41f85251231 0x229c43c84f306ba 0x30c2118cba9c7f)) (q (w 0x284403782c70032 0x246442e86cb16c6 0x229c3fb833f06be 0x4dc09c8e3f16ae) (w 0x21e471d81110212 0x108e0b68583114e 0x389c1ca8cbf013d 0xcfc70b82ed1426))))))) (q (q (q (q (q (q (w 0x389e11e825a8b07 0x21dc4378e0d10e9 0x38ee29c8e009c1b 0x211c35a81110b05) (w 0xc0a2c1c88106ba 0x26042998cd71962 0x160c17282ad108e 0x246c19f84e9080e)) (q (w 0x160e4028e22855b 0xc846e2848f1415 0xb0413182650646 0xc860868067067e) (w 0x2192505c8050c0e 0x42450587b116c6 0x98a505c0670b06 0x20146e2c6070582))) (q (q (w 0x82450b825a9c47 0x282c1938e229c7f 0x19c19f8583021a 0x12c41ae84f3108e) (w 0x22bc6e782ad0812 0x31c26545838846 0x201451b4a0b893e 0x390e1ae88469c47)) (q (w 0x85c4324e239c46 0x2014160825a9c8b 0x1ec471f88649c8f 0x17341158e471c8a) (w 0x43409c84cb0d1a 0x201419f80f70212 0x13bc47183fb0be2 0x160c71189251212)))) (q (q (q (w 0x22bc6e782ad1226 0x5b444041398846 0x4e62118139055b 0x51c0a280b71389) (w 0x1f12211c6b50222 0x160e5088ca900ae 0x51415380b7013d 0x3232153c2ed028e)) (q (w 0x1804212405d80ba 0x1742034c8d87ce 0x44456e8423028e 0x54c6fd405d8d6a) (w 0x28442c18d9a9b9f 0x12ba2c1c2ed0846 0xb9421144af8a0e 0x143c63043398672))) (q (q (w 0x2b760888adc8a0f 0x3772108c21119b5 0x2eda630c83b1bf2 0x9940a4821f0212) (w 0xb0403081c903de 0x1b2c65f8a41013e 0x180c19f82ed19be 0x16c1f94cdb8272)) (q (w 0x180c5028c650b3a 0xfec1084dfb8432 0x391629c8e238be2 0x336c486891d11ba) (w 0xcfc09c840715ba 0x391e084814699b7 0x392602380491141 0x27a725c33f00b9))))) (q (q (q (q (w 0x337c3658a4100c6 0x4e466d8e4d85da 0x318266dc33f1c92 0x37cc7078e0d06ba) (w 0xdac7168cce98c3 0x14e46f880f7065a 0x38d26f8c33f05da 0x37cc6f88e0d8a72)) (q (w 0xcfc09c840715ba 0x393e1ae887a9c5b 0x4e402e4e519082 0x2fc4e2405d867e) (w 0x27545fe81090292 0x27fc216842b07d6 0x3944033833f0c0a 0x336c716805d0812))) (q (q (w 0x336e19f8e490272 0x290404f80611b35 0xcfc1768cdf0d96 0xfec29c82109b37) (w 0x21f443788770bda 0x4e47248d9a9c5b 0x37c46f94d9b867e 0x101c56e8e2d1b36)) (q (w 0x366e66d833f0272 0x38726f8c33f1c99 0x37c2716c06318e2 0x366c19f8e490272) (w 0x15f42f685cc9be3 0x336c56e83f91c1e 0x44409c88a10456 0x52266dc33f1be2)))) (q (q (q (w 0x293407b8e379c6e 0x38d429c835d1076 0x275271acdf30a72 0xb041908e4d83de) (w 0x38dc71c810d0c0e 0x39242048067067e 0x19c6f88cdb1c6a 0xc8609c833f1b36)) (q (w 0x159423c86070859 0x21dc4158539035e 0x37c466d84090642 0xc8609c8d9b00ce) (w 0x293426683fb11ad 0x1a6c5208e1299b7 0x7240ce86b50d2a 0x366e19f81390292))) (q (q (w 0x3dc13d853919b5 0x290404f8a130726 0x1ad434a869b067e 0x16ba13dc061008a) (w 0x160a579caf307e6 0x391c6cd885b008e 0x1a5436b813904f6 0x366a2c1c6b5067e)) (q (w 0x14e466d80f704f6 0x1140a3427b8b06 0x3dc50e82a70b07 0x4e413d8905121e) (w 0x9ee35a833f0d2a 0x290402383271b89 0x1a5434d833f1b36 0xc84292827b00ce)))))) (q (q (q (q (q (w 0x5240ce8e1884f7 0x27fc1f58de90212 0x318403386050856 0x102419f81391b9a) (w 0xa9e13d83210d6a 0x842487c6b51be5 0xd7441a8df90be2 0x371c19f890f0a72)) (q (w 0x28747068876943b 0x18142154a1d8d6a 0x19c7288cdb87ce 0x102409c82a7143a) (w 0xa9e13d83210d6a 0x293250ec06719b5 0x14e409c8e191866 0xcfc63080671be6))) (q (q (w 0x38c419086b504f6 0x243c1904c3384f6 0x38440a4490f84f6 0x3932630c067067e) (w 0x366e30382c114c2 0x31840238109021a 0xfec1ae883500ce 0x14e419f85ed0422)) (q (w 0x243c70684091b8e 0xc8435a81391866 0x366a108c2a704f6 0x32ac1e4427b80ce) (w 0x44456e8aab13b6 0xa9e12086b3067e 0x2cf466680611b45 0x904359833f05da)))) (q (q (q (w 0x84419f86b31c92 0xc862c885e08423 0x1acc2fc8b6f13d9 0x1a246ef45e18482) (w 0x51a487c5390992 0x149445149db867e 0x19c4ed80f7149a 0x360c1b585d695bb)) (q (w 0x19c0a481c9037a 0xcfc29c8e23113a 0x388c56e889c8baf 0x276a56ec33f0a72) (w 0x43413d4c3380ce 0x2c3c4518c330212 0x14e4711889d0fba 0x229456e882f067e))) (q (q (w 0x4e4455805d0812 0xa9c5614add90d2 0x4e41088add1587 0xd7c6f04211867e) (w 0x390403389db01ee 0x14e419f8bd31c46 0x19c7164add9c56 0x2b7443e8e2310de)) (q (w 0x2b7619f8e2b0a72 0x27143538bfd097d 0x51c0a28e1700b6 0x72470e49c5867e) (w 0x2714086833f0296 0x2ff40308e1c97fb 0x392456e89c5021a 0x84402e833f0272))))) (q (q (q (q (w 0xcfc09c8146938b 0x14e45268d9295bb 0x2ff4526887497fb 0x38ac29c8add01ee) (w 0x51256ec21100ba 0x3dc509809f037a 0x11403080671c52 0x17419f813915ba)) (q (w 0x5ac4f2405d8422 0xcfc0a3814b064a 0xf1c1068bfe82d7 0x359c51b8109064e) (w 0x11402d80671982 0x17425f851102d6 0x37bc09c89c50d32 0xd7c428405d8422))) (q (q (w 0x32ac17887df02d7 0x1acc19f8c8f065e 0x3dc48743278482 0xa9c19f8e2b064e) (w 0x176108813900ba 0x14e435d84970885 0xc9c13d88a2864f 0x388c084810d113a)) (q (w 0x102445285390bae 0xcfc09c81251c96 0x22ac3ee87db113e 0x2b0c4568869160e) (w 0xcfc09c821100ba 0x24546fd885c80bb 0x276c026841b07aa 0x17c41fd84cb01ee)))) (q (q (q (w 0x240424b833f11b6 0x2842108c13900ba 0x1fdc42e86cb00c6 0x242c48b833f0422) (w 0x149409c8e4b00ba 0x20fc1ae88a68423 0x84602e88790422 0x84448c835f114d)) (q (w 0x62108c05d10f2 0x1acc647832f05e2 0x27c1908a8c84f7 0x9ec084810d0032) (w 0x1fdc19f805b00c2 0x31ba13dc2410d66 0x844153827b0fee 0x388a02ec13900ba))) (q (q (w 0x172108c539067e 0xf1c25f405d82da 0x33f4023820b198a 0x330213dc1470606) (w 0xc0c105821d0882 0xc0e033805b008a 0xcfc1818e4704f5 0x8945e8427b85ca)) (q (w 0x11e421388e28607 0x132c2b383f9081a 0x51c0a580f7033a 0xcfc24b8aa9079e) (w 0x4e448d8e4b1226 0xa542a7432180ba 0x4040a28749179a 0x14ec07b847f096e)))))))))) (q (q (q (q (q (w 0xfec2638b03083a 0x13403388e30be2 0x392c48984970642 0x4e41848125124a) (w 0xcfc40288fb1006 0x22bc48d835d108e 0x2014637410180ba 0xc86080813900ba)) (q (w 0x307449083d51551 0xc8403388e3080a 0x1acc12082a71226 0xab402e81390202) (w 0x33fc490410180ba 0x1740808908854f 0x22044438ad68203 0x17409c810104f6))) (q (q (w 0x330401b84be80bb 0x4e62568dc28203 0x34a13dc5c70dd9 0xab60aa8c0d0d3e) (w 0xc8634986e30b95 0xc9e42f83d510a5 0x126c18980c7096d 0x11065ed871717f6)) (q (w 0x5c401c85031b61 0x11bc5bb444380ea 0x292437686c117b2 0x1d46e445d797ee) (w 0x37742358c06910f 0x3ca487c4c11bb6 0x1e44013849b0e7e 0x191404d49c5896a)))) (q (q (q (w 0x1d1c000810293b7 0x2fac39987210882 0x113c25a400199aa 0x1c743a080f2946f) (w 0x2b0e0c583a08e83 0x4e256ec2f50271 0x157a09cc2f50216 0xfd25bbc5631c06)) (q (w 0x10418b4bd1806a 0x2c143744bfd807e 0x6960d2888a97ff 0x3372445c50f1b11) (w 0x10dc3144c078d36 0x29644cd83db086f 0x14cc32588f48c53 0x8ac3458a490dd2))) (q (q (w 0x23d635883170626 0x23d260ec2210609 0x23d62018b3701ee 0xb643538afd0625) (w 0x16a43058b8a966f 0xb841718b2b0dd2 0x10aa595c68b0d1e 0x1e5a619c9b7006e)) (q (w 0x158c25a844f034a 0x1b0c188829d0abe 0x292437686890d82 0x2cda630c3710dd6) (w 0x1b846a44b378d36 0x193431446e18d82 0xf541ed86e10dd2 0x15f42f685371336))))) (q (q (w 0x1bb42378c608c53 0x1da2370c37117fa 0x30041884c61815a 0x3184600c2970532) (w 0x2a040064c8f8a7a 0x144c2938075044a 0x55467d80149957 0x18b45c04ccd85ea)) (q (w 0x1e428980149703 0x9dc1378ac302e2 0xbd40aa8c0d06b2 0x2cfc3764cdd8d96) (w 0x22da59fc9d11bba 0x353c36e85130c5a 0x6460c8815e9a93 0x5bec0dd16f9)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8861312724071101965259757853594961774870429622278),(2,14942159955973048942596),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(24,8412688192243150422153),(41,79792941346134117385961476),(42,1188989885118226436),(46,1144037463540818073),(49,7969898764533234868369),(52,900803498022609028),(53,193141617416327572405648146436),(69,14942214005766452543494),(73,139103925723293),(77,17181941996),(78,1125997774787289229),(79,95668115996806),(83,35738288791561),(94,105015240040582),(102,5719862362221666539633259202117651),(128,8412688192243150422181),(129,10256777031044749778962),(130,10256777044239291965458),(131,117108659921043),(141,819742003801809042),(142,963857191877664914),(143,68725181513781),(144,963870386419859607),(145,117659959255191),(156,118208037331091),(181,9297888676562455765045),(182,12282405017),(183,33551602663466231138893870),(188,69827175915551),(199,135252883726493),(200,981889732597473426),(210,123616244075262640916799494),(220,1582186419313723367543556622385158),(224,1013405584475791494),(247,1044936280432205960),(252,74355727132375418844422291),(263,100617461989529),(264,55314001523069623900758089),(273,125906229543085),(281,1324114368627269666),(282,1324114369164197927),(289,9076843046385531412643),(290,1035927981531652258),(296,9076847527444163739798),(317,4685936917165657014311),(323,11611168925),(337,117109599527069),(338,77380624464303882124443856),(339,76775201828336747751743524),(342,855781796272586899),(349,7121240444705097097350),(352,11879563398),(357,8707732492637753811089),(380,3726467505962992566307),(385,8449491586404232265861),(400,314468205850267247214774861862),(403,1026930677746671685),(404,855785096552431766),(408,1053962173263609884),(412,972895729294418073),(424,12752076954),(427,140750441865392),(445,193137991266166129909121024006),(462,1148519072331612335),(463,1148522920622030982),(478,3286111874179291240596150509764612),(483,887298196832829572),(484,109412279795844),(485,950348591616016516),(486,1022406185653944452),(491,46734143291397),(492,3837377684774920298501),(495,11953868503918762827780),(496,11953940561512800755716),(504,1026937276964864197),(505,954875284611965060),(506,1026932878649892996),(507,1026937276964839556),(510,179226167279687),(511,179227241021511),(512,179227241136199),(514,14362935495),(515,15436677319),(516,15436792007),(529,7969961814929763090585),(539,37480722275692616857780290),(540,572010484829003805),(541,923326993851793540),(544,118780098002883262787141636),(545,5111721881337272548901022252204165),(546,986377388634980484),(547,1058434982672908420),(549,128657491853447),(556,1153052362061488304),(563,572010484829167638),(568,7121298997547969519769),(569,57430765657770610398552216),(570,53332622417941),(571,463922444504809545),(576,1513254010118275088),(585,1008921229187940496),(593,14647120165776485146642),(599,963886882651070610),(601,3837377677628765667349),(604,486444290798067732),(606,1062975420436734116),(610,31435871780660140518457367),(618,999917878962077846),(621,495231632795855984555747049604),(643,1139539362880946240),(662,138553499222172),(664,6420246148357993767059),(673,12913153249393756520478),(674,12913288357932669026334),(675,12913288357382577635358),(679,14794640053176776130566),(682,5192928283521803664847668568522886),(683,1008928926708973726),(684,1144037465621479582),(696,7121298996998213730457),(705,972878684850667655),(707,15053020601789300105250),(714,1053968771944571042),(716,77379812726489948396003504),(718,1044961020786090148),(720,8560262142083443769353),(729,9076798002144061104275),(745,128106528039079),(746,9371815289185559879774),(747,30242513022694680040039954786113798160),(748,46732801245209),(752,8523427186984063484040),(753,1071984270166769830),(755,120407932846212),(756,77078097838972098397282438),(776,549500184615862322),(787,32947139744651717431099458),(788,172884047519109688019438399944485113413668),(789,129208187396260),(804,76473302901278407562469462),(807,572024230066503727),(809,1648378493627318318),(810,1648386740300103726),(818,1148541612990931078),(820,1144045712696983726),(827,3837377677627759034389),(829,972894631594893445),(849,4990037328446152376214733440073880),(880,38386973864499874596659255),(892,1153061708313116862),(893,7674638256168789745804),(905,170159296342070071981092670829848590073860),(906,14352044320389790793794),(907,14499438098204019703812),(908,14647012050793696116740),(909,12949965645805820968966),(910,14794586003383372529668),(911,14794766178158820032578),(912,14610172612439680614406),(913,15089733908562725355524),(914,19949194651676926294409220),(917,3252489),(918,3350793),(919,1107991623554752662),(920,14351918195407746891782),(921,14462598659850004201478),(922,14757800630218742456338),(923,140203706269879),(924,15052948535398095282194),(925,15089787958356128956422),(926,3219733),(927,3252501),(928,1338767789881998520019520950681604),(929,3350805),(931,3252503),(933,3350807),(934,3219739),(936,3579051192005664382998),(939,3252517),(940,869299193298264217),(941,3350821),(943,3252519),(944,3285287),(946,3219755),(948,2877912777171212042246),(950,3219773),(953,3350845),(957,959367336682528915),(959,3219781),(960,3252549),(962,3252551),(963,3285319),(964,2679079),(966,74356870862036485904154771),(967,954846687443263509),(968,14610298737421724516418),(969,141304223744096),(970,3187039),(971,15053020595190753755202),(975,14499618272979467206722),(976,89070240825423),(977,12064467880474358890500),(978,900808995714924616),(982,94568872820868),(983,6494033130150792765585),(984,1144003375592931454),(985,8523849836),(986,14698397874),(987,386269332112014665571836854288),(988,13221142610),(989,1026909785281298532),(992,729668911339962396),(993,1035916984536039526),(994,963859390498111574),(998,954852191243370580),(1007,810737003167514676),(1009,126456052408487),(1011,1062946280693801093),(1013,224858449903644),(1015,864780198695960640),(1033,729666712316706840),(1036,963871487474942038),(1049,819744202422255670),(1052,139100973080730),(1064,1134996176338190460),(1067,118210252169369),(1078,1148524018590261382),(1081,3726625153942532038681),(1091,5132014194462234667081744681861253),(1093,1139539363619315808),(1101,8043699256026075586624),(1104,1107986675685179542),(1112,108312365498509),(1113,139103926132764),(1114,1135035757280002076),(1115,1053962173800874068),(1117,8043735291420164317268),(1119,986377389238960260),(1121,34088551882774),(1123,527418074038609775691406917768),(1124,138003206545613),(1126,7563944286425543966854),(1128,106115086336028),(1130,14647102133782165250066),(1139,819723307539939356),(1141,138554236698726),(1143,130307496837220),(1145,986405424704684060),(1146,571995401502796123194444464183),(1148,1107991623554752535),(1150,15772475565),(1159,38387158345452511361040446),(1172,16577396917),(1173,423386197889835030),(1174,436896996973273119),(1175,391858252256043033),(1176,1040432681274704008),(1177,900819442350571592),(1178,1153061708246114494),(1179,8707723487088370475148),(1180,1153052362330136749),(1181,140200551514246),(1182,8560230599291517042833),(1183,1153052362061652113),(1184,9445602261634255102097),(1185,2150158270771006118228631549427716),(1186,144296506903552030783294527340900364894212),(1187,139103590703329),(1188,30240126828564),(1189,140754468946149),(1190,83017289097266),(1191,9445795941157780619409),(1192,1153027620231094448),(1193,8707655931444088512657),(1194,125906430894258),(1195,1044936279761035409),(1196,1044961022799421613),(1197,8080529683332478509190),(1198,117108324352147),(1199,1153061708850094270),(1200,12148048025),(1201,860281547810644108),(1202,4058752127205888016406),(1203,1126004372393943197),(1204,23576710020813959689478148),(1205,75318694191126),(1206,5839167508),(1207,1013405584475758726),(1208,12349513892),(1209,9076798002144061595846),(1210,1126029112211054765),(1211,9445777926758532939921),(1212,9076798002144061595798),(1213,122604070322286),(1214,69825498636320),(1215,100065961246871),(1216,53332622712861),(1217,12349513875),(1218,9076770979996407218326),(1219,140204713017537),(1220,118761551708229),(1221,118761685950533),(1222,2150158270771006118235229424582662),(1223,1004422574141300882),(1224,1153052362061512897),(1225,1031434827734499481),(1226,1153052362330144961),(1227,8523355134335948161077),(1228,954858789118541908),(1229,56631627382820),(1230,8560302678878136615048),(1231,46730586431493),(1232,101715093749812),(1233,7121222426457894232200),(1234,8449514106052710547592),(1235,1153060609606852781),(1236,1450048),(1237,9408839395470833500310),(1238,8707908161613006905520),(1239,1135037413259428052),(1240,47834460618772),(1241,124809067012292),(1242,8302007716801951219848),(1243,574473094970082794893887996036),(1244,140754468946093),(1245,12349513891),(1246,954864288220201044),(1247,106114751643782),(1248,1044941228704391304),(1249,106115154436246),(1250,1182062011298844235699496008720732231217381397),(1251,3837377677628564643910),(1252,855785096552407190),(1253,106115691053190),(1254,1044950024864448657),(1255,311984466314865308045613858822),(1256,34088551882790),(1257,140754468774052),(1258,574469467638996418572978274436),(1259,139100973056154),(1260,1044936279626678336),(1261,140754468774061),(1262,8560081979953923776648),(1263,1044931332428554376),(1264,8560320698775009566884),(1265,12953493682),(1266,16577446042),(1267,855785096552333462),(1268,8523368657784919367830),(1269,128105184821300),(1270,8560329682331475583112),(1271,9408668240540568117398),(1272,1044936280767832200),(1273,572025879535296567),(1274,1139538264174756013),(1275,139103590695076),(1276,1139538264443338925),(1277,12148121763),(1278,9335092958719265833160),(1279,8560320675683251806344),(1280,9224173766109469737094),(1281,1416263395516071695166875080784786096824303620),(1282,125906430828680),(1283,138550008356917),(1284,1135012669414613016),(1285,47833453600787),(1286,571992890495377430),(1287,1148524020670529670),(1288,9224196290704877682822),(1289,101167352111254),(1290,1148553157259223190),(1291,97318390186118),(1292,968374536742576192),(1293,572024229395619902),(1294,8449581680389965529241),(1295,16845357180),(1296,8301940143016331362440),(1297,783715956098834576),(1298,869299193298288793),(1299,9445881521098324631742),(1300,9408979025751650787518),(1301,12349513901),(1302,9408708773487305965718),(1303,1049449226981654592),(1304,137451235827885),(1305,7674638256168252833925),(1306,12148162733),(1307,46734747770957),(1308,8523395679382683590806),(1309,8707908163813708046537),(1310,8560149538896942063752),(1311,15905824890),(1312,1126000524103245981),(1313,8560320698773063123077),(1314,139104999973037),(1315,1076487866639835272),(1316,69825297104947),(1317,468414498119122961),(1318,51682885672982),(1319,9371954913971772252307),(1320,499958389490360388),(1321,70126220906306276448059542),(1322,140200686010538),(1323,14124386227962115924295612256487645190),(1324,59380540940324),(1325,1153027620230865041),(1326,1153051260939215024),(1327,9445881511203122495678),(1328,8560248627436069265541),(1329,1062978720045277380),(1330,129208187396292),(1331,9076811514592278274246),(1332,9445881521099734106305),(1333,973051398690463094309457543172),(1334,1044961022799683717),(1335,129205368406189),(1336,797232802361991302),(1337,1135012671427887157),(1338,129205368447149),(1339,104465954168967),(1340,137451906982042),(1341,3691397127),(1342,74356870835014338048475289),(1343,1582191373794443236556237485244420),(1344,1139539909952176268),(1345,4612172464368526991381),(1346,83015275585556),(1347,8560320698774203957381),(1348,8707786537483153735837),(1349,752158319288533062),(1350,1107989974287311011),(1351,55617081703874596701413527),(1352,382835108740366361),(1353,139102516502556),(1354,382851052867067929),(1355,129757876101284),(1356,1135006066506367005),(1357,13221142548),(1358,55531042054164),(1359,122602056712224),(1360,3837377677628094578708),(1361,454910296507981853),(1362,436884899660742676),(1363,486445391383535689),(1364,5839167556),(1365,968375087236694163),(1366,125907034874034),(1367,9076838520244976148658),(1368,495453140528439366),(1369,855784546460819582),(1370,53331682893849),(1371,869292046472691846),(1372,463926292795432998),(1373,391847256133091353),(1374,46732801245204),(1375,17114259626),(1376,8255086612),(1377,9371810785588483047585),(1378,70126220906306276448305305),(1379,130307900031154),(1380,382835107532316680),(1381,69218973125745250625945734),(1382,117658147291287),(1383,1482916),(1384,8707921676260649337003),(1385,3837359656632313847816),(1386,30240126844950),(1387,1144052856703139893),(1388,12953493668),(1389,85771571798148),(1390,118208037306515),(1391,140754468626603),(1392,1148545463832297670),(1393,68726725189652),(1394,83018967040070),(1395,8560194574893215695001),(1396,713079154663467799570886598672),(1397,69827377741886),(1398,110513267982481),(1399,1040432131317375028),(1400,96768634413196),(1401,71335183677961896250147016),(1402,131403183644834),(1403,1144045712361414830),(1404,609131789255712062669834403863),(1405,140203236565190),(1406,9076798002144061571095),(1407,138554237518036),(1408,112711754424490),(1409,47834460635158),(1410,8255086660),(1411,138551351279669),(1412,1153061708849963198),(1413,15772459172),(1414,1153027619291398297),(1415,47834460495901),(1416,463918596079820822),(1417,1108005919353659590),(1418,1153027619828244614),(1419,9445881510651823202480),(1420,532372554352735999789439778950),(1421,869299743725060230),(1422,46733808017433),(1423,137451705573539),(1424,9076770979996205891679),(1425,9076653869361651925167),(1426,129757741613220),(1427,869295895434625184),(1428,7674750854956036792460),(1429,172880724408528166098379117708723509035014),(1430,90715413979161),(1431,1062944631225032837),(1432,94568469995573),(1433,14698250387),(1434,65288783381669157729132594),(1435,8191327264456065925175),(1436,5192881226988386567067845855559722),(1437,127558718357677),(1438,74355727132375418844348550),(1439,38552297428847093748070326903423557685),(1440,1058471818326024355),(1441,828757450333233285),(1442,8781690615065086386346),(1443,1112518865702125732),(1444,10293634499191645536262),(1445,423386199232012313),(1446,423386199433338905),(1447,129208120172745),(1448,9408708773487305949344),(1449,120409476751519),(1450,14647012061241271173124),(1451,1008892084880941109),(1452,120408536825988),(1453,9224480051571094864050),(1454,67103352950441143751065734),(1455,117110740328595),(1456,981896881704902803),(1457,100616925110425),(1458,2576128492272047016320048250077190),(1459,25692736069540179337207812),(1460,7010591510958259413150),(1461,5192928283521803088329183917916185),(1462,14966071328),(1463,9076838541684244783250),(1464,1139548708125474840),(1465,138551351410741),(1466,128657491853484),(1467,1967626487858012555523345552179206),(1468,1053962173263904832),(1469,1053962173263806516),(1470,5704687635),(1471,1139541013557887076),(1472,16980484314),(1473,382836206641291283),(1474,2576128492272046993798200480104454),(1475,463926291855884326),(1476,30830265051100522454581254),(1477,2150185509078721673959301611405318),(1478,46734747344921),(1479,1053962173263822902),(1480,1008892082800304153),(1481,83014805782536),(1482,262470492148165809933201719312),(1483,119688341966159519812812806),(1484,1677885447),(1485,9445795942809799860400),(1486,9076653868811560468503),(1487,76775866352538295909933203),(1488,6107602964),(1489,114905475432480),(1490,8187830322),(1491,8523825231),(1492,15504023725),(1493,427877700808679444),(1494,14462679751585358856222),(1495,15952663001186538795149480332208685060),(1496,141304223744064),(1497,141304223498319),(1498,6510207008),(1499,75566940325728392431321220),(1500,46734680629268),(1501,12953510069),(1502,2147688455),(1503,283744370790965268),(1504,106115154485412),(1505,118479416146543790589607942),(1506,9076653869361651925015),(1507,1139548708125704244),(1508,16980484196),(1509,1139541012483932224),(1510,55617007894376454898761862),(1511,1135035763589218428),(1512,1026932878649893005),(1513,1135033562820296757),(1514,1148542164492017842),(1515,564532698138107373520033136656),(1516,12214222855),(1517,696387),(1518,794703),(1519,6107603012),(1520,2048768509300306193827614299308036),(1521,1153061708850094302),(1522,3837386685926659637270),(1523,33551602663466231138893873),(1524,549493036313624595),(1525,6509813783),(1526,46733807747091),(1527,828761848782536836),(1528,8449424031860602978450),(1529,486445941139349572),(1530,572024230268117079),(1531,572024229194113079),(1532,8560320693277451428004),(1533,14499438109751106387972),(1534,4161200135),(1535,572017631520391230),(1536,571991241227903023),(1537,8560302678878136598664),(1538,609131789255712046171119886356),(1539,999917878962077875),(1540,38387305919409498479984711),(1541,128654404575399),(1542,137451705442451),(1543,76171550863537540275667068),(1544,454892702778163205),(1545,2109625640120602663034315274764292),(1546,1062977070777868452),(1547,959382182841319577),(1548,15369511093),(1549,65289927305007552445276183),(1550,99517749108869),(1551,140754468798693),(1552,436865108451442708),(1553,140754468831467),(1554,4058752127208774099017),(1555,69826371108955),(1556,9224480051571229081778),(1557,4058752127208035762198),(1558,828753601907531785),(1559,572008833883758630),(1560,51682885673030),(1561,574473094970082794893888233608),(1562,8389492835),(1563,752161617890566214),(1564,53332622417945),(1565,46734747541529),(1566,47834460495897),(1567,21103644591356310488466182758950109190),(1568,563009334029361220),(1569,12953493677),(1570,135804183290052),(1571,1031449121452834983),(1572,118780098020886115820675078),(1573,3800421139085892444185),(1574,47833453846550),(1575,53332622712857),(1576,4990007617582793537179848369430674),(1577,463922444504735766),(1578,8560226109437932765329),(1579,1153052360450842800),(1580,53332622319625),(1581,1153061709118496927),(1582,1148555359906701527),(1583,1153027619761135750),(1584,2988723847653004394502),(1585,869290396399935622),(1586,112711553024157),(1587,1108014716520554662),(1588,125907034874022),(1589,982954919004746136508650536964),(1590,468430992672432175),(1591,8523368640188907585670),(1592,972878685253345416),(1593,1040432131048939656),(1594,7969817686545936883848),(1595,53331682893845),(1596,968391031162069145),(1597,828759099466383399),(1598,4460688068078809726915169061851819083729092626),(1599,69825498669088),(1600,631420150498008126055739801686),(1601,1148557008569901229),(1602,76168968148188647481917488),(1603,16845996156),(1604,138551350435869),(1605,1044936279761125521),(1606,8449581680390435315910),(1607,2576106208746360447316874676805638),(1608,328791912003870725),(1609,74357719596934553291792550),(1610,1031438677367636101),(1611,8560194574893215678609),(1612,8560194574893215678617),(1613,74356059178275094559613072),(1614,1144045712898310318),(1615,58337681387912967446831238),(1616,7084364974254185283648),(1617,1148555360443310255),(1618,1153027619828457648),(1619,340318592603035270998969445366409158860933),(1620,95118695833724),(1621,1139536611417235589),(1622,1067478470241067140),(1623,631424986976067842369496899746),(1624,1144013822228578430),(1625,8560320675682781823109),(1626,1031434827935907973),(1627,572024229798092847),(1628,8560118009301302313093),(1629,1044936280230731909),(1630,1044936280432230533),(1631,1107986675685277831),(1632,8412688192243150422148),(1633,117108525678739),(1634,950359038251647110),(1635,959382731456159878),(1636,69827377872990),(1637,172883715212100837664991919292865285586950),(1638,9224353933735339729043),(1639,572010484829044798),(1640,9076852050287862145237),(1641,436900845800628241),(1642,53331213426705),(1643,999917328065290387),(1644,454910296507785241),(1645,8449581680389965529224),(1646,76776124462821445251342483),(1647,135252279746735),(1648,8560190076241860485272),(1649,130857454854279),(1650,74357535088955371766227094),(1651,283744370790965256),(1652,1107991623554752678),(1653,8560194579841554874513),(1654,127008962560183),(1655,1112518865903722660),(1656,1144042962843959422),(1657,1144053402029522972),(1658,3579060193705750372372),(1659,1153060609606901933),(1660,1031443076219551945),(1661,1126029111405682842),(1662,101167217918085),(1663,463926292661215268),(1664,8560302670631463493768),(1665,1112518866104737967),(1666,1112518865701675141),(1667,12148048019),(1668,869282699281612945),(1669,139654957211774),(1670,1031449123533430937),(1671,8707908163813036957892),(1672,70730204146716229030150216),(1673,1135037412856406140),(1674,7969930299079227113481),(1675,74356059205296692592320662),(1676,819754096617070646),(1677,129204965777545),(1678,140754468946155),(1679,1153027619627073696),(1680,564564738509745372868581064837),(1681,12349513861),(1682,1126020316118007965),(1683,120409275383965),(1684,792729753295814796),(1685,9445804952205393264805),(1686,1126029112412356783),(1687,9335183024663962239030),(1688,140750441873568),(1689,13540261456164526620678),(1690,69827176415279),(1691,100067706183734),(1692,1148555359436939479),(1693,1482885),(1694,106115086336052),(1695,140750441922720),(1696,106115624272032),(1697,15771918490),(1698,1507509),(1699,1148553157863170223),(1700,9445872513898197000276),(1701,106114617524378),(1702,5704458259),(1703,140754468946125),(1704,8560320691627646886052),(1705,391847256133115929),(1706,53199119402182096639008866),(1707,572025878663061566),(1708,1053968771273293926),(1709,15503564963),(1710,118780097962339320396300292),(1711,391859901523484697),(1712,1148541615004516551),(1713,954868682507943989),(1714,67624126308390),(1715,1053968221517553861),(1716,30239120105491),(1717,12396648918378820993040),(1718,1053965472738410592),(1719,7084410011900531949695),(1720,90716957892709),(1721,12282405028),(1722,12349530293),(1723,1499317),(1724,1053962173935091798),(1725,571992890495377446),(1726,12282405037),(1727,1482925),(1728,77379554490086765215948960),(1729,7010591510956984156304),(1730,128657155653660),(1731,1148553157191975062),(1733,74357498235982576751108272),(1734,9335110973118714773668),(1735,9334975834339407011985),(1736,1139539360800284726),(1737,1135023667215499317),(1738,1148545463832068262),(1739,140203236311206),(1740,609136625549371930726565593222),(1742,905319193217540233),(1743,619044377030187124733630783666),(1744,77078097627279823683657872),(1745,8523224525001167274118),(1746,1053967671761666148),(1747,783714856385847430),(1748,65289927187899670227787910),(1749,1053962173263577112),(1750,869290396399902854),(1751,8707894651364685750405),(1753,140200484511891),(1754,9445881510651353235601),(1755,1031443076219551877),(1756,1040435979809398934),(1757,7969700589106730508421),(1758,8781713156152967176329),(1759,139103925674117),(1760,9335106463470900674584),(1765,314473646127153998485709750338),(1767,87421711753356),(1768,8523373152036885569670),(1769,53332622712863),(1770,468429892288585764),(1771,138550546104385),(1772,14361993223),(1773,963840145755758654),(1774,572010484829167686),(1777,94568469504053),(1778,8707642415697001283718),(1779,76473007478623960367726726),(1781,84327261742431616452657158),(1782,9335119983066211582004),(1785,963869286773473345),(1786,6308945927),(1787,7379400247656378327068),(1790,314473646016451012196487979058),(1791,117656267792451),(1792,572025878663118913),(1794,2576168106353267241484948368195590),(1795,8449387998665067561094),(1796,9335106466768831619168),(1797,9335119977567713730656),(1799,1035926880811532353),(1800,10805321822),(1802,6641557529948280823873),(1803,828748653367836817),(1805,3837386685926861209608),(1807,55617007876359857164566661),(1808,1135006072613380124),(1809,55617339782617703566205001),(1810,138550545227805),(1811,6789226074625692434568),(1813,1135024765921837121),(1815,64684172879880563653861441),(1817,1135023667216285780),(1821,572025878663061569),(1822,1135033556780195893),(1823,55616971023409604486824070),(1825,1144000075715321909),(1826,55617339782617703767531593),(1831,1026919677798391837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x362624b849b0205 0xe8221bc451086d 0x8842234d9b8122 0xc4c60d8aea9b63) (w 0x1efc23e873a9837 0x171c23ec65302de 0x131c3768565053a 0x1b043618311125a)) (q (w 0xdc45fb868b0d12 0x14e45fb4dc38a72 0x371643f88770d76 0x6461a9819106b1) (w 0x2e9646586bb1749 0xa4603a80370521 0xa8e09c82a30fdd 0x226c15186210521))) (q (q (w 0x148c2888b730db6 0xa4625288ad097e 0x1fba151c49d09f5 0x2be446144fb85ea) (w 0x371e1a28d4495f3 0x2f346e4c2b91a51 0x36425e6c137027a 0x20cc10b80751502)) (q (w 0x20b44258ca919ba 0x17444186d706ba 0x36446e388669b23 0x8646774d9180ba) (w 0x37362f98dd499df 0x2dd2000c2310001 0x1ac429385fd18ce 0x1f3c426800110c2)))) (q (q (q (w 0x6260822b10aa 0x14e46ee827b121d 0x3756279885b0816 0x153c11889fd10c1) (w 0x2df466a81030e92 0x2834370853d0a4e 0x21543e7884f1af6 0x214c426835d1052)) (q (w 0x804289800093fb 0x28344fe885f1b9a 0x3754260835d1052 0x214c42683711af6) (w 0xdc46bd8dd509d2 0x66c88125109a 0x1bb459f85c71155 0x28ba4fec53913a2))) (q (q (w 0x274437689fd0b8e 0x442c49fd8a72 0xe9c63085668003 0x8b42a781b7145f) (w 0x40c3a287491aba 0x3c406e8bdd17d6 0xdc45fe82db05fa 0x1d1259fcd7b141a)) (q (w 0x12ec081802b0882 0x2ff417d8b7d17d6 0x28341b88b3f03ca 0x85c12f44419af6) (w 0x221a6eac05b167f 0x1bb26efc05b042e 0x11026f0c46f08da 0x37a62608d91024a))))) (q (q (q (q (w 0x110622085390dc1 0x1102370c5131af1 0x36441b881251bb6 0x162c4fb44419bd2) (w 0x144c2938b791bd3 0x37344544def8432 0xbf4077882f1bde 0x12ec1e78b249be3)) (q (w 0x19146f7882f01de 0x1d245f58102964b 0x3745f64df98e3a 0x2fb64d4829281bb) (w 0x2a9c3f7862100ea 0xddc1198ca919ba 0x37e43b188c3062a 0x80c41780dd000a))) (q (q (w 0x22a41ea8aa30402 0x22746f881ff164a 0x17409284c109d2 0x1f6c44c82db0dae) (w 0x3fc1bb8b76800b 0x2c3c6ee8a4d13fa 0x1427988a50a72 0x494220889f0fb6)) (q (w 0x221a002c0011b22 0x144c45b488780b6 0xe45408ddf07ca 0x16c10b80751956) (w 0x20ec6548cdd0f9a 0x400288a306ba 0x2ffa000c6d700ba 0x153c079829d0052)))) (q (q (q (w 0x40c3a287490e7a 0x153a002cde1018e 0x36243748749053a 0x378400284b70d12) (w 0x31e1a28954800b 0x17cc595495585ce 0x21224fec86f10f6 0x2ffe0008b2b9b8e)) (q (w 0x1bb452485c70621 0xdc429c890f1bba 0xd144c18818921f 0x149c6f48b7a9033) (w 0x1f7a6efc2190a26 0x221c36b8ca919ba 0x377c43d8dcd03fe 0x44378bff00ba))) (q (q (w 0x323c2b3488789d2 0x20ac0d78981074e 0x37845fe8001110e 0x28aa443cd9106e2) (w 0x2ffc4438c8f868a 0x243c6478876910f 0x444384f30816 0x1fba443cbff1b22)) (q (w 0x2ffe4dd89831a46 0x221c691c9a110d2 0x260c4de48878002 0x21d46f4c345137b) (w 0x600088871bf7 0x37e2443c0f11821 0x159a701c88716fa 0x38360db83a7015a)))))) (q (q (q (q (q (w 0xfec2ebc29d0bad 0x24b46ee86ed036e 0x2ff429c8dc3121e 0x2d22709c3711bc2) (w 0x8b66fc8103045a 0x3182529c5ff14a5 0xa646304b49852e 0x374a630c3a70ace)) (q (w 0xf743a04dd38a7a 0x1a4417084b7096a 0xc4400283128e83 0x14e47098c2e800b) (w 0x2d246b24c2f86e2 0xe9c63085670dd2 0xdc46ef882b035e 0x35966e988710fa6))) (q (q (w 0x2d261d38b490acd 0x374c1888005035e 0x3182002c3711c1a 0xb8c3748741035e) (w 0x359443d80050d16 0x21ac3e983711ba6 0x21ac617884910e2 0x364402e81250882)) (q (w 0x30bc1df8aa88883 0xdc46f08bfd000a 0x11066e38440800b 0x37c44558a531139) (w 0x8ac16d81e5045e 0x37bc70188a894a7 0xb6c3ed8899105e 0xac6fc4d65909a)))) (q (q (q (w 0x3bc5be89490976 0x22944268a531aca 0x27443ed8899024a 0x2dda529c8c301ee) (w 0x2c3c07f86ed053a 0x27444618a530a72 0x294e3ed889f024a 0xfc2558c5ed1561)) (q (w 0xfc603a803918ca 0x2de25bbc21700b6 0x2ddc1f28d658a26 0x20bc03a80391502) (w 0x37bc3f7821700b6 0x1b2c58f882f181a 0x184e326861296ef 0x1d9c3ae82690466))) (q (q (w 0x1c6438b83150f2e 0xf6c2d18df90e46 0x1a3459288a90402 0x12dc0ff802b0d12) (w 0x2df44a484bb1742 0x4944268b7701de 0xb6c3ed8899113e 0x4529837706d6)) (q (w 0x2132134c4411b22 0xdac1348b0f16ee 0x11046c8800114a6 0x34a2134c4411a46) (w 0x6f41d3809f056a 0x36ec0a181bd833a 0x1c02d821700ea 0x4e442c8ca90f9a))))) (q (q (q (q (w 0x28341ae80f71076 0x23fc1b886d710ea 0x171c2eb44419bd2 0x35ec66786ed0baf) (w 0x230c6e180ff036e 0x22e43f6805d10ea 0x110429c837111ca 0x364400082691146)) (q (w 0x3462000c2691bd2 0x34dc1834269868a 0x2254134835f10ce 0x110a220c88304d3) (w 0xa1c0b5475d842e 0x281c3ae87678272 0x38aa529c2f71c42 0xbdc279840b121e))) (q (q (w 0x85c5e68a52964b 0x1d9c003805b00ea 0xbdc7108a07164a 0x294e1a28dd6940f) (w 0x86c10581390f59 0x375c52983071bae 0xa1c3ef4a539052 0x4fc415875d0272)) (q (w 0x21ea09fc345027a 0x1d041e7805b0606 0x4e414384b50fbe 0x21ac002869105c6) (w 0xc0e092882b0fa6 0x294c09f87419456 0x1d76487885a827f 0x102c3ae8c8f1b89)))) (q (q (q (w 0x1104503813f09e6 0x1d410b8bec827f 0x229409c87ef0ebb 0x18841438e050a72) (w 0x227c09286db16e6 0x22b435d882f0fb6 0x4fe09f890f9a46 0x21fa503c36110c5)) (q (w 0x281c1ae8361191e 0x2c961b18d22940f 0x4fe09f8a07115a 0x85c6dd81bd0885) (w 0x1d9c07b805b00ea 0x2c1c1af8a0d1002 0xd143a041bd86e2 0x110452981bd0606))) (q (q (w 0x30bc40c8e2a837b 0x11040de83711bb6 0x243a09fc13f140e 0x17409f88ad164a) (w 0x31c404f413f8002 0xd7c6fd406380c6 0x4fc45181bd920e 0x6dc2eb40018002)) (q (w 0x370c4968ccf0dda 0x29ec6ed8d7b1bc2 0x4fe29c837105b6 0x24404783a116c1) (w 0x85c56d87c1036f 0xb24145828f0412 0x148454988b30c6a 0xd7429288290a1e))))))) (q (q (q (q (q (q (w 0x20aa181c00100ba 0x366c5b044419b8e 0x85c223807b020e 0xb24147828b0412) (w 0x14845bd863504ee 0x1f5429288490a1e 0x17400083031b8e 0x175e0c685588607)) (q (w 0x29cc1af813f1221 0x219a3a0c4e3027f 0x138c3a087679b8a 0x2d7447985d68e83) (w 0xfa450680f70286 0x16c10b80750072 0x2004143813910a2 0xd7c1ae8b0716e6))) (q (q (w 0x1d0453984a50962 0x175e000805d0606 0x27f452887130b49 0x1ba434782e105c6) (w 0x17cc5fb85371836 0x21ec1e783e910de 0x85c03a8db70072 0xa1c3ef801b00b6)) (q (w 0x1f542528dd70272 0x1aec438886b0fa6 0x21fc1b883611056 0xc0c3a085d710ce) (w 0x1d9a1f4c05d0002 0xc0c02e83e9027e 0x6dc3f7413f9b8e 0xa3c104821700f6)))) (q (q (q (w 0x226c31a82c90516 0x1ce20dbcb79109a 0x14840db43038e46 0x4fc00085250a1e) (w 0x17cc52841b780ba 0x229429c8e0487d3 0x227c09284e306c6 0x175e45686bb0fb6)) (q (w 0x1aec1b18291105d 0xa462eb88a5115a 0xa4429c83631c09 0x1aec3ed889f024a) (w 0x443481b7115a 0xd145ff4001827e 0x609f8001036f 0x26ec4c18cfd0031))) (q (q (w 0x162c6c6413f85ce 0x85c65583f08523 0x3374143801900b6 0x229c1ae883f10ba) (w 0x38221f8c05d0002 0x1d4540803907ca 0x33741438019042e 0x402e885d00ce)) (q (w 0x41f888a716ae 0x21e41a2813e87e3 0xfc600083f10baf 0x1c8e1ae8525107d) (w 0x175c00083f1114e 0xd7c2eb43f18002 0xfc445389190baf 0x319467840018002))))) (q (q (q (q (w 0x85c03a8a810a26 0x21946548cdd0f62 0x1741ae88470dae 0xc1a02ec001115e) (w 0x22041a289831962 0x176000805d07e3 0x402e8ad707e1 0x1fb43a887c68003)) (q (w 0x2a54408405d807e 0xfc61e183bf1172 0x1d0636185370dd5 0x17642c581ff13ed) (w 0x16e23b3c80916ea 0x180c10c80e91536 0x32ac3228ccd1026 0x149c28987671952))) (q (q (w 0x2d9a3b3c6cb0dae 0x176461d80210402 0x217c0da8ac90ea2 0x9dc59748199012) (w 0x36ac409863511e7 0x1b2c2938513199a 0x243e00086d71952 0x8043a2877f07c1)) (q (w 0x2d9c5dc81050826 0x159c010896d0976 0x1d4407485d91876 0x206448781b51592) (w 0x374c0008b7d0ece 0x22ec31a828e9033 0x1bc2938513116e 0x21645188999058e)))) (q (q (q (w 0x1b2c1768a411032 0x2d9c10088929033 0x176461d87670042 0x22340da8ac90ea2) (w 0x46e98819101a 0x2084443822c9033 0x2d22116c2db17ba 0x8b245dcdd317ba)) (q (w 0x206c5be8c2f0ece 0x283470688bb036a 0x206418483711af6 0x41f8805d1ba6) (w 0x28e465b8e0e80bb 0x14cc6f9883512d2 0x125434480a90826 0x158c4b684bb0042))) (q (q (w 0x374c2ec8c3b0ace 0x3a40da8ac9106e 0xbdc41d875101ee 0x41ae805d100e) (w 0x1bac5d5854280bb 0x80438c87a9172e 0x2840378de7122a 0x207c1768a411422)) (q (w 0x1fd446088ed0002 0xd7441f86cb0fee 0x2eba116c1ff10ba 0x283407d8bf703ca) (w 0xac11688911af6 0x25b425d86890932 0x23046a685d91876 0x440f80e90fea)))))) (q (q (q (q (q (w 0x1d4631f8952845b 0x1d9e0998c2d074d 0x17602e822d1201 0x152116cc610dd1) (w 0x21cc3d4c7170e52 0xb7634882dd05be 0x30ec6e986890459 0xd7c47b87ff036a)) (q (w 0x104c05489689033 0x8407484bb0ace 0x176440c837506e6 0x3a4099835f11ee) (w 0x28241af8919036a 0x1746c9805d0002 0x20661ed84ba80bb 0x14aa45dcc0b1739))) (q (q (w 0x9dc145490f8f6a 0x1d422349bb8c6a 0x1fdc6b68ccd1502 0x243a4fbc6cb050e) (w 0x1b2c6a4490f9a9e 0x2826026825e93fb 0xd8441f4a538456 0x2b6e62c813094f7)) (q (w 0x2c9600085d9101d 0x3592597c05d1146 0x8044a24b498a4e 0x182414888a9128b) (w 0x7fc3ed8899113e 0xd9a5abc02b079e 0x2d5c5a44b678ede 0x154396879c9693)))) (q (q (q (w 0x2a45dc84130902 0x2d5e25d85670266 0x2d5c0d58b49105d 0x2e8425d8d4d0056) (w 0x440788a701d2 0x2cbe02e88a3165e 0x172a5a4c64b0cfd 0x1e746b54b778536)) (q (w 0x2c823cec73b170a 0x180466484f9080e 0x16e45a3860b0bea 0x168c22988a90c4e) (w 0x12ec4528495079e 0x188461e8ba1096e 0x3a444c889f0db6 0x7fc40788a30d76))) (q (q (w 0x228c59788ad164a 0x203202ec00100ba 0xc1419b82d9000a 0x2e7a002c80b060e) (w 0x85440443078d6a 0x440f880b000a 0x2c866bb880c800b 0x208a002c05d0009)) (q (w 0x377c4244b259996 0x1ee2597cdcd10f6 0x2dec3748a630d12 0x19fc29385130c96) (w 0x2dea3dcc6070c6e 0x2d3c531c5130a4e 0x1ee443d862910fa 0x159c29c847910ee))))) (q (q (q (q (w 0x21c443586d70ac6 0x21bc43c83a7056a 0x1ee63168ad08c53 0x181c2b3847914c6) (w 0xbb43658a410582 0xbb436583530faa 0x18a41b5837110ce 0x140da8b2f10de)) (q (w 0x2d5a314c05d10f2 0x298e25d81330046 0x18a44158ad181c6 0x17443c8005036a) (w 0x1cc4360864e8c53 0x12043cd87990f3e 0xda43b987968f37 0x1a2451b86c10d86))) (q (q (w 0x37841168a3797b6 0x2cbe0da85671ba6 0x2ee409984130f35 0x159c70680e30976) (w 0x37845ed8b2f1ba6 0x1743cdc1b518fe 0x140da8bbd0dae 0x153c3b88368965f)) (q (w 0x6d45da837306ea 0xda43b68744973b 0x2e740548131020a 0x159c6a6837506e2) (w 0xda60da85630a72 0x4cc08280a91bd5 0x14e41b480e3025a 0x35345da85630ace)))) (q (q (q (w 0x1741ba8371036a 0x6d45de8b2f0dae 0x17c42004369800a 0x7b220cc419083e) (w 0x12d42e48691046a 0x2e7630e827e965f 0x4ca5cfc2eb0f59 0xcdc5e2499f933e)) (q (w 0x36c25d7c6b5025a 0x144c1828d6d199a 0x1fdc36582870a4e 0x18a442e82e7107e) (w 0xa7438d4bb986d2 0xc4405386e90a86 0x22441b880fb17ee 0x25b434884991afa))) (q (q (w 0x1fd447684b71582 0x6a4071812d0266 0x143148bb910ba 0x374c116400586d2) (w 0x21bc6e6887a845b 0xb2434286070c06 0x375c310856708f2 0x21fc0da86bb0db6)) (q (w 0x189436d43699016 0x18a631186da8a87 0x1aec63f8543131a 0x1e4446a81309773) (w 0x2ee431286230152 0x2c9246acc7f0ace 0x88c41089390c4a 0x2bac3748e0d0c96)))))))) (q (q (q (q (q (q (q (w 0x1aec36d862105ce 0x20443e388251012 0x6d45de879a8447 0x1bac236822c8f37) (w 0x2ef43cd86bb045b 0x2252111c223036a 0xdc4431879b9afa 0x103c5978c488f8f)) (q (w 0x4c45528413082a 0x1d7c3cc81050902 0x2e5c39887330e8e 0x6d41b9837506e2) (w 0xa9220acd4d17b6 0x8d42dd85c90bd6 0xff425a869103da 0x31243b0878707c2))) (q (q (w 0x4143a287490efe 0x3354099813101ce 0x183430784150152 0xdd41b886270c12) (w 0x35345ed862106e6 0x159c228847918fe 0x353437288d5036a 0x2e9c7008e3b17b6)) (q (w 0xdcc1ba83710db6 0x2ef43e386bb036a 0x88c1b88b21036a 0x174002871106d2) (w 0x18ec34240058002 0x7b61128e06820b 0x1b7c1d184b10009 0x88e0ff8970800b)))) (q (q (q (w 0x2b3a11ac9c50975 0xda600282a583fe 0x29d46328d2716f5 0xd41f9437585da) (w 0x375c1ba882a882b 0xdac1b8886706c2 0xda436b800503fe 0xe8c36f84b100ba)) (q (w 0x202c3e981b5045a 0x17400086bb06d2 0xdd636f83a30962 0x2d5a240c3371129) (w 0xac25d460f836a 0x6d4560822c8e8f 0x8b451b85668ec3 0x28446c78b7a845b))) (q (q (w 0x1dfe36587d502ae 0x59c25d80250c1d 0x1dfa012c1b501c6 0x1b2c176835514ea) (w 0x534012882b1092 0x219c36582ed06aa 0x140ff836b06e2 0x4405837510fe)) (q (w 0x1b7c1d184b100ba 0x38c116400586d2 0x21c400281b50ec2 0xdd41b4880b0fa6) (w 0xe8c258805d0002 0x6c439940058dbe 0x6c622f8038804b 0x17443c8d7f10b9))))) (q (q (q (q (w 0x1436f83a30962 0x8b614c8768800b 0x854105821b0f59 0xda63598aae8533) (w 0xdd603386071a01 0x217a307c49708ed 0x181c4ce47619456 0x1e6651588528eff)) (q (w 0x29623e3c20b10a1 0x4346ce48d58c42 0x13c44b781450296 0x20604081ba92e3) (w 0x180c31b89470b5d 0x16be030814a8377 0xb044b7810f0291 0x13c413082650542))) (q (q (w 0x1dfa4b7c60700ce 0x7340a5499d8812 0x51c0888408938b 0x28ae27880670efe) (w 0x28de27384051ba1 0x181c1608c97013d 0x44c0a880d2954b 0x2a9411e825c8227)) (q (w 0x24420a8c6070582 0x2abe07b81111622 0x2c8666686d30029 0x2f3a592c50d0a3a) (w 0x3032597cc871a4a 0x8845674b978daa 0x2f1602b80c29773 0x18d45e6c50b16f5)))) (q (q (q (w 0x2124365809b1a9e 0x18c42858b748c6b 0xcc25f6c6dd1a9e 0x142c6d54bf78a16) (w 0x1b2c36e8d4f0c5a 0x140c30c8b8e97ff 0x20e41a986dd1a9e 0x306e1b586cb05ce)) (q (w 0x30b600a800d1a21 0x2dd25f6c6cb17d9 0x68401246438c86 0x68630b8594804b) (w 0x29f2617c63f0135 0x14745bd4a7d8d6a 0x202c6be880898c3 0x349c53a8c60992f))) (q (q (w 0xcfc6ba882b1092 0x2712630c2ed192e 0x14745c749c580ce 0x271627889c49953) (w 0x32ae0d480e30259 0x27a665cbfb0625 0xcc208cc0470232 0x146c285882914ea)) (q (w 0x18412d4ccd8a3e 0x33762c489f8999f 0x344a5e8c46117a1 0x165c4774cfd8c7e) (w 0x90e359824291df 0x361a50ac6af1429 0x145c4454d118d5e 0x34260ea8d089117)))))) (q (q (q (q (q (w 0x2902689c4ef0cf5 0x10c5c44a4185da 0x44e17881129713 0x362a562c4e91589) (w 0xcfc6d04d298d36 0xab617a82ac9a6f 0x387a6b2c0111c7d 0x14944fe4d6b800e)) (q (w 0x7b600381ec93fb 0x2cf23b0c3450ec1 0x17e46cc4b3d997e 0x17a635685e89afb) (w 0x2f82577c35d15dd 0x11a421b4be1878a 0x28de2788a36886f 0x2fb25ffc70b17fd))) (q (q (w 0xd7c4cb4bed93b6 0x11f6237847c932f 0xb72653c08f194d 0x2f743ce42dd807a) (w 0x361e3868c1e8f3b 0x34da562c5ff1589 0xbb459e4d378d5e 0x35f63598d7c967b)) (q (w 0x329a078c0f11ab9 0x17e466e4ca7887a 0x5ec52483128bf3 0x1a2c189417b82fa) (w 0x2b720bac17502f2 0x5c5db417d822e 0x344257468b801a 0x18740fd8594895f)))) (q (q (q (w 0x1acc120833283f7 0x10c02085cc8b2b 0x1f1e10d87c68c3b 0x2ede2f885ed11b9) (w 0x90463780611679 0x330251bc6b3146e 0x2c82637c06700b6 0x36aa66ec5230a22)) (q (w 0x35761768a751a4e 0x362e286851d0019 0x19c42b83691339 0x10224cec4f1067e) (w 0x1dfc19f89ed12de 0x31d24b7c4f100ce 0xb040f749ed838a 0x18145fc4c758c0e))) (q (q (w 0xfd422f828c9b1b 0x181c4fa43f597a2 0x364635283049b1f 0x13226c9c49d098d) (w 0x1b942e54d99893a 0x31366268aba9b37 0xf6021803d0839 0x3132021c6410d09)) (q (w 0x258c3d7441d81fa 0x1b4c5ad496380de 0x3136363888a96b7 0x2fe26cec61906b1) (w 0x26ea5fcc605043a 0x8bc53f4da183fe 0x36c618883130462 0xd8417b836b18c1))))) (q (q (q (q (w 0x1e7c5d68dca9b77 0xd7c43d4bad974e 0x371603389f09b87 0xe8c00080051035) (w 0x35744044dcb8dbe 0x20941b088070a3a 0x372c1b58371101a 0xd841af8c609abb)) (q (w 0x2aa442b89109ba3 0xdac6e888e107aa 0xbb44ce8d5d1b96 0x26766ae8dcb06d6) (w 0x267448f816d1b85 0x29bc5c7499d9aba 0x20b4286851d1096 0xb9c1b8836b06c2))) (q (q (w 0xdc44ce88951a32 0x36ec6e5499d9b96 0xdc44ce888d120e 0x26761d1899d1c66) (w 0x267468ccbff1b95 0x9dc28d8bcc9abb 0x372c1ae83531092 0x333417686cb06d6)) (q (w 0x35740b6836b1b96 0xdc460d4bcd933a 0xd7428f882c9837 0x2f343858c1b10ce) (w 0x26764ce83711b96 0x2f3600780071025 0x306e412835f192d 0x306c1ae816d1531)))) (q (q (q (w 0x325e0b68c1a9533 0x16c10b80751a41 0xcfc3ef839312e2 0xa1c630851d164a) (w 0x325c3ea882b1bae 0x25c654c8c1b1b96 0x238402d8aaf0281 0x28dc51588511246)) (q (w 0xcfc6eb8287164a 0xd7c4008845039a 0x306c6e5897105ee 0x28ae68c89719532) (w 0x28de1d381650975 0x353c54cc62d17ed 0x36845bd4aaf8dba 0x21f428d850b19fe))) (q (q (w 0x28dc15a8aef1092 0xdc1144aef87aa 0x27d44f68d0118ea 0x122c303806712de) (w 0xcfc577886f09e2 0x20aa4b7c16d0faa 0x25bc0b689ed8a3e 0x27d628f883492df)) (q (w 0x146c4dd851f17ed 0x12d417d84b295df 0xbee2f983d50976 0x122c28f8d8f1051) (w 0x25bc1ae82fb13ea 0x28ac4b8899d1b96 0x393c0b68a2a92df 0x147c4204a2b92de))))))) (q (q (q (q (q (q (w 0x372c4b8896f1456 0x2eb4042816e92df 0x202c6bf8808810b 0x2094515c35f12e3) (w 0x2fde6e58bff175b 0x5bc3a98081074d 0x14fc2a0871f17ce 0x1ba404280819bc2)) (q (w 0xf545288bdf17b6 0x1aec374854315d6 0x23f46c587a4810b 0x214c46f8287164a) (w 0x34bc522416f906a 0x2254425851b0a16 0x147c1344be786c2 0x2fdc6e58be7105a))) (q (q (w 0x2f6c11a426992de 0x8d61ea8cff17be 0x1e6643783450f31 0x97c1a282c91091) (w 0x266c11581ff04c2 0x34041fc83cf0b9a 0x13c430380670efe 0x15f432682350f32)) (q (w 0x8d635d854306be 0xd144e289f11051 0x35e23bfc0670c0e 0x143428e88f511fa) (w 0x20ac424887d0102 0xf3c528877f10d6 0x13c430380671a02 0x14cc11a808502de)))) (q (q (q (w 0x378457586e90a86 0x2061af86bb0ab6 0x143428e88fd16f5 0x1dfc415884910fa) (w 0x17b42f9816f06be 0x2c9442840818102 0xa4c03a8287010b 0x2a9c67f862103fe)) (q (w 0x230c07b8a2082df 0x21143bf806710fe 0x2c946ea8850846b 0x21fc6bd82870456) (w 0x5bc49185fd191e 0x218c164823511c2 0x372c5038081108a 0x206134899d17ee))) (q (q (w 0x12d425d8da10965 0x17cc1ea8a37056a 0x21bc2458d8e82df 0x146c2858b7b02de) (w 0x372c1ae8dc71092 0x5be040899d17ee 0x85c4fa83f706e9 0xb2428d8aef05f6)) (q (w 0x2fdc6e389ed1052 0x147c6e5808102de 0x3692040cdcb0102 0x291428d850b0d8e) (w 0x372c42f8361123e 0x1d8443d416f8102 0x247a11ac82106be 0x5bc42082350a3e))))) (q (q (q (q (w 0x19fa040cdcb0102 0x37120b7c48b0c0e 0x37ea11ac3450c0e 0x9a6040881b06ba) (w 0x147c04081bd1035 0x372c04082691076 0x6f63008c1e8103 0x1052134cb9b15e5)) (q (w 0xa4c2ce837588c2 0x180c31d82190592 0x1c2c5f644159bae 0x1e6610e8ace8eff) (w 0x167247ac77f0009 0x1f7a4b7c6011536 0x16741f5899d964a 0xfae41582870c02))) (q (q (w 0x8641f580e912dd 0x1e646eb8e25082a 0xfae00284b111ea 0xa1c16487e71339) (w 0x21fc41586bb147e 0x1f9c04244159bae 0x33f2042c2870592 0xd7c58380850a1a)) (q (w 0x141d18dd7082a 0x10563858634810b 0x2cb45774635800a 0x147c41448f58592) (w 0x14042863511ea 0xd7420a8e24810b 0x3792042c005010a 0x105600380750442)))) (q (q (q (w 0x33ea31ac299159d 0x35fc042496f8da6 0x27c0ad8330933b 0x1de003806d00ee) (w 0x19fa116cbab0459 0x2dd412c8253090a 0xd5457a86d317de 0x94e10582e706a2)) (q (w 0x5f41938aa910b5 0x23c16a83a102de 0x147403e416f8122 0xdac374864b02de) (w 0x2b3c14c8b3304a6 0xfac00283a30dbe 0x5be4ce86bb010a 0x350c500800f0f59))) (q (q (w 0x14740e88b750da6 0x140b781710a1a 0x5be4ce808505ce 0x5bc0bec21b0609) (w 0x36720b7c08505ce 0x18843d942538da6 0x2674431816f07d7 0xb9c105830482df)) (q (w 0x2124f6c085138b 0x5544f687ad1a76 0x27c619b815093db 0x20a44ce89ed02dd) (w 0x147c002416f933a 0x1c2c557499d82de 0x140b786cb133a 0x8de11b81fc82df)))))) (q (q (q (q (q (w 0x1baa3cdc3710f35 0x29c56086e9045a 0x2ef4042879b074e 0x23dc07181a90266) (w 0x2160b7836110c6 0x5be36e850b1701 0x1404286cb0e16 0x353c28f8a98810b)) (q (w 0x8b638586cb0dba 0x16a23cdc33708e5 0x1aec47b499d97c2 0x1c1451349ed974e) (w 0x216c500c6d113eb 0xbe2503c86510ba 0x7ac18a426b84d6 0x288630d8c0a85f3))) (q (q (w 0x211c51bc51d19e1 0x1b4436986d51236 0x22f43f8898c9533 0x1cdc2b586f48fe3) (w 0x22f619b8a148ad7 0x224454dc51d1901 0x27d428e8d78954f 0xb9c693835304ee)) (q (w 0x2e44a94aaf9532 0x2e611089af0886 0x2acc5088aaf0032 0x281c58f8277154e) (w 0x1b5c6938c0d02a6 0xb9c54c835306aa 0x3444510856a935f 0xd4c42e884b0d5e)))) (q (q (q (w 0x32a4448456b85ce 0x186c28e8b74954f 0x216c356854d0dfa 0x1642214aaf90ba) (w 0x1fdc00c809f0442 0x2c7c13b826f1536 0xd4c36b84b1155e 0x54c6068d270612)) (q (w 0x1be2221c2e706aa 0x1c8254dcaf50e0a 0x9e451187190142 0x4b40738a9b03c6) (w 0x213c52685331706 0x5341a9885d0f9e 0x288e07e82e706aa 0x151417c86bf0d25))) (q (q (w 0x1ccc3d5871917f6 0x112a17cc54f0e42 0xbe4050809f0a3a 0x132c09683c101ce) (w 0x2145268b831bb2 0xd540a98d27029a 0x9dc07e84970982 0xdbc2218a2304de)) (q (w 0xdac1a983a506da 0x2e404f43c185ce 0x9bc1e087f70032 0x12c42218a23163e) (w 0xdb41a983a50dae 0x54c6068d2706de 0x2e6173836b06aa 0xaac57a80110381))))) (q (q (q (q (w 0x216c356854d0dfa 0x15dc26a43c190ba 0x12c3e2854d144e 0x254a221c1c1000e) (w 0x29c411080b70362 0x1fdc00c8d6d03c2 0x9dc1378443016f 0xd4c1d183c1163e)) (q (w 0x5a40a98c0d1a4e 0x27a0d8c2e706aa 0x14cc54d801104f2 0xd4c42e81d1149a) (w 0xd544bf81b102a6 0xa6463241e185ce 0x303469381c10896 0x7841a9826f04ee))) (q (q (w 0xc244bf81b101fa 0xdac1aa80b9024a 0x9dc13780b705ce 0x6c407e81e1163e) (w 0x30340a980b902d2 0x25fc1a983a31a4e 0xb9c1b583550612 0xf9419840b7824a)) (q (w 0x27c01c883502b6 0x4c4050804d00a2 0x1dc5268b8305f2 0x1f04003801b0442) (w 0xdb40a683a5010a 0x2c7c3e5883106de 0x27d441e80fd092e 0x20fc1a9827704de)))) (q (q (q (w 0xdac17383551052 0x4c203bc361016e 0x15145ef82f90046 0x2842a787ab149a) (w 0x3c0628159013e 0x20f424b80fd00ee 0x20a441f826f13ea 0xdbc05b88310f96)) (q (w 0xd841d2808506da 0xb9c1b5835306aa 0x1304566856a80ef 0x2de1738355140e) (w 0xb9c55981c1135d 0x6c656688bc8173 0x9bc55380b90982 0x12c409280b704ee))) (q (q (w 0xd4c1aa8361010a 0x35ca05bc2e71a4e 0x224458f80190442 0x2de60680b710ba) (w 0x20b441f89f50361 0xd840928077016e 0x1de173836b06aa 0x211c13b8d27146d)) (q (w 0xd4c03b891b10ca 0xd84173836b010a 0x1de1b080851532 0x1eb205bc533189d) (w 0xd4c13c80b982fa 0x1c5a0d8c2e7181a 0x1ccc6248b83133e 0x440f1809f0142))))))))) (q (q (q (q (q (q (q (q (w 0x6c405c884f0f9e 0x5341d2836d06de 0xdac1aa8153181a 0x2dc39b40b985ce) (w 0x2de173835315ea 0x212c05b81f70f35 0xd4c03b81250172 0x35fc173836b06aa)) (q (w 0x2e63208414816f 0x14b20d8ca851429 0x1dc2ad84b10dae 0x2e46784077816e) (w 0x349c60681530f62 0x21944238b1f04ee 0x2141aa835300ee 0x1de1b082e706d6))) (q (q (w 0x1ec405bc2151a0d 0x21944238287183a 0x2141b080770da2 0x14144c7407785ce) (w 0x30c450088e88173 0x21447d846b08da 0x78e0da8bb483c3 0x1dc1b581e111da)) (q (w 0x7861608b2880ef 0x11ac0fbcc3111d1 0xbe647487f08443 0x17442e5841107f9) (w 0x1964693800c8783 0x1bdc37c851d0d36 0x21dc07e8a4d0a66 0x1f7c3688705144e)))) (q (q (q (w 0x1b5c6eb82871b66 0xdac1b0882b10ce 0x1f9a1f2c35f00ee 0x1bdc37e866d0ce6) (w 0x345443744119bae 0x2aa46258131079e 0x13d4204887d01fa 0x49435686ab10ee)) (q (w 0x14cc23c84110962 0xf9443c85630ace 0x1b441438db30fbe 0xd7c6eb882b10ce) (w 0x1b5c1b583a506c2 0x5dc5df43e580ee 0x88623682208823 0x190420acca712a5))) (q (q (w 0x2dec16787df0912 0x2844143815702aa 0x2afc1aa882b14ea 0xdac17683611bae) (w 0x1dc3ea83e50dae 0x2a24653801887cb 0xb3c4668641181a 0x1c424487f7050e)) (q (w 0x1224167804280e3 0xb3e1af83e48087 0xf960c985050aad 0x2202167c6d1059d) (w 0x1b5c03b82cf15ae 0x35e203bc0850746 0x1b7431682cf8a16 0x1c1451389111a9e))))) (q (q (q (q (w 0x18b46bc44438da2 0xb9c6a786dd0f6a 0x1b4448888770dfe 0x36cc3e383048a5b) (w 0xd4c30c82ce8a8b 0x24443808d4f0dba 0x24d45bd42cf85ce 0x147448c456b8dba)) (q (w 0x543454577908a 0x353c584852a8cdb 0xcb2339ca290d5a 0x112c33644818902) (w 0x18643da8b8e8cdb 0x1a6c1a98d4f0dba 0x3f4655822c8d17 0x155c57a86f88f37))) (q (q (w 0xd4c56381530126 0x18fc28986dd1072 0x12c448740938dba 0x185433647c78d96) (w 0x353c36e85130fe3 0x1fc436e48bd8dea 0x1fc637a8b091a9e 0x1dc1b582e70a89)) (q (w 0x263e03b887f0a8b 0x159c2a380a90e35 0x110a38dcba11302 0x4ca221c07706d6) (w 0x2141b6836f0e36 0x38c03b88f70ffe 0x1c6c5d788948e37 0x38c17384431232)))) (q (q (q (w 0xe941b5898f108a 0x110e03b891110fe 0xb9c44a86af0901 0x211465580f701fa) (w 0x21fc03b836b0a8a 0xb3a221c44300ee 0x22f2167c6cb1452 0x110c36582e70dfe)) (q (w 0x1ab4296448186d6 0x12061b580770902 0xdac36586ff121d 0x1dc16784810962) (w 0xb3e173844306d6 0x120637f8b6d0ded 0x28a443c86ad074a 0xdac22186cb10ee))) (q (q (w 0x1bfc04942cf859e 0x147c26086cb06d6 0x1a2a049c443059e 0x1fc435787c70f36) (w 0x24c365836b0dfe 0x24e1738443059e 0x349c37f85270ad5 0xdac22180930d96)) (q (w 0x21e434d84808a5b 0x110c365852d0a3e 0x110e049836b074a 0x20ac071896d059d) (w 0x28ca049c0930886 0x4b2167c487058e 0x3192221c0e9074a 0x9dc4a48b2f03fe)))))) (q (q (q (q (q (w 0xdac1d18b7306a6 0x1dc44a809301d2 0x14b604983a3160e 0x29d4597821718c9) (w 0xdac1d18b73181e 0x2c1c03b852d0126 0x135a296c0930746 0x1516513854d0ade)) (q (w 0xf0448f8ba91245 0x29fc3c5820103d2 0x14cc3258c590e76 0x23dc3ff86f70dea) (w 0x9920f4c0fd1196 0x7a416482930cea 0x3dc03a85451232 0x7fc00d80fd1222))) (q (q (w 0x25245648b07009a 0xbcc42883a516e6 0xdbc221830f05ea 0x49444a834906da) (w 0x3a417b836b0746 0x1a9c34d80770126 0x1b4429682ed0a5a 0x285c244841483d3)) (q (w 0x9bc04f8d2719fa 0xf061aa815306a6 0x7fc293851313ed 0xd7441f885d1292) (w 0x28a404980e91122 0x10561b581e90d96 0xbb469380711ad9 0x21745208a1114ea)))) (q (q (q (w 0x1fdc20a835d107e 0x7a43658a290126 0x9343f3407186d6 0x936176832d1a22) (w 0x1c41b586ad0901 0x1b82038c1e90d96 0x25240ff8a810a4e 0x303414387c500ea)) (q (w 0x349c324441586d6 0x1abc1768a75049a 0x4b407b8415111e 0x216c1438c0d0f8a) (w 0xbdc1b580711be6 0x7a4365809301d2 0x1c042ab4071874a 0x25b403841e98dea))) (q (q (w 0xc12038c09301d2 0x2192049cc0d1962 0x142c28d8cf112ea 0xb9c049424d9236) (w 0x28c00e806a8127 0x38c0b3844d0266 0x53404988470a56 0xdbc41c82e70f6a)) (q (w 0xdac258889706da 0x249c36588fb1006 0x1c404283a500ee 0x1b2c126855b1aee) (w 0xdac0388077124e 0x23cc3d8401d810a 0x144c6068b1f19e2 0xd7442388650a4e))))) (q (q (q (q (w 0x1b2c1b5801d1102 0x1c40428077124e 0x1dc03889271a16 0x38c4b6401d810a) (w 0x196428e866c80d7 0xcdc65f40718de6 0xa6417f407785ca 0x1c628680708127)) (q (w 0x1c2051c3970655 0x36c2038c6d105ce 0x36020a6c051009e 0x59e382848b0a9a) (w 0x682126c62d16fd 0x6862d58cad0016 0x16620a6c14d0265 0x139430389ab0956))) (q (q (w 0x32ac07b814d11c2 0x153407181a9003a 0x32aa0a6c8cb11ee 0x1a3c2f885cb061a) (w 0x10bc0d08bd486df 0x181c03286850b32 0xb641b788e109ca 0xe6c25882c1029a)) (q (w 0x34e44918c5d0c96 0x289c400893b0922 0x3394203414d8da2 0x123c52e41a189ba) (w 0x16410b803886df 0x110e1cd8120882b 0x12060aa8c0d01a6 0xb1c3f3845f0829)))) (q (q (q (w 0x2dec0a98075013e 0xd543ef826f04ee 0x1f5460683531a4e 0x8bc392445f850e) (w 0x15ae37f89b88a5b 0x1eb2038c54d00e1 0x15be00780070022 0x185c12984af0d51)) (q (w 0xb04164856e84a7 0x15a412986810583 0x19b45f186590aa2 0x12c4038851d0a1a) (w 0x259c04f407185ce 0x1c6382807084a7 0x1abc18284810531 0x49403886990d5a))) (q (q (w 0x2bfc13f407185ce 0x55460683590732 0x12c4182820b0532 0x1c60388d7f05ce) (w 0x1ebc30c848716f5 0x1d416389531466 0x25340cd427f842e 0x219c2a8815305b2)) (q (w 0x24ec508809f08be 0x85c6e481c104fe 0x1f5459287df00ea 0x375c00e850d050e) (w 0x1dac15b419b80e2 0x9fe18b8ccb052e 0x32ec5a185fd0489 0x3f443b8add0fbe))))))) (q (q (q (q (q (q (w 0x298c073827f01ee 0xd2443380a1190a 0x4941cc83971276 0x1f543e9801d0746) (w 0x6d46eb828710d6 0x32f421084f884ff 0xad42998b3709ba 0x313c43b822b01ee)) (q (w 0x2aec1888313190a 0x1a9c176834910ce 0x117c3ef82d90d36 0xe8c092827f181a) (w 0x375c143801d0962 0x1c6038819b10f2 0x27c0e082c712c5 0x2d0c35382528337))) (q (q (w 0x244411586ad0a8a 0x230c6a989d101ee 0x85c03a8dc91002 0x2dcc1af801d181e) (w 0xe8c092834914e6 0x66a129c07105ee 0xe6c1cc894903fe 0x3a453982531002)) (q (w 0x1c41af83a316e6 0x3403782ce8337 0x28446938c0f0382 0xbb41cb8a3114ea) (w 0x20041d18b730336 0x1d9a0cdc07106be 0x27444a4822b03fe 0x49453983490383)))) (q (q (q (w 0x3a417b801d0746 0x303c1e0800c84a7 0xbb41cb8a751a4e 0x66c48c81b504a6) (w 0xd7c40083a316e6 0x35fc414407180e2 0x94e1b0882b0337 0x211407e814d1221)) (q (w 0xe8c58382530e0a 0x22544228cab00e2 0x1c41d18b0704a6 0x5345318918829b) (w 0x94c42280e30352 0x53603883a3160e 0x53443f83370361 0x94c42281a901c6))) (q (q (w 0x1b441d18071160e 0x5365c086dc80e3 0x1c436586ff0a26 0x94e4438b568363) (w 0x5ba13fc0e905b6 0x5be03886cb0e02 0x35fc42e8ad11051 0x21220b7c16f0362)) (q (w 0x5bc61782b79bc6 0xb3e03887010362 0x20fc415827f1081 0x298c43c427f905a) (w 0x269c13f80e306ba 0xadc03886cb0dfe 0x5be16781b102de 0x5bc0d4822d1721))))) (q (q (q (q (w 0x35dc0b7c0710362 0x33c12880428353 0x64c05c809f16c2 0x1abc37f86f70a0a) (w 0x28c4176839706aa 0xe5c55981b1056e 0x1c4365816f05da 0x2192038c1a9010a)) (q (w 0x21403880b99afe 0x6a61018c6a82df 0x2204074801d0381 0xd240428071112e) (w 0x760b783a3024a 0x740da88f51235 0x21941d18ad706ba 0x1c4042816f1102))) (q (q (w 0xb740118a94803b 0x86417e89210d22 0x1d4407488cf03fe 0x284416380a11592) (w 0x1b2c4238805003a 0x220456b835d10ca 0x21403883a302de 0xe8c56b8cf3036a)) (q (w 0x1c40b7888106ba 0x103c02a401d810a 0x2162888d6c80e3 0x14445ba416f8a46) (w 0x70607b88c28363 0x365a128c20d04b9 0xf9c2ce427f8482 0x101a167c6070432)))) (q (q (q (w 0xbc43c642dd89c2 0x103e35086fc8783 0x3194288862f0019 0x1a12210c2170fce) (w 0x7442c445f8c72 0x1ab45f18cd08903 0xe645ce44878a9a 0xa640aa8db306b2)) (q (w 0x20a43548acf0416 0x1ab41b086d105ce 0x82e6eb8481094a 0x5546d9844312b9) (w 0xd844148acf0532 0x1204092820b1bae 0x34cc32a420b90c6 0x5dc673444388de))) (q (q (w 0xb9419a832a8903 0xfec2f885cc895f 0x75c6d680008a8b 0x16ae0c088c28adf) (w 0x47230bc6cd1851 0x17b43dd411d8312 0x266c43046498f86 0x11c2c1465590be)) (q (w 0x127c038892e8b07 0x4b4098801f01ea 0x151c1af837f01fa 0x1cac2b38361003a) (w 0x1de43d587210e7e 0x60c5da8bbd0a9e 0x412038c1b50ac6 0x8e46b240f58c06)))))) (q (q (q (q (q (w 0xdfe3698190820b 0x3844518525105d 0x9f41a9468b81d2 0x1c060718cf48dc3) (w 0x1abc1958aed073d 0x2ee405b88128657 0x9bc6a540b793f6 0x143c6e0471b98c6)) (q (w 0x28e35780a28e57 0x1aa239fc5390999 0x123c34147518da6 0x18a635e86288ecf) (w 0xa1c66e84210fdd 0x1dae02e88ae8843 0x108642689a90841 0x27621ebc0e707ad))) (q (q (w 0x133c202477983fe 0x1e2e0708cf4899f 0x1e3602881b30261 0xf223cdc53318a5) (w 0x181450e8a6d041a 0xd7c40047ab9b1a 0x27e23d7c7dd0faa 0x5fc08147c78c06)) (q (w 0x272a3f8c3150622 0x1fde1dd83b303aa 0x200e256810b09b1 0x223e2fe8d2906d1) (w 0xfde01a846107ed 0x134c53385530001 0x30d42d344618956 0x22f638686dc912f)))) (q (q (q (w 0x3562467c35f023d 0x2412479c6d50da6 0x210c47988cf0a46 0x146442148cf86c6) (w 0x34da47ac92306c6 0xcfc1778239199e 0x293c16e8306921f 0xed41c589be85bb)) (q (w 0x1ab437a43078776 0x151c1bb864e9237 0x1df43ca87310e2a 0x3ec011844f07c2) (w 0x158c55a84130152 0x4b425d8ba11582 0x34721f0c0e30266 0x18b46ac44138d8e))) (q (q (w 0x59e33281668c9f 0x67e07d819f0259 0x199624584eb1919 0x77238ac2e714a9) (w 0x30a3bec0910132 0x1afc36d402f805e 0x248610e85b88f2b 0x24924a6cd7f10c1)) (q (w 0x149448280050ad6 0xd7442188610d96 0xe8c4a6887d17a6 0x149c32786dc92a7) (w 0x156c4a9464f8a26 0x9bc0b4828e92a7 0x5c24b1cc630e36 0xa4c11287c302aa))))) (q (q (q (q (w 0x18ec1668963050e 0x30324b3c7fd1156 0x1e44e587c311e6 0xa1c4b3806f00ea) (w 0x1ff41b1884310c2 0x254c455894d10fa 0x18dc386809a91e7 0x254c45588f31246)) (q (w 0x94611c825091e7 0x24724b3c05b1965 0x351c69b48f391e6 0x2d443578a5b1b5a) (w 0x247619d82d30e0e 0x181c3418c9d06dd 0x14c24bac48f0122 0x303438d8383070a))) (q (q (w 0x233c45587fd02aa 0x21f443083631086 0x28fc3ae48cf929a 0x218414388cf0f86) (w 0x253443e83631086 0x249438689230d76 0x233e4a988ab0e0e 0x190431785111ab1)) (q (w 0x33743e1475d8eba 0x15523aec2870eba 0x21822aac6ad141e 0x210c1b18923185e) (w 0x253443e8c630f87 0x1ff44a988ab119e 0x193e365864e924b 0x241431080e915c5)))) (q (q (q (w 0x248c430875d12c6 0x22ac46782d30c9e 0x253443e87fd12a6 0x208c2ad89250efa) (w 0x193e4a988ab068e 0x1df636e850f1701 0xd1c3fb49258d96 0x248c4928904931f)) (q (w 0x21f4479836319b2 0x233c4c78823129a 0x1ff44a988ab05a6 0x1d763ae8860933f) (w 0x24144d3c0e91539 0x208c4cf88430eba 0x233c47982d3131e 0x21f43fe89531156))) (q (q (w 0x25d44e5475d929a 0x2c5432783b710da 0x233c169875d11be 0x1f0c3fe89531156) (w 0x193e4a6887d119e 0x2f0a3aec1a90f21 0x9923e1c94914d6 0x2872411c067068e)) (q (w 0x4dc4e1484389de 0xbb41a941379b5a 0xe1c49a48ab8702 0x251c4d68268919f) (w 0x80c4a242698c6e 0x2af425d8ba116fa 0x193c522891691bf 0x38f4430c8610d96)))))))) (q (q (q (q (q (q (w 0x21f2479c94d10fa 0x2414479894d023e 0x21f4430892311ea 0x193e3278917129a) (w 0x33202cc059167d 0x1c643a680d501f2 0xec1be87770eea 0x1ec468887d90fc2)) (q (w 0x1240088007001e 0xcfc3e440cd808e 0x14943d7474d94ee 0x25400e89990eeb) (w 0x1c3f7808d012e 0x1f02430c011001e 0x1f54430887d86ba 0x4400780070fde))) (q (q (w 0xcec3a68a77066e 0x2023a6c7d914ee 0x1f3400e877f8efe 0x145c0088007001e) (w 0x218421c801890c3 0x3c00387ef0fe6 0x266221cc8050022 0x23400288618a4a)) (q (w 0x1c3f78097012a 0x8b44028011001e 0x3c00384390f82 0xc043ea422d8022) (w 0x1fbc116880106be 0x1ad43a68381063a 0xbb40088007001e 0x1f6402380491a22)))) (q (q (q (w 0x1b5c03b87ae845b 0x11c02483330702 0xcfc450430185da 0x218218ec0470092) (w 0x1fbc18e8bcd003a 0x11c02483330702 0x44007800705da 0x20040468097012a)) (q (w 0x1dc3ea43018602 0x1fbc18087c106ba 0x1c17683330702 0x11c0248011001e) (w 0x248203bc7d9045a 0x160a116c5eb0c6e 0x13f42ac4301868a 0x1354199c6ad063b))) (q (q (w 0x2540258047130a 0x160e67b844a8873 0x11c0a181cb0ee9 0x1c0c2c14637808a) (w 0x1b443d685210a1e 0xd741b187dd1002 0x1c00786370f82 0x1eb22c1c7d50022)) (q (w 0x3c4a481ff1346 0x1240228011000e 0x38440a1463780ee 0x201429c8045008e) (w 0x1c00780190b06 0xc0421c87f30022 0x180c59d87d08603 0x109c3f283d50ff6))))) (q (q (q (q (w 0x13543f98aa9079e 0x158c2b3853308f2 0x12c0228047033a 0x1c18087cd0032) (w 0x11c0a18011001e 0x68c0964143808a 0x1c1c37b430181f6 0x38441c87d4884f)) (q (w 0x1c00787c102be 0x1ec221cc0950022 0x3c5a685390e0e 0x1f7403b8011000e) (w 0x1dbc1b24583803a 0x1f8401d82e10e32 0x1a6c4f1474d80ee 0x39c2c1874d16d6))) (q (q (w 0x1f5400e87dd01ae 0x1ec4380896d01d2 0x3c03b8b4d0a72 0x3c00c8011000e) (w 0x440a18bcd000e 0x39e17389e281af 0x10341f485f50ff5 0x1ff423e8b8919c6)) (q (w 0x12745fa864b0b8e 0x157c26481b30d12 0x14e439f837912fa 0xc5414d87e10076) (w 0x1dc6a980fd05b6 0x1bf427e855687d3 0x159a206c6ab012a 0x1974206449d8366)))) (q (q (q (w 0x354c1b584c1081b 0x1f541f487b100ee 0x50c5e687dd01ce 0x44003800f0032) (w 0x1d360728c108b07 0x1f940668cdb0ff6 0x13241fd853b0a6a 0xa6c0258045125e)) (q (w 0xb6c18a822f1aa6 0x1c62066c07701fa 0x1ddc0968131003e 0xec4e7837d0366) (w 0x158a3ecc7e10fd2 0x127c3ec81830346 0x193c117878b019a 0xc5414d83e90b06))) (q (q (w 0x39c3ea82db1aa6 0x1c00780190fba 0x50c5e6807701fa 0x25406b89990022) (w 0x10e2066c08d012e 0x1c4400850f0a4a 0x1c603b836b06da 0x332c1d382970e65)) (q (w 0x14d40548071062e 0x4c42b18567003e 0x6d4496897d025a 0x3f406b8999019a) (w 0x2343f087e90076 0x3c00c8097012a 0x440a18bcd000e 0x1a9c4f1407180ee)))))) (q (q (q (q (w 0x25418e86ad09b2 0x14cc2b181b50fba 0x2f34025804709aa 0x3c00880190286) (w 0x125461d40cd800e 0x3c4c284d90f9a 0x12c0088007008e 0x135406687d50666)) (q (w 0x12c02380710fe6 0x440a18bcd012a 0x3360da89ce80e3 0x266436a88c90895) (w 0x2540468539169a 0x1fcc3698077012e 0x1a7c023869509b2 0x1b443d840d78096))) (q (q (w 0x50c5e6807101ae 0x44003800f0032 0x35e2e3831480e3 0x132464986910c9e) (w 0x2fd429c873f0c96 0x1a5435c86d1100a 0x1dc07e80490d3a 0x1ff42ff8ce28287)) (q (w 0xc545fa85c70c96 0x1cfc26486910d12 0xa5e03b80fd0a72 0xcce1b5840d0ff9) (w 0xfa652c802b0b49 0x1ea2206c1b315b5 0xec2088481003e 0x30643ee44118fc2)))) (q (q (q (w 0x16a40da87d50ff6 0x8c09689490873 0x120603b801f0042 0x39401380290871) (w 0xef4240812f0262 0x16fc117840d0822 0x102c26084cd0666 0x1c40a182970f62)) (q (w 0x44003800f0032 0xc5414d849f0d1a 0x1dc3488abb01fa 0xa6c01d80cc8667) (w 0x7c02a40cd8fd2 0x1c9c066812d0262 0xa6c3f4803b0e62 0x10460548566803f))) (q (w 0x14ec00f81b30262 0x1a4455d83150666 0x6414b840b01fa 0x1dc0088007001e) (w 0x3f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(2,123153825833025),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(14,5704785945),(15,8265046642769854619673),(18,118477608307068424572575750),(23,62870636617056572025176197),(24,8412688192243150422153),(30,57179973951495),(33,1153049061714403473),(41,79792941346134117385961476),(42,1188989885118226436),(44,8560081978854546219141),(46,9371954912322101698613),(49,534850852282905445654659661958),(52,900803498022609028),(53,47834460299289),(56,15034155143),(59,1105974),(64,1026937271796375576),(66,8634085149924281000032),(69,14942214005766452543494),(73,101167217918098),(77,17181941996),(78,1125997774787289229),(79,95668115996806),(81,1148519072331612326),(83,35738288791561),(91,99517413392408),(92,17047134334),(94,105015240040582),(99,125906229543065),(102,2738437286701651014128727815823376),(107,4095641094161493803030),(110,46733808017427),(115,1581237),(120,14499523677043374071814),(122,1153047412648313005),(128,8412688192243150422181),(129,10256777031044749778962),(130,6789226072975619637384),(131,117108659921043),(137,945856537733341331),(140,968374536876777616),(141,819742003801809042),(142,963858841145106578),(143,68725181513781),(144,963870386419859607),(145,117659959255191),(155,8006756223334147629190),(156,118208037331091),(159,123157651824736),(161,75868101973043719304831001),(166,140754468946138),(168,7416419880578997010566),(179,9408852905719020134534),(181,9297888676562455765045),(182,12282405017),(183,1053965472402481248),(186,571991241227771935),(188,69827175915551),(189,571991241227755547),(190,12148162693),(199,135252883726493),(200,9224353919441487233170),(205,12147982364),(207,247715023881969684),(208,74357535124988017411506326),(210,123616244075262640916799494),(212,119989614136321549866778630),(216,1053959424484671645),(219,105565264224320),(220,1582186419313723367543556622385158),(221,139103590686916),(222,140754468774089),(224,83017289097269),(240,62871558931741159854276742),(241,53331616079897),(244,42374274434318294683677147508598358174),(246,1031419433027993733),(247,1044936280432205960),(251,963822003008692294),(252,74355727132375418844422291),(253,126459139874987),(261,9408974484765070073881),(263,100617461989529),(264,55314001523069623900758089),(272,14361993295),(273,12349513765),(278,1139536612960936041),(281,1324114368627269666),(282,110513066713241),(283,8338730058269066559651),(289,1044962120432017571),(290,1035927981531652258),(294,139104127500388),(296,8560320675683251912867),(297,250093207522957681087922511892),(308,633901773232526024268838346928),(309,737844303674773939675023573027),(317,4685936917165657014311),(319,140203236311223),(323,11611168925),(328,1139539913710534820),(331,7416199173406433402905),(332,12148056210),(337,549490837693325338),(338,1482789),(339,76775201828336747751743524),(342,104464141959315),(347,98967590502465),(349,7121240444705097097350),(352,1450142),(357,8707732492637753811089),(359,125908377215149),(366,76775276056727387314249875),(380,529870376669163829950157144080),(381,55531042054197),(384,436879402505281556),(385,1825629815405912092242252031639556),(387,9445602261634724921478),(398,139653010940062),(400,314468205850267247214774861862),(403,1026930677746671685),(404,855785096552431766),(405,77076437420313189824118918),(408,1053962173263609884),(412,972895729294418073),(424,12752076954),(427,140750441865392),(436,1040435979876753586),(439,1153051260469248145),(442,116561655931021),(445,193137991266166129909121024006),(447,8670951597230200684690),(462,1148519072331612335),(463,1148522920622030982),(478,3286111874179291240596150509764612),(480,9076766462650938220691),(483,887298196832829572),(484,109412279795844),(485,950348591616016516),(486,1022406185653944452),(491,46734143332357),(492,3837377684774920298501),(495,11953868503918762827780),(496,136129065402321976787519673158081850843142),(498,123160269340827),(500,3984965150914137309189),(501,15905841277),(504,116558433640501),(505,954875284611965060),(506,564561111473924030507882152068),(507,125358554259597),(510,179226167279687),(511,179227241021511),(512,179227241136199),(514,14362935495),(515,15436677319),(516,15436792007),(518,436900842579345425),(519,9408947493956987895987),(520,53328461570057),(521,17181941995),(522,882800644452352133),(524,12027664489611946131464),(526,391851654649405465),(528,117110874546240),(529,7969961814929763090585),(531,9408965512753543913662),(539,4575283480919508918338),(541,923326993851793540),(544,85772175048732),(545,38085258972452033805811718),(546,986377388634980484),(547,1058434982672908420),(549,128657491853447),(556,1153052362061488304),(559,9445777926760882086064),(560,74357018553099709329178777),(563,572010484829167638),(568,7121298997547969519769),(569,57430765657770610398552216),(570,53332622417941),(571,463922444504809545),(574,18445188629502782599727253331441336326),(576,334275246294361355937604771845),(579,1153061707440644309),(585,1008921229187940496),(590,53331682861073),(593,14647120165776485146642),(599,9076667383459068944550),(601,3837377677628765667349),(604,486444290798067732),(606,1062975420436734116),(610,31435871780660140518457367),(615,122610110759111),(621,495231632795855984555747049604),(637,864789545618538560),(643,1139539362880946240),(662,2089251613885956380608398153007108),(664,6420246148357993767059),(673,68727664844877),(674,463924643527991334),(675,12913288357382577635358),(679,14794640053176776130566),(682,633902378359455550247449788550),(683,1008928926708973726),(684,1144037465621479582),(693,140204713132205),(695,9371729704300569567366),(696,7121298996998213730457),(699,1135019814361497628),(707,15053020601789300105250),(714,1040435979809603734),(716,77379812726489948396003504),(718,1044961020786090148),(720,8560262142083443769353),(725,427876053152079903),(727,972878685320454289),(729,9076798002144061104275),(745,128106528039079),(746,9371815289185559879774),(747,1008890437559910465),(748,46732801245209),(752,8523427186984063484040),(753,1071984270166769830),(755,120407932846212),(756,9408879932815281692806),(764,139103724937389),(775,463922444504834121),(776,549500184615862322),(777,38387896264766051968630826),(779,9408947492308324597938),(782,57181517660167),(787,32947139744651717431099458),(788,8389484645),(789,129208187396260),(794,1482898),(795,869278849782161428),(801,9335119983066950090924),(804,8486529183691675041897),(807,1884262),(809,1648378493627318318),(810,1035953270164062244),(818,1031448024021803206),(820,1144045712696983726),(822,9224480051020600803506),(825,633902378470293652773843484828),(827,3837377677627759034389),(829,972894631594893445),(837,9334917227613417316373),(849,4990037328446152376214733440073880),(880,1126029112211030179),(892,1153061708313116862),(893,7674638256168789745804),(896,3579060210200169652249),(905,170159296342070071981092670829848590073860),(906,140200686035114),(907,14499438098204019703812),(908,14647012050793696116740),(909,7121222423708645408902),(910,14794586003383372529668),(911,14794766178158820032578),(912,14610172612439680614406),(913,9335061424717995450421),(914,19949194651676926294409220),(917,1139539362880618520),(918,3350793),(919,1107991623554752662),(920,14351918195407746891782),(921,14462598659850004201478),(922,14757800630218742456338),(923,140203706269879),(924,15052948535398095282194),(925,15089787958356128956422),(926,3219733),(927,572010484829044758),(928,69825498669118),(929,3350805),(931,46731727372293),(933,3350807),(934,454892702778204165),(936,1108014716117729458),(939,3252517),(940,869299193298264217),(941,3350821),(942,17614319690372888063741562890643193862),(943,3252519),(944,125356473524324),(946,3219755),(947,9445804950007443751057),(948,2877912777171212042246),(949,9371954912322101182517),(950,3219773),(953,3350845),(954,959372285827063943),(956,1044936277747040293),(957,959367336682528915),(958,140754468946133),(959,9335065927769947381784),(960,3252549),(962,3252551),(963,3285319),(964,2679079),(965,3579060193707361017881),(966,436889297707253777),(967,954846687443263509),(968,14610298737421724516418),(969,141304223744096),(970,8389492827),(971,15053020595190753755202),(972,1876149),(973,1004359347591520278),(974,21103644608686866427977736255699025926),(975,14499618272979467206722),(976,89070240825423),(977,12064467880474358890500),(978,900808995714924616),(981,69219342074153467959779474),(982,94568872820868),(983,138551351476359),(984,1144003375592931454),(985,8523849836),(986,14698397874),(987,386269332112014665571836854288),(988,9335110974766774091947),(989,1026909785281298532),(992,729668911339962396),(993,1416234807144242382560597720137242237185605636),(994,963859390498111574),(995,139103590695085),(998,954852191243370580),(1004,183773415445792589616739995296497175543826),(1007,810737003167514676),(1009,126456052408487),(1011,1062946280693801093),(1013,224858449903644),(1015,864780198695960640),(1016,84023517550922875531362322),(1019,9445602261634255102086),(1025,9076770979995400216723),(1033,729666712316706840),(1036,55531042086932),(1041,8560194579841018003609),(1049,819744202422255670),(1052,139100973080730),(1057,1031441426146705561),(1064,1134996176338190460),(1067,118210252169369),(1078,1148524018590261382),(1081,3726625153942532038681),(1086,5977447721696972251189),(1091,454910295165779973),(1093,139103926132832),(1095,1040435979876753584),(1099,563009334029361188),(1101,8043699256026075586624),(1109,137451906982058),(1112,108312365498509),(1113,139103926132764),(1114,1135035757280002076),(1115,1053962173800874068),(1117,609137228499441555666606841879),(1118,139105000063169),(1119,986377389238960260),(1121,34088551882774),(1123,527418074038609775691406917768),(1126,7563944286425543966854),(1127,1153061708246114497),(1128,106115086336028),(1130,130299040931876),(1135,262473816841743697254274990086),(1139,819723307539939356),(1141,138554236698726),(1143,15906676860),(1148,1107991623554752535),(1150,15772475565),(1159,9408663733091710558361),(1165,9445881521099197046974),(1166,9408708776785840644230),(1170,17181941973),(1172,16577396917),(1173,423386197889835030),(1175,391858252256043033),(1176,1040432681274704008),(1177,900819442350571592),(1179,8707723487088370475148),(1180,1153052362330136749),(1181,140200551514246),(1182,8560230599291517042833),(1183,1153052362061652113),(1184,9445602261634255102097),(1185,2150158270771006118228631549427716),(1188,30240126828564),(1189,140754468946149),(1191,9445795941157780619409),(1192,1153027620231094448),(1194,15369412761),(1195,1044936279761035409),(1196,1044961022799421613),(1197,8080529683332478509190),(1198,117108324352147),(1199,1153061708850094270),(1200,12148048025),(1201,71333744593204226173411462),(1202,4058752127205888016406),(1203,8560320675682781962373),(1204,23576710020813959689478148),(1205,75318694191126),(1206,5839167508),(1207,129204563058842),(1208,10200973336),(1209,9076798002144061595846),(1210,9445877006501970051217),(1211,9445777926758532939921),(1212,9076798002144061595798),(1213,122604070322286),(1214,69825498636320),(1215,100065961246871),(1216,53332622712861),(1217,12349513875),(1218,9076770979996407218326),(1219,140204713017537),(1220,118761551708229),(1221,118761685950533),(1222,2150158270771006118235229424582662),(1224,1153052362061512897),(1225,1031434827734499481),(1226,1153052362330144961),(1227,1040448624796868661),(1228,954858789118541908),(1229,56631627382820),(1230,17282012691426659095524608977703845892),(1232,101715093749812),(1233,7121222426457894232200),(1234,8449514106052710547592),(1235,454910296507981849),(1236,1450048),(1238,8707908161613006905520),(1240,47834460618772),(1241,124809067012292),(1242,8302007716801951219848),(1243,574473094970082794893887996036),(1245,1139539910153576612),(1246,116560582058068),(1247,106114751643782),(1248,1044941228704391304),(1249,106115154436246),(1250,1482915),(1251,3837377677628564643910),(1252,855785096552407190),(1253,106115691053190),(1254,1044950024864448657),(1255,311984466314865308045613858822),(1256,34088551882790),(1257,140754468774052),(1258,574469467638996418572978274436),(1259,139100973056154),(1261,140754468774061),(1262,8560081979953923776648),(1263,1044931332428554376),(1264,8560320698775009566884),(1266,16577446042),(1267,855785096552333462),(1268,8523368657784919367830),(1269,128105184821300),(1270,16912474191),(1271,9408668240540568117398),(1272,7416415375879858012294),(1273,572025879535296567),(1275,626465367768000083912851431520),(1278,140754468184148),(1279,8560320675683251806344),(1281,1416263395516071695166875080784786096824303620),(1282,125906430828680),(1284,1044931881714614281),(1285,47833453600787),(1286,571992890495377430),(1287,1148524020670529670),(1289,101167352111254),(1290,140200082071702),(1291,97318390186118),(1292,968374536742576192),(1293,572024229395619902),(1295,16845357180),(1296,131403183644839),(1298,869299193298288793),(1301,83571272851480),(1302,9408708773487305965718),(1303,240183944073202236649390718982),(1304,137451235827885),(1305,7674638256168252833925),(1306,12148162733),(1308,8523395679382683590806),(1309,8707908163813708046537),(1310,8560149538896942063752),(1312,137451235696797),(1313,8560320698773063123077),(1315,1076487866639835272),(1316,69825297104947),(1317,468414498119122961),(1318,51682885672982),(1320,499958389490360388),(1321,1044931881579372553),(1322,140200686010538),(1323,14124386227962115924295612256487645190),(1324,59380540940324),(1326,1153051260939215024),(1327,9445881511203122495678),(1328,8560248627436069265541),(1330,129208187396292),(1332,9445881521099734106305),(1334,1044961022799683717),(1335,129205368406189),(1336,797232802361991302),(1337,1135012671427887157),(1338,129205368447149),(1340,137451906982042),(1341,1008892086827352129),(1342,7932928714643804045465),(1343,1582191373794443236556237485244420),(1344,1139539909952176268),(1345,4612172464368526991381),(1346,83015275585556),(1347,8560320698774203957381),(1348,8707786537483153735837),(1349,752158319288533062),(1350,1107989974287311011),(1351,55617081703874596701413527),(1352,382835108740366361),(1353,139102516502556),(1355,129757876101284),(1358,55531042054164),(1359,122602056712224),(1360,3837377677628094578708),(1361,454910296507981853),(1362,7416419875631194685574),(1364,5839167556),(1365,968375087236694163),(1366,125907034874034),(1368,60480052568134),(1370,53331682893849),(1371,869292046472691846),(1372,463926292795432998),(1373,391847256133091353),(1374,46732801245204),(1375,17114259626),(1376,8255086612),(1377,9371810785588483047585),(1378,1040449724913057945),(1380,382835107532316680),(1381,69218973125745250625945734),(1383,1482916),(1384,436895895246839833),(1385,3837359656632313847816),(1386,30240126844950),(1387,1144052856703139893),(1388,12953493668),(1391,140754468626603),(1392,1148545463832297670),(1393,68726725189652),(1394,83018967040070),(1395,8560194574893215695001),(1396,713079154663467799570886598672),(1397,69827377741886),(1400,96768634413196),(1402,131403183644834),(1403,1144045712361414830),(1404,4990007617582793217391283436707893),(1405,140203236565190),(1406,9076798002144061571095),(1408,112711754424490),(1409,47834460635158),(1410,8255086660),(1411,138551351279669),(1413,15772459172),(1414,1153027619291398297),(1415,47834460495901),(1416,463918596079820822),(1417,1108005919353659590),(1419,9445881510651823202480),(1420,532372554352735999789439778950),(1421,869299743725060230),(1422,46733808017433),(1423,137451705573539),(1424,981896880563921043),(1425,9076653869361651925167),(1427,869295895434625184),(1429,11543978036),(1432,94568469995573),(1434,65288783381669157729132594),(1436,5192881226988386567067845855559722),(1437,127558718357677),(1438,1107986675685179536),(1440,1058471818326024355),(1441,828757450333233285),(1442,8781690615065086386346),(1443,1112518865702125732),(1444,1062977069368344687),(1445,423386199232012313),(1446,423386199433338905),(1447,129208120172745),(1449,120409476751519),(1450,14647012061241271173124),(1451,3579051173861843435524),(1452,120408536825988),(1453,1108014716319056050),(1454,67103352950441143751065734),(1455,117110740328595),(1456,981896881704902803),(1457,100616925110425),(1458,2576128492272047016320048250077190),(1459,217711624323100),(1460,7010591510958259413150),(1463,9076838541684244783250),(1464,1139548708125474840),(1465,138551351410741),(1466,128657491853484),(1467,4058752127208773902383),(1468,1053962173263904832),(1469,1053962173263806516),(1470,5704687635),(1472,16980484314),(1473,382836206641291283),(1474,2576128492272046993798200480104454),(1475,463926291855884326),(1476,3763460089245669244944),(1477,2150185509078721673959301611405318),(1478,46734747344921),(1481,83014805782536),(1482,262470492148165809933201719312),(1483,120409275211923),(1484,1677885447),(1487,815249950388797572),(1488,6107602964),(1489,114905475432480),(1490,138546988474418),(1491,8523825231),(1492,15504023725),(1494,138548666179608),(1496,141304223744064),(1497,141304223498319),(1498,6510207008),(1499,125357748199527),(1501,12953510069),(1502,2147688455),(1504,106115154485412),(1505,118479416146543790589607942),(1506,62870636594534725597626501),(1507,1139548708125704244),(1508,16980484196),(1509,1139541012483932224),(1510,89070643503128),(1511,1135035763589218428),(1512,125357748953229),(1514,1148542164492017842),(1515,564532698138107373520033136656),(1516,12214222855),(1517,696387),(1518,794703),(1519,6107603012),(1520,250093812170447533423001124868),(1521,1153061708850094302),(1522,3837386685926659637270),(1524,549493036313624595),(1525,6509813783),(1528,8449424031860602978450),(1529,486445941139349572),(1530,572024230268117079),(1531,954846692409614360),(1532,1031443076219478197),(1533,14499438109751106387972),(1534,4161200135),(1536,571991241227903023),(1537,8560302678878136598664),(1538,609131789255712046171119886356),(1539,999917878962077875),(1540,38387305919409498479984711),(1542,137451705442451),(1544,454892702778163205),(1545,2109625640120602663034315274764292),(1546,1062977070777868452),(1547,959382182841319577),(1548,15369511093),(1551,140754468798693),(1552,436865108451442708),(1553,140754468831467),(1554,4058752127208774099017),(1555,69826371108955),(1557,4058752127208035762198),(1558,1053962173263970376),(1559,17181941933),(1560,51682885673030),(1561,574473094970082794893888233608),(1563,752161617890566214),(1564,53332622417945),(1566,47834460495897),(1567,21103644591356310488466182758950109190),(1568,563009334029361220),(1569,12953493677),(1570,135804183290052),(1571,1031449121452834983),(1574,139105066983520),(1576,4990007617582793537179848369430674),(1578,8560226109437932765329),(1579,1153052360450842800),(1581,1153061709118496927),(1583,1153027619761135750),(1585,869290396399935622),(1586,112711553024157),(1587,1108014716520554662),(1588,125907034874022),(1590,468430992672432175),(1591,8412688192243150037129),(1592,972878685253345416),(1593,1040432131048939656),(1595,53331682893845),(1596,968391031162069145),(1597,828759099466383399),(1598,4460688068078809726915169061851819083729092626),(1599,69825498669088),(1601,1148557008569901229),(1602,76168968148188647481917488),(1603,16845996156),(1604,138551350435869),(1605,1044936279761125521),(1606,8449581680390435315910),(1608,328791912003870725),(1610,1031438677367636101),(1612,8560194574893215678617),(1613,74356059178275094559613072),(1615,58337681387912967446831238),(1616,7084364974254185283648),(1617,1148555360443310255),(1618,1153027619828457648),(1619,41542594117089027226949866251921531013),(1623,631424986976067842369496899746),(1626,1031434827935907973),(1627,572024229798092847),(1628,8560118009301302313093),(1629,1044936280230731909),(1632,8412688192243150422148),(1633,117108525678739),(1634,950359038251647110),(1635,959382731456159878),(1636,69827377872990),(1641,436900845800628241),(1642,53331213426705),(1643,999917328065290387),(1644,454910296507785241),(1646,117109599477907),(1647,135252279746735),(1648,8560190076241860485272),(1652,1107991623554752678),(1653,8560194579841554874513),(1654,127008962560183),(1655,1112518865903722669),(1656,1144042962843959422),(1658,3579060193705750372372),(1660,1031443076219551945),(1662,130306759041148),(1665,1112518866104737967),(1666,1112518865701675141),(1668,106113140965521),(1670,1031449123533430937),(1671,8707908163813036957892),(1673,959382182840967301),(1675,74356059205296692592320662),(1677,129204965777545),(1679,1153027619627073696),(1681,105563384447028),(1682,1126020316118007965),(1683,120409275383965),(1684,8560329682882506678448),(1685,9445804952205393264805),(1686,1126029112412356783),(1688,140750441873568),(1690,69827176415279),(1691,1148518522240049296),(1694,106115086336052),(1695,140750441922720),(1696,106115624272032),(1698,1507509),(1699,1148553157863170223),(1700,9445872513898197000276),(1702,5704458259),(1703,140754468946125),(1704,8560320691627646886052),(1705,391847256133115929),(1706,53199119402182096639008866),(1707,572025878663061566),(1709,15503564963),(1711,391859901523484697),(1712,1148541615004516551),(1713,954868682507943989),(1715,1053968221517553861),(1716,30239120105491),(1717,6789185531782209126533),(1719,7084410011900531949695),(1720,90716957892709),(1722,12349530293),(1723,1499317),(1724,1053962173935091798),(1725,571992890495377446),(1726,8523427186984063516806),(1727,1482925),(1729,7010591510956984156304),(1730,128657155653660),(1731,139103792046273),(1732,10256772556582583205911),(1736,15235195044),(1737,51683154124870),(1738,1148545463832068262),(1740,51683154124822),(1741,38387232159456451948437542),(1743,619044377030187124733630783666),(1745,8523224525001167274118),(1746,1053967671761666148),(1747,783714856385847430),(1748,65289927187899670227787910),(1749,1053962173263577112),(1750,869290396399902854),(1751,8707894651364685750405),(1752,2089281327771814240621441486815236),(1753,140200484511891),(1754,9445881510651353235601),(1755,1031443076219551877),(1756,1040435979809398934),(1758,8781713156152967176329),(1759,139103925674117),(1763,1482905),(1764,96218878607500),(1765,1008922873286893592),(1766,55531042054180),(1767,87421711753356),(1769,69825498456095),(1771,138550546104385),(1774,572010484829167686),(1776,8523472958),(1777,94568469504053),(1780,116560380502100),(1782,9335119983066211582004),(1785,963869286773473345),(1786,6308945927),(1787,7379400247656378327068),(1790,314473646016451012196487979058),(1791,117656267792451),(1797,9335119977567713730656),(1798,53330676531217),(1800,10805321822),(1802,6641557529948280823873),(1803,828748653367836817),(1805,3837386685926861209608),(1809,55617339782617703566205001),(1810,138550545227805),(1811,6789226074625692434568),(1815,64684172879880563653861441),(1825,1144000075715321909),(1826,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a4116820b0fdd 0xc5459d82db0faa 0x17ac32485bf07ce 0x1240088007001e) (w 0x8b62dd80770612 0x1a5c5a3867513c1 0x1f5437e86f9043a 0xc544b282db0c96)) (q (w 0x1c00787b100ee 0xcce1f3836b0022 0x25a421cc1b30821 0xa6c2e2848109ab) (w 0x50c20587e90666 0x8b4264853b0a66 0xa5c3d8801f125e 0x13d4003800f0032))) (q (q (w 0x3f403884c109ee 0xcce0088bcd00ee 0x102c3f4829b09a9 0x1f64012841089ab) (w 0xb8c5fd829f077a 0x135418a896505c2 0xccc3fd857d0902 0x1f843f4803b045a)) (q (w 0x14ec49782970f62 0x13dc27a801f0992 0x2f3407e80710982 0x1c007801900ee) (w 0x197437e40258022 0xdac01287fd0d56 0x14cc0a182970f62 0x130427b801f0992)))) (q (q (q (w 0x1dc5e680fd00e2 0x44003800f0032 0x1ff42ff8d94804b 0x1dc02580490462) (w 0xffc3c482328287 0x120421c83bc8667 0xb8c0a18333045a 0x2aec18b868f05c2)) (q (w 0xa5c3d8840b004a 0x7c264853b125e 0x1c426084f709ea 0x6403b8bcd01fa) (w 0x960088007001e 0x354c0a1c0e70fa9 0xb6c0a1422d80ee 0x33418a414380ee))) (q (q (w 0x1dc07e822d0286 0x6d43ee81b30a76 0x7c26480250262 0x130427b829701fa) (w 0x1dc00c8bcd00e2 0x7e0088007001e 0x840f281a9040d 0xd9457485d9025e)) (q (w 0x1c840d581b50fc2 0x1d542a787710ea6 0x6cc01d829b0e62 0x1f346a681a30fd2) (w 0x7c3f9807109c2 0x1c0078019179a 0x39c3ee40258022 0x50e00c81b5019b))))) (q (q (q (q (w 0x81e003800f0022 0xc74116c6df139d 0x8bc3fe86b109ba 0x4bc07280d5077a) (w 0x12c3f4803b008e 0x6d40d181b3012a 0x81c3ea87f3094a 0x7c14d807109f2)) (q (w 0x1dc1898315004a 0x1c0078019179a 0xec11640e58022 0x3194225422d8fd2) (w 0xd4c69387ad04ee 0x1c007869b0d2a 0xc7426e42978022 0x25240ff822d052e))) (q (q (w 0x81c3ea80e50256 0xa6c01284f9094a 0x11c189831506d6 0x1dc03880950096) (w 0x68c0d9801f0fe6 0x2f340d587c1036a 0x1c00780110032 0x254116831c804b)) (q (w 0xb1438383b681cb 0x3941bb87b10f5a 0x1f74003800f06d6 0x1ff2072c0770022) (w 0x1fec6088db10bfa 0x1dc3f087e90c06 0x8b6169825e840f 0x12402280e5040e)))) (q (q (q (w 0x1f740d181b3033a 0x1c0078019036a 0x94093894903fe 0x39603b8011179a) (w 0x107c20d855d04f5 0x1fa44e88db10056 0x81e0d980770fc2 0x17c4103836b052d)) (q (w 0x1ac4356864f100a 0x13843f280e509ba 0x1c40258047094a 0x6ac3e0801f0fe6) (w 0x4a4003800f0032 0x94093894903fe 0x39603b8011179a 0x12402286070459))) (q (q (w 0x7fc07284f90253 0x1f7403b80711292 0x1c0078019036a 0x445e68025024e) (w 0x1c0078142804b 0x943ea8011179a 0x2b3c0078298804b 0x1a6c04e828e81cb)) (q (w 0x1b4c13b84dd059a 0x158c22585330c5e 0x1dd43d685110a46 0x7fc4a480e10f82) (w 0x3c00c804b008e 0x3943ea84a5000e 0x2f3400f87f300ee 0xa2a04ec0250022)))))) (q (q (q (q (q (w 0x112c3178277059a 0x1ebc3d685110a46 0x1f5440083630f82 0x394003800f0022) (w 0x1c341d0409d813a 0x137436e86ad13ca 0x57c22585330d8e 0x143c29285210ac6)) (q (w 0x25c04a804b008e 0x1c00780190612 0x1fcc25280770022 0x143c225401f803e) (w 0x27400f862d0c7a 0x74066401f804a 0x3c5e6801f0f9a 0x4a2012c011000e))) (q (q (w 0x252400e87dd03fe 0x943ea807701d2 0x3c00f87cd09f2 0x445e68071000e) (w 0xb6c07287d4803f 0x351200fc077003e 0x371c00f40258686 0x3c292887c8097)) (q (w 0x12c3ea8011000e 0x4400780070fde 0x231a04ec04b0f5e 0xd8c3e081cb068e) (w 0x3c1848095008a 0x1f5400f8011000e 0x33604e80770096 0x11d429c8bb1185d)))) (q (q (q (w 0x14943e087ad0c6e 0x44003800f0032 0x1c400f84e30fe6 0x2741d1804b0faa) (w 0x268a04ec0cd1002 0x502024c049008a 0x11402387d50686 0x11c0a040cd8396)) (q (w 0xd1c00f81cb008a 0x3c00887c1003e 0x1b142b54129800e 0x1f4400f80010287) (w 0xd7c3f741298252 0x440078007040f 0x8b402587d4845b 0x1eb2116c1291002))) (q (q (w 0x1eb2024c1ff0092 0x3c00887c10eb2 0x9ee116801f000e 0xf442b380a50831) (w 0x1e7c3c3854f16ca 0x1d2414e860b0fca 0x40c37484e90e8a 0x1aec3d985370fe6)) (q (w 0x20142ea8beb1aae 0xdac1c388c313a2 0x8b40668b7d04f6 0xec3e081291002) (w 0x1dc04687e10fd2 0x7c09280710032 0x3c003809d0f9a 0xd140a0403b8022))))) (q (q (q (q (w 0x1fbc0ef835d0faa 0x2540468045008e 0x1c01d8161003e 0x2522038c011001e) (w 0x12c3ea80ef0092 0x1f3401d801f00ee 0x440078007013a 0x13b44da401f80e2)) (q (w 0x3bc07089990f92 0x2540468045008e 0x147c400403b812e 0x3943ea801f023e) (w 0x11428c8998808b 0x7c04b8095011a 0x2a04285844a808b 0x1eb40ff851b00f6))) (q (q (w 0xec1b189491002 0x3c3ee80450f82 0x7c0468011000e 0xee03b80e50faa) (w 0x44003800f10f9 0x1e01d80e50faa 0x1c1d1851f0f5d 0x1e00f80e50076)) (q (w 0x3e1c386d11235 0x193a008c5bb0d6d 0x24c4327401f8bea 0x1162dd84068077) (w 0x1022023c5bb0cd1 0x162432740498b76 0x1c62c7864e8097 0x193a03bc5db0c9d)))) (q (q (q (w 0x177c327408d8cba 0x25e2f2864e812b 0x91204ec5e30c9d 0x16ec3f140a58b76) (w 0x3962fd864e819b 0x193a081c5f70c9d 0x17f432741298d66 0x8b6358864e83bf)) (q (w 0x193a122c6ab0c9d 0x164432742418482 0xa5e32b864e84f7 0x193a18bc6630c9d) (w 0x100c327431d8cbe 0x8ee11d864e8667 0x193a1d0c5dd0c9d 0x27a4327423f847e))) (q (q (w 0xffe570864e877b 0x193a201cb170c9d 0x2bec3274407968a 0x104662d864e8813) (w 0x193a20cca970c9d 0x2d3c327443998ce 0x120652f864e8897 0x193a26acba90c9d)) (q (w 0x356c32744f596de 0x160e51c864e8a6b 0x193a2c4c8fd0c9d 0x35f4327458f932e) (w 0x16fe562864e8b23 0x193a121c2430c9d 0x36e432745c58bd2 0x176e6d1864e8bab))))))) (q (q (q (q (q (q (w 0x193a2eec9390c9d 0x34a432745df9b6a 0x17862f0864e8bc7 0x193a2f2c5f90c9d) (w 0xda432745e999da 0x16562ca864e86d3 0x193a2facc730c9d 0x16ec0d0427f84fe)) (q (w 0x17de2dd86548343 0x193a2fcc6170c9d 0x16ec0fd45fb911e 0xb762dd82dc83f7) (w 0x1be22ddc5bb12e9 0x13622fec661071e 0x123c62a45ff98a2 0x111c6c246178c0e))) (q (q (w 0x1fbc00e87cd0dae 0x1f7c3f7835d000e 0x19262ad888a8c6f 0x193e42886351c29) (w 0x18dc1738a350f59 0x1dfa31bc3a30c9e 0x1b7c00084470c92 0x1c1d186371026)) (q (w 0x193e0708c208c93 0x158a32ac4e109a5 0x220a0bcc53d02f2 0x329c04f465791a2) (w 0x24dc137834f069a 0x54c55b8b010526 0x1c22b846300ea 0x197619d8ce8869f)))) (q (q (q (w 0x27a32fc007137d 0x1c4e5409f800e 0x19a60038a168cc7 0x283a355c00710d9) (w 0x1c49d46b1800e 0xe7e003839e8d67 0x2c6a05ec0070179 0x1c5ae46b7800e)) (q (w 0x10ee003843a8e4f 0x179a15dc0070575 0x1c1e545e7800e 0x111e00384468797) (w 0x1112398c00713a9 0x1c1e64445800e 0xf1e00383c6879b 0x2d623a4c007156d))) (q (q (w 0x1c45f4753800e 0x1d660038aca8eab 0x317a3bac00718c5 0x1c58c477f800e) (w 0x1e260038cc48f0f 0x327a3d4c00714e1 0x1c46647af800e 0x164600385908f93)) (q (w 0x176a2e2c0070b89 0x1c6d445db800e 0x1f560038dac8fa3 0x331a3ecc00712b5) (w 0x1c03147dd800e 0x546003815080c7 0x27c23f0c0071549 0x1c0f047e3800e))))) (q (q (q (q (w 0x1f9600387f683c3 0x369a195c0070655 0x1c38d47e9800e 0x15be003856e8e37) (w 0x258a0b3c00702cd 0x1c48e47f3800e 0x155600385548fef 0xc1a09bc007026d)) (q (w 0xd044c14007800e 0x9cc1438190860f 0xb4437d47fb8026 0xbcc13c82368ffb) (w 0x9e60288ad2846f 0x1e4a1b4c33f06d1 0x164808919000a 0x197c3c9c10d0651))) (q (q (w 0x229a1d5c3470756 0x1648c80050e1a 0x1fda19ec33d000d 0xb4c3f247f7871a) (w 0xee2400c3470fcb 0xe243ea48058d6e 0xd1c169833d0766 0x14400881e867b)) (q (w 0x168c59c88da8713 0x2b04133857f07aa 0x18fc14588df0976 0x7fc4e9891510ba) (w 0x1fd446088ed1292 0x198c1aa47f585a6 0x1fd607487f490c3 0xec197804d1725)))) (q (q (q (w 0xee12081290bc6 0xb4c3fa83571121 0xe2448080051232 0x246431e8e0a865f) (w 0xd5e48080ef107e 0x26a1c4c2170031 0x1648c800506ae 0x149c09c838913ed)) (q (w 0x20fc42e82870a26 0x207c4b6890b06ba 0x1448088a7003a 0x2462002c919065e) (w 0x1b72197c0050e46 0xd5e386863f189a 0x69c53f4389914e 0xe220d3c133025e))) (q (q (w 0x160028919065e 0x1eaa197c7d50291 0x197c1d8438989de 0x18b414b867c8bc7) (w 0x18f60ef870d05a6 0x1ea2002c00510b9 0xe0453c83b5057e 0xafe19d86cb194a)) (q (w 0x217209fc341027d 0x1c8e0028879146a 0x1c8c00282e710f1 0x1c8e27083bc800b) (w 0x1bca3d4c1df0139 0x138c21147ab811a 0x1fd619988028847 0x2b9a436c1c30cbd)))))) (q (q (q (q (q (w 0x16341e6487d868e 0x12425284be9117 0x176c0338404911f 0x16ba448c33f04fe) (w 0x181454345af83aa 0x22fe0948ce89143 0x230636b8d770415 0x212463ca7b0009)) (q (w 0x1d43f382890c32 0x337400c408590ba 0x186642e82870033 0x21741648c65010a) (w 0x21600e8901118e 0x231c04282170c31 0x21642e801d1202 0x32620fcc2f103f1))) (q (q (w 0x42450a46198c0e 0x27c3f48a32918f 0x233619f88c69193 0x21440f85d70009) (w 0x2174317816e810b 0x5bc3f3801882df 0xb14002811f1202 0x21e442e8287114e)) (q (w 0x6604288a7027e 0x1400c8363107d 0x6240c389e6800b 0x1462188788033) (w 0x1604288a710ba 0x1552042c2c512a1 0x23542ef413f9946 0x2a3c4e1416f86de)))) (q (q (q (w 0xaea1b7c7d5047a 0xaec14445558502 0x175e36b8b068577 0x1daa2efc75d0c4d) (w 0x10861af85d70842 0x372c1ae8525100d 0x10840008825104e 0x1d76292805c8baf)) (q (w 0x743ae85251211 0x148c643475d8bae 0x742918906903f 0x32143438c6c904f) (w 0x23ac1b98cb70be2 0x182446582f716ca 0x2384270867a907f 0x158c48884a5107e))) (q (q (w 0x209c006897d0ace 0xa1c31b8511177a 0x218c00e890719ba 0x175c4938005036a) (w 0x1d76210875d0002 0xb7617682dd06fd 0x35ec1b88231145d 0x20f42c482dd11ce)) (q (w 0x22cc549897d1ba6 0x2c1c15b835d0a1e 0x7421082f700ba 0x175c0da8bb5177a) (w 0x1d74721875d000a 0x7fc16489ba80bb 0x162416e88831292 0x21344be889b114a))))) (q (q (q (q (w 0x141c345882f0356 0x1dac29085250a1e 0x174456880f115e 0x17600080050842) (w 0xb76235846f0b91 0xf9c33284eb111d 0x108600e88e506ff 0x20da2ebc3711bc1)) (q (w 0xd7c1ae88f70a3e 0x26b42d688228ccb 0x300c332889f05a6 0x16b630184f100ce) (w 0x2152332c2d310f9 0x2152345c067134a 0x1a2e345875d8592 0x6740d586ab106d))) (q (q (w 0x1423684690aca 0x78c44f88fb102e 0x78e002868b102e 0x741108167113d) (w 0x16b440b837f11ca 0x1720b3c8fb03c6 0x205c6c3889f0842 0x16b4332800083c7)) (q (w 0x59c36f89ed03c6 0x17442f8822b11a6 0x180c237846b05ba 0x23c42f682dc8003) (w 0x180c60f40018002 0x43438ba682cf 0x88664188f683c7 0xd7c44f81d30d55)))) (q (q (q (w 0x227a1bfc51f11ee 0x20dc1ae83630442 0x78c47d885506fe 0x6000857d11e2) (w 0x120f1c01d11c9 0xb72000c00117ba 0xdfe26382218d1a 0x11ac23485ef138d)) (q (w 0x16b62f989c68843 0x359a2e8c4d510a9 0xb4c13481bb0a16 0x23941ab88548377) (w 0x23c42f9841707aa 0x11ac234863d0376 0x2f7400289ed03be 0x145c47241bb8002))) (q (q (w 0x23a442b8817003a 0x3784344836b098e 0x227c2eb8889174e 0x11ac4f68bb30376) (w 0x6ee5ee800508da 0x2342408d610df1 0x78c40b42698e0a 0x78e38285c5090e)) (q (w 0x1a7411f8411013d 0x78c20283ff013a 0x24fc13486b1113e 0x6ec47d808d0e0a) (w 0x14205800103be 0xccc04b409d97ba 0x1c344004097845a 0x5400687a08377)))))))) (q (q (q (q (q (q (q (w 0x1c2c02e41e3802e 0x118c60a405d8dfe 0x198400783e484d3 0x328c34d81cf10c2) (w 0x1c1c3ba85fd0da2 0x12007c6ab03a6 0x74c002435789d6 0xf96384800483a7)) (q (w 0x121ffc70b0009 0x13b400244878a2e 0x13b6387800489d7 0x1228bc51f0009) (w 0x73400241d183a2 0x146628c8004839b 0x1228fc7050009 0x146c00244838906))) (q (q (w 0x147628e80048a37 0x1228ac5150009 0x15340024485890a 0x152e2a580048a9b) (w 0x122a8c5510009 0x15b400245698ad2 0x122e24580048adb 0x12246c48d0009)) (q (w 0x15d400244918922 0x13c627880048aeb 0x12272c4e50009 0x137c00244e789ce) (w 0x7660ec800489bf 0x12284c5090009 0x142c00245738ae6 0x143628680048a17)))) (q (q (q (w 0x122a4c5490009 0x71400241c7838e 0x76e0ed8004838b 0x120ebc1d70009) (w 0x156c2ab40058af2 0x15662ad85588aaf 0x13da249c55b0925 0x156c29444f78ab6)) (q (w 0x14ae2ad852a8a53 0x13e20eec55b03b9 0x156c27944f98ab6 0x156e2ad871089e7) (w 0x2cea02ec70d00b9 0x2442b745798c06 0x171638385fc8adf 0x1ff22ebc33b000d))) (q (q (w 0x13a43fa41d583aa 0x16be1a385ae8bfb 0x199200cc18b0031 0x23c0f0463d8c0e) (w 0xdbe1a3836e83c3 0x47a0bac17702e9 0x77c01d41778746 0xf860d583e08077)) (q (w 0x27c32f831d0d05 0x1a2e28581e28ccb 0x10b421584550019 0x9ec11d80968857) (w 0x143c2ac8486812f 0x11ac23485ac8477 0x11b4110847684f7 0x11562f888e90443))))) (q (q (q (q (w 0xdfa23bc48b0d09 0x8821bfc46d08d6 0x146c34542218be2 0x2f745d9841317ba) (w 0x195619986548827 0x1024345c9ed11f5 0xdfa110c2210826 0x9fc444437f8be6)) (q (w 0x13344f680fd11f6 0x884478827f86fe 0x23a440b88d3080a 0x11ac26f84eb06ae) (w 0x26221bfc41308da 0x11a42638417092a 0x17cc204c46d08d6 0x2f8c34546ab86fe))) (q (q (w 0xbe4116850903c6 0x22404380830d56 0x145421a84330862 0xbe646988f10826) (w 0xa5c05e86f90d15 0x1428481e30b32 0x145417c80e50916 0xb7217cc41306fe)) (q (w 0xdfe2f682dd8afa 0x27b217cc8f105f2 0x14240f146ab8826 0x14541f3860114ca) (w 0x1ab422a42f985f2 0x14240f18be3048a 0x234c28a86ab11f6 0x8743ac42f985f2)))) (q (q (q (w 0x15e222ac09d10e2 0x23ec2a5820b1ace 0xd1444f881713da 0x104c17c83370682) (w 0x274438821d0c56 0x884474409d8c06 0x82e20584df099e 0xbe4105809d08a9)) (q (w 0x13f428a81e2813b 0xf9c3008a650417 0x88404e88d28443 0xb04201409d85f2) (w 0x1aac47d855105ba 0xbe404e88f10916 0x88420488d28443 0x9fc469422191d2))) (q (q (w 0x13ac1ab84cf102e 0x11b423588e90442 0xbe404e88f10826 0x153435588fa8443) (w 0xbe2110c2f90442 0x1544345420b8416 0x82c14b86830582 0x17cc2f688d30916)) (q (w 0x23c420982210bd6 0x23ea04ec2f9013a 0x274105c6ab0a3e 0x2f74105409d97ba) (w 0xccc27284248417 0x27413d88e48443 0x100a13dc5d111e2 0x234c345820b0eba)))))) (q (q (q (q (q (w 0x122a13dc41304f6 0x234a13dc27b17ba 0x11ac234827b0b5a 0x1744478809d11ca) (w 0x9fe245800484f7 0x9ec000833910e1 0x12340ed800485bb 0x1adc11e84ae85f3)) (q (w 0x7444f82f90f0e 0x1ad419b82dd102e 0x82c04e88e505ca 0x139413d800110e2) (w 0x120c0e3800485bb 0x1b3c26b81e30236 0x23ec37b869f0d9a 0xb74272820b0d56))) (q (q (w 0xee4087865e83c7 0x139403381d90292 0x100e330809e8673 0x78c34f84d7022a) (w 0x23ec35686f70df2 0x21c41a083390d56 0x139417c827b0002 0x1ac434541158416)) (q (w 0x82c20982f9022a 0x2554040411589ca 0x205c13d800110e2 0x78e04e88e5003a) (w 0x2f542da83e30a5d 0x29403182e90b1a 0x18144c982650542 0xb742728413043a)))) (q (q (q (w 0x7440b834500ce 0x4438809d11ca 0x227c0f188fb04f6 0xdfc13d4063822a) (w 0x4540318bd6822b 0x10c404480870106 0x31a031c4350866 0x7440b84e7180e)) (q (w 0x234c2108bd7008a 0x21c04e88e500c6 0x20c04484310866 0x9ec0008871086a) (w 0x11ac61b8c68822b 0x17c4000887108de 0x239413d842117ae 0x10c42198087013a))) (q (q (w 0x227c21a80830112 0x603188d3022a 0x104c000854d0d15 0x11b404e88e503ee) (w 0x71c04f400188d6 0x65ee800080c7 0xd0438382d30765 0x744264083870e)) (q (w 0x1bc33140879012 0x1a3c18685448113 0x5c0068648813b 0x219a08acb79002a) (w 0x25a20f1c53319ae 0x453f41f78002 0x9ee00087128417 0x1e42150c0010e41))))) (q (q (q (q (w 0x404542dd8002 0xc3600087328117 0x1cea19cc0010a9d 0x43cb437f8002) (w 0x104e000879e8813 0x189a210c0010e3d 0x44c644258002 0x10ce0008bc28863)) (q (w 0x2e2a21ac001139d 0x463e44558002 0x6e600081b888d3 0x6921bdc00106f5) (w 0x45f041a58002 0x11b6000876888d7 0x36c2237c001187d 0x44ce44838002))) (q (q (w 0x12be0008942891b 0xf82267c0011729 0x43e143e18002 0x69e00081a689cf) (w 0x21d2000c0010bbd 0x266c122452f8f32 0xf7c3c082dc8a9f 0x8b425286548b5b)) (q (w 0x177e12287aa8ba3 0x189e0ed82d7076d 0x13b40ed81c70cc9 0x199628285588cab) (w 0x1a2e36986d5116d 0x19fa347c2c10d05 0x97a34fc6850dde 0x181c23b46ab80ca)))) (q (q (q (w 0x1ac6154809e88ef 0x1bbe320862f116d 0x15d624885751009 0x19f2382c4910009) (w 0x76c04f47098c0e 0xccc589470b838e 0x62c358470f845a 0x62e149828b0162)) (q (w 0x2972358c54d09a5 0xb2412e47118592 0x85419b824103be 0xed40e3865e8e27) (w 0x1c861a0871f8766 0x1cce35b81db0bad 0xdac39dc0a10905 0x181c16985988eb3))) (q (q (w 0x1da635b83b28ebb 0x122ddc2d50b75 0x153417c85c500c6 0x35fc42c40638916) (w 0x1dae2a585de85f3 0x18a3c8c66306a5 0x17c4612406389ca 0x164408485e08f2f)) (q (w 0x178614e84428b23 0x10e60ef82410871 0x1e662f983d517e5 0x225a3cfc56f013d) (w 0x294422147a18446 0x17245258181053a 0xf543078b031572 0x15d20c0c3fb0afa))))))) (q (q (q (q (q (q (w 0x2c8c3c3444389da 0x1e5a2bac6b50d6e 0x27822e4c60d0c16 0x2c04678460d8c0a) (w 0x1d240b8834b02ae 0x1bc1c18775070a 0x22021a5c8af0cc6 0x2e5c67840b98172)) (q (w 0xa2c03a82770f62 0x1d261438a890526 0xa1c0aa834f0f61 0x15543f98170869f) (w 0x55c1a78cf08aab 0xd441428554869f 0xa161d1834b069e 0xb2c33182c50e91))) (q (q (w 0x2240b84285850a 0xa142318cf10fb2 0xaea044c34f0e36 0x2c843d88075042e) (w 0x22421f844904ee 0x3dc6844089850e 0x56404f42859186 0x211a15dc2f510c2)) (q (w 0x2261b188650112 0x22fa162c48507e5 0x2652165c33b0482 0xa745c2434b89da) (w 0x1ba418880a10c16 0xd3e1b5866315d6 0xeca2aac4ed0e65 0xcec169855509da)))) (q (q (q (w 0x71c32f83b28aab 0xcec38685d70e66 0x1cce02e8c2e8e37 0xee23a4ccd5090d) (w 0x157a3bac4ed03b2 0x11f42af40ab8156 0xc44263829d0b8e 0x3fc34486c30d82)) (q (w 0x24ac50d86ed1492 0x14e42608bfd1bfe 0x21bc421887a81ff 0x203a23ec8751016) (w 0x3514361c341068a 0x202c0dd88688ddb 0xc12376c6ed0f0f 0x7ec35480d10f12))) (q (q (w 0x1b2c173883906a6 0x3fc1b886ec8f13 0x174617884c8ddb 0x26c316872a8f57) (w 0x1eac0dd881b0e1a 0x1bb607f83710dda 0x170634385c117e9 0x1cae02e8c1f1151)) (q (w 0x1c340dd8c1f1041 0x2ab4407472b8e56 0x1e1c1738789018e 0xc842f585ed0e56) (w 0x3774185830f0b82 0xdc41b58539149a 0xc24260801101fe 0x4637684970dbe))))) (q (q (q (q (w 0x131a063c4c50641 0xc8629c868d0b82 0x1322063c0c70629 0x2fd2185c6910616) (w 0x133418a86890b8e 0x4407e830b0992 0x1ea2008c0ff0a72 0x13243448bf50c96)) (q (w 0xc2c18a822b0022 0x3f426683f901fe 0x182c32940118a72 0x11d623a8948898b) (w 0x2282055c0ab0ac5 0x38441db44c7843e 0x1706407870d05a6 0xdc41b580110376))) (q (q (w 0x348a376c53901fe 0x442e086ed0f56 0x14e407f836b06e2 0x133406b8bf48023) (w 0x12423e80fd0616 0x1aec07f85390982 0x28ea06bc01110fe 0x35c025810307d6)) (q (w 0x102c008887f0962 0x2ac5c440d78b2e 0xc2c6ee8dfd1862 0xddc1bc8539092e) (w 0x1e72081c6bb01fe 0x18a43d980ab0c4a 0x3fc1bb83790a72 0x40c43a80d710f6)))) (q (q (q (w 0x1f4c008887f0816 0xa8c21840d790d6 0x157c0b1860b08f6 0x14e42b18cd30f66) (w 0x366421841038d76 0x182c0dc847b01fa 0x1ecc2b180ab0abe 0xddc1bc83710a72)) (q (w 0xddc081816381fe 0x1aec5fa80ff06f2 0x21ac3e980d710de 0x11c206bc01110fe) (w 0x2d2c41242a38686 0xd540a9865f0546 0x1a24456884505ce 0x14e45fa8cc90d72))) (q (q (w 0x3fc1b8801106d6 0x22640b188ac8547 0xa8c00883710fb6 0xa8e6a2834101fe) (w 0x3322049c9830125 0x37d42608dff0206 0xd0445641038a72 0xddc1bc83710206)) (q (w 0x3514151801101fe 0x16f42e380c68207 0xddc1bc8b890642 0x22b2063c5390616) (w 0x31c26642a381ce 0x31e29c80fd081a 0x40c1518cc90d86 0x3fc1b8801101ae)))))) (q (q (q (q (q (w 0x40e06b8d450a72 0x171c45a86090ca5 0x22c34487bd17ea 0x103456a84c9099a) (w 0x209407e8b4d0f16 0x3fc1bb83790a72 0xc2416d8bd90022 0x58c06342a38206)) (q (w 0x2f640088ba501fe 0x33241b1830905b6 0x31e08185390546 0x14e40b1c1b90ac5) (w 0x2ac1bb837906e2 0x14e418482db17b2 0xa8c1b180c701fe 0xd1c6a040c78206))) (q (q (w 0x6e2151c1cb0373 0x2ac0b1430b86d6 0x4418588ac82c7 0xc2e06380ff06e2) (w 0xd1c0ef823f04b9 0x1cfa1a1c1ff0586 0x23841fd8545061e 0xd0c19083470c32)) (q (w 0x211423a81ff0586 0x40c29c81cb0faa 0x3fc1b888ad018e 0x58a008c30b0022) (w 0xde41bb830917b2 0x441b180ff06e2 0x40c16d80c7024a 0x1b0430840118a72)))) (q (q (q (w 0x174617882881ff 0xdac14286628587 0x2c1c0ec8829144a 0xa1622080110586) (w 0x1022161c4ed1a7d 0x674161430b8fd6 0x283441788c306d6 0x201c07e819b1056)) (q (w 0xcc2187c011050a 0x277c10b87551602 0xa2a190c26f04be 0x196c190866b04b2) (w 0x20a413783510566 0x189c1d981c7013e 0x13427682d30586 0xdac115830f0262))) (q (q (w 0x28344618ad5105e 0x201c07e819b1056 0x1462142c011050a 0x724298430f8022) (w 0x303435983990736 0x252c04043218da2 0x349a1a1c01d0962 0x71404f440d872e)) (q (w 0x114420b447183ae 0x1ab4358445388a6 0x132a23ac4df094a 0x11f61fd85450d1a) (w 0x1ec22dec4fd0aad 0x17063e287a51c8a 0x18412d83230281 0x4dc19f83b10d6e))))) (q (q (q (q (w 0x43412781408b8f 0xcfc2e3865f0756 0x18463d45c7826e 0x196e35b83b08c23) (w 0xdbc12d868d80c2 0x196a1d5c33f0756 0x171c0a48061049e 0xeac11e87d5067e)) (q (w 0x171e19183b0849f 0xcfc086865f0faa 0x93e1d5823d049e 0x93c2eb886d06dd) (w 0xdbe34385ca849f 0x1fa1d5c60310f5 0x1adc19445d788ca 0x93c19f824900c2))) (q (q (w 0x270c3ea81408493 0x270c197465b867e 0x92c19f8ce8865f 0x6ec4704687849e) (w 0xc9409b83b08d63 0x1a1c34c865b0202 0xc961278257067e 0xc92343c1090cb5)) (q (w 0xc9235cc24f041a 0x1a1c35c87a5043e 0x52a192c24f11ae 0x216a35cc1d909d6) (w 0x11463c833f1c8a 0x1b0e165824f042e 0x17865f285e11855 0x1fdc10b86c310c9)))) (q (q (q (w 0xc9419f86b9049e 0x1ae410882ca8d87 0x82442d46b9867e 0xc9412786b90f8a) (w 0x1a1c165804518f2 0x1fdc43246b98d86 0x1ec2376c24f0412 0x1b0c35c86ed0fee)) (q (w 0x39142aa46878d0e 0x2aac51688ff1212 0xb2c19f82f10212 0x12442eb81d48d73) (w 0x1dd427686b70efe 0x23fc3fb89091c8a 0x1f340f9820914fa 0x92c12b82cb067e))) (q (q (w 0x110c37d41d5849e 0x7643ba814b0d6e 0x44448488ff1c8a 0x754019865b0fee) (w 0xcfc19286870d72 0x93c12582570596 0x7ce19f832e83ab 0x1e4a0eac60703a9)) (q (w 0x171c13142578716 0xcfc32d810d0cbe 0x7560ea89c10faa 0x8f43ea82470ae1) (w 0x2c9a123c381049e 0x91c19f82570cbe 0x52a09bc137064b 0x4dc19f832f83b2))))))))) (q (q (q (q (q (q (q (q (w 0x15c623388e28887 0xa9e2b88e45054d 0xace3ea83ad0565 0x98c19e86710296) (w 0x91c19f82570cbe 0x95e12781f1026e 0x170410b82a710b5 0x93c0ff863d0fee)) (q (w 0x42407b82470596 0x95c0ea844303e6 0x1f02123c137067e 0x87c3ef87c5161e) (w 0x52c0e58247043a 0x7cc084833f049e 0x4de12b81d5026e 0x4de09b81110cb5))) (q (q (w 0xcfc12481350d19 0x4d6127813704aa 0xb0408683950651 0x4de19f823904a2) (w 0x214a0eac23d013d 0x16c65c41f38592 0x8e4104825c848f 0x7cc42982470f4a)) (q (w 0x82442941f3867e 0x83e499820e8493 0x9243d2821710a5 0x238431f87e68493) (w 0xb241ae835f106a 0x93e09a889d10a6 0xd7c41a852511c1 0x946471808106ba)))) (q (q (q (w 0x93e107824f10dd 0xbbc48782d51a6d 0x92412787a504a2 0x7cc301820f10de) (w 0x7ce09a889d024a 0x27a107c2b91c4d 0xcb2124c1591426 0x27c06983950d32)) (q (w 0x34e1788a130492 0x360a124c395013d 0x93e50a856f0032 0x94609a835d1149) (w 0xcfc1288d7510ed 0xd7c292891084a3 0x229409285970102 0x94441e8913026a))) (q (q (w 0x276a128c16d10ee 0xd7c42d891100ba 0x9444868255914a 0x94609a816d10ee) (w 0x30665a80c11929 0x28a12bc4910185 0x94419f82ef0472 0x34942318d78854f)) (q (w 0x1b410b8df30526 0x216c0b68a7516d2 0xbb469b86d1072e 0x43415388cd0f8a) (w 0xcfc09a88a5142a 0x385c415416d84a2 0xa9e02e834284a3 0x285415cc56f0281))))) (q (q (q (q (w 0xe5466f809f00c2 0x1ad419f811110ae 0x220450280808223 0xcf60b0835d056e) (w 0x173215cc0610571 0x4440b6434387f2 0x1840eb81488223 0x2d0c6b582b68293)) (q (w 0x284c6b5416d8122 0x9221d6c33f056e 0x5b41d68217041e 0xcf20b6c33f00b6) (w 0x27c030856f0ef6 0x28545b183950fbe 0x110e19f81251056 0xcfc1ca8251013d))) (q (q (w 0x15be1c9844302c2 0x284c1ca8e17013d 0x5b419f856f056e 0xe543cf814082db) (w 0x8f419f87df00b6 0xcf22b7c16d0472 0xadc50a844300b6 0x15c619f812502c2)) (q (w 0x5140a0806709e5 0x15c441587e909e7 0x8f408884c1067e 0x12a4089457182da) (w 0x9446b5809f0fbe 0x15ba089c33f1056 0xadc50a84430012 0x8e42b8811302c2)))) (q (q (q (w 0x5b619f816d047a 0x2202127c33f049d 0x173a221c11112fa 0xfec0c686fd0c96) (w 0x15be35785f10222 0x15c61f7821f0071 0x2c42b88ab910f5 0xcb4350856f1b06)) (q (w 0x13bc43784430d5e 0x8ac02d8141028e 0x5b42ea833f0652 0x34a221c1af0222) (w 0xbc419686af0572 0xcfc4e484430fbe 0x130427942b982da 0x93c221c33f0222))) (q (q (w 0x110a127c16d0572 0x93c41581130fd2 0x5b44e48329047a 0x1abc66f4113867e) (w 0xcfc09280811102 0x1abc233888082db 0x2c442f4424f90ea 0xae6260840510de)) (q (w 0x87c06081d504c1 0x16444ff80490fbe 0xcfc15c80670c0a 0x42407b81110982) (w 0x5b404f40c1821a 0x44c43a80c1021a 0x7cc2f7818082db 0xcfc18f832b1122)))))) (q (q (q (q (q (w 0x43408487d30982 0x44c08880c110f6 0xdc3f041d59102 0x17b40c0886f0c2e) (w 0x130419f88910092 0x220443d810d0fa6 0x21d408880c10102 0x5b404881250226)) (q (w 0x42419f8a8d0fbe 0x44c08880f7049e 0x5b419181d482db 0x44c09280c10102) (w 0x103c69b40c190ea 0x35c20b6c6af073e 0x1842f0825b0c16 0x14cc29d816d0142))) (q (q (w 0x8ac61584cd0c96 0x22441608ab907f6 0x1f4c260833f10de 0x21ec089810d01ee) (w 0x181c08885eb0dbe 0x1f7c11c89cc8303 0xcfc2778a61085a 0xb5413141d580c2)) (q (w 0x7544378ab90456 0x424260833f0092 0x21ec08880c10226 0x130444880c180c2) (w 0x6040888113021a 0x291c2de816c83ab 0xe7c54687df00b6 0x1abc0c081d5013e)))) (q (q (q (w 0x42408884c1067e 0x98a0b6c113021a 0x60611e833f0582 0x21bc3ef8e450485) (w 0x604033805b080a 0x60608884c1067e 0x7561b48e4513d5 0xcfc0c082ed0726)) (q (w 0x2204089810d0212 0x7520c0c11102da 0x1a2437582ed06d6 0x44c07b833f0992) (w 0x4440b688810a72 0x5b406085da82db 0xcfc0c0809f00c2 0x1f7a060c113021a))) (q (q (w 0xcfc160813712ce 0x8346458d3682db 0x5b20c0c33f05de 0x42408680c10c06) (w 0xeac0c040c18226 0x1abc2cb81f90fbe 0x1a7a089c33f1102 0x165c1d582c10c72)) (q (w 0x60403f80c28303 0x58424882c1140a 0xcb403081d704a2 0xbc408489ef1a6e) (w 0x1abc08982390fbe 0x1fe060833f1102 0x524275833d04a1 0x30419f812500c2))))) (q (q (q (q (w 0x34c3ef41138dbe 0x165c19f83ab026e 0x5b203fc07f0226 0x1fc084810d0756) (w 0x4341d6407f8b2e 0xcfc1d58a0502da 0x1fc02d80090b2e 0x73410782b680ff)) (q (w 0x31c40a581d7013e 0x34e19f80c109d6 0x7340698217056d 0xcfc06084eb0296) (w 0x1f7c08282b681a7 0x52c08481cd01a6 0x13ac19f814718e2 0xfd44d940d38182))) (q (q (w 0xbbc104826d03fa 0x41604c8669047a 0x4143ef84a918dd 0x13ac03f8519056e) (w 0x34c02d80670182 0x4340e28144820b 0x34c0308105013e 0x34e06084eb067e)) (q (w 0x20444080c10a3d 0x41603f812501a6 0x1bd437b85510805 0x30469b839f0d42) (w 0x34c04088810d5e 0x416082807f024a 0x21bc1fd8ae50281 0x12406183f70c2e)))) (q (q (q (w 0xcfc44882c10922 0x44443a84970982 0x49406980811102 0x75c030808f00fe) (w 0x266a03fc0c1020a 0xb2430c40c1879e 0x96c0a880688187 0x62400480130452)) (q (w 0xca41dc811d03b6 0x11cc4f240138676 0x4161768ce901a7 0x44e08b84df1309) (w 0xee208ec48f03c1 0x1220a4c4ed0e16 0x128a024c42f09c2 0x20220b6c0cb01fa))) (q (q (w 0x2eec4244181826a 0x71631886428313 0xd140908cc30531 0x4866bb8d450736) (w 0x2bd437e85bd0a31 0xd541a9815303e2 0x75636882e70242 0x75e29185f916e9)) (q (w 0xb9c28881d5094a 0x7c42ab8cae83ab 0x1b441aa835302a6 0x2022090c12103c3) (w 0xe1c42683451182 0x355c43141f19a8a 0xa620f9c5250a32 0x35dc42541fd8952))))))) (q (q (q (q (q (q (w 0x65c2ac8518841f 0x129419983bd12e6 0x21940f9885b09c2 0x17da0eac51103aa) (w 0x8a60f9885b1316 0x12fc25281f103c1 0x146443185f7079e 0x2fe411488650a4a)) (q (w 0x75428882e703fe 0xb9c090886483ab 0x48627083570a22 0x216c09080c7041d) (w 0x7541ab84ef09c2 0x4860f9885a818f 0x36cc14c41d589c2 0x2194292886303e2))) (q (q (w 0x48443241d583aa 0xf3c2fb854f045a 0x7545fc8c4510be 0x402063c1ff018e) (w 0x75610e80c703fa 0x75a0f0c52316e9 0x20220ebc511048a 0x75c1fd841d068a)) (q (w 0x4844328d771096 0x3514173885b03fa 0x18da090c0c710a6 0xd6442681550436) (w 0x1aa40fd81f50e2a 0xb9c36886ad03ae 0x12720ebc809094a 0x14dc328843116ca)))) (q (q (q (w 0x2bac374862302f2 0xf4c29288630d76 0x213c3e7899b14b2 0x784038875083e3) (w 0x75c43281f1045a 0x129427184df1012 0xb9c0ff885f0242 0x75406388530a22)) (q (w 0x2dd42688b5a80e3 0x4ec28c852309ee 0x1eb4254815512ba 0x7540388213044e) (w 0x35141738511018e 0x47c38d886280e3 0x22ec32740c78746 0x1ad42958809087e))) (q (q (w 0x22ac42d87b51432 0x25b417686cb0702 0x218c0b080ef018e 0x31e42c83a3023e) (w 0x217c40c81a905b9 0x12ec0ff83cf0522 0x1f3c07485d91742 0x6045be8609109e)) (q (w 0x20a4289852716ea 0xe8c08f8863018e 0x2122063c84910b2 0x163430641219aee) (w 0x25e07280968277 0x1df20eac21317e1 0x2dd20ebc6c50dfe 0x1c456741e18a42))))) (q (q (q (q (w 0x2194292808083e3 0x213415b8b73024a 0x7a439b41f385ee 0xe5c051840d1442) (w 0x29040f986af157e 0x21345b982b70d96 0xcfc176812105ee 0x28e2cb81110982)) (q (w 0x7e459e84f51915 0xcfc094801f0482 0x27fc10f87ac803f 0x7e459e80611916) (w 0xcfc4ab41e9867e 0x284c124832883e7 0x1eb4106823683eb 0x7d40868109013e))) (q (q (w 0x7a434b8a4303e6 0x180c051885f067e 0x217a086c0a310be 0x1eb20f4c0a30c06) (w 0x12da0f9c77b14da 0x16140f9885914ae 0x150426185450af6 0x11f47228e2308e2)) (q (w 0x484184884f0f9e 0x7c088833f024a 0x8e411580a310be 0x7e0f4810d047a) (w 0x214c5b9805d0379 0x28c42f8121003e 0x1eb416a8966803f 0x7c43288c71a6e)))) (q (q (q (w 0x217c086823903d2 0x7e176833f0146 0x2dcc02e89fd1bc5 0x7c0438121109a) (w 0x218c0078b30803f 0x28e42c801f03ae 0x43605187b310c9 0x114c212853f1b25)) (q (w 0x75e42783fb0b92 0x192c33f84790abd 0x188435d8bf50a72 0x7ce276847683d3) (w 0x7a442d86b5031d 0x181c0f983631052 0x7c1d189a90c42 0xd8c0c7882883d3))) (q (q (w 0x4a0c7c6b5003e 0x2e1c2cb84ed0456 0x216c1fd81d71c8a 0x7a442985f1031e) (w 0x4d44d4833b0bf6 0x7c17b83a3021a 0x7a009c0a310ca 0x4c431805d057e)) (q (w 0x4c1c0801e8027 0x2f0400f40138242 0x43638688628147 0x7c00984b1018d) (w 0x13b438f40a38146 0x48614c8848818f 0x7c0c485d90025 0x7c0c080a303fe)))))) (q (q (q (q (q (w 0x165c19384ba8027 0x28e1718be8803f 0x60624584f10009 0x21a0c4c00f16e5) (w 0xb720c7c0e71b8e 0x47a0ebc6bd0d7e 0x63c42486d71bae 0x6260c48848831f)) (q (w 0x1be4240854d0809 0x7a628f808d03be 0xbdc1b181891051 0x13b442641898dae) (w 0x20a4187886483eb 0x4c42583630312 0xba45cf41f990c6 0xd8c60c884883f7))) (q (q (w 0x163417986a883fb 0x84e3af82a0841f 0x219410581d71a69 0x62410081a90aba) (w 0x213c3e789490266 0x212c07c82db0e9a 0x280c2b1421b8026 0x62431186d910ca)) (q (w 0x1f3c10085810b4e 0x876009884b05b6 0x34d429b846b08d1 0x82c0eb818910ca) (w 0x49c10e87190e3a 0x213c3e780f90436 0xb6c3a685f30962 0x139a093c0131096)))) (q (q (q (w 0xb6c3a680510256 0x1b6c31284088257 0x1a4c250821b8c52 0x1d8c35d82330afa) (w 0xa6c1bf808b086a 0xc041af88c30f1a 0xc06a8d6901f2 0x8bc56a421d85b6)) (q (w 0x1efc38b8127098a 0x33241bf830d0256 0x157c2b18d3515d6 0x5e43128a030156) (w 0x4435d86290db6 0x216410e82db0e9a 0x213c009884b031e 0x13c20d41278f9e))) (q (q (w 0x1004170871908aa 0x19443c28d690622 0x14dc37482dd053a 0x17cc0088b8506ee) (w 0x4ae0c98664809f 0x502016c02d00f9 0x3c432407d8382 0x4c425885b0022)) (q (w 0xb2007c4eb09c6 0x5c41d885230166 0x4c42588c306d6 0x2ce68d8848805b) (w 0x14442918b75005a 0x3dc0a580130246 0xb60e5800f028a 0x48e461836b0bc5))))) (q (q (q (q (w 0x14442918b750166 0x3dc0a580131096 0x72c0078145021e 0x482007c347005a) (w 0x212456c8849060e 0xdac5af8298805b 0x1c64248acf00e2 0x202059c0c1097d)) (q (w 0x8c09940c1803a 0x612090c3df0052 0x50607d817b0a7a 0x29c0568c770265) (w 0x50423681af074e 0x1f3c40483a71802 0xdc40f88829035e 0x4c42586ff10ca))) (q (q (w 0x24941ff805d1092 0x17dc22540a790b2 0x1c9a0e0c3cf07ce 0x754083810b0476) (w 0xdc5ba81c11982 0x12fc28781ff0a42 0x129405384e3060a 0x212400882e710b6)) (q (w 0xffc37f805d10ca 0x4c4258859124a 0xe8c5958086814f 0x17436e4087814e) (w 0x23bc36580870383 0x144c5c041d58dae 0x21c1ae8829043b 0x219437f86cb0dba)))) (q (q (q (w 0x12c400e81d50102 0x6a41354087814e 0xc3415087650e2e 0xb6c56a89d102fe) (w 0x3c43a38948814f 0x712078cb7d0e2e 0xd84414417f8a16 0x7563018a64838b)) (q (w 0x71604381c510c5 0x21640e281f11bad 0x7c60438863031e 0x1b446eb8c0d0c69) (w 0x7c41b5837110ca 0x71404380131096 0x12941168af8810f 0x7c62248b80838b))) (q (q (w 0x155a10fc9a90e11 0x7ea0c9c5050326 0xd0404986a70cf6 0x7ee043884d0127) (w 0x9604380251099 0x2e0436e86c703c1 0x786043884d0e1a 0x26a113c4f1065d)) (q (w 0x21c426870d02fe 0x142c3638b748137 0x2134386851b0dba 0x3e4296417f810e) (w 0xbfc16c83130622 0x29642d281ff0056 0x15f41a0872106d6 0x213442787cf0bda)))))))) (q (q (q (q (q (q (q (w 0x4c42582f7010e 0x122c32a8d1e8453 0x188411480e51352 0x1c3404d885f02fe) (w 0x214a114c087109a 0x5fc31082290f32 0x26e42c809b10be 0x532114c6c91701)) (q (w 0x144c2938b750d8e 0x68c1bc8140829b 0x68e0c788628283 0x7d211bc23f10f9) (w 0x29940d841f5810e 0x20a20d8c3e70a46 0x21c42681b103fa 0x24c42441b18c0e))) (q (q (w 0x2164043884d06c6 0xd3c3d74093831e 0x2dd431286d31a5a 0x213c3e785230f66) (w 0x2164043884d0d76 0x26a4009884b031e 0x4c425807105b6 0x24c41481b110be)) (q (w 0x1c34431818f10b2 0x14440fa8087109a 0x63c42c80931052 0x21c426870d10c6) (w 0xbd433d87ac8363 0x9f43d641f585e6 0x2dd43698c0d06a6 0x7d4693867b0a46)))) (q (q (q (w 0x6c41d481fd894a 0x1294049882903ea 0x1c34431818f10b2 0x21920d8c087109a) (w 0x21c42681b10e0e 0xd8c3be88628363 0x7ec42441f58362 0x218a0fac82903ea)) (q (w 0x20a40fa86cb0126 0x6c42dd81c48127 0x24c009884b00e2 0xe1c33188650d76) (w 0x21c426886306d6 0x24c292809303fa 0x24e0d8814c80e3 0x6c404388011099))) (q (q (w 0x7d60de885e838b 0x12ac2568adf0321 0x26da0c8c6cb0d4e 0x2417a886100ca) (w 0x6441de85ff12fe 0x8b419980e50d96 0x165c043884d0026 0x1c404981c503ea)) (q (w 0x13f457e41918362 0x6ac295869b025a 0xd0404d8d4f05fe 0x20a40718087109a) (w 0x181c50441fb90b2 0x8ac11889a9034e 0x21c42787cf1826 0x4c42580e30816))))) (q (q (q (q (w 0x7ec4248201096e 0x7fc2d283dd01c6 0x6442be85ed0b4e 0x20a40e2880903ea) (w 0x1c442c81b10126 0x2d5a0c8c6210452 0xf74071817f0356 0x7d407181910976)) (q (w 0x21640d880931052 0x5fe0e2880900e2 0x38c0bf8495096d 0x24c41481c51012) (w 0x21640d1807110b2 0x94c1f0407180e2 0x24e0d580e905b6 0x1c0c36283870ce5))) (q (q (w 0x63c4318087109a 0x5fe03884e110b2 0x160c0fb83770905 0x125434885330152) (w 0x158c2b380f70046 0x4b40998b8d0976 0x6ac0bf88650282 0x102c427882901c6)) (q (w 0x2024270885909ca 0x4c425807109d2 0x21340c7810c8047 0x218c011814d010e) (w 0x1c42708859031e 0x53438088288047 0x26c00888650e06 0x2134009884b10b2)))) (q (q (q (w 0x39c4264071810e 0x233c5ba410d810e 0x1b144c38d4f0a1e 0x121c00888650e06) (w 0x21c42680131096 0x1bda0bfc02310b6 0x140c27e838713ca 0x874043884d0a56)) (q (w 0x5fc36589871a9e 0x21c42688650e06 0x145c58788288323 0x21640868849034f) (w 0x644011885b02fe 0x64400881a68323 0x434424817f10b2 0x8c42d80131096))) (q (q (w 0x21220c8c1a302ff 0x216c0c8885903f2 0x2132011c17f0046 0x8a0bfc087005a) (w 0xd8c0164023821a 0x782016c087109a 0x20a401688630a1e 0x7c5e488bc805b)) (q (w 0x1b2c0778087109a 0x20a4011818f10c6 0xf82086c02d10b2 0x1c4071809b003e) (w 0x43442480251012 0xb442c818f10c6 0x4c425884f0f9e 0x1b8200fc8290046)))))) (q (q (q (q (q (w 0x30343d686d305e6 0x2162012c6d3003e 0x7c431818f0a32 0x49c0c48864805b) (w 0x2164007880910be 0x21340118853031e 0xb40bf801f010e 0xfbc0ea402390c6)) (q (w 0x148c2888b75004a 0x218c0c78859003e 0x7ac2c340258046 0x1ce434980ff0b86) (w 0x1ba429b829d06fe 0x3e407d86bb15d6 0x274418988650142 0xdac1c386631576))) (q (q (w 0xb40118597004a 0x3c404817f05b6 0x1f3c431818f10b2 0x21c42680131096) (w 0x1c340a6400f803e 0x8e07484b88027 0x7c04380131099 0x8fc12d400f801e)) (q (w 0x219c08188768027 0x9606b8866803f 0x1fc2016c20d0275 0x122c16240718e8a) (w 0x26e14f8b76810f 0xafa06bc537184d 0x39411040fb8e1a 0x34d43ce40ff8916)))) (q (q (q (w 0x10c00741038156 0x4361cc83528087 0x3a093c62d1bd9 0x74405413b859a) (w 0x5fe3688a68829b 0xc320c4c59d001d 0x3ca0c7cd350156 0x3ce4b68aa90052)) (q (w 0x64643d85f310dd 0xee20d1c4710009 0x69e1a381d907ca 0x6c65e785170661) (w 0x6c60d8851b0aed 0x71621d84450a51 0x2ec0eac1ef0149 0x116424989cd0122))) (q (q (w 0x86400740bb8d06 0x7ae4ac800e83c3 0x5c00680150791 0x7de28681b083eb) (w 0x2fac0bd81750309 0x1a0a0bac53d06f2 0x177c16085331746 0x208a0bdc08d0822)) (q (w 0x33ba0c2c6050432 0x1fc43341f98c06 0x68e24581a283f7 0x3a0fec977001d) (w 0x2dc40542198c76 0x2fdc292880706ba 0x2de5158825001e 0x8761ed8b050a85))))) (q (q (q (q (w 0x2ac2110c51b1b55 0x142c110422987f6 0x2dc41ff86dc8443 0x886110862d0a36) (w 0x181c0b781ff0d55 0x24404c81dc82df 0x90605b880e8477 0x1022121c2f910e9)) (q (w 0x92624c8d890e96 0x93e40380fd1079 0x22636b808915ad 0x12fa128c1111105) (w 0x29843984253878e 0xccc03380e5012e 0x3a12dc22d0bfa 0x60c2d542618512))) (q (q (w 0xa7414f89d084d7 0x9be137800e84db 0xd1c04c81c30fa1 0xa261c383b284fb) (w 0x43e07b810f0245 0x2b02091cd7f001d 0x845ab429181d2 0x860748abd1592)) (q (w 0x24a14cc22b1399 0x1cec33140938022 0x19dc25d429b86d6 0x85400742238446) (w 0xa76164800e842b 0x3a150c2c7001d 0x8240074225844a 0x85e10b800e8413)))) (q (q (q (w 0x3a15bc645001d 0x190400742b98c7e 0xb16317800e857f 0x3a149c293001d) (w 0x191c007428b8516 0x1ce039800e858f 0x3a03cc079001d 0xa34007428f851e)) (q (w 0x9ce139800e851b 0x3a03ac075001d 0x9d400742c98c66 0x9de13b800e84eb) (w 0x3a15ec2bd001d 0xa0400742838506 0x9c6138800e8503 0x3a036c06d001d))) (q (q (w 0x2814007406f80de 0xb86518800e859b 0x3a171ca75001d 0x2c0400742e995e2) (w 0xbc65b0800e85df 0x3a17fc89b001d 0x2c7c00743019976 0xc366aa800e860f)) (q (w 0x3a187cb41001d 0xa1c007431f99fa 0xc8e3e4800e850f 0x3a193c4d5001d) (w 0x2c8400743299aa2 0xcb6298800e8657 0x3a0f6c1ed001d 0x1794007432f9376))))))) (q (q (q (q (w 0x8d611a800e867b 0x3a1a7c7e7001d 0xb3c007436992de 0xde62bc800e859f) (w 0x3a1cfc56b001d 0x372400743a999ba 0xf7e20a800e875b 0x3a1faca35001d)) (q (w 0x1f1c00740f581ea 0x10162ee800e8807 0x3a206c589001d 0x29bc007440f8a6a) (w 0x16602c800e8823 0x3a042c085001d 0x62c00744158ff6 0x106e389800e8317))) (q (q (w 0x3a212cc2f001d 0x36bc007442d8e66 0x110e388800e885f 0x3a190c321001d) (w 0x30c00744538dde 0x91e123800e8187 0x3a0c2c185001d 0x50c00741f983f2)) (q (w 0x3431b8812801f 0x6cc2194143802a 0x223400e880c88ab 0x156426e44679106) (w 0x126c06d84b688d7 0x11ce2f6841a81b7 0x9d62c982750c3d 0x1cd20a1c0170285)))) (q (q (q (w 0x75413140c98192 0x205400e88d683ab 0x209400e890688fb 0x121e25182dc8903) (w 0x343a244c4890a51 0x2bdc33f448f8432 0x198c0ed8d308933 0xe8c16d8656893b)) (q (w 0x4a609484388947 0x52221cc61b0515 0xb4c301833b19c2 0x117e242845e8957) (w 0x249a242c2b90db9 0x2e605c8089085a 0xea14bc2970695 0xd421a5c2d30676))) (q (q (w 0x9bc1c184ad8a06 0x174c33f44b78faa 0x1f94022831d0566 0x16cc26e813d09d2) (w 0x345c32b8011107a 0x224095869508b6 0x29541a98323057e 0xbd406782f101a2)) (w 0xe0c1a884b702be 0x7643ea81c304de 0x33e1b1813b0746 0xd18372)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2211045117289995720523604235010054),(2,9445732883617782431840),(3,1153027619828457632),(6,128657491853445),(7,2089213),(8,69825498636343),(9,6789194548877806600294),(10,128657491853459),(11,128657491853475),(12,101167351996575),(14,5704785945),(15,7896026217644439642164),(16,436895896656150553),(17,3984951630217771130905),(18,6715425560588702113844),(22,125908377215139),(23,62870636617056572025176197),(24,8412688192243150422153),(29,6789226074620792348692),(30,57179973951495),(33,140753059291281),(34,13423403111),(35,1144045712696524903),(36,574468561203061794159583101031),(37,15369789542),(39,11602029736067659326807038243826720089420366741510),(41,79792941346134117385961476),(42,1188989885118226436),(44,1044931881714458757),(46,17249050677),(49,9445881501855260352608),(52,900803498022609028),(53,47834460299289),(54,9731940485),(55,10537279629),(56,118477903409939807010488338),(57,13758505101),(58,10537246853),(59,135805726416998),(60,13758603405),(62,55616491349502043032576053),(63,824257698123489332),(64,1026937271796375576),(65,17114341557),(66,140750441922741),(67,954878033189175392),(68,139646433468469),(69,1823983139865886726),(70,17114718310),(73,2576106205723492392370349476618246),(74,9076870068534930620518),(75,118210990202982),(77,468430992672546863),(78,3800421132487614685207),(79,11678236816),(81,549493036313665555),(82,819750800901554279),(83,144296506416699916336662265421263611674628),(85,6510329873),(89,7969952822018790170660),(91,83571407069208),(92,2080894),(93,5192886188118604533581723072258145),(94,12819243169),(96,1026937271796539457),(97,110513267966105),(99,106115624271968),(100,14757800630218742456341),(102,100067035111527),(103,7121168377764069220405),(104,7121298982153262964789),(105,74658179952714309864571032),(107,69826371133531),(109,5704491027),(110,46733808017427),(114,15638012006),(115,1581237),(120,118780098020897662571921414),(121,83419091669712796024766482),(122,140752857989296),(125,16980123831),(127,968384433957421152),(128,8412688192243150422181),(129,21103969149529793234096130698632216582),(130,7121298997548439355544),(131,117108659921043),(134,1148555355879760042),(135,532372554352632403252570677301),(136,12282175574),(137,74356870965626973914816608),(138,9335106463470297022591),(140,968374536876777616),(141,819742003801809042),(142,110511657197708),(143,68725181513781),(144,97926090784102505085403161),(145,181),(147,1139541012483833908),(148,15772082278),(154,12953510041),(155,1044961019913592985),(156,118208037331091),(157,1581233),(159,77380661420849020255346832),(160,572010482681241625),(161,1053962173263577153),(164,7121298997547969658976),(166,810731501515186228),(168,905324692453490846),(177,240188779739515140628271005702),(179,17181941989),(181,9297888676562455765045),(182,119989208389033215431745559),(183,77380661200134152318492773),(186,69825498374175),(187,106111261384757),(188,69827176439839),(189,77380661420841316089864224),(190,12148162693),(191,1153061708850118849),(192,9445732875368223940704),(194,1031434828539887769),(196,127558718357668),(197,1062954527232393377),(199,118479416344720868508942342),(200,1026930678283706420),(201,122609909063777),(205,12147982364),(207,247715023881969684),(208,74357535088955371765809255),(209,77379443782593026330927200),(210,15089873537195483340806),(211,9408708776785370882144),(212,119989614136321549866778630),(216,1053962167894409244),(219,105565264224320),(220,106115624075417),(221,16980123801),(222,140754468774089),(224,139105000063029),(226,9298113865340857385057),(227,106113677910112),(230,88521223381088),(232,88521223315552),(233,106113677893728),(234,70124486759219518130684007),(235,1783494180170465346),(236,106113677860960),(237,106113677795424),(238,5940563246247708852321),(239,1908838),(240,1876133),(241,64987068525668260530012212),(244,1148527868893773920),(245,127558718603445),(246,125904685727877),(247,1044936280432205960),(248,16980484331),(249,1062960025931481184),(250,128657491853511),(251,1053928632789762076),(252,16577822949),(253,810732049928732724),(254,1153049063324942481),(259,7084279387717310062645),(260,1351843),(261,163424709612943488351884935172),(263,1126035162142490787),(264,55314001523069623900758089),(265,1328587180855132166),(266,1482917),(267,1351813),(268,1941733),(269,15053106181177403457602),(270,68726255427661),(271,1153052362329890880),(272,139098422247448),(273,6789217027839052390468),(274,15369281669),(275,7416460413524660781152),(276,495452590638293065),(278,16577650790),(281,1324114368627269666),(282,13490364569),(283,70125113998057620223762534),(285,788218455946100833),(287,11745419366),(288,105563317854232),(289,14227767348),(290,17114783846),(291,1044936280432124037),(292,262468981064669255241939746839),(294,139104127500388),(295,7895909108656132816919),(296,864775246866546742),(297,7969952822022749962372),(298,1031441975297622069),(299,6493974569610130817120),(301,7969961830873889448038),(304,96768433094796),(308,127558718431396),(309,52230493741087),(310,61026586763311),(311,1433771),(312,15772016811),(313,1400995),(314,1126030764565946531),(315,1925291),(316,3837359656632313913361),(317,20771398479256600140777012611094986756),(318,972895729965326489),(319,9445732883617312669792),(320,11879669925),(321,11879669901),(322,702631366697082908),(323,1335453),(324,1153061705292906672),(325,129754184630436),(326,1062946280492531852),(327,129754184630412),(328,67625669795865),(329,129754184581260),(331,8707921676259642097760),(332,1044950024864276519),(333,477902585172369931653653667844),(334,177),(336,1450129),(337,106115624050841),(338,1482789),(339,9335178471028568891445),(342,104464141959315),(347,16980484325),(348,2072813),(349,1126006021392851088),(350,1450159),(351,1941709),(352,1450142),(353,106115624075360),(354,1941739),(355,15906676941),(356,15906726117),(357,12953509990),(358,15369437320),(359,15369674953),(366,1783483732595408962),(368,16778715311),(369,15772139703),(372,11812495500),(375,13758759082),(376,119860459192467),(380,14228562004),(381,55531042054197),(383,981896881839104064),(384,127555698040965),(385,1825629815405912092242252031639556),(387,16778772643),(389,37480611523162883175743516),(390,6494019602855209246818),(391,129207985635491),(395,140203773485158),(398,16040452198),(399,15906586748),(400,140198269886611),(401,112711351648396),(402,106115154313369),(403,1876070),(404,1044961021927202980),(405,119860458922131),(406,783714306697175187),(407,139103992938660),(408,1053962173263609884),(409,118210990497894),(412,1805968741356404742),(414,16980418662),(417,896273507364388902),(421,869295340241756180),(423,129754184523909),(424,12752076954),(427,119311307448416),(436,15772041370),(439,554003234286264358),(442,116561655931021),(444,1876164),(445,19345137646807024857645062),(447,1841997538375368710),(452,8449626716386238865554),(462,1148519072331612335),(463,17114833146),(464,131404995551334),(468,14295474323),(469,128105185050676),(470,11745394828),(478,7969961829224621981798),(480,9076766462650938220691),(483,108312768168068),(484,109412279795844),(485,116009349562500),(486,124805442584708),(491,46734143332357),(492,3837377684774920298501),(495,107761871454341),(496,2028481146727829771642927361236998),(498,141304358510688),(500,3984965150914137309189),(501,15905841277),(504,116558433640501),(505,954875284611965060),(506,1482930),(507,125358554259597),(510,179226167279687),(511,17249050720),(512,179227241136199),(513,16980418786),(514,140753462198374),(515,8781505959783715651686),(516,1837526928123854914),(518,1925222),(519,1335398),(520,15772139698),(521,1769972933713297474),(522,137453584662691),(524,129757741351014),(525,12282404966),(526,391851654649405465),(528,1806001730732261442),(529,7933059319583089246361),(530,2097405),(531,9408965512753543913662),(533,579426064126848921316006887557),(534,2072629),(535,1062975421309165701),(536,262470491963644309505084358662),(537,14462819345579271913478),(538,38083524784854321131028486),(539,4575283480919508918338),(540,1076490069085651108),(541,112710814679172),(544,85772175048732),(545,140753327751369),(546,120407396073604),(547,129203489095812),(549,129207046316134),(553,130306759360596),(554,970583377773463007312172228614),(556,1153052362061488304),(559,9445777926760680521824),(560,74357018553099709329178777),(563,954868686333870134),(564,544517586435401577992574348369483201396754),(565,5152341171721242909591621327831137),(566,220701672521990150),(567,2576128490155725788161253572739078),(568,95668317397088),(569,100617461506149),(570,1148536116775272544),(571,1153051260469248096),(574,954873082366459969),(576,1135023664531472449),(577,255035597656455968619560566788),(578,17181942010),(579,262470492332660276116620591122),(580,9298140914430640267361),(581,14027399264),(582,2109620689871344523598971118075908),(583,1044961022128595140),(584,14026940512),(585,941364485729419361),(588,628944875140651142094492401838),(590,1153027620298227808),(593,869294787197820956),(597,69218382739866198041886816),(598,14698397866),(599,262470491963644302907209203716),(601,3837377677628765667349),(606,1062975420436734116),(610,1648378493828644910),(611,125909249630341),(615,32039854998554296940249104),(621,495231632795855984555747049604),(623,119311441764448),(626,119311441666144),(629,119311307055200),(630,17248559200),(632,119310501748832),(636,977397680794959969),(637,864789545618538560),(643,1139539362880946240),(644,14698586208),(646,14698127456),(650,14295867488),(651,16979828832),(652,14295474272),(654,13758603360),(655,17249067104),(660,1135026967093543009),(661,981901280690798689),(663,125908309147700),(674,463924643527991334),(675,12913288357382577635358),(676,122610245099616),(677,140202699612256),(678,140202699579488),(680,140202699120736),(682,12953509984),(684,1144036915529629793),(685,1157564759123951713),(692,14966988896),(694,14966595680),(697,17248297056),(698,7932969247590541836432),(711,959372282135625781),(714,855784546460942438),(716,77379812726489948396003504),(720,8560262142083443769353),(726,262470492258837264976979705860),(727,118760209064081),(735,968384433957838950),(738,140202632290479),(744,999917329072070758),(748,46732801245209),(755,14698233988),(762,824255499100815462),(766,9076766468696171503718),(774,1031448573777617060),(775,463922444504834121),(776,6789194542829754523687),(777,38387896264766051968630826),(780,905324691983728793),(782,57181517660167),(787,1153027620230799456),(788,8389484645),(789,129208187396260),(798,110513871962265),(804,9334782164709875376193),(807,436878302859436054),(809,1648378493627318318),(811,100059853537308),(814,135252883726502),(815,12953460894),(817,12953575568),(822,9224480051020600803506),(829,972894631594893445),(837,138002938036308),(839,1153052362061512862),(849,4990037328446152376214733440073880),(853,8560194570494498078865),(856,900826038614851656),(857,17114325136),(859,106115691372688),(892,1153061708313116862),(898,9445732883614561083488),(901,106114550341728),(903,986407080079990886),(907,14499438098204019703812),(908,14647012050793696116740),(910,14794586003383372529668),(913,7933059333877948137574),(914,19949194651676926294409220),(915,8191327264458147430550),(918,3350793),(919,1107991623554752662),(920,70125667436400930001584260),(922,14757800630218742456338),(925,359033743667864827568477904900),(926,3219733),(928,69825498669118),(929,3350805),(932,1139527808612573201),(934,454892702778204165),(937,14698307716),(938,120407396147332),(939,3252517),(940,472936922368302842318548049924),(941,3350821),(942,9445714869219273285825),(944,125356473524324),(947,9445804950007443751057),(948,9445602261634725052560),(949,9445881521097921052768),(950,3219773),(953,3350845),(956,1044936277747040293),(958,140754468946133),(960,3252549),(962,3252551),(965,3579060193707361017881),(966,436889297707253777),(967,954846687443263509),(968,1126006021661474960),(970,8389492827),(971,495452590436966473),(972,59380406591561),(973,1004359347591520278),(974,21103644608686866427977736255699025926),(976,6789217039384394399845),(977,12064467880474358890500),(980,130855172620390),(985,8523849836),(986,14698397874),(987,386269332112014665571836854288),(988,9335110974766774091947),(989,1026909785281298532),(994,963859390498111574),(998,954852191243370580),(1000,7969961814929158963353),(1002,106114550341785),(1006,117112149835957),(1007,810737003167514676),(1008,905324691849511070),(1009,905324142563459230),(1010,140750441873561),(1012,95668317429913),(1015,864780198695960640),(1025,9076770979995400216723),(1033,729666712316706840),(1036,55531042086932),(1039,138003004760188),(1041,8560194579841018003609),(1049,819744202422255670),(1064,1134996176338190460),(1072,1126006021661343888),(1078,106114751668377),(1081,3726625153942532038681),(1091,454910295165779973),(1093,125909316288644),(1099,563009334029361188),(1112,108312365498509),(1114,1135035757280002076),(1115,1053962173800874068),(1121,34088551882774),(1124,515036255498959830755702833285),(1128,106115086336028),(1141,138554236698726),(1143,15906676860),(1148,1107991623554752535),(1172,16577396917),(1182,8560230599291517042833),(1184,9445602261634255102097),(1188,30240126828564),(1191,9445795941157780619409),(1199,1153061708850094270),(1200,12148048025),(1205,75318694191126),(1206,5839167508),(1208,10200973336),(1212,9076798002144061595798),(1213,122604070322286),(1214,69825498636320),(1215,100065961246871),(1216,53332622712861),(1218,9076770979996407218326),(1221,118761685950533),(1224,1153052362061512897),(1229,56631627382820),(1232,101715093749812),(1235,454910296507981849),(1236,1450048),(1240,47834460618772),(1246,116560582058068),(1250,1482915),(1256,34088551882790),(1259,139100973056154),(1262,8560081979953923776648),(1264,8560320698775009566884),(1266,16577446042),(1273,572025879535296567),(1281,1416263395516071695166875080784786096824303620),(1285,47833453600787),(1295,16845357180),(1310,8560149538896942063752),(1312,137451235696797),(1321,1044931881579372553),(1324,59380540940324),(1330,129208187396292),(1337,1135012671427887157),(1340,137451906982042),(1345,4612172464368526991381),(1346,83015275585556),(1349,752158319288533062),(1352,382835108740366361),(1358,55531042054164),(1359,122602056712224),(1360,3837377677628094578708),(1361,454910296507981853),(1364,5839167556),(1368,60480052568134),(1370,53331682893849),(1373,391847256133091353),(1374,46732801245204),(1375,17114259626),(1377,9371810785588483047585),(1383,1482916),(1384,436895895246839833),(1386,30240126844950),(1393,68726725189652),(1397,69827377741886),(1410,8255086660),(1411,138551351279669),(1413,15772459172),(1414,1153027619291398297),(1415,47834460495901),(1417,1108005919353659590),(1422,46733808017433),(1434,65288783381669157729132594),(1444,1062977069368344687),(1449,120409476751519),(1450,14647012061241271173124),(1458,2576128492272047016320048250077190),(1459,217711624323100),(1468,1053962173263904832),(1469,1053962173263806516),(1472,16980484314),(1473,382836206641291283),(1474,2576128492272046993798200480104454),(1484,1677885447),(1488,6107602964),(1490,138546988474418),(1494,138548666179608),(1496,141304223744064),(1499,125357748199527),(1501,12953510069),(1502,2147688455),(1506,62870636594534725597626501),(1507,1139548708125704244),(1508,16980484196),(1509,1139541012483932224),(1511,1135035763589218428),(1512,125357748953229),(1517,696387),(1519,6107603012),(1529,486445941139349572),(1530,572024230268117079),(1532,1031443076219478197),(1536,571991241227903023),(1538,609131789255712046171119886356),(1540,38387305919409498479984711),(1547,959382182841319577),(1553,140754468831467),(1557,4058752127208035762198),(1558,1053962173263970376),(1561,574473094970082794893888233608),(1564,53332622417945),(1566,47834460495897),(1568,563009334029361220),(1571,1031449121452834983),(1579,1153052360450842800),(1590,468430992672432175),(1591,8412688192243150037129),(1592,972878685253345416),(1595,53331682893845),(1599,69825498669088),(1602,76168968148188647481917488),(1603,16845996156),(1604,138551350435869),(1606,8449581680390435315910),(1608,328791912003870725),(1613,74356059178275094559613072),(1616,7084364974254185283648),(1626,1031434827935907973),(1627,572024229798092847),(1632,8412688192243150422148),(1636,69827377872990),(1644,454910296507785241),(1647,135252279746735),(1648,8560190076241860485272),(1653,8560194579841554874513),(1658,3579060193705750372372),(1660,1031443076219551945),(1665,1112518866104737967),(1666,1112518865701675141),(1670,1031449123533430937),(1673,959382182840967301),(1681,105563384447028),(1683,120409275383965),(1685,9445804952205393264805),(1690,69827176415279),(1694,106115086336052),(1695,140750441922720),(1696,106115624272032),(1698,1507509),(1699,1148553157863170223),(1700,9445872513898197000276),(1702,5704458259),(1711,391859901523484697),(1713,954868682507943989),(1715,1053968221517553861),(1716,30239120105491),(1719,7084410011900531949695),(1723,1499317),(1724,1053962173935091798),(1730,128657155653660),(1736,15235195044),(1741,38387232159456451948437542),(1743,619044377030187124733630783666),(1746,1053967671761666148),(1749,1053962173263577112),(1755,1031443076219551877),(1758,8781713156152967176329),(1759,139103925674117),(1763,1482905),(1766,55531042054180),(1767,87421711753356),(1769,69825498456095),(1780,116560380502100),(1787,7379400247656378327068),(1791,117656267792451),(1798,53330676531217),(1805,3837386685926861209608),(1810,138550545227805),(1815,64684172879880563653861441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ae271863d0e4d 0x12fc0808bd10525 0x4aa09ecdb71a26 0x20f4299883b094a) (w 0x3dc1428aeb02ee 0x274418980890456 0x195c251836b070e 0xd8c1d180cf064a)) (q (w 0xfac04440cf81a2 0x34609d83b70e0e 0x4ae1d986750601 0xb843aa809f0676) (w 0xc1c09d8a7916a6 0xd8c15f83310daa 0x4ec09541c3858a 0x80404d820a8257))) (q (q (w 0x29642be8483025a 0x82e2f581df1506 0x2b5403b84dd049d 0x16411580a50742) (w 0x4ac1d7820b0d06 0x14140ee80a1017e 0x20c409d818712fe 0x195c36a83070c42)) (q (w 0x70c251874d0746 0x20ec25382191082 0x201c068819d0042 0xd8c15f8331019e) (w 0x1aec4bd4077858a 0xe84127808909ba 0x1a0c56a817b0c96 0x46c1d7822b014a)))) (q (q (q (w 0x23c05f812b00b2 0x195c36a83070276 0x129c00483a30386 0x3440ce80211076) (w 0xafc19880cf100e 0x1dc4f282c506c6 0x109c3d980888013 0xafc19886d50c42)) (q (w 0x864f282c506c6 0x774050820b0011 0x20c403b8021031a 0x1d341d186570c42) (w 0x86442081c30946 0x33c40380d1033a 0x344067823b06c6 0x1c2c13784ac8013))) (q (q (w 0xb1415f83310012 0xd52004c36301a2 0xc1c00487550ea6 0xb1415f83310daa) (w 0x1764501400986c6 0x5e4209818f0002 0x194a010c2dd16aa 0xdec3de80a7045e)) (q (w 0x63c055808b0e2e 0x1d0429b80d7053e 0x1ba2010c1790042 0x105c20086510136) (w 0x6cc2ae80550f6e 0x4bc3968783031e 0x32c10d8413025a 0x168c349849f0942))))) (q (q (q (q (w 0x35417e859b0b3e 0x20c40bc802105be 0x189431186d90f96 0x1c34212407786c6) (w 0x2240bb88448113 0x26c073882a8137 0xd943b984088137 0x742208806814f)) (q (w 0x1e82068c09b105e 0xd7c068411b868a 0x11da068c09b105e 0x10b4415412b853a) (w 0x211400e88071b8e 0x26e04d882f01a2 0x1d541608059013d 0x9bc203405982b6))) (q (q (w 0x17f439840d1863a 0x25e0728067012e 0x1c8a097c13b0309 0x86420c415b894a) (w 0x20ac2168b0682f7 0xb040398292830b 0x5740ac809f05e2 0xbd41a9835504de)) (q (w 0x576091818482b3 0x16c405a87070931 0xde430188b103fa 0xa2c137813b0526) (w 0x8640ae813b03c2 0x13b424e80c6830b 0xe1c5758846818f 0x1120c3c15d06d6)))) (q (q (q (w 0x572031c47500c6 0x351c1ce41c385a6 0x1abc1c6833b0292 0x9fa0e1c15d0386) (w 0x18c41e8df706ae 0x1c2c325808d1562 0x26c41d85c50df2 0x57438381851082)) (q (w 0xd5c245875c80c7 0x37dc0f441fd8e0e 0x20f412784cd03fa 0x18c299854b0a9a) (w 0x20b404d883b034e 0xe1c0ae82d30386 0x181c3b3406382ba 0x70e1c3815c834f))) (q (q (w 0x7a6356817f02b9 0x7f60ae86d1084d 0x10c03982590525 0x4fc1988289057e) (w 0x7a40fe86f10aa6 0x1ab438381c312be 0xd52021c15d05a6 0x5fc37c869b0326)) (q (w 0x57438386d1070e 0x572039c0630086 0x35438c40838106 0xdf40d98777025a) (w 0x5bc04f8173086a 0x201c1278abb0e9a 0x8c411782d30c7a 0xe8c41887cb05b6)))))) (q (q (q (q (q (w 0x18c0ae87070dbe 0x8ac5588df70cc2 0x10c41e857d0b96 0x1cc04685ed0c96) (w 0x20c41581851082 0x20b4357865c8087 0x172c115815d0086 0x2342f6864b0afa)) (q (w 0x10e0c2884100e6 0x26c41d86c71b09 0x18b46c24063908a 0x26c41d80630dba) (w 0x18e0ae88450e1a 0x210441887410435 0x1ba4136837f030a 0x9ac3e586bb06d6))) (q (q (w 0x10c4238063030e 0x198c0508381105a 0x76c382407382ba 0x20f403984ed09be) (w 0x61c4168533050a 0x26c41d83810cc6 0x10c423806302ba 0x11dc080828a80e7)) (q (w 0xb0c385800904de 0x18c0c284ed09be 0x20ac039815d0276 0xa1441e84a50336) (w 0x26c41d8043108e 0xe8c03b86da8107 0xb6c3a686bb02ba 0x66c41581851082)))) (q (q (q (w 0x20c021884700c6 0x18c067815c80ef 0x201a041c19b1056 0x19fa03bc08300ee) (w 0x2fc00482930496 0x8f40ee80470162 0xb8c6a081050032 0x1554165833b026a)) (q (w 0x20ac0398077105a 0x4ec02180630336 0x1c2c69f400982ba 0x10e0e980088033) (w 0x7b2031c0ef1741 0x59a039c0751b9e 0x1464004407780ba 0x1f6030807c8107))) (q (q (w 0x13a404bc22d012d 0x2fe10689dc8137 0xf9c1c484a9182d 0x4060e68008819f) (w 0xccc04b84610855 0x19c303844b045a 0x1dac05c409789d2 0x12942708cf8827f)) (q (w 0x5be331835082bb 0xeb20b9c47f009d 0x5fe3f48075042e 0x616160821704c1) (w 0x5fc0b8834d1b9e 0x5840fb417f80ea 0x21a46b188ac830f 0x1fbc1c382a28327))))) (q (q (q (q (w 0x1a841cf885106be 0xbcc0bf82e70fbe 0xe14235419b85ea 0x72c1518347021e) (w 0xbb441986a70d36 0x5fc3ef83c9088a 0x43e17382f505e6 0x43c3f7811502d5)) (q (w 0x66c05c80110f8a 0x20cc21d8447088a 0xbcc0bf87df05da 0x6c2087c2e705ea) (w 0x5ae223844502c2 0x1f7c28c81770f99 0x5fc087816b05ce 0x5ac10382f505e6))) (q (q (w 0xbd40bf87df021e 0x1092087c2e705e6 0x764586416b87fe 0x8e310802282ff) (w 0x66e07180e110e9 0x6c624882d70d01 0x620e1c4811159 0xcec2ba401984de)) (q (w 0x74e2888008839b 0x76e28c83610011 0x2fd20f4c16b11c1 0x144c00441f78d76) (w 0x81e008889483fb 0x12024c0490851 0x5fa002c4e50a92 0x6c2105c2d309da)))) (q (q (q (w 0x1ba432587b30c42 0x1aec276862706d6 0x83612686dc8363 0xd3a11dc4ef04b5) (w 0x153405c424b8582 0x93e35d8692849b 0x159409884790b41 0xccc1de853301ee)) (q (w 0x138425280e50ba2 0x299428a81f48263 0xf9c2458601191a 0x165212cc50906ae) (w 0x147c05c425b85da 0x241c03b852e84c3 0x5ac0da856684d7 0x9ae1358081120e))) (q (q (w 0x9b61b88d771119 0x9fe004835d0485 0xe9c0568c0108d9 0xcdc0da888d0282) (w 0x9b46f489bd016e 0x3522056c26b0fda 0x9fc056887500ba 0x241c0b589070d96)) (q (w 0x9ae1af8242815b 0x3c48340ad815a 0x2b605680b904d6 0x9ae14e81df048d) (w 0x21d2086c26f0219 0x334146426d86c6 0x27c137832284ff 0xe2142c37f0142))))))) (q (q (q (q (q (q (w 0x117402b8bc50502 0x2e4433843b157e 0xdb43f4832d013e 0x373c142829506e6) (w 0x2dec23c818300f2 0x349c20885670ac6 0x43c3e9836b074a 0x2b400e880b050e)) (q (w 0x55c2448bc48073 0x373c0b8809f0582 0x21da02bc7e900ea 0x24062813901e6) (w 0xa5402b40f39016 0x3cc3ef880b0dae 0x745ed84090e86 0x24143835f015a))) (q (q (w 0x434464418386c2 0x11e415a80b90da2 0xdfc2b383a71ba6 0x1d4706810f034a) (w 0x1f7c03a8dcf0306 0x10243a1803901e6 0x202c14387d317b6 0x24056801d06be)) (q (w 0x1cc405403986c2 0x21ec1b08009003a 0x60e1af80ad043a 0x1aec0bc8539031d) (w 0x3cc43b80b90e7a 0x1f4c00481390642 0x7b443d40f39016 0x188412541a58c52)))) (q (q (q (w 0x373c0d280390f2a 0x3cc3ef80750306 0xd7c004880b050e 0xe6056801d06c2) (w 0x373c6df81f10495 0x2b400e880b00ea 0x1f7a079c03910fe 0x149c14385130656)) (q (w 0x3ce079803910fe 0x119413486790525 0xeac12f4183856e 0xcf403d80a5015e) (w 0xe9c15a829300fe 0x1ed42f3836b04e6 0x7840c1852b0ea6 0x7440582b702ce))) (q (q (w 0x240d7803910fe 0x1fe2cb80ad01e6 0x65405c81a11c5d 0x1a9402583550d66) (w 0x34142db85b9013e 0x894299803500da 0x1a9433c85b08097 0xad41d3836b06aa)) (q (w 0x140c27f804b0526 0x1fc11281830a56 0x6bc36582b702ce 0x21fc07980091302) (w 0xcc03d404b8072 0xaf414782ef0516 0x12c13782b70122 0xce079803910fe))))) (q (q (q (q (w 0xb0403682170525 0x3c43f404b811e 0xcc04080b90072 0x2e2019c0ad003a) (w 0x214203fc6cb054e 0x287c190810d00ae 0x15e143810f0172 0xe4c1ca87e90659)) (q (w 0x9541038109055a 0x30403988510272 0x241d1828700ae 0x2b400e882506ba) (w 0x1fa01cc0390066 0x2b40198039001e 0x10456a87d6801f 0x43c0044033807e))) (q (q (w 0x1d40c2403f86c2 0xa1c1d4804190a2 0xd7445a82770012 0x15e1af84810962) (w 0xd440b886b31585 0x26404781531482 0x207c45a827700ae 0x12c41d4885100ea)) (q (w 0xe8c143835f0902 0x10202bc35d0012 0x9dc1b4832b02a6 0xd7c143843f0892) (w 0xd740048057021e 0x361400781868083 0x241af82f70082 0x3614040404186ba)))) (q (q (q (w 0x275c35980b900ee 0x43c020812506be 0x45202bc35d0012 0x27c08680b90a4e) (w 0xe8c02b815702a6 0x2408780410d96 0x1dc040405786ba 0x104435985250172)) (q (w 0xd74004810f00ae 0x145a02bc1250082 0xd740048041001e 0xd741af8d8505ee) (w 0x7c4160828e80e7 0x23c037807304ee 0x1041ae800900ae 0x74007822080af))) (q (q (w 0x15c2928073815a 0x10417b835d0012 0x15e0f881c08083 0x143c02b85210285) (w 0xb1c164814280af 0x1fe2a580b880ef 0x2b40928077085d 0x34340674077803a)) (q (w 0x23e0b588ac8103 0x2b2057c0ad1145 0x1ad41e040c18182 0x3ce11685fc819f) (w 0x3382084c21903f1 0x1b41ef410d826a 0x3d614e80f4821f 0x7ca05ec0bd0315)))))) (q (q (q (q (q (w 0x180c09b413985a6 0x59e1798414826f 0x1ba20c1c2d5034d 0xe0408241858d76) (w 0x61e1e18248820b 0x16b20c5c4f10345 0x4d42554195877e 0x68e2be83e88343)) (q (w 0x2e20c7c179031d 0x13844bc41a58d8a 0x7b636880b8834f 0x2e20f9c6af0171) (w 0x1b3405c41f98d5a 0x89636780b8840f 0x2e2122c2450171 0x1c1c05c42498dfe))) (q (q (w 0x9561cb80b88497 0x2e2046c08d0171 0x198405c42698cb2 0xa161c380b88503) (w 0x2e2143c5530171 0xe4405c4289871e 0xa8e1cd80b8853f 0x2e2153c3990171)) (q (w 0xc5c05c42ad8cce 0xade1f280b88567 0x2e215ec5510171 0x1bd405c42c38df2) (w 0xb2637b80b8858f 0x2e2165c6f30171 0x1b7c02340b98dfa 0xb5636f8558808f)))) (q (q (q (w 0x2216bc6df0ab5 0x5a4004415582aa 0x54e0a9800882d3 0x220abc1570011) (w 0x148c00442e18a4e 0x1e603c80088603 0x2218bc5250011 0x72400441cb8396)) (q (w 0x73e0e780088393 0x2203ac0750011 0x6fc004406f80de 0xc862868008837f) (w 0x22191c51d0011 0x5c400441d183a2 0x57e0b0815e8013 0x77203dc16100f5))) (q (q (w 0x8a4046416182c2 0xa0416341718c96 0x8a61608c5683bb 0xfe41998d5f1149) (w 0xcae0fe8b78864b 0xa8c04f82c10d55 0xd641aa82a9019a 0x5541b442a983da)) (q (w 0xcb613987ee8583 0xb52170c2e10655 0xcc626c832b832e 0x17440cb850f05a9) (w 0x55c1ac419782b6 0x1c9a199c27302ce 0x137c0fc824d034e 0xdc40f1433d894a))))) (q (q (q (q (w 0x1e5c0c286e710ee 0x14220f1c87f0d76 0x78c325867d05ae 0x21bc02283c70af6) (w 0xb3c1f785b1041e 0xde410c8109053a 0x2dec25386d50746 0x5ec0f083290c56)) (q (w 0x18ac5bd850f03c2 0x1d9a0bdc1e10652 0x2d424941e381ca 0xd1c0e583ba816b) (w 0xd36073886e841f 0x143c5e381270db9 0xcac2e841278a42 0x7d404a432b82b6))) (q (q (w 0x91434e8225040e 0x31e1a080c6869f 0x36921afc1f30595 0x2de21b4c225040e) (w 0xa04161436d8286 0xd7e130835e86e7 0xb1c2b481990d1d 0x6660ef82450596)) (q (w 0x181c24584ed1321 0xa7c144809e86f7 0x11c0ea806106fb 0x1ecc456437f8562) (w 0xe161b084808707 0xe1e120801d0705 0xd8440780e315c5 0x142419082f90386)))) (q (q (q (w 0x118c310816b06da 0xf2c12941c38c2a 0x13ac0068017002a 0x86406042538a12) (w 0x35141a281c28713 0xdec0e1cd450682 0x15b41b9870a871b 0x9840cc437389da)) (q (w 0x2dec0638b78871f 0xb1418f836306c2 0xe46041850908c6 0xe4e12681f90595) (w 0x238448f8799120d 0xe5e1b18320872b 0x2fcc1ccc24308a6 0xf541cc439b8c42))) (q (q (w 0x18841c883950736 0x81c616439982d6 0xe5c437439b844a 0x118c30a81c3185a) (w 0xe640b58621072a 0xa94437439d8722 0xc8409f8b0f14b2 0x236446b8621185a)) (q (w 0x118c1cd839d0726 0xb141c8839904c2 0x2341a78198827f 0x118c09f85eb176e) (w 0x75c36d413f84c2 0x274188822f0e32 0xb0c1af836b1126 0xfec29984cb1416)))))))) (q (q (q (q (q (q (q (w 0xa41e8838f0c1e 0x24344b684971552 0x1fe413086210726 0x5ac3108395118a) (w 0xda41c8890311ba 0x21ea014c463027e 0x18540e18da5072e 0xe441ca813f0052)) (q (w 0x864231862102d6 0x1c2c14483728053 0xaf415182c2813b 0xa424582610452) (w 0x22dc0a1811e827f 0x16645bd835709e2 0x984231816b179e 0x185433580290916))) (q (q (w 0x66609f81c30cde 0x47c43b806b1015 0x21fc61e882483af 0x241a0ebc1d71222) (w 0x140eb824306c6 0x70c2458193013a 0x62c190850902d6 0xa04014819909fa)) (q (w 0x62c1c28261027e 0x66427e85090642 0x984014813f0502 0x74056402982d6) (w 0x2442056c0b7013b 0x1c2c002813f92da 0x5ac19080e30916 0x62e01486210f66)))) (q (q (q (w 0x135a09fc0e3027d 0x4b407b835b0d36 0x4fc2728005033a 0x5ac0c582b10556) (w 0x13fc281850109fa 0x1ecc19080e30916 0x4fe1bd80290c42 0x209408f838d1015)) (q (w 0x18840b58387027e 0x4fe0148509015a 0x5ac09f87b3120d 0x4fe28480290c42) (w 0x1ecc0c5c2190729 0xa4310816b027e 0x5ac0c5413f8a12 0x18843d985090c42))) (q (q (w 0x7640c0418b8052 0x13f40b588ad0316 0x4fc01485090712 0x4fe01486210f66) (w 0xe2409f84ed0705 0xa4310816b0a12 0xa61f58028827f 0x4c209fc13f063e)) (q (w 0x69a059c4e10166 0xbc46b782d51a06 0x266c486810b020e 0x5406083a3081a) (w 0x1384387832a802b 0x4c617583f4820f 0x21ea09ec13d1981 0xd7418b41818082))))) (q (q (q (q (w 0x305c1e780148317 0x454324832f03fe 0xae415a850f02ce 0x6bc3658521074e) (w 0x344c26083a3062e 0x62c4338371094a 0x5626081110182 0x5443b801103f5)) (q (w 0x5606081230316 0x1040da897d10ed 0x68c22781948223 0x15f430484370b4a) (w 0xcac08a8c7f0bda 0x444290850f0ace 0x6d420584b10746 0x10443d804110d6))) (q (q (w 0x3040918015016e 0x96c433401582d6 0xe9a088c36b06e2 0x2e14237857d18da) (w 0x45423d8609081a 0x143c3a485630ace 0x31fc0b583a30a42 0x1f4c4358317035e)) (q (w 0x64443d886f02d6 0x48c06080150082 0x456020887e802b 0xec200ac123002a) (w 0x3dc0a4864f039e 0x7343978cdf05a2 0x209419d838105da 0x12fa0a4c6b5026a)))) (q (q (q (w 0xc4009418b97a2 0x138c2d7827d013e 0x4e09d8347094a 0x15f42e6801107f9) (w 0x1f840a8823f112a 0x2252018c22b11c2 0xec41b5838b13a2 0x9741158031037e)) (q (w 0x4ec0ff88e10c0e 0xbd40aa88608063 0x1d4331830710a2 0x8ac31e415180de) (w 0x13a40a380f715aa 0x19c11380111222 0x51e09a8895068e 0x11ec24684e31315))) (q (q (w 0x4463b8c7f1222 0x59409a88950ffe 0x3ac07789070416 0x4d444a894901b2) (w 0x244206cc14711c2 0x3734008890709c6 0xc4c07b81450416 0x225416d834706d6)) (q (w 0x6e40a388e1026a 0x337a06cc0d90396 0x34e176823d01a6 0x193a075c2370fa9) (w 0x4d419d882511f2 0x5961378352828b 0x666046824b058d 0x118c22b802f0525)))))) (q (q (q (q (q (w 0x10443b402f80da 0x187a0d3c8a500db 0x120c159827703e2 0x14842878e0d001a) (w 0x2bc35086a5067a 0x3dc43583a3003a 0xb6455d88770626 0xbcc17a87df0036)) (q (w 0x143c03b401b8082 0x541d1801d015e 0xbd43ef86a50036 0x6e36b804105e6) (w 0x1de17a82f30fbd 0x118c16281d30019 0x1d410b829d0526 0x38941d1801d015e))) (q (q (w 0x6a006c04100ee 0x1a843be824906e2 0x341d1801d015e 0xb9c02082ed10ce) (w 0xdf41a78198801b 0x131200dc245011a 0x1e743de840b008a 0x1b9c69a80ab0116)) (q (w 0x12944c284d70a66 0x5e4081408b82f2 0xdac0d088668157 0x2ac40c280fd10f6) (w 0x21fc2f883fb1856 0xd52081c86f02d6 0x1d4147419982a6 0x5546d287bb04ee)))) (q (q (q (w 0x92421241a182ae 0x7b41538164835f 0x7b4151819882cb 0xc1400688208333) (w 0x27a0e1c2150ec2 0x197c3b441d7839e 0x1e00381bf039e 0x5920ecc0fd0629)) (q (w 0x14dc05541f185ce 0xa434042278d76 0x70c07388a88453 0x8be32f89408387) (w 0xa4a11bc6c90db9 0x176409d81ff08ca 0x70c43d81bb1042 0x369211fc2371b4a))) (q (q (w 0x8fc48182370a42 0xcca11bcbc91846 0x1c3411b423f85e6 0x694287820c846f) (w 0x5ac00786d7002a 0x17411b88a90386 0x21ea106c1c310f6 0x83448f81c3023e)) (q (w 0x9263318d3e846f 0x240a0c0c1c30301 0x9cc0e24237846e 0xd441418008838b) (w 0x72c1d8865f02a6 0xbbc01781c484b7 0x240ab81550a52 0x1bc0b7402f80de))))) (q (q (q (q (w 0xb140b3828f0342 0x4ec6d286d304ee 0x8dc454830103a6 0x27c13782ee82df) (w 0x6860ab81530a52 0x119403a87530a51 0xb8a0e2c00906aa 0x6040b7423784aa)) (q (w 0xdac03e837c82df 0x247c1b1816e80fb 0x5be0e1887b041a 0x6a0c0c6210271) (w 0x92c07281e308b2 0x7b415381dc8037 0xf6c35f80a68387 0x29e62086db0c52))) (q (q (w 0x7760f88199013d 0x7b411f81550fbd 0x7c60f6823e83c7 0x94a106c2211049) (w 0x1b5c0c942218a2a 0x7941888466847f 0x1c943488d7706d6 0x12d40f682c9091a)) (q (w 0x9345ef8d4d07ae 0x189455488a503f2 0xbdc44c87db0f32 0x17cc10a8961101e) (w 0x772126c0af07aa 0xa409541dd85ce 0x5bc11f824d113a 0x8fe04684048257)))) (q (q (q (w 0x1c2095c2610255 0x12cc13d841303ca 0x188c312869101da 0x12d425d8bdf01b6) (w 0x1f6c09282510f32 0x17cc1ea8aa91132 0x203c07184ba80e3 0x1ea2038c3d500e2)) (q (w 0xdac11582c30f36 0xb6c55d81d901fa 0xd8c041812a81b7 0xb22076c12310d2) (w 0x3b4047407f80fe 0x1bc030825681db 0x27a095c29d0202 0x220ccc19902ca))) (q (q (w 0x70c03a809f02a6 0x1040cc869b00ee 0xd846e3812b0202 0x4066e3811480ef) (w 0x18843cc407780ee 0x1bc08e829308fa 0x85414e81dd03a2 0xd8400e80411016)) (q (w 0x1dc057801d041a 0xa423b407784c2 0x5bc03b80ec8053 0x47602587de80ef) (w 0x20c03bc16b00ed 0x454095c0ed06c2 0x24a4165411581da 0x15cc2b68207055a))))))) (q (q (q (q (q (q (w 0x31bc0a5822108e2 0x1dc27583450fba 0x1040764077822a 0x21fa03bc07712e2) (w 0x34020811587ea 0x5ac07680770256 0x3b602183b680ef 0xd4c1a882f502bd)) (q (w 0x4ae15b81ed0032 0x4aa0a9c28500ed 0xd4c0e3869b00fe 0x7b415b80191a7e) (w 0x4ae0b8887680ff 0x3b20afc13b01d9 0x54c03f82d3056e 0xa84017407780ee))) (q (q (w 0x7240cc407f83ba 0x54e0ab835481db 0x2e020b8c1f9058d 0x54a0e3c6dd03fa) (w 0x15c405415384aa 0x1b742878bca80af 0x74608f88688393 0x6620eccdc7115a)) (q (w 0xa3c30f806f0d4a 0xbfc162826903fb 0x7b418081d316f2 0x25c45242219352) (w 0x76411080ae812f 0x22b44348363101e 0xc120ecc80f1b8e 0x1d4126c9c51942)))) (q (q (q (w 0x188412bc29304a7 0x21a410a8899014e 0x29e05789a9023e 0x22741928d910129) (w 0x17cc4418245011a 0x29c2f584730bda 0x2bc08f8869042a 0x29e0d58ad0812b)) (q (w 0x1dc0b780af012a 0xbfc162828a812b 0x7fc18081d316f2 0xa6404f4273912e) (w 0xdac15182a70622 0x11e42af85330172 0x9140ef808d0cfe 0x33426d40b983da))) (q (q (w 0xa4c145806f00ea 0x6643ac835484f7 0x85c3f782f502aa 0xb6c3a680b904f6) (w 0x21a444c88830692 0x9ee0f881ed024a 0x2de40aa804b0875 0xbb40a983550332)) (q (w 0x188413d8255046e 0xd8c0f881ed04e6 0x6620aac40b10d2 0x7c4032805f09f6) (w 0x8dc0a9836c80cb 0x97c1a4844d0636 0xac0ff8779032a 0x26a43ca8c41112e))))) (q (q (q (q (w 0x2274032860703da 0xbd40b2402b8c52 0x2e410b80a50fde 0xd2416d826504c6) (w 0x2de205cc8691106 0x8dc17681530602 0x12c401586210172 0x181c0f881ed1352)) (q (w 0x26a40aa889d00ca 0xae4348363024a 0x103418081d306d9 0x21a41b1802b0bda) (w 0x48c0ec8125115a 0x5bc45681d9012a 0x46c01c402b80ee 0x674267856680cb))) (q (q (w 0x77403f80958142 0x1e643ca862906c2 0xe40328811043a 0x87404a4065815e) (w 0x1afc35e81dd00fe 0x371c40886db06c2 0x2bc03285f30072 0xa4c03781dc80cb)) (q (w 0x188410a829d06c2 0x2201cc03900ca 0x3b4037810f03c6 0xf3c020803f0332) (w 0xfe1b08dc71882 0xfc032c04112e1 0x9a413b81fc807f 0x7b418081d316f6)))) (q (q (q (w 0xfc3108041053a 0xe403283611b8e 0x1fe2068b7a807f 0x371c020830103a6) (w 0xfc03283610bda 0xac03b816f0072 0xe408088248073 0x74c0a140398056)) (q (w 0x196206803f8602 0x17b41868277007d 0x66403780650afa 0x2bc0068125053a) (w 0xe40b78361003a 0x10400681150056 0x266a00ec02b0072 0x1092015c3dd0406))) (q (q (w 0xbd416040399762 0x760d7801c807f 0x752032c0971139 0x2a42b04095947a) (w 0x1ca43d380550a8e 0xa7c117837c80ab 0xecc43683b4812f 0x6340eb4097812e)) (q (w 0xa140e183b70592 0xdf2050c24b03da 0x2e61d983bb039e 0xdf423c8a9f0585) (w 0x92c30381830d06 0x197c07540ed85a6 0x4d444640eb98e2 0x6e169801a8203)))))) (q (q (q (q (q (w 0x6c470410f811a 0x6fc0eb401b811a 0x394075814a811b 0x56c48840eb80ce) (w 0x71a08ac0f701fa 0x46e00e81a50e1a 0x27a0a1c13b041d 0x2f3c69f8271037e)) (q (w 0xa2c037807906fa 0xdf20a9c31f0526 0x24420aac36b0e76 0x27c07e828102e2) (w 0x6740df81cf025a 0x54c11281551a7e 0x232c54881ff0406 0xb6c483882501d2))) (q (q (w 0x8fa0adc87f112a 0xcec0ad801b0046 0x2094483813b0172 0x2d545b3401b90fe) (w 0x92c0a1801a8047 0x6e00e816f0236 0x740d2870d0909 0x23840ff86188237)) (q (w 0x3bc25d83d5157a 0x56e43f813b068e 0x4cc0cf806300a9 0x2a441ea820101e2) (w 0x30f40d580ef0976 0x232c3ff82db110e 0x22540f9814480ab 0x740b7805500c7)))) (q (q (q (w 0x241c0ad882500ee 0x5bc00d811b10fe 0x6943be401b803a 0x225202ac01d0e1a) (w 0x4d41a381b900fa 0x6c02a887f0396 0xc7c695407d803a 0x36c488828702a6)) (q (w 0xb0c07688e1008a 0x6fc04f819d0502 0x1d340aa8d3f039e 0xcec44a82db1196) (w 0x21fc09d88250172 0x91409d80a081b7 0x1f403b816f01b6 0x1f600e801b00aa))) (q (q (w 0x1f603e824b0039 0x25e4128347012d 0x25a06dc0e51045 0x7400d80550496) (w 0x18e4a48062812f 0x58418f80b10525 0x7e4164818d050e 0xcec44a8cf51222)) (q (w 0x49409d83b3076e 0x7b4142824b01c2 0x25c070806303fe 0x1f443f801d00ee) (w 0x21200dc01b00aa 0x15600e824b050a 0x73c0cc401b8036 0x92c0508d3f0d36))))) (q (q (q (q (w 0x18e00e813b050a 0xd1c03ec3631015 0x25e00d8063003a 0x1f400e824b0fc9) (w 0x25e00d8063012e 0x286125813b0171 0x18a058c16906a1 0x1cd200dc01b06c6)) (q (w 0x14407e80f90672 0x279205cc133025a 0x2dec16480a500b2 0xb1414085330676) (w 0x1a0c61c83b3057e 0x7b414283070886 0x181c087856708f2 0x25c03181ab0036))) (q (q (w 0x74125813b00ee 0xb0c0fc812a80b3 0x14cc0f682850592 0x5bc02c886f1872) (w 0x1dc031801b012e 0x6e02a801d0496 0x5bc6e6814711c1 0x2346a0401d8036)) (q (w 0x15619d838101a6 0x26c06d80370b7d 0xde0b785ed0322 0x3e4119878d0425) (w 0x53c5c140599ad2 0x18e21084af0e9e 0x2cc33d81ff0499 0x3aa03bc4a509c2)))) (q (q (q (w 0x198a046c9a109d2 0xaac0234097805e 0x34e67581cc8167 0xfe41158c3304bd) (w 0x87c3258ab10b96 0x174033860709d2 0x22b444e88a50572 0x17b42be801b0182)) (q (w 0x17400e40db82de 0x181c04a87790766 0xc244d486b100ce 0x3044d480db068e) (w 0x238200ec01b0022 0x22413589110136 0x30400e8065068e 0x10e200ec01b0022))) (q (q (w 0x2092032c2e103fe 0x28c0d4409b885a 0x18c148876f0afe 0x20645d0820106ce) (w 0x3a404981411292 0x30400e83f10136 0x6c44383090066 0x5ba00ec2db02de)) (q (w 0x1e640b7406385f6 0x76031801c8127 0x17b4115836f0dcd 0x87c2fa82630c96) (w 0x19c303833f0a72 0x220c12882b900ba 0x6c0b788ad113a 0x4d4044889480c7))))))))) (q (q (q (q (q (q (q (q (w 0x19455e406380c6 0x17407480a7043e 0x22b444e82410572 0xc2a032c9a90036) (w 0x1e8a06dc01b0d82 0x1a4c10080310936 0x17406d802305fa 0xac003857d0bda)) (q (w 0x2e641f888191742 0x29c32b833b0696 0x18c032809b01d2 0x6c06089a902de) (w 0x2aa41284023803a 0xac09a86568057 0xae0b78aa307aa 0x6c0b789a70481))) (q (q (w 0x19344bd84d28063 0x244402280010d6a 0x2a8440c80db092a 0x3a443989b10076) (w 0x1743ff88250126 0xc432b833b000e 0x37401584f907e2 0x17cc1ea8aa317be)) (q (w 0x26a400e80230816 0x600d816f0182 0x85414980a704a5 0x22b443482410572) (w 0x21fa003c9a90036 0x1c044801d81ce 0x348c0dd801c800f 0x6c0608001000e)))) (q (q (q (w 0x1e21682428003 0x8e589833109a5 0x60008007120d 0x159c31084790885) (w 0x348a003c01b0f66 0x192c0c2402b823e 0x89c209821f0866 0x87431086230366)) (q (w 0x6c0b787b3000e 0xa2c30d8046800f 0x1e8404c8621043e 0x106c19b84730fc6) (w 0x5bc44e80071106 0x1b5c16b87db1132 0x3044d4802b0482 0xd92003c2150036))) (q (q (w 0x2f7c015c21b0ee6 0x21a400383d500e2 0x5bc0608899023e 0x1e000801b0d76) (w 0xdc2be83431865 0x1f7c43b80f309d2 0x91c0f7822b0022 0x19c31e80c310ce)) (q (w 0x6c0b782350c0e 0xc609a83470276 0x100201bc1770699 0x79402983191b36) (w 0x1c943968783031e 0x1a440c3821b0826 0x12d45ef80a3004e 0x219c0bc8aa9153a))))) (q (q (q (q (w 0x188c31287d310d6 0x373436d82230b36 0xc401b85f307aa 0x4941a3813502ee) (w 0x400d86bb02de 0x39c4054027800e 0x1f4c113802a8063 0x1ecc311821d0d76)) (q (w 0x39c0b78bdb0036 0x9c0bb8031014e 0x6c0608001000e 0x202c66c83648057) (w 0x2f7c10d80e70ee6 0x5dc01583d517b6 0x1aec0b780c1004e 0x1e00380010036))) (q (q (w 0xd8c0e5809704b5 0x2bc1a3813b0dae 0xae0738874804f 0x1c0578001004e) (w 0x2ac43728312804f 0x2ac16e8c0902da 0x1ecc3148625044e 0x1aec0b7857d0d26)) (q (w 0x4e201bc2db0036 0x4fc145403b827e 0x252414d81ff0032 0x1d34276813b01c2) (w 0x232c04182db02de 0x5ac43f8825112a 0x5ac2848bce80a7 0x18c18f829680c7)))) (q (q (q (w 0x14c0ef85150a12 0x23c10580e70aaa 0x20a029c01b002a 0x196029806386c6) (w 0x1fe28a850900fd 0x1a8c34d869506a5 0x137c0d886630032 0x107200cc01b09da)) (q (w 0xfec08184cd0dca 0x11400c887701fa 0x219c00d886f00fe 0x31c4058555018e) (w 0x14c014805300ca 0x6610584ed053a 0x48c03181db10d1 0x54200cc01900a6))) (q (q (w 0x1b4c0b34029990e 0x18e328818480a7 0x181c07f80470cfd 0x9bc13b88a50916) (w 0xa2c035889d07ee 0x18844d480710526 0x2bc36b816f070e 0x640608241042a)) (q (w 0x6c060808f0036 0xd8c04740658032 0x304032806b90d2 0x1aa032c01b0032) (w 0x6c00c80c1036e 0x18444e8406580ca 0x4ec0dc836b0cc6 0x82c032406b868e)))))) (q (q (q (q (q (w 0x1fe0b5887e80e3 0x38c0b78a9d03d1 0x19401d8071041a 0x202c66c886e8107) (w 0x1eca049c16f06c6 0x20c00d80930302 0xeea038c06500e2 0x4ec1a08085017a)) (q (w 0x1ecc31084ed042a 0x20c03880650036 0x19400c82f880cb 0x640b5890704da) (w 0x142cc406580ca 0x7a4272848b0c0e 0x5ac61e8a9d1222 0x13b40bf820d01d2))) (q (q (w 0x48c0b7807f0276 0x922002c0650086 0x61432582290922 0x4ec27683b706d6) (w 0x1403280438086 0x30404780058036 0x742038c01b0032 0x48c00c80c1000a)) (q (w 0xa2002c01b00e2 0x10c057402980f2 0x640b5890700ca 0x1c002c01b000a) (w 0x14dc0c740078962 0x21dc046886e8033 0x2403c868a8087 0xbc00381a1038a)))) (q (q (q (w 0xbc3318009800a 0x8a017c0050276 0x35e427184a5045a 0x140e9840d03ea) (w 0x1082011c3010036 0x18943b8876d0032 0x5bc3d9862906ca 0x6600d86bb000a)) (q (w 0x19618081d31b55 0x8c038c0270009 0x195c00d80050022 0x198c06840238746) (w 0x1e60df81cf013e 0x1c40d840d00c9 0x40440d40238046 0x1fe0118309000e))) (q (q (w 0x1fc09a812900c9 0x1c440d40238046 0x32c243407f800e 0x6e41b583130e82) (w 0x1c3d986290c4a 0x1400d80110396 0x15f416d869302de 0x20e00d86bb02de)) (q (w 0x138c2528c6f0295 0x2160e5834710ee 0x6e4271836b1669 0x20c16d8911068e) (w 0x39c4688011010a 0x1fc00d80050396 0xbd43c840238046 0xa3c10b806f1026))))) (q (q (q (q (w 0x1b4c13b80530516 0x19409d8449058a 0x8e03f802300a7 0x8c0028317004d) (w 0x9c18b881a804f 0x8e09a80070046 0x1c01180531035 0x9bc058828e8047)) (q (w 0x73c32f8663013e 0x1e40174027837e 0x2a0c05c402f8276 0x27c31082950f2a) (w 0x6740df81cf004e 0xa6c004816f000e 0xb6c3a680370d26 0x1400d81410d76))) (q (q (w 0x5bc2f6857d0276 0x1fb4011888d005e 0x1c0158007120e 0x4b422a88c28013) (w 0x89c06a80f90826 0x1ecc31486250042 0x1416d874d0d76 0x230a013c16f0036)) (q (w 0xc07c805906ee 0x82001c0050036 0x1aec3d986290c4a 0xbe0b7801b000a) (w 0x1d340a080270006 0x5bc00d800505b6 0x1e3411884308007 0x189407c8d690942)))) (q (q (q (w 0x5043d98629005e 0x1a4c00380370e9a 0x1aec0b780050afa 0xe00182db0036) (w 0x8c1d180330cae 0x5b4064812c804f 0xe8c0138018805f 0x6407387d28033)) (q (w 0x23ac6c24019804e 0x3612013c0090032 0x17b4014830d04ee 0x6409d80270afa) (w 0x152004c16f0012 0x260048023024a 0x6643b85d110dd 0x2011ca850e5d))) (q (q (w 0x2436b8005062e 0xb6c091886a8013 0x22141e283c30d26 0x9e00d86bb0012) (w 0x232c013813500a9 0x2445c83170012 0x48c00c4009800e 0x192c0fb8cc90a66)) (q (w 0x240578005080a 0x1884013c01b000e 0xcc0018882806f 0x11bc44140038082) (w 0x1e142008279009e 0x1b9c06b803d05ba 0x192c23c818503ee 0xa740ef84050d0a))))))) (q (q (q (q (q (q (w 0x17cc00d86bb000a 0x1894001803702de 0x1884004816f0c46 0x6c00a88ac8067) (w 0x21a44f98866806f 0xb5c2028dc70c96 0x2401b801b000a 0x188401982410b1e)) (q (w 0x1416b8007015e 0xce00480370036 0x6c00487b3006d 0x95a019c033007b) (w 0x188443489a9042a 0x3834236404f8012 0x219c1b88141190a 0x13c65b800d07ea))) (q (q (w 0x1409280030c3a 0x17b42be801b0d76 0x5bc00480370066 0x32dc7068b848007) (w 0x219c3e9837115d6 0x1aec002804f1b8e 0x5bc31286230066 0x240018241006e)) (q (w 0x302466440538036 0x227410f864b1562 0x188c310801b000a 0x4f202cc16f0c4a) (w 0x129427180590816 0x29cc4d48011114a 0xc12080530082 0x1416b8007015e)))) (q (q (q (w 0xdc31080330036 0x2bc18b803d0012 0x1e32001c0070012 0x35c237811101ee) (w 0x1014013864b030a 0x1894311862105ae 0x5bc5de8009006e 0x13c00d80b7036a)) (q (w 0x9e001841b000a 0x9c019cd7703f5 0x9e02780030612 0x2d946bb844310dd) (w 0x32dc2b1856708f2 0xc05b81b50c3a 0x6c35d800505ae 0x15f402786230c42))) (q (q (w 0xdc0b780270bda 0xc18480330012 0x12c3f74027809e 0xdac2ca8119022e) (w 0x2294176840f030a 0x1401b801b03ee 0x1014325831d0012 0x24002801b05ae)) (q (w 0xa2c03a832c8067 0x35417e81ff0526 0x5bc01080c505be 0x1f6c31080050036) (w 0x84412840218012 0x1641ec80210482 0x6c35d82d70612 0x1414e86250c46))))) (q (q (q (q (w 0xdc01985ed0afa 0xc31080270012 0xe013804102de 0xf2010cd7710d1) (w 0x2405783170006 0xfd44354003800e 0x226405b8041001a 0x9e00d80090006)) (q (w 0x108c6ff40339b8e 0xb6416d8885067e 0x9c019886b049e 0xf0c1e28899002a) (w 0x6c00480af0006 0x62001c007000a 0x30e44be853301ce 0xc002801b0356))) (q (q (w 0x30e40b98d3c8013 0x1ecc23d8623177a 0xc40d580090ace 0x1400d86bb02de) (w 0x41c00d40098006 0x37c1024019800a 0x2a42d481e50266 0x302426781210b9a)) (q (w 0x5bc2be80070036 0x1e0400280030356 0x5cc10d875b05ba 0x6ac2b3856318fe) (w 0x1430e80030d76 0x5bc2f6801b0afa 0x189469e8031004f 0x5bc00487b30c46)))) (q (q (q (w 0x26003802b0036 0x30e400c81731139 0x22942288623004e 0x6ac00885670f66) (w 0x2bc3ed82411106 0xc00386bb0012 0x26002801b02de 0x26004801d1159)) (q (w 0x2200cc70d024d 0x10dc2b3401d8112 0xc0d5801b18fe 0x18242834027800a) (w 0x141a015c6d7004e 0x116c05a40318f72 0x77c149828b0062 0x65c00289a90572))) (q (q (w 0x144418011114a 0x6ac03b40318036 0xce0b780050006 0x1a4c2e586e30621) (w 0xbc10281e703ca 0x1c16e84210eae 0x6ac00d8c7f0022 0x17b42be80050006)) (q (w 0x1b04309402f82de 0xcc44e83d3005e 0x68c2d2828b04ce 0x26a401582b914b2) (w 0x144418011114a 0x15f443482150036 0x854018816f0bda 0x74120800910d2)))))) (q (q (q (q (q (w 0x2600382430036 0x8e40e680cf0239 0x188443b82ed0702 0xcec3d9897d020a) (w 0xc0d58bbb10fe 0x76004801b000a 0x2400e8bbb1015 0x745dd8018803b)) (q (w 0x113c2b3401d8012 0x82013c0270b4a 0x2ba00ec009003a 0x21d400480071776) (w 0x2742004c007003a 0x238411580510866 0x1ffc0ef811504be 0x1b04013401d809a))) (q (q (w 0x15f42f6869308d2 0x1c640ff8133003a 0x1c63f878b0606 0xbf4100871d0e2e) (w 0xb6c3a683630ffe 0x6c09680f902de 0xc07080050356 0xc1b188950276)) (q (w 0x1c1b18824800f 0x1e004842d0006 0x1c00ec42d1911 0x2442003c0090006) (w 0x20940d5814912fa 0xc00d800506c6 0xc003801d01f6 0xd8c00040078012)))) (q (q (q (w 0x2400380050006 0x6c01280428003 0x5bc2f985ed000a 0x1f7c085808a800f) (w 0x6c135840f045a 0x2627187d3000a 0x2ac31e8c091515 0x1f4c002801b10de)) (q (w 0x18a00ec16f0afa 0x104c23f8b650866 0x18a463f85630ace 0x1400d87b30c4a) (w 0x1944218402182de 0x6e41b58741030a 0x74010819d035a 0x4443b87d30012))) (q (q (w 0xd1c6e381750c52 0x6c3d986250d76 0x1c0b78003000a 0x46e3886710fe) (w 0x46e38018800f 0x1e0008d23000e 0x26001836311c1 0xd8c06c81ff0025)) (q (w 0x5bc11d80090be6 0x2442004c01b0006 0x44001800906c6 0xeb2004c01b000a) (w 0x1ac3ea86190316 0x129427180d903fe 0xd8c488813b068e 0xc00880090bda))))) (q (q (q (q (w 0x16002801b02de 0xc00283631129 0x1600380010376 0x22b2004c3630005) (w 0x1c0028009085a 0x1409a8000800b 0x10b46448002800f 0x1c0028d7710d2)) (q (w 0x140388000800b 0xc1b080148003 0x10b45d240058036 0x2214091886b05b6) (w 0x1e00280010036 0xc1b180fb1195 0x22640038bbb10d6 0x165c000c0050002))) (q (q (w 0x1619380008007 0x2003c94f0001 0xf9c00040098c0a 0x4e1f180008023) (w 0x200ac6030001 0x7ac00040198432 0x762c580008037 0x2010c58d0001)) (q (w 0x16c400040258b72 0xae1f78000804f 0x2017c3ed0001 0xb3400040318b6a) (w 0xde0c480008067 0x201eccb50001 0xc3c000404393c2 0x13e47780008097)))) (q (q (q (w 0x2028cd670001 0x36dc0004053897a 0x18e315800080b3 0x2032cbf90001) (w 0xde4000406b859e 0x1d66cf800080e3 0x203bc0f50001 0xc1f040798806)) (q (w 0x20e0de800080ff 0xeaa042c4c70001 0x183400040038006 0xb601680008117) (w 0x2046c1370001 0x424000408f8652 0x25e09780008127 0x204cc1e10001))) (q (q (w 0x574000409b817e 0x28e22f8000813f 0x2054c48f0001 0x2c2c00040818102) (w 0x2c612c80008157 0x205ac17b0001 0x311c00040b79116 0x2e602088ac8003)) (q (w 0xde01b83750525 0x1b6a009c0130049 0x9c1e78621160a 0x53443440258062) (w 0xc841918b7a8063 0xde00c8036817b 0x21a205fc26d120d 0x19b2060c87f06c2)))))))) (q (q (q (q (q (q (w 0x1a5c34e86a503a6 0x264021808f00c6 0x1a5c64d40c38012 0x10c67583cd047a) (w 0x4ec04c803d04ba 0xb619d802d0012 0x1a74352801d0cd9 0x2415f8012803b)) (q (w 0x1ecc15440138132 0x21401387530c42 0xf600280990012 0xd6443080cd0d55) (w 0x140c01e86a50087 0x264009868b0a52 0x1448380090276 0x10a01ec0c300aa))) (q (q (w 0x1a74352801d02ae 0x1400480250d2e 0xf409d80990026 0x17c15d8850804b) (w 0x321c052825f0d56 0x26400982e9075a 0xa400280090276 0xf32012c055004a)) (q (w 0x4c4352802102fa 0x6e416980948053 0x14004834700ce 0xec01281350396) (w 0x21d403f8866804b 0xd8c43587d31016 0xf601284c100d6 0x202c0d580e30045)))) (q (q (q (w 0x2fc1b1833b0d6a 0x39c04f803d004a 0x2410a80d28047 0x22a01ec2e5066a) (w 0x6ac04c8c050d2e 0x1384252882501c2 0x241a021c02510fe 0x2254021805580fe)) (q (w 0x209446587ff0982 0x5140124043804a 0x10e43f80430d6a 0x225402a84e100c9) (w 0x1ffc2608025007a 0x8c41280431196 0x3f44b580488047 0x2ad443b886708f2))) (q (q (w 0x1400881ab06c6 0x94011802d00fa 0x25b443b40098012 0x25b2008c3630336) (w 0x44405881d0f1e 0x940118009017e 0x1ac05389068013 0x39c0048825004a)) (q (w 0x20a004c03b012e 0x97a004c0090e1a 0xa2c03780cd00d2 0x1c404c82930056) (w 0x1416980090032 0x2ca011c0030023 0x26433f828b0156 0x8c55a84790032))))) (q (q (q (q (w 0x1416980031016 0x107c5b281628047 0x13414a81790c12 0x1f441808b7b079e) (w 0x72c0e984bf0296 0x17c43e9886b0746 0x494252800910de 0x9600284e3068e)) (q (w 0xa4c019806100f5 0x1ecc3108099011e 0x8c1a38247004a 0x1aec00f800305a6) (w 0x54008400390fe 0x324414d8158803f 0xb6c0d5869d016e 0x225441280270056))) (q (q (w 0x1c404c88cb11c2 0x1400483630032 0xe0018015003e 0x26414580cd04b9) (w 0xb4c00fc0050032 0xe0018347002a 0x4ec04c8015006d 0xc012c0090047)) (q (w 0x11c6de40038112 0x64055802b00d2 0x1404c80710066 0xcec00a82d3021a) (w 0x8c0048003026a 0x82401340038012 0x12c401240218042 0x4600880248047)))) (q (q (q (w 0x449e4025802a 0x19f401384930502 0x5404c8077011e 0x2fc125813b0032) (w 0x60048003004a 0xc000833b0141 0x1c0478492804b 0xcec00a809900ee)) (q (w 0x2fc12580190012 0x8c01280030002 0x2ec134837e8003 0xd1c00a82d30772) (w 0x1e002824b0012 0x1c05d82810fa9 0x241a3801505a6 0x400180050496))) (q (q (w 0x60448001026a 0x50c0af86b70021 0x13b403b8491002a 0x1ea003c0010007) (w 0xabc052828d0016 0xcc12f833b019a 0x11e4248841f009a 0x26433e80a3079e)) (q (w 0x13b400a807100ee 0x2e002813b0032 0x5ac00488e10be2 0x2c0014011800a) (w 0x14004886f0be2 0x1c1b180108007 0x607380010006 0x443780411139)))))) (q (q (q (q (w 0x405c887e8007 0x21a402e81c8800f 0xa7400f40098d96 0x2e0008349002a) (w 0x11a008c42d000d 0x2ac33e84930122 0x26414e806b005e 0x5400c807700e2)) (q (w 0x436b82d7000a 0x386c5298544803f 0xf1c2bd8113034e 0x841e7802b004e) (w 0x1c40498099053a 0xc2f880450032 0x400280150162 0x1a001c01f0016))) (q (q (w 0xe00080030012 0xc00a80410169 0xc408f80108007 0x400180af015a) (w 0xa400d40038246 0x18c0e980508013 0x2e00a809900e2 0x241e78b1d10d1)) (q (w 0x2c057801500e2 0x21a2004c001101e 0x22b40008363159e 0x26400480030072) (w 0x2c1b080038002 0x24c02980748013 0xae4287809900e2 0xc3658057001a)))) (w 0x3c009000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,193),(1,1245248),(2,102),(3,14295662744),(7,116560312934465),(9,1679561),(10,233),(11,128657491853475),(12,237),(14,135255165714636),(15,117106512207969),(19,129757943185572),(23,14295867589),(31,15771787292),(32,532533),(34,13423403111),(35,1076488965479981159),(37,15772024995),(39,1941628),(40,128657491927237),(44,118761551708293),(54,117659824472129),(56,196),(57,1139527266038120513),(59,2097360),(60,2072802),(64,14295834777),(67,954878033189175392),(70,12282257561),(73,247),(76,165),(77,1044931882318585992),(78,14227611673),(84,127557846081732),(85,1925284),(89,1076488965278654567),(94,1053941275294072860),(96,1135012671293653021),(145,181),(181,2072672),(201,1135023667216285760),(224,139105000063029),(233,14698586140),(252,16577650814),(259,16846250110),(272,959372282202423324),(291,1044936280432124037),(304,17248010336),(308,16040943742),(314,1126030764565946531),(319,71333338764831306229579879),(326,1062946280492531852),(334,177),(442,116561655931021),(483,108312768168068),(505,954875284611965060),(534,2072629),(560,74357018553099709329178777),(629,119311307055200),(644,14698586208),(971,495452590436966473),(1025,9076770979995400216723),(1444,1062977069368344687),(1494,138548666179608),(1558,1053962173263970376),(1604,138551350435869),(1763,1482905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1c04e80731759 0x882001c1230006 0x436b8c890002 0x1e000801f10d2) (w 0x144134820704e9 0x200c0e984bf078e 0x7e425284e300b2 0xc04080450032)) (q (w 0x74c6164009800a 0x1c404c802f0156 0x1e5a005c0030102 0x105c2bd84791692) (w 0x1c404c83cf004e 0x17c400c8015053a 0x2c006c00507f6 0x1c00f800900da))) (q (q (w 0xc6e3800706c2 0x24442718460800f 0x9c017801d001a 0x5404980710132) (w 0x114003804f11c2 0x1400180010102 0xbc287801c800f 0x1c049807100f2)) (q (w 0x2640558050800f 0xc00384eb0152 0x1e0038509002a 0x4003800f0325) (w 0xd413f825e8013 0xc002809900b6 0x11c033809a8017 0xc21e844907e6)))) (q (q (q (w 0x2ca006c007000a 0xdd41f9828d087e 0x5a002c007000a 0x3400280130096) (w 0x21c03b867f04c2 0x1c4004800b078e 0x6400a8099053a 0x7044344005800e)) (q (w 0x14365816b001e 0x1600380010032 0xcfc0468247078d 0xc00a829d00e2) (w 0x10b44344003800a 0x64a002c16b001e 0x2f2004c0070002 0x402080c1007e))) (w 0x1c004800f0006 0x48c0038001000a 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h22 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h110 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,Z873,Z1791,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z305 7),Z4033,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1103,(R Z2034 u56 56),(R u120 Z2909 120)⟩,⟨⟨Z514,Z4133,Z514,Z514⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u110 (R u101 Z2310 101) 110),Z3293⟩,⟨(R u7 Z723 7),(R u93 Z1580 93),(R u57 Z2497 57),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3954,(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,Z1852,Z2753⟩,⟨⟨Z334,Z4069,Z334,Z334⟩,(R u71 Z1161 71),(R u57 Z2083 57),(R u121 Z2941 121)⟩,⟨⟨Z544,Z4157,Z544,Z544⟩,Z1381,(R u110 Z2372 110),Z3325⟩,⟨Z764,Z1604,Z2557,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3974,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z952 84),(R u101 Z1895 101),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z370 71),Z4089,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 (R u84 Z1215 84) 120),Z2170,(R u57 Z3116 57)⟩,⟨(R Z593 u74 74),(R u84 Z1431 84),Z2401,Z3417⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),Z2606,Z3854⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4012 u22 22),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1020 84),(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨⟨Z452,Z4112,Z452,Z452⟩,(R u57 Z1250 57),Z2251,Z3225⟩,⟨Z652,(R u30 Z1516 30),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3503⟩,⟨Z809,Z1735,Z2642,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3941 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z891 84),Z1817,Z2700⟩,⟨⟨(R u7 Z316 7),Z4039,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1123 u94 94),(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,Z1341,(R u110 Z2356 110),Z3300⟩,⟨(R u71 Z736 71),Z1584,(R u121 Z2516 121),Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3961 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z915,Z1867,(R (R Z2777 u22 22) u56 56)⟩,⟨⟨(R u7 Z341 7),Z4073,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z551,Z1388,(R u110 Z2376 110),Z3352⟩,⟨Z770,Z1639,(R (R Z2565 u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3999 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z999 84),(R u101 Z1901 101),Z2799⟩,⟨⟨(R u1 Z396 1),Z4094,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z597,(R Z1443 u124 124),Z2409,Z3427⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨Z189,Z4019,Z189,Z189⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u37 (R u7 Z1962 7) 37),Z2858⟩,⟨⟨Z456,Z4116,Z456,Z456⟩,(R u121 Z1270 121),Z2258,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z680,(R u30 (R (R Z1525 u22 22) u29 29) 30),(R u110 Z2463 110),Z3545⟩,⟨(R u1 Z821 1),Z1753,Z2646,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1828,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1127 u94 94),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨⟨Z529,Z4145,Z529,Z529⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u110 Z2362 110),(R Z3313 u124 124)⟩,⟨(R u71 Z745 71),Z1589,(R u121 Z2529 121),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3966,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u37 Z1873 37),Z2784⟩,⟨⟨(R u71 Z362 71),Z4080,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1175 71),Z2117,(R u121 Z3039 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1392,(R u110 Z2381 110),Z3382⟩,⟨Z775,(R Z1653 u94 94),(R Z2589 u122 122),Z3774⟩⟩,⟨⟨⟨Z159,(R Z4004 u22 22),Z159,Z159⟩,(R u84 Z1005 84),(R u37 Z1908 37),Z2824⟩,⟨⟨(R u65 Z431 65),Z4102,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u84 Z1225 84),Z2206,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z626,(R (R u93 Z1494 93) u94 94),Z2418,Z3469⟩,⟨Z799,Z1723,(R (R Z2620 u59 59) u179 179),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z288,Z4023,Z288,Z288⟩,Z1053,(R u101 (R u71 Z1988 71) 101),(R u120 Z2890 120)⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,(R u121 Z1277 121),Z2267,Z3251⟩,⟨(R (R Z699 u74 74) u94 94),Z1560,(R u110 Z2474 110),Z3602⟩,⟨(R u65 Z843 65),Z1759,(R u60 Z2655 60),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3950,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z903 84),(R (R Z1840 u44 44) u164 164),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z330 71),Z4065,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨Z538,Z4151,Z538,Z538⟩,(R (R Z1367 u59 59) u155 155),(R u110 Z2368 110),Z3321⟩,⟨(R u71 Z751 71),(R u93 Z1594 93),Z2547,Z3689⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3970,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z945 84),(R u101 Z1889 101),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z366 71),Z4085,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1209 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨Z581,Z1423,Z2388,Z3388⟩,⟨Z779,Z1657,(R Z2593 u122 122),Z3820⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4008 u22 22),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1011 84),(R u101 Z1934 101),(R u120 Z2834 120)⟩,⟨⟨Z446,Z4106,Z446,Z446⟩,Z1235,Z2220,(R u30 Z3167 30)⟩,⟨(R u93 Z637 93),(R (R u93 Z1498 93) u94 94),Z2432,Z3495⟩,⟨Z803,Z1728,Z2637,Z3906⟩⟩,⟨⟨⟨Z293,Z4027,Z293,Z293⟩,(R u93 Z1060 93),Z2011,(R u120 Z2903 120)⟩,⟨⟨Z496,Z4129,Z496,Z496⟩,(R u30 Z1294 30),(R Z2275 u124 124),Z3261⟩,⟨(R u7 Z714 7),Z1572,Z2486,Z3610⟩,⟨(R u65 Z851 65),Z1765,(R u84 Z2677 84),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3937,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,Z1799,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u7 Z306 7),Z4035,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1105,Z2048,(R u120 Z2910 120)⟩,⟨⟨Z515,Z4134,Z515,Z515⟩,(R (R Z1338 u74 74) u122 122),(R u110 (R u101 Z2311 101) 110),Z3294⟩,⟨(R u7 Z725 7),(R u93 Z1581 93),(R u57 Z2499 57),Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,Z1861,Z2758⟩,⟨⟨(R u7 Z335 7),Z4070,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1163 71),Z2086,(R u121 Z2942 121)⟩,⟨⟨Z545,Z4160,Z545,Z545⟩,Z1384,(R u110 Z2373 110),Z3327⟩,⟨Z765,Z1606,Z2560,Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3975,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u101 Z1896 101),Z2796⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,(R u120 Z1217 120),Z2183,(R u57 Z3117 57)⟩,⟨(R Z594 u74 74),Z1432,Z2404,Z3420⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),Z2607,Z3866⟩⟩,⟨⟨⟨Z185,(R Z4015 u22 22),Z185,Z185⟩,(R u84 Z1021 84),(R u110 (R u101 Z1939 101) 110),Z2843⟩,⟨⟨Z453,Z4113,Z453,Z453⟩,(R u57 Z1251 57),Z2253,Z3226⟩,⟨(R u30 Z655 30),(R u30 Z1519 30),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3505⟩,⟨Z811,Z1750,Z2643,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z892 84),Z1818,(R u37 Z2703 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4040,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1124 u94 94),(R u120 Z2054 120),(R u57 Z2925 57)⟩,⟨⟨Z523,Z4140,Z523,Z523⟩,Z1353,(R u110 Z2358 110),(R u120 Z3304 120)⟩,⟨(R u71 Z739 71),Z1585,(R u121 Z2519 121),Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3962,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,Z1868,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z343 7),Z4074,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨Z557,Z1389,(R u110 Z2377 110),Z3353⟩,⟨Z771,Z1641,Z2573,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4000 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1000 84),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨(R u1 Z402 1),Z4099,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1222,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R Z598 u74 74),(R u93 Z1487 93),Z2411,Z3430⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u59 59) u179 179),Z3897⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4020,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u37 (R u7 Z1971 7) 37),(R u120 Z2886 120)⟩,⟨⟨Z457,Z4117,Z457,Z457⟩,(R u121 Z1271 121),Z2260,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u110 Z682 110),Z1553,(R u110 Z2464 110),Z3546⟩,⟨(R u1 Z827 1),Z1754,Z2647,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,Z1831,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z322 71),Z4044,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1128 u94 94),Z2059,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z531,Z4146,Z531,Z531⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u110 Z2365 110),Z3317⟩,⟨(R u71 Z746 71),(R u93 Z1590 93),(R u121 Z2532 121),Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z940 u20 20),(R u37 Z1879 37),Z2786⟩,⟨⟨(R u71 Z363 71),Z4082,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1177,Z2126,(R u121 Z3040 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1393,Z2382,Z3384⟩,⟨Z776,(R Z1654 u94 94),Z2590,Z3810⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4005 u22 22),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1007 84),(R u37 Z1911 37),(R Z2829 u56 56)⟩,⟨⟨(R Z436 u74 74),Z4103,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u120 (R u84 Z1226 84) 120),Z2217,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u93 Z628 93),(R (R u93 Z1495 93) u94 94),Z2420,Z3472⟩,⟨Z800,Z1724,Z2630,Z3903⟩⟩,⟨⟨⟨Z289,Z4024,Z289,Z289⟩,(R u93 Z1054 93),(R u101 (R u71 Z1997 71) 101),(R u120 Z2894 120)⟩,⟨⟨Z461,Z4121,Z461,Z461⟩,(R u121 (R u93 Z1279 93) 121),(R Z2270 u124 124),Z3258⟩,⟨Z705,Z1562,(R u110 Z2477 110),Z3604⟩,⟨(R u65 Z845 65),Z1760,(R u60 Z2661 60),Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,Z3951,Z35,Z35⟩,(R u84 Z904 84),(R (R Z1842 u44 44) u164 164),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z331 71),Z4066,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1146 7),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z540,Z4152,Z540,Z540⟩,Z1369,(R u110 Z2369 110),Z3322⟩,⟨Z754,(R u93 Z1595 93),Z2548,Z3690⟩⟩,⟨⟨⟨Z88,Z3971,Z88,Z88⟩,(R u84 Z947 84),(R u101 Z1890 101),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z367 71),Z4086,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z582,(R u84 Z1425 84),Z2389,Z3390⟩,⟨Z780,(R Z1658 u94 94),Z2594,Z3823⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4009 u22 22),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1017 84),(R u101 Z1935 101),(R u120 Z2836 120)⟩,⟨⟨Z447,Z4107,Z447,Z447⟩,(R u57 Z1239 57),Z2221,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u93 Z641 93),(R u93 Z1499 93),Z2435,Z3496⟩,⟨Z804,Z1729,Z2638,Z3909⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4028,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1064 93),Z2022,(R u120 Z2906 120)⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,(R u30 Z1305 30),(R (R Z2299 u46 46) u173 173),Z3262⟩,⟨(R u7 Z716 7),(R Z1574 u29 29),Z2488,Z3613⟩,⟨(R u65 Z856 65),Z1773,(R u120 Z2679 120),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z885 u20 20) u22 22),Z1813,(R u84 Z2689 84)⟩,⟨⟨(R u7 Z314 7),Z4036,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1108,(R u120 Z2051 120),(R u120 Z2911 120)⟩,⟨⟨Z519,Z4135,Z519,Z519⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u101 Z2317 101),(R u120 Z3298 120)⟩,⟨(R Z728 u143 143),(R u93 Z1582 93),(R u57 Z2503 57),Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3958,(R u1 Z42 1),(R u1 Z42 1)⟩,Z909,Z1865,Z2770⟩,⟨⟨(R u7 Z339 7),Z4071,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z546,Z4161,Z546,Z546⟩,Z1386,(R u110 Z2374 110),Z3328⟩,⟨Z768,(R u30 Z1609 30),(R (R Z2562 u58 58) u178 178),Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R u101 Z1898 101),Z2797⟩,⟨⟨Z387,Z4091,Z387,Z387⟩,(R u84 Z1219 84),Z2185,(R u121 Z3132 121)⟩,⟨(R Z595 u74 74),(R u84 Z1434 84),Z2406,Z3424⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2610,Z3868⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4016 u22 22),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1022 84),(R u110 (R u101 Z1940 101) 110),Z2845⟩,⟨⟨Z454,Z4114,Z454,Z454⟩,(R u121 Z1265 121),Z2254,Z3231⟩,⟨(R u30 Z664 30),(R u30 (R (R Z1521 u22 22) u29 29) 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩,⟨(R u1 Z814 1),Z1751,Z2644,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z894 84),Z1819,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z319 71),Z4041,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1125,Z2055,(R u57 Z2926 57)⟩,⟨⟨Z525,Z4141,Z525,Z525⟩,Z1355,(R u110 Z2359 110),(R u120 Z3305 120)⟩,⟨(R u71 Z740 71),Z1586,(R u121 Z2523 121),Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3963,(R u65 Z62 65),(R u65 Z62 65)⟩,Z928,Z1869,(R u120 Z2781 120)⟩,⟨⟨(R u7 Z344 7),Z4077,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1390,(R u110 Z2378 110),Z3359⟩,⟨Z773,Z1642,Z2586,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4002 u22 22),Z141,Z141⟩,(R u84 Z1001 84),Z1905,Z2817⟩,⟨⟨(R Z410 u137 137),Z4100,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u120 Z1223 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3142 121)⟩,⟨Z599,(R u93 Z1490 93),Z2414,Z3443⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R (R Z2618 u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨Z285,Z4021,Z285,Z285⟩,Z1050,(R u37 (R u7 Z1973 7) 37),(R u120 Z2887 120)⟩,⟨⟨Z458,Z4118,Z458,Z458⟩,(R u121 (R u93 Z1274 93) 121),Z2262,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u110 Z687 110),Z1558,(R u110 Z2465 110),Z3599⟩,⟨(R Z833 u145 145),Z1755,(R u60 Z2649 60),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z901 84),Z1837,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z327 71),Z4048,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,Z2064,(R u121 Z2935 121)⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 Z2366 110),Z3318⟩,⟨(R u71 Z748 71),(R u93 Z1591 93),Z2537,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3968,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z942 u20 20),(R u37 Z1880 37),Z2788⟩,⟨⟨(R u71 Z364 71),Z4083,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1182,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨Z577,Z1421,Z2383,Z3385⟩,⟨Z777,(R Z1655 u94 94),(R Z2591 u122 122),Z3813⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4006 u22 22),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1008 84),(R u101 Z1932 101),(R Z2830 u56 56)⟩,⟨⟨Z443,Z4104,Z443,Z443⟩,(R u120 (R u84 Z1227 84) 120),Z2218,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u93 Z631 93),(R (R u93 Z1496 93) u94 94),Z2427,Z3488⟩,⟨Z801,Z1726,Z2632,Z3904⟩⟩,⟨⟨⟨Z290,Z4025,Z290,Z290⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R u120 Z2896 120)⟩,⟨⟨Z465,Z4123,Z465,Z465⟩,(R u121 (R u93 Z1280 93) 121),(R Z2272 u124 124),Z3259⟩,⟨(R u7 Z710 7),Z1563,Z2479,Z3608⟩,⟨(R u65 Z847 65),Z1761,(R u120 Z2674 120),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3952,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z905 84),(R (R Z1843 u44 44) u164 164),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z332 71),Z4067,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z541,Z4153,Z541,Z541⟩,Z1374,(R u110 Z2370 110),Z3323⟩,⟨Z758,Z1597,Z2553,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3972,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z948 84),(R u101 Z1891 101),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z368 71),Z4087,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1212 120),(R u110 Z2148 110),(R u57 Z3110 57)⟩,⟨Z591,Z1426,Z2392,Z3413⟩,⟨Z785,Z1659,Z2600,Z3824⟩⟩,⟨⟨⟨Z182,(R Z4010 u22 22),Z182,Z182⟩,(R u84 Z1018 84),(R u110 (R u101 Z1936 101) 110),(R u120 Z2837 120)⟩,⟨⟨Z450,Z4108,Z450,Z450⟩,(R u57 Z1244 57),Z2222,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u93 Z644 93),(R u30 Z1512 30),Z2444,Z3500⟩,⟨Z806,Z1732,Z2639,Z3910⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4029,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1067 93),Z2026,(R u120 Z2907 120)⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 (R u101 Z2304 101) 110),Z3263⟩,⟨(R u7 Z720 7),(R Z1577 u29 29),(R u57 Z2490 57),Z3632⟩,⟨Z859,Z1787,(R u120 (R u84 Z2680 84) 120),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3939,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z887 u20 20) u22 22),Z1814,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u7 Z315 7),Z4037,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1121,Z2052,(R u57 Z2923 57)⟩,⟨⟨Z520,Z4138,Z520,Z520⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u101 Z2320 101),(R u120 Z3299 120)⟩,⟨(R u71 Z733 71),(R u93 Z1583 93),Z2511,Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,Z1866,(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u7 Z340 7),Z4072,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,Z1387,(R u110 Z2375 110),Z3351⟩,⟨Z769,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z997 84),(R u101 Z1899 101),Z2798⟩,⟨⟨(R u1 Z389 1),Z4092,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1220 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3136 121)⟩,⟨(R Z596 u74 74),(R u84 Z1437 84),Z2408,Z3425⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),Z2613,Z3895⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4017,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1023,Z1958,Z2847⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,(R u121 (R u93 Z1268 93) 121),Z2256,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z674 u46 46) u142 142),(R u30 (R (R Z1524 u22 22) u29 29) 30),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3521⟩,⟨(R u1 Z819 1),Z1752,Z2645,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z895,Z1825,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z320 71),Z4042,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨⟨Z526,Z4142,Z526,Z526⟩,Z1358,(R u110 Z2361 110),(R u120 Z3310 120)⟩,⟨(R u71 Z742 71),Z1588,(R u121 Z2525 121),Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z1870,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z361 71),Z4078,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1174 71),Z2112,(R u121 Z3038 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1391,(R u110 Z2380 110),Z3373⟩,⟨Z774,Z1651,(R Z2588 u122 122),Z3757⟩⟩,⟨⟨⟨Z156,(R Z4003 u22 22),Z156,Z156⟩,(R u84 Z1002 84),(R u37 Z1906 37),Z2821⟩,⟨⟨(R u65 Z424 65),Z4101,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1224 120),Z2201,(R u121 Z3143 121)⟩,⟨(R (R Z623 u5 5) u29 29),(R u93 Z1493 93),Z2415,Z3446⟩,⟨Z798,Z1712,(R (R Z2619 u59 59) u179 179),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z287,Z4022,Z287,Z287⟩,(R u93 Z1051 93),(R u37 (R u7 Z1974 7) 37),(R u120 Z2889 120)⟩,⟨⟨Z459,Z4119,Z459,Z459⟩,(R u121 Z1276 121),Z2264,Z3246⟩,⟨(R u110 Z693 110),Z1559,(R u110 Z2473 110),Z3601⟩,⟨(R u65 Z840 65),Z1758,Z2650,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3949,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z902 84),(R (R Z1839 u44 44) u164 164),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z328 71),Z4049,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨Z535,Z4148,Z535,Z535⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u110 Z2367 110),Z3319⟩,⟨(R u71 Z749 71),(R u93 Z1592 93),Z2541,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3969,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z944 84),(R u37 (R Z1888 u5 5) 37),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z365 71),Z4084,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R Z3050 u124 124)⟩,⟨Z579,(R u84 Z1422 84),Z2385,Z3386⟩,⟨Z778,(R Z1656 u94 94),(R Z2592 u122 122),Z3816⟩⟩,⟨⟨⟨Z178,(R Z4007 u22 22),Z178,Z178⟩,(R u84 Z1009 84),(R u110 (R u101 Z1933 101) 110),(R u120 Z2833 120)⟩,⟨⟨Z444,Z4105,Z444,Z444⟩,(R u120 Z1228 120),Z2219,Z3158⟩,⟨(R u93 Z635 93),(R (R u93 Z1497 93) u94 94),Z2430,Z3491⟩,⟨Z802,Z1727,Z2633,Z3905⟩⟩,⟨⟨⟨Z292,Z4026,Z292,Z292⟩,(R u93 Z1058 93),(R u101 (R u71 Z2000 71) 101),(R u120 Z2899 120)⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,Z1288,(R Z2274 u124 124),Z3260⟩,⟨(R u7 Z713 7),Z1571,Z2480,Z3609⟩,⟨(R u65 Z849 65),Z1763,Z2676,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3953,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z906 84),(R (R Z1844 u44 44) u164 164),Z2748⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4068,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1149 7),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,Z1379,(R u110 Z2371 110),Z3324⟩,⟨Z759,Z1598,Z2554,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3973,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z950 84),(R u101 Z1892 101),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z369 71),Z4088,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1213 84),(R (R Z2167 u74 74) u122 122),(R u57 Z3111 57)⟩,⟨Z592,(R u84 Z1428 84),Z2394,Z3415⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),Z2604,Z3825⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4011 u22 22),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1019 84),(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨⟨Z451,Z4109,Z451,Z451⟩,(R u57 Z1245 57),Z2250,Z3211⟩,⟨(R Z647 u69 69),(R u30 Z1513 30),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3501⟩,⟨Z808,Z1734,Z2641,Z3912⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1072 u69 69),Z2029,(R u120 Z2908 120)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R (R Z1336 u94 94) u122 122),(R u110 (R u101 Z2307 101) 110),(R u120 Z3292 120)⟩,⟨(R u7 Z722 7),(R Z1579 u29 29),(R u57 Z2493 57),Z3633⟩,⟨Z864,Z1788,(R u84 Z2683 84),Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
