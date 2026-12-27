import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2294154 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12885934144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 6107603027) (lf 3326231)) (node (lf 1433759) (lf 132503030849709) (lf 53332555816989) (lf 3342667)) (node (lf 100615985488019) (lf 8523358271) (lf 1071984270166769830) (lf 3219847)) (node (lf 35736342732817) (lf 44535120437257) (lf 24831082578) (lf 10469531676))) (node (node (node (lf 4630683653) (lf 16643981379) (lf 4630683653) (lf 4630683653)) (lf 10994736874783114616866) (lf 120960776315076) (lf 3260711)) (node (lf 14027071633) (lf 4026826772) (lf 1826911) (lf 3178845)) (node (lf 14563877001) (lf 1581121) (lf 1117024664621220008) (lf 11543830572)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 140753327849660) (lf 13087604776))) (node (node (node (lf 1630343) (lf 15033172047) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 118761685827734) (lf 3359031)) (node (lf 46731190542357) (lf 16711606425) (lf 1585320401457348640) (lf 3408231)) (node (lf 8117414155484147122316) (lf 581699) (lf 15906480301) (lf 14362402902)) (node (lf 2751766563) (lf 15906480325) (lf 1157561459784024256) (lf 13892943916))) (node (node (node (lf 7379454313395251101828) (lf 126458199326806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416622125) (lf 119311307448473) (lf 3547567)) (node (lf 954846693886673028) (lf 4362575917) (lf 7315431461) (lf 3457393)) (node (lf 10671579287) (lf 117111478853765) (lf 131407076245678) (lf 10201096216)) (node (lf 30239321546787) (lf 53331750395977) (lf 3383707) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 1597519) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 6107586579) (lf 3473689)) (node (lf 2214731785) (lf 106114751766673) (lf 12839366271999406604316) (lf 3391829)) (node (lf 13745439023113) (lf 69823350956079) (lf 136905372803303) (lf 3408255)) (node (lf 53328528744465) (lf 1477224663142137864) (lf 3080313) (lf 13892812828))) (node (node (node (lf 13221601413) (lf 13422420040) (lf 13221601413) (lf 13221601413)) (lf 26941055131685) (lf 120960574849172) (lf 3408169)) (node (lf 1812127763) (lf 170428463505446) (lf 53332690001951) (lf 3293535)) (node (lf 6107127827) (lf 1441187619047702560) (lf 13355938164705535475754) (lf 12886007872)) (node (lf 8265006124671624741008) (lf 1679437) (lf 210015244501054) (lf 116559507521576))) (node (node (node (lf 22541666230281) (lf 16107823216) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 119311441764553) (lf 3506487)) (node (lf 46731190509573) (lf 16711491737) (lf 9445746397716005191888) (lf 3539303)) (node (lf 4228128799) (lf 1630403) (lf 69826572574827) (lf 15436144742)) (node (lf 3020234789) (lf 15906480269) (lf 3227907) (lf 126455380754476))) (node (node (node (lf 95118293049477) (lf 126458870415456) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605737) (lf 136904298930329) (lf 3260743)) (node (lf 30238650343447) (lf 4362575917) (lf 195720318058532) (lf 3359091)) (node (lf 14966579351) (lf 56630687899719) (lf 62129856716849) (lf 13892780056)) (node (lf 56628540153895) (lf 62128917192777) (lf 3162383) (lf 12214845494)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 1333091880732508168) (lf 51132995624981) (lf 3244315)) (node (lf 5436088337) (lf 132504104607889) (lf 123709890928797) (lf 3359063)) (node (lf 1261025489527668744) (lf 8523341879) (lf 136904835915945) (lf 3539327)) (node (lf 87046200935750735069642768) (lf 128107668906181) (lf 16712016089) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 123158724870216) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 52232641372183) (lf 3522857)) (node (lf 84672462880915) (lf 1396149973036613654) (lf 123160269275294) (lf 3440993)) (node (lf 1286173) (lf 12953559217) (lf 7315742765) (lf 13422362631)) (node (lf 6644080675) (lf 6241755205) (lf 17249018049) (lf 131952670539816))) (node (node (node (lf 79790579942186610048679940) (lf 1695870) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 123709622509721) (lf 3440955)) (node (lf 86321931657363) (lf 136352328122520) (lf 9445746396616225063072) (lf 3211631)) (node (lf 4228112407) (lf 5704851525) (lf 69826438324327) (lf 16644104312)) (node (lf 2751766533) (lf 647239) (lf 3293443) (lf 105565330604086))) (node (node (node (lf 253959) (lf 131956831289446) (lf 253959) (lf 253959)) (lf 35737416572945) (lf 9150593986187843141784) (lf 3424585)) (node (lf 47832447049751) (lf 12953559213) (lf 61029808136231) (lf 3375481)) (node (lf 35736342749213) (lf 127008023060679) (lf 1657386792527724592) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 101553901283135817486237712) (lf 3293455) (lf 12885549120)))) (node (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 1400875) (lf 1531274456545771540) (lf 3277089)) (node (lf 10805715081) (lf 4026826772) (lf 121510330736797) (lf 3490135)) (node (lf 119307817394327) (lf 69823216672799) (lf 132506789159081) (lf 10470088732)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 2105533) (lf 94569274638376))) (node (node (node (lf 581639) (lf 14227767375) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 1540282755446259734) (lf 3178801)) (node (lf 1946329107) (lf 12953510041) (lf 53332690051105) (lf 3391845)) (node (lf 6936696433977169445004) (lf 141300197630113) (lf 7315497005) (lf 1695879)) (node (lf 11476967587) (lf 14027432133) (lf 141303956250849) (lf 105564659515436))) (node (node (node (lf 110511187435657) (lf 131955623329876) (lf 110511187435657) (lf 110511187435657)) (lf 16040452267) (lf 123709622493385) (lf 3408193)) (node (lf 117108525703317) (lf 172627352436762) (lf 7181492323) (lf 3342703)) (node (lf 10805829787) (lf 5704818693) (lf 110621361578709332567638062) (lf 92369177608216)) (node (lf 95119098552483) (lf 1695943) (lf 3416479) (lf 12214460470))) (node (node (node (lf 1302673) (lf 16107159664) (lf 1302673) (lf 1302673)) (lf 91880723694654925561987088) (lf 6376087579) (lf 3162443)) (node (lf 100615582834835) (lf 1564735) (lf 1612349146650951718) (lf 3473785)) (node (lf 53330676293663) (lf 1646665) (lf 9445818464107209818288) (lf 92369446043676)) (node (lf 127005875314855) (lf 132505178546321) (lf 3211543) (lf 123158187999296))))) (node (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 5704933395) (lf 3375385)) (node (lf 1695903) (lf 106114751766697) (lf 53332555767885) (lf 3342673)) (node (lf 118209782145171) (lf 35738356211759) (lf 127558852591782) (lf 3416479)) (node (lf 53328528777233) (lf 1477224663142154308) (lf 2039929) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 4630814725) (lf 4630814725)) (lf 96218878664867) (lf 990910679573102740) (lf 3309863)) (node (lf 1204243) (lf 4026826772) (lf 53332690034775) (lf 3277149)) (node (lf 7969714099905612644488) (lf 35738356260897) (lf 7449976939) (lf 12214255623)) (node (lf 123708011454617) (lf 1695949) (lf 69826438225983) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 15034081376) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 999917878962077846) (lf 3408183)) (node (lf 1677893637) (lf 12953395353) (lf 1585320401457250336) (lf 3424615)) (node (lf 8117414157133615890572) (lf 680003) (lf 131957301805228) (lf 15033171975)) (node (lf 2751766563) (lf 13758931085) (lf 3162371) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 131955757547606) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 136903762026649) (lf 3178821)) (node (lf 1237015) (lf 4362575901) (lf 195720318304324) (lf 3482023)) (node (lf 12819095707) (lf 918844288368394372) (lf 1974385) (lf 13087473688)) (node (lf 56627600613411) (lf 62127843418185) (lf 3178761) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 1695939) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 102157552558725185994768402) (lf 3490073)) (node (lf 3288473609) (lf 132504104607917) (lf 12839352759550854397980) (lf 3424597)) (node (lf 1261025489527685140) (lf 69823350956063) (lf 132506789404873) (lf 3441023)) (node (lf 53330676293657) (lf 110514274869385) (lf 3080313) (lf 116558702215196))) (node (node (node (lf 11074183301) (lf 13893173320) (lf 11074183301) (lf 11074183301)) (lf 59927477723179) (lf 1761367) (lf 3424553)) (node (lf 10134659219) (lf 170428463505430) (lf 69825498701855) (lf 3318163)) (node (lf 10404368998033204142098) (lf 1441187619047604256) (lf 1941613) (lf 1597447)) (node (lf 1335331) (lf 5436448837) (lf 1720444884026638398) (lf 117659019165736))) (node (node (node (lf 40133852274697) (lf 16643981391) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 136903762043093) (lf 3522871)) (node (lf 5704491029) (lf 105565331456152) (lf 9445746397716005191840) (lf 3359083)) (node (lf 6375612447) (lf 1613893) (lf 69826572574823) (lf 16107044871)) (node (lf 3020234789) (lf 8707854109071898083468) (lf 3252619) (lf 131952938975276))) (node (node (node (lf 112710479093893) (lf 131956428636256) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672361) (lf 136903761928345) (lf 3342663)) (node (lf 47830836387863) (lf 4362575901) (lf 1892455) (lf 3391859)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 1657386792662171728) (lf 116558433779736)) (node (lf 30239724199971) (lf 53331750363153) (lf 3211535) (lf 12885450816)))) (node (node (node (node (lf 1597603) (lf 14362894422) (lf 1597603) (lf 1597603)) (lf 1333091880732491784) (lf 46734814781461) (lf 3277083)) (node (lf 5436219409) (lf 8855234388183685070992) (lf 15101305037) (lf 3408215)) (node (lf 88520954929301) (lf 8523341871) (lf 128108608430249) (lf 10200743943)) (node (lf 87046201075363972919820304) (lf 128107668971721) (lf 140754200363224) (lf 131951865233436))) (node (node (node (lf 73735) (lf 126457259802696) (lf 73735) (lf 73735)) (lf 8707655931444491223180) (lf 1540282755446358086) (lf 3195179)) (node (lf 1220629) (lf 12282290327) (lf 122609909481630) (lf 3490145)) (node (lf 18143888236565) (lf 12953559201) (lf 7584194637) (lf 13422878792)) (node (lf 2886000675) (lf 7315497029) (lf 17248952545) (lf 136350717116456))) (node (node (node (lf 79791760533807327459983364) (lf 117661971955796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 136903762043081) (lf 3522875)) (node (lf 117108257235091) (lf 172627486801962) (lf 843875) (lf 3244399)) (node (lf 6375596055) (lf 46734143692805) (lf 69826438324271) (lf 1032199)) (node (lf 3020201989) (lf 778319) (lf 3318163) (lf 12214362166))) (node (node (node (lf 385055) (lf 136354877866086) (lf 385055) (lf 385055)) (lf 62126769446953) (lf 9150593986187708924056) (lf 3457353)) (node (lf 84022336846697872777953286) (lf 12953559197) (lf 1612349146651181126) (lf 3408249)) (node (lf 53328528793629) (lf 7896134315035445444742) (lf 132507191877809) (lf 131951596797976)) (node (lf 88859811120685952352403462) (lf 132505178579145) (lf 3326223) (lf 13893107776)))) (node (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 3154485291) (lf 1531270608053633044) (lf 3359011)) (node (lf 11879456905) (lf 491556) (lf 14832803997) (lf 3539287)) (node (lf 14563877015) (lf 106115691372719) (lf 136904835670185) (lf 11274616839)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 1941725) (lf 100066832859176))) (node (node (node (lf 1122439) (lf 14228774996) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 122610110881991) (lf 3244337)) (node (lf 46731190509587) (lf 16711688375) (lf 53332689952801) (lf 3424613)) (node (lf 8117288054694580748428) (lf 9445602264933595480224) (lf 13429734148749316948012) (lf 14227767303)) (node (lf 11476983971) (lf 14832771277) (lf 141303956250817) (lf 11543273516))) (node (node (node (lf 110512261177481) (lf 136353669906516) (lf 110512261177481) (lf 110512261177481)) (lf 12819226791) (lf 136904298930389) (lf 3440961)) (node (lf 117108257235077) (lf 172627486654490) (lf 6913024035) (lf 3375473)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 110621361574202983892762670) (lf 94568200896536)) (node (lf 95119098552453) (lf 1827023) (lf 3449251) (lf 13893025846))) (node (node (node (lf 1433745) (lf 16644030584) (lf 1433745) (lf 1433745)) (lf 91882494582086001678942224) (lf 12765570287955625000986) (lf 3195211)) (node (lf 118207768879251) (lf 4362592311) (lf 131407143297191) (lf 3506553)) (node (lf 18143888220177) (lf 44535120453701) (lf 9445818464106941382832) (lf 94568469331996)) (node (lf 100617059360931) (lf 8265082710607389065360) (lf 3227927) (lf 126456722931776))))) (node (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 6107619411) (lf 3408153)) (node (lf 1695919) (lf 97318390276241) (lf 53332555767837) (lf 3277139)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 1071984270166769830) (lf 3359103)) (node (lf 53330676293661) (lf 1477220814650114056) (lf 3080313) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 1032259) (lf 13221568645) (lf 13221568645)) (lf 11678343330) (lf 120960776315028) (lf 3326247)) (node (lf 1543675923) (lf 1499191) (lf 69825498701915) (lf 3342685)) (node (lf 1269787) (lf 35738356162593) (lf 7449960547) (lf 12214919222)) (node (lf 7084274890716363292816) (lf 1679555) (lf 210015244632158) (lf 11274936360))) (node (node (node (lf 22541666164741) (lf 15435874383) (lf 22541666164741) (lf 22541666164741)) (lf 7449468971) (lf 122060220711062) (lf 3424567)) (node (lf 5704458261) (lf 16711688361) (lf 1585320401323032608) (lf 3457383)) (node (lf 2214846491) (lf 811075) (lf 1957999) (lf 15033491552)) (node (lf 3020202019) (lf 15906611405) (lf 3187075) (lf 117659287601196))) (node (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 136904298930377) (lf 3211591)) (node (lf 30238247673875) (lf 499757) (lf 195720318304292) (lf 3506545)) (node (lf 14966579355) (lf 954875284410613892) (lf 62129856946257) (lf 109961363914776)) (node (lf 30239724216359) (lf 62128917192781) (lf 3227913) (lf 131953610063926)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 1333091880732508196) (lf 1744981) (lf 3522841)) (node (lf 5435957257) (lf 132503030833297) (lf 123709890928845) (lf 3473749)) (node (lf 1261021641035644936) (lf 4228309039) (lf 132506789404841) (lf 3473791)) (node (lf 53330676293649) (lf 119311039013063) (lf 3080313) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 130304007577741) (lf 52232641470487) (lf 3457321)) (node (lf 10403094675) (lf 170427993604118) (lf 69825364451415) (lf 3375457)) (node (lf 87421711769747) (lf 1441187618913386528) (lf 7584194667) (lf 1105987)) (node (lf 2617548835) (lf 6241787981) (lf 17249018097) (lf 123156577386536))) (node (node (node (lf 40134926016521) (lf 16644694136) (lf 40134926016521) (lf 40134926016521)) (lf 11879702699) (lf 119311441764505) (lf 3359035)) (node (lf 5704425477) (lf 136352328237224) (lf 9445746397716005126304) (lf 3391851)) (node (lf 2080595991) (lf 46734412161093) (lf 62129856897071) (lf 16107233392)) (node (lf 2751766533) (lf 1695823) (lf 3260675) (lf 136350985551916))) (node (node (node (lf 112711552966797) (lf 136354475212896) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 9150593986187843240136) (lf 3375433)) (node (lf 47832447000599) (lf 4094009373) (lf 61029808365639) (lf 3424627)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 1657386792662171696) (lf 117657945423896)) (node (lf 56628540137507) (lf 62127843385361) (lf 3244303) (lf 13087801408)))) (node (node (node (node (lf 873787397950718084) (lf 15033172035) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637749925) (lf 51132995510293) (lf 3522847)) (node (lf 82209907429036952849055752) (lf 8855301943827497287824) (lf 15101304989) (lf 3424599)) (node (lf 10268893333) (lf 8523341855) (lf 136905372803273) (lf 10201653272)) (node (lf 88521357631641) (lf 8560262142083443769540) (lf 2105581) (lf 136349911810076))) (node (node (node (lf 188423) (lf 136352864600136) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 1540282755446358038) (lf 3244331)) (node (lf 1677893651) (lf 104465886920854) (lf 1843297) (lf 3514795)) (node (lf 51131384602653) (lf 17248559281) (lf 7584194605) (lf 1695751)) (node (lf 6644097059) (lf 7315628109) (lf 17248952513) (lf 11275321384))) (node (node (node (lf 79791760605864921497911300) (lf 123159530176596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 119311441666201) (lf 3350935)) (node (lf 117108525670547) (lf 172627486801946) (lf 876643) (lf 3285391)) (node (lf 6375858207) (lf 4899512325) (lf 69826438291503) (lf 1106046)) (node (lf 368677) (lf 909391) (lf 3326211) (lf 13087719478))) (node (node (node (lf 9961593105864873607174) (lf 15436071014) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695639569) (lf 6376104027) (lf 3490121)) (node (lf 84023517438318590189256710) (lf 12684992669) (lf 1612349146651181094) (lf 3424633)) (node (lf 35736342749209) (lf 8486430125394151096454) (lf 9445818464107210014928) (lf 136349643374616)) (node (lf 100616656707747) (lf 132506252353741) (lf 3490065) (lf 116561118134336)))) (node (node (node (node (lf 4630585349) (lf 16107044931) (lf 4630585349) (lf 4630585349)) (lf 3020251171) (lf 12544200348022960848916) (lf 3211559)) (node (lf 14026940553) (lf 491540) (lf 14832738461) (lf 3359067)) (node (lf 14563877013) (lf 106115691372703) (lf 1080992019110232232) (lf 11275395112)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 1941693) (lf 105564391079976))) (node (node (node (lf 1237127) (lf 14362001487) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 122060287959238) (lf 3260721)) (node (lf 5704425491) (lf 12282306713) (lf 53332555735073) (lf 3457381)) (node (lf 8117414157133615939732) (lf 1597507) (lf 16175177933) (lf 14228185172)) (node (lf 93469629776035) (lf 15906513101) (lf 141303956119745) (lf 13087637548))) (node (node (node (lf 110512261243017) (lf 14228111444) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 123709622493337) (lf 3506497)) (node (lf 117108525670533) (lf 1548349) (lf 7315677221) (lf 3408241)) (node (lf 12819112095) (lf 117111747322053) (lf 132507192058031) (lf 100065759117336)) (node (lf 92370051022980) (lf 1958095) (lf 3482023) (lf 116560447045686))) (node (node (lf 1302663) (lf 97318524526761) (lf 1810525) (lf 3244363)) (node (lf 100615985504407) (lf 4362592303) (lf 130857454854342) (lf 3539321)) (node (lf 35736342732825) (lf 40136939708425) (lf 9445818463007429755056) (lf 100066027552796)) (node (lf 127005875298467) (lf 8855378520966094717072) (lf 3277079) (lf 131954281152576))))) (node (node (node (node (node (lf 1335429) (lf 1695811) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 5839151123) (lf 3424537)) (node (lf 927837191354318982) (lf 132503030833321) (lf 53332555702301) (lf 3375445)) (node (lf 1253401) (lf 69823350956087) (lf 130857387475110) (lf 3383707)) (node (lf 35736342700049) (lf 1477224663142154248) (lf 3080313) (lf 10469629980))) (node (node (node (lf 10000375941) (lf 1597566) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 118761551593620) (lf 3375401)) (node (lf 1812111379) (lf 34638307581975) (lf 69825498701911) (lf 3211615)) (node (lf 6107160603) (lf 1441187619047702576) (lf 7449960491) (lf 12885426183)) (node (lf 8264866511433774596240) (lf 13826097346) (lf 210015244632126) (lf 13892911144))) (node (node (node (lf 40133852209157) (lf 15436734566) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 123709622509781) (lf 3473719)) (node (lf 1946329093) (lf 16711688345) (lf 141302345441441) (lf 3506535)) (node (lf 2214846487) (lf 1614019) (lf 62129856929895) (lf 15435874311)) (node (lf 303139) (lf 14832738445) (lf 3195139) (lf 123156845821996))) (node (node (node (lf 112710479126669) (lf 14362329174) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 123709622395033) (lf 3227975)) (node (lf 47830433718291) (lf 499741) (lf 195719646969892) (lf 3539313)) (node (lf 12819095703) (lf 1630279) (lf 62129856946225) (lf 10201194520)) (node (lf 56628003282983) (lf 53331750395921) (lf 3326217) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 51132995625029) (lf 3195163)) (node (lf 3288604689) (lf 132504104607913) (lf 15101305045) (lf 3539285)) (node (lf 1261025489527685128) (lf 4228309023) (lf 136904835915977) (lf 3506559)) (node (lf 87045020344130017658339344) (lf 128107668906183) (lf 17249018073) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 6936768500368374268044) (lf 47834326425623) (lf 3506473)) (node (lf 10403111059) (lf 1396149973036613654) (lf 105784551419033653416149022) (lf 3408225)) (node (lf 10604470418) (lf 17248559295) (lf 62129722712109) (lf 1597575)) (node (lf 2885984291) (lf 7315529805) (lf 17249018081) (lf 126455112319016))) (node (node (node (lf 40134926082057) (lf 1032271) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 136904298930391) (lf 3391803)) (node (lf 83418980732527781374738436) (lf 136351657033880) (lf 9445746397715736690848) (lf 3178861)) (node (lf 6375596059) (lf 5167980613) (lf 69826572574767) (lf 16643981319)) (node (lf 335909) (lf 663631) (lf 3285391) (lf 11543756844))) (node (node (node (lf 253969) (lf 15033417824) (lf 253969) (lf 253969)) (lf 62126769446957) (lf 9150593986187843240088) (lf 3408201)) (node (lf 47832446984211) (lf 106115557073053) (lf 56631493189671) (lf 3252619)) (node (lf 18144022470681) (lf 98531217821735768159698950) (lf 1657386792661942320) (lf 123155503644696)) (node (lf 56628540203047) (lf 62128917192721) (lf 3260687) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 1531274456545771588) (lf 3178785)) (node (lf 14026940557) (lf 4093943829) (lf 14832804045) (lf 3473751)) (node (lf 119307280507029) (lf 69823216672815) (lf 136905372803241) (lf 10469212167)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 2105565) (lf 10470015004))) (node (node (node (lf 319495) (lf 13422805064) (lf 319495) (lf 319495)) (lf 8707709974640019669132) (lf 1540278906820018198) (lf 3309867)) (node (lf 46730922074131) (lf 12953510057) (lf 53332690051153) (lf 3375461)) (node (lf 103914654638229) (lf 17248559265) (lf 62129722466349) (lf 1105999)) (node (lf 10699552938607316860963) (lf 7315496973) (lf 17248821441) (lf 100067101294636))) (node (node (node (lf 110511187370117) (lf 126458065109076) (lf 110511187370117) (lf 110511187370117)) (lf 12819226795) (lf 136903762043033) (lf 3375425)) (node (lf 86321931657349) (lf 1414164371881672730) (lf 811043) (lf 3309935)) (node (lf 86441664369572614550798358) (lf 5704884293) (lf 110620845065368920025317422) (lf 85772107743256)) (node (lf 303109) (lf 1712335) (lf 3350935) (lf 109963377180726))) (node (node (node (lf 1187975) (lf 136355548954736) (lf 1187975) (lf 1187975)) (lf 62126769446929) (lf 6241869907) (lf 3539273)) (node (lf 84023517546408279781031942) (lf 105565801250972) (lf 1612345298024710182) (lf 3449251)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 9445818464107210014896) (lf 10201579544)) (node (lf 127004935774371) (lf 132506252353737) (lf 3178773) (lf 117660629778496)))) (node (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (lf 7181033515) (lf 1531274456545656852) (lf 3227943)) (node (lf 11879587985) (lf 294932) (lf 1008927826794610844) (lf 3391835)) (node (lf 14563942553) (lf 105565935485086) (lf 1117020816129196200) (lf 11543085063)) (node (lf 123708011454621) (lf 876635) (lf 1810621) (lf 11274838056))) (node (node (node (lf 1368199) (lf 14362992726) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 122060287959190) (lf 3326257)) (node (lf 1946361877) (lf 16711606441) (lf 1585320401457348688) (lf 3359079)) (node (lf 8117414157133615939724) (lf 565315) (lf 16175177901) (lf 14362001415)) (node (lf 1351717) (lf 14832738501) (lf 141303419248833) (lf 109962706092076))) (node (node (node (lf 6198790635083801870468) (lf 123159664394326) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 136903762026697) (lf 3522881)) (node (lf 702645114753925252) (lf 532541) (lf 6644342821) (lf 3441009)) (node (lf 14966595743) (lf 112713432342661) (lf 131957436039342) (lf 105563317338136)) (node (lf 1368103) (lf 1712209) (lf 3547567) (lf 117659958689846))) (node (node (lf 1433735) (lf 106114751783085) (lf 53332555817045) (lf 3260747)) (node (lf 118209782161559) (lf 4362592287) (lf 130857454854310) (lf 3187075)) (node (lf 53328528777241) (lf 44535120453641) (lf 811091) (lf 105563585773596)) (node (lf 127005875364007) (lf 5839167571) (lf 3293463) (lf 136352327729216))))))
set_option maxRecDepth 524288 in
private def p2294154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13441dc842092bf26cc1654293820e05b4428882702c2217444a83a7122a27144af83c90a820f04210842913a21e5c06a813f059604bc03c808102c60a4a4e8c16d10a205f40bf880110de111c26684b300f202040b5829385260cea0b2c165025d273e28785928c5b01b411b45dd8bba18b24e6c54112f9229e453858a93971bc42c549c9830a24924e3c585111a258a4e2c3bd077616824e1c3ff0b1623e420c4929841a24a4316462b8dee18aa4e0c269042526fe2d7886e9363013c10949a587d2131235cc3670a0519f633e83a08d1323f434486b91219242e242890b1369267e088862d0dc618224c6c4d309c5254e07f844082c326940b0488786a213a216cc7cf05b21e5a142c0c50316042a0b0c98d10f6221c2cb8599104e21441d389b1050a267a057c0af02c10a164288755037e07540e787cf0f6a0a7405980cb018a1e5c3bb806d046e08e40a1824d050a254a4dec0cb136d267e4c6887b104e21441d389b10535221e4138851074e263443d89b1137a032c3cb88870b420bd44cf49bd904e21441d3898d10f626c414e49bb89a614d427249b986a2243648684e691630d4445849b7890a26d61a8841e9367221c17985a093630b7c4c389af8b6220024d6c2fb065126ae0bf89a9809e04424ccc2f10b6216824c6c82710a20e9c4cc8887131a200417989a513020a6c14f82e5016603143e7877700da066c0a14981837e07544c049a5904e21444d283a6931b209c42883a7131a15043e789a783aa25924c6c99905be209c4288887074e259414e81bf016607543e782f500da08e40a1825f131926962ca89a38a8226864c3899f91661f3a4c9c3510705263e16f882710a2221c1d386f10bc219344b2829d037e02cc4c7899305b30bd416c499d80da050a4cdc0c5083526663cb899785ce2656065829c85b301b40a08237024a086416c499383aa1f3a4c8c2fb057a1fa24c7c82710a2221c1d3853d0b3a0f242a0887902861f3c137898d82da24924c5c2f3033616841e4814293130a3c2be498790a2209c16e82e705ca1e5c3e78887130b15042d04679904e214433c83a69307073c14f49818f9e01b411c8283039e1ed233fc2e1064d173e1d085cf0cfd25fe26981df09ed25f60368238861b079418682a884ab0d742248420837709540dd822482c30584097497b8b1a042c37d860b8d6a182a4bcc2e5116922e60cc88b892ef0fa41c34975806a00dc156497383d208324b8c1e9041d25be06282a28d231c1c34845f7813e021a067c001019e170c37f85f68f131e243c183a692db036c213496b80ae0d841cd4679912a0d7421045c58b8a19e41d04969881e138a4b3c54b094e16aa4b2c2df0535258e26984e492c31c042e3495f8b4214f41d3495d81160224195495b8a461494271495982ca12c24abc3ff086925561c2808d0705254e0ca808692a3031414e494f90b216cc42a468b8dee1a2a4a6c3110555252e2a5856a92930dc422249478cf60e824a2c5130ff5250e188880092830674091493f894e16a2382c5e10e0a16a249ec5150b25239624a819d07ee119c26846bf91ca1afa49dc2c50ee924e63ca893781b224d624d842492670bc448a49318a7e1682489c287122524be26484d102be0692496c4650b5e164a495c5fd0cd31b5433449298b0e177437c492786e21102492c65f0659248e26984e691ff134c47f4921802a09461a3834907350576128815d010d247e2d787f8923b0f5c1ec839c911b223435c491b8dba246638186b89213242447d45ff89d21ae42ec86dd0ae1174e2e985fe922f0e741cd83b906c9245644a85a091630ffc20d465f9162197a489c53f0af924461b88502921f17e4307c7010c1d24362bf841a9217131446ac8d50d11242647c858a920f161c47c841e920b0b1c3d946598cb21ae2481c90305060a1c3fe49038f720a3c3e54901844218cc30e48ff89ce1ae447ec5d90de6162a47dc485083d18ce380863291f3224c379480f901e005247bc8f30f660b1c3ce48f588d6118442d48f385920b0c3ff48f18e7a20ec04346bb8dee1aea477c5b709a123b6235845510c9188636a862091d7232c35648e9855a239e450862691cb1c1c36d48e3862216a2470c10b0c821c1c30148df80ea0e842f587010cf5237619488a391460aaa46dc45b11b3123c21248d78cba1ace35a86b291ab1c0c35748d391961b6a468c3c5074d22f645e87049187197c46185a88d871bdc361464b8bbe192a467c2eb030a0ca2466c485030a1302465c7070e09232636186f70e15231e37b86f4918b058405781049187177c38848c18e16191637b8644917f1c2c34ac6f70d2922f638386569177034c21248b98342021a374c6e90b0122de03a80550bd21bfc2f145f38cd6175e03a85d70be522d60e4829a9167075414d48b18b16177c37e48af839e0a6a456c457105d22ae0c58328915308e411a81b9044919663818658914f228437848a58e0e1afa451c65711431c1c320489f8b162276194889b8dea1bdc32d4899800201d42e387010bd5172e00085c98b96172235ec6e30d79225e2ef865e912b125c1d348938e061a22448c357111f00041d085c90dde19f2446c7030de5222e2f486ff0c7122260f482a8910f12741d3488583de153427a488381e20c1415548818902128c260487f84de0c9a43ec5850ffd) (q (ReplayFast.packedGroup 6 0x1a7e40280148d3b202c00a46999012005232ac72b00290d261a48014867b0cf400a43a5874a00521a3c347002915ee32a857a8c7f195431f46258caa1892300c6550c01179e32a85e680eb1aac03a40018d560002342c6ab0d51173636a85cc8c3f1bbc30f45fb8dde17ea333c6ef0ccd198638089468b8f1c042e341578cc2055a318c6610c61160637b85808ce31bdc33845f18e0617c22f6c7030bd9175638185d48c9f1c0c32740958d6a025233ac6b50d3119ce35a86748c371b8c37046158dc61b122fac6e30ce514a6383852888f71c1c23d41b78e0e06da2c0c6ed0b0117c637585808a531b2c29445ed8d9a14a223dc69d08f5175634f847a88171a1420541b78c3606da0abc61502ad02562fa809480eb17c403a45d18bda01d2000c5d1000117362e680008af71754000431d8af60c724c0c0351301245e06582a087430f541d0425184a2245a45bc033116d274624689d0931712744c54a1f88a6249a4b5c46112d507ce01b81f281e700d407941f1806e07c2205c343081515661ea855887e30f3c1f8455787aa155a2adc3d50ab512be1e984ae86b70cfc1ad405580660152029c03300a50146019805086df00e41b7436d80720db21b5c03906d503de01a80f681eb00d407a40618076018202fc03b00bd0ff61eb83fc87f70f5c1fd4105807a0412101c03f0405080601f820089630f6c2584363868e0d8a2afc3dd0abd12ce1ed84b286ef0d241bb437386920dca2b0c3dd0ac10dd61a4837492b30f6c4ac48c5807a231250ec54b1437134c27a4a19888a20fa50bc37109f928561ff80ed0869284e2fe85ef8bde01d2508c0f512c300044b085f88b8f171c0004a0f8c9e1c0c3844a0d81c61102374c6f90d7a13a2329c6610ca51936383864c82bb027c0ae467b8e0e1ba2146c28d0502021a2e4c12b0002172430843a18742155c33d87010da118f646586f08c3318f436a86189417128421e4a09878a0f1c11a4a07839e1d62502c3bb078a15e2501c0c5053d28064fc84168bd317a403a437b897e0dec21946ff8a8a141a0c7c075031e17a62f486ff0c2d27fe2a2857693fb0f6c1eb84ce88870dc422145ef8daa17ba4f9c3ef04ea15ba18ec9f306390d961a3836493f70dc421e48f987fe23e42c449f98afe104c27349f781f610fa4fac0ff087d23461ff8418863b23442be431b863a0c6c04349f3868e0d241ca457b87ba0f5c2bd49f187fe10da4f7c0e313db128421f44a3880a128c21945c38dfe170c00049eb847e15b22f2c6ef0bc923e647c841693d3113c21f49e5884a21724f0c22705ed277e11282328d031a041d049d3839e084a4e0c2df053926ce0b0885c9347112449a49a1889210924c7c3eb070d263635884c4930f0314088498181d2039444c491586a2263247ec3e90711237607188db89421112144c0ed055509fe144827f010d225613c888b911601d237ac17f1349181e37b86068c1b21bc2db88008bbf214441380b3052616642ca83a7053a0b9c16f87971002260414f45db85ce0a72149c29310de176c3bb8851104e058442e8895074e261c2ef898f11b623f443d45df904e21444d183a68bb31bf408882d98bbe1832149c6f510f623743da82930a2221d428b88790a3620dc1f485db0eee2144413816110ba22541d38987134224544f2834b13c21094225886706d20e0c33785d905b117ae2f5807493432144413816110ba22541d3854107821f3c21481d5132302cc15148dd90a2209c0b0885d112a0e9c46e83c1085202cc4c3864091bb176c3bb816110ba209c42883a7122a26441ae8837009e2374059882710a2058442e891505ba176c3bb8895074e073c05f82d90f2e17644d982f50c5220044e087ce9323209c428816110ba245444a89e10851237616e8641839e0a62149c6f510f6058442e85930896219c2ed87770526214441383a7057e0b143f4880105f603b44c388dc8bc319042f0865706511bd62ed877710a2209c0b0885d112a0e9c4c389e507821bd405988fc931f02cc37ac82710a2277c1d345db904e21441d3816110ba176c40086f51341257e1b4893389a613ca37ac5411265176e2ed89d90f69176e164887b104e21441d389870526163437a85db0cb62644194467982c221742308678852705b4428882702c2217444a83a705261ed44af887b05920b143bb88010316274c437495f904e21441d3816110ba27941e0891505ba22544f4895f0eee23f647e82d98c9e0a7414d80bf037e075416c495f90a2209c0b0885d112a0e9c14987b502da0b0c4af880110de06142c5898f0f2d27a641388510782278448a49e590a2209c0b0885d112a0e9c21480b313bd278605982dd0539277e4c3829c85272144413816110ba22541d382930fd2277c3bb89e1130e279421489e781660a724f2c851104e0e9c1e089b30f2e278e0e780bf053d27864138851074e058442e889502da0a4c3f489df0eee0814400818b10de274422d82d093bf0ae44eec80113b3073c4b24293840a05b4428882702c2217444a83a7054a0a4c3bb895f10de27541e0891513b21e5c0c2880105e2276e4bc87ce93b3209c428816110ba0e9c44a89d5078203644d9842513af118c16649d588420474214495f88ba2742149c16d10a2209c0b0885d112a0e9c08382930b3a257c3cb817f10de0b3c4e9c45b13a3) (ReplayFast.packedGroup 6 0xb744bc829d0eb6032c17a8756923f1da448f8a38904f1da4004882695e3290429e87fc95df14fc2a08add9092004c0048adc859f0b3c032831a95db29f42a087b695d7097c19d46f78dee1ee2574c319062e17aa573c1cf04192b9625585a88387070c2724ae1804e291c570875f15ca02cc4bc80cb0eb61d5c178814300d201b4413c769104d2b96503829e94af15c452b83ef0bd52b863bb830115c21dcc2d9876f0b121bc437e864d112e2b6c3ad88cf0eae0bd44e080b3027a0494571c2df05a92b863bb830104e6161c37e889715bf0b7c1934ab7956e1064565848895bb004400a4adb860209a256cc2430b4d2b5e027820e95ab11fc2604ad3806a00cc0874ad190f216cc43743ab875a0eac20f472b8e561a02567c3cf07a6130a566c3e5090612fa565c4190762106a244c5cf0d461222564c5c70c392b1e2db85b510d52b1655b84ae95870d0c19f841a958305d417f8328957f098c17e8326957b200455dc5b510f12ae655a8a6302152ade2008475083103de25380f6955b0624556447b880211fc252847a92c30ffc201896101ed2ace23c8ab294c7054c5314ab58292052c2d441938bd2064a559c0a90b912ac61ea83d30b492abe1a183450cf52ab6024827507de0252555c4ab14c52aa60e184d713f219ea52bc5710ada0f9452b4aa386262a762a785a6903f2a6427483570cc1009e01387b31546207c54e4a9f8f4e2a7a54ec79d0f522aa43ac80c5153a176c3bc4a9d8eb21ea406287a705e6168414e82e50f32289c2a08a9c95531d642d88a890f392a9e2a284fe8dff160438546218b4e077c37f461385f60ca432b88a10c9a232c4a682a905a60b544f485a90b4e03940748249036611e409581f10c42184a552c5330cf92a8e3d48759018a0aec4e0879c95430d4420d4a9f80122a7600980110d5527a61808a548dcb1b942b740ad845a050c09f80ad00120382013c02713d12a6e2a585a48ad3130c2b485aa953314b426a84e4952f100423f8418865f0cbc15a4a958a9214b42b64a63862a16a214ac08100f20a52013c02714c61f744ec82bb0fe91c0e0048702952702fc4e04a63804e291c5314a918f720aec3db4a418fe62902547c2dd12a12a3601a803302192a2e1b3854509f9208e411810a951303144e04a8791962952542c309061617424cfc99f13a52a0e2d0853d14f92a0618085a894ff0c0449f4a7d8fb6004c00480110dc129ee21a86038d22180a53cc91b0ad91b9635986e494ef0304242841885670dc428182b3088129d649f87de94e713f4536850294e3077c2814a6f8696139a536c25d0abd298e531875c94d702f4066888e94d30bcc0a14a678b4a299645f843294c7296c15d875e8bff09ac29a83e90bfd29862bd8a5f88fe120c3404a5d86020c9c45e8a5494b7281c4b24a5987d60f8433f4a578a92198252ac54b0b4d294e2e8866706d929460f484d309ed292e28784fe804f009c4f44a45909a168451bc53d101d28861788930901f0024407498d909a289c4c649e98eea291c42d463780ea17bc31b8613044204ac16d467f894a12ac46f4299809206240884027944228dc5228026808b01141074027949619fc1498a47149e1f0c0e480270c8619bc38482891112253415485a90b4e214c42b80e303be12842a28a1f105a013c50f882d13d2111427f885506ce14244bb8858804f293c3e182e51076193c14c8027017e1e2a527c83b05e2205e5138816949b1f043e5853d144b00245124a4b8b62291c3fa4a4988061062523c0c5130529161888a43935e0a4a520c0130022002436a4a3f8c6219da37bc5a10a821fcc51380130ded28f60f2854f14770aa446085a6946f1d7c2d88a37147325e43ad402785e6168416a8125027a04fc01383c90022038251bc76905e2247a51ac535110d28ce2878a3188a6164a517c5f50c11247e513891e945b0f9446f4a1981c62862515c5271453000431b8220944f16842a08008944b004400986a8944702a4487c12b121e03d2510c3210cff0a94165426984d219fa4c6c5a10a82203a4a3c873124e20d248fc5a10a82209e00980110dd5208e4f784c0903f0c84165481b809e25da40bc5a10a821c0e009870290130794404481388f21722407c01300221b8a405c5b1123d20260f08980900b05fc4d583e90c0e26323f6c3d10be60dba170c2e305c21dea10ec21d05a51f562d687bd8a12164a3d0c0e3143d1e0e0e582128ec71e943cf88988e8b071c39cc81510821d0c44c472f878a0f04214440b894a129c34085cf08161cae2bd871989ae19ea383c1cf0ef11c0e00886ee8e030d1c21446f780221b5200ac74d00291bb63a286ec8dd71c5437546e38ea21b8a370c7250dc11b5639486d48ddf1cf440746cd8e821b32365c7490d951b1638c86c48d6b1d5435a46ab8e3a1aaa354c7210d511a7e399869e874f1ce41d346998e6e1a6232ac0310ca90d260208348867b1cb419e437787b20dda1b9c3d906e50dd61ec83748d3b1ce434e436f87a20dba1b6c3d106d90dae1e8836a86df0d041b7436d86820db21b5c34106d50e9e39783a68027004c1d3400980120e9a008c011074d005640f80148ddb205c00a46eb8ec60052371c82300291b863ea80148dab1fb400a46cd90260052365c81b00291b163c180148d6b209c00a46ab8f420052354c7bd0029))) (q (ReplayFast.packedGroup 6 0x174260fc8510012307a2a3c401080615ec335868106d6151a05cc0c70172070413888988bc31784154409b83d2026a610c35503ae139a60fc8510026004435a48d391a616aa488c1f912212d1e25384a5168d307624e8a9e983700f40208440949f293c3e14bd9838e2f621b9c04106e530661798c17893a16824ddc1d5137530562a58b66982707dc27f4c1182061112607c3eb031a1312606c3eb0985302e1f5838898130d3c1aa888e980f25642224b2986a20fa459489b485430b743bf82a1180b075417a87b88d8f0da407686c709e5300e2a28be886130c242aa85a696db06142428b6c98030c4449f46ff8dfe29fa5ffc5450a012ff62d6885897f716b44354bf98b6216b43fe4bf78b621fd25fac6d50b760052572cae915ca17aa5b6cb6d09812d962a58b6514350ac618882b097e70d0c19f841c97e3063419282d3035e08f444c438f89fe0e3c28340478186011c0884bef888e23625f6c005001e07725f5c0cb017e1daa5f4c1f90a2213fa5f3c0bf05392f962c785a097072e0c25f4be384e60c9a5b3c369094e2d9c2bf8a6697c316241838b1a9683111c2478b408bef05642fb4a37909a28da282c51306e2141212dc25704b606f24e1c0cb13851a6e34d82ac97bf073c5eec0b5053d106e20d8bdb8afe138a5ecc4e1015a100420d4bd785da22ca240c481094a13025eac3e9097d2c3e26a8b0e97a7139c5e8c0b317412f3e2a584f49223144c4884bcd8a5611f42d04bcb8902129425f4663884a02cc14f435b8b86198c1ad4991932210920aac241098a130404981550ba12f2630f85d0978f1bf42c44bc58b66244a5e1c1c703ae171c5e0c0b905392efe0e385ca977b073c27449ff8a3227fa5ddc08b011a15c25dcc08d0112130a5dbc0c3016a171a53dc177095229ec0874bb586d210e25d9c1e503c22262597c69108711a6e104810c863b038c1b38440813703b41b4809b086e15fc1568b4309ed026e34d864b0559026623285b907ee0e541ce802500be026404d831d165d2ec616c871091d716a447584c0975f038c21f4207912e192c10383269477140c27e81df0a8a28ea5d6c0d90845081e154820705352eae0f4897106fa13da5d4c18d06592e9e22f893c974b17ac2e38ba3816a0a725d0c34b08512e7e2a7854911bd2e761f4894a973708941174b998a2214121f0c3e111bd2ca6594838896db2db43574b97814a03ca1bdc6b306f6105a5cac54b1265257e2a5895e972702cc2124b9183fa0ad2363c6c708712e3e1f484c291c323841554b8d888210f40b480ab02092e2e34886950d5a1c2c2b44b898c8a2e1e385893e91af235c26148d591aa1302595c3090a9e099c59585aa970b120c1a68acd1707235420b4b8187fe10ca5bfc38309e622943364b7d8612099c1954aa58a5a2a92372c3ef031a09dc37284c2950f2a1c36d4b7b869e0e0a361c6c30e1629525bcc427084a125c1b1496d86c225b2516c3ef14592dde05f82a284a715f42ba82530ac12dd628a8a30935702fc4d54b73839e258a5adc8ab16b6195a535c47f090629aa35fc6bf0add228e451832a96e30fa42b74b6f88be273a5b6c89308312dae066889896c315c45b086e68d7f1afc2794b69919616925b3c4f316cb1b0c3858b3692170fa4060817f12152d8e23289ce96c318c44d84b5f89922d760af84b28c0710d4301810a966716bc5994b5b919624fa59dc36916751b1e33a86c696b3112c21e844102d212c2182c30516af05e41944b55889610f25a9c3f307952d460eb829e969f0a245968a14969b032c175829c96970c1c1554b49894205b42654b4786d6199c33e45f389ea13cc0f385f29047182c35988228be717cc1b54b4583d2222427c8b438c2a191a5a0c421084a00b41b14b3f817e176a59ec405080e223a453c0ed114e0aba59dcb3b0afe22245968432967707a427b86c90c962222469c8d30ad52ce630386b0966f129c2d24b35883e2a5c1a688de9667113c2c94b3189c615fc20b4b2f8b720fdc23284d0965b19d43244b2b91a615ba594c5f50d192c9e18888c1927e23041444b2586222c8e4448b219182295258fc63d0b112c76201841a963718f42d446d1828e054c260414585fe051419446338c661b442ab4b1989ae17c258bc4030be12c561248243041905160a282d49627137c33d4b1189aa138a40bc0e9102d2c3e33e84d70b952c3638b878111bd2c2e092813c9613098c1848326960f07f427f4b058496237a581c91911260d640e8890c96030c442d34aff86220b6a57ec17701d2043a57dc5490b4d2be6084820e95ef0d0c19f841695eb25d439141c389ae070a579c2e505392b862c4889b064d151e2a384f290130aa440482aa933b061c2e8491f842606b4108489d8a4e088240fc1f30421205e18782aa8e7b2a6440f85330cc102b6299852d09c21a042bd8403016e106a013c027123e1dac44e876b015a0b744bc829d0f8602fc17a878a859f14f438140ad8b421cf441d85830526205c3fa89790f8615040e7829b053e0b9c059878b015a050c167833a902f20ec40b8ae0913b267416e885d15e621644a785b50fea1634180818b11392bce42e85870dfa225c56f89790fea0bc43e14ae194721f0a4cec9790f861c0c4c180b3017e26743c54adf860209cc56f4a398cbe2b6a381c83b0e05247e5708a47123e) (q (ReplayFast.packedGroup 6 0xac27983d907ae3054415851b0f4e1da40c587c11076117c1ce82bf00861f6c0768307021e2ec44b347c189e621441e687f30d3a305441587a70ed21f043ed82bf00551f062538307142a22fc4b347a78056146c235891c8d3b0f641ed883f0d3a115c21e4735922a246c2b5469d907e1da41ec83db16aa20ec2f2c3cd15121fca1e6c2c500550a66423851109f9020e04187f30bca020c3f982df09e61bc4465802b05321f6c1e68850853313cc04187f30dfa225c193826704ee1bc4450829b05320a722cdc2e910fd15660bc8bf0879b295442381f918f50e8e2bd866a81070e8c3ed86f111420f641ed8083079a1da41448a1905550f36161802a87470adc0154391816a030c2bd402b80561e9a14cc01f100e1cd41e6832905560aa40528147010b06b444c402b8ab221340158c7c81070c44428406383d22872015c9d90fe600ac1788c6c805727643f982b90ab2213442884f313b21fcc04183d707b60e8c3b4858d0de21bec4658aa3167e1e2462f884315560214097802b0356260c27988070e6a0f3405980c5018602d441d85cb093617440a08063155900ae4288559109a13cc2c686f111962aac37e89790f820e8c59f8789154618c416c88070e6a0f641e683dd0d3a00ac00b81df0a0e211c52a81e305f20ad40718c35176e1744104822f97ba172a042c8430ab2213427988510ed2163437e82d90de2232c1ec83db07ba028c608883f166e152c42384fd010a02cc062883b09361094214839108e102164038735079a0a6414f402b810a0894041812f0d3a01a411781bf005608340a0825f0b3622a2117c22f04be2b9a14ccc2d053217425a7cbc903e515662ac85b113b21fca577c8cb153506de26b81b693fb11f4424c4a717a915664ec87f3057621442ac83110fb515661ec83db0ab22d5441d89d90fe60b1c52387688ab315643b489d9058e1fca2acc849108620fc40383cd13fa20ac02785590fb60a2407686470c921774305898317be319c57e8c3501862eca4fec83f1092210c42889fd0ab21f6a4fec4a709e60a245a7864510761c2c5b78967108d212641f89d90fe60f5c1ed83a318de1da42ac87db051203b4324860b109220ac23284cf033e278c3c4484993b21fcc6378769009e043c086816d018a27f422d883a8ab3276415d87f289e70f5c1ee884915de31d464187f309e61da416482c10f4e1f6c63581cf108e15642bc825f18a621422acc8490b5a31d2279cc75109216b463a8aef1092201c39a83cd07ae0f742ba85790a2e142428a825f0f4e211c41584d3009e321441f8369039e084c31386290c5e1a4445289190ce613dc2798bdf16e6139c610838703ce078c2e58523075e2cf460486d3086612b42ac4c8598ea16441ec83db0879320e63a8aef10920f641eb83db07ba16ec15d82c5058e15d43ed8c6b0f4e1da428a88471056026c5238c8298df11a46374c6b98ea21242848c6a990720fc5aa883a98ff07241514c75909a31d463f83d715de0f7442485b30af2097c42885870dfa225c1eb83db07460c04195832702da0b8c26684950f1131fe4268c7f18e9320617d88ce98ff161437e88970de2232c326884310a2201c39a83cd155625944e082df06020b5400f83270652029c5f845e586022142029c0530bca17425d4ca8504da2ea263bc18d0bad31d6577884907ae0f743f98c750f4e0a3c63b4c7d8fb6214463c81df03d2211c63dc3d907ba141a63cc5870de22284623442f885e13da63acc750fe531de2da857898eb21242da884907ae2bbc1ee8579051631b2639c1df0a0d1ba61a886e90b1531c624784c898df068c4fe4c6d92f21f02633c1cf041d2bbe5778c66923b017448e4c6b87b20f7427e4c69860e0aa2633c7c118cb0754172829a98c703941564c61893a004a62fc5b7033e12542664a7984de14d453c89ba910f221c35d86df07d215aa62ec151021530e661c896298b730e45b94a0b914a232c5ca8a9b06ce282a629c30718a5316645088cb169627be4f785a898af2bdc05e85c698ab03143ba4c5392e6239c4444c51839e1ec2627c541002531263d687a30f5631243d74a7594ea1f82626c45708d60dca625c04d131d31263d88c150f692ede61a810d176e17aa623c3110551311624b8a7c97b303145a88bd9053d310e0628418816f02dc5244c4184ea099433f4c3f8aca153c26284bf031219fa61ec4a50b4a159425f4c3b8c7a24fa61cc54b14f117fe1a885fe98630d4420d4a838b6a30c45414c378b52092c2d24c35831201240874099858e0262619c631042530c624e8a7c985f058c0974bfd90b22ff449e4c2d839a30ae0e085ca8bd317a40c84c2980da04fa613c70b0b512de621e8b8d02d22de400281049757073c26981e9055a190c32389190bba18545d584e6954f077c5534bf38ce60e0a205caaf08152ade5618ab68bff072c2ff4b4786822d1a4b0c34312c1102e1e9840a8e570cfc3954b3597e62cd255bc3d3156d0556567815498130cfc6044a5987a629625cfc3d5173d28b61e78a2c976700dc5d9467f87a619fa5a3c3d3168d0d6e19f835a967b0d0c59e4961806a2582586c7871619009e10280268ec71c6c3b140998a2a02623f6c0390fd929365778a4c944316d45104a258f822892407c84d101d0dde020837686eb01041ba4c25864e0cb417e8c23831a) (ReplayFast.packedGroup 6 0x19e48b8067194b21bc604c841102a1d0c3d685890dfa225c16f8b0918121e3c5e08c2d194224941948ca384e22a12650c17103021742616cc2d0535302643785890dfa225c3d68b090de219343a18841020e04c41808299028a0c9c04785e8925713041d6847f0cc1019e03382df0cf2245c2c486fd112e1bc4326846118ae245c2c486fd112e2d5c378869108aa0de427582a5020e30243d584a71702255c1b6892b193d2d5e1858b56993f2e5c14e4c0988aa245c2c486f10d221bf444b837909d62c246048298993b294c5c04c09817205e40c68a53170220f440885d112ca30244e04b81894e2e02529c3d114a52afe465893f102102e601a803913e21cfa033c0670172245a44dc58d1136233a05cc5890de21bf432688cb112e30bc05c87b5190e1de205cc2df193a1d4c412884f0f2e233c4b28abf1382272417f80b8993b0b7c62b844d190e326e53f878c990f0c044674c2f85be2d343cb87790f021c5c3c38c2e9857121444989b7140202ec0648c2a990b174454282630655315e62b87a880cf019c48b8c8505ba0bd44edc5890de21bf432688cb112e276c64387b493b7276c64ccc57089a25e464bca7f0f8932160338c8500d62172642c067122e162437888cb190a321e3d4844d14fe1eaa642c9170b121bf444b86f10c9a019c16f806b18ad2756057813c80d7047c24d80d9028601ac4ea83c306c5315e41c880d0e760c0414c896513820b5419381cd18e9019e48b82d700cd30be1808299079325944e08327039a321216bc2dd05ea08a44ed87b48453162437e88970de2193416b8799060225941698229064d0b5e16b85890dfa225c58486f311261bc44658301053225941348aab13822ac42d4818d03821c7c25c83c880cf019c0b049b9831a12e40e681c10793315c2f542d7839a0334151423b86a2246444981cf1371019e08e8917023e160c206846d01fe019c5c8800f185e00aa033c9170b121bcc44986fd112e1bc4465864d023e160c206846d01fe13ac643800b01620494096847b00220ea424e81430792019c2d080870b8208ec0ff8563056a0be42d485a705be0ca425c8af70742149c16b4c87922e162437e88970de2232c326811f05be005c64b806b15620cf432a83010532321c4b24c97839a2592535c559064d01ae004849d00d6050a4dcc4e7140226e426a84d714d528061a88919112628044da4c7b82f2130200bc7a50f3e1c6c3558301002e162414e86f118f61bf21bdc485094e0dec49f4917857a245a64ac1f90a1a140a649c4330d2a1c2c53f49178582245a5b5c82f16d61e12648c7ab0f521de45b5c4a716d5323e61b83a10b490dee1ff87090e1e224c33a837a961729fc38888970ca60a6419389c112ca02f40668558922f245c43687ff10f61ecc4328b0b191e219453f8711112e313a585c86d10f6245c43287ff1616323e3ca8c8d8602322e46788bd14fd2dae1ff8b6c961704743ff887b10da245c4328b6b09360b7c1808a7f0e22225c329829905aa05b45854b6b8ffe1ecc43d886d122e21943a788211096216c0d8c3ff05be29fc3888709112e194c2f88b090532270414d81450362063405e8b6a922f115c22687ff0f66216c645811d122d322e64182f50f9a32260e48964990f27041938c85817a156248bc4570ffe1ecc43d886d0e9e208442580ff122e028c058812505be0c0416a864d0c9e195c384829b16120ca45558c23985a308a48bc4570ffe1ecc43680ff190e245c37181fd037a2e4410c825705f2047c16f831f02c600ac16987950c9a195c467402b805604f248bc4570ffe113442d891719072d343ca491788ae245c3e680691909245e22b87ff089a216c17481c9122e115c5db8c8300d6203a643c45718221ffa48bc9170f2932165db8c83823e050a608c1bf12c9040e08180b112b230423edc1030fb602c263ec1c70b8d2db60658b6c98f702f43268897064e0ca42ac829a98eb029c2ac4c71892e209a5a7c037169d31be22689b285230a442be4c6d89621112635c2b90fcd31865db879486070c0c1338326975b126c5d6405980b2021a62fc37512a5314e288851b06e92ffe0ef836717fd313e17a8adb0f99302605e8c2c97930b7c5e44bf185be20025eec2df0fe92f26173877e976f12744074bb1892e2ab25bcc36f07052b9e004801100261b32556c0110012004c3764a27874e28660088013068d2796008801300121b2a055c0ab01bd259e009869e923b14f41f9857492370dd421e491590aa12543c548d782a2043a45cc497148121fe0c588d7065121465bc8440909b07540e787988ce319c41c148478b1e210e0b085df0b2e2792015c02b18c120fe0158c4e8bef00ac2fb400980560022008c02b002120ee0158a2684ff00ac13f40138056004a18dc02b06350576015815c851b00ac146482b805622e2043c02b010d201e09781388fe709943f647db92b210fa016c421005a10923e0c497101d1e9e29688de8ed316c43fd469d8a22143c3d145e5891e0f6e1ed842089e7124c40743dd86e2143c28143db86ba203a1ecc0b313810f5e42d849b0f290eb626083ad09850f3624d84970f110a66180808385be0ca2015c02b109a020c2c6402b87ae0f6c14c88430b5e00ac41d845b18e100ae01585e50ed100ae164802a853300ac1ec83dd05321a741e687f310a2)))) (q (q (ReplayFast.packedGroup 6 0xf24194402b8056040c42588210e9e06c43d94103827200ae20684eb00561eac4328301020519e617a823084b7129456a402b802e19e401588da83f71604328402b802e00ac07f869901fe162437888a5117900ae00b84eb18be096c02b8c110fb603fc220802b03f60d2212dc01701fe220409141fb83f6096c15a48819102236e4ec87b29103162437886fd114a225c44088bd92fe0ad2440c16d05f2020a34cc16b087d19e61b38952802f0af400b412d825a02c22aac2eb0f1912a61948327011e09842f444a3835a1ce2203c01f05be0c0437886fd0c9a225c16a829918ea0c9a08ec4a700cd046637888cb0231019e58d8588802f005c03382c10ffd019e00b8067058221b208bc2f50b5a14fc2d0849d1559019e00b806710f6118c4d94067802e019c08b87b30f5e115c23584630f561e8c3d484a707fe0da46494117802e045c08e8229030a101c22b83e1023d101e0c2885b089a21941f0ca7f061722f414c42298f2a118c3c5411d8582320a08bc01705be045c08e811f060229fc38888970ca60a6416a816d024a08a42318c56845323d4098846d07ae313c06c813c823f21942318852823b045c00b82df023a11ac476884b10421d3c1808b0a823b1034160846c822f005c033830108ae115441a844d10b60dd43a78821109603fc08b811991b616a208bc23b0e1103f661b84c1097e2ad4048818e81e72ee4109405986820d0c40884a70865005e03382a5020e005c3f8872710021fe43fd85890de21bec34888cb0d6601643bf80fd0fee129c08b87f508c21fbc1b48b67172e10e42198555080e24fc0a885ef0bfa03ca08bc485138503f63bf844d0fea03e65e4899480b3005c3fc88010f3a162437d86730de2232c34880670ff61c9c3f587f100b21fdc253806b0fea118406c849b0fde0da45b384390946312c2a88555085224fc1a5815107c20e0a035c7f91002162437888cb0d221fec1ff8b81166e13b433d405981fe11541ba80590f720bd408f84451482256424e8c2880b325e43ce4017994a005c07f80e300ce01640358753104a213c3da887510ce1e5c1758b4d178216244e4885d0de209c413184610d2220dc61683690ba212a421c406b80b2005c07f80e300ce01ac3d787ab1922129c23085890f461bc41b48b2e80d70a9400b80ff0616016600b8119022e03f407c803d00b21ed44bc87cf05ea201c4b2806900ca06fc35a808703f6088c0de4059802e03fc114801701fe016417a811d002e046408b849b13a901662c486f1119628e464b4017994a019c00b8753104a213c3da88750b121bc437e8691112e01643cb818505d62d345e08c2d124a0ca442e827104c6113423085d110ce20dc25481511769016600b80590f6a25e43e7858300d619e4236405998de005e00b806700b21a643d787a50f3e1c6c3bc87ab1922061417584a70b12118437e86fb0f46225c3598b9716ce2d5c1948881075a1544582469980b2005c152830b86161a624edc3ad0d010c2e2c686f10d22129c16b8c3b06161bec3598107137206141758bc113922b3c1388a85181a17ec1a080f3087126e62c686f11196326a34cc58d0dfa225c39f883d10221e340c282eb178227241948c2d19450b5e01a80390871016600b8067054a041c16b84610b1a1bc4348806b0d321ebc3d2871b0f461eac3cc8369094e016421c46998dfa225c37888cb0d3101ae23082f500d51a6656d8c9685af005c08e82298f5604e658f8a7e823b019c18085890de2232c49f81038b121bcc44986fd112e1bc4465873f107a214c430896515560a644e085a9061226e202cc5890dfa225c37888cb05d22d5c64f85fd0bf62ea45ab85ab065215540c685ee805700ec02c4017823e0474033845506ea113409c87a9169a1de416b802b089a04e43d48455023a019c1ba810305be005a09cc58d0dfa225c378864d089a08a409c811f023a019c22a858d0dfa225c37888cb0c9a0dd4639802b888a256401541398b1a1bf444b86f10c9a113409c8229990e30bc3c542038f021c5c3c3878b04761e1209cc11d00ce11541ba8103023e04742c686fd112e1bc4465864d089a31cc09c820300d2270416f833d0d3219543778965053202f45848b571845080e16f822913b504e609c8807056a02041014c7385ba0b5c17a8c988273201c0b181389257129c4ab4917890a032c46846b98d722e02033c2bd00cd0e7e05280ce80cf245c03387f10fd61c9c400879d0ff2162437886fb11961acc495839f0efe26543fa844d08c21fdc3f784a7172e2aac606c589178230b437888cb186e17425cbc183181924ae5e4839f922e019c3fc88010f3a162437d86b30dfa18c437888cb0e4e1fc4275813112561fd4226846106e61fdc3f784a7172e2e3c26083ad09860fac59b8c37073e2aac2eb439f8d4a1b64245839f0aad2e5e3fc88010fee129c09887270fe2041c59b8c370a8a2e5c555818e972f023c0268c73042124ae48b80670ff220043ce85890df61acc37888cb0d221bcc3f587f109d60a940838b97194e0de422a87f7094e2e044ab836d0cca19ac4958601166e24fc2928151162e03ca653c0670ff2245c653879c972f245c3fc88010b121bc434884eb054a041c654837908aa1fdc2538b8112ae0db40a3866b0c022e5c4c14ca98ff2329e3f785890de61fac39387f10475) (q (ReplayFast.packedGroup 6 0x2ec22b846b0fee1fbc188837a8177005c3e883110ffe162437888cb017611541d140bb8ffe005c3fa85890df619cc37986f111421dfc24287d10fde02ec38284bb06a228041c48209055102ee3fa87ef0192162437d86b30de6224c37888a1090a1fac3f884c1098a12ac1f589b7017614ea064c0c906a6242229dcbb3055103fe067801701fe1e6c3d48779060e12140c2853b08ae25fc3d5453b8f360c1c44d87b281ff033c00b853b08ae03fc18085551916214a2aac8cf0cba1acc46684a70aaa265207fcc4d08d6115c2c1877d01fe08a247ac17918ed03fe3c283070f1a129c59d87910f021e1c38b80ff0a1223d24bfc4a711d514ee067853a92ab00d401b82ae8a7714ec641885a8a772554183853a92ab005c3f387230fa61f643ee877d0b12061424286fd0de61bec44b86b3119a12ac25387df08aa1f5c6078c2b1909254e2c686f111963002067c0cf002e275a014c02906c504e63f381390fbd236e26b84d514c122065c489748d27236c3d943a3927e1fda134c3a306d9080e08e8202836324640e783511306280427380bd019a120c23f834515622c3a08dc7e702331c8c3e987d91179033e00b81b10ff2033c22b846b189a164442f88310fc20c1c3d68119147621a208cc30706d222245a288a10a96195c4358269022e1f1a067c1070362005c3f0811b0232005c0674385876a13a2067c0cf0fc10dfe6238aa70b4d033e3d687f910da162418386f1019e21a446588a1188e169c0ef8880823311b43d687f902620c1c08c836710621fe44368855060e162437e88970df619cc37888a10e8621041a8838512aa0c344a68c4706fe2f8208cc86d023216221bfc153041617a419541b18262005c08382cd08ae11ac626859103621fc43f587270fa21e743fa87f70fde129c4a98319062e073c11d86930c521abc4ab8b81054e083c026837f031e130a4a9c7f50fde1e743e887270fd61fc44bf89530ff525fe1b48889165a2e020d8c1b10f361ea4183895914761e6a4acc7a30f561ebc1b48b810d2a2e1a0d8c1b10fba214c1838bdd14fe081c38841b183620c044bf8a3b12b123d611d86430e120aa447a85aa92ff1f7c41e873f102220bc4a9c23b0c8629c415441b183620c1c4ac87de8363254c4ac84a712fe2cec3988803105206c24bfc747103221140d849598e461f4c3ec81b092a721843ef883d0e7e20444178923911208ec32142cd802e0b321e4c08f079123d62a281df0a01230e2538be0910315141c7484386a21efa131c30704c50bfe0f48c7884e30d4449142638de2033e45088888163301c0584017857a005a015c01f035a033a00bc2c100561ed4400887b04c6005c3cb426390de213c4128753030a0bac2c4892504e21bf4131889706520cb417f85d08d9f210c1494017802e00ac367885c8fb7075415146cf82c200ae15e802a8c7b161c31e8a9a8903152c53c421181b61b8a00bc017126d080e432883d0e7e204445e402b858200aa0cac5411481040e461832881ff129c5b583ff06a22db43c9820304e60fa45c2866f0d5e1b745c183891656130c54a847f177205e458640fd8c2a2e52015c02b0901016645c8424805701643ce8017005603e649b8bc9115d00ae02c879d00561fd407c87ff0fea162437e89790f721bc44658aab0df61acc31886910ff61c9c3f587f1020e04c407f87f7094e0ffc2198b3701fa30dc33d83670a8a120c23f85250a0e323c46f81df04ea2ee410840ff85ea005c07f843f094216a408182f901ae03445c886d48207005c3ed80ff02621c9c3f8810701fa16a423e82f917221b54034814302820654097405980b2005c08186cf0f2a061418082990cae232c53f85a910ca12844fa4115912e0452367c40d002e04c406c88808207016442d87b30e9e20844258017060206c408188650e2203fc36748db8e361e7c3d288bd880e162229dc5890dfa236c44b88ce80b30f642c480590e361e7c3d2840680b3162437e8897190e236c45e8017126a1bc4348853b0172016437e88cb06022ac4081427184e2063449248db8f021c5c3c384079382101c4b248bd8de2005c07f88cb0d9f10fc2508a80805700ac240c7f9181221b208ac2eb022a0cb65e08c2c822b2c24650832919460cb2015c02b022a1fd424080b301b21a665e4829c890304543ce87ff00561fd42c386f111962aac37d86b30e4e1fac3f884eb002e1a643fb84a7166e154449a877f1792176c5e0829b181a031c0e081830af612044ed41158056005c367885b060222f408a80d90f2a233c32b88cb14fe16a44f68864917b13ac00b830110b622044678657119629fc34c88649103216c1eb84248d9f0f64367469981fe1a62367c02b002e220407f85870dfa14ec44b89350d9d220601584eb002e161c37e88970a7624d434c86cf990e26e234cc44106ea10fc213838b0962057c091453b8dfa225c378864d17ba315a1e4c093098501ae1e6878a805713ac00b8107005602cc08a83c90f3a1ffc2c386f10de61bec48c86b312f2176c035877e87930f64015c02b0ffe161c37886910792038c07f892b0fed0f2601587ff0f3a161c37d86b30de624643788979079203e607c877e87931ffc3ce84eb002e041c035c06b0fee232c4f681310e4e1fac3f88a9b0b4a03f42a8848308fe1714367853b16e5040e16f88970ca6) (ReplayFast.packedGroup 6 0x25940eb80cf1006101a067c5890de222846348b4b0df619cc3798893060e041c10380cf017a100c550420786820cfc57b8ac3052e227c25e8382819f0c1c2c486f11196033c0c2c3d507a616aa08cc33f068a139a067c3070b121bc445089550df619cc37e8897019e03d42fc85fd0bf6171c33481eb03da0dbc2e8895d131d045625388cb11420aa42d5811509e2251208ac4a71196228415485ab0c4213c43fd40f985d2195c14e829b064e03340e2826d04c2226205dc0250592005c3f381190fa1009601287ad13b21fe2033c2630b0d0096012879d017603e4033408381661a62012c017004a1e6c18380670176020c3d58c8b126e1de2041c307126e020c3bc409580c2195a012c025059a019c05d8095126e0b7c18382070e2229fc64d85a7030a22fc2f0886303d21f544304095804a019c05d801706020252081c3c10a85025604a8079119d025649b877c80f3195c4658a7480c30c1c62c4025802e02ec03382cd012a0c1c49b8103004a1e443ea8bc90f26081c45f87110b4d0096183818505d60ca432b88a116960a7407180b3088210fc21384b100f2057c091802507160182081c3071112228432b88cf0e0e259204ac3010e461f6449b877d0fa6045437382eb030a0ca432e832d06121f8c3ea87e504e6040c25084a509562d541b887d716e20fa42a4854f14ae19f42e883b7009a0252184c7d3126e1df4175872306520cb431a86570c9a1f6408a871109d616a42508b5513ee0dd44b686e10356322416985a7061222721eeca2d0aae0e8436c83e70bad0d4e16f8865127e1c4444b8329030a24e20d8c79501070b7c0c2832918b2195a033c01701061f44188806701061e7400b87d1017606c41f583dd0fee0d4c3fe87d50ff607a446143538fa21fd43ce83530ff613bc3f7850f07fe15a40ef82a90c92191433a870b17022a2c2d545698a1e292c281854506ce29942d543dd802e02ec033808303620fac27787ef0c82020c00b80bb00ce06c41f584ef0fde1e741ee87d089df1fd43ce87d10e4e1fac3f884ef0fea1e743e887270fd61fc41f4823b06a2190c33786af0e120e241558bd5159a16ac02681470d2506c63fa879d0fa2128425387f70ad22c8c0d887fb13f61fba2b4c7fd0faa22043fd41b18fea1e743e887270fd61fc459183e9094e12ac11d8351036219bc1c182750fe50fae00b806701061fd43ce87d1017615a43fb83eb0fde190435c80f10fde1c9c1a987fb0a1e188435684c307de16a4388870f0c9619d41548b8103ca294a35ccb89055518864508691119618822b4c01700ce020c3fa879d0fa202ec1f587ef0ad219063fe8bf9127915a604180bb00ce005c3e8879d0fea0fac3f783dd86a61fec1ee81df11850fae39387eb0fe20fac277c7fd0faa248c3fd43eb8e4e1fac3f88b8f04761aba041c9d9002e019c05d83eb0942129c3d5879b0f52041c2778083097615a43d189fb0f620c1c3d78b210972063425384ab0e361e945a58c6903de07b447a87630cd61a1c45289b68ad31ea432086470bea10f41b3899281071e6c25084a7060e020c2b487aa8d3b2e7c2d346418f3615a65d78b4a89df16b43ea85930a2a246a1f5c06713b2005c3cd87a9017613bc3d787d50ad205e40c683070f420fac3d7869d0f460c1c634864103be1eac2d4870f0cea1ae23d0c7b1060e1c6c3cf87a507d216a438786b3159a2f5423f8b9f16561e9c469456993b202ec03384ef0f52005c2b440839142195c04146418f422d2a2b4c7af0faa1ec43cd83070c822424241847f1262192445086450d66195c3858569065524c63d187af060e1c6c3cf8b4b01c6287c3d580f11262195c32e88cb0d6616ac26183ef173d24c61958b7d171609dc64e49098f360c1c47546418f360c1c3208b8e89df27643d480170f36019c183871b0f4a02ec08389090f62152c2d587110e121c3c38688970c9619d430a8b4b18d2038c0f7808302f2063447a85d10cd617ec4bf84ef126226da277cb8109de17c24dbc36b172925fe1ff840301e91d8e38d87a50ba217ec4ac876301ea03344684959817a2922498c4eb06f20dd42208c4892131ea418385ad09d6164c28a837512b211042d480e30e22192c15548cd85ea24c2461c3eb188d0e7e0f0839e917f0b7c1838c8915be259451e85490cae07040e688a10c9a2abc4aa894d05aa0b4c0548a289103073c44484d30c8624644c189f90be11a4e23f8b9e8c831c14356462185522e045ff85aa8aab22fc2d5453b91021cfa1a9c8890a96191438585aa836308ec1a883e90cde1b741c4856f070601342a7854b0fd9019e1a980170f3a1f4405d831100cd046e0f48a1a80cf1ffc3fa80170b121bcc37888cb11421f4439380670942129c3fb88890ff6046c0d887ee80cf019c3ff445783d2311a017c251005e0e6a1f5c645184d0dee45088cb13de253208dc8cb11420dc422180e30235080e183820286a72764349411b8c420aba067c4ab17c1032600b811a8177033c05d84630192210440a87430f5a1fe43c7886d0453163408a86fc819302ec2268463002e032409cc7d10ffe254c3fb40ff85d6227a064c0170176118c22680cf081a032409c80ff060e322a07fc30711362192064c77d0452230c3c640bb819e02ec3fc878f0f5a215417580cb0c8102ee067801701fe1f443ce87f50efe))) (q (ReplayFast.packedGroup 6 0x3e40ef81f905521f42015c52b0e4e1fac3f8802a850b03143798893152e1bec35986fd05b21bc446587270fd61fc446887f70b52169c52a84a10956153c2a487fb07ba13140c48b35050a1fbc08680e312910ede16e8bc915e2305c52040f98e4e1fac52a85a90b4e03e43fd84b90a8a1414088804b0fdd0e2e2d38a550a8a2fa43fd4353865a0d4c3fa40f98b4e03e42d4438591a21fdc2d48a5508a612844fd87fa86a7005c501875e8407120c101434d880619ea196c017010a1dac42a818b17ba0c0414c86570c9a232c16985a7048a149c406873b138225940e381d7016a075451441798cba1acc32b88cb075a05e426043058802100c0954085802e0214544876e81fb03f438642858036031420c841f0802169c2a78b9f039e0d3445b408595120212103c88b04f5080e1ab841e83d7120c1f284c481f312ac5cf40858602021205dca97111d021607c8017010a0bd40c68756810b03e40428017031a1d5c05d87730b5a14fc0d885a0831b2fac4e040bb92ca281c0e389c10e261d843b380cd017a17342e585fd01761c4449f8aab154607ac07a85d10eba063413b88a281f30b7c04280170eb62d3464487590e261d843b382bf01f21d720f5ca550b4e300c3b841b1893a209a042c017010a1dd4544885a810b005c042876f15122152042c0170b121bf437982d91126021408a82df036220e420341b192a2162400b8767080d05e608f848b0d46173c2d485a70956154c2f740f781ee2ee209cc1c712c1047e25285a8822b0d0c19f880d13361d82078c3b10709021601a873b050a1c4a015c1cf053e13a42728021161e2f7c05e876a804b007c15580a50055005e0128017059227743da4017802e00943f4880110f602143cb82fb113621ba042c025010a21745f8887b002e1fa440082fb126e213c4128753089a162414e88670de21bf445088970556220c14d80ef003e00aa042c02502c100ae19383290552023c11f8084804b0094164802a818f0bac19383290606023c041c171022900ae015886d002e1f843fc808305be03c408f80c70f1d047e49b8082818f0c1c2c5829b0de21bf44508897055631a41938329053a02940d6823f02e2023c063873881e30c1c226858910be1bc437e88a1112e0aac63480ef01e20a7419383290536007c11f808f0945016616f89e914ba1c4413b8267112e194c194829d028a0162041c0250592020a08ec5111475020e015886d00561fe442a80170fc2162437888a1060e1d0c4208107055631a416f85890dfa225c1938329053a08fc047814700b3032c2f4402b804a0b24015801700b204e2037c311023a1ffa02cc06f089a24dc041802b00de113402c40c982be12c2015c025059205e408f80c9060e01bc2068017020e06c4015835283630c1c49b81b1060e162414e86f10dfa2284465889718d22d2c57a818516ae233c1948327053602943c0818d047e06b400f889882f3047c03789371791047e064830700de1034226810705be00ac08f86b901de2084425853b019d00ae183853b0b120a7437886fd11422afc44b8c691696233c14d80a5005504562f58bc30535033e53f89650e22075c05dc8970ca607aa037c06f05920092037c11502f202ec06783110ffe162437888cb127e01ba0fdc1ad03e101be3ff85890de2228415580e305521bcc08387f703f61ffc2c486f311261bc446587270fd61fc4166806f017a100c1318b13053d07ee0d681ed040e1fec49387ee81f303e4465893f060905e605d8307019e0094101884b10421d3c0bc8865094e0ffc35c80ef01c60b3419686570d0e1ab41c5848308fe07ea1c5c419082e1304059835102da20d402e8122865b129c05d83070e090c1616f8307114219344658b4b05aa2aac2d480a908f2243a07cc657053a0c1405e80f882f3080c05d83070e9e208442580cf02f2120c23f80610cae0b344e08411017a07ee58781fb03d505e621583070e9e208442582cd02f2195c34386ad12b20e2c19686430c9e07aa196cb4b065a31a21c5c4ab18f507ae16f829914d625920bcc2cd08560c1c4508b4b18d207ac357889312b20cb4255817911d50cb63a78821020e03d42fc85c7035a25920f5c8a118d22d2c46582cd020e07ac16f830883d71b44071842b0e9e2084425806f03d607b46078946861302f414e41eb80de03d40f58a12840702ec10180bb0b121bc418380cf06f50b360668b50819f033c08ac7f50e76203441c88bd10b5033e05d8025019e1ffc2c486f10d220b3423687f717020c4408a42cd8ffe162437988930de2232c45087270fd61fc4083842b08aa1fbc1038351038e075c131806f1299098e05e8b1c80df17342e385fd01ea01cc0378ae4840f246439387eb0fe20a7c06680bd06a2280446d84e6819f02ec18380cf08da14ec103884b104223b41ff86b901de03c416f86ff14fe259426b871103ae172c44b8653184a156414c4207819e080c05d40cf81760094083842b019e20843a78965038e075c103826318d2228416f8657053a0c1405e8a1084c71d3c4108205020e0b7c14e8307017a00042e686230bfa03d403984ab060a05e40f888eb0cb6134c2088580840f075c0e383070e9e208442582ab1142191432b870b05be0a741828327065202f40c685cb15b21742067c455085602ec18385890de222844658955030a) (q (ReplayFast.packedGroup 6 0x17bc4b280c710ee073c06981d50f660fdc3e680db8a322f12069c45d11b2034c06d85b3091e06fc3a881cf03aa1ecc3e68421101e0a1c4e880f5044620aa07ac02906c60f0411940d381a60842063c965019e1dd419080170bde1174425874f1042073c0eb81c70f6624dc3ca82eb06020af43f380830e2227a455180c7114219344a680f507d603bc56440c78cae031a2f7c0cf0eea216c09688770642005c16f85b305360a740ea80cb0f9a1e54213c53f084d033e06785ef0642005c2e985f985be279c46c413b805204ea2dcc5b90f7917be067805905be22bc16487a88ba711a400b40cf819e0b7c02c876b13ce174a2f6cbef1666314c5c640cf8bda1d6438987610ece01643b5845b0ede112c3b682bf0eba0c1c35c80ef019d17b61028a5a8ba731c421245cf8a7a209a2e6c3c1084113de01c803709ed1606450864d1196311c16985a70492149c1f585570c4a1b62096ca89025907e60fc82b4828b1504407412d86022d3409686570cb6193446588c70b120b7c2e7412d80b20c041b284b50b9a2d342c081450b0e1bc445088cb030a255455782df0259160602c830106ca12d42e68b4d028a1c8c3ec85890de2232c2c041458fce0b7c14c83270606023c0a240f5929a2a8c1f58a630c46174c16a80a901e90fae1f58c468bcf232c54e414f9196053c2d443ab86ae14cc1d545cf861201643a78821138225942d482d305aa03340d785ce828b0ca43a7884b028917362f382bd0b9917a60a585a88bcf179c32f8b4d06ca12d418082df064e0ca45f1827704ce1e9438d81458bd2052c2d48a0f0289179e5a6830100b21ecc3a7882105be2b7c4b286570382073432688cb05aa16a418485cf829e204a2e6c365096a0c0402c8775169a16243b387130de21bf446588970b032a8c2d482df02970ca4193808f0295009614b80248a8f0ffc2a3408385d6020a1c0c26b070115a62a48c3e8567112415940eb81d629ea2acc317147913ce18888c2868b0d1458743d58b660f52142c2f50509026616280988657123c5d84029878600a207fc17d01fd04b637886fd1142225c5a58329053a04b414d4251830e09dc195411d830e249202cc059151213cc16482df053a032c3ab825105ea269c3ad405980b204741b284f305922a242d7877116c61d9208ec2df12a20d9427982bf0ab20474599851105921dc208ec37909e60dcc1648307023a1dc22acc2c90eb90166544836509e60b2425a87730e261d9c02c45538c962532157c8a111960abc2d381df0a8a2e6218ec31d1729150e4498bd88107225c193832904ee099c04144f3951213ca196c32d03e114ee52a88c912bd13ce16f89d909e6158c14d81d5109a2d343bc82f5060913ce4ec83650b5e1d64160879b060e11a43d2871b096a1ec402c87af139e1e8c2798799169a1de417a846d153d13ce0ea8a350cb2166a277c0110012259a251ca4d0b4111b62498984884f125420ec2f50b41052e0a585e8882305d44ce43f1923e207a1f5c2d307cf06cc0f843dd867e0d14271412d828e009202cc30100b10406080812c87ab13cc52243ab97b610721d0cb1f14a90e2e1ab84168703072c29a8c3886ff2284465837e86cb0c84206802a86a703942e4432d8d0a188a18aca09078e281412cc25911510c163bc87990f6216b429f8c1d0b410a165db898c840f2b64103401d91f6044400e805484a316b4413849d01f314f42d040f78a460e8204ec25106ca017c04e839480570cb4015835301f20d4c0158017065a1fe43fa875f018a1c9c3f587f110fa1bf437986fb05b2224c359831106260c540e381d707aa171c2fc85eb0312044407b810a843f091c27a40f986221f440e782bf0f3902365cf85a48057005c196875f0fea03e40158bf9076e2542015c32d002e1fd43af8951065a1fe43fa801706a603e404684850ebe03143ff85890de6224c54b89190dfa0b6437888cb0c9a1ff40df87270fd60b74015879d05ca2aac2d487b9120612e429f82310222086400d81c707aa172416d402b8ff21fd4242877f090611f40df81c900560a143dc408d802e1d7c3fc80c50ffe162437988930df61acc37e82d90de2232c32687fd037e1c9c3f5829d0832107c05b82dd004616a425581cf0f3a01540bf82e50f72240c29f82310432071c16d85cb0c220c1202ac41f098a044404683ab07020fc402a85e70d0503e600b832d0ebe1fd44a880f9065a1fe400b83530fea1d7c10f81cf0f3a071c0eb838b0e12224c3ce81c703ae0e2c384891908fe120c39387eb0fe202b41ea8b0f12d217c21eacb1709be098a1c5c0c50e4e1fac3f885a7071616a42a487d10972297c47080e50af50a163948a4100da18b44be824d044a003c00380e1028617dc0a0421f8ff2005c3af87270fd61fc40e7879d05ca0b9c10f86870d16228432688cb0d622aac55185a7071616a42a487d1094a28b44a682a901ca13140d681890c6d087e06287270fd61fc454b8419083e02dc46882850afe008c3fb87090e1e1c3430d81c7136a02b41ab857b0b961fbc340863b08a615242f68a951046087c0c48278870b071c4484285883e0e141a887ee81f30cb400b87f50ebe254419687f90fea005c3af83530ffe1624142848308fa03143798893152e246437e82d90de2232c45085630b820b742d0802b0f3a24fc52a87f70ff6) (ReplayFast.packedGroup 6 0x1bcc48c86fd0c6204b40e78c6913060b3458a81e1017a27e4000867b0dae13542ab4187808e161c37e8897025a1f943be85b3092a233456d87b680cf019c02340db82f2011c18080850b121bc437e86f31196225c4498919030e27645a68073031a0ba40c883f7012a1de406d877a831b04b4459818d032101ce2d98047025a0d44131807305ba08a429585a108fa107c20b829713f108a61a881ef8dd20a5c20d40738b6612d40f784270f021c5c03941ef8536075438f87bb00e506462d98785084e1efa0c6c3f708ce16cc193832904be05b426784a10b5615145268578830f04b40bc89d9030d01ce19383290536023c0e381d703aa170c30b8639032201cc13d4187857a1ec20bcc047025a0c0404284b50e261d9c3b985b30b121bc437e88cb112e06343ab8495119a1d6c174817589522ad419441178b4e0c9c1948243011e2ad413d8619032103f61148046818f002c00186ea812b16cc47240858642005c1b2876a80f30aa415581ef03da2602023c085081a01e40238321018e1e541eb8095134e1f3414285c10b2a203c1ae806d16a5031e04a807910da021402380c70f820f6a063c08500f2011c2248c8d10c9025603c8085008e11642f2408580f2216c0968877010a0b7404a408580f2216c0968877008e031c19080850b660fdc4b781cf03aa1ecc3e68519122502561ea836480f3011c0ba80c708a6061c03c82df012901e60638047020e01e40ba8179057e146c518811716b20d9c1b8886917f603f41654187818e011c083807902ea05e415f8117030e2d641b383710fc61f843f2818b172a1b24128c897053102561838095115505e603c8175008e146c1908b33005505d6023827304ee0acc5b7845f018e05e4183817511820c2a0becb93053905d65fd885f01da0b7c15588a10cae0944194829d05360c0c0ba80b501861d120bcc04704ee061c159817d00b2031c3ef87d90e461f4c3f087e5094e0c041f082df03160ca443f83ef02f109ce139830705ee031c46080c7008e09dc22f830b8c6e16e2139c04704ee05f413982f702fa1f7c25380c70fc61f4c39187d9031601642a586e506020f840bc829885ef011c13b82b302fa031c42f88690fc203b418382ab0c8a1c2c165c04705661f84183845f00f2146c2c98a5517f509de0be8059018e1f74429830704ee23042fe4277808e01e428d892c82fb0afc03cc0c7020e0c8416582f702fa011c1a98277018e01e44ec87ad0f5e1ec40c58301061629520bec27713b21eb43d5817d018d0f8604187110b510d4e2d68b7485ef189413bc04704ee0ace232848f055f00b4210835d144d09de4ec863484e71f940c3c5ad174d02a6021891914de0e6a03cc50f0565018628d8592808f031c03088210e9e212c41a830105be01e4436818b1156195c32d865d0c9a232c30386b305aa0b4c55585a70b52011c0548527048a129452c84c5030e06bc4b241878b92172c243867c815302d4054810a82fb062c1f0407980c2031c425874f10420c0416f807907aa21dc4d3817d0cae193446582d31546169c4e089650a9202d406181c7145105f616f830104a22b04193826712ca075c0e38ba480f3031c0308a930f2a0bd44d387cc80c3031c083827305ee01e408b844b057e2d641ba8c5318360c0416f817d1156195c46580610b4e061c2a2849b182603d20bec17d13ce24d20c3ca930ef905f6549878e822f112c15f85ec80f309cc1028301018e09dc15f80790ac6145c16f817d0262045c0c588ab0cae196c450864d11962afc3038af505aa29d455585a9008e11e42f08581129a07b41a94117822e22cc3e3407986e608142fc851705be05f40988187031622ac3098078830f0b7c102885f0fc203b4309829d09020abc0ba8187016a030c32b829b06061d120bec53b0b7203b4460817d0f1d16e6549878c8a771f7c3f08c8b0ef9145e3eb882f118220c2240c86905562d0c4af427785ee09cc1028301018e16bc22d82bf07d609dc28b859287d714442c94277891e116c13b83eb0fad09de2d78481051209dc43144819142191432b870b0b522d2414c4277907a204439f886105be2a4c52e829b0c2609dc13381d7038e05d45d243eb8fca1f7c29d87e285ef09cc063832105ee016401585af1666145c288885910ae120454987c30f160bd42f742f78bf609cc180837305ed05f60be80bf11c10bde02c82df018e214c549878b05ee16e41f582890c86193c4b282d3037e075410c87c3050e14fc33c42f78a76215c15f851114761f72139c273018e276417b83210056112c54987790c6f0f6449a42f7820e0c842d7844f00b20bdc3d4463580b21ea2312c32100550bde5f78b41091e00b421089d1078200a41dc85a1026e037c49782f7001e2fb403d809f13bd17e6431886b05be2d6a139c301018e09cc4ec87a284e7016413989d90f561ea416f85f916b61eb22fcc5ad08b6123c54f83f516be2742139c5f90c4a09cc3d587ad05be0fa4253887e84e7013c1398adf0cb618ac4e945f980b227643d4845b0bf1189662889648c431e343be809b0f2117f602c88548bf7016441645ef88da1c0a2dcc05910b10fae15f87dc85d700a421440f581ea1092119c0dd0285088e01c8033070d084606a80dd0dd903d6210802d01aa0d1a069c45b0b71033e2258850818f0c840678775002e))))) (q (q (q (ReplayFast.packedGroup 6 0x153443885850df61acc37888cb108a20643a384c509820fbc25084ab173e169c06889f50fc501d624285850de6224c4ac86f90c361bec35986f1119605fc5018075030a2a542a481550b4d16062c08b3f0ee116062a68871004e16e443085850df61acc37888cb10321d1c2b48461106621d41f48bcb1092129c24384c3172e05cc0464569804e1092291c06d096f0cdc0a141eb8586005a0bac2ed1329009e43a858110ae179443980b30a9a21c42c286f311262a5c37c861b0df61acc37e82d9096a211440c87470056186401381eb02ea0a7c0e787af0bce04442a185710ad6022c5cf41758b021794439854d10e2215c2c286190c2602cc3798893152e246437888cb108a20643a383ef096e25645518a2d0ba2035e0c28a9881a30a7c63e8ae8804f03440c481070b02215c2f288730a9a21c42c286f3112602cc30984b9083e12ec0b68619096a0d9454b86f90c361bec35986f1119617f4113884510321d1c0138aa3112a295c2b783b30ad103462c088570bca21cc2a688710b0a1bcc44980b30c2612e420f89590976186425a8365152e1be430d86f11196211440c87470ee218943c880d701a21b2c55181ab031e023c52b856f0a460ecc0ba46258166176a309c6190b0212d401588570bca21cc059854d10e216143798893152e1bec35986f1119620643a38acd0c2602340c487711306188e16187ae8c27153443885e510e6160442b85850df61acc30c80b30de6224c54b86f1119620643a384c307de184a30cc5e510e6161437888cb1555185e0f882a88c272b3404645fd81662bcc3e445e58b02215c2f285ef0ee217ee4a885f985ba16844f2854105ca1f222f7c4b5058e005a2f2c4b50bca160442b877115121da22f2c5b1002d16062c0887313ce0b7416f82e705ca1fec3c887c90b62037406a82770d95160605985810ee203642ed87908b0302cc14e82e70f220a7c06e80d50d9621d42c081cf0f5d16062a688710b121bc44658aa303560a7c14e82df0ff6228440c8747040a0adc3f18c47129a07c4072861d03ae171a2a6c54d0ff616d42c087af039e17943c885ed85ce0a6a2f2c54d0ff6279429e8c188b0316042f282e705ca1e443e488cd0bd312744f245e58a9a1fec2f285e785861dc22f2c54d0ff60a7405f80c50f22215c459849b14421f222f0c2e70f2116e622684248b572bf461a810d055a030c05a8bb28b0315342da87fa8a9b05e442288190e8e162420388748a7707543e44517892e279227cc3a913c911b618b85e6812b03a437e82d90de2228404a82aa82df03a40b7810a886b11b44f2427f89262792139c58910e509a643a80470ed1091e0bc87fa846709fc0438065173508860f08633044101a60348232842716c413941fb81b229a20bcc04710e9039e21a843301ce09a205dc18900921314049821280eb0314501858703ae071c379817911260d5c4ac80ba803703b406286870d1e228434882d905120ab44f8829f021a042c04a82470d36006c04488b700ea0da431181fa81f703ec22044cf8f82291216ac245003e0b4c16a85a70a4e06bc0538a28814b091400f8311129a311c16985a7014a06b4515436186c20d7450c44a9832a1ee2240c3a7002600240088347084110ee179820989361684214872f00120d8a0fdc20903f510de00f82971749109e16e829a883b15340f384f8882b0c441bd43b797f20edc20a8419915e1e72087c04b0312043a20ac58311e61d7c3fe83b7053a02fc165877f119a31943dc43ed88760dca1f1c3f304a50f86520849d0efd0f6e044819287af033c22587bd06e90f56015880086db2c9c3e8432384ea099446f4313808e1dbc3b387610e2622f2187c75905ba0bc445a875a861700ac14943038936107217bc5af005626ba171c04710ba2a243bb42cb818a02fc3fa849b0efd091618982d3048a169a159cabd05250a8e076894c850b159c4b9427b893609de41f85a084e716bc00b426f816606fc14f4267982a1fda114c44b084103be1ff8229095a19f4447866701de0db421b422987fe255c21980ef04d1081e06e80d50da9074e02387cd0b621ee20dac3510b161a2437980bd019a24640428a0083230c8c0c74153861e054c155418d8292235a0c3c3e307da1a720c2c1d7177d0216241847f082a02120c0c1b5035a13920bcc0c5112624642a1841a82eb0d644474171948e1eb202dc05b0731045e2c5888d186103f62008418812b052462e4085868a139a041c4950b662332039c2bd0ef1019e06681d305450006190800117ba0004033878b010a125425a80730f86020c42c894f1199020e000804700ce021439d8839060212d42c386f10dfa232c44b832704ce17a2039c0470002019c39d88390602021425a80950b0d019e000830100ce0b8c45988390e76203404180470b0e1bc437e88cb112e01ca041c04701062f1a06dc04704de2b82033c001101a1cec41c80fc80030b7c5a6830101b600040238085096a019c2c4812d0de21bf44658897022d019e5a680670602011c04284b50b121bc445088cb12aa061404ac6f10dfa232c44b817480e70c9c194818102e2081a033c30101b600040bc8047025a02143f28b4d0efa162437e86f3112e224c48c809500e61f5a000c0470b0e1bc446585a7008e161c3788aaf008e161c3788085169a061c450895500ce) (q (ReplayFast.packedGroup 6 0x2c0a3846908b6113c06386ef0e82031400d88b082ab003400580030dde2a2439480e10ea20b14523871c828f038400680030016055403e803f028e0ef41e280e10ea216f42648c1b096500ee01f8147077a0f040708751008200ec2328396807f051c1de83c101c21d44123804100760034001800b0dda00fc39983970732114c28d85150a1e1d0438e874d004e07a45b286b4807f0eac006800300161bb40a383c1078a03843a8807f00fa01dc0bc88f104521d041928541065e00fc38e432f8e421d3412380ed009e09ac3c186270c5e2284305832e82f3051c0bc8147001a000c00586ed0756150439080e10ea22a2439485ff058a1c721d5c27f0e290c9629e814684ff0c941d3403f8e9a03843a8807f008200fc3aa855f182a2e643a44147828e09fc38e4083801a000c0058082874f0034005800304d31b54041c0e10105051e0a3874d00fe010401f855f04d20c7c3aa432581c20b1c3a8431f964a091a13fc0e1001a000c00581230daa011c3aa41478ac603843a8807f00fa01dc006800300161d540238bf504fe23c4192831f0e6603843aa80470e521d4416380e10eaa011c39481230e3a051c013432581c21d44020803f0a12140a13fc0e10ea21d54023872904fe0314163871484ff048c13f431f8a2a0f8a0a3c37901c21d4412382a50082003406380cf01361d02091c0e1058a1d42070c00d0006002c09186ef028e1ca407089970d89051e12385890dfa225c37888a10e5a1cdc01882df05f625944e08025804a0aac0a3832881c30384192831f001a002c00181230dde091c2c486f111961934450872d0062254414e829b0e2a0b0c38e8979014a1ad218fc19f001a000c005807d05ba0b9440386a900da0e9a070c1230006002c05980e113821ca4161827f93061c72091c00d0006002c19281230d8a0c7c1d580b313820a7439482dd05ca1aa42db827e863f000c005800d048e162437888a1064a117422380c7063e1d021d5c3250006002c00681230d8a091c2c486f11142306c3a083ab018e0c7e076831e875700ec01e89408247091c2c486fd112e0c9401d800d000600f40058b3f05ce1c5414e845d0166048c0b681a3135a1b52192c07d0b12231c38583ab0649103e494808b041d0eae006800300161bb4123800d0006002c60086b4864b0c943a04385809e25c2197c2470e5a1cdc02785aa864b010401e8c6c863f253435a430381862d42139ca2d03121312134c5070e91091e1238725001a000c005826905ba0b9417386a90d8a0034005800304e61bbc15b82b90e3a291c063427384e609fe24d85a10a820e9a139c03f007a0cba134c2470e4a0adc457871c848f1c9403f807d007e00f418f82b482f314f43a641558daa020e02386b480eb0034001800b0d6900ae5448000804f009c059802b0539009e013886902aa1fec2db808302f2215c0158075132a1e420bcc083004e21a412381550ff6068c24788ef02f2009c434848f048e1082015c02710d205543fd85b70055091e041802710d21144234845d10c221cc42b824704d217e423e849513861e42134c02710d205542db87fa848f020c013886908ba215c0aa87fb0b6e0a7405980cb00ea1e420aacc6510ea0b7c023830110321d1c058c58713821bc432688cb05aa2592041c02710d220643a380b110ae055404187fa82ab02c442b802710d2123c2db81550bf222cc3e441eb81da154c5e340b1804e21a43b88a890ff616dc058418391260a7c20f80fd12b2075c1c24155804e21a42db82f10869020e04185b302aa21d443886f10dfa1934465889705be27044b283010b360b52041c083030505560aa827281071dc40138869167e25943c880830a75060e0aa887310e2162443a86f10dfa1934465889703060c042cd4183804e21a424785f910321d1c4e0896505260c0416a4179877227920b9c4df081e17c20aac583048e0554013886910ae123c2d782c50f5e17e44574155804e21a42d7877101632544015c02710d209fc2fc4027804e145c015802710ae265405840d787de09d42b840b18bd21e42015c5e10bd2009e015887304d202c43b88027005621cc0aa885701ae117c0bc87fb08761e4405f85f9053905562fc80b112a21dc206bc02b10e602c43b8856910ae2a243fd85b10bf502c601585ef10e501d64c589e4805721d4015885709f2161437c861b0df61acc33986f312321bc4465869100ea1e4401380b11742035a058c0750f22160c013854d10e212d429585350f920bd418189350b822794214806d06ba050c0a083750336065c09780af016211c206bc54d10e2211440c8747177a13a458884e30f5e07540eb81c70afe035c1f483890ae215ac04582430cfe2e3c2d48ab5064a225206bc4b510321d1c41989a310c2129c07381eb0ee100ae43a80d7053e103425a802b037e07543e481cf0f5e0a0c03a8791081a12d401582f3139a279206bc0750f22103443a84b500560bcc2c286f31232224c3788027108a1d1c06280bd019a1dc40cd813d024a11ec06b89f9010a105c1ab83450cf5035e0e7862280eb160442b807510e903462e880d711bd01d606584850a9a21c42c286f3112623ec1ac89bd10662344430891907562a5c4ac86f90c361bc4465884510321d1c03a877108aa03440b98183011a2e7c25d856f0b4e15ac12087a681a3) (ReplayFast.packedGroup 6 0x10fc15a836d0fed01f60978077013e04fa00ac1b907aa22e40ca82dd03720f5400b875f0b06076c520842917921cbc1e182e50b42050c0a087b90b82056403e801483b702cc0ca82dd002e06e43af83d50b0629045e4820705ca1ee4254829f002a09ec0e785c1050e1e720cac01703721d7c59f877f0536301400b81b90ebe0a6c14e80b307aa2cfc3bf849b03aa073c3dc879d1482065403680150286050413e80ce8373076c10881b915261e5a108c1db151201640c580170b0606e442e82110f9e0a4c2e0853f05be307c492825f002908460ed81b9104a01640c585890df61acc56786fd05b22b4c02041b980b2076c0d4c18b0b12094437e401580da0bd424d89cd046a22a40dc807b010206a4034814301aa00520edc059002e1d843898767117a1dda0e2c8ff12e20df45284183839e2f7c4d885c704ea2ba4404417b86e22e32012c58705360a7437886fd1142225c01241358a8a0dda091c0e1085103ee1b880fa823b1124228409586560aba02cc123026a1fe404a811d0f5a0b0c3b78059167e1e3a0b3c3170a9e27ac1544151822204340bd898080b3025409a87f900b204743d6828305e2273455640a3988e25340f880e51591016602c886d012a04d419587f902a204743d6886b0e8620540df81db03b21bb405185870de21bcc59f88a1119624643c7821110de10a41a588ff09ce135c1818aa30b8e18740f88c4702cd05461958a20823b047410282f10656168455681cf05360a7c17380b30f1e01b40a181410672065c4e68bed025d04d616f8059026a21bc43685890de2232c32682270e8620544b2830105aa270209ac86d0f8e0c843a18815108221bc00b8041062504762a08aac812b0474185809502a21eb45238854812b0164436815110aa047409a809482cf0adc3f04105820a059c0ad833a826b03142c2828f0e86205442086f10de6224c14f829d037e0b740ea87c7144214fc23e82310306107c10c84d506a2138441889ff0a510256102805902a20c8442a886b038a1f8443680c510de0a742c486f111420a7c04a88170465025637988930dfa0b6437888a10e86210407688d1012a0a24085810d062e04d41ed41c5864207120a8c76f02a20b0c3d6415585da1f6a0a8c11d0ede073c42a8151053d047642a811d0ff218345638155049e1f840e7829f018a0ae43b7424f80b221b42c389790de2232c551864d11421d0c40a8c4716020c4447181e10a92054c4c18247819a032c05e8a2910260b6a0aac11d0f5a05543f081c5856e1fe20aac05910da1eb40aa876f10aa162437e82d9018a04743fc8ac70c1a0a7c0e28043021a03a407682338622162437988930de2232c45083a10b4e16a4154854f158a06b419641c580b221b43d681550b121bc4450811d0c1a07140ef8c46838b21543b780c510da162414f81bf0de6224c3d687f9158e18343a1881510820cd410b81c5078220c42a18116838b05c44364155823a05520b8c54b163e2c020aac2c30ff1047642a836510dd016608e885502aa202c02c89be82ab04740aa832106150576235850882ab047442a87f9058e1dbc3fc82c502e1054605980cb0f1e262c556411d8b0621bc023880b0b06011c3fc832b023a048e63287c6823b0bc413b883b13321bb42a0801081eb098c06683448117160c16287fd008e21e2029c1e9055a22240a8897318ce090404580528007000c11940e180060d82069c00301e9033e00185f6813b000c1a3409980062482043c0030749020e001831a80ff000c0ae407d80060a3203bc003010d01d6127820080b70bb463f404185ca0104136811c80830b942c486fd0536071444b829d158210dc17e8261064d00f63e8877d15061f92018c4ab156a1302006c003064200343758017074a000425a845d0656120200ac6d5001b2a2437789c1000602cc05f83cd0e01002e28c83f900b5000e1d38123048e00340058003006200f436680e1002a1bb404186d500ea0b1c59386ea807b0384020803d08961102018c00b00060034018827f0dd500c6006800b000601dc03f807d11e2291c355401581c20034001800b002a116c23481550dd500560068003001609a40918247054a038403f807d00ee0104006800300161aac1d382c70dd600c400a8099013a1b340678a4711e10276006800300160e9c02080e10062005404c869f058e1bac35582470136034c0aa4031801a002c00180e1074e0b1c37586ab013a00c403f807d00ee0d8c52388f1130602cc05f842309221b1204ec0e1074e16f41638003001a002c355803100821ad418f83ab09760272070c0e10ea10fae2758620804f0fac013437f86fe009a069c0d3004d07e60fc80268a13273c0134507992a009a221c443004d141648880268a07252401345018a0a009a1c7c38f004d094e275825289ff28ec01344fd942e009a27dca73004d13e65c8802689772dbc013448f960e009a232ca33004d1146493802683ff07fc013444f89f6009a0fbc1f7004d07f60fe802686e30dc4013443b8aba009a21ac4eb0a390f8e2868026878b144401343c18a26009a1dec4eb0a3d0eae2878026872f142c01343778a0e009a1bac501004d0cbe27f8026864b140c013417989fa009a0a3c4eb06ed031e2758560807f13ac1ba403b8a12009a018c03b0e6600fc0708751048e1cdc018800d0006))) (q (ReplayFast.packedGroup 6 0x68647688ad106901060b0885903420cac0fb82e900821dcc1bec25102f901060fb881d0e9601020fbc1f70ee61f2c549879305ea29340b0885903420cac40e874b0b422b44180826181b6162a0fbc1a102c22164128816110b206841958b93138106862c4881d0e96101c43c41998342066403b4161951210340008160804b0b7c01241eb83ee05620adc4b300b103be07781eb0ead0436130815a804703b41ff899b018a27c414f810d0216008c34d837d01120fda183c251065622ea077c0ef0ef2041c16185890dfa225c37888cb0c9a1c5c4a9877f060e2f24122814b11c503be2c486f111962c042c486f1114a1a4445086f301de07a444485a3082215fc276843281df08142c486f31232224c37886910e2e1e044a98707115e0b745e483a50f160ffc16681b9097e1c6407780f1071503be21b80ee897f14942f8443786a21ba45e688f8874b260c0598251074910be048818f09810f2633384368123024426040f3894e0f240794411855a10bc2f84091812212fa1bac54506e90f2625383c8841b094421241e5856e1de20c9c10b032604320e6c1cd01860a7a0e8c1e5041a0994279404583a201121cec28d033a0abc1854327802a0cb211ec89312322cc20d7c39d07720e6a07fc3111452172c57f82d30c2211e4173812a816303fc058885c81b70b7c37886fd0c9a225c1698327065225944e08ba3047a06bc208801f0b9502c642c82df0e76203418080db016103fe39d880d0a2203fc42e45118b12101c42e402585f6009207fc3210a1203fa22dca871295114e1b9817884b3096411a40ff808e000439d880d059e168407f878b05ea01043e140ff808e0c0407f80008777122c22d86a085ef09b4381409b858a1ea40e7829b01360b943e1409b85761f7416287a90776026c17b845310a607a4163876b01da0ab432386150b76164408d85450c86246414585770a562dca17bc2c50f5220b40e783bb05761f7416287a9058e1dac42e831105ed026e1dd82bb0fba0b143d482c70ed61444416803f01362eac50688528a23158c5fe43bb807616ec28887c3051614fc510857d07761c0a288c2c512f21ea2287c32503be14364748c6685ef0bdc44443a78a320e9a285c6d30aad142613683d489e721e4275c0150525016e05f805a89a326c451f881a899b081c0ed85928997172c21141938112064a0c1c5ed0ead01fe03f8182804b01fc012415180fe054207ac07f01e9014e03f8052808301fc02040d180fe0342264c07f169d03be03f80ee803701fc00d44c780fe2a92191c07f0645052603f8148891301fc244408580fe021225ac07f111d01e603f8078882301fc208414b80fe052a1a2c07f0689063e03f818e880f01fc20344b180fe151a24fc07f17b1125603f8894892701fc52f449180fe2eca246c07f167911ce03f85f2815b01fc056447180fe295a0c9c07f032511be03f880888d701fc574446980fe237a233c07f0e55117603f873c88b701fc2e2445980fe1982223c07f0d0110fe03f85d6887301fc2f5443780fe19f2211c07f0ba10fee03f898087ef01fc45b43f598aa216a1edc49d0a4630621e7c27f06150cc6198857c870b027c378433383720f3a17bc8e707090b062d882f6852b0ccc185424d85820b1c3e8423795462aac1f48383071201343f642258f1625443ab407d85ba2f242d08239046e005414a824d044a003c03e43d59482004400980090019037e09880de87a70d2c5f9427b84fe09ec18940a1862e028418943d18b4209dc08143cf84da16821d3c28d0af90e96195842486ff0e741cd83b90011064615781a3061505260a48190836b01fc0da423b80fe08ea0fdc19b03f503ee22a80fa86db0cac48a40158b6a00521b2c4b508e50d8625a846e834f12d40d34347896a127a19cc4b508e10cb625a85c0863f12d41fd431b896a12c202cc4cd00b10c5e26580588627132402c430b89a201620d0c1a100b106660cc80588347068c02c42fd888e0162171c4c700b10abe2338058851b0fdc02c427f87ea016213dc48d00b109b6249805884d3124402c419d833a0162133c49500b109862df805884a3117402c424f88d20162119c5b300b108462de8058840f116c02c419f833e01620edc5af00b106e62db8058832b116402c409580b2116404a40158b6600520adc28f067505661b8832480ff056403f884a82b3160c0ca82070f4a06e43b381db0576081c3d28159107a112c0dc8767130602cc05f89350f0d05660dc8767040e1e940ac8829009e1f641e983d1079e03b421c86970bea0e1a0acc15903721d9c10387a502b612ec0edca47107105662c181db02b106e62c181b8840f160c162819483b7212c2de819483730b1c0cac7f1008e213a0adc07f109e212c1e980470fe20aec3ec84f303d20b143d241598b62005203fc84f163e2ac200bcb690de1005600a807f008e0a4c00a807f02b2005c0ad80470eee2f9c3cb415b802a01fc023887b002e0b8c24d86cf0b2a16645f2415985be01fa09fc0470525032613387ee80ff319403f409f86220dfa03fc017013e03243dc82f500fd03263bf8be70ebd027e17282dd179201fe00a801707aa1ffc3dc849b00b220043af84a90b4229042c7806d084a09bc06a897d0c5a09340dd807d00fe04fc057816502c6027a03fc0591002032403f815b013f) (q (ReplayFast.packedGroup 6 0xa2c01143fd938a0ff2201c667084501be3e887f7076e01bc40040d381a60b143ca43df85e2008a1d9c4d306a20d5c25841ad85e201fa069c5890de2232c3cb81ad056e1df4077878d06222954580854505861d5c2c486f111420aa40ef85010f0a0a243c585890de6224c3c0871701a50d5658c85ca835b0adc3be831101de08140d681710b121bc4450864d1196253415488e315562a8c5808c65094a152451182db036624041f341ad81de1e3418887810e2e16241d086f10dfa1bcc37d88a1119603a448c8673129a0aa44718b0101ca077c2a285490a021e140d6835106aa0d3c20543a58cce131a1bec0b3018a0a5c42e849b174223fa0aac0bf02a90ca645289ca862f0f5414942e185c21312183c4a50b490b8623a84c2855f11fc20b4299882e100c20084b4843f092c10f428985fa1052028cbbb00a107be3bb89530ed906462a5836b0cd606444a5856d012610fc18c8a54832314bc29b8b470b49059642989530fb904ee06c849b05320674128830702ca04ec5d6417d8a6a2d820b6c1f70fcd045e0ea84e882130b8c0a1407f98ca008e01187bf076601fc08487c280ff11bc03f40d3893e045a03fc3b300461efc0be87b90eb6034c161807f0f31034e01183b305c21f0c06987bf06520b74421858b0de6224c0b6852b0b4211f44da8297140105b62c586f31232224c0f741178b161bcc44980c5022d042624d8108821b012c24a4023874a1f141be87b701a6128c3e187cf12a612dc069837d0f6e0e943e284a30f86162c37c861b0de6224c37e82d90de21a4445087cf12a605f43dc81b906520b742d0852b021a1f2c0b3816d0eb60a2418c802282db0abc0d18317061612cc1ef816b15d615c2086c0d3074a1f141be87b70f9e254c0be87b90372128c3e1828d021a06443ad410d81a60df43db858b0dfa0b6437888a106520b740be87b9051203b4501816d05f2043442644b788fa099c4e1877a89470e943e2837d0f6e034c3e78953012901560bf8485018a162437886fd0de61bec37c8a03114203a416c88930d66186c4c18303038e2a5c05b8055098a02b42e583ef02ce108a1d2c3a508921f0c22a875b08df0df43db80d30f761c7c3e7831109450e961d2846e894703142c486f11142193446585a901fe169a237c0d306fa1edc1498443862210461bd89ca87671dec1738328874b1f3c0be87b9076610441d280d306fa1edc1c2c3850b110e961d283c10823034c1be81710f6d0e96069837d0f6e1e6459285850de2228446588e3129a1284071844281d305dc18c80e887170dc446e416d82fa1ee40b6819f021603043bd432986521f3a1a9c563120614642bb432981a6162c14d86f111421934465829d06fa1edc3dd871f0149055e2e383a4829f0bf421240e981d2053c25581568317260c5e88bbc82fb034c32f837d0f6e0bec1a98c810ef60e2c24d82df0652062c0be875a86a70d4c0b087c302121042229c09505d501fe069837d0f6e161c37e84530eb6073402786310de222843dd871f002a1f2c3e78c6703c201fa229c0d30b0e1bcc3dd871f05c21f0c11d81b8882706e42d042e1893605f2106c56b048612520d6c24912b629641c48383009613c43f6410981a605f43ad837d0f6e162c37d86730de6246437888cb0c9a22843dd871f0f9e0c44623894d1602238c14482490f8a105417e80ff01660424214834b0712256c52c40ff988e09244a680e50606205c4c1829f035a03fc2a880a282fb1f3c069820d08261f141be87b712a6094422981b90f7205f421280d905c1114e128810305ba05f2081c5a102061082106c4130f8a0df43db80d30ac6083416e87cf12a608cc251420d88261f14069837d0f6e0a7405987cf12a60832209c44d126e16e4312877a803f006400f820e880f104c33d43b98ada101c2b5417382e6106a1d2c46b08dd0df61d2837d05721d6c06282b707710ece2da87ca874b0df415b87c3109a0e92174c44905d10ebe1d983af071111460ca82fd086f148422944338ada15ac1208407812612521d2ca25092e0df42f6829b053e1dec16e80b3074a1cbc2148c19005212da1bec7b906fa0e2e1c587c286fb10cc3dc80d30f761c7c203875b0f720b7c195837c88671ee406987bb0e3e098418087ce882302543df44078b12101c3e743a581c20e921e8c4a1094e0cac0ca8233051a0c4a1d2c429092e28920f5c3c103d50e2e01587ce84b7129412d8c37012200c40c7435384da2892174c37108a205a421e4295903619dc0e68631009e134414f820f04ea02d4248416982d20c6a0e9c1e90559034e17483210f9a2a443e682c507161dec17983a503a60a5406987c5164e0a4a069c799054a074c3e683a5020e0d4c52387c308960f5c24d80d307a210821a9c1d30f9a11941a987cb164a0a4a1c5c3a5017e0e2c1dcc9830f310e2e16287cc852b1f3414a82070f860e2c3cc8a4707490a5614a838b0f320e9452387c30656173424042958f9a0ba4108838b0f320e94512826d0666291c3e1820708420ee414a43a58eb60ba416387cc83a7074c3e7438b8f9a0b14174c7cf008e1ee214cc19d04a209a418b4245802a133a055c02d015610920fbc7b303ee0adc3ff41f7808e21ea0a5c3010de21bf432688cb112e101c2d48245029504ce37e88970de2193414c81f7026627020fbc30115c5) (ReplayFast.packedGroup 6 0x82c296853314aa0634234406b8b0601ac163809a81532f7c0e6804f03c215ec33580a90c122bf414a849106de03b408740a9839a2f7c0f0857b0cd60fa402785dd0bea1af44e9897707122a6413a836f069e124424680ea80d7160c3cb80470efe0aec3be806b00761e4c0548b250ef101ae3ab80a90ef201ac523878a80d7160c3cb80470efe1d5c054877900761e4c206813f0f0a074c0be806b028d074e0548779065625e40a3c38f05661e2209fc5830f2e011c1ff877e81530b142c1809b8efe011c3cb403b8b06158c01d83b7008e16b4149403b807612cc632849b075d00ee01d809b027e278c09a403b896604fc15d85bb07ae026c16287570efa1c1c13c80a9044e1e141b9803b009e143a054c4b3013616ec28a845f0976134c0f481d3028e02a21ebcb7507ad12ce26d85630966291c04d4363948e1d5a13dc03d05e61df204dc2c504f6026c09f8759167e0f34182cc65075d09ee162813f0eb203142b1829f053a075416e82e7060900b6210802d06c609fc13d8b5d0615136e09a813f8b5a0b1c2b1813f076d136603f87b0827f160c09f44b78b621fba23dc3590765113654c84e9121a139c299808509ae0a62223c9a5167226a2221c3670cda25da1f5c8470525089e3c283eb0ead060e15980108047060c0114103844e040a18ac3150045096612c802280fb01f4011406980d2008a21ac9cd0045000e001802284ef09dc0114145828a008a208c8cd00450f4e41d8022875f288401143a5931a008a1c7c99900450d56489802280cb0194011422d845a008a140c281004509f613e802285eb0bd401142838506008a177c8a9004508d611a802280db01b401142b38a82008a118c231004508e611c8022850f14fc01141d983b2008a10ac287004503fe1778022811711341bd407f874a01fc3c9808b017e0b0c3b9408b80fe176c3c9407f874a0e3c3b9807f10b203140458877056e1f9440e874b0b122bcc37888a10c9a232c43c8b0101fe238a03fc3a5056e1f94190808b10ee0bcc03f82b3044e0a0c1888355096e162443186f11142232c4a68c470b522c0407181df094215141bd844515ba112401f89cd042a0cba1aaca4d06a90e96045804110ed0e3e04588770586010602087fc86f30b9c4a8435598322b72125c6c31439023624284a701190926124824b0551007e37888a112ea1bf431881e9003e260a17dc0fb06e201741e081eb12d60262053c7d1057a1e72018c401094a005c2c2854f0de21bcc37d88cb08f6224c3598031152e0abc04884230042029c1aa42f18a9606ea145c1cf0bd909e63ab80ed0f19095e200897f0c02111a11bc2fb128507be0cc83ce803f073c00f80528377272c452811a8323134c2a586f10df22294465861b172a2214183836b032219ac333863f098e15ac2b683ef04f106c61f484ed07d2312c13a83af0ae1069e1d2836e826b01fc20b875d0eee0c4441384d105e215040c18773026a1d6414181a713321dd40f781b10eae25f403681bf046a09640dd841102e20a7c1c7858706ee02cc3b283650df60d9c21483e907a506c63ba84170eba1ddc11387130ec2161c37880a585ce0a74450864d119602942f641a7904e150417884d10b2e06c41e38a09115201ec0408257034e0cea0c1c54105e216d41458315144104d609a81830ec904d626887770ac6209c2a084170eba04d43b681ef18021dd4387870d133219d430a8c7100c61dac1d58b8106ce13ea09ac777082e1d7409a877509b22c94232413586222c942c583710de222844658c470b4e077c09a4183882e1d7411b81cf030508de2688777104e15043b681ef18021dd438789990d6627f20c1c777104e150420b875d046e110c3ba84d91832060a11bc777104e150420b875d046e0de43ba8b2507090de62688777104e105c3ae84d9089630643b58757164a027c34389bc846f10ac1bc84d10ac6081421a85211332112c23e876b14020d443378709046d13662d884e0882f08243ba82bb09c1082626d875f056e281c10443db87d22de2187c0cd16050826104876b061e1dcc26885850de6246454c889309b61c4c2f6829f059a02f44fc8085082e0d5c3bb86f31126105c37d86b30de2232c12d8466861f082426d875f09b2281c18785cf0ebe16d41ed44f18b6a1614379891912c614ac1edc5a10ed60a7c06581b10ead082626c8209140e17b414f87570166126c091420980fe136c3af84d9061e281c2f6829f0eae02cc10488270b2a0f6a276c7ed087e2dec22344d989b60adc3af44d189a206e4270447388e61d7a268c4d109b213863af84db88e61dda26cc1ad0b42209c2a0807e89a309b441344bf872e13f2239c0470e261d840a585848213042449a414b82660b7c0a5441d8a7a0f52121c571048615aa00bc0170b090f964528aef0a960fa41f783e5094e12ac23984d90cfe2d1c20e43af86de1fb4332804d075e116225bcabb12a606e2259c09b10b10ffe2d884ba84d7129c1ff8a668397004c0048011069102a628680a90c8505f60e5826b07d205f2046c8d5122d006e06284a707fe23040768a1500360c64301869515962a5c0c4870b011912c613682670f11128e299852d0b1a1bec33986fd0c621bc446583e9009e0e2427089b10ace31042d242d386220b4a237c2fd1415078e26d81e3179d05a60b48440882b)))) (q (q (ReplayFast.packedGroup 6 0x17428c837106fe01ca0a3c40d0056029a08bc067081a00ac3fe8267073a1fbc2c583510de6246408b852b0b420b74459411b86a2103401587270fd607542c286f10de6232c449891904c609c408b890d09ce14c429c80cd01ea135c14c84750b96005c080cc370a1502be00a897909b1009e0018583008e00ec01382c70ff9009e057840d0006160c02382c1058e009a079c2b3153d009e079815d000602bc0808583008e1fac39385d30fde0934013804d0f3904062c18047049e076c01382c70f3a073c63280ff884e03e637b826d148103ce079800301fe099c03382e7058e160c02380f881ff000c079858318ca076c02382c70dee0b7407cc2c9083103ce00180af0a96160c02380f30e1a1854163824d0592046c3ce40f38b06011c07982c70e4d03ce2a585a70b4a12ac1838583008e03cc296853306222a8c07c81cf01fe1adc35d88a5155e1b7c5ca832316e22d1a07fc4ab0a96134c2738271067e2d1c1918a2d0d7d03e616380a681e7152c2d284ab0b4e2cdc07c8b7301e503e626986b70d76229436f8b95043e2e744a5836b07de100a079c54b09a626ec4b183dd09c6075c0e380f30db610ca079c4d3114a0ecc33d40d9984212d2026c23b0cde0d441f48389009a0e0c38486af0c8603642a7854901d610fc3f68493109103ae0a98ab5171d036611d866f06a20fa41c487090dba190c0e7888716e20c1c296853304160c8c18c82a88187067403340af858e02bc0618463115e260c05989351791033e18888cb06f60e8a061c0030b06011c16387f4815f000c2c18047058e0b243ce409981b2019a001c6cf000621ec2c78292811703fc033402582de043c0a88bbb07ed000e0458003104a1d4c14980250c19022e061829f03aa02bc3bb808b0b06033c1908098819f030c14e829f037e0b7406787b501d62002077c1891776261a076c18917760442061cc65015e1ddc06181bf017e019c06787b50b060bd4149832701d70a0c21a8c1e818702bc3bb80c510ba02fc03380b5018602cc2c486f3123220943a9829b093603ac21486650696171c26b84e681d702bc3bb858309d6162405f806710f203141be885d093602cc37d86730d9e048c2148339106e0d2c21583da819f02bc3bb800309d6162437c861b0de6246437e863105b21bc44508879104a1d4c0e680d301d6172c4c180bf00ce073c14d837d03a22a6440b80ce81d702d4072869b053d034e0e081e1053e2be415640af815e26ca067c6d30846156c4f940af98ca02bc3da88af015e1ed44ec880105ce019c24d81fb00da307a057c003104a1d4c01282c3100102a622a807281172cfc03340038fd2000c04583eb03ed022e00187b50fd20adc045858301330c9c149408b80061ed43f4808b057a1dda045c08b0536000c3da87e9056e2fc2045c0030f6a1fa459f8067056e2004544885d052618341ec81d505ea0cac0df8c1f00da10d40a1814104fa033a034c26900cd019605f80668007276414580670fd2290c43d89b310020a4c63282b90bbe0cdc179849b00d21ddc1028143027a01940e7808305360a7c1be80af09f20ad435a81dd03fe0404001406b833e019e632806700d61e5a033c0eb07be019c0dc836d0f120acc2d0406b81161d5c033878b01a61c1c3bc806b0f2a03e43c985890df2186c37d86730dfa18c416c86f10f021c5c04d80990f1a0ba43c2852115ae206c1f484a303be0d9c1ba856a813301ac3ca85890df61acc37e863101f21e4c06987790e0e03cc04587570de6246454c86f111961e0438b84a7186e2f7c48c8aab0606108c2e581c3163214cc2028468811703ac04582b90ef9022e04580670f161d5c03587950b121bf40698779130602cc07c87930de62464383863101da1e0438b879701de1e3404c82e90f0a02a456b408b8f2e01ac3ca85890de2019c3c580ef0622022c3c640d381f21e4c06980ea821f09242b6823f04820aa207dc167092a15c207cc0eb035a03ac2da80670f161e241e680f881d71e5c03587950efe16243c0871702960c0406d409986da053a039c3c100ba07ac07d809880cf019c0d6814680cf05843bf810f0f261e5c0c680730efa0c44075806b0f2a1e0438b82e50b121bc4450864d188e0b4c10e88b500ce0c2410d8ac907cd01ce0b0877f021e1e4c039818d8b6a0ebc20a8287062a1e22087c1610efe034c3bc88af021e1e2419982e50565043e087877d03ca043c3cb806b0f2a161437888cb15562a8c37989190dfa18c43c08717039e00c422e818c806311fc018418d81d601ac3ca87170c3a10e420781f315520a7a087c06b0f2a1e5c07587810e2e0c44077878d021e16242ac86f10df61be445088cb0ce6186c15588e314c6047c57d80e3094206c4281878481d703ac0a3c1610efd01ce172840d044a22d403940eb828e1de415b80eb0f260c140758793031a06ee6328286831b01ac3ca80eb0f26051c0c687570efa1624379889308fa02dc37888a1102e19343bc828f09a61e0438b8797188e19ec0f684010606280c4a88c650b9206fc16e8aff043208c20c6c2c30ef1051e3cb80eb0f2601ac3ca840d05fe1df40e7897907be0ae450184f0827f0ae409a40eb81d6043e069877881d701ac3ca80eb0efa0bc43cb40ed83760a144b140eb85720d8a04dc8cb114a152c50e83e5060e079c2b7894b04ea) (q (ReplayFast.packedGroup 6 0x25c63283af00460f34009801100120b9c2c58655067a1bc459f864d1196209c15c8c4506220a7416a829a81c70f8c4c440978b6a025c277882d0a7a033c0ba8022812f16d404b8703059e033c5eb8022812f00b42da803b01c6203c00980110012195419e858b0de6224c11d89bd153e05bc1f1828f036a06fc0ea828706aa08e404b831e81c7008c2da853d02ea033e0b781610b4103260b785a0801f01843ff80c90ffa1fbc15e875f03ea09bc0d58007001e02cc3f5872701be161437886fd0c9a232c16c8aa315720a741e682dd04ee0cb40a78b5101c606f410c80cf05f207e4063846f0fed033e16d8ab30b51032615e8007001e02cc06f83cd0542005413b40a186e210f2010c251013201a421240198042006447e407d81aa037436a4061833e036c1db8003019e018403e845f0896032203ec003076e033c03e879d057e1f4405087f70a962c04388870d0c96185418e894c8143033c001806100fa1e7415f87d1004e2c9c3af4061833e036c067820700fa1e74013875f09a60edc0ed832b0006152c01d859300c20afc62987ef0fa221443fb86c709420c4c05081c107f9033e0cf80db01fe1334001819f01b60edc081879d004e0afc3af87d1164e033c3fb866d0d5a112c17487ef10a20fa41b38383069608a423e86f50799033e46581030f3a0afc3e88003033e036c0678c0108961fda081c103033e036c3f788b90349040e07f819f01b6040c3af84630426164a081c3b707d2073c001819f01b61fac3938103022605f40d1814104be26c431586df035215c20d1c06d148105f602781cf017e05fc4d5899f088e1814303848712321ac454c8c41171d03fe0cf80db076e0f141d5879d0fde009c3af8103095203fa089c2dd16ee065a081c03b00b605f40d183cd040e076c08140ff878a1e740e7811303b603fa089c3ab0fde0f143ce819f01b6009c3af83b70226260c05980bf032e2f94212411388fa0f340898804839302cc4c141c185ba2f9c0db406188be018203ec28b033e036c1e681b700fa25e425441b798ca065a03ec1cf040a0edc0cf80db0b422904001858f084a10844c883c3070201f20d4c19f01b60f340e78205076e14ac29a81970b4229042c7842500da264403ec26f00f906960cf80db08be10841ae8a4083470724213419f833e009c3af419f833e291c3ce419f8b0623cc3af80c515e61034160858311e61d7c54786f71482265c0b0419d832e066e1f085a0833301b411c414182820b041f086f682830f3437b858f084a0f3437b826f0b2a08e2012c0bf004904c6098834680cf0504033413d827a019a0cbc2f500cd064e0cb806681bb0374033418d8336019a0b7c2f300cd035606a806680db01b403341678932019a0b0c49d00cd056e2d083bf00220024009809c80a7073c02940e785ae039a0a7ca8d03250536103845082970d0c12b414388020aba09dca4f01b504de01d8244822702bc16541098076133a03fc07f18a100060008bf6805700ac00040db80021fd2063c32912bd02be0578c651526019c544800105be0c8400180db04d20bd41ea806d018e279c08440db8352000a000c0010005032e0a68a22818f0acc60b40018002011c180880d0e760982058c033006e083a055c46105f501ee0a1806680df0fe41484065805a1ff202cc1ff065d00b6001823302961074037832b005a134403d85a105ba0192016c02d0156000c0a5841d046601bc19585a1012a04ec0cc89e1050100b6001814b083a08cc037832b062e09fc04a802d00760c2c02c825105fa12841f684d10162141c16840b1800600ec0a380cb06ee077c06380b08197000c01d81470a8a005a063c3010b122f843e9872301b502c63fb87d1046e229a055c2330006052c20e806f06560c5c13f802d007615f42bc83e308760b4412881ee80df08cc0a5803b0162052c001802b04660f5413f803b028e00b42b180ab0f3a0f8c03783548157052c00182330a12168416e88ae805b00b41468003029608cc1ea85090a7a168412982dd0a320254001803b046602c40158418805b000c0a582330a1200b403dcc65082100b6119803f0296000c1ea85090a7a168401d80cb016202ac13f8253077a278410a8579018e01ec040802c81570bf40a78441079e04dc08980aa805b052c119802d04a206940ad40cb8296000c1ea853d081a00ac3f780030076051c1a882330ac601bc0b080670196059c2d0847d120d059e16e899482c308cc133841080df01bc0ea8a0309a1054e1ab835908cd052e119803b029628dc407826d0666306416e806702a6068c1e78251132a216a0a9c23304da0ccc1d781d51832019c16e8b7709a1052e0a58153075e12c40a8815d8196260a0a9c1bb0466054c16e82ed096216820a9c8b50295054619582f68297052c13681bb06660b7445983ae82972a7c0dd82c309a2162c3798893029608cc14783a709de168423e84b106560bdc06089b482970b74179806580ca0a72058c85b01621fd2096c7d10fba04b43f24147808e1ffa095c7b30076136208dc4af0d4e183c22c812b022f149c57f40af808e000a037c1750006103401580af022e046c3f787fd0e4e1fac0ea810712f21e740a382a5053e01bc16688b30b1202f437886f30df6232c48c86b300e623fc4e3808506ae14c4115825b096a07b40db407388aa) (ReplayFast.packedGroup 6 0x6e415b832b15ea168414d8aaf15da005c14e402181aa02ba00ec0d501ba1b82002c4d90006006c2c1801d01b61ea400285870de2232c161802f007e0d9402a885312a6008202ac169087900be06d85b518ca0a1c001802b06a615145808021856e1f7200ec4d9000600ac00e89970f3a31942da804a803b0084001802b003600bc02a8135003a0adc13d405598ca13640018473050e005400e819c805f0b0c053402198ca000c01589030036136415285890de21bf437988a10c9a224c57a82cd00420d444de81b50286098c0df81c700be14ac0178055011604541188219026a03a42e48afe80ab0b0c017c5890de6224c4de8015036e066a012c297002d008600185890de6224c0158025022a0084003802e8043000c2c482cd054a1bc44508af50de6224c452895309a600bc09a80c51406080c54b81c7004100be15280030b121bc44508af518ca11cc0e08287002a01540cd40258006254c0158025000e01ca012c0030b121bc4452895318ca00ac48182c309a6000c0158c650fde1fdc143801500ba146422a83530a8a24cc27a836703be00bc10b401b823a000c015806118ca006c09587b30f3e1c6c3d487590b62012c0bf808d12161eac3d18465004a02aa025c0f3019e2a7a00dc00300560184162801a80770584381401b800600ac030811d10421d3c42d816d0eea00ec00384d9015a0d44062801b08fe120c06083e915562c044718b9f0972012c0888a2f0711030606287091126246424f841a8037000c00d80c507d20d4463289b516521a1c347868d0d16012c45088cb01d217d430d86b101f60e0c61e81a6815b20d4001802b00c2001c26c83c102da04743ba885b0e9e000c410801b10ca0dc418884fe8077216c0b6803b09b202b4001831101b102b6001803b09b231940158061023a1dd40b6885b0e9e208414180ad004b03040bf829f059a071c01240ad8eea31941ef80c5053e06fc0854025890a048453b841f152e02b423d86c9114a0b6432586db0049048626986870d1e1a3434588a505b2186c3588885015100ee6328003005601841ef811d05060a1c1d785b5007606fc11c83c7101d036626983510006152c1f48b7f068200e439a852d0a66092c58081ed0e12224c48c8b170286036208ec003022700ac47b410b80b6203a084c4b71069040e08187d0820b10e421185c70c3e07c4631410391420a8c14487f681eb03d400141018fba0ba43ef40bf90ca02fc4d040ab858a02ac3cd401d818205fc24285890dfa1bcc37d82d911261acc00e40f591962284471838b129900b601684d881db2cfc2394021869a171c25a86650aa20082071c0d3039a055a06fc8cb0006135426b83450816172c0808306819321dc42d85b5021102fe42d8865089205ea03bc177031212f403b40af81ba1b8a055c2bb03ed007e0e786fd0c621bc445281c5003d025e04b893b0eb102a608580e507f6172c07683ef05c2131a04ec2a9073e0aaa04bc2c3120900ee01d810907ea0a7a039c0730fdd017e44983510286246411e848300bd021e1a883e9028623f41c1804b06de1fb433384c70485020e16683090536071c0c284b5098e120c1ab823c80a30d440da8263028623f40e381850b86131c2f1805080ef08342b8407380e61fda03ac28300df01ac045833a80c301843ff405f86a230c407a84e280b70acc0cc405789620322021c16700da01ea014c14f156a25ea011c00d000500861b58932802f232c326831105a90036015804700420c840068041134e00540238321050e005c0cb81330b15005e00b85a0801b011c2c183210ac6161c4d3832d02660f340cb827707a616840c1800c80430c840578473008e00ac2c381330041005e24b83d4802710a4212802905c601ea005c3cd024500260e58376800f000c002c00b012e0fcc0048097000a05bc003800b07e6004c4cb87028027048c008848108c2037a005c0050b3a16d404b839706620012003c59f000b025c1cb85b5000e002c002801300220fcc29e891d00de1684071843b077e0e6402f82b904020c92009c0070016025c1cb85b500220fcc29e80cf0afa15d400b8414800f001c04b85b5072e004c1f9853d019e008c037815b01c615d400b83950732048402f40178a8a005c04b8397005a00ec1b3837100b5002e00b80970b6a0e5c016803b0016010c02b800907e614f4067857d0aea10542a2832506ce016e02d807502ca09ac1c287de80eb216c43287e7094e2e04188855480b70ae40aa841680af015c1f9800880af0e5c01685b50076002429e835f01c615f42ba8075089e0ae41b083948087025c2da803b072e00b41b8800907e614f4067835f0aea0e64071857d0876010c02b841502b2080403b81f700b6105a03bc209017e05fc2ec85888017005c04b85b5072e00ec1a4809d0dc6021c05584bf02b210ec041820100160a3c0548077020a11140b5815f0675020e21d8397005a16d415c8507037601bc2d0808300be01dc0988399032615cc19d40ab802e025c1cb802d00762b9c4a98a7d0572141c1b0839507360fe402f40178b6a025c00b83cd092e04241cb802d039600440048013064a05e412e8103188a08044a9828f0d9a0474055810482070ae407fcb3f0269005e08483970b42038429e8421039605e4224854515ce0f4400b409781fe025c0d6813681ff))) (q (ReplayFast.packedGroup 6 0xa4007840d005a0014523813e8053003c206802d000a0574007840d005a0014001802b04f6291c00d800f081a00b4002800312a6161437888cb0c9a22841868b010622253422b811f0196045c014402d803616143798893005a10340838115009a00fc01680030036003c2c286f90c361bec33986f311261bc44528691006200d401c80710e3602e44958b950a0a021c398404d8006006c2c286f11142013401b8030809b006c025c585155e1bc2018c02d001e006c00185850de6224c062820300621be430d89190dfa0b6437888cb00ae03bc501841b09be2a8c5558b1701a1011e30e8439009209d41f84037806a00dc1588722805b00b41528003081a00ac01f8047014e11ca023c02d0036082415c802c807f006c2c286f312321bf431881cf023202c4025402d8006006c00785850df2186c37d86730de6224c37888a10ac61034015802d15ea00fc3f5879d08e604b44a982cd0fee01443f7819100ba0f0422a8371035e0f5201fc01b0b0a1bc4450802d15ea2abc023804d007e01543ae404d8036161437888a115ea2abc025c29f008f003c00d800300621614379891911261bc405e80cd008e2a644fc8153089900fe0eb800f003616143798893152e080c56186f90c361bc4465803f04c6137c1a64047852e02f4001801b001e161437989190de200c40c28083098e13542038b10805b000c00d800f0b0a1bcc48c88930de222840e7830f15ea046454c8031005a11341ab829f155212d2016c0bd053d009652680cf15b9006e007840d0036291c0128003081a00ac03082c702690096007840d0036291c007840d003605742068775000600ac0308c6b00061034015806118ca009443b8c61075d0096001840d001e006c0e7874f1042011c0168b25004a24644c180bd059a0212012c0030e120094471402d801e103400d88210e9e00b4023c00f000608ec02686c100c500b6166800f081a006c0e7874f104200b44498919053e256422689f906ae000c206802b001e15642f88345094a175447181270e1e1acc217402d859a003c206801b0e9e000c01586430c521abc3848053004a13040488ab50ab2063a012c8350eea003c00184a1094e21940d080a0801f3194001800f00560094030802d10b608440a8813a805b00b40138c650006003c015802500c2012c023402f8a4210dc1b9802e80970a2c012802d0006003c089402d89a231940128003001e00ac030802d00be08441628a470095017e63280250006003c0158061005a011e04581b909620e92016c37909a10096023800f004a036c63281b9096204ea014cc650006311c580822115fd0096023802d018600a40128003001e00ac2588c65032e073c14f80b3034601ea016c0290006009452384728053011c01281cf00d6319404581b90962104c159829f016601ec09e822d002204bc0b1806e804b00b4001800f00561e7401287d100520af42684029805a000c007802b004a00a403240578b0e1bcc449849e8053000c007802b005a03142c386f31126011c3f589190dfa0b6437888cb0e4e2a8c55c82cd1406127c01481c70836258458940258006003c015802d00ca161c37888a10e4e1fac02b894d00be000c007802b005a019437888cb06222bec53188e315461bcc449864d0e4e1fac0238c65004a08f41ab814b1632091c55b40258006003c015802d00ca1bc4465831115f6238c379891911261c9c3f5804718ca11d4244835701e2009420d405f8a5a14cc00185870de2232c32688a10de631944a683111546238c531814b163219ec12384dd053d015e0018587001e00ac01682cd0de6246444987270fd6031424f841b00d20d5c07e805e805b00b40238c6500ae06e402540578586015c26840699232224c06281731405015e00185870de6246444986fd05b21bc4465864d1142011c007802b18ca2abc55181b900ae01d429582f907422bec2d48073047a0d5c1ac8069018a280c6218ab9027200a2034cc4712aa028c0d9806880e7011c23a848906ae031420d406991c601a423c8afe80d30a8c40b894d11c62c04072811a808f0a2c023800f132e1ea41618beb0bb5017e2c386f3112602dc37c861b0de2232c01f8a0280ab0b0c3cd4047801e265c06d403f838e000c0c285c7096a131c2a48afb152a15ac049846a802f319400184d30a9622141dc400f8006005c0078012806700cc01b8c66801f003c2c18017040a000c00680650ac600fc00781cf0656198a01fc2fd032a1fdc3f78521018e065417e8373001e08140a6802f94da0c9200ec7e715da0e3a00bc00f039e005c035829f0166007200bc28b001f000c0078017001a1e7200bc00f18ca0f7c0dc832b01e61682009c04700c1003e04a802d001e004c0138003028e0944006832b057a000c2c386f111961bec33988a10fde1c9c3f587d106220a244a688e30fee298c21684ad086219ec331818709be0e0a009c2c3001f000c0068c65001e01841ef81b9058a0cac1d2400f802e0cac00184d10b0a1bc46328b3f0206065c07c801318ca000c007807c803b31940cb803e802f00b400184d10b0a1bc400b82dd1196228459f806b056e2abc01f8aa3005e007201fc06908a601ea00ec30315ea01a4632800301660a7c0e380a3003a06e413b402f800622940b8846f172a1f5c1b487de802f22840018c6507be) (q (ReplayFast.packedGroup 6 0x65c1e6800d064e1bda000c01518ca000440680051042022c1e685b1071e09dc1e982b300220cf2002c04b0003003c001800b00120014000801f079a0aec3a781f7039e001c00b896318b61adc1328275114a232c0f18aab06062f7c265401789a6000c00780191556005a00cc70912322f4c14f40178a5a14cc001854b001e2a8c54d8307188219fc516856f009230cc3734007800a319400482bb028a00240028c65057607dc102801f0ac600041e6880f00da001c017812301c2008421083cb03fa0e4c1c68324800f319400280090576022c00083cd101e01b40fb8205074a007c2b1800f05d2005a002c00b002a003c6328003000a1cec00d85850de21bf437c82d90c36001c04d885900760eba003c0030016003c00d85850df2186c37989190dfa18c437888cb002a001439d8009054a001c42c80190386035c5558aa30992108c0228bdf0b95006600a8005000e2164004801b00161cec1528018803700240028015056e1ea2002c00b001e000c63283cd075e161437886fd0df20b64318861b000a00cc00d809b00fe23fc5e8829e80370f34002801b0b0a1bcc48c818a8037319400483cd075e002c2c286fd0c62001401982a50036006629685330006003c2c286f111962a8c55586fb0d661bf431886f3008e116461e84770031006e00785850de6246437880150e9601fc56e8bdf07520c0c14f80df17a50016001800b001e31942c286f90c361bec35986f1119622941908015000a2a8c555801b09a6152c499863d09ee0c1c1dc85330a5a2d1c33f83bb0312269200dc003001e31942c286f11196160c004801b08562cdc2a2801d056e03ca00ec00918ca0f341d782b7153e10dc036835d02460f2c21080dd01aa0e4c24786aa803731942c1801b01e60adc004401b80120adc632808b079a16841d78009153e1eac0368255002f148419a825900b20bba004cc65002e00041e6801d0006005c00f801b18ca00041e6800b164a009429582b300121adc0c540258006003c5938b250622081463283af071e21941748521106a13fc04f804f0885007e6328001079a0ebc0458015019216c4012401b98ca007c576800b002e001400f852b004e006c38d82c50e9d009e0018311001e295422d871107de192c18180788037319400b800100060c440058005001e2c9c00f82b30a560f340838321002a009c01583e9005a19b435686b70db60c0c121801b0e22192c014401b8006003c1f4856b0a9215c4121801518ca2aac08f801b092a0eec5dd83b1181500b6004800280571e8c1628834804f0ffc05f40099142232c6238b0103be1514004401f8006003c002800b18ca005c00083cd020e022c190838f0b421f9c3d9880f164e0a0c036805b10ca0bbc11a81d904aa020410c802102120c6c214806707d20d2c09288c515fe111432883670ce1005e0058015001e000c00b85850de21bf437986fb1142232c16c863112321acc00f873b0fba2f7c0e7898301a6038c1c88c350176103c35280f1054e047c245401f802e16143798919079a062c63283cd075e000c005800f002e161437888cb1142005400f85330a5a00dc25181c917be048c18187d70816238a00fc003001e005c2c286f111962284632808b064200f456e88e308ae2c0418683a9094a03da00bc00b001e000c1908015000a161437886fd0de61be445088a51232186c00f873b0fba03a41818027002e043c014cc470302028a013c00b002a000c007858506061cec37888cb114214cc29688e3129a0394205401f8006002c00780050b0a1be430d86f1119622843798c6506420f3400f8af5004e2a8c55583030772152c2a48029038e028c0158189087212542e384710252102425285d48057003c2c286fb0d661bc434889a5005900a62c286f312320a7c5e884e8804f000c005800f0b0a1bc44508af50df61acc4658aa3155614cc2968c3d04e611a200fc0030016003c00285850df2186c37d86b30ce61bc4465869111420c84632801f15ea01dc5518aab06060ee42a585490056071c014802d07d22e3c1708571094e009a016c00f000600543eb8101094e0eb424680e68057000c007858506061bec35986f312321bc400a829f01e2139427480b50816135c5c7835a8053075c0e38003001e161437c861b0df61acc37e82d90de2228463280e9021e02a408283b9016a0fbc2e384c30c3a168c30b4027821a009a00fc0030016003c00285850df61acc37888cb114200541da852d0776129423b8307186e1594170818902ee2bd421183030cf6135c26e822e800b003c632800509b20f341d7401b801e319426282430ae2062424a82230e6100665ef88cb002a003c0018aab163219ec18185c7008e037a005c13f026a006400d800f0006005400587dd0b0e007c0b88004803304fc00c813500170f34632808b031a026403d82eb0132002a00cc0150ed6006416187a8804f003c1f4838711fa0dbc1a783c8803300543ee800f0006006c2c286f90c361bec35986730de6246437e8631000e2164378846d119622844a988530e76073c4578983153203d441683e901d600640d8809d05c20524047808913a5006e09a800118ca022c0c68099004e010c4074001802a319442d8001007604ea00ac00f081a00b4002815d18ca000c206802b0052065c00d802d00820a1c00a819a8053) (ReplayFast.packedGroup 2 0xc14580008007000c0028013012e2cfc00040058046012c0048005000e0a94000828b014d002600282b9000f002439380070fa10026000828b000a01542c386f111422bd4003c0030b0e1bc40008c6501490016000800301da03fc000c0030002004c2c180150002036c0078c650006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294154 : (runProg 6 (evenMask 217) (s2294154,get4 s2294154 0) p2294154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h29 h44 h50 h52 h58 h59 h64 h90 h92 h125 h126 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have good : Claims4 f s2294154 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4078 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u57 Z2070 57),Z3430⟩,⟨(R u71 Z330 71),Z1212,Z2333,Z3670⟩,⟨Z531,(R u29 Z1557 29),(R Z2643 u113 113),Z3868⟩,⟨Z772,Z1831,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3966⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4097,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1046 u5 5),(R (R Z2164 u105 105) u122 122),Z3503⟩,⟨(R u71 Z369 71),(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),Z2382,Z3742⟩,⟨(R u92 Z592 92),Z1606,(R Z2699 u114 114),Z3902⟩,⟨Z802,(R u37 (R Z1888 u5 5) 37),(R u126 (R Z3210 u122 122) 126),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4118,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1137 7),(R (R Z2220 u105 105) u123 123),Z3572⟩,⟨Z453,(R u92 Z1430 92),(R (R Z2458 u44 44) u64 64),Z3786⟩,⟨Z703,(R u37 (R u1 Z1672 1) 37),(R u126 Z2799 126),Z3924⟩,⟨(R u26 Z866 26),(R u101 Z1937 101),(R Z3315 u127 127),Z4007⟩⟩,⟨⟨⟨Z190,Z4142,Z190,Z190⟩,Z1184,Z2264,Z3620⟩,⟨(R Z490 u90 90),(R u29 Z1502 29),(R u50 Z2560 50),Z3829⟩,⟨(R u71 Z742 71),Z1753,(R (R Z2858 u117 117) u127 127),Z3946⟩,⟨Z919,Z2022,Z3341,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,Z973,(R u57 Z2083 57),Z3436⟩,⟨(R u7 Z339 7),Z1222,(R Z2353 u62 62),Z3708⟩,⟨Z548,Z1562,Z2678,Z3882⟩,⟨Z776,(R (R Z1844 u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1077,(R (R Z2168 u105 105) u122 122),Z3509⟩,⟨(R u1 Z398 1),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2389,Z3755⟩,⟨(R u29 Z618 29),(R (R Z1629 u28 28) u64 64),(R Z2722 u61 61),Z3910⟩,⟨Z809,Z1905,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3990⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R u7 Z1148 7),Z2251,Z3578⟩,⟨Z458,(R u92 Z1440 92),Z2482,Z3792⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),Z2808,Z3930⟩,⟨(R u26 Z875 26),(R u101 Z1941 101),Z3321,Z4012⟩⟩,⟨⟨⟨Z290,Z4148,Z290,Z290⟩,Z1193,Z2268,Z3647⟩,⟨Z499,(R u26 Z1511 26),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3833⟩,⟨(R u71 Z749 71),Z1773,Z2869,Z3950⟩,⟨Z926,Z2028,Z3382,(R Z4049 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z995 u28 28) u52 52),Z2124,Z3445⟩,⟨(R u7 Z343 7),Z1228,Z2368,Z3716⟩,⟨(R (R Z572 u28 28) u44 44),(R u29 Z1566 29),Z2682,Z3886⟩,⟨Z780,Z1858,(R u92 Z3098 92),Z3975⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,Z1124,Z2188,Z3515⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1367 u25 25) u59 59),(R (R Z2432 u109 109) u127 127),Z3760⟩,⟨Z652,(R u92 Z1643 92),(R u50 Z2760 50),Z3915⟩,⟨(R u1 Z821 1),(R u37 Z1910 37),(R u126 Z3303 126),Z3995⟩⟩,⟨⟨⟨Z162,(R Z4131 u127 127),Z162,Z162⟩,(R u71 Z1163 71),Z2256,Z3593⟩,⟨Z467,(R u92 (R Z1446 u90 90) 92),Z2487,Z3820⟩,⟨(R u7 Z722 7),(R u50 Z1726 50),Z2817,Z3934⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1971 7) 37),Z3325,Z4035⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4158,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1199,Z2274,Z3654⟩,⟨Z512,(R u126 Z1541 126),Z2613,Z3858⟩,⟨Z761,Z1799,(R (R Z2885 u52 52) u64 64),Z3955⟩,⟨Z940,Z2034,Z3388,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,(R (R Z2140 u44 44) u58 58),Z3472⟩,⟨(R u71 Z365 71),(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u154 154),Z2373,Z3722⟩,⟨Z579,Z1572,Z2692,Z3898⟩,⟨Z791,Z1867,(R u126 (R u125 Z3188 125) 126),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,(R (R Z2195 u44 44) u59 59),Z3545⟩,⟨(R u26 Z446 26),(R u92 Z1426 92),Z2439,Z3776⟩,⟨Z699,Z1652,(R u50 Z2772 50),Z3920⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),Z3307,Z4002⟩⟩,⟨⟨⟨Z185,Z4136,Z185,Z185⟩,(R u71 Z1171 71),Z2260,Z3615⟩,⟨Z479,(R (R u29 (R Z1472 u25 25) 29) u61 61),(R u57 Z2499 57),Z3825⟩,⟨(R u71 Z733 71),(R u50 Z1732 50),Z2830,Z3940⟩,⟨Z891,(R u101 (R u71 Z1997 71) 101),Z3331,Z4039⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4164 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1203,(R u37 Z2291 37),Z3661⟩,⟨Z522,Z1553,(R (R Z2619 u52 52) u59 59),Z3862⟩,⟨Z768,Z1818,Z2909,Z3960⟩,⟨Z952,Z2056,Z3424,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u57 Z2074 57),Z3432⟩,⟨(R u71 Z331 71),Z1219,Z2340,Z3696⟩,⟨Z535,Z1558,(R (R Z2644 u113 113) u123 123),Z3875⟩,⟨Z773,(R (R Z1839 u44 44) u52 52),Z3052,Z3967⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1050,(R Z2165 u105 105),Z3505⟩,⟨Z387,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2383,Z3746⟩,⟨Z594,Z1609,(R u37 Z2703 37),Z3905⟩,⟨Z803,(R u101 Z1889 101),Z3231,Z3987⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,(R u7 Z1139 7),(R Z2221 u123 123),Z3574⟩,⟨(R u26 Z454 26),(R u92 Z1437 92),(R (R Z2460 u44 44) u64 64),Z3787⟩,⟨Z704,(R u37 (R u1 Z1677 1) 37),(R (R Z2802 u114 114) u117 117),Z3925⟩,⟨(R u50 Z868 50),(R u101 Z1938 101),Z3317,Z4008⟩⟩,⟨⟨⟨Z247,Z4143,Z247,Z247⟩,Z1187,Z2265,Z3632⟩,⟨Z493,(R u29 Z1503 29),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3830⟩,⟨(R u71 Z745 71),(R Z1761 u114 114),Z2859,Z3947⟩,⟨Z921,Z2023,Z3351,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,Z976,Z2086,Z3437⟩,⟨(R u7 Z340 7),Z1223,(R Z2354 u62 62),Z3710⟩,⟨(R (R Z569 u28 28) u44 44),Z1563,Z2679,Z3883⟩,⟨Z777,Z1848,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4104,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1085,Z2170,Z3510⟩,⟨(R u65 Z415 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2392,Z3756⟩,⟨(R Z621 u5 5),(R (R Z1631 u28 28) u64 64),Z2753,Z3912⟩,⟨Z811,(R u37 Z1906 37),(R (R Z3235 u61 61) u64 64),Z3991⟩⟩,⟨⟨⟨Z159,Z4126,Z159,Z159⟩,(R u7 Z1149 7),Z2252,Z3579⟩,⟨(R u26 Z459 26),(R u92 (R Z1441 u90 90) 92),Z2484,Z3801⟩,⟨(R u7 Z714 7),Z1712,Z2811,Z3931⟩,⟨(R u50 Z877 50),Z1957,Z3322,Z4013⟩⟩,⟨⟨⟨Z291,Z4149,Z291,Z291⟩,Z1195,Z2269,Z3651⟩,⟨Z500,(R u26 Z1512 26),Z2594,Z3835⟩,⟨(R u71 Z751 71),Z1787,(R (R Z2880 u52 52) u64 64),Z3951⟩,⟨Z928,Z2029,Z3384,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4088,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z996 u28 28) u52 52),Z2126,Z3446⟩,⟨(R u7 Z344 7),Z1231,(R u126 Z2369 126),Z3718⟩,⟨Z573,(R u29 Z1568 29),Z2683,Z3895⟩,⟨Z782,Z1861,(R (R Z3099 u122 122) u123 123),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4109,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1125,(R (R Z2191 u44 44) u59 59),Z3519⟩,⟨Z440,(R u92 Z1375 92),(R (R Z2434 u109 109) u127 127),Z3762⟩,⟨Z653,(R u92 Z1644 92),(R u50 Z2765 50),Z3916⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),(R u126 Z3304 126),Z3996⟩⟩,⟨⟨⟨Z163,Z4132,Z163,Z163⟩,(R u71 Z1165 71),Z2257,Z3596⟩,⟨Z470,(R (R u29 (R Z1469 u25 25) 29) u61 61),(R u57 (R u50 Z2490 50) 57),Z3821⟩,⟨(R u7 Z723 7),Z1727,Z2821,(R Z3937 u127 127)⟩,⟨(R u26 Z881 26),(R u37 (R u7 Z1973 7) 37),Z3326,Z4036⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4159,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1200,Z2275,Z3656⟩,⟨Z514,(R u126 Z1542 126),(R (R Z2615 u52 52) u59 59),Z3859⟩,⟨Z762,Z1813,Z2895,Z3956⟩,⟨Z943,Z2049,Z3390,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1025 29),(R (R Z2141 u44 44) u58 58),Z3477⟩,⟨(R u71 Z366 71),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),(R u126 Z2374 126),Z3724⟩,⟨(R u92 Z582 92),Z1584,Z2693,Z3899⟩,⟨Z796,Z1868,(R u126 (R u125 Z3192 125) 126),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4115,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1129,Z2201,Z3547⟩,⟨Z447,(R u92 Z1427 92),Z2444,Z3778⟩,⟨Z700,Z1656,(R Z2777 u62 62),Z3921⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z3308,Z4003⟩⟩,⟨⟨⟨Z186,Z4137,Z186,Z186⟩,(R u71 Z1172 71),Z2261,Z3616⟩,⟨Z481,(R (R u29 (R Z1473 u25 25) 29) u61 61),(R u57 Z2503 57),Z3826⟩,⟨(R u71 Z736 71),Z1734,Z2832,Z3941⟩,⟨Z902,(R u101 (R u71 Z1999 71) 101),Z3333,Z4040⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4166 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1205,(R Z2299 u61 61),Z3663⟩,⟨Z523,(R u29 Z1554 29),Z2639,Z3863⟩,⟨Z769,Z1819,Z2910,Z3961⟩,⟨Z954,Z2059,Z3425,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u57 Z2076 57),Z3433⟩,⟨(R u71 Z332 71),Z1220,Z2342,Z3703⟩,⟨Z540,Z1559,(R Z2645 u123 123),Z3880⟩,⟨Z774,(R (R Z1842 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4101 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2166 u105 105) u122 122),Z3506⟩,⟨(R u1 Z389 1),Z1341,Z2385,Z3749⟩,⟨Z599,Z1614,(R u37 Z2712 37),Z3906⟩,⟨Z805,(R u101 Z1890 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3988⟩⟩,⟨⟨⟨Z155,Z4122,Z155,Z155⟩,(R u7 Z1145 7),(R (R Z2222 u105 105) u123 123),Z3575⟩,⟨(R u26 Z456 26),(R u92 Z1438 92),(R (R Z2461 u44 44) u64 64),Z3789⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1678 1) 37),Z2806,Z3926⟩,⟨(R u26 Z869 26),(R u101 Z1939 101),Z3318,Z4009⟩⟩,⟨⟨⟨Z287,Z4144,Z287,Z287⟩,Z1189,Z2266,Z3644⟩,⟨Z496,(R u29 (R u26 Z1505 26) 29),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3831⟩,⟨(R u71 Z746 71),(R Z1763 u114 114),Z2862,Z3948⟩,⟨Z922,Z2025,Z3353,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z992 u28 28) u52 52),Z2117,Z3439⟩,⟨(R u7 Z341 7),Z1224,Z2366,Z3712⟩,⟨(R (R Z570 u28 28) u44 44),(R u29 Z1564 29),Z2680,Z3884⟩,⟨Z778,Z1849,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3972⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1118,Z2183,Z3512⟩,⟨(R u65 Z418 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2394,Z3758⟩,⟨Z626,(R (R Z1632 u28 28) u64 64),(R u50 Z2754 50),Z3913⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R u126 Z3301 126),Z3992⟩⟩,⟨⟨⟨Z160,Z4127,Z160,Z160⟩,(R u71 Z1158 71),Z2253,Z3589⟩,⟨(R u26 Z460 26),(R u92 (R Z1442 u90 90) 92),Z2485,Z3803⟩,⟨(R u7 Z716 7),Z1723,Z2813,Z3932⟩,⟨(R u26 Z878 26),Z1958,Z3323,Z4014⟩⟩,⟨⟨⟨Z293,Z4150,Z293,Z293⟩,Z1196,Z2270,Z3652⟩,⟨Z503,(R u26 Z1517 26),Z2606,Z3837⟩,⟨Z758,Z1788,(R (R Z2881 u52 52) u64 64),Z3952⟩,⟨Z932,Z2030,Z3385,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4089,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1011 92),Z2135,Z3467⟩,⟨Z360,Z1233,(R u126 Z2371 126),Z3719⟩,⟨(R u92 Z575 92),(R u29 Z1569 29),Z2690,Z3896⟩,⟨Z785,Z1865,(R u126 (R u125 Z3186 125) 126),Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4111,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,(R (R Z2193 u44 44) u59 59),Z3521⟩,⟨(R u26 Z443 26),(R (R Z1393 u89 89) u123 123),Z2435,Z3763⟩,⟨Z668,(R u92 Z1650 92),(R u50 Z2766 50),Z3918⟩,⟨(R u1 Z827 1),(R u37 Z1913 37),(R u126 Z3305 126),(R Z3998 u127 127)⟩⟩,⟨⟨⟨Z164,Z4133,Z164,Z164⟩,(R u71 Z1167 71),Z2258,Z3613⟩,⟨Z473,(R (R u29 (R Z1470 u25 25) 29) u61 61),(R u57 (R u50 Z2493 50) 57),Z3823⟩,⟨(R u7 Z725 7),(R u50 Z1728 50),Z2824,(R Z3938 u127 127)⟩,⟨(R u50 (R u26 Z882 26) 50),(R u37 (R u7 Z1974 7) 37),Z3327,Z4037⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4161 u127 127),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1201,(R u37 Z2278 37),Z3658⟩,⟨Z515,(R u126 Z1546 126),(R (R Z2616 u52 52) u59 59),Z3860⟩,⟨Z764,Z1814,Z2906,Z3957⟩,⟨Z945,Z2051,Z3397,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1028 29),(R Z2142 u58 58),Z3500⟩,⟨(R u71 Z367 71),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),(R u126 Z2375 126),Z3733⟩,⟨(R u92 Z588 92),Z1585,(R Z2696 u114 114),Z3900⟩,⟨Z797,Z1869,(R u126 (R u125 Z3193 125) 126),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),(R (R Z2217 u105 105) u123 123),Z3548⟩,⟨(R u26 Z450 26),(R u92 Z1428 92),Z2450,Z3780⟩,⟨Z701,Z1659,(R u126 Z2793 126),Z3922⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1934 101),Z3309,Z4004⟩⟩,⟨⟨⟨Z187,(R Z4139 u127 127),Z187,Z187⟩,(R u71 Z1174 71),Z2262,Z3618⟩,⟨Z484,Z1500,(R u50 Z2548 50),Z3827⟩,⟨(R u71 Z739 71),Z1749,Z2839,Z3943⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 (R u71 Z2000 71) 101),Z3335,Z4041⟩⟩,⟨⟨(R u71 Z327 71),Z1209,Z2329,Z3665⟩,⟨Z525,(R u29 Z1555 29),(R (R Z2641 u113 113) u123 123),Z3864⟩,⟨Z770,Z1822,Z2911,Z3963⟩,⟨Z958,Z2060,Z3427,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,(R u57 Z2080 57),Z3434⟩,⟨(R u71 (R Z333 u69 69) 71),Z1221,Z2344,Z3707⟩,⟨Z546,Z1560,(R (R Z2646 u113 113) u123 123),Z3881⟩,⟨Z775,(R (R Z1843 u44 44) u52 52),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4102 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R (R Z2167 u105 105) u122 122),Z3508⟩,⟨(R u1 Z392 1),Z1358,Z2388,Z3752⟩,⟨(R u29 Z615 29),(R (R Z1628 u28 28) u64 64),(R u37 Z2716 37),Z3909⟩,⟨Z806,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3989⟩⟩,⟨⟨⟨Z156,Z4123,Z156,Z156⟩,(R u7 Z1146 7),Z2250,Z3577⟩,⟨(R u26 Z457 26),(R u92 Z1439 92),Z2480,Z3791⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),Z2807,Z3929⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 Z1940 101),Z3319,Z4010⟩⟩,⟨⟨⟨Z288,(R Z4146 u127 127),Z288,Z288⟩,Z1191,Z2267,Z3645⟩,⟨Z497,(R u29 (R u26 Z1506 26) 29),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3832⟩,⟨(R u71 Z748 71),Z1765,Z2863,Z3949⟩,⟨Z924,Z2026,Z3359,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z994 u28 28) u52 52),Z2122,Z3443⟩,⟨(R u7 Z342 7),Z1226,(R u126 Z2367 126),Z3715⟩,⟨(R (R Z571 u28 28) u44 44),(R u29 Z1565 29),Z2681,Z3885⟩,⟨Z779,Z1852,(R u92 Z3097 92),Z3973⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1123,Z2185,Z3514⟩,⟨(R u65 Z424 65),(R (R Z1366 u28 28) u59 59),Z2404,Z3759⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u92 Z1639 92),Z2757,Z3914⟩,⟨(R u1 Z817 1),(R u37 Z1908 37),(R u126 Z3302 126),Z3994⟩⟩,⟨⟨⟨Z161,(R Z4130 u127 127),Z161,Z161⟩,(R u71 Z1161 71),Z2255,Z3591⟩,⟨Z462,(R u92 (R Z1444 u90 90) 92),Z2486,Z3810⟩,⟨(R u7 Z720 7),(R u50 Z1724 50),Z2815,Z3933⟩,⟨(R u50 (R u26 Z879 26) 50),(R u37 (R u7 Z1962 7) 37),Z3324,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4152 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1197,Z2272,Z3653⟩,⟨Z509,Z1540,Z2610,Z3854⟩,⟨Z759,Z1791,(R (R Z2884 u52 52) u64 64),Z3953⟩,⟨Z935,Z2031,Z3386,Z4067⟩⟩⟩,⟨⟨⟨⟨Z35,Z4090,Z35,Z35⟩,Z1019,(R (R Z2138 u44 44) u58 58),Z3469⟩,⟨(R u71 Z364 71),(R u26 Z1305 26),(R u126 Z2372 126),Z3721⟩,⟨Z576,Z1571,Z2691,Z3897⟩,⟨Z787,Z1866,(R u126 (R u125 Z3187 125) 126),(R Z3979 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4113 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1127,(R (R Z2194 u44 44) u59 59),Z3524⟩,⟨Z444,(R u92 Z1425 92),Z2437,Z3775⟩,⟨Z690,(R u92 Z1651 92),Z2769,Z3919⟩,⟨(R Z833 u25 25),(R u37 Z1915 37),(R u126 Z3306 126),Z4000⟩⟩,⟨⟨⟨Z182,Z4135,Z182,Z182⟩,(R u71 Z1169 71),Z2259,Z3614⟩,⟨Z477,(R (R u29 Z1471 29) u61 61),(R u57 (R u50 Z2497 50) 57),Z3824⟩,⟨Z728,(R u50 Z1729 50),Z2829,Z3939⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 (R u71 Z1988 71) 101),Z3328,Z4038⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4162,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1202,(R u37 Z2281 37),Z3660⟩,⟨Z519,(R (R Z1547 u90 90) u93 93),(R (R Z2618 u52 52) u59 59),Z3861⟩,⟨Z765,Z1817,Z2907,(R Z3959 u127 127)⟩,⟨Z947,Z2054,Z3412,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1038 29),(R (R Z2143 u44 44) u58 58),Z3501⟩,⟨(R u71 Z368 71),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),(R Z2377 u109 109),Z3735⟩,⟨(R u92 Z591 92),(R (R Z1603 u93 93) u127 127),(R Z2697 u114 114),Z3901⟩,⟨Z800,(R u37 Z1885 37),(R u126 (R u125 Z3194 125) 126),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4117,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),(R (R Z2219 u105 105) u123 123),Z3551⟩,⟨(R u26 Z452 26),(R u92 Z1429 92),(R (R Z2456 u44 44) u64 64),Z3784⟩,⟨Z702,(R u37 (R u1 Z1666 1) 37),(R u126 Z2794 126),Z3923⟩,⟨Z864,(R u101 Z1936 101),Z3310,Z4005⟩⟩,⟨⟨⟨Z188,Z4140,Z188,Z188⟩,Z1182,Z2263,Z3619⟩,⟨(R Z487 u90 90),(R u29 (R u26 Z1501 26) 29),(R u50 Z2551 50),Z3828⟩,⟨(R u71 Z740 71),Z1751,(R (R Z2856 u117 117) u127 127),Z3945⟩,⟨Z917,Z2011,Z3339,Z4042⟩⟩,⟨⟨(R u71 Z328 71),Z1210,Z2330,Z3666⟩,⟨Z529,(R u29 Z1556 29),(R (R Z2642 u113 113) u123 123),Z3866⟩,⟨Z771,Z1825,(R u57 Z2926 57),Z3965⟩,⟨Z961,(R u57 Z2067 57),Z3428,Z4076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294154 ok2294154)
