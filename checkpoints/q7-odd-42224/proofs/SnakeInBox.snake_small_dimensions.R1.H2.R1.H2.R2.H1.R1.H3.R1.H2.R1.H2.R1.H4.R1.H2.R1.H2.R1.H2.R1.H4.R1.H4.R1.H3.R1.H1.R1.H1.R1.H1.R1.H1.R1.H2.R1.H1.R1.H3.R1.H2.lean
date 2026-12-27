import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2296180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (lf 8265006124671624773784) (lf 864796144030826654) (lf 15772442795)) (node (node (lf 95117487743109) (lf 10201096216) (lf 95117487743109) (lf 95117487743109)) (lf 10920688686960707141640) (lf 6241787981) (lf 2097384)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 999917328870719638) (lf 3178761)) (node (node (lf 981871590655615122) (lf 16107864148) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465887019174) (lf 12913153249393756454942) (lf 3359035))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 581699) (lf 1135039063399416012)) (node (node (lf 1302663) (lf 10469531676) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 647239) (lf 16846250171)) (node (node (lf 7822122132367603810436) (lf 105565599039546) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 15101272217) (lf 3277079)) (node (lf 1302559) (lf 1126004372998013082) (lf 9445746396616225063072) (lf 3227975))) (node (node (node (lf 11074183301) (lf 11543085063) (lf 11074183301) (lf 11074183301)) (lf 99517145063587) (lf 1468216364241534982) (lf 141303419363565)) (node (node (lf 11879587985) (lf 13087604776) (lf 11879587985) (lf 11879587985)) (lf 130303739125901) (lf 6107603027) (lf 140754468831452)) (node (node (lf 118209782145171) (lf 14362869824) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 53332555817045) (lf 3178785)) (node (lf 10671579287) (lf 68723839311917) (lf 1892455) (lf 3424597))) (node (node (node (lf 9739988966106397196292) (lf 1753095) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127004935774371) (lf 745551) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 13892943916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 12544200349672429731908) (lf 1157563658807279808)) (node (node (lf 119307280507029) (lf 16912449603) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 121510733455517) (lf 3178801)) (node (lf 53328528744465) (lf 34638576148527) (lf 15638257833) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (lf 1335331) (lf 11806208975238779502624) (lf 7315742765)) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331913224) (lf 7315497029) (lf 2056315)) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 11215841098488869093392) (lf 14564384981) (lf 3195149)) (node (node (lf 85837127663781805736280084) (lf 1966294) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855784546461073558) (lf 53332690018337) (lf 3277117))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (lf 29140078338083) (lf 1630403) (lf 1135039063399170220)) (node (node (lf 927837191354318982) (lf 116558702215196) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 1695943) (lf 68727732019261)) (node (node (lf 30238247673875) (lf 13893058618) (lf 30238247673875) (lf 30238247673875)) (lf 8855234388183685070992) (lf 6376087579) (lf 3424537)) (node (lf 6375612447) (lf 35738222026797) (lf 6913024035) (lf 3244363))) (node (node (node (lf 1105927) (lf 12214255623) (lf 1105927) (lf 1105927)) (lf 99517145063557) (lf 15638077639) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 14362673192) (lf 1204243) (lf 1204243)) (lf 792728653582860428) (lf 14698586323) (lf 1720442135784570974)) (node (node (lf 7896026205551489900678) (lf 138551351017536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170899) (lf 68725718605853) (lf 3522851)) (node (lf 14966579351) (lf 68723570810909) (lf 131407143526599) (lf 3391835))) (node (node (node (lf 10268778629) (lf 15436144742) (lf 10268778629) (lf 10268778629)) (lf 127005338427555) (lf 12175328519692063703106) (lf 2056419)) (node (node (lf 29139004465171) (lf 126455380754476) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 121510599237781) (lf 3252619)) (node (node (lf 972861642219094152) (lf 1753167) (lf 972861642219094152) (lf 972861642219094152)) (lf 99517749035156) (lf 139103053717709) (lf 3375413)) (node (lf 88521357631641) (lf 4228341791) (lf 1908905) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 6644129827) (lf 1441187618913386528) (lf 13429788191944845393964)) (node (node (lf 647185) (lf 16107372568) (lf 647185) (lf 647185)) (lf 8560081976655523119240) (lf 15906513101) (lf 8389615675)) (node (node (lf 99516071190661) (lf 12214460470) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 14564384921) (lf 3244303)) (node (node (lf 121506840682651) (lf 138553498501216) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665754) (lf 12986944728738332016672) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (lf 3020234789) (lf 5704884293) (lf 7449960495)) (node (node (lf 5435957257) (lf 16107405340) (lf 5435957257) (lf 5435957257)) (lf 59927477755949) (lf 53331750395921) (lf 1711436586065559612)) (node (node (lf 87421443301523) (lf 126456320278586) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 14832853203) (lf 3195163)) (node (lf 4228112407) (lf 33539064504349) (lf 1053968771877191842) (lf 3178833))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (lf 810742502000967812) (lf 1044953874766020804) (lf 9445818463007429755056)) (node (node (lf 5570256915) (lf 138549740404776) (lf 5570256915) (lf 5570256915)) (lf 1062946280693858444) (lf 14698569875) (lf 1720439936224313406)) (node (node (lf 48929945346057) (lf 1753155) (lf 48929945346057) (lf 48929945346057)) (lf 12550824099) (lf 68725987057741) (lf 3424553)) (node (lf 35736342749209) (lf 35738356244535) (lf 1044962122311188646) (lf 3342687))) (node (node (node (lf 11342651529) (lf 16912539772) (lf 11342651529) (lf 11342651529)) (lf 8486285992611741450374) (lf 1925325) (lf 1859763)) (node (node (lf 29138736029701) (lf 102266661453876) (lf 29138736029701) (lf 29138736029701)) (lf 16040452267) (lf 990909030104334484) (lf 3326211)) (node (node (lf 10404224882845128286226) (lf 15435874383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 30239992635415) (lf 9298167940976811344076) (lf 3506485)) (node (lf 88521223381137) (lf 106115691405495) (lf 7449960547) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 15235063971) (lf 140750441922720) (lf 139104396091597)) (node (node (lf 9961593105864873607174) (lf 98966515908636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 14832738445) (lf 8255266875)) (node (node (lf 117108525670533) (lf 123157516910646) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833321) (lf 1777877) (lf 3457297)) (node (lf 990879889489084564) (lf 138001528610971) (lf 141302345474257) (lf 3506497))) (node (node (node (lf 13221568645) (lf 10469212167) (lf 13221568645) (lf 13221568645)) (lf 29140078338053) (lf 14295801989) (lf 1080995317913796814)) (node (node (lf 10805715085) (lf 100066832859176) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 16175079633) (lf 1153060609606910172)) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 14967070875) (lf 3391773)) (node (lf 10805829787) (lf 35738221977645) (lf 1603340847951921188) (lf 3342673))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 1044953874766004360) (lf 974899)) (node (node (lf 14161191059) (lf 105564659515436) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 51132995624981) (lf 141304224686273)) (node (node (lf 10330573011789929414664) (lf 15435874371) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11363464594523139899412) (lf 68725718556701) (lf 3244331)) (node (lf 53328528777241) (lf 35738356211743) (lf 7047274537) (lf 3490145))) (node (node (node (lf 24740957888517) (lf 98966247473176) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663433) (lf 1925339) (lf 974903)) (node (node (lf 46732801187861) (lf 12080242740) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 999917878962176198) (lf 3514795)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 11437512780695877238806) (lf 9298167940976408625308) (lf 3424567)) (node (lf 123705863938193) (lf 106115691372703) (lf 15906726115) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 8265006124671624773776) (lf 860289795624386718) (lf 9224444023324234498218)) (node (node (lf 95118293082253) (lf 13087473688) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929636) (lf 7315529805) (lf 2097368)) (node (node (lf 117108257235091) (lf 126455917625396) (lf 117108257235091) (lf 117108257235091)) (lf 26941055115281) (lf 1777753) (lf 3211529)) (node (node (lf 981886983952621714) (lf 138552693194836) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465887019158) (lf 1008928926708908190) (lf 3391803))) (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 680003) (lf 1135039063399415980)) (node (node (lf 1433735) (lf 13087506460) (lf 1433735) (lf 1433735)) (lf 10994736881380318609451) (lf 778319) (lf 16846119099)) (node (node (lf 7822230218758660702340) (lf 12482797626) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132504104607913) (lf 1777817) (lf 3326231)) (node (lf 2214846491) (lf 1126002723126591642) (lf 843875) (lf 3342663))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 13221666949) (lf 13221666949)) (lf 99517413499043) (lf 15503909063) (lf 141303419363505)) (node (node (lf 14027071633) (lf 11274936360) (lf 14027071633) (lf 14027071633)) (lf 97318390243469) (lf 5704933395) (lf 8255299679)) (node (node (lf 118209782210711) (lf 123158187999296) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 68725987057755) (lf 3391779)) (node (lf 12819095707) (lf 68723839311901) (lf 108203214782563847118798886) (lf 3490133))) (node (node (node (lf 9740061023700435124228) (lf 1753223) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059377319) (lf 876623) (lf 811059)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 12544200349672429731860) (lf 3187075)) (node (node (lf 88520954929289) (lf 16913031292) (lf 88520954929289) (lf 88520954929289)) (lf 1387141674136010772) (lf 139103053766813) (lf 3244337)) (node (lf 53330676293657) (lf 34638576148511) (lf 15638257833) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (lf 2617548835) (lf 1441187619047702576) (lf 68726792478765)) (node (node (lf 139271) (lf 14362542104) (lf 139271) (lf 139271)) (lf 97318121824393) (lf 7315628109) (lf 1024123)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 97318524526761) (lf 119311441764505) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 16913186940) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1531963) (lf 12986944728738600517712) (lf 3326269))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (lf 3557072931) (lf 1728707) (lf 1957999)) (node (node (lf 1187857) (lf 14362574876) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 1827023) (lf 68726792364093)) (node (node (lf 30238650343447) (lf 116560715481146) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 8255135771) (lf 3473689)) (node (lf 2080595991) (lf 35738222026781) (lf 15772475619) (lf 3260747))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (lf 99517413499013) (lf 14564253833) (lf 8892402629997261095088)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907620) (lf 14295916691) (lf 1720442135784570942)) (node (node (lf 7896026205551422750854) (lf 1597519) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550856883) (lf 53332555767885) (lf 3211559)) (node (lf 14966841503) (lf 68723570745373) (lf 127008828350631) (lf 3277149))) (node (node (node (lf 92919001391241) (lf 1966087) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 1695949) (lf 2056403)) (node (node (lf 46732801122323) (lf 16107536428) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 990910679573217476) (lf 3260675)) (node (node (lf 972865490711134344) (lf 1753295) (lf 972865490711134344) (lf 972865490711134344)) (lf 99517749035156) (lf 121510330736797) (lf 3391797)) (node (lf 106113677910173) (lf 4228309039) (lf 1925227) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 141300197744817) (lf 139104396091627)) (node (node (lf 385055) (lf 138548666662936) (lf 385055) (lf 385055)) (lf 1044928033423917192) (lf 14832738501) (lf 1007723)) (node (node (lf 117108257235077) (lf 13893025846) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849705) (lf 14564384921) (lf 3260687)) (node (node (lf 121506572230805) (lf 16108011622) (lf 121506572230805) (lf 121506572230805)) (lf 94905178124558541550600218) (lf 12986944727638820388896) (lf 3408193))) (node (node (node (lf 78582687194285503361908741) (lf 3539327) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29139809902597) (lf 5704818693) (lf 7449927727)) (node (node (lf 3288604689) (lf 138548935098396) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307651620) (lf 1513254010252525584) (lf 14020088513050138345532)) (node (node (lf 100615582834835) (lf 16107651130) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 16846135515) (lf 3244315)) (node (lf 6375596055) (lf 68723570860085) (lf 6644342821) (lf 3211601))) (node (node (node (lf 1122439) (lf 1597447) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 972891882010476680) (lf 1007735)) (node (node (lf 10134659219) (lf 98967589650476) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 8043744303020015894674) (lf 17249050865)) (node (node (lf 10330320810210796666888) (lf 1753283) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824083) (lf 68725987057693) (lf 3457321)) (node (lf 53328528793625) (lf 35738356244527) (lf 1071984270166769830) (lf 3375457))) (node (node (node (lf 6198790635083801870468) (lf 85772107743256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707362447494) (lf 1794255) (lf 1728691)) (node (node (lf 46730922074117) (lf 105565196386356) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 990910679573102740) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 1966159) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579116744491030) (lf 8265136760400524181660) (lf 3522869)) (node (lf 106113677893785) (lf 106115691405487) (lf 7449960491) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 11476983971) (lf 140750441808032) (lf 139104396091565)) (node (node (lf 1302673) (lf 100066027552796) (lf 1302673) (lf 1302673)) (lf 58827026571307) (lf 15906480269) (lf 16980599019)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 14564368537) (lf 3195157)) (node (lf 990879889489084556) (lf 855786745484361882) (lf 141302345474209) (lf 3522881))) (node (node (node (lf 10000375941) (lf 10470088732) (lf 10000375941) (lf 10000375941)) (lf 3557138469) (lf 117111747289221) (lf 1080995317913600174)) (node (node (lf 10805715081) (lf 102265856147496) (lf 10805715081) (lf 10805715081)) (lf 130304007577771) (lf 15101206673) (lf 140754468946156)) (node (node (lf 118209782161559) (lf 12885549120) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 14698569883) (lf 3440925)) (node (lf 10805829783) (lf 35738221977629) (lf 1603338648525766692) (lf 3277139))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 30239724199971) (lf 647245) (lf 1007715)) (node (node (lf 10403111059) (lf 11543273516) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 46734814781461) (lf 17248952545)) (node (node (lf 10330573015638421454856) (lf 15436636262) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1387141674136125476) (lf 105181121517887267174711324) (lf 3260715)) (node (lf 35736342732817) (lf 4362592311) (lf 16175145191) (lf 3514795))) (node (node (node (lf 9887797121270329483268) (lf 100065759117336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727649128487) (lf 1053962173398220994) (lf 7986798647)) (node (node (lf 46732801122309) (lf 13893009460) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 999917878962176150) (lf 3522821)) (node (node (lf 102815008776339) (lf 14363033684) (lf 102815008776339) (lf 102815008776339)) (lf 11437512784544503480342) (lf 1826911) (lf 3473719)) (node (lf 123708011454621) (lf 105015911309487) (lf 16846266603) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (lf 8265006124671624741008) (lf 1581121) (lf 1941613)) (node (node (lf 95118293049477) (lf 10201194520) (lf 95118293049477) (lf 95118293049477)) (lf 10920940888539839889416) (lf 5436448781) (lf 1900760)) (node (node (lf 99516339626131) (lf 16107601972) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605713) (lf 53332287332377) (lf 3227913)) (node (node (lf 1286173) (lf 15034138720) (lf 1286173) (lf 1286173)) (lf 100617260679318) (lf 1843297) (lf 3440955))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 811075) (lf 1080994218401956012)) (node (node (lf 1433759) (lf 10469629980) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 909391) (lf 1135045110511911098)) (node (node (lf 7822230220957683957892) (lf 13087752250) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030800529) (lf 1794139) (lf 3375385)) (node (lf 2214846487) (lf 9224227823600260169882) (lf 876643) (lf 3162443))) (node (node (node (lf 13221798021) (lf 12080021511) (lf 13221798021) (lf 13221798021)) (lf 99517413531813) (lf 8486466157489704943750) (lf 132507057856689)) (node (node (lf 14027202705) (lf 13892911144) (lf 14027202705) (lf 14027202705)) (lf 130304007577765) (lf 12470404363979179180050) (lf 8255299647)) (node (node (lf 6715326495144419672198) (lf 126456722931776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840499) (lf 68725718605909) (lf 3424547)) (node (lf 14966579355) (lf 33538661785629) (lf 108203214755541699262988326) (lf 3539285))) (node (node (node (lf 92918464454789) (lf 15033171975) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 876611) (lf 679987)) (node (node (lf 29138736029715) (lf 14362705964) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 12544182333624451366932) (lf 3195139)) (node (node (lf 7969714099905612644488) (lf 14227767375) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148162724) (lf 123709890928797) (lf 3309873)) (node (lf 53330676293649) (lf 4228341815) (lf 1974505) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (lf 6644080675) (lf 1441187619047702560) (lf 8389501005)) (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (lf 792726454291169416) (lf 14027432133) (lf 8389615723)) (node (node (lf 99516339658901) (lf 12214362166) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 15101272279) (lf 3162383)) (node (node (lf 88521223397525) (lf 126458870415456) (lf 88521223397525) (lf 88521223397525)) (lf 94902964506261946789871642) (lf 12986944728738600517664) (lf 3277119))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 29140078370853) (lf 1859779) (lf 7449960551)) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (lf 1053944579064422562) (lf 1958095) (lf 1711436586065690716)) (node (node (lf 10256524826167014998022) (lf 14362820666) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8855301943827497287824) (lf 104576584825608357357961242) (lf 3490073)) (node (lf 4228112411) (lf 68723839311931) (lf 15504007331) (lf 3293515))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (lf 774711505958748292) (lf 15637995657) (lf 9445818464107209818288)) (node (node (lf 3422724115) (lf 126455112319016) (lf 3422724115) (lf 3422724115)) (lf 1062946280693907596) (lf 14698602707) (lf 1720442135784439870)) (node (node (lf 1253401) (lf 14227767363) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 68725987057749) (lf 3375401)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 1071984270166999238) (lf 3277151))) (node (node (node (lf 10268844169) (lf 1966215) (lf 10268844169) (lf 10268844169)) (lf 127005875364007) (lf 1679555) (lf 2056371)) (node (node (lf 29139004497941) (lf 138550008840236) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 990910679573217428) (lf 3285391)) (node (node (lf 972865490711117960) (lf 15033172047) (lf 972865490711117960) (lf 972865490711117960)) (lf 12148048020) (lf 139103053717661) (lf 3424565)) (node (lf 123705863954589) (lf 4228309023) (lf 7449976939) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 141300197744801) (lf 132507057873069)) (node (node (lf 647199) (lf 92369446043676) (lf 647199) (lf 647199)) (lf 1044931881915957384) (lf 15906480325) (lf 1007707)) (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 15101272277) (lf 3293455)) (node (node (lf 121506840682645) (lf 138553901154406) (lf 121506840682645) (lf 121506840682645)) (lf 94905178115550791936065562) (lf 141302345490653) (lf 3440961))) (node (node (node (lf 10000343173) (lf 10200743943) (lf 10000343173) (lf 10000343173)) (lf 3557105701) (lf 11953868503918561476612) (lf 13503516619794991923246)) (node (node (lf 5436219409) (lf 94569274638376) (lf 5436219409) (lf 5436219409)) (lf 90673421238059478307602444) (lf 16174948557) (lf 1711436585126035516)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 14832853147) (lf 3277083)) (node (lf 6375858207) (lf 68723570860077) (lf 7315726405) (lf 3244369))) (node (node (node (lf 1237127) (lf 1105987) (lf 1237127) (lf 1237127)) (lf 30239321546787) (lf 1044953874094915720) (lf 974947)) (node (node (lf 10403094675) (lf 100067101294636) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1744981) (lf 17249050849)) (node (node (lf 84628054144109948558278664) (lf 15033172035) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1482805) (lf 68725718556749) (lf 3522857)) (node (lf 53330676293663) (lf 35738356244511) (lf 1071983720075411622) (lf 3408225))) (node (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 1794243) (lf 137454121795762)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 119311441748119) (lf 3449251)) (node (node (lf 102815008792731) (lf 1966287) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503578662) (lf 9298167940976811344028) (lf 3359031)) (node (lf 123705863938201) (lf 106115691405471) (lf 109412288176133265261609002) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 1597507) (lf 132507057627309)) (node (node (lf 1433745) (lf 102265050841116) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 8707854109071898083468) (lf 16980599003)) (node (node (lf 117110136283269) (lf 16107618358) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607917) (lf 14564368537) (lf 3211543)) (node (lf 990878240020267148) (lf 1126004372998078634) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 11074117765) (lf 11274616839) (lf 11074117765) (lf 11074117765)) (lf 3557072901) (lf 954875284410613892) (lf 1080995317645164718)) (node (node (lf 11879456905) (lf 105564391079976) (lf 11879456905) (lf 11879456905)) (lf 95119232770189) (lf 8855446076609906966672) (lf 140754468946140)) (node (node (lf 100615985488019) (lf 13893107776) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 9224371956933029675162) (lf 3490077)) (node (lf 12819112095) (lf 68723839311925) (lf 1603340847549022244) (lf 3375445))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 630851) (lf 1007699)) (node (node (lf 14161207443) (lf 13087637548) (lf 14161207443) (lf 14161207443)) (lf 7449468971) (lf 48933972254741) (lf 17248952513)) (node (node (lf 10330573015638421438472) (lf 1966147) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1387141674136125460) (lf 123709890977949) (lf 3309867)) (node (lf 53330676293661) (lf 4362592303) (lf 132506789404841) (lf 3539297))) (node (node (node (lf 9887797121271134789636) (lf 102264782405656) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786647049) (lf 1679437) (lf 17248887001)) (node (node (lf 83417800140907063963435012) (lf 116560312827956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622125) (lf 972895731106496662) (lf 3547567)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841255) (lf 6510338139) (lf 3506487)) (node (lf 106113677861009) (lf 105015911309471) (lf 15906726059) (lf 3244399))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (lf 8265006124671490523280) (lf 35738356260913) (lf 8389501035)) (node (node (lf 112711552966797) (lf 13892780056) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929608) (lf 6241755205) (lf 17181769944)) (node (node (lf 117108525670547) (lf 138550545711156) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 14564384981) (lf 3326217)) (node (node (lf 51129505521691) (lf 15436791910) (lf 51129505521691) (lf 51129505521691)) (lf 104465886920854) (lf 53332690051153) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (lf 29139809902627) (lf 1614019) (lf 9298240007368015970476)) (node (node (lf 1695903) (lf 13892812828) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 1712335) (lf 2072701)) (node (node (lf 1237015) (lf 12482895930) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 6376087635) (lf 3408153)) (node (lf 4228128799) (lf 35738222026805) (lf 811043) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 12080701492) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552453) (lf 13356277897) (lf 141303419117745)) (node (node (lf 7674638256168252833928) (lf 116559507521576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739076749) (lf 14430150867) (lf 7986733119)) (node (node (lf 7895918115861830975622) (lf 16107700288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170915) (lf 51133398294557) (lf 3457315)) (node (lf 12819095703) (lf 68723570810925) (lf 128108608413863) (lf 3359067))) (node (node (node (lf 92919001325701) (lf 15033491552) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 876635) (lf 13651140118577370775602)) (node (node (lf 46730922074131) (lf 123156845821996) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 12544200349672429617172) (lf 3227907)) (node (node (lf 972865490711134356) (lf 14228774996) (lf 972865490711134356) (lf 972865490711134356)) (lf 12148162708) (lf 123709890863261) (lf 3326257)) (node (lf 87046200935750735069642768) (lf 4228341807) (lf 16175145129) (lf 3506533)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 1441187619047604256) (lf 8389500973)) (node (node (lf 385041) (lf 126454038577176) (lf 385041) (lf 385041)) (lf 1044931881915957412) (lf 14832771277) (lf 8389615707)) (node (node (lf 117108525703317) (lf 13087719478) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 1777879) (lf 3211535)) (node (node (lf 88521223397517) (lf 16107962464) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124558541550665770) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (lf 24741763391493) (lf 1613893) (lf 61030076833839)) (node (node (lf 3288473609) (lf 126454307012636) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 1712209) (lf 1711436586065690684)) (node (node (lf 10256632915856606773254) (lf 123157785346106) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1466419) (lf 14967087323) (lf 3522841)) (node (lf 6375596059) (lf 33539064504365) (lf 15772442787) (lf 3342667))) (node (node (node (lf 319495) (lf 12885426183) (lf 319495) (lf 319495)) (lf 810740302977712260) (lf 15637979273) (lf 9445818464106941382832)) (node (node (lf 1812127763) (lf 16107503656) (lf 1812127763) (lf 1812127763)) (lf 1062944631225090188) (lf 14430134419) (lf 1720442135247568958)) (node (node (lf 13745439023113) (lf 14228676692) (lf 13745439023113) (lf 13745439023113)) (lf 12282388627) (lf 53332555767837) (lf 3408169)) (node (lf 35736342749213) (lf 1564735) (lf 1071984270166999206) (lf 3318163))) (node (node (node (lf 11342585993) (lf 16912449543) (lf 11342585993) (lf 11342585993)) (lf 6715398561535624495238) (lf 1794253) (lf 1859795)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 972894631594852500) (lf 3293443)) (node (node (lf 1269787) (lf 15034081376) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 139103053652125) (lf 3473717)) (node (lf 106113677910169) (lf 96111964126363120197550110) (lf 7315742763) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 106115624206496) (lf 139104127639725)) (node (node (lf 647215) (lf 94568469331996) (lf 647215) (lf 647215)) (lf 1044931881915941000) (lf 15906611405) (lf 1007675)) (node (node (lf 99516339626117) (lf 14362787894) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 15101272277) (lf 3326223)) (node (node (lf 720662262378037388) (lf 16913399932) (lf 720662262378037388) (lf 720662262378037388)) (lf 94905178124557991190806554) (lf 123709890961569) (lf 3473729))) (node (node (node (lf 11074084997) (lf 10201653272) (lf 11074084997) (lf 11074084997)) (lf 2751766533) (lf 14295867589) (lf 132507192090855)) (node (node (lf 82209907429036952849055752) (lf 98967321215016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390292645) (lf 132505178579089) (lf 141304224768221)) (node (node (lf 100615985504407) (lf 12885450816) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 14967070931) (lf 3326235)) (node (lf 86441664369572614550798358) (lf 68723570860061) (lf 7315726373) (lf 3260753))) (node (node (node (lf 1368199) (lf 1597575) (lf 1368199) (lf 1368199)) (lf 30239724216359) (lf 1044953874766020744) (lf 974931)) (node (node (lf 12013707411) (lf 102266124582956) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 51132995625029) (lf 17249050817)) (node (node (lf 10330573015638421454868) (lf 15033983072) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 33538661834789) (lf 51132995575837) (lf 3195179)) (node (lf 35736342732825) (lf 4362592315) (lf 1908841) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 94568200896536) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663461) (lf 1925315) (lf 974951)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 16040583343) (lf 119311441649815) (lf 3482023)) (node (node (lf 102814874558611) (lf 16912449615) (lf 102814874558611) (lf 102814874558611)) (lf 11437512784544503578646) (lf 9298167940976811278492) (lf 3408183)) (node (lf 106113677893777) (lf 106115691372719) (lf 16040960235) (lf 3195245)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 15235113123) (lf 565315) (lf 139104127393965)) (node (node (lf 1695889) (lf 105563585773596) (lf 1695889) (lf 1695889)) (lf 58827831877675) (lf 663631) (lf 16980598971)) (node (node (lf 6641530511650192507012) (lf 138550679928886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 1843417) (lf 3227927)) (node (lf 990879889489035404) (lf 1126004372998078618) (lf 9445746397715736690848) (lf 3227973))) (node (node (node (lf 13221601413) (lf 11275395112) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 1630279) (lf 1076488969238724782)) (node (node (lf 14026940553) (lf 11274838056) (lf 14026940553) (lf 14026940553)) (lf 130303739125925) (lf 1728595) (lf 139105000063196)) (node (node (lf 118208171532435) (lf 116561118134336) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 1810525) (lf 3522847)) (node (lf 14966595743) (lf 35738221912093) (lf 1603340847951675428) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 876621) (lf 1007667)) (node (node (lf 12013756563) (lf 11543371820) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 51132995510293) (lf 17248821441)) (node (node (lf 84122774184073) (lf 1966275) (lf 84122774184073) (lf 84122774184073)) (lf 1387137825643986964) (lf 139103053766869) (lf 3391789)) (node (lf 35736342700049) (lf 4362592287) (lf 1908967) (lf 3375461))) (node (node (node (lf 86321394720901) (lf 105563317338136) (lf 86321394720901) (lf 86321394720901)) (lf 57727649128457) (lf 5436448837) (lf 17181769944)) (node (node (lf 86321931657363) (lf 14362771508) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 999917878962077846) (lf 3383707)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (lf 855784546461073558) (lf 6510338079) (lf 3522871)) (node (lf 123705863905425) (lf 864796144299262110) (lf 16846282987) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p2296180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5aa599c4ad094e193a598c65d09c115e632b84e28aeb15e42378574965f1db41ae4b2d824e13ea54bc84d01511db63b68a970d612cae093857b09f52ca611f82a705912c9e1538220964b0ccc1d983609647207c3564b218d161b323cfc8110f3d2c7e16a83748e0b20443824b1d8a4617a40388458963713f427f84cd0b052c6628484fa962f0d7458ac9d909c5284e2f38a1296271a442a986b08f5f1ebc2344b11868a0daa587c685161b1a0c4edc5e50dc11dae28280f50a9a05744ed876a95af168c2ec8aad15ae16e2585c333074e0d72584c56d09d92c1e263850709d928ce1c2838305e628ca525c3b314952c16339836a96071f5c2c94b018cbe198c3598aff8fca16e257ec5230bd201c422a4afb8a9a138a57cc5e50a3e1a1a57bc65d09c52bd6095812913552bce11a89c586620d7a3dfc3b313891dae3b587bf15e30d7c518c66509c51d4e518875295172a2c2714aef8dbe2bb62868682948f0c6c18680a8946f1ab43f2ca470fc91cbe28b86df0d051cb651b872c8e53204c39446fd8dfa1cba387c70f01312bae4ee815c95d304541b34ae78bbe19fa572c5230d051bde37b875295c71b5c3404ae181a60d9a4d6c9ad05111d46409875095bf1b4c4d749ad935a1d4256ec14107092b6e1d58ada8f531ea42344adb83ae103256cc9db0f7d2b5e3f0874e95ab04ec27e4ad380b60a22568c50503c6055a567c5130d092b362dd866109c92b2e2898682959314843414ac78dae1b02562c13b07052b0e07a84e482c7058c146425f84be0e023d5c3a908151bb623486ed0f552b0604382d0957f095c1f08374957b19ac21b850709d51f6e3ed872c957726b43944ab9875e0ccc4e74ab782760e1255ac5df040d2ace33d825906e92ac6026804f06f12abe2dc865b0d5d2ab62ec82590505209e32f8659104d2aae1ce839b0d4607040c049f583c627d43574aa981ea0d8a3c6c71310021e32553c0c101512a96111835a95470f6c2054aa1938e2a6254fc9b1103117fe2ff867486270c4c05447a5822613ba371c6e30f4a11a254ec333074e0d6a54dc8170dc92a6634586ae952f204c40f4a958bee18ec17b82f10739081e2218a4f0cde1742100c2010136081a549c0af015a103a368c1c50a72160a367c6d10ca61b3a548c697071d2a3e32c865f0d99269e32d865f0b76269c1ad4a8d85ea0bac14a4a8b903e1f0640987c0951319e41f28376950f197c3584a858e7a02a4541c17507fa0e7a39ec2a50e792a06221850094ff1e9c234473d87f60e7237cc6f90e79299e2f48a6694fb0d0c1b34a7b8cd613ea53cc2a7074529de0878a758ada131c2764a7386960ff41c146f38e4611a437987ae94770fcc51d4a71837229861cf83a3037a2982185c30b015128562f48a1494df179433f4a6d87720e9c46b4a6b87e20e0a534c2630151299e522868494cb0ef44494a6387720ef44764a6185de02a252fc3bd14ad297636b868294b716ec3f286f70ede0d8a52cc24306d51ce640e873894af104452aca1906c5294e302864a94a30c6414b4a4f888613f2526c68b0c1e1aba525c6910d61292628c8684948f201c4104a458a1e222a521c5e90d0929060118a3f884e10a422a4a3d86be269c2dd4a3b87ea02a251cc26307ee0e1a51bc7db104528d61748a33837a02a2518c6f70edd28be25384a908ad28b618880a88fc320743f04a2b84820d92514c34706c9289e30d86ba944b0d1c511c24306c9288622b8455091a10f250fc5230d09287638e8731902e1cc23afc81d0ebd286e1a4810106cd0c5650d83150632251a50dc8d9064623aa50cc1f90f251d5e40b87569383270439c4a17868a0d9250ac5230d0d284e3698686929f253c0114a1190be259c05447e390261f8a492c925109a008a3adc73510021d6a507c8f30dae241a413c827081510261e88408941b27bc3e94a0b86920d9a504c9b10e99281e2d78674940b14243414a0382ae1dd63ba88290e49280604c84690e1e205c3d349ff88f215da4fec381070a071c0a346ff8dfe1dd24fdc42f09dd1bfe37f89f98f2210324fbc56509d927d64dd84108fb31f6c3ec49f38a3a1a1240dc58d103620743ea49f1898e13f24f0c34902120d9a413c6cb13c2209a3f6c8130fd91dfe37e877e93df20a441349ed86860e0a4f5c69f0ce927a6416877990261de24f3c34304ca0e042e885d30b560bdc31d49e58a121a124f1c4c90ce9278641487908ee71bf43b949df898e13e24eec76b13b7207439349d98f861dc24ebc5590d612756111829693a71bfc25f88099012199a380c09900c61c3440a870093a3046c1b5471781321bcc38b49cf845a0d6a4e6c3c704760d6a4e5c0e306cd272611a835a938f1bd440f47c38df21f0a4e2c33306b90ab616882cd042e0ab24dfc1e3137d270e4dd840c938320743c949bf881a26f635889bb8f2626e640e881a936f147434149b58cf6168c11882590b72170c3ef87eb90521faa204c67b06020964204837513671e444d8c8290ee926be2f38680935b204c3ca49ab801e026437288170e1d1ba600786e78dd21b9a4d4c5b9134f1dbc4d2c8070fc9268e198835c8f371bf43cd49a1903a1efa37ac6f50ed9267e34886ae933b05e41d1499b8eea0dda0fcc81d0ed507b60fc81ed015117762ee8265052911de23b8022933309642e1866306e9) (ReplayFast.packedGroup 6 0xf4456d87910f2a26c43948ab302ba2394474805b0bbe110c510429b87b6075c077830108221e54394815d00be017402581570f2626843c8878113620a6c4b08977126a0a6419c8a94853703bc0eb830108221e54394815702ba017c02e804b0f2626843af879113621a6414d833b04aa252a14dc927124604a418080ef150a1ba412b894b0cca138c2ab85470f5208c414d860905651a660eb80ef060210443ca872902ba017c02e81570f321f643c989a10f221e044d88339081224e434c8255044a0a741ba86550e291a6609581290a56230436a867f0bbe25c44ac8a848a5703bc2a7859309ce127c20f8a84871b0eac1df88d6853304a407783390de22a1414c838d071e14ac32e869909c6155c3d74a9584aa089414e83750e1b19543864a7f8da628fe2ed867e92a71b5433f85db112119164a988fc88071b5c194c6c115c6106420d864505d2100c04d832892c7143c4bd495f92fe25ec4adc6790c6a0dd44abc12704a62a224a9c953003a0d24126836492a704843f7834706cd253e129894b8cf20dd249cc33904ae0a64487c3750ca60e3a47bc0830591237633584ec918325544b688651355190620e86411355228e1f88417148e04dc55a4883808a18841684869854e2d7c010485f86a62d4c00f44bb8976031a42dc1f90eed2166351853c90af0d4c1a8847490ab0cd419b86e88637125c24a84f0861b05d41fe839a82f70c3418d885282630d4c265813102f60382429ca3b015205d41cd417f8a6a1a8c0bf884b86a20e8a41fc67309e120a611a8894903b0cc41bb481786620dd20bfc6a308ea05fc1a983a282ff05fc23a4815803e1fba409c6e90c1a1ea2408c2cd059218540108017049d203e49e82a9002e24f415382a9101b007c3fb480b814228fa204c3390811008e4368022900f219c405480190e2201a3ffc83710011fe642587fe8fef21443fc47f5908e1fda3f7c85f129d1f3e43187f48f9321a43f747c790761f3a3ddc83f0f911e3e42187c688f7216c23d464190b21eea024c0490f1d10a602c8428883b215420e44a185ee1902222c4a908890146250842100a111ee42b847a8043008423d4017802e11ea00fc01f08f5008e4af80229017255c011480792c6008a400c88300451ffe48780228ff324e401147f791ee008a3fac95300451fbe4ad80228f9f228c01147c99182008a3e3c8dd00451eee4a580228f1f214c011447588ea008a214c4290045107620e8022885710ac011446d88da008a213c427004510b621680228de31e3c378478b8f1e1e2a3b3c78f0ecd1cde3c787368e471e3c39147078f1e1c1a234c7cf08d102663e78098801f1f3c00746eb90021baa3dbc8010ffd1eb640087b68e3f204438f47a190221e823cec81714fd1b9640b86e48f07205c3fb471b902e1c6a384c8170e111bee40a86fa8eab20543fc42138f3a084a0dbc79d036d00ce3ce80328e931e743aa474390261d0a38ac8130e291cfe40e873e8e33207438c470d903a1c323a3c81d0f051c464038710816f201c05b4745900e1fba2fac8290be914b6414852c8ccf203c3334743901a199a39fc80b0ccd17d63fa85f48a5b1f1c29647198f9214b2262c7bb098911a63d6846884271d2410947158e8a084a388c74704251c363a18212836f1cfc0db40b78e3202da04cc71501311bee38680988ddf1c4404c40338df600ca007c6ef001d1bae375800e8de31bc400746418bee190431d464f9666193a542c04d15e929c61a58a848f4f12943d344ad895a2a5251fc0a714e110261d48408944328fc51049b58bb226d2380c04b0e012ad61a5838283d307a45a34a898a1e2ad239ec34b0e7929661a38a588c6b0ce4544425d809e0972262c423098912ce24f84b28b03129431a44418946160221ac41f0869018e025806280c3012c030405180a21102097c04d025d04b6026812c95f31b6c57c407380a601ca25ec4a70979051e02a8146829701540a5414580aa05120a4c055029109ce02b827284e3015c138426f80ae09ba2c1c4ab0b05134e21584d28c7312b431c463b895a18ea31ec4ad0c7916c621685b0888b10a4222463f895a18fa368c4ab0da12da62d185c296cf1c841d0c3a101312d960968a9b801e2a6c38e4b2f8ab22cba389c337066a08cc37443ef8e260fba372c6e5001d1e1e3ce87868f0320a43c04a35818228d25b1c66306bd202618b80a8863f20a4404430f863e0c3c0544b61854e0e725afc6a107391b9e0b9800f0dce1cca3d3c4690c6a1e9c40b87fa96bb050c1c14b5b94620d725acc49709320b325abc9c706c52a5e54586b086ff2a5c054834b00aa015c1bf4a9792522a5a5aac34b16a71a84154839c96a308d443a464d891e125c3264b4f8d961ab431586050c992d3612982948e83026438688150e81266e414899a965f0f2407c8b2e969712ac253859e96931a2c358478d888613fa389c78d01310e86400871287370e84336839a966f0cc455945338a6614d41cf464f966e193a21ec42708792d1e07f813102cd1d4e1af875305052d16556875306bd2d0e33084db0b752d0609a84fa967f12b425485d294d30e0c1c0813714d12cf613183808edb1a2c3b6464f8c9e194424b85f708f52cee31586ca8a6314c429784f887ef0fe41fb80a89673015c02c85d2966f109c2148450945b0c845164b358276)) (q (ReplayFast.packedGroup 6 0xf4419c885d129a259445483ab15b619e434b879113621e044f78635152a0dd454886cb0252023c12a80898be6003e007875d054101e64b3895b114d01d601e80750a0601e425584a712ce229c2ce8b7080eb00f403a8079929e01de35e86c10d361a7430f801680eb259c4538b4b12de14145b8403d80ea01dc03c803d11e101e603c803d10f101e603c88d3007b045c0cf803d06d901e61e886450f2227bc3c089b10ebd01de03c8077113a235c495887d044a102414d407780ea009404486d311221b5403c8077112e238c5b88927081101de1e883390da60ad43c889b1156627bc3c080790cf218d45588375024e04a4095825300ee256c4bd8a8912fd02261e88339011221dc52286450f2226c45598ae7111d02261e883390112225c56d89270f2226c42a3408987a219143c889ef136219e434b86350d961294044822512c502261e883390c8a1e444d88ab30f2a1d4418080790cfe177c15989590c1101de45086e680eb01dc03a846b013e029c23988fb0112067c0cd8105030501d641d8b75030a0ce41e8883710ee220441a86450f2226c44f780750daa2dba03ac3d10c8a1e444f7878113620ea419c81850d7a1b0434486050d3218d403a80cf035608bc3734837906e20ea4a9c6d31273176c340483787a2254c36988368ebf0f441d4893906722acc33c86970c6a1b2c366812902561d7a4a9c3d10d7a1b04344869b0d3a254c4d887910c8a2de430c82b496f3007c010878e92a719e41e88339156618d41ba81290256095c4a9892696ef007c010842892a719143c8878113de1b2c3af86cc907720ec0c2887710fa0c041d4833907a2102c3c889b113de2acc447895316df223433c86970c6a1b3434c81b30afa033c5b6c173143a04b241dc6830da620ec499484d8b9a210e33784f890770f4441bc2b50f2226c43c089ef07a20ce455986790d2e18d41ba86cb0d9a049c094812b04a6095c3af87ab91ca2a24474475f8d2e06141d48699152214a414f81730e6a1edc2c042b58c8a23aa03ac30107521a64205816f0f26066c3af807505691a6618083a908160e443a387928c8b0c043d5407786de191403b80791086213441d883707a208940a88698952b0f9433c83390c6a14ac1ba494f929e2db45b7890f152a2dd6287892c952b140c54a86d516e2143c4554b7187a20ce40eb8adb0f221e4c3ca87991362268439487d90af12a5654a83d10672075c56d87910f261e543cc89b113421ca43ec8b7096e7143c47f4b718a06147c2bc4b6f930620544b8c6d31301253e4a7897116db224c5a98b6b8da622425a9c6bd0d821a6c34e861f168f008400f87fe92e325c449a8af516671b4c4994b038886114a57ac6bd0d821a6c34e861f0042007c492497192e222cc54a8ae38da622c254ac6bd0d821a6c34e861f0f8f008400f87c692e30f4419c8adb0f2226c4559868312b60e324afc44302ba055c02d812708aa293c21784bf09c9256e0eb83d115b61e5439483390f2226c455987990fb21e4c4d086d50af214144c2895b131915e6077815d02ae017402f895f0a9e164c273849f083e14ac2bc837492bf25544b6852b1295253e495888911520ce41e88adb0f2226c4559895e902b1af4360869b0d3a187c386c021102901de03b870d1263143c464470d80ee1c34493c50f11c91c3603b870d1247143c48b470d80ee291432282250e1914ae12b852a8e1b243c38686d70a1e2502487c50f13151c362878298865324842018934853b2644286898a85330ca44a0422580f2140c28f850f11560c0407781d708221e443c987950f321e044d087290fb205740ab805d00be24b44a88969130a0ce41e882990c120954112829d0e191b9e19c86790d2e2a441c886cd053a14a4373407780ee1a0c461c715107b252436e89968e2b1b5c36989468c13017c02e833913621e041ba89390a57095454243e18e522c0a14cc0ef0a9e139c20f8593093e013429583e1053101de322807900ee235448f88b910f6226c38a850512321b5430447158602075c20887990fb21e5439487930e7203bc0ab815d00ba049c424890d122e182436a89190a9e16340c4857b0afe033c27d812f099e10ac38e82090dc9182633f85578bca247203bc07900ee155c44b889d10e62254459830106720f44282840b115a1e4436a89b10cfe2acc2ef88ae8aaf102443a88d10a0a232c36a867f0bca233a204c40911da235c43b833907a22b6c282879111ce26c436a8547956619fc2ef88e888130c04204887d06720f44205879113622acc447895b1115102618081d70a0a10443ca875102a224d449786d50cfe177c49882311559054618081d708221e543a8879113620f44204833902a20e364c5895b1329054619c850502a218d2103c6050b7105460938151056619fc36a8985131a253c10342b38bae08c41444079871a225c1d4889c80ef01dc44b889d112a0c0419c83d108161e444d88ab31156256c4574077856622d445d88c3107a22fc43a88d106720f4456d80ef03ae1e443c9879513621e0439c89a10fc21ca40ab815d025601dc03c82990e020a7412d890e80f301e4014802b0316153c46586d50cfe175c566407780ee062c2a788cb0daa168425c88ce85670acc43b889310fa0c0419c83d108161e444d88ab3111e29fc44842b381de075c14d88d70672) (q (ReplayFast.packedGroup 6 0x1a6c4438017168d2ee630d861f176f25d40108017003e008a5dac69b0d3a1a625d9c12707052ec61998150975f0fb41f5870e975b21543d44bab820a2ea608b8924968f221c34d869d168d2e9e1d58ba583ba10325d1c24315820082143c28300520a1a5d0c105022e1ffa5cfc2d90d952e76212833912192e6e2a0858c97330134025815a972f12cc2c94b95890211fc2734b9389661f642c84b91885610b433a4b8f893e128c2c84b8d8912139a243c4e3090e13925c5cab307192e260828022970f108c20f84e4970b1f6c0ae4b7983a20f5420643d385fe0f4c205452d898215042be852c95372a6c0974b71894a128c36444258846109418f43e98d2e15fc1f4403d807a2de446848c5918a2dc25c1c6d3119d2e0631a877515a12dfe08b8b7d84960db25bdc0f515c30e9c5704b79919e2dde36987b696eb0d0c1d483ab109a0d9c45a88950082041451287ba96e3005c010801f0f752dbe34b831e807b00f4487c9970bca243c3424b6b8dba1eda5b2c51f00e92d4e3c9840a969713042a084e287d30fa436648fb814a026c196403d807a23ea599c5df12fd2bd650c835a8c8b0f5c322470d802e1c32566c3d715b523ee4b889630d0500f640a803d159a23ea49ec50f1311249e49386828b3b24f42ce4ae1961607e43c983d708191f1e00b87c682b301340258158959b03d436b86d50da624cc4a3898f07ae2c2c1d381e3143210324afc95f09f92ae63a2876e956308b452b4a6d87ba0f7c377403d807a23ea522c5a30bb216e2371c4b30dc61ec247dc6810c1217944c4469991f61a62507c2310b7125be1c08385038e244e0698146856b078c0eb88ac8567244c0108017003e1fe201ec03d102a1b5c36a86d3126624744c489470f56264c2d186770bb2263c28283d70d2e24141a1886b12e6257442683670446038c02082b30f221e4c3ca89ef13421f8439486cd0d962b342dc83590c5a18cc24483ae85672b6c15a82b31161257e0a1858309f1256e1798270929f2b841c24929844621361a18364907b10bc2dd483b8a82152c3d7481596d61824445480d91161eae28780758bbe1a1201ec03d00ea20f43d547cd8cf609642ec85a30b891ede2f286808f57243c34143298a1e1a1203ac03d06de01d449086d7013e0ca22bcc61b0d8111ce42d835e880702641d0875d0e6a0a840b98396875f15f42bf8a0086b3017c0f0815c853305740ab805f150901d601e807505320f9438a8403067219e42bc875b11c608b41ac8777156618d440b897b12ae25fa1acc75b11c60ebc4b3835503f21d1c1ac847301da22a23adc96700ee20522bcc6970cf20ce43ad880d0ed21dc44d8878113de1f6c3e187d9156618d440b86cd0d96049c12987ab0cf2205c12b8635025604a419c8ab30d2e0ebc5488391053e16043db85290f9a1cd4220857902e520de47088eb0c321d7a2bcc5050b0a07642bc480d81ea08d41af475f802e2de23adc0f50d2e19e419c8ac70d7a185c30f861b0cd21a7411a835f0ed226c44f78ab3102e1b2c129862b132625d42ea807716ed100e38a83390806236455c876913622acc4a286810bb6251a162c4c309c50a6616282988dcf23ec36086bd0c26186437342998e2a0dbc30482988dcf1a7434cc021003e005c3fa46098a1e1a0a2cec021003e005c3fb449b8886177c42642c5858a23cc50788fb158e1af403b86170c3e1a74010801f0fe90b1638a86c10d7a19b4201841b058a0d92201c6bd0d3a1b0430f8617127a01dc010880c80eb0dbc43f86d700ea100a239c6c10d7a1a2434d869d072205bc0cc819b0076126c00f812280eb221c239403d807a0cc403a8983112624d407a83a707a22c2c3b481f913621e4c559840d131626540f189971322151e2ed86db0537143433f4075866201d4495887d1666027c53688d702a20c040fc87931545027e494854680eb0cc41d383d100ea0a6c04f815110ba25344b288e30c8a08b43c8835913621e044f780ed01e2167204fc3d10ed207e44d887931566191420688e511d2078c473809f11d50a6e1d388770c8a08963c981f9139d054607a835c813f143453f407580ea027c36a86d302a226020c1c1730eb60a820a8c3d1074e0cc407a835d0ed207e44d88793081a078c0c14075910e2dac239403d807a260c4498935120e01d447683a90c1222cc1128151053518264c5850f030a1824449459d8c6a04a42ce460987a20ce43228791136227bc30486790d2e18d434c86cd025204ac294817308821cdc3e8460987a219143c889b10f2a1ca43c989a113de1e041d4898303c6141419c8ab3132a262c4bb896110de260c2ef895f01ce03cc2cec6e7011a2a52255c5df0813143c33f438d8d2e1b2c1cb82dd0be6037e04c88030b0101d61e88339112601d44598adb0f2226c4559838c80eb12ac03a8105144a200203ac19906ce037c1a38800807b00f420480748a8f01dc57a44ab810a045c0cf447380ee2d4a204c09f0da61024042819f022e2412204c6d3056724145128023045f0d24082836683070ce41e8867906ea094c31a812715662614544898c814f177c2e7409f8d7a1b0434d869d0c3e186c4ba8077003e00840114075807a01d4494894f166601da03ac03d00ea221c4a78b6b00ed01e6067825516c901d601e80750da60abc03c894f004a027c4ad88b0813f) (ReplayFast.packedGroup 6 0x146c279444b86720eb45598a9f0d610cae1a6826b07090a4e0b3803502d5094601c843c849f0d3421441558026007412740dd84ca178460d8685129e1eac06e815504a20e041c38671065e0d341a585d1085224b42258523189e2d941498295151a051c11182470c86026c19586d71156263c47f83b10b920d8437a881f1626262a2e4c0f901da2222128c5e10d0a055460d826505ee071c2e880590896148c149829513fa190c62341c7983609942f085c91892279c321829482ab09942f085cf167219c429189fc81bb253c2f0868504ca2cfc0098019003a0d3c1c28381038e03742e9844b05260a5412882e910110376132834f07020f3c1c28133038e049c00c87ab129e1784342850318362cfc06e86db0dba1b4c18985dd00b622ac0aa888d128624041dd828f04462baa0aac8ff111632340ec80ed02aa1c9c39489b90f2a17fa646c3c9077625222ffc1d9081a30d44a440dd869e0e0417b838501ba31242ff863a95bb0d3c56e4c47869a0d2c2098429188e091c04d832a89ef09942f085d30b9e13dc338838493cf014c13285e1167e174c2e886690ce216b41c283811722071c17b80650151253e2f0868504ca2cfc1a18385070201540e3894f191a13dc2e985d105ee19a42d689e701522e4418980650bb932361328343070a01542f08a1f13f9253e1a18265129d322e1a2839e914f07e44dc835b0cbe1aca3e3c8a70f8d32262f08684954f06e45534c878d3e1a8c4bc4c8585de0bcc1104c8395ee1ab2640c235066e03941af4bdb8b4a2f6a190c32106220fdc0548137826e0e1a63fc13b0a1627c262fcaff149915262a48c5e96c713ac276842f01c62d8c2dd44358b7616e4244843494b713b427580e3085e296a0dac2d70b26163405a81b50ddd31f616c82d50b8503a6074835c98f715bc30c86be98ef07dc63b4c7986322b0263bc1eb015128c64d889a114620dda63ac2fb0529182e346860b0d5d31ce0f1841098e315342828b1498df095c12a89aa98db07240a24c6b93621fac1bc85c5024e10fc27e4595986216542764c6983c6193e282854d0b1916865d4870e8b3f147c36d84b908a2115c01c8073017602f42d0859f0a5e193a506c6cd141a1632633c4c70a12300c4f88c31039213b4297858293ef046c4fb4c658a8a2802631c25907b619e41de88170eee07e460a4c5b86621e6c3b9877f18b6102a630c10f09e5317e34786b098bb1ac4357848b0a861ea262dc37504ee0d6a62cc30703ca1042575c0ed03ae2bac1b14c5786c60d6c62ac0f110a9314e28c8a6e87c30f840ae4b1581ea2c54412881f0ee61f045ad4b1581ea2a1c35881510cba2c524d3c7e3103e2a62410c2350b7e269c4104c5187ba0f7c5004c4f8bd22922389c3630e260d7240dc81b0d6131364f78b2098971dcc1ad4c498b5618ea2e9c5e10ba5311e17b83fe925b24cc496850f186d31163038a9898872eac4114c418a1e290a61fc50d0d0930f627d838505e6072c1ff4c3b8bb61a1261cc5850dc130de2f28684986b154c5a44c338782102a501ca03103930c627e84f90392034c0a24b3b93de2cea60bcc1712cd30be27f84fd163619cc0e58b5c985b09141b24c2b89ee1742613c693184d30a626384ea984f1a545004c25821a0d9a611c5ab0ce9308608984ef007205a260fc55f09d9307621c84ea8f4b10e43d246618cc216f2522c2351489306e2f086809833077407c8411182f28641ae4c1586622722609c69d0abe1af246bc51915cd027e04f88d69823078c2074c0f8dae182253ac50914e9303628b868298172acc604c9b3081d301e4ad89ec935b26b42084c0587b207542064bdf877a0eb44784925875a2492092c16b02d207c40924a8b81de15645458bde980714244ef44b5896a1272192c2ed0649300611e835e97ff2ff44008b6186a22d825fec35302ee0e7a192c21b05550c4e192831297f71b6c5374bf986620f6c1bb4bf7848a285a5fac24510992fce020812094d70d2c5354bf18312062c0d6807b0e121c3a5d5c7db0fb2055c595858c97530cec19e86e494171ca43eb4925877a0f041e188f111ae22745d4824b048624945d58a0a97630bd43078821934a20843574a0f87662ec42e6c9c714950bd63078a0e84df17442e682f504dd168636d84b90a3e16825f7c391019e17be1c783910bde05cc39b87ae97db225c117878e97d7226c08b87f897d304141b54be58a0a15345f286ac97130d0c42683670496090c5c44be78a0a2bea4dfc54d137d2f9640f87c109cd2f264b68bc897af110c4c244e5898613921eacbc717ad06960d281b30b19068e1ea81a308192f8e08b81050fdd2f861a084c30e7d2f7e34883b713ad068e0d1839097bb0b643d34abf86722afa1f1c33902560f8a5edc7a90b4e1ba25ecc839114228025ebcbd5140207441ef840c97ab0bfc1ee840a97a71ea43d0805097a316b413585ce97530d941b68349068e2ea25e7c3ad076623ca5e6c6310d952f2e435895d14012f26432895514012f1e18381df08212f1620b8b5d148d2f0e0d58390872f22b40828117100d084618f8211072d2f0624f84a30b152efe211841f09c12e1e0ac8b8714012ef646f884111b62802295c3750a560dda5ddc1df0ddd2d1e2f982a087c70f8c1bb497992f2008400b801f1001259e0f1840c8e1b259c38648878d3a)))) (q (q (ReplayFast.packedGroup 6 0xbae2ef85cf0ba20bac22184d30cea18ee350863a9a1726c44f78be31a0b2cac366443d85d618ea062c69f0d7e0a9c00d82c7059a05ec34f82cf047e0d441ce82e9065a031405e821913a2005453c801d0ade10f401086030c7a19d42698b038a1e2c0a504caad14122cda5e9cd0117a526f648283bd0d1626f42054b27877a242a163c01b002a29e404382c710d109861308b268617006c5948317061533fe46782351209274628c835113a2341467f866b11ee2622580c9051602251a684c9051603264c631891c88a7116422985df08891ad61de86b5104a1dcc580835a914f342445388ef116e2b5c48148a7877a102c45387929a13234448f8ad7132923de1a882a7073a0e8c0e182c70036005453c830f11ee2042683c3bd11fd3416263850919fd3216642840e9a07232c480891912860ef46794c8583c6102c5328878858f0a9c00d801514f20d440438083004228ec2d7884b0d42070c5388401190a0bdc163860291ef0a9c00d801514f20d4411f8b2911ee021c01085af109632140e180a89a03187c30b802090230b3430e881093a3090c4e84cff8036005453c835104d200842d786a10ce933de1748cf699fb233c67dc5d913252fe61988bf9156533e61538351003632141648cf782f610020c9c4eb032613ba429c84b004109a621b856b09d5086e10a821b04d223dc4294cf581da075c52b4cf3881633c650c8c1499df1aec24b86bc99db0f944a54a8783f226e4543835c99d70d141b349ff88e227fa674c55f0ad20aca07bc0f710a929e60bc86a310ae29e2673c0f509c5339607382c499c714642774ce18dae1af266fc3f3073533761b68365068e2faa507c54d141d2a3637a8a8c8c3318641594cdb810a0b4266cc6cd05c61b2266bc1e100be056a641c9a11372320a62bc9a115e1212e350884a989b1a8c0bc839e96bf17f45af4b4183ee01fc0cf4ac18d7631ec2b186130565284630986ba8fdf133c5a0468d8b6a0a221ecc967189a1e42021c34b098e27c4601895f00aa1b4435189e30a5e0e9410f8042835b26044b88a6e8007000c02e80f1025e054a0aac3bd18ad02061de894d12ca217411a808119861e4c1ee83df178e1bbc66a88250ee6315a040c235077a09d40f1814d129a259442e865f0d121a44346868f06b624ac3b886f50df21e5440f8c73178e0bec17f83011302238c0408a010c1a154435a4081877a0d541e781a107b206b448a834b142222a45aa839d073e05e438680810c3a2b02040c2a702aa02043f74a118aa617240c44081854a2844154870d096e020266ac68b188a2a64358860d0a862802661c3bd03f226e41b1835b18aa32ca63cc08305991a965c8847708ea1a92637c5e514911d0611982270dd1079e3a081e68fdb168c33c82590bb217143f987ed0efe20b460cca8f15652c9e1a885ad047e2c9a3bac15b0eea0dea569c5d90b4608d437b89a5148a16ec302842f0ca2116417d8ad29573176455c4bf98efe1fa25f1c67917f12ae62d1867b04b22bcc55c85c497a7187430a897890b305e40ce46378552185431b860290431484661462982f2216221dc3bd104100fe21d803e884310845e944f78bc213da311c62308e218a20dacb8f0369220e1dd8c18807f00fc4414bd9809e31ba4ccc67b133119060248640875f128c1d74bd389462f4a021c66f00852f2e4b98bca914b22945ec4b1384ea00f2434c35110d128ce6568a32876f0edc5894a2f8c3a31e22cfc5e50b3d09461288a2e8a5b1a54296483791c220da405c09b101519c662386709773046c5f14ba1821a2e82470c61717711b6636c85788ebf23843af4131820604c2643c6a1190d111602c844499a7079437744bb810612ea668c21b04e111ce19880f508e60de2667c77f0ccd33363698a26954b07e45524ccb822209241b44cc98fbe16ea4fdc0e313f5331e15483a28dff185c35d444b8dfe205a1e8c69107a2112a359c7e50d65331655d81569987179c36d86869983271c35a414b813601ac0a5816a893b14142a683bd16290ade3ca840e810302040098045006e0adc15f839f018e12740c881808a6f072c29b8582997f0fc41a5838097a715f45e94cbd810e0ab23adc75b11c527f665689fc99770fdc5ae80a8885b0d2c13183fb0701010e27584ed0086034c2164cb98ade1b0265bc065052d140626781410a0113de27b8684996b05dc0ce4cb3988a3172658c50911152c162658b05195f0904124842a995b015402b838497d30d245f44cab862e0194123829684bf0d3412f4ca9988223fa653c9a11585177662087ce81b7036c2ee4ca58d0e143c4c24ca38cee0f7431986ca9943124425e4c9f942e249264ec22f192e201c515c3471455325e08b8c969937310448b4c99989e25ea645c69f1915325644d822f192a0d1c3fc8beb192f09241b64c95913608bc1b2836704822faa649cc41131132464c886d3131d323e1e08a4c9893125421e497192e2260a623c6db0dbe251a60dc9930dba251217cc41705f231da59fc82b13721ab259cc93f0dae260a575c7f70dba008a54fc4ed09d604242134a8d903e2932155c60105de0aaa4f3c7731649253e33c8baf0e1e20262bf86cc8ce3250c36e898e8bff24fc36e898089532504253c6dd131111ae445897b0a0a2612128c46b094e12a412884508bbb07040a345d3821e) (q (ReplayFast.packedGroup 6 0xf045d8430d87762e92185c34518490be603087050ddd0bde42185d485d3079438b42c784b2098214cc24719b50a26123803b05a10a1619c8cec84e721345f98a7c84a308d4142421b877a2a620c8c3051401058619883db1295057e4b5850f04a1031e2b7856300410316198835a817b0f0461989bb1499029e0138191014e0a6430e890506a2288a013c0c705d2009a056c1b102ad009e06282a7018e006c16380a7061a0bdc238863902be0dcc13983cf16c21a24185847d13a20d440568027092e0be416740ad80360a9c00a82c7018e0c3418580a705ee0dcc4e884710c72057c13983cf16c219a41a8801d04460b3c10d8c49092e124405e80c1033e048c55a813b02c2114a013c2fb19fa233c4a3820912e621ac4ae8981120a0f741ef83bd06f602b452f8411135a038c01380eb0f26067c37489b903ea32cc4c740ad839a067c07183630ede1bd417586f7103e181c14486b1015a31921bdc015003a048c1bd81cd033d0dee4a38905077a297c208879303f21f844dc835b0d62198c2dd84df13010dce00d82a7058e029c063830d05ee09cc1e7835105920be610a838085ef0c3c30e82cc84e70b1c15380c7061a0c2c053847d08e203144e8863902be09cc174c243109909ce67f82730c0a0b3417d894712e621ac4ae8981120a26f430383bd0a8a1ea4205879303f20d6c1b180fb10a909ce467894713262414110ca45077a269a0afc3f10441031e053847113a2006c00a82a7058e00740af817b059a0b245ac861d0922090c31c8221147607dc063819f00da048a110c2a7058e006c0bd82c9042a0be20afc0a700360a9c163815f044209cc51a82e9047e0c2c16781751a1d0ba600d8221058e0a9c06280a702be09cc51a82fb079e22f445c88cf061e18740ba82cf032e090c07188b7077a102c173ca19134509ce1538b2904e508860af80a700360a9c163839b02ea0c2c1108273859a18744674221861e233a0afc0c5054e0d4400d827505ce057c1398b61073619a40ba8221061e090c58042e784ea029c06289d1054e0b1c16682c90c0a1874111824319fa251c17b890484e709d4053801b054e0b1c17d8a3504e60b9c1678605092e18740cf8993123a043467f8ad685cf006c51a82fb079e09d4053847d018a0b1c111824306e623dc34483990336065c29f856701c6340c17388f3128a242c1988b4485cf09d435388a705d2240c477860705cd0ba61de8a8716a50b9e33b85a30bb20964556874d0fd627bc2e284210d9909ce00d8a3505f60f3c05389d1002a0a9c163801d04e60b3c111824302460dcc0cb8175061d09ce13a861d11f633da0afc2e704e5029e00d801514f20a9c163802110d216bc42586a102ea029c1668603061e0ba40af863c86e7264c48e8a091209057e05382a70036005453c8021109605d40af8b3a814f0dcc00d801514f2008430a8605058e0a9c4258175061621a41e78947119e05ec05383f1059233f44c9891d0446090c2d1890517f216e21b9c01b002a29e40108615058e0a9c42581750616233c062860506e624140c883bd1326269c5224373858e0a9c00d801514f20084425817510d216bc1218b8919f10cb611a890284c30dec32c837284370b2411082e706590646062815f0322086c13083bd0532181448e8aa118290bde1de86b508760bac60a836309be2452175c76f0dea269440f8aae85330b1c15382cf042a10f2130c0a7128e086e1308355058e0a9c00d801514f223dc40886a10042187416782150b9d0646053826102be006c00a8a79054e0b1c1aa80c5117a22e41de8331032223dc40886a105f60084551861d0f262a94167419184c2233a0afc5ad13a2006c00a8a79054e0d4400e830d04d6057c18782ea82bf006c00a8a79054e0d442d6826b0442090c13082c710220b340af84430baa12b431d82f70701057e0af819106a20a9c2d6826b0442090c18689d1058e006c00a8a79003a134c33a821b07f60e64054819d03e2048a0c8c2a70036005453c8b590322214a0afc2a7058e0b3413585ad018a1a9c4e8801b002a29e40af8b59104e008435085f714e22f442ea844d0975057e00d801514f20a9c1a885ad04d608841218261058e2044166830d13a200740cd819f0246086c1fd8399015212b45e885d5070a057c22480c6843709ac1c040a78532006c15382c702f60b3410d85ad0836105c25080a6904f2d642b842998036005453c82a702f6098416382c90486204411189d1059a3124302821b06a2031410481cd03f607cc63b81f7194201cc16983f307362c0c06d83890531190e07a854d0a0a1ab4412881f0ee61f04578429988d623fc4c288c9111625ec07a876b12a201742a68c8312d2245c3938298887b006c15382c7018a0b340bd85cf0c860a9c1118243059a0bec4828947077a2f4c315843d16aa0f3c205882715e92f4e2ef8bd096770a9c16382cd0036005453c8cf710d1190e153801b058e0b340bd823f0b9e23ec10c8cf716c21a8421e80a68b9f08642ed85cf0c861a02062c2c7054e006c00a8a79018a2f4c16782cd0446085410c8243047e0bec0bd830f11ee05d418686890d3e0e6c48f890711a225241e78a351a1a19e40cb899501c6176c57985cf16761da2680c5131315031600a801b14f2031468089969a1f125c0cd40c5818a265a686c3db1411) (ReplayFast.packedGroup 6 0x32b41368c771789071e24086a70942178434086d3149225c44c48c911186071c0f18434838f099456e84f70bc20d2c21681c70975128624080031261120633b8075065b000c46680d79882261a021c0d706a21fe2001c32d000609d433b84a10b9e1204284804318361a0a021c6770cf212042848043123a1b7451f40438cee120428483550e5e1a0c4f286dd0bae010c67f8547125a14fc1d9858e890312a424089868b9f19dc4a28941128e176c4f2458f8cb2156e3b6835a8a8f142426386550cb22c1c27580e3085e28f2250c67700060cb426f84a08087142465f83f10b8e010a250c4a11289137e2ef8a48882b10541c144a1930e265436b8a0487ab1334314432d800619dc1ea8945128224fc287894714fe252407a8275029a195c32c823506be1dc419687c317ce250a1eac0030cee0f5460d84a087ab19dc1ea827506aa195c32c84df132e26244c080f519fe0d7c3b8829d0f862f9c4c744df8dba24e225dcc2b070912b64ec835e87ab0f5436b84a18c12261a240c93913110f5636b85df0d01062e0678173143a04ba005c4c71311000e00186770316002c4c6429d8bbe30fa0c5c18b077a000c33c8659046a0d6c37a8795103e086c5a48c450c1a0a744c2886512aa25b448c8bd707aa143c292854512be131c4be429d96920a744a8886112d226241ea86db18a615144bd429d8a8e0a72196c4430b3d0a765a4897312ba21ac1ea85df0a8a27944c0418b8006062c4c8829d0659062e33b8481000626344c3850d031512060018481093f143c28f89848903000c3d589850daa2b9a21acb7b12590cb65fd899683171b5433f85df00172be44c940038cee002c2818505000601ee03a897e8007128400585050a06161433c8677065a14fc001818b00f6131c4c5856d1155062e23c855f0b9d01ee24084bb0ada262c25689948007078c32c80ed0776305c363800306ba0f7411682330ee21bd43ed86f90fb21e540c5858f08222f1c242849f04fa2fc402681528007196407683bb182e1b1c1ef81e30cf20d7c21a877106020c1c3ed86f90fb2062c2c7848509661ed43d9871f0e12000c03d44bb890222bc45584ad8886257a196c00b0a0612840f1832d0cee002c28184a1098e12b44c3432d8cee13ac276842f086e038c570892d190e0cb43d584ad931629fc4c4432d86aa195432c832d132a0d7c3b789a50b7a16ec3028cfb0da61ae2250c15f077a002c282850303c6161433c84a10a7e15442a18553095a1bd43ca881f08e210445e38bd512ce24b418083cf07be31140408bbd114a029c25d895110c225a41ea44bb960e041c08c87f90852010a256c659139112861de827b8ca619643588825046a312a005c2350015084e39a81728017078c33b827b0016084c07180f501da10d41d3892d077a0ee425d84df08f21a8425084ad0ada22ac45788b10a1229fa256c97111c6238435d44a18d42265447689970b5618da240c91f122a15b444d44358cb22bd4208421383c609ec005865906be1dc437a87db0fb21e545cc8359171e103c1ee83df0d8e1bec233821284f7196402e80f102ba27741af400b860e0bfc18081e30caa002c24083bd07760e9c203827b0afe10d4241847f094203d407285bd0fd21f9c3ec84ac8943195432c835f0ede26942de44878886300a21ac1e306020bfc183800b09020ef41d3840704f615fc22d86570cb212841af87710ede1f6c3e189a51732057424386ef04fe1e7c21a44a1925a116c33c80e301ea039425d853f0b261f7437e8b990dde0264387871f0eba04bc250845f84f2056a13dc45f0cee196423387d30fba1f544f787730dfa1f84367835f1732160407a80e50ffa1fec3cf8757094209ec21a448183c619641ad87710dea1f643ca89670d8e119e2c684810b21002e18382ff03c61964005835b0ee21bd43ed87d90f2a2e645c7896707be1b1c37d82138b221ec4259400b860e0bfc18081e30cf219dc32b86550cb20ef41dd83a7080e24b4109835f0ed21dc43b789ef0fb61f0c3ec89a51732055c0ae812704fe002c233855b19ce14fc2ea857b0b7218142fb898b132a143c3c645f78d3e1afa2eac6550d9e17b42dc455b8baa15fc0d285910ab612cc3d687ca8bab2e3c1d086fb0f961ec42ad8b9680172e3c2ea857f075e1bbc00585eb8e3e04ba2eac5910d9e12cc2c087550f61084e49686770caa196407180f501ca12ec29f84df0bd61754301858d0fa61f744f786fd0d9e2e642fb858104f21ff43fd86e90eae084a301c57d0afe0ebc452886f0ada21722fbc6770cae194c5cc815b075e16343e987d513de1b3c5ee85810e321fec0d5873102e117564a888a1129a29d44b044df89be173e4c188b30ad615844bc44df8d3e137c4b888e3144e260226fc56d0abe15a43e344bb89761a7c35e89710da62c1c4c444bb93162c1c4c144ad971e1bf45cc86790dde0e8437d80990e1e1c7c3e587b10eba04bc0ad8279094212cc2c985910afa156a250c6550cb2117422f86e504270a8c10944358caa10d2238c3d708e1124637e879b070a0e0409383cf02b6103c02d8c7488fb0d2c1c24471874e1032229c5e113e5112636b86ba887b1b54341437b84920dea21dc117010a06721e2c3c5139d03de07b836287f7043453e43998e822154075835c86f704441b6415f92ea1794524815e86e7))) (q (ReplayFast.packedGroup 6 0x744268219042e134a034c069043b148c587406980d2148c38a868280d301a44db821d18de1b824a5c10f0ada13b426488e10a5d08760348523043a252a4f8c40d0f221e4c4f781f9151e0d6a4a5c94b136d14be08789f0843b04ec263852f1842040c10e8a7080d3148c342852300d22c32553cb830d0501a629186850bbe01a4552c68312971b4c4c440698d061b4c342813b024a01a4334892d01c611340b581cd15c22412334c13b0cd11c664a584ed0abe1c6229dc343027629a4334832b0202044421445378686288c34f8365003a00542d682170a6e134e33a83a30a76134a54bc3bb186a29e64128a758f361dcc07b422d877208b452a8a2c8a6f04ec334832b0851076e29b839e81ef0eec0e780e981ee0cdc07441cf97aa073c20681db082129c609d84c714c230f41c143fd8c8a239210ec69f069604ec263847d195a2e4410e89ea85eb168c2ec82f484cf0f0c4e18c34824b0d2c09d8cad12b611f41c1801d002a099c10a83fd0152014c1b2812480d304ec3348a6902d201a41274a69827605a40b380bb0c2927c62b688dd0d7d14be09d89f1098e111e27d84ed09de14bc2238583037e0592532c0b50b2116262c4840c94c715f45cd4a618ce6093c56a49a9935211c2101c1bd04060ffa52fc6cb194618b41d746c38cb61b0c2e14a4d8da6333430d869b0d3a1b042b787c692b70d2c23e895b0705291e0fc89a116b528fe66688b092f30c044bc4a3d86960e741c082ed85da334251dc51d146b144c4bd41e78816103418381e687a71a5c19983a708e20f4c0d181e707ae02cc20548f7881e119c2c883070dc5014e02988f6946707745d3840d033a23c2513ca271466234c1df8898946728b41dd8896945b0ee4180840a944f102c206830103ba225a511c343195a1a7c53e8a1d820204445c841db860e29b20e7c1cf03b61bba07bc74101ed28262c684670a821e7207bc0f706b527963778a6d05fe103a4eeca63120e0f0446949d9916e0ef446849d183aa16324e7cbdf1086241a4dec69f0d7526b605580a89353286454e49a781fe042c400497988161e443c989ef03f22a3c4e74629899218a24bac3bd06e6183c331875492d70c045584963845a258a066c68b077a153435888250ee620644f7835b06c6033419a80fb0dca1ba43878a6d0afe2c824b1ca9d143219123c2c69706660e9c1eb83910f0a1e043a386f50f2220ac1ad8bd5081a0fa43a08cd292bf1e445d3481b97862fba363c6850d06176c370465383c6194c282854d137e1b1c40d4481869e133c0a0848101c1252e34d8c2284d716b41354939800623fa49ac17701c124ae00b8021125509b623d826c882b0994190829484f72bfc35741ef83fa07bc054400384f618240018ae5111509ee13d8405126a19dc60d406d870610541fb806d02d524d613d87ab094d24c609d8a6a826b04d40b4492b803e1ffa33fc5130cfd248e21c84ee8ba315b4630426b84d61742101c09d0405233603688cc91ef01b405448cd83e205b245dc6770cf2246a453c679122d21a633c887a84f709ec0018869114e144c52148a7800621a428780031912214a434c85f111612ae2918c88853b0774570427b84f612ac290829d0d05171e55b85c715a90a7613d86db0cee264c13d86db053a2622425c13b10d22792255c00310a6222c28688910db628fa13dc27b0d0612ac289889d10bd12ae001885304f612ac445427b8006212c370827b0b1f214c42f8513186d09ee42586e10bb6229c2c78acf0bb627cc4c588c9130a25ec2a6827a8b1f176c001888d1126222c4f2858e914f000c4528acf13160ef425448a594ca21fa425c6d31096228e33b89929097212c44ec52300e921a62638c7f1842171c1278ab690bf19dc4c348538cee223a425c0031019163e444854d16a2163a421c35510862f3c1de89209087210c4a4419d833a0eec1d3889c90870e9c49a401b8032004400d8871093a1fda408c93f077a260a3f3c93f074e24aa159c5630ade0aca0cec9210762227a05cc199033a06ec05c820484d3131c2838268849f0d3c127453d899a14f23e5c017003e00843e747c7803e005c01088068f5b12cc2c5479f88f6007c01084268edb10e4213475585d60d6a397c05500b213f21c3c05500ae0e1a38cc5690b391c2611d82351169057e63684f8818f057c06340a782be029a013c15f004d1be60af8a2c8d73057c40846b582be2742344c15f154d0c860af83208d03057c65d466982be30ba32cc15f18ed0c4e0af83128caf057c5d1465582be2f1200bc15f002d007e0af801e80ef057c03b463d82be217a31dc15f148d05ee0af817a8043057c010463982be228a1fbc15f07ed18de0af8a6886ff057c1bf430f82be0c3a30ac15f1465180e0af8b1a8bab057c53045cf82be29c22a3c15f147502a60af80a883db057c0f644bb93520d6a250cb27123d120636884fa886b298c4a483c711b10cb664688b3077a227a136c15f16aa217c00b8b90838f03d45684035806a13ca001c0030cf2248c24040038cee0cb4240851f04da000c13281c70902143c07a84810a06195c32989851316153424e8a9712820ecc65f892c84db000c24085e11492258a001c15f038e120428180030cae194c46488cb11a2142446380f50a9a2a5c1de83c907660f1c45e8895117622d41a58cbf07e2) (q (ReplayFast.packedGroup 6 0xc320c1c39d03060e8a051c33107b6028c11288e48147174434f856d0d7e125405184c9037a185c23d452f808601a448b41bd814614bc35a81bd099210ac30f8617002d010e01b852300860b16263872f022a13bc1b689e106ce01141a38426808700dc2918a77098e01a402188ef07b6121c3c889b113de14dc1628902890f22642438a328a6f26c429b8b2b058d121e34f8ace81d30f6c685404380d2148c01b804314ee03a422388af14fe22c2223c3db098e07741dd840d0f221e4c4d881f917c6268c09380e3088e13f217bc5ad0d3103a61ed8b370eee26c40fc8791144e03a4369861b137a24b45198829153903a6458886b12ba25cc07b404394ee226c1dd8911121a21242638a750fd203a42698043123629fc48e4043846a1a7c2d185d90b76296c2178ce909de040c0898043140e1fe2074ca7711360eec0ee80e912360bdc2bd848681d3243453b889b07762124206879303f203a43ac87910f02244453a88330fd2131c17b857b0fde1e943fc82090aae1a6449686970666258c1c786cb19462d1a34cc35113d5155e2d78ce9046a17645b142f7846a27c2133c1dd04cd0b16527844305ed00de01b821c84ef1da457940378d4e00dc2918947118629ba01bc523161e00dc2918aa6844f130c096407b81d60b1201bc523006e155c587807b0af61a644bd8785044e1a1413b8b328f0b0f6c56a879113622f8c59b81270f1a25fa34cc07b07b6077417382270f9209de2bd83db030a096448289890fde09dc27f80590d3224b44d98ba684ef06140938055058e1a644d8895f125901ee1ed827715aa1e4429b807a84ef09dc11387850f9301d44c9478587b6096429b81690f2224144968ae90dcf0d1447586c386ce28940808111004509de1ed81dd06620eec44189f104ee112a34cc69f068a28741b28219042e19d41ce83a3099a060e0e18180806f148c01b8183161d19160888b7c83072b8c3414037806e08720b4c697050a27a436640378a461a9c01b81ac821b1af467786bb0ac6184c38640378aae148c01b857b02d2060c496810d1549089e3698682821b0ce41ed87ef044e26c43c886450d320434612836d0d060d1c3698023049623aa34cc8d3120a1b4c66685f192f21b9a113c32f15663094581418382d21a7c34c4169806e15fc2be84a30aae0f6c0a6833102d224b434b8a2310661b2c0c18a710c6a2afc55982270cce108c2618b6d0f09089e2f88581100a0ba411a89a883070e9c34b83db066208943bb89b103f21d1c3c88b0b018a0e441c78bd501d6089c2f9818282d30f6c19882250a4601a434f89090d3e0f6c19882250af605a42108a7f0bbe110c47584f9014e19bc137442191d233344c94169846a0cc412c8b370bb2168c3bb877b03f21f843a28af30d862d0c39f40378aae0f6c2918421125a0ce434b86cd10661dfc31a8ab3024e288c581810d06da08bc1b38169068e00dc44e87c89607240c53f89048843155c34f84210d330c2c48284dd8da631ec35e86bb0ac6184c34c44218a46108426e49099212239226ec69f09ba24266668988837b1a7c07f835302ee2ff41d182a9054a06f40cb8199010e158c00f48df91d61b4c35e86bb0ac6184c41b470986a605dc663801e89bb0f6c48488e488430f6c48483550d3e10843848ccd19fe137458147098e1213744748a7f11d510861aa869f11be333467f895d10d625cc2108b038f56264a46fc3db12121c2446d884111be10843d588e887331a2c2a686b1104a1e6c5ea87730dde0e64066455780d2155c50f4b019582247257fc69f05520afc15986be95831b4c56086bc95eb333448e499989862c5a47bc25916d11d9605a871581321d9418442e7877603e4173840c8b430f6c2ec85a3156626643198aad046e0c1c2d045c39442011422a4237846e1c52197c32f0ce62cb41bb42f7824e0bda26ec5d9166e168c3bb81f90fc22bcc26e85ba88430f6c12c85d9166e168c3bb877b0efa26c43bc89a10fc21d143ec8791105a29142dd85c50b8607542f6843108410bde130837704a6197c54786cb0af618ac17b41db8f1a293c368867303b5162e058859283ab1b34367865d0d261a5431988f703aa162a50ec3450d3e28741b349b393660a12574c301077e102a573c0e319d5270e1e189c295ab07745d3840f125a0c0434f88e3199a2602567ca271563333448242e983aa0ba24e1c9c316912abe59886ca94e30134027826094cb0c0405e4a51877a316a516cceb12490cf6412879b0679288e1d38c5a844b0ee41128a2c93b71a4c3d341bd837a10024bcc56f1769162e0f28717184e20ec2c5847f09c10cf61808c3286770d144f542878fd626c41ed8259156614dc163899906760cf40d98633025a1c7439082870dc924d635e8cef0d76158c30988c492130ee44bc40b38166299238ac4330b7519a60bb8bfd0cd6038229bc9b113de3062269c3db07ae2422143c3a1060e0a1a25dc4cf126911361528cd080d3148c521806884830d0c038844d022a05a41b48ccb00aa0904657842709dd1136080813302d10ffe2f38a508147043c584405780aa015c05080a3070e11f41ff43fb99221a0a092c65f0cb612ea034c5230d0a1a0c4ed8069024a080e1a18ae8824b148c03486830da60fec09289890d0a04ec33489ed089a080c0b54125868614dc511869f024a) (ReplayFast.packedGroup 6 0x8a607a835f190208a21d2c1e316f624b434f822d199a25cc4ae886b0a0a03d41aa89a1053a2d2c111835719fe08ac11e8297123a280c0948a850dd21bc412d83178f5220ec21884e6852f1a7c02b85cf01060c5c16888e10ac605e414b819a853b07e4173835f0a7e2a3c2fb857b11c20f544c4428f8bc20994147422d8772078c5bd892d0d3e237a0eecad1011a057207bc0a3074e08b41ed887b07ae24b41a5869f079e20d44408885073e05bc14e8b55074a21cc2e481dd0a9e0624445873b0e721bd43c980f707f90e9634f837b02f224aa14ec877053a21cc2e481dd12d6111a14ec3d7078a24b2116c22d01460e9443e829d10e622443698ccd0c361b042b78886853b172414e43a5845a028c1d2422d814621dc116887d12c6111e43a8adf112108b60518877078a21cc2e4822d0847222c1fecc4110e90f1634f88910da631ec35e86bb0ac6184c49543a781460ee443b83a7125a0e9634f8ccd11210a5e05d829686f715bc30f86be852f17a414b42e783f2315a14ac1e319ce0bdc32e820c84ef2a4c0ae425d8d2626c44f783750d9618b412e425b8d260f6c31886cb10661e6c3bf8b1f081d08fe1ed87690ee21bd44d887db0f2a0dd40ae840f05aa2a4c11cc2790e2908a6547857f034902ce0f186f50f2a103c3b887d90ed227bc2a0854b0a0a1b34367869305b202cc5c341b5836a1c7c113c12f066e09da106c2e90d9507c6113820b05aa2a120d2c19d0d9604bc16c8b66833b1a4c0b2c83b0e4604ba046c665066a0cdc56184330dca1c0c38e8063011a04ba09ac423083e253456188808263141407a81e305ee279438f81310f8a3394578812f0ee21f6c0e341318ee61bf4640812f038d04b6026885d038e20d207ec9cd0c1e3302051c0a3006e31044c240eb951a2732074c4c9183d028e05180370a3a290a062c23904521b92051c0a3033a00dc4bd85130d061a142f386e081470f1401b819d00d2111c09880a3074a0f6c01b80c50a9a0ef41fe40c587b60b9c459898b142a01c42f486e1018a0ffc123823f134e04d440040c592ee21bc4b083db11da10d4075823b136203140b086f504a61e5414a82fb0815028e01b80a303e20dea017c54d1692208c3ec82f7103e1f045df83db0d1620644f786cb043a20943cd89b114e22a8c0f282d901fa1c3c3328ba915f600bc27040a3833a01a401b844702620f6c0a6833105ce04b4345854d04b60ef45a482770ab6206440f8823136227bc051816501d21f043ec8a7117c6087457d820d01f60692173c1dd05cd04b60ce898b033a22cc4388069006e111c0988a1500e217a4370812d07fe091c11f89a7026a2902096c5e900e228544bb886f12c20d541ed814d11da277409680eb085e26c458e81610c8e2d32096c97710de25841aa83db11da2774075823b136203140968be288971f8c3e0866109c1111e2898503029a245c680837b04b715341ed8331077a218413b896912a22d2440c8825104626c44f7879b0ee61f645f1816103ca30144d180fb04b50dee47f8a2b06f6286c3e743fd96920fee40c882513de1e6c2c48b20833b06740f8897a833b06741e2c1f112810e966548a2b14360dec2ee4225988222aa0cec037033a286c515837b0852148c03885e91441067609883db006e06740ee82e71951067629181f1115600dc5098c89088a01a403885e915fa115c246819d097907c66208036825b1dc437a87c30f2a089409640b3812615fc05940fd86ea03f41bb40eb8ed21e444d18c0501d607c20b2c4bf0cba0592074c33113a603a217bc57f13a10ba6207859305b21d92096c40b180a0c1417e8b67025909de075899884b70694096825b16cd02ce10e883b0ece0ba420780b3061107960f2840f016a164a113c0fb180103f610e80fd09c6197411386cb0e420b841d040fd843a032c096871d0e421c6c1d080fd05c200bc557422581d613920d2c6f10dd61b94390812d012602340d2894f0d2620ea10ec4a509461b3a0f8c3b90ed21e444d180c5081603ec114830505fa26aa0cec1f1119a03fc0a5413180d2326c01b404383ba0efc20640378a462c3c35380370a460fea01cc1970332021c15e817f0ae100de10e8043128200dc02188bd00d2242c29184c7058a23cc01c83cf07ca248434f813101c6040c08987f706a21a6417b821f128a0e9455c86d1087e300a098c4c7160e157c2b4859d044a1e943fb81310b061fba01cc043117a01a42918037058a23cc53b84c7121600e4071810302261fdc0ce84c705ee251429b82768073010c45e80690a4600dc16288f314ee131c4858039033b24840ce869702ca1da460a4165936227bc682881c80732c1c2af85690b3a01a416288f314ee227c48580390ed20cc41e2816511b108962d7869882cb1a6c66689468073131c2778069121626c429b881d128a049c38c82f709f60d4c2c187f7037e00e40b241bd99d6134a021c52300862c3a051c9610d161092021c069008622e401b8523119229dc1628895088e22da021c043006e01a405181bd125a134c48b822511fe045452c836d13c20c3612587ce844b08944c385df13e5089619c8ab313621e441fe41bd91fe045467540a3808600dc29180690a5e028c0de892d074e0f6c45581dd0896262412c8a7f130d06f619883db044a252c47240a381460f6c45583bb19e2))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc437850501ea01bc459854f148e1e4c39381cf01ee071a037c49d01ea078c4b5806f11d900a6007807b03c62dec496849d132e006c1aa832d086a00a41e783db123e0d2c5aa806f13b2179c18c81d5085a32ac1c08bff04ca321c31f861d096e192a037c235093a0f6c48f81e316f624b44cb850501ea01bc05583590b9e1c9c64381f913420b9c30e808706be14fc3328ac3085e12d2037c49d07b60f741ef81e312ee21bc4b0850501ea29b438f808d06be2864037408d90de2584062406f8e2e03d41af87690ee21f6c3ec81c70262152c41d8c270b4a03340974029801e0cb403d81e316f624b421a83b9093a265c4bb886f12c2006c28280f506aa028c08689d90bce0c64046822306ae01bc2508a03047e04a40498c8501661c5412d82d5102e1ddc3be877913421f6c3ec882d02ba0a54014883b04561bc2059c0f50a0a078c24e89970bce0c641118093140604a44bb886f12c22a4c0ae872513620dd4105823d0dca1bc43a5823881271e443ca89b10e520dd40ae825300b60a42037c32d086a075403783fe811b12744cb85e703c62dec49680a712ee21bc4b0850501ea023448f81d5195602ac40080c90166024c3c9879503f2268439481dd06bd024e049849d12c221bc4bb808d0a0a03d41aa8c8505b206941af87690ee227bc3ed87c30fb21b2c0e3819d052906960f1850501ea197c365883310561bf44d081dc816712744b0886f12ee141407a8355034a15fc1198c8506121d8c12e835f0ee21f6c3e187d901660bda12ec5050cca2a3c42a882b0866329a046c0f5011a27120eac0a70b9e10b464380a9145e29cc123813d1001069624e897710de03d41aa86ef0df61c7c3b08309190a1e4c3ca81f90e5227141af81c7066e04ba086c49d12ee21bc4b081e30a0a03d41aa810d05fe32143c887930f2a27bc394815d00ba08d44d08b4b03f20b9c1af854b0cbe215436586310f5104361aa80f50a0a0694086857f046a03d411981d4847f04ac50142338f221e4c4f781f9151e0d7a0eac49d12ee21bc4b081e30a0a03d4119835f0ed21dc44f787c30fb21b343678b4b03aa119c4ed42338a0a197c0628a8f141a1ed4418854b1725043611a835501ea14140d2849d12ee25840f1810d066227143b4877113621f6c295822780ba05720d2c30706b22aec642410d893a25dc437896103c6141407a86ef021a1e4c0fc80c506bd043624e886f12ee1c5c377896103c6141407a8355190a03141af87690ee227bc3ed87d9038e04c42a5883b034a309c2d280cd89860c7a062c0f50cca215402e843302ba2b64561407b8146223444988a5112201ec1e783db07be0f7443d80c50bce015c06683d71259033612f888b106a2204442834b085a0e0c5ae814101520c4c3ff80ab00ca275406640c58a9a2d24412879b106a2204442887518b2043203dc54d1692208c3ec881f0f8220943cd881913de1a2c41a8881110a2c84365857f044e09d41fd840b00f6079416c80cd0e1e1bec3b080c50611089e2a68b49103227bc590857f10461f64412879b106a2204442887517aa0fec0f2810c840f07e4543835d0a8a2eb2086c0cd04660e62046c0f503c61414501812b066208fa007c0a30d4e0234444897d03c625c44c0810d125a1f9c34b83d7066611c43c887930f0227bc0fc8a910d960b742f9894d10ba2c2c54e822b047a039411d800e821b25f408688a9077603b434f81e3199a238c4b589af118d043634f810c811b02340dac6a7192204d64c785e5194904b63e28773138903de38f8226811b02341ef83db079e03dc0f18b7b125a1a7c28280f50146081c09a822d148e1e4c39387d5082204b40da8ad0845b14fc2a78ae30d7904d634f80f5026a08b43938ad1024e2ad4580422d83f208a2113c54f044d08a611d8aa8840f02341ed83cf01ee078c5bd892d0d3e0eec1dc8207026b1a7c580869f069604d41cf88eb02f21b4c63d8a110ebd04d634f837b014e0d2c5aa839f02f209b2046c0f701460234018c1e30a0a03d42068c170f221e4c3ca865f0cca0cc419a833713de07e44d087290d9a2b0c5548135025a2b442bf80311535023607b81e316f624b434f83bb07720234103ca3f112d07c61128894811b03dc0f18b7b125a1a7c28280f5045a33344ae8973045220cc415879b0ee61bf43bf840f15a20574549808d123a0cc41ba81f11389023634f8ccd12ba21ac1aa836f05d21f844d0850501ea0b9c1af853f0cc602342fb827f040d08a60f1850501ea08a412e87930e4e09da12ec229011e078c5bd892d0d3e08b4666897312ba21ac28280f506aa268414e8b4b04460d5c67f8235045608f414b891d140604a437486f10dca1d2c11c879104ba0c5a11cc08f03c61414549815d0e4a1ca412e87d710760792114c1e316f624b434f822d199a25cc43583b90a0a03d41d287930eee1c9c2078ad102ba08a448e833102560dd416a82388453078c5bd892d0d3e33341aa822905d3088c14b8cfe84530dbc0f185050faa03d4393815d15a21e4c2078b7b125a1a7c666897312ba21ac11483a70f8a1dcc1af865f066e2a3c365857f034a0ba21d3c1e316f624b434f8ccd119e0d2c28287d50f2625cc43582950a7e17dc4708179052e0afc1d1422983c6103c17f827f026214fc2a585f70c0a08a43b789a50b72196c2d283af0d99) (q (ReplayFast.packedGroup 6 0x1f544d08af68067073c57383450d3e013c1b3803314562fdc1b280410f1e035406c8c8b07460aac19d403383c614140a980330fa61f743ea89b113de1bf44d0821d02ba139c57b841f03bd00ce0f18505171e164c019819083bf00ac36582d90dde1c3c382813100c500ce28282ff0e2e1c3c3dc84b308ba2e5423f84850f7a1f1401989b10339013e0e783450d3e29f442680570082013c5158c2d1722034c06a80d908fa0e8c19d86010649013e53e884d00822b9c0f1850503be1f4c3ee87d513de1e6c37e89a1043a259c0ae84e715ee00ac50686cb0af6013c16c870083bf29f4426804115ce1a7c0f18505171e16342bd804d12ce0644027c38b0d4e0bfc1d08789079a0614090801d01a6036423e895b0676254c2e5850113110136282859314c61e443c9879513de268439481c680970134025804f0ee907760f1857f05ee04ac50687d30cbe266a0e7c34503c6141420787910f261e543cc89ef13421ca43ec82f70b26073c05889cb02b9075607380f3043a0a0412a83710dd21ea434985a50d96199c2f684db0b79073e282859314c60d144e581c78a0a2e6410e81a589ce2e5420f80f0833b054c0988191916a3334467415395ea23520a7c2570502053c130415191aa2bfc44d4131975214aa096c3bf082227040c4409f8d7a1a7c04f412382462e7c38a41238d2e1a4c34a83cd0f161eba086cb8f0b221b34259869314121eca07bc47f0906112a078c4b30f661ec43ce86fb0d262f32062cca9116d01ee015807a816f003c5bb89048127241436985f109b902060698c0715b9006e0518814801f028c007887f127624dc427894310a224fc07a8505003625242a68b15065a10d442183c70102088c1ab80b7079e251c11a822b047a22f418a8a2f0126181416582d1101e0214351817910ae0e7a049c54d0d1614145f286ad190616cc2188819103e1c9c3ea831f0f8201ec04984c10986078437286f10e1e1ebc17182db0be902de28289490a9a2c541ab8223065a210c21a80a7078e03d442789371276251c11a88bd062a28bc115823d016e181430382cb05a2203c04285250fee032440940b78a9a1a2c282884f126e24ec5f286ad190625042d984311032207c39387d510560c7c3e0807b0d961b3428784bf0982130c0f081d30af613e437886e508861ebc387862f12890206051894310fe14144a4854d162a0cb44218435014e0f1c1d9868b01ea214442789371276190c17387770faa20ac04088bd128e0c542f380b7079e024c303860d019a031416983eb12160d2c4a0838316ba05040548cab0fed033607a85050a9a0b9c3ea81e10b161daa062ca0107de04b45a540b78bce1814345884f126e1b2c366862b0bda250432584af0b26078430683af0c660b844a2881709ee242a040c0a310fe03d44a1850512921534173882b0faa1d3c393868b0c86213c49b893b06b2020404986070c1a02cc16b82df19b20a04141857d00ba16d43d484e710aa12b2059c717075e1ee43d640938afe069c327408181ea14142a682e70e4e0d64415868b0c86213c49b86cb0d9a18ac2f6857b128218341d7850f0c66126c4a2403380ba00ca00dc00f0d4e006a03dc5050b2605740588b950966018c38387b88037251c46185e508122502007c0a3001e006c444897d1022260c0f1807b079e0f6c1eb8915125a260404982230102231c059823b11c502ce1a58383024e0ffc02d80b3115203b461a872d02a502ce1a58b55145e31343864093911225f41aa8811130601ec1ed891507ae24b41a583dd07be0f3c4b2894d10ba0204463842d0706024c37a8795103e31cc61a821b16920bec45486050a7e15442a180b711c602cc14480d3024502de30581908167259442e8715015602e40ba837e81270f6c48a83d7079e22244b2894d10ba055453680ab06fe2d744bd40818102260a03ec68b03c605541b1870b14da03c45e3830700be1e443c9879713ea27bc4dc8b4918ba154430585ed00fa1b242c380b6811b1bd440f8cd480f71a2c4b2894d10ba259c1ec87910f2615f44f781f913721b2c10d8b490bda122c3d481550f5208ac11e881310aa039460b401b801e01ec00d8991131e02341e783db07ae24644968093044608d446580b30476239a059c34b0706049c1de80f507fe016c05988ad056a15640a98a870e4d02ce1a58b55145e31343e3409387b624641eb892d06960f3c1de80f515521dc43ed809303be295c0578bb302a5024e1de86f5103e2d242a2821b09161da44f783dd07be1a2c432896d0e2e2f243e885ed08821b22046c3bd0d16263c432895512da03d404688cb01262aa40a889a30446198c48c80b311ce0c64147898d018a103420581df03a21c54651882b105e26e43a2821b0b6e31f2062c3bd0d161e443c989ef150e1b2c2aa862d047a081a059c3bd0452024e1de868b0ed21bd44f78795103e1b2c206840b04362d2416c81df03a2122c2f68545179102361de886512aa25b40148235155101be45682b5006315644e14029877a1a2c3b486f513de1e5440f86cb081a2f545e3821b16920744387848b0bda15143ce401b801e01ec051849d03c6006c4cb8b7b125a00a401883cf07b6247c1a5806f11a2179c216825f0706049c0e387270e5207e43ca898b155210445ae814104460bec0548cb7100101be1ef83db093a) (ReplayFast.packedGroup 6 0x103c3c887950f32013c4d889ef0e521f6429f854b043a05740ab86bd00ba049c369895d131214ac086850f02a50636675869f00562134020818d033b28ac56f81cf00450636071869f055e078c282808b0602103c3ca872902ae049c1a2884d070a010410a824c809f1e643ec81e30a0a013c026415383b6197c52f899282a3087429581310cbe253a01ec1e30a0a0c0420787990fb2298c3ca87510e521e4c3f0879113de1e6c025803d00be335c1408593024e094c12c84b103aa254454489588117233c44a86d3126900f628281dd03c6012c0798301081e1e443c98795136227bc4d08751043a053c3878bbf026100ae48e8ac11135003605b80a3001a0f3c1ed83d7125a1a7c1a28c8b073a00ac0c28ceb01aa00cc09088d504960d92015c3450d3e0e74645802b01aa00cc46a8b6117d500ce42680570082085c5c8402b868a29f40a8836a801b006c28280b7001e028c006853f0a9e022c0558033007a038c063802b1456054c3368c2d15be23aa0a9c53f0d7a08b43698123820a0782063c1e306b20c1c39482b6807b0e2c3538229007a08140ef81bf03721af411986d311d503063c085410a96153c07180f301ce136453e8b9d10761ea43748737067e05cc108408b8146003c00d80b7001a15042a5854f0a7e078c28286a7011600cc34b8225018209d4515819d013e325419c8b81009604ac09480c70f2226c43c089ef050a087436586cd05c2297c1d082130719031e0f1804b12ce103c063883310621dfc3ec8285171e0b5438a40c7843a048a060c69707161a9c051803d040206340828117018e1e444f7822b0182081405288fb064e1b4c2bc40c781460804015869703c6103c17d80c702a608ac41986fd0efe057413c828484571b342bd822b04661a7434d88e10d82195c369802284671afc66688e10a7a2622115cb7711d5031e426805704721a7434d88370d82031c3698b88844b028c00d80b7001e003429f854f011600cc0f18a7d0452054c0158339170204ac0ef81270d7e1af430286d311d6262447084cd044a0bfc6048abe844b1a5c2a0854b17961694112882b0fc21cfc26b85bc844b1a5c36586cd0c5a15ec5408420813f22840828117083900ce29f892d013e1a7c1a286d30d7e08b44758033014e0dac5f481e1822e008a0d2c895116a029c08281170f75022e051800f003602dc00680e3045229f426c80e701e615042a5854f0a7e078c282808b02a600ac02581df0d7a0694369897283bf19b41b341a586721a5c1198a9517b6333a045c53f125a027c34f83450da61afc1b580338d3e08b447582bf133a2382006c1e30a0a00cc4968697141a15f4006808b03222a4c0f081e483231e543cc87290fb2162c0ae408b8a0a078c04580e301de29f4114802b00be0c1c20787910f261e543cc879b13de26843f087290ea21f640ad85930962054c5df81d48057225445a88cf0da6333430d86c10d3a1a6c2b788c4801b00cc49681e30a0a08ac566800d1082012c41c884914fa2894117811700910036019892d03c608ac566840f0a0a1a5c506857f094600340c887d30fba1f544d889ef0dfa2684365815d02ae139c16c802b083e1bbc38f81a50e2a2a540a9c1530d3a1a6c41b8206834b0dbc672812e832300cc006892d03c608ac56685050d2e28342bd8191033a32545c081271456089464b822f08521f3c28784fe833b08a4515884d17ea01045f641918a0a078c2c98033001a24b4115840f0d2e28342bf84a3034a064445c871505b20b5436589e9050906460f1822b159a103c2828697141a15fc2be84a305fe1c5c1d087b90e6a064434e869b106e081c19c8b81025205cc0ef850503c61a5c506819d08ba12ca0c8c57f0946078c20782ff07421cd4566857d0a0a054c19c8b81025205cc0c881df80ba057439289b10f0227bc5c541a583c608ac56689670a0a1a5c506857f0afa128c1b78b7500ae279438f82390d3a1a6c41b81df025e2b44392872713de26840d241df94fa213402080c90242031c5bb8b88818f093447580c703bd08e64268a7d068608e400e8215048608644fe838511d619d436984f50d0508e6020824d172233340e7c1051161003649681e304562b342828697141a15fc2be84a301c603cc0738229001a1f4c3ea89b10f0227bc4d081cf0d95003628281e30b26038c53e80e701e624b4115840f05f62b3434b8a0d0afe128c0c8869d0d3620dc103800d0e2a225445a88c505a632f2006c33901ce03cc28281e30d2e28342bf857d09460bfc1d0873502e606740068465177e100c3c387c4833b0ce42bf84a30d2e2a543bb87790e8e1f84416838d14be11fc24185d90b7d06460c8823303c6103c0a98acd0afe15f425182ff13ca0e84387873502e60672119c8db199a25720cec7a1067215fc251819d17b21ba43bb877b0ef21d1c3a2882d071a16a402885d90b8908ae2828697141a15fc2be84a30f221e4c3ca879913621e044f789a10e521f643658b99009a038c07780f301ce073c114ca2b06da0d9c124824506921e3a0e7ca7d039e1a7434d8bbf106e081c54a8895119e23143698cb8840f226c48e82b303bf1b4c36041cf8d2e054c19c828505c21c3c0ce800d08ca100a019c1e30a0a073c573804f03be00cc05a80af07c10786505815c83bf1a7c4208ccd10d5013e2bf82f7141a))) (q (ReplayFast.packedGroup 6 0x1a2c20284d5001e003402181e30a0a26fc02e8a0d075a128c2bf892d068a28b41b280e3008202ac00281a5018e000402787dd18221bf417f8159011500165fb8a2b17d90006282854d03c6164c133805d0d1626fc516804101c628342be857f0946031c02d8c1105fe01ec0008005000e210441c8243045e1902055c8db0486027a047c1e30a0a1f4c3ee89b113de1e6c37e8c11011e0c1c17f8150811f03cc113405b8f2a1ca43c989a10f2227bc0f18505018e071a017c00f001a010c0518875005e0f3c1ed887b068627b41c0888b028209cc53e884d042a2e82017c0a3001a224c007804304ce21cc2a6805b10f6023c5a483fb005d023e1e08925145a039c43b405b86860d9453e8ba10486299443b404d82fe209a021c0a30086016c02689af1209013643c88b7011e0134482408f87ae0f6c1ee83df079e241c2a6868b0a0a1f743ea86fd0e9226844dc8ce50d620f0c203808e80b7010c1eb892d07b623bc1a583dd07be0f3c483854d0d16028c43c81e30a0a23e447a8845108e1b8405b8383085a097c09380ab0fba1f5437e89b915a2056c35880ef00b627741ff82470fea022c09e89ac8157078c28288f9108a211c47f8b5d015202ac03d40b787ae24b41ed88ef06960f741ef83cf03c6141447c88f5108a241c45b8383024e01343ee86fd19ae2b44077808a809b22dc1ee83df120e15340f1850511f221140268b49104a1e6c62c807a809b241c63488ff0af60f6c47783d7125a0f741ef81e30a0a143c026408f925a23bc1a581e30a0a23e447a8845011e335c045408f824e04bc1c4872104a60e8402f8280809b054c47c8845108e241c4ee83c31132029c09487f5061e021403d80ab0b9e02a435182a50d71010e483854d0d16028c43c81e30a0a23e4422805d11a6023c0268275016e164c25789050bce0c6432880c10c0a2cfc02140b7920e1a2c3e987dd0faa27bc3cd89b90d963214356862b05f6181448285e70c910136483868b10f226fc4e788b7016e03c402688ee81e321e428281e3120e153405b8593095e24143458a0d11fe0174469857f11f2211442380f7018203c418740f78a9a03da05bc879120e153434589bf075a14140f18a0d0afe270c47c88f5108a1f4c3ee89ef0f361b2c64282d9060e022a047c9070d16028c43c85050a9a078c47f89c3113226fc4e7805d11a623e442288470dc2023c2f380b711de143c469831904ea029c483868b10f2078c50688ff0afe15ec47c8845108e04343e987dd0faa26c44f7879b0dfa26e419786cb190a1ab416c86050e2a02bc0ae815b01c6049c25d82990fe9043618c82750d1628342bf857b0b2612bc0968c8503ca010c38a883310560b543bf89b904c21ab4093860509f6133c14c842a816f179c13a868b03c628342bf842d016e1f4c3ee89ef0f361b2c64282d90e2a02ac05480f1828629ca05bc42d06960c6413a868b03c6164c257812d008620cc41584911372099435686050c9618fc35082a918f2173a047c9070d1621e4282854d03c628342bf857d11f223d442288b7016e01343e987dd0faa26c44f7879b134226e43658c850d5a0c1c17f85ed02a228040798b8c809b241c34588790a0a15340f18a0d0afe15f447c88f5108a164c07887910f261e544d887eb13de1f844dc87510d961ab42f6848308d2200c2d08bdd0b02023c0a7804c81e321e428281e3120e15343458a0d0afe043205bc8b7120e1a2c43c85050a9a078c50689bf075a15fc4e188f911ea211405b87dd0f36321418382ff011502de483868b10f214142a681e3141a15fc2be88f911ea21142c981650f221e4c3ca89ef134226e43948ce50d5a120c05b808f01e1059643c850503c6241c2a6810d116d054e267814109f504b634587910f2627bc4dc86cb0d5a18ac529412986962a0c0a18a7a821b23e442280f7990a079417f807a816f14142a680b681cf029c5d040c18d161e443c989ef13722d3a05bca630b2601ec306860701621ea42f5815a8117153434585050e1e1cc403d87d30faa26844dc8ce50d5a05c430686070a5a280203dc7170f72153434585930966183407b8b2280bb1a2c1e089be80870bdc106400d801a06d201ecadf131d00ce17d898f0da6333430d869f0d3a1a6c360857316b2126432682f1055900ae662840e8037153c07783d703c6141401e8ada801b006c0f18505016e003401583cf07b60f5c4968c8b02de00cc077854f077e04b40c483010e761ce439487c10faa057403d84e680670d1434f839d191633ac06a803317d6085c1b2402b83c6141401580ef0a9e010c01ec191009d00ae0f1850500ba24b434b83a9081a1e443c987950f321e044f789a10e521f6410e83e914c600ac1b7834314fa21340718157024e062c1c28391072608543328341053e027c0b284e28057078c28283a9081a1e643ec8a630f2a1ca45cc86970f2227bc36583e9043a1e044d8802b067218d41428a9107220b8414f803d025205cc39a873707420644063808b107500f60f183a9081a1e443c0802b06722a4414f89b1050a083c34b89ef072214143cc87d914c61e543948b9907d2087407980e702e60304399803d0dd2022e45f8c4112a100ae015891d0d3a1a6c30c820680bb141434f834519d6038c0c6810d0116031c02e410d86ca01040ce405d8a0a078c025869f0602) (q (ReplayFast.packedGroup 6 0x265c01c8905077a03d4345895d12e621ac67e8cff06c61bd417580290f2a207c303860d07ba0f7c5e386b10a8a2f2a01cc68b007224b41eb803111622e24025403183ae00c201cc14d09aa00e4025c03d11d5010e0208022807b33f42d1837280732e244268a7d0082090c09080d312b500ce46789970d1633f401980010b0a2244435897312ba241467f852100720ef44ba88b111d607d401e81670276262201ec8b112e621ac44880e3021603fc1b180230ed21bd405387810f2a0f4c49640398d1629d44128004806729f41a18891022204040198ab7131100ce4268215004500ae035816c804b2be4482400d8daa2b22003c111020210aa002c3c313ad00060008007119600340028001000e232c20284d5001e2404051888d193a01ba006c03d1321001e00382310002101426a800f1202001c1118a17000200344c888e7080a13540078901000e088c4268919000a028c446892d004a29344c740258672135445682b500662b6c6058791130a26344d8863512ae0a12006c00111ce101426a800f1202001c111884d12320014051888d10ca219c4b6868b00de06145f4800d072e201c5888085125a0eb400d8b490d5e14fc302843b033e0b3c16882e50d11003620280a300022234002806f030a1a2c47384d5001e24040038223109a24644aa886512da029c49683ad0049001e20284d500020014006899114ca000420284d5001a2644003892d075a028c446800500de0614345800f12022554432896d00560e5c53e8919004b0ce4012801b9032006c4d88255050900ae00088e7080a13540068991000e24b41d680a3111a001403781850d16003c480895510ca25b41048243109a246419c801b004b2d2435785550a8a00943c889b10f02206c31a4025875a2554432896d16f22f545e386071401006e19c83ad0d16206441289b10f0227bc3cd8635157e0f8c548839116421b2c5e380cf0be614a42014007880a000400284d5001a2644532840509aa003c0008901068a028c4468005001a2644037818510ce239c053839714fa0dac48c824b100e05dc01c81cd00860094015853f000e006a015c177017232d407080870cd61344384402580021014051888d000a01bc26a800f12020d140c280a7072e29f41b5824b100e05dc012401b803600aa021c1270976261200dc157003628c4392400789aa00044338405001a028c4468005132201bc473800f120206140538397068a0dac125880702ee00e40e68a7d000e009623584bb027e02e4102809d0176030c200898f0a660094249863c800f10140518001111a03cc00284d5001a264403788e7014e003c4808345030a0e5c1b5824b100e032453e89190d1625544328043000e103c3c887930f2a26c44f789b90ea22c8436586ad029e2ab4303860d0b021e9c3fe87fb0a4e1ba45d485a70e85001e47380a7100e05dc06489190716264420280a3111a2554432886712da0bec17f8307009626e43568607000e0684200809d05de08140268198800f21944b6870f000e1d5c151404b8eee006c098812b0e1d010e20280a30002223400284d5001a264403780a7001e24041a28185072e0dac125880702ee29f4433866917fa0e6c05c86a3057a0a942b881970926123c0dd8149015202ec4c780258a1e179422c401b8eee1c9c22f8260800f2554432896d0e1e2f6446081311752169c388877a800b101426a800f000224041eb892f068a0f6c48c83cf109a27b453e83810082034c10a88068003101426a800f000e0314003840509aa003c0028907014621e4000801b004a024c44c40258a0a10140c280ef0a9e121c063804e8037031411883d711e21a7c55888d2800f0004111800706ca0db41a483470036045c2ee87ba803710140518043125a001c211801b03e1001e021806300ba24b400d805b0002088c1b2836d0ce60d241a380e319ba027c5c08127000e045c21487cf0a1e13f2003c1e30a0a012c0478b8f01c6031c0028001080a028c26a820102422c4c012853f152a001c5c2877c80c7010c496805b0002088c20280a300ba21ec19c8881106a1a5c1b2836d06920d1c5d087ff10e600941d58ba70f2226c43c089ef06ea18d41c883e900f1017649480008087010c000405b80020f5c4968043868a088c1b24005800a101426a800f11fe1a9c024402f880a0122003c505018e09f40278c10800b1a2c0008223000a001c64f89be800f0f5c50b892c800b1a9c20280a30009000620284d5001a0004024898a800b01244454001880a13540518005080a135400083d7125a0f7c1ed83cf0a9a1a2c007800d0086078c282805b0b26001c05a80b100c601ec017805c80c70d141b380e302ba1c9c39589a119061bdc34684e6800f14142a681e3171e0f7c1ed868b000e0f043588825103e1e6c37e87c118e62e64672830114da1c1438f812f15a2056c079806280f70d145fb836506ce232445c804104860e0c0a087ba800f1014003805d91ca01262878b0e800f0f5c496834506ca090c1b3804103c614145c783df07ba0f3c003838301a6012403d405b8a0a153434587d30fba1f544f786fd134226e45b88bbf19ca2d243568a2d01c62d2c56884e7025e122430386f2805f0f0435889bb18e5001e1ed8911109214140f183df07ba01ea000c40509aa028c000800594ce00ba000c2670a9a) (ReplayFast.packedGroup 6 0x29458740b38cde16b403740a595f2262201ec0c31316001c0a6884d068629f4020896f042a027c1388b6512f600f43e783c3045e22aa04fc34312de0294179891313d9003e2028939001e027a046cc3501da2d5a03dc79318b100f600086531309006e07189a2802325744358973007a247400d80b3011a004200dc95d10d625cc01e891d018e006c412801104363114306807a81772be405d40cf846a2a7205ec905131e33fc0f189a8816f24e405b408d877a323c11d80bd104a0bf4046879b03a2103201bc23b006d006e1ee83df077a323c11d8825011a1e6c3b9841102aa006a013c34b004e0e0a05cc0cf0666000c3458791084a02e2062c3bd0189034e28b84c71806165414d40cf83ae03b457040b986660f5c1de80030d161e443c9878113de07e44dc839116421efc10d8a4b035e14a407280b8819314dc0eb89f88177000433b80ba818f0ef43cd8773178e29b4062c1550e82039438940c3914e02de000897a804f036c013409f91fa24e4000404f809e13b2046cc8f060a2094377877302a9020e4a889690d160ef4430898519861e4c4b3401191d622c42b2801080fb0f741ef8235077a000c4b4895110c2023403e407b877a01ec53a8307104a15246284011814e027c33584cb0e7a008c0088119010a020a059c1d701da2954206409f89da30740838022811f168c52d406f983a2a7a027c4eb183a041c2134045823a04240114043920a27dc458403d98c600f201cc36d06ca0d1c5dc40378c1e317a018c045084d0036435895d12e61a2c1de804e800f00dc0068031000e00e40214069982a216c59b40398006101405189b70daa1b6c4cb4037801a00c40038043007200da02bc45301ad00e60018405014620846494037801a00c400380430006101405180370072010c00184050176028a01bc00d0062001c02180370062001c001840500ae028a01bc5a30b82010c34583bd00061014051803719fa25cc4ae886b119e33fc0058a5b009f14fc2b286b114f222c2021c405009e010c051404f8cee19e449c890300de23ba021c90500731b6c4db4007806200e4003403d8d160ef41ed8003182a027c3b48825106626c46228043009d00e60018001080a030a003c00d000e23f201bc5130a4224e40514031801a21e401888930006000405b888880671b4c62940318d4e00c42028b0f10f2000c00080b3111100c643c8003000232c4444400d811e01a420280c5006200cc00680a30cf222ec22988b8801b147408a800d10e200dc46840338a3a101435380390066028a01ccaf9189e233a01bcb0509da01c40b6859b142900c604780c50a3a01a42028275006200e401b82c5114d00c613a808f018a147403484050d4e00c401b80338d8e22ea018c58515f200c457c80ba8063023c0628115145a01a406385c10d1609d4047806919fa25cc4ae886b007a2474373803304b224b4206828507a20ce40188777030e1d1c1c840c7822a06f2062c355000e023c0348915080a19e4061c0a30183260436d8aed12f502ce02b889080d3030c1aa8007080a02cc1018983001a01a2059c355000e030c05984050d4e031428e82410182233a062c405118e12ac4bf8677014620844c040c3884602ce06180b306aa001c06280c7001a080c4bf897b0a2614ea063c355000e02cc06180c513062654037898a818b101433b80a3007300e4006899681870d5400380b31112224c05bc8910da6281444540b384ea0d5400384050d4e02dc05980c1807200dc2c78a3b0d8d02ce05b86a706aa001c20280b30dc228ec34140b3816602ee5b28992816f02cc1aa8007111202dc44740b9891617ba05bc6a7080a2d9428c86c68167101433b808f014600e405940b58bb2168c2dd87e50d6102ce1aa8007011e29f408a8980811f0d54003888918de224202bc6db1819001e0008677000e21e44828939016a240a003c0010cf219dc20280b700ae001c2c785db143e02ca003c34311222624003899280630ce412c8ab3011e26c401840b790d222ec453891d016b144c61d408383da067a003c13b0a260cac3428a69000e020a059c80d10a502c64f789b1035e06ac5478376811f19e404740798cf601e2055cbc10165027e0018a5081270e1c32a408f87ca05a2045c3c701f9020e28985c680f70eec67a40798bb223da037c5131095018e001847280bb146c3d2405b8a1a2fea027c00310390136001881680331a7c2244005878622c41e083ad11d600644994001800a000428f8a42800b0014000804b8a3e10f2021cc150ed226c40b0825707b633cc36686cb060e06cc06f40398db62b22002c00515f20002018c791009500a63bf8127058d009e1a58381147a0e6c350844d0649006e0e88bba80330d140538018800b00145b280008033048c588824b004600640bb8027196a066404380830baa1a8c00d40278aba159c00dc7090d42007a002c997119e00a4684891d07b6264c0028031116209644ae897310d61a2c01e85a311d6009c496828507a20ce400d8777136215542a2874717c21e44492868b1532068c2f74027845e0d14013836500860d9a002c25907b625cc435868b000216144488005125a05a414283d1136215643c88925009500161858039116223ac19e800480972f5420681a903cd00e61a286c280671e443ca8751050d00a646789930066)))) (q (q (ReplayFast.packedGroup 6 0x10e23c80730ce620fc277851713fd00fe08c88b10792031a01dc00b128e006c022839b009600ec020803f08de05f40218626807f002c4a3801b008a0e6c00a8905009604640098181038229ac4cb811911620f24302803e80970e6c044804b0ce620fc18d8535176d012e1ce866b01fd011600a8905079e04041f8805b1162046403f8b410096125c5db4015802a0d14022836b0496188a02dc91d132e135430283c9000a03b40564005800a2242021c1270591002e4a385fd0016006e06285690abe2eda005c5fd128e016c00d800b092e010a005c1190bfa022400584f080b717f4044834b07e203f402d4089892a188202dc013011213cc28e805a8113004c089805b87e217f465f8a6b064a01d402d82bb082d006e45889470036247201fc03f023a241201fc0c7123900d628489888037265c2fe86050c46188415282bf05760b0401f8a17120a0f245508497182a233c00d883f063600d433581010152202c20b405580aa0222069c05501a5032e02a80ca80db0154036404f80aa013a047c055011d026602a80988063015401840b380aa02ca037c05500dd04ce02a81ee81d70154075413180aa1be2097c0550d4904b602a832082530154340412780aa18ea092c055084d048e02a84748243015423b411f80aa10aa088c05502f5043602a846c821701541fb410580aa18da080c0550a8d02a602a80a881ff0c6c31040fd892e14cc5db40f794c204ec14940f3822e04140918083145103c64858b6b123903be0af84fc819717040654081913a0202019c5c1006500be2e0802e804f170401340b381660202075c415010103a62e08cfa81cf1eac04040e584de0202070ca4f0101037e221808081bb16b404040db8bc6020206bc5df010102862d5808080b31704222405590c6035c050805900aa143c30140d790c60004577885081ab00043fb40d380e204ec0648a3903dd033e1f8834b0739032e65f8a6b07e20d2c31c82ed026607cc55540c98a222cd2032c68b00c9031e07180ac818b1a7c67040c386660ecc1ad409f813e0d6a046c3c90119030662a8362817b0ccc1ca4081817a020205fc68f0a861ab205ecb6b1325022620d841907f21be2040c001128901b6040819a805b15ac21b85d28043000c1998b6e8023004417a40058042001401686dd00d328d4341402d8dba147453740118c1e1aca002c98109be1474467886d080a264c4c48a05098e230c02e868b005a24740088115160e001429f82f50c1e28da008c4c7119e241467f806900220f2421788b1021e13ba016c13b14c201b2002c8eb000a0db2010c405004200b462084a8805b147450286870bce2622010c4050bfe26042f3867f12f5007e03e802d07ca18d41428a910d96032c1058088802f11ec0108017003e109c21584ea81771d54092866304f502e61e380ea8093251c2f289410092102205bc6c5063d02b655089a2813f1bd404f40a58a12047449140a38fca0bd2024c9470da6311c0248940813f207c61a4099898e19d41a3806e811f151c5af40818cb20a9466f4033868600cc4b7407d87ce0e3c16e86ca80f7175c52440758a1230a2039c6a1030501961988b2e80b706ec0a3404f83fe07bc051404b8ac22162023ca4b138e1efa021c561176d00f647088370c2623aa01ac065048e011a019c09f04e100a60d380ac801f25a44a88861140100365b8868b12ed001e3508cc6800b092c50d80828003001462080010a32290c002400181860014003814d189e000406e8265016e0d0c11789fc8003217c0008c99000b00145bb88cf0066001c0a68029001e00d46338443087e00145bb84c70a3224741ed891d001a264a01ac0330f56001c014800500662ddc0078519029a00d401e80bd125900f6263872f069627ac01e856d04d217dc02785f9014e189201ec34b0d3e00f42d8801d002a087c08f80e9030500f61a584790c02060c1d180d5090100d6002800f006614645bb8683109a0d0c53e8045098e086433a869b0d3a1adc55e80208067262400780330009003e007850f000a1a9c34186d30f5606b44518000805f0074040400f800e0014014800f01860534426834314fa25bc04f821504e2254c4c4402980960012012cc1d09d610dc3cf4005807a143c2028b0f000a00f402d8996800b0014017803c802317642d18537199100363f687cd0af61fcc01484fa800b00f4003814d000a010c57c801100e60032008c50f098e1cbc2ef88d70886293c01a80d304d605043b6400d80862be401e84c7000a143c0128cfd119e000c0088cff001a023a021c007000a00f40a6802500060004463804312fe110c2cf89808087143c0018001129a21744b283bd000e08844c086050972179436d8ad30ca21e5c3b782fb178e102c0628a6c800b2be4002803d0a1e01d40038af9007a01ec1aa850f00fa233c2638993123a010c1ed80c880fb00f4287807b098e27dc57c884d14fa278408e807d119e2994041c023048623aa03ec343079e0f5c4f68381125a0bb4555407b8176030201ec98b007a341c464803d014a23fc00382350106001c11a868b12d225444308985152e330c03d807c80e70ef448240118d16001c435897319fe004449683d70172033c5e38bd516f21da437a809913de207c40186cb188a160201ac45508a202fc0398599006900f6202803d0a32) (q (ReplayFast.packedGroup 6 0x3e00b800e80a301440074015802a003a065c6ff001d0326065800e800f001c00740a7814e003a049c093001d01de03b800e818b049c00740c38db2003a05cc111001d02de154800e810b021400740af854e003a051c2cd001d021e043800e8107187c00740418486003a019c24b001d00be4c0899700ca324c020891d0172028c06b800f016e2894426824b14fa00cc01780828083010449680b90146003c057836d06ce092c1a48082815f028c00780b711222624282854d01c602bc079867d1162076454583b7097e310a020c36f0a9a324c4678a1719d6038c02080af0172028c33e800f01e6020c05b88b101b222440ec850513122eac61887f1087e1f3406b40b986522622051c68b0a9a324c467860f0d5a028c06b406580ca017a05bca1b0c8a289401140658112019203fc5131311019603f8988807f00fc48e80e700ca230a01fc9470086233c05b80f9046a2b9446183c9186a20943b9803f125a24c44c440b7931202245654035806a2472059c0010163230c057c609131102b6152800e807700ec011409f944a003a047c0e9130101e619888c312ba02e400fc071003d017e0008048803f030c00f854300bd01c6198809e80bf1bd440f87690f0226c4198868b07ca0ecc525805f0c6a1544072406d8b9a030a027c67b18d500ae28c85e915fa01c421b8457015e07f40a58103005500e64f080d4802f1014512804f011201b44f0801704962baa00bc9e109aa0db401c801680db2894047822f16fe02c2027c0ad009e01e4047806d0d0501e65128079045e06541b6824b0161013e51284d513c22814027830d0071013e502804e815b106c20c8127038602cc50280ad009f013c4f08a25002e0c341b64017823a13a400b40ad823602b2059c4190836049c0e18a25008e023c11780ad022e02c60868123016d02b61b682c3032d01ae5b9806a80eb0c74007406b80d60004479406b920a1b74537406783a60fb409580b10afe06da031c1c50165014e02980c880ab131c28380df01c201544ef405b8a32016a02ac1c90159003e493800f11d5013e03a8682808f127c34140458276142c63f84c7184213ec1278ac5156e013c17981cb00a5003e36e800e8087010c031807101a617a4627852300b2170a01fc333007d005e0908123021a031400b40438086015408980468087148c021826300ce04cc253813b008a03ba021c043051a01ac085810500cf019c07b828d008e0df420b40f78646034c4c4406780ce0a2c0964067808e0d3c1a680670f9e144c07b405d8996047a009c67300ba004a030c8b111d601844994113862204ca07dc60f01f503fe282854d01ea190c32f84ad15ed03f61e38c7081f708ec05d40ef82162cf4094404f819204ec027861481db037c29840eb800224fa074c5e50dba10244bd409f8792027a059c53901590266059809881cf2b2c4c4400d801a1b8a072c00d103503760068bae81b7003423440cf801a1bb204bc00d0f39025600687ae8123003438b4073801a1ea2007c00111b100360488965019e25dc0398095001e003450f8884812b17944b9409198de25ca007c46308c2116c04b80950122003c33b80e680ff01fc34140cf92d20004607893a803b035c00e407d8d2e01f201bc3c7006d02c633c80b0818f1584314404f813a013a062c5850aed02de2c28570815f161425e40ad8b0a160a047c5850ae901b62cb806c81131b7c036407f8a1a01b203cc1fb00d901d628a806c801b01d4036850500ea01b4353854d17821f4c4f7800c80eb1b7c000893a80e718244b4402980522022036c04b0269007606f80e5003a03ba023c13304c6058c51c401f86660ecc34880031496011c2ad881913621e044f7801e805707f4015406381b601c407540618222049c15c817500d9017e1d9899e8063286c08a851d06ce0db43398347006213ba02dc0d70d09014606e89e30029012e0008670808b01ac0b54043882604dc098403f87620d8201dc3b3007624ca01ac35519fe233c4b9886b01d200d446780e90b460d5467f897310d600fc4e287690ede26c437b89a5046e010a01fc8cf008a30543b4803f0edd011607d88cf04b203a42d1833106aa33fc001897310d6011437b89a50e8a2ab41288043148a16ec5a18079056202bc3bb85ed09121cfc03086a90e061e0c308404581f6233c07485a306620d5467f800312e621ac3bd8b3700861d343a787eb0fc201e45a180b680870964198800306f22cdc0d88aad04a20b5c05782f8807f233c4d88b370fd601e417182590662000c1bc81b101d2168c1aa8cff12e621ac4ae86f7134a2ab41288a450b762d0c0578489184e0c7a01ac2590b460cc400180f500c6271455c875302561da43b780510fd61bdc3d18c7d04a2017c38b400b9266006c0054015803a0a9c05381828017002c00a80350c4100ee1e483c71162029c4754035892e125403a8988803724cc4a3800b00360056025801386a20d4c011400b928e002c01d84790bf6033c00a83a3073619cc1fa83cf002613544a38005029a051401a898f0ce2303201ac5850b062c644c44015928e002c01d8479002600543538439006a06040dc81c3128e230c20c40358ada04640224015887218142fd80cf123a265c00a8905007e004c021804b0ce600d40c9404b8bf217ec4c484c70ce9011641f8b41011d) (ReplayFast.packedGroup 5 0x1c3201bc06f006e265a040c6bb0d7a006401e407f80de247202ec05d014500561a8801480b3016402e802a80ab141c04c80ed00a9014e02b86c0802b02bc00a8053074501e60f5808880eb0214044407182320222034c1f70111018e2b6808880c3041c044405d810e022202cc56b0111015e2b7808880a705e40444051831e0222022c17701110076287801c80870d44028403f80ea018201bc3c701f500561a88014806b01bc435403180de2242016c06f12b900ae0cf80888037066404440198ac6022200bc5610111004e08d8088800f01bc019400580de000400280331926251c009806b19fe005c4cb868b15ca19c42a6800700320f1c008808080330004338806f128e00fc04481f310d6006405480c5082e0fcc085892d00f2247200cc06f00fe01bc0008947007e022400b89970ce215340f480190272262200cc00100de251c0f981670526038c01d8aeb1692029c41289e71259001e002801300d62b9404d809d000201bc4a3803f011207cc64980070d0a12a406b80530069001e2898006802f01bc36b80e6802701bc00284d5002d001e0378988800b004c02c8001000e0534009800500060064015890a8033000c00980070032247c022898a80331b5c4db4005800201bc4a38005132e0f94496801b0031004e0038001167201a2003ca3b000e004a015c0451281004e000806f130219c44db4007800e26dc0348007800217fc353806f18721a2c0a6802b00ae00cc00283cf00b6168c003892d00ba00445a4800f103220940358cff00421dcc59280b5097e27ea003c05b0b4601bc01985d9005600c40358037000e032448e400780de00cc02d85d90b4600c40358037005633fc009804300c601c40038089005a31345db404380b201bc0198057046a0cc40458071011207cc02180c70ad6105c5db80b701710166018806a8087043c02184f280af029402185530111010e08781f302da113c4f9402b9882015c021806f00b200aa052c53f0aa613cc0878088813f0a8405e408980de22c2023c089008d01de202833101e101be0008b6b009101761d983b50083003c03540339926233a007c00f002e00cc3db4017802e00ba01cc08f01d500ce000800f00721a9c01940398002230a019c0490dba00ba007c00f013e00e408e803306d9003e00786d701962814020855f0ad21f2a020c00f0dae027c4f08a0500ee1f3a007c0a50066010402e805f001e278403740a5942e28a4052800f06ca27841b68673023a01be03785090f9d0296514800101a619cc1a487f7014a2502069c369023a0424097405d8066010402e404b8096011a065c69b0195005e02f893d14b9))) (q (ReplayFast.packedGroup 4 0x4c0088405046a01bc0788077006a007c496800b0032005c03880610076008c2ad8043015e14fc35186a1007e01745db40178036005a00cc07900d2031408080a9015a0144051401780de004400c8059002d006e0378275029a02844c484c70039006600885190035004e000803880130024068809e801b1a9c000801112e21d6c06580128003000404240038196020434e803d00a62eda000c00100960044345854d000e01bc024800f00d6000c11a8087141e141407a80cd01fe24b4173802d006a00a430387770faa20ac00c8cd90afa262404b800d0b260734015807f06960fc4049402b81ba095c026402980961a2c306843117c9009635080248037237400a801a804b19ac3518024803700ac279801b00ea011409240198a0a153434580cd05ce1c9c3ea882b005202aa009c057003100460378065006e01bc0198013010a1a9c34583cb0aa600bc008805a802700dc0378033000a00c401a802d01661a9c017801314fa0d9c03f866d008e01544c4404784621a2c30782f5136a2b5c3ef87e90fc618cc316830300ce207c04886ad017e154404a403780d6021402380390d4e01ec01b404780d602140008049008e03f4043c00500610216000806f01610146028839a802f005c5db404f8a32168c263804f19c61f7c41e40198032) (q (ReplayFast.packedGroup 3 0x24035823500da24b4202801304ea0534008801d07e20d2c00c8093004d00260038011002a003c03582350a7e006c2ec8405001202ec1d9892d007e0fc4037800b002d002601a8011002a003c035804b0aa2150c29f8007003619dc2d1868b010e181430386ab001224b401f83f1002f006420b400980e6005c3b489ef0f02036c3ae80cf00020044199807d00420024262401d80de002a00dc05b0025005e11a80c113910056003890f0026004400b8041080a03c411a804b00220cc401a801f125a01bc00d807100c200ec011855b002a146429f8024803708d40378259066217640278988802f0044020804b010e) (ReplayFast.packedGroup 2 0xbe00040478009000a00c40038011001e01ac487823500060234025400980be004436b80091826032c50287ca8013017c00880830ad22b1a001c05f005a0024008800d00c6030c36b80028013243c00a80870022001c00d8013001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296180 : (runProg 6 (evenMask 217) (s2296180,get4 s2296180 0) p2296180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h43 h50 h56 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,Z807,(R Z1604 u127 127),(R u101 Z2745 101)⟩,⟨⟨Z285,Z3946,Z285,Z285⟩,(R Z991 u28 28),(R u37 Z1907 37),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,Z1193,(R Z2222 u123 123),Z3351⟩,⟨⟨(R Z647 u69 69),(R Z4136 u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1389 u92 92) u123 123),(R Z2404 u43 43),Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,(R u37 (R u1 Z1672 1) 37),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z327 71),Z3966,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u121 Z3149 121)⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,Z1225,(R u124 Z2268 124),Z3427⟩,⟨Z705,(R Z1497 u94 94),Z2487,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,Z892,(R (R Z1787 u36 36) u43 43),Z2887⟩,⟨⟨(R u71 Z368 71),Z3986,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1112,(R u57 Z2070 57),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z535,(R Z4071 u43 43),Z535,Z535⟩,(R u57 Z1254 57),Z2330,Z3469⟩,⟨(R u71 Z742 71),Z1515,Z2594,Z3710⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3923 u43 43),(R Z163 u36 36),(R Z163 u36 36)⟩,Z947,(R u37 Z1879 37),(R u57 Z2926 57)⟩,⟨⟨Z436,Z4007,Z436,Z436⟩,(R u7 Z1148 7),(R Z2138 u58 58),(R Z3314 u127 127)⟩,⟨⟨Z576,Z4099,Z576,Z576⟩,(R Z1313 u58 58),Z2362,Z3545⟩,⟨Z776,Z1564,(R u124 Z2682 124),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,(R Z1627 u28 28),(R u50 Z2760 50)⟩,⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z996 u28 28),(R u37 Z1911 37),Z3105⟩,⟨⟨Z476,Z4034,Z476,Z476⟩,(R Z1205 u56 56),(R u124 Z2252 124),Z3373⟩,⟨⟨Z675,(R (R Z4143 u43 43) u56 56),Z675,Z675⟩,(R Z1393 u123 123),Z2442,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,Z869,(R u101 (R u65 Z1698 65) 101),(R Z2805 u114 114)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3971,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),Z3167⟩,⟨⟨Z496,Z4055,Z496,Z496⟩,Z1231,(R u37 Z2291 37),Z3434⟩,⟨(R u7 Z714 7),Z1502,(R u57 Z2503 57),Z3665⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,Z904,(R u100 Z1850 100),Z2907⟩,⟨⟨Z387,(R Z3991 u43 43),Z387,Z387⟩,(R Z1123 u94 94),(R u121 Z2096 121),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,(R u121 Z1271 121),Z2339,Z3486⟩,⟨(R u71 Z749 71),Z1519,Z2632,Z3735⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3930,(R u100 Z182 100),(R u100 Z182 100)⟩,Z956,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121)⟩,⟨⟨Z446,Z4012,Z446,Z446⟩,(R u71 Z1163 71),Z2156,Z3322⟩,⟨⟨(R Z596 u92 92),(R Z4116 u43 43),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2372,Z3563⟩,⟨Z785,(R u63 Z1569 63),(R u124 (R u100 Z2693 100) 124),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z830 1),(R (R Z1632 u28 28) u64 64),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z306 7),(R Z3956 u56 56),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1019,(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨⟨Z480,Z4039,Z480,Z480⟩,Z1213,(R u100 Z2258 100),Z3385⟩,⟨⟨Z682,Z4151,Z682,Z682⟩,Z1470,(R Z2460 u64 64),Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 Z877 50),(R u50 Z1729 50),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z341 7),(R Z3976 u56 56),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1091,Z2026,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z520,Z4060,Z520,Z520⟩,(R u57 Z1239 57),(R u101 Z2307 101),Z3443⟩,⟨(R u7 Z722 7),Z1506,(R Z2537 u114 114),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3910,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z915 u114 114),(R u100 Z1865 100),Z2911⟩,⟨⟨(R u1 Z405 1),Z3997,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z555,(R Z4087 u43 43),Z555,Z555⟩,(R u121 Z1279 121),Z2343,Z3510⟩,⟨Z764,Z1554,(R Z2644 u123 123),Z3757⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3936,(R u100 Z187 100),(R u100 Z187 100)⟩,Z966,(R u101 Z1892 101),(R u121 Z2943 121)⟩,⟨⟨Z454,Z4018,Z454,Z454⟩,(R u71 Z1171 71),(R Z2168 u122 122),Z3327⟩,⟨⟨(R Z620 u5 5),Z4122,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1355,Z2376,Z3569⟩,⟨Z795,Z1580,(R u37 Z2712 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z847 65),(R (R Z1655 u92 92) u94 94),Z2793⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3962,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,(R u101 Z1940 101),(R u57 Z3123 57)⟩,⟨⟨Z484,Z4043,Z484,Z484⟩,Z1221,(R u124 (R u100 Z2263 100) 124),Z3395⟩,⟨(R Z701 u94 94),Z1489,Z2475,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3897,(R u65 Z65 65),(R u65 Z65 65)⟩,Z881,(R u100 Z1753 100),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z362 71),Z3982,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,(R u100 Z2054 100),(R Z3205 u122 122)⟩,⟨⟨Z526,Z4066,Z526,Z526⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3452⟩,⟨(R u71 Z733 71),Z1511,(R (R u50 Z2563 50) u58 58),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u100 Z1870 100),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z422 65),Z4002,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1139 7),Z2124,Z3305⟩,⟨⟨(R Z570 u28 28),Z4093,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1309 u28 28),Z2348,Z3521⟩,⟨Z771,Z1559,(R u50 Z2651 50),Z3762⟩⟩,⟨⟨⟨Z264,Z3942,Z264,Z264⟩,Z976,(R u101 Z1901 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,Z1177,(R Z2217 u123 123),Z3337⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,(R Z1365 u28 28),Z2381,Z3575⟩,⟨Z799,Z1585,(R u101 Z2732 101),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,(R Z1605 u127 127),Z2748⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,(R Z992 u28 28),(R u37 Z1908 37),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z470,Z4029,Z470,Z470⟩,Z1194,Z2223,Z3352⟩,⟨⟨(R Z651 u69 69),Z4138,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1390 u92 92) u123 123),(R Z2432 u127 127),Z3591⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R u37 (R u1 Z1677 1) 37),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z328 71),Z3967,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1973 7) 37),(R u121 Z3150 121)⟩,⟨⟨Z490,Z4051,Z490,Z490⟩,Z1226,(R u124 (R u100 Z2269 100) 124),Z3430⟩,⟨(R u7 Z707 7),(R Z1498 u94 94),(R u57 (R u50 Z2490 50) 57),Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,Z895,(R u100 Z1799 100),Z2894⟩,⟨⟨(R u71 Z369 71),Z3988,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1114,(R u57 Z2074 57),(R u63 Z3225 63)⟩,⟨⟨Z538,Z4072,Z538,Z538⟩,(R u121 Z1265 121),Z2332,Z3479⟩,⟨(R u71 Z745 71),Z1516,Z2616,Z3713⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3924 u43 43),(R Z164 u36 36),(R Z164 u36 36)⟩,Z948,(R u37 Z1880 37),(R u57 Z2927 57)⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,(R u7 Z1149 7),(R Z2140 u58 58),Z3318⟩,⟨⟨Z577,Z4100,Z577,Z577⟩,(R (R Z1314 u28 28) u58 58),Z2365,Z3547⟩,⟨Z777,Z1565,(R u100 Z2683 100),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z814 1),(R (R Z1628 u28 28) u64 64),Z2762⟩,⟨⟨(R u7 Z303 7),(R Z3952 u43 43),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1002,(R u37 Z1913 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,Z1209,Z2253,Z3375⟩,⟨⟨Z678,(R Z4145 u43 43),Z678,Z678⟩,Z1447,(R Z2456 u64 64),Z3604⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z873 50),(R u101 (R u65 Z1703 65) 101),Z2806⟩,⟨⟨Z334,(R Z3972 u43 43),Z334,Z334⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),Z3178⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,Z1232,(R u37 Z2296 37),Z3436⟩,⟨(R u7 Z716 7),Z1503,(R u121 Z2525 121),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z907,(R u100 Z1853 100),Z2908⟩,⟨⟨(R u1 Z389 1),Z3992,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1124 u94 94),(R u121 Z2100 121),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,(R u121 Z1274 121),Z2340,Z3500⟩,⟨(R u71 Z751 71),Z1520,Z2636,Z3746⟩⟩,⟨⟨⟨Z184,(R Z3931 u56 56),Z184,Z184⟩,Z958,(R u101 Z1889 101),(R u121 Z2940 121)⟩,⟨⟨Z450,(R Z4013 u56 56),Z450,Z450⟩,(R u71 Z1165 71),(R Z2164 u122 122),Z3323⟩,⟨⟨(R Z597 u92 92),(R Z4117 u43 43),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1339 u94 94) u122 122),Z2373,Z3564⟩,⟨Z787,(R u63 Z1571 63),Z2700,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,Z1641,Z2781⟩,⟨⟨(R u7 Z314 7),Z3958,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1020 u92 92),(R u101 Z1936 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z481,Z4040,Z481,Z481⟩,Z1215,(R u124 Z2259 124),Z3386⟩,⟨⟨Z685,(R Z4158 u56 56),Z685,Z685⟩,Z1471,(R Z2461 u64 64),Z3615⟩⟩,⟨⟨⟨Z61,Z3886,Z61,Z61⟩,Z878,(R u50 Z1732 50),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z342 7),Z3978,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1098,(R (R Z2034 u36 36) u56 56),(R Z3183 u58 58)⟩,⟨⟨Z522,(R Z4061 u56 56),Z522,Z522⟩,(R u57 Z1242 57),(R u101 Z2310 101),Z3445⟩,⟨(R u7 Z723 7),Z1507,(R u50 Z2551 50),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3912,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u100 Z1866 100),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z415 65),Z3999,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,Z2112,(R u124 Z3301 124)⟩,⟨⟨(R Z567 u28 28),(R Z4088 u43 43),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1280 121),Z2345,Z3512⟩,⟨Z765,Z1555,(R Z2645 u123 123),Z3758⟩⟩,⟨⟨⟨Z188,Z3939,Z188,Z188⟩,Z968,(R u101 Z1895 101),(R u121 Z2944 121)⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z3328⟩,⟨⟨(R Z621 u5 5),(R Z4124 u56 56),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1362 u28 28),Z2377,Z3570⟩,⟨Z796,Z1581,(R u37 Z2716 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z849 65),(R (R Z1658 u92 92) u94 94),Z2794⟩,⟨⟨(R u71 Z320 71),Z3963,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1027,(R u101 Z1941 101),(R u121 Z3136 121)⟩,⟨⟨Z485,Z4045,Z485,Z485⟩,Z1222,(R u100 Z2264 100),Z3413⟩,⟨(R Z702 u94 94),(R Z1494 u94 94),Z2477,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3898,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u50 Z882 50),Z1756,(R Z2856 u127 127)⟩,⟨⟨(R u71 Z365 71),Z3983,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1106,(R u100 Z2055 100),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z529,Z4068,Z529,Z529⟩,(R u57 Z1250 57),(R u101 Z2320 101),Z3454⟩,⟨(R u71 Z736 71),Z1512,(R (R u50 Z2565 50) u58 58),Z3703⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,Z928,(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z424 65),Z4003,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1143 7),Z2126,(R u124 Z3307 124)⟩,⟨⟨(R Z571 u28 28),Z4094,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1310 u28 28) u58 58),Z2354,Z3522⟩,⟨Z772,(R u63 Z1560 63),(R u124 Z2678 124),Z3763⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3943,(R Z270 u5 5),(R Z270 u5 5)⟩,Z977,(R u101 (R Z1904 u69 69) 101),(R u57 Z3014 57)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,Z1182,(R Z2219 u123 123),Z3338⟩,⟨⟨Z637,(R Z4132 u43 43),Z637,Z637⟩,(R Z1366 u28 28),Z2382,Z3577⟩,⟨Z800,Z1590,(R u101 Z2734 101),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,Z809,Z1606,Z2753⟩,⟨⟨Z290,Z3949,Z290,Z290⟩,(R Z994 u28 28),(R u37 Z1909 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z472,(R Z4030 u56 56),Z472,Z472⟩,Z1196,Z2236,Z3353⟩,⟨⟨Z652,(R Z4140 u43 43),Z652,Z652⟩,(R (R Z1391 u92 92) u123 123),Z2435,Z3593⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,Z865,(R u37 (R u1 Z1678 1) 37),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z330 71),Z3969,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R Z3155 u127 127)⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,Z1227,Z2276,Z3432⟩,⟨(R u7 Z710 7),Z1499,(R u57 (R u50 Z2493 50) 57),Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,Z901,Z1817,Z2898⟩,⟨⟨(R u71 Z370 71),Z3989,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1115,(R Z2086 u43 43),(R u63 Z3226 63)⟩,⟨⟨Z540,Z4074,Z540,Z540⟩,(R u121 Z1268 121),Z2335,Z3481⟩,⟨(R u71 Z746 71),Z1517,Z2618,Z3715⟩⟩,⟨⟨⟨Z179,Z3925,Z179,Z179⟩,Z952,(R u37 Z1883 37),(R u57 Z2928 57)⟩,⟨⟨Z443,(R Z4009 u43 43),Z443,Z443⟩,(R u71 Z1158 71),(R Z2141 u58 58),Z3319⟩,⟨⟨Z594,Z4114,Z594,Z594⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2368,Z3550⟩,⟨Z778,(R u63 Z1566 63),(R u124 (R u100 Z2690 100) 124),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z821 1),(R (R Z1629 u28 28) u64 64),(R u50 Z2770 50)⟩,⟨⟨(R u7 Z304 7),Z3953,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1017 u92 92),(R u101 Z1932 101),(R u57 Z3110 57)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1210,(R u124 Z2255 124),Z3382⟩,⟨⟨Z679,Z4148,Z679,Z679⟩,Z1468,(R Z2458 u64 64),Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,Z875,(R u101 (R u65 Z1704 65) 101),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z339 7),Z3973,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z515 u43 43),(R Z4057 u43 43),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1233,Z2299,Z3437⟩,⟨(R u7 Z719 7),Z1504,(R u121 Z2529 121),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z913 u114 114),(R u100 Z1854 100),Z2909⟩,⟨⟨(R u1 Z395 1),Z3994,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1126 u94 94),(R u121 Z2102 121),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z546,Z4085,Z546,Z546⟩,(R u121 Z1276 121),Z2341,Z3508⟩,⟨Z758,Z1525,(R Z2641 u123 123),Z3754⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3932 u56 56),(R u100 Z185 100),(R u100 Z185 100)⟩,Z961,(R u101 Z1890 101),(R u121 Z2941 121)⟩,⟨⟨Z452,Z4015,Z452,Z452⟩,(R u71 Z1167 71),(R Z2166 u122 122),Z3324⟩,⟨⟨(R Z598 u92 92),Z4118,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2374,Z3566⟩,⟨Z788,(R u63 Z1572 63),(R u37 Z2703 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1642,Z2783⟩,⟨⟨(R u7 Z315 7),Z3960,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1021 u92 92),(R u101 Z1937 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z482,Z4041,Z482,Z482⟩,Z1219,(R u100 Z2260 100),Z3388⟩,⟨⟨Z691,Z4160,Z691,Z691⟩,Z1472,Z2464,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u50 Z879 50),(R Z1734 u36 36),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z344 7),Z3980,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1102,(R u100 Z2049 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z523,Z4063,Z523,Z523⟩,(R u57 Z1244 57),(R u101 Z2311 101),Z3446⟩,⟨(R u7 Z725 7),Z1509,(R u50 Z2553 50),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3913,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R u100 Z1868 100),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z418 65),Z4000,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),Z2117,(R u124 Z3302 124)⟩,⟨⟨Z568,Z4089,Z568,Z568⟩,Z1288,Z2346,Z3515⟩,⟨Z768,Z1556,(R Z2646 u123 123),Z3759⟩⟩,⟨⟨⟨Z247,Z3940,Z247,Z247⟩,Z970,(R u101 Z1898 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z456,Z4020,Z456,Z456⟩,(R u71 Z1174 71),Z2200,Z3333⟩,⟨⟨Z628,(R Z4125 u56 56),Z628,Z628⟩,(R Z1363 u28 28),Z2378,Z3572⟩,⟨Z797,Z1582,Z2722,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),Z1659,Z2795⟩,⟨⟨(R u71 Z321 71),Z3964,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,Z1957,(R u121 Z3137 121)⟩,⟨⟨Z486,(R Z4046 u56 56),Z486,Z486⟩,Z1223,(R u124 Z2265 124),Z3424⟩,⟨(R Z703 u94 94),(R Z1495 u94 94),Z2485,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3899,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 Z884 50),(R Z1763 u114 114),(R Z2857 u127 127)⟩,⟨⟨(R u71 Z366 71),Z3984,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1108,Z2061,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z531,Z4069,Z531,Z531⟩,(R u57 Z1251 57),Z2325,Z3456⟩,⟨(R u71 Z739 71),Z1513,(R (R u50 Z2566 50) u58 58),Z3707⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,Z940,(R u37 Z1874 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z428 65),Z4004,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1145 7),Z2132,(R u124 Z3308 124)⟩,⟨⟨(R Z572 u28 28),(R Z4095 u56 56),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1311 u28 28) u58 58),Z2359,Z3524⟩,⟨Z774,(R u63 Z1562 63),Z2680,Z3764⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3944,(R Z272 u5 5),(R Z272 u5 5)⟩,Z982,Z1905,(R u124 Z3095 124)⟩,⟨⟨Z461,Z4025,Z461,Z461⟩,Z1184,(R Z2220 u123 123),Z3339⟩,⟨⟨Z641,Z4133,Z641,Z641⟩,Z1378,(R u63 Z2385 63),Z3578⟩,⟨Z801,Z1591,(R u101 Z2736 101),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,Z810,Z1608,(R u50 Z2758 50)⟩,⟨⟨Z293,Z3950,Z293,Z293⟩,(R Z995 u28 28),(R u37 Z1910 37),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z473,Z4032,Z473,Z473⟩,Z1199,(R u100 Z2251 100),Z3359⟩,⟨⟨Z656,(R Z4142 u43 43),Z656,Z656⟩,(R (R Z1392 u92 92) u123 123),Z2437,Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,Z866,(R u101 (R u65 Z1692 65) 101),Z2803⟩,⟨⟨(R u71 Z331 71),Z3970,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),Z3158⟩,⟨⟨Z493,Z4054,Z493,Z493⟩,Z1229,(R u37 Z2287 37),Z3433⟩,⟨(R u7 Z713 7),Z1501,(R u57 (R u50 Z2497 50) 57),Z3663⟩⟩,⟨⟨⟨Z87,Z3904,Z87,Z87⟩,Z902,(R u100 Z1848 100),Z2905⟩,⟨⟨Z386,Z3990,Z386,Z386⟩,Z1121,(R u121 Z2093 121),(R u63 Z3230 63)⟩,⟨⟨Z541,(R Z4075 u56 56),Z541,Z541⟩,(R u121 Z1270 121),Z2336,Z3483⟩,⟨(R u71 Z748 71),Z1518,Z2630,Z3733⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,Z954,(R u37 Z1885 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z444,Z4010,Z444,Z444⟩,(R u71 Z1161 71),(R Z2143 u58 58),Z3321⟩,⟨⟨(R Z595 u92 92),Z4115,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2370,Z3551⟩,⟨Z780,(R u63 Z1568 63),(R u124 Z2691 124),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),(R (R Z1631 u28 28) u64 64),(R u50 Z2771 50)⟩,⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1018 u92 92),(R u101 Z1933 101),(R u57 Z3111 57)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,Z1212,(R u124 (R u100 Z2257 100) 124),Z3384⟩,⟨⟨Z680,(R Z4149 u56 56),Z680,Z680⟩,Z1469,(R Z2459 u64 64),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,Z876,Z1712,Z2819⟩,⟨⟨(R u7 Z340 7),Z3975,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,Z2011,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z519 u43 43),Z4058,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1235,(R u101 Z2304 101),Z3439⟩,⟨(R u7 Z720 7),Z1505,(R u121 Z2532 121),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3909,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z914 u114 114),(R u100 Z1860 100),Z2910⟩,⟨⟨(R u1 Z398 1),(R Z3995 u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z548,Z4086,Z548,Z548⟩,(R u121 Z1277 121),Z2342,Z3509⟩,⟨Z761,Z1553,(R Z2642 u123 123),Z3756⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3935,(R u100 Z186 100),(R u100 Z186 100)⟩,Z964,(R u101 Z1891 101),(R u121 Z2942 121)⟩,⟨⟨Z453,Z4017,Z453,Z453⟩,(R u71 Z1169 71),(R Z2167 u122 122),Z3325⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,Z1341,Z2375,Z3568⟩,⟨Z790,Z1574,(R u37 Z2710 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),(R (R Z1653 u92 92) u94 94),Z2788⟩,⟨⟨(R u7 Z316 7),Z3961,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1022 u92 92),(R u101 Z1939 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z483,(R Z4042 u43 43),Z483,Z483⟩,Z1220,(R u124 Z2261 124),Z3390⟩,⟨⟨(R Z699 u94 94),(R Z4163 u56 56),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1473,Z2474,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z880 50),(R u100 Z1749 100),Z2833⟩,⟨⟨Z360,Z3981,Z360,Z360⟩,Z1103,Z2053,Z3187⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3449⟩,⟨Z728,Z1510,(R u50 Z2554 50),Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3914,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z922,(R u100 Z1869 100),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z421 65),Z4001,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1137 7),Z2122,(R u124 Z3303 124)⟩,⟨⟨(R Z569 u28 28),Z4090,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1293,Z2347,Z3519⟩,⟨Z770,(R u63 Z1557 63),Z2647,Z3760⟩⟩,⟨⟨⟨Z261,Z3941,Z261,Z261⟩,Z971,(R u101 Z1899 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z457,Z4021,Z457,Z457⟩,(R u71 Z1175 71),Z2205,Z3335⟩,⟨⟨Z631,Z4128,Z631,Z631⟩,(R Z1364 u28 28),Z2379,Z3574⟩,⟨Z798,Z1584,(R u101 Z2729 101),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z856 65),(R u37 (R u1 Z1666 1) 37),Z2799⟩,⟨⟨(R u71 Z322 71),Z3965,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),(R u121 Z3138 121)⟩,⟨⟨Z487,Z4048,Z487,Z487⟩,Z1224,(R u124 (R u100 Z2266 100) 124),Z3425⟩,⟨(R Z704 u94 94),(R Z1496 u94 94),Z2486,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3900,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,Z1765,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z367 71),Z3985,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1109,Z2064,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z532,Z4070,Z532,Z532⟩,(R u57 Z1253 57),Z2329,Z3467⟩,⟨(R u71 Z740 71),Z1514,(R (R u50 Z2567 50) u58 58),Z3708⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,Z945,(R u37 Z1876 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z430 65),Z4006,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1146 7),Z2135,(R u124 Z3309 124)⟩,⟨⟨Z574,(R Z4096 u56 56),Z574,Z574⟩,(R (R Z1312 u28 28) u58 58),Z2361,Z3528⟩,⟨Z775,(R u63 Z1563 63),(R u124 (R u100 Z2681 100) 124),Z3775⟩⟩,⟨⟨⟨Z284,Z3945,Z284,Z284⟩,Z989,(R u37 Z1906 37),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z467,(R Z4026 u43 43),Z467,Z467⟩,Z1187,(R Z2221 u123 123),Z3341⟩,⟨⟨Z644,Z4135,Z644,Z644⟩,(R Z1388 u92 92),(R u63 Z2392 63),Z3579⟩,⟨Z802,(R Z1603 u127 127),(R u101 Z2740 101),Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296180 ok2296180)
