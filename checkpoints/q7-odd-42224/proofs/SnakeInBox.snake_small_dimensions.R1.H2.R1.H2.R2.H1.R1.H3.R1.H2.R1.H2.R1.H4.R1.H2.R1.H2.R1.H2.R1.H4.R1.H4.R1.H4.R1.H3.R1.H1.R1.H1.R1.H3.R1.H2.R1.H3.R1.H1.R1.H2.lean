import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2481401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13087703092) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 1958095) (lf 2056371)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 68725718605853) (lf 141304358904001)) (node (lf 102815008792731) (lf 9224227824150620029098) (lf 7181492323) (lf 3408183)) (node (lf 106113677893777) (lf 175926223028272) (lf 130307900350637) (lf 3539327))) (node (node (node (lf 10000343173) (lf 12214403126) (lf 10000343173) (lf 10000343173)) (lf 26941055131685) (lf 14698602707) (lf 8523833451)) (node (node (lf 46731190509573) (lf 14362001487) (lf 46731190509573) (lf 46731190509573)) (lf 3959873587) (lf 123709890928797) (lf 3293443)) (node (lf 10478164980977407000588) (lf 106115557138589) (lf 129757741859012) (lf 3260747)) (node (lf 12013854883) (lf 1597507) (lf 9298240007367613317292) (lf 1105992))) (node (node (node (lf 9731907717) (lf 123157785346106) (lf 9731907717) (lf 9731907717)) (lf 3288719403) (lf 990909030104334484) (lf 208915598770268)) (node (node (lf 99516339626117) (lf 125358553464916) (lf 99516339626117) (lf 99516339626117)) (lf 169328347856916) (lf 105784551419033653416149022) (lf 3162391)) (node (lf 4228128799) (lf 35738356244511) (lf 843849) (lf 3539297)) (node (lf 15369347237) (lf 963883583311200390) (lf 8855513644349823500462) (lf 17046757502))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 794697) (lf 1720444884831944766)) (node (node (lf 10805764245) (lf 126459138850916) (lf 10805764245) (lf 10805764245)) (lf 105015642742935) (lf 6510321697) (lf 3326247)) (node (lf 1318945) (lf 140200686117039) (lf 9224444023324234498218) (lf 3539315)) (node (lf 15503646887) (lf 7315628109) (lf 1153054011731837104) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 123709085556881) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 647240) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 68725718556749) (lf 141304224555201)) (node (lf 120407194820755) (lf 9224227823600260169882) (lf 15772459235) (lf 3391803)) (node (lf 15100813457) (lf 106115691421873) (lf 132507057823917) (lf 12080021511))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (lf 11068532859376786243596) (lf 6241820755) (lf 16980599019)) (node (node (lf 10537312403) (lf 15301640271) (lf 10537312403) (lf 10537312403)) (lf 12282405043) (lf 139103053717709) (lf 3416479)) (node (lf 121506572181645) (lf 139101174472861) (lf 1062975421309026468) (lf 3195219)) (node (lf 55528894275619) (lf 1614019) (lf 69826572574767) (lf 14228185172))) (node (node (node (lf 95118293082253) (lf 139650460008506) (lf 95118293082253) (lf 95118293082253)) (lf 3154468903) (lf 1108007568553951430) (lf 139105067180221)) (node (node (lf 7822230220957683957892) (lf 139652204838996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241173668) (lf 123710025195679) (lf 3195163)) (node (lf 6375596055) (lf 69823350956087) (lf 1621357445350457416) (lf 3228009)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 1974385) (lf 10469572636))) (node (node (node (lf 3288473613) (lf 1597519) (lf 3288473613) (lf 3288473613)) (lf 62126769446959) (lf 6241869851) (lf 141304358756543)) (node (node (lf 87970997764232) (lf 131956831289446) (lf 87970997764232) (lf 87970997764232)) (lf 1107986125593821334) (lf 123710025212065) (lf 3522861)) (node (lf 53330676293661) (lf 140200551866551) (lf 68726792478765) (lf 3219847)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 1153054011597390000) (lf 116559775957036)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 1008921229322190992) (lf 16577781975)) (node (node (lf 12013723795) (lf 15033172040) (lf 12013723795) (lf 12013723795)) (lf 16174686353) (lf 123709890978005) (lf 1157564759124213952)) (node (lf 981871590655615122) (lf 139101174472891) (lf 15772442787) (lf 3375425)) (node (lf 1335331) (lf 141300197728433) (lf 139104127590605) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 131953610063926) (lf 13221798021) (lf 13221798021)) (lf 130303739076749) (lf 6241820693) (lf 17114816731)) (node (node (lf 117108525670547) (lf 16107044943) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 8265136760400524181660) (lf 3383707)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 61029808365607) (lf 3277149)) (node (lf 10773348923200854310916) (lf 1613893) (lf 140203907735787) (lf 15301640199))) (node (node (node (lf 918828891648401540) (lf 12885549120) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 1108007568553853078) (lf 1153060609606910172)) (node (node (lf 12282159251) (lf 131955757547606) (lf 12282159251) (lf 12282159251)) (lf 103366241058964) (lf 140202699612375) (lf 3522845)) (node (lf 14966595743) (lf 69823216672815) (lf 7449960491) (lf 3285391)) (node (lf 8412526040113556504708) (lf 1925325) (lf 13577312605488510795824) (lf 123155772080156))) (node (node (node (lf 9731940489) (lf 15033172035) (lf 9731940489) (lf 9731940489)) (lf 62126769446929) (lf 16846135515) (lf 9445881521099733975230)) (node (node (lf 10738647176) (lf 139654083887216) (lf 10738647176) (lf 10738647176)) (lf 11585104751532957909018) (lf 1153045214564942032) (lf 3309873)) (node (lf 106113677910173) (lf 140200551833759) (lf 68726792429645) (lf 3441021)) (node (lf 96768164659336) (lf 15906611405) (lf 811059) (lf 126455380754476)))) (node (node (node (node (lf 4630618117) (lf 102266795671606) (lf 4630618117) (lf 4630618117)) (lf 1053937981860438178) (lf 102157552558725185994768402) (lf 8523849851)) (node (node (lf 1220629) (lf 16912449608) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 121510733455517) (lf 3195139)) (node (lf 51129505521691) (lf 103916399599773) (lf 7315693605) (lf 3522881)) (node (lf 11208532131) (lf 1153027620231151776) (lf 9298240007368016167116) (lf 1597447))) (node (node (node (lf 1122439) (lf 12482838586) (lf 1122439) (lf 1122439)) (lf 8707709976289488486540) (lf 121510330671253) (lf 2072701)) (node (node (lf 14295474325) (lf 17046683727) (lf 14295474325) (lf 14295474325)) (lf 12550824083) (lf 9298167940976408625308) (lf 3260687)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 1108012517094375590) (lf 3318163)) (node (lf 99517413499043) (lf 125908377182341) (lf 140203907735727) (lf 16107044871))) (node (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 794711) (lf 1153060608667254972)) (node (node (lf 14429905047) (lf 126458870415456) (lf 14429905047) (lf 14429905047)) (lf 1396146124410372118) (lf 1843297) (lf 3178789)) (node (lf 12819095703) (lf 140200686117051) (lf 16040943843) (lf 3482023)) (node (lf 12282290339) (lf 1925339) (lf 132507191877809) (lf 138548935098396))) (node (node (node (lf 11879587985) (lf 15435874371) (lf 11879587985) (lf 11879587985)) (lf 132503030849709) (lf 9224371956933029675162) (lf 141304359002353)) (node (lf 32437539397651) (lf 138001394393259) (lf 1153045214564843680) (lf 3473717)) (node (lf 123708011454623) (lf 9371806279240076607646) (lf 132507057873125) (lf 3359103)) (node (lf 11812520072) (lf 909391) (lf 2023635) (lf 100067638165556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080185396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 1712209) (lf 1859795)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 68725987057749) (lf 141304358772929)) (node (lf 102814874558611) (lf 9224227824150620029082) (lf 6913024035) (lf 3424567)) (node (lf 123705863938193) (lf 175926223028256) (lf 139104127639725) (lf 10470088732))) (node (node (node (lf 11074084997) (lf 12214460470) (lf 11074084997) (lf 11074084997)) (lf 59926672416811) (lf 14430134419) (lf 8523833435)) (node (node (lf 46732801187861) (lf 14362992726) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 139103322218701) (lf 3318163)) (node (lf 10478164982626875768844) (lf 139101174472885) (lf 129757741858980) (lf 3293515)) (node (lf 8338730055520019054755) (lf 565315) (lf 1957999) (lf 1105999))) (node (node (node (lf 1122437) (lf 125356808634426) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 120960574849172) (lf 141304224768221)) (node (node (lf 117108525670533) (lf 126458065109076) (lf 117108525670533) (lf 117108525670533)) (lf 1387137825643986964) (lf 105785658223678075989245982) (lf 3211543)) (node (lf 6375612447) (lf 69823350956091) (lf 925797) (lf 3309923)) (node (lf 12148056197) (lf 1035941177349128326) (lf 9372026984762365821102) (lf 94568469331996))) (node (node (node (lf 927837191354318982) (lf 139650862661696) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 1549291054145634376) (lf 1720444884026638398)) (node (node (lf 10134659209) (lf 131956697071716) (lf 10134659209) (lf 10134659209)) (lf 855784546461073558) (lf 12986944728738600452128) (lf 3195179)) (node (lf 35736342749213) (lf 140200686117023) (lf 1941613) (lf 3252619)) (node (lf 127005338427555) (lf 100344827939109294114897932) (lf 1085498367919390896) (lf 11543314476)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 132505178579089) (lf 17114783975)) (node (node (lf 10403094675) (lf 1695816) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 68725718556701) (lf 141303419248833)) (node (lf 120409073901723) (lf 106115557187765) (lf 15369789603) (lf 3440955)) (node (lf 15101075617) (lf 106115691421857) (lf 139104396091597) (lf 12080701492))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 97318390292621) (lf 5704933397) (lf 16980599003)) (node (node (lf 12147925139) (lf 15302516836) (lf 12147925139) (lf 12147925139)) (lf 12550840499) (lf 121510330736797) (lf 3449251)) (node (lf 121508719730837) (lf 103915996946589) (lf 129757741613220) (lf 3424597)) (node (lf 29140078338053) (lf 1630403) (lf 69826438324327) (lf 14362402902))) (node (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (lf 7449468971) (lf 999917328870719638) (lf 141304224653533)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 103366241173652) (lf 140202833862871) (lf 3277083)) (node (lf 10805829787) (lf 69823216705591) (lf 7449976939) (lf 3309933)) (node (lf 125906229502117) (lf 1695949) (lf 7584211053) (lf 13892812828))) (node (node (node (lf 3288604689) (lf 14227767363) (lf 3288604689) (lf 3288604689)) (lf 35737416605713) (lf 6376087579) (lf 140203773386943)) (node (node (lf 87970997764232) (lf 138553901154406) (lf 87970997764232) (lf 87970997764232)) (lf 1107989974220062870) (lf 141302345474257) (lf 3178801)) (node (lf 53330676293649) (lf 140200551866543) (lf 68727060930661) (lf 3375485)) (node (lf 11879637157) (lf 14832738501) (lf 1007715) (lf 117659287601196)))) (node (node (node (node (lf 1597587) (lf 131953475846196) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 1080978823360118928) (lf 16577781943)) (node (node (lf 12013756563) (lf 15301640264) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 139103322218715) (lf 1157564758318907584)) (node (lf 981886983952629915) (lf 103916399665325) (lf 1876069) (lf 3408193)) (node (lf 2617548835) (lf 141300197630113) (lf 139104127590573) (lf 12483354682))) (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 6936768500368374268044) (lf 5704818709) (lf 17114816699)) (node (node (lf 117110136283283) (lf 16107823216) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 9298167940976811344028) (lf 3162383)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 1108016365720846534) (lf 3211615)) (node (lf 11611185315) (lf 125908377247941) (lf 132507192090799) (lf 15301927012))) (node (node (node (lf 918828892453707908) (lf 13893107776) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 9076798001593970114710) (lf 1153060609606910140)) (node (node (lf 14429642899) (lf 138552827412566) (lf 14429642899) (lf 14429642899)) (lf 1499191) (lf 140202699612319) (lf 3178785)) (node (lf 10671579287) (lf 106115691405495) (lf 16040960235) (lf 3309935)) (node (lf 1368103) (lf 1794255) (lf 141303419363565) (lf 125354795368476))) (node (node (node (lf 10805715081) (lf 15033983072) (lf 10805715081) (lf 10805715081)) (lf 11216124826914795126800) (lf 14832853147) (lf 9445881521099197104318)) (node (node (lf 10738630792) (lf 139654889193596) (lf 10738630792) (lf 10738630792)) (lf 105016045559979) (lf 1013431976714698912) (lf 3375413)) (node (lf 123705863954589) (lf 7084410014100092207262) (lf 68726792429613) (lf 3473789)) (node (lf 11812520100) (lf 14832738445) (lf 1666398938913718322) (lf 131952938975276)))) (node (node (node (node (lf 2483200005) (lf 105565330604086) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430763) (lf 14430150867) (lf 8389615723)) (node (node (lf 29139004465171) (lf 17046683720) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 139103053766813) (lf 3227907)) (node (lf 51129237069845) (lf 139100906021037) (lf 13134568224772871192612) (lf 3547567)) (node (lf 11476967587) (lf 9445602264933595480224) (lf 9298240007368016167084) (lf 1105987))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 8707709974640019669132) (lf 120960574963908) (lf 1711436586065690716)) (node (node (lf 12147925125) (lf 17047347326) (lf 12147925125) (lf 12147925125)) (lf 6863008549520194945170) (lf 1826911) (lf 3293455)) (node (lf 1302559) (lf 9298023808193998979228) (lf 1108016365720617126) (lf 3342687)) (node (lf 125905692565667) (lf 954875284410613892) (lf 140203773485287) (lf 16107233392))) (node (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 712777) (lf 2089087)) (node (node (lf 118209782145171) (lf 131956428636256) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 6510338141) (lf 3211559)) (node (lf 14966579351) (lf 106115691372719) (lf 16846282987) (lf 3359091)) (node (lf 15503515811) (lf 1053962173398220994) (lf 141303419347153) (lf 98967589650476))) (node (node (node (lf 14027071633) (lf 15436636262) (lf 14027071633) (lf 14027071633)) (lf 12953460911) (lf 1810525) (lf 141304359002337)) (node (lf 50031738724379) (lf 105015911211163) (lf 1153045214430625952) (lf 3506485)) (node (lf 10805813393) (lf 1581121) (lf 139104396091627) (lf 3383707)) (node (lf 11812503688) (lf 1712335) (lf 2023603) (lf 102266661453876))))) (node (node (node (node (node (lf 1106053) (lf 12080242740) (lf 1106053) (lf 1106053)) (lf 96218878664867) (lf 62127843418129) (lf 1859763)) (node (node (lf 1812111379) (lf 17046683715) (lf 1812111379) (lf 1812111379)) (lf 16174686381) (lf 68725987057741) (lf 141304224686305)) (node (lf 120409073885339) (lf 9224227824150619963546) (lf 106993846205060452603936802) (lf 3522871)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 139104396091621) (lf 11543085063))) (node (node (node (lf 13221568645) (lf 13893025846) (lf 13221568645) (lf 13221568645)) (lf 59926403964965) (lf 14698569875) (lf 8523833403)) (node (node (lf 46732801122309) (lf 15033172047) (lf 46732801122309) (lf 46732801122309)) (lf 3691405331) (lf 123709890863261) (lf 3326211)) (node (lf 121506572230797) (lf 106115557073053) (lf 1062975421309026468) (lf 3342667)) (node (lf 1351717) (lf 680003) (lf 69826572574827) (lf 1695879))) (node (node (node (lf 1187977) (lf 126456320278586) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 1761367) (lf 141304224768189)) (node (node (lf 117110136348821) (lf 131955623329876) (lf 117110136348821) (lf 117110136348821)) (lf 1387137825643986964) (lf 123710025195735) (lf 3227927)) (node (lf 2080595991) (lf 35738356211759) (lf 827465) (lf 3424613)) (node (lf 15369412773) (lf 745539) (lf 9372026984762097385646) (lf 100066027552796))) (node (node (node (lf 1187857) (lf 589891) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 1794139) (lf 141304358985967)) (node (node (lf 10805764233) (lf 138553766936676) (lf 10805764233) (lf 10805764233)) (lf 1107989974220161190) (lf 123710025212113) (lf 3309867)) (node (lf 53330676293663) (lf 105015911309487) (lf 68727060930667) (lf 3449251)) (node (lf 127005875298467) (lf 14027432133) (lf 9445818464107209818288) (lf 11543371820)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 132506252353681) (lf 17114783959)) (node (node (lf 12013707411) (lf 14227767368) (lf 12013707411) (lf 12013707411)) (lf 12953460881) (lf 68725718491165) (lf 1157564759124345056)) (node (lf 120409073868947) (lf 106115557187757) (lf 15772475619) (lf 3522875)) (node (lf 123708011454609) (lf 141300197744817) (lf 139104396091565) (lf 12214255623))) (node (node (node (lf 11074183301) (lf 125356540198966) (lf 11074183301) (lf 11074183301)) (lf 130304812916909) (lf 51132995624981) (lf 16980598971)) (node (node (lf 14295408787) (lf 15435874383) (lf 14295408787) (lf 14295408787)) (lf 12148170915) (lf 139103053717661) (lf 3514795)) (node (lf 121508719730829) (lf 139100905971885) (lf 1892455) (lf 3490133)) (node (lf 55528894341157) (lf 1728707) (lf 110620845065368920025317422) (lf 15033171975))) (node (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 1108007568553951382) (lf 141304224522429)) (node (node (lf 10256777031044682629126) (lf 125358687682646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 99517749035156) (lf 123710025162911) (lf 3293467)) (node (lf 10805829783) (lf 69823216705583) (lf 7315742763) (lf 3211631)) (node (lf 125905692565637) (lf 1679555) (lf 7584210993) (lf 116558702215196))) (node (node (node (lf 5436088337) (lf 14228676692) (lf 5436088337) (lf 5436088337)) (lf 62126769446957) (lf 14967087323) (lf 9445881521099734106334)) (node (node (lf 10738647188) (lf 139653412798566) (lf 10738647188) (lf 10738647188)) (lf 1531963) (lf 123709890896033) (lf 3244337)) (node (lf 10625756950164884652048) (lf 140200551866527) (lf 68727060930637) (lf 3391869)) (node (lf 11208532105) (lf 15906480325) (lf 1007699) (lf 123156845821996)))) (node (node (node (node (lf 1597603) (lf 138550545711156) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 1728595) (lf 16577650871)) (node (node (lf 14161240211) (lf 15435874376) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320592) (lf 123709890977949) (lf 1157563658807279808)) (node (lf 981886983952621714) (lf 103916399665309) (lf 7315693667) (lf 3440961)) (node (lf 2885984291) (lf 869299194305052832) (lf 130307497500845) (lf 12885426183))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 12544200348022960848916) (lf 16846250171)) (node (node (lf 10537312389) (lf 16912449615) (lf 10537312389) (lf 10537312389)) (lf 12282388627) (lf 9298167940976811278492) (lf 3211535)) (node (lf 8117414157133615939724) (lf 9298023808194401697948) (lf 1108016365720846502) (lf 3277151)) (node (lf 12148056227) (lf 117111747289221) (lf 140203907735783) (lf 15435874311))) (node (node (node (lf 385055) (lf 116561118134336) (lf 385055) (lf 385055)) (lf 16040468655) (lf 5839167561) (lf 1153060609606779068)) (node (node (lf 12282224791) (lf 139652339056726) (lf 12282224791) (lf 12282224791)) (lf 1396149973036711974) (lf 9371954918371161129118) (lf 3277089)) (node (lf 12819095707) (lf 106115691405487) (lf 15906726115) (lf 3342703)) (node (lf 10847144907794593103878) (lf 1794243) (lf 132507192107217) (lf 126454307012636))) (node (node (node (lf 11879456905) (lf 15301640259) (lf 11879456905) (lf 11879456905)) (lf 11879702701) (lf 14967070931) (lf 9445881518900173848766)) (node (lf 1269787) (lf 105016045559963) (lf 1153045214564941984) (lf 3391797)) (node (lf 12953329823) (lf 9371810785588751483038) (lf 68726792233005) (lf 3506557)) (node (lf 96768164659336) (lf 15906480269) (lf 2056439) (lf 138550008840236)))) (node (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (lf 1053944579064422562) (lf 14698586323) (lf 8389615707)) (node (node (lf 46732801122323) (lf 14227767375) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 123709890928845) (lf 3252619)) (node (lf 18143888187405) (lf 139100906021021) (lf 130307497681093) (lf 3195211)) (node (lf 12013838499) (lf 1153027620231053472) (lf 9298240007368015970476) (lf 1597575))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 8707709976289488437388) (lf 120960574963860) (lf 208915598884972)) (node (node (lf 14295408773) (lf 117661971955796) (lf 14295408773) (lf 14295408773)) (lf 1482805) (lf 69825498701911) (lf 3326223)) (node (lf 2214846491) (lf 1564735) (lf 843877) (lf 3490145)) (node (lf 12148121765) (lf 1026932878448541828) (lf 140203773485231) (lf 16912539772))) (node (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 794709) (lf 1720444884832075870)) (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841255) (lf 6510338129) (lf 3227943)) (node (lf 14966841503) (lf 106115691372703) (lf 16040943787) (lf 3391859)) (node (lf 12282355879) (lf 1679437) (lf 141303419347121) (lf 102266124582956))) (node (node (node (lf 14027202705) (lf 16107044931) (lf 14027202705) (lf 14027202705)) (lf 16174686383) (lf 68725987057755) (lf 141304359002305)) (node (lf 10404368998033204142098) (lf 102816351084699) (lf 1859683) (lf 3522869)) (node (lf 12953329821) (lf 35738356162593) (lf 132507057873069) (lf 3408255)) (node (lf 1400875) (lf 1695943) (lf 2056419) (lf 105565196386356))))) (node (node (node (node (node (lf 1204357) (lf 13893009460) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 132506252353741) (lf 1728691)) (node (node (lf 1812127763) (lf 17047249022) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 68725987057693) (lf 141304224686273)) (node (lf 102815008776339) (lf 9224218816401005428890) (lf 15504023779) (lf 3359035)) (node (lf 12953329809) (lf 175926222913568) (lf 132507057823949) (lf 11543830572))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 59926672416805) (lf 1744981) (lf 17114833147)) (node (node (lf 10182981046450943836164) (lf 15034081376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3959840803) (lf 139103322218653) (lf 3350935)) (node (lf 121508719763613) (lf 139101174472877) (lf 125909249589412) (lf 3490125)) (node (lf 29140078338083) (lf 811075) (lf 69826572574823) (lf 14227767303))) (node (node (node (lf 24740957888517) (lf 131953878499386) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 6376054807) (lf 139105067180253)) (node (node (lf 117110136283269) (lf 138552693194836) (lf 117110136283269) (lf 117110136283269)) (lf 169328347742228) (lf 140202833862875) (lf 3293463)) (node (lf 6375596059) (lf 35738356211743) (lf 925769) (lf 3457381)) (node (lf 15369281669) (lf 876635) (lf 9372022478413690945710) (lf 13087506460))) (node (node (node (lf 2214731789) (lf 1597512) (lf 2214731789) (lf 2214731789)) (lf 35737416622125) (lf 6376104027) (lf 141304358887615)) (node (node (lf 10805747849) (lf 139653278580836) (lf 10805747849) (lf 10805747849)) (lf 1107989974220161174) (lf 141302345490653) (lf 3457325)) (node (lf 35736342732817) (lf 105015911309471) (lf 68726792478821) (lf 3187075)) (node (lf 127005875364007) (lf 14832771277) (lf 1153054011731607728) (lf 13892943916)))) (node (node (node (node (lf 1335431) (lf 125356405981236) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 1080987069898670284) (lf 17114783927)) (node (node (lf 10403111059) (lf 14362001480) (lf 10403111059) (lf 10403111059)) (lf 16174817457) (lf 105180088500219139439820828) (lf 1157564759124345024)) (node (lf 837756402579759250) (lf 106115557187741) (lf 15504007331) (lf 3350935)) (node (lf 8265006124671624773776) (lf 141300197744801) (lf 132507057627309) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 126456051843126) (lf 13221666949) (lf 13221666949)) (lf 130304812884133) (lf 6241820741) (lf 17114816747)) (node (node (lf 99516339626131) (lf 15436734566) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 139103053652125) (lf 3547567)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 7449927719) (lf 3342681)) (node (lf 55528894275589) (lf 1859779) (lf 132507192090855) (lf 15033491552))) (node (node (node (lf 918820095555379332) (lf 12885491776) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702699) (lf 1108003719927611542) (lf 139104127525053)) (node (node (lf 10671546515) (lf 126458199326806) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 140202833862815) (lf 3326235)) (node (lf 12819112095) (lf 69823216705567) (lf 7449960547) (lf 3260783)) (node (lf 125906229436549) (lf 1794253) (lf 7584194609) (lf 117658213859356))) (node (node (node (lf 5436219409) (lf 14362894422) (lf 5436219409) (lf 5436219409)) (lf 62125695672337) (lf 14832853203) (lf 9445881521099734106302)) (node (node (lf 10067542152) (lf 138554572243056) (lf 10067542152) (lf 10067542152)) (lf 11585104751532957909034) (lf 141302345474209) (lf 3260721)) (node (lf 10805829789) (lf 140200551833775) (lf 68727060930605) (lf 3416479)) (node (lf 11879637129) (lf 13758931085) (lf 1007667) (lf 125355869110316)))) (node (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 5839167571) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 16107044936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 139103053766869) (lf 3162371)) (node (lf 1286173) (lf 139100906021045) (lf 6778806309) (lf 3506497)) (node (lf 2886000675) (lf 1153027620231151792) (lf 139104127393965) (lf 12886007872))) (node (node (node (lf 319495) (lf 13087752250) (lf 319495) (lf 319495)) (lf 8707655931444491223180) (lf 121510330785989) (lf 16846119099)) (node (node (lf 12147990677) (lf 16913129596) (lf 12147990677) (lf 12147990677)) (lf 12550824099) (lf 9298154428528259072156) (lf 3244303)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 1071983720075411622) (lf 3293535)) (node (lf 15369281699) (lf 125907840311429) (lf 132507192058031) (lf 15436144742))) (node (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 712789) (lf 1139548160517701820)) (node (node (lf 14429708439) (lf 125359358771296) (lf 14429708439) (lf 14429708439)) (lf 1396149973036711958) (lf 9371950412022486253726) (lf 3293473)) (node (lf 14966579355) (lf 106115691405471) (lf 16846266603) (lf 3408241)) (node (lf 11745419427) (lf 1925315) (lf 132507192107185) (lf 131951865233436))) (node (node (node (lf 14026940553) (lf 15302418532) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 32437673631771) (lf 103916399648939) (lf 9445746397716005126304) (lf 3424565)) (node (lf 15100813471) (lf 9371810785588483047582) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 11141415048) (lf 778319) (lf 2023651) (lf 139649520484396)))) (node (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 14295916691) (lf 8389615675)) (node (node (lf 29139004465157) (lf 14228774996) (lf 29139004465157) (lf 29139004465157)) (lf 3557187603) (lf 139103322218709) (lf 3285391)) (node (lf 10478164982626875817996) (lf 106115557138605) (lf 130307497435301) (lf 3244363)) (node (lf 11476983971) (lf 1153027620096835744) (lf 9298226494919463764140) (lf 589831))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 117112082825364) (lf 208915598884956)) (node (node (lf 14295670933) (lf 123159530176596) (lf 14295670933) (lf 14295670933)) (lf 169328347856932) (lf 69825498701855) (lf 3178773)) (node (lf 2214846487) (lf 35738356244535) (lf 925799) (lf 3514795)) (node (lf 11611185285) (lf 8412670172895966150788) (lf 140203773452463) (lf 17046683655))) (node (node (node (lf 1433735) (lf 131954281152576) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 696393) (lf 1720444884832075838)) (node (node (lf 7896026205551422750854) (lf 139653010145376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 100617327796375) (lf 6510338081) (lf 3309863)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 15772442795) (lf 3424627)) (node (lf 15503581351) (lf 6241755205) (lf 1153054011731837136) (lf 105564659515436))) (node (node (node (lf 7674638256168252833928) (lf 16107724912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 68725718605909) (lf 141304358904033)) (node (lf 10404369013426501148690) (lf 7010609527555859234970) (lf 6913040483) (lf 3359031)) (node (lf 15100813469) (lf 1441187619047604256) (lf 139104127639781) (lf 3441023)) (node (lf 32438613270563) (lf 1827023) (lf 2056403) (lf 12080144436))))))
set_option maxRecDepth 524288 in
private def p2481401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174c29a4a49883602b4069843d09ce1132522c1c70772149a49cc7c90a821f542a287d30a0e151c3eb8a210fa21f2c3e38783148a101c206845f08b61f343e7841b0c2224e429a81df149124e62d785b707b624e403184c502ee13d2522c7c90a821f542a287d30a8e1f5c51087d10f961f1c3c1845f08b61f343e7841b0c222914148827d1493018c2668a4781ae1132522c5e70bd216bc2c3893907b613142784a438b6215ec2ef4a418b5e14342994a3f898a10842244a3d8d16062c27d4a3b82c20e0a51cc3490701252e4a58706946f24fc50d4a35883a10ea519c1b70a4528c63bc877b0de528be495876a945b09f40314a2b8af214242904a29817a10fa513c5b503c214d24dec62713792896149827f00c5288e20684f8944311843e44a1f85360afa50ec7690d31286e30c863c94330a6c1628a17927e18f250ac7650ee1278632c86550af6162c4f04a1382ae11dc26a472d8c4a0bba395c8c50d0a22fa356c17d02fe2162355c7650e5517b637b86fb0d561ab43b8872d0bd927d614089f494230d2c16b4a0f8bde18fa506c9ff00c6282e0808367060527fe10389fe94130a3c0fd4a0784ba07e2502c50b0a45280e38e83c894030a8419f82f093ff0d9418049fd86d60db403149fb90b6161442f49f98cf627de265860d0ce1259e159896693eb06cc0f849f384120c1a4f8c0b9095a27be20d843c935f0d544d748a788ba229a25ec4bd0cc127b613a806293d70da417349e983ba0d9417149e78c0610f24f2c0af0595278e31489e18c560f6a4efc66113bb25b43b549db86c20d8c03149d983f206640fd49d783ba018a4eac285038207ea4e9c2b9056e005a4e8c5070a41273e0dc82ce939b164c29149cb8b0a148a4e4c1fd0ac1271e0de828503f52716307837105cd270e1f683eb0ca127060f081f6937f189c32849bd8b6a19ba1bfc33f06fd26ee30c85730c7926e630f863e8bdb10d42f6863e936f17dc291475984521d6431e49b583ae07d24d9c1d905660ba2161c299058526c6119823507ea013a4d7c35700c51b460ee86d106b626b62fd82ea9357005c0ec82b305c526a61298773829e018a368c35b05c51abe35786d08eb31dcc373c7590dcd269e13d806283a307ec0fc819903a126960da82c89347163432946c7883a10f2351c6a30d8d265e301850b132e10fa4d0c2af01560b2a4cfc6f50e25267605680ee9337180c293499985560b22436c86d002d25e64bc8802932f02b400b4995883e025a3a2c7650e8920de41b8793002d264e0e282d09323216c0c588d6931f1a2427d498d851e17824c5c0bf01dd14c6298865e8d831d9c36049898ef2197a4c3c1570221261605f85fb0595260e1a586609303015c1e486b50ed21c724bfc38312fb24b416b497b895a19524bcc1c5112525de49a838692eb0d24497c92f07011cf639f873c92e7106c2274971855e02cc165496f81a20b9a382c6af0e0925b63bd877892d718b430449698a0e14d24b3c2b5002d259620d844c92c71dfc381c7650e052586252849507b5257e35786fc92bb106c224495b8ac618f24abc5f30c7e1d6c4a5c77b0ed51aa635485b5112a14f444987a11116219c1e185b11296071c0db801712ae223c47e8457111a24e44acc0ad083e10f24abc60d01a611424a7c457111d252e35485b5112a14f444987a11116219c1e185b1129617dc301850b129e11244478457111a24e421e843b015a00bc00b494b8d5216c43d0888b10ce16d41e188950a7a224c4a585b90a4e148c1f685d50bae0f6c0fd80450086018c1dd841d0c12183447e817709f1252e44588670bf61814303894f0a4611242ea888f09e2115c4a549538f42219c05f80bb0156005c285852712a6148a4aac48b0c7d254e1f683ba92a30624031494f912223f422e8449083622324a6c75b0be5252e49c888c8d7b02fc16846a780ae1a9c35e4949835a0afa4a3c19f03d125160bc818d00c5250e14781f2928316240e58522927f244c3b8493d85360b0249dc23d0472066c10e4939892212741ed4937870624d6389876d8ede1db2499c1c5059924c62128608925f0b54496c71112571dec37f469d81b2223a34dc0030d3a1a6a3a3c7590e8d24a614c82c08e331abc38c4927892e12a41ed492581960b5a491c45d1119248624984a307b51aa6336860d0d5223f248ec05900b60dca354c66d0d522264306888f0bf2222c433891d0b0a15ec2c583db0926115c446843b087a02f41de491f80060f2434d87630e3d247633686a9113218344478651093e246e22b888c9233127c32849178646194a354c66d0ce618343d0888b0d52213c1b1836100c623f4206818d09f11aa6336860b112a183c410860d0ce60cf42fc85f70a7a224c35485630bc2148c13281a5038a0e0440189158e2a0a6415f89138d561bda354c88f067a1e84445886711fa115c44689111226099413e838100c61c4c1b686a910721db448749138bc2161c2bc83db092213d421d843d01ce147c0fd4911881a0a442f346a580061a9c352490f8c3e18f237ac76f0de9243614285e09217015c13986b30ece1baa484c31905f608e2483c18302e6018a482c53d03c22252481c1e103f124060cd821911ff0f5c00b48fd91f6232c22d889091f7116447cc461111d23de47b88e10a7e238a47bc5430a7a23a247ac26d0701) (q (ReplayFast.packedGroup 6 0x1f740328619053626e43b5877b0e0e1de439682f10cbe2a7c2a8824b028e11ac02b86b50ed21b2437180fd0002080a1e5c1250dfe2aec14083ca94b7185406e82e6923f11c4236867088a30fc41f98238879718e421383cb09662b44576839d09ce0af4213891f08be115c433888f0c2a296c06c83c308a12bb615e84270c722b4448f83cb158a18e42138ad1008a117c22b869d8d3a03c2574c5b90bc91bfe0928ab315760a0437f479381b2112a37fc325030a0e54192818508f60cf41cf84eb0dfe0a6c30f89b90ed61dec38382f105de03d40fe8793009204a457447938c3e04bc11c82330132158c0d28a188dff0d4c41d87930dfe2b12574c0f301da00e406c8ac508ae228a56bc2b1142b18d4106830093ef285437b496187ce0fc42f246fd8b1214aa092c12d024a117c3f14525861e2ba456b41a18342182228bc04501d113f622f8838824b049413bc45f1041049631c842715762b44559847b0532117c4458867024a20e430f89b915c21dac3bb84a5092a0c944b0877b0e361d6c37e893d057e026421581a50be613f428b88930b0214941dd804b004a04bc115ca6101d5049622f8457111e0a6431c842715a211ec09287c91562185c30c89f711350496186845f10ce1e84445812504ee0a1c4d7822a824b117c445886712c21e84092857d0b02225c575c543112504964b0820d0c6a08e418c812495d318cc1ac830f04fe1a04512810105fe0c0c2fd82b7154e19ba573c0570d661d9c3694ae58c2225a2571c589038214aa4fbc68306b227da558c0a315612b864dc87770e361bf43e68adf814624f2225c44b0bf2114248fc00d0076001401c80c901d50f4e30c863e87970f2c1e984b68d73032c076422b80c6040417f82090456247c09743058ea21ae217fc3050c020bfa50aca1513712b76024812e877f0ea41df4adb88ae1faa56cc30d15af0d641cd4ad5822e12da492c33d1249274e06780ec824b012c09289d3060d2ad6069844c8dff012433a43518382141c292412d956a0d4455d8a6708f6186431f87770e361bf43b5877b0dfe087c2138639057a0a3c22f845d11161e844488ad10d160e7c1ce812d067a208414c8a8105aa06940e981f293af0b9c17280d513ad04b6147818b06a60d6c1ae833900c604b42068674955718645554ad386a60ce2568c17d031612ca1a8c351159b117c44b4351956a11ec1a88acc959f14fc2a38894959b117c29f889486a315bc32087770e361bf43b5877b0dfe14b422b845f08ba226c42787a110ce1e7c432888f1122062c52d882105322a0416081ab034e026404e800301da1a64065876905ae0b6436d835103a9296e3088a5a95970cf42d1865e959305640314ac788de11b42244ac586ba0d6c0314ac3861e1f12560c5df09ca19ca4d3c28d134d2ae61b7837100c5296e0f08a5a956b2acc55a868315752ad655c8ab3156a117c10f8639057a213c2768abf051a01144cc839f01e60d640958338957f0f9c55ec3fb08252ae6559821f1576062c55c828d04f6115c27c83ff0996133c3d58062957318e415e818b073a0e7c1ac8339025a19d455c83ff09f12ad6559821f0c720af433f8abb051e062c1ce839f06b22ad419c4675808a01fa339c6750bea19ca55cc39d073e0d641b083630672018c0958ab89577117c4274ab388ba2aca545c77115152ad6340828f073e04ac55a8ab9807600e40744ab58d020a3c55a839d06c60d840318ab7808a03ca55ac40107f6179a25cc1df0b7e14d2259c4b9079e12ca559c45f11212ac655582c0955f141c54c4aad851e0e72555c6f7142a18fa554c0cb09761132553c55d04312a960d9820904652a8e10481a295430b840fc4a9f8c32198254ec04902f604e254dc7670d2e000a54cc60b0b6a14ca54bc5f5152b162c3284a93889e114421084d49523187c547c4870c7d1c9639283c8951b0aac18982ce9517158c3204a8985320b62543c4ad08792a1624b84788ee70ba4173825d0ee52a0e1668607087d247e05a80a9002d140e2808503123d2a0614c82be924f0a1c13b80628f9f189c45d8629110e29a446489270f9d29fe35a80568d631bfc3588711070529f61f285e894f702fc21e49e38c4e278c44d4a798bfe10f253bc0b90879278e3138a691192221c45d89e30a8a29dc1d988e694ef189c44388bb13c617f42a3854511e2239c2c5852082af055c08a4a7581a6025a539c1c50591036e06d82e88e3f1c7c1e44a7181b2113a530c08f14c129be0e0852294db03641734a6b808a03c2534c62714cf117c44d4a6581ca07c2531c5970cb11cc60ec82e48e431cc434fc3c90d3e1c8210ec257033e0872530c153022924862fe85091242194252fc5071465297652281c703ee148c29383ed004a0eea4a8c17712a1296e06c82e901da03c4010896694b303641744a5784da15bc52a49df8c3e0d2c4ef863c94ab187c19f863d14a724d41c04a51806a00dc16c4a4f8c2618544618a4d88ae233a525c5eb0c7925d614c897493c3278432983eb13c524e624b89389333061c146839c8d7f0c2c4cc40a78006029c34b87670d7d29260e681bb002d1f3e2ff87ce94430ecc21d4939883a11023e7c43b0c5218ac1d983da8f9b1f1c3c18a210fa21f242a385450a821f5c3e987d50a0e24e422f845b0f9a1f3c3088a451492005c0db81db0a46) (ReplayFast.packedGroup 6 0x54e0a9808f01bd21de18c8049046521ce206867f09f521be1348565130121b6206867f0bd11ae60e986b905b121a6353873a90cf13ec33484f2909b0ac410481b303b2068c2fb82e905ca03541b28063008a0a0c0f84785815a03443ce80e90f0a20ee0228062903f0a041ca44b3841212cc00a48018572285400947e185321e2c16086f50e011f1e31b84788f83112c226861107851ef628486088f770ae415b83d48f5302b453a47a5853a0a7c34d47a387e20fb422047878c6e1e1c181479d8572107c0678107012d1e6e15b83068f3317fc21f47978c0e11023c5c29905ad14ee14c82d48a6f14dc2fb853a8f0f04341ea478380261d9a36cc3a90881013e015804e83632a6c34d86d90e3e15c40d8476f80261d7a292c6810a491da618c8946802f1eec00b47658f5e1d923b1c7bd0ec51d863c787608ebf1e5c3af475d8f161d723b3c7a910d91d463d587508e9f1edc3a747498f061d223a1c7b30e851cfe3e0873e8e731e1c39c47378f421cda394c62b10750f6e3d283da8e1f1e8c394403380661c3a1d5c03f07550e863cd83a08b8300f42e043c187fa0f021e1c3fd07850f6e3ce83da802b00541ed400b80160f6a009c01307b5005e43f80168ecb21cc00b47639106005a3b0c81f002d1d7e42680168ebb200400b475190de005a3a7c87b002d1d263e380168e8721dc00b473f910e005a39cc7e1002d1cde43380168e5321a400b470f8f32005a1eac3d5002d0eae1d5801687430e8400b43ad875a005a1e6c3cd002d0ea61d48016875f0ebc00b46e18e1e1b82367c70f0d9d0f2639c83c880af1ce402b40038e72000a36bc7390dad1b3639c86cc8e4f1ce439b47238ea21d3a38dc7630e911b763b186dc8d8b1d8c36244198ed21062384c769140507f63b481fc8d431d9c35046e98e361ba235bc7650d6d1ace3b786b28d771dbc38443e38e7e0f8a2f9c7610be51ade3af85f28d671d742f945058e86141220cc72908310f8e39383e287931c8c1e440578d76015a350c6b300ad172e35b805680071a8400145258b9614924a6c00b14b9251e1588a0c87970fe41e54503874e140a490c3a913c124161d78996914f0ebc49045cb8512172a25cc60b097120ee20e8a848fef19e452147e5856227fa3c2c2b113d11dee1508a108b5b151448241d5806e075220cc3a5083114161d3850489870fe42d644c187ee130a208c3f70981033601a80cc87770ea41dd43fb87f61042207c3fb081d037e01d80de8b83095c4a34401880217020f4c03d03d113561ff84d4877b0ea41de45c38802170a2e2c4010b89135e1ff84d687830eac1e045c78802171a1e1c3ab07851d3612d8aa68b330ffc50941159576019408a85990e991de61af868107391d6e2a088388e9b117422b87cd09162b8441d8841107e1d3442486190dee0a5c14c88190c2a036417380f1008a2b123a6c6830d33132c27a459995760c342cc81150d32117c410861905321bdc3e64305860a015a386c003143a1b0a37bc48b15611a6655d830d08be0e541ac889a8b971a0456c459986a60e52131c1df04c507f634c8002833f1dec2e58988825b07f42b18234822b019408a83ff07f613cc453411595760c940328639025a0e7c1ca835306b60d745628049153a04d405480b5022a0f3c1ec83d51276005c37b868b0b322924119819f008a27d237bcabb025a0c941ca8ac500920d6c1a98065026a0d7454e80a9022a0f6449d835f073e18e434685db0ce904b655d8325025a0e52105c20b046904b655d806502590f5e4dc80f50eee0bc411cc71b0e1904b61eb89db025a0cf4192839f15661a2c3bc8239013204cc07a815506f2096411a81a503821e1414d861f08270bc43a682be84730c9409683d713b60e7c559868b0ef218e411c804d0826096411a81a503821e1414d861f127a286437986f708be1dec3b2875b0ee226e421485f30a2a224a3c2c8470a86210a3bcc6390472013411887790827018c0ae841309e51de612e81f2847304d409c823902aa022c1bc811504b20f3c1ec83d5046629242cc4239826a08e40aa825906f10f5e096832500b601640248a9d06f204d40548115079e0f641eb893a8e9b1bcc383c77b0e0d0f5e33a839f0bb61a0c207412d864a18e44d78049153a04b409a80a9016a242433a8aa503820e7c2ed83e9002e0f5c2cc471d80f226a237fc28313d91bbe28581a28dc717f429a4697800606c434b87670db117662ec86728dab1dec4a6428b851609e403146c984120c02259c63506010f2e1e485ad0e3a1da43a64393889a180c29a412d863204d417d8232824b1bbc3a886d480cb109c31c812d024a0f2c3ef87e10f0e1f9c032839315a20a3413d84b300c6259c06a86b5808603c2259c7df0fce1e1c14686b513ad0e4e3f38787051a2b12032c0650c72109c25987e70f0e0af41c984eb09de1ad40138ac513ae0e5415883388d6b185456d4027808a19d407983f3004e014a1c9c065084e18e415e8ad1073a2b4c1cf40658d921b8c1c9847b022e01943f387870fc20a3413d86b500c602a405a80d513551b8e23d811700ca109c31c8ad1072a04ac07680d915b51b2623d811700ca109c31c8ad1073a0e6409587e10f0e1f9c31c842715a21ad6146827b00c60354074804303de259c17140658fce1e1c3f28785067a0d7c1a98ac50fee))) (q (ReplayFast.packedGroup 6 0x12ca3b9cba50ee5043631b810c93c3175c4f04ba38c1e2e8a5b4c60d16d129c630a8a70954f141c29147a988461ea206dc61501b528762c289d0932f15fc4cb49a9943a2a9a443c68713511f9e3f388868f3b02b43ce4b898c6a2e22027c3ef009d0f0e01f83c2917717d42fb825904c215823c3c8bb00161e1a5e2c5f710f52d2e05d81c30599037e0218b4b029a037a5e1c20d060d2f0619f87e0977f160c32946b18d6214ea5dec93f0c8129de02c804501be03c23c3c8bb002a004c39f45d18bf229da10cc3e51579043608682b90022001c1ec878704320c1a036c06d00d617425ddc1e10c262cc25dcc57f0ca50f0601f83c0976f0ac40ee836505c92ed6303844880830a3402081fa976727bc58a843a93c308b42a9859c804300240108b55005e07ec29382510a0e07a24eec9dd13c12ec628781db0a692ebe174815905c92eb62f085e707d201ec1fd4b6b873e0e5c1b08b6a9757107c5d4860705992ea60da81c307592e9e21f843d07d60ef25d2c03b007a0ba214ac1f3151e0a525d1c1dd06de0b925d0c1f3004607e25cfc28300822e760df81fa8e630acc3984b9b8ade286a333c1e10a6a0b9417481590ccd2e660e381fa934b0ab44d24afd83860b42372c7c50dca0b2416581b515f92e5e42a826d0fd12e563b889ba8433096410c4b93807200f40fc4b9186560b425c7c6310ce12e3615983aa951f07cc03a81f6935b186454740db856a036a3e5c507038e06dc1d585388e931f2c3a442e3935a0b8a5c5c41b093e2c5a5c4c62d0c6e22da5c3c25904ba068a5bbc3db002600541d683ab16ee1d425c1c01517052e16212808b08f12e0e009800b07b60aec50c420b8afa082a30dc61b0ace18f2175c28d04f62b1403180d505d52e063058b8096b712045ad4b818b7e0d843374b7f8c2a29b25bec0d501e12dee308895c829b03cc0a680ee96f31b742e54b77899618342244b7583c2184c17249bd8cf2182c4de4b73866619525b8c54510712dae0c08b6a96df16bc286853496db151c41c4b6b82e2018a537c5070b1229ba59fc17d073d247e236891f167e19b25b4c4cb0cfe19b2437c5b50c1619b40ae866e8dd7277432f46a1868a0d1c35386a10dd621bc23e848516b21c941398b678c3615a431e486f8d421bac31f86410c36187443789810aea09ca5b2c27110df15b44374b638cbe258c16d4b618172110a545c52112262a2a5afc17d017203b25aec47d16b7187431f4b5787020e1c592834502d626022b2c56516ad2d66134886f13022d5e30d863c96ab008401681f68ccf199c130837496a707142914b51813210f25a7c0bf15052a4e28585270a4616441dd43bf87d60efa52dc44b089e2a4c303815d14b52d165a2852094f7106c53d4b4d883610ea5a5c0bd087e00940774b49892e10f25a3c52313862d1601883ba968705a42714b418c56125c32a4b3f86c2100259ec28d073d2cee0d682c69673054426b4b37864629ca59ac5850ca624842fe852096670fac2954837838606d441b4b2b859a2a0c15782ad16552cc62838538965f032c25d87c0965b181c21e4b2b87720ea2594c8190c3e20ca593c6b70ee12c961a3816507052c8e0b080f28d930adc3644b218572040c1814b1f81462c7a516c29114592c7e1a487e0963b0a641a482d6862706f4155831305912c6e25d816109e92c663038a77894229da58bc43b087a2c5601783bc9627127420384fa9623124426384f48f331e641f58a78961f17bc32f4b0d8c2a03644b94b0b85460a940fe4b098c1a132c4ae4b078c0610fa582c9770c812c0e144831f073d2c06178808715ff0bbc178854d01fa1b3c3924afd8f8a03043b04afb85520b3257cc425055e182257bc4bb153d2bce1a08af307051c8e20884c30e461cd257ac61f12a92bce09e82f095e3091c1e5474b8b6218bc33645778696197a1e4c57707921d2a577c8e311ae19fc47347218b4a197a247c721091d2bb60a282f095c31f4405780c10ec92b6e157876095b329443c648b7916e005400580130ec52b4e4b684f5097619823c1c89f0f052b462c286509157265c4554ab190a6162c42f49978b0a1644459c8b3002a002c00980169157238c455858b002a002c4cb4a1d8b1a2872553c7f30b0a1fba3efc6290c56201a3b7c76f0fbd2a6e19e866e950b1e9438f4a7582d20e0a52ec2a90595292652188f10d0a237a521c67b0cf2236a50ec59311c528661d683af0c112856344868711b527fe2c98656828718940a489fe828305040a186608cbb0fe41fb865c94270e941d386d48b5318941a685a90cbd28462d18534839307241684a0d86861982501c34313c127fe1a7866093eb18a42bf8656928f267c15f478380161e0a429c853128d27a649e834313d11d26005874893db101c2f449e9933e0e0a4b3c625068612f2403c80712cd279641280150016004c3b049e18c4a169a4d5c5330a72097c2e145a78b4e197a4d4c3270b1a1962443c00b110d265e00987429313201c32c86550af6162c3158967802a004c005875c928f0054009800b0ebd1dbe32a862b0cb2165c2c18853128e00543b741b9855a06e416446e5855e2792101c5510007000c3728202928f195432c86290c56165c00548878026005439c488392da197a3a4c01500261d223c1c0150f0521fe39a841090f7149c29183ed0775) (q (ReplayFast.packedGroup 6 0x30ce0128ba6986318c4268866c80fb01f41fd49cd83822732617c0ed01e6035c0228062985b0d141348380985705ec0314c298016004c00a8742984f12646014c258636194a5bbc00b16ed308e516890296c312b45b04c218bbe307e03e85e083cb079429c4c1d974a28944eb4b558f7a300a0f3cba5144a0b9417381e701aa018a074c04303c20b8c1748ba116aa1c740744c1b80861ad4077871d005a07c25b4c6270cf619b2371c5b50dc62da260cc573142d2e8630281e10a722e845c64c178a0e29146088608982b12a46024c1395d6238c2a2889695d7151c5754c1183c22e345984c0f83ba018a606cc030a4d302e2118608971b0ad45c640c1818213ea604cc0316992ff62518bfc980f002c00980150ea13016009800b002a1d92601c3b907660f6c009801507513006009801500161d3a5ffc4a917fb16444df4bfb8a1618222cac3b30b2a14aa5fcc5b516d127ae15889ea97ef005439b4ab190be15ec5584bf58cf22b425f9c13b09a92fc601d803f089d2fbe2dc806297db00ec01e82e2934722644d187e29707141c0e085268c07024c23c44378b6a14d21fec603086e14a209ac3fd0269003e1fe800e80eb0ff403a49a787fa269a259c3fd09650bae1fe82ea96ef0ff45bb4b3587fa2e0a52dc3fd14b52b161fe8b34945b0ff4516400b87fa002a009c3fd002520061fe88008f0b0ff43c2492787fa249a2d0c3fd0b4100561fe801495730ff4562471d87fa1c72512c3fd157127f61fe89fc93b70ff44ed49d787fa275a145c3fd05151dce1fe8772935f0ff4512492187fa2482453c3fd114d25461fe8950928b0ff44a2476987fa1da2483c3fd135d018e1fe8062876f0ff448341cd8b2a07321dac3b5088507360e683b70a552fae3e581f28a230c742884be9887600bc21e4b15887610f44e18b149357141c4fa89aa97cf01dc03e81f895572aac15f4bc98a1a18d45e44be588422f1a4d4c9a90fea16244774947928e0e1a5f1c34307052f8615882e8972b0cbc5ca4bdf867e0e02536c615056229b25eec17d103d2f6e0e186fe97b30a0408a4bd78b9e0e02499c2ab12652f562b68bd3891a19025e8c56f0c7912f625e82c6972b02dc52e48af809602d409c48a388f60f4a445c41f07591bfe05d82d087fb1bfc445845b11460ff42a088ae971303441744a8d837a2a325c3c33f14e92dee18b82ca96d705ac353478f837a0b421ffc2a10f1d0ff61fe83ff16f50b6604182d8965309ac4c04adb817e2caa564c29906920b52554c95f143d2a9618b82c8925f17740f9489f947224d450d479b8132110a37fc89f08be222a118c6bb0e0105c60e9892e826b2ebc5db8062801f05c418c800f041208c43cd8aa50e3a06cc37f823b020204d24bdc99f12511e6e18c8209046225ec17f41718632003c0048171041208c400a897b0f352a8e3be865e89670c641188aa50632003c104823109660adc37f810105fe0c1c38e8b89026b0fc409a4a6195521982259c319041208c40d9823a8463003c00481710632013411884b293e7076c551497b82021bfe00786ff15491446316897a84630824007800902e20c6415b804d009200544d789fd0a221e6c31a81550ed20ddc5c3826104621582484c299128e28e2412c65307e219523c7c34b05a9149637a876d141e0b0225ec09f0f4905c618c81050c6e1eec4f9402982fa00a2060c3e5088501462f383e90bc100a60288289072a0304028828900521e3c41289af009204d448481050b1e15f44f240c18052149409980f500a22064443883301821fe414d8b2905121e3c4128171073e0e5441a868b067a20ac17887070d761dac3be84bd09b61982060c02900a202dc09c804b15b60b2a028c0510052030409c807101e50896112863c8183014414980c0946f244c5ca46e5946e0b1a028c0510a4b0a3c060c39f0d1620ac22e86e480a300a43c78825026601441e780c114c203b2060c9af020228941ca4051805204e40288bd3005204e4015868b105611742218826815f0a3c1cd40298f1e209405780c10ff22b2434584a5030a14945128289052600a41cc452595920614345839e82e31a045b5852502e22892564c82b159211744134adb855a2b6a5e6c2ab05952cfe1aa821306012b2606087f9015e0b441658971055a20ee0e187608a4b0e7c1cc829313b500a60aa82d1025e00a402840c1851e030459f44bd8f1e20944dc83d30a4a2062105c4611041030610580c106f60194413817d015e1e3c412828f072a2d7c07981591075082e060837b00ca209c5e684ab0d0220d430c868b105605f4057847b00b609fc31f876b0e0e25b41ca833d06aa12f440c882905360bc45af80f301ea034c021812f0ec201440d9820a8183030441940af815e1fe41bd80c110660194372c0b9104d0306343849b095e2b245e88652815f045c06080af0ec20ab43724bd3851e0e7a5e8c62913c91e6e31a879a8a4b149441a4bcf8af2148a5e6c4ab09322792564c3f1093615ec4f2407580720e7c1cc825300ea2b2255ac4231569121624286409797161c2bc88b695cf2b9c0b64aa3856e143c0d98aa29423074c5084bc9841a15f42d78560978f04143e3491f960e1482426c631123d1e1600687848b43003c426410d801a04322cdc59b07a216825acc27116b1247e1ec891e9527002454944b3856e) (ReplayFast.packedGroup 6 0xe2445c243048e2d8a228c5890bd10fce22883f312c2096c49d44af895e222a4e4c9a505a20b2c0e181bd055e1ce24bfc3a70746146c43a496384b6171a465c49b17c9228e31b81050f760c0a333c5070fea199a445c5910cad20965b38b288d871db45b386c28f5f122c64146c38dea1494160847f150917ce316831d1049160e5688c4d143914c62c1820d046904ee284852281bf02dc5c8405f929215cc5de403998ea04ec06f8bf100be00e440645038efa1db4451405f97e204ec06f88dd10b2017c415850111b2140c37987110ed62a0451c8a1b0b9e146411388db11ae29bc3f6450385320d243d7892b12da1e2c54f8503088e232a281c41b191914062a0889083631814166418f8c320a6437b83490a0214c437987110ed62a04494818f14360f4c00d809d08fe12240d88503032617cc3828ac88a630a641a4892b12da1b542988ac88c871bcc3b5892908620f4a0c7c3490706319c09f814112c62c7206fc05f027620ac0c7880d16922104150885917e202fc1a486c301be222c07980ef02c2032c4bf40df8f5e02fc5d582af055a037c3b2418f8276017c415885905320af45f883491122063c42089f10a8215142a388d911ae236c2838a450b0a272c5378a1d14be069419983b30eca2a0456280ad0de628cc62f87070026190c39685af139127c65f889f111f9063e09d889117e21ebc2a085450a8e236446b88db0a0e16145228a5f0eca063c47e4bf182762f825cfc2af01560b320b8c1c3008607ec0fb826502e12d2618b82ab134a26845a58764946f28dc4a44a33883a2d222ccc50b146504ee09d84df88c2213a0c7c41b0572034c2cc87a8807323f405f841b087e10f401c83eb09be049c25a846d17e6312c2fd82ab055a2ed422683370756035c5cf818e89bf106c21f82d1059625c44d281c30bf62fc41d4413b91fa311402f813b0416106c1a484df1916325a26fc3490f9a02e4230889909be228a64bc4611131324605f8ba991162ea420f86b0827704ec62288fd0d8702fc20d89f1087e10f424b80390d862fcc62585fb055a11345f883a901ca070c64e81fa9897222c5d44bf3801a325a361c15109a91ac616681c5189500e605f80f301da00e4021888b01a6324209dc13b03fb1184401413b91fa31144f8841b193e0d2423087cd02d229d43588713006e1bd454089290326026404d809f087a125c432834914ea1c444958b1d0196311420d8445027607f401c86c30f822fcc0664c9f80be082a64ec0f3029a01e40c744df8ed61ddc4b6871909be2a7a64dc2990ded04ee1a4811702d229d435887110e26074c49586f5163a2a0449480cb0106069400d8193013203ac0fe81f50d8601e4066813b031d16662cc87c08dff26944d0876718c61bfa1fcc9a513422f6c3af43f787f20fdc3314c95838e325264cc1c1136d325e21180d30f812dee18b82ab134a2dec5a580ab0ec120ee0da883a992b06dc3b04a61925625b4530878a965f2cbc3304c93910218645094111860204441834c91855a0ea2647c50f056e25aa646c92b12da0b5c5978a9e991705a42438c8280fb01f42f04c89892e300a1c9c7010efa1e2c29d865f0196074c2d183928223055408841c981760722225c0d7089524c615c8930904b1954412865309362c862bd878286ef18b418e80a90572040c5908307041a081c1bb812f0266013424d801297870ae40818bc300252c3e1218247161e0b524bdc0a312f60e0a643c24d05a92ed62fd8bb4982b125c60a4c57855618b462b8b7a990b028c4944b6b82ca2daa641c93707a5320601a803705b5317e62f89f50bfe18ac601844098ff00ac1de4c7d85562dea1bbc14f06ed31ee009800b0e6d31e62c98c2498ef2e9c018843e98eb237c639c46111350a7614e829f014d31c6154888b18e22ea2445c043007202fc16681b5038a222c5d34ba9817e03bc1668b4b007606d45d483a9087d31c605580d101dd2fb605680bd0ec92f8655988be94b7116442b405f94b6017a4e0c1e10c261f2c4e04a5b8c26017447e81e10c26036452d80db187226cc60d83aa80bf017c30a88fc950f02e4543405f8786296c47e405d807600f402e805f17da2f841ba47db86361f6a52dc0d914b531be05580bb0755228e451843c98c3040463040738c2a036407780ed00e61dca26fc4df070531b635b870a98d7181c5c68a70933f267c5f14c698506018a633c383070201ac1338ae698cb02d4054876498c706d40e1876698570c5c52e89a5015602ec3a84c0f81760b3236cc3ad0db105be0b78c2a95472fb460782e28b57189450645018a0216ac3598aa285171624145823c984b18b46124c6182de04ba62fc6570caa16143494add801a040c56e806298bb162c4034c5b815602ec3af4c5982ce1a9a62bc0ab0176286262ac083014d314e0b181670b9531462c488d6989f0c6c4ff44bd897a0afa626c3eb160328742c283bb00622a9a4cfc99f143d2bb65768b0098970b340e18ba683cb143c0f24a4787862c32371c4cb0b6a19fc5fc86e3122219cc2ff825d148e018a624c45f104d311e22f88bc988b1174608c46111191fd630281e1129a30423ecc7f5064a1f62621c02f0a4d31060f080e916622e341744a29877228a261fc1e105d530f602180f2987718c42688676987307841714c37830e05d40314c35887e)))) (q (q (ReplayFast.packedGroup 6 0xe0c29d806b04860c6a20ac2990c32105464686f30ed610b2365c495094a002a35bc5ff0c6a18dc355cc0308751a8e31283491502267c379816115a5188e04a81308bdf02f400b45a18956126454e454f8176073c16644358a8214f4449441783862d8a090c0a10e220e141c1838102c6099c35380570e761d5436f81210f021c1411c86668243197c33084c3078e15442a784110e5a105c63640a1854224ac383896d07fe1cb432f824d0aa2199c26186e10ea9006630c893b09b200343d7848b12aa058c0b3876b0eee1dc44b687190d5e1aac32f86611472091c182805714fe1cd4365875309860f1c2a78411082e255c1528b0b01fe028421a8019024110ae06c88d286ef131446541438016005450c405d988621ea006ccb3001a0174388892b0e0e25b422b81430b410c6e2158ae6801b0c6c2e48cb317ae24ec21385a1001a1c44389892b0dea1f340bf84a708be188c401878b01960a6418e8a810582069404c813301d6040c0218c1315261cda006c65b127617245eb8cb3001a18b41bd85ef02fe129c18e85430a8e23d41bb87e28bdf17245eb8cb3063623d43e1853f0a861f5454287d286ef0ddc00789ff115e1d0a215c13f028217bc16b431b996610ac2d0831b0e2224ac383896d08ae050e22f853f10720a84312877b0b52199c0a186df0d460bc404380cc8637168421585c919662f5c1c08383185a09b435b831b0fb91ade0b185a119660a8431284570a7e173432f87810e0a08e43bd82f10cce021c36f86a30199199e150862519460ffa215c5c917ae10ac38986f508be16843118c851005188e2a182ab062e117c53988928b43003465a442b801a32cc21580a307020e0c0b185a10f02257c4948cb48b4309a413880a3001a24ec26c8cb307ee1734331865f0bde188c16086f308ae24ac2088ad910d110ae65983810b922f5c13687da81fb2dec3fc400d99661684006805d0e221c4c38a870712da1bd4333809d16da189414d8a1f140624f421585430cc2197c17782f10d6e16940ca814708d603f436685048ccf17245eb87cd172a31d218dc53f0a862114542884280bb172465988f517ae151c60987e3139a141c567400d8b4217246598bd71276196c213837b0c5a1f340bf831d141614fc00689f1149e32f402e8bb701322adc031400d863617242a18547001a1f8a18dc31d06361f0a2d0c5c90b42199c38986f508ae2db42a38c1515be200a60ac65b06f629c444746678b922f5c2d08cb312760dec1c0826d0a8e304c3f18cab0cce2b3a412c2671049199e309866681d3184c0744bfd8c26310209ac2b102692fce3078c1c872718441c94bcb8bee2fca4d1c68513452b7618c8adc800b001460d4ba58c26305a371c60d0dc503a600280e8826b2e9409a4021838e00822f9c319193d144628885f29787184c61f41e78c26079a5d0c5fb1741030624e80c09727141c4a64531863614c25a5c5070a4d282e1588a0a953b0c645e147f58bf61fd2531c1870a2d27ae24f8c14935319ec5fe478f8c1a30ea3b4c60d18611d2630789ea83cb184c0f245c58a2626a22c9c323134912ce18f878e853f16145e5409587de31fa006c62d0c72025425384b313fe00343b48a9d0152298a006c00d1695025631687e505620a7c3e984a30926164c3a4820d0a120c1c0888561012a171430986088b430ac46598bd71276109c29f89f1014632f42d083810e2632b452786f506ce0d945d282c700c625440d2804518562a3a2d0c5470c5a09945c987e30636168460989ff0b26070425184930a5614c40058013075132f6158842706f6087c47a8713195a293c37a836706ca2e94163806312a20694022829518570b840784a858a0e27324f8c2b11276109c22b8cad149e0d9c1b28ba500c6254402280f101b230ac40547db8fb627c463a47db862e1f6a4f8ca8513e132ce1a48cb506860cf465e853f0a8632ca65ec33d05622dd45674b4b800a1d0a14fc7d313fe1f0a04ec09d053e0b0206ec2b116ea0c5c5f88b4b134a26843a1853d0e9d00ee01d80dd00c532ee0b383869973151c44c4bd797ae32be22f889897af2b3430c8caf17ad32de13a8062995f0d246578cb58a8e2082657c343067a32ba659c8451086184c3fa8b749963115c2084caf8a7e151c6574bd7996218f40cf8bd699631dac3bb896d0e32197c2e6838094a709b45298b9a995f20e4656c457084e0ac45278a6d05ca0784467419f833e1c4252cc61514b132ae2c988a7139932a62e78a1a978f12545e34ca78b1a3092531c0b50e851b6e38486db03a9268e31c89a30fc618a43158a6317ef004c0058bf694c7128c5314ca5865a1f8a651c2ef1943065c0ea4c9f8206327c099442d925210b431f4c9f892a12945e1cbc30c6a004a64ec1c51589320e2518650958b1a145624c7588be200a637c5f50bee1a142c28b47968e317e3428585114e1482626c45511a52fce2fe850f169628625f8c1c513e12f9641c831713422e464d2873696c706d43b14a718552185406c807314e226cc637438582ce0e12538c2a90c2a03640398a7100ba26cc05d80ab07590e1613583849693254c1664b2987861e4c4474b1d8fa61fbc06fc1bd01bd2b162c288a713952a9623f863e950b26840de81b503861ce2508c92b12da0ffc508865e93e30aac552496180560eea49dc65b06f6) (q (ReplayFast.packedGroup 6 0x181c62543db87b60054005801307520eb421d49458bf2050a457c34b115d15de312857692830ab44e7408b81160c0a49dc93f1291157631a89cc897b15bc320434f8c6a1822138c5190ace15c425e871e81b71bcc3b580db057d051e1a782f1028e1982134c27104d22b9a19acb5b07020e0c0b18b5885f30704142858908a21bf42f0840d136e013c11b823d0aba096c19a82f905e60fdc2e3493785362522496c169070d17c62638b68869b15cc4dd87770ee2257c3a285f1057d092e1a682ef0496197a21bc60b086d2486316865491170f3c1ec859e9107183c5134779851e1de40c6894508a618045d14267868a099c1c047a58b0e17a23a5c43f184e10f209dc58102751bc60de8afa8ddb130427146e1951e32dc0f946dd867e2a4449a8a748daf300c4f846d3937224fc49e46cb836e07ca362c1ad15011b0e3138bf48d83064c34b46b3870624b43c546a3898e2f1a32ec87308a5190e2da8a2d17ce179a229c60f144a0fda17ac9f9099618345b482610e962fe42f982f506e605641e184530c0e10840a142f58be61834265874b13f211145bb8493084211e417a86548be7162c641414f8c1a27e42658699029e2da413083728aeb0a6414d8818876f16e42ea83b709ed1456602857b11b5129e4cb88ab0af6238a244c14f06e510b649b863c8853129c1994415938616444e844018aba096c200414387b6004c0a143f78cfe19c433784cf17dd0fbe23b8986878b12242ba864086ef187455242a78cba186445a41ff854e07fc39641d783ae068a126c24d0cbd0c6e1f78960836327b40c7cb450a45048660481b1022e048402a893b06f6063c139c6850b0a327462f8cab066624820d8c121001a015449d845708be223c56c87c903621a1464e8ac518de05fc25388391006069418d86a3104106c6253862d063a195c1bb8996831f1a142c288a70c5a2d1a0b8c00f0e9d0486657812104e62f5c02a893b08ae117c44787e30b1207044db81711072063c401894112a606c20c7c45f0f3e222400688650f42115c447861909b20a6c37b87cd02fe0c6c41084150c86063c050431b81b226cc07686b501521cda0b8c1710626200a0b8c93b00aa1e840b888210f3e222443284d9082a063c537889482e31b845364121995e09cc02a85131276136418d812108be10a44108839078a0a84401897902e2254c0d8887a824310a402a865b06f6115c22f888f0f3e21943d080d914e22ff44018b29024212ec4ab431b84e62f5c02a85131276136418d845f07ee10a622f888887ef20841e2880312f20aac5a443c58c32326c14c8643142624ac640842d02431bd4090431b8636117c3d086e0863729b416dc4570547117c447427386920d0c19e845708be20e45db882082db18ac24987ae8283049405281ab058d049634d87a5034e0afa090c76d14360f4c2ba8431058e06ac36140e98a86230206dc519143501560008019965e2302000cc150002006449d8c130d0a1f3429e854508ae05fc253889509ea13ec44787a1098a133420684070c22018c0ef85b716de2ec463d40018032036c57b800d12763024000854500aa321407440018032036c57b893b09b2117c29e88890f3e048409288030532028c4bd8b1f1252058c379891308ae24ac38a82d50702090c62986c50dba033400081d48243003431282a1024104965f28839017631f202ac6f3122624ac4b687150d95006606d8af7127600645eb8c17001a136430c87cd0a7a151402a87110e26028437a876d13760f4c21889290281015622b853d0c3200341c0838300d60c6c09287810efa1c143b683d3143610a428a86b305460a941398055111605b406686c10da509ce03582730dda1bc436e86d703aa05b409f82da8283200c3f1832b0be50496035865f0282091c092431b87020e0c03589bb04ce1dac495896d19020fdc18d40198a8a0f1426c83810706059c0b188990c32255400c876b048e220a1e2c7130eda255444c401992aa115c3b5892b12da32041fb8a9f060a006439a83c508211b2e1fb8c8107020e0c0b38163161e242a06dc0db04ed03a607488028be71f2440188390fc622540bf80b7001e17cc5e4873700961b2c09c49558c32255200cc619001a25543b5853d01420062074cca51345036e60a853d08ae293c2a2853d0b5a225444780d901b626cc0748736982f151444c412584e604940b64c1588be224a604c45f15b12bde57b8b959126117c4604af786922d8c1a1833d172a2bdc41e4bcf88b622f25cac34309fa0cf45ca4bb794da223a5cac2b116f714f42a28b7511292d8e624882096171514410483f961620fa597c54511192c2e1548b7e95ef29b456fc8bd08b622322f8c5f10a352a763f8800f153a1d3a4b5cc8f12d52b66446800d112d1aae2ff86290c561aaa569c57f0f0525ae4b58aa185720eaa50cc47d0ad315d42b487249417103427947bd8c6a1ef24ffc1c3018e0b324f8c5870a41273631b8c0292af1df454f44198822106439948cb883628fc3de8c08816302c40618764915f25b44958625165e1dea434c09508851f761a48c8a8727186437986f512da2bdc1c946eb8dd6286a3edc509179d1f4e3168c4e8f8705dc5be47af8d0a2b42366c3b90d991b861b38365145a25440318045154203c2366c0bd088500c601883a8885b1c4c380877d1472) (ReplayFast.packedGroup 6 0x1d3a085c21f0faa10a41bd89a311b21edc4e185f308ea0da4513852511da1a3c1388349105e0ac43f28ad706062544600810b0922282c031452593461ebc46c4369885223ac00088111346236445688790f6a228c46181210916028c47685250cfe0da438988e9105e25e449f8c8491470cf410f89a311b209c43d7c67f13d909c621488eb000220441bd88ad10f21ed4476868f0c32172412387110e2625b437a876d0cbe2d6c1e98a1b0a96123413883c8848f10a412388ea88eb17cc21488eb0faa0dec25d8475067a19a4476868f140a2a7c2e487810e32091e1c18247070111d62f989a311b2139c4e187b70f5e131c23b847511da0c0c5028be90f751ebe6008801041a255a2f9cacf11d210a41bd89a311b200043db89f105f223822f8c189144510a64d188d90be2289c4d188d9093e10a4474854314262382214c429134623643168919093e17cc3d7857b1802213620e8b148ba3268c46c83c3112a2c24548442986f6268c46c8001108a213410f88a308521744461812111da183452645d18bea127c2e88b729147268c46c85f18d0a27b2214c5f1112a10a42a288e08853268c46c842913c62c3c50284a30d5510a6422884d043e00041bd89a311b210a448c8a0511d917c64f680011022211442689a311b21edc2bd85850b1630044708493126e06b4379896d0be223b43128343133e2c6c33045f18926131c2f885b90baa254427b4429937e10a4329484d9146213447689a311b219ec3f889a311b232ac47b48a3909a23b43f889a311b219ec313858d1232289a426c7f1000220444d188d9140a127c56788e90d0a16343288b0f14f22c4c04c816113d11cee30f8bd08e6b09842e341b18b0a229c0d8472381321f82374c6250405000e31280028d970c9c5df4699808a1a6415a8bf28d33183c3db8043008a1d3c5128730824b04941bb45d9873e0e64143890682e302a405a817085270e641cf8293120d16861a580a0896f1684099440580862e62182c1d90d950bd60d28aaa829f026405e82c7120a2a2a07bc7f106321edc0258049009a2a744fe88a28003289c000807385563242023c679137d0006023885d00e620bc42286db11d6268c46c8305118603dc470800111da29a433d854311d20bd452640f7908a268c46c8305008e2174039882f0db623ac20288ed135219ec0a7849301ee3004327850916a5053e4d188d9008e2174039882f108a1b6c18284051186053c5264405808e281442e414f91d6011c03988ed0f9e19ec0a743e3817e2552182c0bf008e2174039882f0db623ac24f895484df18944c140f78946124c5878bb91801011e53888cf008e23b43068ad90646176419089a311b21a0c265818b0d3213e442683c307ce2c2425b404795b20c7c3f8832311d61764474830b108a01cc41783210faa268c45688790f6a0d2c2b7861f0542286c4ef894b0ed61ddc3ba80f701f203ec383896d0dd2104439681ff04961ccc39a873b04021a943848305008e1234137840507c6007c11445d995b20c2c422832311d6187c039882f05420c7c3f883210faa1edc2e489a311b2062c53888cf0bb223b41a587230ed62bd431f88c308f629ea391c61f0e0e25b4396814704960bc454f865f040203ec39145d989961a2c27c840d13b617641ce42c98c3e0d2c050876b1375017616882c90c0a0172587c62b0c52300257bc61f0c3221141ac88ec95b326844d28bdb0e9d2b1613d8396954b0e7c1cc835d134d01ce03988cf08ae31c446140738552286446180bf00e52a4622d88ce94db10f421f84911805281609088c28eab162450243c785622dec47042478cb60dec01c84d906fa058c0b38619115a1ed4536876b12da2a7c32f82470d4e1cec3aa84c3078e1044538c45b112929b60b18619115a21e43da8b5b0c7e18f423d83e10ac620943f88a0511c2186c5364a058d9a25643a781bb83762812536c8ad10f227c41e448cb89420f0c44a845b0a8a233c47080b90ba22c6453c88ca8db722b443c87b51432092630f833f054228fc3bb863f0c7a0f840cb870112561aec38882f105de0e0c234854d09c2046424741978c3e28fc3bb863d0c7e0f8419f82a105aa293c388870705e20bbc2348249032e153436d4a4f867e0a8416a82d70c3e18f431f83e117be0e0c12185cf00d604fc270890b15ce2d6c4124a3f867e0a8438c870504722f7c1c182d505de2bcc121806b16f23282513c8c31433117c44a494b85e2252c31e4a138d561ebc4f649cd8c5a23ac42e863311da273446189cf13f323844f8c5451129273e4e788450c6e18d44e185fd0dae27b24e7c9cf076617fc2fe843b07e214824f6cacf11d1273e14d85fd0f6e273c2908523034a06dc15f803112261dc44dc847b12b1273e30b85ff0ac6155c31e8c010eee11c44af8b51127927362138120938718dc31a8c00936715e42c3800a9347118444a49978c7e286431e437796ce0f141bb871e884310842248a3f09a200e20abc47702ad01060e38040930f2e845ba49818846034c227497b890e12f2358c39f072e061c4834195830e0e7a001c24b00361cb4178865f0aa2065404280028407092c00d834b0ef60ffc396865f0106064c10140b3855e02cc3584979985a2f542b28347066915962b28b5b17aa26045ac8cba92c315d415f495787de0bfa4aac43d083e))) (q (ReplayFast.packedGroup 6 0x42e01e810a8bb300f42ec4293807a0a4a0a7c03d029d05be01e816e915f00f44574031807a00c2358c03d0d61236601e8bd88c8700f432146e1807a1b82371c03d0dc5233e01e8baa8db300f436c48cb807a315a2f9c03d0be5230e01e8c36915b00f461745c7807a171a2ddc03d0b7516d601e85b4914f00f456d42eb807a0baa451c03d1459225601e8b2a8f7700f43dd4883807a249a1d4c03d07510ebe01e83ae87ab00f41ea4879807a23fa1d6c03d07590f3601e83cc8f8300f43e04115807a0452439c03d15711c7601e871c90df00f4512486d807a27f2433c03d13b5217601e89d6908b00f44d7482f807a241a408c03d1209018e01e80628feb00f448047f1807a269a3f2c48b0c811f5623088968f9723443e2c45b112d1f0e63580d90d691ed60ed82f48053206c3e280291061023e01e837b0cb600e41e683d511fe1ed404747b7862e24823dac4d90f6727ac1ed47358b720d84339452d8a5a1cd23d7c52d12c5100629684008003261c00047ab9106000221bc4370001190e3218000882b105400047a192d600023c2cae500011de650880008eab29040004393872600023a7cbb100011b8e5e580008db72dd400046a39776000234cca85000119765a580008c27323c00045838b060002308c9c10001182e58080008be72f0c00041e783ce00022f8c9690001176e3fa80008ba32e8400045c7984600022e0cc39000116fe5d280008b771b8c00045b7970600020f2c1e5000116d65fe80008b5f2e4c000455f97d6000229cc9ab000114de5e480008a6b27cc000453396620002292c7cb0001145e5c080008a1f29bc000450d93a20002283cb6f0001135e5538000897326f40004475943a0002229c86f000110a6557800084c7098c0004409897200021a8c35100010ff654c800087ef297c00041e383c600020efc1df0001076e0ed800087df16dc00043c78b7e00021e1c5bb00010ede2d78000876b143c00041e183c200021b4c60b00010d3630880008677184c00042f98a5a17020f4c52d03d10bd629b8000856314d4000428b8a720002138c5330001091e29688f6842b16d400042138a1a00020cdc507000105c629685c6824b14b41e140c192060002050c5790bbd00fe14785e8807b00fc01e87a10a82151422d87b70f661eac3088b30811f04843b34001944e268c46c808f10ba0004344818b093e02845198a7901823004328857b0afe23da050c895017a268c46c808f10ba0004344818b093e13d44c780a107ca2c3c1de86510afe300c2628a90814300044d188d9093e2d345484001959e23a44d188d9011e21740c5868b024a225451e840d1432230c000881111d61edc147839d067a2bdc55c890713b620bc422857511da028422d86f301b6233c49482bf11c2106c04c81a50fb629b2092c08f10ba268c46c8acf11d21a2c50c88c300022044475818b08f612440b8828f024a0e74076882f067a2bdc065863f145e1e2a0b8c0991346236450c88c3092211ec047885d159e23a43458001102223ac0c5828f073a2bdc31f877712be0494494882e824b023c42e89a311b2062c345828f073a1edc3bc835d148e2ae426b85f082170c443588399051a241a07bc09d0249023e085808f108a10a447589a311b21b6c41781710d32066c4768a05068609c407b4171811e211421488eb13e2238436d882f02161fc40e089a311b21edc0b8419b811e211421488eb13e2238436d882f0002042c3f8837b134623643db869911da281456788e911960be20b8c7c303ee07ec1288c68821710a4475808f108a187c00088110216238460c89368217042c476842911d6023c422861f0002204414d89a311b21edc36d8171105e1f5430786f71186273c56788e90cfe114c0c4887316262c4423d8c010b622a6c1234171821623b4513808f108a10a447586db105e268c46c817f000220443db89cf094219744f6410b811e21144d188d9140a0d0c08580f791961f52067c1ad0699023e04789a311b2033c47688cb1409033e4f689a311b2023c0bf87b70c6627c447080f7043e066c0b8806100b20db4267810107ee057c2fd89b7019e0c240e389008337268c46c867f0c661edc2bc858718021a8c24a84c70bf20edc33641718cfe28b44368bef0bc103de3db87f101ee0c640b881c118c20a2a047c37b08520004047833b13da289c0008811085223ac4d188d913e223840e08589139e1bf43aa83fd136e148c248860516a9023e51389f90faa023c3f8821313da000440883691346236421488eb0f6e273c23a8959056e142c18083030336083c1f7895109ea13cc2ed852284270da44d188d90f6e127424889c318020bd441782b10602084c10a855f12a21e141e38a450e9d0bd621488eb000220444d188d9093a1244600847b0532017c4708acf11d20ed43ed82f511d90ed633f85b10af22b021b4c33d0216174447642478002204421488eb1346236402f88e1048e23a433f82910b6215e42f0424791ea24d425e410b885223ac52982470e261db44dd83d31436238423d85630b3211d2047c7d5134623643db810b07a2023c513849d06d20ed439a8acf11d2163c48643b593fa06242048866811f289c1bd89a311b2000440887b7093a273436483b50e9e02b43ce82b906020c0c103808f12a2145c03143b5817a0ed223ac6cd12b2) (q (ReplayFast.packedGroup 6 0xe20d8c689156505b62a3846100220964458816d1172085433f89110b760f041fe82f50bfa077c229806282db096445884610022116c22f88a1113a06c4345828f031600041ce8b1310460cf4139876902da2e2a139c29904b222d415383930f0224a415f87050132069435c81f28363106c12c81b1116a0a9c30c877d0eda0f4c31e847b0ac615144548a2907ee256438741b190a2106c12c834d08c20044543849f12b22fa4047861304e61514454416d851e06c462f816d180509d650b82be84c7117c44e42598a82222210ecb971189083e1a58778825f0c341074115850609d403140f79186077453286d08003000406040b182ea2df2008c0b1002203dc1b9893711ae07042c4821c81bf0a8430f80df01b501f629f84d6802303dc008885905020c3403e85350366082411a80f70a7e14f462888da80fb004442c80f700fa20340de86be80fb0454008885901ee0c34140807d0c721ac4461838f040e140413183c707de1a3208ac01110b203dc18682810d6201f4008885901ee0c341408115117e0e54008885900fa18e419e835906a620bc46f868d10562fb414c807d0022216407b804514c6275406588d705ae24ac06d412d820612da06fc53d0b4102c607b801110b20c9408b828100fa1ab406f8bdd101a0cf405888410c3e0a6c097809918ca24f40d986f312261c1c3b882ef025a243a097c29b00fa187c19e80f7064a087c43887ad025e0124433887311be20ac101847b026603d40aa894b05e2018c2b1870b04b2244c11a81a5143d080e14d861f13721b4c555876b12561c1c4b68202825f0a6c30f8139025e11ec1eb401186e610c407b89510b12070437e837b00720a1421784370022143c21682f903d208d411b805b0632013a21bc0f712a2070437e8589050a10bc4ea80f7008601143b2800f0412013c11b443181ee25440e0828503e510b60688748827b187c52a894b085a04f4134442f885e10da124c61f147e065c12487770e0218fc37a8431127910de4a8837b007203dc48188db050a16244ea81f3008a2acc45f82850b2a135c29183fb0c0a142c2f18bf304be07a210ec28513aa1f6c02286fd03e6013c10e8236885f01f4420837b01ee229443887ad034a06cc0de81bf03821d9440688d70072287c379891312561c543b88a4f0a7a20ac1b481e108130ad45c4423b841a160411d43cb836a076c4a142fb855a06d416640f781ee2034398895101ee20340e28ab3112a22fa112c187156d05be02281fa81ef03dc415816f11fa036449b85b511ad05be07b882b1122049447e8b0d08be22fa07bc50106e6089407b833d00fa18e40cd82fb11be08541b484090e9e2f84522816f0ec9053e0d2814f087d05be20f88fd12b202b4069878f087e03b41f5816f09690bee112807d0c320bec48987710c7a18fc2b1847b09ae14341fb80311566256445f42fb86e603dc1a48859051e0a6454082c1034a02640f988fd03be1fda112c7ed01ee0dcc46b807d067a15cc0d68299129214f448987710e2a1be43a388a510e21eb45b3863d146e017c30b85eb0c3a237c28d822507be10bc3408725091e21641a38345104a31641c3424d8a160eba07bc7ed01ee14ec280890303a60a6403e887111b60bec46f824d12260afc0d289430071093630c87710efe09340c042fb92a2089e0cd84368303186454f865f16ce0f4c50d846707c20f2a07bc92b0e221fb403e818110b20a6438086f5057e1db41c0822701ee19020c0c18110820a6403e87010dea0afc0d2876d1206236c07b82fb0d020f4c46f42fb851e07cc0fd8045105e0e745d6825f118503de23d87ed05320b0404c82bf035603da112c369042a19ba07bc07d114a21c43d680f7117e27bc47e418180fa1fb414c87010dea0afc3b686bb0c3e089417740b18fa220bc0c0835706aa0c3c0078049016204bc56e82fb0eca06fc43b40b18fa2003c03e882f03020dec57080b1101a045445f4969833618224b1c031087d255e0ba884492ab161426b454f8552153a46ec2150cd91cc605f8be080fb23745f0807d0e62216448184970c56236c50a8ad112a3235c49bc54511211cc603e88dd0e622f82493c62904260edc2b0473190b21cc44938c0518060fb41f288d70a86236c50a803e924f14044934935867607842df841f0abd249e42c876906e51fde46188ac8e63140439888908ed31a1c147857b076e1782398c5470a8a236c23a88d680e3076439882eb06b621cc4ec88c300e201dc33a46c3918603c228ac6871529094e0928b0c80fb2f8446e837304a60dec01c865b00fa14f446b407d8b92292446f85850d862ffc4f587f70b6201f2129c8dd06e62f841bd85150b921da44f586290072290c1b482528ed3011c01c45158b920dec2c585150072172452182150ed223f21b9c90311b50d061a081630705094e10a866f0cda1784610815d10da094c4378372924320bc18147e1867a1f84065836110ce230c535491986221ac2000c001008a21ca483c87307390e361c687f1120b035417149038a8e2242480c0d500c523fe56582e49107077c031407980f2018a107c5d90d6205d444141d7856e083c0eb48f7851a19d2088c0110412003c088459b843e166a476c7f10729238642f87d511c123ae20d834d0c1123a615b82b9002d238646d8a15093e248201ec03d1549) (ReplayFast.packedGroup 6 0x2c52229c3d70ca1079e41e85f503ce2162111c5b501a218420f3cc1100f220243d3886b08a6231c11188c902da209c3d581e10c0a13ec0f3422388a6231c30f85c900f220243d3886b068605b441382230cbe168c2d3805484470d0c30f829b0f021df438c82390eda0e045f1872d15e6243c035824104461d92229c63908a623244158431092621dc4118213031e0152074c8a30bc901e607488c50a7e01e2444c18b073909460c1806280f300640cd81c510f6066c0e28527004a00bc202880501e6053412880788fa314841f285de890b15a424244b98ece142c43d40e98bea03a20e7c1db0ecd03a625c8019033603a45a9888d033616140e2887b08c2153c0108043039e05fc07944b98032066c25c828f080a21ea2d9c4a307b912e60e2801882df05bc03144538c4e12e41ee845309461f4445185b290ef124c218878290e313ac1f380108b7710c4328446b854218942dd82f10dbe11ac39384108a9b0e5c1cc81790fe113861b187f087930f0413841cb867e0a8430f87110e261c1c3b682ef16b618fc29f854d07c214f41e441198542187c19f81970f1e1c0449587770d761c4431f82ef05e20e0c1f084690a9a138408c848e81d303a459788c1039617d426b40e981d2162442cc8c50b1f151c44640e98b1e03a4462485180aa21522c7c8c110a22324608858f0c62128c29e83dc90a3015437f831f10a921060bc818d00c520ae4638055104b092456848238b162c82406c8c706461bfa402c19b038a253443d42c98a7a0b222d9c407081a018c3c185b30af617823fbc40d0021163e2c7857d0f051fb630684a10ce11f4625b866b0f9f228c2f3451b95021be448987470ee2292c28d47c9890e2aaa2ecc30d0bb20e5c0c6882e8b4f0cec2d346b181ae018a355c3e10a960f2234dc49308621a42333c24906e6160a322c87316fd185e03185b30bc10286050840d083628a41a684eb12b22d3426284c70e7e300c03181e30a0d028627380a10a71172e05f8c7701e630cc54145518fb6303229cc49d09221e1a0e7c1cf181e0174155833681430edc05043dd86d22372161c69b0b95092616186ab0f9e0b0c358866704920714090880884931f3c314862b0d220f7435886670c5a185c32281a50a720a6c1a18a1f02421bcc489886b0e0e25b438a81c105de0bc4330865f070211ac2a88b9715e105b60b68248827b05b409e47ad82da265a3c7c16d147d065e0b681968eff05b4527426982da09a21bbc16d06ed15960b68564866b05b419a456982da15a23bcc16d10491d960b6890a8e9305b4633473582da2daa398c16d15cd1c960b68b568d4305b4350471f82da2bb2387c16d15fd0f260b683c8891f05b4247469f82da1a7a384c16d0e111b5e0b687248d4f05b435346ad82da29fa02bc16d00ad19260b6871e8b9705b42e5464782da2d92322c7cf0cce04842fac541111914e6090883c858b101c27342c38c921b5c3238645058a199c161835b98ea2022162c5390bfa0a3c53e852085870ca435881a50cce1f3c31686170bea17f4162835b111a1f244108839112e028c161853f041e1bca1adc54706b50b1635881c7036e0f3433382c50c03225c1adc45f11890b163e786b1034a199c31386290c5a185c2fa86010d5a25bc19e887306b6170c16285a783c217c2162c5a70f02257c162809904491b5e333862b0c521b463c18013002a002c33fc45f0e6d191e29c86470cce304429c845d0c8d19260e286b08c8f09cc33f45398c92189c32385f50b0a18ac31485910026002c00a83ab0a72144c29f88aa8d6318ac31485fd0d62004c00a800b0d7f0ea429346b18bfa164429146ad853613f627e883c8d57199c34acabb10a91a4e0908aba8d23214c00980150016023a333c6910cce1aaa348c6290c56300c2ff8691088212a45fb46918bfa18a43158c030d2214a434a81b70d251a56314862b002612a435546938bfa18a43158c030d2214a401687368d23191c355468d89421122321c28d02dd098e0e28b9e82db098c0b6864311511a2e0c580ec82db22240b688050d130714453468588362eca274c407093a13a2341c40d10cd01ee275807b09d119fe21886588cf70f5c27485850baa2c542fc866c8ccf11841eb426384c62222321c5451111184e250866c8bd70f5c32a415189d2139c0a8818d00c621141f785e68b770d2c33345a18c3e252a125c6250495051e31281468a030dec46c44fb80b2190a27cc3cf0dad13de0c388f689eb1a0439a40398d0e00e226cc4d90d2112d626c84b48963136425844f389b21a4a278c4d90d290fee26c83fa881f136420744d589b21352008c4f9002113be279801089db13dc00844eb89ea0042274c4f10021139e27d801083130624008418d831a00420b9c173002105de0bb801082f305e400844c5898a004224ac4950021124e249801089cb13bc0084491892200420c5c18b0021133e2758010899b13b4008440d881a0042265c4e9002113262728010898f133400844b7899e0042252c4c90021128e26380108943132c008449f89ce0042203c4070021127624e8010886f1294008443189460042217c67f002110b6250801082ff05fc0084183830600421fec68b00210f5e24f801086e71a1400843538cf60042153c683002106160c2801084e71a24008425987e22cca01cc6790d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x13b2170c42d13dd0b7e01c8510826b0cec0f08409026a149454742dd88b6001215ac42f0fd90ace109834e8523125c315884c84a7125c51a424f82fe10b42754205854e0812108c3fd040b21041ce41ef93ba1cea094c5910afe004a03fc4a3092613b2013c189008a01fc07980270252139a0ecc4570009075e0588004833b116400240b188b6200a054c8090242205a002c0a9000a29640f0825301aa11742fa4005816202a406c82dd000a31aa06ac0b10152036406a8c6b14b207740f0810900c605740928792821301140c480f081ab02a4058861501b21ad4002818905ba1dca058c0a901b200f42e040a9815223341e0803d0d4502a62a2888e812f0114031407180862e7201ec0010a7e150429e8897109e224c011807101521cdc0e384050522228c06a80ef017a00f4017888d012e14ac22e889b13661774252886f171d02a62a0853f112e14f4449807113aa00044278007056a0344058888d012e226c4e28bf3114603bc054845d085e06241fa40b18a8214f444980d10a7e225c4ce8071804600044278043008a1cdc13182b501a2200c5f9889b00e206940f682e3067a025c056899501ea0554031836510720a6c312841280e3011402180230e6e0ad45f9889b0002213c04b80d1056a0114056899500e20b9c55185f702121542038c04500e205540f981dd00c5025e090888c80e3034415a8043114607bc5d781550bf22f14056809680470acc0ec81b70dde0c1412788a3050a035417183670fb6086a000c1d7016203640718001004606740db80710bf231dc56f845708be0842011c00103ae02c406c80d100460e120ebc1d7040a1fc40fc41d78002077416f80d903b2034428e81d685bf077436142238a82223a102c35d1209009e01384e681ef062c07940b1800207b4022887305c5000605880f7000203c201ec5f705bd000601e80b1000201140f7890681ef00f40ee800101ed00f600080b1007a088c3f88389120903de06a82e11332018a058c27b01ed0006058845b0002077410281d701a2076439b80bd123602c2102c0b1000207740eb88c303b21ad41028737015a246a102c45b0163081400081dd118602c434e8211808a19144474205800207740eb88c303b202c410280f10d6a01143228751015a311a102c00103ba075c0ec80d101b21d4405e8c4683af230c112890101d900060588001071a296407b81f100860114439885d05c60e542fb85f901a2035407182cd00c60bac31c86df111e1d440eb81a3040a084419c853d119a1d2c62346df800202c452c838d03e2010c022887310ba17dc17180d101ee0e5407182cd01aa018c17586390bf2116c39b81d70346081410883390a7a224c3a5891a8857116c44d42eb85d610ac447846104e50bae22d889908b209ca16fcc43178902c617580b103e203dc16f80f08c6b231c05e876281630bac05887f085d717ec31a81ef05d518d607b82b50566010c39b845b0f861d422f9c45b180d00062f980008bdf116c44c455b805a03ca28ec02d070b1cdc1a0c45b0ea1088e0f880f7008a241a01dc6a30446169c2da85db0db60f040228261007507562218219037701dc07940578f961f5456688c500ae20c42ad88ef07ae106c5a68615161a03645f48b8d089a304c262824916a9015e56688c50ab623bc3ea83d7116a147414d81bb067e1ee456688c5013202e42f7893d0fae0644379891312561c5416a834107020e140e9824300ae099436f81f303aa06dc123451d959a23142ad88ef0faa0f5c423851d0f8a234460989ef0b3217ba28ec55b11de18b456688c50faa0f5c2e288e3094e107444b843b17d21474474845b11a2150447545c58a26304a0ddcc130fe62b34462855b11de1f541eb82490b8a114c52488890d9a06ec047455b8faa2b344628c13112e156c3668959002e142c31a88311172116c42388d10a821adc47488ea8c6b225c15981d914b222c22adcc13112e2b34462837b093a124445986351062156c12988b08ab70a542ad85a68c6b142456688c51172211c31a8541148a23a447587ca917321f43dc854102d922d644b89ef1163116c46848a9831205dc0314377883e0eb204ec76d013a0dda452c42714d2092402a486d8c1a1fb4336807b10da13aa199c21f06652286336867110db21bc436826109111e160e985a30a5e1e1244ec541112d17be05685ee9123103441740af87fa02ba444c3d712b121fe13f81df03e520ae155830b14e509ee13d88c2811b066c52287b507a9022e046808a8d3f0ff444445a58c322a7c32f82d70b4a052434f887e90470ff44c643f5881a011403f85e907ea014a2c0c407077514a63c283c0850f16244864235855e302a083c2b91242041c031404f841a0c342c08509047608d42948287009d060e206818309cd1eae01c84f28b7f151444d4295867607842df85a7126a176c5d7841f04aa228c08a8525052918462a3889a8a9f0ff4581414182820dfe53388c884fb0aa40f08baf0b8d05360f08506828305040a680bf03ef233c63b414d817e2e7c1668afb052e0aac156883510921cfc02181fb03ee09940e9827d10c605343f8427d867e0b54495871116460dfa0a0c1c514ce229c4644009838a002402184050a9e07dc13e81e8803f11740c5401d803e0074163409d813a050227dc45f08b6232446a83d70836) (q (ReplayFast.packedGroup 6 0x126024827a84f309e413d4053843e014a106c20d04f50cde10f859c845b08b413d4331843e167a025c04b04f50826104827a86570cc413d4281850209ea10dc21f04350c9610f87f4846f08dc13d404d809a09ea11ec23d04f50c7e10f83368633087c19c42e18afa09ea142c58d04f508be117827a837f06fc13d41b3836609ea141c28304f5095e142827a837b06f413d4205864a09ea0eac31904f506c6195827a80eb0c7c13d40578c1a184a00bc01700ae204c039860080af227400b805710be01d447781d50c660d643ea8369054e145c102407580ae217c00b8075021606c446241d591e2015c42f800110620a6412b8a1b0eee257c15f81a518260b843eb86190dee231444e8017033629140ea852684af015c42f800110620a6417087d70c321bdc462889d002e158c609819b148a14340eac89711d2157422d88eb11a101d642f80170622238200bc7d5002e01d4000883080eb005c30080751026075444b845b0e7223420eac075102618041fa8075102602fc300411b817e0fd406fc8cf0b9501d642382a10c02005c17087d704ae026434580cb03aa23bc30f8075054e23c41a5877b0e021aec3b682f102360f4a03ac0170c02095c04c82e10fae062c07b81d511de225c3458225057a211c43e87b900ea0ce410f8281073a219c47880df0406120408d848d0b4107560c583d704e6075212bc84705c20a84300801705821bcc12b88f1112e14444584257857a095c3f086a684af0a9c12b818b05021fc419c84b707ae13aa1e4c9e10791005e60980170d121174462468990be015c3448812802f217c02b88130fc62f6c00b47e38fc6231442f812111e21f9c4528a4908ae1fa2371c6050dc51fa646880050c1a12843f68749123a10c44508abd00211f9e42f82e1108e21f43dc88ef066e087c3d681d910611f8e42f80571026211c170887d0f7202fc63888cf106210f41eb88ef066e087c3d647d19026015c42f438d8196035c1c642e185c202e430045018a0209ea170c89708c2117c22d88c505c2234200bc9a51342005a3e5c011157e13aa189c0d301d905d6189827a80c301840ba88ac840f081c13d47c988362d344ac8be90751042e0858918896702ac25947c58cfa095a119c23304f51c861d4843e8c43001440d40f18c421c82044c0f1011203ca2a7c18b0a9e09ea374c58508a5165e03c880887e7074c17a432792561c1c4b686e88513165c193868705120fcc443432d865a09ea3e1c4c509d51eb6150833f0c3e05141c18bdf00d61e4c1778af304821d923c9c70b0e0e1c0c3b5877e8efb161c3e843dd885e12841ee47798af6162c348477386e62b422c4c58904f51d2e1eb86568e93128443645a583ae1fe22d0c34b0c320a6417885a108b61c2c35d87030efa197c2d286aa8e73062c20d85ca8b0711b4008447588ea2094644858284631864150834b0ef608c4178472d85321f2213ac56f04e91c3e28383b7069a1bf61e082f48ddf0054005801307551b7e2b78bbd15011b0e4fb8a1e890b2d9c24243af876a0eba242c7ad0c3a12143924483911a120c44c41c1838209ea30ac5e700a2016e1fd8be700b601dc0f4c9d903d1081615382050c2a19c22edc5a7067607842ed88fe8d4f062c153839c815302c40544569870209ac5b387490d4e2d6c2b48bd30dad140e1c18387068e1de2054c80b0ffa1b7c25d86c3102602a420d880308c215042a284a1098a203c40b819b14520d2454f85510a0606dc056875c81532024054845d09411b7e40586ef0d861b7c40946ef869a150440146df90162ad440184610a82151422f880f1012106c514875d07ee1d3c2ea85d307de22a400846c38a8e200a036c5a300d91a8e407854510051a76150834b0e5917662ec827a8c8b1bf413d45838492160a315c28904f5188e2bd8c5c8a2b12a428a430d861a09ea30ac4b70fe117ae2438b428b83309413d44e1890e05a4582425789c2230c1b08ac4842f1d3410b825705611476193827a83df0d2c0f744e1873213841cf4511883622ba27ac4530c5218ac34889e282d715cc48740fd906603f440c416582ca05ac356425182e6094224dc5110936193427a449b8a22092424d86508a23144c20989fa89eb213c124846108a512be60f83fa893700e442f84138a8e213a1fac1c511290e563148bb8869f09241a784af0ca6126c569424f82ba13aa0abc0b9095a093c0bf888902ae188c5b042d983be07c2107c625041d09ee3f182d90729042e13d810a872b117c3f441cb88360d345304197868a321a0a2c33f05421c4449582d70e261db4383861f032e0bc431e863f028a021c0e5846907c21c3a16cc2d90fc50e363c5833d11d90e26022882e870b142c15b860883ab075427343678072209216cc2d908b61fac20d85470a8a15043f987ef069a28a44ac8739036e1d3c0ed83f706cb175c0f942d985b2116c3f58461093a12443f385470a8a15043f987ef069a066c1db85070aa215e41aec1eb0bc10b66230835d093a124416c87e686bb116c3f585470a8a15043f987ef069a066c52289590e721d3c2e983f685b3116c3f5841b08c2127c26787c101ae151c2a287f30fde228c2bc85e30a820eda152c2a505b10d3e1248654860b09244b4417987fa0e641cb817910890bae19d81e10bb60b92173c2730bd50b8e34084f51082) (ReplayFast.packedGroup 6 0x144c34b412d886a14d2027c30d05320afc0d282f31252026439b804f02fa04b2027c299057e0694179873705720ddc18689290132013c1b984350672190c41743738b2a10f45fb849108e611643d4888e85e70bcc51483b913350bce609828f00e1013e02784350a6e304a13cc49d1441068e1db86e082af124436340e9901224a4413404786e6011c07481570316035416d8ade82af0dcc0ab804681d3011c1b980e902af124c412829081d30dcc0238493104a0bca02bc1db0345011e20483db008e0284074877906e60f3c229862d07ae196402b8157115229e413c80bf0665102602380a101d21de41b983cf07ae0b1427a43db86e6011c05080e90ef20f3c27a84070bd10f3e074805705e7011c05082f310a10eae3a787b501c30d341e0405780ae0dcc4128585033610c41eb818e80af011c05080e906e6038441283d700ae1a6a179c0a1093e0672070c047014203a41b9812505e61a4434d858b152e0eac42884530bfe0f3c4f7897301c20b121d5c0e9008e10b405042f3808e02841b983d10af613d4171c40910a10ad645488ac833b015442d40e986e603a41eb8825086a0dcc07483d7051e1da40ce85e9080e0f6a0cec5c9033903a62e480e90ed20ad40cec58b033a22aa15ac0e90ed20a3c1b985e90cce101c13fcc29033b15145fb40e9851e0dcc2e485410a7a129c2f48893080e015c5fb407f83160e7a02bc57b07a20672023c057008e162c22a807f05e60dcc171868301d101fe023864f0f8a0bca023c2f300ae189c3e9807f081a011c4338877056a0eaa03fc2f30316189c3e9805706e601fc13f84310bed09fe1b982f304fe0b8c25b884500c6179433589988757115c2df427f84fe2ba2179c2f3075610c402343ab80ae19ec31382f30fa61a341d5860d0b7e115c3c143ab8c4e015c33d82f30fa61e0c005801500260eaa346c2f3008d19ee1798493008d17de43b80150016004c22b83ab0c1a1d42179c58b00ae0bcc22ac4a10946301c22d8bf685e7015c31383730cf61aa422d845f10ee1d2445e40e98ce617544df40578b620dcc074867300ae1f8443340578c4e0dcc07485b10af61f4c33986530cda17dc2b082f30546015c22a86a88547079c42a40e98af616c41b984b701d215ec264804680af0dcc31380570545184626480e88b7f124c2188c06813b1bd404e43ab875a0eac22b868d0ea116ce51b8065118116be08a81bf046515a63fc80a91029159640d8827001a20c2062c0c50f9915763a98727196114e6422869e8a4b1c04495876d0e22099c1c181630ad113ee2d980a0893f0284289842d884e102602a8aba86ff028c59d417f82fe1f321aec045011229da19ac04307550c964d687cc82db11ec2438443017302e43e64141985a2f542b283470669039e10287cc81ab124c3e140a18c220dfc05080170b7e239c06a889b015a02f42a0873f036e076c49783f681ab31cc050801707fa218c20488f30282205c06a85bf11ce22143df889b0a82116c0b6819b0a1e23544248a4508360d344f7843f0f2a124429c849f0aba15442bc83b70ac22ad419240a1885a31cc05081771152228c2df88e71136117c46484fb0086039c1ae81b706ee150421f83ef0a3e178227dcc73014216fc47388a902ee228c44d845f119213ec29281c70e7e15044ac83ef099a179a292c177114607ea27dc1b713690286050889a86bb117c39a88c90fb614e43638786814331cc2a2854108be116c47388c911aa02841a685390a0e15e43ed83b706b9102663984090a4a29244f184fb11351496204854311cd1026204842d8c22005a204c24918e600e43b986e90b0a124c2188787033b14240c740d581aa067441a429580020cec0cd81e1052a16bc204852510f510ae21687cc81ab20d421580d4871f22a407980ed008a24020c2c1850f990a4e19e882f071e0a4c3c547e1831a1fda3ebca1f0a32243a149c0cb14d505e61fe829302f11f561568bfa8d4f02fc35346ab9436186432f8a9f08ce1aaa3e9c35308a51ee62c484d68e7302fc39c47a5817630f2108c6190b460fbc32f833d04210ce6140858d030e230c10382d900860ce200fc01f0a0105260a484c08f2b0fbc0ef85f08e6b101c3d2464589221a120a6c33b02990d161a3834505321d9449d86a0890b168c1f9402986f60a642ba8ac300510f3e21d8be9077a0f3c20384e91672139a149c82f031a0a4a016c5890c8a148448f802d102107e639a848483d307a40fc474d8f1a00043ca43bf887200bc1df46bb8d7626840e487428d970ddc5d344b38c521b2a13dc4b304f50a26144827a843f326413d407180e209ea10bc21f042d009e10f80268e732a3413d4287850e09ea027c04f04f51bc6653827a847708ec13d412f825e09ea0e4c1c904f50446088827a843b087c10e4115822a09ea096c12d04f516de2db827a86a30d4413d41b9837209ea29ac53504f51b2e365827a8a6f14dc13d46e1921a09ea364c21f11151146228827a8d77250413d46a78de209ea34cc6e104f504ee09d827a8d132b8c13d46138fa609ea300cc7904f5172e34c827a8a6314c413d45958b2a09ea287c50f04f5003e007827a839b073413d45a18d9209ea086c21f0219167e581827a8b3b200413d458d903e09ea2bec88704f5145e10f874c8903271c13d4339936209ea0e8c21f03a1))) (q (ReplayFast.packedGroup 6 0xca43e6432186421f3205bc0b70f99013602687cc88cf12ac3e64105820a1f32080c1010f99040e08187cc88c7196c27944558cb613621bac65b06e90de632d837888a7196c34744518cb613520b8c65b02e1111e32d85c2814319dc05044318cda0282217c671014110a633780a0881319cc05043ef896e0282153c2a701410f0e1e180a087cf134c05043e18b7a02821b5c36b01410db61b680a086c70d8c050436186c202821b7c36f01410dc61b880a087bb134405043c7878e02821acc35901410d7e1af80a087b719a405043cf8b7202821c6c5b10141085610a80a086e719ac05043698d0202821a9c67901410d3e33e80a0863b0da405043158c620282184c62f01410be630680a085db183c05042eb8c66028200fc249003d0b7e30c865e8167107c05942d58c6e24c2144c3d10511044615b81108587203410e42a384ae11420bcc51302f1087e2c4821e839301d40e4429d8af6249a114c51d0fb10486090809e843b027c42a41a7834e21820fcc82908b620820d3c047002d04fe14c81a711ea1c44389892b0dea027416b8c551251021e14c833f0c3e021c38882f307062bcc09f870b0e060b5a043c61f067e0a644958707043a0b5c0438a0080cf2a044898715185a1dc437c86e7053209b447a8229128e0d1c03381f90e610a5654089130ee21bcc383892b05320cfc30f86c31402243c16b84690ada1c7a10ec21d14ae1b02128c2510f99090e25180a0844f2e6c136897684430d4c050403787a213e201ac035006e2a243c6421d867e0b520f3c45d013d059652882d5048605920eac61f067e0a843c98bdf0efe0bbc3bb82211551067e17c8236813f17d404f419783aa1f320c9c3150f99027e04f80a1003230444468197032610a41ee83c0832f006404f80a106f6092431786330c620a8c3c18665032e13c4113858709ae14341f281eb0bc5065e446837b013e028431982a3085e064e2a3801683030b1c14e82be826b095c03840e981961c8a04fc05501d2005c09a8513013e21ac3d38083104e060419e803d05d5060604f861901d2005c3d3886b0a2604d4041882703021c64011838104ca10143b380d1007a16d20c0c781007a176a041c6190692006c3bb8781143618fc32f8a9f07c21aac2a584670106136c292848e810718641a4865f053214ec0cb852f0301006e1a4871912be1c1451c838312522a043c5853b00d6020c00d813f0486064c16141359012165c0e28135001210142ee84d6826b20240e28263097103a61bd809f0c72196c2e4868f03ce186429f8135104e0d2406685cd0b9e1baa066c3490c3228e40cf889e813f231c04f804710b1027e176883d013e231c18e837b0cb61eac1a78054813f0bb441e88c700aa2fc43e68055019a24b4388896d013e202422c84dd000a22f4413834912ea1e14331409f813e0154066c265118e0bb441e862d0cb60dec066821d008e161401c82df06ce17a42f083e709620f6423980e9036e071c28b87bb061214b430540e98c5a272c4aa86050f5e14b418440cd8cb6180430981c10a621eac34d409f80aa231c04f858510b1027e46382ed107a18b41b98809013e011c00b853f09ae06944848295104d027e40488c705da20f4316865b10d61e9c1bd87ab0b821944329847b063a1f340b4892d0e261c5c22c86f50e7a0014271882701d212fc1a486b31502020c04f80cd034e1c321b9c8c705da20f418b86fe85db0dec17682a30cb6231c3d588c700aa0dec17682a30e560d0c1b987810e320e04136853f0b950dce02a837b05da0a8c023872b06861894506865f140616a42d185cb0b4e09b42b2838105421c4449587070ef6051c223846a867310bc0504327964e18f2192c6190daa036a185c4a101410bce30f87110ed60e0c1c0863f121e09a423e86468237264408d8b94853f224c2308c1300ff0a3c1fe807e85271184449425988ba011a0a9c4af0bbd03ae0a980ea827304e43e6420587de097417a41918ade1b92083cb3f020d060e24b836682f3129c14f88ee825b256c26b40e58af22fda04dc047113101f624c87cc809f0c2c0bc401f88a616442bf87b2801f200c30c8299001e007c3b5877712561c1c4b6895f1252026403e888d0dee117422b87cd0316013c44780ed10720c3c1c6407d8532007c3bb895f057e069c0d28929003602643b5892b146e224c04d825901ca225c096807c81cb096414787db03f607cc5fb86b90922107423680e508b21f04447412d884e026431c88650f3e225c19b853f07b214242a98a45025a1cdc04080a70d4a045c39784b508c6062c22286b90df904b60ed85290f69026e4f384430d9a256436c89ef0d8e148c60183c10aa2154c3da853f112d007e51b88930c320f4c50d812d08f6158c2b78897051e101400f89590b321cda00fc28f08f618e444684830dee115c1fe88230d3e1f3444784eb030609842638062801f200c00f888d001e244c3b8809b025b062c0be83248137007c446800f12261dc4379896d0e0e24ac04d89ad08b21f344478205071a2d7a04dc2810532013c41c830d0bb20a4c2c6404f86961dec1ff8147049615dc13784470a5e11aa007c299057e0694494809910ca1e7c0078839040611ec4f3804f064e1daa027ca1b0fae158c2918892801f0a6415f8929003621943cf804f0322003c3e6809b025a) (q (ReplayFast.packedGroup 6 0x5fc09c40dd865e0154234837b01ba17fc20e86550ef2118a06ec0c50879023e06e802701fa0154047804707ae005c2a1889308b629ec466408f811e0564388805508c2116441c888f18e2106c4578820811f0154196808e81fb009c02a80bf01f9056653a8381008e09b400b40fd80aa0c5c15581f7059d03761a18349004e0af407e8343067a037441c845b107d023e4d28971017e2bf4047414f98e220b2072c095027103261558ba8818f0aac0c982ca804f305c472401183160ff40098047051e01fc000839d002200fc2068823080a0d84417826106f20564076812b004e16042958689038a0c62013c43910221482008c0e5008e23940c583fd051e0e7403f801102ba056406380610d6a1f04114854f0836108c06440118002062c1fe828f073a004c008840d00c609842f040118a7221140c583fd002600442f2830b04c2018c1bc80270bb1039602380e1895e2262063c18b07fa0a3c1ce804700fe2264289815d06ae056400880ed080e04ac1df8319095612b423788c70f823132014c0130bc2133c2f14013808e0f2c00985c902f200a447240b3851e01fc019c69f063220bc20680268053011c60b401585ea0384283401387e20f2c198856308f6186431d80c700521dac01980b301ca15e44d98c03002a004c40383ad029e1972072c28f0c3209fc351814d0152116c2a288cd105a072c19e869e8153003c410403387e20f2c198856308f6186431d80c700521ddc3b585c9006609fc170814d01ca213c432879f1126208400d82c9015201cc41c40e588b61514466885b0f6221d4416841b115e006c0548073108500ce198856308f60fc41e586190c76031c01487770af226cc01d80150026214c25f89e500660e8400d8806818f10d42a080e480530fc419883cb08e20dec0238ad50b92031c368857905c210d435185b3029a00a2238c21d08be213c5fb857900a90f2e198849102420f2c1fe869487971244237846d07b20fc41e5821d0316004420684b708b615042a288bd069a23043e087950d610f2e235849108de11b419883cb0c32117c22b888f0f8203644108c9b1006031c090884e87971244023815a86630f2c1f883310af212dc23887830dde12d2238c3f1066215e425b84b1067211c42488341179d12c6198857907e217541e78215024a0f2c25884b7911a12445fb44b18af20fc42588783096b102c2f944b1867211b4248821d108200421e5c42708be12c2198c331079612c61f884b1111a0ce422b888f0682154c2ea84b489630c541848bf687970cc419c845b08be22f410e818b061600442ea840d06c210220adc15b11310d0618582f908610cc624883f106620b84377800b002a004c5fb840b06810cc602383f107960cc2257c45b11a5102e18582f912b90f2e2a98557086a0ce4205415b88be231a063c54f07fa0fc4023828f073e031c56a84ab0af212fa063c04707b212dc36440b381660ff40ad83f1008e0a3c1cf85e715aa13341ec859f095e12c419840b38166132406385fb079627fc43c40c7899215542ab857902b6134415883c10836068443c80c7186a31dc50444d18eaa13261f884bf892202fc0058015002612e61d6872082b70fc42a9804702b60cc42eb8553008e12de25784b0896b0f3c454845f002211b45fb415b8bae154c1f8804702b6097c25781f282b722a42ea85d307e2011c240804500c612d425b815b01d912de2ea85d3002112d605f80b70b062b52259c26102e207a402283608963229c2028263049a21ea257c1c5066206f21cfc18506420e7a256c0bf119e31dc5a744ab808e01fc0c584aa86c30d8c1b0806289570c8456a80df817e037a24fc0bf093d129e021855b03e1127e4678c3488170c742188429099205743e7438b86720ebc27d831d07150ed618a830918510ebe18e85fd062a0c241c5c6ef04e107460e886870512085418e89e308620e2c236865487171a1c1448215063a278c2148363108a0d84031838b0ed2002c3778013075e09c21c5c58b081617920e8c289063a1a1c4f1821508520e2c191851d06c621141b0806308ea179c03b81d10ab607ea0d0c3b50341125622c8c0685131a1c24c84951682011c144858b0af6127a144c68709320a2424a84a7008e245c32c86290952127a253c9890952125c3ef86230ca512560238289064607f2144c6870932011c24a86f10afa12cc1448497093d125624c80470d0e129c0d68495021600044b08b7110421bcc31284590696072c44744a78d0e11d4149804688eb011c12484750b0a10541db815289470a3c250c17d073d127e2308bf68933011c491849588c2011a241c21505e911f617c830b12c9114605c842b0879113e05c89ee866701f43634307817210ac2214209927e24a2088c197041204440828306836328cc228416f889e056c2284115834a06b434c811503be05ba0b9c0b70362272203dc4eb00f605cc0314117822e0cca18fc117063d11ce08b84b48633045c18c40c9822e0322029c11700a5044e08b8112821f045c087413182621f3209bc1370f9904ce09987cc836306c43e6432b86561f320b9c1730f9910de21b87cc88d712543e6404980921f32093c1270f99012e02587cc816b02d43e640c381861f32095c12b0f9905ee0bd87cc82fb05f43e64469895a1f32187c30f0f990cbe19787cc8653) (ReplayFast.packedGroup 6 0xce42e240dd888a0014185821d0a86005c06c807708be20843cf88650f5a20e206cc1890fed02ee16d821c811f065c05d808f00c5033617680cc80ef0c2c17c82eb068201dc21740cd83ba0502065c1e10905032610a86e0816b011c2f740af893a12fa055c309071a0d02052c0bb011e0b2c09c4095862a13ea03bc26106da018a019c2930065012638a8771125a29d413586a08067224c16e82cd105a02ac0248077012a029460983fd051e00cc14f40a5905a01dc04a80a507fa304a052c82d0156203c16688e500ee1ec443a809500920a7c1868843040611ec30c8c9b11820dec4c88281073a139c2758c13081a101c25d815d00c609bc12e8781094e257c1de879b1251025616688e50156203c43a87b110b60674213801b010603343bb8ca880ef01dc19c8c1280ef224c21a8c1511820a3410a845b019101ae06c847c809301dc149817f00d620b416688e50092029414f830f10862e5405c842b0d16110c0658095046203d409840a58156203c16688e510ea1ec442d819d0692109c529808281170a3c045409f830a0d6418780ae81170a9c0a7406b85262e5405c817f08560c1c57588e315de0b142758095077a0c2c098804301d5012614980ab101e0b3447288750f620124052837b013e109c03584530b92020c416807782ea0012035c0a5013e02e42158b2d084e01ac421817f00922bbc19c808b00ee0bb455b885c80ef20b419f807681170ce4577817f067a0f6c277807706e20dbc0dd806280ef02ac407829b059a239443a87b1105a04f4123811880d705fc03b842b00d501de052837b033a0374045406b817229e459680b4809302ac40782cd11ca21d43d880a502fe027c21580b9060e13ac2738b2d14f212ec1f280b510860a6c30f8049020220b408183430b561e044b6871904720e0c1c08af305de01ac12080768207090c61482ed08520f841c74101814a05fc04f842b01722cb453c80b510860cfc0804049859a2394055880f014a05fc04f842b01722cb453c80b51086187c14d84eb0976139c1bd88750f620cf40ae8101105a01242d583750f0225b411f871904720e0c1c08af300d601de1798764809305740bf824306de018c0248077045604c2080c2cd11ca02ac40780a502fe027c21580b9165a29e405a88430c3e0a6c43a87b1028a2f7c1c187930f5a2bcc13440b58222040a04fc0a506f6027c0ce80dd0506022e0bf819705d6168404581010205022e04580b50e85040e0cb81330272040c0aa4101832e11ac21b8c290b3a08343a182ff009604042d740dd813e0374141c843050607644164283813e02ac40782cd11ca21d43d882d3010e0b3a06ec37b033a05fc1b6836b00c601241418675081a304a052c85b030a029446080e7085602e406e40a590b60b3447280ab0a02203a043c33f0c3e0a6c14a813d010e15b4052893d17821b4c379847f0e0e1c7a166c293008e0a3657588e2832b0d64214411b908a0652055c2930156046a0fbc37309d9070e1758409060210bc200831c809b119c026813882ab012c3a140c9919a0c2c0648340829f08542f38051081a03f2093c18d1679044e146836081a322a43fb8062815702ac17b40c989d20ed2055c3e308f603241eb88e501560f4c3bb8719017e31c4467882d186a0d2451d80f281572bac064849d076a124461483d7015608cc4718aef071a03442fd8c9081a310c41f78610819303440a780bf024e1b74064884281a302fc467812711ca000c63e884301a220b4150833f170e1c444958c3505ae032c4c540d1892e12a461480bf18fa278c46782a915f629741768609038619342ac80d1132a10a40aa8112824f049c05b82f703ee0b320e1c1c3036a1d0a0bac45b112505061b782e4824f049c04f82ad055e1d0c22e817f0f49049e05b82ad055e1d0c0e182d10f4a049c59640ab963a05d442182f7015621d43d886a7105a187c3d68145028214fc3c7877685ef305404f42cf905a21d43d887ac81770bac1b682ce811f0bac1b5808e8157239419682f7017602ac0dc874285ef239419686ba859f065c080830285970124031405580aa099642d814d8a8a213a02ac055000618640a6854504ca1c3c44785ad069a106c41082990692298406d4265829a111422c854500aa0edc1e883c10e1e1d540e985ad0bf2208458b897504ca00a20a6c00300aa109c2e487b110ea020c0a6882c81fb0c7410a8361075e03f2164c3ef08950ace05b82d0853b0ce418584090a7a085211ec3ef0fe108ce009859a826f0c2c21740c38096030c30381bf04ae08f411987a305c20bf4005807d026d0a4615c82b70eb909fe10a84288453066c18e84d7066e0f0c184820784e20d041e040fd842a0da421440e5809602d409c408f840e0c02013c8690271000e013808f00050376072830680071a8c06e829301ba0dec2a187d100060dec02a80390c5a116411480fd0ca212a424b869108c2223c29e841b069a0a7417b82b2845300e413f400386f6015406e85430fa2000c0d6822902d2267c5b8422980aa0dec2a187d1007211a405c82290ca209fe1488778845329e402a400380720dec14280fd065605a45b88be313d2267c230834305361c44432879f0e0e25b400140fd8ca619645a0862909521a4206ec0471825023e0138055011e11a419780c514f2110c32b809501ba)))) (q (q (ReplayFast.packedGroup 6 0xc64108869f1122179a02ac051006614f402a89bb0eee257c0d680cf06fe0b1c2a283b1043a0264221849d096d02ee04b80510006069c00e8017000201fc147804710660c6434f833d105e0d5405d409783fa007404b8033035a014407e89ac812f005c0408051006614f42a28289113100763518097022200cc02881ad13761ddc4af8a81022a0dec3a680330ae606b402889bb0ee21d144bf877712be033c163801d0866060208ac03300a226ec3bb895f035a033c16383b108660c1c10e4111812e014401989bb035a03f63bb895f150204da04bc01700a2000c04b817f008e21841fe80111132116c22f82c511a61a144634097886a005c02880810512116414788d308ba231c05c841b012d0206028800309bd01ae03e8477026501a617c831507ba10ba02fc3690101014602f805100d201d40428c4500d5033605680bd0eb901460668111006601ac034805f03fa150c00b848706d204bc5b8853d06d20a04361821500a2045402c80fc8223044464b806a823f0c7410983c30561046e07382810941017e034843500be01ac22c845d182202fc46788f9023331dc61a806101e61fc416c88c280bf01ac0fe80cd022201ac0198c97090e116402f80050532082a089c2eb03290336019854300d6005c22e8461111a02e40664111886a01a4084c1d1182503d60008826819b10d4034806b06d2085414780f500a208941fd40a586420aca040c081072e255c1cc4097986a31dc0fd408186c6046c1b040738002061c1ae406f82fa0d3c194839902261282034c06b09be00cc2a180170066020429e8069063a0aa413e86db019a0dc404b4069806601ac0348081014a01bc10e8461113201cc08040a593c60d4c29e831d042a02943a784311196057445180f500a20fec0228109123903fe039831e8197281c0f4408180d201ac019854301fe005c0358033010201a43518137035a0d4c4f18a81122614f438a80a5067a0562063c32f07f102060658081018d042605283710b8d032e01985c5018e01ac0f384690172278c1a986510b1615ec04783bd0d8e002a063c06b192e031c0358aeb002e118406540c785a600cc0358069021203fc05b80c708c20402065c8210196111400240ff83ce030c60b81370ae606b414c813d00bd032622c86208187075c2b440a783be22b2034c03300d22bac00b828506a614f4064408f92721e5c4a28440810b06f435e408180de08740358469089e296a037c45d00d501a60358c97021201ac0198aeb03ce151429e801704ae0204047814102d2005c10a82570dba029c06185630ace15c42f1840310ca01a43bb87750e321abc39e8a75164a01bc1c34069890e11645ae8a0f0dae1c24367873300d21d042f584c102922c941a3897c80d32d7436e8169090e1c643578a75164a0e1c35080690246047c04280fe8187138406187770eea1c64357873d14ea2c94037c33d048a01bc3b240a78f121ce43c8406f82d2121c18e806f00d217ac09184bb013202843cc83ae811f04dc24380170a7a08542a282d30532023c2b185670ae214642f18a8108061bcc37d891312561cf438a877108b200d45928b5d10ca04e2047c6dd16e20bac1698017042a0c7427080c30ed61ddc3ba886512561c6439e803514ea0cf41a280a100de04aa040c53d002e05cc04087890b4a1ffc3d6808f0ff6119c03e8537100d02062a2853d0222146409b8257042a04442b185e3080615c42b3842705a60a640408a8116ba1bcc37d891312561cf438a8035164a11644328119014e04e638487250e6604e43764111826e095c040890f0c82029e23d81111071020616984270ed61ddc495895f006a24a454081a5035e06a40408865014d020618e82150e9e020415281d309060cd40fa41418b4a06f405f8afb1041030e2438640811f02e43fd8197011e030c148413d82da0ec428d413986fa059209bc45902630014105412b897617aa088c19701722cb4047410989be01aa081c65316822ac2052c31d04fd023e052817b011d03ae1ae8360815f1fc41f7842e813f0a9c04f823d015d03a63f883ef0f9502ee05d82b501d20422070c2f9026d01ae070806b15d6005c147869e81c303840358361031a0a9c3fb8c1280f70ad4095807a81c301ac1b0830b06be02ea06ec315092210740ab8b85021e11e204fc2a705d60c3c04f842f0bf6070a05dc18d06b902be0c2830f0735025618e8309078610a203bc49d058901ae01980bb00ee00cc05780950a86005c2a2882100d6032a05ac0b5002d02be03b80bf119e30d421e80f3015e22a427284cb06120f8420484310e3a097445d898503e208cc117409584ca0b4c03b8427006602542b485430d8a0a6400b86f312560374070847d124a0a7206ec2d300661b14379892b006a244c3b887150df21d1c0d6857304ce186c320863d12fe146c30e83df091e140c384816701b9036665c8016812b00cc07580770066150c00b80d90616102c05584e9024a025437740d9802e095c1e0853d063a032410a80f507d209c41d7860509f60c7410a875500a2050a03bc03300ee02ee02385c480ef02ec10e8caf05b61114002830b04ca00cc22f8aeb002e0ce406c8077020320843cf883902d6187c3bb853d0f1d032e1e0803d019503d610a85e6817700cc132821d017632ba06ec1630d5902ee05d80dd01d7) (q (ReplayFast.packedGroup 6 0x20a0bcc179000506d64158002835f1ee400141ad8f2a000a016c02d000506a639a8002834f1f5400141a387ea000a0cec1c10005066e2e58002832b0d440014193843e000a0c7c595000506364998002831316dc001403b8076000a094c1290005061e1b3800283030e1400140238046000a0bdc305000505d61ca800282e7126c00141718492000a0b7c77d00050026004800282db0a1c001408d811a000a0b5c551000505a6131800282cf201400141658476000a0b1c40500050566515800282ab17c4001414f8336000a02ec05d000505361fb80028293105400141478a66000a0a2c65d0005050626b8002827b0a8c00140418082000a09dc13b000504e63448002826b063c00141338d9a000a097cc95000504ae43d8002824728a4001411f9806000a08cc1cd0005045645380028043008400141139526000a088c9930005042659b8002820327d400140ff94e6000a07eca45000503ee2bf800281f3149c00140f1836e000a077c1c7000503b64a9800281cf164400140e38766000a06fc51f0005036e1dc800281a7148400140cf8a46000a066c0150a9103262858002818f162400140c58b0a000a053c1c5000500760eb801d00be205200ec01d00bf000c05f819b148a071413182fb0d7d007600e8568809b151c3e8401d814e00740fe8003054e066c522808b009a06dc066837702ae03dc13c880703da047a02ac31d042a0da402f81130631007605387f90006005430c819b084e200c0fe80c100aa204c5cd876b0e0e25b422d880b08360d3413c801d0ff60a841a582f103fe051c13780c701e203ec20887270a090306001819b148a114405b85f906ee0f040ed8532816f000c1a680b902fa018407688ad0fe2034c0ef855e814f000c0cd8a4503820a042db81f303f6077c0ed80451186018c06689d307510136001819b0099027e3ed8002810b000c18e819b006e08543aa838a80a3074c387404d8a4e0ecc114403386b2027a013c00303361adc475401d8006291441582910f7a182431b88068033143c00140158a26000e00e804d000a00641058051000600543ee8018803b031400c801d05a60324000801d84ca00cc29e801d02120064013820a80ef118405440278032118415e8051001e226200ec2650032007404281fc802b00640288033002a009c1d283a71096000c03b87ff064a0a6409b4027804e0b4c09b8018809b116400c40278182005410e8019003a01440138639065611a4001876f0072118a013c015004e0064053804d09be00640288a1b0ed61ddc4958035003604da053c015009a009c019856b002e158c2a28519004e014400c8455003a1b842d1884f10420d245408a3105bd013600e81730d45009e028800310c1005621a801908b2031447c801d02fa039c05c804d0032014420d834d004e01f405b86ef15d6005c1db80a70029031662280188183117400c40b1957a13b203bc01d02e500660588077003102c606080b108be00740e4807504f62e42060c0b10316030463a801d0a01030601985430a8a026a058c05100ee0b8a042c0750109026e04d889680ef2bac060801d002e031403b80b1093e1202058c0510066033c1e084350d4602c41a4829901b624ac4b68ac9090a0b7a067c0510c3200cc21a86a301620d2414c81cb01b501de0198077029903060028445003a005c12b83c1007a0cec06081e1026a07942e882e901c61b2a063c61906960a840634077802e0314028803307fa00740978b7104ae000403b8575086a02c406d892b12da14441ff821107820fca058cb0b006501de00e854f07fa062c03b88030162116c4058645100e0b840d140b180660ff400e811b0a9e04bc5b880010ff20a84028825703160e7419e80770c32109c27f80b11016031c3b583d308f61a12063c70712da1b540a382f10cc203e407d8418818b005c023801d00a2000c0d3862b07fa062c008807709d60e74273815d081a018c12e84a7077a110c0568763036607ca05bcac7012f05bc224408184b605c203cc3231342164c5ed8736803b2bac00e404f84b6111a00ec017012e020400e83fd051e0e7c02782bd0316000434f833d00f2037c2cb407980a200cc03c89bb0ed625b454f82df0e0e1864040845f10722084150869d05e2051c125820101f6157429e84c2812f10d403c86390102007404b821d017e324446780c705560c7c2284097885a014203cc0170102014400181a7003a062c04b80df00f1025e0408047195d020600b801d012e117404080b708c2223421a80bf08b2233c08c888e816f08740198639017e14f407f80c680f301e434388c68103007422e80970586020405d80b7017e233c22c811911a502ee191859317b625c405f84b8816f02fc467845911a629ec21f8c3507d603bc23980d308da312c0928bb4812f007404b845d016e0c8416881b50176233c4b8896281770c8405b82d118c605f422c83131179025e22e8097003a087405d8435018a031e52e8051006626ec5e68971130a0b443b586e3106e083c41d40bb80a200cc4dd84610ed625b40c9884f020220e44b38004812f007404b80bb064202dc168817d08b2234c189841681770c8434384a2812f0144001801d018e218200ec01d0d4501561fe80470165007600e8033012e014405d86390a7a26ec3b5801712da01541fe807f051e) (ReplayFast.packedGroup 6 0xe00c814f00060c7400d8221003e0214121807d02ee03740bf401b91f6000c18e801902e2053c20d8123003602fc11a81a70e41006e00c8031029e000c18e801b0836048c0b888eb004e00740148117006e12a459a80fb078615840a7814d042d00de5a68101023d00c6234844e80530adc15c84610e6d006e20d849707ba01f4227895900521ca2001c0270032000c02683c107ae04cc0238889029e00dc00d8141029a00c4069403787b20f5404681db01e200da026c01911120f5c00e8171029e0d3420d88eb14f6113c3e482b7022e1d2c00d84c508f200a622680d7021d006e07380fb0d21000e47d80190036009c00e817100be000c231814900521a4407d81750ca2045c2344029892e2d0408b844e804f0064013834f0052062c042801e8053009c0148019069e0c740e8801d02e2053c02f80fd021601bc1e081490516014c138840f04be13dc1e1836100c62cd41f3842e8053009c20d8123003202ec1a7831d03a200740b8810b00de0524207805309ee0d8403480951669009e00c81d1004e0f5c139818b003e139c3e1825306ba0862013c0270032013c07d88fb00be07440b8814f069a23ac01482bb01e20132027c14f02820534069803111f600a6056834d005101363a781db006f111c12a81f280532ad403081b0804f00640b8831105ce006c0e8801d029e03f408583c1004e039c07d864b081e00a402984f7105e12540a780fd003a00640b8810d0f7602340278300805305c405c817d011e01ac08f4027829e03f41888171029a195c06984970752047c03982b9020d006e0a7834d083601f4091801a803b066c00c40038072000a00dc14f069a1e8404b40198076006c01b8029002e32e400d8037009a007400c8029002e15d40288cb500520c745408027034a22a409d805583be0552028c9130ee21cec5b64027829e03f4014831d15020b040d280990276009c07c874f07820c4c1d4404d8032006c02840378032006c026801d057a01540288cb9006e23ba02ac01d057a014401b87d108c2082c4278a57107100de18e814f042a00dc13882b1075e0f0420d88eb0342085c15d80ad156a10fc1ee816b166a037c2b0405180aa0bac18e814f01fa014409d83c301e20ddc30487bb0572047c1e6833701a50156175831d042a01460a7827101fa1d3c02883c0809b325c00c801b063a007415e804d002e01544bd84870eee257c23088210dbe24a422c81a50132223c09d864300c2220c0aa4055829e02e40be80b70782051c138813b03da03ca026c31d029e085413883c100aa02da00cc04d00320362026c01b009a016203ec41d05aa060409183d480b30c740a7819d003202240c7810502a2107418a82430922037423c805902962af4277404d80360134048814f033a0414230820b08b2213c41c888f0dba01f42274091863a02260a780fd033a062429a810505aa0ea2042c243092213aa028caa111d5013618e814f01fa0674140810503f607cc20e8315008a077c0ed860906c2018c46183d5012602441f3815e803700ec00d881d110218641d383a500be1ffc14c8c93064e1bcc2b18a81034a050201ac0e701f6050a014c14f006e085419c8085071602ac1e04027863a053c042813b04e1006e00e82bd029e022400d883310c232e43e88037192e03f401381a501e22a043b186f3015a24ac0ab8ac900a222da013c14f084e05040b5801302ae256431a81db06ca0eaa00dc01d0112030400d8035004e00a4056812e8053069440d8619057a055c02680290fa215bc113826d032204743ac4029829e00dc4f281590e1e0edc06d819903d61d840148958809b114420f812e804f006c30c82bd029e20842a387d1028204b4009816b0eee055c4af809908b624f4160882910320a5c0134035833a006c15e81af009a208200dc427053206ec00d81a5150206dc55586f3122611ec49587710266256401a8a1b0106158c0a6875e80370af40a781410ac6286c3b587771256257c01a89290036026442781570a8e05ac3e841bb8532053c0dd81050282055c2b180990412286a0a8c14f0172055c08240c1841600740448427053211640608151034a1cb454081b715561bcc23d892b089e00d4041885682a30a6430c82bd029e03e40a880b90666047c04f87d104ea151c0d5884f0f3e0d2409f40c1833a054405c80c082a31f7426f40c1829e0ccc0824089803a109c0448c970182054405680f10c69054606081a510660a6415f86f3125632e44778157031620cc0a78037116e1ae438740c181b2062c0a7842707fa05040b5801302ae05444ac87c309d610342ea80c10c6904ee0a7814101f2154c07183368113022409d801c837706940d981bf06ee2aac23d8959075210ea09dc2bd002e151c054400f88c2003a082c0f90276047a060c4a50782018c0f182f48113007415e81050032082c0dd80c103160a3c097807f0d3e02241c483188377082c1fe818b029e05040b580130f8607e2082c14f053204140d28a811556244c23d87711436158c069813312b203c41d441058c320af40a7816b025a1ddc4af800f1252118404c815680d71074187810500d61f1a0dbc61904e9060631b818080ef0af403b401d80be0072001c4750005021e1268002802b0054043412d825a000a01bc0370005007e00f80028307060c0014083802a))) (q (q (ReplayFast.packedGroup 6 0x5c00982570272008c03883a88027001400b80c7033a095c09c80130032160409e85e306720014001831b077608dc1e880808033000c0ce80430056067c0fa401388ba002e0028001043900160128013000614fc00d8003000a007400185410002003c00287d1001602e405680bd010e0264213800d10ca1e7c39b8929010603c44898339019e05ac38a87710ac6031c23280850c82058424685028017002c009c00100060014023853f0fa1002e001853f0002000c00287d102ae002c0d280f101de006c1bb843d087e11ec00983a9023e00642a0800c8033000400180050fa20a6400c801d8a82026a00cc003000a2aac3618339071a1d6c2f0879d1145003e00185410039002e00087d1000a055c04f816b023e2c1a002c025000614fc000800f0fa2001400c80c503fa061c01c81830952054c22c846117ee0e3404f81a502620d2448a8a74800b00043e8800500162182007c00f0033325c002c025000614fc002400d800600f44104005800a118405c80bd013218e4006801d003621943cf81370092244c4944005802e18e4230801d0036000c000846108b218e42138005024a21943cf888f0416106c4f78083087e0be400c80e3084211ca00ec001109d00360018017024a031c22c8461111e00b4006819313020ea200dc00101850066001812505f2106c0918981066610fc04380190751002e00081710b9205cc01c810280030004017800300360a9c00580a7022a049405280290646062c00e802701d6007a017c00b014e117408a8c1080530a9c2a6812706c1006e00d800b014e04541618caf08be01e200dc00b014e045400d8003001606d4013802903de13f2014c00b02d201d40e481b90cfe1bfa013c003001605a405380170012021c0958025817e068a00ec30b05f213ac4388ac715a9004618582f9089217fc070400b8016004400a801c80430b24068401d83160a9c00b801d1559007e2e4818b054e2664074839c803b0a3c1538361081a00fc2f3833103ed00460058011002a02d4000845b01510046001853f0021006e13b80f48023000c0058223002e000400d800307fa062c147839d0002032c02281a9008e00443e184eb02f222dc26386168037000c2a080a8803303c40b5400b802a0004005801700060da414780190c2a0f3c461401980060da4147839d0c2a0e34259400b88ba002a006c0c90366033a005c0010016304400680158a7e000a007c03111f500360018171002e1a1c062828f0a2a016c01f400b801601dc64b400b902a003c3fc40038076007c00a8003003a011c0b8814f0336029c00d814501ce03ec006831d0442009c00c821b004200941d4800b0926090c217891d091202c2012c17115f204a2010c0a7029e0ab402b401985561edc24980188007007c00a800d0042088401380030052053c09a80fb043a00a422f8bf708ae22a40124021803e00540068020805305c407385ba8043088418e81710006053c0138149108200840178361005204d407d8b350926090c02083d5084a180c0bd402f84420c740b8842f012a090c59a4021844205c41888359015e0e6a006c01f002a00840018047043a005c0068aba805303c40894021803e00541398003008e05c40a78017029204d407d818b04e6000c010854708ae1b44012c0d5111d0086001858e802b008418e8015003e000c0a780a70036009c07c83ed02ce05a40ed83a9005e058c02e82b50791008600a801f0066000c090801b0042059c0b483f903b6316c3af818d0052058a010c021014e053c07c800308be04ac076802501ed0086053814f01f20af4001821d0b2e00841c8816702d2058c0e74033802a029c0a780f9009e0c840104015806600d400a804d003e00dc0018b62806f00dc642804b190a244c3b8848b014617b45b38b5b097a0f1422f80cd07461c6c324404b92261dc424580a30bda1f941d88563032900de001821d01162162019c00302b6000c01a8121002a1864019821d1936206a019c035002a007c001803300aa21641fe80b28067186464d8276802b000c00f803700660874028804b195e000c10e805305d6016400a801680b3053c10a833902de0eba029c003043a0c740298017157609dc22f826d0ade1e7c432894f013a019c18587130eae06ac09f8267070e0cf41a3873100da0282029c31d029e085419c82068097014c00b8cb90006014c00b8051043a012c00ac41308be20843cf883910ca0052029c215067205b2025c0030a6a067410e802704a2117c0cb8003043a0c7422b888f06162ad439b804b023203940b2846b17ed01460018c75043900ce00f8037004e000c15380330116005c08d835b02b615d42c780510582026415a82da806f00dc027c0030d26087201bc003003e013c01a815b0006014c01b801680a70dec02c8065030a0ff403f828f073a014c1e08205049e0de202cc0550006053c413888d107a0d2c22d88bd069a0e4c107893d12c21dac04c81a50e760ad443f801680ab000c0a78281033a01c40954053869a06b41bc815d00f5013e00f8003061e01fc00b8037009b000c0ad40378b1e117c054403580060d6a014c31f0459008607f8111134a0abc01083a8803f117400f4027863a0f1c02a401f8006304200ec3230212164c08880a7055e00841d481448037029c0a040038076000a00cc1710069) (ReplayFast.packedGroup 2 0x160409e4019800a0482006c00d0ad10046002801709320042005c25900150046008801383b2002a008c0050002004c2b4800f03ce0036005800d08be026a006c00b0022005c006845f10c90046005845f0f3d00360028003001604940908339013a117c3898701129e00340ea830b002200841b588388027)) (q (ReplayFast.packedGroup 1 0x21c0024001802a0002001c00900050016002812a8003000400580168003004c0028001001e079c0068005001e079c0088007002e006419c80050272) (ReplayFast.packedGroup 0 0x15002e00040b480a70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481401 : (runProg 6 (evenMask 217) (s2481401,get4 s2481401 0) p2481401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h59 h60 h64 h76 h84 h92 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2481401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z387,Z4099,Z387,Z387⟩,(R u84 Z1219 84),Z2339,Z3299⟩,⟨Z628,Z1495,(R u57 Z2499 57),Z3574⟩,⟨Z798,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2786,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4038 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1077,(R u121 Z2102 121),(R u57 Z3116 57)⟩,⟨⟨Z458,Z4116,Z458,Z458⟩,(R u57 Z1248 57),Z2368,Z3325⟩,⟨(R Z677 u30 30),Z1538,(R (R Z2588 u116 116) u122 122),Z3666⟩,⟨(R u65 Z851 65),Z1659,Z2805,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4058,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1132 7),(R Z2168 u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z483,Z4134,Z483,Z483⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2404,Z3422⟩,⟨(R u7 Z713 7),Z1556,(R u60 (R u52 Z2655 52) 60),Z3764⟩,⟨(R u84 Z903 84),(R Z1813 u100 100),Z2855,Z3938⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),(R u60 (R u44 Z2240 44) 60),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z573 76),Z4153,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1384,(R u44 Z2448 44),Z3506⟩,⟨Z758,Z1588,Z2748,Z3841⟩,⟨(R u84 Z952 84),(R u37 Z1913 37),(R Z2907 u116 116),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,Z2052,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z415 65),(R Z4103 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1223,Z2346,Z3306⟩,⟨Z638,Z1499,(R u121 Z2519 121),Z3591⟩,⟨(R u76 Z802 76),Z1634,Z2792,Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1102 u30 30),(R u44 Z2118 44),(R u121 Z3136 121)⟩,⟨⟨(R u76 Z467 76),Z4120,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u121 Z1265 121),Z2372,Z3331⟩,⟨Z696,Z1542,(R Z2592 u122 122),Z3699⟩,⟨Z873,(R u101 (R u65 Z1692 65) 101),Z2815,Z3922⟩⟩,⟨⟨⟨Z287,Z4064,Z287,Z287⟩,(R u7 Z1141 7),(R Z2217 u108 108),Z3193⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,(R (R Z1336 u92 92) u122 122),Z2412,Z3443⟩,⟨(R u7 Z723 7),Z1560,(R u52 (R Z2670 u20 20) 52),Z3795⟩,⟨Z907,(R u37 (R Z1888 u5 5) 37),Z2859,(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4083,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1191,(R u37 Z2285 37),Z3247⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4158,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R Z1391 u92 92),Z2465,Z3534⟩,⟨Z774,Z1592,Z2762,Z3868⟩,⟨Z969,(R u101 Z1934 101),(R Z2911 u116 116),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1062,(R Z2059 u100 100),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z427 65),(R Z4107 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1227 84),Z2356,(R Z3313 u124 124)⟩,⟨(R Z647 u69 69),Z1530,(R u121 Z2532 121),Z3614⟩,⟨Z811,Z1647,Z2796,Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1121,(R u44 Z2130 44),(R u121 Z3143 121)⟩,⟨⟨Z473,Z4124,Z473,Z473⟩,(R u121 Z1274 121),Z2377,Z3341⟩,⟨Z700,Z1546,Z2607,Z3746⟩,⟨(R Z887 u20 20),Z1712,Z2834,Z3927⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4068,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1161 71),(R Z2221 u108 108),(R Z3205 u122 122)⟩,⟨⟨(R u76 Z522 76),Z4143,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R Z1340 u92 92) u122 122),Z2420,Z3458⟩,⟨(R u71 Z740 71),Z1571,(R u37 Z2716 37),Z3823⟩,⟨Z915,(R u101 Z1892 101),(R Z2883 u64 64),Z3973⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4089,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1202,(R u101 Z2310 101),Z3260⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z4164,(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,(R Z1470 u30 30),(R Z2482 u108 108),Z3550⟩,⟨Z787,Z1598,Z2770,Z3876⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1939 101),(R u57 Z2927 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1072 u69 69),Z2086,(R u57 Z3106 57)⟩,⟨⟨Z440,(R Z4112 u100 100),Z440,Z440⟩,(R u57 Z1239 57),Z2362,Z3319⟩,⟨Z656,Z1534,(R u52 Z2554 52),Z3619⟩,⟨(R u65 Z840 65),(R Z1655 u92 92),Z2800,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4053 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1126,Z2161,Z3158⟩,⟨⟨(R u76 Z479 76),Z4130,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u121 Z1280 121),Z2381,Z3386⟩,⟨Z704,Z1551,(R Z2644 u116 116),Z3756⟩,⟨Z895,Z1758,Z2841,Z3931⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4072,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2229 44) 60),(R Z3210 u122 122)⟩,⟨⟨(R u76 Z529 76),Z4148,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1365 u28 28) u59 59),Z2435,Z3488⟩,⟨(R u71 Z748 71),Z1583,(R u101 Z2738 101),Z3830⟩,⟨(R u84 Z945 84),(R u101 Z1901 101),Z2895,Z3978⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4093,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1212,Z2325,Z3292⟩,⟨Z605,Z1482,(R Z2486 u108 108),Z3568⟩,⟨Z794,Z1605,Z2780,Z3880⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4022 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1046 u5 5),Z2011,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z389 1),Z4100,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1220 84),Z2341,Z3300⟩,⟨Z631,Z1496,(R u57 Z2503 57),Z3575⟩,⟨Z799,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2788,Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1080,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,(R u57 Z1250 57),Z2369,Z3326⟩,⟨(R Z678 u30 30),Z1539,(R (R Z2589 u116 116) u122 122),Z3668⟩,⟨Z859,(R u37 (R u1 Z1666 1) 37),Z2806,Z3919⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4059,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,(R u7 Z1135 7),(R (R Z2169 u108 108) u122 122),Z3187⟩,⟨⟨Z484,Z4135,Z484,Z484⟩,(R (R Z1312 u28 28) u58 58),Z2408,Z3424⟩,⟨(R u7 Z714 7),Z1557,(R u60 (R u52 Z2658 52) 60),Z3773⟩,⟨(R u84 Z904 84),(R Z1814 u100 100),Z2856,Z3961⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4078,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1177,(R u44 (R Z2245 u12 12) 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z574 76),Z4154,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1388 u92 92),(R Z2459 u64 64),Z3519⟩,⟨Z761,Z1589,Z2753,Z3854⟩,⟨Z956,Z1931,(R Z2908 u116 116),(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1056,Z2053,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z418 65),(R Z4104 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1224,Z2348,Z3310⟩,⟨Z641,Z1527,(R u121 Z2523 121),Z3593⟩,⟨(R u76 Z803 76),Z1635,Z2793,Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1105,(R u44 Z2121 44),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z469 76),Z4121,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u121 Z1268 121),Z2373,Z3333⟩,⟨Z697,Z1543,(R (R Z2593 u116 116) u122 122),Z3710⟩,⟨Z881,(R u101 (R u65 Z1698 65) 101),Z2817,Z3924⟩⟩,⟨⟨⟨Z290,Z4065,Z290,Z290⟩,(R u7 Z1145 7),(R Z2218 u108 108),Z3198⟩,⟨⟨Z493,Z4140,Z493,Z493⟩,(R (R Z1337 u92 92) u122 122),Z2414,Z3446⟩,⟨(R u71 Z733 71),Z1566,(R u37 Z2703 37),Z3816⟩,⟨Z908,(R u101 Z1889 101),(R u52 Z2860 52),Z3970⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4085,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1196,(R u37 Z2291 37),Z3257⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4160,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R Z1392 u92 92),Z2475,Z3545⟩,⟨Z778,Z1594,Z2764,Z3873⟩,⟨(R u84 Z997 84),(R u101 Z1936 101),(R u57 Z2923 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,(R Z2060 u100 100),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z430 65),(R Z4108 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1228,Z2358,(R Z3315 u124 124)⟩,⟨(R Z649 u69 69),Z1531,Z2541,Z3615⟩,⟨(R u1 Z814 1),Z1652,Z2797,Z3908⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1123,(R u44 Z2132 44),(R u121 Z3144 121)⟩,⟨⟨Z476,Z4125,Z476,Z476⟩,(R u121 Z1276 121),Z2378,Z3382⟩,⟨Z701,Z1547,(R Z2641 u116 116),Z3752⟩,⟨(R u84 Z891 84),Z1755,Z2836,Z3928⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4069,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1163 71),Z2222,(R Z3206 u122 122)⟩,⟨⟨(R u76 Z523 76),Z4145,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1341,Z2424,Z3469⟩,⟨(R u71 Z742 71),Z1580,(R u101 Z2729 101),Z3824⟩,⟨Z917,(R u101 Z1895 101),Z2887,Z3974⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4090,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1205 u20 20),(R u101 Z2311 101),Z3261⟩,⟨⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z4167,(R (R (R u76 Z598 76) u92 92) u108 108),(R (R (R u76 Z598 76) u92 92) u108 108)⟩,Z1475,(R Z2483 u108 108),Z3563⟩,⟨Z788,Z1600,Z2771,Z3877⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R u101 Z1940 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4035,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1073 u69 69),(R u121 Z2093 121),(R u57 Z3110 57)⟩,⟨⟨Z446,(R Z4113 u100 100),Z446,Z446⟩,(R u57 Z1242 57),Z2365,Z3321⟩,⟨Z659,Z1535,(R Z2566 u58 58),Z3620⟩,⟨(R u65 Z843 65),Z1656,Z2801,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1127,(R (R Z2164 u108 108) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u76 Z480 76),Z4131,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1282,Z2382,Z3388⟩,⟨Z705,Z1552,(R Z2645 u116 116),Z3757⟩,⟨Z897,(R Z1760 u100 100),Z2843,Z3932⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4073,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),(R u60 (R u44 Z2231 44) 60),Z3211⟩,⟨⟨Z535,Z4149,Z535,Z535⟩,(R (R Z1366 u28 28) u59 59),(R u44 Z2436 44),Z3500⟩,⟨(R u71 Z749 71),Z1584,(R u101 Z2740 101),Z3833⟩,⟨(R u84 Z947 84),(R u101 (R Z1904 u69 69) 101),Z2899,Z3999⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4094,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1213 84),Z2329,Z3293⟩,⟨Z609,Z1487,(R Z2487 u108 108),Z3569⟩,⟨(R u76 Z795 76),Z1606,Z2781,Z3881⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1050,Z2027,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z392 1),Z4101,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1221 84),Z2343,Z3304⟩,⟨Z635,Z1497,Z2511,Z3579⟩,⟨Z800,(R (R Z1630 u30 30) u64 64),Z2790,Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1083,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,(R u57 Z1251 57),Z2370,Z3327⟩,⟨Z687,Z1540,(R Z2590 u116 116),Z3670⟩,⟨Z864,(R u37 (R u1 Z1677 1) 37),Z2808,Z3920⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4060,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u7 Z1137 7),Z2170,Z3188⟩,⟨⟨Z485,Z4136,Z485,Z485⟩,(R (R Z1313 u30 30) u58 58),Z2409,Z3425⟩,⟨(R u7 Z716 7),Z1558,(R u60 (R u52 Z2661 52) 60),Z3778⟩,⟨(R u84 Z905 84),(R u37 Z1882 37),Z2857,Z3963⟩⟩,⟨⟨⟨Z334,(R Z4079 u100 100),Z334,Z334⟩,Z1182,Z2276,Z3239⟩,⟨⟨(R u76 Z577 76),Z4156,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1389 u92 92),Z2463,Z3524⟩,⟨Z768,Z1590,Z2755,Z3861⟩,⟨Z958,(R u101 Z1932 101),Z2909,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,Z2057,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z421 65),(R Z4105 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1225 84),Z2349,(R Z3311 u124 124)⟩,⟨Z644,Z1528,(R u121 Z2525 121),Z3596⟩,⟨Z804,Z1641,Z2794,Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1117,Z2124,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z470 76),Z4122,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u121 Z1270 121),Z2374,Z3337⟩,⟨Z698,Z1544,Z2594,Z3713⟩,⟨Z882,(R u101 (R u65 Z1703 65) 101),Z2829,Z3925⟩⟩,⟨⟨⟨Z293,Z4066,Z293,Z293⟩,(R u7 Z1148 7),(R Z2219 u108 108),Z3200⟩,⟨⟨(R Z515 u12 12),Z4141,(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R Z1338 u92 92) u122 122),Z2415,Z3447⟩,⟨(R u71 Z736 71),Z1568,(R u37 Z2710 37),Z3820⟩,⟨Z909,(R u101 Z1890 101),(R u52 Z2866 52),Z3971⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4086,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1197,(R u101 Z2304 101),Z3258⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z4161,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,Z1447,Z2476,Z3547⟩,⟨(R Z780 u12 12),Z1595,Z2767,Z3874⟩,⟨(R u84 Z999 84),(R u101 Z1937 101),(R u57 Z2924 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4032,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1067,Z2064,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z431 65),(R Z4109 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1232,Z2359,(R Z3316 u124 124)⟩,⟨(R Z651 u69 69),Z1532,(R u52 Z2542 52),Z3616⟩,⟨(R u1 Z817 1),(R Z1653 u92 92),Z2798,Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1124,(R Z2142 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R u76 Z477 76),Z4128,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u121 Z1277 121),Z2379,Z3384⟩,⟨Z702,Z1549,(R Z2642 u116 116),Z3754⟩,⟨(R u84 Z892 84),Z1756,Z2837,Z3929⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4070,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),(R u44 Z2225 44),(R Z3207 u122 122)⟩,⟨⟨(R u76 Z525 76),Z4146,(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R Z1363 u28 28) u59 59),Z2432,Z3472⟩,⟨(R u71 Z745 71),Z1581,(R u101 Z2732 101),Z3825⟩,⟨(R Z940 u20 20),(R u101 Z1898 101),Z2888,Z3975⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4091,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1209 84),(R u101 Z2313 101),Z3262⟩,⟨Z599,Z1476,(R Z2484 u108 108),Z3564⟩,⟨(R u76 Z790 76),Z1603,Z2773,Z3878⟩,⟨(R (R u84 Z1019 84) u116 116),(R u101 Z1941 101),(R u121 Z2935 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1075 u69 69),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨Z450,Z4114,Z450,Z450⟩,(R u57 Z1244 57),Z2366,Z3322⟩,⟨Z663,Z1536,Z2573,Z3663⟩,⟨(R u65 Z845 65),(R Z1657 u92 92),Z2803,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1128,(R (R Z2166 u108 108) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u76 Z481 76),Z4132,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1288,Z2388,Z3390⟩,⟨(R u7 Z707 7),Z1553,(R u60 (R u52 Z2649 52) 60),Z3762⟩,⟨(R u84 Z901 84),(R Z1761 u100 100),Z2847,Z3936⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),(R u60 (R u44 Z2235 44) 60),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z538,Z4151,Z538,Z538⟩,Z1378,(R u44 Z2440 44),Z3501⟩,⟨(R u71 Z751 71),Z1585,(R u101 Z2742 101),Z3835⟩,⟨(R u84 Z948 84),Z1905,Z2900,Z4001⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4095,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1215 84),Z2332,Z3294⟩,⟨(R Z621 u5 5),Z1490,Z2488,Z3570⟩,⟨(R u76 Z796 76),Z1614,Z2783,Z3882⟩,⟨Z1023,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,Z2051,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z398 1),Z4102,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1222,Z2345,Z3305⟩,⟨Z637,Z1498,(R u121 Z2516 121),Z3589⟩,⟨(R u76 Z801 76),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2791,Z3902⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1089,Z2117,(R u121 Z3132 121)⟩,⟨⟨(R Z462 u12 12),Z4119,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u57 Z1253 57),Z2371,Z3328⟩,⟨Z694,Z1541,(R (R Z2591 u116 116) u122 122),Z3677⟩,⟨Z869,(R u37 (R u1 Z1678 1) 37),Z2811,Z3921⟩⟩,⟨⟨⟨Z264,Z4061,Z264,Z264⟩,(R u7 Z1139 7),(R u44 Z2177 44),Z3192⟩,⟨⟨Z486,Z4138,Z486,Z486⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2411,Z3428⟩,⟨(R u7 Z720 7),Z1559,(R u60 (R u52 Z2664 52) 60),Z3780⟩,⟨(R u84 Z906 84),(R u37 Z1885 37),Z2858,Z3967⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4080 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1184,(R u37 Z2278 37),Z3246⟩,⟨⟨(R u76 Z583 76),Z4157,(R u76 Z583 76),(R u76 Z583 76)⟩,(R Z1390 u92 92),Z2464,Z3531⟩,⟨Z772,Z1591,Z2758,Z3866⟩,⟨Z961,(R u101 Z1933 101),(R Z2910 u116 116),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1060,(R Z2058 u100 100),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z424 65),(R Z4106 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1226 84),Z2351,(R Z3312 u124 124)⟩,⟨(R Z646 u69 69),Z1529,(R u121 Z2529 121),Z3613⟩,⟨Z808,Z1642,Z2795,Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1120,(R u44 Z2128 44),(R u121 Z3142 121)⟩,⟨⟨Z472,Z4123,Z472,Z472⟩,(R u121 Z1271 121),Z2375,Z3339⟩,⟨Z699,Z1545,(R u52 Z2601 52),Z3732⟩,⟨Z884,(R u101 (R u65 Z1704 65) 101),Z2833,Z3926⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4067 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1158 71),(R Z2220 u108 108),Z3204⟩,⟨⟨(R u76 Z520 76),Z4142,(R u76 Z520 76),(R u76 Z520 76)⟩,(R Z1339 u122 122),Z2418,Z3449⟩,⟨(R u71 Z739 71),Z1569,(R u37 Z2712 37),Z3822⟩,⟨Z910,(R u101 Z1891 101),(R u52 Z2872 52),Z3972⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4088,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1198,(R u101 Z2307 101),Z3259⟩,⟨⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z4163,(R (R (R u76 Z596 76) u92 92) u108 108),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,(R Z1469 u30 30),Z2477,Z3548⟩,⟨(R u76 Z785 76),Z1597,Z2768,Z3875⟩,⟨(R u84 Z1002 84),(R u101 Z1938 101),(R u57 Z2925 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4033,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1070 u69 69),(R u57 Z2067 57),Z3105⟩,⟨⟨Z436,(R Z4110 u100 100),Z436,Z436⟩,Z1235,Z2361,Z3317⟩,⟨Z652,Z1533,(R u52 Z2545 52),Z3618⟩,⟨(R u1 Z823 1),(R Z1654 u92 92),Z2799,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1125,Z2148,(R u121 Z3150 121)⟩,⟨⟨(R u76 Z478 76),Z4129,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u121 Z1279 121),Z2380,Z3385⟩,⟨Z703,Z1550,(R Z2643 u116 116),Z3755⟩,⟨(R u84 Z894 84),Z1757,Z2839,Z3930⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4071,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2226 44) 60),(R Z3209 u122 122)⟩,⟨⟨(R u76 Z526 76),Z4147,(R u76 Z526 76),(R u76 Z526 76)⟩,(R (R Z1364 u28 28) u59 59),Z2434,Z3473⟩,⟨(R u71 Z746 71),Z1582,(R u101 Z2734 101),Z3827⟩,⟨(R u84 Z944 84),(R u101 Z1899 101),Z2889,Z3976⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4092,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,(R u101 Z2317 101),Z3263⟩,⟨Z602,Z1478,Z2485,Z3566⟩,⟨(R u76 Z791 76),Z1604,Z2776,Z3879⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨Z457,Z4115,Z457,Z457⟩,(R u57 Z1245 57),Z2367,Z3324⟩,⟨(R Z676 u30 30),Z1537,Z2586,Z3665⟩,⟨(R u65 Z849 65),(R Z1658 u92 92),Z2804,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,(R (R Z2167 u108 108) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u76 Z482 76),Z4133,(R u76 Z482 76),(R u76 Z482 76)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2392,Z3412⟩,⟨(R u7 Z710 7),Z1554,(R u60 (R u52 Z2652 52) 60),Z3763⟩,⟨(R u84 Z902 84),Z1763,Z2850,Z3937⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4075,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2237 44) 60),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,Z1381,(R u44 Z2442 44),Z3505⟩,⟨Z754,Z1586,(R u101 Z2745 101),Z3837⟩,⟨(R u84 Z950 84),(R u37 Z1910 37),(R Z2906 u116 116),Z4002⟩⟩,⟨⟨⟨Z386,Z4096,Z386,Z386⟩,Z1217,Z2335,Z3298⟩,⟨(R Z625 u5 5),Z1494,(R u57 Z2490 57),Z3572⟩,⟨(R u76 Z797 76),(R (R Z1627 u28 28) u30 30),Z2784,Z3883⟩,⟨Z1028,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121),Z4020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481401 ok2481401)
