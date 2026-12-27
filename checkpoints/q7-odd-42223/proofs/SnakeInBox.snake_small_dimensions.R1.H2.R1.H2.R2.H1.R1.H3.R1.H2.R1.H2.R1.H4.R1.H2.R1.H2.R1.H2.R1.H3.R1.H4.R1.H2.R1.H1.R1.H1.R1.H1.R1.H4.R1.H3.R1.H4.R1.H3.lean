import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2473909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543167020) (lf 57349) (lf 57349)) (lf 56628540137507) (lf 12396576851988690042896) (lf 1067481769849749676)) (node (node (lf 918828891648401540) (lf 13893173320) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 5973385241) (lf 572024230805094494)) (node (lf 84023517438318590189256710) (lf 12953575583) (lf 140202833862871) (lf 3178801)) (node (lf 53328528793629) (lf 44535120453701) (lf 57731273252903) (lf 12886007872))) (node (node (node (lf 9463472261) (lf 1597492) (lf 9463472261) (lf 9463472261)) (lf 128105521160357) (lf 1744981) (lf 16040960233)) (node (node (lf 927837191354318982) (lf 17046683727) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 1008925627905638552) (lf 141304291655872)) (node (lf 972865490711134344) (lf 141300197695665) (lf 436900847076180048) (lf 3260741)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 1908841) (lf 15436144742))) (node (node (node (lf 1122313) (lf 14362001462) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14765695172) (lf 1153051262549885104)) (node (lf 14027071633) (lf 64875347238934) (lf 53332555816989) (lf 3195149)) (node (lf 3394345040695296950284) (lf 1613893) (lf 9445746397716005191840) (lf 3277139)) (node (lf 2886000675) (lf 1053962173398220994) (lf 128108608430249) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 13422362691) (lf 92919001391241) (lf 92919001391241)) (lf 1062944631225090188) (lf 122060220711062) (lf 7986798647)) (node (lf 29138736029701) (lf 434221) (lf 1008927827197329612) (lf 3244315)) (node (lf 4228112407) (lf 117111747289221) (lf 57731139018789) (lf 3309935)) (node (lf 55528357404677) (lf 14832738445) (lf 130857723322538) (lf 139648446742556)))) (node (node (node (node (lf 286739) (lf 109962706092076) (lf 286739) (lf 286739)) (lf 95668787273862) (lf 15101206729) (lf 69826438291503)) (node (node (lf 385031) (lf 125357748158536) (lf 385031) (lf 385031)) (lf 26941189365801) (lf 5973286937) (lf 572022031244836926)) (node (lf 117658348609670) (lf 17114325167) (lf 122610245099679) (lf 3326257)) (node (lf 53328528777241) (lf 3837319128084159971396) (lf 4353927054535982596166) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 14227767348) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123400) (lf 51133264076869) (lf 17248936145)) (node (node (lf 3288473609) (lf 125358553464916) (lf 3288473609) (lf 3288473609)) (lf 12953460909) (lf 1794139) (lf 3219847)) (node (lf 1269787) (lf 1153027620231119024) (lf 436899747296051232) (lf 3260743)) (node (lf 88521223381137) (lf 876623) (lf 7047274569) (lf 94568200896536))) (node (node (node (lf 22541666230281) (lf 17046683702) (lf 22541666230281) (lf 22541666230281)) (lf 3984712917445207425036) (lf 47834326425623) (lf 1007715)) (node (lf 5570207763) (lf 12886417576) (lf 53332555767837) (lf 3260687)) (node (lf 121506840682637) (lf 46734143692805) (lf 6913040483) (lf 3244383)) (node (lf 24741763391523) (lf 7315529805) (lf 15638012073) (lf 10469425180))) (node (node (node (lf 6198790635083801870468) (lf 1695939) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 5973401685) (lf 1007707)) (node (lf 46732801187861) (lf 1564735) (lf 1826911) (lf 3293473)) (node (lf 10805829787) (lf 8412634141899923931268) (lf 468429893160960036) (lf 3219847)) (node (lf 95119098552453) (lf 663631) (lf 7315742765) (lf 105564391079976)))) (node (node (node (node (lf 13020217476) (lf 117659287601196) (lf 13020217476) (lf 13020217476)) (lf 22542605918217) (lf 8265082710607389065360) (lf 16040943791)) (node (node (lf 9961593105864873607174) (lf 14228774996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 123709622509769) (lf 140754603065534)) (node (lf 18143619768329) (lf 4362592289) (lf 9371954918370892693662) (lf 3309885)) (node (lf 53328528744465) (lf 3837319128084159954952) (lf 4353927053985891008550) (lf 14227767303))) (node (node (node (lf 73735) (lf 15435874356) (lf 73735) (lf 73735)) (lf 11745468587) (lf 396363501956268052) (lf 15906709681)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (lf 11879653521) (lf 4501428942933745877018) (lf 3285391)) (node (lf 14698127515) (lf 1153027619828400288) (lf 123710025212065) (lf 3244363)) (node (lf 123705863938193) (lf 1679555) (lf 7047258153) (lf 13087473688))) (node (node (node (lf 79790579942186610048679940) (lf 12885549120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 95119232770189) (lf 4353827965996922093590) (lf 1040503)) (node (lf 15944596496403) (lf 12819194011) (lf 6241820701) (lf 3195157)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 6913024035) (lf 3228003)) (node (lf 55528894275619) (lf 3984911095072614285324) (lf 7315742819) (lf 109961632350236))) (node (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 53332287348761) (lf 1007725)) (node (lf 83418980840616371454885892) (lf 69823350956079) (lf 53332690001951) (lf 3260709)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 129757943210180) (lf 11275395112)) (node (lf 94569275629700) (lf 1712335) (lf 13429720636300764741676) (lf 11274936360)))) (node (node (node (node (lf 4630585349) (lf 139649520484396) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 6107619411) (lf 140203773485287)) (node (node (lf 1302663) (lf 15301640271) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 123709622493337) (lf 17249067233)) (node (lf 396334361072549896) (lf 106115691389105) (lf 53332690051153) (lf 3277119)) (node (lf 87046200935750735069642768) (lf 7969930299079227113608) (lf 1071984270166769830) (lf 15033491552))) (node (node (node (lf 1122439) (lf 13422362678) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 120960776315076) (lf 1153052362330144944)) (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (lf 3557064724) (lf 122060556427418) (lf 3178761)) (node (lf 2214830107) (lf 680003) (lf 123709890961569) (lf 3178833)) (node (lf 123708011454617) (lf 1925327) (lf 128108608659657) (lf 116558433779736))) (node (node (node (lf 92918464454789) (lf 123158187999296) (lf 92918464454789) (lf 92918464454789)) (lf 792728653582860428) (lf 999917878962077846) (lf 8523800679)) (node (lf 46732801122323) (lf 532533) (lf 123709890928845) (lf 3227927)) (node (lf 2214846487) (lf 125908377215173) (lf 59930162520133) (lf 3211631)) (node (lf 29139809902597) (lf 14832738501) (lf 4501501009324950700074) (lf 117658213859356))) (node (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 6510288981) (lf 2089087)) (node (lf 47832447000599) (lf 11732417495893667069982) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 129757741613220) (lf 1105972)) (node (lf 56627600613411) (lf 1712209) (lf 15906676941) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 15101206733) (lf 1957999)) (node (node (lf 139271) (lf 116561655005256) (lf 139271) (lf 139271)) (lf 16040583343) (lf 6510288969) (lf 572024230805094462)) (node (lf 118208171548823) (lf 17114341567) (lf 123710025162911) (lf 3211569)) (node (lf 53328528793625) (lf 40136939708425) (lf 61029808365639) (lf 1597447))) (node (node (node (lf 11074084997) (lf 13422362676) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 48933972369429) (lf 17248936173)) (node (node (lf 1187857) (lf 17047347326) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 977398781112287384) (lf 3162371)) (node (lf 972878685320454294) (lf 141300197695649) (lf 436900847076180000) (lf 3342661)) (node (lf 106113677910169) (lf 647245) (lf 7047274597) (lf 17046757502))) (node (node (node (lf 22541666164741) (lf 15033172022) (lf 22541666164741) (lf 22541666164741)) (lf 3020201997) (lf 1761367) (lf 1007735)) (node (lf 14027202705) (lf 64874877337622) (lf 6241869909) (lf 3162383)) (node (lf 88521223397517) (lf 46734412161093) (lf 9445746397716005126304) (lf 3342675)) (node (lf 6644097059) (lf 1679437) (lf 15638241481) (lf 92369446043676))) (node (node (node (lf 110511187435657) (lf 13423370312) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693858444) (lf 1777753) (lf 7986667575)) (node (lf 46730922074117) (lf 434205) (lf 1008927827197329564) (lf 3277083)) (node (lf 6375596055) (lf 125907840311429) (lf 59930162274341) (lf 3342703)) (node (lf 55528894275589) (lf 15906480269) (lf 1941613) (lf 94569274638376)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543371820) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 126455112851590) (lf 123709085524113) (lf 13503516619794991923246)) (node (node (lf 385055) (lf 126457259802696) (lf 385055) (lf 385055)) (lf 35737416622121) (lf 123709622509781) (lf 141304358887647)) (node (lf 1253401) (lf 17114325151) (lf 140202699612319) (lf 3195197)) (node (lf 53328528777233) (lf 3246987285079943315464) (lf 4353927054535982596134) (lf 1695751))) (node (node (node (lf 13221798021) (lf 14362001460) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 51132995510293) (lf 17248936113)) (node (node (lf 5435957257) (lf 126458065109076) (lf 5435957257) (lf 5435957257)) (lf 11879686289) (lf 6376104027) (lf 3227907)) (node (lf 1270064574955225115) (lf 1153027620231119008) (lf 123710025212121) (lf 3342663)) (node (lf 106113677893785) (lf 876635) (lf 7047274537) (lf 10200973336))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 97318390292645) (lf 52232641372183) (lf 1007699)) (node (lf 1812127763) (lf 12886417560) (lf 6510321741) (lf 3293455)) (node (lf 87971467575436) (lf 55530236715013) (lf 7181475939) (lf 3277151)) (node (lf 29139809902627) (lf 6241755205) (lf 1049465172316979368) (lf 105563585773596))) (node (node (node (lf 7379382255801213173892) (lf 14227767363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 48934106603545) (lf 8523833451)) (node (lf 46732801122309) (lf 35738356211759) (lf 53332690034775) (lf 3326241)) (node (lf 10805829783) (lf 8412670172895966150788) (lf 486444291670442020) (lf 10201653272)) (node (lf 125905692598437) (lf 647239) (lf 7315693645) (lf 11274838056)))) (node (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 5839167571) (lf 17114718439)) (node (node (lf 1187975) (lf 14362001487) (lf 1187975) (lf 1187975)) (lf 11215908654132681342992) (lf 123709622509721) (lf 140754602934462)) (node (lf 18143619751945) (lf 35738356162593) (lf 9371950412022486253726) (lf 3326269)) (node (lf 53330676293657) (lf 119310502125765) (lf 131407143297191) (lf 14228185172))) (node (node (node (lf 188423) (lf 17046683700) (lf 188423) (lf 188423)) (lf 15772000427) (lf 414377900465750036) (lf 17248919761)) (node (node (lf 2951695242168969035784) (lf 125359358771296) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12953460881) (lf 14967087323) (lf 3293443)) (node (lf 14698143899) (lf 1597507) (lf 123710025179345) (lf 3260747)) (node (lf 123708011454621) (lf 1794253) (lf 57731139051561) (lf 109961363914776))) (node (node (node (lf 79791760533807327459983364) (lf 13893107776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130303739125925) (lf 4353854988144777674774) (lf 974951)) (node (lf 29138736029715) (lf 1400987) (lf 123709890978005) (lf 3227925)) (node (lf 120956816408716) (lf 97926681079912863791333380) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 29140078370853) (lf 14027432133) (lf 7315742763) (lf 10469629980))) (node (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 5973401673) (lf 1007709)) (node (lf 1237015) (lf 69823350956063) (lf 69825498701855) (lf 3309861)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 129757943210148) (lf 11543085063)) (node (lf 125355601207428) (lf 1695943) (lf 15906726117) (lf 13892911144)))) (node (node (node (node (lf 2483200005) (lf 442420) (lf 2483200005) (lf 2483200005)) (lf 468400752277372936) (lf 5839151123) (lf 131407411994799)) (node (node (lf 1433735) (lf 15302516836) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 119311307448473) (lf 17249067201)) (node (lf 396334361072533512) (lf 106115691389089) (lf 53332690051105) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 8560226109437932765320) (lf 127558852591782) (lf 15301640199))) (node (node (node (lf 1237127) (lf 647222) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 120960776315076) (lf 1071986469257216176)) (node (node (lf 11879456905) (lf 139653278580836) (lf 11879456905) (lf 11879456905)) (lf 34638307581975) (lf 1810525) (lf 3211529)) (node (lf 2214830101) (lf 811075) (lf 141302345474257) (lf 3211601)) (node (lf 123708011454609) (lf 1794243) (lf 128108608659625) (lf 117657945423896))) (node (node (node (lf 92919001325701) (lf 125357211287616) (lf 92919001325701) (lf 92919001325701)) (lf 1062946280693907620) (lf 122060287959190) (lf 8523800663)) (node (lf 15944596496389) (lf 4362444829) (lf 123709890928797) (lf 3277079)) (node (lf 4228128799) (lf 117111478853765) (lf 59930162520101) (lf 3244399)) (node (lf 55528894308389) (lf 15906480325) (lf 16040960235) (lf 123155772080156))) (node (node (node (lf 112710479093893) (lf 15436636262) (lf 112710479093893) (lf 112710479093893)) (lf 11745452199) (lf 53332287332377) (lf 69827243663423)) (node (lf 47832446984211) (lf 11732696719620923834398) (lf 105785658223678075989245982) (lf 3309863)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 1062977070777794724) (lf 442375)) (node (lf 30239724216359) (lf 53331750395977) (lf 15906676909) (lf 125355600674856))))) (node (node (node (node (node (lf 155655) (lf 11543273516) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 123709085556881) (lf 69826438324327)) (node (node (lf 385041) (lf 117661166649416) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 53332287234073) (lf 572024230804963390)) (node (lf 86871620378758) (lf 140200686117039) (lf 140202833862815) (lf 3260721)) (node (lf 53330676293663) (lf 44535120453641) (lf 61029808365607) (lf 1105987))) (node (node (node (lf 13221568645) (lf 647220) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123428) (lf 51132995625029) (lf 16040960209)) (node (node (lf 5435957261) (lf 117661971955796) (lf 5435957261) (lf 5435957261)) (lf 11879686313) (lf 1008925627905540248) (lf 3187075)) (node (lf 972878684850667656) (lf 141300197630113) (lf 436900847076114464) (lf 3211591)) (node (lf 123705863954585) (lf 745549) (lf 57731273498697) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 15301640246) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 52232641470535) (lf 974947)) (node (lf 7674638256168252833928) (lf 531458844581478422) (lf 53332555767885) (lf 3211535)) (node (lf 121506840682651) (lf 55530505183301) (lf 9445746397715736690848) (lf 3162463)) (node (lf 441375855776923683) (lf 5436448837) (lf 15638241449) (lf 94568469331996))) (node (node (node (lf 110512261177481) (lf 1695811) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 53332287348821) (lf 1040507)) (node (lf 46732801155093) (lf 368669) (lf 995415378645057692) (lf 3178785)) (node (lf 6375858207) (lf 125908377182341) (lf 486445941139456068) (lf 3252619)) (node (lf 88253503491431971867082756) (lf 8707854109071898083468) (lf 7315742821) (lf 11274715176)))) (node (node (node (node (lf 1106053) (lf 13892943916) (lf 1106053) (lf 1106053)) (lf 126455515504774) (lf 14027399313) (lf 16040943847)) (node (node (lf 647199) (lf 139651399532616) (lf 647199) (lf 647199)) (lf 26941055115281) (lf 119311441764553) (lf 140203773386943)) (node (lf 18143619768341) (lf 1581121) (lf 140202699579551) (lf 3244349)) (node (lf 53330676293661) (lf 3837319124235667931144) (lf 4353900032388126785574) (lf 1105999))) (node (node (node (lf 882795696314450053) (lf 15033172020) (lf 882795696314450053) (lf 882795696314450053)) (lf 1400875) (lf 414379549934633028) (lf 16040730801)) (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (lf 106114751733905) (lf 6241869907) (lf 3252619)) (node (lf 1270064574955216914) (lf 1153027620231053472) (lf 123710025212113) (lf 3162443)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 57731273269289) (lf 10200989720))) (node (node (node (lf 40134926016521) (lf 13087801408) (lf 40134926016521) (lf 40134926016521)) (lf 97318390292621) (lf 4353854988144777773126) (lf 811091)) (node (lf 5570224147) (lf 12416516248) (lf 6510321693) (lf 3326223)) (node (lf 990879889489084556) (lf 55531042086981) (lf 6778806307) (lf 3318163)) (node (lf 55528088969251) (lf 7315497029) (lf 1925227) (lf 10469531676))) (node (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (lf 4228243499) (lf 53332287348809) (lf 8523833435)) (node (lf 83417800140907063963435012) (lf 35738356211743) (lf 69825498701915) (lf 3178789)) (node (lf 12819112095) (lf 1630279) (lf 486445941139210276) (lf 10469212167)) (node (lf 125905424130181) (lf 778319) (lf 7315693613) (lf 13087604776)))) (node (node (node (node (lf 1409359877) (lf 125355869110316) (lf 1409359877) (lf 1409359877)) (lf 216195324652584968) (lf 6107603027) (lf 16040911023)) (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 119311441666201) (lf 1153061708313116862)) (node (lf 396334361072549908) (lf 4362477601) (lf 1843297) (lf 3211583)) (node (lf 53330676293649) (lf 128107668906183) (lf 130857454854342) (lf 14362001415))) (node (node (node (lf 319495) (lf 12885426230) (lf 319495) (lf 319495)) (lf 15772016811) (lf 414379549934518292) (lf 15638077617)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 7084346957107568115856) (lf 14832853147) (lf 3326211)) (node (lf 119857371906203) (lf 565315) (lf 123710025113761) (lf 3293515)) (node (lf 106113677861009) (lf 1925325) (lf 7047028777) (lf 10201194520))) (node (node (node (lf 79791760605864921497911300) (lf 116561118134336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739125901) (lf 122609976533143) (lf 974935)) (node (lf 46730922074131) (lf 12752076954) (lf 123709890977949) (lf 3277077)) (node (lf 120957017759884) (lf 97926681115943859833552900) (lf 1876069) (lf 3195245)) (node (lf 24741763391493) (lf 14832771277) (lf 7449960547) (lf 13892812828))) (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 5973401625) (lf 893021)) (node (lf 30238247673875) (lf 69823216672815) (lf 69825364451415) (lf 3326245)) (node (lf 14966579355) (lf 98531217821735768159698950) (lf 1062977070777794724) (lf 11543830572)) (node (lf 1368103) (lf 1827023) (lf 15906726061) (lf 116559507521576)))) (node (node (node (node (lf 4630683653) (lf 12885426228) (lf 4630683653) (lf 4630683653)) (lf 468400752277356552) (lf 6107586579) (lf 140203773452463)) (node (node (lf 1433759) (lf 15435874383) (lf 1433759) (lf 1433759)) (lf 11879702697) (lf 123709622395033) (lf 141304358772929)) (node (lf 101715094462601) (lf 141300197744817) (lf 53332689952801) (lf 3178821)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 1071984270166769830) (lf 15301927012))) (node (node (node (lf 1368199) (lf 1695798) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 14765719765) (lf 1153052362329948336)) (node (node (lf 14026940553) (lf 139653412798566) (lf 14026940553) (lf 14026940553)) (lf 34088551759894) (lf 53332555817045) (lf 3227913)) (node (lf 6241394717) (lf 1614019) (lf 9445746397716005191888) (lf 3342673)) (node (lf 8264866511433774596240) (lf 1925315) (lf 15638257865) (lf 123155503644696))) (node (node (node (lf 110511187370117) (lf 126456722931776) (lf 110511187370117) (lf 110511187370117)) (lf 8707655931444491223180) (lf 118761685827734) (lf 8523800631)) (node (lf 29139004497941) (lf 532525) (lf 123709890863261) (lf 3326231)) (node (lf 6375612447) (lf 125907571875973) (lf 59930430971973) (lf 3260783)) (node (lf 55528088969221) (lf 13758931085) (lf 15906726059) (lf 125354795368476))) (node (node (node (lf 112711552966797) (lf 17047249022) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 5973385289) (lf 69827243532351)) (node (lf 47832447049751) (lf 11732696719070564040734) (lf 123710025195735) (lf 3195179)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 1892455) (lf 1105974)) (node (lf 56628540153895) (lf 53331750395921) (lf 15906480301) (lf 126455112319016))))) (node (node (node (node (node (lf 286727) (lf 13087637548) (lf 286727) (lf 286727)) (lf 127005338443943) (lf 14027432081) (lf 69826438324271)) (node (node (lf 647185) (lf 123158724870216) (lf 647185) (lf 647185)) (lf 1450033) (lf 6510288921) (lf 572024230268092478)) (node (lf 117657945956486) (lf 140200686117023) (lf 140202699612375) (lf 3309873)) (node (lf 18143888220177) (lf 44535120437257) (lf 61029808136231) (lf 1597575))) (node (node (node (lf 11074117765) (lf 1695796) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 46734814781461) (lf 16040960177)) (node (node (lf 2214731785) (lf 123159530176596) (lf 2214731785) (lf 2214731785)) (lf 106114751766673) (lf 1008925627771322520) (lf 3195139)) (node (lf 972878685320454280) (lf 869299194036617376) (lf 436900846807679008) (lf 3227975)) (node (lf 123708011454623) (lf 745551) (lf 57731273498665) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 15435874358) (lf 40134925950981) (lf 40134925950981)) (lf 7315234829) (lf 52232641470487) (lf 974931)) (node (lf 1543675923) (lf 106115288604825) (lf 6510321749) (lf 3244303)) (node (lf 121506572230797) (lf 55531042054213) (lf 9445746396616225063072) (lf 3211615)) (node (lf 1351717) (lf 6241787981) (lf 128108474212521) (lf 10469408796))) (node (node (node (lf 110512261243017) (lf 1597519) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 48934106603593) (lf 1007723)) (node (lf 46731190509573) (lf 1423172670111186972) (lf 1008927826794610844) (lf 3277089)) (node (lf 3468267126628559306774) (lf 7822338331541218279556) (lf 486445941139456036) (lf 3187075)) (node (lf 88255274414894044026257412) (lf 1695823) (lf 59930565189677) (lf 11274731560)))) (node (node (node (node (lf 1597573) (lf 116559775957036) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 15101206673) (lf 17114718443)) (node (node (lf 647215) (lf 14227767375) (lf 647215) (lf 647215)) (lf 35737416572945) (lf 119311441764505) (lf 140754603065566)) (node (lf 13745439023113) (lf 4362592305) (lf 9371954918371161129118) (lf 3277117)) (node (lf 35736342700049) (lf 3837319128084159971336) (lf 4353927054535982366758) (lf 1695879))) (node (node (node (lf 1105927) (lf 15301640244) (lf 1105927) (lf 1105927)) (lf 1342130966160048171) (lf 414379549934632980) (lf 17248919785)) (node (node (lf 5436088337) (lf 125358687682646) (lf 5436088337) (lf 5436088337)) (lf 12953460905) (lf 6376087579) (lf 3260675)) (node (lf 10671595675) (lf 9445602264933327044768) (lf 141302345490653) (lf 3195211)) (node (lf 106113677893777) (lf 1695949) (lf 7047258185) (lf 105563317338136))) (node (node (node (lf 40134926082057) (lf 109964048269376) (lf 40134926082057) (lf 40134926082057)) (lf 130304007577771) (lf 4353854988144777773078) (lf 67078128943186)) (node (lf 369309464572100627) (lf 1564827) (lf 6241820749) (lf 3178773)) (node (lf 120957017759898) (lf 55531042021381) (lf 7181492323) (lf 3342687)) (node (lf 55528357404707) (lf 7315628109) (lf 7449976939) (lf 13087506460))) (node (node (node (lf 9887797121270329483268) (lf 14362001475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 6510288983) (lf 8255283293)) (node (lf 83418980732527781374738436) (lf 69823350956087) (lf 69825498701911) (lf 3227941)) (node (lf 14966595743) (lf 56630687899719) (lf 130307497435301) (lf 10470088732)) (node (lf 125905692565637) (lf 909391) (lf 7315497005) (lf 109962437656616)))) (node (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (lf 468400752277372964) (lf 5704933395) (lf 17114718383)) (node (node (lf 1433745) (lf 15034081376) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 123709622493385) (lf 140203706269886)) (node (lf 396330512580509704) (lf 35738289045536) (lf 53332690051161) (lf 3244351)) (node (lf 87045020344130017658339344) (lf 8560262142083443769540) (lf 130857454854310) (lf 14362402902))) (node (node (node (lf 581639) (lf 1597494) (lf 581639) (lf 581639)) (lf 128654538801323) (lf 121510599237829) (lf 1153052362330144976)) (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 3557072917) (lf 14967070875) (lf 3350935)) (node (lf 1286173) (lf 581699) (lf 123709890961617) (lf 3342667)) (node (lf 123705863905425) (lf 1794255) (lf 15638257893) (lf 13892780056))) (node (node (node (lf 84122371432581) (lf 117660629778496) (lf 84122371432581) (lf 84122371432581)) (lf 97318390243469) (lf 122060287959238) (lf 974903)) (node (lf 46731190509587) (lf 4362510381) (lf 121510733455517) (lf 3211543)) (node (lf 1302559) (lf 125907840344261) (lf 57731139264549) (lf 3244397)) (node (lf 55528357437477) (lf 15906513101) (lf 7449960491) (lf 116558702215196))) (node (node (node (lf 112711552868493) (lf 15302418532) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 53332287332425) (lf 8188166236)) (node (lf 30238650343447) (lf 69823216672799) (lf 69825364418591) (lf 3211559)) (node (lf 12819095703) (lf 127008023060679) (lf 127558718357668) (lf 425991)) (node (lf 30239321546787) (lf 1958095) (lf 130307900350637) (lf 117659019165736)))) (node (node (node (node (lf 4630814725) (lf 548916) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 102157552558725185994768402) (lf 9372022478413690945710)) (node (node (lf 1695919) (lf 15436734566) (lf 1695919) (lf 1695919)) (lf 12953460911) (lf 1008925627905638600) (lf 17248821441)) (node (lf 828750302635278472) (lf 141300197744801) (lf 53332555735073) (lf 3227973)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 130857387475110) (lf 15435874311))) (node (node (node (lf 1630343) (lf 14227767350) (lf 1630343) (lf 1630343)) (lf 3288702989) (lf 14497259716) (lf 1153052362061512880)) (node (lf 11879587985) (lf 64875347238950) (lf 6510321755) (lf 3326217)) (node (lf 6241361941) (lf 1630403) (lf 8302034753247350751392) (lf 3227987)) (node (lf 2617548835) (lf 1925339) (lf 15638257833) (lf 125354526933016))) (node (node (node (lf 110512261111941) (lf 139650862661696) (lf 110512261111941) (lf 110512261111941)) (lf 1062946280693907596) (lf 999917878962077846) (lf 7986798679)) (node (lf 46731190542357) (lf 532509) (lf 121510330736797) (lf 3195163)) (node (lf 2080595991) (lf 125908377247941) (lf 59930430971941) (lf 3285391)) (node (lf 55528894341157) (lf 15906611405) (lf 16040943787) (lf 126454307012636))) (node (node (node (lf 918820095555379332) (lf 13422420040) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226791) (lf 48933972287513) (lf 69826438225983)) (node (lf 84022336846697872777953286) (lf 12953575599) (lf 140202833862875) (lf 3309867)) (node (lf 1318945) (lf 1646665) (lf 61029942616135) (lf 12885426183)) (node (lf 30239724199971) (lf 53331750363153) (lf 130307497500845) (lf 11543150636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229a45fc3590871 0x1eea460c8a508de 0xb02461c46f090e 0x1142176c0fd05da) (w 0x231633180f908e2 0x3fa463c1fd057d 0x1a9c36c800b03ee 0x1b1436386a90d5a)) (q (w 0xef61de80109193 0x282465c1b30659 0x97a466c1b10342 0x1d9c38048cf85a2) (w 0xa4604882910d86 0x234600586b70d69 0x1cc2469c20d0451 0x2c1d686ab0eca))) (q (q (w 0x235e07982c091ab 0x1ab600586ad0d55 0x1a9c46cc7690d89 0x159a46dc00b0122) (w 0x237e2a488dd83ae 0x10c2463c661118d 0x18446948e18682 0xb1c18382af0142)) (q (w 0x69c0dd80a091a7 0x2396154832c91c7 0x148a473c0750189 0x1adc36648e9899a) (w 0x1b3639586b78122 0x19da475c07504c5 0x198416148ed8976 0x1b0c3b386b891df)))) (q (q (q (w 0x462478c09100aa 0x68c19748f38082 0x16ac44548f5855e 0x23e616c882291ef) (w 0xf0247dc4751109 0x190247ec4dd09aa 0x17ec1558263016e 0x23fe0fe858a816f)) (q (w 0x148a480c4e90d01 0x5c4082490389de 0x7f42d58216920b 0x24261a0843e920f) (w 0xeb436287690e5d 0x5d409a490b8122 0x243e157863e921b 0x18e2488c5c3105d))) (q (q (w 0x11e421a4913855e 0x216c0dc88b2922b 0x1e4c44880a0922f 0x15242d185689233) (w 0x2476204839e9237 0x2072436c86d0021 0x1da437e491f858e 0x245626489148dfb)) (q (w 0x24860f585c7044d 0x248e15282af1005 0x190236fc7690dbd 0xaa4492c4090d3e) (w 0x104c21849278bf6 0x24ae0dc81209253 0x282496c29b0141 0x282497c27702da))))) (q (q (q (q (w 0x195c15f49318602 0xcf419f839c9267 0x248c11549358022 0x24e61ac8576926f) (w 0x1ca249dc37708b9 0xbbc34147298ebe 0xa940f5822a927b 0xc1418380a0927f)) (q (w 0x102424e85469283 0x251627786849287 0x482498c2ff1261 0x4bc0504947835a) (w 0x252e28086929293 0xb524a6c2e11005 0xc2c050494f846e 0x4bc0be49518612))) (q (q (w 0x255612a815092a7 0x2824abc72f0759 0xd642b849598462 0x9fe13f822892b7) (w 0x97a4aec2311291 0x12744a3495f8bc6 0x6ac0d6885892c3 0x185c14e863e92c7)) (q (w 0x1a24321868692cb 0xe3405583888c87 0x1a26209844e8d0f 0x259e0ba84b70a1d) (w 0x25a62e785d50ac9 0x1a9a4b5c33d0af1 0x15242b3496d8ed2 0x193c212856492df)))) (q (q (q (w 0x1a9439683ac884b 0x1cb43b3871c8d4b 0x10b41d680eb06a6 0x192c3348667085e) (w 0x9e405049718cee 0xa7c0504973817e 0xd6c1ce49758566 0x17cc2b8497780ba)) (q (w 0xa7614e80a092f3 0x1a524bdc4fd08ad 0x25f64ba83070a0a 0x116a4bfc6130c7e) (w 0x15da4c0c5030206 0x424c1c3590b72 0x1d9c367498583de 0x1b3e00580ef0d46))) (q (q (w 0x1c624c3c0bf0141 0xcba4c4c6c90ebe 0x262e0da82ad058e 0x26360fe85ad0431) (w 0x263e2d381fd042d 0x264601980350585 0x264e1bb85b90b35 0x15da4cac6490acd)) (q (w 0x122408b499786ba 0x1f41314999809e 0x26760fa858c9337 0x1ac61d686b10e65) (w 0x1902399c1d50439 0xa1c193499f8b92 0x268e2dd85729343 0x11fc4d2c04f0235)))))) (q (q (q (q (q (w 0x26a60c489a4934f 0x11dc4d5c3470869 0x15a43268430935b 0x26c626489ac935f) (w 0x15924d9c51b0229 0x104c21649b58a92 0x26e639883ac936f 0x1652424c6571091)) (q (w 0x37c4d449bb86da 0x26fe2db8572937b 0x16224e0c413085d 0x1b1404849c38a92) (w 0x26a2354c6a9138b 0x180c31e49a9890a 0x27260c48528938f 0x2824e5c44b071d))) (q (q (w 0xb024e6c2a7052e 0x274607c89cf8cc6 0xae24dac3471369 0x3d446d49d383b6) (w 0x192c21749d581ee 0x27661bb859493af 0x10c24edc4c7085d 0x104c23389dd868e)) (q (w 0x2786072811a93bf 0x18fa4f1c2d91065 0xb6442f49e58c06 0x27a61ff838e93cf) (w 0xeb24f5c2e30fc1 0xf8427049ed8e6e 0x27c6309859493df 0x276c33b82b71329)))) (q (q (q (w 0x1d9435e4995898e 0x27ce03382288d7b 0x2a4fac7650e3d 0xeb2351c7670d46) (w 0x5524fbc6690cce 0x1a124fcc0750352 0x13ac22649fb8cca 0x7a400849fd8832)) (q (w 0x28062ef823693ff 0x280e07984e908b5 0x96c11882330c3d 0x214c17088030bf6) (w 0x281e157832e940b 0x138a504c0f308b5 0x165a271c4e70766 0x170c2b844e78b6e))) (q (q (w 0x170c1ea84109417 0x28430b86390c7a 0x81c30e8596941b 0xec41dd84e0941f) (w 0x284e20984509423 0xcba50ac64b0859 0xfc431f4a178606 0xe408f4a1987ee)) (q (w 0x287603080c49437 0x140428287970141 0x118c234854507ea 0x28864a08692943f) (w 0x24b2511c1030141 0x16d43c4492d855a 0x250434a4a258ee2 0x23de47b87ee944f))))) (q (q (q (q (w 0x28a619e833f072d 0x23dc2da85a90ff9 0x103c2968a2691ef 0x25fe309869d12fe) (w 0x289e01e803f0b39 0x28ae0ef81d30ff5 0x25fc516c3f313e1 0x25fe30985bd144e)) (q (w 0x2882517c2e9118d 0x1a7428085450816 0x28c630189009443 0x28ce1bb859508be) (w 0x28d61ec83d5072d 0x102c30d8a2308bd 0xe7c4ec83c10a5a 0x12741bb897b146a))) (q (q (w 0x288e259845692f7 0x12541bb8a3509c2 0xba43018682946f 0x6ac0dc84e29473) (w 0xf7c2ed83c09477 0x212251ec63f0c82 0x17142bd48498ca2 0x18ec34c8a04947f)) (q (w 0x10240f585fb0c82 0x21742d1892310b6 0x215c3d7806712f6 0x11e4234848110b2) (w 0x200c3c08853109a 0x832502c5a105c2 0x7ac490825b0462 0x21742d1892310b6)))) (q (q (q (w 0x28da520c8030f02 0x7ac2ba497b92f6 0xd042ae885b0aeb 0x25ec42b8413085a) (w 0x199433b85e31482 0x214c42684bb0842 0x19c2d088030f02 0x12cc4a886968abb)) (q (w 0x10241ea840d09c2 0x214c49186130c76 0x2872521c5a10f02 0x18cc05081a900ea) (w 0x1a5c34783090616 0x184c2fa83c10966 0x1e04429884d1246 0x1f2c52183df1006))) (q (q (w 0x215c209842f01d2 0x213425d842112f6 0x1684170878110a6 0x17ec520497b80ce) (w 0x25ec42e85a310b6 0x200c033855d10be 0x15ea2aeca0505c2 0x216c33b897b8bc6)) (q (w 0x71c2b0864b0682 0x39415c842f086a 0x168425d855d0f5e 0x14ec347455d940a) (w 0x19c1e083a10bb6 0x215c3d784d50a02 0x11e4234848110b2 0xadc1a0842f08c6))))))) (q (q (q (q (q (q (w 0x1f2c2b3856510be 0xb8c324864b0cca 0x214c42684bb0cee 0x15862e483df0bc6) (w 0x200c2b085fb10b5 0xd74008456185c2 0x15a2502c1eb0af6 0x193a50ec64d084e)) (q (w 0x265421686710ab2 0x19da4cac2b7143a 0x10bc2b18a418c96 0x195c4ca82b9086a) (w 0x1e4008499588f2 0xf0411982611487 0x71c3e584dd09aa 0x214c42682b905c6))) (q (q (w 0x7a41304a458f02 0xf04119801100f2 0x214c42684dd09aa 0x281442d4a478f02) (w 0x21345238859132a 0x158417088030f02 0x12ec2ae82e30f96 0xd042bd455d906a)) (q (w 0x15762e4855c8ac3 0x28161708a451005 0x28142fd89d310b5 0x1c8a502c2e11006) (w 0xf3435a83530e36 0x192c20b86770016 0x72c0ec8435085e 0x216423c89950572)))) (q (q (q (w 0x1dfc1bf84bb140a 0x1d5c2f84a059096 0xd4c2e8871f0eca 0x1c7e21383cd0c9e) (w 0x86407980410249 0x264c42e4a458586 0x125452281f503fa 0x1c7c216841310ae)) (q (w 0xb8425d82b70ce2 0x3ac32b884b06fe 0x216c50280e50f5e 0x290c0a54a4588f2) (w 0xf14294817f148f 0x192c270842d096a 0x29144b886770786 0x12ec210885908f2))) (q (q (w 0x2144425884d06fe 0x1f2c17088030f02 0x424b8ca0501d2 0x174522c781109a) (w 0x12740d68a49824e 0x1ebc07487cb12e2 0x29224b8ca0501ca 0x265442c8963093a)) (q (w 0x3943e587af12e2 0x25c625d8a0501d2 0x28162fd89850ae5 0x292620984690859) (w 0x16843c0884d1409 0xb244b885b110b6 0x200c2ae87e9106a 0x67c196455d85c2))))) (q (q (q (q (w 0x1e6445b8941141a 0x2864493840d09c6 0xaa42fd85c30c82 0x2816163833092e3) (w 0x238c4a086170d29 0x2882506c5310376 0x17d431e4a218922 0x12741664a4b8c1e)) (q (w 0x17240d983310a8a 0xaa41fa8a190faa 0xb8c3ec4a4d8812 0x292c47e8a0d1442) (w 0x287a510c2a90812 0x24c04d876b1476 0x21c250fc4810842 0x283451085450a02))) (q (q (w 0x4dc2724a218812 0x292e1d783b7149a 0x25ba526c17f0659 0x178c3f1881503b6) (w 0x18f42d085c90b86 0x25f44068807147a 0x201c26a88fd0c1e 0x25f6204880d0eea)) (q (w 0x18fa527c2e30f91 0x1daa528c5bd0c26 0xec01c876f12c2 0x294e181832c92c3) (w 0x3a40728961141a 0x1f7252ac69f0552 0x19dc18185631196 0x10bc21a82e30c96)))) (q (q (q (w 0x25c425d8a550572 0xaa421085150cf2 0x287c51049718d3e 0x292c4b8846308d2) (w 0x25c6204869f0842 0x25f450fc2e30f89 0x1a7c4b8897f102e 0xd4c4fa875692e3)) (q (w 0xf342ac80eb0be2 0x104c524864f085e 0x25f6174832c8eaf 0x13a4281868512ea) (w 0x1d5c40884910a8a 0x6cc47e86770b9a 0xdfc25d82e30f8a 0x201c40284090d3e))) (q (q (w 0x1944332880d0eea 0xae4211864e92ff 0x205c40a81db0a92 0x17242de85c30fc6) (w 0x12cc2818975147a 0x20443d48a3b0a8a 0x25fc23184690902 0x1dd440686650ca2)) (q (w 0x1a7c2108819100e 0x42211c9710812 0x1cc272897f8776 0x6ec03280c500ea) (w 0x42510c3df0126 0xdaa52ac33f007e 0x29541cd436b867a 0x19041ef842106d6)))))) (q (q (q (q (q (w 0x5f252bc4090b92 0x151424881071262 0xa0416388e30142 0x89c11584b50966) (w 0x3400781e9147a 0x18fc4938a2114ae 0xaa452585c90c82 0x41e210869f0812)) (q (w 0x14e629c89310659 0x238c141827d05a9 0x28f425a84b30a8a 0x1a7c31f85391452) (w 0x288408380390812 0xaa420485c90c82 0x41e210869f1496 0x3141f0807509c9))) (q (q (w 0x249e5148a3c8a73 0xba44fd87a31261 0x14e4514c32d1443 0x21242a284e90966) (w 0x102434f8a3b093a 0x6ec1984a3d8552 0x29662fe863c94af 0x296e154869f0661)) (q (w 0xb8c194876f1261 0xb3452b8a5b0366 0x28a252bc2a90d3e 0x21242a2806309d2) (w 0x295c51d849d147a 0x108c1548a4b020e 0x108434f840912e2 0x27fc15f8800820f)))) (q (q (q (w 0xc9c34d82e91092 0x8ac0fa803d0662 0xabc2e482c70452 0x239a211ca3b1422) (w 0x13bc3cb48e7881a 0x288449887a30f32 0x21024b8c3031092 0x1382420c6550cae)) (q (w 0x2522514c3af076e 0xf8431d814b0c2a 0x12d452349498bfa 0x25241be839a947b) (w 0x13841ea83d911ce 0x28a450884e3147a 0x257412f49498842 0x13841f0814b12bb))) (q (q (w 0x28a450884e3147a 0x239c4a4862f148f 0x1d5a4a4c42109c6 0x292e33b864f0ba2) (w 0x1e8c3cb86650826 0xcb434d89490f0a 0x118c24a884112e2 0x239c514837f0976)) (q (w 0x41c2718a3b0552 0x11a445648418842 0x16f451b48ad88f2 0x25c61ef84e09293) (w 0x28442718a3d148e 0xb0c0798120946f 0x239c51b4a4783fa 0x108451d82a909c6))))) (q (q (q (q (w 0x295c01d812094af 0x10840838a3b1082 0x206427789fa9083 0x292a52bc2e90606) (w 0xcb434d88190cca 0x11e4402841314ae 0x252452388169497 0x252632b8421092a)) (q (w 0xf8427083bf129d 0x25d414f812f0296 0x25244088a571496 0x200440987e30cae) (w 0x12ec21188410eea 0x41c51484e306fe 0x10d2211c4211476 0x76c40a48418ac2))) (q (q (w 0x253e097814a9293 0x108c01c805d0021 0x108e21081071422 0x291e23c84810f79) (w 0x292e15481af11cd 0x39452bc1c70571 0x296e01e876b044e 0x158252ec5c91262)) (q (w 0x1e7421a85fb0b86 0x39415c81c703b6 0x2974498876b0ee2 0x19da2b0c2a9148e) (w 0x8c416a4a5d8bc6 0x28dc0a2819f0142 0x108452fc4e31452 0xaa42e48a5b14c3)))) (q (q (q (w 0x296e21084e31496 0x98a530c2a914c1 0xae433b81c70bc6 0x1dac3d180e50cca) (w 0xc9c34d814914c2 0x158452d82cd0652 0x138c25d82a91496 0x41c21184211452)) (q (w 0x20542e1857a8ac3 0xd0433b85e30ac6 0x71c21784350c96 0x291c3d480e50572) (w 0x12d44b888ce94b7 0xaa40d780750296 0x296c4b8c42109c6 0x24c425d81070846))) (q (q (w 0x158401c84211452 0x12ec083842314b6 0x2996166832694c7 0x298c53081af00ca) (w 0x296c15485610072 0x108408384e30846 0x12d40a541078976 0x1d7c364442389c2)) (q (w 0x1b264c480908ac3 0x9340a5498985f6 0x48252dc12f05aa 0x1392530c0f30082) (w 0x117a272c3af076e 0x1394498445f86ee 0x192c52e4a638842 0x8cc21781c704b6)))))))) (q (q (q (q (q (q (q (w 0x296a52ec0e50572 0x6cc533c0a11262 0x1e92534c2a7052e 0x1572535c48105c6) (w 0x216a083c2e1020e 0x16842e2855d932a 0x1a0c301863894db 0x52a537c85f0d42)) (q (w 0xf5429c48cf919e 0x28dc51e806109c2 0x29c627187811422 0x6a40ce895904bd) (w 0x178c53889598292 0x1e0451484bb0cee 0x17ec2ba4a7189c6 0xd041a3885b14e7))) (q (q (w 0x29b4538864b085a 0x216421084bb08fa 0x1d44c2826294e3 0x138c3c08a11146e) (w 0x216c2fd89590bf6 0x29c43f485b5132a 0x216425d87811452 0x165a4acc42109c6)) (q (w 0x199434185b70c06 0xafc42f885d03ea 0xba4185885b118e 0x16d40ce8a5b132a) (w 0xaac14c87e90142 0x28a417089591246 0x216425d86570f02 0x98a4acc42109c6)))) (q (q (q (w 0x138c5088a719486 0x1b0c3b386e494eb 0x29de04881970dcb 0x275253cc42114e9) (w 0x278410d819103f6 0x1fa402789990396 0x168453c82871246 0xd2433b85e30af6)) (q (w 0x216c0e3864b0682 0x26b415c89db086a 0x11f44ac87af01ca 0x1e0441a884f10b2) (w 0x12ec3bf884b10a2 0x286a4acc10705c2 0x25c416080a101e6 0xc9c174830105fe))) (q (q (w 0x286e2108a3b1452 0x26542d885af0fdd 0x28a44b8893094f3 0x15c00849718842) (w 0x28f427083d50a72 0x138c51d8a11146e 0x180c51345398842 0x1e8451bc6830b6e)) (q (w 0xba418188c70f46 0x1e84301859894f7 0xfc01e88c70d06 0x266c1b3857a94fb) (w 0x1b6c3af870494ff 0x85c02681010526 0x26440fe82c3131a 0x1c142cd87a08e0b))))) (q (q (q (q (w 0x29fc0e382b901b2 0x108453e82f705ea 0x1e2401f803d001a 0x12cc2304a7d8886) (w 0xae406c870494ff 0x29fc270899b038e 0x1e8446382f705ea 0x1a6c3d18a7d0b6e)) (q (w 0x138c5088a7b065a 0xec2108a3b0216 0x29ee2218789007e 0x29ea53ec6030b3d) (w 0x289417086770bc6 0xe4090849f0ee2 0x1e742108a3b0076 0x286c163879914f2))) (q (q (w 0x71253cc5390976 0x2c1168a7b83ee 0x266c355825f038e 0x13843b283df07c2) (w 0xd0c4fb8a7f0e62 0x276c21680eb01b2 0x127c53c86490c96 0x1e643c487710242)) (q (w 0x1e343c28039007e 0x286c16385390076 0x28ec27184bb1322 0x11e444347318842) (w 0x1cc43be488788fa 0x256408388870a72 0xf7c4ff899a8a73 0xc9c51e82cd09c2)))) (q (q (q (w 0x28444b88a5f035e 0x1e5a398c42109c6 0x276c209897188ba 0xfc3cc876b01ca) (w 0x14e425387310076 0x41c44389590842 0x265229cc9590552 0xe0422647318b5e)) (q (w 0xbd438249f78a42 0x1c6c3a74a1b85ee 0x105400584fb0d6a 0x10bc0ec81cb082e) (w 0x1b94048474f8572 0x26144e68a748dcb 0x4bc2168347108a 0x13841ef83e10296))) (q (q (w 0x284425d8a3b147a 0x1df421084e31452 0x221c4ed80e50f5a 0x41c41c864712b2) (w 0x14e629c86571086 0xafc03081f50451 0xc9c17489310b8a 0x173c1d64647858e)) (q (w 0x205c39b81fd0b16 0x15ec35a85b70e36 0x10541a083430016 0x7640e5864d082e) (w 0xae44ed8435038e 0x195c40588050ee6 0x16d42f18731102a 0x292427789f69087)))))) (q (q (q (q (q (w 0xa421149598826 0x284427183d906ce 0x284650d88c68847 0x284440b85b70ae1) (w 0x210c06c82b70846 0x28ec0858731102a 0x19dc2f184211006 0x204c32b89590cca)) (q (w 0x20242da84bb110e 0x28a432387e305c2 0x1cc440a86570eea 0x10844018a3b1012) (w 0xb8440984bb1032 0x12cc4f7814a8847 0xc04097810302fa 0x138c3ba8a2912ea))) (q (q (w 0x204421184211476 0x195c401881912b2 0xb8440984bb1012 0x1a6c1964423910e) (w 0xc0c2108a3b13df 0x1a42508c2e11006 0x25d409782d51402 0x286e181829f0d36)) (q (w 0x1dd451484231422 0x108427182e11006 0x171442187e28847 0x192c33b85e30af6) (w 0x2024398881513b6 0x10d41a082b9038e 0x204c40087a901ca 0x14e44008423110e)))) (q (q (q (w 0x108e08382e10976 0xd1c271ca1d0859 0xae44c2885b0b5e 0x11f43c0884d038e) (w 0x14e42fa82608a73 0x1f2c47e82331486 0x214c3c0884f05c6 0x108c08384bb109a)) (q (w 0xb440f982588a73 0x1d4062814b00ae 0xb1c1968931081e 0x1cc6154869f0662) (w 0x24c41fb83f10c79 0xaa419688cf00ea 0x1cc433288a29087 0x210c2f185fb0cee))) (q (q (w 0x1a7c19683030976 0x1cc62108a3b0552 0x180c443c5e30c79 0x103c33286830cee) (w 0xb8c3988a630fc2 0xc0c17486570976 0x28ec154869f065a 0x14dc31e47318842)) (q (w 0x1a0c2fa81210c06 0x1dbc3d188fd0cca 0x1cc43c3878f0072 0xba418182c101e6) (w 0x28ec154869f065a 0x14de32b82e30842 0xd1c47e85f71175 0x192c332842d10fa))))) (q (q (q (q (w 0x1cc625d85e30cee 0x23f41198a4304bd 0x23264648090919f 0xe0c0fd845101fa) (w 0xadc10e8217009a 0x29244e0834901b2 0x284632b89910826 0x28a627b84f51215)) (q (w 0x72c20b841511a9 0x297e15c842f03b2 0x14de29c85370845 0x299a467c5f5119d) (w 0x233a531c297054e 0x20f441b88fd0efa 0x20f43be8a63119f 0x14dc2108a3b149e))) (q (q (w 0x1cc229bc4230a72 0x1a7c42188cb0606 0x23f2398c47d0366 0x1cc43c3876b14ba) (w 0x297a398c47d0976 0x3942e684350686 0x1e343c2876b11fa 0xa8453487710f0e)) (q (w 0x11f44c884bb0e62 0x17143f947318cae 0x210e1a3889b1332 0x210c465c0f308c1) (w 0x225444d85e30af6 0x104c1a083470cee 0x10bc21a81c70c96 0xfcc3db80e50572)))) (q (q (q (w 0x12ec23e873107ea 0x290c52b82588e63 0x39453488fd0466 0x22043d9878910c6) (w 0xb3419847318e62 0x23f634f85c51087 0x23f412d823111c5 0x1f742f1857b0552)) (q (w 0x192c1a083470cee 0xae42178435038e 0x1e943e8876f01ca 0x10842728a6b05c6) (w 0x41c21185390e62 0x233a272c4bb0a6e 0x20f417187c914d2 0x108c29c84e50efa))) (q (q (w 0x14de181869489cb 0x271a29cca1b14a5 0xba44988683081e 0x2602398c69f065a) (w 0x42c50888110926 0x1f8c19585b5059a 0xa1c4ba89230602 0x199433b85e30e62)) (q (w 0x201425d85391032 0x200432b87751016 0x6cc083880908fa 0x200c211869f101a) (w 0x139450f82e109ca 0x17ec2bd410785c2 0x139607282b88847 0x1f2a467c60f0d21))))))) (q (q (q (q (q (q (w 0xf8412f48e385c6 0x12043dd48fd87be 0x13a422b498188d2 0xfe44e588569437) (w 0x13a42a085430926 0x96c2fa83c09397 0x55409882d100fa 0x214c42689ff029e)) (q (w 0x213a50fc9630f02 0x118c23e85470812 0x41c2638a1e9477 0x544168825894af) (w 0x18fc14180a094bb 0x19c0a78411025e 0x214c0838a6d044e 0x216415f81f50f02))) (q (q (w 0x1f403a82e90cae 0x213408389ff14ba 0x19da4ffca570f02 0x217c1418665110e) (w 0x14a44a880a107f2 0x27fc0bf81a902da 0x1e04429885908f2 0x145450f488794ae)) (q (w 0xae2443c107110e 0x272c1c482110856 0x213c42b85b50896 0x150c24e849307f2) (w 0x217c4fd84e90a82 0xafc16089f912a2 0x195c3c08853020e 0x216444387e905d2)))) (q (q (q (w 0x258c51d84c712c6 0x27fe08384c710b2 0x29bc2d085b70ab9 0x199433b85e30cae) (w 0x25442aec85910be 0x41c46389f910ba 0x1fa4174878110a6 0x284250fc9ff110e)) (q (w 0x215c2da89cb0426 0x150424e8493109e 0x254442f89fb09d2 0x28ec15f82c113f2) (w 0x21444258107143e 0x42c32b878110a6 0x27fc44387e905d2 0x231c2ae885c8427))) (q (q (w 0x84c0d681a912a2 0x1fa4174878110a6 0x1662109c9ff110e 0x193c2c2885d0b7e) (w 0x213442b83790826 0x180c0fa878110a6 0x1574249845a8abb 0x1274204853e8abb)) (q (w 0x1cbc3b48758910f 0x216a3acc3ad0c16 0x173c2ea842509ce 0x231c2da885d0eb2) (w 0x221c427855d0fd2 0x1a0c274860304e2 0x254442f866513f6 0xb044fc81f501e6))))) (q (q (q (q (w 0x21444258107057e 0xba432b878110a6 0x258c42c84cf0986 0x2542212c835098e) (w 0x214c08386a113f2 0x3ac00544e78f02 0x297a4e5c9c101f6 0x13e408083a501b2)) (q (w 0x1aac36c874b1396 0x1d6c3ae87650ebe 0x1fa446381f70c16 0x9c42e788870aba) (w 0x19dc07984e902c6 0xafc16089fb0d06 0x2144425877f020e 0x199428a810b0cae))) (q (q (w 0x13a434243a590be 0xe9423e884f110e 0x195c083885f0cca 0x139c34c82e9106a) (w 0xe9621288350426 0x6b40d489510d41 0x84c3c08853074a 0x290c0a84213906a)) (q (w 0x2820b6c16d02e6 0x214c426816d0556 0x84c08382770f02 0x5ce03188e682db) (w 0xf04098895505a9 0x552109c5fd0bea 0x1e0442682779486 0x542212c107074b)))) (q (q (q (w 0x139e4fc8a4312ba 0x168c3f48a0f10b9 0x265442f85a10b62 0x261433b885b0cca) (w 0x50c12f82590bc6 0x131c050823105aa 0x10944b181a9033a 0x10963c08853109a)) (q (w 0x157607981f50585 0x282109c21309cd 0x296c273c2ab0532 0x1d764298781084a) (w 0x10943ae819d09cd 0x20d40b688530f02 0x764302820482db 0x1be4397800b075a))) (q (q (w 0x1d1c3b287690d56 0x130c26784f90e92 0x276a212c271037e 0x2164355c4c71482) (w 0x9640aa8231119a 0x71c53885e31486 0x214c42681070572 0x1ebc07284810f02)) (q (w 0x54409784e68e5f 0x1d3a3aec78110a6 0xafc263852305ea 0x72c108885913aa) (w 0xa643f488cd0092 0x2144425877f054a 0x5fc072878110a6 0xae407b80f9002e)))))) (q (q (q (q (q (w 0x120432b89e1022a 0x290c3ae817f01ca 0x1e0442681070e5e 0x124429e472f8f5e) (w 0x1cba3a7c5010812 0x5b6471883502da 0x1cb43b387530be1 0x1d40aa472d875a)) (q (w 0x1d4e33286768e5f 0x24ba3aec5fd04bd 0x27e449840bf817e 0x15b2426c10702da) (w 0x25ac43b48e3868e 0xa12473c1c703b6 0xafc34181f50c06 0x18542db8594925f))) (q (q (w 0x25642da870510f6 0x1c161328479067e 0xbdc3828a0b10c5 0x8c412d81f3125e) (w 0x3640a7812f0142 0x178c4fc88e70572 0x1fb426386650ea6 0x3c439883710fa)) (q (w 0x41c4248213067a 0xc9c163810b0472 0x19da109c16d109a 0x13a434b4705898e) (w 0xcb434d82129093 0x2652109c16d109a 0x872473c4c70b62 0x58c4fd492f8156)))) (q (q (q (w 0x8624aac2f70582 0x1a7c109495983fa 0x84e0b6884d065a 0x150a426c86904ed) (w 0x2134109495d8d3e 0x1cbc4984213820e 0x213633287048e5f 0x192c12d85e30e09)) (q (w 0x4bc0e380a10462 0x53c272842f00ea 0x1ec426380e502aa 0x41c523827710e6) (w 0x1a7c19642778426 0x5b4083872f12d7 0x13a44fd427784ee 0x2616353800a8e5f))) (q (q (w 0x29c24e5c2070509 0x276c32587050bc6 0xb0a4ffc1c710d2 0xfc44ae4a0f81f2) (w 0xae44ff889707ea 0x12040b6810701ca 0x84e13b82130f6e 0x27ec34180f50849)) (q (w 0xba44e882bf0582 0xbe636482f884ef 0x250a212c69b14a5 0x10944f546c98d3e) (w 0x10b41c1871e9287 0x163c2c582190c9a 0x250c0b6471f83fa 0x195c52749438426))))) (q (q (q (q (w 0x26542d0822892bb 0x18426387dd03ea 0x24c43ed8647057e 0xcc4193869f05d2) (w 0x23fc3ef4647858e 0x297c2d085b70b9e 0x19341a083cd0af6 0x131c38289db086a)) (q (w 0x1f742fd87310fb6 0x199415c81c703b6 0xb8c3e987cd0eda 0x28c0fd88c88e63) (w 0xba449882bf0582 0x1b7438d87629193 0x173c0fd81010c16 0xafc16088c709de))) (q (q (w 0x265633289fb0d06 0x404005896d0dad 0x1aa24b6c2c3038a 0xdb4353838d009a) (w 0x264c2cd800b0fa2 0x16dc4b681f503ee 0x13bc3ef84270fb2 0x1744340871f0c9e)) (q (w 0x1f343b685cf0ba6 0x242213c7dd0fa6 0x2a436d85618ac2 0xb0c10b82190202) (w 0x2441e686868ba7 0x1da439b86c5075a 0xdb435a86a70e36 0x264c2cd800b0fa2)))) (q (q (q (w 0x16dc2e981f503ee 0x13bc27687df0fb2 0x1f343b686810e3e 0x174e21387dd0fa6) (w 0x17c404888d90ea9 0x148c29083c9015e 0x1db421385d30cfe 0x28ca213c2f50fa6)) (q (w 0x157624a89930aba 0x13bc3ab85cf0d01 0x1f7c3e8855d0fb2 0x109c2d085ab0b6a) (w 0x239c3ee82b7132a 0x199408584c70e0a 0xb8c3e987cd0eda 0x109e06c80eb12aa))) (q (q (w 0x109c2aec69f0fb5 0x3ac06c88c9065a 0x8e432387c30e62 0x1f4c3e6876d0216) (w 0xb8c3e4895505c6 0x1b243ed442792ba 0x11e423e82e30fa2 0x5b40838943084e)) (q (w 0x9dc19644278426 0x1db426387db0d3e 0x9de33287d30f9a 0xd042b18a3f0fb9) (w 0x9dc3a984350bc6 0x1f844aa87310f86 0xae40e382e3084a 0x113a13bc7a501ca))))))))) (q (q (q (q (q (q (q (q (w 0x17c620985d381f2 0x84c0b6842704ed 0x257417187c905c6 0x109c1098a6b0426) (w 0x5b417187d482db 0x14042a0416d8426 0x15242c542138d3a 0x109e01d890484ef)) (q (w 0x2802323c3f512cd 0xcfc1bd46a784fa 0x82e01e820a86f7 0xde230fc3f70c3d) (w 0xcfc1be4379867e 0xdf61fa8510867f 0xda2288c3f50a25 0xfd42874369867a))) (q (q (w 0x144e45688c08a1f 0x822354c03d0419 0x9ec1064209807a 0x41601d8104841b) (w 0x1042084c03b0211 0xe4035441187e2 0x1a601c806880d7 0x25ca1b3c33d06cd)) (q (w 0xcc08046b587ee 0xdc601b83708203 0xdd21b9c03706e5 0xc40284375806e) (w 0x14e018805280a3 0xd4202ac03100a9 0xcd41aa4351866a 0x13e61f684f886ab)))) (q (q (q (w 0x182a27dc3ed09f5 0xcd41a9460b87de 0x10061f4840086a7 0x107a2a9c33b0aa5) (w 0xd4102441f8672 0x3fe01980fe840b 0x25ba362c5c5127d 0x126c4bb46c98b46)) (q (w 0x15d62dd85748e3f 0x23d2212c2a90849 0x12044f04731858e 0x17c623585f08e6f) (w 0x237a3aac03111e1 0x11a44e047578b4e 0x230623b89bc915b 0x28323acc3ef0eb1))) (q (q (w 0x198c17648c98d3e 0x236601989d485db 0x14e246fca19124d 0xeec51e4425884a) (w 0x14e623689f68777 0x2a357c6af0015 0x1b1c048400b8d66 0x1b0e36180908d67)) (q (w 0xeb2048c6cb0121 0x1d0420f43ad8e6a 0x1b2e3a1841e8d8f 0x154a20fc73f083d) (w 0x1d9c3a245538ea2 0x1b0e3b386c28e6b 0x1b42360c7690d81 0x1da438546d18ed2))))) (q (q (q (q (w 0x1cfe3b489848e17 0x1c9a3a0c76912ad 0x1d9436947278eca 0x1b663b286d88da7) (w 0x1be2377c7650ddd 0x1d9420f46f98eca 0x154e3b28552883f 0x1c82378c75f0de1)) (q (w 0x1d7c35747218ebe 0x1ba63a686e88d5f 0x242005c74d0015 0x1d341d640918e9a) (w 0x1afe38d86be875b 0x1baa36ec71b0db9 0x1c6c37a46eb8e36 0x1c2638d87088deb))) (q (q (w 0x42389c71b0e25 0xec4008433d867a 0xcce19980108763 0x4238dc7830021) (w 0x21a4008474390ce 0x1d3643180108e8b 0x423a8c8070021 0x21f4008475f8fda)) (q (w 0x1d9e43b80108ecb 0x423b4c7cf0021 0x21c4008478390f6 0x1fb641080108f9f) (w 0x42403c8370021 0x21cc00847b18f62 0x3e00783c08023 0xdc21e0c7870781)))) (q (q (q (w 0xcdc1b94371866e 0xdd619b837486e7 0xdca1b8c3eb06e1 0xfac1ba437387d6) (w 0x1d163c7874486eb 0xde21bdc3f306f5 0xfcc19f437987e6 0x83601e820c867f)) (q (w 0x1c6a199c7850665 0x1e343a1471b805e 0xf063c783c08e87 0x1d423a6c7890e99) (w 0x1dc43af47518eea 0x1d963d187648ebf 0x1da23b3c79d0ecd 0x1e843c147698ede))) (q (q (w 0x1e0e3cb87ce8edf 0x1fb23c3c79310d9 0x1df440347938ef2 0x1ec63b587b08f9f) (w 0x17c2008c7990021 0x1a6c21245f18cc6 0x1e6618288d2884b 0x8cc3f6c00f1489)) (q (w 0x3c0f9480790a6 0x97c12c85f50bf6 0x20de014807e9043 0x1f72431c33d0881) (w 0x422433c7c303b6 0x21a6093811f091e 0x24c4050812f05a9 0x23442a6864e90db)))))) (q (q (q (q (q (w 0x13bc4f686b10d8e 0xa9c436487189da 0x1640624297852e 0xf7c1ed844090e7) (w 0x97c1ee844087b7 0x1eca43bc3db11fa 0x1eea43dc4870906 0x1eca43ec4730912)) (q (w 0x97a43ec87d11f6 0x1e0a18ec2d1063a 0x225a469c7b108ea 0x1eda473c8810906) (w 0x25aa478c897090e 0xb1c19348f58552 0x1d0c46d48fb8542 0x87c09143338666))) (q (q (w 0x7d416180f30242 0x241603a8258843f 0x8720b8c1710211 0x1b341ba492783ae) (w 0x72410c46cd87d6 0xd2421a493f83ee 0x250e0fb88d88693 0x250a4aac4e90a45)) (q (w 0x1d84305494383f6 0x3c3c949578122 0x25ae20b842e92cf 0x33a4b6c00f0ea1) (w 0x8624b7c41701ea 0x12446c49738086 0x46a4bbc11b022a 0x242a4c2c0490322)))) (q (q (q (w 0x26ba4cac4ed09e6 0x16324dec5b3068e 0x27860fe89d58a92 0x19840fe85a713a9) (w 0x1acc393837293ab 0x251632d894493d7 0x27de1ff83fb1329 0x23524ffc3470ad1)) (q (w 0x10ba500c0d901d6 0x283623d80df0992 0x284641e800f0f9d 0x1ce24b3c82712cd) (w 0x159a50fc4010d4a 0x45a519c5490b4e 0x252251dc0330062 0x3c3b4494983a6))) (q (q (w 0x28362098a0c947b 0x1e1a3f6c8530fd9 0xd5c5054a3f801e 0x105425e842e9417) (w 0x290e1fc85269483 0x1d7a527c2e90d05 0x193a52bc7f3001e 0x1a0252dc3390676)) (q (w 0x66a52ec3ef07da 0x574342419b8dca 0x13b4258415d82b6 0x10ba372c415097a) (w 0xc5a52fc4150956 0x13e20c7c28f031e 0x297c27c47478e8e 0x298e09e842e94bf))))) (q (q (q (q (w 0x299e21783cb0861 0x149a534c3cd0869 0x10d2535c3e907da 0x462536c3c7078a) (w 0x1632537c0330062 0x12f42914a718aa2 0x29e6027821894eb 0x29fe10b80170435)) (q (w 0x452540c18b0a51 0x7342b34a8382c2 0xbdc17a89c4950b 0x13cc0c18166950f) (w 0x2a2654388d9138a 0x1a22545c6571035 0x61c08d46898caa 0x224451f41878092))) (q (q (w 0x2a3630185e0947f 0x86a547c1890229 0xb2548c21d037e 0xdc42c6402d80f2) (w 0xafc4a182c09527 0x7240fb8216952b 0x1ab40218732952f 0x16e42b94733952e)) (q (w 0x2a162a68a849533 0x10b254dc9910ef5 0x86254ec339066a 0xfb42904a9f821e) (w 0x13c1c74aa187d2 0x2a9624488829547 0x2a9e0c180f70231 0x10b2554c6070d05)))) (q (q (q (w 0x2b408d4aab882a 0x224149821a955b 0x234401880350106 0xa4a384c9ed0e12) (w 0x2ac60488aaf8e0e 0x1cfc38382931521 0x26ba383c9c50122 0x552548c34f03ba)) (q (w 0xaec10d4ab380f2 0x2ade154816c956b 0x2ae63b687cd1215 0x2aee4dc854d0d59) (w 0x159255ec64d0b19 0x9ac3ac4abf8a96 0x9c413582169583 0x2b1620b864e9587))) (q (q (w 0x2b1e0ac81630a45 0x10c2564c54b11b9 0xa9c4754acb882e 0x19445188636959b) (w 0x2b462ea864e959f 0x24a24e0c46b1381 0x1934216446b88d6 0xa0410449298aca)) (q (w 0x23762f688dc95a7 0x1a0256ac2a90661 0x1a1256bc65b09de 0x199456cc2ef0cba) (w 0x2b760fe821a95b7 0x2966155840714b1 0x2b7e20c841b11a9 0x46a564c5e71591))))))) (q (q (q (q (q (q (w 0xe82570c04301b6 0x1c9c4dc4ae38812 0xb02573c37115cb 0xac414e4ae985de) (w 0xac60f182b8853b 0xdc2575c27b046d 0x402576c73f0e4a 0xafc35781610db6)) (q (w 0x7bc1de4aef8586 0x6bc1568330877b 0x2bc61b78588855b 0x2802579c02b06cd) (w 0x114a500c4bd098a 0x76c5194af586da 0x2bde1ad843e9467 0x162257cc66d0d01))) (q (q (w 0x3cc22c4afb8c9a 0x2bfe336890a95fb 0x1132580c4bb0871 0x19ac57f4b038826) (w 0x2bce579857095ff 0x3fa582c6490ced 0x62447440ff818e 0x104c07289da960f)) (q (w 0x2c2e20989da9613 0x242a586c3410881 0x15b2179c2f105e6 0x2c142b24b0f83b6) (w 0x2c4e25d843c9623 0x2c56174817f064d 0xafa58bc4bf1371 0x2c6632e859b03ea)))) (q (q (q (w 0x2c6e177865d057d 0x46258ec3c51215 0x38c39f4ab5956a 0xffc4a14b1f81aa) (w 0x17940e688d49643 0x11ec26385229647 0x283a593c193164b 0x5e40824b298cc2)) (q (w 0x84610881169657 0x236a596c4bb1619 0x114a46dc1fb03ee 0x34c39f4b2f86de) (w 0xa9431c4b3181c2 0x2cd606f88ac9667 0x149a59bcabd0899 0x1a4259cc0ab014e))) (q (q (w 0x2cee309868f02f6 0x2cf628086990d1d 0x2cfe2fd81eb0ae5 0x2d064c98ad313b1) (w 0x28249ec6651279 0x18344ec4b43833e 0x2d0e0d78b42968b 0x1aca5a3c1d10d59)) (q (w 0x14a429180b102ca 0x5ac0924b4984d2 0xc14348416b824e 0x1c741a8461d8c3a) (w 0x13b42904b4b8d46 0x4fc2944b4d8982 0x152c55d4b4f8276 0x1b1c335864e9577))))) (q (q (q (q (w 0x13b42914b519372 0x19342b244c18982 0x34c15c4b538862 0x19da5abc1db16ab) (w 0x8441614b5993ae 0x17041bb859c8423 0x261e0b489868b3b 0x1ee23eac7d51479)) (q (w 0x1fda51ec0e901ba 0x2d6e3fa87f908ca 0x46a1b5c02506d5 0x10ea022c0e1008a) (w 0xe542cf4b5d8936 0x19c1154b5f8b2e 0x2d8e2ed861e96c3 0x2d961fb83f50d1d))) (q (q (w 0x2a1c4e284f30d09 0x185c3484b678cba 0x12bc0964b69860a 0x2dae39c8400895f) (w 0x8aa5b6c0410455 0x18243414b6f83da 0x8aa178c65905e2 0xa8c02c8b7183d2)) (q (w 0x894011822896e7 0x624266852896eb 0x10f41ec836896ef 0x135c0074b79887e) (w 0x1c40a54b7b89be 0x2dfe332868096fb 0x1eac5c0c2d90f5d 0x2514325844c9707)))) (q (q (q (w 0xd2c46a4b8589de 0xffc1c84b87868a 0x2e2e1ff85269713 0x2d0a5c6c0df1361) (w 0xa6e194832b0536 0x15da1bcc03f06f1 0x15c2470c64d11c2 0x13b45734b8f8b8e)) (q (w 0xe5422d4ae789de 0x2bec2284b9188c2 0xd2c0f1856895f7 0x2ca60fe8b289727) (w 0x2a3e07c8471151d 0x27fa5cac359087d 0x48a4ffc5490b4a 0x2b8a5cbc0f302fe))) (q (q (w 0x3c3b24b99893a 0x1e43b24b9b9146 0xdea5cfc155173b 0xfc19f437b807e) (w 0x20de1ee8836867f 0x2d124b6c80d12d9 0xdc3664b458b7a 0x1a2623486888d9b)) (q (w 0x1b92505c5f91415 0x1a6c5b446e58cda 0x16962d289b496d3 0x2d024dac47b1611) (w 0x1f4c55c4b098b72 0x2b7e19c8ade9573 0x2cfa5a0c3351695 0x11945854b3f8b6e)))))) (q (q (q (q (q (w 0x2b9e1f68ae69617 0x265257dc65f15f5 0x1c6c199499587da 0x1c6e1f68a288667) (w 0x2e1246dc03511b5 0xfb44fb4a298cb6 0x2d2e19a8b8693ef 0x2d225c2c48513d1)) (q (w 0xfb44384b4994d6 0xfcc1fb859890e3 0x25be06a896e970f 0x2e12573c33715cd) (w 0x296c4384b858096 0xb1c030811e90e3 0x2e8e09884b89743 0x8cc2fa860d0bc1))) (q (q (w 0x2e9e0988152974b 0xb0a574c65d15d1 0x2eae3308ba983fa 0x249a595cb2b08ad) (w 0x2dec5bc49278b66 0x3e41ba4b7b887a 0x7640e586ac975b 0x2ec60278118975f)) (q (w 0x1d4a5d9c5a711b9 0x1c40aa4bb58976 0xb8440d4bb7835e 0x9625ddc8011773) (w 0x135c5084bbd8462 0x17cc2b94bbf89be 0x8d42fa85e09783 0x2efc30882e11002)))) (q (q (q (w 0x2f0e1868107107e 0x8cc12f807510d9 0xb8440082a90bea 0x41c41f8bbf1786) (w 0x2efe186877d107a 0x4625e1c0270295 0x1a025e2c1910092 0x98a5e3c68504e6)) (q (w 0x1c4c1734bc980f2 0x2efe5df881a9797 0x2f3634d860f0d29 0x10d25e7c12f029d) (w 0x11f45a94bd1898e 0x17d45084bd3868e 0x1e44314bd58bfa 0x5b441f815517af))) (q (q (w 0x2eec154881b0efa 0x97a5dfcbbf061a 0xb54098814317aa 0x67c4ba8bbb0462) (w 0x2efc3be883d1686 0x18fc1eb86389777 0x24be058892e87af 0x2eea5eac3650881)) (q (w 0x20f45df81af1262 0xbfc16a4bbb8efa 0x35606a896a977f 0x27125ecc0e31521) (w 0x2cc65e281171662 0x163c326867f0899 0x198c23988c70b1a 0x2f6e2d681fd06de))))) (q (q (q (q (w 0x20824f4c04d13d1 0x2ec2410c25f0bfa 0xb643d54bb181f2 0x21625efc19317bb) (w 0x2f7c18b4be185b2 0x2f8e332894497bf 0x159a5f2c2d910b5 0x97c12c85e3038e)) (q (w 0x2fa64f1885e97cf 0x20c45f5c2d910b9 0x2fbe16c883497db 0x1d625f8c4df02a9) (w 0x280c3424bf38796 0x2fd632282be9407 0x21525fbc8fd02a9 0x139c3ae4bf9820e))) (q (q (w 0x2fee16c87e48ebb 0x1efa5fec1af02a9 0xa6a5ffc8a901ca 0x1f5214dc2ad1262) (w 0x6ac44b82ad899a 0xedc1dc83af0372 0x225c0a882ac9803 0xebc196854305a2)) (q (w 0xedc1dc83f107ea 0x118444a42ad8976 0x300e08c80f301f2 0x30043db804f0912) (w 0xfcc1fa82ad02fe 0x301e16c8826980b 0x19dc6028c0990a6 0x2e1c2de88810cca)))) (q (q (q (w 0x2d944514c05913e 0x8245c3862f180a 0x227c2f1809f041e 0x180412a824f107a) (w 0x30161dc83af0aaa 0x1edc47880411805 0x5fc1918c010456 0x225c26687d502aa)) (q (w 0x24cc17788530d3e 0xfd41d786770976 0x7d41f983b70772 0x28b44518665170e) (w 0x16fc1fb83f10c7e 0x93c12a8c050fe6 0xebc2aa860104a6 0x20f444f85e30772))) (q (q (w 0x16dc5758b86945b 0x226a601c3b90bf6 0x28b644f8c03145a 0xf9c214842b12ed) (w 0x3d4161442990ca 0x1edc2148b4112ef 0xf2c156817f1802 0x1e2c33286090cee)) (q (w 0x14da214c1fd0cc2 0x10a229bc3f507ee 0x1b242b28a8503ba 0x15f42e5837f0b16) (w 0x19842d0889b0a92 0x1fcc0fe85371146 0x107c3578b508853 0x239c08a80f501f2)))))))) (q (q (q (q (q (q (q (w 0x5fc60081b30f6e 0xb8c15684ad0faa 0x19dc0e882b7068a 0x1b242d285651726) (w 0x172444088270c9e 0x14dc45186650852 0xf9c1db83b9075e 0x152412a88650f16)) (q (w 0x20f433085a11136 0x178c12785fb0c5e 0x10a65198826855b 0xab651682ad1811) (w 0x28cc08d8b6d0fe5 0x1edc47886c9056e 0x5540bf83231802 0x19dc17184bb0faa))) (q (q (w 0x1a7c4518665104e 0xab450c8c090d36 0x93c12a85fb1136 0xedc1dc83af04a6) (w 0x150a127ca2d0bc6 0x12ec129c7d50366 0xfd41d7867705ca 0x19941db83b907e2)) (q (w 0xee41278236855b 0x16fc5c3424f813e 0x20341708826895b 0x28b606382c29433) (w 0x2db634d82d910a5 0x3d4601c8fb0f6d 0x78c12c88d10286 0x21943c581c703a2)))) (q (q (q (w 0x1d140098870980b 0xae43ac80c70d02 0xf9c4f68c050d92 0x1fcc15288650f16) (w 0x131c25f82d910a6 0xb5433286770996 0x178c17187d5049e 0xee450c85fb1136)) (q (w 0x1d12605c3af076e 0xd04440839b00be 0xfc42b3856b0b5e 0x3e46014c0d87e6) (w 0x301412c86cb0286 0x193c0668c0d038e 0xbd416a8c0b0a96 0x93c15f82c305d2))) (q (q (w 0x1f5431787f3054a 0x12fc1d783b905c6 0x214c34f8897098e 0x228c332867705b2) (w 0x28642fd889b16da 0x20f4127c5e3076e 0x195c41e4b6d83ea 0x1aa25b6c82716da)) (q (w 0xfc431f85bf013e 0x1fcc5b682a507ee 0x64446c4b6d9432 0x23c43db81170236) (w 0x80c34f82c7112e 0x74415b824f10a6 0x194c43283e705b2 0x15242b2801f107a))))) (q (q (q (q (w 0x12b444f85a30bc6 0x10411285fb1136 0xa945b6862f044e 0x209c3f981c71432) (w 0x300e25d8440849f 0x214c29b88a30ea6 0x22042d28891180e 0xd04127863f0b92)) (q (w 0xfc41fb86c90aca 0x168c2a482a50bc6 0x17ec44d84ad113e 0x93e3f98a1916da) (w 0x862256c69b0a6d 0x17ec50c4b6d83b6 0x302e0ed8826980b 0x226c60586c91135))) (q (q (w 0x83c04f8208981b 0x3014606889f170e 0x227a04fc24f0bc6 0x225a214c89b0852) (w 0xebc38284d104a6 0xedc1dc83f107ea 0x2ec43db42538976 0x1264231817f112a)) (q (w 0xfd429e85430916 0x30044be4b8787e2 0x2d5c06387b70582 0x27b438982e70572) (w 0x152c1a583450e12 0xf9c60585670ada 0x195c11c830d10ca 0x2a14318862f107a)))) (q (q (q (w 0x22042f1824f0b42 0x133425f809f0b7a 0x94c4488b87112e 0x20f433286770976) (w 0x22042f1824f0c5e 0x228a129c09f0b7a 0x180421482530a6e 0x18bc44d83b9075e)) (q (w 0x27e2f1824f013e 0x113415d83830431 0x93e2778945089e 0x3022129c2390c01) (w 0x148a04fcc05013e 0xd2e2778945162a 0xfcc1fa88cb0581 0x85c0e988268853))) (q (q (w 0xaa440682870b42 0x18061548a188a6f 0x2cc43958bad13d1 0x38455388d111b6) (w 0x1e2c1f3804f16ae 0x7ec0fe81f710ca 0x123c22b470993a6 0x2c561f983f51197)) (q (w 0x193420d8b930d9d 0x251427782bb089e 0x5b44488b15112a 0x1f5438487b70356) (w 0x274c17082e3101a 0x226c44088e7104e 0x7f444f85b70b7a 0x21943c7878b03ee)))))) (q (q (q (q (q (w 0x12b445186650cae 0xedc1d785a10c02 0x214c41e85150772 0x2d9c36880ee8e13) (w 0xb0c023804d018e 0xf9c4e98b6d05c6 0x5b2473c6650f16 0x2c5640687d50356)) (q (w 0x220417082e311ce 0xebc2db85bd1136 0x214c3c783b70772 0x239e08585a10cae) (w 0x193c224c4490b19 0x22042e1889b0a92 0xb0c473889f17b6 0x195c4a282f5104e))) (q (q (w 0x12b445186650b42 0x2c52473c8530c02 0x123c44882e305c2 0xebc16180f308b2) (w 0xfcc1db83b907ea 0x209c32b88530f1e 0x20f430088e7112a 0x261455843f390a6)) (q (w 0xf9c00d8a7f03aa 0x170c44043f58f16 0x734383889b009e 0x1e2c1f388d90392) (w 0x3d407b85a110ca 0x261415b88268c03 0xbd407b83f50c02 0x214c25688a30586)))) (q (q (q (w 0x17b436443f58b42 0x227c44d82930c03 0x1b0c2de85c30e02 0x85c02780491102) (w 0xf9c17a83f50432 0x23c416180f70f16 0x195c25688a30a2a 0x1edc41e85a110a6)) (q (w 0x195c44a842907e6 0x1edc16180f9107a 0x20f432b870907e6 0x227c0fe853687cf) (w 0x228a1f9c83d0b6e 0x226c2f68b65055a 0xaa4406869f07e6 0xf9c44b869f0c7a))) (q (q (w 0x214c04f83f107ee 0xf9e0f48bc8855b 0x203417187d50e8a 0xee41d7882705c2) (w 0x1fcc15787f3076e 0xab604f8853055a 0xab21d7c1fd0579 0x1af435942ad980e)) (q (w 0xaa460443b780a6 0x27c1f883f70c76 0x71204fca19055a 0x2ebc4dc42ad8a9a) (w 0xfc609d8a628773 0x4ee09f813b0a45 0x54a09fc0290881 0xdbc22643f380f2))))) (q (q (q (q (w 0xfde053839087eb 0x792111c06b0445 0x5b2005c00b0de6 0x6ac47d44298542) (w 0x148c1e38526895b 0x137c5d287ec878f 0xb843e5880309ae 0x30c114453785c6)) (q (w 0xb643e546f3817a 0xd8c2bd470785c6 0x2532384c5ff03de 0x1f45fb474585b2) (w 0x1e3e17088188f17 0x23323dbc5fb12b5 0x27c05047f3813e 0x1e6604f87988143))) (q (q (w 0x25d2406c09f1261 0x27c2734827813e 0x20f604f8a2089cf 0x2322212c09f0849) (w 0x27c4a04853813e 0x220604f895090cb 0x21b205fc09f017d 0x27c14b486d813e)) (q (w 0x224604f89cc852f 0xa72007c09f001d 0x27c5a1429d813e 0x225e04f8986912b) (w 0x24b2410c09f1041 0x27c5bd489b813e 0x1d7604f875c913f 0x13ea04fc09f0535)))) (q (q (q (w 0x1f8a14dc5290956 0x1172451ca2b1292 0x197c3ef48c99656 0x184c2cb48cd8fb2) (w 0x23c61a08b0091cf 0x1172496c1610231 0x2fba498c03b007e 0x184c59e49418cae)) (q (w 0x184c2de85949293 0x17fc2bd494d86ee 0x3c3b7495186be 0xd7c1e0833c92eb) (w 0x1004290498786ca 0x195c5dd8940939b 0xb8c3ef494192ba 0x7c600781f092bb))) (q (q (w 0x28662da85b11111 0x1e0a510c00f0021 0x12442a24a2b801e 0x2ac630988b894c7) (w 0x288258ac9870aed 0xe4c2204b2b8262 0x2eec3e44b31887a 0x2d0e16c8854967b)) (q (w 0x167a5b2c2d910ad 0x7444684b678c32 0x2a962408aa496f7 0x122c0d984db0425) (w 0x2e1e28386928427 0x2825d6c5cf1581 0x30c31c406380c6 0x6a40b94bb18c6e))))))) (q (q (q (q (q (q (w 0xeec5d141738556 0x2f2600787668777 0x2825fbc1a90141 0x48c093810300c2) (w 0x2cce2df8b329803 0x30160da81a30141 0x301e1b281ef0af1 0xd9c03e83d902a9)) (q (w 0x302628680a087b3 0x10fa605c40d14a1 0x1341c74c0d86ca 0x18ec1fc8388981f) (w 0x6a40904c118682 0x3c3d84c1380ae 0x30266048692982b 0xe361c6868700a1))) (q (q (w 0xe6a60bc1d10e7d 0x96260cc0230056 0x1d643404c1b850e 0xb643c94c1d978e) (w 0x30860c28522983f 0x308e1a384e31359 0x26f42a5854d1401 0x1ffa4dec5691846)) (q (w 0x26f2500c2d905ba 0x1e1a4dec34703b6 0x7343564c2580f2 0x26c461180d701ce) (w 0xb7c3e349b18992 0xdcc1e28ae4984f 0x2924290866b0cda 0x2b9627789451452)))) (q (q (q (w 0x30a619b8a2910dd 0x2c0a4f5c3eb13d5 0xb644164c2b89de 0x33e09580ce985b) (w 0x1a0a617c18b1715 0xe40314c318cca 0x149c1478a1e80c7 0x3fa619c317078e)) (q (w 0x2bfc2b08a670db6 0x1d6207fc185032a 0xf1c619828b06de 0x3fc533c3eb062e) (w 0x190c335866d0c12 0xcdc20984ef128a 0xdc22940ff87d6 0xdbc3e84c358066))) (q (q (w 0x52a61cc7df186f 0x160c3274c3b833a 0x13bc2264c3d95ae 0x30fe19b833910de) (w 0x148a620cb390439 0x31164fd8c438622 0x574623c0af14ed 0x31265e385230a42)) (q (w 0x312e2fd84e704c5 0x3122626c60513ed 0x26521f8c52307e2 0x313e34182f10c0a) (w 0x20aa5fbc19d17ed 0x123c4154c5185b2 0x2d0e5a1882898a7 0x114620d80c708a1))))) (q (q (q (q (w 0x14a253ac4ed14e9 0x315e31d8c5587f2 0x20ba62cc0b10a4d 0x170c4ad4c5b972a) (w 0xd642e1839698bb 0x2ece2a48bb298bf 0x1f1a61dc12f1875 0x14e45244c618e0e)) (q (w 0x2ce410d45398826 0xd642e3839c98c7 0xb2633c06718cb 0x10fa016c35d03de) (w 0x231a5bccb790056 0x3fc41f4c6985de 0x28a432588c7089e 0x3fe2778c35128a))) (q (q (w 0xafc61585870c85 0x1f9c3fa82ef18d7 0x19ec2c547e789de 0xd1c404467b8c9e) (w 0x545484c6d902a 0x7ec35986bd00a6 0x85c10e8185032a 0x15a20c2c5b1062e)) (q (w 0xfbc4ab4c6f869e 0x190c3358a9b12af 0x13143a04c7195b2 0x19ac3368ae50e4a) (w 0x30ac4a283eb06e6 0x3b2572c4431852 0x26e400d84170da6 0x27dc1c44c73885a)))) (q (q (q (w 0xafc0fd860a98eb 0x13bc4a286430cd6 0x31660568c5898ef 0x2b4e2cd8ad30b29) (w 0xd9a63cc2d91035 0x231c5f64c7b83de 0x3b263fcc7918fb 0x77420b86af0daa)) (q (w 0x308c4d6842d039a 0x31ec2b846d5868e 0x1cb42db89bf0786 0x178c27685cf105e) (w 0x1c144fd86830daa 0x208c11c8665098e 0x1ddc40f88251402 0x4dc231810b05b2))) (q (q (w 0x26ec1c44c7b98fe 0x1cb41fd83430b6e 0x1a0c27686030b9e 0x8e4332870513f6) (w 0x207c4128a011046 0x16d447c49bb8aaa 0x314247ccb4318f6 0x118c1bf857d15ca)) (q (w 0x6546384c7b892a 0xafc1768c3303f6 0x13bc56c866b0cda 0x20fc435888f114a) (w 0x23e41bf849518f6 0x23e62318c7f0afa 0x14a41b689e914ed 0x173c30189f70b3e)))))) (q (q (q (q (w 0x1c144fd8683158e 0x213c2da8665098e 0x1dfc4258851026e 0x231c42e82c110aa) (w 0x118c15f81fb03ea 0x1c9c3ad8c7698f7 0x125442b8c2b06e6 0x21544638c7b06fe)) (q (w 0x118c08588f9106a 0x1b5626386d491f3 0x31e256dc4ef15b5 0x31ee47c8c7785de) (w 0x5540a98231112d 0x7bc03c826104c6 0x1d142f18781148a 0x225e33281070e0a))) (q (q (w 0x213c2da89bd10b6 0x21543bf884b10a2 0x311c29049bd88c6 0x13bc2638c478a46) (w 0x42c4de849510ae 0x21543bf8851026e 0x20d417a82f708c6 0x23e663d88f9103a)) (q (w 0x23e44decbfb0fd1 0x31ee616885891f3 0xa41b448f991f2 0x32065f7881a98ff) (w 0x299a641c48f18a1 0x32160fd8c71032a 0x320e6408adb1905 0x19ac3368c85057d)))) (w 0xc858c86 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,1338767792904755849467804898082820),(7,128657491853445),(8,15033466976),(22,8449514104402369118341),(34,3246955748884884955141),(40,9740061028098951421956),(41,9740205143287027277828),(42,9740205152083120300036),(49,905319193217540233),(52,756688309946753156),(53,900803498022609028),(72,14942214005766452543494),(79,9445602261633785372806),(80,95668115996806),(91,9445777926758532939921),(95,105015240040582),(103,698225386013296955671363878931),(106,414379549934166035),(127,288580551036968280755112057862262503055384),(128,10256777031044749778962),(130,10604445847),(131,121501739647029),(132,14362591383),(157,436900846807261205),(159,120960574398597),(174,572024230804463647),(181,972878685253345416),(182,53199119357142800555049013),(184,14362566807),(185,905318643394617489),(194,75586034004680468006624550559210089085457916697444358),(195,3246811620502199762961),(199,292768063391211537),(205,1947304459941199242945950717706246),(248,8634058123376567058597),(258,10847144907794660253730),(260,11678318759),(261,15436415143),(262,15436439719),(264,292180447668707782753452736532),(265,9408852905719825440925),(271,65288230010875998232297527),(273,4056937535863762914958918949142660),(295,11602029752401711399493175997849121716397247111204),(297,1067481769849749549),(315,4353927054535982620710),(319,70124745022643749386526856),(328,193133457167108237248782532614),(331,7121240444705097097350),(333,7099155351487940967603626408411166),(334,97318121750662),(342,454886654659035171),(344,55528894136325),(374,47833118335007),(376,572024229798092847),(377,21103644591356310488466182758950109190),(380,193137991266166129909121024006),(398,77682191642742458437296268),(409,39896249300876425257156612),(414,13221544068),(415,15436792007),(420,3394597273063909392389),(421,3914960668636651497293875316981847),(424,11953868503918762827780),(425,11953940561512800755716),(426,11953940565911115702276),(435,954875284611965060),(436,1026932878649892996),(437,1026937276964839561),(440,179226167279687),(441,179227241021511),(442,179227241136199),(444,14362935495),(445,15436677319),(446,1144037465621446814),(454,5354813653491273922465216791248900),(466,8117432178679152353344),(470,14942340130748496445506),(471,463904850170945558),(472,13758414980),(475,1582206226354241226135316910358532),(476,17614096554156082120614530692296097798),(477,8191340752163929563270),(478,1058471818124632198),(480,128657491853447),(483,436900846807654432),(491,1153052362061488304),(492,64080448024509075166568580),(493,15906545869),(499,8707655931444424056965),(504,11602029752400548264159539208161778561021544431622),(505,990887036314665093),(506,35667112131297494145056841),(507,31435318297265438351171601),(512,1513254010118275088),(520,1008921229187940496),(527,14647120165776485146642),(529,1044961020786090148),(530,1148524018590261382),(531,10403119255),(532,477897147441575265350059556917),(548,292185285143130405016711774231),(552,4353827965996116385811),(559,8523395679932774949014),(565,391859901389021204),(598,7121298991500185804953),(599,1270067323734286354),(608,4685909893919765954589),(625,257522056942901639629253148693),(626,46732801245209),(627,97318390186118),(636,12913153249393756520478),(637,12913288357382577635358),(647,1144037465621479582),(648,1144036915530088606),(649,123159665344601),(667,8523391174682335510581),(668,35666890770370808653717577),(681,14647192232167689969698),(686,1157531217576067100),(688,14794640053176776130566),(698,8707903660212067082409),(718,8781690628810659405990),(722,486445391383535689),(745,35666780062882019517325337),(760,423386199433338905),(768,56631627194404),(773,1648378493627318318),(782,1153061707843117231),(783,1144045712696983726),(801,69826371108926),(803,139653010940059),(829,314472437127551913359810486310),(835,3837319124235667931153),(836,51682885672982),(849,14351864145614343290884),(850,14352044320389790793794),(851,16040427691),(852,15436464295),(853,486442091976237076),(854,14647012050793696116740),(855,14794586003383372529668),(856,14794766178158820032578),(857,14610172612439680614406),(858,1076457628526428294),(859,15089787958356128956422),(862,3252489),(863,3350793),(864,3219725),(865,14351918195407746891782),(866,1031425481348817032),(867,14757800630218742456338),(868,59380540940324),(869,15052948535398095282194),(870,3763523139640452431888),(871,1703885825068828578298268649308164),(872,3219733),(873,3252501),(874,1159776240518502973908194869402126364121956358),(876,3252503),(878,3350807),(879,3219739),(882,572010485097603098),(884,3318049),(885,3350817),(887,3252517),(888,3285285),(889,8560230603689764896913),(890,3350821),(892,3252519),(894,3219755),(898,67077457846357),(899,12886179893),(900,1044961021390069893),(901,3219773),(905,3350845),(909,2576128491667288936085706539925510),(911,8560248627436069265541),(912,3285317),(915,3252551),(916,3285319),(918,269902968788186869195566759980),(919,122604070289470),(920,9445602264932320272537),(921,65965048824849939653355528919397318662),(922,3187039),(923,382835107532316680),(927,14499438098204019703812),(928,14499618272979467206722),(929,1081423),(930,12886310965),(931,14462679751585358856222),(934,13422854216),(935,9445881507354093740233),(936,11543805996),(937,8523710556),(938,193140408490553001469529890820),(939,486445391383207977),(940,33551602663466231138893870),(942,7563944286425543966854),(943,11275370536),(946,17046732926),(947,15301902436),(948,10470064156),(951,15436120166),(961,14362378326),(963,14228160596),(965,7563957798874498990237),(967,139649520484405),(969,1081396),(972,631419546219453162339865665670),(984,10201628696),(987,1044961021927170221),(999,1081398),(1002,1053962173263609884),(1011,35227949647586121203213508353049763880),(1014,1053962173263904832),(1017,1013405584475791494),(1027,8043699256026075586624),(1030,106115691053190),(1040,8043573144790947397772),(1043,106114751643782),(1051,108312365498509),(1054,9371815289185559822430),(1056,584377824689584564925824147476),(1057,9445602257235671777432),(1060,140203706007647),(1062,69826236915797),(1065,9408852909017017884806),(1073,120960574341252),(1074,1148524020670529670),(1075,8412471988114417819676),(1076,7859141725703239835784),(1078,7121226932256075022470),(1080,1416263397510015110796392331549878649561858052),(1081,62870636635070970534658181),(1083,959379432384340138),(1085,109961364119641),(1086,117661167190105),(1088,140200551514246),(1091,8302034753246343725209),(1096,869292046472691846),(1098,869290396399935622),(1099,567034572224895317733678776373),(1101,869292046204256390),(1103,8634103165972662255773),(1105,1026915284315185189),(1110,50583374045204),(1119,1031445275444158665),(1120,3579051196402905620505),(1121,117657945514073),(1122,3579060208551909056537),(1123,56629010030633),(1124,118761685827736),(1125,999917329072046233),(1126,1035945572509343772),(1127,140754603040958),(1128,15089733908562725355524),(1129,117657945800793),(1130,2150158270771006118228631549427716),(1131,83021047250999),(1132,1582191373794443236556237485244420),(1133,1582191373794258791636246970105860),(1134,468429893160771625),(1135,633895425966095133300089233584),(1136,70126146885079021728210964),(1137,3984965149813551734820),(1138,1153027620231028896),(1139,140203303690406),(1140,436900846807285789),(1141,8707655931444088512657),(1142,14832058476),(1143,56628540129302),(1144,118761550749765),(1145,617041529609068566),(1146,1013416031782543520),(1147,126457260343401),(1148,4543797081275176775994200564949110),(1149,7121298991500185829529),(1150,995408229403304106),(1151,35667370430758769427669033),(1152,1004372544080232558),(1153,4685909894469522219040),(1154,6494033130150792765585),(1155,463901001410486308),(1156,14497259589),(1157,2150158270771006118235229424582662),(1158,122610177507483),(1159,9445804950007913652393),(1160,128106594336820),(1161,9445804952208547520681),(1162,436895897662758932),(1163,8412440461270913384512),(1164,954858789118541908),(1165,56631627382820),(1166,8560302678878136615048),(1167,833258850064269364),(1168,69218419556783805007446152),(1169,97318120980524),(1170,8707908161613006905520),(1171,3726571092053426774024),(1172,32644834507276465109377092),(1173,8302007716801951219848),(1174,3246910701343672049672),(1175,468418894219214865),(1176,14497276039),(1177,4161200166),(1178,8560262138230790471812),(1179,70124486700666123354374188),(1180,1044961021927170212),(1181,1040450275608436886),(1182,572022031244599351),(1183,3837170490052855488520),(1184,974901),(1185,1582191373794258791633498526580740),(1186,572024229395619902),(1187,8302007697010741919880),(1188,140203236532439),(1189,1153061707440644286),(1190,140203236450505),(1191,87971601817740),(1192,8560320691627646886052),(1193,8191210140627843129494),(1194,1004356049392304160),(1195,33551602663442038795665414),(1196,3837386668332527419400),(1197,1062977070777934025),(1198,126454307012661),(1199,792728653582663789),(1200,1013420426136879128),(1201,725165861937872960),(1202,9445881511201578803369),(1203,128657491853364),(1204,499958389490360388),(1205,414379549934125075),(1206,1053962173263740972),(1207,382836206641291283),(1208,972886381230612566),(1209,3837107435809445978117),(1210,1053968771273293926),(1211,531454995149824019),(1212,129208187396292),(1213,1044961020786016365),(1214,1153027619291398207),(1215,14697939076),(1216,117657945448533),(1217,1040457422299799716),(1218,3579064689608527872017),(1219,1053968221517553861),(1220,311984466314865308045613858822),(1221,9445602264932320223377),(1222,3800358072196287201288),(1223,3800484172986323378212),(1224,7919296519),(1225,1040457422434017446),(1226,2576128492272046993798200480104454),(1227,1044961021121560709),(1228,328785314464317460),(1229,8707786537483153735837),(1230,6161744002556537618502),(1231,9445795929614049476777),(1232,869299194036486193),(1233,1062976521021759652),(1234,3246955742287815188500),(1235,3136275277845557878804),(1236,3578997135614385790996),(1237,3726656682439263985684),(1238,3726679202636424093716),(1239,31435797948646748888268820),(1240,540385680683159040822131009498866275033094),(1241,29319956425911907836411924),(1242,436896998315434009),(1243,414379550068875332),(1244,14610298737421724516418),(1245,2576047802311662605307753418094750096748429364),(1246,12886278184),(1247,129757876101284),(1248,414379000178352148),(1249,4353927054535982620742),(1250,14462598659850004201478),(1251,1153051260939010159),(1252,3579082729849251667993),(1253,71939609518613187676946601),(1254,831925026319303464896424378384),(1255,47832917008406),(1256,47832917008409),(1257,55528894308372),(1258,463926291654434857),(1259,553993337607725076),(1260,1071984270166909129),(1261,436897548071485460),(1262,3726638666391285735444),(1263,454911396825079828),(1264,35667149065325183895003177),(1265,17046683713),(1266,1153049061915754607),(1267,139650862661685),(1268,31435650374687562276347921),(1269,30830265051100522454581254),(1270,15053020595190753755202),(1271,1148524020603682976),(1272,140203303690438),(1273,70125113957525223174881433),(1274,3252549),(1275,2576128492272047016320048250077190),(1276,990887036314656913),(1277,69826907979838),(1278,4353868500592994476102),(1279,463926292661215268),(1280,1409089),(1281,65289926931165901346029591),(1282,9445602257235738886297),(1283,9445602264933326987424),(1284,122060287959063),(1285,15369609417),(1286,436896998315237401),(1287,531472588476825625),(1288,128657491853366),(1289,4353827965997123420182),(1290,553993337607725124),(1291,9445881489759491457184),(1292,125357748199465),(1293,118761685827679),(1294,3837377677628765667349),(1295,262470492148165809933201719312),(1296,1053965472738410592),(1297,995415928669397190),(1298,109962438172777),(1299,130857454854279),(1300,4685909892270431715390),(1301,1053962173935091798),(1302,531454995149791251),(1303,105010273116201),(1304,1076482915011870838),(1305,486445391383273513),(1306,8560284664479895593158),(1307,69823915299586370685550654),(1308,1076465322825826422),(1309,48380189507591),(1310,954846687443263509),(1311,1053962173800874068),(1312,436899197540278292),(1313,941305654743334944),(1314,12885983296),(1315,123155503587413),(1316,50583374045252),(1317,7416460407477615337608),(1318,1153027620231053345),(1319,860257356004376686),(1320,9445881510651823202480),(1321,1153061705292841120),(1322,1630340),(1323,1053962173263708200),(1324,1153052360249286801),(1325,8188248131),(1326,69827176611919),(1327,866587045224714681586307809300),(1328,972865490710093833),(1329,77379554490086765215948960),(1330,7121298993149386162328),(1331,10140349680523839737973929577654507862107072307232),(1332,4021804587618616844308),(1333,53332220174368),(1334,396363501889232916),(1335,48380659310599),(1336,4353900032386247475235),(1337,1044961020786090153),(1338,4685909893919766388768),(1339,1582186419313723367543556622385158),(1340,3837251552646923583513),(1341,3615809559519073435683),(1342,127006881923183),(1343,468400752277372933),(1344,3579082729849251667985),(1345,3246910701343672049684),(1346,486445941138989091),(1347,118479416146543790589607942),(1348,35808206343969747867618013822442468038230304407556),(1349,974900),(1350,129758144053359),(1351,3579060193705750372372),(1352,31435797948646747076198405),(1353,807172572763133262769930436646),(1354,2393517471826589296975702453780484),(1355,3837170491702391414819),(1356,1062976521022021796),(1357,966663),(1358,50583441154115),(1359,31433584114150981452881941),(1360,53332488683599),(1361,31435318297265438485454873),(1362,116561655046169),(1363,3579064697305511960584),(1364,4686022498755132506159),(1365,414381199403425860),(1366,3246847647099859902472),(1367,14905257468874591666192),(1368,1148549311920652388),(1369,990887036516016261),(1370,2109588495269298967992738181750792),(1371,58337054090504974547550261),(1372,386269332112014665571836854288),(1373,2048768509300306193827614299308036),(1374,4353900032387120152614),(1375,486447590608248900),(1376,33551602663466231138893873),(1377,499956736397221924),(1378,549504032302604307),(1379,436899747295649815),(1380,481942341511651369),(1381,396363501016350739),(1382,8707732492637753811089),(1383,77379960363496781145694330),(1384,549504033175199826),(1385,127558852591784),(1386,1153027619828375712),(1387,572024230268117079),(1388,572024229194113079),(1389,572010484829003831),(1390,3837386668332997222408),(1391,262469585527588075253608267780),(1392,3246811622151735681029),(1393,8560302678878136598664),(1394,2576158204344220958474122383917118),(1395,38387305919409498479984711),(1396,69823350890518),(1397,128654404575399),(1398,212947450041573385342862540804),(1399,19607857388478132486783196225186349060),(1400,35667370430758769427931209),(1401,71335183677954199131848869),(1402,7342335617775384059926),(1403,118761551634565),(1404,572022031244836955),(1405,33249297426088779860983830),(1406,999917878962077719),(1407,2576170576490284032236265043787782),(1408,118761551593565),(1409,4353854988144777797702),(1410,7248568412),(1411,436900846807261209),(1412,1040457422434017448),(1413,53332153114644),(1414,14765695045),(1415,3984965149812410720297),(1416,486445941139406916),(1417,14497259613),(1418,8634121187518332969124),(1419,119687567288492211101597762),(1420,8560329690575329017911),(1421,69823350890534),(1422,17614096561584326929975633642000613382),(1423,118780098020886115820675078),(1424,132043018380990154376873807476548587151364),(1425,148379895306585960579731324446134734209028),(1426,436900846605959193),(1427,436900846606229529),(1428,463918594066292761),(1429,8634085144973324542048),(1430,14294949957),(1431,35667112131297494144983062),(1432,120960574890183),(1433,9445804952208480247977),(1434,414379000178384921),(1435,292185285143112391168226803750),(1436,436900846807162889),(1437,140754603008159),(1438,12952453148),(1439,127008962355369),(1440,207996898847158477818741964804),(1441,14228652116),(1442,129208120172745),(1443,982954919004746136508650536964),(1444,980477830959744093445263982598),(1445,2150185509078721673959301611405318),(1446,4685909893919766347805),(1447,436897547735506965),(1448,4460688068079215394915491723459996049100783634),(1449,32644834507274265884655636),(1450,29139474259987),(1451,454892702174224403),(1452,486439343197167636),(1453,8265105231901643972648),(1454,990909029500354713),(1455,1071983719471456422),(1456,70125113957525223174865049),(1457,1144045712898310318),(1458,117660629778485),(1459,1148547113099509926),(1460,17114341551),(1461,1747441190741540880),(1462,3837377660033761067016),(1463,70126146975193350909526149),(1464,70124486732196270763475077),(1465,8560118007651766509701),(1466,8560118009301034123397),(1467,436897547735506969),(1468,1026939476592099493),(1469,1012665479947595263106229518340),(1470,720662262378012805),(1471,69826908110942),(1472,105563317248024),(1473,12886147096),(1474,3837359656632313913361),(1475,1153061707037991102),(1476,31435650374687562141933576),(1477,3579091737048036671505),(1478,3726679198787327729689),(1479,1062975419631304873),(1480,1049460773398061206),(1481,3837377684774920298501),(1482,125908578640073),(1483,972878684849709079),(1484,8560302670631463493768),(1485,1144042962843959422),(1486,1144009423645155454),(1487,9371936876480968237182),(1488,7121204408760111644817),(1489,122060556427421),(1490,15772475565),(1491,120960977182860),(1492,531481384569872406),(1493,56628540153878),(1494,33551713343930673396203569),(1495,119988322805682997972582406),(1496,1153052362330144913),(1497,56631627194409),(1498,14832099436),(1499,990898031430869125),(1500,442413),(1501,12953296950),(1502,792729753295814796),(1503,106114617524378),(1504,129208187396260),(1505,743181909983707269),(1506,3579064689608527888401),(1507,572024230804963375),(1508,1053967671761666148),(1509,1842007435456643100),(1510,1148547112495489214),(1511,120957017776285),(1512,436897548071370772),(1513,3984965149813551734804),(1514,125908847075461),(1515,8117526754271125676166),(1516,31435797948646747076239365),(1517,4685936913317500477481),(1518,10201079832),(1519,684600474036846640),(1520,123158187999285),(1521,69825498636350),(1522,125357211287605),(1523,53199119402182096639008866),(1524,17047224446),(1525,126456722931765),(1526,15436611686),(1527,12885344309),(1528,959379431310467212),(1529,274854729019128883985483579438),(1530,54429986775078),(1531,783714856385847430),(1532,995412078766850101),(1533,11274821672),(1534,990898031430869132),(1535,8412670144302153113621),(1536,534855083523274103454310801542),(1537,14295793757),(1538,869290396399902854),(1539,1062975420436422789),(1540,77380661263192244219936902),(1541,9445881510651353235601),(1542,125908578640005),(1543,31435318297265438485454865),(1544,4827797863492606607893446817030214),(1545,7969700589106730508421),(1546,1053962173263577112),(1547,973051398690463094309457543172),(1548,8560226109437932511365),(1549,779216205030457393),(1550,2576168112700570624422408457125954),(1551,1081409),(1552,3579091739248066830367),(1553,257522057127387096415266742308),(1554,954858239295594580),(1555,10469515316),(1556,7895778474032584220734),(1557,38387748641263419956830278),(1558,15033172033),(1559,3579091737048036646929),(1560,69826908110910),(1561,1182071540700742935863330639093768475816304672),(1562,531476438982516743),(1563,7379400247656378327068),(1564,8486403079599613861916),(1565,87421711753356),(1566,314473646569880361503432523847),(1567,7895778485578060464195),(1568,257520848090868980952139595793),(1569,3579091739248066830399),(1570,38387748641266718827282497),(1571,132045178660474181144578746256794866352134),(1572,1416263397509832551777287500964775763147685894),(1573,8449387998665067561094),(1574,21103746035596512866925192324785225734),(1575,1416263397509954253663455898288411655410941958),(1576,14362001473),(1577,977398227396116532),(1578,941305654609117216),(1579,589330793883280211041428635680),(1580,436900846807425041),(1581,972894630990086196),(1582,129757741752521),(1583,8449581680390435315910),(1584,12886179868),(1585,257520848090868980952139612177),(1586,69218973125754597615673480),(1587,69218973125754597615673497),(1588,572013781887410217),(1589,21103888012463738391756204703373312055),(1590,8412616112100734443564),(1591,3837377684775725465605),(1592,21103888009986950548792465721424855056),(1593,79327021499290743320193937488468786212815677608362005),(1594,1416241617112200621566693666721034888383152134),(1595,8523358271),(1596,532534),(1597,15033958496),(1598,1035933471572680745),(1599,1026932878649893005),(1600,1572918),(1601,65592084891844282615078977),(1602,778599785066696136353929747922840903179439699613167460382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473909,get4 s2473909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042641cc8311f1 0x16dc31b857107a6 0x93a1e9c6030bf6 0x19d42b685670c9a) (w 0x27e41e9885b03b6 0x2dfc5ed885d0e8a 0x1dfc3328c490976 0x42c42884ef026e)) (q (w 0x1a8440e884f0b6a 0x320c41a87e910ae 0x23e424d848f08c6 0xd415e424f98f6) (w 0x285434143d38066 0x19ac3368c3291f3 0x309a619c2ef15b2 0x321e1278c838e0e))) (q (q (w 0xae42178417175d 0xb8c40e4c8981d2 0x321c646c7cb1917 0x299c321424f849e) (w 0x19ac3368c29089a 0x13bc1778ad90c96 0x31c61388c7094cf 0x30ca016c05d0059)) (q (w 0xa3c18a88db09e6 0x274c0c280d901d6 0x208c44482bf03b6 0xbbc1e9886110fe) (w 0x1b3c0098786830b 0xafc4e981f7018e 0x21ac41488a915d2 0xc5617783d30216)))) (q (q (q (w 0x3cc3b7805d0249 0xbbc63e405d95d2 0x208c2da89ba824b 0x496177812505b2) (w 0x20c2430c2d91051 0x218409282d91612 0x16e458c412598d2 0x120c455888306ee)) (q (w 0x31a4177812508f2 0x207c36a882e824b 0x11e450c818505b2 0x117a0c2c2ef07a6) (w 0x17416080f30e5e 0x31a4177824f030a 0xb2409283150216 0x1d6202ecbfb18f2))) (q (q (w 0x9c415f4125898a 0x251407f8c84830b 0x229427782ed1452 0x299a07fc2ef1852) (w 0x31442778689172e 0x93c085851301fe 0x3fe02e8c790592 0x14e432182710249)) (q (w 0x2b64335866d057e 0x2d6c27787e715ca 0x3fc3f587f50fee 0x17663c82ef00ba) (w 0xb0207fc8d708bd 0x77463741259412 0x17616f805c862b 0xafa148c0b10521))))) (q (q (q (q (w 0x49442b445f84ce 0x27ec289c4e909de 0x225c40e4539906a 0x1b5602e87cb10aa) (w 0x10b4327834d1575 0x274c06c80eb143a 0x7f413b47e783b6 0x19f43f3881c84ef)) (q (w 0x16c42638c4709da 0xbdc17a86d510b6 0x2144127810b0a72 0x11e441a877f1096) (w 0x14e602e88550fd2 0x60421681fb1639 0x19ac33682bf0316 0x1a1429185210c96))) (q (q (w 0x212c42885130992 0x215423c88350efe 0x173c20a872c8303 0xb945bf83f10792) (w 0x14842aa86650e0a 0x1dfc42584c910a2 0x10021f8c85508f2 0x182a289ca49069a)) (q (w 0x19943828b7f0bca 0x26c4289837113c2 0x1cac1f8885b0b62 0x1adc35987610e72) (w 0x14840c580910d86 0x212c428810b0a46 0x215426484790efe 0x20d40c082f505ee)))) (q (q (q (w 0x14a4052814087e3 0x1acc20b818b025a 0x3a4644842f0dc2 0xdb457e40a58992) (w 0x7f42d5858f11de 0x13b4052881c825b 0x60417b82f507e2 0x1fa442a84790a72)) (q (w 0x2144425877f106a 0x25aa02ec24f00ba 0x105c08040a581b2 0x13a409241818826) (w 0xfc640d82ef13f6 0x1ada289c2d9049e 0x182c3ac876307fa 0x149c138858707fb))) (q (q (w 0xafc176844d0c86 0x2b64325866b0cda 0x14e623784ef05de 0x19f640d8adb1055) (w 0x296a289c2d90a26 0xac13046d58cca 0x201c52285e300f2 0x137c26b87450cee)) (q (w 0x1b8621e843f0976 0x174127881d0cca 0x1064258405d8a26 0x144c02e8c8c849f) (w 0x144e50182c080bb 0x11b42d6836f166d 0x17602e8c7a8fcf 0x89a3f5c2951779)))))) (q (q (q (q (q (w 0xfb4321489783d2 0x364565496b87de 0x9c400e88f89363 0x1b6c368856101da) (w 0x25ac06381010dae 0x1b6c138856081db 0x10bc32581810d06 0x2b92076c96b01da)) (q (w 0x23e617784ef18d6 0x14a24ddc0eb0561 0x27860ca83170162 0x190c0ca836f18e1) (w 0x14e447c82ed1856 0x11e44b583d309de 0x99c148419585de 0xbb62798c208523))) (q (q (w 0x3b615f80ed0581 0x6561778195057d 0x63418b82910a51 0x278417682bf01da) (w 0xcd4524418d85de 0xb6c0c64195832a 0x65417689e101da 0xbbc23c896b07a6)) (q (w 0x11e42d78c2281db 0x6562d189c2831b 0x83c08584c701d9 0x7a4491826281db) (w 0x178c522829180f2 0x1f2c382874505c2 0x3b216dc81d0cca 0xb6a076cc8105b2)))) (q (q (q (w 0x2d0c02e80ed1916 0x3b616c867c80bb 0xb641f842db891e 0x3b6076805d05b6) (w 0x2af216dc8d10d95 0xdbc229844d0576 0x16bc4b442ed8b52 0x14e61b28a4487e3)) (q (w 0xff448583f70a4d 0x14e442d85af07e2 0x1dfc42588510682 0x12fc17b82ed0882) (w 0x2dfc5e384bb0996 0x213c2778c4917c6 0x123c24d82e310ae 0x1dfc428810b08c6))) (q (q (w 0x1b843e542ed8cca 0xbb6176866505c6 0x20721fbc35b0679 0x3b441a805d05da) (w 0x2c6c2c2868280bb 0x31ea076c2ef0c9e 0x111c4fd405d80ba 0x199417780ed0582)) (q (w 0xbb6392837281db 0x284a29cc04d11b5 0x1745f442ed85da 0x121c52387b880bb) (w 0x13b462186848b0b 0x13b4342467d8cda 0x1aec02a46e18cda 0x4c460a48f98e7e))))) (q (q (q (q (w 0x280e021811a9387 0x462504c41f0c9d 0x1afc39e4a1d9672 0x29b41c3840100aa) (w 0x10d4294811b0156 0x180c31d4a2988f6 0x299e137858a948f 0x1adc4ca873d1399)) (q (w 0x17427287ae8e7b 0x290406a83b8939b 0x286a1dcc47b01ca 0x170c5bf84a706f6) (w 0x1cb42bd85cf0b6e 0xd042b183cd10b6 0x26d4520843510ae 0x212c42887050bc6))) (q (q (w 0x131c170866501ca 0x21643d7885508f6 0xb6442a89cd038e 0x6451449b580ba) (w 0x16a41ba49cd8236 0x2eb2536c38b0722 0x27843418bdf189e 0x206a55ec5290792)) (q (w 0x1ddc55e8acb85de 0x19f46228665103e 0x131c38287ab0326 0x11ee3d5847b0cca) (w 0x19da33ecc550c79 0x179433b4abd8bd6 0x13c2da821c95b7 0x1744da847a95cb)))) (q (q (q (w 0x2bf62fd864088f7 0x208258cc1ef1895 0x38c5014b1b8462 0xc34210847a9407) (w 0x31cc21a447b8cf2 0xd9e0148366963b 0xc3421089b51059 0xfd223dc47b0cf2)) (q (w 0x1622233c41308ce 0x24724dac3370676 0x178c364491d8b92 0x2160428198966f) (w 0x86a0ccc061024d 0x1e43c94b5b809e 0xcec2b24b9782aa 0x3c1994bad866a))) (q (q (w 0x30a609784e69843 0x8cc03c88210296 0x135426e89670f26 0xb7c3e381ad172e) (w 0x7243564c338ef2 0x3c3a64c4383aa 0x1d0437b8204988b 0x159455f854d17ea)) (q (w 0x2af62678abc8def 0x311e0aa80790ebd 0x822219c64d0865 0xf7463f427b84f6) (w 0x161628a85849893 0x2e82625c9410581 0x16dc3db4ba1836a 0x313e24d8af68f6f))))))) (q (q (q (q (q (q (w 0x119a4f5c03713d5 0x250416144678cbe 0x30ae32d8c2a98a3 0x2c6213bc5a704ed) (w 0xcec55d45a7801a 0x3b632d80ec9577 0x1f9a29bc2d90a6d 0xfbc1fe47e78cbe)) (q (w 0x3fe32e80fe87fb 0x1cf2289c9410a25 0x1194615473d9542 0x9de33082769633) (w 0x308a471c5af11c5 0x19840964c2388ee 0x12c620a84b0825b 0xb020afc15f0581))) (q (q (w 0x17ac2b2415982b2 0xdc01a858c9857 0x16a42d1888898ab 0x14e6023853898d7) (w 0x31be26a84dd001d 0x113a638c02b0679 0x19fc2c54c738832 0x7cc015844098fb)) (q (w 0xdc018838e98ff 0x32162fe86409903 0xaf2643c5f90ae1 0x31242204c8983ea) (w 0x17bc2f489ec991b 0x32462fc857a991f 0x24e2649c02902a9 0xe5c05e80690046)))) (q (q (q (w 0x149a64ac359073a 0x240a5b5c3c716d6 0x80446c447188e2 0x240e15f82c10406) (w 0x1ffc3e381ad172d 0x1d043a38c1c992f 0xb7c64b474794ba 0x20ba64bca010472)) (q (w 0x11ec3dc4c9985b2 0x194433c830d00ba 0x327600687b09937 0x2d4a64fc5c90c7d) (w 0x11f42d788e3056e 0x22c3ac4ca1868e 0x21418b408b8e8e 0x1ac456087590dce))) (q (q (w 0x2164b584f509ee 0x22a373c4c31555 0x22e3288683010a 0x22c54e86751759) (w 0x11f41a389690dce 0x19943418abd13f6 0x31bc0aa408b8ca2 0x6b45d2874d00f2)) (q (w 0x1d1e3e888091116 0x137404285cd12d9 0x3fc443881109aa 0x14543e28817035a) (w 0x83c619849d09d2 0x199434189fb157a 0xb7416c808b0e8e 0x145432885b118d2))))) (q (q (q (q (w 0x19d4524886e910f 0xcd443c8bad01fe 0x22c3a3849d110e 0x145416e89fb09d2) (w 0x31e432885b118d2 0x221e5ee8c9b05be 0x1b9c33a8a9d1639 0x11f41a385a513fe)) (q (w 0x89c15287fe8b4b 0x163448d81f5038e 0x24745cc836d0682 0x208c24e85c900ce) (w 0x152430285a50fca 0x194455e82d905ba 0x2e9451545a58cca 0x21426a84dd01fe))) (q (q (w 0x1f1c3ff8c971062 0x2e641a08969103e 0x1f9424e85c900ce 0x13a42d2808b0e8e) (w 0x25ac4fd8683157a 0xb7433286510a2a 0x2e944b3408585b2 0x325c41884d509ba)) (q (w 0xb6416e87c70ffe 0x326c16f80850b46 0x31e463b888717ba 0x3242042c8611932) (w 0x291c340408b86ae 0x1696579857281ff 0x52a1b3c3dd06cd 0x1e42d3812f0342)))) (q (q (q (w 0x11ec16c87c70f26 0xf7616f86511402 0xa6427387f3129d 0x11ec3c9807904c6) (w 0x2e8a14cc6510ef2 0x17f433b89670976 0x13a414c85e30bea 0x2b2c332865113f6)) (q (w 0x4c42738b1a8533 0x2e5c0a981a10fe6 0x263c40d47478ef2 0x2e944108831050e) (w 0x135426e89670466 0x71c0f980790e8e 0xb6441787c70532 0xf74328820f08f6))) (q (q (w 0xf9c3c942999402 0x2b6440d43dd854a 0x259c25d8ba309d2 0x178c2fa85fd0cee) (w 0x28043e3866507ba 0xb7c14c8bfb05b2 0x2f4c33a84348533 0x9821eec5af068e)) (q (w 0x2c8c2b2426180f2 0x11ee3738abb0ad2 0x1b9e32785590ced 0x199452e47478856) (w 0x247655d8568910f 0x17c2156c22f0559 0x130c258494f89d2 0x70c16144b18cd2)))))) (q (q (q (q (q (w 0x1e5448541c38c8a 0x12dc486479590de 0x243632a8b0290df 0x224a4b5c19314d5) (w 0x1e524ffc3eb1606 0x70c32747959126 0x1a2427486928387 0x1a644a5882b01f2)) (q (w 0x252e16c82e91036 0x98c5fd81c7120d 0x184c315883107ce 0x1e434986970c46) (w 0x20b459284e91402 0x1f1c40d87931296 0xc3c18882df05b2 0x56c541462385d2))) (q (q (w 0x241e1f689fe8c57 0xaae20382ab1909 0xa64186862317d1 0x252e20a842e8c47) (w 0x1a64204850114c5 0x1d3e34c874e93ff 0xdea285c50b0d25 0x267a523c4611722)) (q (w 0xdcc5094a5d881a 0x13fc26a8ba29427 0x2a0e582856694c7 0x24142ee840512cd) (w 0x1e415188eb10e6 0x235c0be440583d2 0x206c282812f0cae 0x1fcc20288810142)))) (q (q (q (w 0x1e4c03c81e90fd6 0x63c54a417d8ef2 0x5f45fd881b0cae 0x188c53187930026) (w 0x5f6500881f104a 0x129a202c9cd0869 0x4942308b75072a 0x7d4079828709d2)) (q (w 0xb045ef8b271056 0x206c32b89d1057e 0xc3408587930596 0x5f441686230842) (w 0x63c5018a94824b 0x207c412881b0cae 0x2fec31184810326 0xb640be882d024a))) (q (q (w 0x12f4215891c824b 0x494641417d898a 0x78c5a34125861a 0xa6409289e2831f) (w 0x137c26b8a20824b 0xa6661c845283c7 0x108a1cac987190d 0x10ae2e481eb06b2)) (q (w 0x2e9a262c5f70ae5 0x4c40a7462389ae 0xa6614c87d891af 0x1592475c5f90c81) (w 0x56c49649058796 0x24b60ed821c923b 0x19541b785a90b19 0x58e0b18c4a939b))))) (q (q (q (q (w 0x1d9a4f1c48f087d 0x308a501c76f0b46 0x26bc06c80eb02fa 0x5f61a384770b5e) (w 0xe141b981fd00a9 0x3c4161841b118a 0x3e408a8119002a 0x13ec32a82d905fa)) (q (w 0x1c9c29482df024a 0x1d2c35986d30d7a 0x29ac53785610e32 0x64c243852302ca) (w 0x3c4064864e85fb 0x3c608a8119002a 0x237223bc5c515f9 0x3f44f545b38b66))) (q (q (w 0x2efa369c44f089a 0x97a4d7c8950462 0x114a531c233052e 0x103431f4aab89de) (w 0x2b2e3338ada9583 0x2d6a148c2390521 0x38c1a44adb8b5a 0xd26424845281c7)) (q (w 0x24de0e381df126d 0x462547c0dd151d 0x2cba579c04b0322 0x17dc3f64afd89d2) (w 0x1d5c42d4b058bfe 0x1de258dc7e910ba 0x2c8e3c08b1d85b2 0x402593c13505a9)))) (q (q (q (w 0x2d1e16182bf02c2 0x106456f8b4b1855 0x6d41984adf8836 0xca40da880c96b7) (w 0x11c1c74b918662 0x242c4e283fb0e7e 0x13c39b4b9993d2 0x2f7e0f78a44974f)) (q (w 0x9845224be98e8a 0x136c42a4261900e 0x306c4964c23820e 0x4bc43480410046) (w 0x291403c82c90296 0x215426f84d7100e 0x16c410783a5020e 0x9842f18b0e8593))) (q (q (w 0x110463f834106c2 0x1a5a60dc555041e 0x131c29184e90c2e 0x4c460d885508f2) (w 0x8c416a8a45028a 0x258c5fb805d0612 0x1e04164817f035a 0x25042d882e11006)) (q (w 0x54c0988c1a8593 0x2154170880300f2 0x218c2d881db09ca 0x76c27288550f02) (w 0x2a0c05f895e9837 0x137c26b880705aa 0x306c25d8149028a 0x76c27288550f02)))))))) (q (q (q (q (q (q (q (w 0x257e2d882e11006 0x178c0a58c2904bd 0x201c5228a8300f2 0xe9425d84df09ae) (w 0x1ebc272885512be 0x1e0417088030592 0x1d12164c1db0b62 0x11a4486495f874a)) (q (w 0x1ebc4b1895e9837 0x97a4b1cc230a2a 0x1fcc273823117ae 0x17ec3c083a50342) (w 0x1d14164885b1846 0x108c3a247f390aa 0xd745224be997d2 0xb2442d85c317d2))) (q (q (w 0x269c0bf895e86bb 0x1fcc072835d109e 0x213a1aecc2312c6 0x1fce2318483172a) (w 0x137c26b8b0504c1 0x11041b2886292c7 0x216c5ef878112c6 0x9841b183e492c7)) (q (w 0x1e40a98131160a 0x5fc29483f9148a 0x41c2638bdf074a 0xb2442d896310aa) (w 0x9863a2835d10b2 0x98423c87f310a9 0xb2442d835d10b2 0x9cc07d8b9884c3)))) (q (q (q (w 0x15442a78bf50586 0x27344fe858f09e2 0x19540fe836f0fce 0x2cb43a942c98b6a) (w 0x2c410e435d8ada 0xe960c880490a52 0x1f9e120824515c9 0x1482130c2611039)) (q (w 0x3a236c46d07fe 0x5423f9c5f30bf2 0x2acc3b74151935e 0x1f7c0d984db12c7) (w 0xb841718beb102e 0x272626489c8934f 0x2aa2582c29f0651 0x1b0c35284fb05ea))) (q (q (w 0xf141a9871d0e6a 0xe1c05580f70032 0x29044eb85231392 0x37c08d8115122a) (w 0xe1e26484810cae 0x1d3a264c301104d 0x1d4a27dc9ff10a6 0x1d3e25d87358bc6)) (q (w 0x214e04b809d0379 0xfe431a8a4d0a4d 0x18e431e869509d2 0x245619688950c2e) (w 0x19da4e4c0230189 0x238a4ebc669097e 0xc345f649ff8bda 0x2aa61718830949b))))) (q (q (q (q (w 0x245634d82a91229 0x236a504c9411411 0x45c16180e101a6 0x2cb65538941178a) (w 0x97a5ccc48f0879 0x22544d782310286 0x98c0f7876e97bf 0x2fa642e85fb0552)) (q (w 0x205c5f480790edd 0x20c417182e10fbe 0x16c5b74be9949a 0x22e65f488b896df) (w 0x172431f8b6314b9 0x20c25b1c40d012e 0x135c5594be992ba 0x1c144ba88951156))) (q (q (w 0x178c2fe85f50fd6 0x1dbc14881e900f2 0xb8c17087df102e 0x22f433288310f42) (w 0x2fae526885d0d36 0x17f42fa84d712e9 0xa463b782911566 0x17f42fa813112e9)) (q (w 0x1e841488bdf135e 0x3022148c85d055e 0x22544ae4bed90ca 0x1e84526885d1062) (w 0x178c07286aa9813 0x205c1488bdf1156 0x293442e82af05c2 0x302442988310f42)))) (q (q (q (w 0x217416387c10a2a 0xb1c5c84853949a 0xa4417088169813 0x131c4d642919062) (w 0x1f7c14888ab01ca 0xabc60487c11552 0x293442e8beb1172 0x2032148c8310f42)) (q (w 0x214c196842516c6 0x121c148888b013e 0x2fac1578c090f82 0x25743d08a4d10ba) (w 0x2034472409f9062 0x20c20b9c1ab02e6 0x214e40b829185c2 0x21745f487a102e6))) (q (q (w 0x6bc4214173949a 0xb34195495d8566 0x5cc4ae880d112a 0x21745f487a1013e) (w 0x27c1664aa9949a 0x2aa414f832916c7 0x2fa40b9895d101a 0x293442e87a1013e)) (q (w 0xcac264833082e7 0x22544068b048993 0x2d8a4aec4c9035e 0x21745f4895d0356) (w 0x2572554c7a1149a 0x21743d08be916c6 0x123c22d4b05949a 0x27ec07988b109d2)))))) (q (q (q (q (q (w 0x5f44558c4b17c6 0x1e7c1748847160a 0x22e40ed8941113a 0x1ff40b9888b1062) (w 0x2aa421288bd013e 0x293442e87a117d2 0x5cc472885282e7 0x5ce5548a4d10ba)) (q (w 0x5b44558c4f0edd 0x1e8417187df0356 0x20c417088170552 0x292a423ca4d10ba) (w 0x8e56681f30046 0x203419388470599 0x15543d08bdf0046 0x1f7c17088170552))) (q (q (w 0x27c526885d05c6 0x53a011c8311172 0x25d425d8131135e 0x178c2fa85fd0cee) (w 0x22f433287a10046 0x1f7c17088170d36 0x293442e817305c6 0x123c45840239062)) (q (w 0x2d5c21d84ef0f82 0x152c5a584bb183a 0x275c33b8341068a 0x21e45878a850ace) (w 0x250434d88bd0cca 0x222c0be88ab0b62 0x1ff40ed889d0046 0x5cc41888b9013e)))) (q (q (q (w 0x5ce3cf8a4d10ba 0x1dbc4ba807914c5 0x258c3d084df09ae 0x22ac0b985e317be) (w 0xaa4011888b02fa 0xb8417188170fbe 0x22e404f87fd03b6 0x1e843cf8a4d10ba)) (q (w 0x26e2011c831113a 0x305c543409f831e 0xb1c11541738572 0x126c633434580ce) (w 0x1e7e4d388308edf 0xf7624080e507b9 0x1f7c0d9810712c5 0x8c45a883105c6))) (q (q (w 0x205c3e0812510ba 0x1e7c45542918522 0xa4601188b50522 0xb523cfc2af0659) (w 0x1a4434986a710de 0x21740dc89628f83 0x8c45a8291149a 0xb8417188170fbe)) (q (w 0x22ac5268831020e 0x8c45a8831134e 0x16602c88968047 0x84c22c872f0f45) (w 0xec4e887970916 0x33a109c657007e 0x1ab436f80d301ea 0xbc17d87170e2a))))) (q (q (q (q (w 0x1da2067c77d0f0a 0x63c3ce429185c6 0xe401d892a88b3 0x234a397cb2308c6) (w 0x3401d872f08ba 0x1de2397c463007e 0x11bc4b847df85c6 0xec231872f0022)) (q (w 0x2c8a397c03f001a 0xe401d81210356 0x1ff63bc800d0522 0x205e07b81830229) (w 0x1a4a418c43d1231 0x131c41848478d36 0x12ec04d80990126 0x1df2418c00d0022))) (q (q (w 0x3943bc485393a2 0x1ff464e88311382 0xfc42db879c90bb 0xff44f58a270702) (w 0x2b5c30185870f42 0x113c0c8864b0832 0x2aac17b84710a42 0x9bc3c2802f09de)) (q (w 0x1cbc4e880f90586 0x167a1f8c77d0cae 0x1d94309803f007a 0x1ff464e883107e2) (w 0xac220cc00d0022 0x31943ce886f81c2 0x13c42758789019e 0xe4462844f06de)))) (q (q (q (w 0x8044e8826f007e 0x3e416181fd0ee2 0x5435640cf8efa 0x64438b81150232) (w 0x1e34017898905f6 0x60c29148798f0a 0x33c20d887902ca 0x10640118201151e)) (q (w 0x2744161826f07e2 0x1cbc00680110ef2 0x1df407c88310cae 0x217448c87fd193a) (w 0x33e049809b0132 0xb043be82eb05f9 0x148c29484eb0156 0x33c0c984710232))) (q (q (w 0x3274006801101f2 0x1df432b872f0ffa 0x12cc0a740cf9062 0x1e5a17ec6470a1e) (w 0xb0a067c0cf1262 0x17043b843f18b0e 0x1e844f58a27178a 0xb0c56b85870c06)) (q (w 0x113c17a82f70c96 0x3e427789d11556 0x2d7a20cc37f0efa 0x1e84323c613007a) (w 0x7c2b247fd819e 0x64450e48318d92 0x247400a88f890bb 0x18ae3c2802f0c56))))))) (q (q (q (q (q (q (w 0x5400b82b90ef1 0x45c070877890f3 0x2174315833310f2 0xdfc3fe81fd0402) (w 0x3400884190eca 0x3e4161826f0836 0x1df432b872f13a2 0x1c640c982fa8667)) (q (w 0x1e34137802f0ac2 0x5446d80548c57 0x1ae431581150232 0x1e143c6802f0d86) (w 0x1ff6137877d0e5e 0x1a5a323c647019d 0x1102445cafb0c06 0x222c501889786b2))) (q (q (w 0x14a425d86470046 0x1ff40c881190156 0xccc27484f1088a 0x106c4e882c305d2) (w 0x10643b2837f01f2 0x195c397800d0022 0x160416143338efa 0xb0a2c0c77d0cae)) (q (w 0x14a2323c77d0cae 0x1d540c880ab1806 0x191c13781fd10f2 0x13c41bf878d06b2) (w 0x340088333089e 0x33c22184a50942 0x1df432b872f01f2 0x18a434b4647993a)))) (q (q (q (w 0xfc01c839b0d26 0xd0433785648c53 0x2ac29485c90c52 0x9bc3aa864f0322) (w 0x1524174837f0f1a 0x2ea443c82c30ee2 0x1d942c086470f3a 0x13c427488c50832)) (q (w 0x12942508333089e 0x327407c80cf0886 0x443be86570e5e 0x184c34b4581801a) (w 0x1d9417485810f42 0xccc22784e90832 0x33c22184a50942 0x195c3978c9d01f2))) (q (q (w 0x274400680110efa 0xb0a2c0c77d193a 0x3e432b88530c56 0x4640c884f10efa) (w 0x3e4199844f0b02 0x110c25284190942 0x1cbc0088c9d019e 0xcce006877d0cae)) (q (w 0xbf420cc6791311 0x1e34017803b08c2 0x6440bf8099007e 0x6243b481930306) (w 0xb0c199826f0f2e 0x32743be86570582 0x1062250c00d0022 0x118220cc78d005e))))) (q (q (q (q (w 0x106417e44f185fa 0xa844f742fd8132 0x1dc4512821a8833 0x1d9417087510832) (w 0xaec17e826905ea 0x1df43c0800d05d2 0x33c1998797091a 0x1e340ec894285fb)) (q (w 0x1e8220cc77d0f0a 0x1e7415889030b7e 0x1df43c2878d0b8a 0x160615782268563) (w 0x24cc20c87710562 0x5fc01e803905fa 0x64c3c081830322 0x3400881890ed2))) (q (q (w 0x43415c81c70222 0x1df432b8c9d0942 0x1e5c01f803b08c2 0x171c47042b18666) (w 0xdc43b8879d0b1a 0x1acc3958baf031e 0xbc3d182f50d6e 0x71c3be87850f1a)) (q (w 0x1a6c3cf42fd86fe 0xb344d0821a8c53 0x264c22c462b8ee2 0xbf417a87a10d66) (w 0xbc31586290f46 0x1e5c01e87850f1a 0x195c39782b90666 0x1dc217ec2e90efa)))) (q (q (q (w 0x1e140178baf0b02 0x16840e3803d0072 0xcac15782cc88b3 0xbd43b2869b065a) (w 0xaec17e84590d66 0x1e34017800d05d2 0x1df464e82b901ea 0xe42e4858085fb)) (q (w 0x24cc20c8771007a 0xac43c384a705fa 0x1df406782b9038e 0x1e040c1819102fe) (w 0x43400680110326 0x1de464e84a10222 0x64e02789588223 0xda449182d310ed))) (q (q (w 0x34170875103e6 0xa1c57242b18ef2 0x7ac119877104be 0x1e2422082b1130e) (w 0xccc3cb80cf091a 0x54c31182e10ea2 0xae400680dd0ed2 0xbf664e8779038e)) (q (w 0x54c17e856f0561 0x110400680dd0ed2 0x32743bc81c70572 0xccc3cb80cf091a) (w 0x86459083908563 0x1dc4512804f165a 0xd041588c4903d6 0x443c2878d0882)))))) (q (q (q (q (q (w 0x1e5c067848d0f12 0x327417087510666 0x1de40e3877d0e5e 0x13a423042b1801a) (w 0xc3415884bb0a46 0x4401f803b1646 0x1cbc3bc8045001a 0x1e5c067848d0f12)) (q (w 0x1160888c9d0666 0x17d411982a904b5 0xac626b84df0782 0x266c12d82330781) (w 0x13a45d182fd8552 0x8a20cc2b10a46 0x180c485859f0c0a 0x27ec5bf8bc705ee))) (q (q (w 0x141c29387a307fe 0x1e340178ba309d2 0x1df401f803d0f0a 0xbf422cc48d0f12) (w 0x106426584bf0ce6 0xccc3cb80cf0562 0x443be86570e5e 0x19cc22c42fd801a)) (q (w 0x2e8c2748523078e 0x275c2fa85fd0782 0x1d4415882fd0bc6 0x195c3978b2305c2) (w 0xccc3cb80cf0efa 0x443bc82e30ed2 0x1160228111001a 0x1e5c01f803b08c1)))) (q (q (q (w 0xac42748b248563 0x4408880450f0e 0x1161998c9d001a 0x44626b84df0781) (w 0x5545d1807d0781 0x13bc3b28b670222 0xfc01e800d09d2 0x1f409883c08563)) (q (w 0x4460888155029e 0x1e8c3328a7d0d01 0x1e84158811116ce 0x21a416387710592) (w 0xb843b487510356 0x1e143c6802f05c6 0x26401f803d0072 0x126c3c4800d0022))) (q (q (w 0x33c022848f0f2e 0x1df432b872f0ef2 0x2a402941119646 0x1ab40fb82170432) (w 0x1df43c2802f0d7a 0x85c05482188563 0xcce16c8a4485fb 0xdfc1a985b10561)) (q (w 0x7dc5a38443093e 0x2ebc15c80eb11aa 0x1a944dc86db0e3a 0x1e143c6802f0d62) (w 0x195c052810b019e 0x1de400884c70efa 0x340888787008a 0x1a6c27840eb8e5e))))) (q (q (q (q (w 0x193c20988e50f2e 0xec33386770ba2 0x1df432b81ab007e 0x440888787098e) (w 0x1de417087510132 0x3402287691646 0x4c45e683c08563 0x1d4c2748765029e)) (q (w 0xf0c1e283cd0a42 0x1cbc18681070356 0x440888787098e 0x11400687690ef2) (w 0x291c2b843c39646 0x13a42758b670f2e 0x1b9425883c10eca 0x1564094807d0f3a))) (q (q (w 0x178c327814f02aa 0x12a433489d7082a 0xd0415883c301d6 0x6ac01f803d0076) (w 0x12b43b8830d020e 0x1df432b82e10ea2 0x1de400881110f0e 0x2c8c022800d0ed2)) (q (w 0x143c345832c807b 0x17842bc846104ae 0x5f41e0879d0466 0xf642f1813100fa) (w 0x19dc0a781550f12 0x1e5c32582b7092a 0xf4524842d086a 0xfc3c6802f0076)))) (q (q (q (w 0xc3408381ab019e 0x4443c384c70e5e 0xb843a880990022 0x1143b48b230ef2) (w 0x29c536403d801a 0x15844fb83430a52 0x173c3c487410e52 0x125436b86db04e2)) (q (w 0x13b43cb81010d06 0x2b1c5f186650ea6 0x312c49987a3107a 0x29401e82e90606) (w 0xbc2638b230ef2 0x195c04987850f1a 0x33c008872f0efa 0x4443c380450216))) (q (q (w 0x24aa01ec7df001a 0xfe01c803b0926 0x11601c803b128d 0xe42067c665146d) (w 0xd1c49688db0162 0x1e84067879d1376 0x1e8c07d80fd0a72 0xc0c6258933118e)) (q (w 0x1de43c2878d05d2 0x23d43be86570e5e 0x1dc401f87970f12 0x1dac08f82c7144a) (w 0x1e040d980390076 0xe609b803d12c2 0x1de401c82e10ee9 0x133c261809e8073))))))))) (q (q (q (q (q (q (q (q (w 0x178c2fb8b590f3a 0x17343c2878d005e 0xc0c52f883c8077 0xcac07c80f70e92) (w 0x1dc41668211175e 0x8cc01d825b0542 0x4c403e896f0782 0x53c0aa87510252)) (q (w 0xbc006810705c2 0x6cc28a80930f0a 0x71c085803d0f02 0x1de401c80e50572) (w 0xbe3be86570e5e 0xba01cc4c31295 0xbe01e87810d3e 0xb3201dc4990089))) (q (q (w 0xfe196832b0542 0x327410982e911e9 0x246417087510076 0x24c00681b3005e) (w 0x1de401e809b0132 0x3414887810efa 0x1902006cb1d0ef2 0x18da017c2af0b8a)) (q (w 0x16dc011403b8be6 0x1162be837a807b 0x187a049c57d0415 0x15f419f40998afa) (w 0x33e30980228137 0x8a075c5950045 0x165c01141018b36 0x4a62cc80228223)))) (q (q (q (w 0x1aa20bec59f0045 0x15f4106420b8afa 0x8462de8022841b 0x172a109c5b90045) (w 0x170401142578afa 0xac62dd80228523 0x1e6219fc5bf0045 0x186c011437b8afa)) (q (w 0xf0e30680228783 0x8a1ecc6190045 0xddc01144198c2a 0x11662c9802286ef) (w 0x8a103c2070045 0x260c011449f9276 0x129e4f880228943 0x8a256ca510045))) (q (q (w 0x15f447b44b18aea 0x13ae4e580228987 0x8a278ca990045 0x26fc01145599676) (w 0x16065a280228aeb 0x8a2c9cb090045 0x2cfc011459593b2 0x166630e80228b2f)) (q (w 0x8a2cdc59d0045 0x14dc011459d974a 0x167e3db80228a6f 0x8a2dbc9490045) (w 0x2d9c01145b9929a 0x16f62be88cc8b77 0x8a2dfcb330045 0x2b4c01145c19816))))) (q (q (q (q (w 0xa662be82988b97 0x2c6a306c8e70045 0x268c011457d8afa 0x185c18286948047) (w 0x185624684568c27 0x576279815d0a45 0x1e2a30ccb3d1069 0x4bc0a2889105a6)) (q (w 0x35446a461b801a 0x29c206acbd90072 0x9d4104461d86e2 0x28600680a08c3f) (w 0x20321bdc00d06f5 0x344134623801a 0x18ae00686b48c53 0x1092273c00d09cd))) (q (q (w 0x344324425801a 0x1a2e00688808c8f 0x5b205fc00d017d 0x34436416d801a) (w 0xec600683b08d4b 0x24d214bc00d052d 0x344bf46a9801a 0xcf6006833c8d6b)) (q (w 0x224235ec00d10c5 0x3414e46d7801a 0xef600683bc853b 0x226a36dc00d1129) (w 0x343ae46e5801a 0x1cbe0068c008e3b 0xeea3a4c00d1809 0x3421443bb801a)))) (q (q (q (w 0x1d760068b908853 0x2fda3b5c00d18e1 0x341fb4771801a 0x1dd60068bd687ef) (w 0x298a3bcc00d135d 0x340a8477d801a 0x13ee00684fa82a3 0x2f7a3c0c00d1229)) (q (w 0x345f64785801a 0x132600684c88f13 0x2ada3c6c00d12b9 0x129421c400d801a) (w 0x114c42e89eb06fe 0x274407c82f505ee 0x86a3cbc4ef0a2a 0x1b5a3ccc219047a))) (q (q (w 0x1e7656a875d0346 0x2db413480a9076d 0xb0c4638161131e 0x282054c1fd1282) (w 0x142c05043b78462 0x123424f450b8c8e 0x1e8e19f81288f43 0x18a23dbc0cf0d1d)) (q (w 0x4bc0a847df8346 0x54614b86d7049a 0x1f6c311807517f9 0x203606786908ffb) (w 0x27ca413c03d0c19 0x1b6c212483d858e 0x204e170881290a7 0x265a0ccc1b50331)))))) (q (q (q (q (q (w 0x170c49c48638b8e 0x1a5402280ce90cb 0x214c3e0486988ae 0x1aca429c69b16d2) (w 0x1cce399821b0092 0x2d82409c8131059 0x9f431c486d8b92 0x7ac2fd85c504b6)) (q (w 0x17f42fa8b2a90f3 0x220640987850ef2 0x17d451081e311ad 0x42445c8130bfa) (w 0x5b4453888b07ce 0x204c42c82a11102 0x1f6a1f3cc2d105a 0x20b41f3888b85c6))) (q (q (w 0x1e265b4878887cf 0x170652e8b370b81 0xa5615182950141 0x7e60fc87251525) (w 0x2b2c1a380d50e82 0x10bc3268039086a 0xa8e171882c81ab 0x204c0a5877d1655)) (q (w 0x2204006882c9123 0x216415487db114e 0x1ef409288130546 0x6ac00647bd914e) (w 0x204c45b805d1936 0x42c15187db114e 0x27e4323405d8f7a 0x174083869b065a)))) (q (q (q (w 0xaa40d5882d1282 0x1f6c4538813061a 0x17663d87bd0546 0x1b6c36b82ff0651) (w 0x423decad5033e 0x2166409826300f2 0x2242125c24b052d 0x1e140aa8bc30c36)) (q (w 0x2246409824b00f2 0x67c36d86d71779 0x226e14b8258912b 0x55400881ef1129) (w 0x227602e88130eea 0x17dc1de829704b5 0x204c44e81e30466 0xe0c4ea429780ba))) (q (q (w 0xadc0f343bd931a 0x246a0f3c6a30dda 0xa5c44543bd877a 0x216444881f2852f) (w 0xb8c51987db0bc6 0xf9c3fc82971166 0x20b45f088130552 0x204c1548880852f)) (q (w 0x1a8e2ce81e287cf 0x239435187fd1025 0xa5c02e813707ce 0xa8c3ed43e79026) (w 0x1a5a151cc7b07ce 0x1a6c63d43e78d16 0x2acc00846a38546 0x1f6c440859d03c6))))) (q (q (q (q (w 0xaa414b805d05c6 0x1a8c40982a30d42 0x27c3964011905a 0xfec265852880bb) (w 0x2d242658b16813f 0xfbc2c441e394d6 0x131c550429787d6 0xfd623983f48547)) (q (w 0xa5a2c4c4891545 0x10fa351c9410b56 0xd12376c359092e 0x214415789250ade) (w 0x12740338ae305b2 0xabc41e456f8b8a 0xb5e16b880a8fb7 0xb5a3fcc0671242))) (q (q (w 0x1f6c42887f9054a 0x121c4b542d78b8a 0x62421287d28ff3 0x1ff61f4852702fe) (w 0x22843da801107da 0x1ed424387f910a2 0x214216bc01105ae 0x494240890709f6)) (q (w 0x15bc3da86ed111e 0x221c4a088a105ae 0x16442d481f510fe 0xfbc1f58941052e) (w 0xa5a16bc6a30fe2 0x250416b88990b46 0x13ee4a0888685af 0xb6442881b30849)))) (q (q (q (w 0x15bc17187d28adf 0x202a2b7c4fb1142 0x31742fd859185c2 0xb5c2a488990d47) (w 0x11e4263852085af 0xfb41f482d7111e 0x223a16bc56f0022 0x148425d84c70882)) (q (w 0xd0424183ed07d2 0x21fc2d484830712 0xfa42b7801105ae 0x16d42c442d787d6) (w 0x162644388a08adf 0xba4280869910d1 0x116c079883b1896 0x1624376c8930a02))) (q (q (w 0x118c24184730022 0x1482405c94106fe 0xfb41f4848f1602 0xfa460185209027) (w 0x24ac428482d87da 0x1bb422980f305b2 0x228441680110932 0xd041f683eb09f6)) (q (w 0x16dc45046ed9282 0x20b616b8941110e 0x241c41682a30021 0xe2402086ed111e) (w 0x15bc3da880b071e 0xfac1f489410b6a 0x120c15146ed86fe 0x202e1bc84a68547))))))) (q (q (q (q (q (q (w 0x21443fc87b51026 0xdfc09e87d3084a 0xcfc45082a3111e 0x148416b86ed0fe2) (w 0x29ac0bf83ed07d2 0xfa41c4413d8906 0x4f41a0848307d6 0x22642cb8590827b)) (q (w 0x1fc416b813d0b5e 0x4f64a088870dda 0x13ec45085b71015 0x1fc41bf82d7067e) (w 0x4f609e80110dda 0x1d0a080c3770201 0x2da436d42a3801e 0x2543524425884a))) (q (q (w 0x125c00844fb813a 0x6ce0d98010892f 0x422c8c69d0021 0x1a7c00844998932) (w 0x14ae29580108b6f 0x420d8c1b10021 0x136c00841ad835a 0x1a6634c801089b7)) (q (w 0x4226ec4dd0021 0x100c00844d989b2 0x14be29780108807 0x42280c5010021) (w 0x141400844ff89fe 0x140e28180108a0b 0x42296c52d0021 0x102400845318a62)))) (q (q (q (w 0x102e20580108813 0x4229ac5350021 0x14cc008440f881e 0x14ee29d80108a67) (w 0x4224ec49d0021 0x124c00844918922 0x122e24580108927 0x420dcc1b90021)) (q (w 0x135400844d389a6 0x13f627e801089ab 0x420d3c1a70021 0x68400841a5834a) (w 0x6ee0dd80108343 0x420dbc1b70021 0x14f400845478a8e 0x15062a080108a7b))) (q (q (w 0x422a1c5430021 0x1514008453f8a7e 0xdf628a837c8023 0x1042287c5150a1d) (w 0x145425244118a2a 0x138628a84e0894b 0x1a820dec5150379 0x171453945158a2a)) (q (w 0x1a7626b8ba28a8b 0x662309c69b0c25 0x17243ed4199858e 0x12162428af28d3f) (w 0x2e5232dc65b1555 0xc0c42946a18936 0x57e32e815e8ddb 0x64a1cac3b30729))))) (q (q (q (q (w 0x197c1fa41938b5a 0x5660ad81588b5b 0x10a20adc5bd0531 0xc340064299861a) (w 0x10a633186d2801b 0xe1a2dec6611205 0x6e42a343878312 0x106431f4661893a)) (q (w 0x6ec369c0a10c52 0x1d0e29e854702de 0x1f4e1f683eb1835 0x19023edc5010f29) (w 0x30429e480b8812 0xddc30a48138a82 0x114c07c883a8c2b 0x126444987b50caa))) (q (q (w 0xfb41f584630916 0x100c26c853c87d7 0x21fc09e8824905b 0x1a5432a858890a7) (w 0x16041e180bf1126 0x4426982a311be 0x214c10884090a7a 0xa5a05fc3eb105a)) (q (w 0x2fc2d185490ca6 0x194444340bf9132 0x25e426982a2852f 0x10241ac85c30a7a) (w 0x2fe05f83eb105a 0x214a151c2971141 0x1f6c45040bf817e 0x23404386510caa)))) (q (q (q (w 0xea41d383a3011e 0x162631488de87d7 0x125c1bb83f7072d 0x139c3a247db8812) (w 0x228428284ad0c52 0x102416b83eb110e 0x2fc412813d10fe 0xa5c34c88a0817f)) (q (w 0xa5e55080bf817e 0x209409e86a310fd 0x12b625d8b5c87d7 0xa041ce810300c5) (w 0x4042ca8377093e 0x121c3fe41018422 0x2fc3fc885107da 0xa5a1cec8871142))) (q (q (w 0xa5e1ce87b5095a 0x40424fc2d71049 0x21c14b846f0f2a 0xe9c1d1808f011a) (w 0x1ed424d80bf0752 0x1ed2080c853073a 0xb0c44980f9043e 0x16541c981f51076)) (q (w 0x5fc06784a70c1a 0xfbc5bf8a6b1142 0x21fc10880bf07da 0x148209ec2d7027a) (w 0x1fc42d88b0f0cea 0xfb41f48825027a 0xd041f58899017e 0x33c45041018202)))))) (q (q (q (q (q (w 0xb5c1088595110e 0x1e54241887f104a 0xe9c05f810108de 0x21c047808d0746) (w 0x250441240bf8752 0x1f4c44740bf817e 0x16e43ca40bf817e 0x2341d183a7017e)) (q (w 0xa8c1d48087011e 0x2362808456810f 0xe5a043c08710a5 0x115a047c3770922) (w 0x102400840bf8922 0x102c0dd80108203 0x87e30b80a0827b 0x282043c49f010d))) (q (q (w 0x4944014297834e 0xf3c23d42a38f52 0x1dcc2188b53082e 0xb5e04385b1100a) (w 0x1d521c9c4030a8d 0x21c46c439d810e 0xe9e04386b28747 0x1b0a1d4c0871371)) (q (w 0x21c04843e9810e 0xfae04389c48123 0x1ada1f6c0870ac1 0x21c4f643ef810e) (w 0x127e04387408863 0xeb2256c0870d61 0x21c39643ad810e 0x1656043890a8ac3)))) (q (q (q (w 0x2a522dcc087150d 0x21c544460d810e 0x66e043819a8d47 0x236a358c0871311) (w 0x21c5a546b3810e 0x1b0e0438b508d6f 0xbe2396c08714ed 0x21c55d42f9810e)) (q (w 0x1d560438afe8e83 0x14e21dcc0870771 0x21c37b4539810e 0xbce04382f28def) (w 0x23522dec0870b79 0x21c6474795810e 0x11ee043847a8f6b 0x2b7a3e9c087143d))) (q (q (w 0x21c16447f1810e 0xe1e04383868593 0x2a20b9c08702e5 0x21c39940a9810e) (w 0x35604380d48e67 0x66a02ec08700b9 0x1ab41d34087814e 0x1fe64fa83a88337)) (q (w 0xacc19647fd86a2 0xf0c01d48258376 0x1ca6394874a8077 0x22fa3edc2110fb5) (w 0x2f0458a483b89a6 0x6ec0d386d290a3 0x28d41b546d38b6e 0x1b4c0478547073e))))) (q (q (q (q (w 0x1024108849106ee 0xdae25b850e811f 0x167c505897903e1 0x7c61ac883b0942) (w 0x12865e0876b12f1 0x182a429c4751149 0x30940aa475b8eb6 0xca40dd862290b3)) (q (w 0xa7431f486995aa 0x196032822690ff 0x202a440c5010d25 0x17d451f480b8b92) (w 0x6cc19648878bfa 0x223e170880e9117 0x754144828d0745 0x13c0c98adb127e))) (q (q (w 0x103c008489183fa 0x2266204839e9127 0x47c09384930211 0x69c0dd80a0823f) (w 0x2286273863c913b 0x2282453c65113f5 0x188c341840f0c06 0x19f2455c2e90602)) (q (w 0x1a0c0c484870c06 0x133415482e91156 0x267a33ec6651156 0xf5400848b1854a) (w 0xabc46f48b38a82 0x17244b248b58b92 0x184c14b8010916f 0x4f62048501027a)))) (q (q (q (w 0xa5e0d385030021 0x22e60cf83010659 0x4f245ec4ff0f6d 0x16a4578413d8922) (w 0x23162688434917f 0x23362e484090741 0xb44098878b1735 0x1b6c18086d70296)) (q (w 0x217c311807505fe 0x1df62fa877c85a3 0x18ea3c5c41909d5 0x12742a348d388b2) (w 0xb0a46ac409035a 0x25ca46ccb6d14c2 0x2e7413148db83ba 0x92c3c2814a91cf))) (q (q (w 0x4c430d8b9a8497 0xb54128824a8c37 0x92e18682d10c36 0x92e12582a911cd) (w 0xf7c5cd84b30775 0x92e30d87790496 0x4c4118871d1735 0x1de40b486db0286)) (q (w 0x1de2125c24b173e 0x1e43be4251828a 0x2e82125c24b0eca 0x1e52168cc4b01e6) (w 0x19242b28315069a 0xeee5658a850cee 0x1ab43a081cd14f5 0xd3c21983148c37)))))))) (q (q (q (q (q (q (q (w 0x9b415f40e781ce 0x1bfc30d81f7045e 0x17ac1d683a90f2a 0x1cfa117cacb0776) (w 0xb0415f80f503ee 0xe8c393861c84db 0xeee07c80f7074e 0x10ce0ec80e10571)) (q (w 0xb8c3c7824b0fc1 0x186e2db89128497 0x21e08a8087022d 0x316230ec28f15b9) (w 0x6e419746ff89de 0xaec4e6471d8b6e 0x56c325864d128a 0x11cc221837f0b5a))) (q (q (w 0x1d24193415b89de 0xabc19f8129040e 0x318a3b2c603058e 0xa4a3bec4ef0dfe) (w 0xe1410d82191886 0xfa41d385270e02 0x1f0c2da877d0e5a 0x113c07d82bb0eca)) (q (w 0x42c18683f5089a 0xdfc221837908e6 0x13bc5e3876d0f9a 0xbdc1748ad70ca2) (w 0x1e6414943f5928a 0x2ebc17347658436 0x11c35681c50392 0x182c32685d70eca)))) (q (q (q (w 0x1d843aa8ad707ea 0xe9c1e3870f0e02 0x1cb41f683e90122 0x3ec15d87a50efa) (w 0xb242da84ef01f2 0xbdc237876d0f9a 0x11e17787cb05ea 0xf410e81dd0fb9)) (q (w 0x2b243ee41c58526 0x1d8430581c5007a 0xfa404886b30e02 0x7163e685390eda) (w 0xd540ed88dd05cd 0x1ab4468870d0e46 0xe4410e83cb003e 0x7141ff86ff08da))) (q (q (w 0x7dc29c86030252 0x106c1618ad703ea 0x113c344864b0c9a 0xbbc17b82f5008e) (w 0xb242da84ef0cae 0xde4237876d0f9a 0xe42023c44306fe 0xff429081c597e6)) (q (w 0x3ec15f82710a72 0x190c336866b01fa 0xb240238945139e 0x195c3b687cd0b6a) (w 0x1d6a023c4ef08de 0x19ac22683730e4e 0x11bc4a286430c96 0x2bc290435589de))))) (q (q (q (q (w 0xd5459c81c4815f 0x180c1b681290b42 0x161c1fe852103ea 0xafc138864b089a) (w 0x190c33589cf01fa 0x19b41e98443187e 0x13bc32b846f128a 0x1440018204838b)) (q (w 0x1bec1e583910a72 0x24421487550d72 0x168429081c507d2 0xdb42c3812907fa) (w 0xafc22681f504e2 0x192c336866b0c06 0x251432180fd01f6 0x195c1e98c3f139e))) (q (q (w 0x2744277846f0886 0x208c3b7882e8007 0x14641487ab0fca 0x3f6324858315ad) (w 0x11320e2c4490cf5 0x3f6277864d01fa 0x1fea0e2c1c50585 0x173c2b3803d067e)) (q (w 0x31021aac5a10c16 0xf4e277846f0dfe 0x4a21fac5cf0c15 0xff60fa82bb15ea) (w 0x218a057c0af0a45 0x1e5c3d5442983da 0x11bc221865716ba 0x3f40e2444986b2)))) (q (q (q (w 0x11bc32b81fd0b56 0xfc456b446d8006 0x11b402880f908a6 0x11bc22186570136) (w 0x256a1f8c66509de 0xfc410984490e9e 0xfc62aa837f0842 0x247c224c2af064d)) (q (w 0x243405789ea8baf 0x131c58c8c3d08de 0xbdc27786570826 0x192e332800305ea) (w 0x1d4c05785eb0e79 0x3e4396467b9596 0x10041b985270cb6 0x165439c872b0c0a))) (q (q (w 0xdce27783e907de 0x3e43d583f716b9 0x181410883fd0586 0x161c229465b8c06) (w 0x3f42d181c50576 0x195c23784ef0006 0xbd432d87588577 0x12fc26582bb103e)) (q (w 0x195c56b867b0976 0xbd417b84ef08de 0xfc441786650006 0x1ddc1bf864b1052) (w 0x93c2ca43f1903e 0x148409c85cf07f6 0x13344748c2f0ea6 0x4e633284ef08de)))))) (q (q (q (q (q (w 0xfec07c8c730b29 0x2bc29085cf0e5a 0x11bc32b87530a46 0xbd417b82ef09de) (w 0x16cc417424f8006 0xb9c19f803d0fca 0x175430282c307fa 0x1cb42ca870b01f2)) (q (w 0xbd417b82ef0b72 0x16ce3018777103e 0x1df4417803d07f9 0x1ffc5ed85b5124e) (w 0x1eac2eb8b970fca 0x16cc59c86ff0322 0xbbc40e82e902fe 0x12ec3e3860309de))) (q (q (w 0x4e412784cb097e 0x2b5c00182f705ea 0x208c32b846f0cca 0x16ce40f877707e2) (w 0x20bc1f1803d0c75 0x16d456489670c52 0x53c3f28131025e 0x20740d585d702aa)) (q (w 0x3e407843e38b9a 0x181417383e30f56 0x1654368870b0baa 0x149c1fc83ff0b72) (w 0xbbc17484ef0b66 0x12fc25d87c70c06 0x4e412784c70996 0x2b5c00182f705ea)))) (q (q (q (w 0x208c32b846f0cca 0x3c640f877707e2 0x110c61f8b13049d 0x195c23784ef186a) (w 0xe4400e86b28273 0x113c161851f0836 0x3e408b811910ba 0x1ee412785b5009e)) (q (w 0x110c61f82f70fea 0x11bc2778003186a 0x11c3e143e38cae 0x29241c08520808f) (w 0x7121c0c46f121a 0x27ac07e857f0b0e 0x114c07ec2f505ee 0xfc627780f910ba))) (q (q (w 0x2c4a28fc2610f95 0xfc41bf824f094a 0x2a6c36a80030886 0x3c42778b7f05c6) (w 0xdca2bfc65708de 0x3f439689fd078e 0xbd417b82ef09de 0x2acc03c889481fb)) (q (w 0xb843d487b11832 0x81c532437387f2 0x53c09780a104ea 0x4a41b9852702fe) (w 0x2cc417482110c06 0xbbc3d787a50146 0xb8c07e80af0976 0xc36a8a9b16fe))))) (q (q (q (q (w 0x13bc078857f0f66 0x1efa1b9c65708de 0x12ec1b982bb112e 0x1b543d980fd015e) (w 0x195c2778b7f1536 0x11bc171857f0006 0x129409c437381e2 0x2dfc221837306fe)) (q (w 0x3c4171865709de 0x131c1c0864a8273 0x6fc1aa437389de 0x1d841078129040a) (w 0x19341b685870df6 0x114c04883e303ea 0x21741f88c51089e 0x4e41b987b901f2))) (q (q (w 0x13bc5bf82e30c06 0x2a6c00182f505ee 0x4a6078865708de 0x6ac09cc859111d) (w 0x12ec26388550fae 0x1b5400182ef049e 0x13bc5bf81291536 0x93e07882e30cae)) (q (w 0x2bc0d584bb0271 0x192c07e88550fae 0x13bc5bf82e3049e 0x2a6c36a800305de) (w 0x42c078865708de 0xb1c22441398252 0x2bc3968522849f 0x106c07d844e86ab)))) (q (q (q (w 0x11b401e885086e7 0x4e417087e31146 0x4c43ba81c701e2 0xbd454d83550976) (w 0xb8c00182ef05ee 0x11bc27780f10216 0x53c09c81290cae 0xd5412784bb02aa)) (q (w 0xbbc17b82f51536 0x13bc078810b05c6 0xba4094865708de 0x11b42cf43818006) (w 0x1f0c1e3c8670fa2 0x93c1c087c5008e 0xb8c094813905c2 0xe0600182e901e2))) (q (q (w 0x1bfc10883fd0429 0x3f43e8846d1672 0x1b5400180470f86 0xb8c094810b1536) (w 0x3c42778b7f0c06 0xff21f1c65708de 0x1bfc1e982150b42 0x2dfc30180031672)) (q (w 0x11b432b846f09de 0xa4c00a821c842b 0x1b4438085b501de 0x8542dc83e901fa) (w 0xbdc17a8a9b05c2 0x2dfc171800305de 0x4a408581390842 0xae427783730daa))))))) (q (w 0x3be078865708de 0xf8c0778c470fc5 0x12ec174824f0702 0x42c171835505c2) (w 0x195c0788a9b0252 0xc17782f705ea 0x77c46f09de 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,572010484828979255),(5,1338767792904755849467804898082820),(6,869289846576422965),(7,128657491853445),(8,9445732883617782431840),(17,1062975417483559014),(22,8449514104402369257605),(23,9445795941159391469737),(28,50033685340180),(29,9445791439210440949862),(30,15638241382),(31,9445602264932588716184),(34,13423403111),(35,415995005992762634623655534620),(40,59845517798080840665989144),(41,9740205143287027277828),(42,9740205152083120300036),(44,70124191570778093304029317),(46,18112881600839644942529369742768226310),(49,905319193217540233),(50,70125113921492577663877265),(52,756688309946753156),(53,900803498022609028),(66,1026937271796375576),(67,15952520959934340604227994461585702918),(69,1044961021390299300),(70,1148536666665304160),(71,633894216818887559941291032672),(72,1823983139865886726),(73,11275657319),(76,1144045712696524903),(77,14362927207),(79,436897547534540832),(80,11678236816),(82,414379549934395411),(84,141574580498257781551788840026116446011396),(87,436900847076179985),(91,9445777926758532939921),(95,999917328266739808),(103,17114718310),(106,88307583830252348663632314256161425483619660866945030),(113,3394597273063909433349),(115,31435797966661145585754117),(117,130857454583910),(118,572013783363887159),(119,7121163858217764839479),(120,572010484828921908),(127,584377823914875376269286883422),(128,9445732883617312669792),(130,10604445847),(131,121501739647029),(132,14362591383),(136,130857454321766),(143,6789122481937181638752),(146,5704785945),(148,684616968858951735),(150,67103352950386161659338793),(156,954832946501181495),(157,436900846807261205),(158,9445881501855260352608),(159,120960574398597),(168,990898032773275805),(172,64874877296671),(173,386275679452277586426501455900),(174,38387896309796549945917471),(175,571991241227755547),(177,427876053152079903),(181,972878685253345416),(182,6494033124647932264501),(184,14362566807),(185,172880225238078554912935381689483755831300),(190,130855172620390),(192,10256772556582583205911),(194,531485783086260271),(195,3246811620502199762961),(198,3726679202636424093732),(199,119989614136321549866778630),(201,3800358072196287201305),(202,531485236082286662),(204,972883633726759057),(205,163421989087109479419942584324),(208,88521357631584),(210,88521357598816),(211,106113677910112),(214,88521223381088),(216,88521223315552),(217,106113677893728),(219,88520954880096),(220,106113677860960),(221,106113677795424),(222,5940563246247708852321),(225,4501537023824828325910),(226,2576158204948905274246316283060262),(241,8032096675654088038385333802631174),(243,2028404381749901940547320652283908),(248,574473397201542202148795498592),(252,7950996749916597936591788721905699),(258,10847144907794660253730),(259,96218610196582),(260,11678318759),(261,11678310503),(262,11476983911),(264,15638012006),(265,128108474212454),(271,140203772854416),(273,4056937535863762914958918949142660),(279,10779734351555096797793535355008716640788095746052),(293,139650929770549),(295,869299193029853337),(296,995401632132112541),(297,1067481769849749549),(299,1049464070926041191),(304,105563652882473),(310,7971279148033941493983188487290884),(315,495452590638030889),(317,11476992167),(319,70124745022643749386526856),(328,128106594902118),(330,97318390276254),(331,77379222417164391754752096),(332,7121222428106892681269),(333,7099155351487940967603626408411166),(334,11879653534),(337,864785696656367660),(341,1153049061714403473),(342,737844303674755924177002463267),(344,128108473950310),(349,38387490413875133284016183),(356,2089328376143321511229624991162374),(360,58336906485033233249919029),(363,28580450663029106897509684938780344324),(365,1825629815405912092242252031639556),(374,970580657874948922719985008662),(376,572024229798092847),(377,2576128490155725788161253572739078),(380,19345137646807024857645062),(382,468396903785332753),(394,3837377684775725506565),(398,77682191642742458437296268),(409,12885983285),(414,1613956),(415,15637749862),(418,70125113998057619821199513),(420,631421358132105231784458371094),(421,3914960668636651497293875316981847),(424,11953868503918762827780),(425,11953940561512800755716),(426,16118796223202414173910427583037767686),(430,7858884991933553090596),(435,116561655931021),(436,1026932878649892996),(437,1144036911503073377),(440,179226167279687),(442,179227241136199),(443,118210990497894),(444,14362935495),(445,77077581158982553905078375),(446,1144036915261194337),(451,2028481146727829771642927361236998),(454,5354813653491273922465216791248900),(457,9445723876418326364256),(458,1053969871523193037),(462,21762362033678585266511876),(465,163424709612943488351884935172),(466,257520848017082000808675057681),(467,1783450743219552262),(468,1783483732595408962),(470,1824016129241743426),(471,463904850170945558),(472,1679492),(475,95119232712848),(476,144295842330118956928087767470562292736006),(477,10779734354274032176319467837779868041422905065476),(478,3800484182882397790244),(480,131407411535974),(481,16040943718),(483,19458169790122991090382956810252125320812958097436),(491,1153052362061488304),(492,140203773485158),(493,15906545869),(494,454910296507981849),(497,50780640379975907546685476),(499,140203706269840),(500,1751925545827958790),(501,1765436344710070278),(502,1805968741356404742),(503,1841997538375368710),(505,990887036314665093),(506,1648378493828644910),(507,14295834821),(512,1513254010118275088),(513,14027432032),(514,240188176162224694735036162068),(516,14027399264),(517,114912455172192),(519,14026940512),(520,941364485729419361),(524,16040452198),(527,14647120165776485146642),(529,1044961020786090148),(530,17114341533),(531,10403119255),(532,125907571646597),(533,1031441426146500777),(536,1837526928123854914),(537,29139809804293),(548,869299194036560032),(552,4353827965996116385811),(556,131404995551334),(559,531458844581568559),(563,463922444504834121),(565,391859901389021204),(568,4685909894469454659609),(571,9445764404414980137129),(573,141574247927619703263784386341938000871428),(578,436889297707253777),(581,119311441764448),(584,119311441666144),(585,119311441272928),(587,119311307448416),(588,119311307055200),(590,119310501748832),(591,1769972933713297474),(592,15772483813),(595,140203303420006),(598,1806001730732261442),(599,1270067323734286354),(600,8707894634869326946406),(608,4685909893919765954589),(609,109962437927015),(610,1058473471150235812),(612,140750441873568),(617,121510733455456),(618,121510732996704),(620,121510330736736),(621,121510330343520),(622,121509793472608),(624,995415378645057633),(625,257522056942901639629253148693),(626,46732801245209),(627,11879686302),(629,71938096822548198619160678),(632,1062975419631042662),(636,12913153249393756520478),(637,106114281889949),(638,122610245099616),(639,140202699612256),(640,140202699579488),(641,122609976205408),(642,140202699120736),(645,9445881504053746581648),(647,1144036915529629793),(648,1144036915530088606),(649,65289926931165897587875893),(650,141304291393633),(655,105557411569692),(661,122610379333728),(662,122610379268192),(663,141302211256416),(664,122610378874976),(665,122610110832736),(666,122609573568608),(667,995412628522975285),(668,180759195041015678651917811721),(669,141302076940384),(670,9445732885817342951520),(671,8191345279406278180960),(672,9445732885817342558304),(673,9445732885816805687392),(674,125907236135081),(675,9445723876418527690848),(681,14647192232167689969698),(684,140754602418278),(686,1157531217576067100),(688,32947139744651717296799788),(695,360328107062009881),(698,129757741351014),(702,68915856024422285364953133),(704,129207046316134),(706,116558433886297),(708,5192871329514251331994331001659550),(712,141304358510688),(713,1031442525658087526),(714,262470491963644309505084358662),(715,125905692598374),(716,1153061705292832870),(717,8781618563517892575334),(718,15772000358),(722,8707908163812768448712),(723,1031419433027993733),(726,463922444504809545),(731,17248559200),(732,14462819345579271913478),(733,1148547110884655206),(734,31132275104547846054084612),(735,9445804952204587901030),(736,633902376551498977442360238116),(741,127556637753446),(745,35666780062882019517325337),(760,423386199433338905),(768,56631627194404),(773,1648378493627318318),(774,292173798835017371918731968516),(777,140202632290479),(778,999917329072070758),(780,4295409692),(781,8781713156154108223584),(782,31435871632023757810442248),(783,11879645351),(785,12953575568),(788,12953460894),(789,131403519107230),(801,69826371108926),(803,140200686117008),(816,77379369959587935748825184),(830,5192881224571088559854825886687257),(835,3837319124235667931153),(837,17114325136),(844,17249067104),(846,122060489269405),(847,905329639316308121),(848,125908377215129),(849,4371118938472626196593694367759398139850702852),(850,869290397003915408),(851,16040427691),(852,1044953874295750788),(853,486442091976237076),(854,14647012050793696116740),(855,14794586003383372529668),(856,38083524784854321131028486),(857,163424709428498568361369796612),(858,1794180),(859,262473817026188621641226010630),(862,14765695108),(863,3350793),(864,3219725),(865,544517586435451098012144985773925164662802),(866,1031425481348817032),(867,14757800630218742456338),(868,59380540940324),(869,15052948535398095282194),(870,3763523139640452431888),(871,1703885825068828578298268649308164),(873,8560226105037402456160),(874,8523792451),(875,106114751766686),(876,3252503),(877,106114550341789),(878,3350807),(879,3219739),(880,572022030372397118),(882,106114751733918),(883,4501537034272672202821),(884,3318049),(885,3350817),(886,17114341548),(887,3252517),(888,3285285),(889,8560230603689764896913),(890,3350821),(891,1204381815134998452523554919791654952472264744),(892,3252519),(894,3219755),(898,67077457846357),(899,12886179893),(900,1044961021390069893),(901,3219773),(905,3350845),(909,2576128491667288936085706539925510),(910,7121298997547969486944),(911,8560248627436069265541),(912,3285317),(915,3252551),(916,2875719),(918,158470228893074475671022075910),(919,65289927187899670831825049),(920,9445602264932320272537),(921,1159728594007875671700569129997916985918373894),(922,15905841244),(923,382835107532316680),(926,1416241615949024695872086655212401595296907270),(927,14499438098204019703812),(928,30529029805961730265759748),(929,633895425929192633554361434208),(930,12886310965),(931,36876591384757882394812437),(932,106114550341785),(934,13422854216),(935,15906611327),(936,11543805996),(937,8523710556),(939,486445391383207977),(940,33551602663466231138893870),(942,1153027619828400281),(943,11275370536),(946,752698978318211617057430175752),(947,15301902436),(948,10470064156),(949,1613989),(951,8449568162993812086937),(952,95668317429913),(956,869289846644121754),(960,631420753780200194819241025624),(961,14362378326),(962,8707732494287625265309),(963,14228160596),(964,1153061706769375376),(965,7010555477762724143206),(966,140750441873565),(969,1081396),(970,262470491963644302907209203716),(972,468399103009931272),(974,1153027619828375705),(975,1153027620230996128),(976,968391031363125350),(977,1071965574308085862),(984,10201628696),(986,1837528577391214637),(987,140754602934374),(990,1153027619828375709),(992,1153061705091481756),(999,1081398),(1001,32039854998554296940249104),(1002,1053962173263609884),(1005,968391031362732128),(1007,106114751668377),(1011,490932494578032665),(1013,788225053888381068),(1014,1053962173263904832),(1016,17614380564842424918034215736241602564),(1017,130307497607301),(1020,1463728159052103746),(1022,262470492258837264976979705860),(1027,8043699256026075586624),(1029,9445795925764081000544),(1030,140754602672230),(1033,9445732885817342435424),(1035,3579064697305511960596),(1040,8043573144790947397772),(1042,1153027620230799456),(1043,140203101831270),(1046,9445732883618118344800),(1048,3984965150914137309189),(1051,108312365498509),(1053,8449595192838920413280),(1054,70125113998057619821215897),(1056,584377824689584564925824147476),(1057,9445602257235671777432),(1059,140202632290494),(1060,140203706007647),(1062,69826236915797),(1065,963886874463207449),(1072,14227767361),(1074,125908377215140),(1075,8412471988114417819676),(1076,9445602261634255265888),(1078,7416419876731041906841),(1079,55528894177285),(1080,1416263397510015110796392331549878649561858052),(1081,62870636635070970534658181),(1083,959379432384340138),(1084,9445764386822726983849),(1085,109961364119641),(1086,117661167190105),(1087,9445804950007913455774),(1088,1153061706769350752),(1091,1067472972682731604),(1093,9445602264932790018144),(1096,2109625636493197938334576721207319),(1097,9445732883614561083488),(1100,8560262138234951237728),(1101,7121222428656917520524),(1102,106114550341728),(1103,8634103165972662255773),(1104,9445804952206936744094),(1105,1026915284315185189),(1107,8523595838),(1109,5192881224571088559854826155851872),(1110,50583374045204),(1112,9445795929614049452201),(1113,9445732883617581105248),(1114,633892101309401717029830402217),(1115,9445881498006969508009),(1116,1153027619291390109),(1118,1153061707037065312),(1119,4353927053985891147849),(1120,3579051196402905620505),(1121,117657945514073),(1122,396363501016424468),(1123,56629010030633),(1124,118761685827736),(1125,999917329072046233),(1126,7969898771131109802080),(1127,140754603040958),(1128,15089733908562725355524),(1129,71335183583371458252169318),(1130,9445723868168767873120),(1131,120960977207453),(1132,35892401450574632006053279001638936614),(1133,3837377653436489867269),(1135,633895425966095133300089233584),(1136,70126146885079021728210964),(1137,486444290798067748),(1138,1153027620231028896),(1140,436900846807285789),(1141,9445777926760882086064),(1142,14832058476),(1143,56628540129302),(1144,118761550749765),(1145,617041529609068566),(1149,7121298991500185829529),(1150,995408229403304106),(1151,35667370430758769427669033),(1152,1004372544080232558),(1154,3984965149814424313933),(1156,14497259589),(1159,9445804950007913652393),(1160,128106594336820),(1163,8412440461270913384512),(1165,56631627382820),(1166,396351403905458184),(1167,833258850064269364),(1169,97318120980524),(1172,32644834507276465109377092),(1175,468418894219214865),(1177,4161200166),(1179,574459795051730762488013561893),(1182,572022031244599351),(1183,3837170490052855488520),(1184,974901),(1186,572024229395619902),(1191,1004350551364132889),(1192,8560320691627646886052),(1193,8191210140627843129494),(1194,1004356049392304160),(1195,33551602663442038795665414),(1199,8117432171532124684341),(1203,128657491853364),(1204,499958389490360388),(1206,1053962173263740972),(1207,382836206641291283),(1211,531454995149824019),(1212,129208187396292),(1213,1044961020786016365),(1214,1153027619291398207),(1216,117657945448533),(1218,3579064689608527872017),(1221,9445602264932320223377),(1224,7919296519),(1226,2576128492272046993798200480104454),(1228,328785314464317460),(1230,6161744002556537618502),(1234,3246955742287815188500),(1236,3578997135614385790996),(1237,3726656682439263985684),(1238,3726679202636424093716),(1240,396363501016621075),(1241,29319956425911907836411924),(1242,531485236149411907),(1243,414379550068875332),(1245,55531041890309),(1246,12886278184),(1248,414379000178352148),(1249,8633995047142119637016),(1251,1153051260939010159),(1252,62870636617056572025176197),(1254,463924643527991334),(1256,47832917008409),(1257,55528894308372),(1258,463926291654434857),(1259,7248552027),(1261,436897548071485460),(1262,3726638666391285735444),(1263,454911396825079828),(1264,3579082729848245305361),(1265,118211795779737),(1266,1153049061915754607),(1267,139650862661685),(1268,31435650374687562276347921),(1274,3252549),(1275,2576128492272047016320048250077190),(1277,69826907979838),(1279,454910296507916324),(1280,1409089),(1282,9445602257235738886297),(1283,9445602264933326987424),(1284,982961267046057394157906206738),(1285,15369609417),(1286,436896998315237401),(1287,531472588476825625),(1288,128657491853366),(1289,807172572689278726433300611094),(1290,553993337607725124),(1291,9445881489759491457184),(1292,125357748199465),(1293,118761685827679),(1297,995415928669397190),(1300,240188176051341563911030865924),(1301,1053962173935091798),(1302,531454995149791251),(1303,105010273116201),(1304,1076482915011870838),(1305,486445391383273513),(1308,1076465322825826422),(1309,48380189507591),(1310,954846687443263509),(1311,1053962173800874068),(1312,436899197540278292),(1313,941305654743334944),(1314,12885983296),(1316,50583374045252),(1319,860257356004376686),(1321,1153061705292841120),(1322,1630340),(1323,1053962173263708200),(1324,1153052360249286801),(1325,8188248131),(1331,35667370430758769427734575),(1332,4021804587618616844308),(1335,48380659310599),(1338,4685909893919766388768),(1340,3837251552646923583513),(1343,468400752277372933),(1344,3579082729849251667985),(1345,486445941139406884),(1346,486445941138989091),(1349,974900),(1350,129758144053359),(1352,31435797948646747076198405),(1355,3837170491702391414819),(1357,966663),(1358,50583441154115),(1359,31433584114150981452881941),(1362,116561655046169),(1363,3579064697305511960584),(1366,3246847647099859902472),(1367,14905257468874591666192),(1368,1148549311920652388),(1369,990887036516016261),(1370,2109588495269298967992738181750792),(1372,386269332112014665571836854288),(1374,67076987985997),(1375,486447590608248900),(1376,9445804950007443751057),(1377,499956736397221924),(1378,549504032302604307),(1379,436899747295649815),(1380,481942341511651369),(1381,7181475932),(1382,8707732492637753811089),(1383,77379960363496781145694330),(1384,549504033175199826),(1386,1153027619828375712),(1387,572024230268117079),(1388,572024229194113079),(1389,3800358068347996520473),(1392,3246811622151735681029),(1394,328789163828871193),(1395,38387305919409498479984711),(1396,69823350890518),(1397,128654404575399),(1398,212947450041573385342862540804),(1399,19607857388478132486783196225186349060),(1403,118761551634565),(1404,572022031244836955),(1405,33249297426088779860983830),(1406,67401968339036117913903126),(1408,118761551593565),(1409,4353854988144777797702),(1411,436900846807261209),(1413,53332153114644),(1414,14765695045),(1415,3984965149812410720297),(1416,486445941139406916),(1417,14497259613),(1423,118780098020886115820675078),(1426,436900846605959193),(1427,981889183781208220),(1428,463918594066292761),(1431,35667112131297494144983062),(1434,414379000178384921),(1436,436900846807162889),(1438,12952453148),(1440,207996898847158477818741964804),(1441,14228652116),(1443,84024698282157930170220562),(1446,4685909893919766347805),(1447,436897547735506965),(1450,29139474259987),(1451,454892702174224403),(1452,486439343197167636),(1453,9445602261634255102097),(1458,117660629778485),(1460,17114341551),(1461,117269383594356077916061712),(1462,3837377660033761067016),(1463,70126146975193350909665413),(1464,70124486732196270763475077),(1465,8560118007651766509701),(1466,8560118009301034123397),(1467,436897547735506969),(1468,1026939476592099493),(1469,1012665479947595263106229518340),(1470,720662262378012805),(1471,69826908110942),(1472,105563317248024),(1473,12886147096),(1474,3837359656632313913361),(1475,1153061707037991102),(1476,31435650374687562141933576),(1477,3579091737048036671505),(1478,3726679198787327729689),(1479,1062975419631304873),(1481,3837377684774920298501),(1482,125908578640073),(1484,120960709206169),(1489,122060556427421),(1491,3136275284443231682585),(1493,56628540153878),(1494,59380608049219),(1495,119988322805682997972582406),(1496,1153052362330144913),(1497,56631627194409),(1498,14832099436),(1499,990898031430869125),(1500,442413),(1501,12953296950),(1503,106114617524378),(1504,129208187396260),(1507,572024230804963375),(1508,1053967671761666148),(1509,1842007435456643100),(1511,120957017776285),(1512,436897548071370772),(1513,3984965149813551734804),(1514,125908847075461),(1517,4685936913317500477481),(1518,10201079832),(1521,69825498636350),(1522,125357211287605),(1523,53199119402182096639008866),(1527,12885344309),(1528,959379431310467212),(1530,54429986775078),(1532,995412078766850101),(1533,11274821672),(1535,8412670144302153113621),(1539,1062975420436422789),(1542,125908578640005),(1543,31435318297265438485454865),(1544,4827797863492606607893446817030214),(1545,7969700589106730508421),(1546,1053962173263577112),(1550,2576168112700570624422408457125954),(1551,1081409),(1552,4746623650768533358943263220957188),(1555,10469515316),(1557,468429893161033796),(1559,3579091737048036646929),(1560,69826908110910),(1563,7379400247656378327068),(1565,87421711753356),(1570,1053962173263970376),(1572,125357748953229),(1573,34088551882774),(1574,21103746035596512866925192324785225734),(1575,117111478493317),(1576,30240126844950),(1577,977398227396116532),(1578,531481937547378695),(1579,589330793883280211041428635680),(1581,972894630990086196),(1582,129757741752521),(1583,8449581680390435315910),(1584,12886179868),(1588,572013781887410217),(1589,125357748199527),(1590,8412616112100734443564),(1594,1416241617112200621566693666721034888383152134),(1596,532534),(1598,314472437127551913360682901542),(1600,468422745127460871),(1604,91813382119446),(1605,12885426205),(1606,1026941675615355021),(1609,990900230655549573),(1610,574473397201542202150809305240),(1612,15301640257),(1615,9445804936813304217769),(1616,486444290798067765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec077895f0f95 0xbdc17a8a9b06aa 0x42c171800305de 0x11bc27780f10252) (w 0xaec27540ef8cae 0xa9443c823110b6 0x9843a287710fd2 0xba433c85150f96)) (q (w 0xb8c0778b7f0c06 0x195c078812909de 0x1f7207ec00305de 0x56c15d87d10ede) (w 0xba422184eb0136 0x1d24118829f0c06 0x4e45bf82e10f8a 0x3f40d5865709de))) (q (q (w 0xb8c001812901de 0xf1c1f1400381e2 0x1f1400180470f86 0xb8407780fd0356) (w 0x3c4094813905c6 0x83c10981f08007 0x180c01e80ea808f 0x1264023844306f2)) (q (w 0x102431b40ef8006 0x102420185a481fb 0x1f1401e85fb0c6e 0xb520adc00305c2) (w 0x15740ad41f18266 0x1c1c00180ef0c06 0x16dc45588e481df 0x56e3328b0f0bc6)))) (q (q (q (w 0x1b3c25d80c90dcd 0x56c1a0801d0876 0x7dc33282e10f8a 0x195c210849911b2) (w 0x16c4085876d0f9a 0x1f744e987070372 0x2af43a3847a82b7 0x2b4210ac5b10cca)) (q (w 0x36410a421d8cd6 0x1f5c23484131376 0x3bc3ee89d302b6 0x1db43e680030cae) (w 0x11a462f87d681b3 0x11343ee849d0812 0x19342c185490fa2 0x231c33f81c517b6))) (q (q (w 0x36404d85ab03fa 0x36600184430cae 0x23bc324844b0d01 0x16ac0fe858f0b16) (w 0x134c3ea40ef8cae 0xf441685410942 0x13a43e581b90b6e 0x195c341868105de)) (q (w 0x12640ad80d901de 0x71632480030fae 0xe3c1fc855d0021 0x111c0dc8c510a72) (w 0x13a43e5841b088a 0x1a0417782f70c9e 0x16d43328683038a 0x3bc02387d108e6))))) (q (q (q (q (w 0x195c3eb849902b6 0x11e06c87cd0006 0x1f143e581b90019 0x199434182e105de) (w 0x11c06c80030cae 0x3660cc8622808f 0x23ec17482d10c45 0x1c1c0dc82e10f8a)) (q (w 0x1f1c00180470f86 0x3be2e18c94808f 0x4640bf855d0655 0x83c35982cd0092) (w 0x312c1748c510f9a 0x1e7a0adc7c70f4a 0xba40bf81998b6e 0x34c070815b0f86))) (q (q (w 0xbdc3b682f5010e 0x1f1c57487cb1896 0x11c3d280f908ea 0x7a43b441c58006) (w 0x88412d4215844e 0x8c414282150c42 0x69c05082e10f8a 0xabc0cc88250652)) (q (w 0x71408c80410b6e 0x34c070815b0f86 0xbdc17a81f5010e 0x312c62887cb05d2) (w 0x3e423a87c715d2 0xc3b680470f4a 0x150c46b8510808f 0x22e41968623081e)))) (q (q (q (w 0x3862db84db0366 0x3840adcbcf0c51 0xc070c4db0366 0x151a0e2c6790886) (w 0x222a10ac4970812 0x16dc0d9862302b6 0x4c4288854284c3 0x9840a78095081e)) (q (w 0x110c33c85b70366 0xa4e207862284c3 0x128a130c00304c1 0xaee2a185410812) (w 0x282168c40b0141 0xe220d2c1b7034a 0x2321b9c3cd0792 0x1714417408d8916))) (q (q (w 0x16e02d8b708703 0x3121c7cb651055 0x127444c43c7881e 0xde40be43c980ce) (w 0xf262e483c887a7 0xcba1f1c48b08b9 0x26a1f8c5b7113a 0x107a1d0c3a1091a)) (q (w 0x25ea1fec0cd01f2 0x574396440b8682 0x19b453a8bc7015e 0x102429e444589da) (w 0xf3e1e78564888f 0x10e2226c48b0879 0x22742a144398916 0x852236c69b0c26)))))) (q (q (q (q (q (w 0x128e2db81b309b6 0xc9a252c5b71015 0x69c31445398c52 0x15762db832b0652) (w 0x222a2bfc5b514f1 0x18a4196459f8c52 0x2ebc2a98ac48b67 0x154e4a082b90396)) (q (w 0x1f8a2eac4cf14d1 0x16842e2803d11fe 0x195c15c81c70af6 0x173c2e885e31002) (w 0x25b22ebc5e5102a 0x103c201850b8a16 0x11b6280846d0c26 0x1ffa325c03d0ae1))) (q (q (w 0xbdc27c45d78bae 0x1ffa27cc6810d06 0x210232dc80907ba 0x1ffc15c8675038e) (w 0xac640a85e30562 0x206408586ed0545 0x3540478c6c8cd7 0x195c4028773086a)) (q (w 0x16c42aa88010842 0x42c15185b71022 0x1024248854681ab 0x1f140d982d718da) (w 0x16dc06a84bb09a2 0x2a442aa810b0546 0x183206ac8110b62 0x195c4c282d78b72)))) (q (q (q (w 0x284a336c5b11522 0x3544ef80f91652 0x127c32b85610cda 0x19ac2ea83a90e4e) (w 0x3563b988051002 0x28a415c818905cd 0x2f44263834f0ac6 0x3541d68711024a)) (q (w 0xeb62ea88050ac2 0x248c1d684a50cb5 0x201406a87e30ac2 0x42c15181250bc6) (w 0x100c4b640d58baa 0x1f140d98ba30a86 0x13a425d84d10b6e 0x195c340843517a2))) (q (q (w 0xeb608582a31002 0x10d440884bb08d9 0x42c151869b08d6 0xd041d6881917a2) (w 0x173433385cf0bae 0xeb401c80d4875b 0xb1c0dc8a1681ab 0xb643f188031246)) (q (w 0x1ea43ff869913a6 0xe42ea856101aa 0x166a1d6c8051032 0x7dc10087e3019e) (w 0x1ab45a3880103ea 0x105c40886d91012 0xea42b08347069e 0x17545e889db115a))))) (q (q (q (q (w 0x195c40287730072 0x131c40c80d51002 0x6e4198434f875a 0x248c6368bd10b6e) (w 0x21440187a9058e 0x20142ea85610aaa 0xd3c21080d50072 0x7d420b8b46875b)) (q (w 0x129434f813913b6 0x1ea42f18923075a 0x21440183a90db2 0x20142ea85610aaa) (w 0x35440086570072 0x8ba1d6c34f0842 0x1dcc26389db082e 0x16c45488039100a))) (q (q (w 0x2752117c8010cae 0x12ec60e88ad06e2 0x1274008854709d2 0x1c9c32b837f0812) (w 0x105c23d44358752 0x10d44048c6d13ba 0x2a4411785b70372 0x200c1d687e30b62)) (q (w 0x17542b08555010a 0x1dcc1a786650072 0x1ea42108801100a 0x195c327422f81aa) (w 0xfe4607434f9002 0x115c00883ed06da 0x204427c84930e96 0x1dcc2da834f0826)))) (q (q (q (w 0xbdc17a868109d2 0xbbc40181b90b6e 0xd3e40086570d06 0x2024204849d0021) (w 0x200c2db81b9069e 0x1a0434184e905de 0x3543d488010cae 0x173c2e886670756)) (q (w 0x16ac47f434f845e 0x142c15a43ab8cae 0x2ec431b82750806 0x33c413803d0c72) (w 0xd3c40c42758d32 0x20542e685e304ea 0x173c3f183ab0bca 0x9d6400822f0ba2))) (q (q (w 0x9d45e883410ae1 0x20043f183ab007a 0x20542e785d10bc6 0xac413ac22f0bca) (w 0x18e2158c22f0bca 0xabc4c58731043e 0x112210fc69b06f6 0xb8c3e281ab149e)) (q (w 0x200c163821f1032 0x171415887ff05b2 0x178c400865704ea 0x173c33380d50f52) (w 0x35611785e5102a 0xa8c2db82cd0f19 0x2d6426887c5098e 0x13f44b6421f81aa))))))) (q (q (q (q (q (q (w 0x124c2a385410806 0x109440c82611022 0x17343ff87450b6e 0x1f1410f81ad0976) (w 0x20045ac84c709a2 0xa1c10d421f81aa 0xd4c445804d045f 0x231c4d882e90b72)) (q (w 0x2ebc2db81fd0b56 0xae43a2855303b2 0x1f14263877313a6 0xea44fa849f09a2) (w 0x133c4028039043e 0x20043f1866516b2 0x1d120ecc7ff01aa 0x9863ff821f884a))) (q (q (w 0x13443e281d91032 0x25f20ecc0d516b2 0x6b43e242758c52 0x2d6425d84d10a82) (w 0x140437682a30926 0x200a151c69901aa 0x1a6450242b19402 0xad60ec82b1055e)) (q (w 0x22b425d894f0575 0x108440082b50f52 0xad615188110d32 0x184c3d484e90ba5) (w 0xac415a889d0372 0x195c15188110826 0x13443a942a39002 0x150a15ac1b30f8a)))) (q (q (q (w 0xba44fd84e90526 0x1d4c25d832d0527 0x16dc15788010cae 0x20640ec80d5056a) (w 0x35435582b10546 0x5400d821881ab 0x766615847a802b 0xea2151c64d082e)) (q (w 0x1f12158c6670cd2 0x1ffc06a80e9043e 0x178c2f0421f9032 0x8d430885b70e0a) (w 0x188c050896d065a 0x1d443148bb700f6 0x5540a78131025e 0x1d1450081ab020e))) (q (q (w 0x1f1407287a90cca 0x87c3ff80d501d2 0x129c280837881ab 0x1a64067833f0d2a) (w 0xb8c13087c481d3 0x98623e80d4843f 0x1ffa15ac5b71005 0x136c15dc7c505c6)) (q (w 0x118c21e434f8906 0xacc062434f869e 0x71440c41b5836a 0xb8c10f87450f8a) (w 0xd4e40881c59002 0x13a42d6437b9732 0xdee1bd87fe875b 0xe9a21ac0f9165d))))) (q (q (q (q (w 0x7141ba44498df2 0x1cfc3598725170a 0x2d5c0c98aa703ee 0x1f8c451804f16da) (w 0x16bc1a788050ee6 0x71640a880110de 0x20641d182b1178d 0x87c0e8818f0a3a)) (q (w 0x20143b982b90236 0x200407a886f0cae 0x2064438852288d7 0x87c2f286710cea) (w 0x1dcc0e8854d0ace 0x1b0a236c8010cae 0x20645e384ed0e82 0x1abc1d182b1043e))) (q (q (w 0x11ac086846d0d5a 0x1084402877301ea 0x195c43785af069e 0x2dec365446b9002) (w 0x132c3a0864f0ace 0x5ca236c6650ea6 0x44e437804b0226 0x2b2c33b85eb0861)) (q (w 0x16543028b7e82e7 0x10740b984cb0a36 0x199410285490c9e 0xfbc04886b10df6) (w 0x454625848504de 0x25dc07a881705b2 0x120c32b800901a6 0x12fc33a846c84df)))) (q (q (q (w 0xfd41008c5088db 0x44c3b1873f08d6 0x27ec5bf83ef07d6 0x2bc2908523178e) (w 0x19dc0ae85eb10e2 0xc332846d1596 0x120c32b886f0b5e 0x15540e2820f04de)) (q (w 0x20144008261101e 0x61434141138ee6 0x71632b899505ea 0x2020bac17506d5) (w 0x109440c40818042 0x123c40088110006 0x2d4040426f8932 0x53c0a5832709be))) (q (q (w 0x1ffc4008c4b05d2 0x48c079812702e2 0x14e2040c1ab04de 0x20043ff8c4b05d2) (w 0x9bc091810301e6 0x1d42040c0810356 0x2d6137843f004a 0x16ec1ec836d0691)) (q (w 0x314417481f503fa 0x11bc00188191896 0x1a5a091c8010cae 0x26541aa434987b2) (w 0x20643a982f706e6 0x20242da89e90692 0x1dcc1b6837708aa 0xba440085cd100a)))))) (q (q (q (q (q (w 0x115c2dd850e8693 0x7d40fd81fd0692 0x20444008c4b18a2 0x20221a4c0f30246) (w 0xd241a78bab0b02 0x3cc09188110206 0x137c4b680b50242 0x4dc40084db09ae)) (q (w 0x9bc0d5810b061a 0x2043ff82c70fc6 0x12ec1bd408186f6 0x11e406a40818102) (w 0x40e0928084816b 0xd4400e80190235 0x57c27981668033 0x63c156412381ee))) (q (q (w 0xfac1d386fd0e7e 0x9be628893302c2 0x20ea0c2c2eb0309 0x11a406a42ad892e) (w 0xb5e39f82d68693 0x18e21a7c64d0fe1 0xb421b5c9230b92 0x22742a085470a0a)) (q (w 0xd64109857085a3 0xb0c17e83ba8427 0x9b439f8273039a 0x27544bb83710e4a) (w 0x16c432b81fd04ee 0x60c17b812284db 0x60e103883c8247 0xad21bdc10711a9)))) (q (q (q (w 0x2bdc3a842b59402 0xad405a880f08ab 0x1ea41bd87fe856b 0x280405a80d50902) (w 0xad422a880f0576 0x123406a880e816b 0x204205ac0b508c6 0xd4a06ac0b50692)) (q (w 0x1ffc06a880f016a 0x159c2658740816b 0x35615b80d31506 0x28c15ac6230ab9) (w 0x203c040820f059a 0x2024500880304c2 0x15721a4c2bb016a 0x10cc1a4860d05d2))) (q (q (w 0x195c402820f059a 0x1ffc40080810f52 0x9844078a011006 0xd2615d80b51012) (w 0x27ec24584e91025 0x206407082e90c46 0x195c2db821f0332 0x200c0d987ff1002)) (q (w 0x98440784db1402 0x1f8c15d80b51012 0x2f543a840e18692 0x2d44048261101e) (w 0x44c10f88188693 0x203c04087a9102a 0x200c05a880904c2 0x3843ff82bb1402))))) (q (q (q (q (w 0x71c0c987e281c3 0x25e42bc85c5007a 0x200c04087a90be6 0x1d441b288011402) (w 0xd2426f84d712da 0x2024130880f0576 0x20aa040c0e1016a 0x20fa05ac81b01e2)) (q (w 0x206a070c8a50272 0x102c5e840f181e2 0x131c15c81c716b2 0x9cc533411388f2) (w 0x105c20a87948273 0x12f4216421f885a 0xaee2768af884c3 0x10b21a4c48b08ad))) (q (q (w 0x2f1c39e435388ca 0xaac040437b815e 0x1f1c01687928557 0x2082016c2df1402) (w 0xaa4040440b89ce 0x119609287aa88ab 0xc0c348446b9052 0x466056811888db)) (q (w 0x202253c4dd12cd 0x2bc1f544238846 0xd6c60f43eb978e 0x120441484630876) (w 0x309a1adc4891046 0x20a4243835b09b6 0x168c3ed435b8902 0x13e64788564897b)))) (q (q (q (w 0x152445885e30cee 0xb940408869059a 0x128c14b87c70c52 0x19942db84090fb6) (w 0x121c231810b097a 0x11d441584891046 0xd6c40e84811052 0x1224411846318b6)) (q (w 0x4f2251c4811052 0x207425188330b22 0x11d4415848706b6 0x208a1adc4891046) (w 0x42251c82f0b5e 0x125c23541a5834a 0xb7440e446b893a 0x6e42c8832e897b))) (q (q (w 0x1ad4270450b858e 0x28229cc3b10a47 0x25c105455392a6 0x18fc1eb84110de6) (w 0x166e0f5808087af 0x19822d6c00f14a9 0x12cc00845bb8812 0x102424e86d30b76)) (q (w 0x3e458f82ec8b9f 0x1746170882885db 0x13cc24189e907dd 0x57c0ac81668ba7) (w 0x56627982f7158e 0xa742748a430c7d 0x57e06785590f6e 0x59e26d8ab30ecd)))))))) (q (q (q (q (q (q (q (w 0x22a4083815102d9 0x20442d81b302ce 0x59e17187dd05c2 0x5442f1878502d9) (w 0x11022acc1070e0a 0x8c40a1889b0ed6 0x94612886db0ef2 0x9461288c9910b5)) (q (w 0xd120f8c30103e1 0x6920f5c5c703d6 0x194c0ca41a58812 0xd162698966832b) (w 0x20205bc0b70101 0x21cc05045d78bf6 0xd3450a8abc8c1b 0x18de52c8080869b))) (q (q (w 0x196e20482110da5 0x17242e081c700c9 0x25c04e81bc80cb 0x1994480812c8b83) (w 0x91412082168cc3 0x19a62db832c8ccf 0xb64335c5590101 0xb8c17087a51702)) (q (w 0x17ec60387b08cdb 0x1ee43d582e10102 0xeac32487ab0cda 0x1e942db87bc8cdb) (w 0x2e0417082e30102 0x19b43d5820f059a 0x19b413b87be8cdb 0xc9c1438ada8cdb)))) (q (q (q (w 0x22a4395825106e2 0x1f740b3855911a2 0x10cc324855110b6 0x26d41d582770b1e) (w 0xba401980f901ea 0x16ac32b88c71756 0x20417182d903fa 0x19b410782cd05c2)) (q (w 0x2ad413483a282cf 0x436087810d002a 0x43e56d8a7f15d9 0x59c128c277105d) (w 0x15660488aae82cf 0x2b44d2801503cd 0x156418989a483cf 0x64c44881e7021a))) (q (q (w 0x3dc01981fd0b56 0x54556410d84d2 0x1cac39f83ef0086 0x3dc08683710e4a) (w 0x7f4019810f04d2 0x170c1cf410d8b56 0x19ee2318aa50812 0x19ec07783e310f9)) (q (w 0xfbc00980a300d2 0xdc4392872b0e7e 0x9a408684630912 0x3dc2a8836d021e) (w 0x163c463803301e6 0x25dc47789b50756 0x7f42d5820f0cae 0x1a633681670aaa))))) (q (q (q (q (w 0x231c0b385550219 0x163c4bb83ab0aa2 0x26d45948069090e 0x16ac477866d0cae) (w 0x9dc64c406983fa 0xdc404f859481df 0xbec39680030576 0x1cac38c882f05c6)) (q (w 0x1a408583ef07da 0xcc32b858f136a 0x231c0fe88ef02c2 0x9dc1d5854f0b56) (w 0x10943ee410d81de 0x22ec417885b05c6 0xedc44d410f85ea 0x1f743b380791876))) (q (q (w 0x71c41782e31146 0x43c08680a305fa 0x231c0fe8069041e 0x9dc077885b0b56) (w 0x13a4118855281df 0x1e04125810d96fe 0x1a432b81ab159a 0xba40fe88ef01e6)) (q (w 0x17ec154825b118e 0x301c3b4410f81de 0x8c43a4800d0fae 0x147c154825b021e) (w 0x3bc2fd806905c6 0x123c2168828821f 0x1584274812d079a 0xc15d8b7f1056)))) (q (q (q (w 0xcb433b869b1066 0x8c43e38749099a 0x9dc32b89b500d2 0xeac2a7864d0c92) (w 0x96c2d588c705d2 0x3bc04085fb0552 0x1e04086883282cf 0x96c0b381ab159a)) (q (w 0x3cc03486570552 0x231c17481fd11de 0x207407780810bf6 0x1562086c081021e) (w 0x43e10b82fd04d2 0xcc08781c70219 0x231c0fe88ef02c2 0x104117410d8b56))) (q (q (w 0x4340e98792821f 0x20a42478c0c82cf 0x1934034882b13b6 0x4340e980ef0756) (w 0x7f447780c702ce 0x26d4034810b15de 0x16ac47780330cae 0x7541d5855103fa)) (q (w 0x2ce40294167821a 0x3ec225873f0d76 0x42c0ea81670592 0x195c2c789b500d2) (w 0xeac2a888ef0066 0x16ac0fe810d0f32 0x58401986b080a7 0x85c13482fd11de)))))) (q (q (q (q (q (w 0x16ac46381fd00a6 0xe0c26583d082cf 0x1a041b8843113ee 0x1cac0b380030576) (w 0x9a4120823f07de 0x1e64029821705fa 0x195c2c789b5021a 0x7f447781610066)) (q (w 0x153c32485ab118e 0xa6c29340538756 0x4343948370821b 0x13630e80ab009a) (w 0xdc41c2830f0435 0xfbc3a5872b021a 0x16ac188804d07da 0xbbc0b0803303fa))) (q (q (w 0x23bc32b858f05d6 0x16ac463805303fa 0x1ab459c83a6809b 0x2daa086ca7f0436) (w 0x434147831307d2 0x13416480fb0896 0x5842a8805305d6 0xeac2c788c70066)) (q (w 0x16ac32b88ef136a 0x71c432404d83fa 0x2294442882b0572 0x31c13b8479115e) (w 0xdc439586dd168e 0x1a408584830b1e 0x23bc026846f0cae 0x1172029c1fd0b56)))) (q (q (q (w 0x23bc2c780f306da 0x118c02981fd0b56 0x2a2026c657009a 0x163a029c1db002a) (w 0x20ac41180a986de 0x1f2c46a884e81f7 0x6e4472410d820e 0x1a417182d9021a)) (q (w 0xba40fe80a9009a 0x20432b85ab118e 0x43c320410d85c2 0x127420485c3073e) (w 0x2042fd810d1106 0x2a4026806905c2 0x43e32b85ab03fa 0x1924225868113cd))) (q (q (w 0x1a645d583ab0b1e 0x7f42d586570b6e 0x4344544167809a 0xeac2a48167021e) (w 0x216c48b88e4821b 0x216c2db804d00d2 0x231c13b82e905b2 0x1a424e840918be)) (q (w 0x3b4446410f809a 0x3b62db8699109e 0x3b446382e911c9 0x2a416c884f0372) (w 0x13432b85ab03fa 0x2a6086810f00d2 0x2a605482e10101 0x215c0dc85b711c9))))) (q (q (q (q (w 0x1a446382e905b2 0x2a41708081009a 0x3b641580a98136 0x20a2086c0a904a1) (w 0x317c25d83411492 0x127420485bb072e 0x15542db80fb1222 0x7f42d58657021a)) (q (w 0x2a404d804d00d2 0xb407d40ed81da 0x7f42d58657103a 0x94407680a900d2) (w 0x136c21e402d8152 0x6e42db85b28153 0x140c34082d910be 0x4b432484e90a02))) (q (q (w 0x195c46382e90756 0x1a4026802d0926 0x20cc34c888081db 0xb446382e905de) (w 0x16da07dc0ed009a 0x195c330410d809a 0x1a4026802d0926 0x1a4440883280d3)) (q (w 0x3b401688c705d2 0x3ec40e810d009a 0x1b74218402d81da 0x1f62034c4150302) (w 0x222c076c7a501f2 0x1a5428085050dae 0x132c55c40fb8b22 0xcec2c6410d93ae)))) (q (q (q (w 0x2b410d410f866e 0x1eaa056c72d014e 0x2ecc457412d86b6 0x140c13a868482cf) (w 0x279a0c0c5b709d2 0x1c7c354422f8496 0x8fe1bb80670522 0x274a125c2590101)) (q (w 0x25044c881fd00a6 0x58e0b2816280a7 0x59613882731265 0xca2118c2310101) (w 0xa6404042518606 0x2fc2138c2e104b3 0x5c514427580f6 0x39415c84c70e6e))) (q (q (w 0xa6e0fa86f28533 0xe9a154c04f0f31 0xa3414486ad123a 0x2b6c49f81d5075e) (w 0x7f402781931122 0xe8c14687328513 0x75413982c301ee 0x3de0e481fd12ee)) (q (w 0xaf42c680f906e1 0x1cfc39280f717ea 0x7f44bb81d50392 0x10c1dd82c281ef) (w 0x86417e8ac30087 0xb4240828901ee 0x195c0fe85ab12ee 0x131c2718bd081ef))))))) (q (q (q (q (q (q (w 0x75615380808393 0x202144c2a50101 0x7a404041ef83de 0xa362fe808083d3) (w 0x202152c5f50101 0x96c040426384c6 0xa9e2ff808084b7 0x20203bc0770101)) (q (w 0x97c040407d80fa 0x97612e808084bf 0x20211bc239046d 0x1e404042a18542) (w 0xb262fb808080f3 0x202119c2330101 0x954040424d849a 0x1ce039808084ab))) (q (q (w 0x20203ac0750101 0x139c04042eb8d8a 0xc4611c86a6861f 0x2020b6c16d0101) (w 0x23f4040431390ee 0xc7618e8080866f 0x20219dc6d70101 0x201c040438391f6)) (q (w 0xe7e4728080870b 0x2021d5c23915d5 0x2f9c04043af96e6 0xeee4108080876f) (w 0x2021e6c7090101 0x165c04043d187e6 0xfa64a8808087c7 0x28021f9c2390e89)))) (q (q (q (w 0x169c040444b8472 0x10ae215808089c7 0x202273c5450101 0x1fac04044c5898a) (w 0x11de23b80808a07 0x1f02293c7790101 0x2b5404045458472 0x154e55980808a9f)) (q (w 0x20201fc03f0101 0x34040458f8b7e 0x165e2ce8080801b 0x2022cec7850101) (w 0x12c4040405980b2 0xa5614a80808963 0x20211cc2390dd9 0x54404045a78f3a))) (q (q (w 0x16fe33e808082a3 0x2022facc070101 0x21a404045f79162 0x17f644380808bf7) (w 0x2022ffc8a10101 0x102c040405b80b6 0x7ae0f580808817 0x307a040c0fb0101)) (q (w 0x6442dc40fb801e 0x20fc09287ac8c3b 0x35c2174661906a 0x11f423d40d7882e) (w 0x2f02336c5b1068e 0x8bc419467b8b8a 0x32606486c68cfb 0x8a2206c40d13c9))))) (q (q (q (q (w 0x107c1d442298416 0x4c41e886b4883f 0xcac3ef875c87a3 0x1a9e1468a568d13) (w 0x132631181bb0991 0x1aa624584d30879 0x23aa355c23104b5 0x7f446d46b98806)) (q (w 0x147a136c5b104da 0xb3412846bb9916 0x10a362c20f0216 0x2b0c10c82fd0062) (w 0x16ac0fe8657021e 0xdc4ea879a8087 0x19f434d86c4806f 0x1f40aa46c588aa))) (q (q (w 0xa344e185268d9f 0x340d5859d054a 0x96a293c2e108aa 0x1c142f1825f004e) (w 0xc3ec8b990fae 0x1ad411786190cca 0xc3425b84b50c26 0xb540dc82e308aa)) (q (w 0xb843a4823105fe 0x8c417f82d5026a 0x68e17087490346 0xd043ec848f0875) (w 0x8bc58787d7008e 0x1f0c34d85b1001a 0x186422a824f065a 0x1f742f1830d0346)))) (q (q (q (w 0x167617182e10bae 0x1f643eb848f0a25 0x8bc3328047001a 0x68c30c82e90606) (w 0x144e171830d05c2 0x10fc5bc8c4904c5 0x123c3b48c0d189e 0x8bc3eb80470fb2)) (q (w 0x1154196869b001a 0xc3417081a30c32 0x2ed411746d185c6 0x1a6c2f1859d0da7) (w 0x68c289832d0da2 0x18320d1c2e108aa 0x1ad409f85138a06 0x142428941338266))) (q (q (w 0xb5425c82550d6a 0x35415c81c70266 0x10f424687d10b5e 0x4a4166886f0fb2) (w 0x12a42eb87dd0eda 0x343eb8633064e 0x12ec152828d0faa 0x68c3d285b70ea6)) (q (w 0xcb434d822f0bc6 0x4a617182e108aa 0x4ce2d880d513a5 0xb8c18681290c31) (w 0xca431783ae8253 0x4e41d1413f88aa 0x15242de811503a2 0x168419f80d50d92)))))) (q (q (q (q (q (w 0x3b21d7c4871282 0x82c22c8c5108c2 0xebc31f805903ea 0x28c060813f0646) (w 0x5a421384b7037a 0x178c3b687cd08aa 0x21bc18686190952 0x4a40bf85d70fba)) (q (w 0xa343ea81a30f4a 0x109e17082a505c6 0x8bc23086651201 0x57c301845901da) (w 0x7d4105863f18a2 0x4fc02c81050646 0x11544a080950182 0x5fc243830d0c32))) (q (q (w 0xb8c0d187a50252 0x211c369405985c2 0xa343ea85e30972 0x30617082a505c6) (w 0x6f405183af00b1 0x1f3421380c102de 0x186425485e30eda 0x175c3ee886f061a)) (q (w 0x68c3d2812902fe 0xa94171828d0faa 0x4a40d185c105c2 0x1f6424888cc80b3) (w 0x19f41ee80470fa2 0x12d42208b690fae 0x140c16a80290042 0x7a402c889d0462)))) (q (q (q (w 0x175c3ee81a30f4a 0xb84152828d0faa 0xb8c18686190252 0x1f0c099855c80b3) (w 0x12a42f1876d059a 0x21bc152828d0faa 0x1e9417085d70fba 0x1ad2060c2e30346)) (q (w 0xa343ea80c100b2 0x16617082e3054a 0xfac02e84e510e1 0x2504243815d093e) (w 0x9bc100860a80bb 0x24439f82f90ec2 0xaec13983eb015e 0x57402e86e109da))) (q (q (w 0x1a0a02ec941090e 0xe241ba86090272 0x64428e80551572 0x45c35f872507d6) (w 0x3340b9849f022a 0x158c327841b083a 0x2d5c15c855b0abe 0x25040ae805d01a6)) (q (w 0x19d43b687cd05c2 0x121c2f585e50ce2 0x99c2ac405585c6 0x3061ff857f15ca) (w 0xb6417181a30f95 0x1f22094c7a5020b 0x2612099c2e9118e 0x1e94040848101ca))))) (q (q (q (q (w 0x5940b086b10346 0xb45d588c70c06 0xc343b687e10f92 0x1572040c7c30266) (w 0x68c3d282cd164a 0x231c33f800d02fe 0x1f0c09987c9005a 0x16412d40818102)) (q (w 0xbfc11882b9038e 0x68c3d280e50542 0xa6444e413f8102 0x5fc0d187a5027e) (w 0xb84040820f04b2 0x16dc2dd40818f8e 0x2060408c60827f 0x274a0afc2891015))) (q (q (w 0x1f7409481bd81ca 0x4a62728128845f 0x16dc05b883704c5 0x3943e5811308aa) (w 0x175c08287a5024a 0x4a40e381d30846 0x2de040822f007a 0x1f1a089c1d713fd)) (q (w 0x103c15a40b7816e 0xfc2094c5b70c7e 0x180c20c868305d2 0xcfc09486510cca) (w 0x2dc3e182af0102 0x106411884ea8253 0x9c418d889d03a7 0x20409487c705c2)))) (q (q (q (w 0x4a605b87c3055e 0x8be14c817f02d9 0xc3409487c705c2 0x2de05b87c3055e) (w 0x2dc3d281a30f8d 0x4a634d846c816f 0x20405b87e1019e 0x2de08287c68103)) (q (w 0x2043e581250f4a 0x68e282833a8103 0x96618185910a89 0x227434981a314a5) (w 0x7aa0d1c3030b22 0x175c2ba41eb8542 0x9be2f1825a84cf 0x1f5a138c2e10f8d))) (q (q (w 0x2eaa14cc0810d42 0x2e3c3e142b581da 0x84c1ac87c9056a 0xa642eb80810fae) (w 0x1f5c1ac843f091a 0x1da2109c2710102 0x15d20f7c27103de 0xd042bc41938326)) (q (w 0xe8a14cc6b31712 0x24cc628826903ce 0x64c0e582990436 0x1f343b68433154e) (w 0x13c2da84830aaa 0x34c07a89988327 0x9c43d287c90326 0x4140f782130fa2))))))))) (q (q (q (q (q (q (q (q (w 0x79e13885d68327 0x64e0f381930f8d 0x7bc0f3c5c50ae5 0x9c42eb81930f86) (w 0x9642cc81a28327 0x68e0c98c610b22 0x1f642f188ed0871 0x1da402385f506ca)) (q (w 0x64c04087d70f92 0xb840d187e10cca 0x13242ae41a38f8e 0x27ec3f041ef8b6e) (w 0x84e63082e90606 0xe7c12cc1b90599 0x7bc3e185b70266 0x68c138819318c2))) (q (q (w 0x4cc2cd81e68267 0x112099c2710bae 0xcb2046c08d027a 0x964196413d913a) (w 0x318434d83030aba 0x33c34a4193841e 0x18a45d986470a0a 0x1f740c984550566)) (q (w 0x64e630869b0266 0x1f6461b84970201 0x180c0678195011a 0x1f5c3098695113a) (w 0x1a6c09987dd0102 0x22d4168408d98c2 0x1a6c24b8409116e 0x40461b80e88203)))) (q (q (q (w 0x1f64076847508a6 0x23427484ff0a02 0x2043eb850b0f4a 0x1f0c15787c90cae) (w 0x31841818c610326 0x3a61818c60811b 0x3182080c84718c1 0x88413141938472)) (q (w 0x94414682ab00ee 0x141c3c487d50326 0x1a6c07488cf0202 0xe7a03bcc61055e) (w 0x2ecc24683990172 0x178c1a0864104ae 0x1f5c4338a331236 0xacc03b87c30102))) (q (q (w 0x2e1c3ea8789080e 0x180c0ca836d119e 0x318434d880d0d22 0xc0c3e381330fba) (w 0x4a4630407798c2 0x45406986ac8173 0x1ac417d81910e2e 0x21bc03280a102ae)) (q (w 0x1a7c3d280ed13a2 0x80c10087c3055e 0xc343e6876d04ee 0x11bc630869b0cf2) (w 0x65461b8617011a 0x19542a4858b03ea 0x168c30180770fb2 0x4cc3ee80b9019e))))) (q (q (q (q (w 0xb32032c7c90f8e 0xd7203bc20f016e 0x4143d2843300aa 0xc340f787c703b6) (w 0x4cc3ee85b118c2 0x2043eb80650fc2 0xff410e407780ee 0x41433a87a5021a)) (q (w 0x2043e686e102e6 0xfbc62581330fba 0xba43418165074e 0x84c0b1876d0cca) (w 0x1f2403287e10ca2 0x23663086230146 0x16dc24581bb1125 0x13a402387d9011a))) (q (q (w 0x1f5c31182130f92 0x1f843288c610102 0x2de412d408d80ca 0x227402c82311016) (w 0x4cc2db848b0332 0x234630827108aa 0x1f6403b87c30f8e 0x1f5c03287e1008e)) (q (w 0x2c4c33b40778102 0x1994630830d00aa 0x1f7443780810fae 0x1943f087c70266) (w 0x2e605b87a500ee 0xae40e38c8d04c5 0x19dc4eb80d50976 0x1f442d7805900aa)))) (q (q (q (w 0x1e9443780b9091a 0x11c3ec8077016e 0xc3404087d70eda 0x1f8433281330fba) (w 0x3184138845500ca 0x11e3e487c7011a 0x16dc02ac89d073d 0x19616387e480b3)) (q (w 0x11a03bc2df008d 0xb9402340818366 0x10b40ee82a2811b 0x11a05bc4c70392) (w 0x2a7c62840b989b6 0x3a60e581f70572 0x422054c0a90e0d 0x3b60b882d502ee))) (q (q (w 0x11a080c0a30c45 0x22f433e410d835a 0x55e2468b948267 0x7120b1c62305a9) (w 0x18443b8417787fe 0x68e170881c8327 0x72e15281c98896 0x72a0f3c1e90a05)) (q (w 0x8d40c985e10356 0x147c3f441938ee2 0x87603c81e68427 0x1102110c9411515) (w 0x1a74007836109be 0x313c44f848f06fa 0x674085867d010a 0x102a042c193035a)))))) (q (q (q (q (q (w 0x1ec128c44b0462 0x1dc40ce8193001e 0x64c22583d08327 0x52425982508327) (w 0x1dc430b83e70326 0x216042819d0352 0x214225807909c5 0x6ac09b8213033a)) (q (w 0x8740d581c8810b 0x92a042c771010a 0x30ec205829503d2 0x5540a584b505a6) (w 0x20720a4c079010a 0xb3c5be419397f2 0x1692128c68b043b 0x10f2134c57106c6))) (q (q (w 0x522138c4db0932 0xb840a442958346 0xbdc25d83548533 0x19944fd814f178e) (w 0x120c11c867d02ea 0x20a41108c4f1046 0x42c14c87771036 0xa542748149026e)) (q (w 0x109433e4239810a 0x192409c86428547 0x2a6c1aa8bc70c12 0x12cc03d84e08557) (w 0x5d215ac14f0296 0x8e421082b5084a 0x2eda0bac085052a 0x9e40508c130a56)))) (q (q (q (w 0x1644084888b08da 0x21412885010a0a 0x482084c175052a 0x860bc8c3b0042) (w 0x17842f187530cf9 0x284445823504f2 0x3c25d8c130c46 0x6d211cc4d509ba)) (q (w 0xcb408e862300e2 0x188a08ec62903de 0x47411c41b5843a 0x14b4295852f0042) (w 0x21414a810902ea 0x4bc2db859e8043 0x5d40da8021029e 0x522010c085052a))) (q (q (w 0x84084c30d0392 0x47664984408043 0x5d6128860f0d2d 0x9e40168065064d) (w 0x31210ec6030782 0x138429d811f0642 0xed402b8071176e 0x87440d4057877e)) (q (w 0x15c0da86a50532 0x21408481a309f6 0x16ca02bc1490622 0xc4404281b509f6) (w 0x4240d180570292 0x44c41740578292 0x18d40d285a51046 0x41c35280650bba))))) (q (q (q (q (w 0x52400885410186 0xcb41da81090042 0x1c604281b50656 0x1944158bdb1045) (w 0xde40be82e11036 0xa7c0388493093a 0xcac163861f00ae 0x19f40d181b5065a)) (q (w 0x524010810902ea 0x1c60a485d1010a 0xcb403884e102b5 0xefc1da81a3036a) (w 0x1c604281490212 0x30e33287050ba1 0x53c16985e10bc6 0x19f41df83b509c2))) (q (q (w 0x2140a4802102ea 0x16dc40e405780ae 0xb8402b80710212 0xb843f240578292) (w 0x55403d800e80e3 0x19fc463407b9746 0x1360ac804d0556 0x87c0fe83410c95)) (q (w 0x9a2089ca97042e 0x44c2d085ab0b26 0x17a42f78245105e 0x20ac2f185ed0482) (w 0x4c23c80030e0a 0x20a440d8777103e 0x129a009c67d0cca 0xa643f2801309aa)))) (q (q (q (w 0x4240a48193049e 0x8402b807b0976 0x211c0c94013810a 0x21402b807b0212) (w 0x64a009c0210026 0x15c03d8013036a 0x4e0848021010a 0x2eec00181670fed)) (q (w 0x9ec1bc857902fa 0xb5424785dd0bbe 0x9c0148147087e 0x47434e8275001e) (w 0x68c0da824f0cfa 0x4240098c4f04e2 0x9e04281490042 0x2ee2014c2e11055))) (q (q (w 0x278c014c0290006 0x313c170882280af 0x14a4053872c80f7 0xbd41aa89f70716) (w 0x1b5454d82c102b2 0xdb45dc807b0906 0x48407980ed1196 0x15c1a08025086e)) (q (w 0x19f4013814b05a6 0x3c2e681370216 0x47425d869d04ea 0x42400982710442) (w 0x4e0a480850042 0x4240d181b5108d 0x4c04280210292 0x1e0c00182a28027))))))) (q (q (q (q (q (q (w 0xcf43c3843f091e 0x5b2010c0130f9e 0xc3408382e102a2 0x1e4c0d58021004f) (w 0x307c52240218026 0x9a010c0130042 0x1e4c1388787035a 0x1e4c19980130042)) (q (w 0x19438e40138026 0x152c2f385668043 0x15e0dc8a04804f 0x1fea03dc2e31035) (w 0x20a2042c5a30b56 0x214a053c0df01ba 0x2f4c41140dd8902 0x69c59340ed905e))) (q (q (w 0xe7c02c888b046a 0xacc31e410988aa 0x227401f4113881e 0x2bdc3c1411d8462) (w 0x21f42c883031102 0x42c181888101ba 0x121c2c8847508c6 0x42c16c812c81bb)) (q (w 0x11c0d986ce823f 0x4b426c82e305c2 0x51e552810b090e 0x47e0a3811f109d) (w 0x1d320a3c2e3008d 0xb8402381b30aa6 0x121c16c884f05c6 0x1da0a4c10b025a)))) (q (q (q (w 0x2a940a4807789b6 0x16fc0844151890e 0x16dc33b82e50bc6 0x47c2698c450976) (w 0x2a940a484db008e 0x19f43328651090e 0x3760a8884f01ba 0xb8c084c013008d)) (q (w 0x47e41180dd0f66 0x2b5a0a4c4d7008d 0x135404641518cca 0x56e3358046811b) (w 0x51a0b3c2e10bad 0xb8c10941478366 0x5f61bc85ca82eb 0xe6a0d6c2c90be9))) (q (q (w 0x149c08241b38742 0x13f400841058216 0x16dc04741b58922 0xc642068682811f) (w 0x11a10ec2e90c46 0x16dc02b415582aa 0xb8c0ad4057855e 0x1d4c2f1811282b7)) (q (w 0x150c34184bb0c06 0x6ec412818105d2 0x199432885b7081e 0x6ee170882e8227) (w 0x8d626785ef0ced 0x51e0dd81470019 0x19940ad41bb97ca 0x2ebc17e415b861a))))) (q (q (q (q (w 0x56c17d86b10e2e 0x231c0b08273014a 0x11e426382e11756 0xb40fe80850376) (w 0xc34107879b10ea 0x4a433e408597ca 0x2ac4170815b014b 0x51c170815b0cfa)) (q (w 0x8fa042cbe5010a 0x140433e41298936 0x25e41ca85ac828f 0xd6420485c318be) (w 0x19f20ddc2ad092e 0x8cc2f042398d32 0xa2419f805a847f 0x9a6171882884a3))) (q (q (w 0x1eaa12ec20d04b9 0x218409282d90026 0x1dea009c2df008e 0xce019803518a2) (w 0x422138c3b50729 0xb2407d410985be 0x13fc33e4275854e 0x9ee424867c84f3)) (q (w 0x49443082750be9 0xa5611982d484eb 0x372081c10310c1 0x170c04540dd8912) (w 0xa6614484768117 0xea071c47f01c5 0xabc252403b807a 0x98620a8260853f)))) (q (q (q (w 0x692034c33900d1 0xcd43fe41a5893a 0x23e3ed808e8547 0x1282153c95f0e0d) (w 0x197c45f42ab807a 0xad6267834c855b 0x117a164c5b70b9d 0x194434042cf85ea)) (q (w 0xbe63318a0e85a3 0x21a17ec5491061 0x2a7410f40879476 0x56632e8158843f) (w 0xfaa176c66305d9 0x1a6c33e42ff82ba 0xc6e346867c8623 0x19f2067c0cf0cf9))) (q (q (w 0x185c33e43218c1e 0xc0e181867c8647 0x19f2199c50d0cf9 0xc1433e43358a0e) (w 0xc1e183867c860b 0x19f2185c30b0cf9 0xf6433e43098612 0xd362c8867c8673)) (q (w 0x19f21acc5050cf9 0x1a4433e435d8d2a 0xd8e349867c86c3 0x19f21bec68f0cf9) (w 0x19e428843898d2e 0x26633c80988717 0x14521cac6790a1d 0x50c02343998cf2)))))) (q (q (q (q (q (w 0x4be09780468287 0x11a0a2c145008d 0x137c02341318262 0x1f603e80468743) (w 0x11a0d5c1ab008d 0x6bc02341a98352 0x1e603c8046835f 0x11a03ac075008d)) (q (w 0x674023419f833e 0xebe26a8046833b 0x11a1dac4dd008d 0x68402341b18362) (w 0x53e0a780468343 0x11a0a9c153008d 0x52c023414d829a 0x4d609b8134808f))) (q (q (w 0x1bda03fc13700fd 0x95c0674137975a 0x33c2a482ac8297 0x52c32043c18c06) (w 0x52e24b85330c7a 0x17fa1e8c32306c1 0xa7464f43d9854a 0x6c41d78542853b)) (q (w 0xfae0d080a087cf 0xd4a062c0750189 0x4c40a743538826 0x101e301835c87e3) (w 0xee607283b90571 0x11740bcc1790729 0x1036274837c872b 0x10ea20ac2e50171)))) (q (q (q (w 0x52421e441b8172 0x126405c843c884b 0x53412682d4884f 0x3f610880fc886f) (w 0x53221cc07502a9 0x322c0d8443d80ea 0x116618583090142 0xcc222fc2111581)) (q (w 0x255a230c2c70356 0x120c1688bc7185e 0x5e430a446d8ca2 0x8dc0f841798f42) (w 0xd820f8c3bf013a 0x33c05242378606 0x11de07d87ec88eb 0x21fa23fc32306b9))) (q (q (w 0xdf41b0852d02f6 0x16dc487417b867e 0x282244c5c90812 0x184250c307060a) (w 0xa0e14180990452 0xcb2240c48116b1 0x1d4c23a44a58606 0x1eca253c5e30976)) (q (w 0xc0a254caa508fa 0x11fc44e44b58e9e 0x259a23fc5b70a62 0xf7c20a82a505c6) (w 0xdf220ac0b909a6 0xb8c1d744b7828e 0x77c267c5fd0993 0x12ec494856d1052))))) (q (q (q (q (w 0xb8426741df8bc6 0x77e0ef83471052 0x189420784a106b9 0x2d0c0dc81470022) (w 0x11cc23e87b9114a 0x8e40ef846301ba 0x132441141df882a 0x77c1ef85db188a)) (q (w 0x1356259837c899f 0x8e41ef84cf188a 0xb7408344cf83be 0x133c152882309af) (w 0x77e20a81df1106 0x2864067817b0fdd 0x8e40ef8c6b0b5e 0xb74253885a82f7))) (q (q (w 0xf7c0998bc9054a 0xac433b41338472 0x211415f82010d5a 0x13a4228835d05d2) (w 0xd0c099846706de 0x195445689b7003a 0x178c25d84b7115e 0x11f443a879b0472)) (q (w 0x5ec20a88a91112 0x2f24264882e803b 0xf7c0bd801d0bb6 0x23426b8966803b) (w 0x742f985d707be 0x4ce1a28828811b 0x17cc1ef808d02ce 0x128423b401d803a)))) (q (q (q (w 0xe6c29580bb06ba 0x16b431f833d072e 0xf7c2f985c30fe6 0x23600e84090472) (w 0x102431f845508ed 0x59e1ef84768177 0x5ee25a847f0659 0x94c05d863102ce)) (q (w 0x23400e823907be 0x59e11c817a8177 0x5ee44e830508fd 0x15f20b3c63102cd) (w 0x8442e4816705ba 0xa94046801d0bc6 0xd641ae408d8176 0x72c15986290942))) (q (q (w 0x8e405d808d0c7e 0x8e426a801d0812 0x28fc07d8106811b 0xf7c46f8967092e) (w 0x188400e84090472 0x2ee04686270bb6 0x41c4158b350f55 0x5ec0da82690976)) (q (w 0xebc26984090326 0x7405d84b3034a 0xb7c11c808d0646 0x2363a780bb075e) (w 0x18f4259838b0635 0x55205dc08d0022 0x160c1e740fb9892 0x27dc63a85290d9a)))))))) (q (q (q (q (q (q (w 0x59e4b483ef0862 0x5e662786b502f1 0x106a0bdc3c50545 0x60c3a440fb81f6) (w 0x6d603c81548307 0x72e067831106c1 0xf7c1ea89c904c5 0x12dc1bc407380e6)) (q (w 0x5240a941df81d6 0xf6c15282d3001e 0x7a414482630496 0x2a34077425380f2) (w 0x3c2cb82a50466 0x5241d080b904ea 0x112c12987e51036 0x2d0c1ad879305be))) (q (q (w 0x3be16c830d024a 0x5a409882d30815 0x94c077815502a6 0x1e418681251686) (w 0xb643c9844b05be 0x113c067840c81df 0x54e2b2834f0a92 0x72a0b4c0cf06f9)) (q (w 0x1141fa41cb8942 0x24439e876106fe 0x13a43408bc7015e 0x2460ae845d08b6) (w 0x3fe1fc851d01fd 0x2d1a13ac15d06f5 0x2bba158c72b0dba 0xac41b8858d0aa2)))) (q (q (q (w 0x16ac0fe8a2d002a 0x11cc2348050802b 0x1f944a283c880a3 0x4204dc4430136) (w 0x432158c1b90b6e 0x207403b853f05be 0x102434284e90562 0x11cc23488231052)) (q (w 0xb4e4a2865308c6 0xfbc2f5890502e5 0xc1627b84f50e36 0x206a169c2d30259) (w 0x175c6084343918e 0x207416e84e70512 0x20721a2c5c500ae 0x126420d82df00ae))) (q (q (w 0x1a1c1a083471052 0xd144178549060a 0x1a1430186050c12 0x16a41b78be31862) (w 0x1ddc40f809b1046 0xd0c3f282d30ca6 0xb4e32882928137 0x206c3d580f908a5)) (q (w 0xa941468966860b 0x12843288c308687 0x180c207866905d2 0x2bec07c881a868b) (w 0xd3e41185a906de 0x150c1a2c62d0689 0x10641e1889d0266 0x125c24c87ab069e))))) (q (q (q (q (w 0x108430185b708c6 0x4cc2a0435b9056 0x16dc20c83c3113a 0x16dc1a2801086f7) (w 0x4cc223834e868b 0x6e430887ab025a 0xd6c1bd8345113a 0x20ac21086030b6e)) (q (w 0x180c33286511202 0x8cc03c825e868b 0xd6e0988bc90ece 0x101a1bdc1af0141) (w 0x18a44e3437d89d2 0x12440478297005a 0x16dc42d408f8812 0xe2e5068386852f))) (q (q (w 0x1e521cbc0790ecd 0x1f40aa439b83ee 0x2042d9407d8742 0xb406743c3825e) (w 0x13b413a43c58c06 0x15621e7c665097e 0x23431e42cf859e 0x44c31143d58a86)) (q (w 0xf7e18d854287b7 0x2d6a05dc0bb0a8d 0xc0c1b143f58c52 0x188c12a82d4880f) (w 0x956098843d029a 0x2112206c31902d9 0xcb415087fb010a 0x216c2a7882f081a)))) (q (q (q (w 0x188c213803e810b 0x21445480b90872 0x3ea206c85b0102 0x55207dc0b90932) (w 0xb642064397872e 0x4bc21b440d905e 0x109e21c8622882b 0xa5e64c82970819)) (q (w 0x120411881c704dd 0x2ffc19d80a109ca 0x6ac0d7819f0f7e 0x22a4263882f010a) (w 0x216c188829710b6 0xb541268046810b 0x6ac193833b025e 0x13840398538849b))) (q (q (w 0x1d40aa80470262 0x2140ad882e80e7 0x21642d82971152 0xcec5e4812f0529) (w 0xcb41cb81490742 0x92a137c08510b6 0x50c3b384410056 0x28411882d5028a)) (q (w 0x9bc0d7819f0676 0xae042885b0606 0x50c220876b0495 0x51611882d5028a) (w 0xae42d83110055 0x1d4119873504bd 0x12ec0a483a11792 0x9bc21386230632)))))) (q (q (q (q (q (w 0xac042885b0a9e 0x79e0f387668057 0xb5409881430816 0x67c05086230462) (w 0xae42d802b035e 0x97c1ad807502c5 0x11545e48233054a 0x92e0a483f082c7)) (q (w 0x21442d807d02c6 0x50c0f383ba810b 0x28411882d50262 0xc7c19281af033e) (w 0xae015885b010a 0x13840508231066d 0x148a042c131025e 0x58e02383e100f2))) (q (q (w 0xb8441782d90055 0xb8c417402b905e 0xd640d2402b8056 0x79e1fb88cc834b) (w 0xa7a137c08d0a79 0x117c0e542958bc6 0xc241e842978622 0xc9608382a68633)) (q (w 0xc945a180b9054d 0xc540ec4337821a 0x5c20ecc64d082e 0x4862a08121028e) (w 0x4820b8c3371039 0x8e41c98369004a 0x2e40868c49029a 0x852012c4990836)))) (q (q (q (w 0x208a012c0250472 0x54a090c2d911c6 0xad423d882b018e 0xd1c23e84b7157e) (w 0x7743bb882301da 0x2eb4542812103b6 0xac2d88657078a 0x328441c40c78472)) (q (w 0x31e01580c71036 0xc6425b820907a5 0x8e416c8823077a 0x19bc10f40ed878a) (w 0x208c336847d158a 0x7740e6881f0eee 0x3b40ed85630ab6 0x31e42f585e50cae))) (q (q (w 0x282063c02b018e 0x17fc1918063018a 0x440468359061e 0x31c24e84090a8e) (w 0x460b8810d0472 0x460088bfb02e1 0x9605c810d0049 0x5c416e80111686)) (q (w 0x20d44e8838e8023 0x33c1b084b705d2 0x18e11c87af0d92 0xf642ff828d0fd9) (w 0x14f405082790646 0x102424b81a10362 0x31605c8239042a 0x103c1ac83190141))))) (q (q (q (w 0x31e11c85470a82 0xfe42b7836f02d1 0x122c0a5838f0a86 0x282063c239018e) (w 0x6840d88459028a 0x178c5728287018e 0x2e4062884f00c6 0xac0ed84e51686)) (q (w 0x31e40e80110f5e 0x1e4a076c12517b9 0x1eaa090c15500f2 0x31c0a2c2d901de) (w 0x75c03140c78022 0x4401580c70bda 0x464de80c705ba 0x42031c09d0349))) (q (q (w 0xa341f2409d9916 0x27416f8010818f 0x2504339864e8023 0x52e08682a6813b) (w 0x9e41f383eb0a85 0xa9414683230fda 0x1724204815f0c7e 0x52c3d783dd109e)) (w 0x248c5a1881d0326 0xb8c11c80110056 0x57e0128153903a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,69825498636343),(5,1338767792904755849467804898082820),(6,869282694717415468),(7,128657491853445),(8,1026926279432061024),(9,1736769),(10,19608202238964135104441229564576964614),(12,802211744924353257518410235929),(14,1067474621144481888),(16,58337681351871520808796200),(17,1062975417483559014),(18,8412674648453281480732),(19,481942341511651364),(20,117656267792429),(21,1867876),(22,60480052191273),(23,9445795941159391469737),(25,434183),(27,1026877343580626951),(28,50033685340180),(29,1153050712592744550),(30,15638241382),(31,9445602264931716235308),(33,33551491847874556257927193),(34,13423403111),(35,87971266134044),(38,1416257950665934526023531455061164490555097112),(40,59845517820607085140049944),(41,257522661737780766182893494296),(42,9445602264932655300652),(43,106114214731872),(44,869299193364873260),(45,70124486732194070666453036),(46,6378283302549977160650065590097951841106249011731850414047236),(49,9445638276685834993760),(50,869296443176157224),(52,32039670540120756280557591),(53,900803498022609028),(56,11274657832),(57,64079562414144953503809564),(58,79724055724060),(59,121510329843777),(60,77524495597596),(61,442397),(62,959379431309541404),(63,918813498284212253),(64,106113677393948),(66,547233576926529707911024050204),(67,1947329218741984937039550105174036),(69,125907840344228),(70,15906611296),(71,5192881235150075051335441197752361),(72,161650029676679623143258377345483697920568864635633670),(73,11275657319),(76,1076488965479981159),(77,46246098622750073385631796),(78,53882311557173),(79,436897547534540832),(80,11678236816),(82,15973490814),(83,116550178906133),(84,972894630386073653),(86,17281262133321416560663844531669762054),(87,436900847076179985),(90,117656267792436),(91,2109620691987407506361130275905542),(92,121510329843740),(93,5192831713317004968010873360859232),(95,999917328266739808),(96,16118532504828590916540500399706284038),(97,954832947239460909),(98,527423212342124862861425868828),(99,8117504253867792105516),(100,14757800630218742456341),(103,16040050790),(106,17946687563788351765350593908302725124),(107,414379549934198803),(108,972883635203285145),(110,13422501913),(112,963886877013450836),(113,414377899861417989),(115,31435797966661145585754117),(116,3837170494450901999641),(117,130857454583910),(118,10201243713),(119,532505),(120,69825498636340),(123,255041340201673087950111580166),(125,68916630931817159900004380),(126,9445804952206466400352),(127,4787223123837444722041542645784609),(128,12953575441),(129,125358553686081),(130,106113140432949),(131,121501739647029),(132,1253441),(134,88520954478620),(135,531481937547124774),(136,130857454321766),(137,968380032488562784),(140,3246847647099994120200),(142,77378373754326666714021932),(143,13422501960),(144,990879882441752604),(145,572010482681241625),(146,5704785945),(148,7933059328927998353510),(150,10201276468),(151,10671579164),(152,14698111004),(153,8634071634170348208180),(154,119857371897885),(155,147019264542846490786566762667680261849128),(156,4353900032388126728239),(157,436900846807261205),(158,9445602264932790157408),(159,990902431893364832),(161,88521089064988),(162,1245249),(163,122609975935072),(164,121510733455388),(165,66498004317632432917880860),(166,990879889287643164),(167,120957017735196),(168,69826371133527),(169,68916594002281519938797612),(170,120957017620508),(171,125908511531209),(172,4685909894469521956895),(173,7121015222936581611564),(174,38387896309796549945917471),(175,564558691998746100443411480604),(177,66800973673856124036939804),(178,7449534511),(179,52250344398883046245231062687786689354106287769058753272843730950),(181,972878685253345416),(182,6493974536619681030188),(185,15053092658833045274690),(186,105564391079989),(187,172883715272948066476131443045838723932166),(188,64987622022569364674101345),(189,32039855012067844601454596),(190,1044952774717276262),(192,552186244405247747142592675936),(193,574464933872088021575065084006),(194,531485783287586863),(195,3246811620502199762961),(198,3726679202636424093732),(199,119989614136321549866778630),(201,121510263521344),(202,60480052568134),(204,869299193029853280),(205,163421989087109479419942584324),(206,88521357598748),(207,106113677910044),(209,12885426221),(211,106113677910112),(212,88520954880028),(213,106113677860892),(214,1058471820808724524),(215,106113677795356),(217,70125556787483128968052839),(218,990879887877570588),(219,88520954880096),(220,106113677860960),(221,125908377215072),(222,454910295165706265),(225,4501537023824828325910),(226,21103969149529793270989615546778124294),(228,1572909),(229,106112536789094),(233,7010555477762656485420),(234,106114751537196),(236,2109620689267213722756573120765958),(239,77380034150460426097049696),(241,8032096675654088038385333802631174),(243,7969952817075417317472),(244,92919806599212),(245,8449514115398290841644),(247,12953518176),(248,120409476554797),(252,7950996749916597936591788721905699),(258,10847144907794660253730),(259,96218610196582),(260,11678318759),(261,11678310503),(262,11476983911),(264,15638012006),(265,105564391079964),(266,9445723874768790487136),(270,5192871323468699784114859615928438),(272,119),(273,4056937535863762914958918949142660),(276,70124486732196820519288935),(279,435784213415814263568765091865),(280,11745452076),(281,15771983916),(282,67075914178605),(283,140753461846142),(284,17248010336),(287,130857723322412),(293,120410818740252),(294,7121298997546425090076),(295,869299193029853337),(296,6789163011583706447916),(297,959359638288302108),(298,71636972365953642808049692),(299,1049464070926041191),(300,869296444183683168),(301,1062946280492531756),(302,71333117363368374190268460),(303,1062946280492335148),(304,436899197540278340),(305,1062946280089681964),(307,125905088069676),(308,14227767325),(310,2089338279058619450611052665053190),(311,9445800440911265136736),(312,127558718496973),(314,1416263397510015100891965212239675438364377094),(315,495452590638030889),(316,122610244370528),(317,130854635421791),(319,70124745022643749386526856),(321,39715433032384132140578288250400219239),(324,11879653420),(326,15906480172),(328,128106594902118),(329,633891798155496993303129145440),(330,905329639315841120),(331,8781555508725532311654),(332,1153047412648255532),(333,8560230603689764724775),(334,9445804936813304160414),(335,1062960025931423840),(336,106114751733804),(337,32039855012065095822385156),(338,15906725932),(339,990897481875718197),(340,3837251554846148182041),(341,15772459110),(342,495452590436966473),(344,8191327260608715497568),(346,55531243479117),(349,572022031244861531),(356,70125778116882415158607968),(359,2576158192857875969968924962979846),(360,69827176546398),(361,77379369892028441565323360),(363,172883049847549786586595413787083527995396),(365,1825629815405912092242252031639556),(373,1031425481080111148),(374,138849828976476634255132594237695913533446),(376,572024229798092847),(377,2576128490155725788161253572739078),(380,47832447107097),(382,486445941273698309),(383,7951019038278024659525579240570886),(385,12953575550),(386,45943535000344053416509492),(387,106115691176062),(388,12819226750),(389,12819095678),(392,17248559230),(393,959379432384315436),(396,17181302910),(397,131406606360702),(398,77682191642742457229213740),(400,16040943742),(401,16040452222),(402,864779095090135093),(409,122609976205438),(410,122610245099646),(412,131407411134566),(413,106114751643692),(414,1613956),(415,15637749862),(417,130306758049836),(418,591800024168992969898276421684),(420,999917329072046176),(421,3914960668636651497293875316981847),(422,141300197212256),(423,60450349728346820806344729),(424,11953868503918762827780),(425,436899747228983364),(426,16118796223202414173910427583037767686),(428,122606217838688),(430,1153052361390276734),(432,140753461821566),(433,140752388079742),(435,116561655931021),(436,1026932878649892996),(437,77380034168475377247715372),(440,179226167279687),(441,4021858630813608386630),(442,179227241136199),(443,118210990497894),(444,14362935495),(445,869290396399943708),(446,1153025966668111967),(448,128104446853172),(449,7121298989300558536748),(450,8043699256025940492332),(451,2028481146727829771642927361236998),(452,130856783429758),(453,247617327444445470081857822726),(454,5354813653491273922465216791248900),(455,14362869846),(457,9445723876418326364256),(458,67405658196827444154982497),(460,141300130111585),(461,17614096549201299243041559101837459460),(462,21762362033678585266511876),(463,1153027620230922284),(464,121510330736668),(465,163424709612943488351884935172),(466,257520848017082000808675057681),(467,1783450743219552262),(468,1783483732595408962),(469,128654337433645),(470,1004359347591594057),(471,121510732496924),(472,1679492),(474,121509792972828),(475,53199008586589874149933100),(476,17614238565688349234385713802558775302),(477,8043573143141545508908),(478,3800484182882397790244),(480,1076429586952806473),(481,9445602264931380232220),(482,131400095686697),(483,6493974569610130817120),(484,905332388095271008),(486,1044961021389742124),(487,21103888019891378516788015862324412422),(490,77380034105428831225774176),(491,5192886188118604533578424067612769),(492,9445804951657180807212),(493,968380035575570528),(494,454910296507981849),(495,633897541549340921010334974048),(497,125905423613996),(500,8560320691627646812204),(502,1805968741356404742),(503,1841997538375368710),(505,12885336109),(506,9445602261633047142545),(507,14295834821),(510,119989208389033215431745559),(512,1513254010118275088),(513,14027432032),(514,240188176162224694735036162068),(515,140752388104318),(516,14027399264),(519,14026940512),(520,941364485729419361),(522,66497930638777719883923484),(524,16040452198),(527,262470492332660276116620591122),(529,1044961020786016300),(530,120411020501020),(531,8117436692174383448092),(532,125907571646597),(533,1031441426146467884),(537,29139809804293),(538,292184982579589072035701514265),(540,990879888682876956),(542,8117288053044708474908),(546,172883050476396106976269578853883383578630),(548,1328587180855132166),(550,120960709206112),(554,12953460780),(560,9445602257235738828828),(562,83568588496948),(565,977391626500972596),(566,21103969149531304502132178767990464518),(568,4685909894469454659609),(570,12953043046),(571,128657491853504),(578,436889297707253777),(580,1071967225186164832),(581,119311441764448),(585,119311441272928),(587,119311307448416),(588,119311307055200),(590,119310501748832),(591,1769972933713297474),(592,106115691053182),(593,125357748199476),(594,1153027619291398270),(596,954873082366599253),(598,1806001730732261442),(599,1270067323734286354),(600,8707894634869057962028),(606,12885327917),(608,4685909893919765954589),(609,109962437927015),(610,1058473471150161964),(620,121510330736736),(624,995415378645057633),(627,125907236102188),(632,1062975419631042662),(636,65289853058611316842578013),(655,105557411569692),(666,122609573568608),(667,995412628522975285),(671,8191345279406278180960),(672,9445732885817342558304),(679,1153027619828269100),(684,19344621101943064459608070),(688,32947139744651717296799788),(695,360328107062009881),(703,328785315336847385),(704,129207046316134),(706,116558433886297),(708,5192871329514251331994331001659550),(711,9445804952204318916652),(713,1031442525658087526),(714,262470491963644309505084358662),(715,15771418668),(717,125905424130092),(722,8707908163812768448712),(723,1153027619828211756),(726,128657491853511),(731,17248559200),(732,14462819345579271913478),(744,14227767341),(745,67959357408044335892045904457857572870),(746,490940743599890452),(747,15906676780),(760,423386199433338905),(762,1062975420436095020),(763,9445795929614049419308),(765,9445602261634254635052),(767,9445804952206936621100),(768,56631627194404),(778,999917329072070758),(780,4295409692),(781,8781713156154108223584),(782,970583377773463007312172228614),(785,12953575568),(788,12953460894),(789,131403519107230),(795,1153052360249057324),(813,905329638778912864),(816,116561118691382),(819,490949537008263206),(829,129207985578148),(836,1153027620231119001),(847,905329639316308121),(849,4371118938472626196593694367759398139850702852),(851,8744810653109174239272),(852,120410953392224),(853,1062946280828076076),(854,14647012050793696116740),(855,14794586003383372529668),(858,1794180),(859,262473817026188621641226010630),(860,9445777926760680521824),(861,12885426217),(862,14765695108),(863,3350793),(864,3219725),(865,544517586435451098012144985773925164662802),(866,869264000268181529),(867,14757800630218742456338),(868,59380540940324),(869,15052948535398095282194),(874,8523792451),(876,3252503),(879,3219739),(880,572022030372397118),(882,106114751733918),(884,3318049),(885,3350817),(887,3252517),(888,3285285),(890,3350821),(898,67077457846357),(901,3219773),(905,3350845),(910,7121298997547969486944),(912,3285317),(915,3252551),(919,65289927187899670831825049),(923,382835107532316680),(927,14499438098204019703812),(928,30529029805961730265759748),(929,633895425929192633554361434208),(937,8523710556),(939,486445391383207977),(940,33551602663466231138893870),(943,11275370536),(946,752698978318211617057430175752),(949,1613989),(963,14228160596),(965,7010555477762724143206),(969,1081396),(970,262470491963644302907209203716),(977,1071965574308085862),(984,10201628696),(986,1837528577391214637),(1001,32039854998554296940249104),(1005,968391031362732128),(1011,490932494578032665),(1014,1053962173263904832),(1020,1463728159052103746),(1029,9445795925764081000544),(1057,9445602257235671777432),(1062,69826236915797),(1078,7416419876731041906841),(1079,55528894177285),(1085,109961364119641),(1086,117661167190105),(1097,9445732883614561083488),(1102,106114550341728),(1107,8523595838),(1110,50583374045204),(1113,9445732883617581105248),(1120,3579051196402905620505),(1121,117657945514073),(1122,396363501016424468),(1123,56629010030633),(1124,118761685827736),(1125,999917329072046233),(1129,71335183583371458252169318),(1133,3837377653436489867269),(1136,70126146885079021728210964),(1140,436900846807285789),(1144,118761550749765),(1145,617041529609068566),(1156,14497259589),(1165,56631627382820),(1167,833258850064269364),(1169,97318120980524),(1175,468418894219214865),(1177,4161200166),(1179,574459795051730762488013561893),(1182,572022031244599351),(1184,974901),(1194,1004356049392304160),(1203,128657491853364),(1207,382836206641291283),(1211,531454995149824019),(1212,129208187396292),(1216,117657945448533),(1218,3579064689608527872017),(1224,7919296519),(1226,2576128492272046993798200480104454),(1230,6161744002556537618502),(1236,3578997135614385790996),(1237,3726656682439263985684),(1238,3726679202636424093716),(1241,29319956425911907836411924),(1246,12886278184),(1248,414379000178352148),(1254,463924643527991334),(1256,47832917008409),(1258,463926291654434857),(1259,7248552027),(1264,3579082729848245305361),(1268,31435650374687562276347921),(1274,3252549),(1275,2576128492272047016320048250077190),(1277,69826907979838),(1283,9445602264933326987424),(1284,982961267046057394157906206738),(1285,15369609417),(1288,128657491853366),(1290,553993337607725124),(1293,118761685827679),(1297,995415928669397190),(1301,1053962173935091798),(1303,105010273116201),(1304,1076482915011870838),(1308,1076465322825826422),(1310,954846687443263509),(1311,1053962173800874068),(1312,436899197540278292),(1314,12885983296),(1323,1053962173263708200),(1325,8188248131),(1335,48380659310599),(1338,4685909893919766388768),(1343,468400752277372933),(1344,3579082729849251667985),(1345,486445941139406884),(1357,966663),(1358,50583441154115),(1375,486447590608248900),(1378,549504032302604307),(1379,436899747295649815),(1380,481942341511651369),(1381,7181475932),(1383,77379960363496781145694330),(1388,572024229194113079),(1389,3800358068347996520473),(1392,3246811622151735681029),(1394,328789163828871193),(1395,38387305919409498479984711),(1405,33249297426088779860983830),(1406,67401968339036117913903126),(1408,118761551593565),(1409,4353854988144777797702),(1411,436900846807261209),(1413,53332153114644),(1414,14765695045),(1416,486445941139406916),(1428,463918594066292761),(1438,12952453148),(1440,207996898847158477818741964804),(1441,14228652116),(1443,84024698282157930170220562),(1446,4685909893919766347805),(1447,436897547735506965),(1450,29139474259987),(1451,454892702174224403),(1452,486439343197167636),(1463,70126146975193350909665413),(1466,8560118009301034123397),(1467,436897547735506969),(1471,69826908110942),(1473,12886147096),(1474,3837359656632313913361),(1477,3579091737048036671505),(1478,3726679198787327729689),(1481,3837377684774920298501),(1484,120960709206169),(1491,3136275284443231682585),(1493,56628540153878),(1503,106114617524378),(1509,1842007435456643100),(1514,125908847075461),(1517,4685936913317500477481),(1518,10201079832),(1527,12885344309),(1533,11274821672),(1542,125908578640005),(1546,1053962173263577112),(1550,2576168112700570624422408457125954),(1552,4746623650768533358943263220957188),(1560,69826908110910),(1573,34088551882774),(1574,21103746035596512866925192324785225734),(1577,977398227396116532),(1578,531481937547378695),(1579,589330793883280211041428635680),(1582,129757741752521),(1588,572013781887410217),(1596,532534),(1598,314472437127551913360682901542),(1600,468422745127460871),(1604,91813382119446),(1605,12885426205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af20b4cb0d1621 0x2bf43d1417183d2 0x3e417481f506ba 0x20d44a089d105f2) (w 0x113442b83790782 0x8e4062884f01ba 0xac008815f0f5e 0xb8c0a980b9103a)) (q (w 0x9e41b140c5903a 0x3ee08680fa82a7 0x102406780630539 0x3160d180c482bf) (w 0x43403a8061078d 0x4bc02341a18512 0x1e4c18c80790142 0xb7c0d0810d05b2))) (q (q (w 0x11c0768b42808f 0x9bc40540478472 0x6dc44940ed8812 0x4402380c4825f) (w 0x11e16e80c48023 0x420afc23902bd 0xb7c0124011808e 0x312008c0c50022)) (q (w 0x3bc00887ab05b2 0x11544214011818a 0x4bc0a380ba804b 0xb8c3d54047881e) (w 0x68617187e4818b 0xd340d2c3c506c1 0xc1c02384a08363 0xe4a023c1b9069a)))) (q (q (q (w 0xc0c00841b789b2 0xc1c314804683bb 0x87e040832c808f 0x17fc1ec828d1421) (w 0x227429a81b10646 0xd6413c833b065a 0xc8c02a41b1869a 0xd340ee81b106ba)) (q (w 0xf6452b40558022 0x128418d840f0c6e 0x6c613c8359069a 0xc8c2ff83d90d4d) (w 0xd641a6889d0a6a 0xd340d8832d04f2 0x4f20d8c01108aa 0x6c40ee835d0646))) (q (q (w 0x441a6805508aa 0x1d5c067836080ab 0x4418185ed069a 0x15403880550056) (w 0x47409a82d480ab 0xfc0d38153069a 0xa842fd403f869a 0xb1c172803e826b)) (q (w 0xfe1a682af043e 0x87c01f82e50269 0x77400882af069a 0xa8410f401180aa) (w 0x1560098174807f 0x15409ac0131039 0x4f60ba881c80ab 0x2f720a9c0ab0435))))) (q (q (q (q (w 0x4c44b341a78212 0x7760d3813c8363 0xad401c81870fa5 0x14a456580df1182) (w 0x61e24384cd0312 0x132c2a587f90031 0x275c541856d0ace 0x5ec588426f890e)) (q (w 0x5ee4eb85291596 0x7760ee80ef0279 0x8fa14ec0ef0fd1 0x25541c4423f8672) (w 0x5fc23c84c70612 0xc8c0ce81a90142 0x5b40d4819d0142 0x20741718923103a))) (q (q (w 0x94e12986bc861f 0xe1415283210bc1 0x94c1d081490fda 0x1ebc1878b4304a7) (w 0x2072187c81d05c6 0x2d0c4918315845e 0x121c202431b841e 0xc8e0c480df098e)) (q (w 0xc6e008831b03b9 0x1fb41c282a504b5 0x5a40e383a10292 0xa6c05041699506) (w 0xba41858309057e 0xfe429084e90712 0xa6e19f80cf0c76 0x1d403c820d0445)))) (q (q (q (w 0x2912111c26304b6 0xa6c111830983d2 0x250424388350596 0x5a42f1810b103a) (w 0x5a61bf881d05c6 0x1fb403a80bd018d 0xccc19a83410142 0x215c3a083890aca)) (q (w 0x24cc17c897705d2 0x8ac11281f5040e 0x33c19f89410efe 0x31e06a82b8817b) (w 0x215a05ec5970179 0x12e42748335086a 0xa3415284770262 0x31c0e380bd0446))) (q (q (w 0x21bc1bf82e30efe 0x42c2438941106a 0x12fc26584bb0596 0x207408581690cea) (w 0x5a602f8a44817b 0x248c16583090455 0x2f442781690b92 0x8aa05ec10b1246)) (q (w 0x5a60b482cb02e2 0x5a41d0814908ed 0x168c2d78597109e 0x207417180bd0b42) (w 0xc6c491830f0216 0x774008802b061e 0x5a62cb8966817b 0x2f407781a70179)))))) (q (q (q (q (q (w 0x6a40ce80a0817b 0xb740d180bc82e3 0x9fc11440bd817a 0xc1c1fa84a0833b) (w 0x5bc1bd41a78d12 0xc0c18c832d06c6 0x5bc31541a98622 0x8dc1b1832b0652)) (q (w 0xabc0d4416f8606 0xb940eb87e503bb 0x2f401582e10c02 0xcc40d784a0840f) (w 0x1b940c142238652 0xc440d3416b82d6 0x69e0cf837a8307 0x81e10384750179))) (q (q (w 0x19c148816b024d 0x8a6150846082d7 0x159c3228a9b0e81 0x8de22a816c8457) (w 0x1154252427f8356 0x2f4148c1ab0622 0xa840d4429b840e 0x2f4103829b0f4e)) (q (w 0x3141718064860f 0x169a184c307017a 0x2f4103830b8622 0xc1e1838309018a) (w 0x76c2d883bd00a5 0xc0c18881a480a7 0xa6c184c07b034b 0x83c1668307017a)))) (q (q (q (w 0x1154111429b860e 0xc1e17182238622 0xa6c183830b0f55 0x6a214dc207017a) (w 0x50c16a41a988aa 0x81c0d480bc860f 0x1b1a103c2e30353 0x12c07c80f507da)) (q (w 0xd8a185c11b022a 0x4b41818b0709d2 0xa6c0d482070216 0x4605e83110022) (w 0x12ba05bc347016d 0x1b7c03781410196 0x17ac200873b0d82 0x261408a8ac702f6))) (q (q (w 0x23a42668ae11352 0x121c2d88b770312 0x2f617a839c80df 0x32e1bb848d1191) (w 0x1944074843305ad 0x123c06c824e8283 0x1f9440d80031056 0x199438288290356)) (q (w 0x13bc629843a81b3 0x2b242b68c1d0682 0x1d4c25d84bf0996 0x3640eb85b10d92) (w 0x207c32887051052 0x44332802b0bda 0x128a06cc2e1097a 0x20ac01585a30196))))) (q (q (q (q (w 0x5ee008881b0006 0x1a8a0d4c6050bb1 0x3d40958203090a 0xa8c3ca86e312ee) (w 0x8ec0d484ad093e 0x180417e8565039e 0x194433287050a92 0x443a984cb097e)) (q (w 0x1212103c02b0bda 0x1adc14dc1c501ea 0x9c2b6854d183a 0x44328802b0ace) (w 0x307414d8794804f 0x112214dc0110ca2 0x25dc07a8205090a 0x12c1ff80b2840b))) (q (q (w 0x8140cd404b8322 0x12c2a585d90c0e 0x8f4121823b0536 0x208c01381cf03c2) (w 0x20ac0bd82070196 0x1ddc40d80030246 0x19943828829103e 0x19443a984cb097e)) (q (w 0x4417080d90f56 0x15ba013c02b0bda 0x1464393826f06ea 0x30741d484ef0a36) (w 0x75c2d887571592 0x1d4c25f84cb004e 0x17b440f86510e0a 0x1eac00886650056)))) (q (q (q (w 0xb4a013c2e101b2 0x922059c5b70976 0x1f94036822d03ae 0x664143814d05aa) (w 0x16dc059821f0786 0x12ec16e881d0102 0xac2f682e10ea6 0x9e17280270022)) (q (w 0xcc419481af0c45 0x1b8c095896e80db 0x9b2059c4ad0f2a 0x152462a81fd021e) (w 0x2e410a40cb8b46 0x27ea06cc5b70102 0x5aa087c65d0b72 0x1652095c91f092a))) (q (q (w 0x1cc311414d969a 0x5ee13e809882d7 0x66e050823105a9 0x73e511839508ad) (w 0x14a42f183f90bed 0x11e400880270ea6 0x5fc0088399098e 0x178c355817083af)) (q (w 0x63438282e3038e 0xac0b681d7109e 0x131c0088665004e 0x2f2c0b941d7903a) (w 0x75c18a8b8283c3 0x40c01387e91246 0x16c3c941d78022 0xb1c01384550b92))))))) (q (q (q (q (q (q (w 0x8560828822840f 0xe341628c7d06e9 0x1afc39282ff037e 0x1a40b9849f0016) (w 0x10b41308ac50036 0x206c0ae8353135a 0x17942f58777103e 0xd1c0c687050ab6)) (q (w 0x41410382150b5e 0x194401580270216 0x131c23c80110cca 0x9c0ad400b83ae) (w 0xf3c0f0418d8022 0x1944013877703c3 0x1d4c2f282b50cca 0xac2638a9d0022))) (q (q (w 0x6343d5832308f2 0x4408181d70016 0x1eac5c682e6840f 0x2a7413081730e26) (w 0x2c0c68207068e 0x44332802b0206 0x9c0eb84c708f2 0x1f9408281d68017)) (q (w 0x8bc3f241058016 0x115400581050f4e 0x44081802703ae 0x6ac0b5824c8017) (w 0xb1c013845505c6 0x2c3fa88291686 0x65433f82c0820b 0x9d41d48ae707fa)))) (q (q (q (w 0x1d4c56585eb079e 0xac32885490c9e 0x2dfa0b5c0110cca 0x2d0430280f51366) (w 0x3542b281d10546 0x12fc26586750d92 0x19442a485a302d6 0x5ae008802b10de)) (q (w 0x16dc26c84030e85 0xfc040829283af 0x16dc01382e30172 0x5a201fc0110ca2) (w 0x9c24581d70d52 0x4743c54169867e 0x20ac4e882e900b2 0x16dc013828902d2))) (q (q (w 0x47624588c880b3 0x5a6229867f13a1 0x20ac07c836f069e 0x208c02c8045023a) (w 0x206c06e80110ca2 0x3b201fc03f0f56 0xfc24b84891462 0xa2400886650ca2)) (q (w 0xfe02b85b7004e 0x207202cc2310509 0x3e40b440ed8152 0x215c41a836f055a) (w 0x37606e8651109e 0x2e40fa8b750d79 0x207441a82e305f2 0x9c5c1833f0512))))) (q (q (q (q (w 0x31e417789d0823b 0xb2c1c7811d02d3 0x3b208ec0111706 0x286c56c41d78916) (w 0x122c33281d718f2 0x442103c011008a 0x116c30180f31912 0x2b6417784e91862)) (q (w 0x194433281d718f2 0x81c19f848b0022 0x152407780dc83af 0x4740088b830056) (w 0x2a206ec03f03ae 0xa8a08ec81d092e 0x159417e84ab0796 0x181431d85e30cee))) (q (q (w 0x2b641778c310c06 0x1524328866518f2 0x474008802b0b46 0x9c14484210fb6) (w 0x75e2e4840906fe 0x4745c18169071d 0x4401f80dd03ae 0x47617180fa81bb)) (q (w 0xfe06e803f103a 0x26a07dc2df01f5 0x5a640d882b05de 0xfe06e80fb007d) (w 0x126401f806703cd 0xb342fd403f81ba 0x11542db802701bb 0xa7407dc03f004e)))) (q (q (q (w 0x1f920ebc03f0f4e 0x4760eb803f023a 0xfc3f282e301b1 0xfe01f89bd023a) (w 0x3660aa80791489 0x55421d80790679 0x16dc169832c823b 0x4405c808108aa)) (q (w 0x44169839e83af 0x16dc01380fb0372 0x96c0e383bc83cf 0x23409982330b2e) (w 0x11542db81b703ce 0x108403d82e31046 0x9c07d84990372 0xd12099c03f0056))) (q (q (w 0x1024046863d011e 0x11542db81b7027e 0x44099807b05c6 0x3ec24c81b9007e) (w 0x188c1cf408f804e 0x4ce24c811c81f7 0x23e013808f03ad 0x30c20dbc2df1915)) (q (w 0x23c0db41d78c12 0x3b604780ec836f 0x186407c81190281 0x215c427804f15ca) (w 0x3b4231848b092e 0x2e0c40e81db16ae 0x4401f802b0b62 0x23c3bf884b036e)))))) (q (q (q (q (q (w 0x434153881c807f 0x6dc05c808f007e 0xfc0778b82807f 0x434099403f811e) (w 0x9c0db80b9007e 0xfc0818c8a807f 0x127c0fc404f8022 0xe645680390f2a)) (q (w 0x30c4047c6030bfd 0x3ec1748301081e 0x1d4c2f185b7073e 0x440278651004e) (w 0x13c0dc80ed89a2 0x208c06f89aa8233 0xac25482e30f56 0xa543f2413389a2))) (q (q (w 0x4409982e30ea6 0xfc027811909a2 0x196c2a48038836f 0x1ddc3d580d701be) (w 0xb8c073812d103e 0x1d4c1bf85e50bd6 0x194401f813301da 0x13440088119009e)) (q (w 0xe601581b70b62 0xe601c803f04d1 0x13a41ea840f01f5 0xba461889fb0c06) (w 0x20422a85b7065a 0xe401380110ca2 0xb2c49b82b8809f 0x172439b8041103a)))) (q (q (q (w 0x2e0c07283dd109e 0x248c0b6817f021a 0x1fa401c80270056 0xfc081804f103a) (w 0x6f440e40df8022 0xfc081804f1706 0x37e015801101be 0x156c2b181d90c9d)) (q (w 0x40c40e40ed8b62 0xc9401f804f0022 0x43401f8103009e 0xe6008803901be) (w 0x37e0aa80790f0d 0xfc01c804f1685 0xfe20a833a8073 0x13b453a80af032d))) (q (q (w 0x1c3c38884ad0dd2 0x131c00884210206 0x40c01382e70072 0x1d4c2f585e50842) (w 0x1994263815d153a 0x44328802b08f2 0x24bc3e9404f8072 0x4409d8b4f09da)) (q (w 0xe6c16140af8072 0x290421780691322 0x8dc0274069953a 0x108408180270356) (w 0x1a208cc0110216 0x206c05b80ed015e 0x1d4c2f585e50eee 0xb8c332815d153a))))) (q (q (q (q (w 0x11e406b85b101ce 0x131c00886510056 0x1a608581190072 0x2e210800b0071) (w 0x108408180690279 0x1a6005820f0022 0x13a073c4ed05fd 0x782027c039031a)) (q (w 0x40c01383b9016e 0x17ac2f286650842 0x194454e85b10ea6 0x131c01584790022) (w 0x127a05bc00b0072 0x1d942b1870304c2 0xd404180890432 0x40c02780b70062))) (q (q (w 0x1d4c2f585e50842 0x440058a9d0b62 0xe4263802b08f2 0xc40c380c50063) (w 0x131c0158479153a 0xc6034800b0072 0x84c42581871705 0xe401580690062)) (q (w 0x83c00884210206 0x7dc5a3400b8016 0x20ac09588228063 0xc435640358fca) (w 0xc30c40318db2 0x13e01c8011061a 0xe4039808502c5 0x115406f8069804e)))) (q (q (q (w 0x6ac039c0270016 0x28ac24781ce810b 0xe40a485970b5a 0x9c0d5807d0022) (w 0x4c42cb8a2a816f 0x2dc08e814f091e 0x2de01381ab00fa 0x39c2564085810a)) (q (w 0xb9c2f5870f0e16 0x9c01587531596 0x4433280390ca2 0x13e027808481cf) (w 0x2161d081491829 0x3052076c427064d 0xb5418981038262 0x6bc18f80a10462))) (q (q (w 0x1b404280ed033e 0x9c16684550b2e 0x13c00587b9041e 0x1b60828038809f) (w 0x4401c8003016e 0x2de027830d0c32 0x21403e8103029d 0x28431181d2810b)) (q (w 0x214081c19f035e 0xa8400587b90b2e 0x13c05b87a7004e 0x1b40298828809f) (w 0x2c01587b9107e 0xeec03c81f280db 0x186203cc23304b6 0x14e186802b00a6)))))))) (q (q (q (q (q (q (q (w 0x20ac24781cf0239 0x6ac01380390022 0x2cf400189d506da 0xac01c801100a6) (w 0x2de027806d009e 0x1e6013807914ad 0xb0437080cd083d 0x17ac03c838305d2)) (q (w 0x5243a98acb0bc6 0x6ac03e800b0976 0xac01c80110006 0x47203cc02708aa) (w 0x1102082c1ab0936 0x1e40da810506d2 0x1f432c85490c9e 0x199401580270356))) (q (q (w 0x1b405b8b3d0022 0x14c3d54079809e 0x1ec2029c079009e 0xa94119825b03d2) (w 0x50c1db40b78542 0x284311823105aa 0x2dc042819f035e 0x168c02987a70542)) (q (w 0x1524013806d00f2 0x37a027c04f0056 0x97a029c00b004e 0x188c0508231060e) (w 0x1b60cf81af0676 0xe942f184bf018d 0x2d5c039814100da 0x4401381db10de)))) (q (q (q (w 0x13c01c8791090e 0x1e601585b10016 0x1e4042c00b1051 0x1d045a0856480f3) (w 0x2f205bc00b0056 0x45462581170322 0x4405b80bd81ea 0x1b0a05bc039090e)) (q (w 0x40c03941058d5e 0x1e401387f50542 0x14a039c00b107e 0x354185405380d2) (w 0x2842f1826513ae 0x5fc0cf81af00da 0x121c015800b004e 0x5ac32780530072))) (q (q (w 0x1994243865110de 0xa8401c80110246 0x168c2a480270fea 0x20fc03c80730056) (w 0x20a40058791009e 0x19d411540538016 0x5041d284bf0996 0x2d5c01986190866)) (q (w 0x16c4243830d03b6 0x44027802b0072 0x1ce16680ec80d3 0xb54098800f0d79) (w 0x188c14682a50462 0x67c0d7806d0142 0x3082007c45500e6 0x1c04180890b2e))))) (q (q (q (q (w 0x5240738001000a 0x9c00784bb0742 0xe4091820f090e 0x13c08580690022) (w 0x132c3ca4001861a 0x181407381cd097e 0xdc46d89770afe 0x40fe82770196)) (q (w 0x16c4243830d0006 0x1944027802b0072 0xc3430c80690022 0x160e880b68003) (w 0x127c08a861d1895 0x1741e780d301ea 0x9c3a98acb0bd6 0x21bc33284870ca2))) (q (q (w 0x1e01580110072 0x19d406a8005018d 0x48c00384bf0996 0x44015803910de) (w 0x81417a8c4a800b 0xe4008800901ea 0x2b2c2f5805c800f 0xe433280270ea6)) (q (w 0x412007c02b0022 0x31c3a081d1031e 0x3c25f84cb0cea 0x19440058005000e) (w 0xe443781230006 0x2d52002c02b0022 0x21bc3a9800f0abe 0xd42003c02b0022)))) (q (q (q (w 0x28242b586c30e42 0x2c15c80d30e82 0xe443780030ca2 0xb6a01bc02b0022) (w 0xadc2ab864f017a 0x1944005803703a2 0x48c0018665090e 0x16bc008803910de)) (q (w 0x12fc26586750056 0x1601c8005000e 0x107424282030b29 0x3c2f580f512ee) (w 0x21bc09187531596 0x193c005848702d6 0xac32880390a92 0xb42003c0110cca))) (q (q (w 0x80c28d85950c0a 0x3d44bb8115090a 0x1b2406a81d105b6 0x1c25f84cb0cea) (w 0x15242d1816b0c9e 0xc091886f000a 0x121c328802b0016 0x1600880390cca)) (q (w 0x13c18680330c32 0xe424380e6800f 0x159c00f8350801f 0x27d4256854b157e) (w 0x2c015870d0e1e 0x16e43038c30803f 0x12b41ba8b8507da 0x1c3c385801f0e4e)))))) (q (q (q (q (q (w 0x194401382e70e1a 0x4401c81230006 0x5c00d811a803f 0x132c33a801e802f) (w 0x6e01c800f097e 0x79400486cb0c9d 0x2c01383510ad6 0x2600886510056)) (q (w 0x440c8851b021d 0x5c2b5401f8072 0x152c004801f0032 0x1c4c4fa86ef095a) (w 0xb9c386870f0e16 0x1994243800b004e 0x12fc26580110006 0x6c2d78039001e))) (q (q (w 0x32408a40098056 0x6c40a7401787fa 0x178c2cb806d00fa 0x9c00784bb0012) (w 0xc340278001000e 0x7c00b864e801f 0x2c25683a9093e 0xc33284870ca2)) (q (w 0x12fc01585490022 0x1c3a00bc0390996 0x7040f282e70de2 0x6a436482fd0b16) (w 0x194401385e50c0a 0x168c2a480110cca 0x5c073401b8056 0x121c186800f0036)))) (q (q (q (w 0xe40278001000e 0x40038777167a 0x1854411400180a6 0x194452d40079056) (w 0x4433280010022 0x3e27480068003 0x163c301815116fe 0x45a18039004e)) (q (w 0x1f9400886510016 0x1441a40178bc6 0x20d2002c2d90066 0xdd45c281c505e6) (w 0xaec64083a90e4e 0xfe4618815105a2 0xcfc2c786410c06 0x194424380270512))) (q (q (w 0x16bc00886650072 0x1400b87e50056 0x401585e50bd6 0x24f440d40178bc6) (w 0x1f942c78603103a 0xe41cc8651004e 0x5c200dc0010022 0x14dc2c780d90832)) (q (w 0x2e0c00d82d90426 0x2d0c01385e3002e 0x4401c83990016 0x2441a40178002) (w 0x3bc00080050efe 0x9ac18b4009802e 0xd0428d8c31026e 0x12fc2658b0115b2))))) (q (q (q (q (w 0x123c09484a30ea6 0x206c17780031056 0x2c5a187e5103a 0x199401c86510056) (w 0x2e6200dc0110002 0x20d400188570a6e 0x2c5a1803905b2 0x40048b830036)) (q (w 0x1d62004c0170022 0xbbc61886e1030a 0x179400886510072 0xb6440d802b0bd6) (w 0x5e00080090a3e 0xa2c147834102cd 0x123c00383171602 0x13a427985170a36))) (q (q (w 0xc61888a71056 0x2e0c40d877705de 0x1d4c16c89d701de 0x242d8851f002e) (w 0x1944015800b1686 0x1e00880010072 0x3bc004c0011039 0x6e0008005002f)) (q (w 0x19d4411848313c1 0x180c4ca86390b92 0xbbc61888a705e2 0x24144881b0eee) (w 0xe6432880270fca 0x178c00386650072 0x401585eb0bca 0x2b9c5bf401f8022)))) (q (q (q (w 0x213c1b58603032a 0x443288039004e 0xac2f585e50bc6 0x80406682da806f) (w 0x2c4998c4b0dc2 0x4401c80030ca2 0xd5427488ca809f 0x1140ae804f0272)) (q (w 0xdc1bf84831726 0x84c00188570c9e 0xcc33a82d917de 0x2d0c00d8b83003e) (w 0xe41cc86510016 0x168c2a480110cca 0x6e000802b000e 0xb6440d8c690021))) (q (q (w 0x400d801f8a3e 0x13e43a9401b800e 0x5c5c18169091e 0x19940058b430012) (w 0x168c2a480110002 0x2600d802b000e 0x215c2b2848f11e1 0x1d4c5c188350006)) (q (w 0x2d0c004800505b2 0x401c80110016 0xac00385a30a92 0x4003801f0036) (w 0x212c16c881e800b 0x3a000c001000a 0x6242438b0708e2 0x401c84cd0022))))))) (q (q (q (q (q (q (w 0x2c1c0bb881a800b 0x1d4c1fd85e514de 0x62424380050a52 0x44332802b0f56) (w 0x160008039099a 0x1e540e680c1015d 0x29bc260815d01a2 0x121c0378ae10a52)) (q (w 0x199400580270312 0x432885b1099a 0x1eac01580390022 0x46c06d81e4800f) (w 0x16340558569037e 0x4457387d30032 0xac2a4800b004e 0x27d401c80010312))) (q (q (w 0x5dc0b986f50752 0x121c29488e90982 0x426686650312 0x19442a4803918aa) (w 0x1eac01585a30022 0x17942f580071036 0x4401580050ea6 0x20a40008039099a)) (q (w 0xb8c00040058016 0xd2002c005000f 0x168c01c801101e2 0x1e4a004c02b0b5e) (w 0x2672005c02704a2 0x208c13a869f15ce 0x1ddc01c80110ca2 0x75a007c02b0a92)))) (q (q (q (w 0x127c1ff89f70b72 0x2b2c26088e90a52 0x443a985eb0ca2 0xac0008039099a) (w 0x30c43048594802f 0x62c12782e90dc2 0x2c007801702fe 0x56456587e50eee)) (q (w 0x17ac332865100ca 0xe426680110ea6 0x206c004802b0002 0x5e40084009800a) (w 0x7ec15e400b8072 0xdb44f485d30b72 0x13b422b8173093e 0x2c411846d09d2))) (q (q (w 0x20ac247809101e6 0x2b2c2d8881b0006 0x17ac332865102ba 0xe426680110ea6) (w 0x9d2007c02b0002 0xe4008865115ce 0x62c07f814c8033 0x641bf801704ae)) (q (w 0x11544ea82770c12 0x17ac3bb881b001e 0x1d4c565815d0bc6 0x19440158009041e) (w 0xe426680110cca 0x2601380050002 0x21b40e389091235 0xac03280350fca))))) (q (q (q (q (w 0x3e01384551046 0x62c29280b102a5 0x231c39582f707de 0x7f457383710c12) (w 0x17ac00589d504ee 0x3c2d887530bca 0x208c41587771036 0x24231848308de)) (q (w 0x44000802b099a 0x1c40e80050072 0x140038084800b 0x616f8000800b) (w 0x1400886510da9 0x162aa80018002 0x259c0a48bd50f25 0x401e82710556))) (q (q (w 0x44404b8208800f 0x401e80cf0396 0x175c2fa87928013 0x1e003800105ca) (w 0x24005c3e30001 0x3e16381828013 0x2008c5c70001 0x1714000401786ae)) (q (w 0x6e2eb80008033 0x200fc57b0001 0x15c400040278ae6 0xd61b280008057) (w 0x201bc35f0001 0x170c00040398bf2 0x14e0f68000809f 0x202ec5770001)))) (q (q (q (w 0xbac00040698be6 0x1ce211800080df 0x203cc0050ac1 0x238400040839416) (w 0x2261e68000810b 0x2048cc0d0001 0x169400040a198ba 0x2be21580008157)) (q (w 0x2058c4e70001 0xa6400040b7898a 0xf601e8000817b 0xe1a060c5930001) (w 0x13c400040c7800a 0x8e01180008193 0x2065c9790001 0x10a400040cd96de))) (q (q (w 0x34e002838081a3 0x201dc03b0001 0x12c400040d587d2 0x36e0f5800081b3) (w 0x2073c59b0001 0x1ae400040ed82ae 0x3c6133800081df 0x2079c67b0001)) (q (w 0x6ec000402f805e 0x40e0d6800081eb 0x2082c2710001 0x141c540018116) (w 0x1600280508117 0x6c015c76b0055 0x1af2028c0f1007a 0xb8400340f1836a)))))) (q (q (q (q (q (w 0x3fc290400780a2 0x3fe0d5824a80a3 0x2a2087c483023d 0xd422040a98932) (w 0x103c15980ba822b 0x8a04ac0950b6e 0xf4055402381ce 0x84401580c88177)) (q (w 0x2ee00380ba8057 0x98a015c3b30056 0x1ce03980c986ce 0x66a08bc01b0055) (w 0x9540d7819f0c46 0x213441441198262 0x178c06181168237 0x382015c0070056))) (q (q (w 0x30a070c0b502b6 0x8c06040c3800e 0xa8406480d8822f 0x28fa064c00701ce) (w 0xa341528753098e 0x2241d840d98bc6 0x38408b803d0176 0x226015800701b2)) (q (w 0x20e2c0808312cd 0x2cc2dc81ff057d 0x29d2059c49f0b2a 0x14605984ed00a2) (w 0x12c07187e5055e 0xf404188230fce 0x91c3d5881b0eee 0x57417082410bd2)))) (q (q (q (w 0x131c11a8705153a 0x161433282e50ba2 0x2240158651000e 0x180c0cb8c568167) (w 0xba43118c310146 0x42c186824f055e 0x1944332815d0356 0x85c0fd85d28177)) (q (w 0xdd405d87e50b6a 0xea441186eb0e4e 0xf404187b5183a 0x17a42f78245088a) (w 0x131c38282e50482 0x206c40f877708f2 0xc3432880071052 0xb84332810b0886))) (q (q (w 0xae05980890056 0x11143da86eb0175 0x42c18686510e0a 0x20e26384790cca) (w 0x22401585e30185 0x8a015c0890052 0x199417087050bc6 0x2d0c009881d027a)) (q (w 0x22011c02b000e 0x8c23a400985c2 0xa5c15981ca8047 0x5c00f402b819e) (w 0x131c50a8704803f 0x9c1a085e308f2 0xcfc073808980ba 0x20745a1817505c2))))) (q (q (q (q (w 0x4e01180070026 0x8e067803d0221 0x9ea059c13102c5 0xdb44998b0305d2) (w 0x33c01180eb03ea 0x16dc10e40239282 0x2ee33281ef0332 0xbd404381c305d9)) (q (w 0x3e42f889d109ee 0x2ea043c4690826 0x4c1108081067e 0xa2446982268177) (w 0x6c03384090792 0x12f40928bdd01ce 0x1c5a1833f103a 0x30c170800a8187))) (q (q (w 0xac05dc0130176 0x36606887928187 0x2fe0a38377017d 0x21445684130139) (w 0x39c5a180e5071e 0x21401187ba810b 0x260406c8661067e 0xfcc0038b43017e)) (q (w 0x2ec061815f01b2 0x44c41540238026 0x664174862313a2 0x4c040881b0f56) (w 0x4c02b800b05c2 0x15c0e4800a80af 0x15e232881c8017 0x216067823903bd)))) (q (q (q (w 0x4c19f80230016 0x3ec04a839e8017 0x6c32040238b6e 0x2562db840908aa) (w 0x188c01f409d8422 0x4c04e403f83aa 0x4c16681ee813b 0xed44b340bb8016)) (q (w 0x1024164803b017f 0x2ec10885b7027e 0xb8404e403b8026 0xebc05f403b8076) (w 0x165c56c84e90a7e 0x15c332810d0812 0x207425e881b08d6 0x2e0a04ec0071686))) (q (q (w 0x30442b80870296 0x212c3bf81930cca 0x2d0c04e82d9106a 0x884009837f0076) (w 0x9201dc00b000e 0x28e431c40258b6e 0x16dc22a801b065a 0x2340554087807a)) (q (w 0x124c0c085411166 0xf43328081000e 0x2ec01e817d0b6e 0xec00582210026) (w 0x2ae0038134813b 0x5fc0868ba71705 0x64c42787e9054e 0x2745a180ab05b2))))))))) (q (q (q (q (q (q (q (w 0x2c00380130076 0xf401580848017 0x8e400d80fc8057 0xf4042403b819e) (w 0xd0c11f8966807b 0x43409083af076a 0x20a423a84bd00ae 0x15e0058013000e)) (q (w 0x2602b800b0011 0xfcc01dc03b0079 0x4c00580570012 0x1d4c2f180c88013) (w 0x20a42688013012a 0xcfc00382df103a 0x21a003c00905ca 0xb9400981ef04b2))) (q (q (w 0x199416f881d000e 0xea003c0090442 0x4c003802b097a 0x1c1718008800f) (w 0x2600d8072800f 0x188c03a831d0879 0x2e2a7803f064e 0x4e13c83af0a81)) (q (w 0x230a015c2e102b5 0x3b4014403b81da 0x28aa014c0af03ba 0x115402780cb0696) (w 0x110425d83a10292 0x88c07683f70cca 0x20aa01ec029059a 0x206c3d587e51652)))) (q (q (q (w 0x3b4170803f800e 0xa601d8029007a 0x9c00b8119147d 0x39c00880b700ba) (w 0x78c30282fa802f 0x1240c887150436 0x5841d1873f0d5a 0x231c5d5897702ca)) (q (w 0x10cc07481fd005a 0xee00386530b56 0x39c008828d003d 0x138406886b4803f) (w 0xec3fa801f002e 0x16143dc82e1061a 0x20fc3c8886b1052 0x4404440178052))) (q (q (w 0x2a014c0e7003f 0x16201dc11900da 0x67c0d386230676 0x2cc01d403d835e) (w 0x427040498842 0x108402483430016 0x1c049803c8003 0x40e38042807b)) (q (w 0x1f940168603007a 0xb341bf881b0f56 0x600380170052 0xa945ac80e51829) (w 0xec03685e3051a 0x41868107046e 0x11e42638029059a 0xeac5df4001802e))))) (q (q (q (q (w 0x1b9402f82270416 0xefc00881f10d6a 0x1ad2014c0070262 0x1e4a014c02900a6) (w 0x7e00f805305c2 0x1ddc3d580f70fc9 0xee003881b103e 0x400b801f05c2)) (q (w 0x149425d80de8003 0x6941fc80ad0cfe 0x9cc0b086030c76 0x231c5d581fd005a) (w 0x2843c887f50b56 0x6c22a804f0c32 0x36c0d5810b061a 0xabc0ce4017800e))) (q (q (w 0x13c1638067049e 0x10944b3401f800e 0xfdc24d81050196 0x5c02782e11052) (w 0xc3411b87e4802f 0x1262ea80788087 0xc3a98445002a 0x1ddc01681a50c0a)) (q (w 0x194c186800d0c32 0x1c26384790086 0x36c2638479153a 0xdfc08581ab002e) (w 0x7c03840438002 0x199c3a9401f8356 0x294029c0070b56 0x2cf40fe802d0c06)))) (q (q (q (w 0x10c00384c7003e 0x252000c001002e 0x259a00bc7e50022 0xa7c03480390052) (w 0x5e00087e5002e 0xb8400fc04f0129 0x20a200bc001002e 0x7c10780f50076)) (q (w 0x7c1708001002e 0x23456740178002 0x10242db804f0562 0xa6332849d027e) (w 0x102402780630b11 0x4c1a6849d027e 0xa4040849d069a 0x206a000c001002e))) (q (q (w 0x1ddc3d58829018e 0x110c07682e3103e 0x23cc0d940138002 0x20ac40d83f901f2) (w 0xfdc0c482e316ee 0x4c46180c5000e 0x206a008c0110002 0x207c3bb87ab0116)) (q (w 0x20aa00bc26905c6 0x133417180a71382 0x1eec51e8b0a8053 0x4413480290f56) (w 0xfa008c0010026 0x4c000801105c6 0x417280da8023 0x5452080488027)))))) (q (q (q (q (q (w 0xb9401684790c0a 0x207c3bb881b1052 0x133433282e30cee 0x68418480070ca6) (w 0x4009844306fe 0x4e00880ed0216 0x3c00ac2e30169 0x68400080110026)) (q (w 0x540d2400f8002 0x4009800f00f6 0x4172801e801f 0x1ac1134001801e) (w 0xd412d8075041a 0x6c05880e704c6 0x3e00382af0002 0x32a008c1150d79))) (q (q (w 0x5244b380f30ed6 0x4e06980110742 0x18ec12d80f302f5 0xb941fc801b01ce) (w 0x43c3d5801316ee 0x1c15780d30002 0xe444fb83548027 0x104132815d0b9a)) (q (w 0x12ec1d089670682 0x109421f81270e5e 0x196418681ab1732 0x208c2d48777103e) (w 0x123c163810b0002 0x18403f4015800e 0x39c06a826300de 0x13343a982e50bc6)))) (q (q (q (w 0x4c16380cd002a 0x199405a80d3055e 0x3a009c001021e 0xb8c009801905c2) (w 0xb8407340158026 0xba449981f5044a 0xb1c1868619049e 0x4c15780190356)) (q (w 0xb8c0094015802a 0x640044013802a 0x4150800981ce 0x4e00985d1002b) (w 0xf42ac8101064d 0x18241548adb08aa 0xb40fe81230c06 0x1f9440d88230f56))) (q (q (w 0x4261830d0eee 0xdcc4ca401f800e 0x1fbc30486050b0e 0x24cc4fd80a30ea6) (w 0x188c25d88c71862 0x1b4193800b05d2 0x1c00084c30cb2 0x1154000887b0036)) (q (w 0xcc186861905c2 0x7c00386590daa 0x1824626400b859a 0x1eac0168b77160e) (w 0x1ddc3f2881b1046 0x21ec1718007103e 0x2e009800b0002 0x2d424781cf1731))))) (q (q (q (q (w 0x1c00080451052 0x295c081875e8053 0x13425d80f0806b 0x130c32c830d006a) (w 0x3fc003807d0002 0x42c1868619021e 0xd617080010356 0x132c0568b8b0b29)) (q (w 0xbdc17a8605097e 0x7f4016804d0cfe 0x20fc3fa8483118e 0xcc01a888310d6) (w 0x418684c30052 0x2c08580130cb2 0x2443c94013800e 0xb8c41480b5091e))) (q (q (w 0x7a005c00b0026 0x2c2108017059a 0x91c02580508027 0x2411a82410bd2) (w 0x178c0098019055e 0x131c00b812301c6 0x208c3d5811b0cca 0x440f87771036)) (q (w 0x196400584790842 0x26005802b000e 0x1114056809f00f1 0x196433284c702ba) (w 0x29fc0184013800e 0x7f432c82cf074e 0x5e003802d0c12 0x35c00b83ff1501)))) (q (q (q (w 0x7f430486050026 0x207c40d8003005a 0x11e40ae87530eee 0x196433284c70b52) (w 0xc3400a80070fca 0x441184210216 0x4e00c80828007 0x4c3f281fd00a5)) (q (w 0x178c00182e5167a 0x207c3bb84c70ea6 0xb8c13f4003800e 0x2c0048003061a) (w 0x24005800305c2 0xfe401787e48007 0x2e00780148013 0xc11182cd0032))) (q (q (w 0x1b1400d8008801f 0xb8c3d58b770622 0x443d8003001e 0x774166816e8013) (w 0x2417280030622 0xf5c19082828013 0xb1c00c82af065e 0x3e00383110002)) (q (w 0x206c00781a50fc9 0xb84148400f8356 0x1942d3400f801e 0xb94188881b034a) (w 0xb8c0074013801e 0xe00180090026 0xc4422a8a2f0659 0x8a40054009800e))))))) (q (q (q (q (q (w 0x2312005c5b70032 0x13a41a48829014e 0x199409687ab05a2 0x4e0798282801f) (w 0x2c00780650e3a 0x39c30d83410c06 0x4022801b0162 0x1c3f282af0032)) (q (w 0x16dc1ed821e801f 0x1f9400782e5055e 0x92007c0031056 0x5600180810016) (w 0x10411382810415 0x18e41a083f90722 0x6405880bd01ce 0x1c22a801b0b6e))) (q (q (w 0x561718014802f 0x604097401f801e 0x194c249866501f6 0x9600381b90b6e) (w 0xb1c31c8013065d 0x943fb801901ce 0x6c22a801f0372 0x4e00380030b6e)) (q (w 0x3e00982e1001d 0x208c3f285a9002d 0x54009c0070002 0x4007844310fa) (w 0x19fc1a740178006 0x206c1b789d1060a 0x21f432988230f56 0xb8400380010886)))) (q (q (q (w 0x4a00bc017001e 0x1c0008045000a 0x89403f825c800b 0x39c02d80ef081e) (w 0x6405e800b058e 0x1c22a801b0b6e 0x1fd424c80228017 0x2c0dc8443001a)) (q (w 0x26a002c10b000a 0xabc332871d05d2 0x2e00387e500ca 0x5c00582e10009) (w 0x372002c003001e 0x1410784550006 0x206a005c0030b6e 0x1eac00582a903fa))) (q (q (w 0x142d580011046 0x103c047400d800e 0x34170800a801f 0xc04007802c8017) (w 0x87c5178618801b 0x1c18685b708aa 0xe7c00680fa801f 0x1c00d85b71036)) (q (w 0x3600782e30372 0x6042a084bb00a5 0x19940dc86530926 0x1c40d81fd0b6e) (w 0x3c5ed882a801f 0x1c00088231036 0xc00682e1001a 0x101a002c00b000a))))) (q (q (q (q (w 0xdf2005c34d028e 0x27441828afb05d2 0x2c415836f01f2 0x4b43d585a91036) (w 0xd3432980011046 0x2e0038003000a 0x741ef400d802a 0x1284207802f0c7e)) (q (w 0x3e157834d0002 0x2e00582e10019 0x82006c455043d 0x83c00c82af001e) (w 0xeb41ae40138372 0xafc4e682e90c9a 0xd7200ac0070ca6 0x20ac0a38493008e))) (q (q (w 0x1f940fe83c5002a 0x4411834d0026 0x281a000c0071036 0xd3400c82c7001e) (w 0xd34006400f8372 0x2e400487f4801b 0x342508439020e 0x3c0dc830d0c32)) (q (w 0x1400082e105c6 0x9a000c0030016 0xe00c801b01ce 0x18e420880970131) (w 0xa24057803701e6 0x6c05e80b101ce 0x68a002c0070032 0xc10940078002)))) (q (q (q (w 0x464540098002 0x1e0a280070012 0x20743f482e10009 0x145fd40098002) (w 0x41cc800905ba 0xb8c0008252800b 0x1440e87e905c2 0xc5fd40058002)) (q (w 0x1600282dd000a 0x1c08480010d75 0x1c0548005800a 0x1e000881d0002) (w 0x1400380770021 0x140008054800b 0x81c90006 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h56 h58 h60 h62 h64 h74 h89 h93 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u124 := (R u60 Z3052 60)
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
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2473909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4000 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,Z932,(R Z2034 u56 56),(R Z2804 u126 126)⟩,⟨⟨(R Z296 u69 69),Z4104,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),(R u60 Z2239 60),(R (R Z3232 u64 64) u191 191)⟩,⟨Z515,(R u93 Z1582 93),Z2414,Z3545⟩,⟨Z762,Z1819,Z2604,Z3910⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4021 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1011,Z2117,(R u120 Z2886 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4130,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1219,(R Z2272 u124 124),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z594 u74 74),Z1650,(R (R Z2456 u64 64) u176 176),Z3637⟩,⟨Z788,Z1870,Z2647,Z3930⟩⟩,⟨⟨⟨Z141,(R Z4042 u91 91),Z141,Z141⟩,(R u30 Z1091 30),(R (R (R Z2168 u74 74) u105 105) u122 122),(R u120 Z2911 120)⟩,⟨(R u71 Z369 71),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2333,Z3373⟩,⟨(R Z674 u142 142),Z1712,Z2484,Z3703⟩,⟨(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),Z2683,Z3955⟩⟩,⟨⟨⟨Z184,Z4079,Z184,Z184⟩,(R Z1127 u94 94),(R (R Z2222 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨Z454,(R u62 (R u30 Z1518 30) 62),(R Z2376 u126 126),Z3445⟩,⟨(R u7 Z722 7),Z1756,Z2557,Z3824⟩,⟨Z883,(R u101 Z1940 101),(R (R Z2748 u113 113) u125 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z964 u81 81) u91 91),(R u120 Z2054 120),Z2824⟩,⟨⟨(R u7 Z312 7),Z4108,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1183,(R u60 Z2243 60),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z545 u73 73) u91 91),(R u93 Z1594 93),Z2421,Z3551⟩,⟨Z771,(R Z1839 u164 164),(R Z2615 u179 179),Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4025 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,Z2128,(R u120 Z2893 120)⟩,⟨⟨(R u7 Z340 7),Z4134,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 Z1223 120),Z2276,Z3320⟩,⟨Z599,(R Z1654 u94 94),(R (R Z2461 u64 64) u176 176),Z3647⟩,⟨Z795,(R u37 Z1880 37),(R u60 Z2655 60),Z3941⟩⟩,⟨⟨⟨Z158,(R Z4049 u91 91),Z158,Z158⟩,(R Z1099 u150 150),Z2185,(R u57 Z2923 57)⟩,⟨(R u1 Z396 1),(R (R (R Z1442 u90 90) u91 91) u124 124),Z2342,Z3386⟩,⟨Z693,Z1727,(R u57 Z2490 57),Z3753⟩,⟨Z865,(R u37 Z1908 37),(R u120 Z2692 120),(R Z3963 u91 91)⟩⟩,⟨⟨⟨Z188,Z4084,Z188,Z188⟩,(R u7 Z1137 7),(R u60 Z2226 60),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z459,Z1553,Z2382,Z3473⟩,⟨(R u71 Z733 71),Z1761,(R (R Z2565 u58 58) u178 178),Z3868⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R u62 Z2762 62),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4009,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z973,Z2059,(R u120 Z2836 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4115,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u56 56),Z2254,(R (R Z3259 u123 123) u125 125)⟩,⟨Z551,(R u30 Z1609 30),Z2433,Z3603⟩,⟨Z776,(R Z1844 u164 164),(R Z2620 u179 179),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4029 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u93 Z1051 93),(R (R Z2141 u58 58) u170 170),(R u120 Z2898 120)⟩,⟨⟨(R u7 Z344 7),Z4142,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u120 Z1227 120),(R Z2299 u173 173),Z3324⟩,⟨(R u93 Z635 93),(R Z1658 u94 94),Z2465,Z3665⟩,⟨Z799,(R u101 Z1890 101),(R u60 Z2662 60),Z3947⟩⟩,⟨⟨⟨Z162,Z4068,Z162,Z162⟩,Z1108,(R Z2194 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z441,(R u93 Z1487 93),(R u62 Z2348 62),Z3413⟩,⟨(R Z702 u94 94),Z1734,(R u57 Z2503 57),Z3769⟩,⟨Z873,(R Z1931 u166 166),(R u37 Z2706 37),Z3968⟩⟩,⟨⟨⟨Z284,Z4088,Z284,Z284⟩,(R u7 Z1148 7),Z2230,(R u62 (R u30 Z3167 30) 62)⟩,⟨Z465,Z1562,Z2389,Z3493⟩,⟨(R u71 Z742 71),Z1787,(R (R Z2588 u113 113) u122 122),Z3900⟩,⟨(R (R Z911 u81 81) u90 90),(R u101 (R u71 Z1988 71) 101),(R Z2776 u56 56),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4016,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2076 57),Z2843⟩,⟨⟨(R u71 Z327 71),Z4120,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1212 120),Z2262,(R u120 Z3298 120)⟩,⟨(R (R Z571 u28 28) u140 140),Z1637,Z2437,Z3610⟩,⟨Z780,Z1866,(R Z2643 u113 113),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4038 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R (R Z2164 u105 105) u122 122),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z365 71),Z4153,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨(R u30 Z655 30),(R u37 (R u1 Z1677 1) 37),Z2474,Z3689⟩,⟨Z803,(R u101 Z1896 101),Z2676,Z3951⟩⟩,⟨⟨⟨Z179,Z4072,Z179,Z179⟩,(R Z1123 u94 94),(R Z2218 u105 105),(R u57 Z3010 57)⟩,⟨Z450,(R u62 (R u30 Z1513 30) 62),Z2366,Z3425⟩,⟨(R u7 Z710 7),Z1752,Z2547,Z3820⟩,⟨Z878,(R u101 Z1936 101),(R Z2722 u181 181),Z3972⟩⟩,⟨⟨⟨Z290,Z4093,Z290,Z290⟩,(R u71 Z1165 71),(R u60 Z2235 60),Z3211⟩,⟨Z503,(R Z1574 u29 29),Z2404,Z3501⟩,⟨(R u71 Z749 71),Z1813,(R (R Z2592 u113 113) u122 122),(R Z3904 u90 90)⟩,⟨Z921,Z2011,(R u120 Z2791 120),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R u120 Z2051 120),Z2806⟩,⟨⟨(R u7 Z303 7),Z4105,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1175 71),(R u60 Z2240 60),(R (R Z3233 u64 64) u191 191)⟩,⟨Z526,(R u93 Z1583 93),Z2415,Z3546⟩,⟨Z765,Z1822,Z2606,Z3912⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4022 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1017,Z2121,(R u120 Z2887 120)⟩,⟨⟨Z334,Z4131,Z334,Z334⟩,Z1220,(R Z2273 u124 124),Z3317⟩,⟨(R Z595 u74 74),Z1651,(R (R Z2458 u64 64) u176 176),Z3641⟩,⟨Z790,(R u37 Z1873 37),(R u60 Z2649 60),Z3938⟩⟩,⟨⟨⟨Z155,(R Z4043 u91 91),Z155,Z155⟩,(R u30 Z1093 30),Z2170,(R u57 Z2919 57)⟩,⟨(R u71 Z370 71),(R (R (R Z1365 u25 25) u28 28) u155 155),(R u62 Z2335 62),Z3382⟩,⟨Z680,Z1723,Z2485,Z3706⟩,⟨(R u1 Z827 1),Z1905,(R u120 Z2685 120),Z3960⟩⟩,⟨⟨⟨Z185,Z4080,Z185,Z185⟩,(R Z1128 u94 94),Z2223,(R u57 Z3015 57)⟩,⟨Z455,(R u62 (R u30 Z1519 30) 62),(R Z2378 u126 126),Z3446⟩,⟨(R u7 Z723 7),Z1757,Z2560,Z3825⟩,⟨Z884,(R u101 Z1941 101),Z2753,Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z967 u81 81) u91 91),Z2055,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z314 7),Z4109,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1187,Z2250,Z3245⟩,⟨Z546,(R u93 Z1595 93),Z2424,Z3599⟩,⟨Z773,(R Z1840 u164 164),(R Z2616 u179 179),Z3918⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,Z2135,(R u120 Z2894 120)⟩,⟨⟨(R u7 Z341 7),Z4135,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 Z1224 120),(R u37 Z2278 37),Z3321⟩,⟨(R (R Z623 u5 5) u29 29),(R Z1655 u94 94),Z2462,Z3651⟩,⟨Z796,(R u37 Z1885 37),(R u60 Z2656 60),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,Z1103,Z2188,(R u57 Z2924 57)⟩,⟨(R u1 Z398 1),(R (R (R Z1443 u90 90) u91 91) u124 124),(R u62 Z2343 62),Z3388⟩,⟨(R (R Z699 u74 74) u94 94),Z1728,(R u57 Z2493 57),Z3754⟩,⟨Z866,(R u37 Z1910 37),(R Z2697 u124 124),Z3965⟩⟩,⟨⟨⟨Z189,Z4085,Z189,Z189⟩,(R u7 Z1139 7),Z2227,(R u57 Z3116 57)⟩,⟨Z460,Z1558,Z2383,Z3475⟩,⟨(R u71 Z736 71),Z1763,(R (R Z2566 u58 58) u178 178),Z3896⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R u62 Z2770 62),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,Z976,(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1206 u56 56),Z2256,(R (R Z3260 u123 123) u125 125)⟩,⟨Z557,Z1614,Z2434,Z3604⟩,⟨Z777,Z1846,Z2639,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4033 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1058 93),(R (R Z2142 u58 58) u170 170),(R u120 Z2899 120)⟩,⟨⟨(R Z360 u136 136),Z4147,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u120 Z1228 120),(R u101 Z2304 101),Z3325⟩,⟨(R u93 Z641 93),Z1659,Z2466,Z3666⟩,⟨Z800,(R u101 Z1891 101),Z2663,Z3948⟩⟩,⟨⟨⟨Z163,Z4069,Z163,Z163⟩,Z1109,(R Z2195 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z443,(R u93 (R u89 Z1490 89) 93),Z2356,Z3415⟩,⟨(R (R Z703 u74 74) u94 94),Z1735,Z2511,Z3810⟩,⟨Z875,(R u101 Z1932 101),(R u37 Z2710 37),Z3969⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,(R u7 Z1149 7),(R u60 Z2231 60),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z493,Z1563,Z2392,Z3495⟩,⟨(R u71 Z745 71),Z1788,(R (R Z2589 u113 113) u122 122),Z3901⟩,⟨(R (R Z914 u81 81) u90 90),(R u101 (R u71 Z1997 71) 101),(R u120 Z2780 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4017 u90 90) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2080 57),Z2845⟩,⟨⟨(R u71 Z328 71),Z4121,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1213,Z2264,(R u120 Z3299 120)⟩,⟨(R (R Z572 u28 28) u140 140),Z1638,Z2439,Z3613⟩,⟨Z782,Z1867,(R (R Z2644 u113 113) u123 123),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4039 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u30 Z1081 30),(R (R Z2165 u74 74) u105 105),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z366 71),Z4157,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1358,Z2329,Z3352⟩,⟨(R u30 Z664 30),(R u37 (R u1 Z1678 1) 37),Z2475,Z3690⟩,⟨Z804,(R u101 Z1898 101),Z2677,Z3952⟩⟩,⟨⟨⟨Z181,Z4073,Z181,Z181⟩,(R Z1124 u94 94),(R (R Z2219 u105 105) u123 123),(R u57 Z3011 57)⟩,⟨Z451,(R u30 Z1514 30),Z2368,Z3427⟩,⟨(R u7 Z713 7),Z1753,Z2548,Z3821⟩,⟨Z879,(R u101 Z1937 101),(R u101 Z2729 101),Z3973⟩⟩,⟨⟨⟨Z291,Z4094,Z291,Z291⟩,(R u71 Z1167 71),Z2236,Z3226⟩,⟨Z509,(R Z1577 u29 29),Z2408,Z3505⟩,⟨(R u71 Z751 71),Z1814,(R Z2593 u122 122),(R Z3905 u91 91)⟩,⟨Z922,Z2022,(R u120 Z2792 120),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,Z940,Z2052,Z2817⟩,⟨⟨(R u7 Z305 7),Z4106,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1177,Z2241,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z540 u73 73) u91 91),Z1588,Z2418,Z3548⟩,⟨Z768,Z1825,Z2607,Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4023 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,Z2122,(R u120 Z2888 120)⟩,⟨⟨(R u7 Z338 7),Z4132,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u120 Z1221 120),(R Z2274 u124 124),Z3318⟩,⟨(R Z596 u74 74),Z1652,(R (R Z2459 u64 64) u176 176),Z3644⟩,⟨Z791,(R u37 Z1875 37),Z2650,Z3939⟩⟩,⟨⟨⟨Z156,(R Z4044 u91 91),Z156,Z156⟩,(R u30 Z1094 30),Z2181,(R u57 Z2920 57)⟩,⟨Z386,(R (R Z1367 u25 25) u155 155),Z2340,Z3384⟩,⟨Z682,Z1724,Z2486,Z3750⟩,⟨(R (R Z833 u25 25) u145 145),(R u37 Z1906 37),(R u120 Z2686 120),Z3961⟩⟩,⟨⟨⟨Z186,Z4082,Z186,Z186⟩,Z1129,Z2224,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z456,(R u62 (R u30 Z1520 30) 62),(R Z2380 u126 126),Z3469⟩,⟨(R u7 Z725 7),Z1758,(R (R Z2562 u58 58) u178 178),Z3854⟩,⟨Z885,Z1957,(R u62 Z2758 62),(R Z3981 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z969 u81 81) u91 91),(R u120 Z2056 120),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z315 7),Z4113,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1194,Z2251,Z3257⟩,⟨Z547,Z1606,Z2427,Z3601⟩,⟨Z774,(R Z1842 u164 164),(R Z2618 u179 179),Z3919⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4027 u90 90),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1023,(R (R Z2138 u58 58) u170 170),(R u120 Z2895 120)⟩,⟨⟨(R u7 Z342 7),Z4140,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1225,(R u37 Z2281 37),Z3322⟩,⟨(R (R Z625 u5 5) u29 29),(R Z1656 u94 94),Z2463,Z3661⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),Z2657,(R Z3943 u91 91)⟩⟩,⟨⟨⟨Z160,Z4066,Z160,Z160⟩,Z1105,(R Z2191 u171 171),(R u57 Z2926 57)⟩,⟨(R u1 Z402 1),(R (R (R Z1444 u90 90) u91 91) u124 124),(R u62 Z2345 62),Z3390⟩,⟨(R Z700 u74 74),Z1729,(R u57 Z2497 57),Z3756⟩,⟨Z868,(R u37 Z1911 37),Z2700,Z3966⟩⟩,⟨⟨⟨Z247,Z4086,Z247,Z247⟩,(R u7 Z1143 7),Z2228,(R u57 Z3117 57)⟩,⟨Z461,Z1559,Z2385,Z3488⟩,⟨(R u71 Z739 71),Z1765,(R (R Z2567 u58 58) u178 178),Z3897⟩,⟨Z906,(R u37 (R u7 Z1973 7) 37),(R u62 Z2771 62),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z991 u28 28) u148 148),(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,Z2258,(R Z3262 u123 123)⟩,⟨(R (R Z569 u28 28) u140 140),(R u30 Z1620 30),Z2435,Z3608⟩,⟨Z778,Z1852,(R (R Z2641 u113 113) u123 123),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4035 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u93 Z1064 93),(R (R Z2143 u58 58) u170 170),(R u120 Z2904 120)⟩,⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1229,(R u101 Z2311 101),Z3327⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 (R u1 Z1666 1) 37),Z2470,Z3668⟩,⟨Z801,(R u101 Z1892 101),(R u60 Z2667 60),Z3949⟩⟩,⟨⟨⟨Z164,Z4070,Z164,Z164⟩,Z1112,Z2214,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z444,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2359,Z3417⟩,⟨(R (R Z704 u74 74) u94 94),Z1737,Z2541,Z3811⟩,⟨Z876,(R u101 Z1933 101),(R u37 Z2712 37),Z3970⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,(R u71 Z1161 71),(R u60 Z2233 60),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z496,Z1571,Z2394,Z3496⟩,⟨(R u71 Z746 71),Z1791,(R Z2590 u113 113),Z3902⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R u120 Z2783 120),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4019 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2083 57),Z2850⟩,⟨⟨(R u71 Z330 71),Z4122,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1215 120),Z2267,Z3300⟩,⟨Z580,Z1641,Z2444,Z3632⟩,⟨Z785,Z1868,(R Z2645 u123 123),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4040 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1087 30),(R (R (R Z2166 u74 74) u105 105) u122 122),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z367 71),Z4161,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1362 u25 25) u28 28) u155 155),Z2330,Z3353⟩,⟨(R u30 Z668 30),(R u101 (R u65 Z1692 65) 101),Z2482,Z3696⟩,⟨Z806,(R u101 Z1899 101),(R u120 Z2679 120),Z3953⟩⟩,⟨⟨⟨Z182,Z4074,Z182,Z182⟩,Z1125,(R (R Z2220 u105 105) u123 123),(R u57 Z3012 57)⟩,⟨Z452,(R u62 (R u30 Z1515 30) 62),Z2370,Z3430⟩,⟨(R u7 Z714 7),Z1754,Z2553,Z3822⟩,⟨Z880,(R u101 Z1938 101),(R u101 Z2736 101),Z3974⟩⟩,⟨⟨⟨Z293,Z4102,Z293,Z293⟩,(R u71 Z1171 71),(R u60 Z2237 60),Z3227⟩,⟨Z512,(R Z1579 u29 29),Z2409,Z3519⟩,⟨Z754,Z1817,Z2594,(R Z3906 u91 91)⟩,⟨Z926,Z2026,(R u120 Z2795 120),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4004,(R u1 Z10 1),(R u1 Z10 1)⟩,Z950,(R u120 Z2053 120),Z2821⟩,⟨⟨(R u7 Z306 7),Z4107,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,(R u60 Z2242 60),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z543 u73 73) u91 91),Z1589,Z2420,Z3550⟩,⟨Z769,Z1831,Z2613,Z3914⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,Z2126,(R u120 Z2889 120)⟩,⟨⟨(R u7 Z339 7),Z4133,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1222,(R Z2275 u124 124),Z3319⟩,⟨(R Z598 u74 74),(R Z1653 u94 94),(R (R Z2460 u64 64) u176 176),Z3645⟩,⟨Z794,(R u37 Z1879 37),Z2651,Z3940⟩⟩,⟨⟨⟨Z157,(R Z4045 u91 91),Z157,Z157⟩,(R u30 Z1096 30),Z2183,(R u57 Z2921 57)⟩,⟨(R u1 Z389 1),Z1437,(R u62 Z2341 62),Z3385⟩,⟨Z687,Z1726,Z2487,Z3752⟩,⟨Z864,(R u37 Z1907 37),Z2689,(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z187,Z4083,Z187,Z187⟩,(R u7 Z1135 7),Z2225,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z458,(R u30 (R Z1521 u29 29) 30),(R Z2381 u126 126),Z3472⟩,⟨(R Z728 u143 143),Z1760,(R (R Z2563 u58 58) u178 178),Z3866⟩,⟨Z889,Z1958,Z2760,(R Z3982 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u120 Z2057 120),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z316 7),Z4114,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1199,Z2253,(R (R Z3258 u123 123) u125 125)⟩,⟨Z548,(R u30 Z1608 30),Z2432,Z3602⟩,⟨Z775,(R Z1843 u164 164),(R Z2619 u179 179),Z3920⟩⟩,⟨⟨⟨Z88,(R Z4028 u90 90),Z88,Z88⟩,(R (R Z1047 u5 5) u29 29),(R (R Z2140 u58 58) u170 170),(R u120 Z2896 120)⟩,⟨⟨(R u7 Z343 7),Z4141,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 Z1226 120),(R u37 Z2291 37),Z3323⟩,⟨(R u93 Z628 93),Z1657,Z2464,Z3663⟩,⟨Z798,(R u101 Z1889 101),(R u60 Z2661 60),Z3945⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,Z1106,(R Z2193 u171 171),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨(R (R Z410 u25 25) u137 137),(R u93 (R u89 Z1485 89) 93),(R u62 Z2346 62),Z3412⟩,⟨(R (R Z701 u74 74) u94 94),Z1732,(R u57 Z2499 57),Z3757⟩,⟨Z871,(R u37 Z1913 37),(R u37 Z2703 37),Z3967⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4087,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1146 7),(R u60 Z2229 60),(R u62 Z3166 62)⟩,⟨Z462,Z1560,Z2388,Z3491⟩,⟨(R u71 Z740 71),Z1773,Z2586,Z3898⟩,⟨Z909,(R u37 (R u7 Z1974 7) 37),(R u62 Z2773 62),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z321 71),Z4119,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,Z2260,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2436,Z3609⟩,⟨Z779,Z1865,(R (R Z2642 u113 113) u123 123),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4037 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1072 u69 69) u81 81),Z2154,(R u120 Z2906 120)⟩,⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 Z1305 30),(R u101 Z2317 101),Z3328⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),Z2472,Z3670⟩,⟨Z802,(R u101 Z1895 101),(R u120 Z2674 120),Z3950⟩⟩,⟨⟨⟨Z178,Z4071,Z178,Z178⟩,Z1114,(R (R Z2217 u105 105) u123 123),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z447,(R u30 Z1511 30),Z2362,Z3424⟩,⟨Z705,Z1750,Z2545,Z3813⟩,⟨Z877,(R u101 Z1934 101),(R u37 Z2716 37),Z3971⟩⟩,⟨⟨⟨Z289,Z4092,Z289,Z289⟩,(R u71 Z1163 71),Z2234,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z499,Z1572,Z2401,Z3500⟩,⟨(R u71 Z748 71),Z1799,(R (R Z2591 u113 113) u122 122),(R Z3903 u90 90)⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),Z2786,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4020 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1004,Z2086,Z2858⟩,⟨⟨(R u71 Z332 71),Z4123,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1217 120),(R Z2270 u124 124),(R u120 Z3310 120)⟩,⟨(R Z593 u74 74),Z1642,Z2450,Z3635⟩,⟨Z787,Z1869,(R (R Z2646 u113 113) u123 123),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4041 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1090 30),(R (R (R Z2167 u74 74) u105 105) u122 122),(R u120 Z2910 120)⟩,⟨(R u71 Z368 71),(R (R (R Z1363 u25 25) u28 28) u155 155),(R u62 Z2332 62),Z3359⟩,⟨(R u30 Z671 30),(R u101 (R u65 Z1698 65) 101),Z2483,Z3701⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R u120 Z2680 120),Z3954⟩⟩,⟨⟨⟨Z183,Z4078,Z183,Z183⟩,(R Z1126 u94 94),(R Z2221 u123 123),(R u57 Z3013 57)⟩,⟨Z453,(R u62 (R u30 Z1516 30) 62),Z2373,Z3443⟩,⟨(R u7 Z716 7),Z1755,Z2554,Z3823⟩,⟨Z882,(R u101 Z1939 101),(R u101 Z2742 101),Z3975⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4103,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1172 71),Z2238,Z3231⟩,⟨Z514,(R u93 Z1581 93),Z2411,Z3524⟩,⟨Z758,Z1818,Z2600,Z3909⟩,⟨Z928,Z2029,Z2798,(R Z3999 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
