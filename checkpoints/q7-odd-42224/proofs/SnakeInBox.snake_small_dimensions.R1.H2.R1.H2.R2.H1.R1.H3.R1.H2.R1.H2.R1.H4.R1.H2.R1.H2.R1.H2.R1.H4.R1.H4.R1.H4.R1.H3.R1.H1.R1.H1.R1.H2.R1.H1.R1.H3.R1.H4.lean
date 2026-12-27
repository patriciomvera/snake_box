import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358904001) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 131953878499386) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 565315) (lf 8265145767599913156766)) (node (node (lf 112711552868493) (lf 3309873) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351817) (lf 16913129596) (lf 1351817) (lf 1351817)) (lf 745551) (lf 130857387475110)) (node (node (lf 46731190509573) (lf 1474695) (lf 46731190509573) (lf 46731190509573)) (lf 62125695688749) (lf 8855378520966094717072) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 131951865233436) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550750362) (lf 14967087323) (lf 8892402629997261095088))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 138551351017536) (lf 2617548835) (lf 2617548835)) (lf 97926681115943859833552900) (lf 123710025113761)) (node (node (lf 1302673) (lf 3260741) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 126458870415456) (lf 129204227498147) (lf 129204227498147)) (lf 6241787981) (lf 132506789404873)) (node (node (lf 7822230220957885309060) (lf 14362402902) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16174686381) (lf 414377900465750036) (lf 62129856929895)) (node (node (lf 121506572230797) (lf 125355869110316) (lf 121506572230797) (lf 121506572230797)) (lf 35738356244527) (lf 68725987057693) (lf 2072789))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 15436636262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 3288604689) (lf 3244369) (lf 3288604689) (lf 3288604689)) (node (lf 3984712917445207425036) (lf 139654889193596) (lf 3984712917445207425036) (lf 3984712917445207425036)) (lf 1695823) (lf 7449960547)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680295) (lf 999917878962077846) (lf 132507192058031)) (node (node (lf 6375596055) (lf 15033860192) (lf 6375596055) (lf 6375596055)) (lf 96114251522628260181950494) (lf 123709890863261) (lf 8255135803))) (node (node (node (lf 110510650499205) (lf 3277089) (lf 110510650499205) (lf 110510650499205)) (node (lf 10846928735012479320070) (lf 138551887888456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 468418346611163144) (lf 1892455)) (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 53331750363153) (lf 62129722662989)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1581237) (lf 136904298930377) (lf 4169459615997977296944)) (node (node (lf 53328528793629) (lf 125356540198966) (lf 53328528793629) (lf 53328528793629)) (lf 7084410014100092207262) (lf 69825364451359) (lf 69827176415294)))) (node (node (node (node (lf 1106053) (lf 141304224555201) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 12885450816) (lf 123705863954585) (lf 123705863954585)) (lf 1614019) (lf 53332690051105)) (node (node (lf 112711552966797) (lf 3195197) (lf 112711552966797) (lf 112711552966797)) (node (lf 1908873) (lf 123159530176596) (lf 1908873) (lf 1908873)) (lf 1695949) (lf 57731273498697)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672337) (lf 5704933395) (lf 139104396091597)) (node (node (lf 18143888236565) (lf 12081004588) (lf 18143888236565) (lf 18143888236565)) (lf 3959791645) (lf 1810525) (lf 1007715))) (node (node (node (lf 2483200005) (lf 3326211) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 1695811) (lf 2886000675) (lf 2886000675)) (lf 117111478853765) (lf 141302345474257)) (node (node (lf 1433735) (lf 3227975) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 139653010145376) (lf 129205167022243) (lf 129205167022243)) (lf 7315496973) (lf 132506789388489)) (node (node (lf 47830433718291) (lf 15301927012) (lf 47830433718291) (lf 47830433718291)) (lf 12953460881) (lf 14832804037) (lf 62129856897071)) (node (node (lf 720662262378037388) (lf 138550008840236) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738356211743) (lf 68725718491165) (lf 1745077))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 16644595832) (lf 99517413499043) (lf 99517413499043)) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 9731940489) (lf 3342675) (lf 9731940489) (lf 9731940489)) (lf 95119232770189) (lf 909391) (lf 16040960235)) (node (node (lf 7895918115861830975622) (lf 13087473688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34088551858214) (lf 122060220711062) (lf 140203773452463)) (node (node (lf 10805829783) (lf 16644472952) (lf 10805829783) (lf 10805829783)) (lf 106115691372719) (lf 9298167940976811344076) (lf 8389501021))) (node (node (node (lf 10268844169) (lf 3309861) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 14362001487) (lf 15503515811) (lf 15503515811)) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 101553901283135817486237712) (lf 62129722466349)) (node (node (lf 10404368998033204142098) (lf 102265050841116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2040001) (lf 9150562459341049888920) (lf 132507192107241)) (node (node (lf 18143888220177) (lf 139650191573046) (lf 18143888220177) (lf 18143888220177)) (lf 9371806279240076607646) (lf 105785658228184424395685918) (lf 140203773386943)))) (node (node (node (node (lf 1204359) (lf 9482770506747171700928) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 13893107776) (lf 106113677893777) (lf 106113677893777)) (lf 42336097181701) (lf 436900847076114464)) (node (node (lf 385041) (lf 3326269) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (lf 1794255) (lf 66528037642341)) (node (node (lf 86321931657349) (lf 1105987) (lf 86321931657349) (lf 86321931657349)) (lf 11879702701) (lf 1744981) (lf 130307497500845)) (node (node (lf 6241394717) (lf 11543273516) (lf 6241394717) (lf 6241394717)) (lf 8389140525) (lf 68725718605909) (lf 811059))) (node (node (node (lf 10000343173) (lf 3227913) (lf 10000343173) (lf 10000343173)) (node (lf 3615787041520735256611) (lf 14228676692) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8412670172896167502018) (lf 8302034753247350751392)) (node (node (lf 927837191354318982) (lf 3162443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 138553766936676) (lf 1417261) (lf 1417261)) (lf 14027432077) (lf 16712081641)) (node (node (lf 30238650327059) (lf 16644104312) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 52232641372183) (lf 69826438291503)) (node (node (lf 990879889489035404) (lf 12886376512) (lf 990879889489035404) (lf 990879889489035404)) (lf 34638576148527) (lf 123709890978005) (lf 8523849851))) (node (node (node (lf 1630343) (lf 3227927) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 17047249022) (lf 12148056197) (lf 12148056197)) (lf 40136939708425) (lf 57731139018789)) (node (node (lf 10805715081) (lf 3277149) (lf 10805715081) (lf 10805715081)) (lf 1062946280693907620) (lf 1958095) (lf 1941613)) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (lf 279253416822489110) (lf 123709622509769) (lf 1974385)) (node (node (lf 12819095707) (lf 105565330604086) (lf 12819095707) (lf 12819095707)) (lf 140200686117023) (lf 1826911) (lf 16980484317))) (node (node (node (lf 7379382255801213173892) (lf 3260711) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 15301640271) (lf 127005875298467) (lf 127005875298467)) (lf 7969930299079227113608) (lf 495452590436827174)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 132506252353741) (lf 68726792233005)) (node (node (lf 102815008792731) (lf 109961632350236) (lf 102815008792731) (lf 102815008792731)) (lf 4228341811) (lf 6376104027) (lf 132507192074417)) (node (node (lf 53328528777233) (lf 109963645616186) (lf 53328528777233) (lf 53328528777233)) (lf 4362477601) (lf 123710025195679) (lf 1153061708313116862)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 125357211287616) (lf 123708011454617) (lf 123708011454617)) (lf 55531042086981) (lf 123710025212121)) (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 136353804124246) (lf 96218878664867) (lf 96218878664867)) (lf 1925339) (lf 132506789404901)) (node (node (lf 117108525670533) (lf 1105999) (lf 117108525670533) (lf 117108525670533)) (lf 16174686383) (lf 51132995510293) (lf 8855504637150434525356)) (node (node (lf 88521223397517) (lf 13892943916) (lf 88521223397517) (lf 88521223397517)) (lf 1423205656265441308) (lf 68725987057749) (lf 2040037))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (lf 8412670172895966150788) (lf 9445746396616225063072)) (node (node (lf 5435957261) (lf 3293515) (lf 5435957261) (lf 5435957261)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (lf 15906611405) (lf 1925227)) (node (node (lf 84023517546408279781031942) (lf 17046757502) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11289668611578869858322) (lf 51682885550102) (lf 132507192090855)) (node (node (lf 6375612447) (lf 1474639) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 139103053766813) (lf 8523833451))) (node (node (node (lf 9739988966106397196292) (lf 3244315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (lf 57729796874249) (lf 468429893160960036)) (node (node (lf 14027202705) (lf 3277151) (lf 14027202705) (lf 14027202705)) (lf 1062946280693858444) (lf 62128917192781) (lf 68726792478821)) (node (node (lf 13745371906056) (lf 126454038577176) (lf 13745371906056) (lf 13745371906056)) (lf 12282405017) (lf 119311441666201) (lf 62129856716849)) (node (node (lf 14966841503) (lf 12214460470) (lf 14966841503) (lf 14966841503)) (lf 140200551866543) (lf 69825498701911) (lf 69827243663423))) (node (node (node (lf 86321394720901) (lf 3326251) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450151) (lf 16107823216) (lf 1450151) (lf 1450151)) (lf 8560262142083443753096) (lf 130857454854310)) (node (node (lf 46731190509587) (lf 10470088732) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 123709085524113) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 117658213859356) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 8255168603) (lf 132507057856721)) (node (node (lf 53330676293657) (lf 117660227125306) (lf 53330676293657) (lf 53330676293657)) (lf 17248559295) (lf 140202699612375) (lf 141304359002305))))) (node (node (node (node (node (lf 286725) (lf 141304358772929) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 136351925076026) (lf 88521357631641) (lf 88521357631641)) (lf 581699) (lf 9371954918371161129118)) (node (node (lf 95118293049477) (lf 3326257) (lf 95118293049477) (lf 95118293049477)) (node (lf 1908901) (lf 17046683727) (lf 1908901) (lf 1908901)) (lf 876623) (lf 1908841)) (node (node (lf 10182728842672787832836) (lf 12214255623) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62126769446959) (lf 8855446076609906966672) (lf 139104396091621)) (node (node (lf 981886983952629915) (lf 136349911810076) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362559533) (lf 14832853147) (lf 9445818464107209818288))) (node (node (node (lf 2483101701) (lf 3260675) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 139650862661696) (lf 2885984291) (lf 2885984291)) (lf 117111747322053) (lf 141302345490593)) (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 131956428636256) (lf 129205167038635) (lf 129205167038635)) (lf 7315529805) (lf 16175145191)) (node (node (lf 1237015) (lf 15033171975) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 50583239688212) (lf 69826572574827)) (node (node (lf 88521223348365) (lf 126455380754476) (lf 88521223348365) (lf 88521223348365)) (lf 35738356244511) (lf 68725718556749) (lf 2072757))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 16107044931) (lf 11611185315) (lf 11611185315)) (lf 98531217821735768159698950) (lf 6913024035)) (node (node (lf 5436088337) (lf 3342673) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 663631) (lf 8255299691)) (node (node (lf 118209782145171) (lf 102264782405656) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680279) (lf 122060287959190) (lf 140203907735727)) (node (node (lf 6375858207) (lf 15302295652) (lf 6375858207) (lf 6375858207)) (lf 106115691405487) (lf 139103322218653) (lf 2072701))) (node (node (node (lf 10268778629) (lf 3178789) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 139651399532616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 468418346611146760) (lf 61029942616135)) (node (node (lf 3422724115) (lf 3211631) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 62127843385361) (lf 62129722662957)) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (lf 12953493657) (lf 123709622395033) (lf 508967238280806448)) (node (node (lf 35736342749209) (lf 131953610063926) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751548590) (lf 69825364418591) (lf 69826371108926)))) (node (node (node (node (lf 1204357) (lf 141303956250849) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 13087801408) (lf 123708011454623) (lf 123708011454623)) (lf 1630403) (lf 53332689952801)) (node (node (lf 918820095555379332) (lf 3244349) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1044931881714614408) (lf 125358553464916) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1679555) (lf 66528037642343)) (node (node (lf 117108257235091) (lf 12885426183) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 6107619411) (lf 139104396091565)) (node (node (lf 2214830107) (lf 100067101294636) (lf 2214830107) (lf 2214830107)) (lf 8389091373) (lf 53332555817045) (lf 1007699))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 3422871587) (lf 1597519) (lf 3422871587) (lf 3422871587)) (lf 125907571875973) (lf 123709622460577)) (node (node (lf 1433759) (lf 3260743) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 126459138850916) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027432133) (lf 16175145189)) (node (node (lf 30238650343447) (lf 15436144742) (lf 30238650343447) (lf 30238650343447)) (lf 16174817457) (lf 990910679573102740) (lf 69826572574767)) (node (node (lf 990879889489084564) (lf 139649520484396) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823350956087) (lf 105180088500219139439820828) (lf 1135043460841767092))) (node (node (node (lf 1122439) (lf 3326229) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 16912449603) (lf 12148121765) (lf 12148121765)) (lf 8486466157489704943750) (lf 59930162520133)) (node (node (lf 10805715085) (lf 3178845) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 1712335) (lf 15906726059)) (node (node (lf 7896026205551489900678) (lf 109961363914776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34088551858198) (lf 123709622509781) (lf 8855513644349823500462)) (node (node (lf 12819112095) (lf 16912908412) (lf 12819112095) (lf 12819112095)) (lf 106115691372703) (lf 8265136760400524181660) (lf 68727664902236))) (node (node (node (lf 110511187435657) (lf 3326245) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282355879) (lf 14362992726) (lf 12282355879) (lf 12282355879)) (lf 119310502125705) (lf 495453140528414790)) (node (node (lf 3025491222364862709779) (lf 3342703) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 101553901350691461298487312) (lf 68726792429645)) (node (node (lf 10404369013426501156891) (lf 105563585773596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 2039961) (lf 9150593986187843141784) (lf 141303419363565)) (node (node (lf 35736342732825) (lf 105565599039546) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 105785658223678075989245982) (lf 140754603065566)))) (node (node (node (node (lf 1335431) (lf 9482770506747171569856) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 116561118134336) (lf 123705863938193) (lf 123705863938193)) (lf 55531042054213) (lf 53332622934048)) (node (node (lf 647185) (lf 3244351) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 1925327) (lf 62129454227529)) (node (node (lf 99516339658901) (lf 1597575) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 51132995625029) (lf 139104127393965)) (node (node (lf 6241361941) (lf 13087637548) (lf 6241361941) (lf 6241361941)) (lf 8389140509) (lf 51133398294557) (lf 679987))) (node (node (node (lf 11074084997) (lf 3326217) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 14362001475) (lf 11476967587) (lf 11476967587)) (lf 7822338331541218279556) (lf 9445746397716005191840)) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 131956831289446) (lf 3288703019) (lf 3288703019)) (lf 14832738501) (lf 16175145161)) (node (node (lf 47832446984211) (lf 16912449543) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 51682885648454) (lf 110620845065368920025317422)) (node (node (lf 1302559) (lf 1474627) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 139103322218715) (lf 8389615723))) (node (node (node (lf 1122313) (lf 3277079) (lf 1122313) (lf 1122313)) (node (lf 15369281669) (lf 13422420040) (lf 15369281669) (lf 15369281669)) (lf 44535120453641) (lf 59930162274341)) (node (node (lf 11879456905) (lf 3162463) (lf 11879456905) (lf 11879456905)) (lf 8707655931444491223180) (lf 1712209) (lf 62129722712165)) (node (node (lf 18143619768329) (lf 117657945423896) (lf 18143619768329) (lf 18143619768329)) (lf 12819292327) (lf 136904298930391) (lf 62129856946257)) (node (node (lf 14966579355) (lf 12214362166) (lf 14966579355) (lf 14966579355)) (lf 105015911309487) (lf 53332690034775) (lf 140754468831452))) (node (node (node (lf 1155085) (lf 3309863) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 15302516836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 84672462880915) (lf 10200743943) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 123709085556881) (lf 110016382146554406048989228)) (node (node (lf 120407194837147) (lf 10469629980) (lf 120407194837147) (lf 120407194837147)) (lf 4228341787) (lf 6241869907) (lf 141303419363537)) (node (node (lf 53330676293661) (lf 12482895930) (lf 53330676293661) (lf 53330676293661)) (lf 35738289045536) (lf 140202833862871) (lf 140203706269886)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454609) (lf 126456722931776) (lf 123708011454609) (lf 123708011454609)) (lf 55531042021381) (lf 123710025212113)) (node (node (lf 647215) (lf 3178821) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 138552827412566) (lf 102816082665643) (lf 102816082665643)) (lf 1053962173398220994) (lf 128108608659657)) (node (node (lf 117110136348821) (lf 1695879) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607919) (lf 50583239802948) (lf 9298226494919463764140)) (node (node (lf 121506840682651) (lf 116559775957036) (lf 121506840682651) (lf 121506840682651)) (lf 1423205655862673436) (lf 53332555767837) (lf 2040021))) (node (node (node (lf 13221666949) (lf 3244303) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404707) (lf 15301640259) (lf 55528357404707) (lf 55528357404707)) (lf 1630279) (lf 6913040483)) (node (node (lf 2214731785) (lf 3342667) (lf 2214731785) (lf 2214731785)) (node (lf 3020201997) (lf 139654083887216) (lf 3020201997) (lf 3020201997)) (lf 14832738445) (lf 7449976939)) (node (node (lf 87421443301523) (lf 85772107743256) (lf 87421443301523) (lf 87421443301523)) (lf 1482917) (lf 122610110881943) (lf 140203907735787)) (node (node (lf 2080595991) (lf 1695924) (lf 2080595991) (lf 2080595991)) (lf 69823216672815) (lf 123709890928845) (lf 8523833435))) (node (node (node (lf 9740205138888510980100) (lf 3277083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 126457259802696) (lf 30239724199971) (lf 30239724199971)) (lf 468418346611163204) (lf 486444291670442020)) (node (node (lf 7674638256168252833928) (lf 3318163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 53331750395921) (lf 59930565189677)) (node (node (lf 17593863946248) (lf 131951596797976) (lf 17593863946248) (lf 17593863946248)) (lf 1581239) (lf 123709622493385) (lf 62129722499121)) (node (node (lf 1318945) (lf 13893025846) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 53332690001951) (lf 69826438225983))) (node (node (node (lf 95117487743109) (lf 3178801) (lf 95117487743109) (lf 95117487743109)) (node (lf 15637815463) (lf 16643981391) (lf 15637815463) (lf 15637815463)) (lf 647245) (lf 1071984270166769830)) (node (node (lf 15944596496389) (lf 11543085063) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715651750) (lf 132505178546321) (lf 132507057873069)) (node (node (lf 102815008776339) (lf 123155772080156) (lf 102815008776339) (lf 102815008776339)) (lf 12752216234) (lf 6376087579) (lf 132507057660081)) (node (node (lf 53330676293649) (lf 123157785346106) (lf 53330676293649) (lf 53330676293649)) (lf 141300197744801) (lf 122610245099679) (lf 141304358969585))))) (node (node (node (node (node (lf 286739) (lf 141304224686305) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 138550948364346) (lf 106113677910173) (lf 106113677910173)) (lf 680003) (lf 9371950412022486253726)) (node (node (lf 112710479093893) (lf 3309875) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450121) (lf 17047347326) (lf 1450121) (lf 1450121)) (lf 876635) (lf 62129454243941)) (node (node (lf 10182981046450943836164) (lf 12214919222) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 35737416605713) (lf 5839167571) (lf 132507057823949)) (node (node (lf 981886983952621714) (lf 138548935098396) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362559517) (lf 14967070875) (lf 9445818464106941382832))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 3422855203) (lf 13422362691) (lf 3422855203) (lf 3422855203)) (lf 125907840344261) (lf 123709890961617)) (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (lf 6241755205) (lf 16712016103)) (node (node (lf 17044108140563) (lf 15033491552) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607917) (lf 14832836821) (lf 62129856929839)) (node (node (lf 121506840682637) (lf 131952938975276) (lf 121506840682637) (lf 121506840682637)) (lf 69823350956091) (lf 51132995575837) (lf 1876181))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 16107724912) (lf 12148056227) (lf 12148056227)) (lf 127008023060679) (lf 7181459491)) (node (node (lf 5436219409) (lf 3227987) (lf 5436219409) (lf 5436219409)) (lf 97318390292621) (lf 647239) (lf 7449960491)) (node (node (lf 118209782210711) (lf 105563317338136) (lf 118209782210711) (lf 118209782210711)) (lf 30239992635415) (lf 118761685827734) (lf 140203773485287)) (node (node (lf 3468267126628559306774) (lf 15436513382) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115691405471) (lf 121510330736797) (lf 8389615725))) (node (node (node (lf 110511187370117) (lf 3227941) (lf 110511187370117) (lf 110511187370117)) (node (lf 10847144912193109417990) (lf 14227767375) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 119310502125765) (lf 61029808365639)) (node (node (lf 5570207763) (lf 3244399) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 62128917192721) (lf 68727060930637)) (node (node (lf 50031738724379) (lf 12080873500) (lf 50031738724379) (lf 50031738724379)) (lf 1482905) (lf 9150593986187843240136) (lf 508967238012370992)) (node (node (lf 53328528793625) (lf 136351656640566) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588751548574) (lf 105784551419033653416149022) (lf 141304358887647)))) (node (node (node (node (lf 1335429) (lf 141303419248833) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 109964048269376) (lf 88521223381137) (lf 88521223381137)) (lf 1613893) (lf 53332555735073)) (node (node (lf 918828891648401540) (lf 3277117) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 1794253) (lf 62129454243913)) (node (node (lf 99516339626131) (lf 12886007872) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681342992) (lf 5839151123) (lf 132507057627309)) (node (node (lf 6241361947) (lf 102266124582956) (lf 6241361947) (lf 6241361947)) (lf 8389091357) (lf 68725987057755) (lf 1007667))) (node (node (node (lf 4630814725) (lf 3178761) (lf 4630814725) (lf 4630814725)) (node (lf 6644097059) (lf 1695939) (lf 6644097059) (lf 6644097059)) (lf 117111747289221) (lf 141302345441441)) (node (node (lf 1695903) (lf 3293511) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 131956697071716) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14832771277) (lf 15638241481)) (node (node (lf 47830836387863) (lf 16107233392) (lf 47830836387863) (lf 47830836387863)) (lf 16174686353) (lf 1761367) (lf 69826438324327)) (node (node (lf 990879889489084556) (lf 12215287862) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823350956079) (lf 105181121531399715726917660) (lf 2039929))) (node (node (node (lf 1237127) (lf 3162391) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 16913031292) (lf 11611185285) (lf 11611185285)) (lf 1646665) (lf 59930162520101)) (node (node (lf 11879456909) (lf 3195229) (lf 11879456909) (lf 11879456909)) (lf 130303739125901) (lf 1695943) (lf 16040943787)) (node (node (lf 1253401) (lf 10201194520) (lf 1253401) (lf 1253401)) (lf 30239925518358) (lf 119311441764553) (lf 9372026984762365821102)) (node (node (lf 14966595743) (lf 17047126142) (lf 14966595743) (lf 14966595743)) (lf 140200686117047) (lf 9298167940976811344028) (lf 17249050861))) (node (node (node (lf 13490069641) (lf 3211559) (lf 13490069641) (lf 13490069641)) (node (lf 15503581351) (lf 15033172047) (lf 15503581351) (lf 15503581351)) (lf 119310502109321) (lf 495453140528414758)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 10404369013426501148690) (lf 10469531676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1116998272919437464) (lf 9150593986187708924056) (lf 132507192107217)) (node (node (lf 53328528777241) (lf 12482797626) (lf 53328528777241) (lf 53328528777241)) (lf 4362592305) (lf 123710025195735) (lf 140754603065534)))) (node (node (node (node (lf 1335443) (lf 9482770504547611443392) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 117660629778496) (lf 123708011454621) (lf 123708011454621)) (lf 46734143692805) (lf 53332622835744)) (node (node (lf 253959) (lf 3277119) (lf 253959) (lf 253959)) (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1794243) (lf 66527500738633)) (node (node (lf 117108525703317) (lf 13422878792) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 51132995624981) (lf 9298240007368016167116)) (node (node (lf 3394345040695296950284) (lf 109962706092076) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 8388976669) (lf 68725718605853) (lf 67076786634802))) (node (node (node (lf 13221568645) (lf 3178765) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 14362894422) (lf 11476983971) (lf 11476983971)) (lf 8412634141899923931268) (lf 9445746397716005126304)) (node (node (lf 1140957193) (lf 3244363) (lf 1140957193) (lf 1140957193)) (node (lf 3020251173) (lf 138553901154406) (lf 3020251173) (lf 3020251173)) (lf 15906480325) (lf 16712016073)) (node (node (lf 47832447049751) (lf 16912539772) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 51682885648406) (lf 110621361578709332567638062)) (node (node (lf 2214846487) (lf 1597620) (lf 2214846487) (lf 2214846487)) (lf 69823216705591) (lf 123709890977949) (lf 8389615707))) (node (node (node (lf 40133852209157) (lf 3326231) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517413499013) (lf 13893173320) (lf 99517413499013) (lf 99517413499013)) (lf 57729259986953) (lf 486445941139456068)) (node (node (lf 11879587985) (lf 3211615) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 53331750395977) (lf 68727060930667)) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (lf 104465886920854) (lf 123709622509721) (lf 62129856946225)) (node (node (lf 12819095703) (lf 13087719478) (lf 12819095703) (lf 12819095703)) (lf 105015911309471) (lf 69825498701915) (lf 2089087))) (node (node (node (lf 9887797112474236461060) (lf 3326247) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1368229) (lf 15436734566) (lf 1368229) (lf 1368229)) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 1220629) (lf 10201653272) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 132505178579089) (lf 110016824881924623630434348)) (node (node (lf 102814874558611) (lf 13892812828) (lf 102814874558611) (lf 102814874558611)) (lf 8254906427) (lf 8255152219) (lf 141303419363505)) (node (node (lf 35736342700049) (lf 13893058618) (lf 35736342700049) (lf 35736342700049)) (lf 12953575601) (lf 123710025162911) (lf 141304359002353)))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624741008) (lf 131954281152576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 97926090784102505085681668) (lf 123710025212065)) (node (node (lf 9961593105864873607174) (lf 3195205) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 139652339056726) (lf 129204361732267) (lf 129204361732267)) (lf 1679437) (lf 15638257893)) (node (node (lf 7822230220957885309074) (lf 14228185172) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460909) (lf 50583239802900) (lf 9298240007367613317292)) (node (node (lf 86322065875085) (lf 117659287601196) (lf 86322065875085) (lf 86322065875085)) (lf 1564735) (lf 68725987057741) (lf 2039989))) (node (node (node (lf 13221798021) (lf 3260687) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 15302418532) (lf 55528357404677) (lf 55528357404677)) (lf 56630687899719) (lf 7181475939)) (node (node (lf 3288473609) (lf 3178833) (lf 3288473609) (lf 3288473609)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (lf 15906480269) (lf 7315742819)) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (lf 1482901) (lf 122609976533143) (lf 132507192090799)) (node (node (lf 6375596059) (lf 14228553812) (lf 6375596059) (lf 6375596059)) (lf 69823216672799) (lf 123709890928797) (lf 8523833403))) (node (node (node (lf 84122371432581) (lf 3326235) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628540137507) (lf 131954818023496) (lf 56628540137507) (lf 56628540137507)) (lf 360328107062231048) (lf 486445941139210276)) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 62127843418129) (lf 68726792478765)) (node (node (lf 17593863929864) (lf 136349643374616) (lf 17593863929864) (lf 17593863929864)) (lf 1499289) (lf 123709622493337) (lf 508967238281003088)) (node (node (lf 18144022470681) (lf 116560447045686) (lf 18144022470681) (lf 18144022470681)) (lf 140200551833775) (lf 69825498701855) (lf 69827176546398))) (node (node (node (lf 95118293082253) (lf 3211569) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368201) (lf 16644694136) (lf 1368201) (lf 1368201)) (lf 745549) (lf 127558852591782)) (node (node (lf 46731190542357) (lf 11543830572) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 132506252353681) (lf 139104127639781)) (node (node (lf 120409073901723) (lf 125354795368476) (lf 120409073901723) (lf 120409073901723)) (lf 12752216218) (lf 6107586587) (lf 9445818464107210014928)) (node (node (lf 87045020344130017658339344) (lf 125356808634426) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 17248559265) (lf 140202699612319) (lf 141304358969569))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304224686273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954589) (lf 139650460008506) (lf 123705863954589) (lf 123705863954589)) (lf 811075) (lf 1843297)) (node (node (lf 112711552835717) (lf 3178813) (lf 112711552835717) (lf 112711552835717)) (node (lf 1908913) (lf 117661971955796) (lf 1908913) (lf 1908913)) (lf 12175328519692063703106) (lf 66527500755045)) (node (node (lf 86321931657363) (lf 12482723847) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446957) (lf 6107603027) (lf 132507057823917)) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (lf 8389140539) (lf 122060556427418) (lf 9445818463007429755056))) (node (node (node (lf 4630618117) (lf 3293443) (lf 4630618117) (lf 4630618117)) (node (lf 6644080675) (lf 13423370312) (lf 6644080675) (lf 6644080675)) (lf 112713432342661) (lf 141302345474265)) (node (node (lf 1302663) (lf 3211591) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 138553498501216) (lf 129205167055019) (lf 129205167055019)) (lf 7315628109) (lf 15638257865)) (node (node (lf 30238247673875) (lf 15301640199) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833297) (lf 14564368533) (lf 69826572574823)) (node (node (lf 121506572181645) (lf 136350985551916) (lf 121506572181645) (lf 121506572181645)) (lf 35738356211759) (lf 68725718556701) (lf 1876149))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 16643981379) (lf 15369281699) (lf 15369281699)) (lf 7896134315035445444742) (lf 106993846205060452603936802)) (node (node (lf 2951695242168969035784) (lf 3277139) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 130304007577771) (lf 778319) (lf 4501501009324950700074)) (node (node (lf 6715326495144419672198) (lf 10201096216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 10805829787) (lf 16107602032) (lf 10805829787) (lf 10805829787)) (lf 140200686117051) (lf 139103053652125) (lf 8389615709))) (node (node (node (lf 13490004101) (lf 3260709) (lf 13490004101) (lf 13490004101)) (node (lf 11745419427) (lf 14228774996) (lf 11745419427) (lf 11745419427)) (lf 110514274869385) (lf 61029808365607)) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 101553310987325458780586000) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 100066027552796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1581209) (lf 9150593986187843240088) (lf 508966138500743216)) (node (node (lf 53330676293663) (lf 138550679928886) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588483047582) (lf 105785658228184424664121374) (lf 141304358887615)))) (node (node (node (node (lf 1597573) (lf 9482770506747171700960) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 12885549120) (lf 123705863938201) (lf 123705863938201)) (lf 55530505183301) (lf 53332622934096)) (node (node (lf 253969) (lf 3309885) (lf 253969) (lf 253969)) (node (lf 58826892337187) (lf 131955623329876) (lf 58826892337187) (lf 58826892337187)) (lf 1925325) (lf 66527500755017)) (node (node (lf 117108525670547) (lf 1597447) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126800) (lf 102157552558725185994768402) (lf 139104127590605)) (node (node (lf 2214830101) (lf 105564659515436) (lf 2214830101) (lf 2214830101)) (lf 4362444829) (lf 53332555816989) (lf 811091))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9463472261) (lf 9463472261)) (node (lf 6644129827) (lf 14227767363) (lf 6644129827) (lf 6644129827)) (lf 125908377182341) (lf 9445746397716005191888)) (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 136354743648356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15906513101) (lf 136905372803273)) (node (node (lf 47832447000599) (lf 16643981319) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607889) (lf 47834326425623) (lf 69826438324271)) (node (node (lf 990878240020267148) (lf 12483723322) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823350956063) (lf 105181121517887267174711324) (lf 2040025))) (node (node (node (lf 1368199) (lf 3211543) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 17046683715) (lf 15369347237) (lf 15369347237)) (lf 44535120453701) (lf 55531981545509)) (node (node (lf 14026940557) (lf 3244381) (lf 14026940557) (lf 14026940557)) (lf 792728653582860428) (lf 1827023) (lf 130857723322538)) (node (node (lf 18143619768341) (lf 13892780056) (lf 18143619768341) (lf 18143619768341)) (lf 34088551759894) (lf 119311441764505) (lf 9372022478413690945710)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 140200686117039) (lf 9298167940976408625308) (lf 17249050845))) (node (node (node (lf 13490135177) (lf 3227943) (lf 13490135177) (lf 13490135177)) (node (lf 15503646887) (lf 15034081376) (lf 15503646887) (lf 15503646887)) (lf 8560262142083443769540) (lf 468430992672604198)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 114912724066449) (lf 59930162339885)) (node (node (lf 87421711769747) (lf 13087506460) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 1794139) (lf 141303419363561)) (node (node (lf 35736342732817) (lf 13087752250) (lf 35736342732817) (lf 35736342732817)) (lf 4362592289) (lf 140202833862875) (lf 140754602934462)))) (node (node (node (node (lf 1597587) (lf 9482761497348356702400) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 123158187999296) (lf 123705863905425) (lf 123705863905425)) (lf 55530236715013) (lf 53332488618016)) (node (node (lf 385055) (lf 3326271) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 125358687682646) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1925315) (lf 66528037642313)) (node (node (lf 99516339626117) (lf 1695751) (lf 99516339626117) (lf 99516339626117)) (lf 12953460911) (lf 46734814781461) (lf 9298240007368016167084)) (node (node (lf 88521223397525) (lf 11543371820) (lf 88521223397525) (lf 88521223397525)) (lf 1423172670513840156) (lf 53332555767885) (lf 2072825))) (node (node (node (lf 10000375941) (lf 3162383) (lf 10000375941) (lf 10000375941)) (node (lf 93469629776035) (lf 15033172035) (lf 93469629776035) (lf 93469629776035)) (lf 8412670170696942895236) (lf 9445746397715736690848)) (node (node (lf 2214731789) (lf 3260747) (lf 2214731789) (lf 2214731789)) (node (lf 3288703013) (lf 136355548954736) (lf 3288703013) (lf 3288703013)) (lf 13758931085) (lf 9150666052579048063176)) (node (node (lf 84023517438318590189256710) (lf 17046683655) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 47834259308566) (lf 110621361574202983892762670)) (node (node (lf 4228128799) (lf 13423247432) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 121510733455517) (lf 8389615675))) (node (node (node (lf 40133852274697) (lf 3195163) (lf 40133852274697) (lf 40133852274697)) (node (lf 125905692565637) (lf 116561655005256) (lf 125905692565637) (lf 125905692565637)) (lf 44535120437257) (lf 486445941139456036)) (node (node (lf 14027071633) (lf 3244383) (lf 14027071633) (lf 14027071633)) (lf 1062944631225090188) (lf 62127843418185) (lf 62129722712109)) (node (node (lf 17593863946260) (lf 125354526933016) (lf 17593863946260) (lf 17593863946260)) (lf 1499317) (lf 136903762043081) (lf 62129856913457)) (node (node (lf 14966579351) (lf 109963377180726) (lf 14966579351) (lf 14966579351)) (lf 140200551866551) (lf 53332690034719) (lf 69827243663455))) (node (node (node (lf 9887797121270329483268) (lf 3309867) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11208532105) (lf 16107044943) (lf 11208532105) (lf 11208532105)) (lf 8560262142083443769480) (lf 130857454854342)) (node (node (lf 46730922074131) (lf 10469212167) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 132506252353737) (lf 132507057873125)) (node (node (lf 120407060603027) (lf 116558702215196) (lf 120407060603027) (lf 120407060603027)) (lf 4501284809600976371738) (lf 6376087635) (lf 141303419347177)) (node (node (lf 53328528744465) (lf 116560715481146) (lf 53328528744465) (lf 53328528744465)) (lf 12953575585) (lf 140202833862815) (lf 141304359002337)))) (node (node (node (node (lf 872488965) (lf 3227907) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 136352327729216) (lf 1335331) (lf 1335331)) (lf 97926681079912863791333380) (lf 141302345490641)) (node (node (lf 1187975) (lf 3227973) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 7822230218758660702340) (lf 14362001415) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686289) (lf 46734747664404) (lf 1957999)) (node (node (lf 121506572230805) (lf 123156845821996) (lf 121506572230805) (lf 121506572230805)) (lf 35738356244535) (lf 53332555702301) (lf 2072805))) (node (node (node (lf 7231862348606289805445) (lf 3293455) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315075282931302404) (lf 15435874371) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 98530627489893313900199942) (lf 6778806307)) (node (node (lf 5435957257) (lf 3211601) (lf 5435957257) (lf 5435957257)) (node (lf 7315234829) (lf 139654620758136) (lf 7315234829) (lf 7315234829)) (lf 8707854109071898083468) (lf 7315742763)) (node (node (lf 118208171548823) (lf 12080840728) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 122060287959238) (lf 140203907735783)) (node (node (lf 4228112407) (lf 14362771542) (lf 4228112407) (lf 4228112407)) (lf 96114251527134608856825886) (lf 139103322218701) (lf 8255266875))) (node (node (node (lf 9731907717) (lf 3178785) (lf 9731907717) (lf 9731907717)) (node (lf 56628540203047) (lf 136352864600136) (lf 56628540203047) (lf 56628540203047)) (lf 468414498119122952) (lf 1062977070777794724)) (node (node (lf 1543675923) (lf 3342691) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 62128917192777) (lf 68727060930661)) (node (node (lf 14563942553) (lf 138548666662936) (lf 14563942553) (lf 14563942553)) (lf 2039991) (lf 119311307448473) (lf 508967238281003056)) (node (node (lf 35736342749213) (lf 123157516910646) (lf 35736342749213) (lf 35736342749213)) (lf 140200551833759) (lf 69825364451415) (lf 69827176546366))) (node (node (node (lf 112710479126669) (lf 3260721) (lf 112710479126669) (lf 112710479126669)) (node (lf 1908903) (lf 16912449615) (lf 1908903) (lf 1908903)) (lf 876621) (lf 1071984270166769830)) (node (node (lf 46730922074117) (lf 1474567) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622125) (lf 8265082710607389065360) (lf 130307900350637)) (node (node (lf 120409073868947) (lf 126454307012636) (lf 120409073868947) (lf 120409073868947)) (lf 104466155389082) (lf 4501428942933745877018) (lf 9445818464107210014896)) (node (node (lf 87046200935750735069642768) (lf 126456320278586) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1153027620231053472) (lf 140202699579551) (lf 141304358904033))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31be03e8af098db178c2ef8b1898d7145c28d4c698ba2183a632cc650139319e307844f0a6521fe473887e83fb02740fe8c65906e23bc42f4c638e0e30f2630c0a301420fa262fc28908e13176151837a912b10345ed4547888a151a1dfc3bf112a027241ec8e71079316e2228c0698b308e41454c578bb2304a62ac4b90b91314e21d847298a3160c1be4c4f891212442e44c4d80fa06a2625c70d0f0510e6204843895eb0e741ff49ef93de2bd44b44b6b809a012c47c8b6b11e93126350873f0f09311e03680da988b014c23b4c4382460d32620c1d501e5145e3c785170cb130fe09e8542987b093c32f4c3b8e3e1e1261cc4b30972197a61bc4d1099a19fa61ac39d0e3e1f7a619c5810a7d2c2638f8b0887970aa41c043c987960f240584b4186522d02618c3dd07be02c2617c06901b530b626884cb0f0930ae3c5851a9853141429b4c27893217222e7c4df0ecd17362e7848d0b99242648480b0984b048c611c5d10a85308636682ac983f090c14f82ce983b090c134829f046d306e0ba81aa983309b43a08678982f1cfc3508678982b142c2e9853298271ec43f0481991de2064003489f91da227a608ca13181f1ea44d84c0d8f3a26c2605c12f02b130260938158906323b44184c078e7e19da602c7a3139922ee45d8486980713842304c018d9a1e025ffc54308d61522321c06f08e91906320864315cd2ff6222867697f71e2c28e4bf98256049c4104bd988262f625fbc4df08c52fd6097834a97e710f43374bf186460c4c0584add861a2b7404e4bef83da185a5f6c12f02ad20e641c809c97d710f45f4c63b0cd52f9e0e9818497cb022416b4be3813a22f4477883697c3141428e4bdf89be185a5eec259087619f245ac8b5090d2f6e282851a97b318ec32a4bd788261a4c32e4bd583f2055a5dec1af01e22ef25e9c41317a32cec32c4bcf88262cfa5e6c59b1797104c2914bc9811206c25e3c32b0f0d22de4688825890e209445b4bc58c762f0e12c866e9783022416c4bbf85de08d41574bbd839e06125ddc2a305ad1a6e222869b0cf92ee6022804706992ede077858303012ed604e83c1112b20f44738894976707345d8c0d501612ebe33a828a975b1be43be4bab8e7219da5d4c31901612e9e032842908e92e96359878697470cbc18d80b0916313ec058481b903622c42434ba18c76195a5cfc8f110392e761858b9b89ca1d9a5ccc44b0d4e111a5cbc0bd01760fca5cac6bb0d8219525c9c5050a692e4622f80bf08b52e3e3c687e0971b01f45c44b8b876a0d2a5b5c56316d52e265be80b1170f05c41ea837c96fb0a6c5be4b858e4e1d725c1c4450a912e060ba80f296ff22cc2434b7d87a60dea5bdc38314092de65538391133d2dde1ec83db01612dd63fb8b738be61fba5b8c243046d2dbe04482ce96db0a7c1c04b6b841e05825a3c3c3168d2da62ec87e096cf071c5adc37d0702072c5ad4b658f462af25b1c3cf07a202c25b0c5990c2d2d7e14f82d096bb0e741be4b5b85e202c25acc3210e161e1a5abc3ab0fbd2d5639f87ec9157239c4554b53888a15125a8c6750fe52d3e31d86870cb12d3600d8b4b8812102c23a4b49859e0b4425e808a968f0f140584b4585d6072c0584b438996133423b4b41862e02c2255c47708ea12ac21c4b3f8a0a147a59ec4450cf9215e478885696771e3c28f4b3996720c741908a1c9673263c19589a4966f093c356828a966b166c2914b3386ca2cc61b389b0946328c400d4b2f89ee11da596c36b06ca2722595c91d14ce02c2594c9ef1212006a593c32b0efd2c963d18b238f522a4a590c32b0f0921c64738870909b23bc4264b1f83a6060258ec3b50fc12c6e3948721163302742438839162f23c44594b15824603ca589c59b162307cc3094b0f8d3a19e2586c1cf01e2051a585c5d90c252c262e887dc960f07442c34b058b0e07441f04af78e0e0c9c16c80cf0f0d2bd62e085b50935275e1c88a0c8ed31da457a8a5e8ed31da43f5873f14b61a1c52c87a7136d1da64db8aed14c21fac57b89d70ed21fba581c5050b4e147257fc09d00b620dc477882c8ee305c41be47698ed20d8450647698e861cfc52d839d0e3e245452a8a270ed21dc41a48259070e0e441c989f1132a25c41ed824b064202c4145807d01a2017c1678379053e06a4086801a8ee3245452a878d0f220cc433689f104b20f6c058832d07220e4c4ca8971049601f414582cf05b203441bc86d1035a16243e547698e861dc43b48afe960301f416c4aff87222bfa420c8af10570274415884095ff245452a899504960e1c1c982d913e225c41ed807d01612bf62d0861295f708d41394af984b20a2a57bcaed14c21fbc1e683d7141a0e1c4f84af58f3a26da579c6b10f0d2bc616c82d504660aba577c4fd0c692bb63d189b69043001c04e881d11e220e240fc0071042207a575c12306952ba605080a307c12b9e0038487103e23b445a4ae589fa0cb43c24ae3800e20ac4144ae186421dfa56fc09d061e2b7641b88ef10f52b6e1bc82d495b31ffc3f74ad78426081c0584ad58e861fb2569c9f113fa27dc568c4130a35125e24b801a959f19b4566c79106912b2e09785369593097c394866c958f04d42ed83a9158b14d43c9834a956713642cf861695572acc555868b15592ace348868715652b0e4f0869113c5) (ReplayFast.packedGroup 6 0x347668a85e49a371014200851e9a3323542f243b98f7a34441dc81569a2f078c0e081569a2b141c2b8851c9a27141c2c585d50afd2e7e2828509173e04e21dcc7bd03820ee2688c1b703721f82100cc650401343e26484c70fb9343620284070f29342e3de85dd0771333e3b3875f09b2333a1dbc7bd076e342639587de9a0f147c20d881c9a0b33dc32e84191189340e38f86789a031b8445a4cff801a047a67ec7270fb933ee077811e99f318543ac87e299ef1b4c31e865699eb141c2c5851c99e71c8c678c6d30ebd0ee61dc87e099df103425f4ced8ba2161a4dac00f136932f65088cbc9953003c6544ceb808a010c0ac4ce988761c7c33b4ce7875a0ebc4134ce589d2206c45e4cbf937632fa671c6c90e9533860fc81eb12f5337e4ed8019001e005c4874cdd81fa166c28e4cdb8f7a2da266cc4130cb1335e5718cd58b16165c45d4cd389a618d2668c4e109aa3312667c7231189333641388a90881332e31d866e9957003c6554cc98e161f4a653c00f194d331e04e883d10ee216c14b816906ed33162ea85dd163103ae284812701d532b60078cac9987005c4734cc18a12147265fc019002e003c47e4cbd8032005c007890c9977045c0868914997332744fc4cb78dc62f5a65ac57b02d2179442e88dc9967027447487329963045c0d84caf89b22c62656c0170032234a655c019002e2ca2654c019002e23b24dac0191369216642c8168994f006400b8914994b1e5c3ce89ca97f310542914841898a21042214b99860e1d9a5bfc07d059d208651b8a6d124620825a5c4fd0ffe18e257dc3030daa2c62528c4fd0ffe1e1a526c82b11b929263a286ce948b317400b4a4181de0df251ec2cd059600fa51cca0b06f928b61eb837a8647017c06d431386260c8c5164a358c7a1e52518c63f0f2904ee09d817b01e528b65a380b102e20dfa515c5830701282e0bf849493ab299c14f82a3001e26d600b88f893270a6c14f88c90161090640c881f10c622d4375824092df2844151800f14220a7c1518017121924b60538b4a803724b400d4949924a282a495c93513a9247647a8948922b24c44da490f920a264a486c90d12dd23f6480890e91f3247451848f1924223c2477c92b11dd23b647c88ec91cf24a447348db9272236a469c8fd11a5233648a88cc944f13345cc449b9236126a463c919118d22660208898881701442054913809e2bea225c4cd0895111e26684468893133422448c992362322221c4c5088511062628440887f131421f44438806110a220c403088110fe201843e8937244c24d40198032126a007c00f0935005e00b849a8037291400d4a0b9472006a4eaca4d003525264a4801a936b292400d499393aa006a4b7ca0b0035243e4da801a91e328d400d48ef9482006a476c96f0035239e51e801a91b7294400d48d39326006a466ca2700352326516801a918f28ac00d4899921e006a24ac4950035102e205801a8917122c00d44098812006a44bc899112d224644c8890910722644414879913221e243ac89910e921ae44c886a90bb226442e485591322152425c899109520ce44c8832890f236c243409d91b60272003c8db000d22b646d88ac9047239c41148a191ce2282433c8e710cd143e476850e90df23b4437486591da2192428c8ed10a1211e4768846915323b445448c591e22dfa40ec8f1103922e647888cc913b23c444e488991e22222422c8f1108920de4778836914b23bc469488591de2292287c8c50a1d20fe464850e9077231c28744879172121a19cc8850671027641f809c906f20dc04e482790760272003c827000d208e411800696cf01145fc48b3899222ca320c4070c812d2e0568b6689572d2c2554aff80862bfa61ec69d187927be4fa89ee974f157c5d34ca38e022eea650c68717412e662058b9897170cc45c54261808e0982131c04704c5099602382648a1f1014287473589921cd2274c4c309d1107e200841e8e671324399473789921cda2f5c4c70bd5179626385e48bcf131c2f344218802108220ec4010839016e021805a80b3010c02c44438092110a220c049088110fe024843e89cf130c27344eb898613aa2f4c4c70bd104e60228138826f011409b4c198d46306264fc3d70fe52ece2678bb2886710242194071809601c2280c4cb0a0113fe26584fe8a07132c2814149809a05220a3c04d028d052e026814a95f70bbc57d474b89a21d2a139c04f04e5180e2678602886310242184435881210d221bc409086d1d36268874c8c0b133c3024601899e1802225c40b0895111e20584468e9f13443a7444988161122610c2f318412ede0cf8bb6961b01345864c9d8a0a04bc29a4643888a190a41ec83d01392e7e0038b9f109d326e38f87f2993309b417d4c978bca2c5e2438b1711a9207640e8006992b1ec45a84c938826117a648c7270fbd323e15082d0991b1c7c3364c8b8ba21fca5a8c5990f952d1606a8b4491bf2d441aa482982ea0df218ac327062a02c2323c0070c8e20a444c88de99130a6c1bd4c87853e0dea642c2a1046d0f9618f80b087c70f9405583e29167121c39988b311e2238a641c379059d32062e8853e98ff12e425d82d498fb0134027835498f715542a14c798e861e0a484c9f5121118a63bf86290f0131de3d887ca98eb02cc58c4c7381a600fa638c7070cbd)) (q (ReplayFast.packedGroup 6 0x1fba752c5b50b0d3a8e2c98b189d43019c21584729d3f272c1c58988829303c40a44e9d888a2ff4584853e9d370eb439887de99b70ed466d4e9998421fca74bc8bd1b493a5625a84389d270bc41564e91879e2b52747c6df1d153a366a688390bba1f82745c63b0d0a195a744c4890996133473f846e9d0f1e6c3ce89bc9d0b32bc3ac86c68293073c0a44e83822a157c2954e818bde1fba73fc035087132a64ba8ca89cfb10f42ec866b0f121f7273dc3ab0fc12ec60e38bb08cff1a9c222867e9cf30bc417a82369cef133426785489ceb1254478840b009a1522739c0170032102c47885f30a9214fc2aa81469ce303bc2c34c8f8df6323a737cbfb0f9539b628f8e6b8f1e1952734c7910cad163e2c785d50c25399e26f860e9b2318f46c84e658ff21fba731c5890fa539860c781930c2d397e2c785d50c1d397639f86789cb71a8c6034b558fea2d5272cc80516b1395e16c82cf0df60aba724c2111c91394639c8bfc9c9f1ce433c4e4786422f0213bc27708e5305e60b8e471409305e70f8a03182e28043488e4e9c9308140584c179c8a27ac6ea8e510d06387c501835706ca273c4a18e4913fa1a1c4ff8c1704b2395c503873f180e2ff421d89f9159614143d489f69caf1ec41d587df069e1c7c0978e56982f305c33c8a070e3e2d5e3d88b569caf2ff44fc4e558a9a14fa729c1ab035212ec0464e519c3e280c4f886951c9f27f4726c7a7135d392e383824f187a0b6401c87a5096e10ca724c7a71ba922c66248e3f1161391e3d189ae9c8b0d844d74e43817a02fc3b34e418be61ffc3f54e3f8e7e1fac0ec87ec9c7b02fc05d86149c7705cc2c34da993ea36a271cc6b30f0938de036847295f70c2c3728afa9c6b23542f34e3383ae051a718c34d0cde048c21d85449c5f04bc21e85370f260d32716c1f91c5716643094e298f2614da713c12f087a30a2712c1591c4703dc07f881c9c43176c2e98b189b6f17446db4e1f8f3a26ba70ec6df0ecd386e70486549c330eb41d78b189c2f1cac3918b189c2b137c3468b849c27093404182d9059e1b2c1574e1183da2bf2707c68d1c1b10f42304e0b8d0a1c9c5f44beb8e4e2faa704c7890f95381e3c687ca9c0b103432a4e038f3a3752700c5450a7e075c07681469bff12cc21c4dfd8c161d926fdcc910f1219aa6fcc759195e1ee43ef4df78896155c2244075906e20d403a4df589be18526f4c7b91bd137ce45788a91056339c39587e29be314142994def971e0d226f6c3ad06060fca680c6d31a0137ae3938c910fc61ee46624de98f762c626f3c78f0cd537963dd87dc995f13946574de3825e2fd43c9853485db1e1c3be82ed0e9d378621d85389bbf1b8c3af41218bb2183a08ec11d001604826eecac916cd376e0f681569bb30eac6484db79b6e1faa6ebc9cf0f6e279a6eac387135d374e17a82f70fd9374627684be9b9b0bbc6e64dcf9052321c4954dcd846a0ab25d4c32d1751372e3de8a049b9310fc6e3c8a91169371627b84789b871e343ef4dc18a1614345734dbf855208da6dec333066a20726ddc41d113a20ba625c32709ea312a6dcc7470fd936de38f866a9b6b0c941ff4db38bb21f72674c53319d21f72637c73b18dd36c632a878f0a35158640584f70ac218e26d7c967022e243a6d6c4e503ee2d826d5c6c10f292c6e3b3875f09ca136458d43b387660ec44134da98e0a1bdc6554da78e3e1f726d2c1f90b32185c28d849f09d1368e03e81b0997317442f98cb89b4306d40e086129b3f045c08688f894630cdc5184d9d85c222ca6cdc63d0ca93666198812b1ac9365e39d87ea9b2b043408b88c69b2703fc40f4d91916a18fc40f4d6d8be635b2684c8c51a9a342458c4d8f8256055a138c2710cf1363619888e09b170e1c4d84d89876a1f7a470c3b506ed1bce3798487890e23826c3c0c102b93616283851a9b071cbc3ef4d8183ca04ac0ad4d7f8ba21b343f948b78e461f7a2d5c8b70b5535f64bd810d022e25226bdc5a31af31b943e54d778986131c3074d75880a100428d4d73837e06ec1bb4bb99772240a6b8c4c309921d726b7cceb1a362c624cbc99711f6264458c492794e228ec4938b189adb15443194d45972e35126b5c78b0f7e1f0469188ba9ad3020c01f4d678f4e2ac26b2c3b30695341667b8d050dc223126b1c0f7024a055a6b0cb6706952f8e3af876705ce2f8c2734d5f950200640078017125535762e887e09ab70a7416849b594ce26d2661c70f1985356665e87091439355e27886349aab1c2c3898d548e1f1c0c3878d5594f2006400780170035330e5568a730e1200640078cc29aa7271c38189c29aa326243898701197d353e6a68b67107217740f281c49a9b0ef41dd88389a97043408b8b289a9307946a3c1bf02ad35160fa815c9a8707c430b4ccf8ece333c27288389a83345428e8d3f9a4616b269ec10d022e247269dc81d103e20e439288b49a730b843ef4d0d9a1a0cc44e94d378b16184a69ac0450086056a699c7f70fea2a8a698c4c309921d92697c4a1093e148a696c4e70ecd223e003888e9a5722ec40d8ae3113634a619b8a31083d349e26184c70c29349626c85970c1d348e28e84a50a3d16b641288d10b59232e68a8837107a232c46c85e50a0a2cfc28e84a50b59348640e886c9a3f064428e41658a0e05942c98d150afd) (ReplayFast.packedGroup 6 0x294464899304860b4278bc3311e2d30de297866e985b153c29f4b4988261972387c123069d0ff67a48a79185a3d3c3838a731e7a29d43688ca107fa29e419084d1099630dc3c243fd87fa29e4616832104720b3c7a784910e1e3a24052849309121ddc145802f169226ec1b08a11070e329c1c081751eab08dc4644f53847232827a7ca79185a1c1c53986d11e9e26ec19084d109961e143598a550d4629d45ec87a914cd3d3e53c8c2d09221c3c74483fd13761ddc38383211e9e27d41c38f5186c228427a7c24b092202b405282cf1e9e2d24005818107013d3e53986d1099a132c3d4808314ce3a541c08175119209a413e8a7508e63d365ec8a549e8f06741c04c2d94f230b47a38f4d0f9a2a027a6ca111e970e444cc4f47892612244038b430e3530b653c849309123d2c5088c2d1e8d3d2e53c89990922124c7a58a7319860e4476e4f4b892612243248f479e721c6a7a2c7d507cd0ff61fe8f398f4626ea1feca790926122454083fd13321c6c79c839114213ce679c8c2d8d560cac6164f398da220044068a8514de1ec43d28b5114cd2d0e3d389ba87fb0ff453c8a810da20b1c7a38c2d168620044068a851e8a29ba5a1c2c7185a0b3479c829f1e821c1c5a18f49980e29f25a1ca6714e618ec36884cd09961a1c5ec865514aa10345a1847300de26ec5338a810da2124424984891e961ffc3168627150a3d2463b85a719513d2e4a78a6715021b4424880ad014a124c2448a6f18aa08745a88f490f1633746544f4794f21c1c53983fd0da230de61b8a789e870cd4093834c986f1acc52a8bd91e85301e3ce89ba87fb29e453a8c0714e60ff4351826f186d301e24987070d32373461b43fd93b62a0453a8a791e721b4424984890c921c6c14f82c7059a1a8c26884cb0f0a301c54287b1186e0964248849309121f2c2c48f47075628444068a6f16a216845338ca907fa06b40d88175023223227a3c7b10f961624248849309123d14537880d14220e4c4dd8ca91e9218b47a3834e9e9306b40d88175022e23227a3c123099a132c26786310a82083c535812f129d3d163d88b511e85301e2668c069e87299c7a0c7a913753cfe1738acc9e732a0479c8f3b9e76284279ec6a3186d3cee1b089ba9e730e1c4fa4f378b8e16e400c4f358ebe34c43ae4f3397b22652729c3e50026003405881711ca53cc618a870d05a93cbe2828aca9e5b382c67e843b19013cae61287e09e531b7c63b43e587ca321a793c2d5059e1b44792c2390cad3c865578ab70dbe2af21f2c0131e420bac5b681d107c93c8e1f981f9127d3c8614f801304862dfc1c08e7903a202c278fc9c71922271278ec2eb06260f9a78dc6df0cb92a9655f8aa50ffe2ada78cc1ab035e032c0464f17876a0d22613c48f184d330607b8cc09e2b1eec2ea87dd0ea6183a789c3c306fd3c466e4866a9e1f0a641674f0d8f0a12bc3bf4f0b85e20b3a784c73b0f053c1e34a8f05882639b2781c17903593c062cc85229dff0cac1ff4efd8df21f4a77dc08305b13be63f082e90fb93bde04e88e89de70f0c7794ef58f5226b2779c2a706f53bc660d89e69ddf1e0c3bf86b309fd3bb6141877e9dd70a6c1674ee982f20df2773c6cb06f53b961b089ac98371e8c4d641098212083c60d4ee3907a214c09c4edd8e0a1bdc6af4eaf906622ba632cc6503fd3a86124825512553a461c081d91db9374e6e983549a0709646814e898e1a1bec6af4e8585461bec39c86ce9c9705e42c34df9898637e25f1c04717c5350668d8d409b93100c6e44b9f8642392a51cc405173d03ae07b80ea8e3b004451c47178e2e123c38e4d2b880234aa684cd0f1a1134c62618e8497c734c45f148cb898e232a58dcd31163535062638d409a77132469d4e2188023aba668c4c719a1385e2648e16995f130c6574e13898e3882636c4c718d905963e08164998b131c6624dc9898e37226e0c00d1c252fae2028dc0973f01145cf46858d0a2faa726c38b1c99391e3868e4681d70cd40754bd98d122f625a1ce89168539463568ea09c3f2004748469f8d3e301a689c7bb1a2521060248840925b02844964d9f8d4239426aac11b1b3d34f60898d3c8e1f1c046aa46fd8dfa1c3a656c807199132ae4cc8cac994f27d4655413b94fa329a085c10b027537de0288df6944f0144513444b80a2112a224c0510891280e70f8a029dc306c40d5808302ea236a749ca85001e3a4a76fc5631b893b7617883e69db70a8c1c04ed983e62f7a6edc12f1bb53b5e19087808d1b137c346845a9d272a1400c801711b539f64db8e7d137d3a163ad8e848a7b1c043e9419b80f6002c01e803305860b2c1be80db097e066c0c0453b8a7a14ec238423387860e0411982ac947305fc00a800b093228e474983809dab1a3421e8de79bce14da769c26f1d7d3b461ce87e09d9f152423485429d9b09bc59ec6a7167937262ec85d51b913b2e13786a70cf13b2637183010ebd3b1e08c810f11f93b160448af09d871c7c3404ec18f42272a75fc69d0cf9111e02884469d7b1e644e14e7d8d1a1c9c73e4ebb81fa2f3275cc2690cf1332e3448cca85230a443634eb78f621f7a66cc6890c76336275ac4e103f6185a759c4e10c293ac60ba81ae97e71a2431d8bf29d5f103c20b8ae69d5b17645b4878b0a653aae3d887dc9d530f5c3f64ea7873a))) (q (q (ReplayFast.packedGroup 6 0x32ca7aec083036206a401f85831eb93f466ba881d1b7a14241a580df0a393f3e4d0841313293f363ca87d90cd93f2e1d583a5139d3f262098b4e9f8f1b4c6574fc5908a213a7e1c42b1eaf095c7ab4fc1849a23f27dec6b31f793efe2e88ed09f7b13ec23b4fbb8a3e104c7dcc79f13853e5e0b88f969f6f0e144d74fb5818a185269bc5d51a6d3ece4c387a307262b027d8c31f01613e962ec8fa49cfb39f44e34faf870a25927d6c7a3154d3eae40e886d04c13ea61c989ca9ea3080c7a84f91820e3e427d3c7df1d361cb46624fa58b323e727d1c7071f430c5416c4f9f85461b3a7cecc1314670fbc30944058806101451985d90a653e6e6f487949f3336cc33287949f2f080c0d44f698b723da279ec045009214e2025c04b1e7931360088175189a02c27cac709197d3e4e1aa823506f53e4608888fc9d6707c475948ad915a21ca7c7c61309a2162c4624f8d8bb237c2666c4c519993e2e2018ead1465247e02280491852247a6e3c5d916d23ab45ed860f0f721eec220849f1b8d3e263dc88b49f0f020c47c4f8593960e444c44383935e0e0c4c44c6b882631ac5e54f83882a146a7c0c1e70c25210e6ea89ca903320644214f7f84de1a8c33e4f7d9df222cc3ee4f7b836200fc2e384309ef302940d54f778b6e171465f4f75827a2e027b9c45f172201627b1cf630fdd3dc62e38f6f80fe06c27aac00f00323d527b6c37b06fa0a6c7b5c17101613da62e3800e9ecf10343c084d308b53d9627d8c489ec717fc0584f61865e1e1a7afc5f90fe53d7625985c895c31a8c5704f5b934e1c3437d813a9eb317e43f54f57822235a27aac01712393d4610680b09e9f003c00b801911cd3d361518a489e9704fc1f04a85801e2a1206cc77d01b21dfa7a3cc9b0ec53d061ce871f0ba21fc279ec06b01613cee3fb87ea944f1a0451386789e731d143404f37863e1c4c5804f318ee202c278ec7a114413b5e3ad865494bb3974556869514b939de252845a9ce70f5c1aa4e5d8d2e1a4452c4e5384d602c2724c6a31cb938ce0d581af0392032c10e4e0d801e005c00c88f09ab3005c00780191291350e274860e9a3f005c00c840898b71cfc7204c318fee1ffc55c4c078246056a5f8c6a118b52ec600c88cc9753287437c8d5897471c24276877c971b29cc3f787ed0bfe2e263a180b0909b112429f4835888a2d4c33e853f03ae051c13e800b095501de03b8139109a20d25bbc8dd0bd52d8e719853e96b7185c2b885ea814b029479b4b47814a394a5a2c0a51e612d060528b409687029478e43e5814a0f9256bc0a517612a160528e72916302944584a81814a392253ec0a51751003e052800e802f029400b4a45814a291253cc0a517e10c4e05283128033029400c43c9814a0f2253ac0a5168929ce0528c3094df02945bb4a6b814a2d8a18ac0a50629299e0528ba293eb02945c649db814a2d6a4ddc0a5171126660528b46816302940584975814a2b5a4a7c061084e13bc23c48c98ba21f8a01ac24d051600d4018852a90d30a7417d485f8b6a392a40ac43b08bd189e3e987971029134630984a10c29133e4288138899b009457f40a5814a217a249c4e51a85122657188ae87fb2c342a440a5937602947a840af8dbe2d42056c00710d208fa052cb4314e60ff436f8751092612243e1871507d6133405684d1070e0e441c98c0713ea26ec4cc897514fa092c7a0869114ce23241ab836513b6253c53780af028e029473b82fd050e29ac33b8a7507fa133c2688f3d06f21fcc3af8c9d150a1f5c6ec40af87fa1d4426680af015a133c2688175105203cc1f3814b0fd614fc40b86270c5a06aa537c24b07020b4416b817504f2020c7aa4a55887a14ca514c117010606ba508c4190ca9246e4248104814b0ff43a8891b015a029424984891326020c16c87a70e2908ce119837c922f1ee43dd84a3192d132e0c78d1e8923388c41c43fd9e722a0426884cb07fa29e42488781122e3d2c1958a10922f29e424883fd0996134476b487b8b861f4a248c49110bf3ce4540427f84fe0d52260c3ef0fc112464dd8f3b14f21244537835713b6245c1c8899910f6217c2604917899e13441ce83ab150a1ffc3f8485f8f16217a43dc7c90f4e29cc53c8f4114ce1a8c3598f4d14e9130679d849106ae276c1c987a714e61f2c43d86eb098121ee2488a6f14f20ff426584d110f6304c48b487b8aee217e35586b314e629547a08ad114cd130653782b114f20ff451484c10996134442f8097011e38341f982fd0f061ffc54287df0d76206c43d830e9c1b078c7a3485f94de29e41fe84cb09a2383442f8917950a1ffc190878290bf0fcc51484c10fc21f7c35d881b104a217c46c85e5122e024417381ff1e9304bc1a7491787e628a448b84c1163207d47a3c365129d383653c8a6f0d060ff451489170982132c26882fd0f061ffc54287e10fbe1aec1708d9d1632209406280bd11b217943598e0d14a93cf648d80ad014a0df41c0839d1326020c0d482d903b60bf41f948c9923602b4052810d022e264c46482491e8e0b5a248c4911e75313e0fd882a892329e47a486070f860fac1fe8491015a029424984890d561acc5398a5507220e1c1c98999194e32a41258f4105b2299c62780830b322f2c79e80f502ea06ac1b2821c9e930c847a54efb849a3bea79ec91b015a) (ReplayFast.packedGroup 6 0x185a67ccded07e63ff42ee8cf8a05b37a458c8e170c7a1b1a815c8810fbd35063c587b91a8140a662681b1204f020c48e50258f7617543f04fd9894a3f62519c7bb0baa28cc3f0400180020d944e64fdd81ba05d47ee8aeb01e540868108c28a047109c01f5021914e110280fc7a913810006000901aa03b1e744e0501b86ca27026fdc7271bf5405e12182690515401e3c58c259a4637a2000c0010f5230944d84fd18d2a2e527bac2e71bd1309600087a900021e6c80b835d200e0d740009017203626b44e489cb07560e4c4b281150f6226e44d988ff072237547c28f7507ca23f400e8063049a020c3d2803f1386103421489b70d2a39ec2ea8c250fbe1e4419983351fa22e541208654a037153c803d0071359405e3d08000a02b3b9c66f40018002340e1b289bc8263340c3ef400180020d740988b329f170a7c64383811cf207441f34131a01e3dec09883ab1f1632cc808c365137d04c67bd8ff706ca04c2807c393200b0d944e54f5795360e444ce4131829a272c4b288ff136616640988dd50f260cd47f483e50a3623f47ee840d00c63d5c4e14ff9930a0e444b14ff786ca3e127cdc39113153dee1b289ac97331a4c37184df173100063cb80011bdf1f0c6fc400180021592611c1790b72161a5f4c68717d1223e34a8c6a82bf088413140018f460002098c3ab201a3f940988d751f023e0c7bd838f1bdd04c6659840117b50006775815f0f860d740a689c911fe26cc65989bf02620ac47cd859b12ca1e7c4e1800106660cd419889af1fde0074447839a800326fc4dc89b311fe0eac1a4834b0246308c66a885510d63fe409b8ff5000a000406f823f0a3e104c4db8ff70ba212ac80a4ff78b161f8c1738ff69ff3162c04b85dd1fed308e3dc8c231cf53e6e15889b9136623fc1d58f810f3e270c6f7878d066a2e3c3ef8fdd0baa07cc4404def87563e0c7c083491ef607cc2c783f31ff2185a659c3ab0bb232cc6f74131875627244c487d7137226cc47f814d202240142cb879f1386405c1a4834b201e037c28481310a3e10347cd89c50d4e190a7cdc63b04be3e6a807c1230a5a26244dc89b311fe2d4c4e2825d201e106c11e8b4ea02f26cc47f83ab0f1a2e3c7d385d1202b3b0c4e250058a5a0eac4c487d7071e26cc47f814d1f023dec19a8fdd1f713dee1a48f7b06953f763c983330a3a146c20d8fdc9f0317747c0488187e6185c17088809ff30b744404cb3875640347f285d9200a405c5638f8d0fc607ec21e82e71ff232ca7fbc7e3201a33547ea8883189e1c9c1f980c1061d3f562cb87e3201a33544598c4f1fed3e0e0fd83f3018a185a0afc7c302be37e659289bc82bf057c2b2c7a31361057e8098eeb0aca1e8c77583ab201a3f9480a82b11366057c4b281f30b362c4c1f98d371bf2185a0afc559136e26cc2968eeb0756403480a835d029a1e7c4e184131faa3e0c4d78fef0222057a7c1c69508260eac8068fe50f7a3c5c6858e7b0fbe08841738b951f06334466a8463172e20aa7f7c3e51fde23f280aceeb202a15962b2844d202e40663d189bea02f0eac2ec8dc71f1a1f8c5c786690691405677585592022404e3d189c8a0231e7c29683ab029a40443d1900d1fca26cc4c489b71386104c7ea823b047a403c28480df0a3d40463d183ab06962e3c2ea8791201a3f944c489b713863f4434a84131fcf0af432a4fd1936e270c34a8fd09ef740347bd851d0f163fd43ef885305ce20f27bdd00d01be04dc4278853108a20f408182e700563f9a0afc24d00c6057c7bd500f95c6208c40e8853026e025c0478da11d1a1ee466a500d8992131c3f14fd58d2a3f52775c35d183528ae1888eea859306a40d58089059228ac2e4500b8bb2399a804c50b0afd3fce1bd8ff30701401e4e589bf0f62176473d50058bb20eac73d878d0f161ee43dd8349158e14cc3f1861505ce19a426dccaf0e6622cc47584db105530961a58c25182526364d483871319121e2518486a00710ac32f50018d263ffe209845a9ffb385c6f487de9ff71f8c3f087bb1c2d3fe63f187e10e5634946f44ff799f20fca7fac5050a1204da7f9c1d1030104fe09f85409fe31be44da4fef820e05d4414838105460a6c7ef81a9035602242dc80169e2305d476d80169bf317744408b5f85ba0b846e183489103031404e8df911020c3a37ac24916bd12ae31d86870baa2d3c209841909561f7c6488fa70e5a1bd43ebc1fb060b0c141f944ab8f721f5c7884475895600f423a4fd18f1a1e4419983351cd21f7c32c86bb1c41372e1d58c131b9639ea761c4450a8e048c7614f839fca3ad47e88839069636f43c98f829fdb0b9c1a44feb909e04da761c34f069609643c68ec30fbd3f0e0328fc28deb32845a78419090f121c37a4fe9820e3dd2627c1e7189d3f9e61587de9fcb0114023834e9fc705c40d54435807210d27eacb4f1fa91226244844091931c7c4644fe18f6235ec70b4fdf83960f9a7eec8231092040a7edc49f0a353f4675a8da11072209c7e88851000204da7ecc4a70cb93ed60618c64818303047da4fd78a3622d40148509108e040a7eac4130cba31ac32c84a70b161e2431e863f159a22d43ef82e710de098a7e9c71f04b219ea6e3c52d1f163e345b484c508821ee43dd8dc7114e165c4624f7b81063dea659ce7b171e1f8c3dc8bb90992)) (q (ReplayFast.packedGroup 6 0x232607f80f704720e741d289af075626b466b898906fa05e41bd81f9137226cc47f87d519f2271c46489b71d6a339c40f823b1f71335e1be8c5d19ad22ae0fc80fd0b36065459a80271155335e480817913763cdc65f4cbb905a016a659c32105b128ce80688811a3632ea440c1f9056e0fca438ca3310e208c422c87a303f234d45258a7f07e634dc15b8cbb01fa03dc07f83571b8e32cc32385970a2a335c76687e10fbe17741708d39172e056c440839b06623c5c3ca86670d8222ca323c6471fb6185a65dc1f91a6e0fcc0ae8b971976166c2cb8ecd19ae1f842ee905699772fec3234a3388b21f541f580010f46257a320c641130921c622c8870915707e467c904090e30eac3d18dc688b321c43ea83eb000222ac3e1845891570fac3ea800110e224fc4dc88ff0b321f0c1188239073a0e944d783931f0a259467c88ab138d10ce01c8432915731747238ee9197d21c62cc87b110e207e469a88ab0722191a455c87103f208c469a823907220e4c45583ab073a16641bd837d06ae27644c5896719f20a8c0bc89e31c8e337a455c3571f9521c62cc82310faa0fac0008947129a31dc1c98a330f4e255c32986d90dd61bce7eb85228c4f269c1598982895736bc7c5898a84631f541f585110462189c3ce84aa808b011477146bf884e12fa255c4ab07560d7c4d646bd84ae3e8a22cc4591395133e38387868957272c00084598b320e444e5893f03f226e44d988ff0f621f842ea8f7488a7050c2a142b387ca32ea118c0010c4e204c81582b3075608c41c88dc684630eac25581f91a6a08c47d3426586ae2792118c5990f6207e41d683af07562d446878f9d1f4a35d46608cf90fb6099411842ed8f4e27f2132c599099d08c60fc86170946134c69b8cc11aea1b441d683af07561bcc35c86bd0d7e114c05f8eb502ba056c07f8139109e214c44e8e2310e222ac20f843f0a361e4c11882650cc219ac34182ed0f4e2ab2229ccc11aea07e41d683af0756339c41b883910a221bc45e813909d2056c5ea845708b2114c711851b0cd61e4c13282309f4f0eac6e3c35713cd190608b892a89570d5c4a042b38c82371c0fc83911a6a292c53f8abd0fae0fcc69b830705fe0ae415987a7156212ac7ea42b38566223c6b34dc78722257a320cfa703f234d432087b10b32191e3f085d5098e35d47ba464183f234d45258a7f1b8e166c2cb858b20b61f7c5b487e107e6335c2ee9057017a05740ad80ff01ee145444083570736279c1988f170f2a08b432086c11b22191a7d3c94711e6257c49e87b10b322d443688c130fbe3e0c5198f810e3e411c3d3895b12ae2b843758fa6899f34dc30b90610dd61b6405f88b5099e056a830c5990f6234dc82e8b1920bf1b643e5505d8dd61f2a82dc7b11496371c2cb8ecca05724fc4e588ff136626e44e481f90f6216645a88f8507221b44519861709a63dd467c89c706421e1c35986ab136e223c4e14f759f0240aa6a0c78d0f1635041a48d231eea1f8a410c0ff01ee053c1a5834f0f1a0ccc3ef82e7104134fe69f8bfaa0b32e5c46546278f46189a829c10d20a5415e8068d38a0ab0a341bb5053822e006a828c30b07e501d60ae80250a45007e00f807488bb1174231868f088540b61708ade9b8f07e469b900d1aea185c6e384d919ad3f567ea87b90c7a1f8432b85dd0d2a40b27eac597198a3f526e3c1f91a6e40346ba90511f02185c7c180fd166a34bc0ae84571b8d41460fc86171f0235d469b900d20563f6e6ba878b1fb63b32816c65b0a32106c57f815c9103222c4468851103e209409c83330c8a1e52159cf8303f20fcc30985d90c2e3e0469b900d198235d46e3847f093e34bc28d80ff0f261e2c3c787df05c2220441384db15fe0acc428881f02b608c412e81389a733b3469c8ade9d9b1ef43dc87bb1ca70e6c44888ba9b8f13a445f88bd118a20dc3dc8d828c4f1e5c313470f84be2712313c9c120a207e44e48d37137226cc47f870f138e37b48178cd7073a0e941d789af06f60a3467c85890c4e1e7c36889c30d222e748164cf9875e0eac0fc8ded0c26185c6608bdf0bb2139467388510272056c0ab802115fd335e1f9830b19f11c3e4e0905103f21d44387896501fa30062cd8b3502ba0094820470f938241444e481f90002335c4db86b30e1e0e741d583a5075e0eb44d689af10520dec1be817911921e7c4e18c01137e159c0a485d91f1a3e4c30a843b11fa134c033847698032e1c4db89b912023b344e28b4f0a32106c0ab815d02462bfc1aa80b31ca523264808b8714fa1acc30986170bb2134c4df88c9197e3b34384878105e61d3a464c6f918011c3e4db86b30ea227244e089b9136623fc3e183f30f3e270c25589c51b8e26fc38788c917f912ae69b8ca109560ae430a87e30d76121a387c4451d9a19f45c189ad04b21c3a66bc9c1139226e44d988ff20a61e7c4e184130d2a19645e8863f0c7a03fc07b8cd6a0a727244478fb8a0a30004827c7a3127d3e9e7d38958a09b171c825c7090fa5412670b875c9a8720ac66288c31a85411e3728e16a08b0b9433650438e3e1e02820c5230c2e057405f8d2f08ae13a402d8833118540fe40d882ca07b38f40ad503b872625ea81cc9bb064e2c0281bc053051540d62848794a0671c0415182d09e0716e478150318832148a817c59709b2) (q (ReplayFast.packedGroup 6 0x1c8c3958a471da603dc07f8903136623fc78f8c6d137e28ec12c826f135a0d3c1a4833316cd28ee47f89b30cfe2c3c52e89b71386104c36f8bd70caa18fc056490384ca24bc5b587b10fbe0d5c38f87a712061a0c3488aab1cba2b0c5ee8bfd152d240e3d88d0f182635ec3ef87230e56291c76980ff01ee32444818fe51e4228ec7d185910bc21f2c41c87551b7a0fcc0a7834a9e433f9439586df1dce31dc2c88fa29207274c48189e10dbe31dc2c885191b221952769cd171a2a35ba523c1f520a124be13286a516d640ec79086a513920d5c3d887cb1af61a94769830b06063b8c3d887cb0b2235ec4f28a7b125e291c7d187de9dc71ec46484ed38b221a9453d892f148e1ec43ef87230e56231419c83f296870f9449885b50b822a8c09d89150546020c1c082cf03a22d0a255c3e512623ba41bd882905360a8c48a89751f3e04ea132c3a504ca3f2c1ab89ae84cb09941d5839d09561a2c34886971dc626b44e289c3136e09bc769869b06aa10ec4df812318513b8e1ab87a7158512ae5b5839107260eac1ce87b10faa1a941f58811000e12ac4b28989135a0f9462e8ee9197e170404483ed07de3b8c13a824d11fa3ac407683549dc731747748cbf011217044808ee3138a09bc1aa812302ae03d46ef8a2b12e93b8e2e0872719fa1d943af85d109a61b4431a8ee317c912ae1c8839307560e7400387d507d60d5c4c58967120a092c1f28ee906f620a414d82a30956243c4ba902999be3e7e0418a3284cb0eac352826513912dae8308b6b1f3e3f8e1b288429f3f001c1c987b10fbe0e4438f836512ca262410783e51f22377c2c485b50b821f2c65f86d11f3d2dae5b5838712852dae830893f0d4a41a45b586910f4e255a5b5c393127624fc4a68947000e1ec464887df072235ec4ac871f0e5624f483183e5128234f43d389570dbe31dc2c485912056104c4a586a716d619e413689751fc640a2834cb2d12b9419e1c38a02a0c30eac830906586ba418e1ab893ea0c33dec4a0505d8f721eec69f505b8fbe1f8439588ca9a7f1e2c69f4bc98b822f225ddc3e517753bbe1f28eee9f3b0e741d283ab1402278c1f28ee918ba414c4148b7d003600240418f9c977716242da85c115461f2c00d86d104aa020c5dd800ea0af00244ba503b8f4e27227cec9751471380e2d1905c8d4b1e64352480b8e221bfc65f46a58f2e3294352903b000e202c7ce835f0f3a24044d689c50726259460c897520ae154c7018f851d0a418431b863309e2416a830c90112ea17d42f680b1197e13f42e08638a0b716d465f505787561ac45ee89be9f3b1a941af866120761ac4003880b0faa1e744d6839312ca380c7c283210f5e415c7ce84f70f0e1e1438686fb0e9e32fc17c8ee8a0af0c843308511137e112c71389b709ee11bc32887870e1a39fa7cec9ad075619842248f9c8d4b1e744e3879d13861e744e5903b0f3a0d7c352504788261a4c736865501ee03fc6c84bdd8a0a04bc1a78bdd0a6d40ee3ce836b86d624fa815c6551b3618fc566901d918a3f5e43682629f471c8c70b88c5025621b47d1834a8d4b26b41d58fd7138a1a944dc88ff13661b7c3d887df18261c7c391872b1af61f2c2c888c5114e0ce480e830b0eae1d6463689bf08863ffc5fe89b6a03b0eac1f9433983c60ce27edc41317ae118c32a8e6d00aa18fc07b80ac9faf1ec46ec89ac9763005c0078bb09fab16fc38987d29f771c4c66f4fad8b6632fa7d2c05d01b53e8e1a7833304c53e7629f85d118253e2610989da9eeb0de40d44f3797fa2982320c985021a1902777c1ab036205d4041801a9dcf100420386549dc70a6c4ba4ecd853639ae4ba81ac9bbf0f940d881ab010605d447e4d3982ea2a8c0d54cf99dd2357a5b2c8dd0bc92cbe03e89da954716d42e08f10953f04346d74a39801e28ce2e081b0919339ac29048ab860e377a0ffc79f1395024604881fe91031b446504821848a24aa357c79d16c919463598b2e8afb141452a4459816620f20b6c57d0a1205b218cc24b048a094446940078632001c4e083911f590c6600389c11f5a001c18c838713f50c6600387d507d627044cf8459000219443d887df0e3e304c2e887c310260e4c81d824b07ca35f43d38a9f0d5e0fcc17e882118ee162472583191292020c51481b105b20b3c0b883791dce08746ac805f10e312d401f48218da21b7c5808bc11dde2a8a357c0070faa0fac4e0899f000225541c9865120760f946be835713be1e9c54f87b10fbe304c51b8a6d03b6078c0fa88210d5e16240d8831901062522357cd1518ee2f8437586bb192d19461d5864786ae277a22cc00720390ce60fa8838826304c478b431982ea38cc07942318aae1abc23c40078faa0fac000823108b221c449f88ff136626e400381f9110228cc07e80f701fe191c05685970a2a08941138ecd0f29001e43887d507d6000449f81f91372240447f8459139608c411c839d074a0eac1d683af135e26b41be837b02c622ac4b28b8719ae2624003815702ba014c011879f138608ec51c8fbb0a3e26dc57f86510ca602cc5ce80b1138e0c6417786b30515001e43887d507d608c411c845913960e741d289af075626b4000893f11fe26e41be81631156259466b898903f234dc4d980f701fe23242cb85150f3e270c11d8d91103e001c19c8f890f29) (ReplayFast.packedGroup 6 0x377c3cf897503b6270c16d8b7d135a14841cd4acf91fe26cc52383070bc20fcc0f1879f13861a44455872b104e207c11d863f0cad289e137835489230eac1ce818d03de35044b289ad105212444c483e5099b3f0466b4491977635040f7839d075626b43cf89c30d220df447f89b913660eb41d78095029a0c1c2f088ab0ece1c7c39389c504de0d540918149099a19fc4db8cb709c608ec24844a9926205d4414838105e20a8c4ba83e7035a34e40ec80891ce204ea0c6c1ef1a8202540f580fd177637b469a815d02ae346c2548a4707e640345678fa3031a345c3f087e30f161ee43dd87551a46147c40d8025105a1e7c02d8f051385063607e8d1b144e40340c68cc1008912a61d7839d012a2eec0f580fd02ba014c69a8ded000e181c6a08511029a061c08e81ef12020fb41c7837b06fa3e8c4c4829b05460a7c0b184a90166015c05889b702f605f447e8cbf049a109c043803e895326e468d8bed095135063d181ee9a1b27b43de8d0c98f7058c82a4c258362020c4874521911a20f40dd85210256071255bc09519d6346c04a8a47201a001c30381ef0f862ada266c15702b239b478281f50999289e07e812d031a2f822a3c5510a8d28467f2812f17ea23241a783331b7a1cac7eb48c99b862fd2370c551089114c64ba8da283df1d4448b41df8dbe2b442d19046836b012c23840958ea2350404a8917000e07bc7ce87a3135e1ef478b8b8b0fc21f7c78f82590246174438f8c7b144d02563528751122e404c5088751122e35040038607012a07bc29881b50ea2001c04a87d5122e30947ce820f07d61e8c0ef41b59fca0c1c1f985e1036a1cac3af45e18dc6372a298c751122e02543d18964836b06d46c8876683df1d4448b8c251835077e4b289890b863fbc0888dde836b06d4688878d069506ee0de81bb171e0d2a0c6c5930b4a3c8204acbbb184a1d446a08f9d012a0fcc0f781de812b0e3c3a88917060614c450880951b96063407c81010f4626b44d98521171e1f843f183490f121d5432b8221015914860e0852106961b8420c87910ca906363a889171b96284429883f1060623242d2818d0f4626b44d98521171e1f8c0e283490e3e1c9c3aa813504b2271478285e1137d23263a8891714220c0c46487a3135a26cc2908bfb0fc13ed64e285e18cfe26da290d00d0bc207041a5834f0f1a0ccc3ef8c910e4640720efcbbb184a001c30387511a82245c1f9818f0322077c5088be11f6a1cac2904fb59b962f8480688c918361e8c7f289b310563fec46e8d1c8a4340343f187df0ebe1d943c587b90f76128c29085e508022c5a5ddc751177515fe283857e9193106437088c894231e8c7d145318ea2245c181830b000e306c3d18fa313663f943cf89c30a621f843f18ffb0f121d5450845319fca26cc3038fb50a621eec3ac87de8a631744303900d1fca20ac46e8531138a26cc7da85df137e21042aa8ec3200226da7dad00d1056237479085e50b4a10645ed45318e4e14c46484fa38d223ee2612c75118493e7e3d18fb69f3b1d448278916906b1a9c41a419b891a066a66bc7a319ad3e4634a8b48803f010c00f46438d4e190a7c7c4ad095e1f4a6a1cd771a853c868068ffc833702840cd4eef8f62417226dc4c909b53b866938f8e9b23130c7da44878986121a00fc0b5003d101e2038d909dbb0f9477046bd80121af2321c5590c8533360248ccc9d1301b47de4e5d82263e426fdc70b1d1137ce3818edc886b12dc21a4dcb8f463ee26c7c63f082619543ad84629a830eac48b8c251835324e0b1837c984b245c1ae904e97db14144dc88ff13662f8469185930f3e2c6467989c2809b01340a280b0895320f446c90071a3a1f745f68e170b4a34bc0ca84a90ecd2fb628385930afd2eee48b86a520252ade82e87e11a2e416a48bc26512062ae453f8a4b1266272c7d38a4706ae279c5678ab701fe245c0978bf5158a1e346de85e30fbe1cac41c49179266292c53f89cb1f4e2b3c55b80ff148e001c30389170256053c1f98ded060e20e45b3883d111236f446c839b06920dbc3de822d1b961e54521c5070bc9245e4998a4b14fe1a9455e8a4714862b3c55b80ff069e0d2c12c83331b7a245c436830304c52dae6de834a959f291c003860703d603f44f18ded025e04ac41e88d91a3a1f847fd85a517f52ade52380070c0e2adc0f18d8e956f350482d4a438e4e1a2c6488acf0f1a1e2c12f825d06962d9c09580ff1849245e3528abd07e6078c55a8a4714fe292c49980071536245c3f087e31ff637cc3c5871f1a46110c33f8b0f02aa298472e84d708c1245e54d8ab514fe292c3038b3d14c21a5c52187df0ebe245c3b24a438d2e2ad4499871f0e562c3c42088cb1562055464949e383d603f40ab490384ca272c132836512bd14c63f18dfb0f1a1eec1a585310bc9099613289c70d4a099455b8a4314ee1ec4003860712060d944ad83931302304c3ef85d107220e1c4d28a010f4e092c1f28bbb1c962ab48298eef1c06076c1ab83f313c60bf451d86d10f9616445618d9d0d721c5425e8eb1059e006c14d905695871ec43e5872d0d0e18ec32a892f0a322fb251dc2d117820a6c151849b12e924be70187cb0caa164428c88c51a2e3462481c265000e0e4c4c08f9d07222692132c7b116d609941c8892f1a1e304c3ef8d7b0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0470688ef177604bc6e14a3b87ca24d43208d5f0b6a05e46c248e79dd20dfc24d82cd1d9910ae15889170eae063c0038a3b0b6a17045518d39063210ac0d08cb28857001c2158265000e2a8c15883190f62343c2c48d750b8216d41f2840b11ce0c8470182d116020a8c24d835706fa264c66f8d1903b2075473d87df0a921c7c70680911e56233269cc3e51abe3a8449582a301060b5a215c117010610ac61a4a3b8562245c3ab818f1b3a28ec0bc817102ea30d418c8e4706420b4458082a30936264a51dc7b107ca0ac4132800714522d7460987df0ba21c7c59783191c520c8407a81ab1c9628ea597c011021a3ac45978d389c53239c1908091119a1a546f1c4131e0a1f242914d9d87ca24d43208d8502e205d461a892a9b0b06bc59781aa9a7b3ac40448f108a630a6c2988992986b002404182551f411d5e00380950eae0e3c07e8fb71f52271c4c488050e161d547ea85890b6632fc5fd82a306f630d43674757800e02543ab884307060ac468147579a7a001c3038095138e259448089b913661d5c40285c3056221ec77e87091ce232fc1ce81791c960e042e882f10fc20ab44ba8eef01ea3de269ec18f0a2209943d687aa9a071d5c4e34b7b85e239aa0c7c0070faa14441f5879f122e1e9c4218f851f52296c127818f12c910ae10381a8831f0f9448087070d5231c4215842511fa3c440ba8aa31dd240e40c7498d931a0e445bd4a5b9f0a1aac383824f06420b646388433896e10ca508c00112071e9c49f4821a0861f72254c4250951000600086f39a062542084c3931525024627b86b30f010006000895706ca270a000d065012a00043ea809102121bcc71487a30eaf20144b2875713111bce1f582b11c5220143d189650706170c43d8efd0e1239c465f8179031f3a4472541098122042404a8001071e3e7c71488050f4626243aa8fd50b1216cc65f818f136e13dc508418f84ca1a54209818f05fa146c2918de30a2d19464e28445137d024652d810920ca34f4000900f012240121acc2b11fed0246132890301221a1c1c88fe306ca25944c48359138a16d42e08e85197d02461c383910f62240c303900d18261f7c70185d10ca2361441085630d6601bc7f18edf081a2e541b289b312ca26241ac89c5012216d42e08ec31d0a3832328c2650f62380c1c8863b0e5a1bcc6ce85630d6601bc3288edf087610343378b4f04b208e41458365064226226cec365136d1bce2098bd91f9221843e48d750de5296e08490651ef634f2410c971136e27c44ca8a5b041e044c1f28d391d0a23340418821036136163d887df1c06304c2098b9510c236146ba87c91dcd36163ef809501223cfa430c5911b09024680680950bbe178c4128d9d1166218404883f29a7b00044a0893f0f46257c132839312761ec404a895b0c0e24fc1c383911d96304c3ef8943127a174438f83211a7a252c27b86b30f021b4437d87cb1eaa16247254d3d927e092c4ad83210f62380c3ef8c13129a251c34a8413172a3cac69e87cb17b2164479fcc25012e22ca69ec93f12760f9469e894711e61b443e482d91fba409a795c4130d2a177c5ed87c917b2195479f902a9d970e4449e824b1c8d063e1f9818f0322148a714c7a3138d04260848def02120e943d189af02121e8c04a839d000238a4738c9c712ca20142e1887b1dd2396677e8f949c5302541ce8001071e0dec4e38989054620147ea8fad0eab33244c44109800204241d5875513ce34667e583ab073a0e4c4b383910b6a17044c58c5d19bd1d561ae800102120e741d2894312be0e4c49d83910b821d5449e40018faa0fac000800712a10426084893f06b33e14158884313960e4c1ac4c259a1e231468c8f7c86b326244b2820f07ca39746ef410987560d641c8839320ca25047e5810913150d661d5895f06b2279a084c967041e044c08483e5184937b61a4834b04be09745b34de3847240ca5acc6b316b1370e334834e990717646f14797873a0eac80a8fca84cb1e5c4e487a304c91e5e3cb826496871b2c1c04a9186622fd2352c54909572c342c344a98e0a197a132c6a504ca001c54887a9139109963528abd20ce1a946e189c9157a0e4429089a704962af43ea83eb04ca0e4c19089830c4e0f9425584a91686245451480831905370e35283571391368e0448e6a9b2301f47ba8b7e89532a8c25444eb906e22f42754d4184b20d3a5ddc12f17751e6e7748cf91bf62f02024c70d0f0d010e024804308c11a963cd86a499af1ef47958b8a97db10d42954bbb9c522fd2567c50b0a692ade2b8850b0a651a963ce86a51379232609788c91fa60d3a521c3e51aa928463598e58807b00f420448218b6a170400747578e1621ea3aacc5d1dd23d52290c7a9152112463d4895084a31a3c3438a5883df0944410418d8092011c3374095892206346a08095136626e447f89af0f7a001c6488607138a0edc3ef87e1148e0e1438f8ab703de078c0a7833910562e2c71188dd135a09bc58789c31462141452141ef812a07bc6a0818d092226bc1c28ab701fe1ef43ef871f1922271447f89b307e60c1c3aa87590eae1e7c4e18fdb136e3b2c4d68a111e2e26fc12c867e892306346a083a5135d06366a081ef0f8602541b7818d1776001c2488ab7201a291c07a80f701fe24044d988ff12ca170c5678fa31312) (ReplayFast.packedGroup 6 0x24d453e8079010a00bc0588d5f0e7a0a9c60c86cf06f62ad436882f517b20a2c3598a6084e324d41a9837b054a0aa467c85c112ea09c40d843539cf20f9a138c37b054a0aa45a3807f19f109160ba81710eae063c13280070a221ec41c8824501ea045c5db81971476234c27b801314fa1acc1ab898b075639ec3ef85d10e3e18c40488e9516d909160c783911342264413287b11a1e05d40b88179000e181c0a6827106a632ac2e084f10362076c12288d3001225d4215839d14ea0f4c17c8c130fbe262c58685d118320f2c4d1442b8012076c132800709e2063c1c889a113221ec468787570c0e053453e8c1906ae0dec4d1898b161a0bcc1d58e7b0fbe17441e5cac30da21f2425f8783081a18b45ed842a848b1d5c0038013048a25d21a9c271031e0e444d089910f6205d40b88265000e02541a988d307960e741bc87df0e3e1ddc0d885890f961b44367477784ca1ec40b88271072205d404a80071322063c4d0835311a60f2c1ce87df0e3e304c1bc80091a1e181c0ed897507a6262c60c86cf13461b44561442b8a8626721e5c009000e0dec1538975016213f453e832286a71ae43d88e031a1e004c154837b073a1f7c38f86cf0da231dc2c48591036223144ba88e305b639e47a9873284e30e440ba817102f21d5c0d0819904e201fc04288d3168e0916152837b05ea091411b42718f62063c1c889a11c062644003809519561ae4138800900f200e401780b105b61cf415386cf06f61b441ce83d318ee1f7c4c5859111ce3ccc45942718d7209943d88e03132223ec68780070c0e1f541f588d3011a0aa405980a306f60f9c1ce8c130fbe174438f8aef0d9e1ddc3688271134618ec3438e9b18da24ba0d1c757000e181c0d18a7f149624cc49a842b0f2e03d43208eef07960d4c1ce87e11a2e22642e081ad03b625d40ae82db20b1226649a8d5f070216d45bd47979f1206a2215c1cf034626a449a818f156224cc5258a7f04ca245c3ab80070f2e10ac006801d022e01e46e3837d0702276c1d582f1184206ac05882ad0b1206cc35c8899162e0fcc0a7834b069e36f419c878d05ce1f7a58bc2fd05720adc0488f9114c1226600386071dde2f8428e85231cf634742838419162d10ae3ab81cf034624d44998a4b14fe001c3038095085603d432081a71dde226424e807f06fa0e743f08d171a2a0e0417880b107aa279c6128c979a8a232a612c7df0e620b9c397834f025e309244cc3cb19f23efc44c442b88561d5a3cbcb43097a1c6a215c3eb0faa10ac00341a3839e1d5c0c781a30da231dc2c48b430e3612f40d68797022e06ba3cbc00704260e443ab8797021a234c00989da83471ec40e7818f0722268470189911a1e245c3ab80070c0e1f541f581a3001a045c1ab837d0702262c1ce82f11cf63f7c15683e7035606a435c81b30b1200e401788e71f9e21845ed8c9691cf13dc35988e71b89068e1c881cf04ca245c3d88757031e001c0d1879701ea043451d88d300260f2c1a9839d0fbe1c7c0488a75035a16d42e08caa8f2f06bc0d485b50b82084c65583cb13b6004446941a38722073c13289170f621d5c0c7800707d61e5c07a810d0346069c469801307960df41ce8c130fbe174438f889909e212dc3188a3b01221acc5b68a7d07aa262a5b6c551133a239c0298c0a947726847e789950a461a543e48f0491cf1544239899d08762eea44cc58700311e5e3ea842b86ae0df41c082f11fbe0f9c0d580a10b8202321a9c3cb00263ba41bf8019054a170473541cf922e1d5c00380950faa0fac158842b130a25cc47b87b1039e1bec3868ca90f2e05fc0be83530012095418a889901ea00dc167829b016202cc27e832303b6239c60987df07e6264e68b902c91cf0eac466c35712cd226637d870d19521e5c0be814d07d614443ea875702fe0d4c004831504aa161436887b112da063c4be897304ca001c303835712ce2c341d58e7b0fbe2264167829b016213f402f8323147a076c2188ac30d6625fc5ee8b8312f1226637d870d195205f400483150da20b34017862906f60bd460c828b12fe1acc5ec897086a723b414f8249190e3e2c1a982368f2f1bec3868ca90da231dc2c4837d073a14c66768c12839f10ac4c289170eae1f541f5824b06420b64168829b054614c431481cf002205ec0bf80b1010232a2314c00900f6021c058817d195114c6190875704960b4414d82d904ca1ec40c7897d1c06001c1f586290a6200443cb84f1010202c444c80f506fa0e743ef871f01221e044b886831bc52266620837c8f2f1f5404580a106fa0d5c1f346298642092c16882a305360b643d8896d12e6002403d808706fa02c46548357073a17c40ea896718261f7c2c3871f0c520244351897108923cac2a48978839f23b400982490dea0c547c581cf03a23e4a298cb6d11d910ae1588265122e1d5c0c7800707ca10ac36886fb0e1a28ec3d88c770b1222640bc817102ea003c7a7849b062a0c643cb82cf053614c44c9897501ea13f406d806d1e0e23323cbc17507ca05e4007849b02e20b3403e89f519be1e5c73d87df06f6174465948998da231dc2c487b11a1e0f941588757000e02545148b2f11ce22641ce8c130fbe34640d681af03b603d41f9815d1a2e0b8405e8ade9a330b341c04cb389361c7c1ce840b029a02c40a382f50a92)) (q (ReplayFast.packedGroup 6 0x14c61c8839304e110ae1c88393073a001c1bd853112722aa44d58987190e0a8c14d8ee91052236c7498975085514c61ce83930a62233432388291dd20dec1c883930e7a321c151829b06ae179e48289750f2d14c61ce837b06fa0e441c983ef07da001c0a6833f074e0ea4586853112da23dc4b1897b05460a6c3bb89790a0a04bc434801101ba05ec05880b3107a23645c985e710c22264012815a90d30e4c298839d07da05341be833f161a0e444b1897b06f60a8c14d877712f204bc2828c8711ee25b41d483a702c60fbc00388ed0012007412a8629172603ac44c815702b602cc07a805300ae02c401f897102fa109c6544777860a17cc5b987f313061ffc38f874b1302151c4b886970ebe1d5e36f86268a6305341ce837d067e2c341bd83910f860fac774882902e21d5c0cb81990a8204bc3bb8c8705460a6c434839d06fa1d5c0a68007067e1f0c1c88b0d0a8204bc3bb87a706f60a6c1518c870a0a20a477483a9074e058c1c983ef07da14c44ba8b9300120104488849b125203ac0ab815b01fe226405f83191c8e006c3488e1c8eef1f0c1c8837d161a15040b8837b16f2084c5c985d11d32004c15280b08a830df40cc819702e220a4774837b07d61ddc64382a305361504434c9251292356410e8ad704aa03444388b008a8325d4004805111e217cc5b9862d0a811dde5bc899d0be61fcc1798c21002625d23abc39d06fa05c44148ee907520e9c1bd839307de1f0c288875710d2321c14d88cb124a35f44a480b101061dda465c39d06f60fbc1d383a90eae21a414d82a3025e1414296837d02e23ba40b18007172603ac48f853702ae100c07a80ff113202cc0588bc90935226641e88271072236440f8dbd0bce0d4c3da879490d304bc1be816306f60e4447d899117261744075815701ea03fc74c821f054a2d1c40f80b3104d1d5e1be817110523ba40a6833f161a058c1bd839107261f0c28880eb10d2321c151829b0eae24946be89490162095402f8f5c8eaf2a142e080890eae06c42f9811708161522434cd3516f226444ce85f30fe60bcc3668c211956004c10f85c1016202cc2798827107218c440f8e230aa2057402a89948f2f277c6d79029121d1dde0d8825518aa3d740698b008eaf23c4706811714651cf61ab898a8c4f1e9c4be457f8f4e2972298c39d04e110ae2e0808919610f8e3668dcc8797001c1d48c9d025e179c61488d5080623121a9c22d06990cee3ce8abe860b1ff45b942998f6a16442bf427184e21e7431342718f3a09c44d38983063e20a419d83e51dd20dec48a8b010546017c51e84b5027509c63ce8931134e3db44c14267930e25ec4c0897f18b625e2122c9ab133e26944ce8c211c81073e4b281a39bbe26220c7c24b0642063c58088cc831f092c168835706fa0a6c4b389051ed505be68787b114fd02462038658800f1d5c3d1800707260e3c0c78ab114fe03f468d81eb02ba34d43ab80951f4e0fcc5cb80910f161ee43dd851f1a46206c209841b197502463ef89930fc1001e3ab81a3000e25a41c387a31309001e3ab87a303461d5c4c6824b0346024450287bd074a1f7c38f87e1126a263448b8757000e181c1f5832104e2073c0d1898d122e391c048832107d6001c3038757140a0e943de87e10fbe1c7c0b78c8f1abe05cc2da816304ce0674167828d06ee0cc46e3416f864224d41228dc11cae24ac03e816f0161073e0d18091140a1ef41d287df0e3e1f8449a898d122e1d5c003860707d60c840e7827192ea091650287bd0faa371c1ab83311e2e2e2c6cc83e317ea096409382fb051a32d41bb41cf8346263448b87570496391c1908091140a1ef41d287e10fbe24cc0038607039e323c6af85b5035603d468b835713ce3c5c1738c96839f19040d48dc701062e2c58a892a8123068c4c689170eae063c003838713fa305c048824b0642073c0098c8f13de09c40cc824484e3092c7238321191e00640b9826701ea067416c82cf0da20a64782890913e213f462342678026092c0d8807d01620a64124c267046d073e0d1898d04ca245c3ab824b1c8e0c8404881630f62063c1c389fd1c0627b460b89071a1e0ac400386071a960d5c7e589cf18261f7c07581cf1cae0b6416d86d10df631dc4f78ca70b2206c40bb81db16522b0c00e902b080e144c32b8795044a02b20e7c08300fa2ca4008817702de02c465386fb1ab502460d18387131a245c3ab8007012209241908e47191e27bc0e742459e1e25d20e7c01906ae3f2c2984091870e1ec40d1898d122e1d5c0c780070faa14441f58d4b04960c8472383571f96273c1f18c130fbe174438f81cf16520044079812306960d3c3c98259012206ac2c3897510d2329a048c3210b1227bc56986fb0121073e1908a291df61bec4f741a38eae1e8c0e78ff9039e099448b8757031e001c3038095034605e40b88175048a29fc5258933156224d44d48a7d04e203d40cb819d1dde0d5c4f383ab1cf6345c1a980b105b6232c0fa830486a734543038a4b14fe3bbc49980b309fa036c465806d184a29843778f0684e307bc49a8265122e001c3ea83eb1b8e0d5c1d58271125600bc1a981db12ea0fcc60c82b9056e328455a4353926a29f40d885c11abe0d4c058873d054e30643678ab50da218ec3438bd90caa29842068067007d0d4e27e8322805f) (ReplayFast.packedGroup 6 0x388c40e815d004a147a298c9c90f3e270c2e187f70fda1c7c3f785d11202144429889c70d222e4c4388123014622ac51389890a7a1d2a298c5c30fee1fb474089010e7632fc384853091271fdc47348779c263b823e3c6cd05e61d2a3e2c5070a391dd65df83548ec700c44e5879d1579191e2fc8c2289e700c46524295813a21dc41e88d9104e20c40ae8cf5079617ac14a8df50006016a1e5c83d11b233d40ae8d1b0bd618546fa8aff004a147c3c5878f1a610b1e8268cbe84af248c0fc8d34833730c45b98061a0322a6a018c00700c227341c380610062095c1ce819b06be27043e183eb102e191a024c4f5064e01220cdc0611202095c3e1839d135e0e4c7c28a2d06fa259462e89bb07ca05e40ba8cbf064e23f427a870d03362c0201dc1b71a8d00c612b8061073a24043e183931baa3e14516896516fa26ec62e83e500fa20a47748975197e23f42e084f31bbe00ec01884bf058e036a182c9c91d020c143f787ed137e174439f873b138a32fc1e589650ce303f458143cb93920c144df89010e7a170410983ca8ac306fc0e18b92879715842be89b684af01843e1839d07d619c43d683ef072637547c2896507ca20a447e8257138238ac2e887ef102e3e143f787f30ed61dd477d425780c20e743388dd5072625944d687c31f0a0f9441488fd1126271c30383a9074e26e41f783ed04ae1e2c3d987b50f8a1f1c28d8763137e04bc5c983cb0ba2127c7a347638be6326c3b142579baa0e4c4b287c31f0a0f9441488fd1126271c303801d136623fc4dc800704ae26fc282812f172630a40ab815b0ba203dc46687f31132229c38f80bf00ae1d94345844084af37541c989650f863e141f2882911fa224c4e38083120217cc3f9871f0ec61b4436f89c304ae0b5c16c82a3053625d43a5831f0106095c16b829b016205c461e803b03511d8e3af87630d161a4434b84d3138a270c4db84451ca1224e3ff8b7311d919c6030839d112627244d683a707520fbc47f89b31382166433887b30f6a23ec4e38caf0c2d23ee4d988ff137224043fd87ef0fda174439d8743193a26fc2fc85ff197e02c424e8c748ce327042cc8671138e1f2c36f8ebc8ce31fec323c6470fdd1156338866d08aa10fa476c9bf11cf18a43f748cd9c46232e6de83530f29231e53e8af2912701841ce89c9135a0c143fe8ea7137e18a62e88c9c8a6313c43ff87ed0e861fbc2fb8b730e7a29f44ba8a5100fe2d2c21b86b10ad113760098b28827325d42e08aee80c3018409c8007070e281a09cc3870c520cfc29887ad00c21f0c1ce800707d6241c4f9813913f607e42cc8c170c2e38b42e881c30fde1fcc40b871f0e7e1e9c4ff89fd0c7619b412c82e506aa2ed409180bf02b504e6314839d18fa01843e184dd02720b6c17482df0726305c4c689690b9a0bb450045cd8ffe1cf43f68e8100fa0c9c39d8af10e1a329a26ec061073a06fc0e18b9313f22dcc2f987ff0fe6280438f85cc827301844f989070c520e740038c7d067e2ed41e080b303ea224c44f88510e7a28041858c17027227e446387f30e3e1d943af84dd017e138c3e486df02ba2f6c07f841e918f17442fb8b930162048c135835490e31fbc2e885f7172602c40918dd2827314b42f987f30e3e1d943af80bf0f92056c66081388e7b1ffc3f787ed0bee2e22314c3870c5214c43d680610f860e741f589cf13f607e42cc86171c5a17441c98c1710d21cf440b87ee90d3134c3d68511029a159c4fc8505025e2f6c565815b081a113c21d805308e227c239ec969131a17441d489ed120e0e74003852d0fde1fcc3b587750e3e1cfc3a1873b0f4e27fc57889fd011218ec653866d0ade0d1c12e85eb17aa388c46a4629870e1cf4030839d139e27e464e85d110d2326c3144869993a174456c473d873a2dcc2f987ff0fe61c7c1c3862980c228042e6c3ed182e0bb63af86df05d914c60309066886f29f4623406180c20e7421b84c794da07e46934437800e2a0c26284c71be229a4241848108f6026c04c80930992130c2f98b730fe61ffc53b8437132e14c41c989728a632464774882906fa0dec0b882f30d9a02c44ba8c8700fa365451c88c6886f0c1c37387628857161458f418f854a0aa400c8975016217047b74061885616641c8839307de0e74003837d06f6063c49c89ab130e321c151829b1dd220a40b888db1d2602c408b808304aa1e5c55d8bdf00c2298a0c7c39d0856181c1c8839307de1f0c1f5873d12c610dc4b3879d1c56174464f87ef102e1dac0c7443787520e9c1ce837b07260e4439e8963053610ac30385110f86173447b837d0b320fbc1f58629001600440bd817f148a1e9c058849d010202cc41588c30a621eb471586170ba2134c3f987ef102e1d443b584e9097e113421b4629873a0dec1c9839112c60a6c1518c8706fa181c1f787c307d623b412a86290a621eb471585d10fe61fbc40b876b0eea0b62030c06120451e5e3868c348e7b0e7439e842b0c0e0e441f783eb0a621eb471587778ba20dec14d82a306fa05c44148ee90f861fcc3f788170ed61dd418c8b011782126c0584531873a14c239ec3910e7a0e741be817102c60dec215839107de0e9c1d4879710d230843bb4869932223ec2cc8013043e02c4059883900eb388c075807510391e5e1bd82f30eef1fcc323c5d11c59))) (q (q (ReplayFast.packedGroup 6 0x170419186350bee02c2449c175154620a478883d91b4521de2cc81f917bd21c61818afe909b093474a430580be093401f413982720c123f2c56d10991dd655a87a313891dce6e586af9ace272a10ec6af0ee504e64808a6f042613f41ec83db0ffe1ac44638ae50d921fa409c821d197d1dce65289c88ec702c45378ad48ec3150c6fb85488eab13ec5d246fd8a8e298235fc6bf0a911b862a48ecf08911a9635286bf8dc2150a1d0c3a102b91a9600f879315d6152234dc7bf0f8234fa279c5972061072e5ba85f309e6072c79d82f907c113ce5ba85f31ada2ba479d86350eda13ca2b0c5f90d4914c62e185ef1d023cec1ee871f12ea334c3b044f3895e1402266c6fd19861be4556445983960f821e0c5510a850e8602b80551bd90dd60ba8aa3165d0dc67118d0684eb298434d8ab0843b16d4577403196e617cc49a87eb05f21cec1f0897503a200c47528d5e838f2a8c0d640318b82355a00fc01f000e00c46028ac080ef1fd4664402f945a39cc1358b871dd200bc1f187f30fda1fdc300402f86f60a8c1be8171144e39cc63e874b04ea09e405887ed0f9a2c0200fc4f300ee25941c7898901fa3ebc4d7801f0a0a14b4017839d029a0dec1be82a3053605244f18cdd17c204bc4e08589135a1fdc3aa8a270e961fb203bc4f3136623fc4dc801f0a0a00bc1f783ed00620e7465289c90ac2071c4e083c1135e0dd41b883a10f2a1e7c4e1863b0c7a27145aa89c7205e3e8c10e84e500ed0f061ce8031005e32940e384f3003e14b40a6837b06fa20a4774814902e218041e089ad1ce63e4c64f84cd07c50f061ce8031005e32940e38ee9003e14b41be81710c020dec27989c1139215844d988ff07de0fb41d38c9d0ba61e7c0cd87f31386271c38f86910eca3f1c3af41c789e6007c017839d029a14c444989ac80ef21dc41c402789ca185a00fc4f3073a00bc4df8b7513820fbc00f81c71f5e25944d7838f01fa166c1be81630782271c4f1803b02ba065459a8cc1205e009c05a807687830dec3fa875518a2066a0e3c4f3003e26b41ce8031005e26fc65289c916ea27044d988ff137224041f783ed07d60f041b7837507420e8c1c1879f13861afc4e38fa3205e087427281c70ade3d7c58c871f19e108763b286150e3e322a0e3c9c1205e0dbc4d988ff1372053441c84590ec603d471180d5197e1ae458c8507146103562e38713011206c416a81af038e035410e4763937223fc41c89b319ea35bc68286b9047232fc3898be488b326e447f8839136611643b180f50ede1ae43668c8b1dc11dbe65f8bbf01122ef41aa476382ae33d46b781230d721dd235fc7f5171a1c2c19387ed014631ba1e0c4f3005e0e741f683ef000e26fc5ba89c10062329400f89ad135e1e7c4e18ee910520dec0c389c9136623fc4dc819b08b2271c348902f0d7e0f040e18d631a92184c07f85190b16101c32a85e10da6394a35fc901073a0ba476487650ebe262426984df0da2321c62e89f5136e23f435f8cbe87830fbc5da83c109ca2e7444b86170da6335222cc5890b8e184c6bf8cbe803f13cc1ce802f000e26fc5ba89c111fe26e41f783a70752007c4b280fd0b361d8a00fc02f073a13cc1cf89af06fa0dec14683a9074e26fc5ba89c1136623fc4dc890107de0fb401881871dd205c465289c90f3e270c0cd89c70d22007c4c4839b0536223422c80b0803f001c37188ab173a1c7c41c882b0fe623742e8801f0c263b8428c8b9483371fd43f787ed0ba21b343098cbf0b12412a00fd02f02ba33d40cd801f1ade008c36b82c089e71e8c017419b82ba33d457f85eb1be900be017803113960fbc1ce83eb09e6066c6e3852d0a2205342b38505025e3274565815b0ba210ec02987ef0fe6205c39f876f0ee62ad423b8e2714c1066e018819b130a278c0978dc6833700c41f78dc7006224d41ce839f025e327450281570ba20dec1be88291dd203d43f98171031e0bcc366892b12ea33e40428a32805f00c44e583ef005e26140cd8aa71b8e166c07e803114fe24cc00383a707521d8e438815c833700c44e587a715622a6c3b1802f130a1f941c789a9070a28141ce837b05360a8c07e8a4b14fe24cc1f783ed033617cc3ff86910fe61d2c0ab871f024606fc2a3854902ba1d943af8a6111be02fc69786d30826279c29183a71d4521c667a8b130c2e17ac05f8a4c8fcb00c41ce8b730fde2a9c2e88b12805f00bc018879b86ae272a017c03113962a6c3b188710f4e2ac40c38a4b14fe24d449983ef073a0fac0a689e7073e0e9c1d48a0506f60df40b18171161a03ac01787e505e602c405988371072221c1cd82b11842087c40e8e23047a106c0ae8b4f00aa2ad45c18a60805f279c1ce837d02c603ac0b8882906f61e9c55887ad029a1fcc2e885f3154e205c26886130b12162c44c802f149629fc49a8933043e0a7c15289a9016202cc58c88390c7a1b6c40e823d0cad00be49a8a7d03de3ba43d38ab1030e292c53f89330c8224ac01781b1043a02cc0518b190d721e6c15648998d061a1c34a8f37156921c60c380311536272c1ce8b730fde1fb455385d10bfe1e9c55888710062371a438c71f0062292c53f893512660fbc1ce839f074e0ea4502837b06fa0a341798163016203ac26886130166162c41c8b19111218f41cd82b10db63084363821f0f16) (ReplayFast.packedGroup 6 0x35d430b85d105fa11d407f84af024604bc02880b100fa2c045bf86d106f22d4418c80f30f16315428d8495081a0c12028c0510a922482030c3db07b228dc49280b101660c7c5808b7f0da21b2c1bc83190b1212e473787cb0e2a03fc3c68ded06922a8412c8e4880bf007c07a8d7d03f211d41f9404f87ca061c1be837b1dd205c414d82a300c2013c49a8dcf0c82017c6af404f809e04e2030c37b05460a6c1be81711dd220a41f28187124a35f44a48d5900bf02c40418305096a08c2027c2b10f5a0fac3bb8e2c808304e400d8b7903f2007c16583f3098e095c15987a700820f641ed8a6f0166013c10f806103f2007c1f983910b3211d44c889a10c2e330407f8e23095e2d9c05688bf06060b744478da50f260d22027c51107d60534027810d02ea03cc1c0835f1c65013e0598b7903f2007c16583f3098e1e9c0a681ef028e1a7c00e811700f2017c01f840d009e292c4d48ab1056e0ae417f865b0f2218fc6b0404f881a2de409c87ad0a2205342cc8e2d17b617447ab854304e215b2020c13900362de40fc801f07e6131c12b82b30f4e20a41bd8ee906fa058c0b880eb0082087c15482a5003202c424e80b3009e01864d48ab1056e0ae41838ca11f222ae43ba8a610d4e1cfc75c404f81d607e400f83f30722166423a89911342185c03a80ff095e22fc0568b67111e0c0c274404186f62de40fc869f0d6a308400e85d10c0238b430984d113522ac444c858b080e0adc15c865680370d5c030824b06ea0f943d3814d067a006c1ec83db028e0b240048041123224440278051125224142a0838102c605e407583711e7219f424d828716dd0dc600f88ef0bce23c4282812f17ea389c1a7833304be0dc4417833902ae056c07f8b9700b5179e2f986be8a830a8c1bc8541035e022424d85ef1c9515062e085b509350b260588975063e364200dc061067a092c1ba83e50562181c3d381870272007c0a6837d06f63ba40b18171161a0a6c15185e7059200240208911126a24a424d85c10112391c0d8801b03b6150436f869101d604bc5fa8157066639a407f80ac8593007c0588975063e01f458081b10da216242e08d5f150a1f2c3c68bf4848b2f8c20d84e7069236f445f418f863e2dfa030c3570566181c3d38139003e001c0a682cb1fca1ac4164897500c200540868175105203cc1c081ab07b629bc091814b18421624059834b0a5a1fac6ba878d0f260ccc28e851b1c4622fc0c789a915622264618841908260c1c3718d2c831f0e443e589a10dbe0912030c2b305961ac41648975003e05340f7833d00c22d1c05081470e1e1d847ab812f069e096411b8379031e16d418c476190be1afc0c78269046d1c3e1bd8ee9031d01860f782b3059225d43d385110d3e1c3c35a83db14de051c03c805f036200fc2c485c1081a10c45ed827100c11c3e16489750f4e14441c886b507b629bc0a3807900be06c401f85890b8210342188bdb04e2267235ace9906f51ac62e885f3193a3d5a34fc8d3072224aa339c6e31e0d155e2f985490fe619cc35f45539f0a065c09c87ad07d605341eb836c895f0d3c1a58b6b05ba1e3443e8b510eb60c3a23ac5990c2e148c737815d004a1d6c820435f984e0ab218cc1af019606aa165cf9b13cd07be0f7839106310b261ec837b05e61fca159c0110012004c49a839111a509c62a184650a9108c61f2882906f60df4245829b02e23ec477d41398272071e3e1821c827308741388fa912ca3e14421819707ae09c47c2884312023ea44b2819714de0c7c03e80b307b204e44df89c90f3226cc4dc88ff003e26b409782310d6a0acc0e389c10b3232745f085db01fe0d3c5b58bdd0e1e20e2159c7fb1162112c3d78e88846309c47c2884312023ea44b2819714de0c7c03e83d913921e644db8231138e071c43b89c0838f0f9448087fd12ea225c47e8175038d08c609c844704e226dc4df89c90d3e389c4e2419787ca2404414837b1dd20df447e829b054632fc0b8808301620c7c77d84af096a0c8c0cb8304827309c44e4835f0a5a09c44e4879913863e144218fa912ca2404288814d02721ad42ab8231138e0acc537806d059208e423a8e8f0ca10b26036831f16fe0a2c41a891285670f94480882906f63ba41be88fd05360a8c0b88cbf129e02c2118c5570d6a0f9448083210ff60acc1ec8a6f106a13ec036875504e608c4426828a827309c47d48965120227247c28843029a26dc09c89c710ee27043fe855316e617cc42f854307b6224c0a3413987ca24044e485110d620c843fd8139056629bc02487e5049a23f40ba8f11070217e47ac82cb0e7e1e1c3b080d701da0b223f2c6b10ff624041598a6f009201f419082d90df632fc2fc8f590e7e11243d7853e85670f94414837b1dd223f41518cbf049a391a09cc9c90ff604e2138c79d043a0e4c1c883871406231c3f28a990a0a260c4d382b307ca24c40a6824b04e20f6c537814b00fa0c7c5bf8379035e03cc0d48589122a034401f840d0a35231e1eb82708fcb1e7410e839313060e1c5018391134e0acc49887a7003e14440a6824b04e20f5c1ec8a6f13ca01f418f8b7f05b20a8c1bc81a9035e25d40688c55097217e438a87e50d660a2c5f889128fcb1e74288856d0fca150c39f86a30246350433c4897849a020c5158975059e0b641518715095e)) (q (ReplayFast.packedGroup 6 0xfca017c3d706fa0524017419b82a60f5c774804f0036066c51641e38b8e32fa0cdc9c7033601020a9c1390f5a0fac0a6804f06d9053e4c48075871e2592020c9c700822702018c4c7003e34d43e189b313820e6c445888d107a04ac6b1834b00622f52028ccc90b12171c2dc89c1197e184c2e88d9680831fd42e1887b00823962027c7a3003500c61998d928037006c018804f140a0e144c2404f87260e1c4b44031803600c43cd801b0062279c4c280fd03d629fc00f804f154e166c1f989e302ba2cd47c186170256009422b88712081013e00d8031139626141c789a9049604e44f380fd03d624cc5258a7f003e013c52383f313c6057417e8303024604ac093812f00a620e454d85f303de01d46de881d15fe01441a4822117a62ac203ac0fd00aa0094530851f0a8e1a92028c933149629fc6de83491bda09640a98ab4809f006c01889e7130a278c00d80311572048c097822d153500c61c9896506ae04e41c9839112c6259447b896d0f5a007c288814d12ce092c0188ce112f60fcc2cc8e2d05fa11d47c186170ba203fc3d384af12fa048c09789790a92150c21d856d17fe2e0c767897f05161a1c5e240318c0e04e41c98967072225944b988f712da007c0038031009e03dc07f814f0f4e2dac1a7834b12fa0ce412f80750dbe1a44028407592fe260413386a317b9013e1c98967006207d40f1897311ee25b41c8801f009e01d41a7834b02b21e343c88793066a0ccc6bd851d0a3e16443e4802515ce2dac69d833905c61b1a03ac3f103ea078c1c989650c0e04e447b896d003e048c09789790be601d43ab82450c4d013e4b289630496259c47b896d13020c84027834f0696056412c8793066a014c28e851f05161f2401286830d5601444be404f930208c44b34031872625941c88963049604e44b988f712da0dbc00f83f3006203dc07f87a712fa095c18583030dbe1a440288bf5069637b44bc812302a22d9c4bf85f31b1e013a12bc3f311ee25b44c08231069e056c5b582dd172e21f41874231824604bc4bc822d98b6179a018c1390726007c1f982fd0c0e25cc47b896d0722001c0ae8157172e048c0958127025e25e42f98031060620f446c885b0bd2059c14c8afb045a01541e08970845b23dc4b9883900a625b457f8dbd1e0e0d246f6897d04b225fc0a9c69d051501d6345869712fe013e2a38970806325cc47b896d04ce2b7c17082dd159a0d2422a8793114e147c0128dbc8037006c4218357006101166d080448063006c4c683eb1086061c09c801f000e013c53f8a4b126628144f3833100622a9c0fc8d9917ea0d241a583f3024e054c502833106920b744998a7f1b3220e45fa8a9b05fa0d2c0918259154e292c15887ad04962b7c3a88817045a018407a8e23043e08a41108075125603cc3b981631a0a1f041bb4075846201d43f64061a05e0cc41a482dd1b320274439882710722fd467a83cb16320a4c3628060845b1a2c348869704ea2ad20a9c1f9003e0fcc0038f83172e03042cb858b02ba17ac07f88d711aa207c42b88c5045205a43df83768063006c421898d07d6013c50289e7066204e400f8bf506962a6c09185f3045a054c01881ef04ae17cc1e08a6080632ae4618803084af1dcc2a48413102908b600d8843131a013c00f813913ce28141988bf5153617cc1a581230692181c4998a4b14fe0ac40c383f305ba1dcc35f854918b6151c21d8ab90afe2984523841308b6095c3ad822d0442195a12bcd99013a21cc413883906620d2c09383491c46098c030869b0e42199c3ca8507198d07be34586970dfa2ad2030c8a90696049c1a48bf51c46207c131815d07421a2c012843f167619aa027c139070e273c60b89ed120e0ac43d6801f0a220534125804f13f607e42cc8e2d07e63e0c30b85d105fa11d443480ff095e048c3d389fd0a8615242b6843b088a11a423589ff178a0a2a027c387139e013c09c8c17003e0fac03081e303ea0fc44e78cb90c0e092c4f6890705621e9c0f789fd14021b7c12280f701fe053c028834a848b1d9c7838e6d1a5e0912118c0831e163702030c139070e273c00f83f3009e32e41258c1713e60ac41f587a713fa07bc5008a4706061b7c0308f071cda055c0ae802502562bfa0f7c1870ffe391c6cb87eb194e27bc3a18b04809f0e1c65c8c170fde1fcc3ff871f1402013c1f882ec809f092c1c3801f07e60bf403a804f0022137203ac0831b820bcc167404f84960e1c158801f07e60bf43d389fd009e018450085cd01461cf2030c0ff01ee0e1c60b89f313da241c00f8a4706061b7c0288bf506920d2c6f689f904b205445b389ff167a363c4f84051866602b4734404f82ae0574091812f00a627e42f985570bce15245d787f28037006c2a940418bde217a00dc35700820f94158801b0f4e0dbc0c3801f000e1444125804f07b20f6c028893513ce2a9c1cd8641016207e4446888701660c7c5808b7f10fe229436583791b0a0fcc2c48c550972184c2b787150ea20c3c04b82dd1e9217aa028c3db07b2092c1f287a70a2201444ef890513a627644f08599016202cc18f8b0116fe1b44365837900c20c6462a84b90ade1c543a887cb0f161ecc28d84190826206c74b4061830e2a7a028c3db07b2092c1f282b10f4e061c00f851104ae131c02f806103f2166471683f31f06) (q (ReplayFast.packedGroup 6 0xd7a358cf6506bd1a9e570835e8c87190c1af46a59d0a0d7a351cb8306bd1a863308f1e8d3f30741af469d9d3a0d7a33fc67f06bd1a6e75f835e8d332e7c1af468d97fa0d7a340cd9f06bd19f6727835e8cf738fc1af467999d20d7a33bca4906bd19d660c835e8ccf32641af4641987a0d7a313cc4906bd17a65a9835e84db09b41af45e78cea0d7a134c26906bd1116222835e8b9b1d041af457f8e920d7a2abc74506bd154e39c835e84df09bc1af45478d460d7a2a0c69d06bd14f6353835e8a631a841af45218cc2244a26ec6610e9509ce3308272899f1a041af44c78cf60d7a25bc67906bd12c633e835e895f19dc1af449b8cc22aaa244c73f06bd112e330844a88ab19843a744498cc21ada054c6610891029e34c835e813f16645684013863a0ffa008c5910f890026480809f0152029c22a8013002200241b0890d000e0d9447a447589621402235c441115a098a234c1f720791196650802d0ca9115e09581e502ad11563d48b2a8857006415742df81de0b7a0f0c3cd1cc903c626f8e5f201617642cf86151d66078470b80f10ec9107e70b80f10ebd10464cc8f30880729ac7b1435f86be27121eec83311d50d7e1b2836106be286a1e5c7b50b1a1f2a019c03301b50f063de8b1c87431ccc47585d50bba136c459859d0c2e07dc41541b98fb61c8c30986150b1a136a01dc12b02ae00ec0dc8ac483bb04ac0ee81568737385c76443758b3603f40ae8157166a33d45fd861306ea115c05f812b004a127c20f889b114a20dc40d85eb0776360a1bac59b17dd0dc6206865c86bf256400387a91519065e0cb81ac867b1bdc382800e86771b7c349865484af1a3c21e825686731a8439c877e866f382432b430f8d2a0bb66068a1e85c71ab480142df8b0a2f9a165c039096e10e209ec13d0a8906fe1a68349037e04da164cc5f08dd0ace21484231a3d0a661da8cd6852b1ef46c442938b4e1f2a143c7b70f2909fe02b81f702b509d607f8bf884cf29bc3b187ef03a60df212bc12f1776379c7a08538848b1edc4f542318f66417a116c89f118107be27d878483d7176429c41cb942206f63d4893e83370f0c644419795020a6c789415381fa376a0a7c2a906f504e62828b930a6604cc24441258a6a14cc09a8ccc81e31f743f182df1bd1035635584ce8043055c0ad8021020a0394071879480c32634510898f00bf0e2c4f5405180aa1044231404f894a1952024c4c91dee1cd2022c7050f0d007e00f80071d0d010636f8a8a806310ec2b0401f803e2722017c403080228943468a3e803f001c290401b8f522a3a003c0070036273400d8007003e281c1c3802e803f006c0038fb3000e006c00f802f8f462b0200fc357005e001c00d89e9029a0fac1c889ab00622aa471685d1003e16647c181f90c2e0fcc1f287ad030e293c49b851100be11d412580ff095e048c0978a9d0a862e042a4856d11b611942358d6880630f9449c837511b609540418117145625d40d48edd02f205c42e08e9307ce3172017c0070676006e017801b009e3edc4b2401b805e006c09c8031009e01040fc89c107e20e0c3fb85c31faa012429e87d30da23e8c4808531197d0106017804f070600c400d8139003e0fac0288041135e3e8c47f89b9136627041f98a4706061e7c4e1806101ea011406a85c70b7232fa022c9af1f4623fc4dc89b31382018407f80f7003e0fcc18182fd205e291c1c1833f0f5a14440a686b90e023bec022815b01e2162c5ef86130bae2bfa078c9c1136626e447f881b15ce20b410f805b11fa11346fa856d0ba2384c22989be808b40bc078858b0c26384c02240f1a05e101c58c8da10382146476b861481ab270417e879f138640bc4d989b9120223fc0a680d5091a15bc0a781250da2411c07841259df6054c13583dd024a38cc0a481770b0a14b47af8e7505e62dc20a9caf100fa02c20a7c5fd1c7503560a78cbf07ba1dbc06a4061803e0fcc181902f148e33d40a98ed30da6411c030415399ea18546fa875b00c1053e65f87131d89049613583dd06a903c681789b3137223fc15886d10e0232fc2b7806101ee03fc20386550cae146405686130c2e0cdc111875901e236840de815b06ee016c3df903e81e33cd43df8b1880c3055c0ae8e6d004a016c57f882f1066049440e8d051ad60cdc1118d7280830e0c3fb85c31faa14f43e986d11f46240465f85ef1d023cec1ee871f12ea334c3ae4031805e006c1f5804f006207e4078814f138100c6017804f030e001c00d8139003e0fac02883f3148e34d418180f1029e00c44dc89b3135a270403083311b320d2c1a480ff10722d9c110879f0082270a018c01f07e60c0c5238383056200c44e7414f8fee170c0e587d281e3007c03ac9af135a2a444df4051803600bc02780490706271c3fa805080930e0c15881871a0501063488d050a2e1f04518402f8036054c1eb837d009e01240178ce101e2053a017c04903f2013c0a983d7003605340208751005e2dd44e04041809207e4027804100350126027801b02a60f5c1be8c7d06de065c0a78049138e03c400f8075000e259447f89b9138203f42cd83f3148e2f840ab83031b420a52078c7f71faa3a043f78a45085501265be83d706fa1fd43f7858503a610ac0588a4501e209fc0244197809e054c1eb8197003e013c0cd8989060e) (ReplayFast.packedGroup 6 0x1bec4da49058d6624124c0c5f30fdd25fe036828a92fb1ff43c2481587ca355446d897d1a7a23e412a8a29010605c44bf881505b20b3c25a829b147a034405848158f8a322440a497f936a275462e87c5059d25f61f281ab036205d47c348db82f2236a478c80d0436082c4784919888a3954298891892f7086c19783fe92f310744bac89f0e5125ce6dd805a92e30a8438082d092db17cc3ff8d9692d31c047dd4967887a137c70785370a72015428685db12c7207c26543a18e3e12ba100c0bb0401024e04983a081e3024c078437581260dd24acc0931a0125560498ce48b5b024c2d6494f81262b9a275c09309d502460498090929b024c6f649498126386249cc0932055077e04981de926f024c56f4935812637a2203c093080d24c60498c4e83fb024c0fe492f81263192495c09315b924a60498e20924b024c66a492381263a32490c0931bd524460498bea877f024c1df490981263772483c0931ad524060498cce8767024c1d942018126080247dc0931a9d23ae0498ce691cf024c6a648df81262c62462c0931a5516ae04985aa9177024c682481b8126206a412c093104922d604988c4907b024c45d482b812620aa41cc093107920de0498838813b024c04e4827812620da394c0931169132e04988268483024c12044c981262d9a262c09315fd120e27886388903202448443458f220d14337447b89f211c20b7c5050995047e0ce8037097a047c38e8b43002d026e49e8007131d026639483010ec9024e241848108f6026c04c80931246241c53d88df02dd130e3d3800082df241c53d892114e213244908a71120e29ec4888a65098a130c0b788eb14a505be0b7891114ca23ec53f88e709ed05be47d890114a605bc49286270cf61ff2493c4450aa211ba492c8fb124a249c401816e924f26e4507891114ca001c1b2894c924b23ec53f891111ce2992480c90714f624445328483090211ec04d809901262404491c92712431e9c4dc44c9899229da46fc68711bd132647d8a7f0992130c36f86910eb905be0b78a82923313dc2ad85ed088a1a04159846e91bf18ec46f491389fa1e62488c7a91371243e2228e5481af18cc06b862e921316fc3e949078f3a26e2482c4f70f0d240626284c311d523ee3d189b891ef09a447648f58c5e18e40e6821b11e302c43bb85cd0f09107e6b8841e86eb07b41ba4047808e3eaa21bc0a1086d04f62ac813c8cc3200433048c98b6e392a407c6ab18c5181e303880e9027181c409456d8c0e15b22b3c6070acd172e30385ca8b93181c2e4456b8c0e15aa40bc607102d13fe30384fe8a07181c28146038c0e180a300c6070c0118de31b88c88c6318c446446358c6a2322319c633119118be31788c88c7318e44644217842e232210dc21b1191081e10388c884130824464420b841623222f6c5ed119116d62da88c88b6716cc46445b18b62232210cc2191191152e2a588c88c5b18b446445558aaa23222a8c5511191158e2b188c88c4b1894464462b8c56232227ec4fd1191188631088c889f313e446444f789ee232230ec61d1191186e30d88c88beb17d446446238c46232230fc61f119117de2fb88c88be317c446445ef8bde23222f9c5f3119113c627888c88b7716ec46445c18b8223222dfc5bf11911ffe3ff88c88b7b16f4464420f841e2322109c2131191170e2e188c88c331864464480d901a23222aec55d1191201640288c88fef1fdc46448039006232210ac2151191202640488c88ab7156c46448ef8aa62eb2476c445096123ae34a8ffe91cf16646bb48df898a132433546b58e021ad2469c4d50b3a185a098c3b5026122063ed861286230c7c18880b08d631d5444086b08807387c20148c991a6232450b48db86321dbc0d548d391a6406c4aa43238162213419148d3800e407c54448cd85461bfc16b48c986c22702116c49f083a08b427348c78f12195a143c331050d230629e869c91630ba439a4313854e02c2162ce1f0161065e18987e5058a05c40cb44cb89960fca09ec445027922b624487ea914b0c0c1d383f29133151c26348978a9a17a2449c2b90cb9221e2a986ce90ff151c403832b0df2154c3bf487d9e2e2e2c13181271a4121ee3a88d3301b312242a387ed0fd61dfc06c81d90f360bac3d783e090ef051c0ea81c907fd21c63b1837c857b0af415b875e90d304bc5c5485f80ae300a124c2a50491005600a829f07ca3fca38bc2b10e2d10462c48c768013002420844038012100a0cbc009032d099e004826685670024159484d80123d4201ec009007910de0048436906b00245a2481580122b5a3fec00914f91fee0048a0a8fcb002453c44098012102224ac00909291f1e0048b4c892f002424b431380120c4a245c00909150f2600483c88f8b002453a47af801229ca3cdc00914dd1e660048a6a862b002418a47778012299a3bac00917651dbe00489da8ec700244cc40b1801202c23b0c009168101060208a8e8eb33b944e847578bba3444309474f8f4623f23a5c00711f21ea447e47498d6613ec71b474596c61512330c743079e1fc204fc5990dbe027c3c587ca86bf19843e3433986720d7a3a0ce5b06bd1cfe3308ce28dc31984370402f8cc200ba098c13106bd1cf65d5835e8e7323241af470f944e0d7a37ed01706bd1afe7bf835e8d6f2c3c1af46b59e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33344f386630cd220b20cbc5d9011e0d0c79e852d080a0eec1de85050b3637c4399851b094e183c332849f126a1e520c5c361011e0eac0788a210f521e9c5098a190b32104c5ed402181e2023c1dd83bd076a0eac1ce852d0faa1eb44d988ff139626bc4d887b10fc626dc01086071cfa271c34b900b0b1216842c6859d12ca36cc0dc8e1703b627941ff8901032e1b9c4c4402181e2272c4d988ff0fc626dc3d88db3011e0ef41dd818b116616642ce858d075617640fe861509c2239c46f88450d822ccc49f812f004107f607889cb136623fc3f189b70f6236cc04783bd0776062c459859d0b1a17641d581fd03ee07c20fec71f068623fc4d983bb077a0eac0fe88df025e1cb41a6854708d122ce04783bb077a0eac2ec8c770c26129c30786bb03fa13540978acf11bd062e3d885d90b422bf47598c770c1e062c35d84d52012237a3f1c9b311fe03c44e5844d0fc626f43d289c30f62023c1dd83bd075617646d988e90b1216842c6859d12ca27a44f289ef11661b7c3488900916726cc1dd89c713da22ca4f7c5d9011e0d0c4f38687105a0d1c334853893db0ed44d7871f06861ae4396853108d20d34097893f1d06045446d82b293d31764413882b1c2e237c45e88af0e5a13a4220861503d604bc0fe48e9846231dc25386df0dd6350a3f1c7b1011e0eec1de85d90a0a16641a18f8d1f3237c42538ccc8e67129c282851b18ce049201bc1ab006e06b22cfc361127d03c604783ab01e2131e3d181f0894f129c309446984b20d1c6f084c687331c8c70b8caf09a2183c2cf81fc81e3176409785390876023c1a1834d04b21f8c29a878b1b661c7c263868307760ef479e8469013a23a443988e7111233343c7852d080a1f0c1da83ab04c6088439980f107311cce34187330d76195c2a0854715591f8e04785d90fc604bc1a185350a720d343c586691b650d0e3c983430a6920b6416834c93cf17643c786650a6520b661b8fcc8fc71f8c282808f0bb22e4c7c68343068e19947e686871b9519963c486651b651f8e04783ab0f862c940f8cb31127d02e63438772811f320c2ec852d1fca10145628b690fc62e3c09a878b0f761ee438f83490a660964173843b0cd2131c26d86830c1e023c413809d024a24d44168873094a118c02c800304c5023e2ec8b690f763f9429684050fc61ee45628135171e0d24173878b0a6619a426d860f0c2a096438f843b098e1a0c62b8cdb011e38f40f881fb08c6129441e8891073102de05b80b90c29129e061860e811f023c2ec852d080a2da43f189e50f161eec3dc853309b6110430788a7115222d447284a70ece1cca4f2c5d9018108060ab820102b1236641288d893c7203459349e190e205ec05849df8832253a4edc76307fd27662648e25106d26ae2f387808ccf173433345cb8eca0ae43ae448f891e172a4b0c9611355274e34886df1cd925861b28961000e0d845114753887a18ec209857d18522fcc3358bd91722116c0e082e7172a1d4c02444798d6613dc23c49b98dde1b6c4dc49cf8d2a104c32a8f050cba366c3c7863f005203e428d8ae30b26169441e49c58b4e148a4e0c54704de19f24ddc51b0a46141c28481010a2e26e611d894e93571ea454a49a98d1e10f433549a7808226f24d2c5d109a618ba4d1c213016126862c48634933f17bc456499d8b6616fc4da499985d636e24cbc0b31299264e2e88b110be5263e11e84170cb110c60998536808301044cd83610862284a2e5c4990b95063e1908ba480832c940c7804104ab0e1c4fb419f891a126438a41818aa218ba020c18f03022a540cf8b250f4e010463b858904a909c640a8976833f2c940c08a950642263c3d888150b121f2c13886d11df60f9447c418183021fbc1e383d71426264c0cf8976932706043f78b25078e0e4c5094181964a0d84509818113260df24cac3150f05264e1c980d112ed095640a898e8417082c10d80b0830306044c9418f86c2284a0c0c2550496063c3cd818093272c942e88a9513261ec4768499383a616143018b250ba23224058899314262a543d883571cf627724c9c7e504360ffa12ac7e9049606061be858506f60a8c4da81d3053602c40408c871326060447c88151aaa09542598c7293270df45928361142605d44c74255902a20a425c88f904aa0b620c7c7ed0b0a2c9400a83c706f2284c0c7898f872625da0c7c17511f209540c743e78e123fc2138c17501a220a20cfc3e706ca09c40cf8815133610c61c88b2487cf264c068c9bd08620f9c1f287a71aaa03440a68001152a1e6c03e820d035103460688b2488630d5c4de43e793ee0e1c6fc42719bf203461c88387133627dc4de83e5102a03441bc81d102ea068447c825506220b3a068c38713ee0e444cd83e507020a6c06880b10ede07540d480f31f0d03461c389f70722266c4de83eb07020a6c40a85890f4e0f944a889dd073a028403e83e70352076c3e2821301a2184c2e8898f11f2051c12a82d9007e1b4425c84310f9609c43c68bf5150d263e1c8899b070e27dc4de88150b121e9c1ce80f302460d2c4c7878d00821f2a4c7c79b073a0c642c48993131e1b443858a931c0e0d2a4c9c99b13230e446fc498f8f3601f418a82d9049626f24c6c6b30efd262e3768ca080133bf42e58ef30011261e27b8476930b13f43c149838e1a) (ReplayFast.packedGroup 6 0x16be111823e8af339740d445738ae637522bbc7370ebd15d676389648ae71f0c1c98f8512ca3f0c1f2818b11f913ae1ec837a86d70da44d88e87000e0daa175c2eb0fd913062538ef91a85108627b8531124d0ea661082ab05de12da1a7c96113990d1e20089750841030e02b84610186056a17fc63b03f618ec34a8659087a1a545c88bf3087a1a5431d866b05ce08ec02382ff0dc6195217fc43d0c761a540c6866b0caa116c7e886ef1222282c275412d887a295429c850b025a237a115c6db0dde22d20fdc695131d039e827895e80931b0c45a4047871e1a545028413008e012417f863b13f60fcc0fc8097082e10040c6839112a20d74778825f069e0d240738dbd1fd50126502840f0826100431d8695031a0124335844f08a207ec43683410c2e03a41c885af11a2209436d8ca10476283c15d83f3018e0d1c41b41fb8d2a281431d80490cd6113c023840f082610040c683a9045621bc43a84c1107a03a40f381fb099503a60748616898318ec2b9422b8d2a18ec0c68a050802104c2078047009219ac22783a90cda105c1158795098222d42b9c6db0d8e0ad465043a991720ea445a87b30f7216bc30b860f03ce24c45bb44c18aee15cc307422b845636f413043a98af215d4307409d8baa3792024cb990d2a18ec0c6809d090a0ea40f381fb009217543dd84c0875328145cc83a9141e0fca1d4c6950752121431d818d10e621bc2eb80490fb61f641d586130c2a15cc2278795199608ac33445d78d2a18ec2eb83470c2618542ba8573089e1e541158cca90e72394475873487533ad427080e98ae2185204ecb990d2a2814200840f0722104c31d818d141e027445a882511c60d04468873507e616bc503409d940a104c0238695081e0e4450784170c76063436d872d194208ec15d80e910da23541a083f3068e20dc2f5809c868f070c1d48615089e19a21a0c1e703f620da074c72d0802063445c881d0b5e3ad41a083ef03ce24c426588dd10de17ac074860e8683184c1f981c310562dda074c44f0cd236f45b580e90d8502762708e3d018d011e1c88695173218ec0c68a050802104c207843d0cd630545f982e711021b6c650823b082e283c02385db068222e440e85af0a1a3ad4361833501390d06173886d106e098475a81fb0b5e0fcc467834110e6207a023c43d14aa14e4286881d008e2b1c1a387d7106d220645a8825107a238c46889310e6a16bc4408eac941f0ae415b8ca090e71434361409d887a19ac173818d0cd2011c439850d013a282e29b81c114a9281e75a8948940b18ec34a8fe70cb1280e2c5851a94031e844ffc7a9139525464af87a112a127f628d85090a0e253a248c491127d27ee174904485cb0b9413049f58f4626ca4f9c63b031a332c33582e7198a1cd402488e30bae22d233dc6ef0db61a542098d751375036633d84890a8e03643b0877e9347152c14c49218a0e164c28d484f840e268a0dfc84f037d1ba61848b9a886f13ec21b82cb0e911b5e393843f115e22a436b8b850ebe031426c882b077a248236bc6d70dd237246f28728933726b401089be82631ef4098466589c61d9a09cc5d30271026e332809b13350f0e1e1837c838b07941de81c493e316845f7498d8ea22ce44c649ef8d162c6a361c6c31b5527b61d38fec93d3079c1d483f293cf14143488b9d0832106c09288a5074e0c0c3af876705ce182c1a4833302710496709812493cb2b2412f83a7159926266d0898787520d2a013c1fb004d071609581bb0bba0712428c41d005600940ae4847800e3e0c6d084cb108e21447fa851b0a3a00ac06f81029303001c000493d90121f4a49ac75d05c224aa47bc695004233141dd85d50fbe1ca4173873111523d0c1a484430666207c494805508bd23a611887cb0dd620f245ec86f099522ce0c9819102ad20b6494833a8e6f19546cd863b0e6d1b063af86c10eb9209e3bb8af48fc713dc2b186368f5f0cd481a409b813624f41b289888137053404d836113111df63ee87df077a1792399c80d12091b06062892a8cc32004330820b0c6919e631d87271c161954227875c8c4f1ffc31346698cd619bc17382608ccb1ea44c446638a7a23da299c5050bb219e2287c0e9025e143a297c4fb086d13a62a5853e880b1acc20244db8bde16cc31a437184720dc2251c875107911fe6918d1508d322d471a440580de158c4c3439989fa036a1b1c7af0fdd0d0e2c086008413085c10480b083d715544c087eb01ae07ac31941fd8fd61fbc0f5c7af0f360be422c41b9842e065e27c86368317041c414879b07b20f6c1068c4c82bf18d431984f70ad104ce4068efe81e31e7c3d08000817305f41bf40b789ee1df2047c50d026614d2010c5d9017232740478021075603c46f880b714420d8c4af40b9804203c404783ab164602e4248812f016e07aa05cc7a906c6284a05bc5d91d56023c1a1852d080a1ec405c802103160eec1da83ab0372129c05b89e50b3a16340af852f0f2a1994360844111521ca20afc34d0cd2110445388af111222d443a86c50d760e5c0af82c0817300840cb80b90b422c9205cc021032e176405c8eab164902e604783bd0bb2008479e83bb094e209c45e861303da183c296840503160eac0dc81eb0a6630541a3878f073213a423f84a309b631dc05c866e837317641a183bb077a)) (q (ReplayFast.packedGroup 6 0x26a119c2b104651c76158871c934b323c04d4999856237324c9cdb50135263e51e809a930b275404d496f92de026a4b6ca4501351f963f2809a92b732b404d48db98fe026a46bcc1f013523261588c20862b0c5404d48c398ba026a45bcca3013522be5be809a913b2cdc04d407d80fa026a03dc07b01350a7614e809a859b0b3404d42c38586026a193c32701350a8e151809a85430a8404d47018e02026a37fc6ff01351c6e158871a8e330ac438c40838106026a14fc29f01350c7618e809a811b0ac404642ad85620ab2155c2b10555220e578809a85af0b5c04d42d385a6026a16ac2d501350226044809a810f021c04d40818102026a388c71101351c4e389809a85a30b4404d42d985b2026a43acadb01351bee37d809a8e1b1c3404d470b8e16026a126c24d0135090e121809a863f0c7c04d43218642026a125c24b013521562dc88da904f03dc60447d7977610ec39c47738a0218da37ac6f501351c1e1ce89970ec51b5e31d89a88d630be426e447d81fa2f8200dc01b06c2271a00dca1d138e11f44ad8007003511f61b289c685370a6c04d42cf859e026a0c4c13d088a01bc29e8663174e1f1a0b3c35d13a1038628385d50f7611f43ee872b1a261d5c4758cf51406399c25386130996227442b802b0312038440f8d2902cd19ee3dc88b68a4f0284438427184e2026a074c80d0ba217d441387e0809304bc293861701d2235c46a859d0b32143c02446658a0e3fd442a883c8ae716cc2f789a48a4f2d6c30a44e589ce20ac461430d8c761c9c7058ac9013a10fc36b88af1152220c4ac875d0ebe139418645258d2a104c4dd867b1b35121e35986b1047225fa238c1cb128910de2f68632880713e42b443df8612199218cc6f90e761b3c6cb87ed05e217dc05887fd13090b1e625809a84af14c434641e390520f6c62641e1883230ac70141418e0e026a035caf70135011e3b382e10eb900c61b589c90fd61fbc456871f0e8600c402389b7015201ac49f81410f4a26f400389b1079a26b41ef8257137d05061b589c91396270c3d5863b135226fc29f85490a4e149409181d5016205044d8839312ca210c18c83d7161905061e68875135901ae4568047136e02a401887eb0e3e01ac3d2836714b626c2035c36b1392270c3d5863b135230b44df4047915a1fbc02389b100d626f43d289c306d62724343863b078e26bc1e689ad06621e64059832f073a26cc3aa83670da224fc6508655005a2532035c0310fde011c4d883c7135e1e6427d832f06d614443d586a90f0e1c1c74f40478062272c1b58047137a1eac0038573127d011e01887ef1b2e272c1c989651eee3e1442188c90f3632fc159807d0e1a3742018c8ad06d627243e187a10ee626f43438031028226c402389b700d6166c0f14141915a1f0c3b987a1137a1fbc0f0814106d627244db89ad0d0e1f5447f875307be26fa0a0c7ef078e26bc0f089ad06621e64197836b13921f0c3b9839d0d661ac41a4823904b225fa018c36b139222b43e187730d0e1e843cf87eb0e861c7c3f78965058e05044d88403065e07844d683df16661d545f486690fa200c21efc0a90a92048c43a41418282011c4db42c792ca0dac4e486870c7626f44df844b07be26c40038047058e24fc4db879b109a10da1efc36b139226fc225879904220cbc4d489b70e9201b427d82cb01b50b1e4d789bd0a0a0e744d988ff000e01ac49f866d058e06cc1ef89ad0662097c3ca834b108e1efc3e085890b2e01dc46f87d701350b1e1f5835d07c105063fa83eb1b2e1fac3a182c70f4226f4003893f0ab2150c0a08f4a858f1fd432382c683d713dc4c741e38fea07cc1c786170136134c5ac404786d627244de806b0fea07ac4df81e30f3e270c0238cc90135078e1b589c900d611c422680a90fea1f0c003893f1366162428d85071b96011c5ec848712da264c2fc81e312c925b63c987ef0a920e7409181410e6f0d2c4d644878ea21ae46cb848718d111c63e184130ee507ae4de87d511fe11c2035c7d5000e24fc47f81eb0b1216cc2df8669197e25b44df844b0a0a146c206806b136e11c63a98fb880d71cec3fa873709ee11c43c1806b133202c41048a0683d707ac3e2c7a1137907ae1b589c9145220143cf89c30d0e1f541f588ff000e24fc3e284f7136e1d4c4df85f303d51f16003893f100a1e7c4e18a290faa289c1048743100a1fac3f685ef0f8a19a43c14a29900a22b42f7866901b1289e1b589c90d0e273447f86350c7217cc39b89bf0ea626da1e2c35d135902e61e280b8944b04bc711902094470cbc3c04a1b8032003c00b840a92af001c4ab495392a6001c5434a178f3a0daa127c24f0135284624584950b91282e373875e940f17dc31b4a058d2e173a39bc5630ab61cda4d2c4f70ffe18ba4c7c2090c6d259e4e18695136d25861c889b092a31c0436782f105460f82493cbe117b600ac08143478b1a3c541e540bd8b3a35e205dc4df116a237c45384431722118405e802501761f645b0834691b3004446c8d1c9223152c79648eb9df2129c41b48d198e2026a467c0ff01ee101a45cc43d1b6e15f2440c0f70b46101a43ac39d078e0d2c19889ae90e710f442f8e2f025e097412f89668fb31b7c2e74737937a19ae003893e864b0c9404d46698df23e522ebc7b10f961d743ee85891349) (ReplayFast.packedGroup 6 0x26b4097815703b618a431a411f81fa26f201bc13b06c606d440285b305fe1e8c3d0895b091a08543e9817709ee18d42f885850eee00dc0d581ad07fe047c1ad8c6082ef20140da85b305fe08543e983630f42256c246813b142e29c427e877b006e0ffc2c2817902e605dc1e4815f07d2051c4c3854886c70d9c17f408d8be22c1a01bc1ad006e023217fc79f05fd0c6e40281b50b661f4a0dac79f03690b1611e89b8836b201455381b502760d3c28882c485ff04ec1a788050f42269c162c9810ac906d60da87a10f4626f440286f90fa61e8c1b3904f058a16243cf82ff12760c6607e85231386104c4db42ff900a170c77e42eb8826106420d88c4858b0cac48241fd8c7a1b6c32b416581fa05920dac7a3036a120465f41b58e121d3a09dc1b50f4604ec2f78668827707f409d88050cc2244c3f741fd836a1c2409d83190b660d8465f41b582760d9c09d87a1100a0b140da820b05d619840fe85f70eee1cca175c2c5100a04ec0da820b09b61e8c18c85bf197d0b1609d84fd0f3220143f785f70589085e2d98cbe83fb285c33086390be615a20dac31b18f104ee402821705fe1e8409d85bf0f3e13c424181fd15320bac0e687750be61c7c244820901621e1c225904f1d121a0c0f18a9f0c761f540da890b14261d4c50a41b592a626a400f413b86c60bfc3d082170632201465e8019001e005c4ab89b50812102c09d85d10be617dc70681b5176215f41f341b589ee0bac0da43e785fe21ea175c74305d61e0a09dc1fd100a22b418c8a1706c604ec3d089b5001e006400b840b197a255c10b87eb0a7e1d0c54e81eb11722ec20fec217100a07f21b1c217100a0d8a17fc2170632201438482ff154232f42f781fc85ff0bfc1f387090da2085c18c85610ae60064007801717621e845ec88f88ae720142f787a1134e2f643b44561863215cc00c800f002e255c205840487cf1c243818217063220147a783638bde16cc0fec63301ae07f217fc7090632201445685ef0032003c00b840b0e81085e18c8a170ea2085c2f985ef0f3e0d8c384870b1752006400780171c1a255c20585630aba2ec41f382ff0e810d8e40282170c321f4a10bc319100a285c456821709e213f427b86250f3e0d8c2b085550ed21fbc3f5871f0e8602c40e885870276383436b8f4e85ff04ec17f8f4e8ac320142b0871f0fd5158640282170c4a1e7c45684f7015213c418c8a17133a287c50c8cbd141a18ec4d485611429267640288ad042e13dc054862509e20c644ab8561042e2014312862b142e1e840af42178aca2a8c40288ad0632285c4ce8007209e158c2aa82170ed218d426d85bf153a04ec45cc68f11721e7c7a7499d95460c644028aa90aba085c4ce863495530c644028aa90f4226743e94aa99546028c40283190e121c2c4ab84db109e0e3c49d4aa78f42269a551c319154616cc2df874f8032003c00b874e954720140fe8634954316cc2df8cbc8633201418c4a9f94ae283217fc41305fd2a762d985bf1c192a6640287090b7e1e0c24182eb0ee927261b589c8952b02a42a44a8f862209341674a2b92c2272a470c24d1455215e1328a1e8237046c49d45e58662179446a8857116a05a436288e0951b138447b462789ee189a4cfc99f069d083e107893a874311141d04a8981661d8a4fdc9fb03861b02542c5890b4214ac08ac11512752a0e72184c482b313140ac4a8183ee390c0ae4a7f87ca24ea3e3c5590f8d28f62de893a939b085449d4977939a0f044d749658fca0ffa49dc93b12ca25da4b8c80d0416264a4b6c6b303dd25963d4896484f325c413c8a3c82ff0dec1be829b02fe05ec058896d0622020416c44a1956e16ac2508e7694ef111c35f47c78a7a01bc331813d0f8d28d63d986d516a104e609c894e93bf1efc51a47c18f121f044ef865892d70c84482493b94ee25ac003893b06ca259253ec397112220f253dc6870c76328432a87af08ca144c05683330f2929e60f288de94ef0d844b24a7585f20822539c7851e1a02cc27f4a718c7218d42f68568808b13c40224a6f901a152c2d885ed0c66082c29f8987815219d209ac135130d29b627a85c894d7257c0038a9294af252c0038a5694d30a7405843b3903e0eca533c4fb18752996072883a92af00644ab42a185421b3a531ca3b118606840b8831510e9294e1988da11ac903e628480f90a3929463068766949f009c67b88a51c2529364e889dd000e25020f1c1e31515292620d80ff17a1255e00b800f12a31d2c48e48b98c7622e20f1c9571431026e0f1809a8753254404d42b185620ea2405c80b0135205640a809a948b0ac474f496992d2026a4cac9950135260e4c1809a8317062c04d4a439486026a0c7c18f013525c64b8809a81a3034404d48cd919a026a35ac6b50135005600a809a86230c4404d411f8562047a320c64101351bf637e809a8d3f1a7c04d46a58d4a026a353c6a70135004e009809a8d331a6404d419b8336026a51fc2b11e3128f6642809a81ab035404d406185620182182c305013528ae515809a901f203c04d407780ee026a51dcedb013528e677d809a8f2f1e5c04d43e385620f8a51bd03301351af635e809a87070ac41c14a339f86026a514c2b11f09289e626809a906b20d404d43e587ca026a01ac0350135281e6fd809a93ab3c9c04d49bb990e))) (q (q (ReplayFast.packedGroup 6 0x5c43cf837d0002023e3cd834e810b007c00380a30f3e00041a7879b00f30dec41482a511f9017604a89cb0f3e0172032c09503fd017605880cd00fe01f400f8007127e02544e5800113860d3c02e8cbf0c8e3ba442a8179137e0e7407a8e5d07022f845e78235136e019400d83070dc61a4452883f280cb1fd4243405d803e001c000834f007a02c403f84391386033c06480cd00fa24fc4268073012a272c03c801b00ba28b41bd8381135a0e740ba819d11fa087c032405d803e001c49f82a91cba017203cc4990fea19a478440658d72007c04a89cb000e24fc47f89b3060e17845cc869107e61d7c3b389b70e3e183430586cf00ca26fc5ed808f0836279c40e89e5068101962ac81610f9a14ec3f5405d8932007c0038001069e270c01e80951396061c49f88ff13660a3436682a911fa03747f481750c0226fc51f87eb0a0a16243fa851d0a360c5400d802b10920c1c371882304760b0201ec01f000e24fc04a89cb0222215401e808500f232fc3cf8001069e1e6c1be837b02e20c4a01ec0951396007c003803d007f03c41a7403d803e001c49f8111012a272c0718855001a00f40d8879f041a21344e1879b06f6232415387ed197e1fd400d8b990d2226dc0328427007e08e467b835d0212306a01ec0951396038c006803d145a23243e78ea8807b02544e580e3001a00f41bd88c90f9e1fb201ec9ad012a272c7b48589003e001c49f81111f2e038c42a801d030e0e743cd805d007a00fc206852317b6146c3c9850913120d2c0818fc5026d00f600f8007127e01744d686b9001a002c04a89cb047200f412989c30212223c00d89b70fea19a43fe8754821323fc4d983070dc632dc3488767174219744db84d313ce14f4328847281c7007c003893f0222020c3cf8f9700020d3c068884d03463da4380855e812b007c0038dd507260e4449d893f07ca397408488fd0106038c7cb8255012a0f2c368855e84ab16643d9823116a2270c36a86bd0035042649f88ff127616647f4818b062a26fc1a788450f621d5c2ec88ea81c7007c2cc81e113860e4c49d8007127e37541c883e51cba020c5198f97136e1af4469801b07e21b945024095872624ec00f8007127e37541c883e51cba23fc2cc8d75107a212c084831511fa020c7cb80e305b6025442681b081c7020c7c189311056185c1f98f8109a60bf41a780d1064502566ea8391072624ec1f2801f000e16646ba883d10960c5447e8109116a235449f8e5d0f86025c16d825501c60b0c00d80950c1d0c5649f893b01ba3fa449389be81c721340418f97035202c418a817914da3e9204ac5d1000e16643e187ad07d61d4404a8817069e17ac3f78be1124e0f5c07180df0e6d0b0e1c9893b003e001c49f8dd507220f9472e884d09a6182c609834f031623f40418f9701620c7c7d24255803e16646ba8dd507220e4c49d883d02123e0c003893f0f86185c1f9830305ba006c4aa835d089a26b452d834913861e4c5684109803e001c49f83e51cba23fc1ce83ef1dd2230c30b8613197e134c0e180891f2e042416d83ad074e213451380b1069e26b40d1848b145a12cc02e8fa5058600fa084c82b195e02cc00d80b1053620d200fc991003d034614d84ea803f007c379409b849a00fa00fc01f1bf2034412a87ad0f86269c1f58817137a026c1bd831b1dd226142e08814813726f4084834f0f360f641ed83931276205452183e5042601f42da85c10136261454788f881a3269c4de87c302120d3c3ff839312760e1c4fb881509861e6c193807d01a2160c4c1887489870f9440a882918a20df447c85c902e21e5a084c99107d637e43e182650f5a1f544d388110ea2204c084825484e30a8c36741098036269c3ff834f006e2a4c3d889bd02121b443e583930b1209c2084c9bd0036269c3ff834f0986006c4de814d0c4e24ec01b81088c4f20542da85c114c6255a312c7ff069d17a62a68531121e11142f485d1024618540ad84d3188917ce27b86270f02369c1a745f18be60d3a2afc311147106262af818881c3162c07041b58b461bc43e540e98f62203427e821b12f603a41ce86350fbe162438f8c770da206d22decee912750b5e1bd82d705a203343cd45b98d2602b432e8cf7125116de0d8893a87eb0e743b183f514ce1f7a2b9c807064a1c2c26d819b016224b44ed42918db60a422b0c5510bda18da26dc4fb1ec113362668df315710ff627d8a2287d316e449d43e78f6236ca1b1c5bd06370e4c49d42ff8b6e24ea17ac29b0416004a10aca6b144106d627e832f0f0505de14e86ce8277285c3a8880d10ae2a9201bc2ff006e082c33a8805036a16cc3e986d102ee1e8c3d0879f07cd00de40281b50b661f4c3688177006e111c3d08a1706c615a43d1879f0c721de43b683e7095d00de0bb813b06c606d440285b305fe17b42c3803709fa0c6c3bd87790eda085458685430c56276c17a43e79386269c5ec89b685eb0ffc0e883e905ea2a5425b403787ce285c4028177036a16cc3d0836314e2076c2f680371276413c2a387a3023e055c09186e087cf0bfc50b880502ee06d42d987a106c629c42f6858711e202a41ad83fc8303270c78289b682ef06d42d9880509ee05dc2f6818082ef05dc10ac35b05fd05de3d187a1137a13dc0da88050b661e8c3d08363209e00dc49d811f2032) (ReplayFast.packedGroup 6 0x61c08e41a9835224ea0d6c1ad127506be0d7893a835706ac49d4207840e24ea109c21312750f6e2e1893a87b3170449d43d78b6a24ea101c20312750816102893a80fb01f449d41a5834a24ea0d3c1a71275020e041893a8223044449d4119823224ea08bc11712750846108893a841b083449d4107820e24ea087c10f12750436086893a8227044c49d407f80fe24ea044c08912750f462e2893a879f171c49d417982f224ea0d0c1a1127505ce0b9893a82e305c449d4199833224ea0bac17512750f363ea8606878f1f5440943a98faa20421d3c7d50c050e8e3ea8454873f1f543a643858faa18121a7c7f3069d0e0e3f5834e86e31fbc1a743538fda0d3a1a0c7f1069d0cb62fb834e8647200c1a7431b8aae0d3a18ac5fd069d0c4e3a3834e86170f641a7430587b60d3a181c3d1069d0bf61e7834e85c717e41a742dd8bfe0d3a16bc57f069d0b0e1e3834e854f0f341a742a58e860d3a148c73b069d09ee244834e84f31fa41a7426787ae0d3a12ac801069d08de3fc834e825b3cf409642018d1227ca0ffcd1b11b107ce3ab88ea83d714c42f941e79a3611fa0f0cd7513f9070667582008013002401b41bb8c7611920dcc3bb16bd057e50b815e83633f945b541a3848609e20cec5a303c1062e3df829082fb1a5c5fb417b880225e20b0c6930fb105162b181ea827b141c5014137804a25ca092c3bd03750426196896c82070cac39940f18ac606e206ac32101a9038e03d830481bb0cb43aa40d98f220d4a068ca171eb5033632484cc81931aa425440c192ce2722052c6f9110d028e12982e28143260400f4095819e11d2043c01f142502165108081806e006a03bc84f1275019638f8c8b069d012e2f7834e807f05142fa8542807b285c4ae40318f420002015c7f7069d000604a801f000e272c00089af0056174401e801b006200fa01ec007127e0d744d6839f06620d241a583851f4600f416e88a513da37f201ec1c111fe26cc00388470b16165c304879f07e6270c185883911be214c7fa89de805700f404a89cb000226bc00f8007127e0d744d68385073e0cc41a4834b11fe26cc4bb804b00363e8c0158303108e1e7c4e1806507e223fc003893f06ba26b41cf833113660e141a58303108e162c0608d250c2a37d43ad89b712721034289864313be04948084065873e0cc41a4863b04ba0fc430a875b1d161954232823f0a32144c43589070f29012e1c2839f0e1601dc3fa80d90b12097c423402b800e24fc1ae89ad073e0fcc198834b070a23fc4d98d251f4600ac498804b108d00ae7d18007127e0d744d6839f07e602041988349069623fc4d989ed04b61d943af879f0c1a01944e186650a3a146c01580df0c96194c3e087948103079c1d183f280cb1b4c7dc404b8c1a24943b286bb0ecd00f61c18001807a24ec1c7801f007a24ec2cd83eb012a272c58985d1000e0194000834f0062006c76c89b703e6270c34880850142185c269893f00961f3c3e68079010e0e741eb87e707e60ea417e875b010232fc2c383790ff6090c16b4081810212fc1b882d8810f00c44dd837d06f61fcc47e87fb05460d7c09e8cbf137e020444a84be80f3028418880a2809702544e5801f007a24ec58985d1000e0194000834f00620214050807903e61fbc3f5839d07ae0fcc4d682fd010e1ad434f804b0e261f4465f858706f21fec03d8a8e8097007c01e893b0b3602544e58b130ba2001c0328001069e00c400d8ed9136e01e43f580870a7a1a7c49f80850142012c0f98ab313861a4430b84d311fe26cc3e980a311fa37fc09e8473137e179c62c8a4e814701ec12682d8810f1cfc26e848f0fa500c63fa8030810b02544e5801f000e0194000834f010a1fd41334085812a272c00f800700ca00041a7879b137601e4058803d1276166c0f9861709a62c4c2e8801b1db226dc1bd837d0fde0a8c0bd817d11fa32fc0438713084e1f3c25f4079803e001c032800100bb03441a7403d812a272c3cf803d003e001c49f8001069e021402e83d900f102161f2818b11f9017600f800700020d3c05183d7135a0e7404a89cb127e0214050805d109a3c0c4e1803d014a10e465f80dd01c61be406680c881c7007c0038001069e1b3c33b871f0e76126c455801a81bb0de4154857881931ae402e803d003e02544e588ff13661b4437c8b430d96006c0ba830717321a441f988fd136e1d9c306821f09a6136406d8109047208f411b89fd04b209a413d864f18a619ba052c01f000e24fc42689c3012a272c47f89b30b8e3dc407a8e5d19ea032436887091e0e006c4db83070d220fcc4f488ab0ece183458d871f17c2194413484ce814702544e5801f000e24fc000834f010a01744268f03007a0dec41488fd07ca0aa40528cbf036203d405180c8819b006c0258b99136d032600f800700020d3c4e1809513961f4c3fa801b0dc62e6434889b71cda13bc67740a38146007c04a89cb000e24fc426805d06f600f441488fd055202940d880f519ea3c0c65f83e5138623fc4d986d10e123a5400d8307173226dc1ae8c1b0c8627a44f740a3803e02544e58007127e213402e837b007a00041a7882911fa0aa405281b101ea3c0c65f80850142270c30089bf179e2cfc4db840d09de12fc3e687ee810b02c43cd877080bb00f400f8007012a272c042805d0142)) (q (ReplayFast.packedGroup 6 0x3c368858918ee010400785b107ae08542c080371442029c10c87e2814f003c368858918ee01041eb85b101a21b442c480370a4a05041c78367144101062d8800f0da2162401b8041093a31dc052c3611395010663b8a92803f0ac400786d10b1231dc01b804113950066003801e801f00dc31280a5001e0a9405385810b620f5c0a2848d0c4a003c15280a5014e16040a283d70b62010427b89b1003215844d38589137e11f449f40a7801e010436484b9197d003e3128339014a13dc312800f014e1e14069832f0eee0bbc196834081a71bec052803709ee189422a832d06820c1403040a78d66029200cc20b05fa0aaa007c037014e029431284b90e361acc00c8017001e102450d84f70f0a11bc19285630171029e05284f70c4a12e437b86a9067a286c00c80170f0a102423784730c32158c069834105de02e2052c625097204ec37b81d904a2075470680a70149075600b8a1b0be214fc2a485550682075405c82a7028d029e09d86f7097209445d880371abe029c0ec81410c4a141452a83910716174465e84311b51029e09d80370ea2029c06685b11525029e25c813b0dee050412889b5072a28f2052c0a7014909460ec85810559076601b80411396010409d86f7028212e42688cbe8277076409d8041138504ee0ec82611516296431284fb152e04ec2be85d10559076631280d10a6209440ec45318a6226dc01b82610a661bec06885310b121b44292836113ad14ce2988625097214cc19c8bb08a6714c402089b68a63098431285310826269a298c6d10b1236c44d3452594c22ac45498695082636c227dc5f10705098651e85b10972098437d84fb140d076613d81d889f70e4c65f83611979098651e803704c20e54558443185860d02130ca3d006e12e438d86b90d920e5431280d10da200dc3a88933149629840ec80a90c7613d454d8bf3087a26a4650822105ce1cd411e88e510de207c130850d086113d62f884e8827718940ec40d1806e285c55e813b01a2136c1c88a1e8277285c09d885709b70d844e4413b8b0204ec1c18041139113461ca83d689630b0c1b842ab901a1874155820a80830d841b28040842b02841c7814080831b243b584b90da2162401b80b90b620f5c02082150726251407e8e6e893b11c40038426891b0e4c535448b8142109e63b8a20867316041c142ef86060bf405842b18d6613dc4068b2083b3151c1c183530c3607644be41818302269a052c625133e0292156c62507050aae152834084fb2c944e540b992ae32f2055c807001209ec1a983030eee0bf405881ef070602ac1718447084d02ae403800904f60d4c181877705fa02c4055887f1436109a055c70909ea1e0a052ca1b095d002e24c80ab055a02e2004c49d0012111401b87a306b6266c4e4400986ce127429884b104fa1e8450b8037093a14c4403879f0012123425780a50eda08d42b384b109321c2c4cc86bf0656173438f856f089a1d442398e950596002c43b85490ba216142fd8381016202cc06d81db1a1a1f7430a84d10f722552052c009100e00dc2da87d30a4a162426980a50c2d08d62378e7f08ed02960f6904e801312742988807046a0aac004873d05dd002611a87a1093a14c4403848b0bce2e8c50d86f9014a136c19c800905620c92245c2350556127429888070cfa0bbe2e18016846b12744038531091608d433e82ee846b14c411a85e7014a2e8c00c448b893a14c4257849d100e154c177c5c300310aae3d0849d100e14c424582ab0cfa1712155c531100e14cc27d84ed001e154c37c80a500121dfc17782ab064914ce298880711de14cc00745c5801e170e27685338e121492245c49d100e285c24b840b08122454245853304ae173435f874906561f1c05888770a9207640e683fe8a6714cc01b41d7912e075c48745339c1a008435f8cde893b1e8424e44c7893205e438e8871070208441568cff035512760e384c7006e2bb440389a7093a1e7c3d189c3179a16d43688f06898f201c4d38aed093a1e7c26387a30181131e01b856f100e1d4426385b50f461b446a988ff1366104c2a3865d1b36195401487890f1e14cc28d8597124a101c394883301ee22a42218f72898f0fac07e84c68b83398c63545b587d21f4a24ec87f0f461272292c547178d12763cf849c89770f3c3e9449d939223fc4d989bd197e26dc4e18669093a201c3e9858909760f3c447852504720c9416c41ef8a6207ba2bfc40f11bd15e6003801f0d3e1e8451441df9432104c6068a1f0dbe1a54504890b10c219543c781df0abf2ccc4a2455984f622622abc2f506f514ee03e81ac8a13174409186a2816f14c405b44ef822a28f429544eb8f52272226ec71f0ba20e0a1d3c54503af075c1d344cf82ea2432266c71f0681130e0ba8a3a897f17441b843e584b23d0a178c2e3093501b603684f900fa036a046c4bf06fa0e04178808d12de02241ec83e5035902361eb8587011a3d1402544bf82e205d40bc8311002a2434033808311c202c410984f901b512ce04482d88953045c086890c89370e0c358837088bf054422f448f887611147978a14891305c41be44878c66035c23fc207016111d638f838288cb084c1eb863488ab1ff471c44398df62652213c547095d1006152835287cb084c3b741879dce24e2045c1870115060e0c38182823b) (q (ReplayFast.packedGroup 6 0x13dc2e2890480d302444d7403d80d2021c00380e7007a0e4c00380e7128e24fc125824100360e1c19089430bee084c03e852f05b2295c36884648483001c07389470dbe0e1c232894314ae17dc109831f00d900f6003803c80d3021c596900507260d94120801b00d20e1c2fb89ae80d30c84107807d00d20e62120c6df0d223b9c1c389af08ca26dc048c20f0912017418880b100fa13e4617403b8076023e1ab89b08077303c606816701220db401d839500bf1e8c510403b981a059c1b681e30122251417689d1010e144c504890b00be00ac3128a2100361bb4348819d00c2065c2c48591048a103420d8519011e28540978c9d0076070423487251d91023e1768691141a17c42a8808f0c620b240ed848f02ae057431d8ac902562a0a047c5f109a613e43ae871f011e0d3a0cbc19d0dda33046d8833704621f2c20d823b0f6a253a02fc7a303c602440b3894513a2021c2898a0d1442017c50a86ed071632744f585d106e20e74185830517ea02c43c6821309f226843e5405f8be215440cb824100bd065e10981968a270bb448580a7090f104c34a86ed10c23e447838db10caa08f4440447f8d22006a068c20f01a1116601b802b0be2155430184fb06e216fc17c845915d21dca120c5f109f617bc1b841bf8f42021a048c091014f15945104091981e0242046c08d1419024604380910b4e078c0538625003611fc0b3c3651361029e4d880870122169c0f18487143a040450684f712d60d9405386fb0e1a251465e80fd00962f843178551142904062d384130202251407e852282030bb434a85a708262f6c504890b029a059c232851b0a46248407c86d90dd61e4c0808517048222d411081be890f26c404380910b4e078c1b2847f928a0dce07e86048123021c0f180910c4a006c0ef8a0d05da1a4436f80871412242c4d88365128a17cc0ce859106ae293404689eb0f6e0cc4122851313be0bac075812706e60d2a122c6910dbe274c467865483cf09ec353409183c6079c50e8b391362024450686b309ee25ac3c280a704890246043841305da1a541b289451412242c23286eb0f922f6c50a85f110c2330413a851b06e20244056879306ae0e7411083491499119620986951b6221842d185fc848b1bec38682a5197a012c232847f0c69079e04382ed1412078c0ef86df0d2228344d885f306ae0234122808706ca29345068365128a2824485808d13d6121c0f38c9c890f16241768a091216285453d85f10aa213ec16b848683cf14141988287146236644ef863b144a079a30cc413179e064c5ed460b852213ea163c439058e02e2303c70d0171181636f8e6e8bcf179c1b84603805617c427d863314ea0dc2300c9af00ba1224058807d042614ec2db81190bf517fe07a85b68bfb104c34a8f070cba19546cd80290c7e206c431823e8bf729fc2fcc17511f917de02e848901611306244805d098216da2f9ce1b0f9608c420c87b50f6e29f22f7c2f90bcf0c1405845e1861610020f7c25503de0ce22e3c6d102051716053862e8afb0b0c1bd420d85de0d4a101c20d040615f22e1c2671185161610882050afb0174058403380fa16dc0d4817902ea172446d8033053e2842068ca3d0aba045406841e383c6270a2b5c6c90d1915860bc856103590b3638984b2835b05e429d81ad0ec60b341bf4561842221c218ac2c30b790abe00682af151d0a7618a85850fca14ec17783fe834f0c944d282d105b20a740d281a7034201f404180b107fe310424b453387b61f4a00fc01f0c71078e0f18361143114c631a80a70f0514963d8858d0baa104228ec3d1011216da001c003000a04120f4c1c11a22055a0b8c7b110563f8446e877c80230e34008416d8d161c9c50540b590e205c405840118f62169c07e8c770daa1b940ee80110a3a342441e81e910ba05740b680b5032913be097834c899b174426644d1842202c20f1c7a907d6078a244c3050911078e1b281e2898301f405844b9873a0d4a256c9b713921a3c21e8de7025e12361ad89ac886b26b449f812f0a7110c61ce8c130ba218cc31a854b0aba13f44df893f07921d8c4d68869135d057e4de8589138e02040af89cb0b4e2732213c9c90862324400d89cb11fe26cc21389b70d1e10f462b8eb70fc21c7c3968731086a270c31d804f1722103420989bd0aba13bc1c98b30886b1aac1b389b10722203c19081411ecd10c65b480370861013e2f185df18da20ac375804f11d110c6648801a884f14b422589c91922006c2028021078910463ab84c0870b134c3058820867b07b4309433985de086209fc555065a04fa197c00f0e2d0ab62f883708557297400d8aaf0d26297a130c2e30ad509461ce84be80f710fc5f4403380f612e4256803305b1086613d825506a5044604181110b6d085651e854b139a07565f685b6827704ec0ea89ca81a3034427741d9873a0eac38789ac82930e741d589ad06ba09bc387837d0cfe05220eac7a10141051624f817a82771ea405040d3856e224a068c4350b6d033631f84c9069501061348dbe803f003c31b87830b020e1413c400f806e1d440078041014e0334503801f144202841c78a3c803f007c01b8041014e1d4406680d1140e1b442c48525147a029401b838f1441029e00786d10821010600786d10b1200dc2d883d7042a010440684268083) (ReplayFast.packedGroup 6 0x13743ae4027804e27fc013895f00760514109801e804f051400f81e3004e00ac019803b037a0e4c343801b06ca0e1c08b89af07a20bfc04dc6a5197d00ce01581bd07260d9404d86d100360e1c4d7811707a20bfc0198cbe81371444248839306ca0e1c08a809b0b12045e08a8117135d026e70d840d1baa17dc101807d01c617ec0d4402b8076000401586d10496006c190838707260d944a182d900fa17da015c03b010e1664000801b0426251c0ce8465070e0f2c1188943072617dc01580b303b6255430b4033852209c2013c145003e078c01d809b037a026c47989470dbe021c00085990c0a03d40ce838716a20f2c1188357004e250c1c9878d116a25042fb8989063e00cc0a5883683031ea4043409b842606041c98365022a26dc1c3806f135e060c53f83d105fe32fc29484c31476125c0d0809a83030e4c1b28115070e05844d783f10301084e1b28000828b28842af8c0f0289082636f83cb0d22386c19b8231005a05ec06b84d903ee07940d7c9350ecd068e26f86df07961a4430b8e1b046207dc0f2857e828b007c0f18087034605140f680fd0b32057482080251e01051617680871362006c0a2868306ae1a1c18789d104f6283424784ae828b021c59c89b10496006c2cc8a09121617cc0ce8cc104621b441ab82d905a2274403e828d0bee27ac3db833114a606bc0a28505193a2f6c2e982ea828b283419887b705da282450a81450c760a1c28388b5107a229c471885d087e05a45f488b106ed06be17680870b3208c40ce814d181a2824485844d0826223c5e582750ada21845ed81e10c9a22d450a8221114e0d34718844308bd068e2cc81e306e61b7c1768691141217ca0c1c115022d06065ef8589022d052e0ed88a4828b09ec12b411d84ce16f208bc2030981044e0bc81ae821b043c08c874a81af0f2c30b8231028a386a067c3cb066e197432b859d0c7a01e64ba885080eb05e465f402b8bee29fc1938033021a045c089891c803f00ac191801f00ea0ab41b087a106ce413c1ad89bd135a26fc25f8c9c80eb00ac1b0801f064601e41b3904f06b600dc1ce82c307ee033c3e980750be213ec31a86c90411033e01582c3003e01e41ed83891c8901e600f802b06ce413c1b48361006e0c8c3d0814b0be20ab4161830305de0bf41fb80790fa6035c31a86d10e02154406782ab055e03cc08f818081e714ec67d85b680f30c8c0a582ad05de0c0c161839d0be21e841b3835b06c20f6c2d985bf1c8a04740c187d100f2306c198834b024632fc2a480f30346102a0a5c32306c2052c009820b04261f4c389870106e2012c65f42138646085c1a083130425052e19187a106ce413c1ad836906c20b0c18182ef07ee052c1538e45023a09e410d836706461e841b0836905860bbc1fb82a7023a0d6c181814b0b66060c109870100f203cc0d1849684f30bbc18182c3073a0c8c025827903060a843e987130e0225a45488e0c85431f44079807904260a8424b42a787b60b7c10dc0d7080618d210bc323065a18744b242138b7e085a104cf8f0e31071e23f81e2803f007c052802a833f0c740b9401f803e00ac0c28307030a0e540e34185864605cc3b0832d0425007e00f802b05860c1a00fc02b0586007c1b08304803f0be401582ef04360c0c3b082fd054e0b0c104832300fa007c0c284fd0c1618d40078882830b00ac191820906060bbc17c821b0ec2078c00d86910dbe061426984750eb9061603e863501b60f6414082d9059e1b2c38a401f86c21d841b3807d04360e743d6818509fa14bc00f8635147a15a20c2c07d0ec2078c00d86df127e0c2c3e585890a7616dc07781850932067c441430b8f1a1edc6eb8bf513f10be601582c305f20c1e1c68e4485f300ac104836105de086c16187ad05f20c161c589ae85f30b7c51e87aa85bf01f429d82df0b6d084e19183708413136c01541c78646155a01dc03b139105ce4e683fe82df0c6c1a9413f8b76120a09ac3230586004a01dc79d06ca2572015c02b0f4200ea02ec7a9078900ee01589ff007600ac02e80f18f52258202ec393147a1ea41c38600807b09bc25b402b8076021c003803d209e017401585550c060e3c1ed402b807a078c078805d0076021c003904f1dd600dc00d8691060e1b8c003904f00561d9c26981350ac6406409f820f07b618e209fc69111561c7c18384b902dd04d601b801b0056406448f8aed0d2222ac38f83070dc61d9c00384130c32138c32a879106a604d44f6839d125e0fca078c1c70079017601e803b010e001c827835d007a00ec0f180870426001c827805d005615542f884fb06e20be4104863709a61c7c296803700361a443ae86d102e603c4058813f06ca10ec5f4865082e700ac2aa85f109f60dc417c82090c6e180c2df85b3187e00dc22c85010f46005403c88fc80bb00ec043803d000e413c0b987a30076021c003803d209e078c80c861915da00ac18280f100563edc02e85e6860b00f40f1803b010e001c82790190c322bb42e8832d1be20c4421d830500ba3e7a182c06f0ac6082405884f908f60b2c6174173806e00ac1b283db0fa61c043898173197d084e0038b2d209d05ce025858702f205cc1c1837109360b5c1f0403d8076084c043803d000e0e440734213842600f2120c3651455084e1ac803a807b078c01e803a8123))))) (q (q (q (ReplayFast.packedGroup 6 0x7344d7833102121b443e486d90dd6079c06e89b7028a2d3c11c82d900fa0bbc07c83ff054a05620a2c41702c20ffc0ed86170c261384227820081bb0c9412a80dd031e0bbc26983ff03b6185a084c36b029a0c941ad81cd135e27244d68d9906621edc12a88ff16a20f2c3e589bd0b1216740a2844d0d2a05f411c818b03b6081410883f7021202c431d82db054a19543ca80f9068210340ca870d0df603d465f82610a5506560ae815700ae04bc09388391075062e192825500260e74177807d0a7631ec167417d8d2a328432b865d0a8e09ec31e863f12520f9425b4145939226dc0a2863b0d0e32840dd86550f2a107445188a110d608fc002825d09de20ea0b7c19906fd03e63c1877f09fe0a0c25940d7804e00ee1b3893e804b035c01240319cd2195c5dc8406804b3b044e5803b042627244de802706b6007c2cd802703c6009449f811f03da11f475d833d02ae26fc28489b6804b166c11b863b0d0e06346ba80f9127e26b408f81ed08fa057475d8cdd03ba2cd467a80250f2600c40b0881d06a60974646403b939200ec4e54161873a265c1774159840a02c20a2c27b064a07ba09bcd51097632fa01dc0270056007c0f18213007602ac0e389bd06b626b411b835b026e16246ba83cf07d202ac00d893f197e06840b7831b135e0e7418183830662366454883490686047608e82591f6904de4d682370fa61b4477387010e2624fc65f8145062a26dc4d78137137e2a441288c9c8077007c10980270056078c4de835b135a00ec3a88687046e0c740ac85890fa205842e8860f0c26134c0ed801305de01f406d828105b1058631d823707060dc41af82ef00fa27520acc2370d0e1eb431d803b0ea21f4c36887130e022f6432a849b081a17440ac8c9d197e0b8c4df41599eaa252c14e82e30422112c2b38503059100ee18e823700361c2c4ad821b039a00ec441807d034a0bbc009403b863a00ea09bc2e30956052a01dc1a705223bb2015c0d7007600ac10b4061824604bc44b89be8077007c4e4802b1396078c0138061138e071c37689b311fe0fac1b3893f07160f2c37489af05860d6c4d6803b09be05843ae80470e3e068c1a7859d056e17440fe8a791be900ee10186ed0dd20f2c1c5815502ca08ec11e82b70ece136401d809705ce3d0c69d403b8ece136426481591b0204dc01d416584061bb437483cb118e07f40678139017a22d40f28047106d0556376875d057a04e619b860d019d027e10284d080c300ac4e5802702c60c12015c9c9013e009c00f81e30156071c11b87a1134e02ac4e386e3136623fc1b3835b127e26b4030823b047a04e4209802b0ce605540be41398dc61ba44d988ff136e14f408b80471d92136438f82e70e4a1a347a18139137d018637186e91cd23e4432e8657149218fc0308ec905ce0ba456640618992065c030834b036e14640e186128213084419c409f813e035e1b08026813f084c013801f03c62724343810911fe26cc49f89cb0dda262c1ca838b047208ec11e89af02c6006c374835b135a006c0f186870c76195400f87ad004e0fac5648909013e05640d981e51b021d8406b8053089a11442248af9199505661df81b1106d035e06b815b0b3a04da04fc6870c76027c0ac416386560732084c02706b6007c4e4821303c6009c084893f03da08dc4d6818b0da205944d782c306fa1e843e98163023e162415f819482cb26cc6cc87c503da166c75d815301fa2cd40b2815d083608ac018418b83c6007c0138213139204244d6893f03da26cc47f8237194208ec11e87a1134e047c2cd8ebb02a603e467a815d03ba20740184109846e1a1c31d88ff136624fc1ad89ad0212006c3718e8b0dd206ec11d87a1134e2f640ac41098656062c0e68109135d062e11b87a1134e0cac4d988ff0da2398c1208cc10d6626dc7e48413027a0b12084c2370f42269c195868706b626b44d988ff0c76328432a8bd9047608f42068419136e1acc12086690ade062c1a9810905dd062e31d871f0eda2fa40c5843b129e11cc0298826848308dc25d85b50efe0a4465f41cd84aa0b0c2f083ff06e20734268421b846e0bf42004217872a272a109c367004d00c641788d500b617ac05f8610804f009c0188564822f132408b4197898a27620accac91212045e0308e23105e20dc02d8d8080c3115c0ac403b8aee0f7402d4031804e1e8c01d801f0062009e0138061022e085a030c213003600ec013801f03c6059c4d887a9010e28844a289b100c2065c0e8c35713a1065e2cc86ed1412242c5a884870f1628340cb86b30a361a1c206848f0ab21cf43a4826d133202c41bd81d10701084e01381170426085e51483910f5229aa109c1170076007c0138a21128a26c43d48a091216078c3488087040716640cb41bf8a7a23b208bc241004d00ee176802707220872013c117004e00ec00381be834329fc0c184c3092d060e041824d116d00ee01387a1004e045c00f803b0f4600020a5c2e30d450516209813d1b62165c2fe411d8d22104c26f813d02fa116c02b8443108222a44ac8046822f159401340e39b42176c5c94033883236c2013c027028a00cc4e58007030100ce0a28027000e021c1c987a9006626b44218a7f0bee099c08e810d0b860df465f85fb085a038a019c007010e05343d48a17067e0db2015c4df1bea) (ReplayFast.packedGroup 6 0x77a055c109022e1ea400f8471015600ac3d8802701ae078c371808701420e544858a0d18ee06742c88059048a14640ac835702bf11c452681e9025e05ac50a4159803e00ac06b81e3004e283c0b6411786ca04264b0802a8157007c01587b1004e078c3718b510302258202cc027003e035c3a881c700b2078a019c027003e035c3a881c703c61b8c33c402b80560d8401940598e563b22019c01f015600ae00f813b005626c44e58033136623fc3e28809089a009c00f80d70ea2071c0f186e3082636c42c48e6d139e195407a89cd0f1216dc0d580950c6a17440e987e10ec22bd2019c9b311fe1f14013801f0ea2035c0e384df03c61b8c3ae87230dd22d24070803308263c1c11d823d0e52253c231883101ee0162015c02b02bd016e00f80d703c6009c3a881c70dc61c9c31d8ca10ebe04243ae402b803e04ec4d8848d0a22007c09d89b1136e272c4d988ff022e009c06b8751038e078c3718b3101ce056429e817d047608f401589bf025e28946148c0b0882390c757805a8057009c00f80d70ea2071c0f186e30aa21114346802b0e3e12043ae84d3046905f647f89b302b2035c013801f03c626dc3a881c70dc6231c73486570c7e05ac4df8bf509de04bc1dd846b185105ae2a888c082b3035c013801f03c61d440e386e30e4e18ec65081bb15921d7c3ae865504760c2424f84e71212065c45f83bd0361045e08b848d02b1045e00f813b022e057e76089bc822f007c06b80270ea2071c0f186e300663b9c37488ff01c2057c11d823d166624fc0e2839b022d057e06b81e3004e1b8c3a881c7003e3b9c07086e90066231c67b88bb1a12025c4914159803e04ec4d8414591ce304a084c655047a0c2411640f98f620e843ef40d7803e099405bc4db05d900ae346856b11da0bdc1cf40278036035c0848a17003e215c01381450056078c003890b090e2832013c027030200ac00f87b103c61bb4149802706ae051400380f902be154450a8505016e18b400f802b0f86078c376851102b205f4359890b141211340a687b1004e29340b5848b025e177c2f185a3091e14dc39c844107761f6c45381c1116a289431e828f0d8d05f60a685890939057e01380f900561f0c0f186ed003e1ec40a2815902bd05ae0038511029a293464e8a150842198c16584a90b6d057e3598007003e144427b814d06ae122c5268589091e08d42378477096a0a143c081eb0b9a174403b8630816f05640a280f9000e13dc013815f016e18e431a85510ba2285464e81d0816f05640a2800700561f0c07c832f07b20f5c05b85531979057e27b8077040e173422a4159828a007c0f180071216282450b885700561ec437680270c76328463b82b5047608f42c885a301ba253c3d781d0828b035c00f847106ca009a09cc0fd03da300207cc02706c203e4084c0870f52009a07cc01f00561ec40f186ed16a1035e1b080268057009c1b0802a815704ec02f407b878214245c54047904a253c42d816b01d500ae00f813b00be009e013802b138e00dc10b402b804e0e544e4801f027626c44e389cb008e00ac3e2404783c6272c0138047127e08f43e281ed0b3603f48204047803e053409d81f0804f009c00f804703c61bb44e3807b18ee0e2c4d783911362273409989c7101a16241ce84310ec6304c07485d102bd009e023896106b6078c02386ed1392007c055893f071626bc63b859d0b1a1ec45a889bd136623fc4d68021038a26fc06b80f9004e26dc09c823b047a0adc15d82b50212031c31e86c70e5e05144b140c783ee015c27080c6828b3d0c093826304fe22f2084c01f03c63df4084894e8273007c0f1865703fa197431f8f7d1252042647b812704fd03e60f186ed003e31dc2ce858d07161ec45a8863b131606ec32a823b056a037441288b502f6253c42d8f43024e05ac12f827f11f5037639686c681af007c4d68021137e078c3438027018102ae023807b86ce2582023c01f027626c44e389cb100e0d9c49f81e3139200dc05586870f4226f401988ff005608ec11e807b008e123203dc23d0476104c5ec86d10db6398c0f040338b2e1bbc0194047803e271c4e580370f4226f44d988ff008e12143dd85d50b161042023c01f139600dc01081e3027626c405587a1137a18ec4d988ff008e1ebc40e894f114e1cb403d40478f4226f405589b311fe1e343dc87bd129e26bc0758707192500ae195801f03c602ac3438037100e328466c81fd0da21bbc4db8e630d661e1c3bf84d30e3e183c6e48be8804f11142a681d70e3a1d12012c50f0e51007e0138361004a007c02389c901ae23fc015802707d6078c06e89c703da16845ef8373041103760138255003e035c023802500930e344d782c3097e3842023c1e3003e009c015802501ae0d6c4e480dd0d221b7c4d988ff07d601244d7810901f2137c02381a2821329fc16185890b3226f42c281cf1482046447e40f98dbe1a442f98208809326b44e486910dbe26cc47f87b7066236643e5810901f2281426f80470eba012413f892a81f323fc4e486910dbe26b46cc87b70f96042405789bd017a0cc41e589b3136e03e409c80610696055c0ad83b100522a0a09cc6910c762b240dd86550d821c840bd410983ee18340d740f98dbe1a441e580cf027233dc0fb804711bd03764e3832504aa27244d9835b135a)) (q (ReplayFast.packedGroup 6 0x1ea44df81e30d0e007c31d818d0f6226c44d989b71d3610f44d4872d1f52128463b86eb01361f6c2ef804f104a07d45cb80c3172221240ae8129000624a204dc01f03c618ec4d4872d087a1ec43438e9b1826295409683ef0a1a142c02b8b91104a057420b891a809b013400f80a90a9614fc2e885ed18261ea404d839d003e11c401389b11f52230c05c80890a3a235c086409b803e26bc1d289b0809b078c343801f0c76063405487b10c5a188c29f809b01b61ea41ce83d507a626fc75b87e1016201dc398872d01660e4c504804e801f007c02c8a1710ae02ac00d800f1382013453b854b027e02e42d88436809b006c0558059142e007c42b800f04de0d5c01b89b1009a111c44c85cd1f5201da03fc3d301a501362a5800f04de009c1ab8547003e11c419087b1006e26c4048807f0af20d8c01a840b007f050c22981d91ab9003e00f8471004e0c843d885110152003c01f87a903c61a1c00f863b031a1ec401b89bf136226cc4db8e9b087a26a438f872d1f52128463b86d10dd61e0c269846100ae013c096403f803e009c2a5813f007e151429f85d10bda1f7405c871f0df610e427e81770099003e00f81e30d0e02a431d802706421ec401b807f0136036c1ce83d507a63adc3f080b10e3e174427e80cb132a0b1c007858706f2275206dc09b0f5226fc0f1863b004e26c44db8bf31352096438f8fa900ee034e14d82fa81371ea4048c843136101fe013801f0a9600fc29f85d10c4217b43ee871f0f0610e4303405986ce006c40680270642007c05587b100b2156c1588b0901210166055801b0f5224fc1ad87a9135a007c4db807f00b226fc097843d095a14e43ed8bba80b3007c01389a3135e03a43b1805880ff20340138321003e151c03f89bf088e21a439c89af073a25c417a866680ff151c013801f0a96268c03f89af14de026a055c01b006e27fa03fc80d0b7613c447a4059833625c2020c02b010e00ce1b089bc8057006c0138033064a00242cc802b003e1ec40f187ad01420164020844d0826223c2b68b5104721b4436c86eb05b20b443ab8d751796146c09e8bdb051a039401488e9116a0d8442e886b112223fc49f89bf047e07cc75d821f0ba205a41cb80830a86363447e81431359010600f80a100560024019805900820d6c772404180820d844db40418b32007c0f1859f18ee04e40e286d9198201fc1b081e30b3235d400f8c770db2067401087b1004e23fc4df852500f60104474407f83c616646ba801f033a1ec4013863b0d0e0634292841111d2372442e887911222fa43378169072e1cc412e82971b1901661b3803380121664015801f0f62006c0f187ad0142009c5048167136200cc22684130ada0d5c0808bdb13a204f450a88e90532010644883968067007c050816708e21eb43e183c71216282450681d10b32007c0f1802718ee00cc0ce86d10db207dc29288b5131a239c38f8eb68067166400f802718ee185c36884d3031d002600d801f00561eb401380331526021c4ad800906ce0164054856d00fe2a1c010804080ff30cc1d3853e80b3021c40380270e16007c05086b3131a15cc38f89f7052a01061ad89dc806700ac00f80a1003600cc59980a7014a078c2098695004e1c2c4ad88070b8216243d182390a4624fc07e83e9034e04da019c01b1666029c052801f004e078c385895b100e00242c487a30c761a1c47f893f136e26340c7871f09a62fa433681210c2e10fc0fb81e511520d6c265825f135900ae00f80a1016d009e07880410156007c015802701ae1d440e381e30dc6037c2888c7711fe26cc1ad89ad021224fc08b8059137e152c0194059803e009c0f186e30ea2035c0e3802b008231dc08b80590f620e5405583eb025e07a403f80d30f1e14340fd8657020a08ec40c40d3803e035c0f180270ea2071c37185370a6a1f6c3af875d089e034a03fc01f00561ec401381e30cf61f845fa85710f220ccc19a882c806700ac00f87b101ae078c013839501561b8c3a881c7008231dc47f89b306b626b406f8109127e045c4e680590b1211341f58033137e04bc0f480f503a900ce015801f0f62035c0f18027072a02ac3718751038e010463b88ff136600cc1c589af06b626b406f8109127e045c4e68059089a0fac10a80f5021e380408c81e90816048c13485430ba217b42fa87dd18261d8438f839d096e05cc0a782890506187c65f8249016201fc06d41178b1a167437484df038a412206fc0410156007c01587b1004e035c3a881c703c61b8c63b803311fe26cc4de8bd71e0e35ec02c84130b220d6c11d823d056e0cec6cd89ad129e1d9c3c888b501be138c43688e704c60d42020c04101e30d84055405b86520c5c05a4041821202ac0788511136e045c02d83eb003e00ac3d8802701ae1d440e381e30ab60e541c5893f139a28f44d7835b135a018402c81e901ea14ac0d5840d084610a40bc81751e3632fc47e82390081045e0158027003e035c3a881c703c61b8c47f89b3127e31dc0b281550b1a0adc395890106b607144d640f183c6009c06b801f0ea2071c01587b1021203c405583eb0dc60e541c588ff136624fc4de8c770b22168c122841b0a3201641ad89ad02fa07a411d82b7025633cc02340f18dc603c2084c367015503c65a889bc815700ac05580f10056009c00f80870142) (q (ReplayFast.packedGroup 6 0x272c1ed89cd139624f40d68d5080af007c0f18691006a00fc0138d0d135e1ef41db89cb101214cc0cf86d1073a324433d87e100ae36c420c841b135a1ef478b8fe510fa08a40464057806a00fc0f180270ae216b420c8fd91cda195407f80f70c7e23fc056403586ae007c1b0803f004e000c050836508e2078c01a8085033a1ec459c824b1412293402f87cb0da20b4416c828d011202344f5805707ae25ba046c3c1009e15ec6c6405f86c2000c01f8027003e02841b28a4d08e2078c01a8085033a1ec459c824b141216242c8804f13d6015c36884650119015e37a82d109520a6c03b8056806b007c1b0803f004e000c050836508e2242c0f1869100be1ec40ef86df033a283463b8591048a013428c8397076e0d5c01a815e80bf007c00180a100bd013e4348d9917160f0414a81270bc901360f18ee7004e007c445888d10ca209431e8cf71b361c8c363802d0b5d00fe0268003137a0d8401f404d807e0d8401f804f009a023c00d85a7003e02542e38c76812b169c0f1893f136e03f45e5408f8b4e020600f8f2903c5013602881e3009a013c07380fd003e2fec0408be1137e154479688c0809b0144040804f01ce272c01f848d03c61a4407e801f007e162449e86d11cda106c4048ceb089a000c050802703ba013404a8013073a023c29e87d6812b076c105815d05b62a0a047c0fd003e346c2d28593007e0e7433d88b511aa34741e08ffb151226ba040c081009e0c6407340818b12013c07380fd007e078c4db8f070da224f44e540518102272a027c01f00060284599403f807e007c00180a102cd00fe00f8003014226c4001801f014200fc02f404d804e007c0f1863b0e4e2b24360403f804e007c00180a108e2092c04385a70f86078c24e838d0da21b7c4f5801b1672040416c82d10ce22834165829b0546285427b86b308420e8c3c0403d809e26c2007c7631325000e001800f0ab600f41b38051007e078c36f801f0f62009c3d489b1078a31dc1c98dd90b120454107869f0099014600f8367011d00f600f8051007a024613282ec807b01440078003007a024201fc7a9007d00f63d6801f0ea21f0c1d481e30dbe1a442ad85d70e3e1c9c29e87a9007a26c44d6804f075603e2048c01f011e0146275835b00a228040078003003e0fac3d4893f135e23fc4d68b8b006a0182028c02706b6000c0f18a010dbe007c1f5800f0ab631dc3d48589127e23fc4d6803500c21a7c45989cd0aea01362db852b0356020c0ba8408801f003c02887a9012201344d84091803e023e09d8f1c80a30d9c0074031871a26ba007c0030a22009c00f81e3006204ec0e586df18ee0e4c1c385890f5226bc00789b70d3e043402889ad00b222bc03b4059835616dc0ba808312a101460f1801f02761b7c13286911dce0e4c63b87b1075639ec5238eb70cf615c439585ab09ae103c028833b0f220332018ca0109d61ea401840578b6e06ac04184ce806b078c00f86910dbe1ec4013863b0e4e3b8c4fd8cfc8063000c0f1801f0dbe31dc2c48027127e26c44db88ff001e00d42a58057135e0d6c34f89ad006227342ba85b70356020c2fc4057937e24fc00f8869091900d6001800f11fe26dc4d881e30dbe007c63b8589004e00d44d7835b0d3e26b401889cd0aea0752018c1e30dbe1a4400f8ee718ee1ec40138191032616a42ca815702ba0774093805700aa16e40188e171a12101c11186c6806b23fc4db89b103c6007c36f8c770b120e344e680350c6217441e0848c806b007c0f1838d076e1b7c3488c770b121d4401384d3012a1d9c2db80f5077224ac02b8d86801f26dc0f1801f0f621a1448889be8007000c01a801b0aba01bc23c8429004e0c8435981e30156285c00f805910ae101421d840d001e059c1b2808f0dfa10242118387135e1a940858cbf0ff619d47a2837c811f18ec3438b4f04722f0c1454035800602ac026803480ff0f144df83ab084d01361c980d0806b0164607400f80061ea419f83c4800702ac00f8a1700b2215c013801b0642000c22684f70d66003c0268c0f006a1ea4027c471137e26b41d587d6806b144401a404d8d6613dc22680270642144448c8c0f006b1ea400f81e30d0e18ec3d889ad1cf60eac75b871f0e5a1e0436887cb0caa06ec2b884a502f5003e00d80030d66156c27b801f00b211c450b8857004e0c840558037067e003c03f87a9137e26cc027826f070e26bc1b1869f006a1d2c7d4804d02ea2d7203fc059011d013e00f87b103c618ec343844b08de10345a786550da21b6437587810e3e3adc33687dd0442177c25182e4801f0d5c0f189190d0e18ec359855b09ee009c190803713620d8c0488fa9009a0e74461800f087619bc12c8355006a050c53f840a809b007c3d880271d6e1f8438f85d10c6201dc135807e801f156c72a846f0bda0aca001c01f00b202ac50b8857003600dc007804f00061ea40264003803e11c42888002809f1ea402785470a96007c3d889b1135a39ec1d585d11d6e150c38f81231a8212da027c7a9003e02a42a587b1136226b46408e7a809b151c223801f08e226fc4d889ad07561ce201fcd8b135d003e00f8059142e215c055802700360c8401b800f009a29dc01383570a8e0c842a5826f003e1ec401389b1070e26bc34f8363006a00fc47e404d803e11c4288804d0007) (ReplayFast.packedGroup 6 0x3adc17085dd0e3e01444e38b9d1e41014600180270ea2226449b843b10bd00a600f81cb03c6000c0fc8009004e033c4db82390a7a00a40ec81230392056c18890368053007c3d8800316d2304c2e880288087071c00f80210396000c0fc802500aa1ec400480870f5203042f489bf07ce2da438f8148807b0094002833f0012021c02e802500aa078c36f801b007a1a1c31d80210db21b4400f87b10f5a000c1e38009010e009c0e581f9031a3a6c3e486130c2e134c66887a9031e26da01ec025000a0cfc004808700ba00141ab80030042007c0e581f903c634d401280550dbe006c37586d90da21eb41e380270d4e014438f8eb7013a25240ec8023824609fa002c009004a021c3d0803d03c60014343863b003e009402a87b1000600240438021004611c41b2807f0a9e31dc7028a848047001401e8021004a015400f8009010e31dc3d489ad11fe0eac011872d1d6d00f600f8025007a11c402a81e30dd61b6400287b1000600841b289ad11fe0eac6098e9b198a1f247c1403d83c6009402a86d90dbe0014343863b003e1ec40018009010e009c0a6818d00423a6c3d489ad0756008c0e28f231f0624da010c02500123042002c025003e010c0028471003e009402a87b10006078c004808706ca26c44d683ab004226fc2a78189018231dc2c6859d150a39ec20686091d6e061c17083f2800b010c01280550f5a007c00183c70012021c0a68c770b1a167400281f91a6a1ea44d683ab038a3c8c75b81b90e3e00f45238f20807b34d40a68009010e000c013801f00360c842a3803d0bd229cc49b4005804a242c00289d08087009402a87ad003e000c1e381e30da21b7c00d804308e2009402a87ad003e000c1e380270d4e0d9438f89b116ae26b202ac01f02762882021c6d1004a078c36c86eb00aa078c34a801f0f62000c01383210a8e1a9c3c3871f09a63adc1f387dd013a010c39488a90886217c47b894913a101563688051803e002401280870006009c353871f07ce3aac026c5d10f5200a2012c025005b0024517802b8f5226ca012c025001237bc3d08024805326fc48789b6804b0d6c06b808313fe00a40128ee480530d8447f4025803e000c0f1805107d60024016863b0052008c63b802b0dd60ed45c58287204a0092014c1e30d0e18ec00f87b1004e1b6439680dd194206ec3368295045208fc1cb88671119008e001859d0b1a078c31d801f00421ec400488250e5222d444f88a9011e02343ca8333066a207c011841700aa00a45a7402383c61a1c00f80030042002421f8851068a2d3c011815a805b0fac028804d003e000c0f187b1004e02142c4858d0b3a01e40168695000a1b4436c8f7d0c12017c07a811b02ae01844db405f9c8a006c352805f0a3a06ac1b08074811b143c5328156800b078c0168695009a000c042858d00f2167400f80210f6200240138397111622344448891113e2194412863d000a023c428808d0cb5023e001801f03ee18240a2400583c60024013841d0cb608fc0028225107e1e52016c04d000602142c680790b3a1f24016408d804600a6014815c805b007c00181c50042009c1cb888b111a222401688a9104a110c42f883911ce1cbc75b4079803e000c0e287b100120cc414a8b8b00f21b1436181271b1a143c42c402d8012078c445888d113e209431e8d9b0cae00b420e408583c608c40158079803e000c14a8f1707820b9c049404d803e000c0f181c500421ec400480270d221b7c0408347017a01341cb83b5076e0f04771867b1fca061c30480bb00f1020e004803280bf081410887e50ec602c414d816f05a9015e4de80090f862c92028c361007500ae00f87b10006009c0f18c7704620e5c375888d111201444124009800614440158009003e00ac28880a1014e0d6c00f802b0a220284053802b00be015c046893280bf00ac4fa8a4a80af021400f8003011e015c2cd81ed01fa124c5fd8ab30eae306c001801f00be078c34880e11c2e1f7c28880a1004e34241dd892b19e5015e04780570f46007c02f81e30006342c04289ad00420a5478b89bf0e3e1c9c08e4057811e1e8c013808f010a007c02f81e300061a4428880a1135a26bc01081c5137e29fc02b80f509e6020c11c824d17a623f418689b701de03b452088710d460e7405985d11ff5020e0f1801f00be000c348802700ae03d4279831d010a03841668a37012a32fc36883e902f2161c54085d1083d015e18e8057010609340c182cd197e0fa4089405794fe015c47e409585b201f4027408f8056029202bc17510e201f402b408d8f4623fa042c02b003e144405080a7010a0d9c82740858056007c28880a114420d9c4af405f8056087202bc211035101462ea81f28057007c3d885110006078c057802a809f066c05a400f929e011c09280ea8007007c00180a1016e000c00789bd0006003c1b08086807f03a43b14035810623f2007c00f003e000c05080351361003e1ad801f00a21ec401f89cd004e00d40f180030142015c00d8759064a20341ff89b306ce0e7449f819d1d6e304c38f85d1056214c44db84fd0826003c430804f135d015e02b80350075015e0f180510dbe007c63b85a30b2200d40f186df0d22007c77387b1007e000c0508027135a0134027839680a300d4028835b003e000c0508b33006a039c02b8027007e)))) (q (q (ReplayFast.packedGroup 6 0xc0c177804d00b201f416782af08560f5c0794007800a001c5158009010e020c48b89b0800f001c04889ad026226ba003c367002a0014003836f139a024400489bd135a26cc47f89cb136e24fc031801b0d2e1b9c63b8589001e14b464e87d70ad217443ed863109a6172a007c6970dce0f7c63b85910f6206d44e683eb001e011c0328097025607a2032ce1702e20eec75b40478b1203d407f85190a2a01a42db8795045e191406c8073044e22d409581510582229c02380c508b9003e3c9833300d2147c20a800f1b7a0192034c0ff1c46003c032c8d50e461df2031c09102660e743b187d701d226fa003c063002d001600a8065000a002404389b11456272c003893f070e01a2002c01500ca023c03b8005003e01ac036c323063a067c03682ee80cb00540328009010e02444d88a2b000e072c48b80a5007a01bc27b8405064226ac1454065802a019403d89ac80cb01944d6407b935e272c1f5809106ce1ec447f89b3001226f4226893f011a01ec4df408d8a0a04bc64e87d71852178c1dd84410382229c07f88cb1449019600a80650072001400a83670f62024449f8093137e04bc3eb8c29073a10ec1bd84af07c60232049c5510d39019604a806381420f5c2b0401580560052016c0930b9100564e4802b005a00ac01480148077054c0424015935a005401c80ab00c6247c1f589cb136601944df859907161134035839517c2038c0b1801b0dce2d443c6803b1b5a2fd40978a25077e096c1a6408f85ae023a031c9cb137e16645ed8be1081a03d405186d101422d443db89af05861a7c18a837d06f619c43fd898f00c624fa055c0ab015e01964e589b70b320e2c4d782c30432006c373869709be1d74032860e815f0244331868d119200142be806a8157272c2cc80ab136e005c04186d10142006c5a88e6f09be1edc7308315135d02ae47f89b30a5a02441b3868d037e24fc18d8259010a02ac36880a116a2052c3c68c428157029418e82d1012a2efa01cc009137900560148015005600b6004800113610056015899b002a1b4400480b0802b0d9c01c8015005a272c1b780090f620e544de8599036a2d446ba875705721b7437382bf127e26b447f801b0a8e02ac4db80c704ea0cac053c0470baa029c69b4047916a237c02388e70666096c1a440ab8a8e11140df8681197e009c2768277000500564cd802d00120054368804d00b202ac63b85991369005600a8016807326b44d780af0baa0f0200ac015005a14f434681bf05ee029418e80a305a2009c366842a802b00b400a80178012029418e80390145005600a80a5063a028c04082d1004e10241518016805b0d9c01640af935e272c3d88009137a166447f89b3135a14b478b80b1026201ec52982950d06151c4db82e70d76271c05e80ba805b0024059802d015a00b44cd80af0b06160438e80b7001215b42a18527028d02de00480810cc6284204ac0a5063a0252057c009015e02ce36880b1937a32544e540af805a02b400489cb072a131c0bc83c2815b0c144e5402d805a266a030c061007310cc16c402d8932002404880a5063a028c16c82d1086600e434681bf0cc60bcc5df8495073e02940bf89e107f200b2047c26d011d02ae02680591abd00ce019801a814f0e143074005800a1aba001c0c9000501160228002814b093c00140a38c82000a050c80b0005026e4668002812730e400140918a82000a047c6b70005023634d8002810b00141ba40838d32000a040c0a3000501fe06a800280f3203c00140759206000a035ce4d00050186468800280bf2274001405d8dee000a02cc6ff0005015e123800280ab094c00140518e0a000a026c7110005010e21780028083197c001403d8282000a019c6ab000500b6035800280571e9c00140298f3e000a013c425000500963568002804326bc00fc2c3030900263d28002800b1924001c0d7000a00b40014005803e00141c9813a8007008400489bd0f4600244d3801f00061eb41e687510081008660783670041008e14f824305a100860048023137a0d5c0104023981e0d6c010c0210012015c3d08021801209f40048c11001200cc00280030b42007c0f1802118ee1b643758ef5037a078c343801f0c76000c0c680050b4202043d881ed0c2e2bf42c78a8d11d221ac394889f000600140f681e30c760024013801f1b922554428866f017e1964110815d01f608fa010c0050006168400f87b103c6167c0f680210c2e31dc26a86d91a6a38445468ef48043001400185a1003e07b47088b0b0099001600f802501220014004802b010d00160048025010e1e84002835d0052009402a801f0042072c00181f9007a31dc2c6859d03c61a1c0dd863b0caa010c22680a91c2a1ec474d818d0012021c3d4802300a21f7430a872d09c22522028c44d0152078c00f80030ba217643ed89bf17d215242288c068047007c0e580550f62000c0138b691e46304c4df85d10bba152401189368087078c00f8003001205ec428872d11362fa41f38885087d00a6002835d007a078c0128055003e000c0028021039607e469a8c770b3a16342c483870012021c01387a904de26bc021869f021a01640148051075e0eb40ec83ed024607242e7827f02b60c4400d88df00a6151c31e8f2505150146001801f039607e469a805518ee16742c68f231826) (ReplayFast.packedGroup 5 0x23fc4e589ad127e1ec46bd8dad146a0714684401f8a220056001801b06560052007c0390a22000c4d988ff1396006c4d689b7127e02c43d88599001e071413a86d100660cac00a81b5148a0ae436e82bf018e029a00ac0a5003600cc00a4011800a0cac001803d00f2029416c804305a201f429080710515000e014802b13960d9c0158002801700142d387b1192233f463b81c30daa1b9407e867103fd000e00580110012000c4de801786460e3449f89af0ce20b0c15689be802300240058003004a0e544de835b0021002e1b3802b1396000c0058009137a24fc2d0811f17c226fa007c9bd136623fc49f803b1359002e015835b000614b400489b311fe24fc4de80851359001e2c480f2800700ac4e489cb06b600140018009137a001c47f844d135a002c00d868b0dce0c1400f87b11dc61c9c0b68d7b0eba0eec1de830909c9002e081805d00a232fc00580ac800f001401288ff139a0fac003835b00da0c74052801b135a3b8c393868b073a0eec1da83bd135e1b043688081004605fc47e400386ce00ac1ad8003015a000c00b89cb063a00142cc8d75014a00944d688ff127e26bc1988cc10f6e2d4436882d100821484206805f17b63c042368467137e03fc2a2853f024617441a6834b094e09741d9400393920d6c00780170006272c02a8057004a23f40ba8233000a3bcc5a180b507020df4464839d05860ff43d886a08007002c0128511005a272c002800b004a16640018249013e012c65f82a9029e15f41ce83f90f620fd43504003800a16646ba800b004a26b447f893f0062009c001804b0082006c0ed809f0da21a2c3748a350c2e184c16d8b51079639bc657878d01fe070c4a6403180b600c2025c02700821b4425e85ff1cdd00c60028025197e3bcc139897f0169002e38e800b00ae015424a400b800a05e438e8499004a00c400584950ec2019c145827313323c4a018c1790932009412480b5065225fc4cc8380801f0d6c0074017805600e2007c005004a0c74052819b009e29fc139897e800b285c015800506ba002400b800f010d005e1ad800580562724014802b0009005601e8060800b005c4e58005002a0e4c4d84015802a023c1058395026a00c200bc00513960e540488009072626c44de85a7002a004463b86d1002d004647f89b3135a0d9c003893f0022006a023ca7f039e044408388fc80270f5c1ec8cbe800f203427b8325007a1e1a002c015000e00144d88a2b139602941c389af091217dc188807d05b2028402583d702f2161a007c66b136100161b38015000e001400789cb07160082007c015003e0c8c047807700120c740528013002e)) (q (ReplayFast.packedGroup 4 0x148417b827305a60034045400b801e007c4df801106ce0014007802913961ec400180a9127e33f400585d109d226f200fc9bf002223fc01489cb003e001437387b102da324467e8c7706020c240e1857110562d9200fc02913961ec40028727000626dc34788ff07d6324467e81c306b626b41da83bb135e1b0436880948023006c01b89cb00220e541958037139620341c589af007e05ca008c005003600dc0198003015200f403c89e3081a1c7c008836713961ec449f87dd0ba213a44de811f13890046406807f09fa00cc1b3819f07920042007c9c906b600a44e58367000a007c00189b709be26b447f89b30d16003c49f89f110e626fc0128005001e007c3a880a5063a008c01380a100b20bc2013c00505b20b4403e835f04190096002893f000626dc26f88ff13661a2c3738099060a1d7437483cb05861c7c390834f0ba237d430781e50b3a237a011c005001e007c00189b709be1a2c3a880a900461b44050875d05c61c7c1a7853f0a920fec177856d161a0bfc29d4023800a0c7405282d905a20fe403e808906be0d3c17182dd14d232fa00fc02906ce003c011801f001e272c4e3816300d5008e4e589c7127e09540244015806600460088014801f00a41b3835b001d007e00f8038801f001401c8003001e00bc0028727013a) (q (ReplayFast.packedGroup 3 0xd2003c0070012006403a4007805600164d880038056285c4e4836700220d6c002800d0006003c0058323015226dc49f89ad000e005c4de84f5137e10f40978bbb086a007c76a4007800a26b449f8003136e26cc007800b06462734010838b0662067c00482ef02c226f403e801d000e09d2006c0050036003c0058323000626dc49f868f06b626b40068015137e10f40978bbb086a379c00fc39d0999005619185f109620c12006c00f001a0052008c0291395002e1b3800b06b6001400189b7127e26b421e8bbb086a1f6c256400d800a0c9401e880d006601e403f80a50efe011420684d309fa118c029828b06b6) (ReplayFast.packedGroup 1 0x56272401580290012000c00389cb000a00045158fa9014a362c10789af008e29fc009809b0986)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h64 h84 h92 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3299,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z782,Z4061,Z782,Z782⟩,(R u37 (R u1 Z1666 1) 37),Z2430⟩,⟨⟨Z289,Z3550,Z289,Z289⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4129,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R u37 Z1879 37),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z458,(R Z3904 u26 26),Z458,Z458⟩,Z1186,Z2060,Z2788⟩,⟨⟨(R Z647 u69 69),Z3976,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u101 Z2304 101),Z2908⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z4077,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1737,Z2470⟩,⟨⟨(R u71 Z320 71),Z3637,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,Z4148,Z1056,Z1056⟩,(R u37 Z1907 37),Z2679⟩,⟨⟨Z492,Z3924,Z492,Z492⟩,(R u84 Z1221 84),(R (R Z2142 u58 58) u170 170),Z2807⟩,⟨⟨Z687,Z4011,Z687,Z687⟩,Z1555,Z2345,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨(R Z887 u20 20),Z4094,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1788,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z342 7),Z3691,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1099 u150 150),Z4167,(R Z1099 u150 150),(R Z1099 u150 150)⟩,Z1958,(R u37 Z2712 37)⟩,⟨⟨Z529,Z3943,Z529,Z529⟩,Z1352,(R Z2218 u105 105),Z2839⟩,⟨⟨(R u7 Z723 7),(R Z4027 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1579,Z2370,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z180,Z3472,Z180,Z180⟩,⟨(R Z938 u20 20),Z4112,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z1843 u44 44) u164 164),Z2594⟩,⟨⟨(R u1 Z392 1),Z3816,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1139 7),Z2029,Z2765⟩,⟨⟨Z594,Z3959,Z594,Z594⟩,(R u92 (R u84 Z1431 84) 92),Z2266,(R Z2882 u184 184)⟩,⟨⟨Z762,Z4044,Z762,Z762⟩,Z1600,Z2398,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3306,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,Z4065,Z791,Z791⟩,(R u101 (R u65 Z1692 65) 101),Z2439⟩,⟨⟨Z293,Z3599,Z293,Z293⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4133,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,(R u101 Z1889 101),Z2650⟩,⟨⟨Z469,Z3908,Z469,Z469⟩,Z1198,(R u57 Z2074 57),Z2793⟩,⟨⟨Z653,(R Z3999 u26 26),Z653,Z653⟩,(R u30 Z1508 30),Z2329,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4082,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1753,Z2475⟩,⟨⟨(R u71 Z328 71),Z3645,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,Z4152,Z1067,Z1067⟩,(R u37 Z1915 37),Z2685⟩,⟨⟨Z497,Z3928,Z497,Z497⟩,(R u84 Z1225 84),(R u122 Z2160 122),Z2813⟩,⟨⟨(R Z699 u94 94),Z4015,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1559,Z2349,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z4098,Z895,Z895⟩,Z1814,Z2541⟩,⟨⟨(R u71 Z361 71),Z3706,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1108,(R u37 (R u7 Z1974 7) 37),(R u101 Z2729 101)⟩,⟨⟨Z541,Z3947,Z541,Z541⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2222 u105 105) u123 123),Z2850⟩,⟨⟨(R u71 Z736 71),(R Z4031 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1584,Z2376,(R u30 Z3178 30)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3495,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z947 84),Z4116,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1852,Z2613⟩,⟨⟨(R u1 Z402 1),Z3824,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1149 7),Z2034,Z2769⟩,⟨⟨(R Z621 u5 5),Z3964,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 (R u84 Z1438 84) 92),Z2273,Z2886⟩,⟨⟨Z769,Z4049,Z769,Z769⟩,Z1605,Z2407,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3312,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,Z4069,Z798,Z798⟩,Z1725,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u7 Z305 7),Z3604,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,Z4137,Z1032,Z1032⟩,(R u101 Z1895 101),Z2658⟩,⟨⟨Z477,Z3913,Z477,Z477⟩,(R u84 Z1209 84),Z2117,Z2798⟩,⟨⟨(R u30 Z668 30),Z4003,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 Z1515 30),Z2335,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z833 u145 145),Z4086,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1759,Z2483⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3661,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1076,Z4156,Z1076,Z1076⟩,(R u101 Z1935 101),(R u84 Z2691 84)⟩,⟨⟨Z505,Z3934,Z505,Z505⟩,(R u57 Z1248 57),Z2188,Z2824⟩,⟨⟨(R Z704 u94 94),(R Z4019 u26 26),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1564,Z2356,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z4102,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1822,Z2557⟩,⟨⟨(R u71 Z365 71),Z3746,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1124 u94 94),(R u101 (R u71 Z2000 71) 101),Z2753⟩,⟨⟨Z548,Z3951,Z548,Z548⟩,(R (R Z1367 u59 59) u155 155),Z2254,Z2859⟩,⟨⟨(R u71 Z745 71),Z4035,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1589,Z2382,(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z189,Z3503,Z189,Z189⟩,⟨Z958,Z4120,Z958,Z958⟩,Z1866,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1169 71),Z2051,Z2773⟩,⟨⟨Z628,Z3968,Z628,Z628⟩,(R u30 Z1448 30),(R u37 Z2278 37),Z2892⟩,⟨⟨Z773,Z4053,Z773,Z773⟩,(R u30 Z1620 30),Z2412,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,Z4073,Z803,Z803⟩,Z1729,Z2462⟩,⟨⟨(R u7 Z315 7),Z3613,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1050,Z4144,Z1050,Z1050⟩,(R u101 Z1901 101),Z2674⟩,⟨⟨Z484,Z3919,Z484,Z484⟩,(R u84 Z1215 84),Z2135,Z2802⟩,⟨⟨Z680,Z4007,Z680,Z680⟩,(R u30 (R Z1523 u26 26) 30),Z2341,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z4090,Z864,Z864⟩,Z1763,Z2487⟩,⟨⟨(R u7 Z338 7),Z3668,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1091 30),Z4163,(R u30 Z1091 30),(R u30 Z1091 30)⟩,(R u101 Z1939 101),Z2700⟩,⟨⟨Z519,Z3938,Z519,Z519⟩,(R Z1256 u26 26),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2833⟩,⟨⟨(R u7 Z714 7),(R Z4023 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1569,Z2365,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3445,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,Z4108,Z917,Z917⟩,Z1837,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z370 71),Z3754,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1128 u94 94),Z2025,Z2758⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z3955,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u92 Z1423 92),Z2258,Z2869⟩,⟨⟨(R u71 Z751 71),Z4039,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1594,Z2388,Z3226⟩⟩,⟨⟨⟨Z284,Z3525,Z284,Z284⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4125,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z1870,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z447,Z3898,Z447,Z447⟩,(R u71 Z1175 71),Z2055,Z2781⟩,⟨⟨Z635,Z3972,Z635,Z635⟩,Z1487,(R u37 Z2290 37),Z2897⟩,⟨⟨Z777,Z4057,Z777,Z777⟩,(R u92 Z1639 92),Z2420,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3300,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z785,Z4062,Z785,Z785⟩,(R u37 (R u1 Z1672 1) 37),Z2432⟩,⟨⟨Z290,Z3551,Z290,Z290⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4130,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,(R u37 Z1880 37),Z2647⟩,⟨⟨(R Z461 u26 26),Z3905,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1191,Z2061,Z2790⟩,⟨⟨(R Z649 u69 69),Z3977,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u30 Z1502 30),(R u101 Z2311 101),Z2909⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4078,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1749,Z2471⟩,⟨⟨(R u71 Z321 71),Z3641,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,Z4149,Z1058,Z1058⟩,(R u37 Z1908 37),(R u84 Z2680 84)⟩,⟨⟨Z493,Z3925,Z493,Z493⟩,Z1222,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2808⟩,⟨⟨Z689,Z4012,Z689,Z689⟩,Z1556,Z2346,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),Z4095,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1791,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z343 7),Z3696,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,(R u37 (R u7 Z1962 7) 37),(R u37 Z2714 37)⟩,⟨⟨Z535,Z3944,Z535,Z535⟩,Z1353,(R (R Z2219 u105 105) u123 123),Z2841⟩,⟨⟨(R u7 Z725 7),(R Z4028 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1581,Z2371,Z3158⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3488,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),Z4113,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z1844 u44 44) u164 164),Z2600⟩,⟨⟨(R u1 Z395 1),Z3820,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1141 7),Z2030,Z2766⟩,⟨⟨Z599,Z3961,Z599,Z599⟩,(R u92 Z1432 92),Z2267,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z764,Z4046,Z764,Z764⟩,Z1601,Z2401,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3307,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,Z4066,Z794,Z794⟩,(R u101 (R u65 Z1698 65) 101),Z2444⟩,⟨⟨(R Z295 u69 69),Z3601,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1019 84),Z4134,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u101 Z1890 101),Z2652⟩,⟨⟨Z470,Z3909,Z470,Z470⟩,Z1202,(R u57 Z2076 57),Z2794⟩,⟨⟨(R u30 Z655 30),Z4000,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u30 Z1509 30),Z2330,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),Z4083,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1754,Z2479⟩,⟨⟨(R u71 Z330 71),Z3647,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u69 69),Z4153,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 Z1932 101),(R u84 Z2686 84)⟩,⟨⟨Z499,Z3930,Z499,Z499⟩,(R u84 Z1226 84),(R Z2165 u105 105),Z2815⟩,⟨⟨(R Z701 u94 94),Z4016,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1560,Z2351,(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3420,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),Z4099,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1817,Z2547⟩,⟨⟨(R u71 Z362 71),Z3742,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u101 (R u71 Z1988 71) 101),(R u101 Z2736 101)⟩,⟨⟨Z544,Z3948,Z544,Z544⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2250,Z2855⟩,⟨⟨(R u71 Z739 71),(R Z4032 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1585,Z2377,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z185,Z3496,Z185,Z185⟩,⟨(R u84 Z948 84),Z4117,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1853,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z410 u137 137),Z3825,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1163 71),Z2035,Z2770⟩,⟨⟨(R Z623 u5 5),Z3965,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u92 (R u84 Z1440 84) 92),Z2274,Z2887⟩,⟨⟨Z770,Z4050,Z770,Z770⟩,Z1606,Z2408,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3313,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,Z4070,Z799,Z799⟩,Z1726,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z306 7),Z3609,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1041,Z4138,Z1041,Z1041⟩,(R u101 Z1896 101),Z2659⟩,⟨⟨Z478,Z3914,Z478,Z478⟩,Z1210,Z2122,Z2799⟩,⟨⟨(R u30 Z671 30),Z4004,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1516 30),Z2336,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),Z4087,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1760,Z2484⟩,⟨⟨Z334,Z3663,Z334,Z334⟩,⟨(R u30 Z1078 30),Z4158,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u101 Z1936 101),(R u84 Z2692 84)⟩,⟨⟨Z509,Z3935,Z509,Z509⟩,(R u57 Z1250 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2829⟩,⟨⟨Z705,(R Z4020 u26 26),Z705,Z705⟩,Z1565,Z2358,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z141,Z3427,Z141,Z141⟩,⟨(R u84 Z906 84),Z4103,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1825,Z2560⟩,⟨⟨(R u71 Z366 71),Z3750,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1125,Z2011,Z2754⟩,⟨⟨Z551,Z3952,Z551,Z551⟩,(R u92 Z1372 92),Z2255,Z2862⟩,⟨⟨(R u71 Z746 71),Z4036,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1590,Z2383,(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨⟨Z247,Z3505,Z247,Z247⟩,⟨Z969,Z4121,Z969,Z969⟩,Z1867,Z2626⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3895,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1171 71),Z2052,Z2776⟩,⟨⟨Z629,Z3969,Z629,Z629⟩,(R u30 Z1450 30),(R u37 Z2281 37),Z2893⟩,⟨⟨Z774,Z4054,Z774,Z774⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2414,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z804,Z4074,Z804,Z804⟩,Z1732,Z2463⟩,⟨⟨(R u7 Z316 7),Z3632,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,Z4145,Z1051,Z1051⟩,(R u101 (R Z1904 u69 69) 101),Z2676⟩,⟨⟨Z485,Z3920,Z485,Z485⟩,Z1217,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2804⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,(R u30 (R Z1525 u26 26) 30),Z2342,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z871,Z4091,Z871,Z871⟩,Z1765,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z339 7),Z3670,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1093 30),Z4164,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u101 Z1940 101),(R u37 Z2703 37)⟩,⟨⟨Z520,Z3939,Z520,Z520⟩,(R u122 (R u92 Z1329 92) 122),Z2203,Z2834⟩,⟨⟨(R u7 Z716 7),(R Z4024 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1571,Z2366,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3446,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z928,Z4109,Z928,Z928⟩,(R (R Z1839 u44 44) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,Z1129,Z2026,Z2760⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z3956,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1425 84) 92),Z2260,Z2875⟩,⟨⟨Z758,Z4040,Z758,Z758⟩,Z1595,Z2389,Z3231⟩⟩,⟨⟨⟨Z285,Z3545,Z285,Z285⟩,⟨(R u84 Z1003 84),Z4126,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u37 Z1873 37),(R Z2643 u113 113)⟩,⟨⟨Z451,Z3901,Z451,Z451⟩,Z1177,Z2056,Z2783⟩,⟨⟨Z637,Z3973,Z637,Z637⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u37 Z2291 37),Z2901⟩,⟨⟨Z778,Z4058,Z778,Z778⟩,Z1642,Z2421,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3304,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,Z4063,Z787,Z787⟩,(R u37 (R u1 Z1677 1) 37),Z2434⟩,⟨⟨Z291,Z3560,Z291,Z291⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4131,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u37 Z1885 37),Z2648⟩,⟨⟨(R Z465 u26 26),Z3906,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1196,(R u57 Z2067 57),Z2791⟩,⟨⟨(R Z651 u69 69),Z3978,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1503 30),(R u101 Z2317 101),Z2910⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z819 1),Z4079,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1750,Z2472⟩,⟨⟨(R u71 Z322 71),Z3642,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,Z4150,Z1060,Z1060⟩,(R u37 Z1910 37),(R u84 Z2682 84)⟩,⟨⟨Z494,Z3926,Z494,Z494⟩,Z1223,(R u122 Z2155 122),Z2810⟩,⟨⟨Z693,Z4013,Z693,Z693⟩,Z1557,Z2347,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),Z4096,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z344 7),Z3701,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1105,(R u37 (R u7 Z1971 7) 37),(R u37 Z2716 37)⟩,⟨⟨Z538,Z3945,Z538,Z538⟩,Z1355,(R (R Z2220 u105 105) u123 123),Z2843⟩,⟨⟨(R Z728 u143 143),(R Z4029 u26 26),(R Z728 u143 143),(R Z728 u143 143)⟩,Z1582,Z2373,(R u30 Z3167 30)⟩⟩,⟨⟨⟨Z182,Z3491,Z182,Z182⟩,⟨(R Z942 u20 20),Z4114,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1846,Z2606⟩,⟨⟨(R u1 Z396 1),Z3821,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1146 7),Z2031,Z2767⟩,⟨⟨Z609,(R Z3962 u26 26),Z609,Z609⟩,(R u92 (R u84 Z1434 84) 92),Z2270,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z765,Z4047,Z765,Z765⟩,Z1602,Z2404,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z795,Z4067,Z795,Z795⟩,Z1712,Z2450⟩,⟨⟨(R Z296 u69 69),Z3602,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1023,Z4135,Z1023,Z1023⟩,(R u101 Z1891 101),Z2653⟩,⟨⟨Z472,Z3910,Z472,Z472⟩,(R Z1203 u20 20),(R u57 Z2080 57),Z2795⟩,⟨⟨(R u30 Z662 30),Z4001,(R u30 Z662 30),(R u30 Z662 30)⟩,(R u30 Z1510 30),Z2332,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z827 1),Z4084,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1756,Z2480⟩,⟨⟨(R u71 Z331 71),Z3649,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u69 69),Z4154,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1933 101),(R u84 Z2689 84)⟩,⟨⟨Z500,Z3932,Z500,Z500⟩,(R u84 Z1227 84),Z2170,Z2817⟩,⟨⟨(R Z702 u94 94),(R Z4017 u26 26),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1562,Z2353,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z4100,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1818,Z2548⟩,⟨⟨(R u71 Z363 71),Z3743,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1112,(R u101 (R u71 Z1997 71) 101),(R u101 Z2742 101)⟩,⟨⟨Z546,Z3949,Z546,Z546⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2251,Z2856⟩,⟨⟨(R u71 Z740 71),(R Z4033 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1586,Z2378,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3500,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z950 84),Z4118,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1859,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z415 65),Z3854,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),Z2049,Z2771⟩,⟨⟨(R Z625 u5 5),Z3966,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 Z1443 92),Z2275,Z2888⟩,⟨⟨Z771,Z4051,Z771,Z771⟩,(R u30 Z1608 30),Z2409,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3315,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,Z4071,Z800,Z800⟩,Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z311 7),Z3610,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1044 u5 5),Z4139,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 Z1898 101),Z2661⟩,⟨⟨Z479,Z3916,Z479,Z479⟩,Z1212,Z2124,Z2800⟩,⟨⟨(R Z674 u142 142),Z4005,(R Z674 u142 142),(R Z674 u142 142)⟩,(R u30 Z1520 30),Z2339,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3372,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z4088,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1761,Z2485⟩,⟨⟨(R u7 Z335 7),Z3665,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1081 30),Z4160,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u101 Z1937 101),(R u84 Z2693 84)⟩,⟨⟨Z512,Z3936,Z512,Z512⟩,(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2830⟩,⟨⟨(R u7 Z710 7),(R Z4021 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1566,Z2359,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z156,Z3430,Z156,Z156⟩,⟨Z907,Z4104,Z907,Z907⟩,Z1828,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),Z3752,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),Z2022,Z2755⟩,⟨⟨Z557,Z3953,Z557,Z557⟩,(R (R Z1393 u89 89) u123 123),Z2256,Z2863⟩,⟨⟨(R u71 Z748 71),Z4037,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1591,Z2385,Z3211⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3506,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4123,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z1868,Z2639⟩,⟨⟨Z440,Z3896,Z440,Z440⟩,(R u71 Z1172 71),Z2053,Z2777⟩,⟨⟨Z631,Z3970,Z631,Z631⟩,(R u30 Z1451 30),(R u37 Z2284 37),Z2894⟩,⟨⟨Z775,Z4055,Z775,Z775⟩,(R u92 Z1637 92),Z2415,Z3292⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z809,Z4075,Z809,Z809⟩,Z1734,Z2465⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3633,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1053,Z4146,Z1053,Z1053⟩,Z1905,(R u84 Z2677 84)⟩,⟨⟨Z489,Z3922,Z489,Z489⟩,(R u84 Z1219 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2805⟩,⟨⟨Z683,Z4009,Z683,Z683⟩,Z1553,Z2343,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z4092,Z883,Z883⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z340 7),Z3689,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1094 30),Z4165,(R u30 Z1094 30),(R u30 Z1094 30)⟩,(R u101 Z1941 101),(R u37 Z2706 37)⟩,⟨⟨Z523,Z3941,Z523,Z523⟩,(R u122 (R u92 Z1330 92) 122),Z2214,Z2836⟩,⟨⟨(R u7 Z720 7),(R Z4025 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1572,Z2368,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z178,Z3449,Z178,Z178⟩,⟨Z932,Z4110,Z932,Z932⟩,(R (R Z1840 u44 44) u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z387,Z3757,Z387,Z387⟩,(R u7 Z1135 7),Z2027,Z2762⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z3957,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1428 84) 92),Z2262,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z759,Z4041,Z759,Z759⟩,Z1597,Z2392,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z287,Z3546,Z287,Z287⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4127,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u37 Z1875 37),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z453,Z3902,Z453,Z453⟩,Z1182,Z2057,Z2784⟩,⟨⟨Z641,Z3974,Z641,Z641⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u37 Z2294 37),Z2906⟩,⟨⟨Z779,Z4059,Z779,Z779⟩,(R u92 Z1651 92),Z2424,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3305,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z788,Z4064,Z788,Z788⟩,(R u37 (R u1 Z1678 1) 37),Z2435⟩,⟨⟨Z292,Z3598,Z292,Z292⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4132,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,(R u37 (R Z1888 u5 5) 37),Z2649⟩,⟨⟨Z467,Z3907,Z467,Z467⟩,Z1197,(R u57 Z2070 57),Z2792⟩,⟨⟨Z652,Z3979,Z652,Z652⟩,(R u30 Z1504 30),(R (R Z2325 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z821 1),Z4080,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1751,Z2473⟩,⟨⟨(R u71 Z327 71),Z3644,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,Z4151,Z1064,Z1064⟩,(R u37 Z1913 37),(R u84 Z2683 84)⟩,⟨⟨Z496,Z3927,Z496,Z496⟩,Z1224,(R u122 Z2159 122),Z2811⟩,⟨⟨Z696,Z4014,Z696,Z696⟩,Z1558,Z2348,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),Z4097,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1813,Z2511⟩,⟨⟨(R Z360 u136 136),Z3703,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1106,(R u37 (R u7 Z1973 7) 37),(R Z2722 u181 181)⟩,⟨⟨Z540,Z3946,Z540,Z540⟩,Z1358,(R Z2221 u123 123),Z2847⟩,⟨⟨(R u71 Z733 71),(R Z4030 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1583,Z2375,(R u30 Z3168 30)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3493,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z944 84),Z4115,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1848,Z2607⟩,⟨⟨(R u1 Z401 1),Z3823,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1148 7),Z2033,Z2768⟩,⟨⟨(R Z620 u5 5),Z3963,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u92 (R u84 Z1437 84) 92),Z2272,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z768,Z4048,Z768,Z768⟩,Z1604,Z2406,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3311,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,Z4068,Z797,Z797⟩,Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z304 7),Z3603,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1030,Z4136,Z1030,Z1030⟩,(R u101 Z1892 101),Z2655⟩,⟨⟨Z473,Z3912,Z473,Z473⟩,(R Z1205 u20 20),Z2086,Z2796⟩,⟨⟨(R u30 Z664 30),Z4002,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1514 30),Z2333,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z830 1),Z4085,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1758,Z2482⟩,⟨⟨(R u71 Z332 71),Z3651,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1075 u69 69),Z4155,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1934 101),Z2690⟩,⟨⟨Z503,Z3933,Z503,Z503⟩,Z1228,Z2185,Z2821⟩,⟨⟨(R Z703 u94 94),(R Z4018 u26 26),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1563,Z2354,(R u122 (R u92 Z3094 92) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z4101,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1819,Z2551⟩,⟨⟨(R u71 Z364 71),Z3745,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1123 u94 94),(R u101 (R u71 Z1999 71) 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z547,Z3950,Z547,Z547⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2253,Z2858⟩,⟨⟨(R u71 Z742 71),Z4034,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1588,Z2381,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3501,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z952 84),Z4119,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1865,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),Z2050,Z2772⟩,⟨⟨Z626,Z3967,Z626,Z626⟩,Z1447,Z2276,Z2890⟩,⟨⟨Z772,Z4052,Z772,Z772⟩,(R u30 Z1609 30),Z2411,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3316,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,Z4072,Z802,Z802⟩,Z1728,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z314 7),Z3612,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1046 u5 5),Z4141,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1899 101),Z2664⟩,⟨⟨Z483,Z3918,Z483,Z483⟩,(R u84 Z1213 84),Z2126,Z2801⟩,⟨⟨Z679,Z4006,Z679,Z679⟩,(R u30 (R Z1521 u26 26) 30),Z2340,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4089,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1762,Z2486⟩,⟨⟨(R u7 Z336 7),Z3666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1087 30),Z4162,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u101 Z1938 101),Z2694⟩,⟨⟨Z515,Z3937,Z515,Z515⟩,(R u57 Z1253 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2832⟩,⟨⟨(R u7 Z713 7),(R Z4022 u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1568,Z2362,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z159,Z3443,Z159,Z159⟩,⟨Z909,Z4105,Z909,Z909⟩,Z1831,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z369 71),Z3753,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1127 u94 94),Z2023,Z2757⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z3954,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1422 84) 92),Z2257,Z2866⟩,⟨⟨(R u71 Z749 71),Z4038,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1592,Z2386,Z3225⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3524,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z999 84),Z4124,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1869,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z444,Z3897,Z444,Z444⟩,(R u71 Z1174 71),Z2054,Z2780⟩,⟨⟨Z632,Z3971,Z632,Z632⟩,(R Z1473 u157 157),(R u37 Z2287 37),Z2896⟩,⟨⟨Z776,Z4056,Z776,Z776⟩,(R u92 Z1638 92),Z2418,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3321,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z4076,Z811,Z811⟩,Z1735,Z2469⟩,⟨⟨(R u71 Z319 71),Z3635,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,Z4147,Z1054,Z1054⟩,(R u37 Z1906 37),Z2678⟩,⟨⟨Z490,Z3923,Z490,Z490⟩,(R u84 Z1220 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2806⟩,⟨⟨Z685,Z4010,Z685,Z685⟩,Z1554,Z2344,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z87,Z3388,Z87,Z87⟩,⟨(R (R Z885 u20 20) u26 26),Z4093,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1787,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z341 7),Z3690,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1096 30),Z4166,(R u30 Z1096 30),(R u30 Z1096 30)⟩,Z1957,(R u37 Z2710 37)⟩,⟨⟨Z526,(R Z3942 u26 26),Z526,Z526⟩,Z1341,(R (R Z2217 u105 105) u123 123),Z2837⟩,⟨⟨(R u7 Z722 7),(R Z4026 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1577,Z2369,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3469,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z935,Z4111,Z935,Z935⟩,(R (R Z1842 u44 44) u164 164),(R Z2590 u113 113)⟩,⟨⟨(R u1 Z389 1),Z3774,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),Z2028,Z2764⟩,⟨⟨(R u92 Z591 92),Z3958,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 (R u84 Z1429 84) 92),Z2264,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z761,Z4043,Z761,Z761⟩,Z1598,Z2394,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z288,Z3548,Z288,Z288⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4128,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,(R u37 Z1876 37),(R Z2645 u123 123)⟩,⟨⟨Z455,(R Z3903 u26 26),Z455,Z455⟩,Z1184,Z2059,Z2786⟩,⟨⟨Z644,Z3975,Z644,Z644⟩,(R (R Z1497 u94 94) u125 125),(R Z2299 u173 173),Z2907⟩,⟨⟨Z780,Z4060,Z780,Z780⟩,(R Z1656 u94 94),Z2427,Z3298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
