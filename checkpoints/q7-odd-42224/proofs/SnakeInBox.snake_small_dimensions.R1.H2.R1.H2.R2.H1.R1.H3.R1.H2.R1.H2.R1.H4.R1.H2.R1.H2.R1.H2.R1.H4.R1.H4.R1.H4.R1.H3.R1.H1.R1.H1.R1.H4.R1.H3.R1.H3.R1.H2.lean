import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2458822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13087637548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707655931444491223180) (lf 14698569875) (lf 16577781975)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 169328347856932) (lf 17248821457) (lf 3326211)) (node (node (lf 10537361557) (lf 139654889193596) (lf 10537361557) (lf 10537361557)) (lf 69823350956079) (lf 16175145189) (lf 3293515)) (node (lf 10773132750418740527108) (lf 99135754491495030974873608) (lf 140203773485231) (lf 12885426183))) (node (node (node (lf 78582687194285503361908741) (lf 109963242962996) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040452267) (lf 712777) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282290327) (lf 59930162520133) (lf 3277079)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 62129722712109) (lf 3309933)) (node (lf 125905692565637) (lf 1695949) (lf 141303419347177) (lf 15435874311))) (node (node (node (lf 1122313) (lf 13893025846) (lf 1122313) (lf 1122313)) (lf 12953460911) (lf 16980386011) (lf 2089087)) (node (node (lf 30238247673875) (lf 15033172047) (lf 30238247673875) (lf 30238247673875)) (lf 9224227824150619963546) (lf 9003074083391570215076) (lf 3391789)) (node (lf 35736342732825) (lf 17248559295) (lf 132507057873069) (lf 3424633)) (node (lf 11208532105) (lf 1941709) (lf 2007267) (lf 13422362648))) (node (node (node (lf 1302673) (lf 125356808634426) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 105784551419033653416149022) (lf 141304359002305)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472877) (lf 1908841) (lf 3440955)) (node (lf 3422855203) (lf 112713432342661) (lf 9298226494919463764140) (lf 3383707)) (node (lf 129205167022243) (lf 132505178579145) (lf 16980549813) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 117659287601196) (lf 1597573) (lf 1597573)) (lf 3288719403) (lf 1613973) (lf 2056315)) (node (node (lf 1204243) (lf 1695811) (lf 1204243) (lf 1204243)) (lf 12685058227) (lf 6778806307) (lf 3490053)) (node (lf 6936696433977169445004) (lf 69823216672815) (lf 16040960235) (lf 3211615)) (node (lf 15369281699) (lf 1044945627757707400) (lf 9372022478413690945710) (lf 13422362631))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715651750) (lf 794649) (lf 16846250171)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 1499317) (lf 59930162274341) (lf 3326235)) (node (lf 10671579287) (lf 140200551833775) (lf 62129722662989) (lf 3342703)) (node (lf 30239724199971) (lf 1925327) (lf 9445818464107209818288) (lf 16912449543))) (node (node (node (lf 13490069641) (lf 126456051843126) (lf 13490069641) (lf 13490069641)) (lf 11879686289) (lf 2072801) (lf 14093884496544365527102)) (node (node (lf 100615985488019) (lf 15435874383) (lf 100615985488019) (lf 100615985488019)) (lf 106115557187757) (lf 108203214782563847118798918) (lf 3326257)) (node (lf 53330676293657) (lf 680003) (lf 139104396091621) (lf 3539321)) (node (lf 1908901) (lf 663631) (lf 2023651) (lf 15033171992))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 3691405331) (lf 140202833862871) (lf 141304224686305)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 7584161895) (lf 3408193)) (node (lf 11476983971) (lf 15369609413) (lf 69826572574823) (lf 196615)) (node (lf 1053944579064422562) (lf 132505178546321) (lf 2023543) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 131952938975276) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 47834326425623) (lf 8389615675)) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (lf 9002857884217955877012) (lf 15369789603) (lf 3211529)) (node (lf 4228128799) (lf 106115691405471) (lf 16040943843) (lf 3490145)) (node (lf 12148121765) (lf 745549) (lf 62129856716849) (lf 1105999))) (node (node (node (lf 73735) (lf 138550545711156) (lf 73735) (lf 73735)) (lf 35737416605713) (lf 1827035) (lf 208915598884972)) (node (node (lf 99516339626131) (lf 123158724870216) (lf 99516339626131) (lf 99516339626131)) (lf 1531963) (lf 13134568224772871192612) (lf 3178785)) (node (lf 14966579351) (lf 1581121) (lf 62129722466349) (lf 3457393)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 974947) (lf 10469212184))) (node (node (node (lf 112711552868493) (lf 105565599039546) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 2072781) (lf 9445881521099734106334)) (node (node (lf 819742003734659206) (lf 16912449615) (lf 819742003734659206) (lf 819742003734659206)) (lf 103916399665309) (lf 131407277777095) (lf 3473717)) (node (lf 123708011454623) (lf 1728707) (lf 139104396091565) (lf 3375485)) (node (lf 1400875) (lf 1712335) (lf 2056403) (lf 16912449560))) (node (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 140202699612319) (lf 1157564759124213952)) (node (node (lf 981871590655615122) (lf 131956697071716) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 7584161865) (lf 3547567)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 110620845065368920025317422) (lf 11543085063)) (node (lf 26941055082509) (lf 6107619411) (lf 974903) (lf 131951865233436)))) (node (node (node (node (lf 2483101701) (lf 102266661453876) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 1108003719927611542) (lf 114248139091603012690067514)) (node (node (lf 12013707411) (lf 15302418532) (lf 12013707411) (lf 12013707411)) (lf 11437512784544503578646) (lf 8634112179769926238370) (lf 3260687)) (node (lf 6375596059) (lf 140200686117047) (lf 9224444023324234498218) (lf 3457381)) (node (lf 15369412773) (lf 745539) (lf 13577312605488242360368) (lf 15033171975))) (node (node (node (lf 1122439) (lf 12214362166) (lf 1122439) (lf 1122439)) (lf 11216124826914795126800) (lf 14967070931) (lf 17249050861)) (node (node (lf 12147990677) (lf 138551887888456) (lf 12147990677) (lf 12147990677)) (lf 102816351084699) (lf 9003074085041039229124) (lf 3211559)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 110016382146554406048989228) (lf 3424627)) (node (lf 15503646887) (lf 1712333) (lf 811059) (lf 12482723864))) (node (node (node (lf 647185) (lf 12482895930) (lf 647185) (lf 647185)) (lf 132504104607889) (lf 1826911) (lf 9445881518900173848766)) (node (node (lf 10330320810210796666888) (lf 123159664394326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138605) (lf 8781695141208057757862) (lf 3424567)) (node (lf 1008894837821505680) (lf 55530236715013) (lf 130307497500845) (lf 3473789)) (node (lf 129204361732267) (lf 1712209) (lf 1728691) (lf 100066027552796))) (node (node (node (lf 5436088337) (lf 125357211287616) (lf 5436088337) (lf 5436088337)) (lf 12550824099) (lf 9371950412022486253726) (lf 3195139)) (node (node (lf 10477894764999764770828) (lf 138553901154406) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 69823350956091) (lf 132506789404873) (lf 3342663)) (node (lf 29140078338053) (lf 8486430125394151096454) (lf 140203907735783) (lf 12214255623)) (node (lf 130304007577771) (lf 1794259) (lf 7986667575) (lf 100067101294636))))) (node (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (lf 8707709976289488486540) (lf 1728709) (lf 16577781943)) (node (node (lf 14027071633) (lf 13422362691) (lf 14027071633) (lf 14027071633)) (lf 169328347856916) (lf 1153045214564843680) (lf 3350935)) (node (lf 10537361549) (lf 69823350956063) (lf 15638241481) (lf 3342667)) (node (lf 10773348923200854310916) (lf 110514274869385) (lf 140203773452463) (lf 12886007872))) (node (node (node (lf 10000343173) (lf 12080242740) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 5839069209) (lf 17114816747)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 105015642841239) (lf 59930162520101) (lf 3408153)) (node (lf 10805829783) (lf 140200551866551) (lf 68726792478821) (lf 3211631)) (node (lf 125906229436549) (lf 1794253) (lf 9445818464107210014928) (lf 15436144742))) (node (node (node (lf 9739988966106397196292) (lf 117659958689846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174686383) (lf 2072795) (lf 14093884496544902529118)) (node (node (lf 30238650343447) (lf 15034081376) (lf 30238650343447) (lf 30238650343447)) (lf 9224218816401005428890) (lf 9003074085041038983332) (lf 3457325)) (node (lf 35736342732817) (lf 9445602264933595480224) (lf 139104127639781) (lf 3449251)) (node (lf 1450151) (lf 1679501) (lf 2007251) (lf 647192))) (node (node (node (lf 1433745) (lf 126456320278586) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 105785658223678075989245982) (lf 141304358904033)) (node (node (lf 10404369013426501148690) (lf 139652339056726) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472861) (lf 62129454243941) (lf 3522875)) (node (lf 2886000675) (lf 15369576645) (lf 9298240007367613317292) (lf 3408255)) (node (lf 837765199746654370) (lf 132505178579089) (lf 2007269) (lf 109961632350236)))) (node (node (node (node (lf 1204359) (lf 123156845821996) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 134154513055892) (lf 8523849851)) (node (node (lf 1543675923) (lf 1597519) (lf 1543675923) (lf 1543675923)) (lf 12148170901) (lf 6913024035) (lf 3547567)) (node (lf 1302559) (lf 69823216672799) (lf 15906726115) (lf 3244383)) (node (lf 99517413499043) (lf 1044949476249747592) (lf 1974385) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 598041) (lf 16846119099)) (node (node (lf 29138736029701) (lf 13422420040) (lf 29138736029701) (lf 29138736029701)) (lf 1581239) (lf 13134568226422340206660) (lf 3391773)) (node (lf 12819095707) (lf 140200551833759) (lf 62129722662957) (lf 3375473)) (node (lf 56628540137507) (lf 1794243) (lf 9445818464106941382832) (lf 16912539772))) (node (node (node (lf 900799099506311300) (lf 131953610063926) (lf 900799099506311300) (lf 900799099506311300)) (lf 16174686381) (lf 1843357) (lf 14093884494345342271550)) (node (node (lf 118208171532435) (lf 15436734566) (lf 118208171532435) (lf 118208171532435)) (lf 106115557187741) (lf 108203214782563847118798886) (lf 3375413)) (node (lf 53330676293649) (lf 811075) (lf 132507057823949) (lf 3187075)) (node (lf 1908913) (lf 647239) (lf 2023635) (lf 15301640216))) (node (node (node (lf 1695903) (lf 12885450816) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 123710025162911) (lf 141304224686273)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 7084401006900703232156) (lf 7047274569) (lf 3440961)) (node (lf 12013887651) (lf 15369543813) (lf 62129856897071) (lf 1105944)) (node (lf 1417261) (lf 132506252353681) (lf 1040503) (lf 123155772080156)))) (node (node (node (node (lf 1597603) (lf 138550008840236) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 1108007568553951430) (lf 8523833451)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 15772475619) (lf 3162383)) (node (lf 6375612447) (lf 140200686117051) (lf 16846282987) (lf 3514795)) (node (lf 11611185285) (lf 876621) (lf 62129722695729) (lf 1695879))) (node (node (node (lf 188423) (lf 139650057355316) (lf 188423) (lf 188423)) (lf 62126769446957) (lf 1794259) (lf 25502392442)) (node (node (lf 10537312403) (lf 125357748158536) (lf 10537312403) (lf 10537312403)) (lf 11585104751532957909034) (lf 13134568226422339960868) (lf 3178789)) (node (lf 14966841503) (lf 35738356162593) (lf 68726792429645) (lf 3482023)) (node (lf 15503515811) (lf 5436448837) (lf 974899) (lf 11543085080))) (node (node (node (lf 95118293049477) (lf 12482797626) (lf 95118293049477) (lf 95118293049477)) (lf 12953460881) (lf 1679517) (lf 9445881521099734106302)) (node (node (lf 1677910037) (lf 16913129596) (lf 1677910037) (lf 1677910037)) (lf 139100906021045) (lf 131407143526599) (lf 3522869)) (node (lf 106113677893777) (lf 1859779) (lf 132507057627309) (lf 3391869)) (node (lf 58827831894059) (lf 1695943) (lf 2056371) (lf 17046683672))) (node (node (node (lf 3288473613) (lf 13893107776) (lf 3288473613) (lf 3288473613)) (lf 12550856883) (lf 140202699579551) (lf 1157564758318907584)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 35738356244535) (lf 132506789404901) (lf 3178821)) (node (lf 29140078338083) (lf 98531217821735768159698950) (lf 110621361578709332567638062) (lf 11543830572)) (node (lf 59926672416805) (lf 5839151123) (lf 8523800679) (lf 138548935098396)))) (node (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 1108007568553853078) (lf 17114833147)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 11437512780695877238806) (lf 1876069) (lf 3326223)) (node (lf 4228112407) (lf 140200686117039) (lf 1941613) (lf 3359079)) (node (lf 15369281669) (lf 876611) (lf 13577312604388730732592) (lf 15033491552))) (node (node (node (lf 1237127) (lf 13087719478) (lf 1237127) (lf 1237127)) (lf 11879702701) (lf 16846151899) (lf 17249050813)) (node (node (lf 12147925125) (lf 139651399532616) (lf 12147925125) (lf 12147925125)) (lf 7010609527555859234970) (lf 9003074085041039229092) (lf 3227943)) (node (lf 53328528793625) (lf 175926222913568) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 127005875298467) (lf 15906513101) (lf 13651140118577370775602) (lf 12885426200))) (node (node (node (lf 647199) (lf 13893058618) (lf 647199) (lf 647199)) (lf 1466419) (lf 69825498701915) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 9076843046387410583718) (lf 3522871)) (node (lf 1335331) (lf 11953832472922519257092) (lf 139104127393965) (lf 3506557)) (node (lf 102815948431523) (lf 62128917192781) (lf 9224480056518695862450) (lf 102265050841116))) (node (node (node (lf 5436219409) (lf 126456722931776) (lf 5436219409) (lf 5436219409)) (lf 12550824083) (lf 1843297) (lf 3227907)) (node (node (lf 1279039888305635348) (lf 139653412798566) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 35738356211759) (lf 16175145191) (lf 3490121)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 132507192058031) (lf 12214919222)) (node (lf 130303739076749) (lf 1728659) (lf 17114783975) (lf 102266124582956))))) (node (node (node (node (node (lf 1204357) (lf 11543371820) (lf 1204357) (lf 1204357)) (lf 8707709974640019669132) (lf 1728661) (lf 16577650871)) (node (node (lf 14027202705) (lf 13423370312) (lf 14027202705) (lf 14027202705)) (lf 1387137825643986964) (lf 1859683) (lf 3416479)) (node (lf 12684861595) (lf 69823216705591) (lf 16175145161) (lf 3195219)) (node (lf 11611185315) (lf 1044949476249747652) (lf 8855513644349823500462) (lf 548871))) (node (node (node (lf 13221568645) (lf 13893009460) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 712729) (lf 17114816731)) (node (node (lf 29138736029715) (lf 16913031292) (lf 29138736029715) (lf 29138736029715)) (lf 9076653868811560468630) (lf 55531981545509) (lf 3490073)) (node (lf 12819112095) (lf 140200551866543) (lf 68726792478765) (lf 3244399)) (node (lf 8412526040113556504708) (lf 1925325) (lf 9445818464107210014896) (lf 16107044871))) (node (node (node (lf 9740205138888510980100) (lf 123157516910646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132504104607919) (lf 1794205) (lf 14093884496544902529086)) (node (node (lf 47832447000599) (lf 15301640271) (lf 47832447000599) (lf 47832447000599)) (lf 9224227823600260169882) (lf 1892455) (lf 3178801)) (node (lf 53330676293661) (lf 565315) (lf 130307900350637) (lf 3473785)) (node (lf 1368201) (lf 15906480269) (lf 2007219) (lf 1695768))) (node (node (node (lf 1695889) (lf 131953878499386) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 123710025195735) (lf 141304358904001)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (lf 103915996946589) (lf 7047274597) (lf 3350935)) (node (lf 11476967587) (lf 13490495621) (lf 1957999) (lf 3441023)) (node (lf 1053937981860438178) (lf 132506252353737) (lf 16443547829) (lf 10469629980)))) (node (node (node (node (lf 1335431) (lf 125355869110316) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 1761367) (lf 8389615723)) (node (node (lf 1812111379) (lf 1695939) (lf 1812111379) (lf 1812111379)) (lf 12685058213) (lf 15504023779) (lf 3383707)) (node (lf 2214846491) (lf 106115691405495) (lf 16846266603) (lf 3318163)) (node (lf 125905692565667) (lf 1044949476249731208) (lf 62129856946225) (lf 647175))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 35737416622125) (lf 1794139) (lf 2072701)) (node (node (lf 29139004465157) (lf 13893173320) (lf 29139004465157) (lf 29139004465157)) (lf 1581237) (lf 13134568226422340206628) (lf 3522845)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 68727060930637) (lf 3408241)) (node (lf 56628540203047) (lf 1925315) (lf 9445818463007429755056) (lf 17046683655))) (node (node (node (lf 1155085) (lf 138550679928886) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 16980385997) (lf 140204578824415)) (node (node (lf 118209782145171) (lf 16107044943) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472891) (lf 108203214755541699262988326) (lf 3391797)) (node (lf 87046200935750735069642768) (lf 1614019) (lf 132507057823917) (lf 3195259)) (node (lf 1908873) (lf 778319) (lf 2023603) (lf 15435874328))) (node (node (node (lf 1695919) (lf 13087801408) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 140202833862815) (lf 141304224555201)) (node (node (lf 102815008776339) (lf 139653010145376) (lf 102815008776339) (lf 102815008776339)) (lf 9298010295745849426076) (lf 7584161893) (lf 3473729)) (node (lf 15235113123) (lf 1630279) (lf 69826572574767) (lf 10469212167)) (node (lf 26941055131685) (lf 8265082710607389065360) (lf 974951) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 139649520484396) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 999917328870719638) (lf 8523833435)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 11437260579116744491030) (lf 15504007331) (lf 3211535)) (node (lf 2080595991) (lf 106115691372719) (lf 16040943787) (lf 3391845)) (node (lf 15369347237) (lf 745551) (lf 13577312605488510992464) (lf 14362001415))) (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 2056411) (lf 25502392428)) (node (node (lf 12147925139) (lf 126457259802696) (lf 12147925139) (lf 12147925139)) (lf 11585104751532957909018) (lf 130307497681093) (lf 3227941)) (node (lf 1318945) (lf 175926223028272) (lf 68726792429613) (lf 3359091)) (node (lf 12282355879) (lf 7315497029) (lf 1007715) (lf 12080021528))) (node (node (node (lf 112711552966797) (lf 13087752250) (lf 112711552966797) (lf 112711552966797)) (lf 16174817457) (lf 2072733) (lf 9445881521099733975230)) (node (node (lf 2214797335) (lf 17046683727) (lf 2214797335) (lf 2214797335)) (lf 103916399599773) (lf 9076870068535266394310) (lf 3359031)) (node (lf 123708011454621) (lf 1613893) (lf 139104127590605) (lf 3416479)) (node (lf 10994736874783114616866) (lf 1827023) (lf 1859795) (lf 94568469331996))) (node (node (node (lf 3288473609) (lf 117660629778496) (lf 3288473609) (lf 3288473609)) (lf 12282388643) (lf 8265145767599913156766) (lf 1157563658807279808)) (node (node (lf 18143888236565) (lf 139653278580836) (lf 18143888236565) (lf 18143888236565)) (lf 35738356244527) (lf 128108608659657) (lf 3211591)) (node (lf 55528357404707) (lf 127008023060679) (lf 132507192090855) (lf 12080021511)) (node (lf 11068532859376786292772) (lf 12470404365078690807826) (lf 8523800631) (lf 139648446742556)))) (node (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 11745452199) (lf 9076798001593970114710) (lf 16980599019)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503480342) (lf 59930430972003) (lf 3178773)) (node (lf 6375596055) (lf 140200686117023) (lf 62129722712165) (lf 3424615)) (node (lf 99517413499013) (lf 876635) (lf 132507192107241) (lf 15301640199))) (node (node (node (lf 1368199) (lf 109963377180726) (lf 1368199) (lf 1368199)) (lf 106114751783085) (lf 14967070875) (lf 16980484285)) (node (node (lf 810733704834072708) (lf 14362001487) (lf 810733704834072708) (lf 810733704834072708)) (lf 9224227824150620029098) (lf 8707908163813707907236) (lf 3326247)) (node (lf 53330676293663) (lf 12953575613) (lf 132507057873125) (lf 3375481)) (node (lf 11879637157) (lf 1679557) (lf 2023669) (lf 548888))) (node (node (node (lf 647215) (lf 117660227125306) (lf 647215) (lf 647215)) (lf 3691421747) (lf 69825498701911) (lf 141304359002353)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472885) (lf 9076870068535266164902) (lf 3359035)) (node (lf 2617548835) (lf 13758963909) (lf 9298240007368016167084) (lf 3539325)) (node (lf 129204227498147) (lf 62128917192777) (lf 16980549861) (lf 105563585773596))) (node (node (node (lf 14026940557) (lf 131954281152576) (lf 14026940557) (lf 14026940557)) (lf 1482805) (lf 1585320401457250336) (lf 3252619)) (node (node (lf 1279039888305635340) (lf 138554572243056) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 35738356211743) (lf 15638257865) (lf 3195211)) (node (lf 55528357404677) (lf 1646665) (lf 140203907735727) (lf 12482723847)) (node (lf 6936768500368374268044) (lf 14698602707) (lf 17114783959) (lf 105564659515436))))) (node (node (node (node (node (lf 1335429) (lf 13892943916) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 14161584277) (lf 25233899624)) (node (node (lf 7674638256168252833928) (lf 647235) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 169328347742228) (lf 6913040483) (lf 3449251)) (node (lf 12684861589) (lf 69823216705583) (lf 7449960491) (lf 3342675)) (node (lf 12148056227) (lf 936859236700815496) (lf 9372026984762365821102) (lf 1597575))) (node (node (node (lf 10000375941) (lf 117659824472116) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 794697) (lf 17114816699)) (node (node (lf 29139004465171) (lf 17046683715) (lf 29139004465171) (lf 29139004465171)) (lf 12953510069) (lf 59930430971941) (lf 3522841)) (node (lf 14966595743) (lf 140200551866527) (lf 68727060930661) (lf 3285391)) (node (lf 1368103) (lf 1794255) (lf 8892402629997261095088) (lf 16107233392))) (node (node (node (lf 13490004101) (lf 125356540198966) (lf 13490004101) (lf 13490004101)) (lf 12953460909) (lf 1843405) (lf 14093884496544902398014)) (node (node (lf 84023517546408279781031942) (lf 15302516836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115557187765) (lf 61029942616103) (lf 3244337)) (node (lf 35736342700049) (lf 581699) (lf 139104127639725) (lf 3506553)) (node (lf 1908903) (lf 1695823) (lf 2056439) (lf 14362001432))) (node (node (node (lf 1302663) (lf 138550948364346) (lf 1302663) (lf 1302663)) (lf 3691405347) (lf 140202833862875) (lf 141304358772929)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971885) (lf 57731273498697) (lf 3375425)) (node (lf 15235063971) (lf 125907571875973) (lf 69826572574827) (lf 3539327)) (node (lf 1053944579064430763) (lf 123709085524113) (lf 2007221) (lf 13892812828)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 6376054807) (lf 8389615707)) (node (node (lf 3422724115) (lf 14362001475) (lf 3422724115) (lf 3422724115)) (lf 12685058197) (lf 15772459235) (lf 3178761)) (node (lf 2214846487) (lf 106115691405487) (lf 15906726059) (lf 3342687)) (node (lf 125906229436579) (lf 647245) (lf 62129856913457) (lf 1695751))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 62126769446959) (lf 6376087635) (lf 208915598884972)) (node (node (lf 10182728842672787832836) (lf 117661166649416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12886393012) (lf 13134550210374361710628) (lf 3522847)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 68727060930605) (lf 3441009)) (node (lf 10846928735012479320070) (lf 1925339) (lf 1007735) (lf 17046757502))) (node (node (node (lf 95118293082253) (lf 139650191573046) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 15101173917) (lf 140203773386943)) (node (node (lf 118209782210711) (lf 16107823216) (lf 118209782210711) (lf 118209782210711)) (lf 103916399665325) (lf 108203214782563847118569510) (lf 3424565)) (node (lf 106113677910173) (lf 1630403) (lf 139104396091597) (lf 3219847)) (node (lf 1044931881714614408) (lf 909391) (lf 2056419) (lf 16107044888))) (node (node (node (lf 927837191354318982) (lf 109964048269376) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170915) (lf 140202699612375) (lf 141303419248833)) (node (node (lf 120409073868947) (lf 126459138850916) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808193998979228) (lf 7047258185) (lf 3522881)) (node (lf 8338730055520019054755) (lf 56630687899719) (lf 69826438291503) (lf 10470088732)) (node (lf 59926672416811) (lf 8855446076609906966672) (lf 974935) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 1108007568553951382) (lf 8523833403)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 11437512784544503578662) (lf 15772442787) (lf 3244303)) (node (lf 4228112411) (lf 106115691372703) (lf 15772442795) (lf 3424613)) (node (lf 12148056197) (lf 876623) (lf 13577312605488510992432) (lf 14362402902))) (node (node (node (lf 581639) (lf 105565330604086) (lf 581639) (lf 581639)) (lf 11215908654132681342992) (lf 1794203) (lf 16980599021)) (node (node (lf 10537312389) (lf 131954818023496) (lf 10537312389) (lf 10537312389)) (lf 103916399648923) (lf 130307497435301) (lf 3309861)) (node (lf 35736342749213) (lf 175926223028256) (lf 68726792233005) (lf 3391859)) (node (lf 15503581351) (lf 14027432133) (lf 1007667) (lf 12214255640))) (node (node (node (lf 918820095555379332) (lf 109963645616186) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686353) (lf 1135030266031079580) (lf 9445881521099197104318)) (node (node (lf 2214797333) (lf 17047347326) (lf 2214797333) (lf 2214797333)) (lf 139100906021037) (lf 9076870068535266394278) (lf 3408183)) (node (lf 123708011454609) (lf 55530505183301) (lf 139104127590573) (lf 3441021)) (node (lf 102816082665643) (lf 1958095) (lf 1859763) (lf 98966515908636))) (node (node (node (lf 3288604689) (lf 123158187999296) (lf 3288604689) (lf 3288604689)) (lf 12282388627) (lf 9371954918371161129118) (lf 3162371)) (node (node (lf 18143888187405) (lf 131956831289446) (lf 18143888187405) (lf 18143888187405)) (lf 35738356244511) (lf 15638257893) (lf 3227975)) (node (lf 55528894275619) (lf 7896134315035445444742) (lf 140203907735787) (lf 12080701492)) (node (lf 11068532859376786243596) (lf 1761491) (lf 7986798647) (lf 98967589650476)))) (node (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 12819226795) (lf 794711) (lf 16980599003)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 16577454263) (lf 57731139264549) (lf 3211543)) (node (lf 6375858207) (lf 105015911309487) (lf 68727060930667) (lf 3244397)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 132507192107185) (lf 15301927012))) (node (node (node (lf 1630343) (lf 12214460470) (lf 1630343) (lf 1630343)) (lf 132503030849709) (lf 1843419) (lf 9445872513900345131196)) (node (node (lf 1237015) (lf 14362992726) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 9003056068993060733092) (lf 3309867)) (node (lf 18143888220177) (lf 12953575601) (lf 139104396091627) (lf 3408249)) (node (lf 1368229) (lf 13758931085) (lf 2056437) (lf 1597464))) (node (node (node (lf 9961593105864873607174) (lf 123157785346106) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 69825498701855) (lf 141304359002337)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 106115557073053) (lf 9076870067985174806694) (lf 3391803)) (node (lf 2885984291) (lf 125907840344261) (lf 9298240007368015970476) (lf 3359103)) (node (lf 129205167038635) (lf 62128917192721) (lf 2072821) (lf 10469531676))) (node (node (node (lf 14026940553) (lf 138551351017536) (lf 14026940553) (lf 14026940553)) (lf 29140480991253) (lf 15101321425) (lf 3293443)) (node (node (lf 1279039888305586188) (lf 139654083887216) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 69823350956087) (lf 132506789388489) (lf 3244363)) (node (lf 55528894275589) (lf 5436416069) (lf 140203773485287) (lf 12483354682)) (node (lf 8707709976289488486564) (lf 14430134419) (lf 17114783927) (lf 11543273516))))))
set_option maxRecDepth 524288 in
private def p2458822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176a53ec51503c929ee2ee819b097529e60c281db03f929de0ed816e942f16f42e08a1694eb182c3234a738e9619dc0004a718416165a537c5fb0af21352536c25d015225da381c703073d29ae21488ec92ef0a0c4bb80d88d1b1a341264a6984da0b3c1484a6784ba0a6a532c2f30499298e054828294c31c642564a5f84ba0a02488c0c3018219f22fcc631130e166a126c0c50bf20a6211ec24d047a01ba3acc2371222017a38cc7590e3122ee29386308d4f22ec21587d28d171a2c35346d58dd20cda34ac69500bd1a3636a868d0dce0cda52ec4290fa5296e24384c8926f186c46b861d115224da52cc5f10c0d295e0cf829094ab13cc25d4a538be2213a37fc6ff073d29460a08336949f17b447d4a4d89ee12ea525c3690981292602a820683d308740b481e88d4b1c4c3524a4786ce12fa522c2d703be081250fc48d09ee287a521c2330a5e290630882f30c62254c19a4a3f806600d414d4a3d8c8e277c3194a3b895a28e62da863093c318fc1de89e0946f245c1404a35812e1a7621b80f0815f000405786770e961a72519c48d06c613d425f4a318fc613c43f84a2f8bc6066c1b584be92af255c506c7e308561ec24abca0d1412255a516c5dd0c3612342bf854309ae194c28c84bb036606dc189819503c5289e29f85750b45255e3f584e10fce1f844ab8a250fd20dd43008a270fe20f941c28a2906ba0ec4515c57509261352514c46507fa104a513c60106ea138427687ed12f20d8c23f8384944b10943d84a2385fe0cd2510c95d13fd255e3f787eb09d21fc427287ed09c21f9c3f08956943f062425d4a1d928a1d42121c24300dd255e2f1836312ae286e29e8a19891e12e250bc1b909b528562bc81b909ad28365068a090fd5272e30d89ca941b28343034a138a0a16b2508c259048a01ba507c3e900dd283650587f50bd217b42f787ef0fd211a43d8842b0fc60dd44bc4a0b8bd6181a504c4290f61281e12f8280940b121c2564a038e9e19e2500c37b09fa0dda4ffc60b0c6127f64ae863093f71d0c3ab464b86ea27242ea84da8c93192c2d7864893f3185c15949f78b6616dc323493f927e0a024fac57d048616aa4f4c5f5060a0a62190c9e900de039c19082be93d3075c4f449f386c612e24f8c5690b2927be1ba841c93db124425d46fd8dfa0e7a4f5c075067527a618f82bc93cf0c94193806e93cb11a42fe86548623076c161430f861e0c424f1c23b00dd278630e861f0761277e3af87508e570c6c18e806e8e371cac38d49dd83b607fa4edc48d09712766173818b0521275e2ab84ba8d571d5435549d593420a1a4e9c51b0b4d27462a484ba939f092c2a885ac939b17ec4e5c5790ca51b3614386858d0a1b324e4c3750c0210624c5c94106751a16342898a9373182c29a86308d831b0439f49a7934e26e24e3c4e9138b1bbc19d49c38c2218ca4e0c2ab0f6d1b0e2e382be83ef07dc36186308eb31ccc3ac49bf8bc60d8c25f49bd8be209744b682849377097414249b9890e139425749b7863217fc32949b58bda266a4d7c9af00290f160fe81ff078a015a188c31100dd049610c812500dd24661e883d307151ab634586ac8d871d6439986c28e2b246438a4241848201ba4d9c72d13631d5438a49af869a0d3c1c449ad86260afa4d5c363098126a61f2866f0b59269e38a86850e7e267a4b2c5fd082d1a1e34387410c0d1bbe37789650c0d269627686068d831d5436049a39346091c125887c93471ff412a881092d725ac38a49a1922a1ba24cfc4e50c0d26761f2838a933713a4303499987f6028242ac3630a060e2238bc7430e2d1dfe42a877f0029265e12a85a4932b131c3224993855a1ed24c8c2550b5504b609680f08e571d84395498f80be0e7c34a874f0df926364a9833a8e231c4c388498b8dd20cea4c4c3f70831261e3a9872c930b1d7c395471d8e861c7236dc68b0db51d7e3b0875e93071d0c3a04129891a13dc26b409d82520274068498188b2190a4bfc3f7082d1b663b287430db109462a68251040e01f42d6497d850625ee34586d292f30fdc20949778d9a1d5435147358e6a16ea4bac26505e60a624b9c0b9052122be3e08425115d25c6156886e92df24ac2d6469b8b6e18ca341c05f0d061a6a4b6c6cd12d71a1439f860692d305ec14049678e7a181a4b2c68b0e9107be159863103de0cd24b1c54d033e12ea4b0c54d0975257e0a4833692bb24bc3ab495b84be0a0a4acc207040605940f44957887e111c1d84955866e254e37487538eaa1d4a4a8c607129f1cfc4a6c6850ea618ca4a5c2a9107925263b0871a928f1b9c4a2c7610da9250e0b3849892831d043a186ea8cfb000402f86790e9e1a5233dc0010cfa19ea49fc6d1127b1ccc38c493b84ba0a0a49cc68b0ddd24de2218451076124d605f829892670184031832c926300041cf867b0e761bfa497c6870d9d24b61f582570b5524ae28d8634925314d4493c4e5124b181c491c73f12431a143a986348d0300043418680923f1844318491d8c62181c48dc75312331d5439f49178e7e24563aa86cc9227017c11c89118d261d2c362490f85be05541a143ad875a00522b5c1ad0ad6132a486c90d083e109c457490d91b21084458490b883e10a43e34909909213a44254907920e23bc27488f0920f13b427288f6920b0bcc481c2330669) (q (ReplayFast.packedGroup 6 0x1f7258fcb1d11fe19a44764b1d8cbe19744744b1b87920f3c2cc4b1985ce0ba43ea4b1786a20d4c2ed4b158cda19ac4744b1382720bdc19b47098e120d6a34fc69f018d2c461e783cd0c852c3e1a4834b0e692c362b284d6961714a437f4b0985f22be2583c5690be6190a582c48509592c0e17c8a508e1f21cc3874b0192b60be45804ae780122b9a342c68512b52c064d0833695ff0c04181867e95db20945764afd829205043f54afb9082004c00480110e7126ce4d9859695f3185c57a4af789aa136c112858695eb17cc2b4864495d300245744af388b6117c4c74af1900e20442a7870180121c02577c0110e0d2bb6009801100121cca387c0130022002439b46a98d521c3a35fc45906da10520eac50700021afc0ea47018022004c3804aeb8baa104a574c01300221dfa573c01300221c32572c5f5052d2b8e2fd857f09a92b86472817715bf224c46087990cf92b76117851f131d2b6e2bf84930a312afe0ed8abf002527ee13d89fb0021230e46184290f8922be45788c295b322b421388c295af16fc15f4ad58e7610943984ad3908a2b4621487b6945b29ac3e949e98e9610a439d49d99216236421287c8935b09743c38283122a1b5a457c41f117d22a641e842b0f6d2296457842108561f1a450c895113b1f2444cc42b116122562148891884e1f02446c415082e18041bc488b8bc6221624785da90db09ec13c83aa90770984131867a8eef18ac3bb82be903f09cc19188018c4e0af23f0c62713591b0e2e686c28f7f178c260479b84f20b0a3c8c5bf0ba2102a3c3c25d05311e0e12e829689b313642e484dc8eef03bc1d5477383ae076c37d806e8edf00ac02b46b394e619ec35986ff0a66060a3aac4f714590c8616a8320802b1e9c00a474b8f361d2a3a1c7ab0e851cee3b5873a8e731dec39c47378f061cda399c7770e651cc63cb87308e271e8c389470d8ede1c32383c79f0e0d1c163d787048e031dcc38046fd8f161bf23a7c3d313d11d362f089d887631e4c1d846e58f221b921a7c03f069d0dee1e9837a86ef0f4c1bb437987a60de237dc7930df50dce1e5837286e30f2c1b84373868e0dca1b8c34706e10ec63c383b08027004c1d8400980120ec2008c0110761005645080148e97225400a4743914a005239dc7bf00291ce641d80148e6f21b400a4733903e0052398c89100291c4e44e80148e1b1f8400a470791320052382c8a900291c0640080148dfb221400a46fb911a0052372c88b00290eae1d58014869f0d3c00a435186a200521a6c34d00290d4e1a980148d931b9436446bd8dca1af2354c6e50d510e7e386839e80031c3400046bb8e761aea35ac73b0d691bde39d86f68c331d3c30c46898e9e1a22378c74f0df919e63a7867880bf1d2c02f41218de204822ddc7430b751a4e3aa86928dbf1d5436f40218e260082357c7130df51a5e39987308c331d3430c45bb8e7216ea349c7370b750fd638383f48d131c141fa439f8e020e7a090c6af0241017e349805e8cff1a5c02f40218d120082000c67f00012a4e2618a92922300cc4884a2d8bf628b2190c273064127861a689e08c9718043254a458bda267a2b5c5f70ad528162a38a449403139450249e9869e28024ecc26f13b115ce13289e8835f00d40d741b1806a06c21fac34907e915c61e7857288c70f3c2b84461879a118a1adc3cd08c101161a2835a806300c402240438062010a1b9c03706e50dc601b8370818f00cc06349638bca258a540c3d715012b361918acc9467178c519404b8072012a1f6c3d107d90fbe1e883ee81a300ec068458587ae161223bc3d508ed161e1eb858692870d4c4a1449986a6126223cc3d508f111d61ea847486f70d3c1bd4377869e0dda2c4c3d70b110de61a7837894fb088453e4a35820228d204ec03b01392b3e2b484870995280e300837509a91a6634c805e8d3f0004501869e959b17fc313865a959706dc11446798cf200023b0c1dd03fd1b8e4e180db0eba0ad436ec6f10dc504963b086dc8103020409249e38492278a564c49102dd2b1e2e784d6958b16e425646778002060c33b874b0d652b0e25685b905091cd63b087349583076c15e4abf8c520af255ec1dd02dd2a163af873c8e831d043058a84957710d4218865495730f041e18202956f18cc4ae8286956b09cc4fdc62903be0af2367c9fb0d9d2ace2bb86529563182c505891b0c5d2abe1dc83c10b512ab62a684bc955719942bc85a48d63017c349874b0d611c9e2a681950979106e2bf8652882b10542e5841a8d331c9c34c42c18a36081a15dc2c10ba60aea529c5eb14a527ee4fd89c2886f10d421b82be955317bc2f888428db31b6453a4a998c1609745464a9395262a62553c2c906260d0a552c4f90af216aa551c8811543182c31946d38be2181c3a486f10da624ea54fc5f10a36249254ec1710a0212f254dc60b150d2a662d585ad078214241d84a9789d213c445a4433886610c42094a4f8bd6293a4c0c3bd07720e1218bc56513010c5618b831500dd2a562e8865095270d341a7838484a70aac3dd424184a6090232cc329065601ba32bc6590b8e195a261c3d707a216aa25ec4c30b8212f2548c5350a5e23c2547c48d09a92a365438282951702fc20b4a89891a29ba543c6cf150b27ec3194a83817e116420b4a81891a123c2c44a7f8c0a) (ReplayFast.packedGroup 6 0x6241a784da8fcf1f9c57348538cd6264226ec60109fa0dd426e477d8c4218ac5974223843e088c0b7441d87a60f541eb85fd152a10723b0c011001202f238ac5410ec11a462f382e512e519b630685230c61010e02189ce888329844dc411b8bf6046a021c04310a21c543be866d0d22216c22086068efb1c54021885109361df427084ef09ca13b442b886310ca09544d48baf10a615d41e0856090a7214427084ef09da215c43289a90a822e823bec9eb0c0d1c563be885310b21d2439f897b0ea6112443386c702ee05fc34d8283014e19ec31a85330a461bce5c786fe8d8f1a6c14046a582f614d414085b70c61110627084ef09ca13b442b886310ca09545d789a90aea153c2208ae88d2317bc2f885eb10ba20d443489371675128630d8ba30bf6272c508831b141d011653986f30089122648d89fe86e71c54256411b8b060c6c32940438f722f140218863175213f4244811b0dd6260c1b944898bd217bc2f5885d10d20dd45ae411b8152010c4318ba909fa046c14189150e7e0dce3038bab1761046e250817b0086218c0a083370676083411582f101522ea427e817f02e21df4429825b04ba20ec41a86c70372180c15281cf017e010406c86a30d4a1aac3a384890c0e13b411c4043894205fc0bb8ba906fa010c3be885310b217b427286070e7a1d244a4893912f61a2c35683730f7202a40a082830676098c17586790d2212240188b89023603621b9c5ed0c0e1d2449c8373066912862508a271752138427284ed10c621943dc8bab178b10a442f4bab97562f06212885c97570f945e44ba78c0225e2250c4a1050d289e48a896d0e7e27ae2f68bab10c51abe35d867e894b029c33d4489828601cc07f444d88d20e062fe841286e717b4303873d0e92252449c897b066e04dc0a182eb0cfe19ec41d8bc085d7083c10584ca80871df442985b90b62121c24482eb089a215c27786070e921d1c49c897b0d5e0a0c14080a7015202b425286790dea1a441b98043028627aa1b9c38108420dca226c48710c613f422689cf974e217a24ec65d0bf6272a226c49d10ca0f94226449d8b6216e42768bc4889b1274433848710c6216c33489cf089a289c574444d893a113443349cf893a110443342eb87b21274433833101e609f45e384e109da21945d3885f0cd2273c1758b6c9793216c3008375176a0e1451483bd15d12f1e2d885b9178b181c3a4897b0506128605487b8893b16d45e38631093a12845e24bc78b6216e43ae875712f6260c140849f0c0d2f1624388630b722eac3a4873f12f626c43a98281094628e24e7c669139d2f0e0bb817f107619e45e0c0a705052efe14085b9095d2ef60bb867a977705ec11c4bb9891a2ede2ee84b8829f054c0a74bb58aea124c5014bb38aea124c26b4a49849629225b6c5df16d92ec62768864829f053c0374baf8cde0f942d549e18bba2782507caa51746283a5d6c2ad10312a262798a889757181c2f588690bde21742f483f7174e217c234841306ea2ea642b842b0f712e9e21487b8974b11a4331865093e7178c4f94ba38af217ec32881330ca52e8642d8447087e2ba25cfc5050b552e760ae82808d8b0bec17e86c495bb183429286308d8b017c36286330c6a18343078add131e14dc11c4b9b82920cea5ccc23310c92e5e031804a972b08d456ec52d15b92e4e09880d0972311a420984150ba20ffc068812f0ca91dfe13782710efd2e3e3078632971b14b431a4b8b850e0a04055883a97131a5433f8679107602941414b85958a0a0251cca390955147e28f8b84970f08bc56e898f170b183431845678ada159c4c74b8389c617cc2b48a5a959f138c56747198e3218d25c0c9ff05fe25525bfc419082604c45bec09501a12c2e57a85b50991147628e8b0a95e715a457a86490c262bca5bdc4930bb52de630a8642843716b42d1821b0b112dc629585968e371c6c2644b6d96e214fc5b64b7782f60a1a5bac7350d952dce1b5802d09792dc631f861d16db216c2218b6c93c3152431f89e10b9e12e25b7c48d09b5223605f845911192db62288ae893a314044e845bb8b761d5a5b5c2fd043b04f419b4169843a05a2142c17f05092b0613c8ac084af09ec07482be82d305a40f2424384ae090a5b4c25d05fe0a625b3c3710dee1bfa5b2c96d05052d8e1de879087e716dc32243f187e20fcc4984b6184ea09dc1a64b5f8bc60d8c5ad84be96bb11a44bc4b5b8b8217542054b59931a18d25abc2db0fb5261632189850b2916062c08652930f27fc4c3859696ab18c44c3859496a718c44ae828096a312444b14b4f8fae0b7c3fb4b4d819a0ffc4e440b185ca02c41484401880209c42ed4b4b8b8612e25a4c8b106ea2362086c2f7066e043415a4b478aee188c3284b31879e0f2c242848d16622322390c48f098114e61828644873f14e41cf8720968b23c4472866311e92d0e2b3864496830b6c16c87d4967f0f241e78594967b231444b879d131d2cee18c89e49283250419a49ef8c0227ba59cc2650531051e0a3867e966f12442604b3582720cda599c5e511e52cc62f684c8965f234c009800900221d0a577cb2d15dd156e2a8855b16552cb62a485551657233c009800900220052577c8f1118e153c009800915dd2ca63f885490fd92c9e2f88816964b097c15a4b23828a0cda590c2dd05d2))) (q (q (ReplayFast.packedGroup 6 0xf160d388c30cde198c43988d7096a28744ff406d8bda17c442940058ea6092c28d8005123e216a002c191074e01ac03282cf174e0f1400280f1055a01b25d3c26d03221a42036c2cf04da01b403582c30576189c154832e95e3233c0b483a70ab62f9c28d892295b3022c14d4169919e05a456c88d315cb19a44614ad98b420ea41d0862d0ac2309449fc3d307a207b2429c8cb037221020b4c169119e130e0e381c3098512d612e82ff15c905a640388cf02d212d2273c2f105e62f4432d44b587520e842b088d3096a21cc2808c0f1196146c2f6893f098608ac42984e6927f234c60788cb0bda140428d88c30cc6235c4ff87571306139a25ac501181e232c28d83d307a2307c332866f11ae27fc3ab898315b224fc25a8384927f0f4c1e88c21096e306a429c3d507ae1d2439f89390ea60cd44ff82f10cae235a273c3d307a2181c27588ad03db0d8c1c24169919e303c46581650a360e9c1d48aef02d2216c2738873127e2104429884105e60994243851b0cba19a42d088d70c2e139452c8c1d0e7e1bac37081ec927f216c60788cb0a3624fc154882504be0a044b5cbf70da124fe0bd82a91049214e272885b10e601b403583d507ae0a4c13282f3065a195c46b861714b21cf43a4873f024a24e40f6c9b105660cd40f68a0089cf303c465851b07a20f5c42984e110b63034243825f02f6079e49f84ac82d3146c0f38168883b139461141e7890e146c1e983d105a620940bd81e71082297c368893d096212b4273835509c20e1445641e787aa0f5c56688d70be605ae2728c1882d3188424385ed09ca05ac412826d0586079c0b8816883cf17840358a35052105ae0bd816992d612b20b2c8cf074e01b41d48ba70ab62bc457781e703ca05a40b58165083930465668840883b304420e8c278a0a3096456842b0f89308e2f6817b183325ac500441d87a20f5c429800f0c42146c036806b0bda1394303873f136228040bd88250bc20b4c14882a90f8a034460c82bf065e197420e8425117d30661d3806b017203c25d3c51b119e01b41d483a111a62e9c60c81e50ac205940b68501124630862f6860709d626fc4564c1f8a0209542614c19974e30644674c1d87a60f4438b84ab06aa306e1c28ad89833153446388d30a3617b44934c1784da179c14880b501761bea60ac26901820a6a609c4890c0d2e9e46583d307aa1f142128ba7117d30464658c0f89f6158a606c2ad10492afe46584e513c717b448e49b389d217b44b58a728d4308cc35049a182f624fa350c52b14e6138c4d9429d866a254c4dc4055853a0b540ed8055030a0f041024311934224ea14ec2d5001a001c18881db00aa004c4f186a0852b0a742d9829494771b44497893d0eae28ea541ca830c8d0c862938ab080ab0034003831105aa01541908abe94ef06cc53b4a7994b2097451b49e381ce00344f18a78949706342ac8a4a981315146044c0b84ba0932190c1db001a001c18882d504f201540278013061e279c24b86a10c5204ac190832f0446089c0fd85189813156400941018202102a603c365016e102a602c9f31161300e05481410d9930061e0863e97ff0c145724bfd922a1d4c34d828297f702b441d431185aa03ac315886d06212006189880097f3189c54a43bb8b560eec2d24bf7927a28025fac1e10d412fce510828697e309541a14bef80a6081a559c62315651e6e2258ad28d4318a43cd46998a7a12ea063c6990d42031a5f6c2ff108d2fae29986348d63152c29e8b2e829b1ac40a64a7784f212540c28a7696c72d8c3be4b698bea2da25f4c57d0b492c360d38b0c97cf154c2a08b2e97cb077c2a085750a312d2e2ea8b4a88bb0d1c22e477780161dda5e8c6270c4618943bf403d807a00fc26c456387a60f5c26c455d8aba0e942b14b87846a2e1a18bc601062d159e1e7856688bb0f3422e4bcf8bba2f3a022c3450089128632e84a087e30d241f84abf84f22afa4d4c4f7135129262a98a48976b097c53147558cc21d523bbc62b0eed2e962f18bd0952b199454a4b4f8bfa2e9252ac48d14a927462ee89d0816309c40584af18ab62bc25a0c4f917692cb65a08b4e8ab7151c2ad4ae98a862cb256dc62315b52b8e2498ae28e03201c380477f90b62ba23bec6290ef91dbe136877e877f0efc3b7474f807e1d3a1bdc03f06f50de601f837897c70cd419d82f5029619fa567c8d700122b3a5f0c1df05852f7e1b1840a8107020c1c54bdd8a8e18fa5edc24b0b4d2f664ae8634895f10fc223801286b30d640bf84ae959f235c00980110e09139e24384e709591dde077827b001e00141d78777159e0b0a5ebc5c90b7a12ea5eac1b90c062dba5b3c0cd07fe105a22ec45d08b62d9a5e9c50309712f461b18a198a0628625e7c36b0982123c221845100112dbe27b8b6e979b150c31f4377807e0dda539c17b0a5629ca5e5c4950366135a5e4c6270646194a5e3c5af0c611c6e38d85948e33102c1aa871909552ec60b9867a975f14bc4ff431786ea280c18b84128adf17cc180856f0c892eae43a823310112ea6364870297430dd41c44b898ec62cee3a9862e95cf0c1457c4acf843e079254ac31b0afa194a539c48709c612b2513c5f3159d27ae119884a8667052c19982b302be082433e41d38dfe074c33f49cb88ce189432a427584ea0d3a4d4c48d0336) (ReplayFast.packedGroup 6 0x16bc3194005800a0152120c00504811cae0028c08895f001425746c5800a2f3a35bc0050ec119660028a0e829f00140a744a1800a12822c9c00513c1090e0028242801300140044011800a00422b1c00513f508f6002823c802700140094315800a0c52040c0050101139e002865889c700144f344c3800a1caa1ebc00514210c3e002830e80df00140374361808e0d845d043d3800a10dc008800907622c5a1e8c45502d2077c3ea43a982ee1aca1d0c4fd06ea285a1b3c43b0bb507e654d828083db124c3148be483031fcc2298445165d05a622a844308a21f9a0b2c2f9066d052e179833480cb052c11a833a800b001446984491185001600288d700ca21cc1e988530cce05940b484c2800b1f140028181085622b20c0c3d307a2140c0f64005800a01ac46340b19306282a035c4ed0641000600086b703010196412806b0bd2001403288070a5e248c36240658752210400283d70e9224e4032885b05e6232c0588593066901961eb874912720d9c3e283a91082066403585bd14d20b3c0fc80650a360e820fcc5c70b9a08ac0e5833517ae0bc40fc43d780d617a436243a1859e171c39e873f128a1d4c31889ff0b6e235c2fe88bf049a0bc45608c16816301ac2f486110ac501ae1eb88cb10b601ac1d4884080d70f5c0028a590e7e1d4c3a4893906ce06642f284e300d608ac119880712560192035ca23066a139c46b4065859e1e4c03580650742081c0ff85a10ee602c402b48cb87522104444ca590f1f1cfc33ec7531385138e1d488410cfa216c30884e3118e0f5c4a78a5887af00141e983d709c213a454788ca89c719f442d861109c519f61d488410cfa16bc30588d709ce1e3c412c8c7000a149c1d4884112460f1a3c7c367000a24644038233066a1bac4c186c48cfb0d9c00284e3118e2464403852f13a2158e318891b0d89138e1d48841000a149c318875713060f1e2768a5887530aa41b343a7846614bc4c34367800a0f4c1eb882506ce216c30884e311960ea446385270c621d744bd83a711ae17ec1e388410372158c26f84e1090a17042ea895b01461c621e3c825000a0d9c42d86110752231c29386310eba25ec49c8751024a097c444878f078e0bcc520893b14be043415a8235045e006c0bb808d0cf90e9e412800506ce216c30883a9118e149c31884e311960be449f83a710810ea627188cb104a0f4c1eb84f7091a158c26a81b90bf6210446b82ff0751138e1b3885b0c2200142f684e912a10f5629384e313c50d9e412836711ae0f5417f884111ae24fc46588d7000a295e3a084e9141524fe00283d30372180c5b78563118e138419043d5904a0d9c1d4884111ae182c00283d50a4e231c55087510ebe2bd446581b909ee158a1eac60b000a27fc3a8875f15ea232c0dc856309c22ac21d4c8d70c1618cc1d3c5f50c1600143a8875d128a1d7c49c897b0f0619145118a5f1276085411a8ba686cf0f541eb8acd108217c41eb83d5159a21041b3808907520e9c49d86cb122a251439f8ae4874f00141eb83d5159a2104578836701120ea41d3822f046a24fc3a8875d128a25ec5d38a5e927f00144208af1066e0e9c11782350c6a149c4638abf0d8b001430384e109e224fc45643a9800a210457883a7045e08d412e88890f1e0f1c17e84e70d2a17a42fd85fd0752232c45f873d0e9213a44a2897b14f224ec00d8bdb14ae19e21b3c00507ae0f54566884115e20e9c1198807045e08d4444878f078e2e441b3873d0e921cfc4a2897b0ea6297c49d86c5174d2f6e42080c50f892e9e00d88890f1e0f1c19b87870f06022c08786fb82ba19f21b3c00507a60f4430384e109d213c446588ad09da0e1453b88c706ce1bea55fc73d0e7e25143a98787021e2afa5c8c3d707aa2b342f8884095e3210437386eb128a260c2f883a909ce2b963c181a7000a181c27084e915c90ea600285e90bf6266c46543a7800a0cc4316858b074e0ea41ea83a107ae0cd419d82f105f60bf427386570bf619d446584e914b21cfc3a98abf0286112c3f34abf800a147c444878f078e1a0c5c78b8d0e05295e0ae829a93a30f541eb85eb0be2304446b499f8bca295a4b9c52f0c61233e2f3897283f307e415e48af97f60a1a429c8af0bfa2bc20d1c18f03460fec1a8406d83322742002c8c30f8a2afc46983d707a2001446788530b46169c115866f0cc621cc46b8b91100e0f4c1e8806d08562104456899f070a0a741b188c695e30f4c1ea8af09723233c429800507a20f5c5ed4af192f222ba273c3d507420f5c2734ae58ac6232a55fc853119e0f5c1e8800515ca168a4a0c9410c0d2a7e0c88a68943b0bcc591499f87aa0f5c17882ff11ae198c32b49198bca067c5344853984e233a3bfc19317dd16860c98027040d156e1328bfe80db0f4c1ea842500d9130e45f81c58bfa2e420b2c3d507ae05920b4c4250f8900164678169074e156c5f380050389129625286fe838b0714420854d118e303c46584e5153d0f164918a58838b1534463851b038a303c55f41c5874e0ea41ea83a107ae1844305877f159a235a002c8cf000a130a0b2c3190cad01b645f860512f1001646781690a9a0e9c2ad8be702ca16841e28825000a1cfc03688c70c0e13bc45681c512310f16467806d02d2153446383a70ab62f9c28d8af1078a21040dc899f1195)) (q (ReplayFast.packedGroup 6 0x30de21388b897871a5433f8bc306c1296e2728a5a986b05c452f4c33879e0f343244c31832a2f5a617c4d90c020dda541c9450ebe2a0c3c3488d911a191a1e8c2d70c4217641fc83fb07a22f8615e8be1058530b624a827915d530ae4a2875f0532223453a4955828a2552614c5d707a52f8609580f093bb09ec0748be100210fce105820f07e60a5a0c5c18b13b90c4618883369517173412d85d915160a625c8c443172125564aa8aa0984f00cc01a829486e716d41b94c258c121912611c55701bd308635d81b0983f0b9c4cf4c1d85fe0be441a4c1b89da2392607c52712391a862b486a097df14145f741e78b6e16d40f34bef87d20e2a403c443100d04f63a4897b12b604f45034bdf86c613fc1c24b5584c20ed61da804495d718842ef85da959b178c5ef49df8e7e149c49048af8e4615c2456c187032e1d2a326c6790d7206ba2fcc187032e1cda2d9c9df137104f600d825f05f2185c39e8749024a24e415a8165027a0cd206fc62101bd0dbe1b787e28b63022c05745af826e050c33f437f860608721b0c8af05010d66310863e86af18745bd41bb892a06ea06ec0b501762c5a01ec0dd0bda00f43e640dd8be200f43db85e9181e193460d82ab03720d8401e87cf007a1eec2f481b90c9a306c607846915d61f043b487bd0f8616c42d785b309e22fbc3e58c1d0fa2149c45687510eba1d5c092897b0e2e0a0c14083590956028c0bb835506ae0dfc3c885f916aa112c11a85650f62196c56680dc983b11243264bef8bd2193460d8c0f037204a42bf84f7091a2fba60dc5ef007a1f1a326c5f10c9a00f43db4c099812195209ec08d0279193601e8c0f0bde19343e34c1988a22e8600480131741305e31186250025037602182f101b930462a287be981f17ac01e87d2981b0fa455241c58c4a071220dc62308353026239806e94c329843184bff8c4a11bc32d4bfb8c4e095a0d0c36b03421efa5e7c62508de19424ebc5dd032a275a5d0c0110e752d3e17d8ac7845e0cd2535c0090022004c3834a4f83be2b6a0e9c44513a1037e16b863e81bb16bc2d982b50566037c07080dd0cf6074a199c5a3010b02142d241bb8376136a09ec13d066528a63a98aa0838b11bc32a403d807a17b42f881c507670aac42441c58be200f41d98a6b0cce28a415581c5115128a61558aa8876700f41558a52807b00f42f685f1109229ac5278ba108d217a41fb8979118e105c1bc80cf0766198c3a7c50507ca090c21f8a92876700f453585ed089223e41d988ef0b6623dc456875d12f60a0c26fc0a909a3112c3f743b3807a17b42f8884914d6293c5d0846904fa17a41fb85e312f2105c1bc80cd06c6112c281840b088e10fc05e86b7091e28ba1b0c57906c100f601e827d055d0d8627d8ac6807b17bc51485e909a200f42f185c114522f3c0dc85e909be0d843a785650af22b945f287c517b616c42d785b3115a149c215875d0eae2d543c4897b0e2e0a0c14084ab015602940bb83b300891d3e2f48a2903722f3c01e85c10bc6137c1b08a6b0b7e2d3c3a78bdb885622da3a7cbcf145200f42df81b90b82178c26f8a6b0bd211a432d82f10e9e16cc5ed88ad0eba24e44bd833717ef035c1414bdb807a28a40dc8bcf0b82178c26f85e906c21f1621588b28e9f17a41b08be489bf17bc53585b30bd2238446d84df0af2237c456875d0eae25ec4c182830152112c4ab44df89be1d3c26b403d94522f3c01e44d190ea0d84215886e807b06e453585e9007a11a41b083f712f22f945ed857f0af2134426987c517df0fdc2348965019a25e451784af069d2f6e53583f7037217a40948bdb09f61f1621588b30f8a22da5f2c42b11712f6e26b8493147710fc51d403d8bde238401e88a4919713ec2bc84d8807b17bc46588db007a15fc2bc88df0f8a0fe422389fa807b13f42f788cb11b617a401e84d70b9e17543e288df0cc62f6a3e2c5b10b6613b43e24ac7958e2d3a5edc3e5174624b44fa806e945317ac2f788e3037229ac2f486a709fa0dd426d8a290926111c5674aeb89fa0dd457584da979f112453546bf817e1afa5d3c54309812e862f685ef11b92e6e5bf840a94d717b453589e09727188c4454a6b8be22b4c4ec8a6b0c9b17a4450836183720fdc1d08b4d06ea13f426e88c70826136c571846f0c9a175c24a8b1706c20022465c5e911960ddc5b74abf89ee12345178abf0bb52e4622889e695cb2b9447884ef116d2bc6191827305492b9627884ed11652afe0dc827516dd06060b48180953711cc20b4a8f93a212fa535c5eb14d529062288443159d09d613b82749477111c257800900220d3c4bc497d8c4625f2508c6b70815283e0088014838b0dd40e249fb80120044009873093cf004400480130e95278621488e693a30dac1b483b1136f0044009834c930f004400980090e2525f62bf89b692c312442ed495186d2156425e425984b20fa4549494f94760a0249fc65f0cc623f248dc62711a5235e00986fc91a709cc2ed48cb8b5e16cc27a848d146627cc0b8851b16a5231e01d803f0831230e2be806e917f0de420948ad8b5e22ea439c195101d1f1629387c490b712340ca84be90a708cc5cd48418af2135a412c2f113c9201e228870e8f8b2f1c38c875d014625f2201c5d5080613023c9c27b0e951dce5c984128ec30654246896080ab) (ReplayFast.packedGroup 6 0x259405f878513d6209430886310a5e212c665882e93d705042258c530c69209619884d308d20fdc4b280bf104a24ce1198ca4904b212c432882f104a2ef23c2c44b13d61e12269c46907ee25942fe88c716ba179c2698a3b0c4627943288933025e089c03749eb8eba1d5c49c898312ae0504528833b05e627aa269c4690bfa189c13689e50ca2176c192851109a616123c2c75d0eae24e44c1895702820cec19b823305e21e144324cd188d217f45a38a3a999f1b7c3ae893912f60cec06b893a904b189c412494d929a1ba258bc61b05ae2c5a666c0a919810eae2eb8277145e0eaa563c2f5158d074e0e9840a988f15146234ccb85e62ef2664c195174d331e2fe83fc972b0cec5c78b950c6931960c885e70c4e09b45348a7718c93316282819506c62ab2661c2f31386254c5914c8193a23202465c1b9119533064e1895d12b532fe1dc8a92997b0f042af4cbb88a611144f34cb982f6297a625c337177a1ba448a8c4a996f312c3c341e5864a079416146df8a5e18d20f7c6110dae251436f87530dce07ba4a3c94712052ef619b8947928e1e1a4f6c17f17790ca62ff81b506520a920e5c1cb13d9316639584c0800309a400043fd87fa11bc20b4b3398b22ccc4184cb5994e0cda509c3e914252c5e1918273162d20d612e825f106932ce4f3853f11d12bbe5748aef0a7e23c2238c4710ca932c627484ca995f0dd44834cad90be0bcc4224b058a562c142ed414789c21394277814711f132ae179884c962f194c55d8c010c7e14241d845158a2a08842c243b18762004458b4ca98c36189c4334ca797fa1ba2650c8bd1941283e31186250012305c5074ca58a5e2d62461c6630caa194c23688c2825b10f40964ca383220a42650c88f0f2a263a5d4c2a910951e1631389e48473244c11c87851751327e15487d8993b2c4430588d08ecf182c3ae876713fe159c3224c9b8eba2a82643c67b107605cc1404c338a7a2e82613c35f190d25062f584ed046625021f9c82d06ea209a0a1cc33184e17ac19a8337028604dc1f989129933002c001873a992f0aa43db4c95852e0a640d681ab1221324e31e8ba4990b18145754bd38a362f4a06ec3630bc6140c0cc84bf16be17242e7849101b90a76642829c992302a449d4c8f814624ea644c3030602244a616cc2d1911323630e8b90991709941264c8995d609ec1a74c2b84ba17d417f8c2b187d321e2a584bc990709b464145258a6e14943814c778c52222a14ec9b902f60a743ae822d18ee24e459a444182f61102642c301060626e40bd875d18ee24e44bd833b171604e2641c2d1119d32062a584b898ff02ec05a874a98fb18ac4e84c7b828202a4580467d8cfa1ba2557c5f5155d31e605489ac86230504054831098ef26e4118875d0cfe25ec5c54c7582ee05fc0bd89150ea60a0c4ff866d171e098c3594c73816602dc3a549d5828202a44ea8336911b1d7c4a28617111a15ca638c2ff12a9005605d80b5002931be22587f098db08bc09c44418a6a110234cc48f0d3100be017834c98d7129c4ff4c698c56004a62ac7510c6527de05980b70e750396229844501c91ca605d80b50e751af627584e51165141e0cb8c54806f00dc01a84cc822b09944a281250ebe156c4fc8645042a141c4fb84630d7a1ca2063c60303720a92049c1150126031a633c51702da126258bc00900262c5a62cc5dd0bc220aa4fbc2650c2e31642ad41198ebe251408c811513ee0a624ebc4f713ad044e19b833500ee044a55fc5e3157d292e2f18a4a950700f45414995807a2652502c3a514092c2e2f98b0a8347178c0d14abf8c062afa632c5e701b926b601e89ac82d717b40b540a184ee0282624c2d718912fbe0248bee83170b3c0c540e585aa0392201c5c308051d862798760923717fc48d485b89ee216a525c49114951e1e01e87868f0700f43c14c238bba308a5b3c60516cd27b62f289ec972311245c84ba78bba2e9a5ffc5fd17fd2f3e2fe8bce95e317fc578441b8bf6106a0ddc60303752f9e2a88be68d63152435849d7891a275a631c2630505318601d80cf00dd317e11a8c5d82860cea064c73d0e92251449c897b16d20cdc49d80c914bd31163e68c450f95163e3a8875d0ebe24e4322858f0669314662887b498b70aa43da4c3d8aa2037a46bc93912f60cd419b8235045e30f22aac5550e010676008800911ad05360ce8a688227044c0a64147940622e209cc139028d3166159816382c606c24eec345069612aa072c9dd0c520042064c10f0df5028606480e501412dc61198b7098af146c5004c55830e1d0a4cec50513390d1e1a3834b0991314e29787f098a31ee416787b2989f0aa44224b0d95fa0cda557c9450ebe156c586864493db063c4f649d385522132063c033018d258e4cf85d712c525662a685ac8acf15944e943c395720f0c557822112b114b62968566989b084c2654c4b81a624ea624c54703be07fa623c48f09752b0e4d88ac2988b180c0dc81288c2b185422d8646988725a429a8bd88df7006c3c3808b0df5068e1b18a330346102a37dc335066e1e0c03b820b0df528a629a8b808ec728a43b14c418e82181a61fc7511541265617f89450ebe265425a4c3d826e2f0a585c56912921d7c5854c3b830a06cc0e74ba7891e2e9a502c54705ae077c50281ff0492015a61cc42710dd)))) (q (q (ReplayFast.packedGroup 6 0x14f45d98575174a30ba1acc2cd06b124462218c189213320c3d848c7971e0cd419b8137170d210601e882589da149c492476f84be25a2359c1450675081639f87530d361da43de873f0ea61d244bd89c30f721a943d9866d0f860a04141817102fe05dc319860f040a1acc31a42058e7e1d4c04480a70f620b54002873b08a6014c222800903be24ac102467583c20af224cc4290f750c1e293867484230c1c15982110c89069627d809b8bf62102016c02d0932206c05181710f760a1c497875710fa10a443b844910fe2a8c3318cd104ad00b60d281890932206c01681710135069624c802d104a1dbc0d2482582e2126440d8879030a1ff429580a309da1c643a4873f12f62b0a3b7c499103600b40b8818501371cdc04a809b0f76028c3b74423884621d23b7c03d050e245439f860709d213c4212887b10de272443a4719807a269233ac03d09da079c48e45f98c0e245c14345178c522f82283c3a3075e158224cc0b50bf1095e212887483df179c05a8a68820b14044ac40e98bfe13ec50a4031806203a464182a9017207943e887b70e761ecc3dc827105e609940f7876f017e04144cc41e582da141c24c40e98552233c138873b02da1d0a018c2a90062145c3e8403185520a34412803102e2179c39d87b30f9609c41fd853502d61f342fd867501d2112c38c40e98c4e095c07481e48e3300c40b887cb0f6614d40b587cd0be21c643dc89d905e609944e481ef1269209628b87b68edf17c401889750f711c6628b87d10f661f2c3e087b70f72184429a84ef0be2247228bc16d0a2e12621b9c37312391c1e27287068d1f10a43e646758c462dea28bc51711f21a3c4614517833223cc0c8881302e205ac295876e8a0f204c3b783310b1608cc33a850711f217ec212851711c1141e38c874912720cec19a81410fe6141c4e9476f927e25ba38cc5ed0c0e10a4274893f11d51a3e4b785fd0a2f2d741ba8be482db1264018816d0bd200f42f68aa9102e21242f388a907ee13f41ba8ae308262dfc237840b077a2bea0b6c7f902da205c21488450cc6212c119852f1152109442185fd16ba0dd44848607123a1d242db893912f62fdc19d416d8ff22b4c3318ca5109617f41198b5d08961f640a0833b11521bac1ba89831212181a018c03117de00c424c89d90cc632944f54031893200c40b68429101505b640287ff0ee217f43318b5d102210ac4018375101e13a452c87490e7e24e43a9894702da2092206c5270c6905b60a08b9480631264198816d0cea00c4157405f88a60fdc63b8445076100c60b683f70bfa17c42f38429114210ac0188afd18a6301c229885f0ede2f4464182d1088a176c45683b101d2145c16140319286251c4e585050f32230444983f70bfa231c2f3833706760bc465682310c4e09b402f85db01ba1a3c24288e50a6a10344f084e502d6296438c817d02ea1d24051803112221a2c06c440d8bce17f4206857916922b8c5ff8981076105b6331833107ee11a44b2809d055e10ac225816d0282255c63784d38e7e14bc490416d8bce0fdc2348965017e17f44638b5d0be205b437386eb128a260c303893312ea219445b826d01ba32ba0b6c33706760bc4179823310ca189c136865b0bb60b140b68a7c8933134c24c896f885223aa24cc4d315a6134c24c89d8928f0bf459a449989a612644a38429101620a44748233199d251e21488a11052251c06acc4b01aa035c4d649478a0a0fdc2fe88c705e232b431386530caa15dc2be846f08e601bc4f3804907c60d741c6449989a6126421488a1101623a44a1823314860cd419d8bc505e22bf41688c8317f622b224cc3f70bfa17c426984291142231c40585050932250c19a8337161a08ac6298bc505a2320c2228a93115a0fa42718bfa92871ba43a989431386217a4a1c3f70bfa231c13680dd11ca1e1629a863489330fdc2fe88c70bce0bc4656862704da194c32a85db01ba15e42bb89430932320c007816d025a0b12269c78510262134269883111860fdc2348cd112ca23f405f894705e20bcc65489e489a71e1419884d31185141e17882f310ce0b446418bfb0a0d230e21288e089a7334426947858f0a230c5f7896f139a27ae212833111be2eac667882692df27344f58425104e22941f2850508961fa4054893b125e1bac3ab833b045625ba461c78511862fbc652c9eb139a334c652842504da237c521885c99a71d2449c833b0466332e21288de994b109445288df0f2e03741e388da9187230c5f7c425101129961328a6491872aa44618bef139a314e13282f303de035414c4bef939a1844179894d066d230e46189eb8282112c5de49cb85f608b419a48c39396230c4e6c4251085272e21288a50f2e21743138327064a138c121865906f62fba461caa913d62f04554862704da230c4e583370dd6260c3038425114a1e5c06e88db09ca273446e49cb85f60bf44e548c384da189c038823106761bac21288a513061e5c06e86071186236c2fd84e511b9272e56e85e70c6a146c29a8537171e2cf40cc85010d322f5c25e89cb13a12ef621287e893d71d743ab89391306181c21288a50f2e21741f2844b04da1fa406e814111b60cec272822b154a23723c2c33119a2134c3c287f90fee27ac17882f313ca189c3fd49eb8622209622587d48f0b0cc4269846907ee) (q (ReplayFast.packedGroup 6 0x26743cf84ed0f4d0ece25783b3007600fc4c444af8ef618141d9c797084a1daa18fc4e913c50b1631386530caa0b1453e82bd057609ec09642c5801e09e409682be854b1d2439f897b13622b1211fc23f17d106d638984af07660abc43d882d0f9a1a3c473803d1192226c3d187a109a223dc35787ef0152050426f88ef084a23741fb85bf0cc623ec580829d10c610ac2ea880f116a090c1f28505166e06d403882a5125e25ec375876719120cea152c1410152293414389ed18ea2bfc36a41b584e6181403781b5063e075c15282c5019a1a722dfc4af0f9a0ecc21288dd07ee1a3c47384d111ee0abc3d1842b0baa1d3c45a44df89a223dc1d98c0910f51346257882d0f9a1a3c47384df0d1e239c25783b309a21cfc3a9882d10f61d244bd82830b6e22ec477895b10c618b42df44d18b160ecc25782af105a1f3434788e7007a181c4838a97084a178c1b188dd07ee112c2058b350146330443143b3895e20b43e6868f11ce00f41d988f70556212412e84d111f2261c3038907152e10942f1836311ba0fdc5ca840b01462a324c3c4af105a1a3c47382ab10921d244bd893b09be1f324b9c61112e50ece4c388fb0f9a1a3c47384af105a2dec1d949878d1e239c3378bff0f9916fe3e68ac311f616fc4c381950bc617f42348b5d06f2140c6238a3a8b7f21ec257882d0d1e239c47c87cd158623ec2df816d04e60c8c5e288dd08960bbc4e64c2b815200f414384a71843181c60ccbfd0e7d3026257882d0f9a1a3c4738ac311f6198c5ffccd1130d17563e6842511ba181434788e7019e11ac2ea4a8d895e2a344164ac592d205ec2958ac497f70c3413982bc97bb0b845ee44ab8e7e26c425585b512392fde4f686fe97a317f42618c08822b0c1408a4943807a1cf44a18606945305c40fc487384ba310a257c4af0e2723e4268c44910e512be25784d08d5f1a3c22588e6895f1f34156887b0f461abc1368bf701ba23bc0a08a29101e0b3c156887b0f461abc1368bf701ba23bc0a08a29101e06440f785e714d202ec3898bd111ee092c34788e70e2a12ba514c62d055a21ec154884903d628a40b688fa97ef22d421587cc97a30ab443d82a9109217c4357826d1192226c3d187a10b1613444db8607120e037454b44d18d1e134447349b78e7e1d4c3a48939136d2d9627f89f28d5f218c34788e7055a21ec15488490d5e2d925e2c4250f992eae1f28bde966f111c59b49e58626189c4f24b958c12182c5ca88fb13cb199c4f24b958c22182c431831311f52e2e29a891c970f102c21f89d08bab109420b88dc880f0fe420385d48d5f23243d086ae8dbb18440b187488d5f18440b1875d0c65058e17982650be224e436d86dd02960cdc14b82b3021a082c03b86af02c50b06308814b058218c25bdc44b08921fbc47c8b6981522a624c3c42511b921ce34788e68d9f182454345bf807a18242df85cf0d9e218c59b86d9130e1384280891d11ee146c29788730981261e2df85cf130d1b3e3678369007a16fc2e7878f0c0e13844c3c3c109711b3e01e8b7b11f62da436788f7086a261c5d28a9718812dee3128623130d1b3e12f85010b7e173c5b484bb02e21b3c1404b698a1a10d44c34b378c5618a44c344d389a6181a395c72b166d17562f185d507f631641a84b65889223e2561c27d08961fbc63d886315860bfc4248b3584e6178c212842b11ba22d430283f706c631dc2238a11887e2842561c141015232d2551c9ed1715298657f833718da0cd2000c4e5090e17c40b586070e7a1cfc4a289b10956007c0008c94949b02946314a3d891a293250ac03d04be185c39a49f984be27ae01e8b6493c3266c0a1c1430f990756108801b060a15cc2ad89f90c8a022c0ae81d4939b17f423482bd0caa196c3318514936f2d3c5c6851f05fa231a28fc51f171e2e344c78b8718b920d641a828086bb0d941ae89b68b03188c2c04975818a31e24b7c03d0bde209a2fcc363007a27cc26084e102e217e24a7c42511b5079e4a781e70b7229824acc305111924fe2b285398c2e14e22c9c4ff0b250b0611582c0812f025c15f42d185a21f720e9c93b14be028c0b8869903a51b663148c7c8b5f189c15e85150ca5163e1f485aa84cf18a42ed41a3800a1eca0a1c9350892050c49a85eb0fa2182c0d187b5089618cc3d887571306181c0dc858e83470aa40a1c143127e1d043e841438f6e17ac30386d90f6a24fc3e881a30f9613bc1e387c10c160bfc2f58a3d0f9e182c17f8935098a1f0c3b4843f0896111c3198ba10f621d443ae8b41128a1d7c49c87c702860cdc207895913960a541338c210b5d068e3b5896f034628cc0c7872892df179c27089350f8213c43e7819914aa1a642a5843f174124fe22489348db31edc49a86d90f8e112412e87d1127e256617f85eb128a1d7c14c840f14e9250e365875118d60a0249fcc3f0fa11b663db89350ed618041fb86d906ea30ac22487d08db31edc17f85eb131225e405f844908b22da436c87d081930bfc2f587c30f7a1da4064493591421904499c9d90c020fdc1ba89c912f204c4490c43108ed245e20f87c68b1f138401e843f0892111c3e88ba10c1618cc3a8875d128a1d7c49c897b0b1e1f2c27687cf1766180c3db82ff1972050a2c7c4e1098a126c48b87cf09e2163c3e082ff174a1edc2848c44922f) (ReplayFast.packedGroup 6 0x7d601e84e512da2dda09bc24b08aa1fac09b82d7172211442218c490f9205c40c9818513aa1d2c1788562826f11543f5824b0aa2162c42f8137163a2e442bb85a50377141444e413791da31ec3e4410b91d600bc4508b910f2e276201dc1bb0e9500be47589d7007623a401e802f10be04dc44d84f7082a202c08587490c0e100c2788c048217097c49c897b18be240c085828112b60bd40bc817313dd04de12f88e9007a1e6444988c111ca0cb4276874913f224e44bd88d7014e02b462f810b12420a02017c03b11d20cc401e81370ce62e4431c802f10c61abc472880b03a20cb4119852b02f61b040fa402f891a15e42ef854309ee06d43cf85fb14f61a7401783fb11cd04de474803d056227a440584030e9224e409b4403865a23942a18b90856323a42ef803d01be202c5c881370dd6260c196860711ca13c45d288b0826f08cc079833b15fa1f2201dc56f0076177c09b80df1406202a09bc8e9007a266c3a4897b10be276c4ad403b8ade00f4474899b09d20cc43398a03101618ec01d410b85ee04dc19b403b91d21d2449c84550fd6317c4bd8b910076217c0ef881f108a24ec5a78a790036029c0b88a0518921b1411d824915c2042c037403b972223a43a4893908aa1fac62f897b0f32224c46082b112b6281c00d80a7007605c420188e511ae0bdc490c2f515c1100e2ff8cc90d8a100c4908b92940700f4474899b0e9224e4119833b13ae05043e449ef814e2b7a2b7c6390a36276c2b749e98a8e2e424edc7c90152275e22a87ea8adf00f4474899b0e8a1a5c3a4897b12721cf43af894909d2177c3cc88c113f2217c141893b0b6e16e4130884513ae23b42b4856f0f92132c2cb81af046a1aec53049d78bfe2c5c5e4880b0aca08cc2cb49cd8486216a4e4c49309f608624d7c4e109ca15e410c432d934a23a210cc6530ca21694199813309c60864273832c935317745e6499d898619524c3c569007a14e43c9ca8513351bee13c879280771d2449c873d128a00f43cc889311822114656803a807300e437d497d8556212a4b5c00f03b600145f0455d83d615724acc3f709fa176a49ac9ff0ea21d744a2897b196d000e0018bd0880f000c203435d80060d72499c00312b100be001802e8757000c1d548ef800623ba06ec00301b92236001888c8cb3000c32c414f8006053a250c003094124860018b608487000c121486d800621b211ec00304790d36001834c86a7000c1a943ad80060eb21a8c00306a10c5600183148103000c04044e78006139a271c00309c5130e00184c287af000c1eb430f80060c3a037c00300dd09060018240920f0ab4417479b855621f2399c4290f9d1c1e0d984d88d3f00cc34f47058f361f6207dc73b0127024c48387428127000c38387330bce0d44372834d085610944f4844d08161bf4225870501461c342f5860b028218cc3ae875712721a2c356898306760cdc07d80ff0c0e083417f807309c2024c4d7804101b11c1e21586fd000600f413e8353069e27a456a844d1266248438286050c162a844bc87510eae11643af89830c86181c2b284e10e0e1e8a1d4c66d149a1a9434d86330c6a0a04005860f075111360018351069e27a42268ad49267000c1d683510bc62e1c22580bc9243000c1a68351069e1dcc2de844b017a102a3b9c7730831241e22489e891f715f418d8656898b13146334515898a14520daca3d036923e649981b491ef24d40da45af898a16ba074c0e9036906960d281b48137026c0da48bf898a22fa477cc650369232e46581b491cf30b40da48dd955e06d2464ca2b0369031e06381b491772f2c0da48b597aa06d244dc9d7036921ee61d81b486af0d5c0da4129825206d2431ca4f0369216e60681b48ec31d840da441b883606d2424c97d036920b64ed81b4901f2afc0da47ef90b606d20ddc1bb03690e861d081b483db07b40da47cd93de06d23d7ca7703690c5e18b81b489bb13740da47ab96de06d23d3c9a90369046e08d81b48437131410d46598cb206d23d1ca0303691e8657b81b48f3f2ee40da4797968206d23c5cbb303691dee52a81b4893b12740da476b974606d2250c4a103691d5654481b48e9f2d340da4713969206d236acaab03691abe56d81b48d3b2b8c0da468f959606d2325caa50369180e50b81b48c0329bc0da45fb943e06d22eaca33036916fe32581b48b131d540da4585939206d20dbc1b7036906ce0d981b486eb0dd40da457b8af606d22c1c583036915fe2bf81b48aeb15d40da4495892a06d20dcc1b9036915e62fd81b489fb18040da44fb89f606d227bc4f7036913e627e81b489eb180c0da44f389ea06d226fc4f90369136e262858489b313640da44d789ae06d226ac4db0369134626a81b4895f131448344938af206d2246c4930369105624681b486f713141bd43b3898a16221bcc4c506f10a1627981b480cf09744b4817b12d500fe123834280771bec3c38039821e0cda006c19f091e3042005c0ab0509000e033803f001a000c01d800b00721d2c20f8797131210542fe8920807313443d583b30be200fc01c800d000600ec0058c9915aa10ac1fb8989082a1e2c4e485fd08b206d43d7860b095e181c39e875f160e26743d344d18892019c01f800d000600ec005874b083e1e5c4c484150bfa110c23b44af89c200fc01c838906c6))) (q (q (ReplayFast.packedGroup 6 0x92067c02f1182224c3cc853502f62804155837510ee232c14e88ec80bf0fdc3e4802f1182224c3cc825911d2017c472853502f60aac43b829d02d623b41ba88ca80bf14141fb860504fa0d8c2f1840b01460a0c4ad828704b6217c0b88c77137e12f42e7854b00be279c2188b67082e02f4067802304860a840e74259805e14bc14688e506c6178c20580a305060a1c2db8171063e17520e9c97b14bd012e10b8570804b0ef41dc838c80070e0c025832d0a02202c00188b1121a13ac1fb80250bc600bc01e88c111261e6430387490e7e25ec3a98a5f03a618cc56e863502f205cc3f5860f0a6e1292012c8b109d61b4a001c32d0bc60d8c3e489d907ee102c051893b125e1d5c025832d0a0200941788293005e18b455088ed0bfa05b443b82550cca2aec2b68a9304b2000c1f0862313cd0e0e025832d070623b43aa88a106ea27621c1c02f0c162a1c025832d04ba297c141817109650cb640588e510e600ba025c02f101623a429782b514be05c4025802f101623a414688e50baa228215acbd9005d0a360bd8306813712441a9402584ba0a4c017880b007a09f419682990f06026c146817102f20ad44748025055d0ad6297804b92460ba2012c02f007a097414c8783013612b447281ab034e02fc46088930f32095428081cf0f92302c0608c9511b21a0403882b511da24d428d852517ae12f4216802500960d7c1c189e70832170c34c42b58cca17f426185810bfa000c03785d115350a36017880b007a097419682990f06026c46088930f32297c49786eb0eae0a3415a88768b0315f45e7856d8b0215f41dd89e6895b14d403342b5805e0ad44ec85fd03f223b215ac02f122a1cfc17488e904aa24bc3ab803d0c0e13ac45889d9056a217c3678aa10c6a23b428d866517f2284c00142e9807a266a04dc02f013614bc1748bd914bd0ba612e817102f623942b682e913d5026e0d3825d005e23a404d88ed095a24bc141856d81a61f22256c7571541026e12e802f1182224c3cc85790136069447284850b9e14d40bd89690da224bc49e86eb0eae12b414684ef10ee22c412a8665152a196204dc285082a026a196c25d10161b5c48a828102e225a44728283128a1cf419688e909671f2405487eb0a02178c34c8cba867315e42498652865b00f44cd860705d3105427b84f1137e22c215ac9c3005d0a3619a8337139601dc0878683171e149431a428984de09c43a5406d89261942017c8eb08aa1f2415a887715fa0ad443b89d907ee01b414488e5005e20a4475828d10160aa442283c70e9224e41738589066e23b449b82f1195a17f413688ef15d6131415e428d80da0a2447284ed056a21dc2c587c904660ba457e88a113b20cec37586ed13061a5c19683c716e217b4422856503721372144c8eb172200bc414819911d62e9c1b188a0830f08bc17d833880db276401788290552211447487c9056a21dc47582e90fd6061c169885f0512173c30d806d11da11c44724289805e20a4154884511d6061c169885f056a21dc14682e90fd61f2447485e1051211c447285010d322e42144c8eb030e12cc47441878f920ba43f58289056a21dc57e802f1052061c63f82a9108a23ac2f08291033223942c489370ad916262f8864105fe0cdc37589830c0e228427288f88adb23ac01788290bc215b2144c02f10520aa442288e9056a21dc47585e10bae174c136828900da217c47284710adb2c7c31f8c01088632ca174c45511d5061e017882911d609bc0c3856d05d2233a2b6c8eb005e20a4474858911ca09bc15a88770f920fdc15488450bc215b442f85fb0c422bac4ac85fd09ca23b417f8a590e9224e458645fb85a61624137800f0b92173c24a84c505862f8404e843d12fd15b63f588eb005e20a4474858911ca0ad443b84710ada23b22c4c49100d915b6475861b005e20a413785e107ee17f42ed8497172112ce4768b1f056a23ac45089d90a0a17f45c8863d056111c62f8861716061b9c37581151306139452c42b5805e042e1568828805f23ac221802e81c3130c238806e805f042c405802f11d6162443b80e1162a2e4445082b5136617ea15ac9d907ee228442285df05690386422825d0f9221dc2ef80e111d22e4422a87eb015227ac45089d909d20fdc15ac37509fa12cc5cd40e1908a09743e485df007a095431c84550fd602a449d86cb128a04944a488a1085610942828b91080615b41ac8ba50b4a217c47285650aee121c26488ed142a0dc418286170ae61bd415a80c101c21a2231dc3e1113118e612a863911ca13942018b908c7313842c58ae90b4a2e4431c85748b130aac43b45198c3a12342ba8518896721dc20188e906aa177c12e84b311ca150c0da83630b1205c445888ed09e228dc50544b384ba05ec276852b134212ca31cc4eb09ca22c45d288e48bf723942b7c5431749100e27d84028adb146c2a1806711c9100e33582550a7e15d42d2410b91d600bc0858b9085eb0c242b68a710f0504de1558844821721dc085824711d20b8430e84550fd604dc0ef8c4917f605c40ca884511ca13b44de80a90f9104de22a87eb021623a442f803d026e245439f899b0c0e226c60d4137976a1f22085c2e10bbe19ac2a88c8d0c7d00be475802f021604dc4eb42b18aee086209bc7c9015204dc40588a103ea23942a48ba51721) (ReplayFast.packedGroup 6 0xbc1238343029e1f242be81c90ea210ac45885050b4a146c48f41c980c6059c476803b10ee000c16f824701420d0c0a788fb03a207644ec80030bfa11bc4f3856d039229220e8c949128a000c01d8877048e0b7c03180a10686053c06988e502ce23b42be88fb055621142f8802f04ca1844347822909ca121c0d381bf0e6a133414d8a4903fe10442a088d908de279a0b3c02f022b00ec43b8003055a20a4155884503d6224c3cc810281a706542a6850103fe08842d240a18006034c0c981850e961f2401d887705be018c155884504ca0bc401780a102ce20a40b88a070d96251412688d907fe00f414c80bf0da224f43af819511ca091c2158307116223a428281d10406146c2a98541140204544f387cd08de23b20e8c003009e07ec26185a5127e23b2069c02f0142059c414803d05e200ec43b800305be0aac42282650f92091c0ff851b123e1d443ae894512f60a64069895a822b00f413286111826250c27684e502290286178803b10ee0aac4228265005e18440e8821f029e0ab441482b30dc224bc4ad80a30141018e01d887700c6042a0b3c03b0541018e12f802f007a18443e48003007621dc16f88930f32059c48f87510eba1d5c4bd8983149a256c50380ab02e2018c47281770d022474450871909ca127c4ec842511d21e5c39a8a4913ce10b41fa416782ce018c4724167805e000c01d887703d6224c3cc852711d219944768103026d04260518cc0814300bc178800305be07ac44987990142013c261831511da2114081c25f0c2200f44e18cc103f21d444a281250ebe0752050c25f0c221b8c084403b80761f22026c91d0b6e27aa01cc25d007a181c53c89eb0e7a1d244a2893900720a6201dc003005e01340b388e5007606140c881930e9620a4194803d10be040c3c7842b0c0e22c44ec84e50e9d00ee0268003043623a4125803b05aa0b04194403b80760134001821b11d2092c1448829007a059c472802f10be040c3c7860713b2228427283a080770134001821b11d2092c1448829007a059c472802f01420b5442f81030f1e181c4ec88a109c213941fb8375180e1d3c01d40a1809a000c10d88e904960a2441482c105b60282194c003000a03943a54103908a32b406a40a1800600bc65d85410e2a07fc1038c730e96077c0ec804f02060fec4cc885f00de02fc4e180a10ea2211465689450f0d0b6e0268003043623a412582c1005e096c37d885f0c2232ec4e185410e2a1d440ff874b024a074413b8cad05650b0616080028513000c172869105120b06029877f03fa143c65d421b82ce2394026802f1182224c3cc84ed056a20a410d82a914b2211215ac7190e921cfc4bd87530751086e39f87530e9224e4001802f05ca320c34882a910be0a2442280530581059e02680639142178c00181950a06311c65d404d805e1fac02688290152018c06d88e5000600bc07c88e9198a228207ccc1905d1036e054803d09ca181c4f587490b6e25ec615891c80c71fac0268829015200bc57e800303d62304449879900c62114188893b13b2228417e82fb125e0fdc37587570b0a0cec28f80bf122601d45364063800606e406d885f0f5e03e40b3806303261d2c066842511b1059e15a8603084a10ac38940f9805e2bc447687411416276445084e10b7d018e0dc8003017e018c02082b5039e092411d8c6113b1018e3f5804d105202a40178afd12ee03642db86a3122a1d4c318851b1856018a06dc7eb009a20a40548cc1005d018e0da88e4809b013447685e7000606440178afd055221140318b810b1229a428d88e518fe072c0c5404d809a0aa4031404d8bce000c0c887eb15fa09b41678a690c4e028c63f81db15820b0c17884e301b60cdc12486e903fa1aac02680f880c700bc3f5885f195a00c6308894d14a1000e017862d000620a43e4816710ee0b6c01888f9114100c60018829005e18b40b388770f92202c01888e504b20b6c4764031800620a40b385e7006200bc31681990a021a6419488ed0ce20cb428d84bd04360d8c1b483ed00c60ecc199432d800620a40cc85ed005e00c460984eb11620a742eb80dc84b3182c2f682588653000c41487c902ce21dc017862d05b70aa40b6429d89fe26fa12cc4e51715069624a81b3034900c60018829054200c43f588e9005e202c29782db0f9100c6001882911d20a740cc88e509da065c12c802f101614bc31682ad10ee00c455888ec856b13e4450429d856a2114474880b005e0a7400188290a5e1f24153887705b708cc0a08b58856b23a4405802f0be2134c27484f109da22c42ea88e4853b00bc001882911d2202c3f5829d04da09ac42f884514860a8214ec02f000620a440588cf19060b6c42f88771486313a12cc8a1000620a400788ad04b20ad414e850311c909661be85ed09f2096214ec29d11d10ad6474829d11ca12444df42a1855a21da14ec02f09da181c39f87530dbe202a146c4ed124909662f485ed0bde12540d9871309a9059e001810a819f140c523409589f20c5a02fc4e5090e1102012c53502f613940f340038006211440588a113b200bc02f802511d214bc15a402593b2228402f892f0eae1b4449e87c9005e033c4728aa111da24ac4ec83f70bc622841b1840b0a0a18145b284bd174a2dcc2eb8167089a02545b383fd065211cc4f3806f0092)) (q (ReplayFast.packedGroup 6 0x40608388d1079e0f2c1e4810088230dd41ffc8ab07fb10ac3e143ef87ee059c05088ab09fa0fb61ba841287d713a4278837511550fa610f81d487cf17f41148b4687cb0a242d643d1845232820d9c495036606ea1e6c42902990ef61148650877317dc64a43b78bea2232108c61704210ece01a864c87470e8c64041198bea04621d4c1eb07a10e7e2fa85388707199447d437f8a021c9a01dc66b00750d8623d8456866711ec339432d88f60fb2194c47b07dd0c5623d847685b711ec23a40038906000a0abc157000505460a880028583119400142a1887e000a14ec48100050a6e1f58002851b0f9c001428987ca000a126c47f000509262358002847f11b4001423b88ce000a114c4690005087e22380028437113c00142058cc6000a100c44b000507ee337800283d3197c00141d98cce000a0aac155000500ee32e866900750756009801100121b92083c449020d06ee27e837509a9059e0dd851b02ce13c40e8c03d167e0726343872e83770744438816709e2109c00180a1007a06ec22488d1026e2cfc46a872d0ea6247c42c842113ca22f20ddc1c9118a060c402852f037507460b384f1084e000c050803d0c0e1d1434b8b3f1636146c1198805030623140e4c5270377112446841b7884222f20c1c5e3032a06d20b3c42700060df405088cd09f6059c46a84930cc624b40c183770c0213642e781b70ed601ba0c1c66319a1059e01e814f02b323443b18c9c829f109c0a6c449000504de1e683cf0792182c4c2410b91aa1d7c64e41018a4e121c38d40a18142000c0808427115504060858487118a16d42dc8485079e0f242f183630202233427489b50e8a1a5c5e9859482032d9414e851b0a9205c45a988d08143042c24388c504fa04dc46680a109fe0402050c0a111aa0de44558421117a17f45ae41378216121c24585b50b720f3c1e4803d09d204dc438899b0e921cfc3a2897b0ea61a5c2cc859504660e5c1c782810506006c0c186b50e3e18cc29d413789d2028446a810b091616e41e783cb079200f433387c305d21cf43a48745129225ec34b84cf026e20fc18c814d100a1664115890f14c61f920a6c88700ba1e341408a4d02f2193209bc7c305d21d244bd893b0152112c3f241358a06048e21088aa814300f408585b516221d944c18487118a266c05088cc821700f408588c509ca039408ac94912cd042e01e80a1119a13a407289490e7a266a083c003020b10a43e140a18f86028421588ab0a0209f4080c4470bc60d8c5d58a1b06f60fdc2258a1081cb0f2c1e784c88197151c43140c989a21e84284882c81070c1446e403b8106000c214803b0fa21f4c2ef8003121622841fb80cb0f6203241b1840b1222028c2a180e1891e17e2064c00312160fdc47b87c30ed21ef43e58a450e92032409e893912f62b4c4e7837f16461acc13986050c420bc41068aeb1786131411882bd05ae1eca065c03b08aa1f4201dc03b01421f4c47b80cb0f96081452240cb8bc6000c48588a107ee0d8c229810108161114051810713ee2e846608bf5139d0286214800281071264001406397ee0e7a01dc0030106018c03f895d0075020e001873f0ea601fe2148aa10fa5018e0b88003007a181c450895709c210a451687bb154205140a189e10eba29143e789390d5a1f2c3598cc516be1ecc05181f101fd00ee0018429114228b43de87690f861eec3d88aa112aa0c041b081430eba1d5c181867f1272260c03286b3148a1f3c11887cb198a1eca007c00f000e02f2017c5e701760532002c249047601ba001c02f007621dc03f88e900062394293828d0be204da001c89d00fe23a400287eb00c6217c001803b10ee06543e482ad1052097c05489eb09d2175203fc06310be01fc0b88003032220a450386d1127a06140c9874b01c22394041803b10ee199400287eb048e1f2421588b10a0a0394050823f0b4a16b4037857707c227640658cc713cd03965098c5710b501fe03f803b10ee018c42f80050fd60ab441480a18a3600bc30887c913fa2ed203fc08300fe17f44ec407f8376020c01d88770cca018c0018247047e16942d6857700fe02844f3863b0f910386041803b10ee19940318003048e06542a68501155a041411f85a517ae0edc2bb89e7014201fe03e807f040207a40e740a18c4a0382041c8ed005e018c08a885e80c700ec43b810b007621dc1558063108a00143f587c9015224ec48a873f04ba04d44f588a113b213841fb814f0b0a0dd405f812312ee0564020808280c700ec43b8003059200143f58247005e224c3cc80e5154e0d0c3e488ed05e20c3418780a9108a01c4050806311d1039600287eb007a00ec43b8003059203943e482ab0152211449d825d0d9624544ec88a113d6251439f83f709c2053c27e858506ea02fc04e8773053609ec0d382bf0b9e13520a7c00305d213944748cc511c9047627e837516fd039601d834110ed0286422825d005e00f43e480a9127627ac4bd84e111420fa43b340638c1600f449d89ad0d9624bc3af87570c8e19145c78631023a14b2002c03b00c6217c001800510ee0b7c12380e50e96064c02981fd03be32ea031c003007621dc16f8247005e018c0508343055a053c414816711da072447489d903a206dc2c184dd114107463c782e88393059c476803b10ee000c16f80630142) (ReplayFast.packedGroup 6 0x11922cccbd90b130a1c05487d28b0700c441945818a0626fa28bcc2306660532018c2a900610a3e17982650d1900c6156803083c306641b18415097d00c6440884f03c20a3c434841112021f4c214820100621fd2208c3cd0fa50a3e2f387d304da2a7c40a85810fa610a4208828b84021fd20f0c84f0fa60a2c14780b9016a02ec3fa80930b0621a40f08901082210a440a821f054225ac3148ace83c3290422181e10a2d160e3e980310b030f34480403185e600c43e94411909e1f4c529842908221bac4c186070d4e109406e88f5078e13942324411909e1f4c214814114a60cec4a389cb046608c420887571306181c353842508ca037427288f488231eb41c088a7171e10422b6c4fb03721e2a2a9c395115d007e00f801d050d14ee0bd8bbe8a7300f427689ed0272074c296c2351389057e12f873d0e92049449c897b05660cd419b8a0712b62934104815f0272006c33d405d8a0a0172292c2f30071104620886348a3f0c3c15e451d847601b2124c1510492000a080c289045203941c181010005143e282825515250ee603883b8899f0be44a0421d85ee0872262c4fd06ea10ca259c4e5094b1d0450544858bd629d2241c15102ae01ba240c447078d11fe17f80d486e717c41b98a5888f70a6c00143e58a0a0f9223bc5fd0452195223ac2430b55024601e89ed0946098c39a8091050504a627a812888db182c235c79315e911a62f18699151d119e1b18a1b043e0a8456744658d4e238c47f812387ee13f41ba841309be048a036c57900d9115e2fe86231109113e22c83ed89fa0fdc1f641dd83ba151c0ff444d8a5e1cfc3a98bc709a5112e33d81d280b30164379406380b2018a01cc05900710ad602c82b482c701640b1444980b22982223c059136d000602c80008883016436e443f80b2147221cc0590a3d106602c88c68823016429243ff80b224c211cc05904710ee602c83b887fb016446b413980b204e2089c05902250fc602c8bc287d70164489413d80b204f21f4c0590eb10f4602c8be2879f016457943cb80b20fc21e4c05915fd0e5e02c898e872b0164378438f80b21c0a1c0c0590d050d9e02c869483ab016437f41d380b219fa094c1b90251072639e8a0a836f1c3c0c7c0110026002407d4159829e056430e861f13a2173c31b8bb682cf03cc05e41598c3a187c22880110026002428186fc826f10e41b341358a022d42083c5fd020b08a4209410182a201ba072c28d02ae000a050c31d047e195a02ec2890709016e27e83750f2e10cc1ae4059820a039408088d5040a2334050882300b217c4154883e80b3039408088d5040a2334208860701ca040446a8205119a028441185e7072e0e541c7805d00b601641e783c90e7a1d144a48697020e2cf40e985951662146c1fe8199135622aa083c10711a20f3c1e4852709da1652080c1070bd60562072c101026a04dc462810711a20394270841109de139446688ab0512059c2ba85ab0486092c11f880511aa16cc64e4167836e0402091c28905820dd43cb835d07090396080813501ca08a40b388d481cb22f4091818f119a040409a8137118a0a2430381670e7a23544a4823f01ca090c32540e5890e03920c7c101026a041c4688137118a0f3c1e48527039104de0808381119a104409a83fd115604dc45e84250f8504de2f1836308620284411810711a20fdc114840b043e235405d80b503aa04dc372848f0a36063c260438182020ffc2f1836309fe286c0dbc43107d1059e08383ca826b0e5c1ca838f00ba016c02c85eb0bde0f4446a4101826a22ac0b381011045042e0cc8698820304d445581010216087c1c088d5054207545a385fd036d04d608585e30202087c1b184ff143604d21c0c1070bc617ac64e87651306282c27081990d3204d615081d4821723140858487020e0e5c1ca838f00ba016c02c85ed09ca039438e8765193a235409a88ab08420de465083f7070104d6083810b0bda2314272848701ca1c743b28c9d11aa040410f828900060a840ea85770cae02045cf410b820e2344080821f0216137c14480030542075454987970aea020445e85a30cae17bc28d88d50c162e2464e410b8202087c1cb8395071e017402d8059021617a42f585ef11aa32845a38493179e0752085c8ab118a04042778107043e0e5c1ca838f00ba016c02c8421194213f4150813503aa1cf45a3810a826b040410f82a103aa2d1c50588d48203041c46888cd02020fac20c88bd0bde10440508823079e0f24303873d0e8a252434b8b310b2a146c2978805033e04d425d4419918a041c46888cd0a4e104408088bd079e0f242f781c88823074c27688c483a713a4050882303a213c445541d183321752050c10711a20e5c1ca838f00ba016c02c8167014222ac20881d109c213b459e84150baa27cc517821f054205c40ca818903aa2014372850d0dbe0fec407875d03a620fa208c1671156028408388d1072e0e541c7805d00b6016428d8527167a0fbe279841513e50fae08388d1079e0f242f185e7118a208c29384ed007a07260e4859482030fbc41185e7119a041c08085e909fa17f427488d507973274058c0b10ec9040646683ef10460fdc1cb8395071e017402d805912f20fac20883790bda040459e8363043e0a8420581d5017602d424786e504de063c445850d0981))))) (q (q (q (ReplayFast.packedGroup 6 0x18744d440838c2e020a251c62904f219d2250c2890a1d072654181c888bf13a43af89450ad217c423585b716160a6435f8648827708a423b80e50985030e09d830b0185046614482a109fe2a4a06dc0db0fee046415687fc8797179c1e5440d86c613cc41643cb86ca02ec20540db8d5e036c3fc825d0be2103440985df07960d8c228845f0c0e1d244bd84430502150c38081710e41117e1b184e10d121a3a1e5c40d10261abc1e5881502321ff4406845f09ca13b4250881088bf128c206c3cb102a036c3fc85f10c5a155440685070c0e1cfc3a9840d10221ecc214842508be2022283c5890a0d15561e5881501b61fe412e81190ffa15540b88281125e1b3c3ab89c30cc61fea2aac3cb102a036c3fc81190ffa15540518cc112761fec3678663862619c43d945558c021aba1e5c1190ffa0f2c40986870aaa200c27884eb1022100c22186628aab1904344814d083e202426285548d1f1e7c22185428d1313a427288110d1220322aac4fd0aa91a1e1e584a39026036c3fc84550d6a1f521e5c4a50796203406d87f904ba04643fe84e10d22200c25184e91022268c3d9868701b61fe412e83cb101a1384348880309461ecc1b185e309d2204450d854b0e0210a415044a3882a17544f981710a36288414043cb8c5a19041e58809094a1394277850709fa200c26285548797182c31680db0ff209742f88771083e141c5058c130e921cfc291853312f60a040bf817709460f2c3494507893604643fe84ed09de204440181fb04aa0a241f285070a1d12ae1fb84fd15050f9e4d2852709da12aa08cc1190b12080208cc5890d22200c1f3877101b61fe408c880d0d72204c3ff87d5090220442f8812309ca181c39f875308be2a8440a445f82421a3a1f3c809084a1eca090c20507cd0466357858904021f541b185e30b12046410f8701143204642c4821f0e021ae440980db0ff217c43ff87710a3614f431a88110eba111c4bd860713361aac2ea8c350fed04662c482a08187030c08c845f02410ff61e383fd0e911ae62c4814c87fb25ec49c83fd18be2d3c17e83f08d6b1b4c05487b28103020400146af8d22200a355c4ed09d2074440646a38afe196a34ac49104f2176a348c42b0f651a3e10f82a10e011836306860f03a909a61348ad88ce7165c33985948d1b0a2400146898bbe13fc1b184510886286c380468788521a0e0fd83e48aab0fdc2aa467f88da15a4583811f0b2e1654106867380f60fa2338c425085220240ec84768cd3173c074466388a21c0232fc48709960bac10983348ae3083c2b8464b8c4e1932264c2050c95083e10b820f0669036e32f880d0f66198c2158803084a2024214803d040205343ea8813104a204406d8122842b121c272842b084a00f430389a70e7a1d240bf8177129225ec52686790dea1ae41b884c9099a08540d7465f8f6619a41398429084a20241fb86050cbd19be52683b304c22e721dac281177e2e141308263003e0ed2334c7b3079a198c409842b100619a421488030ff619bc4068bef02130d8c1fb8109081519be401803d0ffe1dc415a88110f1e181c272842502462022334c7fb0bc620343c78663007a181c2728425074220220d9c4f90365199e24885808cc70aa43fb465f854231dc10f87008cb30a240e8837b17bd193610283388b1310a43d9455586ea16142aa897884cf1234133455582620c522a1c5430aa907060e088548a77178c2818951188e0a8435b8b5e84232c643f941658dde0cda089c25f05f2185c2f5873d0e9204943af8939027a191c108811281eb1d244bd89390e7a04940b2853b01ea256a29dc61705f22c9200ec17b0bda07d44d3801d0bda181c39f89b10e9225ec0bd81f512d214ec500808f16a9089602187da83e710844fd416188421cc200cc01911fa041e399814c80331ccc00c40c787ee041a00cc5890f9e00f444f87a50152050432682250e921cfc49c897b0d161d4c528833b19222934143828305e2212c0b0825b0b6e031c31880bf185607cc06c80190ced089630384250856237c45b83f709fa0dd411288550f5607042ea464d81e61f3c13e80db11e2178c326892f0eae10ac21288b711be0a841b183f70816087c31a86b70a362862326c7cf01b623c405480f304fa0a1c0b8864d09d622dc15085810c02123c10f86b68c9b02a401e8c208b1308043f8428d807a181c3a4897b051a1b1a1a8c3fb06a10e2e503821d02e619ec1e8822d846208b40e9428d8b1201fa112c4e1095e2b941ba84fd0b0a104c098863903761e8c112806f00920e2c399828c8c73123431c463b834e02fc2d94639898a0dd44c08b2a8c6f07ec5f8460387f61e9a300c50316bd17ee4ab82d10e821fca168c41f02990b1e14485a283471ee43d881a313ed026604c82c705a102665ab8850812f026404b40cf8336033a2fcc415097517de29f89108bdf262c4ab45e9807630f228bc5170076308a0f3c53503cd16fe0fd899683cf05ec0f345b3807a299a232c4ed15890c1e01d833280c7018c03f84ed09ca1f4c214846480ff00f44924063860e00f445387ad0a4e148c299806300fd16b63a4873f12f616663a986c68b1314cc2918527007a018e25386070e7e1d4c5c7806304c6029c4f5430782f614d42cc407f860e00f42c4892f122a1d5c39f860709ca1f4c03f8465884a) (q (ReplayFast.packedGroup 6 0xdc41c086f90dee1b2421f85950b2e0f7c11b414b80ba062406d85df028619ac0a587ce8313053403687b7122e01742ef83f702961f3c33581890f6a0b742fb863e83130c14132861712d22a0c365414b829a01b43db891707ee0c1430b84ed055a07243da414397ba2442085c2e701b501b612980b1001e1f4c15487b502161ee419181430f9e01b43e589a509da1d2439f897b13622b1406d82d7156a2442036c6cf02861f3c08587b9029a02c40a2806d138a08ac11980db032a31244884143801e1f4c08587b90646186c0a1406580ca08741e8822f03a5042e36782a90f6a097c00787d30c36053405887690f7a05140368607138a05944f5873d0e921d1c178820d05ee02b40538949127225ec3888a070716042c3e781438cba194c22184510aee2e82085c0db029a051400787d30c361da43de823507e21f2c33b889b0916057426585650b22196c22c847c80db003c3e9861b00da1f3c27484f109da06e43e087cb0baa180c407406d89c2003c3e9861b0cba042c3e5806d09ca1f0424e876b139a139a085c00f0fa6197430d83310a92042a09ec23309da2712092c00f0f75044e114808108ed043613282f30c2219f419b814b00ee044c159810d04120faa089c1250ea2270a085c2b1122101b62ff806d06fa0de41be810b12f22292036c66900da042e210842704521f1a07ac205045201b206fc19f01b503362f38958816300f462d401d81ea044a007c00f003a053202ec61d122100760078911084e1f0402e87b5001e02c43e785df02861da43de853f174a1f2c2728a45003a04f406d85e90f7101760a180b10f9e003c488853f029a109c3e08ba50f96139422a87b1028a17ac15487b705fe0592006c00d01b5003e3e8810b0f6e0aa43e8860b01be1f2c0a180b10f9e042c3db80cd00ba178c319875d12720fdc20580a30c0a140450d837f06621ed41d3854b17420a84222843519821ec4177800f0f722c8c1d582f107a5033628085e306c60dac1b487c1114a0de4213860512f2262416080cd17421cec0c48698874f14042f184bd1696102c0b880a3156d042e05887cf01be1f2c30581430bd61da43de82ff02161ed401c899518a9042e28085e30332042c1d3851b0a9624745d084eb07f21f0456686670e510e9e25e8bd706c6274445283790865037e259814280bb22941bd890b00b902c6058814314ae1f42058c14309d2037c3dc82f901622be206fc5df01be162c0a18641066218841d387cb0a0e1edc207814d0666198c324863e881f0b4c16b87b50d42036a1d3c58b074d037e2c5860b0fa2037c3e583a7874e053206fc40f0f6e050c2748a0b0e8a1a5c30587d10bbe185c3dc85690b1619041988b7101b60534199866301be19262858910881f050c2748a0b0e7a1d7c4a285b70ad217ac17f845f0532192420787c68a0f17ac17f846a87f70fdc1fd835106ee1e9c33343a78f9e141c3e88143084e15a427487c1074e0d8c28180db032a12f436ac51b1561141e32083310666141c21387c119262442283c50712211b3e22a87b08a9b153406d46c58eae10e2360c86d0bb5094612880da8d7f107c3f446b38466214c35987b0838f076c0e38ac88d7317b452d46ab8a0230c231dc21f14d507e612e81f889b314bc5a944d58f1615d427e837709b106360c680da869f004c0048011069d111e0ec862504761aaa1a9c49506a50fce31d84d487ab065406d4355812a1ed213ac73f0ea61e12124c40b06aa28e204ac429029a10ac4108425104e10a4067881b012a20cc0ec813b0c46189410f8aec812b20c4212882707ee10ac41084290bd6182c124882b0bc60d8c150821f15422bb43a8848f0ebe140c5d280951436146c18f882e849320c4067881b084a209c2158821085209d41f983d5105e07ec144824907ae2ac428d868287ab182c1ea43f388521094413842b104209d4418860b0bd6048c607882e819f10a406782010fad09d627286be819f033c4198831084a209c1fb84290542087c5508aed0eba24e45288b0305fe206440b82730c521ae4302888b1055033e4188425104e0fdc2158821085220743ba85fd045225e41f985ed04021f5c150821f15da0484417899b104a111c41588171726178c24780cf04e91afe09184ed105d1ae6418860b0bd610ac4108425104e10a440e8141104a20bc14481230a0a13944f18607138a059428d85230a661cf439f822b06061d7c3a985a7171e15941ca87090c85032620a80c88d6b189c1898652849f093c06d42c98592036a357c0df01b51aae072899c85c30b8406d46898fda13b434487f30a4e184415687d7007a2472349cb2105c21f5c3b780da8d131fb43448691855a1f5a344c9570e9225ec39e875f0d121fd4330861b0ede1a3e06d85df17ba05a2344c2ab0fb217ec3f4830504ca17c457c839f0aca1ec44ab873d128a0a5c0d384dd0d0f10ac3f1467587ee24ca338c0a916ed198e139890b07ee321222dc45b16f1162610b8c4c835f084c0d745558bfe17f442145438ed615e424984fb139209042d2433f8cba15e430d849d13920cfc36a453182f20a02196c32d0c7a2e94403432d829e21ba042c0850659148621487c088bb062433343db88521f2a1e7c2570f750e062b483710df21bdc22e89f10b2e01ec1ed838106160f3a22ec5210a6211745bc81d48a0f) (ReplayFast.packedGroup 6 0xaa43d887d9037e07843f981e505a71d043fa41e192ae1d2449c82d30fb60bcc0f041bf85521f643d889570e9224e43b681bf04da1f6c22082f30fe607864af814c837f0aa42b887b109f6024c4ab873f0ea6179c14881bf03321e2c3f681690fe605b44dc87f4832f255c39f89b10bce1f743f885830b421f6c22687f305a61884267826d01260a440b881e1032e06641a887ed0ae22c12267c7f10b06133c226c95703c21132267c7f30fba1fc42c187b1099e2ef22d0c9570e9224e44828c9e899f09bc24a84fd07ee03345758159126e1f6c26787ec8b071f744ab873d128a0aa43d887d90be2139c3ed82f304ca299414c87e9017e160a273c5e70a96139c049c0b50176024c394459187ee16122c1c3f70b0a1a1a2b9c7d9021a1f6a0f0c5e709c213b427887ed03c21f8a11ec3130c4e07642418655047a0ef20f5c31303b207aa11ec23f04790ce619c841b0c4a1f9a2b8c57909fa1fd42fd87e88ac700ec17285428ac30aac3ec455f84960f922a9c5250fb50f0e2e28ad6833f0b9408585e10c7e187430f82ad036e092c1e1418d831a067a233c1710aa510d605d81a10bae10d205ec271016a10d2031c0630b05009e01380bc851713d42b6406388521a9c03184ff08cd018e214814d120210a447a80630515119e2f184668ab7245452689150ea62a8c17544cb84ba1c12175c63317d61832146ca810b4d06be01e84e50c0e1d2449c8487066a059417580771775012e02581af0995023e01e84e50c0e1cfc3a9866d090e1cf44a480370e9225ec49c802514f2269c1438281068a007c130808f10760a3439280af0ae2197c33784ca8ab31f8c2abc4210fd1154e2808698851f0b3c14788508983037c16f84c0858b0e040b441438c3a0b1206dc14301b5071e0e380da8aa31aac06d453b8a76036a1e1c3c301b5152e54f80da83bb077406d41a18342036a28bc51701b5151e2f480da8a8b30f406d40cb8196036a017c02f01b504d609a80da8a8325ac06d4005800a036a069c0d301b5060e0c180da8a6f1fbc06d4407880e036a283c87b01b5139e3d780da858b2f7406d41ed83da036a01fc03f01b507ae0f582c4898f07ac65e41e583d60792159c2b301b505b60f5816c83df07bc06d44b39946036a24ecc4701b50dfe1bf80da892f331406d448b9846036a242c89b01b511c64b180da88b7307c06d43a98752036a22cc95101b5113e3b080da887f246406d4435933e036a219c5a101b5103e5f380da87e72b0406d43f19496036a1efc1eb0eed0f4e2b180da847b08f406d43d19572036a1decaa701b50ee60f58a7c875729a406d43a78e9a036a027c04f01b5077e0ef80da871707ac2af43818a8e036a1b8c54501b50dae0f5856080a7014c06d41db83b6036a123c24701b5078e0f581e28407080c06d405180a2036a17bc55901b507fe0ff80da840f081c06d42ed83d60bb2177c54101b50b962a880da85bf155c06d42d785ae036a167c2cf01b5064e0c980da830b061406d424b8496036a0c8c19101b50b6616f80da85ab0b5406d42c185ca036a147c2d901b508de0f582ee820f17f41de40158f9e0054083887d0556212c11b87f1051e20bc05486d3127610ac21284e10d9622dc46f894506ea13f41fb85850c720fca147c2c1020f00644178ba90f9e0064417810711fa08dc3f88015051e0a4c17b88ff05fe2944373842b084a1d7c45b88df089e121217bc57911de05b2173c5e30bf1005600a87ce84a714dc643860c802b0f3447e8253095e129400a42dd9832282a00ac28f002a20bc00c887d085223fc31381d906260bda00ac253095e0f3447e85ed051e08dc3f882ad10fa050430381650e7e1d4c00a82cf01b62a4431a40158bce0bc447e828f0552212c17f88ff0c4e05b45608015153d094e11b87f105ba094c0a082c085bb0f3447e82370fe220bc054842905ce0bc41b588ff05ba20bc00c879a86d7006443e828f0c4e076417bc47719950b9e00c887d046e1fc4214828f05ce23fc31382ab03b20c4c425847712ea237a173c01910fa0f3447e82ab046e1fc405482dd9532212a129c25305830ab443e4253833217941e688fd0bda0a3c1298015153e0aa4425816d11fe2e0417f851b02ca138427584bd06c622da129c19904a5062e0c580da85630bc41dc830e851f1ccc147897d051e241c11b87f1056202a43e742b18f9e0ac447f828f03b210ac21288b711be04ec10f8a0e8563219413282370fe20a0c365875f128a0c142ad857312ea02fc46f83f7085622dc2c289eb098e0e7a113c22709b50a3e399887d003220bc11b87f110ca0ac447f85eb0c2e0be43e7814114a21b9c4a2875f0552191c4258459051e11c446f88f10cea2a2c06e42b1829a23f400c882f0f4a1f3c154884b056205b2159c49715790ac60f5810c84a7199c5ed42378f9e10a410041d7905e006443e41ad83ae036a02cc4e5007a181c39f87530c6a139401e86070e7e1d4c2138429046e19b40bf817704ba1cf44a28a3f0e9225ec4a4841f0a4e14cc3de80af094a016413486f7012206b41b8860f0aa61ae211bc25d007a1394303873d128a28fc11ac73f13621d244bd83b483fb07f406d422f8c262d0a10ec3f70bfa08a420b42098f6203143f4419f8e56036a0cac5ff00d9062624385690bea1cf43a289490ebe1a5c5c1856b08b6))) (q (q (ReplayFast.packedGroup 6 0x60258c9f00ca1fcc00e87ed0002149c3f8851b0096179c00b84e50fba22243ed819104960eac0c580928003012c3ee80650fe6255c39f87530bce09f400e87ed002e1f7c3b6816b123e05c43ed83ab0f62024c0ad81db011e1fd4313881f07e61f6417884e300e20002047c0650fe612244ab405183ba070c159404b803a1fb400b848709ca17b43ee87df0fae255c39e87490e7e25244bd875301d20144336808f05d62e3c5f586bb071e0e54364872315421a6c31a82810a4e05dc0d780590095023e4ab873f0ea603a431a87d701d203b400e87ed0fba255c39f87530cda1cf44a480170fbe146c29385330fe20e3c55086330d921fd40478609035e081417884770abe1562076c9570e7e1d4c5c740e98fe60196504814c80a31ec400b801d0fda139436987df12ae1d244bd828713d616dc3b689e30952085200ec0170bda019407480a3003a146c2a682df0fe21fcc2748051009a1f5a028c065003a0b7c3f982f706e21f9c1fc851b01d21f742f180df0126255c13784910e7a1cfc4a28753123e1f6c31582cf03b61a541f982c302de0bc414f82230256069c3ec832f00a20a5200ec0e900ca1f7400e87db01da1f5c04981cb031503b607687d912ae1d244bd8c8f01d1007600e87dd01da1f644ab874912f61cf44a280e90146019400b85ed04ca0bcc14c83d500a2256c3eb40518bc602ec0498209080e09bc24883f1182e17f42ed401d8fba03b43ec89570e7a03a403285e3002e17b43fa80ef003a17ec3eb87e901be024c1fb87bf097609bc028836312661f6a076c0e900ca1f742f1801701da1fd4077801d0fae037c049826b0976255c39e875f00a21f6c58481350fe1014606f81c6803b1fd43ee87df0eda255c00e80510fb503be07480a301de1f72076c0e9014601943ee80ed01df123c24880930fae255c39f8bfd030103b605185e3034203b43eb89570e9225ec4ad87db080a246a076c5ff0bc6037c049826b080e0fc460b85da81d303a403283d50f6210a429d868680a3255c39f875300ca1fd428b8196800b09ec15e82bf035a03bc076806f07a60014028820681d3019400b87dd087e0aa43ed87d901d213a444487f304220e9c22d82df017a1c342eb81a081d30aa43ec843f0fb61db43f8810d0a02084423840658f6210a40a687f300ca1f5c00b89570e7e1d4c0af87f115421cfc3a987f50222081407480c706f20a24089811882bf17b427484d28223182431940e98fd219640f040838fc60de4063855680cb28240324079843e1f9a032c0650fe205343f989570e7e1d4c3a4897b0bc6087c150869b0fce119c1404065802e17b427484d30fe605343ee89570e9224e435940178fba1f7c3b680830fae255c3a4874512721a5c0d9806501d2005c0b8817902e605ec3f681b509ee10542ea851b145e1f8c38680890cf6057c119890309e217bc2cd8597022201e410b81d282bf020c3eb80650366005c0bd87ed082a13dc517870d02e203a40da89570fe22ca423487f3046e1e3c1ef87da802f1f5c074857112ae1d244bd87df0eda0a04143825b04c2098c0af87f3029a05a42148357015e005c1a8415f8b5a255a074c9570e7e1d4c3a4897b0bbe178c3f986a50fd9019604187d712ae1cfc3a9874912f601940af85df01d1057e04187d712ae1d244bd8065140e1f6c0af87f3037e0b140a6816901960cca0afc0830fae255c3a4897b00ca166439f40e98d8e1fca032c17100ca03a43f685e30baa0b9451840e982be1fd403280e901061f5c4ab873f0ea613b43f882d30c6a1fca169c61b0ac5057e03280e90fba020c3eb89570e7e1d4c3ef876d003a1f6c4ff87f3067e06fc3f684ed0fe103a627081710a36129c17387ec80cb255c03285c10bbe178c3f987ed092a1f6422687f101d20b4a032c17102be175c03287f3092a11043ec87ed094a11343fa80e90fe101960af85d30fba020c3eb89570e9225ec49c87df0eda12143f682f90fb209cc3ed801d0fea158c3f8814d00ca27b4183ca4d0f610be604187d70fba1f7c3b685250fb60be4162830702990b1616286ae85f31db43ef852505f21f6a0afc15f0fb215c43ee80830fae1f7c3b684950752154a24ac0830fae1f744ab874912f624ec0b8873f0ea61cf44a2803d0fbe1db422080390fda0bec0bb849505d5057e0b887dd01061f5c4ab87df0eda133c3f882e50fda1ec42ad87db02be1fd407485cf0ac61e3c3f9455b8fbe1db43f887b112ae1cfc0df855b0fe5133e0b887dd01061f5c22087ed0ae2255c3a4897b12721f7c3b6844d0fe60ea43ed86cf149a2c4c5638538892b1aec4f681b104d10ea63f983a906ae05a2226c9df12ad11060d980830fae255c39f8753007a178c20a84f70306121424e8a2f08b2146c3f987e706a2304c318891f0fea18243ed85790d810cfe04187d70a2e0be6065816885cb15343bd41b38366079651287e883c310843f141b3836628320d2c4f109a500760af801c832f2a843f9415f8c2e0be40af40838fba179c4ab873d0ebe065c041849504de0aa427d81a50fb2294c3fa857105fe17ec45d87e90aca30944ac40838552020a0dfc62d03da0602041c7d90ae2065c0df81e105ca2c643ee809312ae1cf42f384e709f612cc3ed833f0bae020c3fa41e1837e065c2c587dd0eda1fcc15484e70ae506fe3ee819712ae) (ReplayFast.packedGroup 6 0x55639f8201000202a45fe413b83b204ea09ac4ed181d04b60548098819313cc27e83750d3a0322095c42b0852218442b82a1029a080410f88670002063c0a08ba50a3614f41b88b9916b1047e303842509da236a08dc23f0656195a08cc57b0b49044e45d870709fa0dda088c03d164d02e605c800082030fdc56640ef86c60a840c640ed85121322074c51d0061034e2c4811f0ce503065a78b8d08720bf420c409d99220c4449782fd05f61bac362406385b20002018c4110fa6018c47f8031013a2402018c8f501821f4c03188ff006220cc01e80d3122a1cfc30389b509c2105435383d5137d034e018883301d223d2060c7d300c623fc06080311066097420889010a5e2f6406940e981820974069c281127605c405186010d4d030652e80c0818722d427b81b9082a13d44078a2f07f503060a686a70fa6018c00a8901109e080406082ab1101030600087d3013a23d40188833018217540af853a818305c41ea8233180502760188833114e1eb415a40998402000203ec25f0c221362038c141000101960aa8000809717842a2819e80571f444708c8b10cd009e0218bac802f139427684930029000604c87b10002005c3f689570e9225ec013800b04ba1582013c0650fe2000400b86890fb61fb427689570e7a25143ef802705e20c4c18680710fea1f642fd825d05621fa42b883f70392182c025402780fa009c015407180ca1fc403e8001002e1a243ed803d0fda13b44ab87450d2e1cf43af89450e920cc43ef876d05e20c4c186830f0fea1f6403885fb018608bc30a825d05621e0c3c387e9017e03041fb85850fc60f740698529072e06a41ff407d80ca1fc400b87ed12ae1cfc4d8874912f61192015c0650fe2000400b86890fb61fb427682c905761b0c0d68429029a08f43f983210fe9009e00082ab00ca1fc400080170d121f6c13e87ed12ae1d244bd87d900fa17142ec827b056e09e415c870d1972091c0c981fd004e00ac205407d8fb201943f88001002e1a243ed803d0fda255c39f89b1013a171c2b88a7305920af40d6842900ca1fc400080170d121f6c12387ed09da255c39e8949090e15ac3a2869706621db40a684830fe601f429387f508da15a41858672813b027403287f1002e1fb44ab873f13621d244bd842908ca01943f88001002e1a243ed82c901d21fd42fd87e907ee105c21e812d043e0f4a074c065000207642d780ec81a70bd41f4859a80cb255c03287f501a61d0407440d381a61f6c03287f5002e1fb44ab873f0ea6000416682c913721fca069c0170fda255c3a4897b00020cc406987f30d2603a600087f30cd6177c074863f0a7e0602074c7f30c3a0602069c0650fea255c3a4897b0e7e1d4c00b87ed011e026607487d6811f281c48f84a7094901e650386110c620244175406580ca1afc2fe80010cca01e404c85ed011e034c3f18ab301de1f9c1f0850e81df17f40e2409980f2000412a85fd0cca124c27d8bcf01320eec0dc83390fb217c4069c9570e7a251400082f106260c643ed8b390fb1023e213806480f317f41fb80bf082e000433285fd017e01e4559825508de11cc3f380d3011e124c27d83ba81a714141ae83e113ea0e34024806e811f17f405f80d280f3000412a85fd0cca255c39e894505e20c4c26183190fb61f6413285f1052e069c03c846f0c9e023c04c80d386f2262204cc00104aa13ec1dd878b0fcd023e282858e80f317f44bf406592ae1cf44a2800100f21f642f8806505e20c4c3ed8265053202fc10e820880cb1ec403282291779020e33284a080cb000433280170fda255c39e89490706195c241856509261ae403287e90d1a0dba03cc2ab00010196063810106f1005e00b87f302d2005c3f980650ade1f8a032c017029e1fca00bc5e300022824041808f002e1fc40fd824f0a9a0f540698064802f255c39f8753002e0004047824707aa255c39f87530106282403c851b03fe06b4241807d15421fd203ec1d9077901e603c84e9011e01f450489570e8a1a5c39e875f00020cc43b6809903b203ba04cc07909d2023c03e89570e8a1a5c39e875f00020cc43b6809901df1fd4305867e813328240008627062611dc0f2408f92ae1cfc3a9863512ae1cfc3a9874912f61f7c3b680e90fae023c319869b0a62094a047c9570e9225ec183408392ae1cfc3a980010662020c4e18098810701e450480ef0fea023c1b18082811f255c00081110592023a088c9570e7e1d4c31a89570e7e1d4c3eb874912f6146c29787f10d362a74140407980f21fd4077c74112ad03a6156800080f315c4504800100f203b434880e90fb503b60ec81eb0c4e046c11e40e98bc6255c39f87530e9225ec503891f02e2146c0da407992ae01e4313808f8f1e1f6a03cca09000207642b8811b011e0c644248655047601e2047c08f141200042b8862d12ae1cfc3a987d904ba03a411e87db123e146c0c140e992ae1d244bd828102e209f400081d9082a178c176831309ee06d4325841b097e0da41c5408f941200040ec89570e7e1d4c19887d7165a0264088891f12e6146c2a187f080fb000401e85f10fae0a9c3ec4065848e081c1bf8501077e094425d807d0cca0a3200ec26f12c100065048001003a1fb44ab873f0ea61e14025c14d0fe5000602589570e7e1d4c03287f300020b3c00bc9c30fb5)) (q (ReplayFast.packedGroup 6 0x1ea404f40c791b6211c43083f70c0a234a056c5e3054200a406340618856008c03080ad0bc60a84063c201043e00040c780a901c102b62158425004602b447988db018e03d609080ed843e0a840c740c7803205540b740ad802e228c3d488e107ee031c055836d09ca03b447e80ad136a1cf43a4873f129224e44bd89b10d7229341da820f0b1a27b409c833a81db0484065c21f05422cba056c48709ca005c3d488a3007a23f44da80ad02d501862158023084a00f428d82a10052018400b88a30f52238420783f7018e02ac47e84af06da05ac24389b5015b05dc0bf873d0e92252449c897b0d721334526820f0766251c29c40618856008c15080290a36109401e88f311b60fdc055821f0c6a063c3ab8121130612bc303402985ee0dc40c7400f8886003c228818e801f00a422a800100c200c40078c7b044a04aa030c3810052053403087330aee10a401d83310ed21ef43dc81950f6e149427089af043215443e54061884e10a43b487bd0f7206543db87c10a4a15bc27687ca805311542ef854708a2063c1c0814d0d5e00040a281df07020b5c01e833100320ccc06584e9138a059411582f100520aec1e9806101e1029e0f4803080af02b405383fe806b178c1d283a2806700cc01a85b30ef100a610183d103fe00a402b40d7976208b206ac2d5000102ae2bc83750209022e276803d054a181a02ac7490eba01543034077994e0cea00dc2ff127225ec36d8a23066e24ec52f87870f0601dc045801b021e082c0ae844a813f14b438c874912f624e42248a4d13da0a1a026c429001d00861028030803f178c1508363051213fc5ef8a1b0099005e2148017085610940c68022802f00f413e8331085210ac011801f0a4e075c04f860709ca00843ae8017033d008601e809f0c0e13942708429084a10ac011833104fa007c29381d7004206a414485230a66146c49c897b149a2a8c1438c2b03aa035c000842d067608ac2d385750436063a04fc429066209f400f852703ae06a42d64021837e13942438115006d007e214803d003e006438c81350e9216dc4bd809e803f06bc212801f0c12182c308803101ea193442e82f106460354421401f835e10942158023037e162c01e8631123a1d7449c897b149a2a8c0d980170e4a00c4010820f08c60e7400f40218c621d744bd81b3149a2a8c3ab87170d1624e43a8875f0eb606bc01e86450c860c0400f842f004202aa00bc62d002e0814076824b0486046c0b641bf82461e520d9c03d0b7216d4140849f1239007e49c8139066e0bc44bd8a4d035e00f413e8331003e0a0400581770d020fd405580310366182431a875713061c640eb84290c9906ce2dd8630815700f430587351285007e49c8139067608ac19b897b149a1a2c392870b035e00f413e83310b6e04d4318891d03ae1d443ab875b09de1d7c38b8429004603b4018830307920d6c03a80730c86118c1c9801e80431c94526803d07220e740d9864506020c0c1e48139067601d4039801f837e05fc055801f004106fe12e8261008a1a7c258827f01b106ce1078462835f00f449341a9807a129c303873f0ea6146c215802302f6157c102819f954200c20c6c03d068a223c1f3889f02460a2401284e50c0e1cf439f89491362092c28283470ace27720c0c229006105be01e858b0c0e0ba408f8ae504520fb2042c0850b4504ee2978bf2826f04dc5b3412f95de1ac447e4107888a0002041c7c1004710a445283f7025e0f3445c82a104020674000808310de008c018813b06aa02a46608aa117fa215c3ae873f0c5225ec49d8283107a096c30281068277020c4b840d181520b72041c4290402000409782a1033a0f3445c88a507ee060445980d1006217f411480c712ca188c09d837906aa123435185e70106176a068c429114a0f3445c812f05420674100800103022a840b78757107a260c30280d083030fdc0c08031154205bc3ae883d12721814581885704e631da0c0c5e307ee17f411480c712ca188c22b837901061a8a0b7c2ff1542254c528416985520d5209dc3cd1172229421488830f12048415a88b6825f10a410f41079116034650586bd0ada2b92050c305076d027e0968282810704bc151809f01a1008e215842903b2008c04180c706f20284150821f03390286311857f020d020e2148023045217f409d84470ba2188c209804d843e0d3a011c16906aa1094011885d085208040a68001199a2382011c42903b21094189862708ee229415683550046013405084a305420602026c429084a0764313831308ee0ab41aa814d11c225bc16482cb000202a4041857905420132041c1d90c4e0c4c23b88a5029a2384156896f06aa1ad432a8447047e05bc46d85e3009a124c2bf84c708190136041852f09d20132041c8a50106237a0b7cb7702f6209429a86d111be24f41eb8a0101d9008e0ec8627062611dc2e285cd0bb209e413d8655088e1cc41b2840b043e093401189fb070e0dec20d40a1829a23840ec87e1100206342e585790aaa065c25683b911b602840b74197835a120c01f418d83b21ad411083b90479060610f801282df28d4566416984fa0ab41aa415b82b6179c1aa415b8b8616f421482e90e7e1d4c550803102d2056c11488be82d310943ca888f0bc60ad446d415b8b8616f4214822908260dd42f3835505d2) (ReplayFast.packedGroup 6 0x152a11ec23d04b701340a64253898a0852128c21f0ef9090e1f98092847b090c2f5823d02ca09443e881490131090e47984ed09ca13bc00a8243117109460a087d08487090c122c4290fa1090e091823f91861f4211ec2ff13a508be17f803883c302b400185a9086207840b74147829a087c1508b2f0aea051c01081370295051e0a6821f05422cbc2ba80ad028e21fc27d85be828f0cc40a685eb043e0a84597848d0aea13ec145884d05fe08c411583350dd6260c3038147045e2382118c0ad0b4a0a742d340ad829a162c28d80810542031c3d488a3015a103c479823d047e21fc04c8125028208c409188c2846317ac272816b0c0e05944e2817502fa1d241808303046207c435681d301fa03fc046867a847f058411ec14d018e08ee45c842b0fa1031e1e082a10102146c305862f0eae260c50580c7004630cc011808309de1f2a107c0230249031e04c80810a36182c31787571306282c3ae893905420f040a6801f02c2083c2728a6b10f214342858125002e05040678b03084a2e042f380c6841f048c107823790ea08be2128124841f048c28d818f051604940f9c141084a2e04421416185120a840fd850e81030a84040859f0b3a05841448021152502060f98161051200842d582890042083c0e48081039507ce2828160833b09d430341618782058429e819d05420d3c0f9419d854206720f9c22d03e508a60c0812f03b9058615083c104520bbc1a78009002600440ce822d02c108a60a683c106d614242868021045222e40a58379045a1084470422d830204bc4bc42298a12143428d86350eae260c11485ed0d7a181a114c0210295089e1358a7e8447088c15685090782089615081b6835f06cc0d7806e8447141414481fb1321052e27d815503ba0754126813308e903a601081e301d205540a5420b827204dc53541e382aa173c09c813702970d3c26841198cd602740b98155126e0774218866b013a05cc0aa893703aa06cc1eb81af00de04642018009069e00441a9820a8233153c1f185a8813b052c11184df0cd618f404e8245023102760a6822308860854228814b05c20b3411381e3013a0892113c44308a2100c009414b8446053433585df088611440a5863f0a7e089410ac591042a0fb20a5c66b0446114422185930b8e188430e8b6d14d60534214814a844b107c4fd41fd8bbe19ac5c2851b06b2010c0fe8b6c844705340a785208443137c2c7421d802e025210dc4df058d08664bd8c90842f0e241c28049065107a606a81db01ae03ac16141318b220fb4098844303d1085609881e8810f013c043421183ba089c0ec420f84862e7a105c4fb09a106360c681d4811f1d2439f897b0ea6023a079c0f3046d0826079836081e303cc078400185820002027c04f0001014e0298000816f02dc000415382a60002102c45500010806165800083fb0b8c00040b3816600020fac453000103ae075800081cf039c00041eb8c820cca0f4c64106290796320858683c3190423c40318cb600c20eec6510061076632a803083ab194c01841cb8cae00c20e4c23f0061071e0ec8030838b15fc01841c3864a00c20dfc327006106ce18e8030835f0c6c01841a988de00c20cfc3130061065618c8030831b15f401841858aee00c20b9c493006105be327803082db1994018415d8cba00c20adc661006105562bc80308273189401841378c4600c2097c5fd006104ae2ff80308243189c01841098bc6042208dc277026d01460c2805081b7177c06d41158be611aa082c5ed196103d62f689a681df178c077401d8bca0072070c5dd0981035e13c85408193095434140ad893604ba055c4ff184d027629f8518804710ac0114077829a21fa03ac25d002e00f40b989030dce1ba44a28915053216c449d40718bc6113a030c67b0459006611d8030802f005c21584290046007c00c80ad04660534030852f040201c45ac40618852005c2158023003e006421280ad04660a841b185e3007a09f44708201043e040400086b70282271c064401788520264054801700ea01840188c7b08fe21842158429084a008c08a88db013a23cc03b858b14ae0414070843b07d901de3ce803118f6218408a88f3028202a4478828900ed018603a80ab08520182055c61b001d01d61e68017112e1e740a080a911e610a421584250046236c03a8031193624e44bd833706760a1c526830302f2035a04fcbaf0466263203ac3f701ea02ac0af88f0802f005c0a080a9007a01d43668685084a27140bd842b0852008c02184ed09ca045400c812311c101d600b80a9085610a4212802300ea08cc0fa80190246053447040758856008c2128429002e0504054803d013e00640a688e10f52228c03081230062139423f89eb02ca181c1308263041a0c0c3a483eb12f61a2c03a828701b205fc34f409f8852050405484ed13f2010c08a8061013e00c208ac621001d02763e288db013a23c42ef88f308521e740a080a9051203d403bc24b0a0a01dc0188141022a0c0c10683eb00e6326c05486ad01fd045601e8337021f24e43b3409d8bbe23cc44b879d013a211c21580230bbe23cc0ad83a081c30a8400c80ad001e0382082c14118f6027c47988db108e21841fb860504e6295c133863a81c3080410f8001031e050463d809f11e6031c52b848c813f00f400b84ed1146)))) (q (q (ReplayFast.packedGroup 6 0xc3e88027038e109406588e1026e04bc1414027800206bc00187d1038e1094470818101d9000e00082ab00060054000818b015a032400cc379045a2292001c003000203040438027055a021c27680a70242071c1648197007e0af40a885cd003203c2043c1c7010e04d41234087826a039a001c087000206bc0ab81c708f6000a021c0431031009e1568027022209e209ac4ed055a029e0f38354800700040e3819f032a06cc0d78087014e0ab40888157018200542768527134a1cfc3a287530d2e000c1ec862f0b2a18240c640a7855a09040ab80a70222030400a8527134a1cfc3a9814b026a18ba0a5c19d0f7104d63088bc0814f0a6c0f04087800206540c08aa9035e055c0d98241033e03040e380a7010e009c30881350295021e0608001014e1094156819503022aa40b781af02ae06cc120819f038e210c42e88270c2204d400a818b053616ac25681cd010d029e19e82ad032a0604554816f035e055c0cf87b70f721ed43088135002a062c25680a68417071c0908201054a07642e6820a837f0194100834281e3071c09082c9032e0af415d827b01e106763088b3a8297109401188df05120782076c0e50045039e03280630685029e12781c7068606bc14d82268003053405380ed002e000407389d31061039e05380ed018202640a080e7043a06b401082290296026407680c1014e05040ce80e6835b14d400a8081046626345e340e7843a06b400a802101ce008a0d6c023104a17b415482991551052e1548aa88003029c07680c10be2052c00080990282020401082291185020609e80148003029c0768017029620c42f882770002050401181ad037e008404041bf818200542768164835b0a4c0df827e829717c405380ed0182052c04c8141033b04f400a80231252008410d414b8be2008c41280150496008406340ed8182029c3e8814b0f6e316c3b487bd0132210402b801509ca0a2c076414b8fa203042f8814b035a00540108229114a0674272821b82e60a3410d41ad89da134a0a5c0a70fa21da43de80c102961ed42f38099090204343dc8c510242152c04982a101ad052e05387d10ed21ef406082b3002a043401087b90132015c27281210295039e07682ef0abd00062f38001017212ca063c0c707c90206125808107c901be06a80e7035a01ba053c0c1052a0ad4053802104d621fa15ac14d052a030443f83cf045209ae00a82a904d50a560608837052a029c010887f0566005214ac14d106e1eec060887f05660a5443e42b38be22092153c4ed00290a7e12e896d12d1006600c81d8852b08a412b4057807a015a135c8411035015e303826b0e7e16b43a9817702fe2e3c33683ff00ae098c4f542798c2204d20c7c139026e063a135c533124908a610f8225044304dc0c2822883d305343e841c3824207a20c6c565045103061ed80c0823f04840e1818c81f705b426f822107760a52060c29f023e211c060882b04d623cc07d8b690f95047e14f884704f221e413588f3023e0a9c06380c8854f09e443c811f031622cc1bc8421054d047e060882b056624ec48a873f04ba00f447889eb15ca12bc3e58299023d0ace07d80c1105602a43e5414b82e6052a14fc0c110560aac14f42a7845a236a0c5c25509f6062a152c065033e0a8e10086368317071c0c54279818209e4415429f90f209e600b87ca83d309e40f440eb833e03ac1e1429986ea08b2135c3db0299090e0c285a4818303041568878844f031c2d4420b8242072c15e81d90a2a05520c5c1730b560eec14d829482c7054c03740c187b60a8410f8a6b029a23cc2f380c101f61f2c0b1818b041609dc011842511b60fdc0c083ed0bb6057c2888b450451062e07d87cb02820f6c150821f14d6053447980c1051a179c2f58aa1013e008c212875d0eae23c414488db1272260c1fb8a5116060cec30382ff10c208ac27088470c52169c288822682c71f2c0b18aa1084a1d7446d89390c0a2fb452841638f9604bc4a740fb8f9610a404c40c18bce0644060800101720a4413b87ca81830a6431680fb10c20304154826a818303ec4308299112e1e7415488470c22043433e80c109d2058c3ae40fb8532064401784e703de0aa407d85ed0f96211c0a08429037e0594257824b018e062a0dfc2f105fe090a073c121037e039a0d6c121038606b214cc29911e6042c228809304de01442218a6a853323cc085827d16661f2c13b84b28097057402540e781aa039c15f41ed85460a7c1518879053207b443a82d110fd0a8e1518879007a181c277886f0f2e08da151c01702490a663cb8299053f1d0411e42998aea0e9443c81ed10fe053429f803b09f602120f6c73f0ea61d244bd808f0d4a07b44284297826e076214ac15502e606bc0f181c084870484167824283930724120428d815a1572141c18103b109de2ec821d04e209bc13b80fa84ff32ac43342778796008a13ac5f102c909ae4798889108d099e0c281b683ab05cc0ea423f882a05542fc838b038a04dc268822906ed07060b9816d03a906b60d682bc837723cc0e084151172140c0dd41c1917208fc0e088f284b713b427484f111e622e43e8825b084a23840e0c3750382175212dc4e909da23cc20a84e109e222e40ddc1bb047d08f611e825b04cb20c400b87d083d707ac0a6425f96460532121c5e70486) (q (ReplayFast.packedGroup 6 0x33a01cc0c10246139443587810072206a033c00100b6083a02fc0930e6d016e00a81fb005e092c02c80c700b60ab401187b480b7016406080230f8213bc3b487bd018200e602b8098805f000401780390b16000c060852b1561010e1b381d30cf21aec0d88c14805f010c0174055855220da017c001047a21fc0a6802f00870ab402a8043029e20c202ac35500aa016c02f82ab0002018611e807680bf0534426405b818205ec01c80010b16000c2f5825d146e181a02ac0390182017c02d805506aa00e400080c10a5605ec0b5841f05562134098884280b700e4060805b00bf022c410405b8002107c11e80390b16000c06080430eea20744188827026206245054055800208f440d80438182022c01cc01500860154011806100020154060853500be00e402d812300ce095c15481f280cf017c04c405b80b6018202ac04300a9018600a805f000208f403b806700460182033c05f0072088c064406183d2017e01c82ad005d016e060825900010156092800080870ab401cc355008600e4060800102f6016c4dc875d002a25ec52f80550ce2270202dc04300b3000411e8077002a07a4215814d02c222e202ac0010182017c0f6821f0449010e1aa8043018205ec0008aa10eba25ec52f8ad100a70aac0124043800203040bd85eb002a0094122811909ca181c3a4873f12f626c450381fc80730d5404c8001007203044dc842902f61d744bd8a5f138200ba01fc107042900e600a8039007e051c060403f8072000400a802f013a091201cc099005e00e415587048073000406084e50bd60a7a017c001004b10a40924009825e04e40d481d8800300bc15680010852002401280c100861ed43de876900ad00960008009005e009406080430f6a1ef43b4803d048e181c39e87490e7e25ec4d8875300a601e43dc8039002a149c0fa803f12160fdc124403f833e048403185c501d60af40ef8ba08073067c031816d007200fc2e6815300dd014e051895b0345010e012802f01821394277800300a61f02004c0430012029c3e84045814a0112009c155091a071426b4009804a00bc0ad89370bbe050c347845108860024008801306a20d340b3840a80a705cc12780fa809702fc062859111c10096021835500960304012802f0002014c001805480a7014c02ac1e70489014e0b9816d09c213bc029817302aa07040d983d701f61482029c1e304aa0eea025c025005e0464060808b0029010e156802e804b00bc15680010182010c1aa80250489010e01780c100020d5421489b3002a056c03682550f6e019c213851b0f821144221850504862e8201cc16d0242067c100811f068607640938162806f09bc1a6402f819600bc44a8000805f00040608043007200bc0a2803708521ef43b4804b0fa2120464b404b80da1edc2f8813c806f00040608043007200bc00a80370a0a012c0aa81731176024c02c404b80e6091201bc0150a0a05140ae804b09ca17b401b89c50a3608ac22185a508a2099a025c15d126e14140aa8173010e22ec0ee80930266012c22182da806f051427285ed138a17b42728487028a29140b2816b0e7a1d2439f817502fa07c44a486ad136203f407f803713ba045c0468060808700e401780010182015400a80530086099202ac145027a10a4058811080a7030401c802f002a0d5400b805300da0142029c17b02ba24dc52f8a79125e1394375808705e2097a01cc205005e00040608039002a032c122804300a6015402d80738bda24a202dc0b900b3012c4854055884e252a029c5350be2179c05c84270a42242c1fb840b124e016a025c5e707ee016c20540438a6a010c028804b083a0d52028c7b7002e205a025c17300aa10a43da87c109de079a021c87306a900e6060802f0002032c12284ed01160d54295858b00720aa40d681490f6d00e62f88373010205c40a480e6805f00e449b80cb005e0054025800e805f032c01c8001005e010c1548ad0808724dc007c00f06a900be0658001007203040298145005e042c16b804305e613b413a402f819600040298039126e03041e38749127228742288059005e110c0db402f8322177c01787b904ee0a440288092805f0ebc01781ef01ae0eb202cc62d06aa0f1c3a48939143a05140c3873d128a17c4149825d0066317c5b583fd06ce0e641cd8619161d014e1028039800210a43e880cb00020304076803909ca016402987b480b31da415484e70f6e04343dc405389de1f0400a84e502e6014c3db805583721374485405384fa0a4c1574039802a092c213807f0a4614cc3de87690072015402b8c5b0f6d00e606a87690f7a14cc291851b007a181c39e87490e7e08d44bd875302e205fc0bb8b8f05d60ffc04880890c221ee401c805280ab051402a893906762c8c10686ad14b2330c5b5873f0e8e1d4c3888b8f047201ec039847d01fe03f420f808d01c61aa42304039807a181c39f87530d361cf44a28a3f0e9225ec140817702fe2ff417580af00721aec13482fb00b206c203fc07f0f6a0aa41e287b681ab1ed40c880e680a7070c06a8207009e014c03782730e7103b606580c10ed21ef427688410f6a06440738481104a02c43db40e792120aa43dc88890f6d032e3dd80a788520002043c15503a901b6095806c804f071c10581c9037d00060a6800080070a9c06040018002) (ReplayFast.packedGroup 6 0x6e00e8005008a006c019807502e220dc305827d0542026403c81d70a5e027c119813b01ee07da03cc0a509f600d400f8afb09aa15d40de823080eb00cc00d827d007a009c04e883d034a02440eb403381be006c13e8027013a03b441e81d709e20364558401b84ba28a413e80b1014a009c04e80b70a362ac44ff87510eba2514019801b10de0a8427880b903ad01961508064808b2b4400e800504ba03bc514825d0c1609f40528027013a01e40678107010e01140eb809309b213c40bc886f0f120bfc03a40ef81be027407780cf98e230e2053c0df000d028612d8a0a80e3107c4708253186d01ae05880a5004e029c038850900d60e2a049cab10a5e0052032c02700e2023c0434005803a0014426806511fa096c3e8809302e226f4214812c8127001c3e84065800a0192041c01f00450196122801f0475001e04e8022800b001400e809302e2001c032808310961edc054813a80cb07e43db8429003e22a2003c0650106212c3db813b000e028c21280e71085020e305825d09b20052032c60b09960a04365892f0eae27fc28d80cb00462294454808307ee12ac050842705e21ee403282a28127001404e8895012600542978ab1017713c40414093804e02460568092800f020c2138098800b001405d80df003a1f4447e803d04b6181c3a4897b000e03bc5da8867014a009c0588077019e1d0c048827b12b2230a003c09d004e001a06cc51b01b1001e00380b1048e023c07840bb81be007400280bb01e901e6013807100f2138436a40f581b2005428d80ef156227fc278875d0f82086441e40f18162044c2838b9703c903be01380cf0162023c08380868177009c02580ce80bf02ec02f409b810e06dc036807880bf02d402f400181360002001c003037502ae0558000806b00d4000401f803e0002014c029000103b6172800081d710d400040bd817a0002061c0c30001039e080800081c703bc00040e181c2000206fc3d5000103762b7800081b70b7c00040d98306000206bc1a1000103562458000801b003400040d3959a0002067c5370001033622e800081970fbc00040c9865a0002063c109000103160ac8000818304a400040bf8b02000205cc469000102de2fc80008167286c00040b189ee0002057c8b50001029e0da8000814b1054000409d8baa000204acbb70001024e3bd800081231b64000408f893a0002046c4970001022e06e800081132154000408793a20002040cba5000101fe1f8800080f71e9c00040798f7e000203bca2f000101ce1b8800080e312fc000406f83360002036c2f7000101ae1b4800080cf12dc000406389720002030c4bd00010176247800080b7140400040598a92000202bc1990001014e2f28000809f1774000404d86be0002025c363000100fe2818000804f178c000401d804e012c02681250f76007401bc001082a178c27b8a2f033200fc25f8271006d0076092801c809b0ab4025c0270f6900fe00084150bc613dc0cc803f097e17541bb8369031e0332017c001082a178c017404580020a1434c401d8002037c0aa84150bc613dc517853708b212740db813907f2100400e834c808700040aa8415050a00d40b988c901d100fe0008155082a178c27b8199036a12fc268836902e607141c5403b834e1352017c4bf06d208fa013c001012a0744011400b833e009a002c0710001000e24d80018002010c0014001800a01340004003800a00040298005000200940228005000217ac01780c1001600fc02e87b70ed2036c20f803b0f8e1f3c00189a5084e1f040c481308017001400085eb001600bc060803f0f6e1f443b4841f04ba182c21380570f8e250c081808309c213941fb875f0f7212ac18b821505920bc42eb8436808b00140008025000a10a44c9400b8016000401f8124808700fc3de400b801600fe214800480170814000803f0be6030401783310ed21f4427282ad0f6a181c02c808f0f9e1ee401c824700c60ebc177862903be002c0ff82030326013c39d827b0a3d00fe002841f0f8e2244002803f0001010605b80b30e7500e60fa8107174100ae2db826104c62bd410983b2801718a406b40058072030402d800100c200e4060805b00720ab403580050556002a002c2ab0009002e00080c10e321cf44a2814d109a219c18289870c2e12ac015400583d200e406084ed00020cc4033837d005e053415687a9114621344188a0b04ba1cf43a48745128a25244bd86970016010424385691706289c2b582b106da06ac021830b0ce6146c294800502e203d402289bc800b0534164824703fe076c0cb804b16c600143a1804706ca0a741c3404b88661d0c12880968087109422f88e0808300e400080c109da282c3a4868b12f61cf44a28067029a0ab441888a30f5200bc2f5824709f2012c3c3830b061202642d981a704ba002c05489bb02e205dc0e78043008204fc06c406780ce008c0f4406b829a20c2033c0390182016e035800080b3030400085eb134a1d1434b873d0ebe252427685270c1600bc243856908da034c583403980b2000402d85eb005e0054125814d024a019c1448505007201cc12b806f00da139c04c8c1d021e2942036c06d024901ce091806f8182139425280008073000402d81250072005c0b44039802a016402d800100ce08dc1548001024a053401c806d802e))) (q (q (ReplayFast.packedGroup 5 0x4445c87d1109a13ac05486d28023001400180230f8213ac25240098132001e44a8005800e00240a6400181b6001405e80eb000100260258007007e002406e803f0096110c228834f042d0026027805908a20254221801a800f0ab40018007001200dc1bd8010800f00bc3e880090026012c150801f11fa000c41880a10e9225ec39e894909d215a405485ed114600fc003893b13d60a1c2db85b902f2045408285890cdd001e00380df00c100be1568003005e0dec01980118012087c0e382a10096004c01f80cd01120e140248047049a06bc1a881cb01a6059c0088509010100ce004860b06aa18cc00f8035002900be004801f07ee039c01b802f002a00cc1aa4037843e0a840e3822d030204bc072834f035e0a5a019c00300662a8201ac00300671d5c4c182e88013242c1228031001100be1e5802e80630fdc1e580e7005f02d4000802d80ae02fa004c2ab0006002400a802d02be000c097803f01ce009c00980df001602fc04782090b9e06a44bf821116fa0d0403484db006100b607380a3005a0d52004c03f01ce028c009825506aa00b4097816d005e00240d481b316fa25fa017ccbf041100b6550875d12f624ec568402195ce000a009c0130131007606f803f00960182005c0df007e01b4005401b8b92173c2eb805d0761004e066842912160104073400b809a0182003c06d00e62cba001c0030036007400380130fa2002c00180c1018605cc09087cf00d61ee40b8807c802700840058003014a06e405880c301be004c09c809a8017000c005801b818a030a005c0030016001e00e8003002e13d415581b9018202c400380af018601ec289802d0036019c3c8401b89ea009c05280cb00c6006c1bb40218556000a00dc11b010d002e15581248007006c001400581b6035c00580e0800700143e88be5000a0df4001401b80360532005c10b017a0d3420483a6800b001441c801b0042002c017803500ae2072017c00b0042006c002862d005e0abc01b802f10d5008600287bd107217c41a583490c16001c0b88057103a09745ba8a5e8017001405387bc800b18b400e827d000a00ec00d8033006a01443db8837007a05c40108287106a02a4005404380b6005201ac17114be00f4010c9150e7e24bc3ab80b1008a008400a80bb0c0d0086052803502e6008402180e904420dda022c01f0dbe005201dc0df0067007413e82af0066006c002802f838e0274058818b005d00ce00d80a50162019200dc90b112a0fdc08e80e6800b007413e80a5000a006c42687a910fe08bc270825b03ae00d4038801f006605c452f86cb128a0a8425a803b165d00ce01380ad016d) (ReplayFast.packedGroup 4 0x182005c0050852109c3e0808d03ad001e00387d08013000c002800b002e002400887bb0002053443f852f063e1844428826d0116000c002837910de08b4211400d800a064402582a101c6003402f8b5b0135002e002801700121eec01180050016012c150800d0e1d005e0028009029a21fc00280030f76005c40d80a901f2004200bc00901310046002887d0f76020c004c0050931000600280030be6049400b8009000200440a08015003313a411989c48023001400b887d024a00240008019002221fc011800500ae014c066802d00be175c0648290803300140eb821d000a000c274856910d6206c05489b513d61b4c39e87490b7225243af897b020a0a1c0bc802a80030014092800104ee006400dc08b004500660028125043a000600b80190006001443e84e90ad2282c39e875f00020a3c1cf80548003000c002800110fe13a4505873d0ebe17cc23682f100a60aa441b802110a2152c02f807f07e6128c63440198006001440d81250012005c43e89b50e9225ec5da88510032001c0f580d48033001400181251036005c43e800909d20342004c009013100060858000802f00140928083001300140124007800a20c400b887e800b0ab40038009000a004e00c80028023000c274852f156100261aa80090556000c003814d000a)) (q (ReplayFast.packedGroup 3 0x142148031122d00160028007001208740f44005800a000c003800b0002057c00840078006002c2f68009002a001c00b8145001e0064002800103ae010c0ae805908a224440c280dd0109005e00a8205000d00560028003001618b400b842901e61ed40af8427002a010c3e0890b004e012c05980cd0012000409780e70146031c5fe87b90dd2048459182f1012e1cec0378077015630a200bc003000a10a4005815f03ae010c44a8027009602cc01c400b801600040098009054200a400e401183ae007c009400f843a0022005c0090016001c062800e8017000c2f68429084e1f04025800b09d2249428d80df007e) (ReplayFast.packedGroup 1 0x3000a0004003800903d2004c00f800d02be1f3a004c00904ee006c0024007912a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458822 : (runProg 6 (evenMask 217) (s2458822,get4 s2458822 0) p2458822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h30 h44 h58 h60 h64 h76 h84 h92 h106 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1125,(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u110 Z2475 110),Z3327⟩,⟨⟨(R u110 Z685 110),Z4167,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1562,(R u84 Z2686 84),Z3668⟩,⟨(R Z885 u20 20),Z1841,Z2847,Z3909⟩⟩,⟨⟨⟨Z61,Z4022,Z61,Z61⟩,(R u71 Z1171 71),(R u60 (R u44 Z2231 44) 60),(R u121 Z3138 121)⟩,⟨⟨Z436,Z4096,Z436,Z436⟩,(R u92 Z1375 92),Z2547,Z3427⟩,⟨Z728,Z1591,Z2757,Z3816⟩,⟨Z909,(R u101 Z1889 101),Z2896,Z3929⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u84 Z1213 84),(R u110 Z2358 110),Z3211⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,Z1497,Z2592,Z3528⟩,⟨Z770,(R u92 Z1639 92),Z2783,Z3860⟩,⟨(R u84 Z999 84),(R u110 (R u101 Z1939 101) 110),(R u121 Z2932 121),(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4059,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1244 57),Z2404,Z3294⟩,⟨⟨Z609,Z4145,Z609,Z609⟩,Z1541,Z2647,Z3593⟩,⟨(R u1 Z819 1),Z1751,Z2804,Z3881⟩,⟨Z1067,Z2049,(R u121 Z2979 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1132 7),(R u110 (R u106 Z2161 106) 110),Z3105⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,(R u92 Z1315 92),(R u57 Z2497 57),Z3336⟩,⟨Z699,Z1571,(R u101 Z2729 101),Z3752⟩,⟨(R u84 Z894 84),(R Z1868 u108 108),Z2858,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1177,(R u60 (R u44 Z2242 44) 60),(R u121 Z3149 121)⟩,⟨⟨Z452,Z4102,Z452,Z452⟩,(R u92 (R u84 Z1422 84) 92),Z2560,Z3449⟩,⟨(R u71 Z742 71),Z1597,Z2765,Z3825⟩,⟨Z928,(R u101 Z1896 101),Z2909,Z3935⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4045,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1220 84),(R u110 (R u106 Z2367 106) 110),(R Z3235 u64 64)⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,Z1528,Z2615,Z3551⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),Z2790,Z3864⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u37 (R u7 Z1962 7) 37),(R u121 Z2936 121),(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1251 57),Z2414,Z3304⟩,⟨⟨Z631,Z4149,Z631,Z631⟩,Z1545,(R u60 Z2652 60),Z3615⟩,⟨(R u65 Z849 65),(R u106 Z1755 106),Z2811,(R Z3895 u76 76)⟩,⟨(R Z1075 u69 69),Z2056,Z2999,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1145 7),Z2185,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z396 1),Z4088,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1339,(R u121 Z2523 121),Z3352⟩,⟨(R u7 Z713 7),Z1582,(R u101 Z2738 101),Z3762⟩,⟨(R u84 Z901 84),(R u37 Z1875 37),Z2869,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4032,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1196,(R u110 (R u101 Z2304 101) 110),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,Z1447,(R Z2566 u58 58),Z3469⟩,⟨(R u71 Z749 71),Z1606,Z2769,Z3829⟩,⟨(R Z940 u20 20),(R u101 (R Z1904 u69 69) 101),(R u57 Z2920 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z289,Z4050,Z289,Z289⟩,Z1224,(R u110 (R u106 Z2372 106) 110),Z3258⟩,⟨⟨(R Z540 u76 76),Z4128,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1532,Z2626,Z3568⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),Z2794,Z3873⟩,⟨Z1023,(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z334,Z4068,Z334,Z334⟩,(R u121 Z1271 121),Z2424,(R Z3313 u124 124)⟩,⟨⟨(R Z647 u69 69),Z4154,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1553,(R u60 Z2664 60),Z3620⟩,⟨Z864,Z1787,Z2829,Z3901⟩,⟨Z1088,(R u57 Z2076 57),(R u60 (R u57 Z3003 57) 60),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),(R Z2220 u108 108),Z3129⟩,⟨⟨(R u65 Z421 65),Z4092,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1364 u28 28),Z2537,Z3386⟩,⟨(R u7 Z720 7),Z1586,Z2748,Z3780⟩,⟨(R u84 Z905 84),(R u37 Z1882 37),(R Z2884 u64 64),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1205 u20 20),(R u101 Z2313 101),(R u110 Z3198 110)⟩,⟨⟨(R u106 Z485 106),Z4112,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1490,Z2588,Z3500⟩,⟨Z764,(R (R Z1631 u28 28) u64 64),Z2776,Z3837⟩,⟨(R u84 Z952 84),(R u110 (R u101 Z1933 101) 110),(R u57 Z2927 57),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4054,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1228,Z2382,Z3262⟩,⟨⟨(R Z567 u28 28),Z4140,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1537,Z2643,Z3575⟩,⟨(R Z806 u76 76),Z1728,Z2798,Z3877⟩,⟨Z1053,Z2011,(R u121 Z2944 121),Z3963⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4073,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1279 121),Z2434,Z3319⟩,⟨⟨(R Z673 u30 30),Z4160,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1557,Z2679,Z3651⟩,⟨Z881,Z1814,Z2837,Z3905⟩,⟨Z1106,(R u121 (R u106 Z2096 106) 121),(R u57 Z3015 57),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4005,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1126,(R u110 (R u106 Z2148 106) 110),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z369 71),Z4079,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2486 u108 108),Z3328⟩,⟨(R u110 Z687 110),Z1563,(R u84 Z2689 84),Z3670⟩,⟨(R Z887 u20 20),Z1848,Z2850,Z3910⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1172 71),(R u44 Z2232 44),(R u121 Z3142 121)⟩,⟨⟨Z440,Z4099,Z440,Z440⟩,Z1379,Z2548,Z3433⟩,⟨(R u71 Z736 71),Z1592,Z2758,Z3820⟩,⟨Z910,(R u101 Z1891 101),Z2906,Z3930⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4042,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1215 84),(R u110 (R u106 Z2361 106) 110),(R Z3232 u64 64)⟩,⟨⟨Z499,Z4119,Z499,Z499⟩,Z1498,Z2593,Z3531⟩,⟨Z772,Z1656,Z2784,Z3861⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u110 (R u101 Z1940 101) 110),(R u121 Z2933 121),(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4060,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1245 57),Z2408,Z3298⟩,⟨⟨(R Z625 u5 5),Z4146,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1542,Z2648,Z3596⟩,⟨(R u1 Z823 1),(R u106 Z1752 106),Z2805,Z3882⟩,⟨(R Z1070 u69 69),Z2053,(R u121 (R u106 Z2980 106) 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1135 7),(R (R u106 Z2167 106) u108 108),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z389 1),Z4083,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1317 92),(R u57 Z2503 57),Z3339⟩,⟨Z705,Z1572,(R u101 Z2732 101),Z3753⟩,⟨Z895,(R Z1869 u108 108),Z2859,Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R u60 (R u44 Z2243 44) 60),(R u121 Z3150 121)⟩,⟨⟨Z454,Z4103,Z454,Z454⟩,(R u92 (R u84 Z1425 84) 92),(R Z2562 u58 58),Z3452⟩,⟨(R u71 Z745 71),Z1598,Z2766,Z3826⟩,⟨Z932,(R u101 Z1898 101),Z2910,Z3936⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4046,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u84 Z1221 84),(R u110 (R u106 Z2368 106) 110),(R Z3236 u64 64)⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,Z1529,Z2616,Z3563⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),Z2791,Z3866⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u37 (R u7 Z1971 7) 37),(R u121 Z2937 121),(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4065,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1265 121),Z2415,Z3305⟩,⟨⟨Z635,Z4151,Z635,Z635⟩,Z1547,(R u60 Z2655 60),Z3616⟩,⟨(R u65 Z854 65),(R u106 Z1758 106),Z2813,(R Z3896 u76 76)⟩,⟨Z1076,Z2057,(R u60 (R u57 Z3000 57) 60),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R Z2217 u108 108),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z398 1),Z4089,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1341,(R u121 Z2525 121),Z3382⟩,⟨(R u7 Z714 7),Z1583,(R u101 Z2740 101),Z3763⟩,⟨(R u84 Z902 84),(R u37 Z1876 37),Z2872,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4033,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1197,(R u110 (R u101 Z2307 101) 110),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u106 Z473 106),Z4108,(R u106 Z473 106),(R u106 Z473 106)⟩,(R Z1469 u30 30),(R Z2567 u58 58),Z3488⟩,⟨(R u71 Z751 71),Z1614,Z2770,Z3830⟩,⟨(R u84 Z947 84),(R u37 Z1906 37),(R u57 Z2922 57),(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z290,Z4051,Z290,Z290⟩,(R u84 Z1225 84),(R u110 (R u106 Z2373 106) 110),Z3259⟩,⟨⟨(R u44 Z550 44),Z4129,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1533,Z2632,Z3570⟩,⟨Z798,(R u101 (R u65 Z1704 65) 101),Z2795,Z3874⟩,⟨Z1038,(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121),(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4069,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1274 121),Z2427,(R Z3315 u124 124)⟩,⟨⟨Z652,Z4156,Z652,Z652⟩,Z1554,Z2674,Z3632⟩,⟨Z869,Z1791,Z2830,Z3902⟩,⟨Z1089,(R u57 Z2080 57),(R u57 Z3010 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1165 71),(R Z2221 u108 108),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z422 65),Z4093,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1365 u28 28),Z2541,Z3390⟩,⟨(R u7 Z722 7),Z1588,Z2753,Z3784⟩,⟨(R u84 Z906 84),(R u37 Z1883 37),(R Z2885 u64 64),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4037,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1209 84),(R u101 Z2316 101),(R u110 Z3200 110)⟩,⟨⟨(R u106 Z486 106),Z4113,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1494,Z2589,Z3501⟩,⟨Z765,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2778,Z3854⟩,⟨Z958,(R u101 Z1934 101),(R (R u57 Z2929 57) u58 58),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4055,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,Z2385,Z3263⟩,⟨⟨Z599,Z4141,Z599,Z599⟩,Z1538,Z2644,Z3579⟩,⟨Z811,(R Z1734 u42 42),Z2799,Z3878⟩,⟨Z1054,Z2025,(R u121 Z2945 121),Z3964⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4074,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1280 121),Z2435,Z3321⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4161,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1558,(R u84 Z2680 84),Z3658⟩,⟨Z882,Z1817,Z2839,Z3906⟩,⟨Z1121,(R u121 (R u106 Z2100 106) 121),(R u121 Z3036 121),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1127,(R u110 (R u106 Z2150 106) 110),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z370 71),Z4080,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1312 u28 28) u58 58),Z2488,Z3331⟩,⟨(R u110 Z688 110),Z1566,(R u84 Z2692 84),Z3699⟩,⟨(R u84 Z891 84),(R Z1865 u108 108),Z2855,Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2233 44) 60),(R u121 Z3143 121)⟩,⟨⟨Z443,Z4100,Z443,Z443⟩,Z1393,Z2551,Z3437⟩,⟨(R u71 Z739 71),Z1594,Z2762,Z3821⟩,⟨Z915,(R u101 Z1892 101),Z2907,Z3931⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4043,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1217,(R u110 (R u106 Z2362 106) 110),(R Z3233 u64 64)⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,Z1499,Z2594,Z3545⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),Z2786,Z3862⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u101 Z1941 101),(R u121 Z2934 121),(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4061,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1248 57),Z2409,Z3299⟩,⟨⟨Z626,Z4147,Z626,Z626⟩,Z1543,(R u60 Z2649 60),Z3613⟩,⟨(R u65 Z843 65),(R u106 Z1753 106),Z2806,Z3883⟩,⟨(R Z1072 u69 69),Z2054,(R u121 Z2981 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1137 7),Z2170,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z392 1),Z4084,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1325 92),(R u121 Z2516 121),Z3341⟩,⟨(R u7 Z707 7),Z1580,(R u101 Z2734 101),Z3756⟩,⟨Z897,(R Z1870 u108 108),Z2863,Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4029,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1184,Z2276,Z3158⟩,⟨⟨Z457,Z4104,Z457,Z457⟩,(R u92 (R u84 Z1431 84) 92),(R Z2563 u58 58),Z3458⟩,⟨(R u71 Z746 71),Z1600,Z2767,Z3827⟩,⟨Z935,(R u101 Z1899 101),Z2911,Z3937⟩⟩,⟨⟨⟨Z247,Z4048,Z247,Z247⟩,Z1222,(R u110 Z2369 110),Z3251⟩,⟨⟨Z535,Z4124,Z535,Z535⟩,Z1530,Z2618,Z3564⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),Z2792,Z3867⟩,⟨(R u92 (R u84 Z1016 84) 92),(R u37 (R u7 Z1973 7) 37),(R u121 Z2938 121),(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4066,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1268 121),Z2418,Z3306⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,Z1551,(R u60 Z2658 60),Z3617⟩,⟨(R u65 Z856 65),Z1765,Z2815,Z3897⟩,⟨Z1077,Z2059,(R u60 (R u57 Z3001 57) 60),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1148 7),(R Z2218 u108 108),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1362 u28 28),(R u121 Z2529 121),Z3384⟩,⟨(R u7 Z716 7),Z1584,(R u101 Z2742 101),Z3776⟩,⟨(R u84 Z903 84),(R u37 Z1879 37),(R Z2880 u64 64),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,(R u110 (R u101 Z2310 101) 110),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u106 Z476 106),Z4109,(R u106 Z476 106),(R u106 Z476 106)⟩,(R Z1470 u30 30),Z2573,Z3491⟩,⟨Z758,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2771,Z3833⟩,⟨(R u84 Z948 84),(R u37 Z1911 37),(R u57 Z2923 57),(R Z3942 u76 76)⟩⟩,⟨⟨⟨Z293,Z4052,Z293,Z293⟩,(R u84 Z1226 84),(R u110 (R u106 Z2374 106) 110),Z3260⟩,⟨⟨(R u44 Z553 44),Z4130,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1534,Z2641,Z3572⟩,⟨Z800,Z1712,Z2796,Z3875⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121),Z3961⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4071,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1276 121),Z2430,(R Z3316 u124 124)⟩,⟨⟨Z653,Z4157,Z653,Z653⟩,Z1555,Z2676,Z3644⟩,⟨Z871,Z1799,Z2833,Z3903⟩,⟨(R Z1098 u30 30),(R Z2086 u42 42),(R u57 Z3012 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1167 71),Z2222,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4094,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1366 u28 28),Z2542,Z3412⟩,⟨(R u7 Z723 7),Z1589,Z2754,Z3787⟩,⟨Z907,(R u37 Z1885 37),Z2886,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1210,(R u101 Z2317 101),(R u110 Z3204 110)⟩,⟨⟨(R Z487 u76 76),Z4116,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1495,Z2590,Z3506⟩,⟨Z768,(R u92 Z1633 92),Z2780,Z3858⟩,⟨(R u84 Z997 84),(R u110 (R u101 Z1936 101) 110),(R u121 Z2930 121),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4057,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1239 57),Z2388,Z3292⟩,⟨⟨Z602,Z4142,Z602,Z602⟩,Z1539,Z2645,Z3589⟩,⟨(R u1 Z814 1),(R u106 Z1749 106),Z2801,Z3879⟩,⟨Z1056,Z2028,(R u121 Z2977 121),Z3965⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4075,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1288,(R (R Z2459 u46 46) u64 64),Z3322⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4163,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1559,(R u84 Z2683 84),Z3663⟩,⟨Z883,Z1818,Z2841,Z3907⟩,⟨Z1123,(R u121 Z2102 121),(R u121 Z3037 121),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,(R u106 Z2152 106),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z386,Z4081,Z386,Z386⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3333⟩,⟨(R u110 Z697 110),Z1568,(R u37 Z2716 37),Z3706⟩,⟨(R u84 Z892 84),(R Z1866 u108 108),Z2856,Z3914⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4026,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1175 71),(R u60 (R u44 Z2240 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z446,Z4101,Z446,Z446⟩,(R u92 Z1421 92),Z2554,Z3439⟩,⟨(R u71 Z740 71),Z1595,Z2764,Z3823⟩,⟨Z917,(R u101 Z1895 101),Z2908,Z3932⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4044,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1219 84),(R u110 (R u106 Z2366 106) 110),(R Z3234 u64 64)⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,Z1527,Z2601,Z3547⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),Z2788,Z3863⟩,⟨(R u92 (R u84 Z1005 84) 92),Z1958,(R u121 Z2935 121),(R Z3952 u76 76)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4063,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1250 57),Z2411,Z3300⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,Z1544,Z2650,Z3614⟩,⟨(R u65 Z847 65),Z1754,Z2808,Z3886⟩,⟨(R Z1073 u69 69),Z2055,(R u121 (R u106 Z2982 106) 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),(R u44 Z2177 44),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z395 1),Z4087,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u92 Z1326 92),(R u121 Z2519 121),Z3351⟩,⟨(R u7 Z710 7),Z1581,(R u101 Z2736 101),Z3757⟩,⟨Z899,(R u37 Z1873 37),Z2866,Z3918⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1191,(R u37 Z2287 37),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z462 u42 42),Z4106,(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R u92 (R Z1443 u76 76) 92) u124 124),(R Z2565 u58 58),Z3467⟩,⟨(R u71 Z748 71),Z1604,Z2768,Z3828⟩,⟨(R Z938 u20 20),(R u101 Z1901 101),(R u57 Z2919 57),Z3938⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,Z1223,(R u110 Z2370 110),Z3257⟩,⟨⟨Z538,Z4125,Z538,Z538⟩,Z1531,Z2619,Z3566⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),Z2793,Z3868⟩,⟨(R u84 Z1019 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121),(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4067,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1270 121),Z2420,Z3310⟩,⟨⟨Z644,Z4153,Z644,Z644⟩,Z1552,(R u60 Z2661 60),Z3619⟩,⟨Z859,Z1773,Z2824,Z3898⟩,⟨Z1080,Z2061,(R u60 (R u57 Z3002 57) 60),Z3975⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R u7 Z1149 7),(R Z2219 u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1363 u28 28),(R u121 Z2532 121),Z3385⟩,⟨(R u7 Z719 7),Z1585,(R u101 Z2745 101),Z3778⟩,⟨(R u84 Z904 84),(R u37 Z1880 37),(R Z2881 u64 64),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4035,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1203 u20 20),(R u110 (R u101 Z2311 101) 110),(R u110 Z3192 110)⟩,⟨⟨(R u106 Z484 106),Z4110,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1479,Z2586,Z3495⟩,⟨Z761,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2773,Z3835⟩,⟨(R u84 Z950 84),(R u101 Z1932 101),(R u57 Z2925 57),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4053,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1227 84),(R u110 Z2379 110),Z3261⟩,⟨⟨(R u44 Z559 44),Z4131,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1535,Z2642,Z3574⟩,⟨Z804,Z1724,Z2797,Z3876⟩,⟨Z1051,(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121),Z3962⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4072,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1277 121),Z2432,Z3317⟩,⟨⟨Z663,Z4158,Z663,Z663⟩,Z1556,(R u84 Z2677 84),Z3645⟩,⟨Z873,Z1813,Z2834,Z3904⟩,⟨(R Z1102 u30 30),(R u121 (R u106 Z2093 106) 121),(R u57 Z3014 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2229 44) 60),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z427 65),Z4095,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u92 Z1374 92),Z2545,Z3424⟩,⟨(R u7 Z725 7),Z1590,Z2755,Z3813⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),Z2889,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4039,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1212,(R u110 (R u106 Z2356 106) 110),Z3206⟩,⟨⟨Z493,Z4117,Z493,Z493⟩,Z1496,Z2591,Z3524⟩,⟨Z769,(R u92 Z1637 92),Z2781,Z3859⟩,⟨(R u92 (R u84 Z998 84) 92),(R u101 Z1938 101),(R u121 Z2931 121),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4058,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1242 57),Z2392,Z3293⟩,⟨⟨Z605,Z4143,Z605,Z605⟩,Z1540,Z2646,Z3591⟩,⟨(R u1 Z817 1),Z1750,Z2803,Z3880⟩,⟨Z1058,Z2031,(R u121 (R u106 Z2978 106) 121),Z3966⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4077,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1296,(R u110 Z2463 110),Z3325⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4164,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1560,Z2685,Z3665⟩,⟨Z884,(R u44 Z1829 44),Z2843,Z3908⟩,⟨Z1124,(R u121 Z2106 121),(R u121 Z3038 121),Z4003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458822 ok2458822)
