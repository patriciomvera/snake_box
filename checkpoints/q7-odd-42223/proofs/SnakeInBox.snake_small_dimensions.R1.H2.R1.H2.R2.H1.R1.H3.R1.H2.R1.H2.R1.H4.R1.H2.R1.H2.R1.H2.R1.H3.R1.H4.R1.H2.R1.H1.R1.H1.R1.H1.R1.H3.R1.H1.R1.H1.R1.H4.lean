import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2481076 : Store4 := (node (node (node (node (node (lf 155653) (lf 8412526037914533249156) (lf 7315628109) (lf 1007735)) (node (lf 14026940553) (lf 130304812884133) (lf 15101272279) (lf 17249067201)) (node (lf 972865490711134344) (lf 32988905898004) (lf 1144036915530088606) (lf 3277139)) (node (lf 53330676293657) (lf 17114292407) (lf 7047274537) (lf 116560715481146))) (node (node (lf 13221568645) (lf 127005875364007) (lf 15101206673) (lf 2023651)) (node (lf 46731190509587) (lf 1450159) (lf 14967070931) (lf 3227913)) (node (lf 981871590655615122) (lf 1531963) (lf 9445746397716005191840) (lf 3260783)) (node (lf 123705863905425) (lf 17248559293) (lf 7449960491) (lf 1835104))) (node (node (lf 11342585993) (lf 128104447402149) (lf 51132995625029) (lf 8523800631)) (node (lf 30238247673875) (lf 11215908654132681342992) (lf 123709890928845) (lf 3195163)) (node (lf 990895282853224588) (lf 33539064504349) (lf 15772442787) (lf 98966515908636)) (node (lf 24741763391523) (lf 1026937276964839556) (lf 15906726061) (lf 24741763391523))) (node (node (lf 148437157003280) (lf 129204361732267) (lf 1098999269854716100) (lf 17114816731)) (node (lf 118209782145171) (lf 12953460881) (lf 69825364451415) (lf 3178821)) (node (lf 1302679) (lf 106115557138589) (lf 1892455) (lf 1409068)) (node (lf 99517145063587) (lf 1044949476048404616) (lf 17114718439) (lf 99517145063587)))) (node (node (node (lf 1204357) (lf 30239724216359) (lf 15906480325) (lf 1007715)) (node (lf 1204243) (lf 8707709976289488486564) (lf 123709622493337) (lf 3162371)) (node (lf 118757994471560) (lf 16376045732) (lf 436900847076114464) (lf 3277149)) (node (lf 106113677910173) (lf 17114259615) (lf 128108608659625) (lf 139650460008506))) (node (node (lf 1122313) (lf 1384489) (lf 5839167571) (lf 1859795)) (node (lf 46731190542357) (lf 1433767) (lf 1810525) (lf 3244303)) (node (lf 33537319477269) (lf 549472143847866410) (lf 1859683) (lf 3252619)) (node (lf 8265006124671624741008) (lf 1613893) (lf 15906726115) (lf 2080894))) (node (node (lf 24740957888517) (lf 1044928033423917192) (lf 50583239802900) (lf 17114783959)) (node (lf 47832447000599) (lf 106114751783081) (lf 1008927827197329612) (lf 3178785)) (node (lf 6375612447) (lf 35738221912093) (lf 486445941139456036) (lf 117658213859356)) (node (lf 55528357404707) (lf 15503909063) (lf 15906480301) (lf 55528357404707))) (node (node (lf 11678236816) (lf 129205167022243) (lf 531476438915366934) (lf 2089087)) (node (lf 1253401) (lf 3557187603) (lf 12913288357382577635358) (lf 3260743)) (node (lf 18144022470681) (lf 851282596235411612) (lf 4353927054535982596134) (lf 116560312827956)) (node (lf 125906229436579) (lf 876621) (lf 1144045712696983726) (lf 125906229436579)))) (node (node (node (lf 1089541) (lf 56628540203047) (lf 8707854109071898083468) (lf 811059)) (node (lf 3422740499) (lf 1433647) (lf 6376104027) (lf 3252619)) (node (lf 10404368998033204142098) (lf 64874877435942) (lf 123710025212113) (lf 3277151)) (node (lf 123708011454623) (lf 1144016572148727966) (lf 1908965) (lf 1572928))) (node (node (lf 1188972292932182020) (lf 57727649128487) (lf 12470404365078758055954) (lf 16443416757)) (node (lf 29139004465157) (lf 26941189365801) (lf 53332555767885) (lf 3178773)) (node (lf 3394471143134332092428) (lf 549471593488007194) (lf 7181492323) (lf 100065759117336)) (node (lf 2886000675) (lf 1459221259950268420) (lf 16846282987) (lf 2886000675))) (node (node (lf 112710479126669) (lf 32438747504683) (lf 121510599237843) (lf 16577650871)) (node (lf 10256777031044749778962) (lf 97318390276241) (lf 1008927826794610844) (lf 3309867)) (node (lf 423355959239458838) (lf 11658630518499183001628) (lf 130307497681061) (lf 100066832859176)) (node (lf 55528357437477) (lf 13356277897) (lf 61030076833839) (lf 55528357437477))) (node (node (lf 5435957257) (lf 1053944579064422562) (lf 8191327264458147414166) (lf 69827176611934)) (node (lf 18143619751945) (lf 3959840803) (lf 140202833862871) (lf 3244363)) (node (lf 53330676293663) (lf 17114341563) (lf 9076870068535266394278) (lf 139650057355316)) (node (lf 99517145063557) (lf 1925325) (lf 16040960177) (lf 99517145063557)))) (node (node (node (lf 2483200005) (lf 127005338443943) (lf 1712333) (lf 2056437)) (node (lf 15944596496403) (lf 7449468971) (lf 14967087323) (lf 3326211)) (node (lf 102814874558611) (lf 12282290327) (lf 141302345474209) (lf 3309933)) (node (lf 106113677893777) (lf 4362567712) (lf 1925227) (lf 1736788))) (node (node (lf 10268778629) (lf 468396903785332744) (lf 14698602707) (lf 974935)) (node (lf 83417800140907063963435012) (lf 26941055115281) (lf 12839366271999406604316) (lf 3211543)) (node (lf 846764701413228684) (lf 35738222026805) (lf 15772459235) (lf 125354526933016)) (node (lf 11476967587) (lf 14295801989) (lf 59930565189677) (lf 11476967587))) (node (node (lf 918828892453707908) (lf 58827831861283) (lf 990910679573217476) (lf 8523833403)) (node (lf 100615985504407) (lf 11879686289) (lf 53332690034719) (lf 3244349)) (node (lf 14966595743) (lf 103916399665325) (lf 8707908163813707907236) (lf 1376296)) (node (lf 29140078338053) (lf 14564335753) (lf 1648386740300103726) (lf 29140078338053))) (node (node (lf 10805715085) (lf 33538393350181) (lf 9076798001593970114710) (lf 17114783983)) (node (lf 17593863929864) (lf 33538661720085) (lf 122610245099679) (lf 3178833)) (node (lf 35736342732817) (lf 17114341551) (lf 9076870067985174806694) (lf 117659958689846)) (node (lf 125906229502117) (lf 6241787981) (lf 1071986469257216176) (lf 125906229502117))))) (node (node (node (node (lf 286725) (lf 1368103) (lf 14027432133) (lf 974947)) (node (lf 11879587985) (lf 130303739076749) (lf 123709622509721) (lf 141304358772929)) (node (lf 118757994471574) (lf 12617949348) (lf 1843297) (lf 3342675)) (node (lf 53330676293649) (lf 17114292399) (lf 7047258153) (lf 117660227125306))) (node (node (lf 11074117765) (lf 819750800968704162) (lf 1712273) (lf 2023635)) (node (lf 46732801122323) (lf 11745452199) (lf 16846151899) (lf 3326217)) (node (lf 981886983952621714) (lf 67624059232299) (lf 9445746397716005126304) (lf 3285391)) (node (lf 123708011454617) (lf 17248559281) (lf 7181459499) (lf 1867876))) (node (node (lf 11342651529) (lf 792726454291169416) (lf 46734814781461) (lf 7986798647)) (node (lf 47830433718291) (lf 97318524526761) (lf 123709890928797) (lf 3244315)) (node (lf 1302559) (lf 33539064438813) (lf 1876069) (lf 102265050841116)) (node (lf 29139809902627) (lf 1630279) (lf 130307900350637) (lf 29139809902627))) (node (node (lf 1302673) (lf 102815948431523) (lf 1761367) (lf 17114816699)) (node (lf 118209782210711) (lf 3691421747) (lf 69825364418591) (lf 3227973)) (node (lf 14966579351) (lf 106115557073053) (lf 61029808365639) (lf 139649520484396)) (node (lf 125905424130211) (lf 1044953874094915720) (lf 16040911023) (lf 125905424130211)))) (node (node (node (lf 1335429) (lf 56628003282983) (lf 15906611405) (lf 1007699)) (node (lf 1543675923) (lf 8707709976289488486540) (lf 14564368537) (lf 3187075)) (node (lf 1269787) (lf 134153036538020) (lf 53332622934048) (lf 3162463)) (node (lf 123705863954589) (lf 864793395251757214) (lf 1908967) (lf 116561118134336))) (node (node (lf 22541666164741) (lf 26940786663461) (lf 6107603027) (lf 1126035163149254866)) (node (lf 29138736029701) (lf 16040452263) (lf 53332555817045) (lf 3260687)) (node (lf 51129505521685) (lf 549472143847866394) (lf 6913040483) (lf 3187075)) (node (lf 1335331) (lf 55531042086981) (lf 16846266603) (lf 1335331))) (node (node (lf 86321394720901) (lf 1044931881915957384) (lf 46734747664404) (lf 17114783927)) (node (lf 47832446984211) (lf 11879702697) (lf 1008927827197329564) (lf 3277089)) (node (lf 2080595991) (lf 33538661785629) (lf 468429893160960036) (lf 1277980)) (node (lf 55528894275619) (lf 15436792007) (lf 1067481769849749676) (lf 55528894275619))) (node (node (lf 1187857) (lf 837765199746654370) (lf 531472590289027094) (lf 69827243663455)) (node (lf 18143619768341) (lf 3959873587) (lf 123710025195735) (lf 3342663)) (node (lf 35736342749213) (lf 12953542839) (lf 4353900032388126785574) (lf 117659824472116)) (node (lf 99517413531813) (lf 876635) (lf 16040960233) (lf 99517413531813)))) (node (node (node (lf 1409359877) (lf 100616656707747) (lf 1712209) (lf 679987)) (node (lf 3025491222364862709779) (lf 3288719403) (lf 6241869851) (lf 3260675)) (node (lf 10404369013426501156891) (lf 64874877435926) (lf 123710025179345) (lf 3318163)) (node (lf 88521223381137) (lf 1581121) (lf 15638241449) (lf 117661971955796))) (node (node (lf 84122371432581) (lf 26940786647049) (lf 14430150867) (lf 2023543)) (node (lf 46731190509573) (lf 35737416622125) (lf 53332555767837) (lf 3195157)) (node (lf 88521223397517) (lf 12550758555) (lf 6913024035) (lf 102264782405656)) (node (lf 6644129827) (lf 14295867589) (lf 16040943787) (lf 6644129827))) (node (node (lf 95118293049477) (lf 58827026571307) (lf 119311307530437) (lf 2056315)) (node (lf 10256777044239291965458) (lf 11879686313) (lf 1826911) (lf 3178801)) (node (lf 10805829787) (lf 106115557187765) (lf 134705812644005) (lf 116559507521576)) (node (lf 29139809902597) (lf 15638143175) (lf 69826438324271) (lf 29139809902597))) (node (node (lf 3288604689) (lf 1417261) (lf 9076798002144061571222) (lf 69827176546398)) (node (lf 17593863946260) (lf 3959840787) (lf 123710025162911) (lf 3260747)) (node (lf 18143888220177) (lf 12953510063) (lf 8781695141208057757862) (lf 102266795671606)) (node (lf 125906229469349) (lf 1925339) (lf 17248936145) (lf 125906229469349)))) (node (node (node (lf 4630683653) (lf 127005875314855) (lf 15101206733) (lf 2007267)) (node (lf 29138736029715) (lf 7449468967) (lf 14832853203) (lf 3350935)) (node (lf 120407060603027) (lf 16577388711) (lf 141302345441441) (lf 3342701)) (node (lf 123705863938193) (lf 4362469408) (lf 7449976939) (lf 139652204838996))) (node (node (lf 11342520453) (lf 468400752277372936) (lf 14430134419) (lf 974903)) (node (lf 83418980732527781374738436) (lf 35737416605713) (lf 123709890978005) (lf 3227927)) (node (lf 990895282853224602) (lf 35738222026797) (lf 15369789603) (lf 1245208)) (node (lf 11476983971) (lf 15369543813) (lf 59930162339885) (lf 11476983971))) (node (node (lf 253969) (lf 10994736874783114616866) (lf 1098999269854716114) (lf 8255266875)) (node (lf 118208171548823) (lf 106114751733905) (lf 69825498701911) (lf 3277117)) (node (lf 10671579287) (lf 103916399665309) (lf 9003056068993060733092) (lf 139649252048936)) (node (lf 55528894341157) (lf 15638143113) (lf 16040943847) (lf 55528894341157))) (node (node (lf 11879456909) (lf 59927477755949) (lf 123709622509781) (lf 17114718431)) (node (lf 119307817394327) (lf 32988906012708) (lf 140202699579551) (lf 3211601)) (node (lf 53330676293661) (lf 17114341535) (lf 1908841) (lf 126456051843126)) (node (lf 125905692565637) (lf 7315529805) (lf 1153052362329948336) (lf 125905692565637))))) (node (node (node (node (lf 286739) (lf 30239321546787) (lf 14832771277) (lf 974931)) (node (lf 14027071633) (lf 130304812884109) (lf 14564384921) (lf 17248821441)) (node (lf 118757524684936) (lf 134153036538020) (lf 53332690051105) (lf 3178845)) (node (lf 87046200935750735069642768) (lf 17114292383) (lf 15638257893) (lf 123157785346106))) (node (node (lf 13221798021) (lf 1035923583082487970) (lf 15101206673) (lf 2056419)) (node (lf 15944596496389) (lf 1433771) (lf 14967070875) (lf 3162383)) (node (lf 1286173) (lf 67624059232283) (lf 9445746397715736690848) (lf 3309935)) (node (lf 123708011454609) (lf 17248559265) (lf 4501501009324950700074) (lf 1884262))) (node (node (lf 756688309946753156) (lf 1044931881915957412) (lf 51132995510293) (lf 7986667575)) (node (lf 30238650343447) (lf 106114751783085) (lf 123709890863261) (lf 3277083)) (node (lf 2214846491) (lf 35738221977645) (lf 55531981545509) (lf 105563585773596)) (node (lf 55528088969251) (lf 21878194247) (lf 15906676941) (lf 55528088969251))) (node (node (lf 1433745) (lf 129205167038635) (lf 52232641372183) (lf 16846250171)) (node (lf 819742003801809042) (lf 3959857203) (lf 12913153249393756520478) (lf 3211591)) (node (lf 1826975) (lf 103915996946589) (lf 61029808136231) (lf 100067638165556)) (node (lf 99517413499043) (lf 1044953874766020744) (lf 17114718383) (lf 99517413499043)))) (node (node (node (lf 1335443) (lf 56628540153895) (lf 14832738445) (lf 1007667)) (node (lf 1812111379) (lf 8707709974640019669132) (lf 15101272217) (lf 3195139)) (node (lf 32437539397651) (lf 1499191) (lf 53332622835744) (lf 3211615)) (node (lf 106113677910169) (lf 1144019870952046750) (lf 15638257833) (lf 117660629778496))) (node (node (lf 22541666230281) (lf 22542605918217) (lf 5704933395) (lf 16443547861)) (node (lf 46730922074117) (lf 1958063) (lf 53332555816989) (lf 3293455)) (node (lf 51131384602653) (lf 549472143847800858) (lf 7181475939) (lf 3219847)) (node (lf 2617548835) (lf 55531042021381) (lf 15906726059) (lf 2617548835))) (node (node (lf 95117487743109) (lf 1044931881915941000) (lf 414377900465750036) (lf 16577781975)) (node (lf 47832447049751) (lf 12953460911) (lf 1008927827197264028) (lf 3326241)) (node (lf 6375596059) (lf 11658630518499585654812) (lf 486444291670442020) (lf 139648446742556)) (node (lf 29140078370853) (lf 14027382981) (lf 1957999) (lf 29140078370853))) (node (node (lf 2214731785) (lf 1053937981860438178) (lf 531476438915268630) (lf 572024230805094494)) (node (lf 13745439023113) (lf 3691405347) (lf 140202833862875) (lf 3162443)) (node (lf 35736342749209) (lf 12953542831) (lf 131407143297191) (lf 125356405981236)) (node (lf 95119098552453) (lf 181426532859980) (lf 17248936173) (lf 95119098552453)))) (node (node (node (lf 2483101701) (lf 127004935774371) (lf 53331750395921) (lf 549504032302579762)) (node (lf 10403111059) (lf 3288719399) (lf 6376087579) (lf 3285391)) (node (lf 87421711769747) (lf 531454995955236886) (lf 141302345474257) (lf 3342687)) (node (lf 106113677893785) (lf 35738154827808) (lf 15638241449) (lf 125358553464916))) (node (node (lf 92918464454789) (lf 216195324652584968) (lf 14698586323) (lf 1040503)) (node (lf 46732801187861) (lf 35737416622121) (lf 53332555702301) (lf 3227925)) (node (lf 121506572230797) (lf 1126003273486385306) (lf 7181459491) (lf 116558433779736)) (node (lf 3615787041520735256611) (lf 15369609413) (lf 9224444023324234498218) (lf 3615787041520735256611))) (node (node (lf 112711552966797) (lf 32438613270563) (lf 121510330785989) (lf 8523833451)) (node (lf 100615582834835) (lf 106114751766673) (lf 53332690034775) (lf 3260721)) (node (lf 10805829783) (lf 106115557187757) (lf 9003074085041039229124) (lf 117659019165736)) (node (lf 55528894308389) (lf 14027366537) (lf 69826438291503) (lf 55528894308389))) (node (node (lf 5436088337) (lf 33538393350187) (lf 9076770979996205891734) (lf 69826908110942)) (node (lf 13745371906056) (lf 1482805) (lf 140202833862815) (lf 3293515)) (node (lf 35736342732825) (lf 12953510047) (lf 9076843046387410583718) (lf 105565330604086)) (node (lf 125905424130181) (lf 15705260236) (lf 1153052362330144976) (lf 125905424130181)))) (node (node (node (lf 4630814725) (lf 127005338427555) (lf 14027432081) (lf 2007251)) (node (lf 46730922074131) (lf 495422350444281894) (lf 16846135515) (lf 3178761)) (node (lf 120409073885339) (lf 16577388695) (lf 9445746397716005191888) (lf 3211631)) (node (lf 123708011454621) (lf 35738154827808) (lf 7315742763) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 468400752277356552) (lf 14698569875) (lf 8523800679)) (node (lf 1237015) (lf 35737416572945) (lf 123709890977949) (lf 3277079)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 15772475619) (lf 92369446043676)) (node (lf 1017906985415508131) (lf 125908377247941) (lf 1639370194860736556) (lf 1017906985415508131))) (node (node (lf 385041) (lf 96218878664867) (lf 1098997070630109380) (lf 8255135803)) (node (lf 118209782161559) (lf 12953460905) (lf 53332690001951) (lf 3326269)) (node (lf 1302683) (lf 103916399599773) (lf 9003074083391570215076) (lf 98967589650476)) (node (lf 55528894275589) (lf 1044953874766020804) (lf 17114718443) (lf 55528894275589))) (node (node (lf 14026940557) (lf 95119232770189) (lf 14564384981) (lf 9445881521099734106334)) (node (lf 119307280507017) (lf 32988906012692) (lf 1144037465621479582) (lf 3244369)) (node (lf 35736342700049) (lf 12550856879) (lf 7047274597) (lf 1490998)) (node (lf 125906229436549) (lf 6241755205) (lf 1153052362061512880) (lf 125906229436549))))) (node (node (node (node (lf 141839281831940) (lf 56627600613411) (lf 14832738501) (lf 974899)) (node (lf 7674638256168252833928) (lf 6936768500368374268044) (lf 15101272277) (lf 141304291655872)) (node (lf 972865490711134344) (lf 16376103093) (lf 53332622934096) (lf 3244381)) (node (lf 88521357631641) (lf 17114259631) (lf 15638257893) (lf 1523770))) (node (node (lf 882795696314450053) (lf 1035927981531652258) (lf 1728595) (lf 2056403)) (node (lf 29139004497941) (lf 16040452267) (lf 9224371956933029675162) (lf 3211535)) (node (lf 51131384569883) (lf 270248416591036442) (lf 9445746396616225063072) (lf 3342703)) (node (lf 7084274890716363292816) (lf 1153027620096835744) (lf 16040960235) (lf 139653412798566))) (node (node (lf 24740957921293) (lf 8560081976655523119240) (lf 50583239802948) (lf 17114783975)) (node (lf 47830836387863) (lf 11879702701) (lf 121510330736797) (lf 3326235)) (node (lf 2214846487) (lf 35738221977629) (lf 486445941139456068) (lf 116558702215196)) (node (lf 29140078338083) (lf 21878325319) (lf 15906676909) (lf 29140078338083))) (node (node (lf 1433759) (lf 102816082649251) (lf 531476438915366982) (lf 16846119099)) (node (lf 963870386419851410) (lf 3557187619) (lf 12913288357932669026334) (lf 3227975)) (node (lf 1318945) (lf 864795044787617948) (lf 4353927054535982596166) (lf 102266661453876)) (node (lf 125905692565667) (lf 1044953874766004360) (lf 140203773485287) (lf 125905692565667)))) (node (node (node (lf 10872832132) (lf 56628540137507) (lf 15906480269) (lf 811091)) (node (lf 1812127763) (lf 8707709976289488437388) (lf 1794139) (lf 3227907)) (node (lf 50031738724379) (lf 30239925518358) (lf 53332488618016) (lf 3244383)) (node (lf 123705863954585) (lf 1144019870683611294) (lf 15638257833) (lf 125357211287616))) (node (node (lf 1188963496839159812) (lf 26940786663433) (lf 6107619411) (lf 16443547829)) (node (lf 46732801155093) (lf 1450033) (lf 51133398294557) (lf 3326223)) (node (lf 3394471143134332141588) (lf 4501275802401721630746) (lf 6778806307) (lf 92369177608216)) (node (lf 2885984291) (lf 1459212463857246212) (lf 16040943843) (lf 2885984291))) (node (node (lf 95118293082253) (lf 1400875) (lf 50583239688212) (lf 16577781943)) (node (lf 10256632915856673923090) (lf 106114751766697) (lf 995415378645057692) (lf 3244331)) (node (lf 6375596055) (lf 11658617006051033448476) (lf 486445941139210276) (lf 98967321215016)) (node (lf 24741763391493) (lf 14564253893) (lf 69826438324327) (lf 24741763391493))) (node (node (lf 3288473609) (lf 1053944579064430763) (lf 9076798002144061571270) (lf 69827176611950)) (node (lf 18143619768329) (lf 3691405331) (lf 123710025195679) (lf 3195211)) (node (lf 53328528793625) (lf 12953542815) (lf 9076870068535266394310) (lf 1474612)) (node (lf 125905692598437) (lf 1794253) (lf 16040960209) (lf 125905692598437)))) (node (node (node (lf 4630585349) (lf 100617059377319) (lf 184723389906960) (lf 2023669)) (node (lf 115459056910483) (lf 7449485359) (lf 4501428942933745877018) (lf 3293443)) (node (lf 102815008792731) (lf 64874877337622) (lf 123709890896033) (lf 3178861)) (node (lf 123705863938201) (lf 4362567728) (lf 1908905) (lf 126458065109076))) (node (node (lf 92919001325701) (lf 468400752277372964) (lf 14295916691) (lf 974951)) (node (lf 46732801122309) (lf 35737416605737) (lf 51132995575837) (lf 3277077)) (node (lf 121508719730843) (lf 1548349) (lf 15504023779) (lf 117657945423896)) (node (lf 11208532131) (lf 15369674949) (lf 1941613) (lf 11208532131))) (node (node (lf 918828891648401540) (lf 58827831877675) (lf 9003002018649834406084) (lf 8523833435)) (node (lf 118207768879251) (lf 12953460909) (lf 69825498701915) (lf 3178813)) (node (lf 1319071) (lf 106115557187741) (lf 9003074085041039229092) (lf 125355600674856)) (node (lf 55528088969221) (lf 14564237449) (lf 1648378493627318318) (lf 55528088969221))) (node (node (lf 5436219409) (lf 59927477723179) (lf 9076798002144061472918) (lf 17114816735)) (node (lf 17593863946248) (lf 33538661834789) (lf 140202699612375) (lf 3342667)) (node (lf 53328528777241) (lf 17114341559) (lf 9076870068535266164902) (lf 116560447045686)) (node (lf 99517413499013) (lf 5436448837) (lf 1153052362330144944) (lf 99517413499013)))) (node (node (node (lf 11074084997) (lf 127005875298467) (lf 1843409) (lf 2056439)) (node (lf 29139004465171) (lf 11879702695) (lf 14832853147) (lf 3211529)) (node (lf 120409073868947) (lf 135252212498582) (lf 8302034753247350751392) (lf 3244399)) (node (lf 106113677861009) (lf 12953559217) (lf 7449960547) (lf 1753174))) (node (node (lf 10268844169) (lf 92919941079177) (lf 1744981) (lf 8523800663)) (node (lf 17044108140563) (lf 11215841098488869093392) (lf 121510733455517) (lf 3326231)) (node (lf 990895282651873420) (lf 33539064504365) (lf 15504007331) (lf 94568469331996)) (node (lf 1351717) (lf 125908377182341) (lf 15906726117) (lf 1351717))) (node (node (lf 385055) (lf 102816082665643) (lf 1098999269653364932) (lf 17114816747)) (node (lf 100615985488019) (lf 11879653521) (lf 69825498701855) (lf 3350935)) (node (lf 14966579355) (lf 106115557138605) (lf 9003074085041038983332) (lf 102266124582956)) (node (lf 95119098552483) (lf 972891882010476680) (lf 16040943791) (lf 95119098552483))) (node (node (lf 10805715081) (lf 103915728511141) (lf 119311441764505) (lf 17249067233)) (node (lf 87971199107208) (lf 29140413874196) (lf 1144037465621446814) (lf 3342673)) (node (lf 53328528744465) (lf 12550856863) (lf 57731273498665) (lf 139650191573046)) (node (lf 8412490009117514285188) (lf 7315497029) (lf 1153051262549885104) (lf 8412490009117514285188))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc4a3d5c3b708ad 0x33426e84690c26 0x1eb6308831089bb 0x92a3d7c20d0ad2) (w 0x3a3d8c58d0436 0x1ed60f087b383e2 0x1ede0cd818b00d1 0xafc352872b0da5)) (q (w 0x1a6c34c47b980c2 0xb7c2fe4699800e 0xabc1cb47bb884a 0x1a3c39486f08f7b) (w 0xeac3dfc00707da 0x1f0e05e83128f83 0xbea3e2c2e305f9 0x1a4434747c785ca))) (q (q (w 0x1a9a348c0070d1f 0x1c030868d0e5a 0x2400681fe8f93 0x1f360e885488f97) (w 0x10f431547cf8a56 0x1f4e0bd83988fa3 0xe623eac4250a45 0x6e413847d78302)) (q (w 0xbf23ecc28f0516 0x75417d47db85ca 0xb7c01e824a8fbb 0x1ebe32187ae8fbf) (w 0x1f862e381f90aad 0x89a3f1c20d0621 0x76c17d47e58376 0x1fa602780868fcf)))) (q (q (q (w 0x1aba3f5c1cd05f5 0x1bac357c0610d36 0x1fbe027828e8fdb 0xc4352872b0d39) (w 0xa407b47f180c2 0x1fd60d080688fe7 0xfd23fbc43708b5 0x1f42ff47f9897a)) (q (w 0x1f62e382d9051e 0x19b23fdc43308e5 0x5d41ce47fd89a6 0x200626d850a8fff) (w 0x200e0ad809501c9 0x2016259817b0a15 0x114e31484530ab5 0x1bba403c3a908b9))) (q (q (w 0x1841f686a70e5a 0x202e16e85fc9013 0x412406c6310f31 0x10dc04b480f8916) (w 0x14ac2be854a9023 0x205620f83e49027 0x91a40bc4b3089d 0x90a40cc1ef0b2a)) (q (w 0x1b0240dc2cf03d6 0x192423946c18e5a 0x207e214844a903b 0xf02410c62908b9) (w 0x208e1f283e30806 0x1e1a412c43508b5 0xb2403448278686 0x20a60ab80688593))))) (q (q (q (q (w 0xdbc03442a18542 0x20b617183109057 0xb8c17f482f8c76 0x20ce109831e9063) (w 0x20d631683b70ab5 0x20de1e4864d08e9 0x1af4374c7230dd1 0x20ee10d82489073)) (q (w 0x20f60f582d30499 0x155241fc1e50615 0x78c12448418a6e 0x211615280689087) (w 0x211e16981ef0499 0x92a424c3450ec1 0x6dc126484b8596 0xdec034484d8496))) (q (q (w 0xce43af484f86f2 0x55c422475f868a 0x19c2428c335108b 0xdb4415485389b6) (w 0x1a6e34d86f69057 0x40242ac6630f51 0x98c19a4857832e 0xe0c1c2806890b3)) (q (w 0x168e2d1833090b7 0x155a42ec6ef07d9 0x464408485f8a76 0x218e1e4847890c3) (w 0x92a432c3b70aa9 0xdfc03448678552 0x123442b486986fa 0x21ae320831290af)))) (q (q (q (w 0x21b62f282cb0bf9 0x21be303860d0ce1 0x19ca438c6590651 0x112a339c6750c02) (w 0x11a233ac2fd0c26 0x129427e48738852 0x167c2a3487582be 0x1b41cd48778b36)) (q (w 0x18a42ba487980de 0x1a3243dc3c9106e 0x14ac2a4487d8e5a 0xb9419c82fa90ff) (w 0x3741e484749103 0x1a2c37683ec9107 0xb8416680688d17 0x221629c85548ddb))) (q (q (w 0xb2c03448878b7e 0x22260df82fa8597 0x222e275843908dd 0x22362ed853d0add) (w 0x18b40fa83bf0ab5 0xedc2c3855a911f 0xef422b48918a6e 0x1a2439586b09127)) (q (w 0xc1205dc0070176 0x2bc18046b186a6 0x225e1068236912b 0x190c3f148998afe) (w 0xf242c385748fc7 0xc7a44dc5370c9a 0x63c3fa489d81ba 0xcfc17287ea8feb)))))) (q (q (q (q (q (w 0x22861dd855a913f 0x9c2451c15b0245 0xc42452c2a30376 0x15414748a78412) (w 0x22ae101856a9153 0x1a561f686950de5 0x17fa379c33b072d 0x2bc22548ad8b2e)) (q (w 0x22c62c48556915f 0x1864459c5950aad 0x18dc3d348b58c4a 0x152c307844a8f4f) (w 0x25604a88a2916f 0x8f2451c18101e5 0x14ac2a348b98052 0x22f621484469177))) (q (q (w 0xfb245fc1750731 0x18ec3bf46f18de2 0x230619e88be8eff 0x155a461c0e1063d) (w 0x7cc18248c58b0a 0x23262148448918f 0x1a92465c17b0739 0x105c03086f90e56)) (q (w 0x233e15b839c919b 0x182468c52b0acd 0xd7c18246a78d4e 0x23562e685fa91a7) (w 0x1a246bc1770a1d 0xc4a162c2d5058a 0x15aa46cc0c90c8a 0x184c22448db840e)))) (q (q (q (w 0x20c246fc2ff11bb 0x3043e448e183aa 0x18bc46348e3818a 0x23963058448918f) (w 0x239e29885330f7d 0x1182474c35b0609 0x3e222cc4590c3a 0x18c41844461815e)) (q (w 0xc7c154882891d7 0x23b617183149053 0x23be172833905f9 0xfb2478c3590615) (w 0x237417e46f78dee 0x1322479c0b511bb 0x4ec09c849b081a 0x191c2f0856e91eb))) (q (q (w 0x1a8639486a091ef 0x1b8a47cc0430495 0x1a2400346e38e52 0x64c0a046898e56) (w 0xc6412548fb809e 0xb7c020824a91fb 0x8642f1857091ff 0x4ea480c6170c36)) (q (w 0x98c0de49038232 0x77c1318286920b 0x24262d9826c920f 0x11ca485c6510c55) (w 0x23da486c0bd09a6 0xfbc265490f8a6e 0x16442aa44cb89a2 0x2446014823889a3))))) (q (q (q (q (w 0x11aa489c3f30991 0x186c2ac49158852 0x182c223455f8abe 0x246601e8086922f) (w 0x1a248dc0dd020d 0xb2248ec3870712 0x2d446442c985b6 0x248617182fa923f)) (q (w 0x7343ab4923839a 0xdcc034475783b6 0x17343fe492586ea 0x101c20283dc924f) (w 0x1e9e31a87a69253 0x24ae24d849908dd 0x132a496c5cd0cdd 0xfd2265c1950346))) (q (q (w 0x17fc497c40b0b4e 0x35407f49318bfa 0x7bc29b85589267 0x24d610183108ab3) (w 0x24de30784430a95 0x1f7249cc02907c9 0x2d43e2493b85c6 0x17742e085fa927b)) (q (w 0x133e09284ce927f 0x25062c585e10bf9 0x1fa24a1c04f0271 0x136c3c147e98846) (w 0x1de23c2c7850f12 0x1f8a3bcc6390c76 0x102c264494585c6 0x1dfe31a877e928f)))) (q (q (q (w 0x1aaa232c4650ad5 0xa408046ab8e46 0x40a4a5c0bd1293 0xf2423b494d817a) (w 0x188c23b494f8c9a 0x7bc2af447188e2 0x1cac36444778b8e 0x1c8c36a46c98d4a)) (q (w 0x1b2636480608dab 0x1a6e1f6869b0d99 0x157a366c94d0625 0x2bc46f49518b8e) (w 0x101420585fa92a7 0x18a431385b492ab 0x2566021810892af 0x11c245cc8b90211))) (q (q (w 0x1034145495b81ba 0x107c28f495d8816 0x1c724b0c48d12bf 0xfb42eb86ef0e5a) (w 0x258e26986708ddf 0x444003868f0d85 0x1b0e01f87e88d1f 0x1fa616c82c700d1)) (q (w 0x13c420f84810a39 0x259e30882fe92cb 0x6f24b4c6110a91 0x2bc17e496b8a76) (w 0x20e04182a092db 0xc52150c68d000d 0x21f435c468d8192 0x25be068887d800e))))))) (q (q (q (q (q (q (w 0x11a2355c6ab00c1 0x15ba4b8c4290192 0x15a24b9c64d0792 0xa9c48449758a56) (w 0x1f9615187e49213 0x22424bbc631060d 0x163448048918c5a 0x1f8631787e09203)) (q (w 0x21aa423c593108d 0x15f443f486b85d6 0x15662c4855890ff 0x21ea47fc59711fd) (w 0x15fc3e7487b8c9a 0x137632284dc8f9f 0x1a349c693000d 0x1aa403040078d2e))) (q (q (w 0x1a9635280608d2f 0xfb2030c6ad00c1 0x1c0421843ed8dea 0x10c638184308d53) (w 0x1a92356c72b0e15 0x1cb435946a58e56 0xa8639682a08d67 0x1b9a37ac72d10b9)) (q (w 0x1ca435a46e78e52 0x1aee39486ba8d6b 0x1a4a380c7230e41 0x1c4c00346938e46) (w 0x1863898060800f 0x1a8a1f6c71307d9 0x1b7c35f46a38dbe 0x1b1e36f86c68d7f)))) (q (q (q (w 0x25c236ec6df0db9 0x17041fa46df8c8a 0x1c2e08f800e8e07 0x15ce2b986210aed) (w 0x15722bbc2e30625 0x14bc30a47138c5a 0x1a5435486990e43 0x1c8e26b84db0dee)) (q (w 0x1ca617382e90d21 0x21a395c62d0f55 0x129a396c03f0846 0x1eae333811f09d6) (w 0x16d242ec667094d 0x1fba2f3c5e70a7a 0x13c143497986ba 0x1904188497b86ba))) (q (q (w 0x25fe2db854892fb 0x2606104820511c5 0xbac43589838622 0xadc37949858c82) (w 0x2626314846e930f 0x96a4c5c3c90ade 0x175a003c0070da2 0x16844c6c0610e4a)) (q (w 0x196433783310532 0x264624a8110931f 0x24a4c9c42d0891 0x8e2049c42d0182) (w 0x14cc0da49958056 0x5fc07c499784aa 0x137c4044999805a 0x444198499b89ae))))) (q (q (q (q (w 0x1aac36886c504b6 0x2a43a546d180c2 0x267e1b08306933b 0x74c4c249a18e96) (w 0x268e175899905fe 0x8342bf852b0ad5 0x18fc42949a58c86 0x12ac25886f690a7)) (q (w 0x26a61d4854a934f 0x8924d5c65910a5 0x12cc22449ad8552 0x2f407a49af8152) (w 0x26ce0df83089363 0x1a6437f49b5847a 0x26e634586f8936f 0x15fc2a449bb882e))) (q (q (w 0x73418049bd8a56 0xf0c2e6856e937f 0x270e21489ae9383 0x11a24e2c10d065d) (w 0xed426849c789a6 0x10ac255844889a3 0x272e20b850c9393 0x15c24e6c3750dd9)) (q (w 0x151422549cf8b9a 0x75c150842d0c2a 0x24dc30a49d1838a 0x19c24e9c1c50a5e) (w 0x275e32c89d589be 0x19c24e9c2f113a5 0xff41d849d98292 0xa8421684490896)))) (q (q (q (w 0x276e35286a70dc2 0x277632c814f0ce1 0x10b443ec87d01a5 0x136c06949df8852) (w 0x278e05788ee93c3 0x276c30a852b131d 0x14179842d011e 0xad435586bd01a6)) (q (w 0x228c07c839b0056 0x279632c81811356 0x124621584910891 0x279e0b6814f01e5) (w 0x27a615e817d0735 0x19644ec89dd01e5 0x27ae15a839693bb 0x13924f6c16d0731))) (q (q (w 0x196446c86710922 0x12dc29a86f493df 0x125a29ac4490c2a 0x10ac08784af0922) (w 0x4b60968448892f 0x27c617882f30541 0x1bd24f9c7e3131d 0x112c30a83ab0a5a)) (q (w 0x1a9c002842d13b6 0x19b42b183c693eb 0x10a426d84670c2a 0x1af44e489f501a6) (w 0x27c434b86e70d56 0x26122b1c6590d4e 0x279407c89f18056 0x27964f489dd0302)))))) (q (q (q (q (q (w 0x207c22483fd0971 0x1c1438884e50852 0x27d624886a50d56 0x1c2634a87090971) (w 0x10a440f844907fa 0x11241fe844a93ef 0xac00e823c87fb 0x30c178869093f3)) (q (w 0x143429684e90c2a 0xff437a84170762 0x34a4fdc9c90896 0x184c214842d1306) (w 0x27ec32d86f49307 0x1c4435e898307fa 0x1aac34b86e10df2 0x6044e486a50d4e))) (q (q (w 0x27f615a839a93f7 0x27fe17887210761 0x1bdc34586990dc2 0x168e2d186149403) (w 0x1b7434c825506a1 0x196c12c83309407 0x1a4437a8a0585e2 0x281e20b86fd0df6)) (q (w 0x1c4420b84e90a19 0x27f435286ab0df2 0x113a505c1811413 0x143a506c3f907ee) (w 0x14cc2b54a0f882e 0x284e255850a9423 0xe6a50ac2970cdd 0x8ea50bc23d01e2)))) (q (q (q (w 0x1c2250cc237002a 0x1244224870987fa 0xaf415a86a69437 0x167c28286f50736) (w 0x10b430a844907fa 0xcf43e94a1d85e6 0x28860df8236943f 0x288e016817d01f1)) (q (w 0x1d92512c1c50a91 0xb944b64a278c76 0x28ae20f85229453 0x8da516c63910e5) (w 0x1964158866f0536 0xb40b980f8945f 0x28c620d852282e7 0x1ffa519c2b90479))) (q (q (w 0xbcc34847ff867a 0x28de4718312946b 0x2fe04e80bf01e5 0x31451cc3770ef9) (w 0x282c34087909477 0x18d431c83fd0f52 0x27ea505c9c90c0a 0x6041cd4a3d8056)) (q (w 0x71451a89d0947f 0x15242cd866e946b 0xeac37b8a418a5a 0x28d2521c659116e) (w 0x1a5c3538a4303ae 0x15ba51ac6590d5e 0x162c1e483050c36 0x1e9411b864d037e))))) (q (q (q (q (w 0x17342ea829b0f3e 0x196451a866f1356 0x28fc3c886810f52 0x290e4e489991416) (w 0x139430989d10e19 0x174c4fb82371436 0x19bc24889f50536 0x288c31a86590ce2)) (q (w 0x19fc3c887a90ffe 0x274652187a10d0a 0x1ea43408a3f0f21 0xeac37b49f78c6a) (w 0x274c2a5865b0cba 0x1a5c348852f038a 0x28841814a438d5e 0x1ea432c866f0536))) (q (q (w 0x290c51f87910d02 0xc0a510c0ad013a 0xb411e8a45837e 0x27de39d89f71442) (w 0x290c078829b0475 0x19644f4839b0cde 0x19fc3c887a90c6a 0x2b44fb87a10d0a)) (q (w 0x274639d89d1013a 0xc1a4fbc17701e5 0x7e41814a218c5e 0x1e8a524c761148f) (w 0x27464e88a4b9442 0xad44f28a3d01f1 0x27964cc81811146 0x1ea432c8a151469)))) (q (q (q (w 0x282c4f287910d02 0x19c250ac9c91332 0x19644608a3593ea 0x1ea451182b50c6a) (w 0x1e84342867f0f22 0x293615b8760947b 0x285651e8a151495 0x152c12c83ab0b79)) (q (w 0x1d84027891c949f 0x1df43408791056e 0x294631a863b0f52 0x290e15e82b51485) (w 0xd4419685a104b5 0x1b3c36c86970572 0x274c3378691052e 0x1e4434087a90cb2))) (q (q (w 0x1d2c17a8a511486 0x7e43b043518216 0x294e15b8a4894a3 0x4ec0a083511495) (w 0x2a404e80ad0e96 0xd4639d89d1142a 0xa3c3be804f1249 0x1e843d485c71346)) (q (w 0xb5c34286810f46 0x1e440df81d50e96 0x278c17f83410ec2 0x2bc1728a29113e) (w 0xd4639d83510ede 0x27724d1c16d0735 0xfe450349d18c6a 0x52c285850d0056)))))))) (q (q (q (q (q (q (q (w 0x228c4f380bf01f2 0x1e843c8816f1392 0x27443d4867f0d02 0x24743be49dd80b6) (w 0x281e31a863b0f52 0x14b42d184430a8d 0x96e198825b0b3a 0x110e1d58445141d)) (q (w 0x96c17583870ef9 0x2744e986910d9e 0x12c4223425b815a 0x167637e86f10886) (w 0x16dc3d282610bcd 0x1524103811b07ea 0x6ac0e281b5001e 0x1974191859d0d22))) (q (q (w 0x194c304860b0cb6 0x19fc3d0825b0c1a 0x2a43a580ad013a 0x257a0d5c7610216) (w 0x134c271879f0902 0x1ea434386590ce2 0x14c0348a070356 0x1e8c3b08055009e)) (q (w 0x268c52989870732 0x16c02f839302da 0x504057876f0286 0x2774054874b0276) (w 0x275a0d5c73b06a2 0x1a043d087a90c6a 0xd440d587910d0a 0x8ea0d5c7990f0e)))) (q (q (q (w 0x1e8a191c23d035a 0x19fc3d443518c5e 0x282c4f245a38f42 0xd944ce8a23147a) (w 0x1dbc1cb82b70ec2 0x28ba2f3c3371452 0x158e2b189df0382 0x3cc07c802b130a)) (q (w 0x18d40548173135e 0x1ea43a5876102ee 0x1a041b0835f0f42 0x1dbc2f387910d0a) (w 0x1ea22f3c3371452 0x5a44e880f31476 0x1dbc1b0874b0152 0x1e42343c3371452))) (q (q (w 0xcdc2f3868713da 0x1cec3cc87870356 0x1f84477876e8357 0x14dc2bd89870ec2) (w 0x160c3d185810f4a 0x1d843f0876f015e 0x1e9429b857b130e 0x179e2c187a30b02)) (q (w 0x26ac2e689730f3d 0x276a343c6590cde 0x18d434346cf8386 0x1a1434087a10f52) (w 0x1e9429b85e70f22 0x15ec2c185810f46 0x1cec3cc87870356 0x19741fe86f68357))))) (q (q (q (q (w 0x8f22f3c60b0cb6 0x2822343c02b03ae 0x13c43d081811392 0xf242b786250cfa) (w 0x17843cf8a230b16 0x1f5448e495f8f52 0x257c3d2499d89e2 0x18d431c863707fa)) (q (w 0x28fa4afc6330c0a 0x3e401589fb056a 0x277651181811146 0x1a4429582f10c29) (w 0x119c43980c3078e 0x134c278879f0852 0x1bac2f3841f0a46 0x5024f2c6af0d2e))) (q (q (w 0x1d8427a8069009e 0x1ffc4c383370e96 0x279414882b513d6 0x13c43cf881f075a) (w 0x1ea4511841f0a46 0x1e1c4af89dd0f42 0x1dbc52387a28523 0x1ffc4c387608fff)) (q (w 0x1ffe3cc873b13c6 0x10ac25c83e90da1 0x112c22781cf0c26 0x1a9438289f9047a) (w 0xc51186af0bce 0xac07c81750002 0xe19b83968003 0x276c4c182f10a69)))) (q (q (q (w 0x1d2c0ba849701e6 0xc15b876106ca 0x1af435389e30ede 0x288c35785e70d56) (w 0x1d841b2874a8007 0x3e415b81750a6b 0x1ffc001802b0002 0x1e6439d89e30ede)) (q (w 0x261c19b8a488003 0xa443d1800113d6 0x257c4f1876f13ba 0x1e6439d87870356) (w 0x3e44f880d28003 0x60445189ab143a 0x288c35589f50d7a 0x19c4248866f1182))) (q (q (w 0x28ac3d040038cb2 0xc15a8a3f0523 0x432c867109a6 0x6ac39d878712be) (w 0x108c50340018f32 0xe31b87a51282 0x14ac368c3c50ad5 0x250437e87a50dce)) (q (w 0x148a382c413082e 0x14343d0841f09e2 0x1e7c45b83ab0e0a 0x1ffe52987a28e0b) (w 0x8bc19b80030e0a 0xabc3d480c70466 0x274407980f90732 0x44f3816d1346)))))) (q (q (q (q (q (w 0x1e1c4f1876f1446 0x63cc81ab0e76 0x1e8c0e284430a95 0xd9437c869114a6) (w 0xad43b086a50d2e 0x6041cd82b7057a 0x1e7c3be899d0f42 0x1dbc30186390c76)) (q (w 0x1d2c056809d13c6 0x1cea001c73b0152 0x3ac1cd4705947e 0x134c278879f10e6) (w 0x257e0be86969283 0x1c143d089411455 0xd9452949418e76 0xadc52187610f46))) (q (q (w 0x278c3b780031282 0x2a43a580ad013a 0x291450b40038e76 0x290c3ff49418e76) (w 0x261c3b083651282 0x1dbc00187a90c6a 0x1d2c056809d13c6 0x110a001c73b0152)) (q (w 0x7142a583ab1372 0x196c32e859d0d22 0x27412d86090c16 0x13b41fa425b815a) (w 0x1e8420f8523127e 0x4ec08582af04b6 0x2a43a5814100aa 0x134c515425b8ec2)))) (q (q (q (w 0x19644eb86710f42 0x1a4503825b0f52 0x504529804f0f46 0x261c1cc8761066e) (w 0x16c0a1816d1346 0x2a43a5800300be 0x1e1c4f1876f0002 0x639d87990356)) (q (w 0xddc3be82eb0625 0x18ec51c40039476 0xc444c0831284b7 0x167617586870887) (w 0x2664343c2eb0885 0x1ffc01589b48fff 0x26642ce87a30c5e 0x1e441bb877d04b6))) (q (q (w 0x1f54278879e8b3b 0xcc23ffc84f11b2 0xb04088832b04ea 0x1b0436985e702ee) (w 0x1a9c35286af01f2 0xc4c14a822f0182 0x27244cc859d0622 0x1df417587ff0f42)) (q (w 0x1ea43c8825b06ee 0x16762f087a48583 0x1df4343806b109d 0x96c16080ad06ee) (w 0xe9a160c7a90f22 0x28a43b0833705ae 0x1a1e39d876f113e 0x1a1c12d80030581))))) (q (q (q (q (w 0xe3c8873b0f52 0x27ba12dc9cd074d 0x1c4407c811102ee 0x1a9c355802b0d82) (w 0x21ac06089f311c6 0x81432c86710922 0xb0617583110412 0x134c16089990521)) (q (w 0x158a160c6590ce2 0x5dc09880f30092 0x5cc31a89af0966 0x19c426987d48ac7) (w 0x158c343c7a1124a 0xd841af874b0ec2 0xb043be825b066e 0x175a2b1c6590c6a))) (q (q (w 0x17450185a10e4e 0xcc43f1866f0656 0x42c3be82eb130a 0x1d2c1b0813b04b6) (w 0x1e44054809d015a 0x158a369c2f50cb2 0x18d43c886d313a2 0x171c3f789248ac7)) (q (w 0x1df416b874b0f46 0xcdc1a081bf03aa 0xbfc4e882c10ec2 0x2bc172889f1452) (w 0xc31a85630ede 0x1e643c380010f22 0x1dba000c1ab0e76 0x261c3b087e113c6)))) (q (q (q (w 0x32451c40038a6e 0x1e7c214863908d6 0xb0647b83c30792 0x19641e4892d0add) (w 0x26bc343446b8c9e 0x1d2c235879f0852 0x18d432c825b06c2 0x11ae29b82c10f52)) (q (w 0x2364101889b0f3d 0x24922b1c2eb0622 0x1d8419b81bf00fa 0xb9444f8a2905fe) (w 0x158c3be846b0ede 0x14dc16087a90c6a 0x2bc369876e80fb 0xb043d4863500fa))) (q (q (w 0x1e9429b80030f22 0x15ec2c185810f46 0x1cec3c381ab0002 0x193443140018f32) (w 0x1f621c862a8007 0x23120d5c0010eb1 0x14bc51242c18a6e 0x174e2e9866e88d7)) (q (w 0x1f8a1f6c3ed0e31 0x70c150468785d6 0x75c45b46d38d4e 0x7e44694719875a) (w 0x87c2b847ff8c5e 0x162c427c64f0a7e 0x1bc4297869090c7 0x177432f867c918b))))))) (q (q (q (q (q (q (w 0xbac062831291a7 0x229e17588a69283 0xcaa4c1c2970ddd 0xa5c11b499d828a) (w 0x10b430a49a38536 0x1c824dcc2f3136b 0x26741cc472185e2 0x51c0a7850a933b)) (q (w 0x177e2ef85fa939b 0x1f824e8c52d0f99 0x18742aa49db8a6e 0x27960fe800e93bb) (w 0x27be2a3860f088d 0xe9a4f8c2ab0445 0x19b24f9c2d706be 0x270631f84671382))) (q (q (w 0x27e631f84db0cd9 0x20824fdc6410ce1 0xedc2ad88218c36 0x18c44784a038c5a) (w 0x28260648316940f 0x282e17682ef0541 0x283e06380c30f91 0x19ba4e8c5b913a1)) (q (w 0xd0417e4a158c1a 0x29407c4a1d814e 0x107c1f340a58056 0x1fb63f683c4944b) (w 0x2436079890d0a15 0x15a42b3820b0fd9 0x28a60ea854a8fdb 0xf14517c6e70de1)))) (q (q (q (w 0x7544b38a289477 0x1b4e0e986d292cf 0xf7a514c36b0f0d 0x19643c34a3d8752) (w 0xb2e16f82ca9487 0x1042525c1dd05fd 0x1b941e24a538832 0x10a4216856b0542)) (q (w 0x5c41cc4a558c0a 0x2966245845c94af 0xe9a4b3c0af12cd 0x136c2834a5b85b6) (w 0x184c302844294bb 0x26f60ea89bc94bf 0x90a530c3b908b9 0x28f2531c029055e))) (q (q (w 0x202251ec54b0052 0x10cc22b4a658cae 0x299e214846688af 0xe62532c65514c9) (w 0x6fc1854a69868e 0x2ee00d80ba94d7 0x33a536c1f90611 0x16b41384a6f8116)) (q (w 0x1852538c28f050e 0x25a417d4a738e52 0x1ca404d82fc94eb 0x29de35386970542) (w 0xe7253cc0a70601 0x20b253dc2bd0306 0x29f632085750406 0xa8253fc6411059))))) (q (q (q (q (w 0x1a9a540c09d015a 0x58c0724a839416 0x82410287c8950b 0x2a260b780f6950f) (w 0x2322545c2af0495 0x1b42864a8d8152 0x59433e406d80e2 0x2192547c5e10c8e)) (q (w 0x19fc33e48658c5a 0x243a549c4f11523 0x59c079490f8b0a 0x226c4f88972952b) (w 0x103402b4a978a6e 0x1a254cc13b0272 0xb4c4544a9b8312 0x2a761e18a669153))) (q (q (w 0x2a7e2ed853d0ae1 0x25ca550c2dd0489 0x2a6a551c5db0a7a 0x16144ed4a9b8332) (w 0x2a960e5869093b7 0x2a9e17d86110a95 0x1f72554c09f05f9 0xa542b44aab8c22)) (q (w 0x5541654aad852e 0x86c1258109020a 0x4240aa8104955f 0x2ace06c81069563) (w 0xd1c479c4b311e5 0x1a2437083ae956b 0x2ae616d8924956f 0x90a462c52d1189)))) (q (q (q (w 0x195430a4abb8406 0x142a354c6f10d52 0x151a256c4ad09ae 0xbfa55ec44b0c1e) (w 0x2afe0ea82e90136 0xc1631781e90609 0x2b0615282a90379 0x129a561c66707e9)) (q (w 0x258e213860b12c6 0x7d4562c1e3001d 0x2b261a38790958f 0x2b2e05a80a70e69) (w 0x2b36004800d0401 0xc7a010c0210781 0x176c2bc4acf843e 0xf4c2bc4ad18a7a))) (q (q (w 0xa4c3e443d38ae2 0x2b4e0c18329035e 0x93256ac0410499 0x169c2f44ad78086) (w 0x2b6e1b2830295b3 0x9b256ec4130a0d 0x10241e04adf854a 0x2b8e1ad830695c3)) (q (w 0x19ba572c4b30a15 0x11ba573c63d0baa 0x249e1e48973124e 0x2ba612580411249) (w 0x2bae3b7833f0ec1 0xf82576c04f0279 0x93201dc03b0776 0x12fc1fa4aef83da)))))) (q (q (q (q (q (w 0x1ed41844af1898e 0x129a57ac43715e7 0x58418f4af7897a 0x214c305846695f3) (w 0x46409f4afb89b6 0x38423c4afd86ba 0x8542b84aff8876 0x16544424b018a7e)) (q (w 0x163c5744885876e 0x135c51d4ae98436 0x2ae45744a3b89b6 0x2c0e16d8ad495d3) (w 0x2c1631086170aad 0x341f98adf0669 0x6e4136411f823e 0x13f21b6c36d066a))) (q (q (w 0x27da56fc1650942 0xedc22e4b078192 0x2c2e13283349613 0x2a0a586c1f10611) (w 0x2892541c02d0056 0x4640074a25891a 0xcc4127828a961f 0x2b0a09ac10b026a)) (q (w 0x162c5514ac38cca 0x2bfe3288afe9547 0x1eaa461c6511185 0x171426847ab8876) (w 0x2a4e3248a9289a3 0x221201dc5950075 0x199c08f48858c5a 0x24e1778092823f)))) (q (q (q (w 0x28724cbc2f1132d 0x161c54b4a1d85ca 0x22a62e488a8952f 0x1c0a441c4851105) (w 0x18b418447038b92 0x2c4e3188a6c9623 0x125a58ac63108b5 0x191450444978cba)) (q (w 0x18fe31f8afa9413 0x2aba302c60512c5 0x19042b149638b1a 0x29563078a548ac7) (w 0x24a493c64d124d 0x19444414093813a 0x2abe01e80fe9107 0x20861db848b1041))) (q (q (w 0x18a44ee4afb90ca 0x217608e885c93bb 0x9942e085db0b69 0x2c6608e813e962f) (w 0x15da4e7c203139d 0x83418a4b1b8c82 0x241258ec2e30c86 0x1f8a0efc53f03be)) (q (w 0x7dc007490590de 0x612590c1e5163f 0x1a8c37546c98d92 0x16fc1fa4b23805e) (w 0x1a42593c5c5164b 0xe32594c1d30386 0xa9657c81bd054a 0x2cae35586bd01a5))))) (q (q (q (q (w 0x240e1ad81971205 0x155a596c25f050d 0x199419a45578b7e 0x2cc60308724965f) (w 0x2cce0bf802d01ed 0xc0259ac053051d 0x9a45974b3783b6 0x2cee381828a9673)) (q (w 0x264a51dca3b0acd 0x2b438c4b3d813a 0x2d060578448967f 0x22ca5a1c96905fd) (w 0x2162459c6290c3a 0x21661ae811d0cce 0x244a5a2c0b10e51 0xa0c2da491387e2))) (q (q (w 0x21a41c78ac1055a 0x1504597866502ba 0x13c1fa882b10b6 0x98c42c835d00aa) (w 0x2b0617188d88a83 0x1522597c7e91675 0xa2c14385b7037e 0x77e10a81de968f)) (q (w 0x4e25a4c8e10ef9 0xa2c3f481170106 0x1c0c1ae82630a82 0x28c1504b4b90b2) (w 0x18443018310969b 0x21642a08b3a8c07 0xdfc3f4826306ba 0xc5c303830e8a83)))) (q (q (q (w 0x1a408b8a98861f 0x1a218bcb4b0016 0x25f242ccaf906fa 0x30418a497d85d6) (w 0xaec3534b3b85de 0x2a825a7c6f50566 0x8e25a8c59303e6 0x8344be4b5383aa)) (q (w 0x2d5e13985ca96ab 0xc0a4cfc631133d 0x7b459a4b5983d6 0x2d6e106830e966b) (w 0x15e25aec1830d5d 0x7e447849899312 0xd1c3e941f98c5e 0x2d8606a831e96bf))) (q (q (w 0x6d20ddc1bb0445 0x136c4024b638a5e 0x2d9e21b800e96cb 0x4b25b4c1e903fa) (w 0x2d1418041298252 0x2d160ea8b42825b 0xc2a5b5c4db10e5 0x2a1c18a4b6d8c62)) (q (w 0x2dc61b2830696df 0x1a625b9c1ad0f91 0x1baa5bac09b0156 0x1b741a64b778d32) (w 0x2dee1d483e096f3 0xe625bec0b511dd 0x2bc43a54b7f8672 0x14325c0c79915e3))))))))) (q (q (q (q (q (q (q (q (w 0x11621fcc50b07f2 0x14f458b4b83876e 0x14f633287a50ec2 0x2e0258bc5c70ec1) (w 0x2bc17f4b8587e6 0x2e260ea8607170f 0x2e2e25e843910b9 0x18aa5c6c47d0e55)) (q (w 0x2bc4514b8f8946 0x2e4e564874a9723 0x11ca5cac8490f21 0x171c432487590ea) (w 0x10cc5c64b978a6e 0x2a16542846e971b 0x15c25ccc65f07e9 0x6dc1114b9b8bc2))) (q (q (w 0x2e7e31a87a8973b 0x1e1a5d0c3190ae5 0xce43be8ba38702 0xe7415b8b16974b) (w 0x161c29b8865174a 0x60431d86370f4a 0x161e3d08b9f0f22 0x2e9247bc58b11ed)) (q (w 0x1f743d14ba58c76 0x2e7c5d28ba78c0e 0x161e3ac87910b0e 0x243e3c983c9121d) (w 0x1e5a5d4cba5173d 0x181c5d4896d121e 0x18e431b8587173e 0x1e8c5c48798921f)))) (q (q (q (w 0x1e443ac8587121e 0x243e219845c8b0f 0x2e825c4c6390f3d 0x162c1e4894f0bc2) (w 0x13c4240877d0f4a 0x161c31d86371712 0x17845494587973e 0xb8421189309743)) (q (w 0x2eae29d862a9753 0x2e7c31d8a390b0d 0xef61de83f48b0f 0x4fc0aa80790351) (w 0x1f5c3d04bad8276 0x1e445cf8ba5175f 0x116c1e7845e974b 0x2e7c1bb8ba49763))) (q (q (w 0x1e725d2c63b0efa 0x1e923cec6370c72 0xce45d14bb38c6e 0x2ede5cf8bb58f22) (w 0x1e1a5dcc63b0efa 0xce43a14bbb8672 0x2eec3c84743868e 0x2ef631d877c9777)) (q (w 0x2a3c3dd886d00d1 0x15c4312867f083e 0x2e942f0858f0c66 0x2ef45cf85870436) (w 0x1e5e4b6879690db 0xb2c28e84bb1261 0x38c33f8597083e 0x18cc23d843308e6))))) (q (q (q (q (w 0x1e9c3ce84f10b0e 0x18dc31d877b174a 0x21b431b879710da 0x1e9a3bdc6071772) (w 0x1dec2c3877f15d2 0x161e31d877b1472 0x17e23bdc19310d1 0xfc034477f95c2)) (q (w 0x1e9e0b88ad28f2f 0x15d2109c2131085 0x1a6c0c24843843e 0xb640c986c28d37) (w 0x1a9c15e83968d87 0x180430389eb133a 0x21b616587b08c03 0x1a24cec19300d1))) (q (q (w 0x1c4a51cc19f031a 0x13221dfc3bf03f6 0xb842ff4407880e 0x2a3e36188688e27) (w 0x1cea569c03d1249 0x19dc3154ae18b0e 0x18b429b80dd08e6 0x18cc5cf877d0866)) (q (w 0x2e243cc8ae10c76 0xcc0c981008cef 0x6fc58b82c095d3 0x2e9630382fb0fd6) (w 0x18043c3897910d1 0x1d843a582a10fd2 0x1fac0df81c3162e 0x2dc05a80a305f6)))) (q (q (q (w 0x187423984fb05fa 0x3743038633174a 0x2e245708bb7173e 0x1e4431d877d0cee) (w 0x19de254850a89f7 0x18ec5d38bb50ef9 0x1df227dc4fb173e 0x18045d14ba58702)) (q (w 0x28c17d81c30542 0x2e7c30382fd016e 0x2b845c4847f0f32 0x18ec3be84fb1772) (w 0x1440a044fb8f22 0x2e7c1bb84fa8c03 0x1d841b1874a89f7 0x18ec27d877c86c7))) (q (q (w 0x181e04687a689f7 0x163c41d81bf1101 0x1e341c087830086 0x1d542c38737173e) (w 0x2e7c1bb863909f6 0x13ee27d87588b0f 0x161c319889d15c1 0x18ec3be84fb0436)) (q (w 0x161e08c809689f7 0xf8227dc4fb1765 0x210a1f0c01f004a 0x78415246338a7e) (w 0x25a152c21b0a7e 0x1e9e21d80e110ea 0x20a2421c3470601 0x35443048758326)))))) (q (q (q (q (q (w 0x25c43a88f490c3 0x21d2570c0d50232 0x2d9439e4b8981f6 0x21b239ec7550ea6) (w 0x193c18f8af901fa 0x20143a540fd8436 0x2d96019800e900b 0x142a5cfcbbb0edd)) (q (w 0xcec3ae4ba782e2 0x1dba3afc75f0ece 0x29343ac48499092 0x2b3e3278ace9767) (w 0x1e1a5dac2b7072d 0x8da5dbc79f1356 0x27f434b4bb9856e 0x2ef60bd88ce93fb))) (q (q (w 0x1d2a096c12d05f5 0x19543784bbf956a 0x29bc42989c907fa 0x28ba5e0c42902e2) (w 0x195432b83c707ee 0x214c31f88bd0a0e 0x136c5334bc389b6 0x33c04882fc978b)) (q (w 0xf1c41c809194de 0x33e26d8bc5145a 0x1afc0a08bc10ced 0x1bac373805310ea) (w 0x28b41e3800f017a 0x1e7c26d8bc515c2 0x2eec3cc88491696 0xc3407483370f52)))) (q (q (q (w 0x1e7a33bc64f0ac2 0x1ea452b8799019e 0x158418680e90cee 0x152233bc48b090a) (w 0x1d2241cc52d0b36 0x33e52b8ab5019e 0xfe428682bd1199 0x1d1c26d817b073a)) (q (w 0x1cf44f580cf0f26 0x2ad43cd40cf94ae 0x19dc5c980cf0e9a 0x12142b0830d01d2) (w 0x195442940cf8916 0xfe425586f48cef 0x19dc5e0873d8a16 0x1b9437586e70d7e))) (q (q (w 0x136c5e28a2d078e 0x33c3b8876b0ed2 0xc3407484850916 0xba455440cf8ac2) (w 0x1afe594812c8cef 0x1d1e0b581790d2d 0x33c3d047498732 0x2eda067c0fd0f22)) (q (w 0x136c3cf476995c6 0x1da23cdc6730f27 0x1e6c2e683d30c36 0x193c067831f01ba) (w 0x2d921e9c7a10f52 0x3fc1ad886915c2 0x87c18c864f1712 0x1da605e8a2c8633))))) (q (q (q (q (w 0x12142458319176d 0x1e843d483d3019e 0xe640bd874a8633 0x1e6e19b830287a7) (w 0x20343cf84b31785 0xcdc1e948cd8e96 0x33c2b088cd060e 0x1e62067c319090a)) (q (w 0x28b218cc79f16d6 0x33c3d448cd89b6 0x2792067c7910f42 0xd145da49e583d2) (w 0x2b861a3873e9553 0x250e08c894300d1 0xfe428682bd1375 0xaec1ce4b298736))) (q (q (w 0xff435e8a6e96cb 0x5c40c18a650d56 0x2dae1a48bbc94df 0x195c2ea8a6f1651) (w 0x136c42986730caa 0x61c09c4a6f8852 0x2ef6259891e9713 0xc625e0caa90ec1)) (q (w 0x3a43d2879f14de 0xc663d4843f061a 0xc645e3c48b0f31 0x33e3ac8485019e) (w 0xe5c1cc82bd0d91 0x1e4406787a08633 0x26b64d6831e819f 0x171c5e4c7e9051d)))) (q (q (q (w 0xe5c1b28a4c9797 0x25dc3cc4a4d87a6 0x19c25e7c337179b 0x173c4cd4bd18cb2) (w 0xe32573c66f15ce 0x2e4c1e94bd39096 0x26725eac76f07a7 0xdf407f899d830e)) (q (w 0x33c2428bb70086 0x1d2c55a876e97af 0x136c3b48bd697b3 0x1da62428bd90f3e) (w 0x2f5e01e819301fd 0xcac5bf8607072d 0x6419c82e50cb2 0x196423487828c0f))) (q (q (w 0xbea3c1c6710c16 0xb9419c82fd0c0e 0x1e1426d876b0c0f 0x1da45e347838f06) (w 0x3fc0c380688ed3 0x1e423c2c03717ae 0x28b43c647698ed2 0x3fc30b887496ff)) (q (w 0x20143cc4bc795c6 0x2f4a5eccbb7178e 0x3fc0c388750636 0x10c2458bd88637) (w 0x1da406784850f26 0x2f4e3188af290eb 0x23343da880d0611 0x2f406e80d50f3e))))))) (q (q (q (q (q (q (w 0x21d63b480cf10ea 0x7cc5ecc62f0611 0x2f1c2cb831a97b7 0x2b943a2431b8086) (w 0x136c07f81670636 0x1e34245878b0086 0x21d43b480cf090a 0x2dfc5e9878a8637)) (q (w 0x37406a878d09b6 0x1da443a831b017a 0xacc36440cf819e 0xc6e1cc839700e6) (w 0x90a067c0cf0f41 0x1e1416181ed042e 0xce43a04745806e 0x33c3d44769867a))) (q (q (w 0x1e164678758819f 0x21423c5c8810f0d 0x7543c5478d9586 0x21d626b8a128f17) (w 0x252611e81671291 0x1432572c62d1611 0xd244674b0980ee 0x2f1e1ff8ab696ff)) (q (w 0x20a257dc59115f5 0x2f76082810300fe 0x1a25efc65101ba 0x414081837d00fe) (w 0x33c5ef8bb697c3 0x11a4305885297c7 0x16441ee4be5817a 0xdfc5f04be7876e)))) (q (q (q (w 0x1d264f5874897c3 0x1d2433bc6770d7d 0x45c5c446bf868e 0x14c57480691713) (w 0x21242a08be9801e 0x2fa25f5c37d066e 0xdf43b0854106ba 0x2aae555854a8a83)) (q (w 0x1e9c5f58bb50a81 0x1e7c067865101ba 0x1dec47a47a78e96 0xd745f58119012e) (w 0x1aac03588688ef7 0x3a443980910d7a 0x27ac3cc84db061a 0x1502048c77b14ae))) (q (q (w 0x2f94139809110c2 0x33c3b784db1782 0x1dba048c74b0f4e 0x2f82048c09116be) (w 0x150626d8873017a 0x1dee3188ae30e95 0x2f7c3cf85410f32 0xd661ac87608a83)) (q (w 0x2f3c40688cf060e 0x5ec3cf84db100a 0x2445ef8541024a 0x181c3c34091819e) (w 0x1d640488be28a83 0xf92048c7a10f22 0x109c23346078846 0x201606a81048f4f))))) (q (q (q (q (w 0x35408380851051 0xf941f183bb001e 0x218602185950426 0x10c1db859507c5) (w 0x1624563883a91eb 0x20ee5df87988b13 0x20a2563c0cf17bd 0x2eda5afc10317ae)) (q (w 0x4240c9806906fa 0x1e0a5dbcb5f01b2 0x2edc01e806906fa 0x33c5af80bd01b2) (w 0x4123c1cac70122 0x33c3c18043063a 0xc7a18ecbd50122 0x1e423c1c21b0c9e))) (q (q (w 0x2aca18ec7a1063a 0xb2c16f80d91052 0x208c0f8824c958f 0xf2c4308597158e) (w 0x33c048831d17be 0x84c1dd800e90c3 0x165c40283e31046 0x185c32883cb161a)) (q (w 0x33c048831d10c2 0x86c57c886c90c3 0x20145e988610c9e 0x10c18e8091019e) (w 0x20145e940918122 0x2443d440cf8086 0xc764f586d28123 0xc0417382e90175)))) (q (q (q (w 0x10ec2c340bb85f6 0x1b4e1068bb88b0f 0x201635582bd1431 0x34435c86bd1416) (w 0xbbc43785d509be 0x8343f18b5b0f5e 0x28660f4800e90c3 0x1dda430c58110c1)) (q (w 0x182c3f1846914de 0x29be26d885310de 0xc445e285650ce5 0x175a563c9fb0c1a) (w 0x101a380c6db0e02 0x50409c8027093e 0x2d2c007440780a6 0x2d7e0098718893f))) (q (q (w 0x26325dbc3ad0a95 0x2ee64fd86730caa 0x1d845dfc33b0f0d 0x1b9425886f49783) (w 0xf1c32a86571786 0x2a1a5e1cbc510a6 0x2f1618883130196 0xa82584c0731611)) (q (w 0x34435c86bd100a 0xbb4177814f0baa 0x1f8c4828b5b0f5e 0x180c232414f841a) (w 0x8342c0890516b6 0x15bc0db89f088cb 0xeb43e045d58aea 0x1954189854b0196)))))) (q (q (q (q (q (w 0x19bc270860d0c12 0x10042a747c18ce6 0x2f0a402c3ab117a 0xfdc223490594de) (w 0x1a4c35b80b893e3 0x29be0ab838e8d6f 0x2ee25e7cb77078d 0x2ca659482090306)) (q (w 0x121407489050f3d 0x35c2c349058f32 0x1e44048890497ab 0x1e7a482c7a10eb2) (w 0x2ca41884be188fe 0x214c43786550cae 0x136c2328b2989ba 0x2443ac877d17c2))) (q (q (w 0x24163d08791120a 0x2d7248bc9170cdd 0xd241cb4b5d82e2 0x5e41cd4be1856e) (w 0xbb43484be3857a 0x2ee614d8bb897cb 0xeac1f6c3ed0b79 0x1df25f4c87f1026)) (q (w 0x2b7c41b4beb8122 0x17344c44adf929e 0x1834437866f09a6 0x193418783130406) (w 0x253e1e4894f017a 0x253a4c4ca4313f5 0x2b7a5f6c7a509a6 0x21bc3d28313017a)))) (q (q (q (w 0x21845f6846310c2 0x2fac48280e908c6 0x2b7e0eb8bb6920b 0x19ae32a866b1475) (w 0x28ee0c182bb0735 0x19bc57385cf17d2 0x135c40983ab0cd6 0x1d62335c52b0afa)) (q (w 0x1dc3dc4905920a 0x285650a8310976f 0x25d25f5c295052e 0x2c2c1fa4bed841a) (w 0x5740904bef8232 0x264e05189928243 0x2fc6214842d01a1 0x21825f9c3bb0abd))) (q (q (w 0xfec1f6486188ca 0x334104898c97eb 0x2fde189831117c6 0x1bbc39384150d5d) (w 0xa6c2b284158bae 0x137423386730a1a 0x182c32a86570622 0x27ee26d89fb0c1a)) (q (w 0x21843cf84db1651 0x24143ac877d01d2 0x48419a48618122 0x218643087908243) (w 0x53e2c08465029d 0xadc0e889490735 0x218643087a088cb 0x2d3439481c705f5))))) (q (q (q (q (w 0x19c246ec8dd016e 0x2374258850514ca 0xacc15d86970d4e 0xd1452b83970732) (w 0x5ec1a4839891bb 0xb0e1618b2c920b 0x252606b80430209 0x245a582c1ef1609)) (q (w 0x1aac05c829b0036 0x34435c86bd0d66 0xa6c35546b38116 0x182c5f8866f0d7a) (w 0x2f0a359c6b30892 0x292a48bc4db158e 0x1dc2874ac7816e 0x19ca594c1830736))) (q (q (w 0x2eda5e1c4b10dde 0xa5c5db4bf9852a 0x2e9a5dbc39b0a1e 0xeb435b4ba789be) (w 0x184c1768449088e 0xc4435983128d6f 0xe6c5fc850e8d67 0x2e9c18886b302f6)) (q (w 0x2ca435989051652 0x2342359c917174e 0xabc59648d18afa 0x59c0c3839b00d2) (w 0x127e5ea849e965b 0x1e7a46ec8dd0ec1 0x2d643b74917922e 0x1df4242891697f3)))) (q (q (q (w 0x7c406b800e97f7 0xc0c5fec10503c2 0x2ffe46e876f0086 0x7b45748b2d080d) (w 0x127c05e803700a6 0x2fe41e985411636 0x1df448b877d17fe 0x2184048879117f6)) (q (w 0x23741ae854087a7 0x141435944079076 0xd6c3c3898905d6 0x1dbc1cc817b0e96) (w 0x8a420383370efa 0x2184048879101d2 0xa2a1e9c79907a6 0x15945dc440784ca))) (q (q (w 0x137431f86730306 0x127e26d8a7f13f6 0xa540d680190f91 0xe5c490808b0306) (w 0x29fc58d8a570732 0x1e7a282c2e305fa 0x9a24fc77d093e 0xdc0f680530772)) (q (w 0x2eec5a58bd5001e 0x1df42828b93172a 0x1dbc1e9809110c2 0xee424f876e8773) (w 0x25245e943b98122 0x18c457a449f88fe 0x150619b89768a0b 0x5ec3a58ae31311)))))))) (q (q (q (q (q (q (q (w 0x1df43cf84db13f6 0x2441dc849f0c62 0x10c2048c3d310c2 0x76c49043b98d32) (w 0x246048879087a7 0x1b22218c2031515 0xe64039829713b2 0x24604887a08c7f)) (q (w 0x2dca359c6e5078d 0xe644168073052a 0x1acc48a482d872e 0x21860df88f09077) (w 0xedc4488b6908b9 0x23c60fe830291bb 0x46435b87c3012d 0x22c41646b78112))) (q (q (w 0x1ea23e1c0190aee 0x2d3c1cb40918122 0x70c4ef482d94ae 0x2afc0518734922f) (w 0x153c2a4801b118a 0x26262c181d51686 0x195c26bc4d70ce1 0x19bc2cd86f093f7)) (q (w 0x16c4f0806c9517 0xa8434f86b90062 0xb9c17488af075a 0x195437a405b8c26) (w 0xc42a2869f0c2a 0x27544ef406d915e 0x118443c806d0c16 0x72c56381811722)))) (q (q (q (w 0x118402d80af05fe 0xec2036c1811722 0x22bc00b86890dc2 0x1a2630982e705d2) (w 0x277e0d6829511c5 0x278607c8a630735 0x2a2a531cbb70cdd 0x16c4c4802b0e52)) (q (w 0xbfc258860d0d12 0x3e4451883112a6 0x16e05789c90302 0x2d045d3860b14c5) (w 0x2c5c4bc46898302 0x12c403687a310d2 0x1c1415782330d12 0x27240c080f9068a))) (q (q (w 0x1b63be81bf015e 0x2bc0ea802d0d9d 0x1b402d4689802a 0x1c1443c89de80db) (w 0xbdc00a806d0622 0x60445180f900b6 0x2e545dd80af0f42 0x16e048873b1726)) (q (w 0x16c3d087d70e75 0x113a02dc7990122 0x1c1c25c406d8756 0x10b408842f78d22) (w 0xac07c46cf8856 0x21a416c89788e0b 0x262636c834c9147 0x105c01886a30dfd))))) (q (q (q (q (w 0x143c07c8071141a 0x16e02d87908d47 0x1434339859b17e9 0x21d443f866b04f6) (w 0x5c351466b8732 0x236a37fc81701f2 0x113c2238a810c1e 0x2a0407948db8b02)) (q (w 0x263c17582f101a6 0x2b9c2cf89b90222 0x1a9c26d88751336 0x1aac36286970d76) (w 0x167e337818109be 0x1bd435286550ba5 0x263e20b86fb0df2 0x195c1a786dd0ded))) (q (q (w 0x34a36ec6590caa 0x1a4407b81b5041e 0x10543f882750d76 0x19bc14b8bb70d2e) (w 0x2b4309860b0c1e 0xfa41fb8a0d088e 0x2e9c43a8b3d131e 0x1f5c28584db0a1e)) (q (w 0x9d659481810736 0x11141d687f101f1 0x27c436e47f18a9a 0xf1446d49df8c16) (w 0x263c1f483f7082a 0xa5c4fe86e70d4e 0xe644ef866f176e 0x2e9c59488750736)))) (q (q (q (w 0x60428584db0a1e 0x2a4506898e87d3 0xfa45d3850f1652 0x2f0a1f4c18110ea) (w 0x1fc220ac4b11336 0x1954296867109be 0x282c2214415882a 0xa6c2c0898c8fe3)) (q (w 0x239211ac235047a 0x8d407887098e12 0x19cc30586550cae 0xa9c3ec40f18ce2) (w 0xfa425886dc846b 0xd3c258859e8dbb 0x137c35586db07d2 0xaf415a86dd0ce2))) (q (q (w 0xfa22cfc7d7147e 0xfa63ac859f0966 0xfa43ac82b7147d 0xfa6048805b0e76) (w 0x1e6a2cfc64f0f49 0x1d841cc86dd83d6 0x9d23ecc73b0302 0x8543d242758452)) (q (w 0x1e8c3358414842b 0xacc13d8275118e 0xcdc51d839b10ea 0x1f6439d81810732) (w 0x16c3b783e90452 0x38423942758122 0x7ec5e543e98876 0x19ae0568704882b)))))) (q (q (q (q (q (w 0x19a41c9843f04e9 0xe4c048873a84eb 0x1f6600e844e8e0b 0xe62382c6690e09) (w 0x1c140c081bf0f36 0x1a74018427584ea 0x16c13a876e8d3b 0x16e3348393087e)) (q (w 0x19ba13ac1e910bd 0x1a9a382c97d139e 0xa5c3dc485f82fa 0x16e02d87a090eb) (w 0x2b6a46dc3590f0d 0xf0c455498d83d6 0x194406e895b063e 0x20562cb88149157))) (q (q (w 0x20524adc48317bd 0x15841e5848d0086 0xd240bc8b64931f 0x273e4c7805a9337) (w 0xe324efc5b710fd 0x3643cb49f18442 0x12343fa81030212 0x17602e8184941b)) (q (w 0x61608382170fe9 0x41a51fc03d0211 0xb2c3fa8a6381b6 0x1234124824d053e) (w 0x262a124c5970086 0x65c084498b8c9a 0x41406e83ca9517 0x2b9e2468043102a)))) (q (q (q (w 0x165c1658ad500d1 0x37c08a809695ab 0x2b5410b824481bf 0xc62574c5970596) (w 0x2bd64f583990292 0xfd2596c1470f85 0x131459ecbef0cca 0x199c59e4b4f897a)) (q (w 0x2d9602a804f10a2 0x4ea5b4c01d0e51 0x257a5b9c119169e 0x524364495f82da) (w 0x2e9e19981389723 0x21a42ec43d10b9 0x74444c40338066 0xb8c4b64bb7856e))) (q (q (w 0x217e0b6885e9773 0x19c244ec6511139 0x22f43cf4bc395ea 0x1c2630587089797) (w 0x2a2a5f7c6550cae 0x2f448a4a8b8086 0x279c248880897f3 0x2ffe1ac830297f7)) (q (w 0x2a2a600c76103d6 0x2cb44904a8b891a 0x2cb658d83990f8a 0x300e0ba80a901e5) (w 0x29a2602ca0b0625 0x2da417e4a6982ea 0xba417e412d825a 0x1132604c0a3180f))))) (q (q (q (q (w 0xa8c0dd444d8c1e 0x302e1af8b588377 0x18ca5c2c43f1709 0xe4c5cf46338c9e) (w 0x9d63178274973f 0x15da1f4c65107d1 0x67c557457789f6 0x2e5e2c28b96981b)) (q (w 0x2cf2229c62d08a5 0xd745a74b3d86ba 0x23b627d88ec969f 0x2dca2bfc57f17d9) (w 0x193c1524b7386ba 0x250e1ae8942854b 0x2a2246ec62d11b9 0x4dc09a4a89818e))) (q (q (w 0x4de320894e826b 0x15fa4a7c6451789 0x2dc5a6457f8c86 0xbe617c87c2969b) (w 0xe641cb80731721 0x52c43783128f87 0x18341894b91829a 0x1b245e2c14713b2)) (q (w 0x161e070858697db 0x52e0a5808f1655 0x303e3cf80dd0e75 0x19bc2eb85a110e1) (w 0x25c31188289823 0x8f40bc802e9827 0x2b7c0e882b716fe 0x2832017c5810a56)))) (q (q (q (w 0x10ac5f44a0d86fa 0x1a442e78721038a 0x28343c389b90cde 0x14ac3508adf005e) (w 0x160402d87a30e92 0x29145f44c158c6a 0x1d24350802f06b2 0x195432b87870f46)) (q (w 0x1d2a017cc150cb2 0x140c5e1435986b6 0xbc350c63500b6 0x19645068786805f) (w 0x18d402d802f182b 0x2f845368760805f 0x1d82536c02f0c5e 0x2b8c3c34c1797c2))) (q (q (w 0x1a8432c8c198e96 0xbe017862f14da 0x16a350c4831155 0x2882455c635141a) (w 0x13843cf4a6d866e 0x173c2698be90d42 0xc0c3378671037e 0x1e1c3d189870a56)) (q (w 0x29b419b805b1156 0xbc60a86350b02 0x273a017c63500b6 0x1d6431a805b12b6) (w 0xc7a017c73b005e 0x1a8606a80df13e2 0x305a455c1fd0611 0x2b7c34849cf93b6))))))) (q (q (q (q (q (q (w 0x304430882f105e6 0x1d240b580610e4a 0xcf44f58be30732 0x160c50687870cb2) (w 0x18d402d89cf0f46 0x21e434d47498f4a 0x138c27088050736 0x3fc05e8c0f145a)) (q (w 0xadc4e8823d0052 0x16c3a581970a06 0x2c7a34dc5830c6a 0x1a6c3b08b4b16e6) (w 0x18bc18187a3037e 0x1d2c0cb8ae306b6 0x3a34dc63500b6 0x7940fb861d0d42))) (q (q (w 0x261c3b08b7115b6 0x1d243a5869b0f0e 0x19a41c987a50c9e 0xf442c469b8e76) (w 0x193c07e821b12c6 0x131c25f8b3c8c9f 0xe41dd8a24898f 0x9400746a18b22)) (q (w 0xb042aa8633004b 0x41a319c5370b0a 0x1fd4034803d11fa 0x1d261bf837d0596) (w 0x280a3fac18f1565 0x14e42ab48598b2a 0x258e59087608aaf 0x18aa382c6410e09)))) (q (q (q (w 0x17142aa49cf8cce 0x13c5d3897a93e3 0x18bc0f988e8941b 0x2ace17588d891d3) (w 0x3ca56dc5ad0669 0x2c52571c09b011e 0x7c5014b1f8c52 0xf8c1ee8081008a)) (q (w 0xecc1fa4081876e 0x16540f98a028767 0x84410788e2974f 0x2aaa5f4c3110626) (w 0x10c41e4aab83aa 0x1afc05d8aaa9823 0xbc34d40bb83aa 0x24402d87348d37))) (q (q (w 0x2aae31a86690726 0x1e942c680fd0e91 0x1dbc34d802f0eb2 0x1d642cb874881fb) (w 0x163607e848d0d7e 0xe3400789011619 0x1e0c15280d901aa 0x1a6c01787a50eb2)) (q (w 0xa963b786690726 0x16341528b7d0f0d 0x1e92152c73b1556 0xbc34d87590c9e) (w 0xfd2017c76f0e76 0x131438187e9080e 0x4e40a0811d022e 0x2d2c5b9800f00a6))))) (q (q (q (q (w 0x1d2c3b0819706ba 0x193c573438d9552 0x2aac017838d0eb2 0x1d62017c2a50e76) (w 0x1dbc34d874b1516 0x18fc33744079556 0x2eec1cb87870cb2 0x140c1c9802f080e)) (q (w 0xa9439d86351556 0xa962cb85fc805f 0x253a203c0b51085 0x12a446480b31416) (w 0x163609b851f0f3e 0x19c433986550bad 0x107c392858d09a6 0x5ac03086a7091a))) (q (q (w 0x2f8c4f5839902ce 0x18d43be814f0f4a 0x1a441d688768b1b 0x1c94065846b0bae) (w 0x17e403089150b6e 0x1b9c15782b5078e 0x138c09489fd0736 0x134c4c5879f0852)) (q (w 0x2f8c33786710b9a 0x18d42c187a50b16 0x1e7c5fb87c08197 0x8141cd887b0456) (w 0xc4409480bd0406 0x183430586550626 0x160c3d2858b0196 0x1634246841f0c6a)))) (q (q (q (w 0x32e31a877d029e 0x27ac1cc8bc50631 0x18d40a7422b8c6a 0x1b2c02e839a8633) (w 0x138c34a89830dde 0xe343c5405d89c2 0xe6c43c8bec871b 0x74415b89a3047a)) (q (w 0x172271c5830c6a 0x22f41fa83ab0b32 0x1e7c25484bd098a 0x140c269813712c2) (w 0x12343a581970f4a 0xd3c104870080bb 0x21bc32a86590622 0x8ac271805d0ce2))) (q (q (w 0x18d41c683190a06 0x119429e83f480bb 0x258405e84bd098a 0x196426983130f0e) (w 0x17433786730c1a 0xc643a58197091a 0x18d42c180cb0efa 0x1df202ec73b1556)) (q (w 0x21343d940cb805e 0x165c02182491292 0x4de157898f091a 0xeb42148a0b0c29) (w 0xfac296887709ca 0x18d433881370bae 0x16ec2a341378a06 0x9263048a650756)))))) (q (q (q (q (q (w 0x1c9412481370cdd 0x1aac03086a70e22 0xe643b782b302d6 0xd244cd8b2d072e) (w 0x2fac3dc40618c6a 0xe5c1cc817902d6 0xd1c3b741378c6a 0x4dc19b8b5902d7)) (q (w 0x1863ac80610ec2 0x28942b681f10efd 0x10c40a824b049a 0x1e943b7848d083e) (w 0xd241cb82af0eb2 0x207a09bc349127a 0xea43cf88bd0256 0x10c40a8a250792))) (q (q (w 0xe643ac87a5091a 0x1d64600876e8257 0x4ac19e83470f0e 0x1842bd857d026e) (w 0xc6c4c6876080c3 0x1d2c596876f178a 0x140c3ac86350732 0x2a2c41e873e8257)) (q (w 0x1ada09bc0430b2e 0x78400789030952 0xc1c181861d03e2 0xd1419d88490f0e) (w 0x18d43a5833704e6 0x15dc05e885682f3 0x1d2c09b80430ede 0x184095875902f2)))) (q (q (q (w 0xbc02e873b1556 0xbe3cc87a30196 0x17620f85970bf1 0xc02030c5971821) (w 0x612065c0b703b2 0xb2c007824b01aa 0x1a8402187f50426 0x1e7a095c593091a)) (q (w 0x1f0c0a38a2d12b6 0x4de1cc85030d92 0x4b605a812d0ce9 0xacc09b874701fa) (w 0x2aac1cb83990576 0x2f6c3b740fd8e76 0xbc07e877d165a 0x231c3b740fd8c6a))) (q (q (w 0x1d1c092812d06ce 0xe640a482b30636 0x1e1c32c8671072e 0x140c1c9827301fa) (w 0x3f631a802f1556 0x1df43b7820314fd 0x10c09580611032 0x2aac07e876105a6)) (q (w 0x1d62030c73b005e 0x228a07ec061176a 0x1a6c3c3876f1112 0x2f0c3be886f0cb2) (w 0x140c3a5822b15ea 0x1843ac86351556 0x3f43b0802f162e 0x53c34d877c8257))))) (q (q (q (q (w 0x4b631a89db0f4a 0x4b43b786bf0255 0x1843ac80fd0ec2 0xcdc4634061805e) (w 0xcdc52340fd8eb2 0x1344561412b9782 0x23a43ac412d8c4a 0x66c57641378e96)) (q (w 0x12a43be811910d2 0x7ec46f8831001e 0x2bc5a58337037e 0x1e7c25487aa8293) (w 0x207c227800f167a 0x25441d483bb076a 0x2bc0a48b4b0b22 0x18d402d874b0ede))) (q (q (w 0x5ac5368849173e 0x166c50d414994da 0x2d0c33786710882 0x7544b38bef11be) (w 0x1e8c3b78583015e 0x52431a805b0a06 0xff41d682f6829f 0xbfc30982e7115e)) (q (w 0xfd20bcc0af11be 0xa24454826510ba 0x134c2488179037e 0x2cd40078089015e) (w 0x2d3c3388b4b05a6 0x2d2c1698b35001e 0x5e628180af17de 0x12e42968a730e0d)))) (q (q (q (w 0x2d041fe8a1b075a 0x2bc3388605115e 0x12f408e8667091e 0x1e8c5f781790e06) (w 0x1d643b780af1726 0x16c28183931092 0x53c0a483370c6a 0x2f220a7c16b173e)) (q (w 0x2cf20bcc05303ee 0x1e320c2cafd00aa 0x4fc09d8055009e 0x4640bc800e8427) (w 0x8ae5a58213022e 0x92657e8b6516e5 0x8ae0a783370455 0x3c13280530519))) (q (q (w 0xa365a583f51642 0x8ac25e84c5169e 0x18d40a7833700b6 0xbde08e82128457) (w 0x172418cc3f5097a 0xcdc02d822b0b82 0x1994585422b8c6a 0xe364f388748637)) (q (w 0xc0a115c22b0e95 0x199456d43eb8046 0x3c2c3879e88cb 0x285c1fa88c91672) (w 0xe3c09d84a9097a 0x15c03280630336 0x18d402d86690726 0xe6a1c7c761056e)))))))))) (w 0xe3c262813b02ce 0x16c2c182b703a2 0x5243d183370c6a 0x38f8ec2))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257818525302825),(1,1040453574143393942),(3,32038231518424479794610180),(16,1026937276964839561),(18,108312969625746),(23,1026937271796375576),(25,62870636594534725597626501),(29,1031438677166071941),(45,1008876143438897217),(46,1071986468787191977),(48,7821991491139132686360),(54,454914145604182036),(62,9224480056518695936215),(64,70126147119328881896915096),(65,1450145),(72,1144037463540572278),(73,382836206641291283),(74,119859250946199),(82,184665178854596613),(93,257522056647650137913568862232),(95,382823562593116179),(101,382838957232463877),(103,7969952807180618244249),(111,945856537733341331),(120,11601985120964804270721612645487399509050165239824),(126,125906228584488),(143,986391685037916307),(144,75565907353110006476275858),(148,382851052397142045),(149,1031426581396463677),(150,138005085724859),(154,4787195889158277701776605744422962),(155,1031427131152072732),(164,8449180789645257449497),(165,3173083200348500451344),(167,6641399870421721391129),(181,98960409075741),(185,184663529318678545),(188,71333560148281487013421189),(194,8117549279966917795987),(213,8117522257819062239384),(221,100067035119783),(239,1040434329870999715),(252,125906632220845),(265,8117414171978096681114),(266,92919941062758),(277,463041865420286391952852877337),(282,4848080273700389191806966281101452),(292,557139515535317968272617586835),(301,1153027620096893088),(314,1062977070777671843),(326,4787188469981076264241857754800274),(328,1153043565162791008),(336,216056316706820),(338,1153052360450637993),(352,1099008066954502308),(353,56826413392396192471875724),(354,106114751766686),(356,106114751733918),(357,11879653534),(379,8117553784117240635549),(380,35665710003088261942329365),(386,125906699329699),(391,3691298838),(395,56826413387887094682329232),(396,70730462401126666645905565),(397,1058449279075852442),(398,160950340949933194915419930640),(401,468400752277348360),(424,16443154532),(428,103916399665180),(433,106115556016156),(438,619040748924427585253996273818),(454,2251582694259652187147698866126864),(455,2085353816420278126893379139585393005131276313),(473,128657491927237),(476,27204004159657835187290116),(478,1053968221517553861),(479,8707894651364685750405),(489,454896551404675117),(496,1044949476048150661),(500,999917878961954963),(501,103366240870533),(502,490950639540076588),(508,53332622811168),(510,46734747738132),(515,382841706011459613),(522,8449455557607280443525),(536,1044928031409709095),(545,35665341045682191739256836),(550,445906946349367316),(553,8560320693827207323812),(555,9003002018649968648388),(556,120960776315076),(560,382835107532316680),(562,1067482316921069722),(565,486445941138989091),(568,999917878962077846),(571,1044961020786090153),(587,409874299294556180),(591,968391030021103769),(598,572010485097168925),(611,8154420250116200046739),(613,995412078834753689),(615,995415378645057565),(616,134155788370125),(619,572024230804987995),(622,53332152868895),(637,974901),(642,117112149811369),(666,103915995889692),(670,129205166456876),(672,14295670845),(683,1099007517265797284),(684,8707903660212067082409),(687,1062977070777794724),(689,8523427156191428927513),(697,1071984270166769830),(699,3691421718),(703,495452590638030889),(708,8523427186985137225864),(718,17114718310),(719,16577388646),(721,17248010336),(745,572024230805069871),(746,609136625549358428175966994597),(751,9445795944457926213807),(755,1837536273637007380),(768,8117490733720645378193),(769,6644228134),(771,1044953874094497928),(793,73753182900152591858458770),(821,382828510462550021),(825,8523726942),(826,382843355748802580),(827,1787962040972025885),(835,56628808704041),(836,210465826642909663278395498505),(837,213862125879372),(838,4353823444802960932889),(839,27202085455049552476389380),(840,218255339962372),(841,220454363217924),(842,220459195646028),(843,217706389553168),(844,224852409729028),(846,1747418646726123524),(849,240188176051341563911030865924),(850,213858098855952),(851,215507366297616),(852,544517586435451098012144985773925164531730),(853,220455168622608),(854,3187039),(855,224853215133712),(856,1098984424501321892),(857,26307510343),(858,3252501),(861,3252503),(864,3219739),(865,95118293147793),(867,3350811),(868,29015916919841163728584720),(870,7969714099903464398898),(871,10404346509172259651611),(872,98531808198624665865469990),(873,31435871632023758079074340),(874,3285297),(878,99517413531709),(879,423386199433338905),(881,3252549),(883,3252551),(884,3285319),(886,12953460894),(887,4095654622005155168302),(888,217710416576588),(889,35738087718957),(890,216061149134924),(891,224307486343244),(895,240188176051341563911299342356),(897,15906586797),(898,609136625549358389139276783671),(900,37178380095288521502457876),(901,986391133604241540),(905,9445795942808658911377),(908,3837377677625946963973),(912,4501537034272000925731),(913,1416263397510015110796392331549878651709440004),(916,218256615301124),(917,1031445275444158674),(918,792721505616273548),(926,14499618276828831719456),(929,837755296960454709),(930,55314739582013447204946053),(939,1026913077574344741),(943,837768498280669245),(948,810733699196231739),(956,14362787959),(957,117110539198492),(961,127005875314838),(962,756640475553046560),(966,7527118361618585698448),(969,117656267792479),(971,95668116070537),(973,12148047933),(974,15436791927),(979,950324398870159430),(982,64877830266918),(983,495453140528062505),(984,1040432131049070728),(986,99517145063570),(987,123706736386205),(988,1807988108998335512592),(989,9445804950009054306449),(990,11878801468),(991,3911115109376611991556),(994,32989040254996),(995,32989308690468),(996,1697253593662491852804),(997,1026915284316102803),(998,3984965149814423920681),(999,486445391383207977),(1000,9224480056518695936147),(1001,53330676514845),(1002,9445746397716004733073),(1003,53330676514841),(1004,414377897445457925),(1005,32989308690452),(1006,454896551270432809),(1007,1044928033423827089),(1008,1044961022799421613),(1009,56628540227625),(1010,126456052408487),(1011,454896551270432813),(1012,11879686302),(1013,270245118056177705),(1014,2393596711475411674345841403084816),(1015,71333560125763489279221905),(1016,118781315456459233040662532),(1017,75318694191126),(1019,1098999269854716051),(1020,1053966022695551133),(1021,9076798002144061595798),(1022,1004372544080232558),(1023,125907034874029),(1024,572010485164728352),(1025,100065961246871),(1026,3837377678728411848740),(1027,1098997070630109253),(1028,3911115109377417396240),(1029,9445804950007913652393),(1030,16443154516),(1031,117108257243272),(1032,117108324352147),(1033,56631627382820),(1035,436895897662758932),(1036,8449401514412490408072),(1037,7121258459103539544200),(1038,9408839395470833500310),(1039,47834460618772),(1040,125909316837529),(1041,70126110225840184721735812),(1042,1098999270056067285),(1043,102258675392541),(1044,1107986124452839568),(1045,12953542800),(1046,32040113293503725050495021),(1047,3691421734),(1048,30240126828564),(1049,1107986124989816982),(1050,1044961022799683748),(1051,1040450275608510614),(1052,499958389490360356),(1053,14462778834625250369558),(1055,1098981675319533731),(1056,9003074085041173471428),(1058,11476934800),(1059,125905692598408),(1060,98967589756989),(1061,1044931332160143496),(1062,1044931881915932808),(1063,1071984270166646947),(1064,9224218816399864447120),(1065,69827176439895),(1066,16845856894),(1068,1031443076219216036),(1069,17114292368),(1071,1765446791144415257),(1072,1098981125563719717),(1073,130857387352227),(1074,1062977070778040533),(1075,1044931882318635144),(1077,69822948237334),(1078,1040432130579218568),(1079,8523595827),(1080,571990141984718890),(1081,531476438915391510),(1084,4362215433),(1086,25993897523213369436422148),(1087,59380540940324),(1088,35738087759908),(1089,1040449725516931225),(1090,1062978720045375657),(1091,1099007517265797316),(1093,9076811514592278274246),(1094,1108014716520554694),(1095,8560320698775009304709),(1096,127008962683044),(1097,73752924596188818204934349),(1098,382838957232390169),(1099,3837386668332997222436),(1100,3800484172986323378212),(1101,127008962699430),(1102,118209782268057),(1103,32439150157865),(1104,9003056068993060470917),(1106,128655344099495),(1107,531457195314110505),(1108,7564011842069960360093),(1109,134155788001413),(1110,1153051260939010217),(1111,382851052867067929),(1112,73753182900152593737392292),(1113,1062975420302172324),(1114,1130533264211386532),(1115,3837377677627759034388),(1116,65287897906401483304542244),(1117,486445941273698372),(1118,50583374045252),(1119,35738154672153),(1120,35738087563289),(1121,118209782268051),(1122,3726688208735562776580),(1123,125906699329705),(1124,50583374045204),(1125,436884902009765917),(1126,572010484829167638),(1127,292766964148150304),(1128,531485236082286662),(1129,1153061708850094302),(1130,1153051260939010159),(1131,436899746758762521),(1132,47832447205401),(1133,103915996004396),(1134,1040457422501224629),(1135,414377898519330836),(1136,454893802491289620),(1137,16624427273292065200537604),(1138,67626139820052),(1139,3800475185030400983044),(1141,14295670948),(1142,30240126844950),(1143,35738087759892),(1144,125906699329669),(1145,436895897126084637),(1146,8449581680389763965081),(1147,140203236540614),(1148,1044931881915957401),(1149,8117414164280441512081),(1150,8560113505701406630024),(1151,11342758033),(1154,53330676391965),(1155,56826413396899792099238028),(1156,131403183644834),(1157,9224471039423098273975),(1158,4990007617582793082266799927664660),(1159,1098997070764351684),(1160,617050326306177060),(1161,129207650459860),(1162,531472590490353686),(1163,1724210330679367463498384385695748),(1164,62870636635070971071570060),(1165,7969961814378463568008),(1166,17114259600),(1167,414379000178581533),(1168,32989040255012),(1169,270246217769132073),(1170,12953510032),(1171,4706091024657616154098533720342646),(1172,1044956624082018502),(1173,9076793500193768792262),(1174,131400163344502),(1175,131407546130650),(1176,9445777922363506688176),(1177,824246703007883400),(1178,91817140215858),(1179,3837377677628765667349),(1180,1044953874766020617),(1181,454896551404675113),(1182,382838957366747165),(1183,9445881512850846253229),(1184,531457195313979417),(1185,56523702313132271911280787),(1186,56628540252201),(1187,1067476271821963476),(1189,972865490710093833),(1190,118757994471447),(1191,26296165943668815970828292),(1192,1044961020786090148),(1193,414377898519330841),(1194,1153052361323290800),(1195,1071986469458567338),(1196,118758598508697),(1198,8154384221869138354346),(1199,1783461189653897241),(1201,99516876472364),(1202,1153061707440685271),(1203,31435797935126603150729241),(1204,486445941139071012),(1205,1031417784297619619),(1206,382838957232504857),(1207,25993159635432724009992196),(1208,4353854987594887520281),(1209,1071984270166999255),(1210,4353927054535982620710),(1211,14295728309),(1212,71333523232275341860118673),(1213,56523776100114064710279313),(1214,69822948237350),(1215,1067410293070250020),(1216,16624242828369326241873924),(1218,38385571736285695195611140),(1219,35738087694377),(1220,14610109570293113913372),(1224,10404391516031340994578),(1225,50583239565331),(1226,3837107435809445978117),(1227,3800295016303744548899),(1228,436871705521192977),(1230,95668317429913),(1231,117110941851805),(1232,134153372082204),(1233,499956736397221924),(1234,463926291654434857),(1235,1837526928593756245),(1236,887266307975430180),(1237,69825498636347),(1238,9076834012795984167062),(1239,436895898602283033),(1240,83014805782536),(1241,16376045605),(1242,4501537032622934736915),(1243,185269991129092),(1244,4501537032622934810643),(1245,477431043960963088),(1246,486445391383273513),(1247,270245117720600596),(1248,4990047236500343923828957760905298),(1249,436896998315237401),(1250,36874451373274903599095827),(1251,1004367593928802326),(1252,53332421550100),(1253,12396648918378820665360),(1254,53332488216599),(1255,9076897086833690296507),(1256,481942341511651369),(1257,2474746156930573076588095393259541),(1258,572024230804987935),(1259,572022030372134943),(1260,572024230804463647),(1261,127008962420909),(1262,1062977070777917636),(1263,130299040931876),(1264,51083240936376629366824980),(1265,382841706414252057),(1266,125906229436562),(1267,427877700808679444),(1268,35736879570961),(1269,35738154819625),(1270,35738154688537),(1271,3984965149814021595204),(1272,9003056068993060806852),(1273,1153027619627049120),(1274,237713202667162534831567568912),(1275,436865108451442708),(1276,572024230268117079),(1277,69826908004443),(1279,6571802804619064137117142614302724),(1280,20273120522523690143943370477129580548),(1281,1044961022128595108),(1282,58827831795738),(1283,959369537115234468),(1284,47832447107097),(1285,216057726263300),(1286,465521978547403094127977668753),(1287,26295833830209098598187012),(1288,4353900032386247475235),(1289,436900847009046560),(1290,572022031244517414),(1291,31434469602905265302347797),(1292,1031423831544316036),(1294,32439150026777),(1295,53330676506653),(1296,15369470133),(1297,292756517445337105),(1299,100067638698036),(1300,12953509946),(1301,1153045214564941984),(1302,51682885672982),(1303,179777265418316),(1304,9445746397716005101728),(1305,3837125451857222836232),(1306,21103969179240051613313829231030075408),(1307,292170473846251037674535256068),(1308,106114550341785),(1309,53330676391953),(1310,534852968419283322555649523721),(1311,972870438983245969),(1312,38387896309802048309469220),(1313,12483289211),(1314,12617949221),(1315,125906699329709),(1316,125906699329580),(1317,454892702778163205),(1318,6973684464725441085481),(1319,495469239077949664570969906485410153136163),(1320,125906229436460),(1321,1062970472097415308),(1322,31435871722111143319453700),(1323,53330676514847),(1324,1098995421161226393),(1325,9445602263832808652945),(1326,572010485164728400),(1327,3062407236756957167620),(1328,1098997070630109317),(1329,7969961801734012739720),(1331,531476438915391558),(1332,35737684910105),(1333,134153036537893),(1334,15369412669),(1335,1144019870683611297),(1336,465521676315952699018382164108),(1338,3984965149811873849380),(1339,148568824678609120487421378564),(1340,270245117116522521),(1341,436884902009708561),(1342,609136625549358428172275081269),(1343,69822679785510),(1344,1769961385082691605),(1345,16624611794784794387357705),(1346,4990007617582793537179848369430674),(1347,16624242828372074685399044),(1348,436896994691325960),(1350,414379000178384921),(1351,842273747243344025),(1352,9408965512754617917662),(1353,1148555359906701527),(1354,88512363937812),(1355,8523427204578195865762),(1356,56825859922511189674950788),(1357,106114550341789),(1358,896281203341713493),(1359,1108014716520554662),(1360,1044941227764793508),(1361,15772475607),(1362,14647169687227289714692),(1363,3837377668281373466660),(1366,4353900032388126613551),(1367,761196308224721041),(1368,118757927362696),(1369,47832715681817),(1370,436895897461628957),(1371,3099395315890317836292),(1372,106115154452649),(1373,792726454156722215),(1374,3984965149813551693844),(1375,454892702174224403),(1376,47832447229977),(1377,16845996219),(1378,1031417234474549380),(1379,454910295165779973),(1380,105557210341405),(1381,954846687443263509),(1382,1026919682362613907),(1383,127005875265686),(1384,1108014716453175462),(1385,869295344739098761),(1386,95668854358174),(1387,1044931881915941017),(1388,1144045712898310318),(1390,114905475432540),(1391,3837377684775725506565),(1392,6346382558636177530924),(1393,238708374248824851),(1394,125908578640082),(1396,100616656683166),(1397,98967589724219),(1399,8560081978854747472005),(1400,128657693253660),(1401,134152566677650),(1403,75566165760667020611002522),(1404,135252212498591),(1405,129757741752473),(1407,999917328065290387),(1408,9076870068535265927331),(1409,1044941227764777105),(1410,9113754549483296104617),(1411,3579060193705750372372),(1412,53332622581777),(1414,134152566677637),(1415,842262201297494148),(1416,125908377051300),(1417,125908377051309),(1418,990910679573217461),(1419,15906676780),(1420,8117553784117240504460),(1421,69822679785494),(1422,463901001746030614),(1423,1022438076189417653),(1424,99517413499026),(1425,1472690273363501060),(1426,130307497607372),(1427,15906676954),(1428,53332488495121),(1429,25993897577256564964868112),(1431,8043627187986475761804),(1432,201763470950416),(1433,436871705521209361),(1435,454896551270391828),(1437,531454995149824019),(1438,8043699253277296402579),(1439,3837377677625947004933),(1440,414377900465627161),(1442,3984965149811403989012),(1443,465518653890705165458709717090),(1444,819710661075738644),(1445,102815948365981),(1446,1769961386357833749),(1447,8302030231502895423635),(1448,1031430429688012966),(1449,3837377660033761067016),(1450,572013781484757033),(1451,1067481769849749549),(1452,103366241132713),(1453,56628540153878),(1454,1842025578270933025),(1455,3837377677625946873861),(1456,1107986124788408467),(1457,3726467505962992566307),(1459,117112149655684),(1460,1787966988774432805),(1461,436884901003075613),(1462,117110606307492),(1463,2393460521748304015173008079585284),(1464,134152566710429),(1465,8301877101418111017107),(1466,1842001386934575125),(1467,179772432990212),(1468,15089724916209562255388),(1469,1044949476047913029),(1471,292758717542432797),(1472,128657692196892),(1473,125908847100117),(1474,121510733455388),(1475,382835108740366361),(1476,6936818032266821443724),(1477,8302034752697527656605),(1478,125908847091925),(1479,9076897086833958805714),(1480,572022027553333275),(1481,105563585749045),(1482,105564659490869),(1483,127008962683053),(1484,140204578652364),(1485,9408947490659057287334),(1486,819750800968704165),(1487,102266661511229),(1488,1148555359436939479),(1489,17114259514),(1490,17114292278),(1491,1031443076219314345),(1492,9445777922363506565265),(1493,9224480056518897189027),(1494,554663635604325655115828756631),(1495,123149664878617),(1496,1098999269653364935),(1497,94569274810417),(1499,3800484178484351311913),(1500,382838957366747161),(1501,105565599014965),(1502,436896998315434013),(1503,102258943959085),(1504,102266124640317),(1506,572022027553349663),(1507,4021768548372814381060),(1509,117653918883908),(1510,12617949268),(1511,459406196936425476),(1512,69826907979835),(1513,117110136447122),(1514,968376734759198867),(1515,761194658957279377),(1516,15369412772),(1517,15369412777),(1518,1108004267871117462),(1519,118761685704857),(1520,35737148137501),(1521,35736879603729),(1522,1787959292058550276),(1523,1031443076219535558),(1524,35667111955636213795389444),(1525,572022027553480751),(1527,4686026990258655297556),(1528,10256772556582583205911),(1529,1062977070777532549),(1530,490950639540117548),(1532,680108420758151238),(1533,2150170652287019151859979508678672),(1534,65289927174386122902151304),(1535,102816485244972),(1537,382841704400756758),(1538,1769979528433811460),(1539,32988905766931),(1540,46733271146515),(1541,106115020202153),(1542,869287647083937937),(1543,100615448084504),(1545,6752233495190165414032),(1548,134152565768220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481076,get4 s2481076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec19a85b300b9 0x17602b8ac307ea 0x4ec4288619060d 0x47c02e84c500a2) (w 0x16c18181e1001e 0x103c2e540518c6a 0x1443ac405d88ca 0x5240a7805d071e)) (q (w 0xcdc1f5822b066e 0x66c3c6438f829e 0xfae09f8139098a 0xcdc31a805b071e) (w 0x19bc4d189f4871f 0xe6c5f7816d01e2 0x74411e802d142e 0x16c2818583056e))) (q (q (w 0x1ed43cd40f18c6a 0x1e8c3b080f10eb2 0x53c0a4838f0232 0xf2a078c74b0456) (w 0x162c28d83df07d2 0x8ae20f85f90bf6 0x17ea1c7c041010d 0x138450043df8e06)) (q (w 0x1e7c2148805117a 0x2f4435877d01c2 0xfd42cc8957012e 0x12f4262828304fa) (w 0x10fc0d581390952 0x160c3c386590c6a 0x9f604481bf0eb2 0xa0c02a83c10455)))) (q (q (q (w 0x12f428c83de8457 0x1df420f822b027e 0x1143f482bd130a 0x59c0cd818b0736) (w 0xc0c59081f704fa 0xcdc02d843f01d2 0x19bc2e68bc1029e 0x1e1c32c867109a6)) (q (w 0x1d642c18b3f01e2 0x2d6431a81490f46 0x3c45e08337029e 0x9f63cd814e8457) (w 0x1a641d5871b0b79 0xbc44b485990a96 0x131409a83f50c22 0x4d608d808904e6))) (q (q (w 0x184420d89a90821 0x93c130833107ea 0x409987b70516 0x1fa42c18b3f026a) (w 0x46c08a87590e06 0x9f40df8b2103d6 0x1e1c32c822b0216 0x10fc0748bc10f46)) (q (w 0x52419b863500b6 0x3c63a580f1029e 0x19bc338883917f5 0x160c45b83ab1446) (w 0xfb42a441358c6a 0x4d430486550cae 0x8cc15a88b70756 0x5d407c83490736))))) (q (q (q (q (w 0x3c43d185830152 0x19c209ac7590292 0x53e31a866f071a 0xff434583ad0d39) (w 0x182c32a86570896 0x8a41cd8879029e 0x1e8c054817501f2 0x4d407883490292)) (q (w 0x4d60e6889481e3 0x52631a8bef1469 0x8ae178825510e1 0x2252127c8c50a95) (w 0x1bc230425596d2 0x95453b895f073a 0x25b433a82e7003a 0x3c43b780af112a))) (q (q (w 0xfcc2e0828c84ab 0x7ac454831916e6 0x142130c74b06b6 0x1ed408c83eb00ba) (w 0x4dc130830303e2 0xd6c0b3805b0452 0x18d41cc81750e96 0x25fc0bc405181e2)) (q (w 0xdfc2c181c50a5e 0x2dcc3be87a3001e 0x1a443f881f91696 0x217c3b0809d015a) (w 0x27ac15b814912be 0x1d2c1ad80510eb2 0xe5c039805b0a06 0xe640b6817502ce)))) (q (q (q (w 0x53a028c0f10c6a 0x2bc15a82b317de 0x5b4028876f04aa 0xe5c1cc807302ea) (w 0x18d4078805b0a06 0xbc44c8832a80a3 0x27405686910d82 0xa5c0a4895f10be)) (q (w 0x1e1c32c866f0ce2 0x1cc028805b0a06 0xe640b68175072e 0x1b7a028c0f10c6a) (w 0x7f4185405b89a6 0x3c6262860080bb 0x9a41fa87b700d2 0x18e4533413784ce))) (q (q (w 0x53e165838e8293 0x5e63db84c50fa9 0x258a036c4b100d9 0x9563ac8303056e) (w 0x1d2c130c4c50f41 0x704103899684cf 0x9f6215844884d3 0x17342f089750f49)) (q (w 0x18540d9832e8507 0xbc4273865d092a 0x1abc4fa8a810e2a 0x12a400041b38d4e) (w 0xc6619b8306851b 0x1e8a197ca87046d 0x1d2a095c5830256 0x272a1c6c33d16e2)))))) (q (q (q (q (q (w 0x2caa1c7c4e907fa 0x2dea1e0c0f31332 0x17741fa43df8052 0xfae2628a3087d3) (w 0x104633e85dd07ea 0x1122232c43915ed 0xcac08886cf0926 0x217c35786c10bce)) (q (w 0x304075829502fa 0xc444a08399072e 0x1246175863b0626 0x5741f5846507e9) (w 0xab42ee838b0f6e 0xe2e27886490cfa 0xfd2232c5970f75 0x421284bd127e))) (q (q (w 0x12f43ea40f181e2 0x12443c344118822 0x12463a5877d06b6 0x124e2e285910be9) (w 0xfac20884bd1731 0x1edc278867f0faa 0x1e7c48e864b175e 0x8fc5bd43eb870e)) (q (w 0x109418f844b0482 0x247405e80eb0786 0x1e840d98a2d0292 0x27b40be81810566) (w 0x10a40288399072e 0x1d841f583090c72 0x1d2c1ad878706ca 0xc1c24887590c96)))) (q (q (q (w 0xd943c38761130e 0x526183874b06b6 0x6ce08c8b4f0491 0x2a4a11fc06b0061) (w 0x13c43318b8b07d2 0x92633f89648483 0x1dbc05787c50ef9 0x25b41728ba286b7)) (q (w 0x6d21adc76f06b6 0xd9647385690b42 0xa720a4c14906b5 0xb943b9425184a2) (w 0x1974384429d85c6 0x1204239435b8cb6 0x207421c893087d3 0x2f412484810b2e))) (q (q (w 0xe1416584f11806 0x522124c85b084a 0x108c4564149917e 0x9040bc885a87d7) (w 0x2a4c2f2874b0716 0x22fc1c9867f09e2 0x1f5c3d081490c32 0x5e43fc85228483)) (q (w 0x2f4601874b0336 0x15f42b383c308f2 0x179421286370a56 0x247446987a50b9a) (w 0x19fc2788ba11526 0x187430c8617175e 0x52431787a30482 0x187430b83e88483))))) (q (q (q (q (w 0xe044f1878687d3 0x1dbc2bb877d0823 0x52427883e9017a 0x283a120cbaf0482) (w 0x8ee191823b0416 0x28aa191c3510edd 0x134c46484a9152a 0xd46064867f12e2)) (q (w 0x217c42d823f01ed 0xbac108869f0f0e 0x23641878b5b180a 0x271c33e42118192) (w 0x2b410887a50bc2 0x1de43be80c906a2 0x186430b867f0852 0x2ebc12081490f3e))) (q (q (w 0x8fe120879e8423 0x8ea120c3230291 0x2ab43ac839501de 0x271c33d8a0f08ca) (w 0xd6c3db87211456 0x247403588bf0e96 0xe041c387d70f0e 0x84433f84290a56)) (q (w 0x207c1d688c90952 0x8fc12086390afa 0x15a40d6881281df 0x197437a85d90756) (w 0x1a9c39087270cb6 0x10a40638a0f0d5e 0x8ee295857d0c72 0x234c51581790ff1)))) (q (q (q (w 0xe520bcc7b70cfe 0x271c075823b155a 0x1d2c48e806b02f2 0xe1c30b80510f0e) (w 0x10a42be852b0702 0x2a410881490c72 0x90411f80ef015a 0x299c1e188f681d7)) (q (w 0x19f426986390c36 0x185c30c867f0bc2 0x8fc0a480eb0f4a 0x842075c7d70f42) (w 0x105a075c0eb0822 0x128428040ef936e 0x5e625185008293 0x3ac108c0510f51))) (q (q (w 0x20741e7847881d7 0x113c1ef80f88477 0x90636f877c847f 0x4ea1a8c31901d5) (w 0x9b21adc13f00f2 0xd443b7426d9226 0x13c436f879e86a3 0x8ec3cf439589a6)) (q (w 0x9c25483a9117a 0x39402580350282 0x1874007838510b6 0xcdc30b83830f6e) (w 0x12f41ad423b8f6a 0x80c0de8333026e 0xfa43cf80c9061e 0x8ec18b806301ca))))))) (q (q (q (q (q (q (w 0x1edc30d80e90f6a 0xd443be83950706 0x2a42072c0eb066e 0x3408c83351212) (w 0xcdc3be839501ca 0xe0407583510c2e 0x1edc1688a0c81cb 0xe0c1c2813780d2)) (q (w 0x3940f580eb066e 0x160c50b844881cb 0x9543ac87a314be 0x4401181410952) (w 0x6fc035877d0012 0x8e07583370606 0x160c0b68b3f065d 0x9543ac87a30736))) (q (q (w 0x6e419a810b0126 0x6fc01181ff001a 0x1edc42d806b0606 0x18bc19b877d0706) (w 0xe0407580e506a2 0x6cc59083028047 0x8e01180eb066e 0x1e942c785e11601)) (q (w 0x1e8c13c827b10fe 0x14bc51b40e58ec2 0x9ec159854d0c22 0xea43b087a304f2) (w 0x440258035004e 0x18ec31787b5001e 0x1e840c0877d0736 0x2eb2008c06b01d6)))) (q (q (q (w 0x46404b833504da 0x10fc1c980e90022 0x39430e80eb066e 0x18bc30b838310b6) (w 0x1e840c0839b06a2 0xe6c5d9802301d6 0x4601187a10302 0x17c14a8a0909d1)) (q (w 0x251c285848f057e 0xccc109839b0952 0x25e44bd86d50d5a 0x1b6c36b806b05a2) (w 0x1e841a780690302 0x7ac1c183850efa 0xcdc028843f0452 0x8c190812501d6))) (q (q (w 0x110a011c01104e6 0x2cfc04489e917ca 0x160c36c83031642 0x1d643d1834f0c76) (w 0x4413980230efa 0xc8409280eb066e 0x1dbc1c083510c5e 0x20c40df81368023)) (q (w 0xcdc3be83850706 0x441c98b95015e 0x2782011c38101d6 0x20bc4188203037e) (w 0x6041c080af0efa 0x8e00880230f42 0x20c2013c9e90885 0x2bc27d802703a6))))) (q (q (q (q (w 0x8c3ac877d05c6 0xe2a008c3810022 0xbac46c879f0cfe 0x441c987870efa) (w 0x44432d83308047 0x1a4436086f50362 0x13a4056870f0e1a 0x2c2425884ab01f2)) (q (w 0xe6c0288b2910f2 0x8a43dc40358302 0xc4414a894104e6 0x12e31d878705d6) (w 0x12c3ac866b004d 0xc4c1cd80c1006a 0x6044a088d90622 0x18ec17580230f42))) (q (q (w 0x2f0409287870efa 0x2caa011c0eb0022 0x1b745e04027939a 0xd60758011173e) (w 0x24740cd82d901e1 0x3a401a87590cfe 0x8c5e08337087e 0xe3a01ac01101d6)) (q (w 0x1a9421687110df2 0x12e4e483c10d56 0x1bec3488a050e79 0x12c428684170dfa) (w 0x12c05f89cd13ce 0x19ac4f480510296 0x604079839b056a 0x1b842f389fe8097)))) (q (q (q (w 0x283c1fe86a50d5e 0x10a431c881f018e 0x19ac4f480f30096 0x12e0c0839b056a) (w 0x6a42db81bf0fdd 0x6ac4628547049e 0x12c425584450286 0x10fc0138b2b0952)) (q (w 0x14bc5278b62804f 0x1c5c15082f108d6 0x93a028c6a50d4e 0x17e25884ab088a) (w 0x1a4412c82f10369 0x105c2a486fd17ea 0x111c26c83f7118a 0x14402f850b0a1e))) (q (q (w 0x274119822f126e 0x1c5c40285bc80a3 0x1a940e2846b0cb6 0x18e45448a0f0e42) (w 0x14407b80270852 0x12c04e8a470f46 0x27a433582af056a 0x2d643ac812b0736)) (q (w 0x3a401a87a10302 0x2f0413983370726 0x3ac5cf8023061a 0x1e7a008c0110f0e) (w 0x19fc3a580c90492 0x1df43a58c030022 0x12cc37f40238022 0x8a401187a1004f)))))) (q (q (q (q (q (w 0x443a580a902ea 0x1e7c54987a08047 0x260406489af0506 0x2cfc0b98c0314be) (w 0x1d640fc87a30b06 0x1dbc3be863b0046 0x1d2c1a487610152 0x4407583931726)) (q (w 0xcf43a540238702 0x3ac00880230f0e 0x1e1c1c680ea8023 0x18643318b9f1782) (w 0x1d02008c0eb0022 0x1d72011c349068a 0x842011c02315c2 0x77455240118022))) (q (q (w 0x12e1de89f0806b 0x165c0f783b712a1 0x27625f8b1880a3 0x1e6205fc0c90f3d) (w 0x2cc42ec40c78022 0x3ae0ea823c81cb 0x3c60d08a390121 0x2242088c5910c0d)) (q (w 0x39c606412b93ca 0xfcc2e541378012 0x191c5cd414b87de 0xca414c866e8353) (w 0x6c60548b068357 0x6ce0bd83490739 0xb940ed833f05f5 0xcac0a686708373)))) (q (q (q (w 0x7e621185fc829b 0x2c1a108cbc70a95 0x1964337422f814e 0x8ee1a28b368467) (w 0x21642ca888f1589 0x6bc04680068493 0x21c4195866f0b42 0xe9a003c1ab0032)) (q (w 0x67c415408d833e 0x18c44554255874e 0x10ec06b847484b3 0x9e62ca8bf284db) (w 0x11bc44584f70121 0x412048c4fb0872 0x9ee021847f01ba 0x301a141c5371161))) (q (q (w 0x176c2fb42958136 0x1dc11e42998b16 0x1de0bf802d0a1e 0x2f3a056c0ad116d) (w 0x5fe23484670186 0x26b215ac0530281 0xe9a15fc00d01aa 0x12cc46b42d19572)) (q (w 0x1a2c2e984e8862f 0xec437086ad0d4a 0x1c4062801707ee 0x2724472850b062e) (w 0x2a407c80f3102e 0x3ca197c4b30c76 0x21a0b4c0c502d2 0x16444324331803e))))) (q (q (q (q (w 0xc7653d831c867b 0xd3e219847f08b5 0x165c2fe8ad907d5 0x20aa1a8c42300ca) (w 0xe361d3838b85c2 0xb561d382d51055 0x23d21c7c4851235 0x7ec2ae43958916)) (q (w 0x1e32c80068763 0x292a030c01100c1 0x268c33743bd8156 0x8dc03782388783) (w 0x51e0a3839880df 0x1e921e7c5bf0be9 0x1ec43d243e98b0a 0x10462b085e887d7))) (q (q (w 0x1e921e5c5610795 0x15bc3d244258a6e 0x11962ba87a4888b 0x1e9223cc5710f49) (w 0x15e43d2448f8ae6 0x89e2b082268923 0x1f92112c5610449 0x162c3d244ab8ac2)) (q (w 0x12fe2c787a48973 0x1e92262c64d0f49 0x86c3d244d98c8e 0x138629f87a48437) (w 0x1e92271c5db0f49 0xf243d244e58bc6 0x87e10f87a48793 0x1e9210cc2190f49)))) (q (q (q (w 0x8743d242218442 0x139e41b87a4843b 0x1e9227bc89b0f49 0x15643d245199122) (w 0x14be2b187a48a37 0x1e9229bc84f0f49 0xb043d2453f90c6 0x152e4e087a48583)) (q (w 0x1e922a6ca9f0f49 0x2a5c3d245599546 0x158e4b987a48abb 0x1e922b3ca7d0f49) (w 0x2b443d2456993b6 0x15be44187a48adb 0x1e922b8c9270f49 0xc3d241df83be))) (q (q (w 0x15ce5cb87a48007 0x1e922bac7830f49 0x21b43d245799082 0x161e2b0879c8b0b) (w 0x1e922c5cacf0f49 0x16243d2458d8baa 0x163e46e87a48b13 0x1e922ccc6330f49)) (q (w 0x1c143d2459b911a 0x6a60d487a48b43 0x1e92095c12b0f49 0xa643d242838506) (w 0xafe2b082be8533 0x11d21a8c56106a1 0x11f40404475950a 0x15862c086d28103)))))))) (q (q (q (q (q (q (q (w 0x11ba2dec0a713ed 0x2764285446f88fa 0xd2c4df45cb89be 0x17561e28a108ba7) (w 0x18aa14fc29f0445 0x4822edc433098a 0x48600682631696 0xb122f0c2db1231)) (q (w 0xb5616a8255031a 0x21aa2f1c92d0a6d 0x51c17c45e78192 0xbe61a58b36828f) (w 0xfac18f80291361 0xbea2f4c21b0b3e 0x922300c2e50682 0x11f427342498916))) (q (q (w 0x181e2ce867c8c0b 0x402304c47f17bd 0xf241364101807e 0xe6c094839684db) (w 0x10dc4f284528253 0x280c229845e8c67 0xf2a229c62d076e 0xedc3168395121e)) (q (w 0x86c47f8924872b 0x12462e684908c7f 0x78410a84bf1541 0x191e2c8883483c3) (w 0xc4a326c59715ad 0x13ec49082fd028e 0x214409d414785c6 0xd7c183435b86b6)))) (q (q (q (w 0xd5416a464f8c62 0x2754429887c85ab 0x1f1430682e7002a 0x5dc17e80f90602) (w 0xa5427d85bd014e 0x196e16e88f8802b 0x198e26283c908c9 0x1e82243c4870f41)) (q (w 0x1a0c3d0419d833a 0x122624487a08ccb 0x1e82335c6850f41 0x65c3d0419b8336) (w 0x130e26187a0832f 0x1e82260c4c10f41 0x13c43d0441b8836 0x13b627687a089e3))) (q (q (w 0x1e82277c4ef0f41 0x13cc3d044f589ea 0x144628887a089e7 0x1e8220fc41f0f41) (w 0x145c3d044218842 0x144e28987a08a2f 0x1e8228ac5150f41 0x12043d0448d891a)) (q (w 0x120e24187a08903 0x1e8223dc47b0f41 0x12ec3d041a38346 0x12f625e87a08977) (w 0x1e82275c4eb0f41 0x63c3d041918322 0x62e0c587a0831f 0x1e820d2c1a50f41))))) (q (q (q (q (w 0x149c3d041a18342 0x147628e87a08a4f 0x1e82290c5210f41 0x147c3d045238a46) (w 0x149629287a08a3f 0x13f227fc50309fd 0x140c26444fd8a06 0x133628184cc8993)) (q (w 0x3c223bc59308ed 0xd141e940f180ca 0x106620c84928a07 0x8ca249c64117a1) (w 0x67c2f042338c82 0x9b6242826c8bc3 0x53a32dc5970cb5 0x122c1ca414f80c6))) (q (q (w 0x19d63208b90872b 0x532025c3ef0095 0x19640d5414d8cb2 0xfbe3218be88357) (w 0xd92197c177065d 0x68c2934005800a 0x13942fe4365891a 0x694321c0690dda)) (q (w 0x56628e852702b2 0xf941f1840307e9 0x19fe20f85fe8807 0x21629080850a39) (w 0x2192341c3c908dd 0x163a342c3e9084a 0x130428e458f890e 0x1bb4498468b8836)))) (q (q (q (w 0x40c29381630976 0xf7234cc41f0346 0x13ac1e485590766 0xeca34dc41f090e) (w 0x13141e485591256 0x1e5c21083e48d3b 0x1a8624284f300d2 0x1a961e4848107b9)) (q (w 0x1ab621081a50a49 0xb12250c4a1171d 0x147a357c3a706ea 0x69449246b789de) (w 0x1b0620d85268d7f 0x25ba112c1b70449 0x25f443589ab040a 0xc7c1b982248d97))) (q (q (w 0x1ee03d85f8863f 0x1bc2367c4bb07e9 0x1a0a1d7c3af0dc6 0x181a341c4c50866) (w 0x138c1e7460789b2 0x1b4e2cf862a879f 0xf2423784b90d35 0x204a237c433098a)) (q (w 0x12ec395469b900e 0x64432146d5886a 0x82321c66b034a 0x1a9429383e51252) (w 0x12e424083c90c86 0x63c35b46d7883e 0x8741fa87971256 0x13dc2ae83e5076a)))))) (q (q (q (q (q (w 0x156426283c90d4a 0x87625c848d083e 0x41c352c03f1249 0xfd235bc0dd0346) (w 0xedc36a84d1110e 0x1a8236dc4250c5a 0x13dc1e484710442 0x87610e848d01ba)) (q (w 0xd6e333811d06b5 0x17f2238c71f0bad 0x10412345d78596 0x19fe2cb867e8083) (w 0x1a2350c41f07c9 0x17ea36ec191034a 0x120428e46df8fd2 0x13141e4892a8dc3))) (q (q (w 0x8d611a828a8dc7 0xa3c14480791089 0x1bf616988ac8df3 0x436086810f0f7d) (w 0x43e49281a505a1 0x8f21f7c06b07dd 0xb7c1a846ff947a 0x644279852485bf)) (q (w 0x13ce4dd850e86a3 0x1a2303c4ed0c0d 0x3542c4419b8336 0x6434845758aea) (w 0xa5414981af12be 0xe5c1cc888111de 0x6be19c82e50652 0xa5600e801b0601)))) (q (q (q (w 0x3545eb80df00d1 0xca631788aa81bf 0x2cc49b81c90f7d 0x111c227842b085a) (w 0x12fc10d854c8673 0x86c57c85848b13 0x1c0610c884a8b0b 0xe3c06e80f11051)) (q (w 0x1c1e33589f28e0b 0x20d22abc1f30aad 0x2bc41847098b2a 0x65c24685268e23) (w 0x2d4c4a583148e2b 0x75c4ca431585c6 0xeb42268ade8e2f 0x814150444d8166))) (q (q (w 0x282c60283110182 0x238c37385d48e37 0x175606480c50d2e 0x1c7e0e980ab1061) (w 0x11c2087c66b021d 0x195423383c70dce 0x136c42986730c16 0x1d603a850688e3)) (q (w 0x182c233856508e1 0x19cc43783110536 0x119e26d863b10a6 0x42207ec0fd1091) (w 0x142a238c0430916 0x1e9c5d8407580ea 0x107c2fa45658786 0x171e1f485c70ce7))))) (q (q (q (q (w 0x148a392c48d12b1 0x2de437b47278c86 0x1cf60b285008e57 0x121c39fc41f0a4d) (w 0x12f427183f48e8f 0x854331426184c2 0x64c4a1421589c2 0x1d2642d8383070a)) (q (w 0xace15d82b30d2d 0x71e0e38691072e 0xaee1a2888114ae 0x63e0d0818f00d1) (w 0x2aea229c59508a5 0x28e407f475d807a 0xb2447e477386e6 0x1dce2cb877301b2))) (q (q (w 0x1dca3bcc3770f51 0xdc577477395a6 0x10ec10b80de806f 0x2d8400740df913a) (w 0x10ee20583f4842f 0x3fa3a0cbd70e81 0xe043a084fb01e2 0xdfc1be8069007a)) (q (w 0x211c01740f181ba 0x4941a380230ee2 0x1a401e827b01e2 0x3a41c0837d06fe) (w 0x37c3a2800e8047 0x1d9c3af874301bf 0x194406e88330046 0x3c65d187a88047)))) (q (q (q (w 0x8c4638977005e 0x1d82011c33701d2 0x37c3af427b96b2 0xc8419d827b0ed2) (w 0x194406e88330046 0x1dcc3c84023866e 0x41a011c02301bf 0x41a0d0c03d0342)) (q (w 0x41e3cf80dd0086 0x59c06f80230731 0x1e7c242879f020e 0xc9c306832c8047) (w 0x123435040df8526 0x54c60941078086 0x2dc43a6427b80c6 0x1e244c38a1f0ec6))) (q (q (w 0x1843cc42938eb6 0xc1c14983370643 0xdfc0ae80970c3a 0x9ec081848d0916) (w 0x1ea20aec38901b2 0x2864017427b8712 0x3fc08180390916 0x57406c80e90612)) (q (w 0xba0abc15704f6 0x55c0aec6310c5e 0x6a20abc0e904f6 0x1932149c57b0b02) (w 0x165c083432785a6 0x56e0ad84a6820f 0xb7a0a7c423029d 0x93216fc9250742))))))) (q (q (q (q (q (q (w 0x136c2a5424d8b2a 0x14ec384432d8852 0x85625f82148677 0x5f453b868f01bd) (w 0x6bc32e8399072e 0xbf404d80ab14d2 0x2f1a06fc9ed05ca 0x29d417382e9052a)) (q (w 0x157a0bec2fb154e 0x11ec22b4295962e 0xe26335867e85d3 0xfe246803f0211) (w 0xbea22bc797071d 0xbbc4da454b866e 0x107c24685248cbb 0x16e02d82908cff))) (q (q (w 0x4e00980190471 0x6621283e90ab5 0x3fc148c0bd0aed 0xbe008802e8aef) (w 0x1a4405c81ad1101 0x111c224801b0116 0x1a5c35a86bb17e2 0x2e60088b29139a)) (q (w 0x5420d6c0430499 0x316062867509be 0xa845a687d91061 0x121c36a424d9326) (w 0x10cc23d845a8d43 0xedc1f485788d6b 0x1d063188a608dab 0x26941e2871b0dc9)))) (q (q (q (w 0x5dc052871b8c76 0x10dc21980e68e87 0x12340d1810881cf 0x3160b780c48e8b) (w 0x44a0b7c21911f1 0x1b1c1928ae3028a 0x5163df86f70126 0xcbc47083bd0d45)) (q (w 0x5dc25980af05c6 0x1a8e19f87da864b 0x1daa363c6590b41 0x1a3a37bc76508ce) (w 0xbec047849503b2 0xcac115867113ae 0xcfc17184fb10d6 0x1f3c3a7408f8cb2))) (q (q (w 0xcfe23387368457 0x66a0f1c1e30675 0x60c353418b8316 0x16ec37a418382e2) (w 0xd543c3419b8b72 0xbe605382f88677 0x1d8224aca1d0f0d 0xb5c3b0435586aa)) (q (w 0x1a3e543830e85af 0xa521d8c3b10ec1 0x1ba436846a7837e 0x21f435e8533040e) (w 0x63c29240d381a6 0x1b4613383f48a67 0x1d82374c84d044d 0x138400746f583de))))) (q (q (q (q (w 0x1d363f087608e6f 0x10ea39cc0110e71 0x1d6e5728b83086a 0x1b6a0f3c1e70ec1) (w 0x13bc37646db890e 0x19ac32185ff0a46 0xd9620f83648ebf 0x1e7a07ac0c901e9)) (q (w 0x80c2bd84250cc6 0xb842fc4663841a 0x160c33187a28ec7 0x2a640f48b0e8cc7) (w 0x1f845e0805d0616 0x17619b876f0646 0x1ac02e894d1635 0xe6c0cb8bc50d92))) (q (q (w 0x10a403081290e96 0x123436d87990f22 0x1cec3d484670cd6 0x160c31d82310412) (w 0x80c2bd81a90cc6 0x1c52094c20d084a 0x2e545c985c704c2 0x1e6420f879100c2)) (q (w 0x126448f86d08463 0x190c1b285250952 0xf3c3cc848d0462 0x12642924231883e) (w 0x107c246864306ca 0x1d2c25e871484c3 0x9843c880610692 0x1f84268876107ea)))) (q (q (q (w 0xf3c118876f0646 0x119c36d841f0f32 0x4a4212873b0f52 0x15ec0d486630b06) (w 0x4a610684250406 0x1b4202dc05b0f31 0x171e3a58231897a 0x16c25488c90152)) (q (w 0xf3c00887910c86 0x119c36d841f0f32 0x15ec0d486630f52 0x4a410684250406) (w 0x1b26008879080b7 0x119c33586db0f32 0x6a4094805b0f52 0x1094331857b0406))) (q (q (w 0x2a0441d405b841a 0x160c3d141298192 0x54202dc05b0353 0x137c4e68675178a) (w 0x16540f78ad682a3 0x198e2c98b0483df 0x94e2e882530b49 0x2342299c41f0a65)) (q (w 0xfa445045a58c6e 0x18c42ed45d183fa 0x1b6e25c85628ceb 0x190a16fc2df0c7d) (w 0x1852321c41f0972 0x2dc38c471585d6 0x19bc1018490816f 0x173450a449192fa)))))) (q (q (q (q (q (w 0x131423285630406 0x16043d747698792 0xc8c183876e8ed7 0x1e7c5c687988ee3) (w 0x192632487a88eff 0x2edc40988610ec1 0x107c2c885fe8f07 0x1c1e38387608f13)) (q (w 0xae4072478b8346 0x1c3c274807481cb 0x2fc435e86bb0d56 0x1aae46489c90892) (w 0x20ba143c2870ec1 0x97c3b0429b8536 0xff400e814484bf 0x2bc30586550896))) (q (q (w 0x5160f98b10803b 0x20aa192c4670649 0xac15043ef87de 0xf1c09486e501ea) (w 0x236448a82ed05de 0x3241e240f58192 0x1b94301830f0ad6 0x2cec0e781c10542)) (q (w 0x17545ad4129841a 0x8e403789a30056 0x8342c0876b0252 0x82c128402b8c76) (w 0x28ca094c9a30562 0x13744a741c1805a 0x9461af8760839f 0x1d82158c35d0ec1)))) (q (q (q (w 0xb4c3b041eb83d6 0x9fe13f876085a7 0x1d820fdc1fb0ec1 0x7943b041f783ee) (w 0x7b60f6876083cb 0x1d82140c2810ec1 0x17043b0435d8b92 0xda6139836886bf)) (q (w 0x1d821b3c27306cd 0xa243b0428f851e 0x15602a87608513 0x9ba145c28b0ec1) (w 0x9cc135426f84e6 0x15e139805684d7 0x1d820ffc27303fd 0x98c3b042cf859e))) (q (q (w 0x14e029876084c7 0x1d821e3c5c30ec1 0x9943b04285850a 0x166139805884cb) (w 0x1d82163c2c70ec1 0x9743b042d985b2 0x136026876084bb 0x1d82027c04f0ec1)) (q (w 0x20643b043fd9036 0x137647d87608897 0x1d822e0c7e90ec1 0x25743b045c3920e) (w 0xb1616287608b93 0x1d822eaca070ec1 0x2c4c3b046038ffe 0x1aee53887608c17))))) (q (q (q (q (w 0xdb208fc273023d 0x2d1c3b0436d84e6 0x1c0e38187608d7b 0x1d82387cc0b0ec1) (w 0x1b0c3b0478d9696 0x1e761398b948d87 0x1d823d0ca8f0ec1 0x250c3b047a5967a)) (q (w 0x1eae13988488f4f 0x1d8220ac4150ec1 0x84c3b0431b8636 0x14602887608427) (w 0x1d8223bc4770ec1 0xb0c3b044c7898e 0x1ebe41f87608587 0x1f2a17bc2f70ec1))) (q (q (w 0x9cc0a547b184e6 0xad615a87608297 0x1d822b9c5730ec1 0x77c3b045698ad2) (w 0x146e28d876083bf 0x1d82357c6af0ec1 0x193c3b041218242 0xb5616a87608c9f)) (q (w 0x1d8237cc6f90ec1 0xefc3b04185830a 0x8d611a8760877f 0x1d8237ec6fd0ec1) (w 0x1b7c3b047498e92 0x3f613980fc8dbf 0x1d82139c27315d5 0xcec3b04327864e)))) (q (q (q (w 0xde01b87608677 0x1d823d9cb2f0ec1 0x198c3b041ef83de 0x1d863d883088cc7) (w 0x6123dbc1e50049 0x1ce43c747bb86b6 0xc2c0fb8b668e73 0x7945b347af8f5e)) (q (w 0x5dc40041e583ee 0x2b61d680ac83ef 0x1cc239cc7390f29 0x1dd63ba87770022) (w 0x28621680a10891 0x92a3e0c9cd01a5 0x31c39d424b8dd2 0x107620e84c8818f))) (q (q (w 0xc4a12ac38b04a9 0xd4c12a40cd819a 0x7341a58a7884ab 0x20ac0d2838c8717) (w 0x1ba6171877c871b 0x266061809901e5 0x160c38d820d0e2d 0x1c5e16e85e88187)) (q (w 0xfb238dc1c311c5 0x22dc1ff8997000a 0xbc410381c50856 0x2b7c39089d308d6) (w 0xd4437640058a56 0x10ae335836485e3 0x284a01fc03f00d1 0x106c36f472189aa))))))))) (q (q (q (q (q (q (q (q (w 0x854136800e8837 0x7be16781ee8f87 0x6ba3e5c4330c09 0x2c5c16041af8cb2) (w 0x1f660f588ea8fab 0xe32067c48b019d 0x754300438d8cd6 0x2acc3c347db8f0e)) (q (w 0x1d2a3f0c73b0f3e 0x190c39f419d833a 0x2d44e447e5890e 0x14c5c484148fd3) (w 0x1fbe261874a882b 0x1f0a2bbc03d0aed 0x10dc52c47c3898a 0x92631683b70492))) (q (q (w 0x1d2a3f8c93d06c5 0x1a943824197832e 0x1fd63b9877c8e0b 0x13141e480910805) (w 0x121402185970ab2 0x100e1078b628123 0x1ea23aac4670ea9 0x194438246078c0e)) (q (w 0x11f4572470586ee 0x131c3dd47f98866 0x1eee233879e898f 0x289a0f6c1ed0585) (w 0x97c3d947ff89f6 0x19ac3c848018562 0x8c60928230900b 0x1df2403c7bb0ef9)))) (q (q (q (w 0x2a424b481588ce 0x14b42dc8548892f 0xeac1d68a008a93 0x206e0d183a69033) (w 0x145e36e85170bbd 0x1e522efc2031221 0x1db23c7c78f005e 0x13ac370422b8456)) (q (w 0x1db627285f68dc3 0x1e643cf82410e75 0x207606387908f2b 0xec2419c7ef0d69) (w 0x130444943b18776 0x196424843bb8c5a 0xa1a248c6230c52 0xff61fe82cf114a))) (q (q (w 0x166241bc3530719 0x15bc30e8439164e 0x1cec2cf83c904da 0x16662c087990022) (w 0x10cc1e4856f0101 0x16042bd82290b32 0x2063cf85830f46 0x15ec21286350ed1)) (q (w 0x2043be879f0b02 0x2f4187456f8f52 0x15bc3c784330c0a 0x2043be805b0f3e) (w 0x1ea42c185810726 0x17405e81008103 0xe6c3a5830f02ce 0x1cec15b8349091a))))) (q (q (q (q (w 0x1e6400880610ad2 0x160c2bd82f50b1e 0x119c02d8581084a 0x17453f876e80bb) (w 0x6a404087a900b6 0x12a4464405d8efa 0x4060b5874a8103 0x29b408087ab0f41)) (q (w 0x2e7c03080110e76 0x4063cc806114da 0x10d444089cf0f0d 0x146459381bf0ede) (w 0x18b4212859f0daa 0x1ea402e81010b02 0x15be24e845e85eb 0x7a45b385998da6))) (q (q (w 0xedc28c85d1164e 0x160421282f50daa 0x1ea402e81010c5a 0x40602a8a5280bb) (w 0x7963db81e508b9 0x1762c1805d0f45 0xfd217ac61b0ed1 0x109431784d104c2)) (q (w 0x1466335841f079e 0x149c02286e31751 0xf24240821d07ca 0x87620f86430cd6) (w 0x5240bc86d30481 0x160421284d309de 0x5263cf81a90c5e 0x127436980f50ef9)))) (q (q (q (w 0xfd40a485230936 0x87428c873b0f3e 0x1344321841f079e 0x18d42bd82290ba2) (w 0x18bc2c084250f52 0x3d633587990352 0xa8c2fc83cd091d 0x108c3b14149859a)) (q (w 0x524415826a82f3 0x52627181790b6a 0xf341e783a30bf1 0x138c0a4861f0b36) (w 0x1d3413a857907ea 0x2c94212862f09a2 0x526212862f09a2 0x2bfa0bcc59f0659))) (q (q (w 0x194c0bc879f0792 0x10f42cf86d30942 0x1df42ae87ba82f3 0x10942e8800f02f2) (w 0x4b45d541798c5e 0x1e7c3c384c50872 0x160402d846712fa 0x1394137896a825b)) (q (w 0x1df429b821f0d62 0x1e640bc81e9025a 0x10943a6862f0452 0x5241f9857b0b02) (w 0x6a43d4857b01ea 0x1b0c49240f58b02 0x4061da8100825b 0x1df4374805b0621)))))) (q (q (q (q (q (w 0x19c202dc63506d6 0x5e62ac81498f26 0x1e7c08d80e1012d 0x1684196800f0efa) (w 0x277430b81e703f6 0x19642128579052a 0x121454d80008483 0x158c21c857109ca)) (q (w 0xfd40a4826b8c6a 0x227c58b81790202 0x18d421287870cb2 0x12a4259874b00b6) (w 0x2b720a4c5810af6 0x138c3cf85f909b6 0xea45e541798ab2 0x5e41fa824104d6))) (q (q (w 0x227c16b8b170202 0x1d2c02d87870cb2 0x5242c084250af6 0x237c1d486a68203) (w 0x5e605a88170ba6 0x1cec136812d100d 0x79c0fd8953001e 0x15e414a8617037e)) (q (w 0x1b8c242873a825b 0x113c264879f015e 0x7ee1d483b5117a 0x1e1a096cb170259) (w 0x7ec096889f00b6 0x5e43a585810202 0x1ea40d4857b0292 0x16e07a876f0f32)))) (q (q (q (w 0x2c9c2ff85d305ad 0xf3c118874b016a 0x1e7a080c66b083e 0x1494240812d9192) (w 0x1d2c05a81010932 0x190c20f83cf0462 0x19ac2c0857b0952 0xdac44f87868203)) (q (w 0x1d7c58b87950293 0x148c24084d30e7a 0x190c20f83650a4e 0x16c3cc81010cd6) (w 0x1dbc2bd85810352 0x16e02e879101ea 0x18b421284350b31 0x11f4371405d876e))) (q (q (w 0x1df4233879f0efe 0x219459386a100ba 0x16c3d4843f084a 0x16e2bd85810352) (w 0x1d2a02ec3c7077d 0xf542fc40f5933e 0x5e633587e48203 0x7ee29d81e91069)) (q (w 0x96a120c4230e25 0x1492135c66b0d7e 0x17fa13ac48109d6 0xa56492839f0842) (w 0x1d2a151c66b0dad 0x12ec22d43658282 0x116a1d1c4350912 0x27121e3c6310f5e))))) (q (q (q (q (w 0x2024348825705e6 0xb3c14342578d2e 0x80435d428784a2 0xbec0e687f08403) (w 0x206a179c33705c6 0x1ea21e6c2dd0cd6 0x104c49c443d89e2 0x134c05e850d01ee)) (q (w 0x12e434183c909ce 0xeea07bc47d0866 0x221c1fa804b0c52 0x1a8424383b70b22) (w 0xfec2a743bb8c5a 0x12fc01b44a187ee 0x1074019403785a6 0x4e403485c1023a))) (q (q (w 0xce4ce80531712 0x6fc00883270e75 0xe043d442d38eb2 0x71e0e389208703) (w 0x267402980330281 0x1ea43a48383001e 0xc72019c78d0562 0x2e7c4408a571812)) (q (w 0xac420a41418f0e 0xdfc4ce87a6863b 0x2f543cf881506fa 0xcc017831d001e) (w 0x1cec55a874b0f1a 0x2202019c7990022 0xcc3c3814105a6 0x71a0a0c7990ede)))) (q (q (q (w 0x1e1c5d2834514ae 0x18460487a90576 0x1dbc0a083450196 0x63453140618f32) (w 0xfc402540cb8592 0x5dc098404b8c5a 0x12408641418152 0x1efa086c12f0262)) (q (w 0x1eca04fc0b1013e 0x4fc0a9809d813a 0x131c00782b500a6 0x2eec3c68337018e) (w 0xd1c3a583450726 0x3c029813f0666 0x1e3419b80c7098e 0xd1c3a583931776))) (q (q (w 0x14c04e40b1868a 0xcdc3c684c7001e 0x2c45c082650e96 0x2eec063843f068e) (w 0x29ba04ec3450726 0x45c1bf813910b6 0x14c04e806700c6 0xcdc06384c7001e)) (q (w 0xd141c98bbb0f1a 0x1eca04ec3470e96 0x1e9408b800f00a6 0xfc41f982650636) (w 0x1d2c1a2878d066e 0x2c61c98bbb068e 0x45c02a880100d1 0xd6c26e821307ea))))))) (q (q (q (q (q (q (w 0x2bc40198230825f 0x1d2c1a28337025e 0x2741c98bbb068e 0x2763eb80338162) (w 0x7b43be893b0eb1 0x14c15a818b06fa 0xac43c684c7001e 0x27426180330f0e)) (q (w 0x1d2c00887990f46 0x2c63d481af14d2 0xcc44081cb01bd 0xad41c1818a81bf) (w 0x1e3417b8185001e 0x130c06f87870562 0x29a43a580110f32 0x2763d1809d0162))) (q (q (w 0xe5c1cc816d0565 0x2ac01987e70e52 0x27604e87a30476 0x1e62055c4ed0f51) (w 0x1f5c04e80110776 0x2084124409d8066 0x37e24484588163 0x9e2017c02f0f31)) (q (w 0x1314136412f83ea 0x54e2cf85888263 0xd3a0b6cb170cc5 0x14e402e41858c62) (w 0x62e5b38b1480bb 0x1c020c6c0830df1 0x164c2ab41af897e 0x84e1f483ce838f)))) (q (q (q (w 0x16a118c48d0d6d 0xb741c4405b8526 0x6b60f981ac8477 0x2eaa124c4250ba1) (w 0x7ac143426d8c5e 0xa1e33387d084f3 0xb7a149c47d0d39 0x123429942b186ee)) (q (w 0x94e29882528567 0x33215ac5830eb1 0x11bc15140cd8c8a 0xb4e17583108577) (w 0x4da0a0c4b30281 0x1dcc18f41378ee6 0x39614b80e485bf 0x1c9a130c66b04c1))) (q (q (w 0xe8414a42978cd6 0xbde2458698852b 0x54207ec0fd0fa9 0x63c01f41518c82) (w 0xc6e23e87fa807f 0x1ea218ec64b0f51 0x19843d4431f8cbe 0xd1e26c87a8868b)) (q (w 0x1ea21a7c6810f51 0x19e43d4435b8cf6 0xdf62ce87a886ef 0x1ea21bfc5dd0f51) (w 0xdc43d443898bca 0xe1e1c387a886e3 0x1ea21bcc3790f51 0xe143d4437b86f6))))) (q (q (q (q (w 0xe0e1c187a8870b 0x1ea21d0c6650f51 0x19f43d443cf89ea 0x10763348500882b) (w 0x13fa208c6690821 0x19a427e446f8cd2 0xe4633483908987 0x1d2a08cc1190e95)) (q (w 0x4cc3a5411b8236 0x45608a874a8267 0x1d2a08bc1170e95 0x1543a5411d823a) (w 0xd861b0874a80ab 0x1d2a1abc3570e95 0x64c3a54195832a 0x6660cc874a8327))) (q (q (w 0x1d2a029c0530e95 0x6243a5404f809e 0x61e0c3874a8313 0x1d2a25ec4bd0e95) (w 0x4fc3a5413b8276 0x4f609e874a827f 0x16209cc1390e95 0x4941b44059824a)) (q (w 0x69e09281a686d3 0xd9a263c1250999 0xb2c1524125824a 0xb2e1c38068854b) (w 0x130a1b3c3cf00d1 0x2e14412438782c6 0x136625d8824899b 0x13761c183810445)))) (q (q (q (w 0x5f2276c7ef08b5 0x12e433944f1887e 0x13f6027836489eb 0x13fe26980bd0005) (w 0xc6a09ec04f0279 0x7e2280c649087a 0x2b3409141f98972 0xe9a298c139051e)) (q (w 0x66409d4533832a 0x1a0a2abc11d1056 0x11921c3c7cb070e 0x18aa232c61b0c2e) (w 0x841f2457189c2 0x19544dd402187ba 0x1a8a1fcc50d07f2 0xb343b64579815e))) (q (q (w 0x56e0b1815a8b13 0x164e1a2831f07e9 0x13222ccc37b0dd9 0x12642888b9d11d6) (w 0x17f42c9841506f2 0xdf425c859912aa 0x2db22cdc347069e 0x107c26384c906c2)) (q (w 0x88a263c5fd036e 0x1eea111c4c70552 0xaa41c881610006 0x12642cd81f91056) (w 0x107c111877d0936 0x2a343cf41618bfa 0x2e7418442238e76 0x179c3cf44c78552)))))) (q (q (q (q (q (w 0x166e39d877d0f0e 0xe42263c617098d 0xaca2cec06500c6 0x1bb42cd85a182ca) (w 0x19ac0ce83a7059a 0xaca2dac26b106e 0x20dc2cd866b00ce 0x132c2cd45d184d6)) (q (w 0x12642e886ed074e 0x102c335843f099e 0xf9a265c26b106e 0x9aa2e8c41f0972) (w 0x10442fe45d386c2 0x24941b9839f0842 0xb342d086ec8bbb 0x16860d18361074e))) (q (q (w 0xca413682bf001d 0x127424d814b0c0e 0x1094369426d863a 0x2f7c20e45e58c5e) (w 0xdd421085250932 0x19ac0d18779124a 0x164c30383f48bcf 0x5942eb46058b46)) (q (w 0x12fc1a384150a22 0x107c335880a8baf 0xde403446418b2e 0xd841d3464586f6) (w 0x2d5c0f5464b833a 0xf4322465383e6 0x197e36e8706807b 0x1e420b1c1630205)))) (q (q (q (w 0x1dac3be4661805e 0x12641fa46638eb2 0x17b4205848d0a4a 0x9122f7c5ef0b4e) (w 0x63c2f746658ca6 0x139433286628bdf 0x173420585ef0556 0x17be2f885a70bd6)) (q (w 0x199e2e6866309c9 0xbc397857f06f9 0x1ce43c885cd0022 0xfd425d87990eea) (w 0x169c20586670cbe 0x20722bfc5ef162e 0x197c333c3f50976 0x17bc2bf86650556))) (q (q (w 0x17c42d385eb0816 0x169c20586668aff 0x17be24c82b28bd7 0x17b401783890e06) (w 0x17ae3c88b170bd6 0x18c44bb82810611 0x94413545eb8bd6 0x15fe2bf85eb0ccb)) (q (w 0x17ae2d3865317b1 0xc342e6866306f9 0x199e1a483208ca7 0x10fc32986698f22) (w 0x19a621f86688ca7 0x194c334826d0ef9 0x2d5c2f585ed099e 0x10fc20585a70afe))))) (q (q (q (q (w 0x17ba136c5a70b8e 0x9b432584cf055a 0x102c2f885ed087e 0x9b4367879884db) (w 0x1b3a136c5a70816 0x17b62d385eb8816 0x18bc00781e90611 0x89c5a886628bdf)) (q (w 0x17343bc838906fa 0x169c205857f16ae 0x194e15684108be3 0x17943e884c50b35) (w 0x19a63178653084a 0x169c2bf8bd916ad 0x169c33446738816 0x19cc2a887d106ee))) (q (q (w 0x12742bf8b570c5e 0x169c13683f50936 0x17c21bbc8370816 0x2d5c1bb85ef0016) (w 0x15462d3840b0afe 0xea439d80a9089d 0x18bc25484110032 0xddc2f781fd0f32)) (q (w 0x9b42f683f5097a 0x169c205857f16ae 0x1cea1bbc2ad0aa2 0xddc40e45518d92) (w 0x2c5a136c26d0bda 0xdde01783210692 0xc24007801f0ba1 0x115421b84510a7e)))) (q (q (q (w 0x16ac318826d0da6 0x582228c5eb0b52 0xbdc0224161853e 0x2c2b884550ba2) (w 0x121c29281611752 0x11e420f86430c82 0x19ac136840b0972 0x16a42d586310976)) (q (w 0x131a0b0c4510bd6 0x16c2a7429f88a2 0xea43ac85b70f46 0x1140de85d1037e) (w 0x2ea43a082f7001e 0x107c32184870a4a 0x16fc25d866b053e 0x188c2f585ad0b52))) (q (q (w 0x2c34007404582c2 0x11202dc63103c2 0x1d82022c05b0972 0x114318835f0b7e) (w 0x11613686410bd6 0x127424d85e50b35 0x158c41b851907ea 0x102c2df84250c0a)) (q (w 0x166202dc4b904da 0x52c26783610b6a 0x17f416b805b0576 0x9b4205841f0972) (w 0x21fa022c0450cd6 0x1f3c3d1405b9366 0x1e1c5aa877c82c3 0xa7e0b0875883c3)))))))) (q (q (q (q (q (q (q (w 0xd7c1fa42f78b6e 0x1904022840b05ee 0xbde1dd84bb04da 0x1df4343802b0e65) (w 0x102c0a584cf0b42 0x20dc33582f7008a 0x197c0f0837888a3 0x1d6441b804508a2)) (q (w 0xd82228c26d0c82 0x1994135814b099e 0x114617b84510816 0x149424084cb0b69) (w 0x20c1cf864502ca 0x16442fe82e10dda 0x1e6420f826d08a2 0x1052170c66b05ee))) (q (q (w 0x2c921cfc43d0c92 0x152c1d344518816 0x11563bc8371053a 0x11521bcc3790db9) (w 0xa7a115c22b0eae 0x11442db84b90b2e 0x207214fc43b06be 0xf3c0418525090e)) (q (w 0x107c2d18759054a 0x20c08387588107 0x107c2d185fd0796 0x20c2eb87588107) (w 0x74411b40838b46 0x80c0d4835f0f46 0xabc2d4834708f2 0x58420f85a30bfa)))) (q (q (q (w 0xd7c2d585b70106 0x10ec14f85fd0b32 0x20e228841f0b46 0xe9c1158285010d) (w 0x1bb42fe859107b6 0xb841bd86450a4a 0x107c2db864106f2 0x12742d186070932)) (q (w 0x247c3b740878106 0x12f43cf87990952 0xa02083c0830976 0x164418383090296) (w 0x207420f848d07ba 0x1e6408388bd0752 0xf2c30b879f010e 0x127425d8607082a))) (q (q (w 0x168c25480830932 0x20c2c9839e8107 0x24bc041c5a30816 0x41e2148b40810f) (w 0x12a43cf876f0e76 0x1e441bc82750f32 0xacc25d826d083e 0x20c1c480870932)) (q (w 0x12ec15980c70b46 0x20c1c480870932 0x9d409640838b46 0x2a420f80878dba) (w 0x58615684a9097a 0x3e4224822d14a9 0x9d459f81c502ce 0x16443d1812d10fe))))) (q (q (q (q (w 0x1d6420f857b0972 0x17f416680868353 0x2a40b086410352 0x107c25e85b70952) (w 0x12ec3cc85510e76 0x1e440d1867e810f 0x12ec25e83770932 0xddc40280870106)) (q (w 0x21e04184bb097a 0x10c23881af031d 0x6a61b5877c82c3 0x1e8c0e8858309e1) (w 0xbdc3b7834b164e 0x19043ac8703099e 0x102c04383f50b4e 0x1145c3876e838b))) (q (q (w 0x160c2db87cf12d2 0x169c320875903a2 0x2c9c3d1840b07ea 0x1fbc3cc80870e06) (w 0x2a743cf4045838a 0x1f3c25c82bb0042 0x134c3cc87a3083e 0x11439d848d0a4a)) (q (w 0x1d640e287ef033a 0x18d42db866b0c82 0x169c59387030106 0x107c205808707ea) (w 0x5842be88ba808b 0x107c02183e70752 0x2f843ac8597090e 0x1143c8802f0fde)))) (q (q (q (w 0x21c3818b270f46 0x1cea0b0c5b70106 0x1fbc1a48161117e 0x1c0c0228791005e) (w 0x1160418087164e 0x1142fb85150bf1 0xfd427184bf0f7a 0x422043c4c10976)) (q (w 0x1cec11e84890052 0xadc1ce816702ea 0x21c3ac82b503a2 0x19ac27a40878fde) (w 0x138c04381618f22 0x11426084bb07ea 0x1dbc41b8790810f 0x21c1a588270692))) (q (q (w 0xbc42fd40878fde 0x1142d184f4838b 0x8ac01781608457 0x5860438543008a) (w 0x1cec11e80290e89 0x160c0e888c90152 0x17fc3cf8759055e 0x107c25c82bb0476)) (q (w 0xbc3c8866b0b8e 0x1e640b0837d09c6 0x150c02284a9010e 0x22641ba877c810f) (w 0x194c2fd82af0dda 0x150c21f802f0f22 0x19ac11d875903a2 0x150c022802f0f22)))))) (q (q (q (q (q (w 0x58621f841f010e 0x169424683c30dfd 0x1c7405485d90e76 0x82c3df82a104fa) (w 0x274411b85bb040e 0x1d640e887cf089a 0x17d42fd8597055e 0x2842d1841f0a56)) (q (w 0x5842e380870afa 0x82103c4a9008a 0x120411140219252 0x1de43c84223891a) (w 0x198c0e886ff056e 0x88c01085970eb2 0x81c2e685a50786 0x150c25485c702c2))) (q (q (w 0x107c043852b0afa 0x5243b74161887e 0xbc3c882078ba6 0x150c2e6837f0cc6) (w 0xadc37f42238eb2 0x225a115c1d1083e 0x81c2fd877d055e 0x74421f857d0446)) (q (w 0x1e44103c66b0eb2 0x107c295857d0456 0x1492111c5970eb2 0xbc0cb85a3087a) (w 0x81c115c791103a 0x150c2cb82230796 0x81a111c43f083e 0x841e5822b0476)))) (q (q (q (w 0x21c2a180450446 0xfc41f984cf083e 0x1df2010c43f02c2 0x2d04015876f0ba6) (w 0x1e7c11d84290eb2 0x1234240881d0e76 0xfc41f984cf0042 0x114254843f02c2)) (q (w 0xdd420e4021810e 0x17341bf85250cc6 0x1bfc15785fb0a2e 0x107c295857d008a) (w 0x130425d83f5090e 0x1d640e880210f32 0x58604383cb0cd6 0x81e39d838b0eb1))) (q (q (w 0x81c3f780210f31 0x58424381c4840f 0x7163358045083e 0x88e04386630b9a) (w 0x242a115c29504d5 0x16bc103876f101a 0x88c0e283f50b62 0x1e6421984c10976)) (q (w 0x198a0e2c02102c2 0xd4411886ed11aa 0x11420f848d02c2 0x58604381c50cd6) (w 0x150c19b80330ee1 0x1d620e2c02f0642 0x1fbc0a2860b17c2 0x59c45c4207838a))))) (q (q (q (q (w 0x258c2c182b7073a 0xc243ac8337037e 0x12243d18bd312ee 0x88e0e280e902ba) (w 0x138c043827f0bf1 0x107c0df88130972 0x130436783a9008a 0xc2418387f708ba)) (q (w 0x5742a18223086e 0x5760e2848901d2 0x96410381e90315 0x12240ae87a31622) (w 0x46409d415d838a 0x5d4238873a8317 0x141422d420782ce 0x1cec0c084870fde))) (q (q (w 0xe640b3820708e2 0x81e01785410c62 0xd62111c5410731 0x26ac3c388db16d6) (w 0x18c418386090f3e 0x96646d8976845b 0x9f623e869b01ed 0x27ec26d83f910a5)) (q (w 0x29ac13e427f8c6a 0xcdc13f879f0866 0x60431889e90fae 0x14ac1e586fe84fb) (w 0x14d43f783c684ff 0xa0446082588503 0x121c39d8759056e 0x4ec0af841c850b)))) (q (q (q (w 0x5d43f784cd0a3e 0xe5c1cd833702ce 0x121c318841f050a 0x1cec231875904fa) (w 0xa16318883282bf 0x5d44608b7f04b1 0x9f40af879f050a 0x1d643d1802f0e76)) (q (w 0x4c44b1415f840e 0x29641d485d50f06 0x306212cc6310866 0x18c415b89870366) (w 0x18c429a83068367 0x1e7c12c878684fb 0x9660d98467143e 0x9f412c822d0ef9))) (q (q (w 0x1d640af815d0366 0x57601787a3040e 0x3345f585030f71 0x1cc1f5877d05c6) (w 0x18d41cc8397055e 0x2443cf80430066 0x15f41c9809d0e76 0x1ce3b785830eb2)) (q (w 0x24604e80330175 0x1d641cc816708e1 0xcc039843f0122 0x1e8c3b7809d0e76) (w 0x1e7a039c02f02ba 0x6a43c3409191b2 0x33617282e30177 0xb3c4b6864d0e75))))))) (q (q (q (q (q (q (w 0x20ac003878682bb 0x15ac23383c4800f 0x2ba410c877d0a56 0x1df20afc20315aa) (w 0x80c0af8375105e 0x6fc27d8597048a 0x1a0afc1db059e 0x1fbc0ce8365009e)) (q (w 0xbf40ae879902be 0x76c1b181bf09f6 0x576027882a800f 0x29c5ba86eb000d) (w 0x6fc17e864d0e76 0x1e440ed82cf0396 0x1cea003c791019a 0x5f444a82e30fea))) (q (q (w 0x1cc3c8800705f6 0x80c32d40078f46 0x121408280bd11da 0x10c3a284670f3e) (w 0x28e20d9c7730efa 0x10c3a2416f82de 0x86650e8a28840f 0x28a2116c7730e76)) (q (w 0x96656482458682 0xa1612889630605 0x19dc34b806b1249 0xb9427d814d0356) (w 0x1de43b9875904b2 0x1e7a0a6c36b0f0e 0xa3a0d5c6091356 0x13420584050662)))) (q (q (q (w 0x9661e285a4809b 0x2f410687cb0f3d 0x1f643b742958192 0xea44d98812853f) (w 0x5543d180e708ba 0x2c4407848b0c62 0x2c602180cf08e2 0x35c3cf84d510e5)) (q (w 0x1c843cf40cf817a 0x3fc0828167090a 0xbb420140cf819e 0x33c41687bf04ee) (w 0x152404485bb075a 0x1ed40f5887f1026 0x18dc2be8043037e 0x1932067c0b10f32))) (q (q (w 0x5ec1ce80e7855e 0x39c37941058f36 0x2ba20aac6870eb2 0xe740b380ff01b2) (w 0x1d6206cc04301ce 0x5543be80d9130e 0x3ec0c9882881b3 0x5ec082878481f7)) (q (w 0xc0c06c878706b2 0x18ec011877c81b3 0xb740d641058c72 0xad621185fa82ab) (w 0xb363728a0b0621 0xb341e287ad0ad5 0x4e2c0820d0026 0xb360d1866b0a49))))) (q (q (q (q (w 0x1e5a170c1930595 0x8865b089330442 0xb2a176c0fb1265 0x2f7413d80fb155e) (w 0x9ee0d28a5a81f7 0x2492165c19900d1 0x1a32178c6af0332 0x12e417a42fb8c76)) (q (w 0x81610287be8663 0xb60168a8316dd 0xdf2140c4870501 0x2321bcc5cd0ed6) (w 0x3b4016408d8dda 0x34e0698002805b 0x3b608e813d1055 0x3b607681991055))) (q (q (w 0xf24262861b0acd 0x59c1468992827b 0x1a2434b84610d22 0x3a44cc81d30386) (w 0x245a146c0af087e 0x26bc46f88e50b96 0x29c27d83250966 0xcc0a3438b8b7a)) (q (w 0xe9c1bd82c4828f 0x134131800e8733 0x47408c84c90b92 0x13602783650272) (w 0xaca131c5770c89 0xb1c2e083c7879e 0xd3c0fc8644858f 0xe0c1c2806883f3)))) (q (q (q (w 0xfd41bf86de870b 0xf3c0558267008a 0x123420f85250a4e 0x149a1edc1970b46) (w 0x168c246841f0042 0xfae3f7874687cf 0x168c1f383f98f32 0xf6e1ed81970f46)) (q (w 0x10841e7838300d1 0xf9e2d185270a42 0x160c43f846b02fd 0x27439d417f8c72) (w 0x1e6414084038ede 0xa061ed87910aa2 0x134c40985650ad9 0x14741d483b30c46))) (q (q (w 0x107c26c845908b6 0x18e411b8203090e 0x1dbc40686b50f3e 0x443cc87ef0b46) (w 0x1e4415b873b013a 0x1e8c14081d10b06 0x1cfa140c75907b6 0x19c1e343db891a)) (q (w 0xf1e1ae83f480cf 0xc7e18f837f073d 0x56c2908085034d 0xc7c1fa83450976) (w 0x1404219847b0d16 0x18c40f24085887a 0x1e640ea8406834f 0x1e443d182810ede)))))) (w 0x13d42048b5683cb 0xdf425c85d10a9a 0x37f868e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(1,999917328870326374),(2,2474746156930646935636279128563747),(3,8412476475774549327925),(8,5704785945),(9,4353895519439764660245),(10,4685909876874986889241),(12,1099004216314462310),(14,172883881101899265094417179093201991204889),(16,995351049429229613),(17,100616656592982),(18,108312969625746),(19,29319587252308867337625620),(21,463901001209159705),(22,19607228584258586178027752437053464580),(23,125358553686081),(25,4362575925),(26,1787984580960362514),(27,761192458591453228),(29,1031438677166071941),(30,869287647083831422),(31,95668116070496),(32,8560081976655523119249),(34,15906611296),(37,1044961022799683789),(38,4300336357952701474413700505239580),(39,79724055724060),(40,125908376952876),(41,77524495597596),(42,112709404557340),(43,918813498284212269),(44,918811848412078109),(45,1098977822129315941),(46,1058471820808724524),(47,2109620691987591973784272165289988),(48,116560312934465),(51,1153008926049943648),(54,454916894383251476),(55,468396903785332753),(57,15301861441),(58,53332622934033),(59,31435650392684366317953041),(61,8781713156155114659981),(62,9224480056518695936215),(64,121501874036756),(65,130306959982688),(66,633890287736096737166556397597),(67,995351599520677933),(70,9445602263832070398097),(71,38386973706857394091696156),(72,117651435569177),(73,382836206641291283),(74,119859250946199),(76,391830761713639443),(78,4362510361),(79,32039854976023651869237269),(80,50583239368723),(82,184665178854596613),(85,122610244370528),(86,3837377677625611460613),(88,959366237774880871),(91,3837377677626752442373),(92,1967621538213512550371586417590295),(93,12952485942),(95,117651435364375),(97,3800484190029223370777),(98,572010482681241625),(99,14228324417),(101,65289927228433716745543816),(102,12952444979),(103,3671534611868066031983670432636983),(105,20280732833937233664154969378470377083175008616452),(108,448183865825079469957064392749),(111,990909029164458080),(114,38085258972453684080091166),(115,92919739654193),(117,3837377660034230853640),(118,66499000622006984117682204),(119,2988714832205533282308),(120,12281954362),(122,117110941851676),(123,7933059274497339949081),(125,74355690175823131672821788),(126,73752924343924556976070696),(128,8781713156154376716425),(130,11342651511),(131,414379000178581529),(134,17614137114018693305244949292924510228),(135,869298094457823328),(136,1031443075212386440),(138,87421577486364),(139,102815008776220),(140,102814740275228),(141,120406926319644),(142,120409073868828),(143,986391685037711405),(144,9224353924940186279980),(146,864795044786577437),(148,31435871604997762268340260),(149,1031441424804102246),(150,117653918883860),(151,129757741392005),(152,118207768846438),(153,88521089064988),(154,3136216737648344375321),(155,64684652553790321446756485),(156,846764701211787292),(157,990895282853199900),(158,74055266708989983901278261),(159,990895282450432028),(160,3579051189255274700812),(162,125908377051305),(163,4362526773),(164,869295336953585705),(165,130307430506541),(166,869295343664537629),(167,92919471153292),(168,572010485164466207),(169,129204898570342),(170,1031430429688012953),(171,6752323574879898247233),(172,633895425929192633554361434208),(173,9224362949183414722711),(174,869297541882413084),(175,6612543426727410535135612932366373),(176,8154330167673459834925),(177,1004421474898141337),(180,247715023881969684),(181,98960409075741),(182,135805055344684),(183,70124818773587397975416934),(185,184663529318678545),(188,990909028962713696),(190,3837377677077466488868),(191,2190750329495282916332155678433284),(193,1765464384605634593),(194,990910129817165977),(195,88521357598748),(196,106113677910044),(197,8117414171977224183836),(198,1062952877159620652),(199,95668317397088),(200,106113677910112),(201,88520954880028),(202,106113677860892),(203,88520954478620),(204,106113677795356),(205,1769974583719051309),(206,106113677393948),(208,7969754632302258954336),(209,106113677860960),(210,106113677795424),(211,7969952806080032686124),(212,12953542710),(213,7859137218253240934459),(214,1031423832282701977),(215,96218609942630),(216,3579060210200169652249),(217,869287647083749429),(220,55529297059885),(221,100067035119783),(224,3837125451857222901777),(226,14228119617),(227,1099007517064077481),(231,29319661106849052996272132),(239,842266049990410284),(240,837769594772709417),(241,125908376952995),(242,564564738066933445305087819817),(243,125905155678252),(245,99517145063468),(246,56826413392393991502209068),(247,1031430428882575404),(251,4685909894469454635033),(252,1071962825998450790),(253,1044961021927006371),(255,8412471993069535789101),(256,310368759262770722094120603871983468314668),(258,262470491963594767161008209924),(259,106114214731872),(264,2211040168855196320737425331732484),(265,1153050712592744550),(266,118208842719334),(267,9076622334267246190724),(268,869295336953454617),(269,100616656707686),(270,574473397164558623864471208032),(271,100616522457190),(272,74355690135293484007055462),(273,117110135595040),(274,783718705347731559),(275,819750800901554279),(277,1062977068361769056),(278,869295344738279453),(279,3579060193707361017881),(280,968380035038912608),(281,69826370822199),(282,591806674035692040015498543148),(285,129755325472864),(287,574467049676361439356370755604),(288,1153051262549762193),(290,869295337490522141),(292,1099004215307575398),(293,70124412945220525681082471),(294,14499555219834361258018),(295,257522056869060610790890029060),(296,106115557138476),(297,4501492001575671291949),(298,1153027620029767833),(299,1360467971391342600104274465262375585578090500),(300,1468233958575349846),(301,1153027620096893088),(302,96218744381484),(303,102816082649132),(304,8560275644632766660704),(305,58336906516562832982990901),(306,129205167022124),(307,121509792972828),(308,463903200232415267),(309,106115490046048),(310,1076490617901981792),(311,1053944579064422445),(313,98960140623917),(314,9445719372269144506464),(316,7121258457454271889452),(317,9445602263832808530016),(318,117110135423004),(319,4381530375593554960984601952329764),(320,8412580081107443908636),(321,9003074083387744747622),(322,106115019980844),(323,9076897086833690108051),(324,8707709976289287110700),(325,8707709976289286914092),(326,3772768372338461291498327674961945),(327,8707709976288884260908),(328,10133889077),(329,995413729444667494),(330,7858560695922380185623),(331,70125888882923499357519968),(332,1153051262750949478),(333,61026586763311),(334,102266795630643),(335,117109330182188),(336,216056316706820),(337,8412683688092625584224),(338,1153052360450580638),(344,106115557154985),(345,1153043562075725920),(346,1153052362329686161),(349,1026938925493305440),(351,9076622335366153789543),(352,1099008066819752038),(353,56826413392393993112879148),(354,106114751643692),(355,9445530186994431033388),(356,106114751733918),(357,869290396399943708),(358,8191327260608715497568),(359,106114751733804),(360,9445602263833748250784),(361,64875145912358),(362,1153027620029538348),(363,12953460780),(364,11879456812),(367,74356059173761597918330983),(368,6752233497389389824028),(372,9003002018100078477408),(374,74356944617470538504273948),(376,9445602263833747226652),(377,7121294439514395549737),(378,74055266708989984975405111),(379,8744752103566918197344),(380,454892702442692633),(381,391843407506751513),(386,125906699329699),(391,3691298838),(394,35892401450574632006053279001638936614),(395,436895898468065305),(396,16376045629),(397,1108007568553975958),(398,16577388670),(399,1153050711652548704),(400,116556755902524),(401,16442490932),(402,38386973823950984403197977),(403,92919739654188),(404,15369412741),(406,4990047234985534171455083749498965),(407,30226724546072329909936153),(408,9039872939864472993847),(412,2150192940044019953062291205103645),(413,106115556130860),(414,129757741859029),(415,7895891080516546781208),(418,16846119038),(419,16576921702),(423,17248559230),(424,77379222417164391754752096),(426,106115557187628),(427,106115557187612),(428,103916399665180),(429,16040845438),(430,15906480172),(431,15906725932),(432,106115557138460),(433,106115556016156),(434,990895282853085212),(435,1004398384079945824),(436,851282596234371101),(438,619040748924427585253526421549),(440,12953542782),(443,1067469668442710045),(444,131400095686697),(445,12953313406),(446,16040050790),(447,5192861424480860952717122735964205),(448,12550856830),(449,12550791294),(450,12550537342),(451,8043748807163761180769),(452,16040452222),(453,314466089565797450434673319940),(454,106115490078816),(455,968374535937269896),(456,837769597927276671),(458,1031441423998853223),(460,9445602263832204394540),(463,9445858996502446194784),(464,141300197212256),(465,1098998719897084000),(471,3911115113777477492740),(472,9003074083391569698860),(473,128657491927237),(476,27204004159657835187290116),(477,15369674848),(478,454892702778204165),(479,8707894651364685422636),(480,38387896309800395216330788),(483,130307833151532),(484,14430036070),(485,14362927207),(486,869298093518168160),(487,122606217838688),(489,454896551404675117),(493,1153042461624574048),(495,1044949476047364105),(496,1044949476048150661),(499,8117540272766790385760),(500,15638241382),(501,1153038613333409820),(502,490950639540076588),(503,58337570342590426596450308),(508,1153009471980208156),(510,38883833847283970555225795140625956908),(513,12080840769),(520,1076488965479981159),(524,140753462141133),(525,77380034168477575533035564),(526,1004422578033639551),(527,1712224),(528,14026940512),(530,15369789542),(533,120959232319584),(536,1044928031409709095),(542,122609975935072),(545,35665341045682191739256836),(546,9076870068534930620518),(549,8449401512213265580076),(550,31435797966661145585754117),(553,1031445275242471588),(555,7932924206095166324889),(562,1103509465343508582),(563,69825498636343),(565,486445941138989091),(567,1004420375252033633),(568,117109331067033),(570,609131789255712101706524459154),(571,125907236102188),(572,9076870068534930358374),(576,14564384864),(577,119311441272928),(579,14564368480),(580,119311307055200),(582,14563876960),(583,1071984267951915110),(584,63778142467346908655870007),(585,69825297080375),(586,102258138390553),(587,409874299294556185),(591,968391030021103769),(592,468429892020183076),(597,100067035111527),(598,572010485097168925),(604,1908838),(605,121510733455456),(607,15637749862),(608,121510330736736),(609,1004422574275289185),(610,16577650790),(612,995415378645057633),(615,995415378645057565),(616,134155788370125),(619,572024230804987995),(622,842265500503523454),(624,15235047526),(625,16040943718),(626,16040452198),(627,972895731106103398),(629,122610245099616),(630,9002984002601855221788),(631,122610244640864),(633,32040113302518621624598544),(634,1153052362329079904),(635,125908511146086),(637,974901),(638,8117414157132809732124),(639,968389375451455511),(640,968391027940376672),(642,117112149811369),(648,122610379268192),(649,122610110832736),(652,70126147015728495260909664),(653,8707894634869057962028),(654,9445732885817342951520),(657,9445732885816805687392),(659,9445723876418527690848),(663,8449180798990703583257),(664,21559691732340915120475669909812479067968869072924),(665,9445602263833278357532),(666,103915995889692),(667,1071984266945257574),(670,129205166456876),(671,130854165962854),(676,481942341511651364),(677,103907406004260),(678,1108014716520022118),(683,8117553786866086928412),(684,15772344422),(686,8449577159745693040742),(687,1062977070777794724),(688,3800322043399536713764),(689,1071984269831364710),(692,125906228920364),(695,9261364523722092462276),(697,125908376404012),(698,8449433037409784758374),(700,382838407476650009),(706,1107986124989595750),(707,14362271847),(708,9445795942807652130918),(709,100616253915238),(710,609136625364764877852272533606),(711,1031441424803741792),(713,16845996158),(718,102266796384383),(719,16577388646),(721,17248010336),(734,436878302859436054),(737,56826413396897592673140780),(739,128657692295196),(741,4686022498754461663263),(745,869295345543938076),(749,9224471039423098298470),(750,5192876284598032018641036549873760),(751,752176461297033252),(752,7674714822310257369228),(753,70124449780136036266852454),(755,8154433764214288097376),(756,6752301057427690954772),(768,32439150084125),(769,125907034873900),(770,1053954471447281760),(793,8560320693827207323829),(799,106115154387046),(800,130854837100640),(801,106113677443168),(802,12953190526),(803,125909249728676),(804,16577650814),(805,9445602259984987193372),(806,96768365985945),(807,117110941851692),(809,131407344033895),(814,4501537032622934777875),(815,869294245562548268),(816,125358554218623),(817,100066833317991),(818,869295345543938092),(819,954832944353353757),(821,17248559200),(826,9224389968582357196902),(833,122060220833894),(834,129757741752422),(835,56628808704041),(839,16624242787835279992553476),(840,218255339962372),(841,220454363217924),(842,220459195646028),(849,32439150157844),(850,106115154256009),(852,544517586435451098012144985773925164531730),(853,2555823798236161842001762878414868),(854,9445732883616775676000),(857,26307510343),(858,1098999269787607136),(861,465521676315952694070445441068),(862,465518653779889573236220641324),(864,9445723876418326364256),(867,74357498213433237096063031),(869,2576106197865068673442598728384516),(870,7969714099903464398898),(872,1053963823470084124),(877,130857052069990),(878,106114550341728),(879,9445804952206936621100),(880,9445723878068265287776),(883,3252551),(884,12214247475),(886,12953460894),(887,4095654622005155168302),(888,217710416576588),(890,125905424130092),(891,7896026217644439642164),(894,1153051260938952748),(897,15906586668),(898,968380035038912630),(900,1031448573777354916),(901,986391133604241540),(903,106115020169260),(904,382836208453320729),(906,4501537032622733484087),(907,7121267464099273580564),(908,3837377677625946963973),(909,1115663763749165848855449471942660),(911,247727119315181573),(913,1416263397510015110796392331549878651709440004),(914,92919471218784),(916,218256615301124),(917,262470491963635310554046103580),(918,792721505616273548),(923,124804368728166),(929,255046177048789296122809262105),(931,1153042465181401184),(934,1044961022799421484),(938,7895963138110584709160),(941,1067481769916956885),(942,6494015112453010104359),(949,60480052191273),(953,106115154387097),(956,12953510014),(957,117110539198492),(962,756640475553046560),(964,1153051262348296288),(965,869294244153262124),(971,95668116070537),(973,12148047933),(974,105557210341421),(981,98960409075757),(984,1026913085091373101),(986,99517145063570),(991,3911115109376611991556),(992,160630559239956536013270915973546023993348),(993,968366838885941350),(994,32989040254996),(995,32989308690468),(996,1697253593662491852804),(997,118211795402854),(998,3984965149814423920681),(999,486445391383207977),(1000,9224480056518695936147),(1001,53330676514845),(1004,117110136447020),(1005,837725059585220637),(1006,454896551270432809),(1007,1044928033423827089),(1008,117660227665975),(1009,56628540227625),(1011,454896551270432813),(1012,436899197338689565),(1013,270245118056177705),(1014,2393596711475411674345841403084816),(1015,121510329843740),(1017,75318694191126),(1018,106114214731830),(1019,1098999269854716051),(1020,15369691349),(1022,1004372544080232558),(1023,12215287927),(1025,100065961246871),(1027,117659959025761),(1028,3911115109377417396240),(1030,16443154516),(1032,117108324352147),(1033,56631627382820),(1034,100064081748055),(1035,436895897662758932),(1036,20273120522527014985135755430856187922),(1037,9445602263833278357600),(1038,14228652184),(1039,47834460618772),(1041,70126110225840184721735812),(1043,102258675392541),(1044,1107986124452839568),(1045,12953542800),(1047,3691421734),(1048,30240126828564),(1051,106115422920800),(1065,69827176439895),(1066,16845856894),(1075,1044931882318635144),(1077,69822948237334),(1087,59380540940324),(1088,35738087759908),(1090,1062978720045375657),(1091,1099007517265797316),(1098,382838957232390169),(1100,3800484172986323378212),(1103,32439150157865),(1106,128655344099495),(1107,531457195314110505),(1111,382851052867067929),(1113,1062975420302172324),(1114,1130533264211386532),(1115,3837377677627759034388),(1121,118209782268051),(1123,125906699329705),(1124,50583374045204),(1125,436884902009765917),(1126,572010484829167638),(1127,292766964148150304),(1132,47832447205401),(1133,103915996004396),(1135,414377898519330836),(1136,454893802491289620),(1138,67626139820052),(1142,30240126844950),(1144,125906699329669),(1145,436895897126084637),(1151,11342758033),(1154,53330676391965),(1158,4990007617582793082266799927664660),(1162,531472590490353686),(1164,62870636635070971071570060),(1167,414379000178581533),(1169,270246217769132073),(1170,12953510032),(1172,1044956624082018502),(1174,131400163344502),(1176,9445777922363506688176),(1177,824246703007883400),(1178,91817140215858),(1179,3837377677628765667349),(1181,454896551404675113),(1182,382838957366747165),(1184,531457195313979417),(1186,56628540252201),(1193,414377898519330841),(1201,99516876472364),(1203,31435797935126603150729241),(1204,486445941139071012),(1206,382838957232504857),(1211,14295728309),(1214,69822948237350),(1218,38385571736285695195611140),(1220,14610109570293113913372),(1227,3800295016303744548899),(1228,436871705521192977),(1232,134153372082204),(1234,463926291654434857),(1235,1837526928593756245),(1237,69825498636347),(1239,436895898602283033),(1244,4501537032622934810643),(1245,477431043960963088),(1246,486445391383273513),(1249,436896998315237401),(1252,53332421550100),(1255,9076897086833690296507),(1256,481942341511651369),(1259,572022030372134943),(1263,130299040931876),(1271,3984965149814021595204),(1276,572024230268117079),(1277,69826908004443),(1284,47832447107097),(1285,216057726263300),(1294,32439150026777),(1295,53330676506653),(1296,15369470133),(1300,12953509946),(1303,179777265418316),(1309,53330676391953),(1311,972870438983245969),(1312,38387896309802048309469220),(1313,12483289211),(1314,12617949221),(1316,125906699329580),(1318,6973684464725441085481),(1320,125906229436460),(1322,31435871722111143319453700),(1326,572010485164728400),(1338,3984965149811873849380),(1347,16624242828372074685399044),(1368,118757927362696),(1371,3099395315890317836292),(1374,3984965149813551693844),(1375,454892702174224403),(1376,47832447229977),(1377,16845996219),(1379,454910295165779973),(1380,105557210341405),(1381,954846687443263509),(1382,1026919682362613907),(1391,3837377684775725506565),(1396,100616656683166),(1400,128657693253660),(1401,134152566677650),(1405,129757741752473),(1409,1044941227764777105),(1419,15906676780),(1422,463901001746030614),(1423,1022438076189417653),(1425,1472690273363501060),(1427,15906676954),(1433,436871705521209361),(1439,3837377677625947004933),(1442,3984965149811403989012),(1444,819710661075738644),(1448,1031430429688012966),(1454,1842025578270933025),(1455,3837377677625946873861),(1456,1107986124788408467),(1459,117112149655684),(1461,436884901003075613),(1467,179772432990212),(1473,125908847100117),(1474,121510733455388),(1475,382835108740366361),(1478,125908847091925),(1491,1031443076219314345),(1499,3800484178484351311913),(1500,382838957366747161),(1502,436896998315434013),(1503,102258943959085),(1510,12617949268),(1512,69826907979835),(1517,15369412777),(1518,1108004267871117462),(1521,35736879603729),(1523,1031443076219535558),(1530,490950639540117548),(1532,680108420758151238),(1534,65289927174386122902151304),(1535,102816485244972),(1538,1769979528433811460),(1543,100615448084504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c202c0ab0a39 0xe2401f44078106 0x101e20386de807f 0x80c014827f06fd) (w 0x74415b8237047a 0x107c033803f080e 0xfe3d18583091a 0x17341be83810cc5)) (q (w 0x106a13fc855073e 0x11cc38183f501b6 0x19241cf8627068a 0xc7e18f8483087a) (w 0xace21e83890565 0xc7c30c8125060d 0xfc13f82b3073e 0x168c0f287910502))) (q (q (w 0x1e443cc80110e76 0x7961c08124807f 0x3540d3427f92ee 0xc745ee827f0612) (w 0x24ec3b741a78c62 0x1f1c3c3427f8f46 0x75413f877d0702 0x1e44140876f02d6)) (q (w 0x107c2fd416b8f46 0xe8c38182c70b46 0x9fe1bc85a30c62 0x21c1c1818f07cd) (w 0xace24487a3176e 0x6dc18fc4b908f1 0x37c3fb830b004a 0x1f8c1a38087163e)))) (q (q (q (w 0xacc3c3812505d6 0x1e8c1bc86310912 0x1e4401f816b04fe 0x69c3be40df8502) (w 0xa040b580df0912 0x5d411140df807e 0x37c01f84030e76 0xfe3ac82810f22)) (q (w 0x107c1be80670549 0x37e0ed871080cf 0x7ac092c5350605 0x19e2d1806682d7) (w 0x69e3b787ab07a5 0x168c20f83890549 0x10c3928ab1031e 0x1cec01f818f891a))) (q (q (w 0x1e443cc8011036f 0xa0610787be84ff 0x13b2159c1b90f0d 0xf3c28e43458c62) (w 0xdf427a82a5008a 0x1f82152c41f0b46 0x1fbc31886b50ef6 0x6dc074809d0ede)) (q (w 0xf921bfc79104fe 0x107c15283cb0fe6 0x1e7c06484870b2e 0xdfc0ba85a3010a) (w 0x6dc074827f007e 0x121c1a240858f22 0x7943ec42a58a0a 0x1dbc3be8977054a))))) (q (q (q (q (w 0xfc0db809d010a 0xe6201fc27f0f22 0xfc0ce83630742 0x6de26086c0810b) (w 0x9441d081a30731 0x1e1c1a0893a84ff 0x1cec13f876f06e2 0xa9605a88e084ff)) (q (w 0x1e8c3ac827f0109 0x5842154085807e 0xfc1a2c7a304ff 0x1df2042c73b010a) (w 0x21401f837f8ef2 0xe0e24086ac810b 0x2b405e85010f31 0x1e7c221831303ae))) (q (q (w 0x1e1c03582eb11b2 0x18ec2c183710c8a 0x1d643d1803f0efa 0x21601f8779010a) (w 0x10bc3e6819b0d65 0x11b4234820d0c1e 0x160c31c80c91412 0xe661c4864083af)) (q (w 0xe7e0d28489147d 0x246409b840f00b1 0xf4c3b743a38592 0xb243be864b06c6) (w 0x191413d833706f6 0x24f43cc43cf8742 0x1e7c560873b073e 0xa440d0439f8efa)))) (q (q (q (w 0x125439d41a18906 0x1df43b7839f0342 0x191413d833706e2 0xfc04283cf0742) (w 0xe8c2fd43e58f46 0x6941d0835b0a26 0x9441bd82c90c8a 0x4dc206805886b7)) (q (w 0x10840d285e10a46 0x236439d8a3f06b6 0x1e1c17581a50f3e 0xf3c1bd877d06e2) (w 0xe84322827b04a2 0x4dc21e8382826f 0x2141d0864507ca 0xfc3bc87a3007e))) (q (q (w 0x2160308790807f 0xb640264137807e 0x3ba0d2c535070a 0x3be4f7846b0756) (w 0x12e437d8a0b0fc5 0x16dc1fd85f9082e 0x2f8c1cd82af01de 0x12cc22680a102f6)) (q (w 0x5ec077c50f0826 0x1df41bc81a50966 0x5ee3d18583007e 0xfd4270811b001d) (w 0x14c25c84790a9a 0x12a41b2813b00aa 0xc4c1a382030172 0x1a1c16988a70a6a)))))) (q (q (q (q (q (w 0x5ec3c38a1f05d6 0xfc3be83790c76 0x301404586aa80a7 0x2d740c18a87134e) (w 0x18ec51d839b02e2 0x8dc5af8209056e 0xadc0e889d1047a 0xfc3be858300a6)) (q (w 0x1e443ac87a30f32 0x13c3964053826e 0x24cc2ef8b6080ab 0x1e1a045c1bf12c6) (w 0x2e60928bff143e 0x22e2c1831d0116 0xadc1c08bbf072d 0x1e8c030881d0116))) (q (q (w 0x1d640298791007e 0x64c25980ee80a7 0xde42c18167070a 0x1e7c56f81ce8117) (w 0x123c23c83c90a52 0xaf41a382030972 0xe6c175868705a6 0x20741bc808b0f0e)) (q (w 0x1df431d858302ce 0x1e8c01f87910f32 0x18401f408b80a6 0x1e1c50f82e081df) (w 0x3bc40e81570702 0x22c3c88053007e 0x160c0be40538eb2 0x1e8c3b7803303aa)))) (q (q (q (w 0x287c46d408b887e 0x25dc19b8a4c81df 0x1e44029803f0116 0x9f440e40538eb2) (w 0x1e4404e876f01d2 0xadc18c839c8117 0x203401f81810116 0x1e4404e876f0022)) (q (w 0x3bc4bb408b80a6 0xfc0748791103a 0x14c3c8809d0ede 0x1e440458b6b0116) (w 0x237a029c759007e 0x13ca045c0b50966 0x5dc0b989c90a92 0x2a445b83ab0966))) (q (q (w 0x2e2077c58303a2 0x1e4401f806103d6 0x51c14f40b980a6 0x86c01b8216824b) (w 0xde18e837d0a7e 0x15f40be81bf064d 0x1f643b78033006e 0x2e421f81250efa)) (q (w 0x1e4402987a30e76 0x4414f8798806f 0x14c3c88037013a 0x2e61d589ee806f) (w 0x496171820f0621 0x4de0c9818700d1 0x51e1d681dd1025 0xc0c3da80d501f5))))) (q (q (q (q (w 0x2fe404b40d5863a 0x220407840fb8786 0x1dbc0ed81a70efa 0x111407d879e82cf) (w 0x18743e1811906fa 0x1ed4067861b0c2e 0x2efc3cd830703e2 0x3ee2cb8105066e)) (q (w 0x25a073c0e7072d 0xb4c05e87870232 0x11e41e18203122a 0x5c630d861d088a) (w 0x1e1c1cb843105a5 0x1e7c0b8830706b2 0x33c3e1834706fa 0x3ec07381f10f6a))) (q (q (w 0x33e08280430b2e 0x7c43da82ed1045 0x165c2c280d90796 0x35423183370086) (w 0x33c3be831d0046 0xdc3c881670f32 0x8e02987a3007e 0x2c423881af026d)) (q (w 0x1e8c0b380230086 0x8e3c88053006e 0x2740c082230edd 0x1e44011873b018e) (w 0x219c1254023807e 0x2c610781b480a7 0xfc01b89050045 0x1c428440238f22)))) (q (q (q (w 0x1a7c386803109d2 0xe244ef85f68063 0x165c326824b037e 0x10c3b982dd069e) (w 0xde3ac87a30046 0xdec32286ed0569 0xdec046864480e3 0x1f3c2db8070811b)) (q (w 0xdc1bf834f06f2 0xc0a01bc0230f46 0x94c12b407186c2 0x125c08688e5008e) (w 0x12cc0a080a90756 0xc2023c34302ee 0x125c07c83ad0336 0x12cc0d880a9102e))) (q (q (w 0xdc43c340cf82ee 0x1e8c3b781b901ab 0x66432240d98046 0x3ee1b080e7874e) (w 0x92c1ec83d508b9 0x165c2fb85ff0712 0x3ec16d8644820b 0x72402340fb8eb2)) (q (w 0x33c227804910fe 0xd0c25980a90282 0x1ed2023c6371282 0x16dc1848105086e) (w 0x11c406879900b6 0x1cec3ac82dd061a 0x1df406a834f01f6 0xdc011803f0ef2))))))) (q (q (q (q (q (q (w 0x1e1a023c7a301b2 0x16e407283711282 0x15f439d87cf046e 0x8343b581d10c6e) (w 0xdc02387790efa 0x5ba01bc0230f46 0x7e2023cab10592 0x1261be837b0dda)) (q (w 0x42202dc1890595 0x11e02184bf008e 0xde01b80490045 0x1914162804f0a61) (w 0x8c1b1837106f6 0xb3c29940cf806e 0xd8c17840d586c6 0xdf416b81f881b3))) (q (q (w 0x3643be894501cb 0x39a06ac0d50eb2 0x3ee1b18759059e 0x41617287291311) (w 0x259c44a8b87075a 0x3ec2c181d50213 0x1dbc1c980d50e76 0x8c3d1834f0f32)) (q (w 0xb9c10840d5806e 0x2d1417f80a50c22 0x6fc326410d957e 0x1d6425980b511be) (w 0x4de3b78759059e 0x4dc0a0c1d50115 0x1fa401841378ede 0x72c12680f902d2)))) (q (q (q (w 0x41c0bb80b5170e 0xc625982e3158e 0xc40b3c22d0ef9 0xfc01187a30eb2) (w 0x1e6409b873b0282 0xfc3d180d50ede 0x1df2018c0370046 0x3560ca877304c6)) (q (w 0xd945c28703019d 0x6541b18645009e 0xdc018876f01aa 0xdc07d40cf8046) (w 0xd3c01140d58046 0x229c01640d581aa 0xb143c380eb0286 0x13ec0738371055e))) (q (q (w 0x238438f834f06c6 0x1dbc39d8abf0b06 0x1df41a780d8805b 0x8c06780d5005a) (w 0x1e1a016c7a3006e 0xdc1a782d50c02 0x33e3b78023005a 0x24d4167803d0485)) (q (w 0x1dcc3be82e309f6 0x1dbc3ac873b037e 0x8c01b873b019e 0xf41b88494807b) (w 0xf6016876f0046 0x1cec3b782d50fb5 0x29c08640cf869e 0x160c0ea80cf02ee))))) (q (q (q (q (w 0x10fc3b7802d007a 0x8c01f87a30062 0x16b41fe402d806e 0x63403c807f04f2) (w 0x9441d383710c8a 0x1d641a781eb059e 0xc601b802d0046 0xd3c39d82510119)) (q (w 0xb60118037005a 0xbac46c80c301c9 0xf61b887870efa 0xf201fc1990099) (w 0xc4016837f061a 0x8e01b80230f46 0xd8c1a782d701cd 0x5ac4bb8752805b))) (q (q (w 0x129409d403184a2 0x1cc3c84037970a 0x2c43df403d8046 0xf4c051827713f6) (w 0x16e42dd82e31062 0x18d40a3852b10fe 0x1e63d181db0046 0x1d6203fc7730eb1)) (q (w 0xf4046c0230366 0x33e0d980228187 0x1cec04d80b1156d 0x6c3f3827700f2) (w 0x21fc41888130b76 0x1e8c29581db05c6 0x1c1398a288037 0xf400d877d0eb2)))) (q (q (q (w 0x1e8c2be80c30046 0xb8c5c383f88037 0x1e6335819d03b6 0x1df408783570565) (w 0x1cec3c8875900f2 0x8c03987a30036 0x47c23a401b8186 0x13141e4847d070e)) (q (w 0x1e6419b87870866 0x1e7c06f87e70372 0xc3417184670e76 0xaca03cc0230f46) (w 0x1e401e877d06d6 0x1e600d80c30f46 0x1e62058c0df0f45 0x1cc3c880b102f2))) (q (q (w 0x21e3d180870046 0x21c3be854b021d 0x1cec3c88759019a 0x76c061801b00f2) (w 0x6e01180730f46 0x227c4a280bb0079 0xeac102831480f3 0x17c4fd8447090a)) (q (w 0x160c05b80a3126e 0x119c3cf86350f46 0xdc341405f8046 0x17c3cc8037870e) (w 0xbfc23383570f3e 0x28a4374877d0f0e 0x8c4e8889f03b6 0x65403c87a30b06)))))) (q (q (q (q (q (w 0x1c7c221405f807a 0x6a403cc63505c6 0x76c39d87870382 0x8c3d1889f0b06) (w 0x2e1a02fc05f007a 0xe32043c73b019a 0x1e4444f878706ae 0x8c039801b00be)) (q (w 0x1b942e782588037 0x17e32e82a10f7e 0x28e25885bb0171 0x11a00dc01b0edd) (w 0x160c3ac87990916 0x27a023c7a30afa 0x183417385bb09ae 0x1f9c180854914ea))) (q (q (w 0x1e8c0ed8635008e 0xf41a5802311e6 0x5439d40478036 0x6c1a58047002b) (w 0x5c59140478046 0x5e11c83c50572 0xe7a023c0470edd 0x1df41b4882b0342)) (q (w 0xd141a58773079a 0x8c03987910036 0xbe43d14047808e 0x1dbc023801b0e76) (w 0x11e21189248037 0x4c1e289c9145d 0x27ec3774013934a 0x40a04fc8a70466)))) (q (q (q (w 0x1e7c3da80d7090a 0x1fc3be84670eb2 0x2c61b08303032a 0x119c3cf80130661) (w 0x268440685490146 0xd8418181bf0c6a 0x6c01e80b10b06 0x303a05bc7a30046)) (q (w 0x7fa05cc0bd119a 0xb7c07f858b003e 0x203405b877d0172 0x2c411489a10c2e) (w 0xd8401181950606 0x7e39d801b007a 0x1efc36281130125 0x27ec14040b18d2a))) (q (q (w 0x2de32c89b912fa 0x124c435849109fd 0x4a44dc87c88173 0x70432c826913ae) (w 0x2ee1b587590f0e 0xcd441584ab11fd 0xc1c3da86190232 0x2dc3ac87870606)) (q (w 0xd8431a830d0056 0x80c461879e816f 0x1efc40c89970852 0x28c32c84d70112) (w 0x1e8c2be88130a92 0x22651480230c6a 0xc0c04487b50175 0x2b42a480b70efa))))) (q (q (q (q (w 0x28c00d803d06c2 0x8c31a852b003e 0xd8452287a30afa 0x4ea044c01b007a) (w 0xdb40cc83f10992 0x1e1c08c811f1056 0xc1c30d86190d8e 0x1d6418184bf0f6a)) (q (w 0x130c00140ad86c2 0xdb44018117023a 0xc2c2c686250c52 0xf242ac87870662) (w 0x2cfc0e089850972 0x131405682290b06 0x1e8c18684670f3e 0x10fc1b080e90c6a))) (q (q (w 0x11c1f040ad8046 0x178c3cf800f0792 0x11e25c859f065a 0x11c05bc6591451) (w 0xc0c30d863f0f62 0x18d4056877d060e 0x22400d8361003e 0xd845228023007a)) (q (w 0xd845e6801b007a 0x2e200fc01b007a 0x5dc01340478792 0x10fc33040278152) (w 0x12145fe40898046 0x119c3cf80430c9a 0x1dcc16e80230efa 0x17cc39b8562815b)))) (q (q (q (w 0xf8c1ee82550072 0x121409883c90f0e 0x4c3cf84b9013e 0x8c31a87a308ce) (w 0x1d432b89ba8027 0x1e7c26d8a5d0ce2 0xea4009877d0e0a 0x160c05189d10672)) (q (w 0x1e8c00d80ad0eb2 0x7c25980230c6a 0x9a009c73b0112 0x3bc3ac40398452) (w 0x1e8c00f80130072 0x119c24f879e8027 0x8c39d87730efa 0x6c0098799007a))) (q (q (w 0x1d6434387868073 0x2262044c35300eb 0x83440989a5002e 0x119c3ac857d03a2) (w 0x117200bc0230f46 0x10cc0c2847f0526 0x119c00b87990f3e 0x5e406873b0046)) (q (w 0x27e18383530f0d 0x5c3cc877d0356 0x8c01c803d0e76 0x5e00d8013101a) (w 0x25da01cc6590e29 0x204457940a386a6 0x21ac19580bd0216 0x209c3c3865905d6)))))))) (q (q (q (q (q (q (q (w 0x203401187990146 0x1df415889768147 0x7c01e80a30f32 0xeba051c01b0026) (w 0x27443e788130b76 0xebc12740ad8b06 0x2660fb8099096a 0x8c25680a50159)) (q (w 0x2b63d181d102ee 0x29407b80990f3d 0x5dc3d184ad0b06 0x2b42c189d10046) (w 0x28c3cc875903a2 0x4c00f87a3002e 0x1e8c103827e8027 0x4c03987910e76))) (q (q (w 0x1ff428e40178046 0x190401084810b9a 0xbac46c879f083e 0x8c32c866b0c6a) (w 0xac4135401f8f46 0x20dc3c3801f0efa 0x1cc3c8801b002e 0xe4200fc0130046)) (q (w 0x9b4272852302ca 0x190c320823b0c7e 0x8641b866b083e 0xecc0c882e90839) (w 0x52c2d387470a3a 0x190411d82f7090e 0x19ac00d8023083e 0x3041dc40998026)))) (q (q (q (w 0x203404c87988147 0x1cc3c8801b003e 0x26e43df401f8046 0x1e1c32c8005092e) (w 0x1df42dd836b0ba6 0x6c295802b10fe 0x2cfc0e880730f22 0x5c011863513a2)) (q (w 0x7c3ac87a30b06 0x16dc11540058026 0x10a40eb817f0efa 0x12e414b879f09a6) (w 0x1e440b0841f0576 0x8c59f81d100e6 0x4c00f87590b06 0x1600280170f46))) (q (q (w 0x1dac2e689df0bf5 0x1df200bc7a303a2 0x1b74376801706e6 0x19ac20f87470322) (w 0x7c3ac87a302c2 0x1cc3c880050f32 0x1e640bc80130046 0x1e4400f8161000a)) (q (w 0x8c3d1801300e6 0x19ac16e864a800b 0x19ac0ce83ea8027 0x6e0ca8470802f) (w 0x249200fc969170d 0x198401140999606 0x17a05dc0cf015b 0x1b44e481cb003a))))) (q (q (q (q (w 0x2bc192896d170e 0x119c31a852b0e76 0xb8c3d18023158e 0x14b432e803480bf) (w 0xd34058801d0db2 0x1b44e480b90396 0x25b406283c91062 0x1cec3cf80af064a)) (q (w 0xbc31a80bb00be 0x8c5638467000a 0x1e4200ec2e30f46 0x196439540358fea) (w 0x17e00280230caa 0x72c0af842d16ed 0x17c08282ff0c2a 0x51c295857d000e))) (q (q (w 0x1df438b806d1392 0x1e4439d80af004e 0xbc31a87a3006a 0x1d6400e80050046) (w 0x1e44387876e800f 0xbc0038759000a 0xd8a003c7990046 0x1dbc087836b092a)) (q (w 0x1e7a00ec0050c9e 0x1c0c28e84eb1582 0x107c243823b008a 0x14327876f0cd6) (w 0x81c39d801d0efa 0x8c03987910eb2 0xe4415686de803b 0x1401181650a22)))) (q (q (q (w 0x1b60ae8364806b 0x72058c04f1249 0x1cec05387a31692 0x2e41b587da8173) (w 0x5e00b87a3003a 0x1dba05cc0050c9d 0x1400b80bb8c9e 0x17342f38662802f)) (q (w 0x1141fa85fb0532 0x6dc215841f0976 0x8a400282d70cd6 0x5c0d18489003a) (w 0x760568017807a 0x20ba056c0b30e31 0x1d64167882b0eba 0x20c41a081bf0f0e))) (q (q (w 0x1fc3be80b50f8a 0x1fe3b78005003a 0x1e8a059c42b0039 0x8c43cf40c3854a) (w 0x12a448f80c30efa 0x1fc00e876f0166 0x1fe00e80050f16 0x24c30a86550f7d)) (q (w 0x2af409384410a8a 0x7c0ee81cb1772 0x2a401186350f46 0x7e17184b7095e) (w 0x7c2be82bb0121 0x1e8c087877d05c6 0x1bf42db807f0e76 0x743358005083e)))))) (q (q (q (q (q (w 0x7c50e833a803f 0x1fc39d876f0eb2 0x4b200fc005003a 0x1bf402287030dc2) (w 0x7c335841f0eb2 0x1cec054801d000a 0x6a424a401f80fe 0x2a400e876f11c2)) (q (w 0x1fc39d801f0f46 0x197c1568640803f 0x74002801f0eb2 0x12e42e686628123) (w 0x1a3a049c5ff0bf6 0x2ce46c80c905de 0x2cc02286e10f3d 0x1df40b480930e06))) (q (q (w 0xb5c3358665083e 0x1cec0548b3f02e6 0x7c03f801d000a 0x1e8c04885830452) (w 0x1fe00b8798803f 0x4c3ac401f803e 0x5c0178791003e 0x13bc1c840138046)) (q (w 0x8ec29182ad0e06 0x8c254841f0c82 0xd8c335819d05a2 0x24c2048c005003e) (w 0x107c2cb852704ea 0x24e083879f0902 0x244415804f029d 0x1d6440d873b0126)))) (q (q (q (w 0x4c3b782d70cd6 0x7c0ce800506c6 0x8c00b802f0f22 0x160c00281088027) (w 0x1f82048c7a303aa 0x96c3be81e10546 0x67400283630cd6 0x4c00b8023003e)) (q (w 0x1af41998138802f 0x1df403584430c22 0xb5c1b5815d1056 0x18d439d8b3f002e) (w 0x1e8c00985830046 0x7c0ce800506c6 0xb3200bc42b0027 0x11401a848d083e))) (q (q (w 0x1433580d9002e 0xd8c1c68013003e 0x1fc00e801f000a 0x156402782348027) (w 0x8941b589250db6 0xb5c1b188c30552 0xd8c01f882a802f 0x10fc009800505ae)) (q (w 0x1e1c0f08046803b 0x119c31a879f003a 0x10fc00380230efa 0x282c35c401d8026) (w 0x2a1c18780d10622 0x1b2c3c3882b00d6 0x54423380ad0142 0x160c01186350966))))) (q (q (q (q (w 0x1e8c009843f000e 0xf2425c83de803f 0x1d0c07c88170826 0x7c0bb80a9062e) (w 0x8c3be84670f3e 0x1e8c0098007003a 0x154492401d887e 0xb5c00e8195003f)) (q (w 0x26ac0094035800a 0x46c381403f8046 0x18740708097002e 0xc1c18182850c36) (w 0x8a401f879f06c6 0x1dbc1b58787000a 0xd4017873b0122 0x4c21f8007003a))) (q (q (w 0x1c143cf40178046 0x1cec1b58787007e 0xd600e80230c6a 0x134c26f80bd01a5) (w 0x142c07984270f3e 0x5dc05489af03ee 0x28400e830d006a 0x160c00b80ad0966)) (q (w 0x18d4009843f000e 0xbc3c887a30046 0x8a00bc023087e 0x1e7a00ec013102a) (w 0x5c0ca8799006e 0x4c011800506c6 0x4a00ec73b003a 0x5c3cc4007800e)))) (q (q (q (w 0x162c56686ba805f 0x4e45c280950246 0x24941ba804f06ca 0xdac32782d706e6) (w 0x141b181950ee6 0x7600e802f0e76 0x1e0416b804d1055 0x1ddc0ca80070d0e)) (q (w 0xd8c00b80130e6a 0x25143b74007800a 0x1c002877d0c9e 0x6c3a74035803a) (w 0x1e7c23f86cc8037 0x1df4233801b05c6 0x4c0ca80350062 0x8c31e8005002e))) (q (q (w 0x1e39d801d000e 0x48c004800d0401 0x13c1b28139170a 0xb5c1b9892506ea) (w 0x1dcc1b5802f0c9e 0x1c0028363032a 0x7b400740078e76 0x66408c806903be)) (q (w 0x574036813f0312 0x14f4578400986c6 0x2600287590012 0x18d400480470f0d) (w 0x8c00984670f3e 0x1b2004c02f0efa 0x57435e825f00b6 0x1416783630f46))))))) (q (q (q (q (q (q (w 0x4944fd80a2801b 0x4c011886b0072 0x6e3d1852b002e 0x3435e826515e1) (w 0x15f400d878702ba 0x1d6416780090a56 0x119c31a800506c6 0x8c00982e3077a)) (q (w 0xbc3be80b90ede 0x1ba004c0070f46 0x75403c8b33052a 0x2e43b780090b06) (w 0x8c3d1802f0efa 0x8a004c0070026 0x13f2006c01313f6 0xd8c1788925074a))) (q (q (w 0x173c337401b800a 0x24254801a803b 0xbfc2be815e8063 0x19c4391809b0bd2) (w 0x196416786f10dce 0xdac3c382e5077a 0x193c3b7800d0f46 0x1c3ac80170f32)) (q (w 0x2401186350026 0x15f431f400d800a 0x6c0a98af0806b 0xa3a00dc0170f32) (w 0xffc40981bf0162 0xb3c3d183630b6e 0x38c5744037800a 0xfdc28384d30636)))) (q (q (q (w 0xdc43f8547037e 0x214c3cf8651001a 0x196400b87990062 0x8c01a836b0f0e) (w 0x1d6400d852b0026 0x6c00e87a30012 0x1d641b587870cb2 0x2601180090c6a)) (q (w 0x18d42e583c11011 0x1e8c2c1802300ee 0x17c3ee400d8026 0x3200dc7a30c1a) (w 0x18d41c9801b1482 0x1dbc01181d50062 0x1400b87990c9e 0x1e8c0048583000e))) (q (q (w 0x134c341879e801b 0x8c250850714ba 0x160c00b87990026 0x27ec006401d8f46) (w 0x7540188635003a 0x1e64327876f0046 0x1e8c0048005002e 0x27e43f6400d8026)) (q (w 0x6c2e583ed0b9e 0x14ac00980050046 0xffc4fd87a3137a 0x1dc00689bd1026) (w 0x242c181d50062 0x18d43cc864f0ede 0x4c00280230f46 0xf40038393002e))))) (q (q (q (q (w 0x1e6405d8790800f 0x143a004c017000a 0x141f68bf50802 0x1c0bb8023095a) (w 0x1405d400d8026 0x151c1fb850e8037 0x20ba006c00d096a 0xa425f82470406)) (q (w 0x1aa432a800c803b 0x74295857d0c2a 0x3e447087590c6a 0x8bc1dc8691037e) (w 0x72c3498017095a 0x1e8c17183bd05fe 0x5dc01180f30182 0xb3c00380a70026))) (q (q (w 0x29c3be88e10eb2 0x1cec3d18007000a 0x2b2400a40058012 0x4c0118005001b) (w 0x52002c009000e 0x1c0118013048a 0x4c0118005001a 0xf2002c009000e)) (q (w 0x23400240098036 0xa443e5400d8012 0x8c00984670f3e 0x1df4004800d128a) (w 0x1f6c3ac40098f22 0x1dcc3d1800706d6 0xf400280090036 0x1cc0114005805e)))) (q (q (q (w 0x1e2a18005800a 0x12004c3bb0009 0x2b0c3c3400d9492 0x19d41f4804b0d8e) (w 0x5e0a280048027 0x119c3cf84c50025 0x163c002877d084a 0x15a40024013800a)) (q (w 0x18ac21b812a8037 0x18b41f4804b0b26 0x4c0028347084a 0x15cc00240138ede) (w 0x8e5108004803b 0x273a014c6c70f0d 0xbe002862d086a 0x1a1424588870eb5))) (q (q (w 0x141f4862d076e 0xd631680048063 0x1201bc5950009 0xed40024039876e) (w 0xfe3178004807b 0x12023c1f30009 0x1d34002404d962e 0x16e29c800480ab)) (q (w 0x1202fc53b0009 0x1554002406b8abe 0x1be2e2800480db 0x12039c5910009) (w 0x7a400240778aa6 0x2360fe800480ff 0x12048c1f50009 0x16fc00240938ab6)))))) (q (q (q (q (q (w 0x25e2258004812b 0x1204dc8b50009 0x14bc00240a3918e 0x2c62688004815b) (w 0x1201dc03b0009 0x2c9c00240b3860a 0x2ee45980048173 0x12060c8850009)) (q (w 0x2e3400240c396a2 0x32657d8004818b 0x12067cbe70009 0x14400240d1974e) (w 0x34e23b800480a3 0xc8a06ac4190009 0x2f6c00240d7800e 0x37e097800481b3))) (q (q (w 0x12070c1110009 0x2e0c00240e389ee 0x39e2ae800481cb 0x12003c007065d) (w 0x109400240e98582 0x3be141800481d7 0x1207bc6470009 0xca400240f9867a)) (q (w 0x3fe478800481f7 0x12081c8870009 0x18cc0024105872a 0x42e2ba80048213) (w 0x12086c4530009 0x84c002410f838e 0x44e38480048223 0x1207ec0fd0009)))) (q (q (q (w 0x6b400241178d0a 0x48e0f18004823b 0x1200cc0190009 0x180c00241258492) (w 0x4a63ad8004824f 0x12095c1e70009 0x1e24002412d877e 0x4c60b68004825f)) (q (w 0x1209bc51b0009 0x7bc002413f94a2 0x50e37a80048283 0x120a2c7f90009) (w 0x1464002414783f6 0x5461d880048297 0x120a9c21d0009 0x12c002405d80ba))) (q (q (w 0x160aa80048097 0x3c5b3856f0fa1 0x45c0a381250172 0x12e407580350072) (w 0x4e009876f0b3e 0x1b1c3c38ac30bb5 0xd4233879f098a 0x12e25c80eb0096)) (q (w 0x220a3c38d0f0d 0x392025c77d0096 0x2743c841558fde 0x58619f873082bf) (w 0x1cec04e80490f21 0x1e42025c0130096 0xbc05c41658c7e 0x3ac3ac889f0f0e))))) (q (q (q (q (w 0x45c04e81650b3e 0x4c39d804b003a 0xd409f83088027 0x4e0188012803b) (w 0x3ba017c7550ea1 0x163407440318286 0x131407584b90792 0x1e62018c0310097)) (q (w 0x27614e82ff015e 0x6fc0958025050e 0x3ac25c80e900da 0xdbc23740258026) (w 0x274311870b094e 0x3a401281bf0256 0xc40b086f702a2 0x20aa036c01301d6))) (q (q (w 0x35a04ec1431606 0x35e19b8363002a 0xa24071809d1149 0xfcc25f8143059e) (w 0x6ec16b8288813b 0x12e41e480e30b1a 0x27604e861701d6 0x3a627c815b08e5)) (q (w 0x27603680d70139 0x45e56588170f31 0x229423283d1012d 0xa241d4811701da) (w 0x12fc0a182cf026e 0x1df208bc3f30026 0x11e205fc5bd017e 0x8d414581bb00ee)))) (q (q (q (w 0x11bc2538133051e 0x3b40008189058a 0x1bdc08b802f017e 0x187406b809d02c2) (w 0xfcc075806d0c2e 0x9437b402f8026 0x186430f803102c2 0x290c3364025805e)) (q (w 0x1f2017c4a709a6 0x1df2036c4c501d6 0xc10180bd11da 0x1b4251876f01c6) (w 0xd2c00a40038872 0x1b41ab855680db 0x209c00a406d8ede 0x3c08d802e80ef))) (q (q (w 0x158c06f82150b9a 0x1dc25f843901d6 0x186431a806d0ede 0xe01288070006) (w 0x2bc17181cd05fd 0x1e6439d877d0eb2 0x94001876f005f 0xa2001c04d0026)) (q (w 0x25b401383370aae 0x1e6439d877d019a 0x12e43b7802f0452 0x3ac0018807098a) (w 0xa43be40038026 0x6425c813c804b 0x113c3cf81bf0752 0x1df4057810712a6))))))))) (q (q (q (q (q (q (q (w 0x12a43b787990e76 0x1b1a001c0130006 0x1d9426280eb0972 0x38403440198ece) (w 0x139c15580db0f2e 0x12e42b183c901c6 0x92013c0eb090a 0x9626280eb0972)) (q (w 0x9a014c34b11e5 0xa404740278872 0x643cc877d0f0e 0x9c40340198026) (w 0x9941fa40038006 0xb3c09b8289007a 0x186409080e70286 0x1e2013c3550062))) (q (q (w 0x9a014c0af1332 0x1c0c40380250006 0x4f407740258006 0xbc41884bf037e) (w 0x1cec3be876f015e 0x9e00980250f32 0x20ac41782030fbd 0xbd4025402f897e)) (q (w 0x1df43b7802f0972 0x9400c80270c6a 0xe40380030172 0x6601f804701dd) (w 0x3ac25c86c7013d 0x1314001877d007e 0x4c0424003900e 0x9e009881c804b)))) (q (q (q (w 0xc017c1c50f21 0x4c3cc40038026 0xf601e806a8063 0x94025c0030091) (w 0x1b203bc0d900db 0x2cc26e40798036 0x80c169878706b2 0xdf418f407d8c76)) (q (w 0xc03e834701d6 0xe3be807700da 0x1e43ac8b6b0f21 0xe00180770096) (w 0x12043cf88d90e75 0x107c11d804502b2 0x12e17184bf0cd6 0x1df2036c19d0e49))) (q (q (w 0xc036876f0096 0xce01983208097 0x12c036c76f0f22 0x19c01340778026) (w 0x9e00180770096 0x107c16b804d0bfd 0x444368404b8cd6 0x19ac215841f04c2)) (q (w 0x2c0a940678972 0x24b42fb400b81ce 0x12e433582d7009a 0x1084415878680ef) (w 0x13403b85ff0cb2 0xc25c866b05ae 0x9cc0a340778ffe 0x1d6417182f30fd6))))) (q (q (q (q (w 0x1dbc03b87990efa 0x1b401380130006 0x1de02480278026 0x168c1ed808309e9) (w 0x1e44008873b06fa 0x1cec0cb80130f32 0x1dc3cc87910022 0x460098003004e)) (q (w 0x1cec025834b1771 0x4c3cc84bf040e 0x9e00980330f22 0x1df203bc34b05f9) (w 0x1dbc0088003004e 0xcc0258790804f 0x2a03cc4b90026 0xd2c491400b8972))) (q (q (w 0x9c3be875900f2 0x463b780110006 0x107c06a81110c09 0x44013c37d0b46) (w 0xd8405140118006 0x1e4407e832080f3 0xfc023822900f2 0xddc3c8407d8026)) (q (w 0x4c00c807d0042 0x15a00cc0110006 0x4e413380450482 0x86335819d0276) (w 0x1a203ec4b90295 0x4542ce80b90b12 0x3c01081190236 0x19ac038807f011a)))) (q (q (q (w 0x8600d83610972 0x1e64005881f0f3d 0xfc04983a90026 0x1cec00987990152) (w 0x47a005c4b901d6 0xfd4056878706a6 0xfc058841f0222 0x12e407580550efa)) (q (w 0x1fc046800f0cd6 0x2e39d80210016 0x2a010c03f1341 0x108403d400b80fa) (w 0x99c2e3805709c6 0x47c0c581390172 0x2cc07f800f0232 0x1543338bbf032e))) (q (q (w 0x207419083370972 0x3ac00c800b0f22 0x9c00880030026 0x24b42b140038006) (w 0x1e1c32c832d0f3e 0x18d4001859f01d6 0xc1b587990972 0x74c1c5400b8026)) (q (w 0x1dbc39d875912a6 0x2c01240118966 0x12e4351804a8017 0x1dbc39d80af0f0e) (w 0x2c001836b0062 0x1de400980c70f22 0x2e009881d0006 0x167c07580b70659)))))) (q (q (q (q (q (w 0x1e7c03380130f32 0x2494032806308ae 0x12e400581950006 0x5343b740198092) (w 0x2e00c800b0006 0x1b200cc0430215 0x9a012c00b0026 0x94009800b010a)) (q (w 0x4c010881c8017 0xc843c840258016 0x4c183833706c2 0x3a013c00b007e) (w 0x1e440ab82e10442 0x6407d80270b3e 0xc1c1b0830900fe 0x2c01f8003004a))) (q (q (w 0x12e41e4823e8033 0x2324287879f0826 0x1e6405484b302ee 0x2043cf40258026) (w 0x20dc32181530002 0x12e43ac80130f32 0x1e64054803f024a 0x1cec06c80250026)) (q (w 0x640058013103a 0x6f42d9826e8003 0x3c03f821f0a6e 0x167c07584b90442) (w 0x18c032812701f6 0x8c1a98925033e 0x94009802e804b 0xfc0f283068027)))) (q (q (q (w 0x4c012801b004f 0xc00580190002 0x117c0488b668003 0x48c01c8035021a) (w 0xdc0a180988007 0x2e1405c80c08017 0xf1a001c00315e2 0x10d45b3812d00ba)) (q (w 0x4e01a845f0c52 0x83417d81450f3d 0x1dbc3be875905c6 0x6600080030e76) (w 0x2bc402d835f01f1 0x3da009c0390026 0x524009805f0256 0xc00c876f0eb2))) (q (q (w 0xd7401e400381ea 0x1e62009c143006e 0x10441540038006 0x50c2e182c3044e) (w 0x660008037059e 0x643ac80290059 0x1cec3b7877d02ba 0x661b5800306ae)) (q (w 0x2bc41881d907dd 0x1dbc3be800105c6 0xdac00c80030e76 0x25c15381008033) (w 0x13414484ab04e2 0x40a1803701a6 0xf5c074401b87e6 0x1e7c254809700d2))))) (q (q (q (q (w 0x113c255825d009e 0xa2414780bb103e 0x13409883a90136 0x6c000814301a6) (w 0x6e05782cf06c6 0x16cc2558101012d 0x1c0c1fa828900d6 0x4c39d876f0036)) (q (w 0xd8c01b82cf0286 0x1d43be40138002 0x400c80030026 0x1dbc2bc87868027) (w 0xc009801b8e76 0x82c52a40138032 0x275c1d4828d115e 0x134039877900d6))) (q (q (w 0x74c0df85810c6e 0xb945c380010386 0x1cec3b787590f0e 0x4c00580190006) (w 0x6400d80028017 0x14a001c0210016 0x4039804305ba 0x32408181288017)) (q (w 0x1cc01a80390916 0x65416b801e8027 0x25143be40198006 0x643b7801b8eb2) (w 0x6600080030282 0xa00fc6a5071d 0x1f8c3ac400b8016 0x1dbc3be82e30016)))) (q (q (q (w 0x5243ac400b8002 0x643b7800b0ee6 0x12a001c0210006 0x194c055400b80e6) (w 0x11405c80950a46 0x107c335823b0c82 0x860ce80198002 0x2c3cc81cd010d)) (q (w 0x1dbc01087590012 0x121c0aa40218006 0xa603c8758804b 0x1bb429184ef0171) (w 0x17342fa85fd008a 0x19ac039877d0ed6 0xa4000819d083e 0xac00540298ba6))) (q (q (w 0x82015c0010efa 0x1bb2010c0030052 0xb34022812f02c6 0x674215841f0cd6) (w 0xe0018021091a 0x8601b80470131 0x50c48686210225 0x29c0bb80150696)) (q (w 0x12a423e84330e76 0x19244864015818a 0x1dbc0538177002a 0x11f421980030e76) (w 0x1c6a00ac0c50952 0xa6c418871f1332 0x1df43ac8663163a 0x1c3cc40298002))))))) (q (q (q (q (q (q (w 0x1df40148015000f 0x1cec3b780a708c6 0x12a448640158006 0x5dc21980c508fa) (w 0xc39d876f014e 0xa016c0150ca2 0x443bc402f845a 0x540168799005e)) (q (w 0x342008c0030ede 0x843be800708fa 0x1df2003c4630006 0x1d644d786130fc6) (w 0x5600087990006 0x28400a830d0f81 0x12cc05480f3014a 0x1d642c081450f32))) (q (q (w 0x18dc0bb8011000e 0x400184630e76 0x1f141a58050800f 0x1dbc0018167014e) (w 0x565de87988023 0x463b780030022 0x29c00882190051 0xc39d879f0ede)) (q (w 0xfc1844011800e 0xa606c80108043 0xdc43c382eb05f5 0x1e7c3be8807041a) (w 0x117a016c0010eb2 0x104c03980cf0212 0x136c0fb84a90a1a 0x1e6401c8177007e)))) (q (q (q (w 0xa401687791386 0xf2c008873b0f3e 0x1e0008003000e 0x121402180cb0239) (w 0xb8c03b81408023 0x5143cc80b50efa 0x1122014c76f0006 0x22c0e981c314aa)) (q (w 0xa43ac8581041a 0x5143cc84b3016a 0x43b780030efa 0x3740cf88288053) (w 0x7e014801f0ca2 0x4438280890ef9 0x1c31b801f0046 0x122c07240118002))) (q (q (w 0x297420980ce803f 0x1dbc082801a8053 0x12a401487790002 0xf2c003848b003e) (w 0x5400080110f3e 0x443cf80030ede 0x540028758802b 0x1a1c3be4005800e)) (q (w 0x1e00083530f0e 0x1c3bc84db17a1 0x8c1a98787000a 0x442c3879f002a) (w 0x1ab432240058002 0x141d08481087a 0x148c0a78366800f 0xec36e806f00b2))))) (q (q (q (q (w 0xe8400183990476 0x46002841f0016 0x30c32082ab0821 0x56000803f021e) (w 0x1411d80450021 0xb3424c84ce8023 0x10ac20f80731252 0x6e002848d0006)) (q (w 0x1b72004c0050011 0x1400c8641055a 0x6409a87588033 0x14001800b0696) (w 0x243cc873b0ede 0x2c00280148017 0x11437080b8802b 0x12041a886ed0bfe))) (q (q (w 0x66039866b083e 0x207c1d481030bb9 0x1cc13580190f3e 0x2a401f80050cd6) (w 0x1d6401580010006 0x140048799002a 0xaa001c00b0e76 0xf2c00887590ef2)) (q (w 0x14001873b000e 0x641e540038002 0x400180050036 0x248c3ac40038012) (w 0x3643ac40058efa 0xc0af876e800f 0xc3c840098e76 0x4606c80088017)))) (q (q (q (w 0x1a00ac27d0011 0xc64004800b119e 0x2c0c08009007e 0x2a003c73b002a) (w 0x3200ac0070fa6 0x360048015066e 0x345b580110eb1 0x1e012800b000e)) (q (w 0x22006c01d0011 0xd240ba8785002e 0x1cec0058007001a 0x1c063800a800f) (w 0x214004c013000f 0xcc3b7400d8006 0xb1c09740118012 0x4400385a3009a))) (q (q (w 0x1a006c00d0016 0x240198011831e 0x1e740058061000a 0x24001800d0ede) (w 0x1eac1908010800b 0x3c2008c00900c2 0x1dbc3ac87eb05ca 0x2c3d583210022)) (q (w 0x16004800d000a 0x2006c0090641 0xafc00040118ac2 0x12340034013800e) (w 0x63438000800f 0x9a004c0090ccd 0x36400240038006 0x1409f8020802b)))))) (q (q (q (w 0x1d64008877c802f 0xfc1ac830b037e 0x2c0028015002e 0x1e1c000877c8023) (w 0x600a80110eb2 0x3418e8013001d 0xc24183807f066e 0xfc005800101f6)) (q (w 0x1012000c015000a 0x1c2fa80b9008a 0xde42d18073083e 0x1d641a482b71196) (w 0x40058009002a 0xc3be4007802e 0x40058009000e 0x17000a))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h60 h62 h64 h74 h89 h92 h95 h100 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481076 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z914,(R u37 Z1913 37),(R u57 Z2919 57)⟩,⟨(R u71 Z367 71),Z1120,(R u100 Z2254 100),(R u120 Z3299 120)⟩,⟨(R Z594 u74 74),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2434 u103 103),Z3703⟩,⟨Z777,(R u95 Z1592 95),(R u60 Z2656 60),Z4056⟩⟩,⟨⟨(R u65 Z65 65),Z961,(R u100 Z2055 100),(R u121 Z2936 121)⟩,⟨Z447,(R u95 (R u71 Z1163 71) 95),(R u101 Z2313 101),Z3353⟩,⟨(R Z647 u69 69),Z1447,Z2484,Z3822⟩,⟨Z802,(R u95 Z1636 95),(R u37 Z2716 37),(R (R Z4151 u62 62) u126 126)⟩⟩,⟨⟨(R u100 Z186 100),Z1000,Z2122,(R u57 Z3012 57)⟩,⟨Z496,(R Z1206 u56 56),Z2366,Z3443⟩,⟨(R Z704 u74 74),Z1506,(R u121 Z2532 121),Z3962⟩,⟨Z865,(R Z1763 u97 97),(R u120 Z2783 120),Z865⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1053,(R Z2169 u74 74),(R u121 Z3143 121)⟩,⟨Z535,(R u120 Z1228 120),Z2394,Z3632⟩,⟨(R u95 (R u71 Z748 71) 95),Z1538,Z2594,(R (R Z4015 u62 62) u126 126)⟩,⟨Z892,(R u100 Z1867 100),(R u120 Z2837 120),Z892⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z922,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨Z387,Z1124,Z2262,Z3317⟩,⟨(R (R Z598 u74 74) u92 92),(R (R (R Z1338 u74 74) u89 89) u92 92),(R (R Z2457 u44 44) u176 176),Z3746⟩,⟨Z787,(R u95 Z1598 95),Z2677,Z4064⟩⟩,⟨⟨Z141,Z970,(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨Z453,(R u95 (R u71 Z1172 71) 95),Z2329,Z3385⟩,⟨Z664,(R (R Z1469 u31 31) u157 157),Z2488,Z3854⟩,⟨Z809,Z1712,(R u101 Z2732 101),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨Z264,(R Z1020 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z503,Z1213,(R Z2376 u126 126),Z3469⟩,⟨(R u7 Z714 7),Z1514,(R (R Z2563 u58 58) u178 178),Z3972⟩,⟨Z871,(R u100 Z1799 100),(R u120 Z2795 120),Z871⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1067,(R (R Z2193 u44 44) u171 171),Z3211⟩,⟨Z546,(R u57 Z1245 57),(R Z2408 u39 39),Z3647⟩,⟨Z759,(R Z1551 u126 126),(R Z2616 u179 179),Z4025⟩,⟨Z899,(R u37 Z1876 37),(R Z2858 u103 103),Z899⟩⟩⟩,⟨⟨⟨Z35,Z935,Z1957,(R u57 Z2927 57)⟩,⟨(R u1 Z401 1),Z1129,(R u37 Z2278 37),Z3322⟩,⟨(R Z621 u5 5),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2463,Z3754⟩,⟨Z794,(R u95 Z1605 95),(R u120 (R u100 Z2685 100) 120),(R (R Z4077 u62 62) u126 126)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z977,(R Z2086 u33 33),(R u121 Z2982 121)⟩,⟨Z457,Z1183,Z2340,Z3412⟩,⟨(R Z678 u142 142),(R (R Z1473 u31 31) u157 157),(R u57 Z2499 57),Z3943⟩,⟨(R u1 Z823 1),(R (R Z1735 u33 33) u36 36),(R u101 Z2740 101),(R u1 Z823 1)⟩⟩,⟨⟨Z288,Z1025,Z2144,(R u121 Z3041 121)⟩,⟨(R Z515 u3 3),Z1220,(R Z2381 u126 126),Z3524⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1526 u62 62),Z2574,Z3982⟩,⟨Z877,(R u100 Z1848 100),Z2819,Z877⟩⟩,⟨⟨(R u7 Z341 7),(R Z1075 u69 69),Z2218,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z557,(R u57 Z1253 57),Z2414,Z3665⟩,⟨Z768,(R u95 Z1583 95),Z2642,Z4033⟩,⟨Z904,(R u101 Z1892 101),(R u120 Z2889 120),Z904⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z950,(R u120 (R u100 Z2049 100) 120),(R u121 Z2931 121)⟩,⟨Z441,(R u7 Z1145 7),(R u101 Z2304 101),Z3327⟩,⟨Z631,(R u95 Z1384 95),Z2477,Z3816⟩,⟨Z798,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2700,(R (R Z4138 u62 62) u126 126)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z994 u28 28) u148 148),(R u121 Z2102 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z461,Z1194,(R Z2353 u62 62),Z3424⟩,⟨(R Z699 u74 74),Z1501,(R u121 Z2519 121),Z3954⟩,⟨(R u65 Z843 65),(R u100 Z1753 100),Z2760,(R u65 Z843 65)⟩⟩,⟨⟨(R Z298 u69 69),Z1041,(R Z2165 u74 74),(R u57 Z3118 57)⟩,⟨Z525,(R u120 Z1224 120),Z2386,Z3601⟩,⟨(R u71 Z740 71),Z1531,Z2590,(R (R Z3997 u62 62) u126 126)⟩,⟨Z881,(R u100 Z1862 100),(R (R Z2830 u39 39) u56 56),Z881⟩⟩,⟨⟨(R u71 Z362 71),Z1087,Z2222,(R u95 Z3255 95)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1305,Z2421,Z3689⟩,⟨Z772,(R u95 Z1588 95),Z2646,Z4042⟩,⟨Z908,(R u37 Z1907 37),(R u120 Z2908 120),Z908⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z917,(R u101 Z1932 101),(R u57 Z2920 57)⟩,⟨(R u71 Z368 71),Z1121,Z2256,Z3300⟩,⟨(R (R Z595 u74 74) u92 92),(R (R (R Z1335 u74 74) u89 89) u92 92),Z2435,Z3706⟩,⟨Z778,(R u95 Z1594 95),(R u60 Z2662 60),Z4057⟩⟩,⟨⟨(R u65 Z67 65),(R Z964 u67 67),(R u120 (R u100 Z2056 100) 120),(R u121 Z2937 121)⟩,⟨Z450,(R u71 Z1167 71),(R u101 Z2316 101),Z3359⟩,⟨(R Z651 u69 69),Z1456,Z2485,Z3823⟩,⟨Z803,(R u95 Z1641 95),(R u37 Z2719 37),(R (R Z4156 u62 62) u126 126)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1017 u92 92),Z2126,(R u57 Z3014 57)⟩,⟨Z497,Z1209,Z2368,Z3445⟩,⟨Z705,Z1508,Z2541,Z3964⟩,⟨Z866,Z1765,Z2786,Z866⟩⟩,⟨⟨(R u71 Z320 71),Z1054,Z2170,(R u121 Z3144 121)⟩,⟨Z538,(R u57 Z1239 57),Z2401,Z3635⟩,⟨(R u71 Z749 71),Z1540,Z2606,Z4016⟩,⟨Z894,(R u100 Z1868 100),(R u120 Z2839 120),Z894⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z924,(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨(R u1 Z389 1),Z1126,(R u100 Z2264 100),Z3318⟩,⟨Z599,(R (R Z1339 u74 74) u89 89),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3750⟩,⟨Z788,(R u95 Z1600 95),(R u120 (R u100 Z2679 100) 120),Z4070⟩⟩,⟨⟨Z155,Z971,(R u57 Z2070 57),(R u121 (R Z2945 u89 89) 121)⟩,⟨Z454,(R u71 Z1174 71),Z2330,Z3386⟩,⟨Z665,(R (R Z1470 u31 31) u157 157),(R u57 Z2490 57),Z3866⟩,⟨Z811,Z1729,(R u101 Z2734 101),Z811⟩⟩,⟨⟨Z284,(R Z1021 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z509,(R u120 Z1215 120),(R Z2378 u126 126),Z3472⟩,⟨(R u7 Z716 7),Z1517,(R (R Z2565 u58 58) u178 178),(R (R Z3978 u62 62) u126 126)⟩,⟨Z873,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2804 u126 126),Z873⟩⟩,⟨⟨Z334,(R Z1070 u69 69),(R (R Z2194 u44 44) u171 171),Z3225⟩,⟨Z547,(R u57 Z1248 57),Z2409,Z3651⟩,⟨Z761,(R u95 Z1580 95),(R Z2618 u179 179),Z4026⟩,⟨Z901,(R u37 Z1885 37),(R u120 Z2886 120),Z901⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z945,Z2011,(R u57 Z2928 57)⟩,⟨(R Z410 u137 137),(R u7 Z1132 7),(R u37 Z2285 37),Z3323⟩,⟨(R Z623 u5 5),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2466,Z3756⟩,⟨Z795,Z1606,(R u120 Z2686 120),Z4132⟩⟩,⟨⟨Z178,Z982,(R u121 Z2093 121),Z2999⟩,⟨Z458,Z1184,Z2342,Z3413⟩,⟨Z680,(R u95 Z1487 95),(R u57 Z2503 57),Z3944⟩,⟨(R u1 Z830 1),(R u100 Z1749 100),(R u101 Z2742 101),(R u1 Z830 1)⟩⟩,⟨⟨Z290,Z1027,Z2145,Z3105⟩,⟨(R Z519 u3 3),(R u120 Z1221 120),Z2382,Z3545⟩,⟨(R u71 Z733 71),Z1527,Z2582,Z3990⟩,⟨Z878,(R u100 Z1852 100),Z2821,Z878⟩⟩,⟨⟨(R u7 Z342 7),Z1076,Z2219,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z1254 57),Z2415,Z3666⟩,⟨Z769,(R u95 Z1584 95),Z2643,Z4034⟩,⟨Z905,(R u101 Z1901 101),(R u120 Z2893 120),Z905⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z952,(R u120 Z2051 120),(R u121 Z2932 121)⟩,⟨Z443,(R u7 Z1148 7),(R u101 Z2307 101),Z3328⟩,⟨Z632,(R u95 Z1385 95),Z2480,Z3817⟩,⟨Z799,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u37 Z2703 37),Z4139⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z995 u28 28) u148 148),(R u121 Z2106 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z462,Z1196,Z2356,Z3425⟩,⟨(R Z701 u74 74),Z1502,(R u121 Z2523 121),(R (R Z3958 u62 62) u126 126)⟩,⟨(R u65 Z849 65),(R u100 Z1754 100),Z2772,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1046 u5 5),(R Z2166 u74 74),(R u57 Z3123 57)⟩,⟨Z526,Z1225,Z2388,Z3602⟩,⟨(R u71 Z742 71),Z1532,Z2591,Z3998⟩,⟨Z882,(R u100 Z1864 100),(R u120 Z2833 120),Z882⟩⟩,⟨⟨(R u71 Z363 71),Z1091,Z2250,(R u95 Z3257 95)⟩,⟨Z579,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2427,Z3690⟩,⟨Z774,(R u95 Z1589 95),Z2647,Z4045⟩,⟨Z909,(R u37 Z1908 37),(R u120 Z2909 120),Z909⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z919,(R u101 Z1933 101),(R u57 Z2921 57)⟩,⟨(R u71 Z369 71),Z1122,(R u100 Z2258 100),(R u120 Z3310 120)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R Z1336 u89 89) u92 92),Z2439,Z3742⟩,⟨Z780,(R u95 Z1595 95),(R u120 Z2674 120),Z4058⟩⟩,⟨⟨(R u65 Z71 65),(R Z966 u67 67),(R u120 Z2057 120),(R u121 Z2939 121)⟩,⟨Z451,(R u95 (R u71 Z1169 71) 95),(R u101 Z2317 101),Z3382⟩,⟨Z652,Z1457,Z2486,Z3824⟩,⟨Z804,(R u95 Z1642 95),(R Z2722 u181 181),(R (R Z4160 u62 62) u126 126)⟩⟩,⟨⟨(R Z188 u67 67),(R Z1018 u92 92),Z2135,(R u57 Z3015 57)⟩,⟨Z499,Z1210,Z2370,Z3446⟩,⟨(R u7 Z707 7),Z1511,Z2551,Z3965⟩,⟨Z868,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u120 Z2791 120),Z868⟩⟩,⟨⟨(R u71 Z321 71),Z1058,Z2188,(R u121 Z3149 121)⟩,⟨(R Z540 u67 67),(R u57 Z1242 57),(R Z2404 u39 39),Z3644⟩,⟨(R u95 (R u71 Z751 71) 95),Z1543,Z2613,Z4017⟩,⟨Z895,(R u100 Z1869 100),(R u120 Z2841 120),Z895⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z926,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨(R u1 Z392 1),Z1127,(R u100 Z2267 100),Z3319⟩,⟨Z605,Z1341,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨Z790,(R u95 Z1603 95),(R u120 Z2680 120),Z4071⟩⟩,⟨⟨Z158,Z973,(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨Z455,(R u95 (R u71 Z1175 71) 95),Z2333,Z3388⟩,⟨Z668,(R (R Z1471 u31 31) u157 157),(R u57 Z2493 57),Z3868⟩,⟨(R u1 Z814 1),Z1732,(R u101 Z2736 101),(R u1 Z814 1)⟩⟩,⟨⟨Z285,(R Z1022 u92 92),(R (R Z2142 u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z512,(R u120 Z1217 120),(R Z2379 u126 126),Z3475⟩,⟨(R u7 Z720 7),(R Z1524 u62 62),(R (R Z2566 u58 58) u178 178),Z3979⟩,⟨Z875,(R u100 Z1845 100),Z2806,Z875⟩⟩,⟨⟨(R u7 Z339 7),(R Z1072 u69 69),(R (R Z2195 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z548,(R u57 Z1250 57),Z2411,Z3661⟩,⟨Z764,(R u95 Z1581 95),Z2639,Z4028⟩,⟨Z902,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2887 120),Z902⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z947,Z2026,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u65 Z424 65),(R u7 Z1135 7),(R u37 Z2291 37),Z3324⟩,⟨Z626,(R (R Z1365 u28 28) u155 155),Z2475,Z3757⟩,⟨Z796,(R (R (R Z1627 u28 28) u31 31) u160 160),(R u100 Z2689 100),Z4134⟩⟩,⟨⟨Z179,(R (R Z991 u28 28) u148 148),(R u121 Z2096 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z459,Z1187,Z2344,Z3415⟩,⟨Z687,(R Z1498 u89 89),(R u57 Z2506 57),Z3951⟩,⟨(R Z833 u145 145),(R u100 Z1750 100),Z2748,(R Z833 u145 145)⟩⟩,⟨⟨Z293,Z1028,Z2148,(R u57 Z3116 57)⟩,⟨Z522,Z1222,Z2383,Z3548⟩,⟨(R u71 Z736 71),Z1528,Z2588,Z3991⟩,⟨Z879,(R u100 Z1857 100),Z2824,Z879⟩⟩,⟨⟨(R u7 Z343 7),Z1078,Z2220,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1288,Z2418,Z3668⟩,⟨Z770,(R u95 Z1585 95),Z2644,Z4035⟩,⟨Z906,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2906 120),Z906⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z956,(R u120 Z2053 120),(R u121 Z2933 121)⟩,⟨Z444,(R (R Z1151 u31 31) u151 151),(R u101 Z2310 101),Z3351⟩,⟨Z635,(R u95 Z1386 95),Z2482,Z3820⟩,⟨Z800,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 Z2710 37),Z4142⟩⟩,⟨⟨Z184,(R (R Z996 u28 28) u148 148),(R u121 Z2109 121),(R u57 Z3010 57)⟩,⟨Z493,Z1199,Z2359,Z3427⟩,⟨Z702,Z1503,(R u121 Z2525 121),Z3960⟩,⟨(R Z859 u89 89),Z1755,(R (R Z2777 u56 56) u62 62),(R Z859 u89 89)⟩⟩,⟨⟨(R u7 Z305 7),Z1050,(R Z2167 u74 74),(R u57 Z3124 57)⟩,⟨Z529,(R u120 Z1226 120),Z2389,Z3604⟩,⟨(R u95 (R u71 Z745 71) 95),Z1534,Z2592,Z3999⟩,⟨Z884,(R u100 Z1865 100),(R u120 Z2834 120),Z884⟩⟩,⟨⟨(R u71 Z364 71),Z1108,(R u100 Z2251 100),Z3258⟩,⟨Z581,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2432 u103 103),Z3691⟩,⟨Z775,(R u95 Z1590 95),(R u60 Z2649 60),(R (R Z4048 u62 62) u126 126)⟩,⟨Z910,(R u37 Z1910 37),(R u120 Z2910 120),Z910⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z921,(R u101 Z1936 101),(R u57 Z2922 57)⟩,⟨Z386,Z1123,(R u100 Z2260 100),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z597 u92 92),(R (R (R Z1337 u74 74) u89 89) u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩,⟨Z785,(R u95 Z1597 95),(R u100 Z2676 100),(R (R Z4063 u62 62) u126 126)⟩⟩,⟨⟨(R Z87 u74 74),(R Z969 u67 67),Z2064,(R u121 Z2940 121)⟩,⟨Z452,(R u71 Z1171 71),Z2325,Z3384⟩,⟨Z662,(R (R Z1468 u31 31) u157 157),Z2487,Z3825⟩,⟨Z805,(R Z1658 u92 92),(R u101 Z2729 101),Z4161⟩⟩,⟨⟨Z261,Z1019,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z500,(R u120 Z1212 120),Z2373,Z3449⟩,⟨(R u7 Z710 7),Z1512,(R (R Z2562 u58 58) u178 178),Z3971⟩,⟨Z869,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u120 Z2792 120),Z869⟩⟩,⟨⟨(R u71 Z330 71),Z1060,(R (R Z2191 u44 44) u171 171),(R u121 Z3150 121)⟩,⟨(R Z545 u67 67),(R u57 Z1244 57),(R Z2406 u39 39),Z3645⟩,⟨Z758,(R Z1550 u126 126),(R Z2615 u179 179),Z4018⟩,⟨Z897,(R u100 Z1870 100),Z2843,Z897⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z932,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨(R u1 Z398 1),Z1128,Z2276,Z3321⟩,⟨Z609,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩,⟨Z791,(R u95 Z1604 95),(R u100 Z2683 100),Z4073⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z976,(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨Z456,Z1182,Z2336,Z3390⟩,⟨(R Z675 u142 142),(R Z1472 u157 157),(R u57 Z2497 57),Z3940⟩,⟨(R u1 Z817 1),(R (R Z1734 u33 33) u36 36),(R u101 Z2738 101),(R u1 Z817 1)⟩⟩,⟨⟨Z287,Z1023,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨(R Z514 u3 3),Z1219,(R Z2380 u126 126),Z3521⟩,⟨(R u7 Z723 7),(R Z1525 u62 62),(R (R Z2567 u58 58) u178 178),Z3981⟩,⟨Z876,(R u100 Z1846 100),Z2817,Z876⟩⟩,⟨⟨(R u7 Z340 7),(R Z1073 u69 69),Z2217,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z551,(R u57 Z1251 57),Z2412,Z3663⟩,⟨Z765,(R u95 Z1582 95),Z2641,(R (R Z4032 u62 62) u126 126)⟩,⟨Z903,(R u101 Z1891 101),(R u120 Z2888 120),Z903⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z948,(R (R (R Z2034 u36 36) u39 39) u56 56),(R u121 Z2930 121)⟩,⟨(R (R Z436 u74 74) u89 89),(R u7 Z1139 7),(R Z2299 u173 173),Z3325⟩,⟨Z628,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2476,Z3810⟩,⟨Z797,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u120 (R u100 Z2692 100) 120),Z4135⟩⟩,⟨⟨Z181,(R (R Z992 u28 28) u148 148),(R u121 Z2100 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z460,Z1193,Z2347,Z3417⟩,⟨Z688,Z1500,(R u121 Z2516 121),Z3952⟩,⟨(R u65 Z840 65),(R u100 Z1752 100),Z2753,(R u65 Z840 65)⟩⟩,⟨⟨(R Z296 u69 69),Z1032,Z2164,(R u57 Z3117 57)⟩,⟨Z523,(R u120 Z1223 120),Z2385,Z3598⟩,⟨(R u95 (R u71 Z739 71) 95),Z1529,Z2589,Z3993⟩,⟨Z880,(R u100 Z1859 100),(R (R Z2829 u39 39) u56 56),Z880⟩⟩,⟨⟨(R u7 Z344 7),Z1085,Z2221,(R u95 Z3253 95)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1293,Z2420,Z3670⟩,⟨Z771,(R u95 Z1586 95),Z2645,Z4041⟩,⟨Z907,(R u37 Z1906 37),(R u120 Z2907 120),Z907⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z958,(R u120 (R u100 Z2054 100) 120),(R u121 Z2935 121)⟩,⟨Z446,(R u71 Z1161 71),(R u101 Z2311 101),Z3352⟩,⟨Z644,(R (R Z1391 u89 89) u92 92),Z2483,Z3821⟩,⟨Z801,(R u95 Z1634 95),(R u37 Z2712 37),(R (R Z4145 u62 62) u126 126)⟩⟩,⟨⟨(R u100 Z185 100),Z999,Z2117,(R u57 Z3011 57)⟩,⟨Z494,(R Z1205 u56 56),Z2362,Z3430⟩,⟨(R Z703 u74 74),Z1505,(R u121 Z2529 121),Z3961⟩,⟨Z864,Z1758,(R u120 Z2780 120),Z864⟩⟩,⟨⟨(R u7 Z314 7),Z1051,(R Z2168 u74 74),(R u121 Z3142 121)⟩,⟨Z531,(R u120 Z1227 120),Z2392,Z3613⟩,⟨(R u71 Z746 71),Z1537,Z2593,Z4001⟩,⟨Z891,(R u100 Z1866 100),(R u120 Z2836 120),Z891⟩⟩,⟨⟨(R u71 Z365 71),Z1113,Z2253,(R u120 Z3298 120)⟩,⟨(R (R Z593 u74 74) u92 92),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2433 u103 103),Z3696⟩,⟨Z776,(R u95 Z1591 95),Z2651,Z4049⟩,⟨Z913,(R u37 Z1911 37),(R u120 Z2911 120),Z913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
