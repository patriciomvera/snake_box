import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2475727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126456051843126) (lf 155653) (lf 155653)) (lf 8265006124671624741008) (lf 1794253) (lf 132507057627309)) (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318601250) (lf 50583239802900) (lf 69827243663455)) (node (lf 117108525703317) (lf 483379) (lf 139103322218701) (lf 3244331)) (node (lf 144131132739452940) (lf 35738289045536) (lf 57731139018789) (lf 15033491552))) (node (node (node (lf 4630585349) (lf 139650460008506) (lf 4630585349) (lf 4630585349)) (lf 3020201989) (lf 7315496973) (lf 132507192090799)) (node (node (lf 2214731785) (lf 139653010145376) (lf 2214731785) (lf 2214731785)) (lf 486415151055323148) (lf 999917878962077846) (lf 141304358904033)) (node (lf 100615582834835) (lf 34088551858214) (lf 69825498701855) (lf 3162443)) (node (lf 6375596059) (lf 55531042086981) (lf 131407143297191) (lf 117657945423896))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 1324087980348203042) (lf 909391) (lf 141303419363505)) (node (lf 1543675923) (lf 4228243499) (lf 1794139) (lf 3293443)) (node (lf 17593863929864) (lf 549473243359494186) (lf 140202699579551) (lf 3244381)) (node (lf 53328528793625) (lf 56630687899719) (lf 15638257865) (lf 117658213859356))) (node (node (node (lf 7379382255801213173892) (lf 14227767375) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879637129) (lf 123709085524113) (lf 811059)) (node (lf 1946329107) (lf 106114751783085) (lf 51133398294557) (lf 3178773)) (node (lf 10404224882845128286226) (lf 69823350956087) (lf 123709890896033) (lf 3342703)) (node (lf 106113677910169) (lf 468418346611163144) (lf 1941613) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 105565599039546) (lf 1204357) (lf 1204357)) (lf 6644080675) (lf 1794243) (lf 139104127393965)) (node (node (lf 1187975) (lf 16913170516) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 1761367) (lf 69827176546398)) (node (lf 1237015) (lf 3691405347) (lf 121510330736797) (lf 3260721)) (node (lf 121506840682651) (lf 106115221553312) (lf 468429893160960036) (lf 2064519))) (node (node (node (lf 4630814725) (lf 13893107776) (lf 4630814725) (lf 4630814725)) (lf 10773348923200854310916) (lf 15906513101) (lf 140203773485287)) (node (node (lf 5436088337) (lf 139653278580836) (lf 5436088337) (lf 5436088337)) (lf 792728653582860428) (lf 119311441764505) (lf 141304224686273)) (node (lf 118209782161559) (lf 12349530278) (lf 105784551419033653416149022) (lf 3293515)) (node (lf 3468267126628559306774) (lf 117111747322053) (lf 127558852591782) (lf 16107372568))) (node (node (node (lf 1188963496839159812) (lf 1966275) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15503515811) (lf 1958095) (lf 132507057660081)) (node (lf 1812127763) (lf 7449600047) (lf 6241869851) (lf 3211529)) (node (lf 101715631349911) (lf 4501284809600976371738) (lf 1843297) (lf 3244383)) (node (lf 35736342732817) (lf 127008023060679) (lf 16175145161) (lf 16107405340))) (node (node (node (lf 9887797112474236461060) (lf 15034081376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879620745) (lf 8855446076609906966672) (lf 2072789)) (node (lf 46731190542357) (lf 132504104607919) (lf 51132995575837) (lf 3244315)) (node (lf 102815008792731) (lf 34638576148511) (lf 8302034753247350751392) (lf 10201653272)) (node (lf 106113677893785) (lf 128107668906183) (lf 1639370194860736556) (lf 16912842796)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 11208532131) (lf 1679437) (lf 1957999)) (node (node (lf 1433735) (lf 126458199326806) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 51682885648454) (lf 140754603065566)) (node (lf 47830836387863) (lf 409636) (lf 8265136760400524181660) (lf 3277119)) (node (lf 990878240020267148) (lf 1153027619828400288) (lf 1892455) (lf 100065759117336))) (node (node (node (lf 11074117765) (lf 125357211287616) (lf 11074117765) (lf 11074117765)) (lf 11611185285) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 14026940557) (lf 2064624) (lf 14026940557) (lf 14026940557)) (lf 1062944631225090188) (lf 123709622493385) (lf 1157564758318907584)) (node (lf 7895918115861830975622) (lf 12282282134) (lf 140202833862875) (lf 3244369)) (node (lf 10671579287) (lf 125907571875973) (lf 57731273498697) (lf 100066027552796))) (node (node (node (lf 110510650499205) (lf 116561655005256) (lf 110510650499205) (lf 110510650499205)) (lf 127005875298467) (lf 53331750363153) (lf 8892402629997261095088)) (node (lf 3025491222364862709779) (lf 16040452263) (lf 4501428942933745877018) (lf 3195149)) (node (lf 119309428072601) (lf 12550750362) (lf 436900847076114464) (lf 3211625)) (node (lf 53328528744465) (lf 1646665) (lf 7449960547) (lf 102266124582956))) (node (node (node (lf 95118293082253) (lf 15436734566) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881714614408) (lf 6107619411) (lf 8523833435)) (node (lf 46731190509573) (lf 106114751766673) (lf 139103322218715) (lf 3178789)) (node (lf 102815008776339) (lf 69823216672815) (lf 9445746396616225063072) (lf 12483354682)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 139104127639781) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 125356808634426) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 5436448781) (lf 13503516619794991923246)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 122060287959238) (lf 17114710238)) (node (lf 10256632915856673923090) (lf 1499191) (lf 69825498701915) (lf 3211591)) (node (lf 4228128799) (lf 1613893) (lf 495453140528414758) (lf 109961363914776))) (node (node (node (lf 13221798021) (lf 139650862661696) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 1695823) (lf 141303419363561)) (node (lf 14027071633) (lf 3288719399) (lf 1008925627905638600) (lf 3227907)) (node (lf 144128933447761928) (lf 12953526425) (lf 140202833862815) (lf 3293523)) (node (lf 1318945) (lf 7822338331541218279556) (lf 132506789404901) (lf 109961632350236))) (node (node (node (lf 10268844169) (lf 126457259802696) (lf 10268844169) (lf 10268844169)) (lf 12416508069) (lf 132505178579145) (lf 1007715)) (node (lf 84672462880915) (lf 35737416605713) (lf 122060556427418) (lf 3244303)) (node (lf 7969822190145161576596) (lf 35738356244511) (lf 123710025212121) (lf 3211631)) (node (lf 87046200935750735069642768) (lf 57729796874309) (lf 16040960235) (lf 11543371820))) (node (node (node (lf 112710479093893) (lf 2064591) (lf 112710479093893) (lf 112710479093893)) (lf 1400875) (lf 51132995624981) (lf 17249050861)) (node (lf 86321931657363) (lf 16174817457) (lf 139103053766813) (lf 3260711)) (node (lf 981871590655615122) (lf 1581121) (lf 7181492323) (lf 1105999)) (node (lf 123708011454609) (lf 876635) (lf 132507057823949) (lf 116560447045686))))) (node (node (node (node (node (lf 286725) (lf 16107618358) (lf 286725) (lf 286725)) (lf 1335331) (lf 1925325) (lf 139104127590605)) (node (node (lf 253969) (lf 125358553464916) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 46734747664404) (lf 69827243663423)) (node (lf 117108257235077) (lf 417827) (lf 123709890863261) (lf 3309867)) (node (lf 414348759850500116) (lf 35738289045536) (lf 59930162274341) (lf 15301927012))) (node (node (node (lf 2483134469) (lf 13087801408) (lf 2483134469) (lf 2483134469)) (lf 6778363941) (lf 3984911095072614285324) (lf 140203907735783)) (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (lf 486415151055273996) (lf 122060220711062) (lf 141304358904001)) (node (lf 118207768879251) (lf 34088551858198) (lf 69825364451415) (lf 3195211)) (node (lf 4228112407) (lf 55531042021381) (lf 130857454854342) (lf 123155503644696))) (node (node (node (lf 1630343) (lf 15033983072) (lf 1630343) (lf 1630343)) (lf 1324114368627269666) (lf 1712335) (lf 132507057856721)) (node (lf 1812111379) (lf 7449468971) (lf 6376104027) (lf 3326211)) (node (lf 88520954929301) (lf 549473243359494170) (lf 8265145767599913156766) (lf 3277149)) (node (lf 53330676293663) (lf 1468220762757857351) (lf 132506789388489) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 14228774996) (lf 1155085) (lf 1155085)) (lf 12416508041) (lf 132505178546321) (lf 679987)) (node (lf 46731190509587) (lf 132503030849709) (lf 53332555767885) (lf 3211543)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 141302345441489) (lf 3252619)) (node (lf 123705863954585) (lf 468418346611146760) (lf 59930565189677) (lf 125355869110316)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 1925315) (lf 9298240007368016167116)) (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 52232641470487) (lf 69827176546366)) (node (lf 30238247673875) (lf 3691405331) (lf 139103053717661) (lf 3309873)) (node (lf 121506840682637) (lf 140750441873584) (lf 486444291670442020) (lf 17046757502))) (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (lf 11611185315) (lf 14832738501) (lf 140203773485231)) (node (node (lf 5436219409) (lf 16108011622) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 123709622509769) (lf 141304224555201)) (node (lf 118209782145171) (lf 12349530262) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 10805829787) (lf 125907840344261) (lf 130857387475110) (lf 16912678936))) (node (node (node (lf 1188989885118226436) (lf 2064579) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12282355879) (lf 1712209) (lf 141303419314353)) (node (lf 3422740499) (lf 16040468655) (lf 6376087635) (lf 3227913)) (node (lf 119307817394327) (lf 1532074) (lf 53332690051153) (lf 3277151)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 1925227) (lf 16912711708))) (node (node (node (lf 9887797121270329483268) (lf 15301640271) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12416491657) (lf 5839167571) (lf 1876181)) (node (lf 1677893637) (lf 12953460909) (lf 12839366271999406604316) (lf 3277083)) (node (lf 120407194837147) (lf 69823216705591) (lf 9445746397716005191840) (lf 10470088732)) (node (lf 123705863938201) (lf 128107668906181) (lf 132507057873125) (lf 139649520484396)))) (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 5436448837) (lf 69826438324327)) (node (node (lf 1433759) (lf 16107880534) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 51682885648406) (lf 17181958382)) (node (lf 47832447000599) (lf 409620) (lf 9298154428528259072156) (lf 3350935)) (node (lf 990879889489035404) (lf 1153027619828400288) (lf 61029808365639) (lf 102264782405656))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (lf 15369347237) (lf 14832738445) (lf 132507192107241)) (node (node (lf 10805715081) (lf 17047617662) (lf 10805715081) (lf 10805715081)) (lf 1062946280693858444) (lf 123709622493337) (lf 3162371)) (node (lf 1253401) (lf 12953526455) (lf 123710025195679) (lf 3342673)) (node (lf 14966579355) (lf 117111747289221) (lf 7047274569) (lf 102265050841116))) (node (node (node (lf 10268778629) (lf 117661166649416) (lf 10268778629) (lf 10268778629)) (lf 127005875364007) (lf 12396576851988690042896) (lf 9445818464107209818288)) (node (lf 10134659219) (lf 1071953480082866342) (lf 14967087323) (lf 3244301)) (node (lf 119309428007049) (lf 12550750362) (lf 53332622934048) (lf 3178861)) (node (lf 53330676293657) (lf 44535120453701) (lf 8255299691) (lf 105564659515436))) (node (node (node (lf 112710479126669) (lf 1966159) (lf 112710479126669) (lf 112710479126669)) (lf 1044936279761125512) (lf 5839151123) (lf 8523833403)) (node (lf 5704491029) (lf 132504104607917) (lf 123709890977949) (lf 3309861)) (node (lf 120409073901723) (lf 69823216672799) (lf 6913040483) (lf 12886007872)) (node (lf 106113677861009) (lf 8560262138234951729288) (lf 130307900350637) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 126456320278586) (lf 1089541) (lf 1089541)) (lf 3020202019) (lf 6241755205) (lf 13503584176538449985582)) (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (lf 59926672416805) (lf 999917878962077846) (lf 141304359002353)) (node (lf 10256777031044749778962) (lf 34638307680279) (lf 53332690034719) (lf 3227975)) (node (lf 6375612447) (lf 55530505183301) (lf 468430992672604198) (lf 10201194520))) (node (node (node (lf 7231862348606289805445) (lf 13423370312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724199971) (lf 663631) (lf 132507192074449)) (node (lf 14027202705) (lf 4228259887) (lf 1008925627905638552) (lf 3252619)) (node (lf 17593863946260) (lf 105565532897432) (lf 140202699612375) (lf 3342675)) (node (lf 18144022470681) (lf 8412634141899923931268) (lf 15638257893) (lf 10469629980))) (node (node (node (lf 110511187435657) (lf 16107765832) (lf 110511187435657) (lf 110511187435657)) (lf 11208532105) (lf 132506252353741) (lf 1007699)) (node (lf 1220629) (lf 1369121227842879504) (lf 1810525) (lf 3260687)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 123710025212113) (lf 3244399)) (node (lf 88521357631641) (lf 44535120437257) (lf 15906726059) (lf 13892943916))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 32438613270563) (lf 46734814781461) (lf 16980484317)) (node (lf 117108257235091) (lf 16174686353) (lf 123709890928845) (lf 3309863)) (node (lf 981886983952621714) (lf 35738356162593) (lf 6913024035) (lf 1695879)) (node (lf 7084274890716363292816) (lf 1486246157188972620) (lf 132507057823917) (lf 117659958689846))))) (node (node (node (node (node (lf 141839281831940) (lf 16912924726) (lf 141839281831940) (lf 141839281831940)) (lf 2617548835) (lf 1794255) (lf 139104127590573)) (node (node (lf 385055) (lf 126458065109076) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 50583239688212) (lf 69827243532351)) (node (lf 117108525670533) (lf 417811) (lf 139103322218653) (lf 3178801)) (node (lf 414348759850500108) (lf 4362469408) (lf 486445941139456068) (lf 15436144742))) (node (node (node (lf 2483200005) (lf 109964048269376) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 14027432133) (lf 132507192058031)) (node (node (lf 5435957257) (lf 16107995236) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 123709622509781) (lf 141304358772929)) (node (lf 100615985504407) (lf 30239925518358) (lf 52232909938719) (lf 3244363)) (node (lf 6375596055) (lf 11953868503918762827780) (lf 130857454854310) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 11745419427) (lf 1695943) (lf 132507057856689)) (node (lf 3422724115) (lf 4228243495) (lf 6241869907) (lf 3350935)) (node (lf 119307280507029) (lf 549473243359428634) (lf 9371954918371161129118) (lf 3162463)) (node (lf 35736342732825) (lf 1468229558850879559) (lf 16175145189) (lf 125354795368476))) (node (node (node (lf 24740957921293) (lf 14362001487) (lf 24740957921293) (lf 24740957921293)) (lf 15637880999) (lf 132506252353681) (lf 67076786634802)) (node (lf 5704425491) (lf 12953460911) (lf 53332555767837) (lf 3227927)) (node (lf 10404369013426501156891) (lf 69823350956063) (lf 123709622460577) (lf 3187075)) (node (lf 123708011454623) (lf 119311039013063) (lf 59930162339885) (lf 126455380754476)))) (node (node (node (node (lf 1597573) (lf 109963645616186) (lf 1597573) (lf 1597573)) (lf 3422871587) (lf 1925339) (lf 8855504637150434525356)) (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 47834326425623) (lf 69827176415294)) (node (lf 47830433718291) (lf 3959840803) (lf 139103053652125) (lf 3326257)) (node (lf 720662262378037388) (lf 140750441873568) (lf 486445941139210276) (lf 85772107743256))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 15369281699) (lf 15906480325) (lf 140203773452463)) (node (node (lf 2951695242168969035784) (lf 16913317990) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8707655931444491223180) (lf 123709622509721) (lf 141303419248833)) (node (lf 118209782210711) (lf 101167352037526) (lf 105785658223678075989245982) (lf 3178833)) (node (lf 10805829783) (lf 112713432342661) (lf 1908841) (lf 139648178307096))) (node (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 15503581351) (lf 53331750395977) (lf 9445818464107210014928)) (node (lf 5570224147) (lf 11745452199) (lf 8255168603) (lf 3326217)) (node (lf 119307280507017) (lf 1532058) (lf 53332690051105) (lf 3318163)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 7449976939) (lf 139648446742556))) (node (node (node (lf 86321394720901) (lf 15302516836) (lf 86321394720901) (lf 86321394720901)) (lf 828759099600830600) (lf 6107603027) (lf 16913301716)) (node (lf 5704458261) (lf 11879686289) (lf 12839352759550854397980) (lf 3178785)) (node (lf 102814874558611) (lf 69823216705583) (lf 9445746397716005126304) (lf 11543830572)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 139104396091627) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 6241787981) (lf 69826438324271)) (node (node (lf 1695919) (lf 16913186902) (lf 1695919) (lf 1695919)) (lf 1053944579064422562) (lf 47834259308566) (lf 17181958366)) (node (lf 47832446984211) (lf 3355738132) (lf 1826911) (lf 3178821)) (node (lf 2214846491) (lf 1614019) (lf 61029808136231) (lf 105563317338136))) (node (node (node (lf 11074183301) (lf 16107700288) (lf 11074183301) (lf 11074183301)) (lf 15369281669) (lf 15906480269) (lf 132507192107217)) (node (node (lf 14026940553) (lf 17047715966) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 119311307448473) (lf 3187075)) (node (lf 18143619768341) (lf 106115288719513) (lf 140202833862871) (lf 3227987)) (node (lf 14966579351) (lf 125908377182341) (lf 7047258185) (lf 105563585773596))) (node (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 12396644407632502292496) (lf 9445818464106941382832)) (node (lf 10403094675) (lf 1450033) (lf 14832853147) (lf 3162383)) (node (lf 6789122479188201341064) (lf 35738356244535) (lf 53332622835744) (lf 3309933)) (node (lf 53330676293649) (lf 40136939708425) (lf 7449960491) (lf 13087637548))) (node (node (node (lf 112711552868493) (lf 1966287) (lf 112711552868493) (lf 112711552868493)) (lf 1044936280432230536) (lf 12470404365078758055954) (lf 8255266875)) (node (lf 5704425477) (lf 132503030833297) (lf 139103053766869) (lf 3211559)) (node (lf 120409073868947) (lf 96111964126363120197550110) (lf 7181475939) (lf 1597575)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 139104127639725) (lf 12214460470)))) (node (node (node (node (lf 1409359877) (lf 16107651130) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 7315497029) (lf 132507192090855)) (node (node (lf 3288473613) (lf 16107962464) (lf 3288473613) (lf 3288473613)) (lf 216197523944275980) (lf 122060287959190) (lf 141304359002337)) (node (lf 10256777044239291965458) (lf 30239992635415) (lf 69825498701911) (lf 3260743)) (node (lf 2080595991) (lf 55531042054213) (lf 495453140528185382) (lf 13892780056))) (node (node (node (lf 1122439) (lf 1695939) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 647239) (lf 132507192074417)) (node (lf 7674638256168252833928) (lf 7449485359) (lf 977398781112287384) (lf 3260675)) (node (lf 13745371906056) (lf 1531963) (lf 122610245099679) (lf 3178845)) (node (lf 35736342749213) (lf 8412670172895966150788) (lf 132506789404873) (lf 13892812828))) (node (node (node (lf 13490069641) (lf 16913072200) (lf 13490069641) (lf 13490069641)) (lf 15637733541) (lf 132505178579089) (lf 1007667)) (node (lf 1677893651) (lf 11215908654132681342992) (lf 53332555817045) (lf 3293455)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 123710025179345) (lf 3285391)) (node (lf 106113677910173) (lf 468418346611163204) (lf 16040943787) (lf 116559775957036))) (node (node (node (lf 918820095555379332) (lf 17047347326) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994520702001000833058) (lf 51132995510293) (lf 140754468831452)) (node (lf 117108525670547) (lf 132504104607889) (lf 139103322218709) (lf 3326247)) (node (lf 1286173) (lf 4362584112) (lf 1876069) (lf 14228185172)) (node (lf 8264866511433774596240) (lf 1695949) (lf 139104396091597) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 2885984291) (lf 1925327) (lf 130307497500845)) (node (node (lf 1216014783430770704) (lf 16107864148) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 102815948431523) (lf 990910679573102740) (lf 69826438225983)) (node (lf 954846693886673028) (lf 3959873587) (lf 139103053717709) (lf 3244337)) (node (lf 414348759850450956) (lf 141300197695649) (lf 486445941139456036) (lf 1966215))) (node (node (node (lf 4630683653) (lf 12885549120) (lf 4630683653) (lf 4630683653)) (lf 6778298373) (lf 14832771277) (lf 140203907735727)) (node (node (lf 3288604689) (lf 16913301604) (lf 3288604689) (lf 3288604689)) (lf 130303739125925) (lf 119311441764553) (lf 141304224686305)) (node (lf 118208171548823) (lf 101167352037526) (lf 69825364418591) (lf 3260747)) (node (lf 6375858207) (lf 11953940561512800755716) (lf 1071984270166769830) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 12282290339) (lf 1827023) (lf 141303419347121)) (node (lf 5570207763) (lf 7449468967) (lf 8255152219) (lf 3178761)) (node (lf 88520954929289) (lf 549471593488007194) (lf 9371950412022486253726) (lf 3211615)) (node (lf 53328528777241) (lf 1468229559387799623) (lf 15638241481) (lf 126454307012636))) (node (node (node (lf 42334217805837) (lf 15033172047) (lf 42334217805837) (lf 42334217805837)) (lf 15637733513) (lf 8265082710607389065360) (lf 2072805)) (node (lf 1946361877) (lf 16174686383) (lf 53332555702301) (lf 3277079)) (node (lf 10404369013426501148690) (lf 34638576148527) (lf 9445746397716005191888) (lf 3219847)) (node (lf 88521223381137) (lf 128107132035271) (lf 13429720636300764741676) (lf 16107536428)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 3422904355) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 1302663) (lf 125358687682646) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 52232641372183) (lf 69826371108926)) (node (lf 30238650343447) (lf 3959840787) (lf 9298167940976811344076) (lf 3244351)) (node (lf 990879889489084564) (lf 140750441808032) (lf 1062977070777794724) (lf 94568200896536))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 125905692565667) (lf 13758931085) (lf 8855513644349823500462)) (node (node (lf 10805715085) (lf 139653412798566) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907596) (lf 119311441666201) (lf 1157564759124345056)) (node (lf 6715326495144419672198) (lf 101167352037526) (lf 123710025195735) (lf 3211601)) (node (lf 14966595743) (lf 117111478853765) (lf 7047274597) (lf 94568469331996))) (node (node (node (lf 9731907717) (lf 13422420040) (lf 9731907717) (lf 9731907717)) (lf 15503646887) (lf 53331750395921) (lf 9445818464107210014896)) (node (lf 5570256915) (lf 16040452267) (lf 6376087579) (lf 3178765)) (node (lf 119309428007061) (lf 12550750362) (lf 53332622934096) (lf 3342687)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 7315742763) (lf 100067101294636))) (node (node (node (lf 95117487743109) (lf 15435874383) (lf 95117487743109) (lf 95117487743109)) (lf 1044936280432230564) (lf 5704933395) (lf 8523833451)) (node (lf 1946329093) (lf 16174686381) (lf 123709890978005) (lf 3277089)) (node (lf 120409073885339) (lf 69823216705567) (lf 9445746397715736690848) (lf 12214919222)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 132507057873069) (lf 105565330604086)))) (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (lf 93469629776035) (lf 7315529805) (lf 69826438291503)) (node (node (lf 927837191354318982) (lf 139652339056726) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 51682885550102) (lf 140754603065566)) (node (lf 47832447049751) (lf 294932) (lf 53332690034775) (lf 3195205)) (node (lf 2214846487) (lf 1630403) (lf 495453140528414790) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 16913006656) (lf 13221666949) (lf 13221666949)) (lf 1026915284114751620) (lf 8707854109071898083468) (lf 132507192107185)) (node (lf 11879587985) (lf 3288719403) (lf 123709622395033) (lf 3195139)) (node (lf 13745439023113) (lf 12416639129) (lf 123710025162911) (lf 3277139)) (node (lf 999887088878043286) (lf 8412670172896167502018) (lf 1621353597059760200) (lf 13087506460))) (node (node (node (lf 13490004101) (lf 125357748158536) (lf 13490004101) (lf 13490004101)) (lf 11879637157) (lf 123709085556937) (lf 9445818463007429755056)) (node (lf 10403111059) (lf 35737416622125) (lf 14967070875) (lf 3211535)) (node (lf 7969714099905612644488) (lf 35738356244527) (lf 53332488618016) (lf 3162479)) (node (lf 87045020344130017658339344) (lf 57729259986953) (lf 4501501009324950700074) (lf 109962706092076))) (node (node (node (lf 95118293049477) (lf 2064463) (lf 95118293049477) (lf 95118293049477)) (lf 1044936280432214152) (lf 1744981) (lf 8255135803)) (node (lf 83418980732527781374738436) (lf 12953460881) (lf 121510733455517) (lf 3227943)) (node (lf 837756402579759250) (lf 96114251522628260181950494) (lf 6778806307) (lf 13422878792)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 139104396091621) (lf 13893025846)))) (node (node (node (node (lf 2483101701) (lf 16912957498) (lf 2483101701) (lf 2483101701)) (lf 6778298403) (lf 7315628109) (lf 140203907735787)) (node (node (lf 5435957261) (lf 16913268832) (lf 5435957261) (lf 5435957261)) (lf 486415151055323172) (lf 118761685827734) (lf 141304359002305)) (node (lf 87421443301523) (lf 34638307581975) (lf 53332690001951) (lf 3342663)) (node (lf 4228112411) (lf 55530236715013) (lf 495452590436827174) (lf 116558433779736))) (node (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 778319) (lf 141303419363537)) (node (lf 1204243) (lf 3154468903) (lf 1008925627771322520) (lf 3285391)) (node (lf 17593863946248) (lf 279255615845777434) (lf 140202699612319) (lf 3195229)) (node (lf 35736342749209) (lf 1630279) (lf 16175145191) (lf 116558702215196))) (node (node (node (lf 13490135177) (lf 139651399532616) (lf 13490135177) (lf 13490135177)) (lf 12416589991) (lf 132506252353737) (lf 811091)) (node (lf 46730922074131) (lf 11879702701) (lf 53332555816989) (lf 3326223)) (node (lf 7969822190145161560200) (lf 35738356211743) (lf 123710025179297) (lf 3309935)) (node (lf 123705863954589) (lf 468414498119122952) (lf 130857723322538) (lf 117659287601196))) (node (node (node (lf 918828891648401540) (lf 117661971955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 50583239802948) (lf 2089087)) (node (lf 86321931657349) (lf 450611) (lf 123709890928797) (lf 3195179)) (node (lf 18143888236565) (lf 4362584096) (lf 55531981545509) (lf 14362402902)) (node (lf 8265006124671624773776) (lf 1679555) (lf 139104396091565) (lf 125356540198966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22de45285af1155 0x22e626f85170aa5 0x22ee24986630645 0x22f608b851f06be) (w 0x9d2205c40b0031 0x1a4a45fc5bf049e 0x1d9438248c18c4e 0x230e04382db0daa)) (q (w 0x1b0a462c2ef0c9d 0x1c92361c0050d8a 0x141fd86b90ec6 0xc52464c3a1118f) (w 0xbfc18948cb85fe 0x233e16a8270919b 0x1ae2468c3010621 0x1aee00286b98d76))) (q (q (w 0x21c35b87670dad 0x7341bf48d3800a 0x235e03882b291ab 0xdfa46cc4650ad9) (w 0xc0418948db83a6 0xbec02c827491bb 0x23861cc848291bf 0x238e0f281f9012d)) (q (w 0x9c2472c2f3071d 0x85412a48e78472 0x23ae111831091d3 0x1b1604386c50dbd) (w 0x25a36fc1690699 0x93c2d448ed83ea 0x23c60e2838491df 0x4ba479c51d0aa5)))) (q (q (q (w 0x169247ac1b101ae 0x171442d48f78b76 0x13940e6855291f3 0x23f61b0837c91f7) (w 0xfec36b87670e45 0xdac34648ff810e 0x1be63ae86f89203 0x215a481c2f90ca9)) (q (w 0xbe432748f991f2 0x241e3558570920b 0x202e40587710031 0x24263be8863012d) (w 0x242e2b985af0b11 0x62486c45f07e9 0x1d9c37f483f907e 0x243e27284848dff))) (q (q (w 0x244625a80fb02b5 0x244e11985c704e1 0x24563e982f90fcd 0x245417582ef1069) (w 0x117c3568656922b 0x24662358482922f 0xef248dc1f702ad 0x24761fa83f3084a)) (q (w 0x9dc13a8211046d 0x24861728096923f 0x248e172824b04e9 0xc9a492c247064d) (w 0xbfc19049278496 0x24ae48c888c9253 0x24b61ca839707e5 0x91c136492f8032))))) (q (q (q (q (w 0x24ce48a82769263 0x20c249ac24504e1 0x1aac1c949379216 0x24ee1e4849e9273) (w 0x220238ec75d0e39 0x24ae25b84af1256 0x9ca49ec6230d25 0x17fc32b493f849e)) (q (w 0x8b4139494185de 0x12dc0f5815c9287 0xbbc1198276928b 0x25261258096928f) (w 0x84613a821104ed 0x252e22f84b70ae1 0x15c24a6c50503d6 0x173c140445788ae))) (q (q (w 0xd32140c29d0546 0x147434642a38356 0x24ae25a892a8b9f 0x1a524a7c1eb02ad) (w 0x254e34e89518a6a 0x6da00ec01d062d 0x170441941b782d2 0x255e39183fa92ab)) (q (w 0x128a4acc16d01b1 0xa0c1a5495b8792 0x257436f809692bb 0x2586309868892bf) (w 0x9b24b1c4b7129d 0x7dc49c496585be 0x259e1b583229273 0x25a631382e70ca9)))) (q (q (q (w 0x25ae44386a71101 0xd024b6c65d0d19 0x198c241496f8ce6 0x2941ee49718626) (w 0x11ac249497387be 0x6cc26b854492eb 0x17342e8858492ef 0x28c050838292f3)) (q (w 0xf3c2e083ca92f7 0x25fe3b386b692fb 0x45411f823d11a5 0x161a4c0c3230642) (w 0x4a449d49838ae6 0x1ad439083fa930b 0x2dc16580968d6b 0x262619c8390930f))) (q (q (w 0x262e17e82e9012d 0x16924c6c5c90cad 0xfca4c7c623049e 0x25a4c8c055075e) (w 0x864188499385ce 0x265e0dc837e932b 0x168a4ccc52f0931 0x17b4326499b8c3a)) (q (w 0x1b824cfc61f133b 0x1407b86b30eca 0x2de05b809681ef 0x1d7438846e1835e) (w 0x21c1bb87118db6 0x268e26a81789343 0x23b24d2c0ed062d 0xa2c15848ed83c6)))))) (q (q (q (q (q (w 0x26a603d82b2934f 0x1afe1fd86bf0e4d 0x1c9e45086a71165 0x115a4d5c2470651) (w 0x51c1364457896e 0x26be17c8656935b 0xc524d8c1b90709 0xcdc19549b381da)) (q (w 0x23724dbc129136b 0x3b424149b981e6 0x26f6094832a9377 0x24624dfc39d0909) (w 0x197c24149c1873a 0x13944df49c38b12 0x4ea4e3c0f3138b 0x153409d49c983a6))) (q (q (w 0x2736094849e9397 0x11fa4e7c5730b09 0x7141bf49d188d6 0x1c9639283fa93a7) (w 0x12024eac6a91165 0x172445949d788d6 0x276e0e6838493b3 0xc824eec24f0651)) (q (w 0x18244d449df86aa 0x1cb43b286d493c3 0x242a4f1c453010e 0x15cc2cb49e58446) (w 0x27a618088ea93cf 0x155a36bc6d7010d 0xb8404b49eb838e 0xf042cd42e185e2)))) (q (q (q (w 0x27b6089832285e3 0xc544f7c6630901 0x27ce1ce89ce93e3 0x27d6087810b11a5) (w 0x12024fbc2ff0621 0xf242d149f98cb6 0x15e42bd88c693f7 0x27fe076814093fb)) (q (w 0xcc2500c45107c1 0xc4a501c32b04c6 0xbfc1924a0581ce 0x1cae39583fa940f) (w 0x3cc4f7c9ef0625 0x282e175838a9413 0x168a506c333124d 0x1d8c3654a0f8c46))) (q (q (w 0x2846085813c8d97 0xc82509c05f04e9 0x1acc0024a158572 0x79c0c94a178eca) (w 0x145c2484a1980e2 0x17413a4a1b88e2 0x18942d24a1d85f6 0xa1c10b4a1f849a)) (q (w 0x288e2ee82929443 0x289608485150939 0x25a513c0ed13dd 0x11ac24a4a298ee2) (w 0x28b617c83909457 0x110c32a4a2f8672 0x3cc1894a318892 0x28d607989d69467))))) (q (q (q (q (w 0xe3251bc849081d 0x28ee0fb8a398672 0xfb2490c2f71241 0xfb251ec395072e) (w 0x124a51fc42b084e 0x134c24c4a418212 0x10c42ec840e9487 0xca2522c6550cae)) (q (w 0x4a40ac4a478496 0xca409289489493 0x8cc2c749498656 0x197c23d85889497) (w 0x2936145834a88f7 0xac603b82310561 0x2332527c3c90931 0x17bc3294a5181e6))) (q (q (w 0x17405e4a538c3e 0x144e0be851294ab 0x195252bc1b9071d 0x1da252cc5bd0c46) (w 0xfc01e876b12c6 0xef61ca83bc92c7 0x291252dc0ed0f19 0x1c40c64a3d947a)) (q (w 0x297619c8388948b 0x13541a64a5f85f2 0x298e10c827094c3 0x166a532c5e10565) (w 0x1d7436d4a67891e 0x1c4638880868db7 0x1eb2250c3c90941 0x28243e44a6981da)))) (q (q (q (w 0x29b6308864e94d7 0x1bb2525c5fb1495 0x75c537c6d50eca 0x36c0ab41d7810e) (w 0x1dfc28a849a94e3 0x153c1e9849094e7 0x29be537808694eb 0x23fa53bc47b08fd)) (q (w 0x239253cc5270a46 0x5e41a64a7b8d5a 0x29fe2fd858e94fb 0x27c2540c3330711) (w 0x8641554a8381da 0x2a1e30f8692950b 0x28a2544c05f02bd 0x1041934a299022))) (q (q (w 0x2a3604b8a8b807e 0xcc2547c6270ca5 0x1a52548c03f0082 0x4b41954a9389a6) (w 0x2a56199838a825b 0x27ba19ac3350711 0x2a660798a9789b6 0x1bbe384875d0ddd)) (q (w 0x186439187670eb1 0x11842b4470987f6 0x1435c86e88ad3 0xa1c1a546b982c6) (w 0xbd417180968e47 0x2a6e0b6834c85c7 0x1c843b287530bcd 0x1d9437845e787f6))))))) (q (q (q (q (q (q (w 0x1ace00282290d66 0xcaa390c05f1049 0x19842c347538256 0x2a7e46e881c953b) (w 0x1a62550c39d07b9 0x18442cc4aa38a2a 0xa2614482aa954b 0x237235bc6b70009)) (q (w 0x1c441ba4aa781da 0x144bf86e286eb 0x1b6e36d80868e23 0x44c249497f8dce) (w 0x118404b4aa988d6 0x23d601f88f49557 0x288a4bbc44712ed 0xe5c1e64a23859e))) (q (q (w 0x18c62248630879b 0xf3a1e5c3970795 0x111c2a143cf872e 0x151e22385468a87) (w 0xeda1ddc3950775 0x111c2a243b7872a 0x95602082548a8b 0x23a2317c4490c5d)) (q (w 0xfc09748e9859a 0x4c601f8130825f 0x119a234c44308d1 0xf403044678886) (w 0xee61ca83b880c3 0x261a370c4470dc1 0x16fc50f49878892 0x115621d8454943f)))) (q (q (q (w 0x14a2295c43f0a55 0x10fc2964529887e 0x186622086188a5b 0x186a229c43b08a5) (w 0xccc491461b8882 0x251e2e289469247 0x25f24b3c30712cd 0x16bc4c1497d872e)) (q (w 0x267e34d899e955b 0x26424d3c5f5134d 0x172450e4991896a 0x2476496891c943b) (w 0x28f2384c4410e11 0xcdc4a4492d9462 0x1af635e80049293 0x21a002c6c10009))) (q (q (w 0x1b5404346c18db2 0x21e36e80868dab 0x11d21fdc72907f5 0x1cec23a46d98e6e) (w 0x1ca639a84748dbb 0x1d1223ac73908e9 0x1d943ab47358eca 0x1b563b286d48e6f)) (q (w 0x1c5a368c7670da1 0x1d9c39f47178ece 0x1ade3b386b68e73 0x1c6a39dc76712ad) (w 0x1d8c372471b8ec6 0x1bde3b186f68dcb 0x1af2394c7630e51 0x1d3400246bd8eba))))) (q (q (q (q (w 0x21e3a68086800b 0x11d21fdc74d07f5 0x1c4c36644758e9a 0x1bf638986fc8d9b) (w 0x62386c7130e19 0xffc00c4395872a 0xe5e1cb801887ff 0x62204c4090031)) (q (w 0x20ec00c4713907a 0x1d163ea80188e7f 0x623a6c84d0031 0x1edc00c4757908a) (w 0x1d8e42380188ebb 0x623b2c8410031 0x1fc400c47679046 0x1e5e3cb80188f6f))) (q (q (w 0x623eac84b0031 0x212400c47f19086 0x5600a840e8033 0x103a006c00d081d) (w 0x1dd42074017802e 0xf0e21e83c2881f 0xf1a1e2c43d0789 0x1dec38943c7887a)) (q (w 0xf3622283cc8e27 0xf3a1e5c4450795 0x10447443cf888a 0xe5e02183968eeb) (w 0x25f2207c77b081d 0x1ddc39f477b888a 0x1d163b687448e7f 0x1d5a3a6c78b0e99)))) (q (q (q (w 0x1dac3ae47578f06 0x1d8e3c287628ebb 0x20fa3b2c77f0ec9 0x1dcc3b3476b8efa) (w 0x1df63b787b68ecf 0x1f523cbc7690f2d 0x1e043f847b78f12 0x663c380188fab)) (q (w 0x343f8c0150ed5 0x208e43182870516 0xc8a41dc1750811 0x5c406c483d85fe) (w 0x15d4332411f823e 0x210602780bc907f 0x1aea421c83b0699 0xd32422c303060a))) (q (q (w 0x118c05e484782de 0x293400a484980b6 0xe430582b29097 0xbac52e460b876a) (w 0x249c02c8096909b 0x3ec090811f02aa 0x8ac1238216823f 0xb7c5464287850e)) (q (w 0x42453848e985da 0x255e17f883d0626 0x4240ab826302b1 0x195a4bec239064a) (w 0x234a51ec4650d42 0x18a42d14a5d90ce 0x2a3628a869494e3 0x1d723f8c0170fe1)))))) (q (q (q (q (q (w 0x202a557c017002a 0x1d12558c017002a 0x9fa559c015002e 0x175413fc0050e06) (w 0x21c3af86188e07 0x2ade0768312956b 0x5c00a800d0ecd 0x2aee23784809573)) (q (w 0x2aca55ec0150ead 0x1f9c2fe8ab3801a 0x42c0684abf8fb6 0x148447f40d188de) (w 0x17fc33e4ac18a32 0x2ac60068ab09587 0xf12562c5730b35 0x2b263608ac78e36))) (q (q (w 0x2b2e26e84e30e55 0x543be4acd8d86 0x2b3e3fb8017001a 0x2b460e981c50f85) (w 0x4f2569c5d90c5d 0x1ad43964ad58212 0xd943604ad788a6 0x148408e4ad986c6)) (q (w 0x2abe0068aae95b7 0xcc255cc8291571 0xd6c4e94add8212 0x1fc600687f095bf) (w 0x1202570c36f0d19 0x1a32571c46d09ba 0x18442d24ae586b6 0x19cc2908ae095cf)))) (q (q (q (w 0x110421f868895c3 0x6640cd868c95d3 0x2bb6388811c95d7 0x11b426e851909a1) (w 0x2bbe28e811c89a3 0x2bc623684c30901 0x2bce0df81a50275 0x20d24eac69f13a9)) (q (w 0x2bd64ea88390d36 0x2bde0df835906fd 0x2be635586a91139 0x13aa57dc6b70de9) (w 0x11ac48c84810836 0x1b6c39e874b0a52 0x13aa294caf10daa 0x120a39ec6bf0e86))) (q (q (w 0x15523a5c4810836 0x121257ec43b087e 0x227257fc4150826 0x1c9c580c69d0d36) (w 0x2c0e26e85528e4f 0x120439ec74b0e79 0xc041a14b0595e2 0x2c260d1813a960f)) (q (w 0xdc436b4b0b8382 0x74c1c24b0d86e6 0x2c46084832a961f 0x17f400b800d1579) (w 0x28da55ec8a510da 0x17dc3018a3790ea 0x17fc3048a368c07 0x2ae42fe88349627))))) (q (q (q (q (w 0x2af63018abc962b 0x1a323f8c8630fe1 0x543db4b178a2a 0x2c6643c8017001a) (w 0xea1b4c3690645 0x10840344b1b80ee 0x1b02210c29f053a 0x36c4704b1d839e)) (q (w 0x10ec21f854e91c3 0x185630a868a963f 0xd22590c3fb0ea9 0xdac345434986d6) (w 0x16f412885a49647 0x1c942bb86ba964b 0x2ca630f8690964f 0xda2595c65f0b35))) (q (q (w 0x16121b4c307021e 0x6541a14b2d8aea 0xc3c2378664832b 0xd640ca837e861f) (w 0x65c0d28552832b 0x18863108652965f 0x2462598c46f0905 0x1744332491981b6)) (q (w 0x161432f847e8ba3 0x2cd628e86889667 0x1a3259bc6110b2d 0x1a845434b3986c2) (w 0x2cf629a84989677 0xc26184830b0d6d 0x2cfe088810d11a5 0x2d0639285250d81)))) (q (q (q (w 0x2d0e2388473118d 0x2aaa5a2c65d0d15 0x2aae2b585710a72 0x1c925a3c45f07ed) (w 0x2d2e1e18b498e36 0x2d3617f83610645 0xa4a4c9c2fb1325 0x89c18a4b4f842a)) (q (w 0x2d3e1668b4e96a3 0xdfa5a9c2d10d25 0x2d5e1af8b558386 0x4ea59bcb370d21) (w 0x3ec4054b59838e 0x14742a74b5b8206 0x2d7e1e0859696bb 0x18c25b0c2ff156d))) (q (q (w 0xb2e32b864d0596 0x44c4f686630925 0x2d9632f859696c7 0x23fa5b3c2d504d9) (w 0x25b41904b698ce2 0x2db6235849096d7 0x1a25b4c66f16d1 0x4ba5b7c6d50d9e)) (q (w 0x127c24c81b501a6 0x2dc631185aa81a7 0x19925b9c3990b09 0x30408c4b758ba6) (w 0xaa42ed829496ef 0xa5611880770566 0x23fa5bcc5cb118d 0xfba5bdc36306ca)))))))) (q (q (q (q (q (q (q (w 0x8e42cf4b7d8172 0x2e060d6832a96ff 0xc4a5c1ca9d0621 0x1b0435b884501ba) (w 0x3ac4224b858dae 0x2cda5c3c3170622 0x145c47f4b378a2a 0x7541c24b898a3e)) (q (w 0xd740ea88fe9717 0x2e361be838516ae 0xc425c7c7470a55 0x86c5c24b91840a) (w 0x2e5602e83f09727 0x13625cbc5c90ca9 0x2cac248416b82d6 0x29405085549733))) (q (q (w 0x16e62dc8a0e9737 0xe341c58b81130d 0x2e060f48988930f 0x29b62eb85c914d9) (w 0x2e763558ac31039 0x19525cfc6671031 0x1fa5d0c6ad08be 0x2e8e0c7818d0866)) (q (w 0x1a4a5d2c4a70931 0x77404b4ba78d46 0x2eae33488129753 0x16924d4c2ef1351) (w 0x18744fd4bad8c3a 0x2ea60f68ba8975f 0x1aea5d8c22305b5 0x19842c44bb3843e)))) (q (q (q (w 0x3841894bb58622 0x89c42286b7176f 0x1a9c4a04bb9843e 0x2eac3308a329777) (w 0x1a6c49e4bbd903e 0x2f062df8a0e977f 0x3cc5e1c39d12e1 0xcdc1944bc59756)) (q (w 0x1fb45e4c24f178f 0x2f1440f4bcb85fe 0x2b7656e813a978b 0x16625e2cbc51019) (w 0x2eda5e6c2bd0572 0x2f3436086bb108a 0x2f3e1bf81bd0392 0x6040c384c902cd))) (q (q (w 0x132604181c9013a 0x2f464098669103d 0x154c05581a70d81 0xe925e9c2bb0aae) (w 0x11dc2c48587083a 0x9d4092899297ab 0xcdc127805f065a 0x16b42d7881b103a)) (q (w 0x285c3c9871517aa 0xc1407380ef0fda 0xc4418b82ff0606 0xf445de88110ee2) (w 0x6b40ad4bd5978a 0xcdc45f4bd782be 0xcdc092815c97b3 0x2f7605189a097b7))))) (q (q (q (q (w 0x2c2c0a080a31709 0x2c2e15d81cd01ce 0x1844410869b0c9d 0x17fc3f6859906c2) (w 0x9c440f83370472 0xb5440e85c904ee 0x172440e4bdf80be 0xe145ef837e97c3)) (q (w 0x17244734bdf839a 0x2c2c5ef879291cf 0x203c0e6837f070a 0x87c10c8bc5177a) (w 0x2f5411187d1044e 0x23b44be4b0b8b5e 0x1724350827112d2 0xe1416a881d08be))) (q (q (w 0x38435d86c10392 0xd74189882101b6 0x203c17f835f06c2 0x2f7e02f88110ee2) (w 0xe1416a8be104ed 0x2d6c0af4be18392 0x1dc4125824711da 0x2f6a5adc3371022)) (q (w 0x9b416f88e911da 0x2f7c3f6833716b6 0x17c25888110ee2 0x2d6e5e7837c91d3) (w 0x12c5c281a30271 0x1adc37486c90992 0xe141828845179a 0x1e4c07381c50626)))) (q (q (q (w 0x2c2c40b8b5b11d2 0xf445de880f0b5e 0x89c10f8219178a 0x13265ea82230fa2) (w 0x9c408480450271 0xbfc3f6824f0662 0x39c5e285c10432 0x206c0e2838505aa)) (q (w 0x39c1898bd50992 0x24fe19b893e8273 0x12d4474899712ad 0x24fc3f682230fa2) (w 0x170409c879300be 0x864264881b178a 0x23a65ea821f044e 0x20740d786230d31))) (q (q (w 0x264126897d1452 0xb5441086c104e2 0xdfc1c2836106ba 0x24fc3f6880f16ae) (w 0x1aec4748817039a 0xbfc18980db01c2 0x12d402f893f0fda 0x206c2e081390f26)) (q (w 0x86410f82270992 0x282209ccbc517aa 0x2f2c18944c989ca 0x23a609c881301e6) (w 0xbfc3f6824f15b9 0x23a43c981c50626 0x23a609c881301e6 0x252404681f51555)))))) (q (q (q (q (q (w 0x2f8456c88210d3a 0x203c02f84b7066e 0x12a4abc8110ee2 0x7140a083850146) (w 0x136c40f89570f26 0x1fb435b86c91412 0xbfc182884516b6 0xc4c10c821f044e)) (q (w 0xf445de880f062e 0x205c2d780f3178a 0x204c474881b0992 0x1c541d241398272) (w 0x136c33e43a5942e 0x12044abc5e111d3 0x198433188130b0e 0x20224bec3150cd2))) (q (q (w 0x2de24cbc139173a 0x2ac4237846d0742 0x14042788481090a 0x265c408880f09b6) (w 0x89c3e886691026 0x39c4be8223043e 0x203e09c88090d56 0x24e619c82eb1271)) (q (w 0x88c18b80f31755 0x4e440489390fa2 0x24e440787929273 0x3cc2588812901f) (w 0x238c18b84f10ae2 0x18942fe82231562 0x2e8448b87d10c3a 0x207422f82f91776)))) (q (q (q (w 0x16d42d7880d1036 0x1dc4355880f0b5a 0x207c09c88091022 0x1dc63118ba68273) (w 0x203e09484a9093d 0x2f4248bc1211221 0x49419749399412 0x24e42728baa865f)) (q (w 0x4e640f8139102e 0xcb249cc575164d 0x136c2ab497d849e 0x1b643378664932f) (w 0x14642a946d98e4a 0xbfc4754a2989be 0x120c32f85849557 0x2c2e1118b8295bb))) (q (q (w 0x240a05bc1ab016d 0x1ef45574b278d52 0x8b41cb85a88f7b 0x39c3cf4aaf846a) (w 0xbc1de4b5b81e6 0x2e76298869496f3 0x234a098c1b10261 0xdec1a08207056e)) (q (w 0x17413b4ba183aa 0x2eae02f8276974f 0x1a425dec5d90c61 0x1a325e2c449088e) (w 0x2c3436b8bcb8a42 0x2f465d48388979f 0xef25eac6110b4d 0x10a4234442d885a))))) (q (q (q (q (w 0x2f7e11a827688d3 0x185c3454be180ae 0x6c41a64be386c6 0x92c5e882f7012e) (w 0x4c20d8c32b0652 0x86c35d40d781ae 0x15c1d883f08263 0x2cae595849497a3)) (q (w 0x13c5f2c23104ed 0x196c2484be785da 0x231a5f4c51d0b9e 0xf8a5f5c39b073e) (w 0x15cc1784bed88a2 0x5b40c842f18b62 0x2fc6228855497df 0x2fce22881d50aad))) (q (q (w 0x1692562c5b11589 0xb945d44bf58492 0x19f25fbc38b071a 0x4b404b4bf98a1a) (w 0x234030892297f7 0xf2e02183ca80c3 0xb94030802d04dd 0x26fa030c9230496)) (q (w 0x16ec2d4492389b6 0x147428c8b4a97fb 0x128c1f4849c9697 0x2dce2f08b7287d3) (w 0x163a5fec24f17f9 0x171c1d88bd108d2 0x2d965b2849488d3 0x210e00980091085)))) (q (q (q (w 0x2f421b818902f1 0xb415282a7069a 0x62603780090072 0x161a152c5f50cf9) (w 0x1d32153c5730b62 0x10de43e8017002a 0x2f461cf82270b11 0x20f25ffc11316b1)) (q (w 0xa2c1a84c0186aa 0x16c41ce858886a3 0x134c2a34c038ae6 0x2d1e25b8b468a8f) (w 0x10de43e800d086d 0xe141ab81d50d81 0x5b43a64c0586fa 0x301e0c9818f00ee))) (q (q (w 0xf32117c22f0511 0x10c1e742898086 0xf3e021877a879b 0x2aca3bdc8111561) (w 0x1aa45614ab18fb6 0x17c62f886029567 0x2eba301c5f51625 0x180c55f4b138b7a)) (q (w 0x134633884d0957f 0x2f825d7c6a31181 0x16c44f94be18b8e 0x8be2f9822e8b63) (w 0x2812068c30b01a1 0x18044d445f38602 0x18619980609353 0x26124f9c5bb155d))))))) (q (q (q (q (q (q (w 0x2c14a4985895e 0x28161998bf6852b 0x2d2a0d8c3330361 0x8d42344aaf887e) (w 0x2b0621f8ac088d3 0x29e208fc337023d 0x10fc5a04a79887e 0x2d2e21f8b889683)) (q (w 0x2f4a305c0330c15 0x10fc5824b8995fa 0x14a621f8528960b 0x111622284490b4d) (w 0x342421c00f1085 0x3c08f40d181be 0x182e1d9860a823f 0xa2c2f7861d0bbd))) (q (q (w 0x2fde0b7819097a7 0x302630085ef1631 0x2882573c23915cd 0x29bc0ec4a218456) (w 0x17e42f58b1894df 0x22a41b087fe9817 0x303e2f68ace981b 0x176c1a54c1189f2)) (q (w 0x304e14182a88bb7 0x2a0e10c84db1505 0x1e42608c4311821 0xe4c4f780ed0672) (w 0x305617988050d52 0x2ea40c58285055d 0x1dbc3fb82f3182a 0x2b3c28587f909b6)))) (q (q (q (w 0x201427c8c110a1a 0x25b40cf8160850b 0xe84395851909a2 0x211423f86c30dd2) (w 0xc4433183010606 0x88c4f780f501ca 0x2a1c40382850f9e 0x1aa426d817d0fea)) (q (w 0x13e42868acf0b96 0x142c3fc86670ffe 0x58640285050ffa 0x1d7a142c28f0695) (w 0xb2434442af810e 0x1dc15944d18d1a 0x30562f6867c9823 0x201260bc2f9071d))) (q (q (w 0x306e60b8c198d52 0x2b7260ec223062d 0x307e2da8add873a 0x2012610c2211089) (w 0x17f44024c239566 0x30960b785db159e 0x7744c58c190715 0x306660d876f0fee)) (q (w 0xe1c613c67d1009 0x5846128c1b1832 0x1954214864e984b 0x3096612834c9853) (w 0x1ffa611c1611845 0x309c40285f711d6 0x308c3e787ed0602 0x30641c38c2502c2))))) (q (q (q (q (w 0x2abc2cb41619836 0x5860b08802870f 0x2112557c0df1575 0x4439f4c1981de) (w 0xdac1904c1b800e 0x644057807e9847 0xbfc4f64c25831e 0xf9c2d283cc984f)) (q (w 0x28861248a2087cf 0x3d4072871116ed 0x30b607286b69857 0xc82512ca250d19) (w 0x3b43d24c2f8cc2 0x5a45d14c319106 0x1c8c008800b012e 0x308e1838c228017))) (q (q (w 0x111643885bf0889 0x30ce2e282f91461 0x178461ac2231559 0x2d3c222c445186f) (w 0x21e43018abf157a 0x30e643a8405080e 0x21c25e2c69b1789 0x111455e4c37986e)) (q (w 0x111643a8405080e 0x1cec16b82d90dad 0x1f6c22288789877 0xbfc1b08320888b) (w 0x30fe1ad837c987b 0x28c43fb82d511f9 0x2ab443885bf049e 0x2f1443e48fd8446)))) (q (q (q (w 0xff42be860f11fa 0x183e3ed85e1080e 0x183c4368abd1815 0x21d42228405080e) (w 0x21b42df8c368c1f 0x20a417c8c330caa 0x21d422184490c1e 0x1aa443c460f8fb6)) (q (w 0xc1c1a5877a91fb 0xff43fb83610642 0x21f44148405080e 0x88c55688709463) (w 0x1a6c11c8a31049e 0x10142038879157a 0x23f43ed8c390bc2 0x111643a84450c1e))) (q (q (w 0x3022307c0c10649 0x111420288718c06 0xe742c6444590ea 0x2f1625484989463) (w 0x194a604c2311821 0x112441482f911fa 0x23f622288750886 0x194a608c1d50d89)) (q (w 0xb645c54c3385de 0x1a3461bcad91717 0x21f442287250a32 0x17942f18699004e) (w 0x19743308a9d0b12 0x21b41118311062e 0x10e422384490b8a 0x21d43ed88690b5a)))))) (q (q (q (q (q (w 0x30c5d0444791fa 0xd0c012837d06fe 0x234446e835b0ce6 0x10e43edc30115c2) (w 0x21b605588fe8873 0x30e619882650655 0x1c4a4e4c0ed1391 0x1dec54d87231812)) (q (w 0x192c34d887d0872 0x13243de8447088a 0x23f443a887910c6 0xff4202840710d2) (w 0x111422184491866 0x21e4334844710ea 0x111e282867c8873 0x111443a86a70cf9))) (q (q (w 0x218c22387bd1532 0x101420383fd0cd2 0x10e422288750d4e 0xcdc4d543fd90f2) (w 0x2542038293080b 0xd841a582ef0fee 0x20a432882d506fa 0x193434d887d0d52)) (q (w 0x21d42248443088a 0x254587879c812b 0x1a9c434882905aa 0x1124328864d0d52) (w 0xff422288750886 0x25461f8810812b 0x1a6c43e882905aa 0x1124328864d0d52)))) (q (q (q (w 0xff422288750886 0xff6090832c812b 0x125a04ac09510f1 0x306418b44078212) (w 0x110e28e89748873 0x642222c1150d6d 0x814469444980ee 0x1c4e1e084908c97)) (q (w 0x1e7606e80eb0d85 0x1c7a3fbc1e91099 0x42419348118d86 0xe744dd48298472) (w 0x21a61ad837e90c7 0x142c27a85070f79 0x142427b8b1889eb 0x1552283c8890f96))) (q (q (w 0x22c220ac553082a 0x21d645687e917a6 0xf7a43cc6b10cf9 0x2ec13a487d877e) (w 0xf2447748fd816a 0xac2434b0f8b82 0xae1188271005e 0x6340c984d502f5)) (q (w 0x25e04a8096805f 0x238a0bdc09512bd 0x25447648e3812a 0x257e04a898a91db) (w 0x2522171c09505c5 0x25400b4949812a 0xb8604a82e0802f 0x212a08fc095023d))))) (q (q (q (q (w 0x25400a484b812a 0x3604a800c802b 0x2ea24c5c0951325 0x2545024993812a) (w 0x2ea604a8bfa940b 0x2da0d8c0950361 0x25449040b7812a 0x2e04a800a9243)) (q (w 0x14b204ac2211725 0x14b25c9c5570986 0x199c4444bd38e9e 0x306615d8b8497f7) (w 0x1f32619c1a3027d 0x1efa61fc8a10a0a 0x1a4a620c8810a0a 0x189c04b4987930e))) (q (q (w 0x1a5434985411887 0xfc021849e988b 0x17f422c864c988f 0x20d42f68b149893) (w 0x312e00b873e962b 0x313634e86a11161 0x5400b800d0ec5 0x5400b8394989f)) (q (w 0x314e229854e98a3 0x5400680170fa9 0x5400b876498ab 0x2bc1004c57801a) (w 0x31660c78191035a 0x13d623b84f50a0d 0x316e45285b510b5 0x6c61998a8b0361)))) (q (q (q (w 0x317627c850d159d 0x261a0b0c1610f61 0x18a42d549878d3e 0x16ac1e785a498bf) (w 0x8e41df8bd4879f 0x25f619b897c97ab 0x25a630c4f9086d 0x70c5d04c6380b6)) (q (w 0x3196026815e9743 0x319e11a806d0075 0x25224a1c2471285 0x2ec3274c699516) (w 0x18b631683ce8177 0x1d5a635c98b117d 0x31b60068015002e 0x1b02637c1e7012d))) (q (q (w 0x31c642788571766 0x57c0938059012d 0x543cb4c7382b2 0x14c07f8b1a98eb) (w 0x23162df88c49637 0x25a63bc127012d 0x143a63cc1f303c2 0xbf432b442b8856)) (q (w 0x31ee2a0809685fb 0x2962017c071005d 0x79c0ab4a5988c6 0x31d263ec0ff009a) (w 0x64a63ac00d002e 0x2e82039c50d00e6 0x88c3f04ba18186 0x31ee63d869498ff))))))))) (q (q (q (q (q (q (q (q (w 0x32061ef89730091 0xb6016803907e1 0x64c01d850d076d 0x3e407f876a9907) (w 0x3e407f8764990b 0x3e407f87b6990f 0x93c2df85a89913 0x32360e185529917)) (q (w 0x29de1ce8a77137d 0x1e628680790325 0x2682647c1011909 0x10e41884c91858a) (w 0x324e18281188873 0x19c41e284131691 0x2fa44e8854f0cde 0x21e264ac51d0b9e))) (q (q (w 0x10f456448798c12 0x325e28e8b6c9593 0x2eda64cc36516a9 0x7243604bb7860a) (w 0x72c5f84c9b837a 0x2fc609c88188397 0x1f2a64ec4e51469 0x222264fc37f039a)) (q (w 0x63a650c8950886 0x1e45584ca389f2 0x291404b4ca58e8a 0x318a522c00f02da) (w 0xb641c24c63807a 0x1f04264887e994f 0x32ae1e087b89953 0x143421b4cad8f8e)))) (q (q (q (w 0x32c60ed818c995f 0x75a659c977031d 0x19cc5724cb58152 0x249c04b4ae59036) (w 0x11dc4db84b8996f 0x32ee26487c69973 0x32f632c86810b31 0x1a2c5f186131581)) (q (w 0x196c58b84a29583 0x32fe33387c4962f 0x1d9265bca8b196d 0x212410882770062) (w 0x224c02f85c91316 0x25a661c9751983 0xcdc6618cc5948e 0x291c66080969987))) (q (q (w 0x3306661851d066e 0x3302661c4431121 0x49425781090296 0x32e44da803f0242) (w 0x31be0ed8c6e9973 0x79c0aa4cc782aa 0x19a425c4cc980b2 0x1a24309872a9997)) (q (w 0x1f045b486c51452 0x2212666c41515fa 0x2e841be4ccf8cd2 0xd6c339834310d2) (w 0x23fa5d0c0250602 0xd8c0558b6912c2 0xdfc1b18ccc92c3 0x1f040e681cb1932))))) (q (q (q (q (w 0x10544364ccd90a6 0xd9430983850aaa 0x1a343448be3039a 0x196c238843d195a) (w 0x21b66668493092e 0x1c2c077813105b5 0x2b6404383130622 0xdfc0e5866306c6)) (q (w 0x2edc1c284931932 0x216444887c7039a 0x21220e5c86d10de 0x8443b589490062) (w 0x221c2e4898b04ee 0x52c0a68ccb096a 0xfc0948121024a 0x1c2e65c8337136a))) (q (q (w 0x2172424c4b51111 0x225424b886d8782 0x2644a44cad915a 0x32b428e88949997) (w 0x21244da81090252 0x1c2e65c8bc90e16 0x331a424c1db012d 0x2e6265cc05301fe)) (q (w 0xbc25ccc3270472 0x3e43ea4cc78472 0x1adc37a8240999b 0x2126664884899a3) (w 0x3332669c3371249 0x26541364ccd81fe 0x166c44e82391316 0xf0424a86630cbe)))) (q (q (q (w 0x22343c088550b66 0x22642b98bcc99ab 0xb540538be114de 0x335e433837f06fa) (w 0x319c234898b17c1 0xc1466844698762 0x15cc33285990606 0x1a1c34284691132)) (q (w 0x1e0400d8cd706c6 0xb5c537468582fa 0x2f861bf837d014e 0x4cc34289ab0fa9) (w 0x1a1641783370632 0x22644a184690fa9 0x1a143c085ad0b5e 0x2740c04cd7866e))) (q (q (w 0x1ba464d8167070a 0xa45f186bb14ba 0xc5c495865d0606 0x3cc5db88dd0626) (w 0x148c2938cd70f86 0x12d4440846b12ea 0x5341e6888d19aa 0x4a40908125028a)) (q (w 0x226c19b89b50212 0x1c2c41788671792 0x148e125826c813b 0x33240aa81db196d) (w 0x118c4a4470b866e 0xcdc4c58277005a 0x2764459812500be 0x26ac3a6492b8f16)))))) (q (q (q (q (q (w 0x1c2c09083371256 0x262c459492b80be 0xb7c17680969293 0x32de115826d14bb) (w 0x3fc07c89250e99 0x12e43e6892b028a 0xf3419b84770992 0x2744508bc9136e)) (q (w 0x11cc0608494828b 0x1e2c4a4826c9257 0x197c2cd8239132a 0x4940a684950cc6) (w 0xf042d983370212 0x22bc44584b510be 0x26dc44b8145136a 0x237204ec09d1792))) (q (q (w 0x51640c886b1742 0x15520a6c5191605 0x22e44b049498156 0x32641bf8555082a) (w 0x22e60e6851d070a 0x25a4b0c41d0749 0x56c0ac89270166 0x26560b48cb0924f)) (q (w 0x2742581c09902f5 0x22125d0c46b14ea 0x68c2494cb19976 0x335623183f49977) (w 0x2052203c4071731 0xee25ccc8650fb6 0x251c4d48a7f00a6 0x101a4a3c2330b8a)))) (q (q (q (w 0x56a66bc5b30782 0x11a266cc12101f2 0x26f407f83cd17ae 0x33642e38943125e) (w 0x3302234c33700be 0x4841954cc18212 0xe7411189c299b7 0x22444f287de99bb)) (q (w 0x79c660815c9123 0x2e6452386df012e 0xcdc02f8cd910fe 0x15cc2d7859a93cb) (w 0x2c444ba4cc19962 0x10f445c87bf19bf 0x147465885af080e 0x84449748b99952))) (q (q (w 0x33562e48cd49963 0x25d424b83c110a1 0x249c01e815a99c3 0x262c4c88cb0924f) (w 0x57a658c05f0b92 0x1640f38723190e 0x1b7c1ce80971122 0x2e644f28a4710a6)) (q (w 0x223c43f83371516 0x249c07c87569123 0x42436f89251972 0x1f6c40c8975148e) (w 0x199c334888310d6 0x279628e83371516 0xcdc3348b1119c1 0x1b7c48c892699c3))))) (q (q (q (q (w 0x2164661839d0212 0xcdc670888515ca 0x24664f2851d0cd2 0x291c4848cd5110d) (w 0xcac084812512ea 0x19a419b891900be 0x26dc448851d079a 0x22463338669013a)) (q (w 0x246644184c90f89 0xcb41df82391981 0x246445c8129139a 0x19a419b809d1122) (w 0x24fa448cbc90cce 0x22e612785bb13e6 0x24940ad80ff0ecd 0x20aa493c33719b2))) (q (q (w 0x4244ba893f8cd2 0x335c412805f124e 0x1d9a493c3370a3a 0x24940ad89110206) (w 0x20d2488c05f066e 0x244409081251962 0x20943b98c9d1056 0x1ed419b851d19ae)) (q (w 0x26dc1e6882d124e 0x22444ee809d1066 0x32240ad4891866e 0x3282488c337124a) (w 0x217402f89110212 0x147419b88ad19ae 0x79c6624911912a 0x494080833702be)))) (q (q (q (w 0x1646624925936a 0x24444da8125124a 0x26dc19b809d1516 0x2644f149119122) (w 0x6e40ff8555082a 0x10f418980db02be 0x124c24b83d10cc6 0x26d408481250396)) (q (w 0x327c1b18365066e 0x32b20e5c8950a3a 0x72c02f89b50212 0x26dc48888950a3a) (w 0x20dc5e48891013a 0x334c66641cb9122 0x42402f889182b6 0xcdc66b897510aa))) (q (q (w 0x224619b88909223 0xf7c1ce86671131 0x12540848891008a 0x11ac42a85b30782) (w 0x249604e81cb1102 0x49419b8cd90d09 0x31fa342c05f1122 0x333418b8247196e)) (q (w 0xcdc2d7868501b6 0x17c44881250f02 0x1a1423488988d0b 0x11ac4888527124a) (w 0x223444d87811102 0x2744db83cd0396 0xb6411444698cd2 0xdfc2cc8ad90b5e))))))) (q (q (q (q (q (q (w 0x326c3098241070a 0x2114378872b0df6 0xa450b86c3000a 0x198c1818be30906) (w 0x13a4270865d0cc2 0x3cc5048313062e 0x19a44404685976e 0x20bc43383190d0a)) (q (w 0x72c23487c31136 0x72e5e481cb113e 0x276413a82d50709 0x25c1e0824b10be) (w 0x4240dc81e7092a 0x1e2c385815f17ae 0x30744544469866e 0x208414387eb0cce))) (q (q (w 0x36c07f88dd0e9a 0xcdc66c88b508d2 0x26dc44b846b115e 0x20e445084c90f9a) (w 0x1b6a234c1cb013a 0x5643738849056a 0x114424080db16ee 0xf8428f81090a96)) (q (w 0x16cc1e084911456 0x11a4022805f10be 0x22bc4db889708d6 0x21ec04e83190266) (w 0x13243e683370f16 0x222c5e481cb1142 0xc1407b44698396 0x81407b454b8606)))) (q (q (q (w 0xc4c188859b004a 0x1254331865f08e6 0x16cc1e089b50212 0x32c445946858266) (w 0x217c02f8cd917ae 0x26dc44b83cd0d0a 0xcdc23b878b115e 0x2ed2342c10102fa)) (q (w 0x277434246f18446 0x72c04e8469066e 0xca466388a88d0b 0xa2440788970cd6) (w 0x1c2e457833710be 0x7fc05c89d907e9 0x17c19b815f17ae 0x1d3410c893083ff))) (q (q (w 0x36c07d8103062e 0xf341c282d503fe 0xcdc385805f136e 0x1a143e688a1039a) (w 0x72c41c809d08d2 0x1fb204ec33713ba 0x1a3a0e5c36106b6 0x1a0c2cc41ff8b2a)) (q (w 0xe743eb44698cca 0x30424046858fc6 0x1adc184846f0646 0xec26a842a8e17) (w 0x10ae03b8193031a 0x1a3c33784411569 0x1dc641480f9672 0x1c64271873a9123))))) (q (q (q (q (w 0xf143378671192a 0x1c6664b85cf087a 0x1a2c16386f70485 0x15d42bb8c2f0e4a) (w 0x162420f84dd0cb2 0x24461ce858d14ee 0x328a492c0a71291 0x408d492782de)) (q (w 0x1b5c360870b0dca 0xf12000cbf3165e 0x48c4ac470b9022 0x154c65a854e9023) (w 0x252633388369263 0x2b324acc90b1221 0xeea4ecc5770aea 0x70c60843bb8066))) (q (q (w 0x204607c881093c7 0xe844f2cb210bd1 0x11224f9caad1216 0xe41f9444981fe) (w 0x1a041c34ab5923a 0xb641c143878cde 0x2b0430989f303aa 0xe741d083870d16)) (q (w 0x15cc2d785191216 0xaf45a28320870f 0xa0c04b49f38572 0x5b41a880149583) (w 0x2b962f68abe86a3 0x24a464b8bd50d1d 0x2d162f687f09643 0x163a55dc0e51575)))) (q (q (q (w 0x105c4f24b778762 0x1d8422786c493cb 0x1654227c6190e12 0x12443478555058e) (w 0x19bc3388321117a 0xd8459c865d0cb6 0x289441e47618a3a 0x211410d8310944b)) (q (w 0x27bc07a8c2d17ab 0x15345b4868c9823 0x1b0436b8c1109c6 0xdf41bf82d705b2) (w 0x2e2c36b4c119932 0xc1407a8b8b8d6e 0x88c18883170606 0x30441b18667181a))) (q (q (w 0x30be3f787f51932 0x212463fc2df1825 0x25a641c14b02a2 0x64c50c81db18fe) (w 0x3fc03b89a718ba 0x1c8c54d877d0462 0x1ec43e787db0fda 0x1dbc3fa84c9185e)) (q (w 0x2743fc809d0fde 0x25662da8958985f 0x425184db1965 0x4242c8823f0512) (w 0x2c6524c5d8912 0x16fc1388bad05f6 0x1f943f38927143e 0x256410c821f18ba)))))) (q (q (q (q (q (w 0x1f5c33387e30d0a 0xd8409984af1022 0x54c61e8239169a 0x1f6c3e8814f02a2) (w 0x13243d78c2f0fb2 0x7fc38c400b8fa6 0x1f7c1e8851d192e 0x19bc566414f8972)) (q (w 0x2c5c241866501ca 0x15cc11f82890002 0x30f41b082ff0b22 0x62448b4d0212) (w 0x9cc2d4804510f9 0x54c2df87e682a7 0x87c11380010fca 0x1a142da89590432))) (q (q (w 0x2c3eb86670fc6 0x30f411c814f095e 0x4cc3e987d906c2 0x8e44674001985e) (w 0x27dc10c8c3d06fa 0x86c388400b86c2 0x3945a689f70236 0xdfc18981c301ea)) (q (w 0x4cc0a7c36105fe 0x21cc60841538912 0x17c1b0800b0b92 0x24e2005c1530972) (w 0x3d407285e509ba 0x232c518858914ee 0x20c411185b5073a 0x209c25788250cce)))) (q (q (q (w 0x2c842ca883282a7 0x7fe28e89290d1e 0x1a3c0ff859512a9 0x2d22388c51d1252) (w 0x242c2c583c50bc6 0x138c26e847d1272 0x3d438883711262 0x25244188223062a)) (q (w 0x325c4ba8117022a 0x20b41e8851d193a 0x2c41381530972 0x30bc17f81330002) (w 0x86c11080f68003 0x2d3446a89f70182 0x20ac3ee83610626 0x30bc17f81330002))) (q (q (w 0x1b044bd8a008003 0x1c7411d823d078e 0x1b8c37386e50d6e 0x1c34565400b8236) (w 0x2ce41c1866f05b6 0x20c29081c3165e 0x2e1b0800b010a 0x22440a889651091)) (q (w 0x306c39f80530462 0x1ee440687231536 0x110421f868e82a7 0x16d437982288b17) (w 0xd842c5800b000a 0x2a6c3ab400b840a 0x89c48c81450e46 0x2c6c3ab42298036))))) (q (q (q (q (w 0xe7448c81450e46 0x39423784830732 0xa5c099800b017e 0x2e10c8c3d169a) (w 0x1c8c54d80ff0e7d 0x1ee43ed880d02a6 0x162c4fb82290016 0x30f408482390cce)) (q (w 0xd8400084c9169a 0x2e2578489185e 0x21241db82df13c1 0x544493414582a2) (w 0xfac1d6827318ae 0x8c403b803b134e 0x2e643918a9b0eca 0x26020a8c05f1952))) (q (q (w 0x1d8438c88bd03aa 0x36c07a815102a7 0xd842c583d105fe 0x321a1f5cc3d0472) (w 0x32a45cc81510e46 0x232c114815302a3 0x162c11c866707d6 0xd8417f8001187a)) (q (w 0x2c25c83d1185e 0x29dc4ec85888017 0x199c41885b5073a 0x209c18a80f501ca) (w 0x2f3c3378aca82a7 0x46c0428083165e 0x1b0c35e86b70dce 0x120e0728b3087d7)))) (q (q (q (w 0x178403b89150565 0x1c8c54d85b10ece 0xc941b888090486 0xfac37d883d12ce) (w 0x89c3da8483000a 0x20c41ce89c7043e 0x20940a982190cce 0xbfc0998489095e)) (q (w 0x2ae2379c827052e 0xec4d3816f075a 0x8c407f80770892 0x136c3918a9b0ece) (w 0xdac1b889311012 0x25d43da8711022e 0x17c28e8c9d192e 0x209c37984b9105a))) (q (q (w 0x461781330016 0x1c0a288908017 0x8c402980770076 0x1fc40dc8926828b) (w 0x12bc0a883ad0ec2 0x199c01d89a7028a 0x1dac029823100ee 0x1efc3918a9b190a)) (q (w 0x30f446a81090472 0xd843ed8813169a 0x4005882b10c2 0x16541904001985e) (w 0x1c6464b868f12da 0x2d42005c3610a3a 0x8a4465414581ea 0x2ac2ab415181ea)))))))) (q (q (q (q (q (q (q (w 0x8ec36d81d50706 0x2cbc08d83eb0dce 0x162c61e8b4d1576 0xd343e8422986c2) (w 0xe0c49282da8477 0x162c565870d13c6 0xb1c11d81510452 0x19bc28a89770d1e)) (q (w 0x289424e814f0ce6 0x409984890cce 0x2d340848c3d06c2 0xb1c407414f985e) (w 0x1a3c0ea83c10477 0x1d8400588bd192e 0x1bce1b0858b0a3a 0xe0c00682d513c1))) (q (q (w 0x269c0c881b902de 0x8c403b84db02ae 0x321c3b2822900a6 0x1c8c54d866702a2) (w 0x1bcc5cc87df1952 0x162c084814f1822 0x40998b4d187a 0xc4a0a7cc2f06c2)) (q (w 0x25fc08d415181ca 0xdf45ab82d905ae 0x1c362908c8c8453 0x242a38cc9a910f1) (w 0x1bcc5b5471d844a 0x2092379c3610a3a 0x8f40a988331276 0xfaa0a9c2ff040a)))) (q (q (q (w 0x199c418814502a2 0x20b40a982ff104e 0x20f408489290266 0x2444102824282a3) (w 0x16ec56588310dfa 0x20942d688331262 0x7fc2ca866f058e 0x173c08b868f0e22)) (q (w 0x54428e8c9d192e 0x209c0998929107a 0x54e2da8a7682a3 0x20cc0ffc5af13cd) (w 0x128624d84a1077e 0x1bf611e8a4f1065 0x1bd41e181ff0485 0x1bf436186b70e3e))) (q (q (w 0x5141118153104a 0x1bf655d882d05fe 0xc9441281090941 0x145434386fd02a6) (w 0xdcc17f88271262 0x1286111882d06e2 0x20d449d8a1f18ed 0x2da42da8099104a)) (q (w 0x24e441986650b12 0x138c26e84791216 0x232c25080e508fa 0x199c41881450446) (w 0xbfc3b988270266 0x20b40a8837106e6 0x26a441a44798992 0x3fc03b803b076e))))) (q (q (q (q (w 0x13621dbc23100a6 0x2ae4250c16f09f2 0x24c428a83b7075a 0xec4d388270266) (w 0x14c3da80ff00ee 0x2b041a543ad8462 0x136c2248a1902d2 0x199c3b380ff075a)) (q (w 0x1c8c3b987b51536 0x90c30985d6875b 0x1cac38086f504fa 0x1b0c35d86b7064a) (w 0x87c1d0858307d6 0x196c32f86671062 0x243c57184810052 0x13940798abb1196))) (q (q (w 0x4cc23c87d3075a 0xdc41b982ff104e 0x40a8836b1012 0x2b1a13ec14f185e) (w 0x242c2c487250b6a 0x232c332847d0cde 0x20c40a282231272 0x138c26e89490fa6)) (q (w 0x325c08a8931075a 0x14742358c9d12ea 0xdcc1b8880904fa 0x4099815106d6) (w 0x53c61782ff104e 0x25c16a8c12829f 0x5460dc81db0706 0x8c403b8c7d02ae)))) (q (q (q (w 0x1dac642800700a6 0x304189427d8e46 0x204413e87dd0452 0x2d3446a81090f7e) (w 0x4cc17f87db1026 0x8a643f836110c2 0x2fa434785950475 0x1d8408b81d5187a)) (q (w 0x14741b08861107a 0x40a7882b0452 0x13e42244001985e 0x8c4215414f82de) (w 0x204439187b68453 0x21dc3ed881e8477 0x21dc60887e884fb 0x8a411d438386c2))) (q (q (w 0x8a63e5838304fa 0x12e41e8800b1129 0x8c464182288017 0x1c02980ff00ee) (w 0xe0c005827d0476 0x2e41b88050f96 0x2e0058a511009 0x8c463e81510855)) (q (w 0x42402980ff00ee 0x9f45a687890476 0x20141c18361193e 0x544379889482a3) (w 0x27441b800b100a 0x600088890002 0x1aa005c5b51615 0x61407784190532)))))) (q (q (q (q (q (w 0x1bac36781670306 0x2ac21c86db0daa 0x10e2035c5571712 0x54636b86c11772) (w 0x234a000c6690001 0x75415c8205004a 0xdfc1be89f70182 0x30f45a6858b1932)) (q (w 0x60e17f83610626 0x2012114c36106fd 0x60e04e80010306 0x25e211dc6c30db9) (w 0x441b427d8b6a 0x3cc53740018306 0xc4c15c80a7032e 0x20f461e837d06fe))) (q (q (w 0xd8443381330307 0x1ff417f8881105e 0x27da1c1c09d0002 0x19a41c143ad8432) (w 0xd8417f81828707 0x41c1889e8307 0x10dc28687188003 0xe0e03b89a7029e)) (q (w 0x24a405382b90c95 0x2e2a1dbc37d06fe 0xe0c3a643eb8436 0x2a6c1f587eb0e46) (w 0xedc1ae83551042 0x27dc07a80e50432 0x13243e6831316ae 0x27440382ff10f6)))) (q (q (q (w 0x27600088391142 0x2741c1c6691115 0x600088b50002 0x9441e80c1076d) (w 0x2d5c61d8b8c813b 0x19c428c868c876f 0x17d414582b08833 0x13e41a88c750f2e)) (q (w 0x1e9a158c7230a1a 0x14741c387a1161e 0x64c03b8796870f 0x16bc2cb442b948a) (w 0x1aec3d383c30aee 0x2b643438b0f0e36 0x26428e83870f42 0x10ac0dc82010aa6))) (q (q (w 0x54c06d80f50f32 0x1c8c55d8b1f13e2 0x18240c488d6870f 0x2a6c1a587f10ed6) (w 0x25744848723149a 0x8c438c442b8dbe 0x2a6c0b7879718ea 0x11263918a4d069a)) (q (w 0x20c23ccaef1735 0x1adc36486e30096 0xc1443189bb0746 0x2b6a2ebc6630606) (w 0xf6c1ea8555192e 0x285c3718715074e 0xc144dd80210d6e 0x27821eac6630606))))) (q (q (q (q (w 0x5bc3b588230462 0x1c8c1a68a9b0696 0x1b3e61b8c108c97 0xac433383871861) (w 0x1b7c367878f12ba 0x27dc1888791108a 0x2c7c07a87db0f26 0xe1e00089ef01da)) (q (w 0x1b6e10d86bb0d9d 0xac63c782b10891 0x3d43c983870db6 0x1f6c4f78abb01da) (w 0x2e1a1c3c001163e 0x5bc21587dd012a 0x2e24055844b069a 0xe142ab836305aa))) (q (q (w 0x1e7c40981d311b6 0x2c7c3ed8c99070e 0x296c4f740958002 0xd8c03543878992) (w 0x236c5db83851452 0xe1c3cf87bf03a6 0x326458f87db012a 0x1b3c158406b8002)) (q (w 0xc0c18280f50d76 0x1f6c3c98311062e 0x1e3a04ac0010f36 0x1e9404a82230892) (w 0x1e6c3ed87930cce 0xf5204ac4db0002 0x2adc4e483610bae 0xac60e989ff11b6)))) (q (q (q (w 0x138c15880950f19 0x4fa04ac0010992 0x28c49286e315de 0xc140758ad90d6e) (w 0xc4418b8b870606 0x1f721c3c36103a6 0x199c44182230c96 0x28c00f8b8487ab)) (q (w 0xc4c0a083030857 0xe1c1ea87bf01ce 0xe141b1881305aa 0x21840e988db0fb6) (w 0x326403580950f3e 0x17fc44e406b8002 0x2b6458187e0812b 0x130c44c896d0446))) (q (q (w 0x219c0be84eb0cce 0x2b621c3c7410f02 0xdfc1c281410146 0xa4422838715a2) (w 0x27bc331874b1376 0x2a9c40b8313062e 0x1e8c433888101da 0x12a035c00100d6)) (q (w 0xc1443186b70d92 0x27ba1c3c6630606 0x1eac07682b109c6 0x22240358001113e) (w 0xa2c155406b80d6 0x30844d242b18bea 0x1ca433243d5956e 0x2e6c09f4449908a))))))) (q (q (q (q (q (q (w 0x1b3e1d188448c97 0x4ec0a085d71061 0x143427c8ab88baf 0x1b7610f88c88db7) (w 0x120a379c0770ecd 0x1cca187c30f0afe 0xf6c229804b0d9a 0x155c0a080a515fe)) (q (w 0x289c3ca457f890a 0x25242eb46fd8002 0xc4c466896d0a9a 0x20ac3ca80ed0dfa) (w 0x175e0358001105e 0x20ac00089a50f29 0xb142cc46fd80d6 0x1c8c37982b28e03))) (q (q (w 0x88c3e989150bfe 0x1ed454d89491062 0x8643ca8a2709ca 0x20ac00088350dfa) (w 0x4ea379c06b105e 0x1b5c0e8814108f2 0x89c18786b70dc6 0xdbc3338831043e)) (q (w 0x2024339836b06da 0x1e5407688270de6 0x4035882f1056 0x1ac41b86fd0bae) (w 0xc3e2fe867c80d7 0x243c0a080210afd 0x1cf44fc436f89ca 0x4ae095849c88f3)))) (q (q (q (w 0xee22ebc5fb0cad 0xa424246f38066 0xde423b806a8dfb 0x316406c47118cfe) (w 0x2b9c34540d982da 0x73c36b47199846 0x1cce15e88c28e53 0x1cf65a7840d14f9)) (q (w 0x16cc1e086870b39 0x1a1c5b2459d99ae 0x1d5e66b85b30782 0x24323b0c46b0e25) (w 0x1a042cb47818b92 0x1f6625689cc8d03 0x2ac407c0a307c1 0x21262f08aac9023))) (q (q (w 0x5640af812518c5 0x324a431c4b711da 0x101c3328a2b0a4e 0x101a43cc46b0632) (w 0x902203c6590d02 0x2f8c18186e70df2 0xc643328879158a 0x1a062b983c108d6)) (q (w 0x1be60ae824b11d9 0x1e0243cc05902bd 0x2e9c04b487d879a 0x9ba448c5c91316) (w 0x17244c588910496 0x233e0cb809c9193 0x62469c0291089 0x63c0c9816d00ee))))) (q (q (q (q (w 0x24460df8b1c921b 0xd4248cc19b14dd 0x2f2493cbef00f6 0x13c43de404d809a) (w 0x25263048ace9263 0x255628086090cf9 0x256600a800d1895 0x2432394c1bf0e51)) (q (w 0x196c23c490d8e46 0x28aa23cc66f0ce2 0x20a42ce49658212 0x233c4fb459d8eae) (w 0x1d5e5a6837f119a 0xc4a414c3090645 0x15a2467c43911a6 0x5e404b89a309ae))) (q (q (w 0x23b44318bdb01aa 0x17c19b895d069a 0x15a6182831281ab 0x29343de486381ca) (w 0x141428084f10f5e 0x25de02c826c91db 0x302a1ddc42f0775 0x17466a497b8bee)) (q (w 0xf9e1f383ca92ff 0x31a24c0c04f18cd 0x4465b49a3866e 0x27360038cb89393) (w 0x27924ecc723180d 0x110422749e18876 0x6260458188889f 0x109e21384290cf9)))) (q (q (q (w 0x30b2214c5b51461 0x10040c449e581ea 0xfae11083ea8313 0xdfc1be80a71231) (w 0x36c2568a489233 0x6744b6832293cf 0x1974191419d8342 0xfba0d0c19715d6)) (q (w 0x13840b34a2798c6 0x2b640328181030e 0x3a40e283d50dd2 0x2ba2032c36510c6) (w 0x93c19841678cba 0x142427b83509463 0x319206cc0d9148b 0x17f46074a498206))) (q (q (w 0xf042038680949f 0x1a062ff8446880f 0xc9a52dc6870b2d 0x1d84084868716fe) (w 0x6da53ec3c11456 0xec45a341b7824a 0x21f202ac5c300aa 0xcdc02f89b713ba)) (q (w 0xe41ca487d896e 0x2b060f18bda8073 0x64a1ddc3bb090d 0x1cb422a4ac7820a) (w 0x2f8c4614acd8daa 0x2b9e2fc858e95b7 0x1a2a577c5fd0fe1 0x14745b14aff8c26)))))) (q (q (q (q (q (w 0x8fc11e89f49607 0x216211fc3210646 0x27d62d785b51792 0x2254587c4071159) (w 0x217419b89b713ba 0x335a58bc7ab13ea 0x22142b983c114b6 0xcdc4db89dd10fe)) (q (w 0x2c5c3cf885113ea 0x296e4538361100a 0xd84402887d1161 0x1e7a52dca5b0f56) (w 0x19fc1bc80010e22 0x305252dca5b162f 0x211c2fe8c750a0a 0x1e3a58dc6a7088e))) (q (q (w 0xc5c11185c91776 0x1ea45e1879908be 0x2c6c3c68b1d96b6 0x2c5c3d287930f52) (w 0x54258dca5b06b6 0x2f0c42787771996 0x2c7e1b1836501e6 0x277444984071155)) (q (w 0x27d442d8337136e 0x178422387b89643 0x211c3d74b2f873a 0x305433e85ff157e) (w 0x2ed45978a9c9663 0x23b45984a9d8622 0x2c843538a9d0446 0x62476c9f5162e)))) (q (q (q (w 0x2a6c391890d01fe 0x24363e487e703d6 0x352476cb1f11d9 0x88c19b87e71516) (w 0x21f40be84b7062e 0xb6414e40d581e6 0x1aec0c98ad900c6 0x218c18180db01ea)) (q (w 0x9e41118311062e 0x7ac282834b121a 0x2532031c7c910e6 0x21f4031490d8d4e) (w 0x296c58d88ed01aa 0x29f44514063962e 0xcdc4db89dd111e 0x35607983130cc2))) (q (q (w 0x211c2238c151579 0x215a476c6a70a0a 0x23b43e280d510fa 0x296c58d8063114a) (w 0xe745da4063962e 0x1f4440682230b6a 0x1ecc2828ac3121a 0x206440e86a70272)) (q (w 0xd6c58b8b1b00c6 0x2eec3e7406394b6 0x117c18b82230b92 0x200c0798bc30fe6) (w 0x17f44238ace81ab 0x1ec42828447182a 0x72c40186a701aa 0x2c5c33f8063181a))))) (q (q (q (q (w 0x2042031ca5b06c2 0x72444283850782 0x26dc0a889dd10fe 0x1e7c4fa8851066e) (w 0x2c5c443887d10c2 0x1e7c441836306ca 0x4e603183610ff2 0x25ac60a8aef088d)) (q (w 0x31043df8847110e 0x296c03188130272 0x18e58b854906b6 0x4e600780070f2d) (w 0x72e16d86ef03b1 0x277444a8b0f10b9 0xcdc45889b710fa 0x16bc5e488ac8ddf))) (q (q (w 0x229c3d58b170dde 0x203658e8b168ddf 0xdfc188865d15d5 0x1e3c408c22317c2) (w 0x20343c685051586 0x1e6c3d287a90d4e 0x1bbc0318b170a92 0x197456d88aa901b)) (q (w 0x7240de8bc90446 0xdf41bf83170626 0x224a4a6c58b01e6 0x216c14484070fb2) (w 0x16bc2c88337162e 0x11e457f8b04880f 0x36c449846b12ea 0x25140af81090252)))) (q (q (q (w 0x152420384b700be 0x1f240f583370b16 0x21416d4407962e 0x285c376870503b2) (w 0x29c10f82270446 0x7661be837f176a 0x25342038bc91155 0x193a203c063101a)) (q (w 0x2b9432946ed954a 0x13c428a868f0c22 0xb540dc894b0ade 0x12dc353837d06fe) (w 0x3cc18b470588be 0x1ee434087d68fb3 0xaf463846818d4e 0x7240de87050d16))) (w 0x2f0c11382230cba 0xc4c1be837f10c6 0x4a2c0f30fb2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(2,222653386473476),(5,59380406493229),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(14,2415992837),(21,574470677118448055489593131141),(22,8560226109437932511365),(23,460565986559529553624057397393),(28,887299847174111366),(38,62870636594534725597626501),(42,8892362091551219982469),(48,8560190076241860485272),(49,8412670130555909038104),(50,2576076493046892501461550294605849),(53,1144037464883069055),(57,9334975827192111595665),(60,9334975827192111595653),(67,1824000733125787664),(74,1139541012886429792),(75,95668115996806),(78,23576451838468267098488853),(91,797232802361991302),(93,77380144857966264442298513),(104,382836206641291283),(105,7969961822626277163157),(106,76472859945169127821721629),(107,117658147291287),(108,4543787171710048949956116472823955),(123,25388696716618210033680388),(143,7859155249146639884435),(149,999917878961954963),(150,118209849516191),(151,819742003801809042),(152,1787953793560887300),(156,89070643503128),(162,55531041865733),(166,572010485097603104),(167,76472638606797828695203973),(168,3726593608951045267472),(169,454914145604149284),(176,106115086336028),(179,8523472947),(181,999920078253449373),(189,842268248611356806),(193,38386936930475482173333528),(196,515045020690834944425465094277),(202,549474892626935839),(206,571991241227755547),(208,571991241227771935),(216,106115422937245),(219,67102282895142189979115673),(229,1947232653978680715647880444182544),(235,193137990638882247014594314256),(236,2109620691684438091619230967595026),(255,60480052568134),(264,1044936280432205960),(276,69823350890528),(279,1058471818326024355),(285,27204004159657835187290116),(287,255039224433914812507084685316),(298,1035927981531652258),(318,499958389288804420),(319,32038231518424479794610180),(320,737829794609565677363315097612),(322,15772115119),(323,102816619536547),(324,15436677319),(330,6862981524623493144709),(337,12550676639),(338,1153060608600146093),(339,486445391383437348),(343,1652863947285708816),(344,9335110950025614958756),(357,633902075796053851399440351440),(368,869292046472691846),(369,1085464828586475654),(376,463926292795432998),(382,77380144848956864553558161),(388,216057726263300),(391,1153060609002799309),(407,828762947891486873),(410,869295345208918169),(420,38387896044061079367925786),(424,8043699253277296402579),(436,32439284260889),(439,3579051173862111911956),(442,193137991266184148706750873616),(449,139654956302420),(451,30528513121459243250163716),(458,887298196832829572),(459,109412279795844),(466,25390246441303525124358148),(470,1351735),(475,262472608100391528860559532077),(476,954875284611965060),(477,68916889258320926084333709),(478,1026937276964839556),(481,179226167279687),(482,179227241021511),(483,179227241136199),(485,14362935495),(486,15436792007),(487,130857387606182),(490,218258762735641),(499,1071974373085733030),(500,1049460773398061206),(501,240183944073130178505932521490),(509,1824016129241759820),(510,828762947891437715),(511,923326993851793540),(514,12282257561),(515,4868342869614135555071701982650392),(516,986377388634980484),(517,1058434982672908420),(519,128657491853447),(522,53332622811168),(524,69825498669118),(528,663550369827195340507324743684),(531,140754468610253),(532,486444290798067748),(533,193133457167076708752856129545),(534,1067478470241067140),(539,1144042962843959422),(540,26642513949),(545,572010484829167638),(546,14499532685342140456964),(547,1153060608667295901),(548,982961267046057394157905920004),(551,274854729019146898384798203934),(553,1513254010118275088),(554,1513262256791060496),(555,77379554481074067932971161),(563,1008921229187940496),(564,314468205850267247214774861862),(570,14942268070955837972498),(572,38387933104198907553087508),(573,3837377677628765667349),(577,5704810515),(592,1139532766213791901),(612,6510256157),(616,69827176415279),(634,128657693253660),(643,1135035763789561884),(649,9298154428528259072029),(657,6789226074625692434568),(660,237713202667162534831567568912),(661,12913288357932669026334),(662,12913288357382577635358),(673,1008928926708973726),(674,1144037465621479582),(675,1144036915731415198),(677,3099282703358974140420),(692,163859),(703,29319845709387882234544132),(709,8523472958),(718,55617339782617703096328255),(728,486445391383535689),(732,1148550411634647238),(743,572024229395619902),(744,549500184615862322),(747,77380144830940816776495277),(749,15906726075),(755,32947139744651717431099436),(760,139104127590618),(761,3959660569),(769,139104127500461),(773,623994323983044137830048964741),(775,247725469846380563),(778,572024230066503727),(780,1648378493627318318),(781,1648386740300103726),(784,77380144848958513820860591),(790,1148544912935215270),(791,1080995317913796782),(792,1144045712696983726),(805,3579091706258489786385),(832,76473450434688695457382428),(834,8412616112100734443564),(857,3689546993468761587716),(858,1751958535203831884),(859,216056316706820),(860,27202085455049552476389380),(861,218255339962372),(862,220454363217924),(863,1806001730732277836),(864,1783468336479453200),(865,224852409729028),(866,1842015131635269648),(869,3252489),(870,3350793),(871,1787984583108108339),(872,3219725),(874,1751943139087859728),(875,1765453937969971216),(876,544517586435401577992574348370583384113170),(877,9335106465118758871104),(878,2150185509078979950894331883307012),(879,12550660253),(880,1004400035360940166),(882,3252503),(886,5192893616968946621027036181577766),(887,623990696393793408221468696600),(888,57181383196717),(889,954875284611965069),(891,3252519),(892,4564077006535937092456068171235462),(894,414377897445457925),(895,3219755),(896,4058752127208773902383),(897,33549388792942766262992900),(898,5132046384832301804112244608843820),(900,4095654622005155168302),(901,3763460089244863840260),(902,572010485164548127),(904,123153825833025),(905,463922444504809545),(907,3219781),(908,70126220505434772992385079),(909,3252551),(910,463926291520135173),(912,864775250289164352),(913,12550774947),(914,1783483732595425356),(915,141304223744096),(916,14462598670296438546457),(917,1837526928123871308),(921,4095528492075443273744),(922,3187039),(923,3187055),(924,3219805),(925,1769972933713313868),(926,56523628517152626109022354),(927,900808995714924616),(930,774708206148550700),(933,46734747738132),(934,1144003375592931454),(937,118209849516179),(939,572000037992120375),(942,729668911339962396),(944,463922444504834121),(945,1035916984536039526),(946,963859390498111574),(947,864780198695960640),(949,954852191243370580),(952,140203907670209),(954,126456052408487),(957,1053962173263855674),(958,819744202422255670),(960,8892344072204908544136),(971,729666712316706840),(974,224852409786389),(987,138549337931908),(990,1053962173263609884),(1002,1008895386771816544),(1004,5704548381),(1005,572010484225024059),(1016,1053962173800874068),(1019,106114483200153),(1029,837758600931737658),(1030,564564737734765928646009430040),(1031,3837283095438648811537),(1032,2576116112568795446251493079089176),(1041,65894279507321682803384404),(1044,1769948742108233732),(1053,8080516166485946712196),(1054,4161200150),(1055,549497985189953586),(1056,7674638256168252833925),(1057,14698373267),(1058,26642636804),(1059,14698373277),(1060,130299040931876),(1061,981896881503576211),(1062,106114483224729),(1073,696339),(1076,69823350923296),(1078,1135017064173068359),(1080,132507057733805),(1082,1135036311263821868),(1084,7969822190145161560209),(1086,1085491218744795289),(1096,72845197051657038970732678),(1115,131956832239721),(1116,8523427186984063484040),(1117,423386197889835030),(1118,436896996973273119),(1119,8892371076209278582920),(1120,140754603090095),(1121,2877912777172151681040),(1122,9445818464107210006701),(1123,32039854985043495507607556),(1124,72845197051661986773057670),(1125,3691282452),(1126,450580),(1127,218257688862740),(1128,483364),(1129,218257689042981),(1130,53330676531229),(1131,8707655931444088512657),(1132,77380144799411771899379857),(1133,53330676531225),(1134,483348),(1135,8892375579807764914321),(1136,108311895253074),(1137,1013416030708703366),(1138,1153054008711422112),(1139,8892235963821135560743),(1140,140754468831325),(1141,6778404909),(1142,9335137992514838175844),(1143,127558852591799),(1144,35737349365785),(1145,572010485164728352),(1146,100065961246871),(1147,130857387729062),(1148,128106527227976),(1149,436900846606229533),(1150,1044950024864448657),(1151,32039854985043496313012240),(1152,572024229194063927),(1153,9445818464106941382849),(1154,9445818464107210014913),(1155,76472860116369143835926688),(1156,954858789118541908),(1157,56631627382820),(1158,9335137992515777699993),(1159,436895897662758932),(1160,14610172622886114959385),(1161,8449514106052710547592),(1162,11878793260),(1163,64382716314359581811826824),(1164,237713202408993703785947955224),(1165,68010047216041584393093256),(1166,574473094970082794893887996036),(1167,70126110081705203691749508),(1168,106114751643782),(1169,995351048690933780),(1170,53332622581777),(1171,66498963701488990584733843),(1172,4161200166),(1173,47833453600787),(1174,5192893615759615162255549444726960),(1175,574469467638996418572978274436),(1176,76473192180283217255039004),(1177,8560118002701748928556),(1178,8560081979953923776648),(1179,8412580045369423429668),(1180,30529029805962833669799940),(1181,1040450275608436886),(1182,140754603090151),(1183,139101106503744),(1184,9445872508951737270445),(1185,8560320675683251806344),(1186,344405802942309254511964135856902404292637),(1187,596756317761046538366634664089),(1188,76473302901278405414985782),(1191,68010047053911997807755400),(1192,140754602959063),(1193,140204712927447),(1194,1153060607928934573),(1195,140754467790941),(1196,1053962173263970376),(1197,1040453574143320214),(1198,12550791341),(1199,1085473624947933318),(1200,32946327961800136819097604),(1201,8301940138067320078360),(1202,83018967064646),(1203,69822948237334),(1204,9445881516150992011439),(1205,1157564206682996820),(1206,69825297104947),(1207,571991241496346666),(1208,5704810516),(1209,468414498119122961),(1210,51682885672982),(1211,6789194543930004414609),(1212,499958389490360388),(1213,132507057823962),(1214,127005875183766),(1215,1085486270942593169),(1216,8449491577607535337605),(1217,486445941273698340),(1218,1040449724912951449),(1219,9408978994412817670278),(1220,1153027619291398297),(1221,132503030710406),(1222,9445818463005819084976),(1223,1148550411701772471),(1224,8560248627436069265541),(1225,869290396399935622),(1226,6899798442230055862412),(1227,121502545084448),(1228,1013430327178879174),(1229,1085496718383702214),(1230,77380587593335932066791632),(1231,9408979020804519690448),(1232,311984466277949306299178270736),(1233,12282175632),(1234,5704548377),(1235,9335110950025413558412),(1236,1085480221749313693),(1237,12349530275),(1238,55617081703874596701413527),(1239,9445818463007429755073),(1240,10805059632),(1241,46732599918617),(1242,12282175638),(1243,14429905049),(1244,5704736797),(1245,46734747664409),(1246,118209849516185),(1247,454914145604149268),(1248,454911396825079828),(1249,3837377677627759034388),(1250,3726679198787327729684),(1251,454916894383218717),(1252,6789181033131055235208),(1253,3579096243393221804052),(1254,6789185531782209126533),(1255,486445941273698372),(1256,50583374045252),(1257,35738288889881),(1258,141304224292990),(1259,50583374045204),(1260,628940037776913478527738871934),(1261,53330676416541),(1262,15503655095),(1263,292766415063498790),(1264,490950639540117548),(1265,15089873544343584096289),(1266,216059739389973),(1267,68010010282037533673201685),(1268,6778478637),(1269,436899746758762521),(1270,391847256133091353),(1271,6174711828),(1272,50583239426068),(1273,571991241227903023),(1274,900820541056557157),(1275,450596),(1276,67626139820052),(1277,1071984270166909129),(1278,31133492715770148257153028),(1279,46731391868936),(1280,3837359656632313847816),(1281,12282151049),(1282,1153027619761135750),(1283,3691298838),(1284,6174711837),(1285,140750441873581),(1286,106115154436246),(1287,1148550411701772486),(1288,247711724743057416),(1289,8560194574893215695001),(1290,279253416822579247),(1291,213857293451268),(1292,8117346601489669456017),(1293,53332421566534),(1294,1085478023464272017),(1295,16175128751),(1296,127006143783075),(1297,131403183644834),(1298,7969961783589587107895),(1299,534852968530387177594783252633),(1300,572010485097168925),(1301,47834460635158),(1302,1153054008711512224),(1303,1153054008711315609),(1304,15503646870),(1305,5704663069),(1306,50583374045213),(1307,131957100593356),(1308,140750441676953),(1309,140752589430937),(1310,77077913394053208400593041),(1311,8560284664479895593158),(1312,83019436843090),(1313,995415928669397190),(1314,8154420250116200046739),(1315,12349530287),(1316,65289853400915678338359429),(1317,1085495068914647213),(1318,15772115117),(1319,9335137999113988522038),(1320,5704704029),(1321,77380661380310575825158317),(1322,7674750854956036792460),(1323,140750441807905),(1324,77380661380308376332140689),(1326,97318390186118),(1327,132504104468633),(1328,14832853179),(1329,1044931881714384933),(1330,792728653180010605),(1331,31435871780664538833403927),(1332,1143997876692230165),(1333,131951865069653),(1334,42540184510200241544432534566057295914),(1335,237708063293524588113074257936),(1336,1148547113166889158),(1337,7969885235041178214486),(1338,29319919527919614859747397),(1339,3837377681477190885412),(1340,38387305910397901178519568),(1341,1085491218207842464),(1343,8892375604548789969060),(1344,106115154444448),(1345,121507108528153),(1346,1062946280693907493),(1347,140754603090155),(1348,7969898764533436194964),(1350,17181958239),(1351,77380661380311125580972207),(1352,1499271),(1353,140754602926299),(1354,140750441865392),(1355,14831755284),(1356,14831755293),(1357,12550643859),(1359,16107651092),(1360,3837377677628564643910),(1361,17114710111),(1363,5704736793),(1364,423386199433338905),(1365,6778445869),(1366,59380540940324),(1367,50583239335955),(1368,1053962173263740972),(1369,1139543211641413805),(1370,574473094970082794893888233608),(1371,5704663065),(1372,1053962173263904832),(1373,6174711827),(1374,1139541013557887076),(1375,1139541013557887020),(1376,8302007711304795758728),(1377,1153060609002799277),(1378,463926291855884326),(1379,8117526747124300087429),(1380,3763460089245669244944),(1381,15053020599040051159118),(1382,29017208394613596604317712),(1383,1053962173263822902),(1384,1008892082800304153),(1385,1080995318115123374),(1386,83014805782536),(1387,32039854998555396720361488),(1388,14610393306415957008400),(1390,3984965149813551734804),(1391,571992890763616281),(1392,69825498406943),(1393,53332421550100),(1395,8892375604549394137252),(1396,8523825231),(1397,69827175915551),(1398,25993897523213369436422148),(1400,52232909922324),(1401,427877700808679444),(1402,141304223744064),(1403,35738087579673),(1404,141304224292960),(1405,162180246945796),(1406,6510207008),(1408,141304359002208),(1409,4685909891718998056985),(1411,67074370527258),(1412,283744370790965268),(1413,59380608049197),(1414,14462819353826146312208),(1416,12349530135),(1417,1085496718316462281),(1418,1139541012483932224),(1419,1008922873286893592),(1420,138554170360012),(1425,572024230267805751),(1426,8892402627246401446051),(1427,9335137999664684073153),(1428,1153061708514549982),(1429,3837386685926659637270),(1430,486447590608248900),(1433,3984965149814021595204),(1434,572024230268117079),(1435,77380660763244851725328454),(1437,140203907703009),(1438,1148541614534877382),(1439,215425142586392244015402713092),(1440,119687567279481713177509904),(1441,32039744327098153717481476),(1442,76473450488741795987030100),(1445,32040113316027771239383056),(1447,128654404575399),(1448,55528692809733),(1449,140754602549415),(1450,53330676531231),(1451,53330676473887),(1452,436865108451442708),(1453,116558433329173),(1454,572010485164728400),(1455,4058752127208774099017),(1456,5704704025),(1459,828753601908244529),(1460,38387933023129164310626320),(1462,51682885673030),(1463,193141617416327579002919297028),(1464,1148550411634393254),(1465,1067461420562292834),(1466,499958389087551538),(1467,8707908163812029923461),(1468,1026937276964839561),(1469,314468809833471633321965903888),(1470,65289410742128095838478472),(1472,1153027619291373721),(1473,59380608049188),(1474,23575750736078931868385284),(1476,14610258206123582955552),(1479,14462814860124271362078),(1480,3355762723),(1481,866596112242180292797012377630),(1482,8560226109437932765329),(1483,9445818464105330712752),(1485,53332622319625),(1486,140754602959067),(1487,139100703981626),(1488,3579091739247999885385),(1489,51989713908682455394680964),(1490,999917329072070854),(1492,7932928714643535429766),(1493,8560194574893215678617),(1494,1085496718383702182),(1495,140203907358895),(1496,11216075287318893994000),(1497,1787984579886465028),(1498,57181383196708),(1499,237587),(1501,9335137996365679427757),(1502,1144045712898310318),(1503,140204713058535),(1504,140203907670214),(1505,55531042054164),(1506,999917329072046233),(1507,12282282137),(1509,572024229395415071),(1510,468430992672432175),(1512,468429893161000965),(1513,15053110669932885622814),(1514,218256078299140),(1515,7969822189595405746312),(1516,8892371075659052818568),(1517,7969817686545936883848),(1518,2555776747748960717204518735167497),(1519,8560320675682781823109),(1520,237708063994631475549702422552),(1522,8560118009301302313093),(1523,1044936280230731909),(1525,262473817026211141840735059986),(1526,3837359656632179630088),(1528,125356808290333),(1529,436899746289295377),(1530,130857454854307),(1531,8117553783565471350924),(1532,1153060608667132061),(1533,15369666644),(1534,127008962560183),(1535,3579060193705750372372),(1536,35738087776278),(1537,463926292661215268),(1538,119687235161515096971542558),(1540,1062946280693801093),(1546,1153060609002922204),(1547,140753663172768),(1548,193137688518112311398983925764),(1550,6778363924),(1551,486444290798067732),(1552,218256481034277),(1553,69822948237350),(1554,66498447125092136012382340),(1555,47832917008409),(1556,9445818464106941358256),(1557,25691666068309712209895445),(1560,1026937273474383893),(1561,283744370790965256),(1562,59380540940333),(1564,15637864598),(1566,69823350890534),(1567,9372085521654668328988),(1568,9335047913369357680668),(1569,9408924976504311513222),(1570,9445881516149850636422),(1571,14497276039),(1572,77380587593335931865243849),(1574,17249067233),(1575,1053968771273293926),(1576,8634058123378244501636),(1577,101553347939368097936900112),(1578,1053965472738410592),(1579,1053962173935091798),(1581,131956697792617),(1583,1148547113099509926),(1584,76776124651994072158019710),(1585,905319193217540233),(1588,101167351931024),(1589,72846303856306408943321222),(1590,1053967671761666148),(1591,783714856385847430),(1593,534855083523274098506038673542),(1594,1053962173263577112),(1596,869290396399902854),(1597,9445881501853448011910),(1599,842269349196890252),(1600,79792941346134117385961476),(1603,7895936133009253769302),(1604,1134996177076560021),(1605,132506654916791),(1607,729669461565677652),(1608,311984466277949306298708508688),(1611,572010484829167686),(1612,69825498456095),(1613,14610172622886114959389),(1614,53332153114653),(1619,35737148063761),(1621,7379400247656378327068),(1623,76776124651994073097543806),(1629,423386199232077855),(1630,4686026994657910317094),(1631,139098690715676),(1636,6789108968389319229585),(1639,139103656788052),(1640,1992455546986249207812),(1643,6789226034488081571913),(1645,101167351931027),(1646,3837377677628094652436),(1647,828762943059058773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475727,get4 s2475727 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475727 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac433e84471261 0x15240ec493192aa 0x7662da839d0906 0xb5c188891912d9) (w 0xdf42c585490446 0x252c38286809297 0x2c5c203894503b2 0x101e40686ef00c6)) (q (w 0xaf464d8c211185 0x19740e481bd0d16 0x1f64189837d06fe 0x1a06031886b01e6) (w 0x279c4474705880e 0x65c575897508f2 0x1f8c5f0837f0336 0x1f140f585051586))) (q (q (w 0x229435383370e0a 0x1bbc406840710d6 0x101e0318b170a92 0x1e443cd85490305) (w 0x3544024183962e 0x24340ec87f281ab 0x200c06a87b1100a 0x18c2038183162e)) (q (w 0x2bac15e81ca81ab 0x3520c1c0a70d16 0x13c449641cb94a2 0xdfc0d08be083b3) (w 0x2c5c2a486ef8b16 0x1c160e580d500c6 0x68432e8a1514dd 0xdf41bf80a70306)))) (q (q (q (w 0x2c5c2a487050b16 0x3560e580d500c6 0x1bbc3f141838d02 0x229c35385051586) (w 0x1ffc45281830f8a 0x2c5c2a4840701aa 0xb5c64d40d580c6 0x88c1be837f0872)) (q (w 0x22120c1c88310c2 0x1a2c3478cbd13ba 0x6f446182b9057a 0x21841be837f0392) (w 0x117c42841a1866e 0x7262d685b51776 0x7240d087570ff1 0x21840c187dd110e))) (q (q (w 0x18c58b88891106 0x22220c1c0d50f3e 0x152440841a181aa 0x220c4308063162e) (w 0x2b0a031c0d50306 0x18c3ee888712d6 0x2c5c0d085050a92 0x18e06a81830f7e)) (q (w 0xc5a06ac3ab15cd 0x18a0c1c0f50442 0x7263d581a18cce 0x225442e859d1159) (w 0xcdc4db887d13ba 0x72458b8361100a 0x48437c41cb9162 0x10c4c5892f04ea))))) (q (q (q (q (w 0x17c3c08ac11286 0xcdc2e284b700aa 0x25d44de889480ab 0x15245378919032e) (w 0x25c2203c37f10ee 0x326c2cec0f3119e 0xdfc16c82d7080e 0x72458b833706fa)) (q (w 0x2012203c8770396 0x21dc0e584070eae 0x201411c8c3c880f 0xbbc02f80551226) (w 0xcdc4a387ca80ab 0x1d5c4b8880501e6 0x8cc53f839910ee 0x101c3f480550b8a))) (q (q (w 0x7240318b170396 0x1c8c3e740559162 0x1560d080548397 0x24c2203c42f0de5) (w 0x17fc177867d1506 0x211c55f46818d4e 0x1ebc2828447182a 0x3022377c6a70d02)) (q (w 0x5b400c800714ba 0x1f241a6872302d2 0x1be63538ac28de7 0x85a382caf30e65) (w 0x141437c4217848a 0x1a2c382868c848b 0x11e4294868c8df3 0xb6c2ce87068a53)))) (q (q (q (w 0xe140a083630146 0xb6e0e280e906fe 0x13ac26086030de5 0xa4422841b0e82) (w 0x269455b89ef12e2 0xa5c16d80ed0d02 0x1922cec7110a92 0x7141bf8ab702ce)) (q (w 0x59e19e806585b6 0xb6e56c8911194d 0xd8c43987e707aa 0x199c47687c48d03) (w 0x1a0437789a50446 0x1a060b3859d0e22 0x1f9c1ea82d70d81 0xb5c076852887ab))) (q (q (w 0x29c0df83d50dde 0x1a042c5837d06fe 0x1c442a4859d02ce 0xc3413d896e82cf) (w 0x19656f806484f7 0x26943e88223173d 0xc3640e87b3048a 0x1c440b38065154e)) (q (w 0x59e49c858880cb 0x27fa1eac8d31349 0x2e1448883850146 0x25c4181802907aa) (w 0x21dc07689a5156e 0xd941b1852980ca 0xb5c23c86f88b3b 0x7140df852901da)))))) (q (q (q (q (q (w 0x16741be837f014e 0x19443b87110a92 0x11e628a8aa880cb 0x1a2294c5dd169d) (w 0x8e150829f0046 0x310a034c98b14a9 0x1a8434a86930a72 0x16641eb83c2853f)) (q (w 0x211c00643d78b3e 0x167e0cc8b088b3b 0x235a340c1a71975 0x31344a846ef8312) (w 0x1f2c281889e8de7 0x1a6c31d86928df3 0x1c1623684808c77 0x1cce2ee82cf0c5d))) (q (q (w 0x20123c0c3551009 0x1bcc44a47d996c2 0x20365ee89fe8de7 0xe1418082bb0b3e) (w 0x227c0e988118626 0x21dc07680650de6 0x16041d346f38632 0x28c445685990ec2)) (q (w 0x13ac26189750212 0xb1415d838503a6 0x1d0438a83770592 0xa41ea8a170e1e) (w 0xc144d289710e96 0x27bc33083010606 0x1a0418c80650626 0x5f437980ed08d6)))) (q (q (q (w 0xaec40645818fb2 0x19418988f10602 0x11ac34081c510ee 0x16043e586f301da) (w 0x1bba2c0c7d90632 0x211c43882e308ba 0x5a41a58283012e 0x2d843fe46ef869a)) (q (w 0x2042379c58112a6 0x195a406c0ed00ca 0xcac198826504be 0x254c433880c84cb) (w 0x1bce37983190b02 0x1bcc5b08afd1019 0x1a4c33c88d68de7 0x18bc12c825f012e))) (q (q (w 0x28c419583311522 0xd2c145834d02d2 0x21945b0880c84b3 0x2efc44e46f38de6) (w 0x47409e83d71136 0x1af436186e70e3e 0x269401482c9058a 0xc0c18289bb1342)) (q (w 0x198433182ff0602 0x6fc07688670626 0x19437981d3039e 0x25545a743d78b02) (w 0x177406b8c570662 0x2e74349834b069a 0xc4c3fd8301102a 0xf5c34e895316c2))))) (q (q (q (q (w 0xf5e2c080ed0266 0x1a64349869d0a85 0x1b7c42382590a52 0x9661a583310496) (w 0x1bce1f8855d07e5 0x203421e843f16d9 0x2a9c648481196c2 0x1ffc2d785730b32)) (q (w 0xa7c30880990cce 0x11ac34080650d26 0x2efc400876f0fea 0x21f63fe85811006) (w 0x233e2ff85290695 0x3152469ca3d053d 0x233c13288d3084e 0x97c61c86930c3e))) (q (q (w 0xd32467c32b0662 0x1a5454888cf09ae 0x2af44f4877a919f 0x97c51e85fd157e) (w 0xcac1988c39053e 0x2a9c40b425f9522 0x1a4c30f825f0ef7 0x14542498109119e)) (q (w 0x1dea12fc46b0d2a 0x424467825f0a62 0x11ac34a85150926 0x1bcc178885a84bf) (w 0x2433383bd114a 0x17641a9844702f2 0x92c31784030bba 0xf3445582630472)))) (q (q (q (w 0x28c419583311872 0x14e45ce848908ee 0x1dee40883d68de7 0x21f2408c69b1585) (w 0xc4c17f87fd0d3a 0x74c07683d70b02 0x17741a5487d8ef6 0x18be34988cf0c5e)) (q (w 0x1a7434d825915a1 0x205a12cc1d30c5e 0xcc41278259061a 0xad426189750212) (w 0x1c3c3a0837709d6 0x27bc4b8874b07aa 0x21f418c83130602 0x1a043bd81c503a6))) (q (q (w 0x3b41eb848908d6 0x203212cc0650b02 0x2a5c33e430d83a6 0x96403280ed116a) (w 0x96443d830c86ef 0x22d45b0872700ca 0x2692186c06504b2 0x17fc1eac7eb0446)) (q (w 0x22d433388a91166 0xdda12cc06504b2 0x236c12cc259061a 0xdde3508950861b) (w 0x1fea1ebc1a50a55 0x3b45e144eb96c2 0x2af42f688a48b03 0x17b444e45f18be2))))))) (q (q (q (q (q (q (w 0x2334401462f98aa 0x200c61388928d03 0x1dee613888c8e1f 0x267a406c8cd0ff9) (w 0xfa4144487d8b92 0x118c4c648d38946 0x201434e87fc91af 0x1dee3bd87fc91db)) (q (w 0x23c640286670ffd 0x25a489caa7103d 0x2b0c3f0492d9182 0x27bc26d89a50446) (w 0x199c44c869b01da 0xdde1868377113e 0x22741bb89531161 0xdf21bbc377061a))) (q (q (w 0x9643bd42b98572 0xddc275477b861a 0x166411c8a1c89d7 0x27042d785730fe6) (w 0x2efc14f86111002 0x4cc19d80ed0d26 0x1dbc40288f106f2 0x9642758c2711da)) (q (w 0x1c3c1bb830d0ef6 0x233a12cc37704b2 0x89c40a838715aa 0x3b455b89a5154e) (w 0x96414f80990d42 0x223c186888d0efe 0x224c1bb88950cce 0x2904132437786ee)))) (q (q (q (w 0x2e7434a897b0a2a 0x19b4350837708d6 0x1e2414f846508ee 0xc3412f426584b2) (w 0x99412c86a106ee 0x2264333889e84cb 0x962132c30d04ca 0x1a6c1bb830d04be)) (q (w 0x11dc132857d0cda 0x996553881c84bf 0x1a742358a410de5 0x1a5434982650a2a) (w 0xddc12f88b10d3a 0xc3412f889d04b2 0x96403288b484b3 0x17245dd83d484bf))) (q (q (w 0x22a42c0885f08be 0x97c18688a10cce 0x964459806504b2 0x8c401d406580ca) (w 0x17b43f3404f809e 0x1a6212cc603157e 0x25a12fc34b059e 0x2bc0c742658dbe)) (q (w 0x13cc207430d8322 0x11f40b343778a06 0x15fa1c3c4e309ba 0x14fc0b543d5828a) (w 0x13ae1138bb282d7 0xa9a281c4a51679 0x93c5b842a78446 0x42428a84968a7f))))) (q (q (q (q (w 0x180e07388cc8aff 0xec305828b0551 0x13dc5fb460b80ee 0x64c15180968cdb) (w 0x1c1d98509009e 0xece118807718fe 0xdf2284c0651111 0xd7c46146f385ae)) (q (w 0xe141bf80a306ba 0x73c653470f827e 0x1104157861a8ef7 0x6660cc8c32855f) (w 0x233e1e085b30b35 0x18b2476c1a51079 0xe1c53b462d849a 0x16d44e180e501ea))) (q (q (w 0x16fc4c74931873a 0x175e2e285d6928b 0x23624a3c2471391 0x36246cc53109e2) (w 0x45c56440d981fa 0x1c2a4a5c4930922 0x11ac4ba8491022a 0xd04161868a822b)) (q (w 0x19a43d542c386da 0x1c2e2da8b8286db 0x125a0e4c36d0391 0x118c32a436d8a3a) (w 0xd2c3998692929b 0x254603588388e67 0x24b434a81b30699 0x255607688ca92a7)))) (q (q (q (w 0x24ce10c82231265 0x2c8a4c7c0e717fd 0x1bec12149bb8ce6 0x27fe0128b8493cf) (w 0x28563d785f30fa1 0xea61d783a918a1 0x1a2c06082050e05 0xdac4b38c2312de)) (q (w 0x9fa381c2c3004a 0x1a2c2ea82070186 0xb0c012896f0686 0xc840d1811a84ff) (w 0x48c24f411b864a 0xcc21783bc8247 0x10be2e38b76877b 0x12644cc853b0001))) (q (q (w 0x17c2e0827292df 0x15a606e856884e7 0x26662de861d0c9d 0x22b23abc3610ead) (w 0x10ac0a04a1d8cd2 0xd941b18303062e 0x39c4e98313070a 0x17e4006442b838a)) (q (w 0xccc4d545eb8bd6 0x28f603b8ac69463 0x29061aa8b570139 0xcdc0908cc91345) (w 0x91c4bb89a294ab 0x14c2914977866e 0xcdc4bb8763052a 0x296e4bb8762852b)))))) (q (q (q (q (q (w 0x22aa4f5c4e513d5 0x185252ec89b0d5a 0x1b5435a852d06e2 0x104c1d387150e6a) (w 0xf6c052810f0042 0x2b8c4fc855313d6 0x3a40a0813b121e 0x6ec09d402189ca)) (q (w 0x66c45d41bb821e 0x66e087813b0b3e 0x150a30ac1a70925 0x19cc48041b38366) (w 0x107e20f85568d6b 0x20440a7850d189d 0x1d8c4568077134e 0xfac3f287231536))) (q (q (w 0x274520835d1036 0xc4c07289f70432 0x132403287c70f4e 0x333c5ab82ff10de) (w 0x1d5a38ac8af115a 0x306238ac71510de 0xe140d180a3003e 0x74c09d814106fe)) (q (w 0x68e1898303062e 0x19f411188470be1 0x22b426d87e50d36 0x22143b184810e46) (w 0x36c08080f901fe 0x40c07d8a5a8903 0x13244ed888505aa 0x68c3d384810f8e)))) (q (q (q (w 0xc5c331881b0432 0x21bc06d831311ba 0x2212240c7151002 0x1f1c2648735943a) (w 0x1f9411188a28ec7 0x1a6c2858ac30cce 0x295414a4901915a 0x199c45188eb0fca)) (q (w 0x1c5440082d5115a 0x86418087630902 0x228a14ac81b11a2 0x13ac240c8ad0cce) (w 0x22124f5c8d110c6 0x70c60289eb1202 0x206c4688295070a 0x6ca14ac76310de))) (q (q (w 0xd3434a8847136e 0x1d8c14a88ad0d36 0x6ce38a88010a92 0x6cc3d380650e69) (w 0x287403541b3915e 0xde42a481b30cfe 0xa5618083468367 0xe2a1a3c05317bd)) (q (w 0xccc17c88ad0d52 0x235a38ac1b31066 0x2342e48655177a 0xbe41c5476388c6) (w 0x20cc35488ac9037 0xce41c5486f8366 0x1f924f5c7a71203 0x2214475850b1566))))) (q (q (q (q (w 0xc4c07380ed0f8e 0x27ac24081b31066 0xbfc0d9883305f2 0x22b438a880110de) (w 0x120634f86928367 0x9da38ac4eb0e49 0xc5a437c05f0672 0x25c607a89710052)) (q (w 0x52e63c814b1419 0x22aa4f5c0591345 0x19cc13f41b38366 0x1c0e339870284ff) (w 0xe4250ec69f0d29 0x2d844008a4711c6 0x20cc0d9889b0f0a 0x22ac17c87a700ca))) (q (q (w 0x238e3d380651066 0x19441981b314b9 0x238e44288e30f4e 0x238a13fc35b04fd) (w 0x1b72471c8ad0cd2 0x12143828abb044e 0xccc40046dd93e2 0x19441988e316c2)) (q (w 0x10a2382c7350f4e 0x228c42c87358446 0x6cc44d85f7121a 0x226c22385e10e0a) (w 0x27d466e44478366 0x199c22b88a310b2 0x7d446c8c4f0a02 0x1c143c2829f1676)))) (q (q (q (w 0x1a7422387c701e6 0x200214fc1b31136 0x111c3e3829f14a2 0x4cc02a88af0d3a) (w 0x6cc44d88850e0a 0x19f214fc6691156 0x17fc3e384479532 0x22bc34e88ab048a)) (q (w 0x4cc0d9889b00aa 0x221414f87e50e0a 0x28ba122c8ad0cd2 0x22ac356870503ee) (w 0x6cc44d82451066 0x91603281a08367 0x19402a429f8ed6 0x115e548876e80ab))) (q (q (w 0x154a34ec6690f11 0x10c01f89d714e6 0x1d1440887868e0b 0x1e1646684568edf) (w 0x1c00782230edd 0x24743bb476f8022 0x1dbc0b389310b5a 0x10c01e87790f06)) (q (w 0x1c3b580f501ca 0x11f43338011001e 0x1e240f480010f0a 0x139427184dd0eba) (w 0x1a743b587d509b6 0x59e008800f000e 0x27f42cb8b75076d 0x16e452581b30eda)))))))) (q (q (q (q (q (q (q (w 0xf4c3c187870b8a 0xfbc3bb839d07b2 0x274428b83990826 0x1dfc3b3800108d6) (w 0x112c3ae849b03d2 0x155c07a80f30a2a 0x59c55d87050aa6 0xf43bc803f0372)) (q (w 0x1dac17f87d50086 0x4400780070d3a 0x36c3c2416788ae 0xfc0b3815707b3) (w 0x44c4e54157807a 0x13ac46541679552 0x1b0422b866b0f06 0x198c2398325058a))) (q (q (w 0x2842a684931176 0x59c09e813b1212 0x2243bc81130336 0x28622b8091011e) (w 0x3b409ec69d1211 0x284048808f0112 0x3c3ea8c470efe 0x440ab8139000e)) (q (w 0x59e07689d68143 0x440ab81390142 0x55e0758b508143 0x24404780a10279) (w 0x311c3bf40a18112 0x74432540a18142 0x1a5431f86988337 0x145e17c8786858b)))) (q (q (q (w 0xf42e482f904e1 0x9b22dcc7870082 0x8642dc45178a2e 0x3b446580650ee6) (w 0x1a743b584bf08ae 0x4e40508007001e 0x5bc20740a18022 0x16e60c9818f00f6)) (q (w 0x145a31fc33902a9 0x55406d88cb0432 0x7a4020803d007e 0x28419c80a108ae) (w 0x1c00780110eba 0x192e1d684568a2f 0x103c138863b14a5 0x26a4177869b09f2))) (q (q (w 0x1e1c020803d1022 0x286050864b0002 0x2d5c04e835d07d5 0x1db418988630622) (w 0x1dac3bc82ff0142 0x3c3ea87670d3a 0x1d7422b8011000e 0x145c0088007001e)) (q (w 0x1dac3ea84c90f12 0x4400780070d3a 0xf401f894e8143 0x2d8431f8768881f) (w 0x115c01e803f0a2f 0x3c003869d0ed6 0xf6405081f10022 0x65e0cb837e87b3))))) (q (q (q (q (w 0x234446e809d107a 0x202c22b877906aa 0x18ee0088007001e 0x1dcc1ec8a510eb9) (w 0x3c34e876b0c76 0xf6622b8011000e 0x24243b484b31235 0xf401f80f301ce)) (q (w 0x36c048808f0112 0x7c453d87868c77 0x3c3b9863b0eba 0x28417f8313000e) (w 0xd2a31fc4570022 0x18fc03f84030526 0x24404484ff0326 0x18ec3ae81f101b6))) (q (q (w 0x28422b82ff0626 0x1dcc003800f0022 0x145c3b5407f87b2 0x18ec3ae81f100fe) (w 0xfc007831301b6 0x28401e8011000e 0x1fe3b9845705fe 0x103e2598101081d)) (q (w 0x4f228bc2eb071d 0x224048808f14a2 0x1c007875d08ae 0x244438740898022) (w 0x15a411184eb06ba 0x4e43c18c270226 0x1de4008840f0cd6 0xc44044807f0142)))) (q (q (q (w 0x1a52047c45705fe 0x1ddc3b08515189a 0x23c3b58b6112c6 0x1c007831301b6) (w 0x115c17f80a10022 0x317c0d9808902fa 0x1da2047c0430082 0x1dac24d8b61095a)) (q (w 0x23c3bf85030a6a 0x44003803f001e 0x1e22b80a10086 0x1de400387570f15) (w 0x2d9a003c07f08ae 0x6e40f583850676 0xde418c8041007a 0x22417f83110432))) (q (q (w 0x3e22b807f0142 0x23ac3c186670f11 0x36c00785b90eda 0x22400383770626) (w 0x115c05082ff07b2 0x3b411188ca800f 0x4645f81b2801f 0x18c201ec5910511)) (q (w 0x16441e6403f8b22 0x10e31181b28083 0x6ca03fc591116d 0x16a40d940898b46) (w 0x2462d281b2811f 0x6ca050c5a70365 0x164412a41398b56 0x9562c88774827b)))))) (q (q (q (q (q (w 0x6ca144c5bd0365 0x16ec0d9433b8b82 0xf362df81b286ef 0x6ca127c24f0365) (w 0x18a40d943d98c3a 0x115e31281b2881f 0x6ca1e4c3c90365 0x9240d9425184a2)) (q (w 0x126e2d081b28493 0x6ca126c24d0365 0x24ec0d9425384a6 0x168650781b28a07) (w 0x6ca2d1c8ef0365 0x29c40d945a5943e 0x16a659281b28b4f 0x6ca2d5cbbf0365))) (q (q (w 0x2eb40d945b9927a 0x16f658981b28b77 0xb2a2dfc9fb0365 0x1dc40d942cb8b22) (w 0x18764c281b28b83 0x6ca311ca210365 0xf3c0d9462592b6 0x18a64be81b2879f)) (q (w 0x6ca318cc6b0365 0x29640d9463b918a 0x192e47b81b28c7f 0x6ca34ec8b90365) (w 0x2ff40d947059916 0x1d5e4ee81b28e1f 0x6ca3b4cbf50365 0x2f640d9476d9336)))) (q (q (q (w 0x1c6638c81b28edf 0x234a29fc53f0365 0x164456947718b22 0x1dd64a281b28ee7) (w 0x1cca139c2730365 0x18b40d947338b22 0x1dde5e081b28c5b 0x1d8a0d9c9990365)) (q (w 0x118c5ca45918b22 0x19a43db47638b92 0xa7a3bcc0650ed6 0x39c5ac429f8cd2) (w 0x148457585528eff 0x5860b087ee8f07 0x1bca0e5c1cb0fd9 0xc4c57b89ff06ae))) (q (q (w 0x1dec18083110436 0x1dee00389208de7 0x5ea04bc007012d 0x1c370417b800e) (w 0x1e16003895e8dc3 0xffa171c00705c5 0x1c20543ff800e 0x1e1e003892e8817)) (q (w 0xe52204c0070811 0x1c1704395800e 0x1e26003883a85c3 0x264a3c5c0071315) (w 0x1c50247a7800e 0x1f560038ba88f8f 0x311205bc007016d 0x1c31847e5800e))))) (q (q (q (q (w 0x20060038c728c63 0x261a405c00718f1 0x1c4644833800e 0x20f600388909077) (w 0x24b2034c00700d1 0x1c3774859800e 0xe600380388ddf 0xea2442c00718dd)) (q (w 0x1c4a943a9800e 0x226e0038c7a9123 0x52a132c00704c9 0xa3410b4007800e) (w 0xe2c0f082e08297 0x11c5004217871a 0x120c07a8938851b 0x22ae08989669147))) (q (q (w 0xba04ec1970139 0x291c4d188850116 0x25a017c33714aa 0x22b64e68197824a) (w 0x1c9a457c24f178d 0x22de440889f0e22 0x22e61a681690ef5 0xcbc3bd48bf8712)) (q (w 0x2be441748c58672 0x2aca45bc89f116e 0xce440d48c989b6 0x22dc3d1889d11a7) (w 0x160c536885491b3 0x27e413c8575073a 0x136c15586dd090a 0x88c3f08ab30bfe)))) (q (q (q (w 0x232c10c86671132 0xe3a2c1c2f910ce 0x160a097c12f035a 0x11456a41ad81da) (w 0xcb61278011065a 0xbe40d68a950ff9 0x220445b889f113a 0x23a44f841ad91b2)) (q (w 0x1b762fb889c8b07 0x2564f480950fc1 0x17d4304884718a9 0xc344484855913e) (w 0xc3662a860d02de 0x19ec186840d0c5d 0xc342fe889c861b 0x226404a881710aa))) (q (q (w 0x228444f88b70dba 0x36c0d6882f0e22 0x25644080f30f86 0x143462a8a871139) (w 0x1f0c04a867d09f2 0x228444f88b701e6 0x22040d6882f0e22 0xbfc4db87fc812b)) (q (w 0x20bc03287a30626 0x136c4eb888d1102 0x16aa186c8810cfa 0x22641118b830b5e) (w 0x22842ff85f70fc2 0x18362f088810e22 0x291c3498773049d 0x183440683370652))))))) (q (q (q (q (q (q (w 0x1e8c4508095061a 0x6b441780650e22 0x25644f8881116e 0x6b61ac81bd06fd) (w 0x184410282090b31 0x82658085b8837b 0x25644f86690129 0x259c121810b15f5)) (q (w 0x202c0ae430d9846 0x17b41ec864e8c1b 0x18be1e686a905f2 0x2da2efc3d90bbd) (w 0xe2c1a6838d05ca 0x129c281467b8666 0x1b761e680a08a07 0x48a388c0430d21))) (q (q (w 0xce450947738792 0x1f0e5d780968f47 0x1d5a3f0c2c90c35 0x17c1e547fd8666) (w 0x14fe19b853f0c62 0x9da318c73d0695 0x7cc43c473d80b2 0x20362e48baa83e7)) (q (w 0x27dc189809d0645 0xcdc66d409d85fe 0x20be5d7889a902f 0x18fe46b88490c7d) (w 0x202c12589ad1419 0xbb416f809690ab 0x6641bf82dc85db 0x4fc57680850106)))) (q (q (q (w 0x179e38a85e685bb 0x1c5600081c90f59 0x68c0758bd51709 0x74c1c282d915fa) (w 0xe0c334806a90cf 0x207a1c1c71500ca 0x2540e98869149a 0xe0c38a88b50fd2)) (q (w 0x21e41d98b1890f3 0x1de403b81050cda 0x22243f4872301b2 0x22d4434881f00ca) (w 0x254000871503a6 0x219c16d40018706 0x236c1c282bb01b3 0xe0c45a80011932))) (q (q (w 0x25438a81d315fa 0xb6e21587ca8003 0xaec64c8afd01b1 0x3660e9838511b6) (w 0x2bf4035866905b5 0x404a871503a6 0x1f3407381a280d7 0x74c57e800100d6)) (q (w 0x2f2a000c0950e2a 0x13441ba406b8b3e 0x2bb428e85cf1736 0x1974181801f00d6) (w 0xc4c0a08317119a 0x1dfc2f980e7038e 0x19a44a8401f8ad2 0x1c62000c001106e))))) (q (q (q (q (w 0x11042cb406b86d6 0xd842c542db887a 0xe0e17c87a286eb 0xb6a1d9c66710ed) (w 0xb6e1d9886b0b5e 0xb6c2b9866710d5 0x19a443b42db90ee 0x21ac2da8aa08883)) (q (w 0xece21e843b0766 0xece1d9844110c1 0x21dc57e86a914ad 0xb6c2d588728877) (w 0x23a2c5c87b0883 0x1aac51d47158792 0x7c430187ba8e33 0xbe40ec89068f77))) (q (q (w 0x1fd43dd887308be 0xb6c1d9884f0676 0x76638c879b0d56 0x2182355c2db0ff9) (w 0x12ac25888651552 0x1e6c35587f503b2 0xecc427843f0e32 0x124438a886483b3)) (q (w 0x2ba43fa865b049e 0x162c0ec882706ea 0x213c19d843f087a 0x20ecc2db0766) (w 0x10ec43942db8882 0x10ee35488d286eb 0xdd60ec83750129 0xb6c1ba82f910e5)))) (q (q (q (w 0x1a9c00041d983b2 0xf644ce40018d36 0xdd6258809485b7 0x2520f8c1f10129) (w 0x1a9c04a443d8d4a 0x110627e8094887f 0x252258c4b30129 0x156404a44b38d5a)) (q (w 0x1416282809489fb 0x2520f7c1ef0129 0x13fc04a41eb83d6 0x1566350809489ff) (w 0x252280c5010129 0x116c04a44fb89f6 0x14d629a809488b7 0x252298c5310129))) (q (q (w 0x14e404a45338a66 0x14de29b80948a73 0x2522adc55b0129 0x118404a445f88be) (w 0x158e2b1809488c3 0x252232c4650129 0x158404a45658aca 0x15762ae80948ac3)) (q (w 0x25225bc4b70129 0x12b404a44ab8956 0x12962528094895b 0x2522afc55f0129) (w 0x13bc04a41f783ee 0x13c6278809489df 0x252279c4f30129 0x79404a452f8a5e)))))) (q (q (q (q (q (w 0x78e0f1809483cb 0x2520efc1df0129 0x7d404a41f983f2 0x15c62b8809483eb) (w 0x2522b3c5670129 0x15b404a456b8ad6 0x2562b780948adb 0x15122a1c5490a85)) (q (w 0x152423345458a92 0x15be2a486b088cf 0x1442287c5490a1d 0x152410045118a92) (w 0x7f62a481fc8403 0x12fa25dc5490975 0x152425c44bf8a92 0x15262a486ae8973))) (q (q (w 0x3102000c6a90001 0x1714525458b8882 0x1a96199838c8d43 0x7ca353c4af0ee5) (w 0x17241c141f38672 0x1a604580688707 0x24c2355c33910a9 0x19cc16143b38766)) (q (w 0x860e380208587 0x1ab625b81f70ae1 0x1e14357c4570ca9 0x6bc0fc86b1812e) (w 0x3238cc5670ae2 0xfce1fa83f3084a 0x912124c2490e29 0x117c32b424588ee)))) (q (q (q (w 0x1c56280867c884b 0x159a3b9c5351651 0x21da3cdc56b0172 0xea41f641d983b2) (w 0xdd429783c90b7a 0x12b424c47bb88be 0x1943e947f58a6a 0x11841f748278f1e)) (q (w 0x198418e88ce87df 0x5c006829e863b 0x1c5214fcab9002a 0x93c325446195f2) (w 0x1c5622d85708c97 0x1b02427c1d91341 0x76439246c183b2 0x1b560ec86d48e4b))) (q (q (w 0x1b5a043c1d9010d 0x76436246d783b2 0x1cae0ec872a8d8b 0x1afa39dc1d90e75) (w 0x7641fd46bf83b2 0x21560ec88fe87f7 0x2b62430c1d91619 0x76459f486583b2)) (q (w 0x21ae0ec8b4290cf 0x2e12439c1d916dd 0x764565487783b2 0x21ee0ec8bea90f3) (w 0x301236cc1d90db1 0x7643ed488183b2 0x75e0ec81d68fb7 0x2da2446c1d913c5))))) (q (q (q (q (w 0x7641db489983b2 0x226e0ec88c2876f 0x5421f5c1d907d5 0x76448c415183b2) (w 0x227e0ec8910913b 0x2dea394c1d90e51 0x76411f48a183b2 0x22de0ec8acc847f)) (q (w 0xe1a461c1d9118d 0x76456b438783b2 0x68e0ec81a2918f 0x82379c1d90de5) (w 0x764215402183b2 0x228e0ec88a28857 0x179a04ec1d90139 0x76400f45e783b2))) (q (q (w 0x7662fa8948803f 0xf245d282890f75 0x7e40f286b08beb 0x1eee22f86b18966) (w 0x234e2788501053d 0x9c246cc75b0c31 0x1cf44d1405d80ba 0x14d434a473d866e)) (q (w 0x10962e4842491b7 0x238e30085ef0fe1 0xfd2477c5650721 0xa1413248f788be) (w 0x193a47fcc150a22 0x17f45a249078b92 0x243633e88889213 0x2224333842b00c5)))) (q (q (q (w 0x1bcc42388129223 0x24243ee89110f7e 0x199c031890d0bfe 0x2044444490d9112) (w 0x244427888889223 0x4fc53382dc9223 0xd54051892519a2 0x2bdc1bf889b0e0e)) (q (w 0x3ac10f8bcd09d6 0xc4c188838501ba 0x16bc2b9891103a6 0xb763ee8301110e) (w 0x220a488c5310d29 0x222c2dc82dd17f6 0x13e448642dd910e 0xb742f987bf1112))) (q (q (w 0x7e404b42dd910e 0x12ac2b3491983ca 0x2476177898c9237 0x2d52490c5390d29) (w 0x17244b4435986b2 0x164617d8590925b 0x14de0f285370129 0x24be27885010fe1)) (q (w 0x25a498c5310e21 0x19d433241ef83de 0x1d0c27586bf018e 0x106c26084ed0e82) (w 0x178430485850fe2 0x222418082a50cfa 0xa9611187dd09b6 0xa541a182c10dad))))))))) (q (q (q (q (q (q (q (q (w 0x199406386b90d6e 0x1fe20cac301032a 0x3dc01780c11802 0x1efc06d88130f3e) (w 0x1adc0de86928183 0x1cf20dec3570dae 0x86c2e287dd05de 0x54436b88830d6e)) (q (w 0x2644d141518432 0xd541ab87f902a2 0x2d6c4688025035a 0xcfa14ac8dd01c2) (w 0x2743fc8151056e 0x2d6c46880250602 0x29c0bf88dd01c2 0x237414a837d06fe))) (q (q (w 0x5464438813035a 0x2720d6c12502a9 0x1cf43fc829586aa 0x222a304c8d10432) (w 0xa942ab473d8fb6 0x195c212844b03a6 0xc0418982dd11c6 0x27a43ee82ef11a2)) (q (w 0x1e7a16ec5c91026 0xbbc2e482dd0c12 0x204c44189e90fba 0x74c0de837e85bb) (w 0xa94408858b17e6 0x37401285731112 0x2344180831315ee 0x220c2d789e90fba)))) (q (q (q (w 0x9fc44541bd97f6 0xb7442880c1037a 0x27a4012821f0fba 0x16bc2b9831311a2) (w 0x204c1808bfb1106 0x2d7a060c151110e 0x1e2c32941518b66 0x162c2f981a0837b)) (q (w 0x6862d5888b121a 0x222213fc7750ff1 0xa5413f41a18342 0x1a720d0c1a10e7a) (w 0x1aea13fc6290242 0xadc103889f004a 0xdfc46888dd0ad2 0x81e180834106fa))) (q (q (w 0x204c06081a1110d 0x6861ae837c8183 0xc5a152c6671169 0x230a013c029004e) (w 0x11bc078847b043a 0xa623f848508da 0x3c61e6824f0b75 0x1b0c27084e90e55)) (q (w 0x15dc01280e308fe 0x2b742c68b2d0cbe 0x38e2da839d0b0a 0xb762e4845f07ed) (w 0x6941638979055d 0x28ac178859712e6 0xf042b9839d0ec2 0x138625988ee88df))))) (q (q (q (q (w 0x542274ca470fa9 0x25543d646098c22 0x42b74629900e 0x164452380968adf) (w 0x217c36f80f1066e 0x54c4598821100e 0x1eb411189e91556 0x30243a6415380ca)) (q (w 0x1fac177872306a2 0x100c60a84db02a6 0x193a0a9c5ed081a 0x86417782ab0bba) (w 0x20844f488d10fd6 0x31821a8c5ed02a6 0x1fac10c8ac31352 0x32ba2c8c9e911a2))) (q (q (w 0x1644454469d89f2 0x164642388210cce 0x1a742c8830f086d 0x12dc2b844378002) (w 0x10da2c8c45f03d6 0x17b448e473d982a 0x2a144d9474d886e 0x2e0432787ad0bba)) (q (w 0x5ec41083010b92 0x142c445874d08c6 0x10dc2f682f30e7a 0x2e04314474d90be) (w 0x1fac11187c705f2 0x222c33388a90e9a 0xd4445446298cd2 0x1cf428586671116)))) (q (q (q (w 0x20e442f84370b92 0x10a444543518c52 0x22a43f582230cd2 0xd442f085f70bfe) (w 0x54c0ca8820886f 0x2fcc32d865f08da 0x1214113821f08fe 0x199c454839d0766)) (q (w 0x222c26d869d0a0a 0xd440be86690cfa 0x29a44df4153886e 0xecc11189151702) (w 0x136c28286671152 0x20e4334888b0cfa 0x41a8843702a6 0x65622d83b882a7))) (q (q (w 0xe2a1a8c4b31209 0x10de19982f90966 0x794314c77b0715 0x1a761998af90d4a) (w 0x236239ec3610139 0x19bc24883c50e36 0x14742e7868f0cb6 0x1c6e054854e878b)) (q (w 0x26e04d809f0aa9 0x2e6c1f1841b0e11 0xefc05085ad078a 0x113c2a782390c22) (w 0xb1c32d84910b2a 0x22ec08b896d0642 0x173c338868f0cde 0xc121409f8a3a)))))) (q (q (q (q (q (w 0x1bec20d83e30092 0x21c4a588990d8e 0x16b42a7809f0daa 0xefc2ca80a1089e) (w 0xc842488239058e 0x196c338866f0c22 0x173c347896d022e 0xe581851d1176)) (q (w 0x27e02f84b502bd 0xf163cc8b810f71 0x1e7c415843b110d 0x106e00183610cd2) (w 0x1ecc17c86a91701 0x113e3c98809103a 0x164e32c85931669 0x1e922e7c6671061))) (q (q (w 0x1b5621d868f8cce 0x1c2619c81e9117d 0x173c36a87a90f92 0x11a42d78c9d089e) (w 0x325c18d831f0b26 0xdac1b0851d12ea 0x106e20d846b0006 0x147432f85930921)) (q (w 0x198c18d8492889f 0x196c2ca8b348637 0xc6c2498497064a 0xc28e841b0226) (w 0xddc1e688a48837 0x16b430c85cd0b0e 0x1bec32f8243040a 0xdcc0cd80870ebe)))) (q (q (q (w 0x2cd430880a106e2 0x8e420d84930cb6 0xefc001831b064a 0x28628e8113092e) (w 0xc420cdc4ed0aa5 0xdde001851d0636 0x220a234c71b0aa5 0x1aa440d44918cd2)) (q (w 0x1866404881d0b27 0x6e43c788c90aa5 0x1b5417c838f0446 0x1e543d486d58d52) (w 0x87c08a893e8e37 0xce42e785b5044e 0x86c2228750822b 0x24542db8a070442))) (q (q (w 0x9cc43789330472 0x8642d6885b00be 0xf443338c5a84e7 0x1c6c08a843b04e6) (w 0xd8420d83770142 0x24ca139c51d0006 0x9cc2e785b50e42 0x16b420d871b022a)) (q (w 0x2841b083770a3a 0x1b5418841158006 0x221a139c7950f52 0x1f2427283778cd2) (w 0x252a222c43b0e12 0x11a4235847f14ea 0x10ec22283770b6f 0xdc419c86190a3a))))) (q (q (q (q (w 0x106c050831b04e6 0x1474001836106d6 0x298436d85108143 0x2504334867d084e) (w 0x24543e985ff0562 0x9ce41a82190446 0x3d407283870b6d 0x9cc46586691056)) (q (w 0x20d41e6856f0b9e 0xdc433f80a11012 0xd841b5841b022a 0x202a050c51d0006) (w 0xf4c2a740f585ca 0x18442ca8138822b 0x8e432d83bf166a 0x44c5038493092e))) (q (q (w 0x9ce050851d0f56 0x28441b8a5f1161 0xc6e139800306c2 0xce41e6824d04dd) (w 0xe1e458821905d2 0xf04467831f06d9 0x113c19c880d10ba 0x86445882e9070e)) (q (w 0x9cc17f880b0622 0x2840018361106e 0x15241c640038636 0xd3a18dc33914be) (w 0x255c4e8434f82e6 0x18a1b6c39d0852 0x2a221c3c6670cd2 0x12cc60b441b896e)))) (q (q (q (w 0x113e22f8570888b 0x117c25e459586ea 0x269a2dbc56d0ad6 0x29441bb45cf8462) (w 0x1e44ae88848c33 0x53c03b85cf001a 0x1ea454d801901fe 0x1c8c334888700ca)) (q (w 0x20743f386190f92 0x1b022e7c8b1052a 0xf3a32dc2d905ae 0x169c207824f0792) (w 0x1fe2d6807f18b6 0x18b450c816b012d 0xdb411187e704b2 0x216c62d889308de))) (q (q (w 0x1943d484b7095a 0x199c452867d1166 0xdb607987c901b6 0x88c1f38aad0271) (w 0x96451b862b16a6 0x14d429880b1012e 0xdb42b585710a72 0x1f240f58193086a)) (q (w 0x1943d480db01e6 0x229433e85e11166 0x244412c436d8cce 0x199c1b688a5183a) (w 0x29aa1b6c8b30cfa 0xdb61b684db0a0a 0xbe46e80db005d 0x1f9c42383cf903a))))))) (q (q (q (q (q (q (w 0xba1f3c5cf1006 0x293440e402f867a 0x19f42868a37005e 0x173c40183e704b2) (w 0x18742a1402f8fce 0x1ccc36f88470d2a 0x200c1d9881d10b6 0x2294555822313d2)) (q (w 0x13243e4802f0cce 0x1ea412288b306da 0x196c440402f80ca 0x23441ac821b0d76) (w 0x145404c8c5286db 0x1bc434c80970742 0x1fc2ee828f10f2 0x1b0c11183b30b96))) (q (q (w 0x211439888630606 0x23ac459834b0306 0x1f244f4881d0dbe 0x1c9c55588030992) (w 0x199c452802f048a 0x1cc12f809680ff 0x4a40a48543146e 0x1fc5a783310652)) (q (w 0x2074423834b0dbe 0x30744f4880301b6 0x1943d482971556 0x1c9c26487c91166) (w 0x199c452802f048a 0x28dc07f807880e7 0x29340f38019108e 0xf3c54d817b0e46)))) (q (q (q (w 0x1cc3f385cf1006 0x91439384c90f92 0x22c403287a9005e 0x7d40f180968033) (w 0x107420b83dc805f 0x22c400c837680e7 0x19cc1ad82068033 0x1fe2cf884e80f3)) (q (w 0x52644481030f6d 0x224c4438c9d0f91 0x1e003833482f7 0x1e00382f71345) (w 0xcdc46286ab0711 0x7cc0cb815883c7 0xe220acc80b066e 0xcdc003815d04c2))) (q (q (w 0x65e0f1824b1016 0x4943bd880b0711 0x78c1258197066e 0x78e1e08b2a832f) (w 0x1d9212fc6590b31 0xc9a07dc0fb0206 0x96e0cb833704b6 0x98619b8a0d0c19)) (q (w 0xcd2147c25d178d 0x65c125880b04ae 0x9840a1838884af 0xcdc197877b000e) (w 0x291c0ac414384ae 0x1e00383370286 0xcdc12d81470711 0x1e0cb800704d2))))) (q (q (q (q (w 0x280a0a1c05510a1 0x14c202873f0242 0x191c29986948243 0x163c264885f0bd6) (w 0x40c01b88510286 0xdc4d88154806f 0xb9c09289cd0f72 0x8d41a382d50f16)) (q (w 0x101409088170e7e 0x16bc42d882510ae 0x1c19b85ad0b66 0x40e0298be4806f) (w 0x178442e80010dd9 0x8d442b8573155a 0x9d410c873f0472 0x16417d82770422))) (q (q (w 0x48619b803718d2 0x2a344ba4147851e 0x65e42e81598002 0x2e0c2f283a50de1) (w 0x214c08481970446 0xc0c18289bd0656 0x6c01b833711d6 0x4245518974832f)) (q (w 0x19a442e4257936a 0x1664308825710a2 0x26dc42982390ae6 0x1f5c177826d006e) (w 0x65e19b8053032e 0x65c42f838710b9 0x209409088f90266 0x268a090c147000e)))) (q (q (q (w 0x95e4bb819785f6 0x216c0a381210e7e 0x51e16f85228243 0x2c1a090c8170241) (w 0x1aca12dc67306b6 0x98646782f10af6 0x62134c2c719a1 0x184434988950002)) (q (w 0x198419482390b32 0x19a444a428f866e 0xa3c18980f310fe 0xa3e19b89bd006e) (w 0x21a412d817f11b9 0x4cc1c3889482ff 0x96e003882d112e 0x1f6c34682c31139))) (q (q (w 0xb0e180835b0ce6 0x20b216fc5c50031 0xcd612d8007051e 0xed44c0828f0f81) (w 0x96c003882d01f6 0x621bbc3cb0e1e 0x157434a438785f6 0x12e41c388410ac6)) (q (w 0x221412d8007105a 0xcd43e0806d011a 0x321c0af83cb0e1e 0xddc19a87c1110a) (w 0xf2c3878337011a 0xcdc456433580a6 0xcd619a89a286ef 0xcd41c3c8170ec9)))))) (q (q (q (q (q (w 0x1d9219ac3371356 0x171c4a183b119b6 0x268a1d0c05f066e 0x10444983a10ec6) (w 0x9fe19a805f04fe 0xca43b18041049d 0xcd644983371346 0x268c045853f1125)) (q (w 0x300c2a543a184b6 0x4cc1478c1d0622 0x214c12d8007105a 0x8641d2c27f111e) (w 0x6c449878b04ee 0x9de02c808b066e 0x1e2c02c8337123d 0x9dc4d1808b1126))) (q (q (w 0xe844d1827f0fbe 0x251c5f3838684ef 0x268c045805904ee 0x300a02cc337066a) (w 0x1b41bb42778446 0xa3c3b287c10076 0x9dc43f80fb102e 0x92c123826704ba)) (q (w 0x214c12d8007105a 0x3ee11183a480db 0xf342e4806d178d 0x9fc44780591126) (w 0x8ae115825680db 0x321c03b804f06ed 0x27ac3b287c1028e 0x20b419b8817051e)))) (q (q (q (w 0x13e115825b000e 0x97411883fd0ec9 0x1b43ef822b009e 0x16444983cd0b92) (w 0x29942c2404f866e 0x4440680370ae6 0x9fc447833705de 0x224c02780330732)) (q (w 0xe41ca87df13d6 0x4619b8cdb009e 0xe419b883b1125 0x268c045804f102e) (w 0x9fc07d888e8073 0x6c12780110072 0xca40278817072a 0x26dc19b89ab066e))) (q (q (w 0xcfc32e83448023 0x23da027c2b70073 0x2e3a02cc05f096e 0x1b63a58af10e76) (w 0xfbc0ae83bf12c9 0x3ee04b8c6303ea 0x15b209cc3cb0271 0x20320aec53109e2)) (q (w 0x2df452441f585de 0xb2115c4b5075e 0x172402c402d88c6 0x25c016891e80b3) (w 0xb62e4878b107a 0xe4212bc4a5093d 0x75a12dc4b31232 0x53426884690f06))))) (q (q (q (q (w 0x9220a6c5190ce2 0x2ac44d41d78676 0x21dc35c804e8493 0x19dc1bf837d039e) (w 0x37407589d3040e 0x13e57b83010626 0xf040a8892b04d1 0x87c457857305e2)) (q (w 0xc641898311004a 0x9a40a840258022 0xc145e8875705e2 0xc6401286610606) (w 0x9600885b5066e 0x291c045802d0fcd 0x17c2be83371346 0x122402080250fae))) (q (q (w 0x9c4b040258022 0x2ed45c18303060a 0x943ab40278622 0xb7c3e94025866e) (w 0xd1a103c0250fc6 0x336c4d1874505f6 0x2f1c12382070fce 0x9619b80250fc6)) (q (w 0x15a466883031721 0x166c1638240840f 0xaf41be425d8b2e 0x19a43ee42678592) (w 0x1fa4012882704d3 0x99e133861a804b 0xf8a13bc6a3150d 0x109213fc41d082e)))) (q (q (q (w 0x28543c7428f8966 0x94003867b0f8e 0x963f487e70002 0x16c07d88e102bd) (w 0x16e23584b7011a 0xb4a07dc30b0c1d 0x14d41e542b788ae 0x10c1e686970b42)) (q (w 0x10c34c42d38ab2 0xc2e207869885bf 0x14c40ae86350d21 0x14140f5867d04b2) (w 0xcd6032806282bb 0xcfe01282950f9d 0x43c0ce85210351 0x1f444238258821f))) (q (q (w 0x9a426487af067e 0x118c43e8ab0833b 0x19f444884f90a1a 0x1f4426487af033a) (w 0x18c3f5869b067e 0x9a423b80650cce 0x29443d7419d8fce 0x943e7819d02ba)) (q (w 0x1fac34d8379104e 0x11dc032866700c6 0x1dda0cec7e704d2 0x9fc2f341a98b62) (w 0x2ac4024846d0b96 0x13e4286809908fe 0x178433e889109b6 0x1b2464083bf0352)))))))) (q (q (q (q (q (q (q (w 0x5741d9821f0d6e 0x29440a284830f5e 0x6743eb86850b6a 0x18c3f5869b05fe) (w 0x1f3c3f386670fc6 0x11dc19f87d1004a 0xde4134882700ca 0x6761af832282bb)) (q (w 0x1adc4f286fd1195 0x174c2e841a99576 0x9a62ac877284b3 0x1fa20aec15d0fd1) (w 0x1eec2ca427f8cd2 0x241a19fc6a90882 0x7dc0af4345922a 0xdcc0874377896e))) (q (q (w 0x2e043c7410f8382 0x24545288b610f5e 0x943e7827f0fba 0x5743e987e70d52) (w 0x57612687a2804b 0x28e2012c0250fd1 0xe3a07ac90101ea 0x70645c82850f4e)) (q (w 0x3b417f83d50041 0x307a010c1c709ca 0x248c33e427f81da 0x1ae339806a850b) (w 0x1ae21b9c2230b19 0xc4406484cf0442 0xd0c13d868d15c2 0x32633982ff12ce)))) (q (q (q (w 0x204c4238909110d 0x19f4333888313d2 0x14340e087f084f7 0x204a0e0c27b09f2) (w 0x199c44181c113d2 0x70435488868383 0x1e820e0c6691056 0x4e2139c7ad04e6)) (q (w 0x119a09cc2510b52 0x117c0ca40bb8176 0x77e0ef81ee832b 0x178c2da839d0051) (w 0xb2438040298bca 0x946334879e83df 0x162213dc4dd08fd 0xd0e2b985b50446))) (q (q (w 0x13b41c08bf31141 0x1d643a1888d0c36 0xe0639d86bf0e56 0x22f41c281d510e5) (w 0x9640658494870f 0x8741c38cd108e6 0x178c2ea8aad0542 0xe7c1cd839d0702)) (q (w 0x165c1638a1b0686 0x16d417885730782 0x12540d287128197 0x1bec23980870543) (w 0x165c163825d19a2 0x11cc12c40878782 0xedc36b86b70612 0xb1c50d8087117a))))) (q (q (q (q (w 0x66a1c3c3c10b2e 0x1cac5a58743111a 0x81455685e30d7e 0xe7406582d9070e) (w 0x286c1a1839f0736 0x15cc1e08597058e 0x2152065c5b505e2 0xb6430d84ed0e1a)) (q (w 0x1afc1c087590e86 0x69c1bf419b8e76 0x9741e985550703 0x2b21d0c1c316ae) (w 0xb640ea84511736 0xe8429686d70136 0x96204dc6f50e8e 0x9741848829019a))) (q (q (w 0x154c2a7837b07a6 0x1b043a786f70a5a 0x2fcc35b86130d8a 0x70c1c08552815b) (w 0x13b45f98023015a 0x87404d86d10e72 0x184c065839f155a 0xe741cd819b0baa)) (q (w 0x178c2da85730686 0xd0c1cd839d0336 0x70c0ea86d68047 0x15541e9825c8137) (w 0x1552056c1a706be 0x2fcc22880cd8986 0x1d6c432861a8337 0x19941068ac48703)))) (q (q (q (w 0x155426384c507a6 0x15cc28d80ad0aa6 0x83412e40ad8b6a 0x13141e98665158a) (w 0x1a0c1b085530aaa 0x1bdc05682af0d0e 0x66c1fc85730702 0xd0c1bf80ad8b6a)) (q (w 0x2b1426281148337 0xa74107820b0cca 0xd6c11185730502 0x1464338868d06f6) (w 0x26c15788730dfe 0xfe40cd81c303aa 0xd0c1cd839f0046 0x1334263854e8047))) (q (q (w 0x8341848240822b 0x132c262854e8417 0x70c4468bd2841f 0x19bc27685570a9e) (w 0x45639c81150e76 0x83c39d85e3054d 0x16641cf820b0cca 0x8c2cb83d3022a)) (q (w 0xd0c1ce839b0196 0x307212ec5b50ae6 0x83e1078475018e 0x1ada066c0cd0aad) (w 0x83c332820d060a 0xe7408a825d0df6 0x1664065839f0736 0x15cc011859707a6)))))) (q (q (q (q (q (w 0x1b5a065c5b50686 0x26c1c28b5705b2 0x178c556821d0482 0x33427687430d7e) (w 0x32c37a809b0aae 0x8c2cb859907a6 0xe6c1ce85730b6a 0x7bc1be40238686)) (q (w 0x16d401182d70ae6 0x32e1e985968047 0x14b208ac9db0045 0xf4c0cd85550d0e) (w 0xd0c56282f10b32 0x1b143a78023039a 0x16d408a82d905ae 0x33c0c0419b8ae6))) (q (q (w 0xf4c2cb8259018e 0xe1c1b0852d0aaa 0x87414c82410d76 0xe6c42a85e3155a) (w 0x66c10586c50e9e 0x1bdc36b8023039a 0x45416b82d90d82 0x15cc2da8343073e)) (q (w 0x33405680ca819f 0x1cea056c5b50ae6 0x1bd406280c704b2 0xa641208cd10302) (w 0x1d643f040c5843a 0x31455685e30e76 0x15541e98ac50b2e 0x32645ab81a7033e)))) (q (q (q (w 0xe6c2b980ad019e 0x7342da8343073e 0x235408a82d70046 0x179439d40238046) (w 0x129424c40ad8bc6 0x11dc02a846e818b 0x19c41b2868c818f 0x178c056861b0a4a)) (q (w 0x16d42cb8aad116e 0x1cbc16b83c10ae6 0xe6c22a872d0e6e 0x11c438940cb8046) (w 0x1b2436580ad1682 0x2152067c5e30736 0x1c4c24b84710222 0x149405641118782))) (q (q (w 0x29e413382af0eb2 0x178c06780490222 0x16d42cb8aad07c2 0xe6c16b83c10ae6) (w 0x2b648580cb073e 0x1aec024810d0929 0x2d0438940498d96 0xe6c1e0886b0092)) (q (w 0x1aec08b86c08093 0xf04389849708e6 0xc8c1af86c08197 0x198c239848b0d76) (w 0x96418e8494819f 0x165c02480cb019e 0x15cc17880870782 0x20a439740498b6a))))) (q (q (q (q (w 0x32c22a81a7034a 0x21c02483e1116e 0x16d417883c10736 0x87414d85850ae6) (w 0x16d416b80ad044a 0x22da024c0230ae6 0x9f42f2886b0542 0x16d42cb858507ba)) (q (w 0x87401183c10ae6 0x16d42b98597058e 0x16d44b982f10782 0x21e38e890b0782) (w 0x11c1f080a9027d 0x8c433c82b28153 0x5e431880af0f12 0x4b417b87530712))) (q (q (w 0x19ec0d88a310faa 0xccc1a683290496 0x6c4334817a815b 0x19ec354869d015a) (w 0x32e0738c1c815b 0x33e19988331165 0x33c0a985f30f99 0x20cc00387ad1042)) (q (w 0x2fc2067c0ad0666 0xb34048410d8be6 0x92088ca230522 0x2cdc3b0411585e6) (w 0x11a436b412d8782 0x197c389417989a2 0x606017809482f7 0x1ef20cdc51f1975)))) (q (q (q (w 0x1be20cfcb190a0a 0x4f20cfc19f0a02 0x23405a820b8422 0x1954614846711fa) (w 0x2d61198024811b 0x8363d0806510fd 0xe5a107c0650f49 0x84600b800d002a)) (q (w 0xe2a119c45f0d59 0x13cc0cf425d85e6 0xa06561802484fb 0xe20c0c45f0301) (w 0xe61b38929057e 0xb0a14dc5fb0049 0x17f414f417f82fe 0xa242df429d8bda))) (q (q (w 0xa9e2808c748543 0xabe2b986090d25 0x17e4329817b0c11 0x1e1422d82af0f4a) (w 0x14c429c87a118ea 0x9dc2dc85150a6a 0x27143d2417b943a 0x2d6c3cf817b0cce)) (q (w 0x17f43348bf90f1a 0xf040ff87a482f7 0x31d429d87a10cce 0x9dc240861102f6) (w 0x7fa0bdc5b9143a 0x18443d082778782 0xabe2dc869311b6 0xacc3cf82191805))))))) (q (q (q (q (w 0x1e7a038c66900e2 0x1c4334878d11f6 0xf043d087e505ea 0x1a4c28a861103fe) (w 0x8c01285ff0d2a 0xabc2dc817b0f2a 0x13c415340718f56 0x8c111802682f7)) (q (w 0x28d43d042a78b5e 0x11043cf817b04d2 0x9a626d85050f1a 0x1e620dec45b0379) (w 0x10c31e84250e26 0x19a43cf846b037a 0x14e43d08c750bfa 0x10fc28a85350a62))) (q (q (w 0x1a44319867c837b 0x2a1c21f8269037a 0x10fc33e41bd887e 0x14c461a871084d3) (w 0x17fc2f6802518ea 0x1e9413485e10bfa 0x2ca2157c43f0cce 0xabc0bd899f0ab6)) (q (w 0x26fa0dec43f037a 0x136c33387a516b6 0x11043cf85050f1a 0x1e92157c45f0f32) (w 0x10942e28799137e 0x1e5421f82f90cae 0x136c0de87ad0392 0xabc0bd85ed0f3e)))) (q (w 0x14143c6844116b6 0xbe4358838e82f7 0x1eb40e48795079a 0x1784556843f037a) (w 0x9433387a50446 0x1eb40e487951566 0x10fc0bd867d037a 0x55f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17249050865),(1,69825498636343),(2,222653386473476),(3,12953510041),(5,59380406493229),(6,128657491853445),(7,454910295299956761),(8,12282175574),(10,128657491853459),(11,128657491853475),(12,1966145),(14,2415992837),(15,572010483285205017),(16,3579055706600542281753),(17,3800484196077745479725),(18,1409068),(19,468429892221468708),(20,32946955241179434201751581),(21,574470677118448055489593131141),(22,4888625275893794880622947063808136),(23,95668317397088),(27,900820541056557159),(28,32439284391962),(30,13423403111),(31,1144045712696524903),(32,14362927207),(33,140203907735654),(36,255046176679795873351557554192),(38,62870636594534725597626501),(39,292768064599244825),(42,116556756066369),(44,1085478024403689568),(45,4077219940631305419997483616624725),(46,8560194570494498078865),(48,8560190076241860485272),(49,1026937271796375576),(50,5704785945),(52,8892267502762154139788),(53,1044904939383906359),(54,311992929976338367799290478612),(56,77380661380264938911113240),(57,490949539156009030),(60,69823350923289),(63,311979932621640291904712245264),(67,31133566489232894897692717),(68,130857454583910),(70,42540184515161371762399048443273994337),(71,127556637737062),(72,130857454321766),(74,9445732883617782431840),(75,11678236816),(77,1765464384605634593),(78,4362584119),(79,7859218300091178885268),(80,1139480531223371831),(84,3837251568588969656337),(86,139101174456503),(90,15369281580),(91,97318457319579),(93,5192893617573557357046250717380705),(96,1153038065322328129),(98,999917329072046176),(99,31435871794170939535073345),(100,38386973720370392131280924),(101,55528357339161),(102,53332421509152),(103,139101174423678),(104,382836206641291283),(105,7969961822626277163157),(106,8892375604549394178212),(107,117658147291287),(108,572010483352444953),(113,486444290798067741),(120,132506923229286),(122,17181450393),(123,25388696716618210033680388),(125,30239120072723),(129,8560118009301302452357),(134,125356808052761),(135,572010482681241625),(136,8560127014301399793766),(138,132504104607788),(141,84023517550922875531362322),(143,7859155249146639884435),(144,900820541056540744),(145,972895730300821651),(149,999917878961954963),(150,633902372972501825333353947209),(151,77378373718300618474578066),(152,1787953793560887300),(156,8892402617899344486502),(158,819750800901554279),(161,954873080688738369),(162,55531041865733),(163,6789226074075802402952),(164,9297888680411887976532),(165,102816082591907),(166,314466089824223028444051767320),(167,76472638606797828695203973),(168,495452590436966473),(169,1144053409747542142),(171,55528692850693),(172,9408979020794586374166),(174,70125113998057620223762534),(176,100059853537308),(179,50583374045209),(181,1148538865956675741),(188,118479416344720868509450270),(189,9335137990313465610264),(191,69823350923288),(192,633898146086073738915277381728),(193,5704622085),(196,515045020690834944425465094277),(202,8892285521561193054304),(203,132503433519257),(204,34636696854536),(205,436896998114189343),(206,292764215704543254),(207,1053963823470084124),(208,35737819283503),(209,53330676228116),(212,1769965236796186658),(214,55617339931267281554931848),(216,106115422937245),(217,77380144848958513351098470),(219,67102282895142189979115673),(221,247715023881969684),(222,9408979020798948540440),(224,1139497023025184813),(228,83571407069208),(229,819744746271850540),(235,118210990202982),(236,9335119974267702583350),(239,95668317429856),(241,3837386685926860963862),(242,106113677910112),(245,88521223381088),(247,468430992672546863),(248,106113677893728),(249,972883632652976273),(250,8892235968219786281113),(251,106113677860960),(252,106113677795424),(254,5940563246247708852321),(255,60480052568134),(256,7084274890716094791777),(259,243219671262896132),(260,1148557009374462048),(261,574459795531526292528644030567),(262,963886878691082305),(263,1026904284635766849),(264,128657491853511),(267,1153027619828375705),(276,69823350890528),(277,527423212563747031865845940357),(279,1058471818326024355),(281,77380144776882227078439008),(285,27204004159657835187290116),(287,31132127499067310207008772),(290,139096744435777),(292,364818510939258910),(294,11745419366),(295,12282290278),(296,139098422149144),(297,100617059360870),(298,100067035111527),(299,968391031161798752),(300,61030076661810),(301,8892199939422968725600),(302,1153054008711512237),(303,554003234286264358),(304,255041944922787768852172390404),(306,102816015425680),(307,1648386740300103745),(308,1139543212715376736),(313,9371909843334103228440),(315,495452590638293065),(317,436899197338927172),(318,1053963819376443420),(319,486444290798067737),(320,1153060609002799148),(322,77380587570742607315804180),(323,102816619536547),(324,132506789159014),(326,3837359656632313913361),(327,8892393603553935360096),(330,4362559543),(333,132507057823788),(334,9335137999113988604031),(335,9335106463470297022591),(336,1085498366510047334),(337,12550676639),(338,17047527550),(339,3800484196078483677229),(343,9335137983166640029720),(344,9335110950025614958756),(347,8892123373281098383462),(348,35738289037351),(354,140203907596497),(357,633902075796053851399440171111),(361,1148550409553231968),(365,77380587593334282597826662),(366,8892303531561588949088),(367,140203907596390),(368,106114751766686),(369,132503030833310),(374,11879686302),(376,463926292795432998),(382,77380144848956864553558161),(389,140203504943206),(390,314467599763850286836614373380),(391,1153060609002799309),(397,9372081002664160338017),(406,72844569857856028568395796),(407,828762947891486873),(410,1026937271796539457),(413,15638012006),(415,626470506219282827942466207840),(418,77380144857966262360735788),(419,8560320675682781962373),(420,38387896044061079367925786),(423,120409073991839),(424,8892402629997260972128),(428,53330676506655),(436,32439284260889),(438,3578961116714045161476),(439,3579051173862111911956),(441,486445941139210285),(442,119311307448416),(443,60755643707594021924831328),(449,1085478024068251801),(458,108312768168068),(459,109412279795844),(468,1053962173867958469),(470,1351735),(473,454916894383218724),(476,954875284611965060),(477,68916889258320926084333709),(478,125358554259597),(481,179226167279687),(482,77378632022257240939659288),(483,179227241136199),(484,118210990497894),(485,14362935495),(486,16175145062),(491,12913288357932669026327),(492,132507192090726),(500,1049460773398061206),(501,29318849409574664082276370),(505,579426064126848921316006887557),(509,222658218901580),(510,828762947891437715),(511,112710814679172),(514,12282257561),(515,116561655931021),(516,120407396073604),(517,129203489095812),(522,53332622811168),(524,69825498669118),(525,7416419867933875011680),(527,490945691066671136),(528,663550369827195340507324743684),(530,9445818463005349118048),(531,140754468610253),(532,486444290798067748),(533,69823350677529),(534,1067478470241067140),(535,1062975419631042693),(539,132504104656992),(540,26642513949),(541,139104395731097),(542,141304358510688),(543,141304224686176),(544,139103053717600),(545,572010484829167638),(546,132504104468576),(547,1153060608666148893),(548,982961267046057394157905920004),(551,77380144776890473952575584),(553,1513254010118275088),(555,132507191599206),(557,132505178579040),(559,132505178546272),(560,1139540461855711328),(562,132505178087520),(563,941364485729419361),(564,53332622934033),(567,38085000704554443385512009),(572,1004350551364132889),(573,3837377677628765667349),(584,139103522553940),(589,131404995551334),(592,1139532766213791901),(594,119311441764448),(597,119311441666144),(598,119311441272928),(600,119311307055200),(601,141303418986592),(603,119310501748832),(605,977398781111894113),(607,977397680794959969),(612,6510256157),(624,72845787460067835063435360),(628,118209849516176),(629,218259836411922),(631,121510733455456),(632,139103053766752),(633,121510732996704),(634,128657693253660),(637,121510330736736),(638,122610379333728),(639,121510330343520),(640,139103053652064),(641,968391031363125350),(642,139103053258848),(643,1135035763789561884),(644,138552692711449),(647,9298154428528259072097),(648,8154442781860312612961),(649,9298154428528259072029),(651,140750441783456),(660,131403183644839),(661,12913288357932669026334),(662,12913288357382577635358),(663,122610245099616),(664,140202699612256),(665,122610244640864),(666,140202699579488),(667,77379222417164391754752096),(668,140202699120736),(674,1144036915529629793),(675,1144036915731415198),(676,1157564759124344929),(684,141304358903904),(687,122610110439520),(688,121510061940832),(690,119311038685280),(691,9445732885817342951520),(692,204819),(693,9445732885817342558304),(694,9445732885816805687392),(695,1157564759191060577),(696,9445723876418527690848),(703,122605680648262),(704,55531042054169),(705,9445872506193091788820),(709,1139532208202743836),(712,77380144776882224662519904),(713,139104395731128),(714,77380144776888824685133920),(718,1053954475541373061),(719,34636696854548),(721,127556637876326),(722,16174669926),(725,140204713058406),(731,5192893612737263701714228334493792),(732,140754603090022),(733,1085496718383169638),(734,1085496717242605670),(736,140203907358822),(747,9445818459157528182957),(749,15906726075),(751,1085497268340342886),(757,1085497817693896837),(760,139104127500388),(761,3959660569),(762,8892299034559366611040),(769,3691225113),(773,343044507016795806998886626196455240564869),(778,391858251786084374),(780,139104327491613),(781,1648386740300103726),(784,77380144848958513820860591),(785,102815948365926),(786,999917328266346598),(788,140750441873566),(791,1139543212648046694),(797,9445818464107209531494),(799,633902378027351097178099327012),(805,130857253134438),(813,1783461189855322142),(822,8080633273820288024716),(832,16107618324),(839,139098422280216),(848,132506520682669),(850,140750441865376),(851,968384431072108646),(855,77380144830929269756911718),(856,72846340857886445178503264),(857,3689546993468761587716),(858,69825297080375),(859,216056316706820),(860,27202085455049552476389380),(861,218255339962372),(862,220454363217924),(863,220459195646028),(864,217706389553168),(865,224852409729028),(870,3350793),(871,1787984583108108339),(875,215507366297616),(876,66469431937915231688546673384946548754),(878,1085498365368909926),(880,122607426191521),(882,3252503),(887,8892253984267563147397),(888,57181383196717),(889,35738087694361),(897,38385571736290644273176597),(898,132504440201318),(901,59380406493220),(904,1153061708514443366),(905,463922444504809545),(906,77380144776890474221011040),(907,3219781),(908,5192893615759578259755803716927584),(913,12550774947),(914,217710416576588),(916,1765446791144415257),(922,486444290798067757),(926,8523358263),(927,900808995714924616),(942,729668911339962396),(944,463922444504834121),(945,1085478024404041873),(947,864780198695960640),(948,130857454297190),(949,954852191243370580),(950,1085496718383431782),(951,8892154899027104694374),(952,1049460773397643367),(954,140203907276902),(955,140203907399782),(956,729663412841750553),(957,12953460894),(958,819744202422255670),(959,53328260309014),(960,1135007166018084923),(961,572024229395660831),(962,132504104607902),(963,70125667436400930001584260),(965,16174686366),(971,729666712316706840),(973,9445732885817342435424),(974,224852409786389),(987,138549337931908),(990,1053962173263609884),(993,1148550409083928720),(1004,138550679609369),(1016,1053962173800874068),(1018,1148536115768270944),(1019,106114483200153),(1022,12953509990),(1024,65289927187899670227787924),(1029,106114550341785),(1030,8892235968219987607705),(1031,3837283095438648811537),(1032,1148557009375428781),(1035,12282175635),(1037,140753663172792),(1041,65894279507321682803384404),(1047,9445881516149851037840),(1053,8892235968220457369758),(1054,8892235968219853389982),(1055,549497985189953586),(1057,14698373267),(1058,26642636804),(1059,14698373277),(1060,130299040931876),(1061,981896881503576211),(1062,106114483224729),(1068,1153061708513919120),(1072,1765480877145907216),(1073,696339),(1074,1783495275789672464),(1075,26295833830209098598187012),(1076,69823350923296),(1078,1135017064173068359),(1080,132507057733805),(1082,1135036311263821868),(1083,1697253593662961614852),(1084,1837526928593756245),(1085,32040260867454665727688722),(1090,95668317429913),(1096,1153061708514156688),(1101,220701673461628944),(1105,30529029805966681960906773),(1109,572004985391734809),(1111,12282175590),(1120,140754603090095),(1121,3911115109376611991556),(1123,3911115112128210075664),(1125,3691282452),(1126,450580),(1127,463924643527991334),(1128,483364),(1129,9335106465118758625376),(1131,9445818463005349118097),(1134,483348),(1135,8892375579807764914321),(1138,1153054008711422112),(1139,8892235963821135560743),(1140,140754468831325),(1141,6778404909),(1142,52230963519519),(1144,12214632502),(1145,572010485164728352),(1146,100065961246871),(1151,42540427911505163176730027970041872481),(1153,9445818464106941382849),(1156,9335137999113988767828),(1157,56631627382820),(1159,436895897662758932),(1160,140754602909792),(1161,138550948044825),(1162,11878793260),(1163,64382716314359581811826824),(1164,106114550341728),(1165,77379443800615123703898208),(1166,9445818463005819084973),(1167,70126110081705203691749508),(1168,140754602418272),(1170,53332622581777),(1171,66498963701488990584733843),(1172,4161200166),(1174,9445881516149381341359),(1175,9335106465120100548692),(1176,9445881516150118727776),(1177,8560117987306237329445),(1178,8560081979953923776648),(1179,8412580045369423429668),(1184,9445872508951737270445),(1190,77380144857964063338397841),(1194,46732935462937),(1196,1053962173263970376),(1198,12550791341),(1203,69822948237334),(1205,1157564206682996820),(1207,8080646800015084748953),(1208,696325),(1210,51682885672982),(1213,132507057823962),(1215,1085486270942593169),(1217,486445941273698340),(1220,1153027619291398297),(1223,436896996301971481),(1224,8560248627436069265541),(1226,6899798442230055862412),(1227,121502545084448),(1233,12282175632),(1234,5704548377),(1237,12349530275),(1239,9445818463007429755073),(1241,46732599918617),(1243,14429905049),(1244,5704736797),(1245,69826370822199),(1247,454914145604149268),(1248,454911396825079828),(1249,3837377677627759034388),(1250,3726679198787327729684),(1251,454916894383218717),(1252,6789181033131055235208),(1254,6789185531782209126533),(1255,486445941273698372),(1256,50583374045252),(1257,35738288889881),(1258,141304224292990),(1259,50583374045204),(1260,628940037776913478527738871934),(1261,53330676416541),(1263,292766415063498790),(1264,490950639540117548),(1267,1819510327638024226),(1268,6778478637),(1270,391847256133091353),(1271,6174711828),(1272,50583239426068),(1273,571991241227903023),(1275,450596),(1283,3691298838),(1284,6174711837),(1285,140750441873581),(1288,247711724743057416),(1291,213857293451268),(1298,7969961783589587107895),(1299,534852968530387177594783252633),(1300,572010485097168925),(1301,47834460635158),(1302,1153054008711512224),(1303,1153054008711315609),(1305,5704663069),(1310,8117526754271327133829),(1311,8560284664479895593158),(1313,995415928669397190),(1314,8154420250116200046739),(1315,12349530287),(1318,15772115117),(1319,9335137999113988522038),(1320,5704704029),(1322,824245053740449939),(1327,132504104468633),(1328,14832853179),(1329,1044931881714384933),(1344,106115154444448),(1347,140754603090155),(1350,17181958239),(1351,77380661380311125580972207),(1353,140754602926299),(1357,12550643859),(1359,16107651092),(1361,17114710111),(1365,6778445869),(1366,59380540940324),(1367,50583239335955),(1369,1139543211641413805),(1370,574473094970082794893888233608),(1371,5704663065),(1372,1053962173263904832),(1373,6174711827),(1374,1139541013557887076),(1383,1053962173263822902),(1393,53332421550100),(1402,141304223744064),(1403,35738087579673),(1404,141304224292960),(1408,141304359002208),(1413,59380608049197),(1416,12349530135),(1418,1139541012483932224),(1420,138554170360012),(1427,9335137999664684073153),(1433,3984965149814021595204),(1447,128654404575399),(1451,53330676473887),(1453,116558433329173),(1454,572010485164728400),(1456,5704704025),(1462,51682885673030),(1465,1067461420562292834),(1468,1026937276964839561),(1476,14610258206123582955552),(1481,866596112242180292797012377630),(1483,9445818464105330712752),(1488,3579091739247999885385),(1489,51989713908682455394680964),(1496,11216075287318893994000),(1498,57181383196708),(1499,237587),(1505,55531042054164),(1506,999917329072046233),(1510,468430992672432175),(1512,468429893161000965),(1515,7969822189595405746312),(1517,7969817686545936883848),(1526,3837359656632179630088),(1533,15369666644),(1535,3579060193705750372372),(1537,463926292661215268),(1540,1062946280693801093),(1550,6778363924),(1551,486444290798067732),(1553,69822948237350),(1554,66498447125092136012382340),(1555,47832917008409),(1557,25691666068309712209895445),(1560,1026937273474383893),(1567,9372085521654668328988),(1572,77380587593335931865243849),(1579,1053962173935091798),(1585,905319193217540233),(1590,1053967671761666148),(1599,842269349196890252),(1600,79792941346134117385961476),(1604,1134996177076560021),(1607,729669461565677652),(1611,572010484829167686),(1612,69825498456095),(1614,53332153114653),(1621,7379400247656378327068),(1630,4686026994657910317094),(1631,139098690715676),(1643,6789226034488081571913),(1647,828762943059058773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475727 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc22f84290f31 0x1e9411186690f3e 0x9433e86670bc2 0x7243ca817b1566) (w 0x5ee21f81bd0f5a 0x6f622f82890d61 0x13642b581e502ed 0x1ea2095c52f0256)) (q (w 0x86402e417782f6 0x1e2c42c85c90c7e 0x166411c8331036a 0x1c42d785730f32) (w 0x1a4c30886950b72 0x1a6c34781c90f5a 0x1c63d481c90f5a 0x1e5419985930f51))) (q (q (w 0x7243ca407180e2 0x128c1f28b2682f7 0x1a2c084861107d2 0x19cc33f827312ce) (w 0x12fc038879106d6 0x289435a851502ee 0x19cc0bb867f04e6 0x1ea4038879106d6)) (q (w 0x13ec58c41e58cd2 0xabe5c9855484e7 0x1e1a161c0110fdd 0x17c19d81d71322) (w 0x92179c6a70792 0x69c47642a98552 0xb1c164892885eb 0xc2634f80f48593)))) (q (q (q (w 0x2002141c2830049 0x78619c809303c2 0x9218ec0191069 0xd0e00c88350fee) (w 0x5a440e836b0191 0xb9409389cd1746 0xa5c1c4877b05ee 0x5f405088930686)) (q (w 0x22cc003880303d2 0x22c400c88350612 0x28457c838c8143 0x6441a81e91162) (w 0x1c06d86808143 0x2860508019106a 0x28605083390639 0xe22064c43d071d))) (q (q (w 0x6c454f4127922a 0xde409341b18d02 0x221c07681b0824f 0x22c405087a90cd2) (w 0x17cc3d440a1863a 0x207418e8803000e 0x221c52880a10f92 0x22c433480a10f92)) (q (w 0x8600180208363 0x20d405686191005 0x6c405087c90032 0x37c50840a19162) (w 0x6c663183f081bf 0x92172c2ef0049 0x181401242318462 0xc262ff802485df))))) (q (q (q (q (w 0x921a1c6010049 0xacc012435b8bde 0xaae15580248567 0x9211bc297046d) (w 0x1d401243678c0e 0x1ee03d802480eb 0xa42156c2ad0049 0xa5c1494291852e)) (q (w 0xbae17580248527 0x9203bc0770049 0xa5c040428b8516 0x1be03780248103) (w 0x921bdc297123d 0x257401243819282 0xe7e5268024870f 0x92171c2e30049))) (q (q (w 0x2acc0124287850e 0xb8617080248743 0x921d2c84d0049 0x208c01243af9096) (w 0xede4728024876b 0x921e7c297169d 0x62401243d39416 0xf5639180248313)) (q (w 0x921eec9d90049 0x21c4012422f845e 0xae015802487c3 0x921f1c9c90049) (w 0xac4012414f829e 0xf9614b85288563 0x921f3cc090049 0x1a8401243e99022)))) (q (q (q (w 0xfe6522802487df 0x92207cc7f0049 0x1bbc01244178c16 0x10a62eb8024883b) (w 0x9221ac2971849 0x145c0124455947a 0x11d631d802488e3 0x9223fc6230049)) (q (w 0x85c01242ed85da 0x12064938024842f 0x92241c91d0049 0x7d401241d983b2) (w 0x51e0a3802483eb 0x442016c2970059 0x40c0124111852e 0x9612e80248207))) (q (q (w 0x20c212ec8470901 0x1de43cb420f841e 0x20b214bc015001a 0x12061df83c9192e) (w 0x1e42107c20f1105 0x12e63f787f900ca 0x2ec214bc017052d 0xdf41bf8bcd014e)) (q (w 0x281a261c5af0ae6 0x82c13a44c58226 0x1e6403288508417 0x132e4908096898f) (w 0x143a266c5090f55 0x45c0ce445d88ba 0xde417f8160822f 0xe7c4238296833b)))))) (q (q (q (q (q (w 0x134633488b4899f 0x246424c803d0b49 0x1294277852f0ad6 0x177415544dd8966) (w 0xd461ec83508a13 0x15c42b6852f0979 0xbe4199832c8a1f 0x145e5b0878c865b)) (q (w 0x146e05687b101ea 0xfee2f483fb0ea9 0x1aa419c89e907a5 0x9e415545218f66) (w 0x27a435c82190692 0x19cc18381571366 0x308c332823d08da 0xbe42b987cd0ce6))) (q (q (w 0x2abc3d98369060e 0x14843c687b109b6 0x20ba13cc7c50f92 0xe743e087b911ae) (w 0x9e4076848513ae 0x14843c682f90d52 0x9e626d87c50f92 0x1ecc13c89e90611)) (q (w 0xe8213cc7c50f92 0x1f243e2827913d2 0x88c01242798f66 0xccc35483011366) (w 0x1ecc290878d04f2 0x1aa428d87c90f8a 0x1f22012c6670f92 0x943e542798002)))) (q (q (q (w 0x8ce2598232804b 0x1b2183c0590f91 0x6942bd85791856 0xdc389812d1456) (w 0x1f3458087b91956 0x1ec4008846b0f96 0x943da80650f1a 0x16e02d809680db)) (q (w 0x1224020830700d9 0x1ec4032878d0022 0x943da847700aa 0x15ec615831280db) (w 0x4b4515851f0cc2 0x1942358cab0e26 0x1ed423b80550f9a 0x1ee42d9806d004a))) (q (q (w 0x1ed4032878d0022 0x1f2c13c87b1004a 0xaec0cd86d6825b 0x1f220cdc38506fe) (w 0x55409280970ec6 0x27bc4e880db0732 0x46415a89750a9a 0x66c0dc81c30136)) (q (w 0x11ac02f83370dc6 0x4b400884890082 0x1e343d8886300da 0x1b601287b500ca) (w 0x1f143ae82ef085d 0x86410d821f102e 0x49610183030622 0x20c08c81590f91))))) (q (q (q (q (w 0x1af435b86e700da 0x25c40968011024a 0x1f2c032878d10c6 0x11dc02a87cd0f62) (w 0x1f2a036c0250f6a 0x1fd43e041198cce 0x1e343dc803d08de 0x11dc02a87cd00ca)) (q (w 0x1f142d780250f6a 0xb9421241258232 0x4943e48309025b 0xbfc08c87c511d6) (w 0x1543e68b0100da 0x1f2c01287b508ee 0x1ed404e806c8233 0x1d43de4125804a))) (q (q (w 0x224415982b114c2 0x86418482e50cfa 0x1ecc43189f707d6 0x4645ab835506ba) (w 0x1f2c3e4869b00da 0x1ed423b80550f9a 0x20fa012c125004a 0x19dc1a0406d8cea)) (q (w 0x21401c82bf02c6 0xc041aa83210486 0x145c21d87c88073 0x16ac3e440858f6a) (w 0x15f419a81198f9a 0x32fc042802508ee 0x4963fe87b4810b 0x49401282450231)))) (q (q (q (w 0x9601280850f62 0xf3412788df1345 0x9601287ca810b 0x17c0eb86a70f0d) (w 0x19a43e541198676 0x55603c817e824b 0x9601281250f7d 0xebc17680750565)) (q (w 0xa0c0ba8171012e 0x253203ac34b069a 0x24641db41258b92 0x7c401241598966) (w 0xdd40de844e82c7 0x5d60798ae282e3 0x2820bfc4ff0049 0x3cc0cdc02502a6))) (q (q (w 0x30740d2c6691116 0x30fc1ee41bd916a 0x75e06d80f3004a 0x12dc02f8bdb00b5) (w 0x75c4e0885f00b7 0x1eb419b8011005e 0xe1c056883900ca 0x6f60de88b5100e)) (q (w 0x6f60de84d11115 0x6f441081a511b9 0x69615288a9116a 0x19a444584c90335) (w 0x920cdc8b5034a 0x22d40cd815314a2 0x54e05084d11116 0x24d20cdc4af0231))))))) (q (q (q (q (q (q (w 0x41420b41a5845a 0x4060808024837b 0x2520ebc053072d 0x92121c5710a8e) (w 0x3cc60e41eb83d6 0x12cc000831a84f3 0xcd441b80a103d2 0x42be815308ee)) (q (w 0x1c40242a58142 0x20dc26484b28563 0x28400082a5004a 0x15f40a98477066a) (w 0x11dc19a8836854b 0x178433e42b58afa 0x20941ce85b506e6 0x20d415a85050b22))) (q (q (w 0x942be8477066a 0xcdc5888442856b 0x11dc19a87ef0586 0x25bc1f942bf8afa) (w 0x17242de83c90232 0xafa08cc4af00be 0x54c15282b51556 0x24c40a942a584f2)) (q (w 0x139401480e2856b 0x38e1fc825c8053 0x9f212ec231081d 0x10fc349427d82fa) (w 0xbbe1ce8086857f 0x2a1a183c4c71049 0x10fc34a431b887e 0xbbe1778c6c8643)))) (q (q (q (w 0x10fc19084fd0cf9 0x242417787768683 0xe5c25b84b112b2 0x3400a8c57052e) (w 0x17f41848b15002e 0x14d429886670682 0x1dda177c31b0642 0x5c0068015072e)) (q (w 0xc6c21f87110a62 0x244463643418bfa 0x17f42fb831b087e 0xd042f08aad0693) (w 0xd061a483090446 0x289a1a4c43f1221 0x8221b4c45f1182 0x315c1b489590ec2))) (q (q (w 0xc8428a85350a72 0xa5c3f88395072e 0x2ae400b800d002a 0x19a4177831b087e) (w 0x54410642098692 0x20ac237882c8693 0xc1c2b9867f0692 0x1044bf85ad041e)) (q (w 0x10c01780970cae 0x6bc37085350c22 0x1c5419082bf1182 0x824280866708b6) (w 0x10fc17783410cd2 0x83e1748a8e8413 0x10fc34a85390f85 0x32215fc20908ca))))) (q (q (q (q (w 0x824107891905f2 0x3d2064c2bf087e 0x16bc2e0420f887e 0x2aac52742bf957a) (w 0x2af415f8b0a85d3 0x178418483210a62 0x32618d82090192 0xc242f082231305)) (q (w 0xe5c3824209957a 0x17f40068017002a 0xc2455e820905d2 0xafe0fb89888413) (w 0x24bc63680e9137d 0x199c26d819f0882 0xbe421289590cfa 0x82415f8177087e))) (q (q (w 0x824230843f05f2 0x8260768582833f 0xba62ba85e30b0d 0x1882177c2f90849) (w 0xbe41c789190ac2 0x67c21f85ed0cfa 0xbbc3338856833f 0x10fc2d985af0be2)) (q (w 0x16d44ac4307833e 0x199c22d8c6d0637 0x16b421f82ef0cae 0xc1c31782f9033e) (w 0x293c00781768643 0x16d439f870500b2 0x3400a83970612 0x17f455e8909002e)))) (q (q (q (w 0x67c183862f0642 0x17f418d8abc860f 0x16b4317833f0cfa 0x10fc1838441033e) (w 0x17c41778856860f 0x199c18385b30b5e 0x220a0cfc19f087e 0x5da177c831066a)) (q (w 0xc1e15282230412 0x18c215858b0cf9 0x1414140431b9056 0x136c2424321887e) (w 0xc8401280f30cfa 0x3241ce843f060e 0xbbc18d8335104a 0x54c21f85ed0cd2))) (q (q (w 0x234c187433f8192 0x67c21f833f053e 0xbba187c0c902a6 0x18a183c153060e) (w 0xcfe183882b0196 0xa7c2fe85c90595 0x3240a9819f087e 0xc3a14fc30f08be)) (q (w 0xa7c2f6843f025a 0x19f42828025067e 0xa7c2f6866905de 0x3240a9819f087e) (w 0xc1c23a412d8cce 0x199c096831b07b2 0x3240a9819f087e 0x4b44698268825b)))))) (q (q (q (q (q (w 0x4b60648153033e 0x19f2134c3cd0cad 0x67c14e812d0882 0x4b60648153087e) (w 0x67e03182a51055 0x131425c429d85de 0x16bc0488239049e 0xe14099882d1616)) (q (w 0xb9c05b429f85de 0xb5414f852f09b2 0x18dc18485e10372 0x199c334867d0c8a) (w 0x4b427880c902a6 0x67c0bb40b7887e 0x19a418482ef016e 0x4b427886670cfa))) (q (q (w 0x2de0648153087e 0x19242b685330f15 0x4b427880b70cfa 0x50c41240b7887e) (w 0x129417782230e16 0x1e6c0fd414382a6 0x1604412419f8ad6 0x50c2f0831b066a)) (q (w 0x50e255815305de 0x13c433386690502 0x7ee064843f025a 0x7ec2b581ab033d) (w 0x13c429784d9087e 0x2420cfc133025a 0x115c129867d0c86 0x12640ef845f007a)))) (q (q (q (w 0x14bc21f856b0ace 0x50a048c12d09e2 0x67c1408091094a 0x13c4064843f0cce) (w 0x12b424e4091825a 0x14bc04881770252 0x13c433e4091825a 0x54a094c43f025a)) (q (w 0x4a41848669053a 0x50e0bb80c90cce 0xbbc19a827f1049 0x67c0058850833f) (w 0x16bc35741ab85de 0x77c58581fb8b5a 0x2dc0d5845f0486 0x199c17781430122))) (q (q (w 0x14cc0648153087e 0x9e41774243825a 0x94c215882a84a7 0x117c2b38243004a) (w 0x199c09485e10356 0x54c21f812d09e2 0x13c414081430192 0x50e334843f025a)) (q (w 0x16dc0ef82790049 0x50c25e845f03f6 0x4a42f08b0b016e 0xbbc41582a50122) (w 0x4b427886670cd2 0x6ae0648153087e 0x20400981070869 0x1a402e8031046e))))) (q (q (q (q (w 0x14cc26b855f012e 0x7ec2d7824f0356 0x117c2f08b0b0b5a 0x100415284bd0252) (w 0x199c1778143016e 0x54c21f812d09e2 0x244334882b0192 0x4c18481288027)) (q (w 0xc642380248027 0x18c19a80c10856 0x3240a986690026 0x4e21f812d0cce) (w 0x94106852f0941 0x1fe41b089d3184e 0x18c19a80c10266 0x4a4007830880d3))) (q (q (w 0x1fbc41582ef02ee 0x54c096866700d2 0x3e009843f0192 0x20ac00782a50501) (w 0x3240a982ef00d2 0x10fc09684f10cce 0x83c007c6690026 0x143c324838e8027)) (q (w 0x7c433e80130cd2 0x10fc09684f1001e 0x14cc3c2838e80d3 0x7c4034845f0ada) (w 0x4b421f84f1001e 0x20613c87fe80d3 0x199c3fd8aab111d 0x3c09684f10742)))) (q (q (q (w 0x6e423c856c8123 0x24404081130276 0x9407383a10cce 0x13c4009817700d2) (w 0x3c22f812d087e 0x24646687f88103 0x1a401280e70102 0x206334801302ee)) (q (w 0x2060408437001d 0x117c040852f1235 0x20609684f1087e 0xf403088f50945) (w 0x246429784d90d62 0x13c433480130a1e 0x3c21f8081025a 0x4ec0848770816f))) (q (q (w 0x940bb83cd01ce 0x143c0dc852f00d2 0x4b427886690026 0x2de05b843f0102) (w 0x10fc095833309c1 0x192409684f100d2 0x2b405b800f0252 0x15941c740c1801e)) (q (w 0x192406088f5093a 0x14bc26c80b70252 0x4b421f84f1001e 0x199c08640b78026) (w 0x4c0bb8069004a 0x11453189a48183 0x6e432180910282 0x16dc2b387850662)))))))) (q (q (q (q (q (q (q (w 0x135c06b8173079e 0x30433e834d0696 0x39c04080b7097a 0xe842068069004a) (w 0x10fc278800f0cd2 0x4e0098177025a 0x11c2034c4cd106d 0x13a2040c2831232)) (q (w 0x4c42e40918666 0x30613e8024816f 0x22c2064c4f90049 0x5c206bc5f112f6) (w 0x118c17e41078966 0x25c151838e8253 0x4541848129070e 0x64c012412b8d52))) (q (q (w 0x50e1e78352825b 0xafa05dc0bb0c99 0x920b8c2f90966 0x6ae07380ed0382) (w 0x54c07a86a31149 0x7c625a82f28383 0x226a0fdc53502a5 0x5042cf82bb0146)) (q (w 0x54a106c9d3070a 0x4c050420f8ab2 0x221c06c8012846f 0x90e5fd80631112) (w 0xc240e989970cf9 0x222412180a10026 0x25aa121cbfb00c6 0x222433f83790ade)))) (q (q (q (w 0xd8c12442438486 0x74c1bf83851932 0x199c031824301b2 0x18e44482371112) (w 0x19f426d8a8d0aa5 0x4c34d830903a6 0x18c0a988890142 0x90e1e680a081b3)) (q (w 0x92617283cd0205 0x18c0a985ab1111 0xc2403a42538142 0xeb414a88131112) (w 0x1d440b87f880eb 0x233c42840758142 0x8c413681f50472 0x44202876b00a6))) (q (q (w 0x9b61728573066e 0xacc54984330a21 0x1a6c18482190cfa 0x54c44489f70026) (w 0x2dcc01d427980c6 0x14c118807707ce 0x9e41ea876b191e 0x9b43fc82951026)) (q (w 0x15cc03a80a105ca 0x3643cf82530b5e 0x4c444403b9106 0x220c01d82a70142) (w 0x28403181530eea 0xec555888280c7 0xee5fd80630ff2 0xab2031c1310cb5))))) (q (q (q (q (w 0x1174026407584aa 0x63404b82e302de 0x1364428077132a 0xbb403782310565) (w 0x434a406f8116 0x11ac43684948117 0x44615808503ea 0x2163d58319066e)) (q (w 0x20141aa84c30071 0x1ba438386fb010a 0x19410f84eb000a 0xd1c3db40398432) (w 0x201452a8337010b 0x1714101820513be 0xb9401c88a70d66 0x22c3d5836d0073))) (q (q (w 0x132401280650142 0x218c1ac88d10602 0x54c46e80db12e2 0x22e28a803b00aa) (w 0x1a5406cc24502a5 0x1df20c6c5150002 0x72c54d889100de 0x199c3ff82230612)) (q (w 0x8c601287ed0002 0x1ba0c6c18d0075 0xe1c0a7826503b2 0x12e40e58a9b0efa) (w 0x282037c0250fda 0xefc0d8414f831a 0x1bc40ff885d0732 0x2120c6c5af0046)))) (q (q (q (w 0x229c19b8405102e 0x190444281b7031a 0xb7c30886270c72 0x9434c8695058a) (w 0x1943d585150992 0x682042c81f02a6 0x18e4fb83eb00c6 0x218c042880505ea)) (q (w 0x22c01d818300aa 0x1dc0268192810b 0x2a6c1c387b7110a 0x214026c3d51912) (w 0x1943d584c9004a 0x284045881f0076 0x1340124085829e 0xec03287ab0992))) (q (q (w 0x25c406d8038809b 0x234446e835910c6 0x94026881f0602 0xec03287ab0992) (w 0x337c00840398142 0x2d5c031404d866e 0x18c026880480c7 0x1eac01c818310c6)) (q (w 0xe6042803b00ca 0x75404d82c10841 0x1b4c32d838506fa 0xc4418188450d6e) (w 0x136c1f480a08117 0x1940268070829f 0x13601c80850076 0xc544e186cf0e49)))))) (q (q (q (q (q (w 0xecc3ff418d95c6 0x10542aa84530cce 0x22c39780830386 0xc444fb83030d6e) (w 0x686264818310c6 0x53e01d814f01b1 0x23440d089f700dd 0xe404284c906f2)) (q (w 0xe20d0c04d0076 0xd7415c414f829e 0x6c610281a90136 0x2e844e88413074d) (w 0x1c5c37284eb0236 0x24a41ae809b0d82 0x19417f89710362 0x70c55d854f08d2))) (q (q (w 0x130c2d5409b8aa6 0x1c1c36080a106ae 0x26c03788f109d6 0x154c2348abb0386) (w 0x2142648379029e 0x13401d803901b2 0x8c4050406f8342 0x364264836d00c6)) (q (w 0x1bc01d88630306 0x13601c804d0342 0x60c43181310621 0x10741cf859c80c7) (w 0x41407e87b680df 0x26e14582a8810b 0x2c6403781890379 0x1edc03b866d0516)))) (q (q (q (w 0x1be1ea808501c6 0xec032804d02ed 0x194334803a81b3 0xb5c17f807e8263) (w 0x274c18986f305b2 0x10ac0e280e7070a 0x714073820c80ff 0x9740ef407f80fe)) (q (w 0x229a0a7c07708aa 0x1bc1a541838262 0x64c10080b90166 0x133c1a6807b02d2) (w 0x68c1cf80db0a0e 0xec0998379103e 0x19a4037c02500ca 0x74c1c282d510d2))) (q (q (w 0x1ee0a980650076 0x1ec01283210031 0x53c3db40b380fe 0x207c1ea808501c6) (w 0x1ec27f80b3010b 0x1fc01280650076 0xb4a03cc15300f2 0x132a03dc85d04c2)) (q (w 0x47403d845f125a 0x28c00c813f0ab2 0x1ca443b83850132 0x1bd41aa83570482) (w 0x87c35b804f0dc6 0x3ac06e8af711a2 0xc0403c81310626 0x19401d84ff010a))))) (q (q (q (q (w 0x13e098807f004a 0xe1416a813100dd 0x7fc185406f83a6 0x1b42088267052e) (w 0x1454247848b09da 0x249415780cd027e 0x1d6c5c480ab0146 0x13ac43b87410e92)) (q (w 0xd6418088d1043e 0x19fc032813300de 0xe141bf82bb0ad2 0x1b60d180eb03a6) (w 0x25c28a86270d31 0x21dc00c8099124a 0xaec1ac88d1043e 0x3ac0e9838506fe))) (q (q (w 0x211c40f406f8346 0x1b427b816b00de 0x94032803b009e 0x229c03c813100fe) (w 0xf6c378404f8262 0x1b1c02585550b6a 0x22c50b8199034e 0xe1416c822300fe)) (q (w 0x3ac0e9856906fe 0x60c4758303183a 0x219c30a406d809e 0x1be16c82d70cb6) (w 0x54c28a85590d29 0x73c09a88650926 0xc0c331806f070a 0x6403688eb108a)))) (q (q (q (w 0x13c0c18c1d01d6 0xdfc0df865a80df 0x23ac422806f06fa 0x13c0c18c1d01d6) (w 0x16d42fa885c80df 0x121c1cc85891216 0x88c0378895094a 0x94032803b09fe)) (q (w 0x64036800f00fe 0x198460e80db06f2 0x3e027818311d6 0x3a00cc53102a5) (w 0x3e032803b0cd6 0x20da027caa302a5 0xec415406d846e 0x15602a803a80df))) (q (q (w 0x177a03cc3350075 0x170c06a407b8bda 0x2162be80d680ff 0x10a2030c00700c1) (w 0xbe4147408b85ca 0x2ae17d81248147 0x9ea028c0510455 0x12dc0c040b388da)) (q (w 0x12616c804881ab 0x27ca00fc00f003d 0x23fc00940d786e2 0x38e3c1817881bb) (w 0x54a075c69b02a5 0x10c0a9411d8d46 0x49630f81528087 0x54a098c62702a5))))))) (q (q (q (q (q (q (w 0x14ec0a941358a82 0x53e21e8152827f 0x54a0b5c53902a5 0x1a4c0a941798d2e) (w 0x60e34a81528303 0xfa0a9c69902a5 0x19fc2a2403f8cfe 0x64e33f85488313)) (q (w 0x920b6c16d0049 0x5bc012416982d2 0x666286802482df 0x9207ec0fd0049) (w 0x142c01240f981f2 0x68e0f480248343 0x920d3c1e70049 0x41401241b183da))) (q (q (w 0x3fe07f8024820b 0x9203bc0770049 0x774012418b8316 0x6f60ed8024836f) (w 0x920dfc4f30049 0x644012418f831e 0x1f60be807c804b 0x10a0bec17d03f9)) (q (w 0x6020c8c61104ee 0x1e2c5cb41cb8262 0x3fc07c8766839f 0x6640648ab881f3) (w 0x127c0da818881ff 0x145408486248313 0xa4c109805c836b 0x12bc02041d387ca)))) (q (q (q (w 0x76e02186dc83b3 0x91c02f832f07c5 0x6660cc867c83bb 0x4c35485fd138e) (w 0x454213826883bf 0xacc058846683cf 0x86411183090702 0x77c1e682f90766)) (q (w 0x6620efc0130d52 0x31b40f4c8e91412 0x1aa433381df0be2 0x1fe4003807083bf) (w 0x7b60098aab003e 0x220c484819903ce 0x1aa433381df0fe2 0x21442fe81e88333))) (q (q (w 0x666354819912b2 0x6620efc3cd135d 0x68c1c941998c5e 0x3b41e241e78672) (w 0x214435482f901e6 0x232c11183a083d3 0x1fcc3cc80210192 0x206c00983330672)) (q (w 0x66442b885103d2 0x19f20f4c6a90cce 0xce43cf40c98192 0x155c05c81c70726) (w 0x27140ef844b08ce 0x136c08a80130d52 0x8642c140b98742 0x77c23380b10566))))) (q (q (q (q (w 0x1aa433380b91106 0xe4a058c1150026 0x2d6c19c85a51016 0x2c635481150162) (w 0x2c422381ed1105 0x100435486670192 0x2062058c1e90332 0x79c0188c3111ba)) (q (w 0x1aa4264873505f2 0x2c44140318026 0x2c42f083090062 0xc6333819903d2) (w 0x108a058c2f903cd 0x179427380670736 0xc6334803080cf 0x315c0018705159d))) (q (q (w 0x6bc1c740b98026 0x66c04b812f0946 0x115c382876305f2 0xe541ff80b90542) (w 0xc4354840b072e 0x6662fe81de8173 0x7b600681e988b2 0x1aa416d81990019)) (q (w 0xa4408a41998512 0x1ec06e864f059a 0x116400683d90bda 0xa24354819908c6) (w 0x342dd81ec801b 0xc435482890172 0x7a400b400d8cd2 0xc435483d90173)))) (q (q (q (w 0x66601882890112 0x126c03d8c49002d 0x2e20f6c289042a 0xa240cc81ed0b76) (w 0x5205cc0310d52 0x1aa42dd801583d2 0x2e400680310512 0x37408881148333)) (q (w 0x17b403d81290366 0x66424d8c490422 0x19a401882890d52 0x1db400a407b8172) (w 0x1aa405c800d00f6 0x1e4a006c0310512 0x562ab81c703ca 0x1ee1f68b7907e9))) (q (q (w 0x1354225834d0029 0x32433e81df09b6 0x5600686a90026 0x155420a866f118d) (w 0x26405e81b90d12 0x128c28a853d012e 0x10b41de8009025e 0x184426083d107e2)) (q (w 0x12ec38282f908ae 0x22400a863500f6 0x1aa4333800d0802 0x19a400980310512) (w 0x54131838a802b 0xa2404786a905f2 0x1aa451640158062 0x22422b80151016)))))) (q (q (q (q (q (w 0x5419c80310512 0x21fc52887fa802b 0x1fe44dc87ec80f7 0xccc03dc07b0006) (w 0x32433e84d5069a 0x3435486690026 0x164c01880150792 0x2661998592811f)) (q (w 0x10340498293069d 0x2ac0e9834a8173 0xd340b985a5012e 0xbe420686a90512) (w 0x23c1848031001a 0xc0358814801b 0x4c1bc807b02c2 0x541e486690512))) (q (q (w 0x3600680990062 0x3400ac0430301 0x12cc48140318d52 0x2222035c5c908be) (w 0x83c0c0407b9412 0x2660fd80c4811f 0x60a055c1fb02f1 0x4c58c40bd89a6)) (q (w 0x2f404785d90862 0x19401d40bd841e 0x1ea062c1c90077 0x6fc27784db0026) (w 0x1784005885c80f7 0x1ec04288a707c2 0x1764035400b8026 0x4c218807b1632)))) (q (q (q (w 0x2aac40240c98016 0x44600980f101bb 0xe6408885af139d 0x10c458c805f07ee) (w 0x1e42e4837508be 0x21445380c9106e 0x178405e807b07c2 0x1aea005c00b0026)) (q (w 0x1b040c281870186 0xd8c1b282d90532 0xdfc1c2821d044a 0x8a440240c3955a) (w 0x5ec0e280c301e2 0x20dc03c817f0016 0x2c641f088a70192 0x10c405e807b010a))) (q (q (w 0x2e26d80130bc2 0x226a03dc66900f1 0xbfc08b80d71556 0xb54053876f100a) (w 0x225402f837f06fa 0x1eac2da885d0232 0x16bc1bc831d001e 0x32645788048187)) (q (w 0x16bc06180d786c2 0x226a061c00f0f56 0x1260248cd70a4e 0x27c11181dd0291) (w 0x2f34024885d004e 0x29c08f88af0ae6 0x207c1bf837d0372 0x11dc19b801102aa))))) (q (q (q (q (w 0x1eac061873d100a 0x14404b4049801e 0xa1c0a487b717ae 0x8641118917028e) (w 0x217401384b500be 0x542028c33708ee 0x1040288cd70d0e 0x122402480d70ae6)) (q (w 0x1cf44028011066e 0x1eac0aa881f0186 0x1e403d88a7001e 0x54430b82068093) (w 0xe22028c57305e2 0x22c412d877f0362 0xcac52382f70212 0x1c3d583330122))) (q (q (w 0x1c3d58051112a 0x2f4402488370632 0x1b62028c8a70ae6 0x10645f6807b8736) (w 0xc8c023810904ae 0x2f441e8803d047e 0x24624482ff0ae6 0x12940b183bb0259)) (q (w 0x33403d409f82fe 0x27c0e8845117da 0x12240488861008e 0x36c17f857307a2) (w 0x2a4430407b81ce 0x22544f683c10226 0x13ac35e86b700f6 0x222402488370ad2)))) (q (q (q (w 0x87c466857317a2 0x1ee45382ff0622 0x24600181711161 0x784053c387012d) (w 0x2254054c4a903e6 0x207c03d87ab0122 0x23ac18880db0e06 0x14440282ff119a)) (q (w 0x22244538049106e 0xc0fb838880a3 0x1c0c40f80a9112a 0x23ac18880db05d6) (w 0xce440282ff119a 0x229c0248837000e 0x281c00289e680f7 0x44c0ab821f06e2))) (q (q (w 0x15a417f89f713da 0x2463fe8804800b 0x12441b8895000a 0x14403d87ab114e) (w 0x19bc43d40059112 0xb1c09b868b07be 0x21dc49483230832 0x1ff4402810f10c2)) (q (w 0x36c073809f051a 0x1adc02488370626 0x87c361871f078e 0x222403d87ab0ad2) (w 0x1224453822707a2 0x242002c051000a 0x14188407b85fe 0x12441b805100f6))))))))) (q (q (q (q (q (q (q (q (w 0x88c0d18126800b 0x1eac5da80f30672 0x142c0839d1786 0x164538049106e) (w 0xce440681930835 0x3cc3d581a303ce 0x14606d82eb156e 0x20dc19c880d1161)) (q (w 0xc1e1409190ba 0x93440285730b36 0x8e442e883d1076 0x2a40db83888153) (w 0x21740c985c904de 0x2a611182eb0432 0xe2c05481630711 0x1eda061c22305d6))) (q (q (w 0x63c1ea807702da 0x5fc0b180cd825a 0x1edc0b6834c81af 0xea2087c07707aa) (w 0x141c012848702de 0x129c08782a90516 0x207c06b8003112a 0x30c19988050e06)) (q (w 0x1eac073879d0e3e 0x36c02888890122 0x87c10c885d0626 0x9641b822305d6) (w 0xe2448c801f0151 0xe2c125871f0f56 0x1b0c00383330652 0x9417f8305100a)))) (q (q (q (w 0x88c113821f05d6 0xac43d54025906e 0xc4401389a505fe 0x12441b8005004a) (w 0xe0c0c94005914e 0x23ac5038239042e 0x2254257815b0212 0xce402f83770006)) (q (w 0x201446580db05fe 0x5744054025800e 0x1eac588877e80a3 0x602048c0070666) (w 0x4b2054c043023a 0xf2a061c10509ea 0x207a044c0890156 0x13bc13940d78f02))) (q (q (w 0x43e0fd818281b7 0x35a033c44d00cd 0x249444d411187aa 0x26c061411f870a) (w 0x73408887b700ee 0x86408f82ed0372 0x27dc0918515026a 0xd7c01c84a9178a)) (q (w 0x2254008880501ae 0x15fc0a940778092 0x203a04dc337064e 0x3dc36089db08a2) (w 0x27dc5e888cd09d6 0xc7c11e849508e6 0x184404d880506be 0xbc41e0823903fe))))) (q (q (q (q (w 0x124099807708de 0xf4401e80230afa 0x8e2d7857303de 0x8c03bc00f0f55) (w 0x7dc25980948047 0x41e680ba812b 0x100c41b80130bda 0x26e2de804907b2)) (q (w 0x4c00180f10fdd 0x12404d882d106e 0x2ee0d880968137 0xe340db82e10715) (w 0x35e08983248187 0x3c61a68169012d 0xe3a088c0131149 0x2d843d241278316))) (q (q (w 0x33c3ff41298382 0x220a094c4910252 0x3d43d28669156e 0x6dc314412d85fe) (w 0x4b43ff83330d4a 0x1ffc5288490825b 0x4b400f87a5000e 0x2292094c1110252)) (q (w 0x132094c1290d52 0x20c4088812d8cd2 0x2a02088c8a70252 0x6dc053412985d6) (w 0x47451740a78362 0x4d60b18444825f 0xca4084823903c5 0xbdc1c441378656)))) (q (q (q (w 0x51e52380f10362 0x246206ac16b01a9 0x5263528333148e 0x16120a9c38701e1) (w 0xe742da8c1f1146 0x56e0bb87aa82ab 0x2aa049c09301a9 0x642b340d5824a)) (q (w 0x165200cc0bd07c2 0x644017885d01b6 0x83c00981250262 0x36e10780a0817b) (w 0x73a0aec24f03b5 0x5a622f80430126 0x31c23a82b507c1 0x31e42e85b50322))) (q (q (w 0x12dc22f80190849 0x284063801985ca 0xcdc02d40c7912a 0x1ba017c02f0022) (w 0x1bc032815b018e 0x36c087405b81b6 0x444036805b018f 0xf2c090815c80b7)) (q (w 0x43e107816881b7 0xf2c04387050141 0x2172043c3d1073a 0xcdc5238087005e) (w 0x444036889501ba 0xbe02d806f018e 0xbc03780650f55 0x8f4461402f80da)))))) (q (q (q (q (q (w 0xbe11b802e80b7 0x28444a8191011d 0xf4021406590ba 0x6403280990156) (w 0xbc08880a1041e 0x19655581108033 0x660888aab0031 0x4405080bd011d)) (q (w 0x640178111100a 0x8dc036800f0f56 0xbe0b1838e8033 0x282043caab02c1) (w 0x53c017408f85f2 0x2a4050402f811e 0x1eac301802e811f 0xbe40280190672))) (q (q (w 0xbc00c814f07a5 0x52408888051556 0x6611b8019029e 0x602017c0ff0cf9) (w 0x4644164099824a 0x76c0eb82708157 0x1da405f80fb0472 0x6205ec0f70086)) (q (w 0x2f2063c8370072 0x27dc10c8227043e 0x11dc3d583cd0626 0x17c47340bd85fe) (w 0x8c07b885d01f6 0x27410c8227043e 0x1eac05e89f7119a 0x47a05ec2e508ee)))) (q (q (q (w 0x27415d835f009e 0x13e02181cd13b6 0x166424682590c35 0x8e4503811b0b36) (w 0x1b9c02f85c904e2 0x1aec35e885d0eb6 0x87c070835d0046 0x233404e8219044e)) (q (w 0x2843d582ff13ee 0x2f402785af0ae6 0x1eda027c0a105ca 0x4e4127824907fa) (w 0x4424483370086 0x7540e1889a813b 0x5441bf837d057a 0x7d2011c5730046))) (q (q (w 0x8c42e80270432 0xcdc008809d0b5e 0x11dc050804f100a 0x6408887ab018e) (w 0x8e41b800f106e 0x13e0d381bd012d 0x25e1d182271215 0x2bd433e809901fd)) (q (w 0x19a403740998612 0x28404c84c9013b 0x55204cc0190046 0xe740598b3309c6) (w 0x8c09680988167 0x2ac41240238032 0xa9c55580c88133 0x36a055c03908ee))))) (q (q (q (q (w 0x8a05ec7f3136e 0x20dc08880190156 0x6203bc83700ee 0xb2055c077025a) (w 0x604098804f035a 0x26ac07c80150082 0x3ac055802300be 0x572016c33700ee)) (q (w 0xb441283cb1806 0x2aac3f782c30912 0x44401180ab0446 0x19a4055883500de) (w 0x1784104402d80ee 0x88c00a804f955a 0x20d404e80eb0f2a 0x2ac03b80230222))) (q (q (w 0x7641f8402d805a 0x1324013407787ee 0x4445558022818f 0xb0c64e80268193) (w 0x88c1e880190192 0x4442d7802d0046 0x28407580150156 0x9a064c0ab106e)) (q (w 0x9e2d78223134a 0x12c29680a50aa1 0x1e52052c6c90e8e 0x8c1e880c9004e) (w 0x52013c0ab0222 0x9c41b80a101d6 0xa408840158156 0x209401680230032)))) (q (q (q (w 0x20dc04e80ab002a 0x27541c640158156 0x193a011c1a30672 0x82c10c81311092) (w 0xbe408e85c9101a 0x5402f8339000e 0x2f2013c0a10222 0x19a43fc40299556)) (q (w 0xa44e38aab000e 0x5401380a10046 0x372011c1110032 0x540888023000e) (w 0x60c0d780ba8047 0x9e08e81cb071e 0xa61bc8071010d 0x88c01481ab062d))) (q (q (w 0x2aac3c8402986f2 0x5401480cb00e2 0x9a014c0230222 0x1eac06588b105f2) (w 0x21e1998146805b 0x5408880290059 0x1dec02840238046 0x23c00a402997ae)) (q (w 0x6dc05d40238046 0xcec014815e805b 0x140c44a402980be 0x282028c1090226) (w 0x5401182eb004e 0x2ae08e88b0804f 0x5419c89d507a5 0x2d6c4f740bb8046))))))) (q (q (q (q (q (q (w 0xed205ec01909ca 0xd2c1598a610866 0xe84465810d0432 0x33c3fc80a10612) (w 0x2f43cf8b5b05d6 0x9c05d8023002a 0x86440680a08177 0x243c1ce89f110ba)) (q (w 0xbac19c84e501e6 0x6ec0ba80a4817b 0xe7410f81a90282 0x71c079890f1366) (w 0x139417f814502ce 0x3260488804814b 0x6400a8111014a 0x2ec44480bd0f56))) (q (q (w 0x5400c8111004e 0x68c1d240a58046 0x12e041804a8177 0x19a405580f50f55) (w 0x322041c015014a 0x2bc15940bd9196 0x6bc09f817d07c2 0x2ffc05088950306)) (q (w 0xe2c1c78333100a 0x2ac073813305d6 0x20c07380bd0432 0x9c01180150032) (w 0x32f200ac0a50cd2 0x19942a7814d00b6 0x232c072847b08fa 0x16bc04b857305fe)))) (q (q (q (w 0x2d7200cc111002a 0x112c00c82c311d2 0x20942e4805f00ee 0x178c49b8c030732) (w 0x88c55685e10bca 0x4c00081110266 0x12441b809d002a 0x23ac0884019802a)) (q (w 0x9e25980b08047 0x64003819d0045 0x22bc3f740198142 0x8e00a804900ca) (w 0x4441d9802510b9 0x16944004025802a 0x9444481010952 0x5840018339112a))) (q (q (w 0x8c0d18007001a 0x5402481110446 0x20da00cc0190142 0x12400c8013004e) (w 0x27200cc0a1002a 0x20dc0bd8001009e 0x9e00a81110092 0x16e354804f00e1)) (q (w 0x16c3d580ed0319 0x88c55685e50bc6 0xc04409405b8b5e 0x19f40d08311015a) (w 0x2ab42f080050d52 0x9c032816100b6 0x28400a80490446 0x9e08885af0032))))) (q (q (q (q (w 0x4c02dc135106d 0x28400a8049004e 0x168c240819e804f 0x19f433485e100de) (w 0x1fbc00083cd01fe 0x12441b809b02f6 0x1ff40b04077802a 0x54024806500ee)) (q (w 0x6601380190142 0x4c00a804900b5 0x16e21b8804804f 0x660508019004d) (w 0x8a013ca470059 0x38a011c1110b5e 0x1c9435b851909be 0xba432e830301de))) (q (q (w 0x2edc18883170872 0x8c032c0c700ce 0x5400c81110446 0xdec01a880c8047) (w 0x12d417c83390052 0x3442e888900be 0x4442d685af0b6a 0x4441118065002a)) (q (w 0x6401180150992 0x7c0bd40238142 0x7e00f87aa8053 0x8c00f80cb04a1) (w 0x5400c81110992 0xd60b880a08047 0x19600a804900da 0x32c08840678046)))) (q (q (q (w 0x19c00c802302b6 0x1bac0b280d08033 0x259a011c6bf1186 0xdba033c6b5036a) (w 0x165203bc0e9038e 0x20e259816302fe 0xfa04bc6a907a5 0x2ad4138409d859e)) (q (w 0x7fc2cc83bf0472 0x172425783450c22 0x20b4184800100be 0x1e400c8837104a) (w 0x4442d78573002a 0x2ae21d885c814b 0x24cc1c580010049 0x444055805f0b92))) (q (q (w 0x29419c8019122a 0xc00c8079122a 0x66c42e4025802a 0xce40188249112a) (w 0x1e400c80250132 0x1422012c0150006 0xc633e80ff0432 0x4010804f068a)) (q (w 0x20dc412817b0612 0x13e00a80190222 0x17240f2812b0f25 0x6400a87ab0f32) (w 0x13c052cab70133 0x84017404f85fe 0x5ec04d83090002 0x29400a8019106e)))))) (q (q (q (q (q (w 0x1e448a8025009e 0x8617f80150032 0xa2c4df87031011 0x19f415584db01fe) (w 0xbfc00c88370002 0x541d98219138e 0x68c1c440258222 0x4444e380250672)) (q (w 0x4442da80b2805f 0xe843548126809f 0xacc2c080190f56 0x13c2f08025005e) (w 0x844e383b30432 0x1e448a80a10222 0x1a22010c019002a 0x18442d7823904be))) (q (q (w 0x14741a2876f04ea 0x402f85c9066e 0x20943f782c30612 0x540888019106e) (w 0x1c04b8804804b 0x9600c80250672 0x1dc1a280310b05 0x5ec184800101da)) (q (w 0x28400a8837104a 0x12017c019122a 0xcb406185af0002 0x3b403b81610666) (w 0x444012802f0132 0x5403c89150142 0x2742012c0210032 0x20dc161800111d2)))) (q (q (q (w 0xbc0038160805f 0xe74050804f0bc2 0xa12017c111138e 0x5ec184800101da) (w 0x6400a8111106e 0x42c087aa8063 0xc40b083330186 0x8401289c7005e)) (q (w 0x5408880790032 0xce404b40018142 0x6e435287f88043 0x204c2ab89bb004b) (w 0x120c09586110896 0x5403c85c9068a 0x641d084db0612 0x1262017c06f0d52))) (q (q (w 0x23ca018ca430312 0xc443f8003004a 0x84017803d097e 0xe84354800d09b6) (w 0x64000888900de 0xaa2000c0a1002a 0xe2c1fa807d04d6 0xb4416780410056)) (q (w 0x159c01f81f90a5e 0xd0c1ad81070ae2 0x28c035800b07c2 0x117c04183750b92) (w 0x642598115002a 0x4341c38158801b 0x34c04f40258032 0x96252803d004a))))) (q (q (q (q (w 0x5444f68687092d 0x9444a81130782 0x5442e82ff0ae6 0x44400987ab100a) (w 0x4c26e8b18804b 0x13ec22d87188057 0xf841a8402f8966 0x129401784dd0056)) (q (w 0xada015c3cd0032 0x8e440f81590102 0xac44a80d71156 0x201417f800d004a) (w 0x45400a87ab086e 0x5c400980190966 0x28400a804900da 0x3f408287b6801b))) (q (q (w 0xae05b885a804b 0x54006807900d9 0x56c21b87d8805f 0x284017801300ca) (w 0xbc0098886805f 0xbc0068889001a 0x11dc017c001001b 0x1eac00c80ba8063)) (q (w 0x343348000809f 0xc4444404f809e 0x9405380cc80cb 0x1734392402588fe) (w 0x9443a84f480d7 0x1cc03540258032 0x8141df85870892 0xc3425185b50aee)))) (q (q (q (w 0x424085851510ba 0x1ad403384190592 0xdac4dd8c2312ce 0xc4012881f0ce6) (w 0xbfc0ab8003112a 0x1944028015001a 0x12012c04f0222 0x54012804f8b5e)) (q (w 0x9c09440258222 0x9400c80278666 0x2840d083a0804b 0x9400680190002) (w 0x5402488368003 0x1bc3348001004b 0x107a000c0310002 0x28a400c83fb13c2))) (q (q (w 0x3400081c7002a 0x1614209855680cb 0x24a2032c06509ce 0x217411c804710c2) (w 0x1141e6805104e2 0x1b643378064808b 0x1142b985af0cca 0x1aec10c81411162)) (q (w 0xc4514898f0476 0xc5410f86bd0d6e 0x42c08882ff02ae 0x340e380150276) (w 0x2014175800101ce 0xa433487ab0032 0xc6000800d002a 0x400a801f0019)))))))) (q (q (q (q (q (q (w 0x4056810c808b 0xc4014804500e2 0xbc000800d002a 0x21742da80048003) (w 0x225400a811103e2 0x13c00a800d0006 0xe40280150222 0x6400180210141)) (q (w 0x19a441b40038002 0x1c00040038006 0x19a401240018006 0x52000c02f0002) (w 0x19ac000c0010092 0x162e380008007 0x2006c3ab0001 0x171400040158cce))) (q (q (w 0x8614d80008033 0x2012c58f0001 0xec4000402986ce 0xc62e18000805f) (w 0x2022c2350001 0x8bc0004047845a 0x13e1f780008093 0x2028c08b0001)) (q (w 0xd1c00040658bd6 0x1ae325800080cf 0x2036c0b50001 0x214000406f834a) (w 0x603f800080e3 0x28200cc0190141 0x1eaa035c06b0086 0x1ce00188890fb2)))) (q (q (q (w 0xce452f81930719 0xc44484c90346 0x92039c07300ef 0xe441b40798732) (w 0x54039807d8006 0x340124073811e 0x54039807c801b 0x58c22280a080e7)) (q (w 0x20da040c07300ff 0x206001808100aa 0x43c0504083811e 0x2140018068810b) (w 0x20e03980810106 0x10e021820f0111 0x90c04180810142 0x1ec519408180e6))) (q (q (w 0x1540408889106e 0x43c034407b8006 0x90c00180a90086 0x8dc03d80730142) (w 0x20dc3fe804380e6 0x2222034c003018a 0x1ac02140738992 0xf5c515406980d2)) (q (w 0x10c457806880d7 0x4f402e4043802a 0x1b41c3815307aa 0x1a6021800505d6) (w 0x1b400280290019 0xa60018888801b 0x172013c02700d1 0x52c07882f70286))))) (q (q (q (q (w 0x1760b7840d000a 0x1dec02b814304e1 0x1402e80b90812 0x15e0b78843081a) (w 0x15c02380450811 0x405040579086 0x1b3402580de8003 0x138c43c88c30046)) (q (w 0xe642ed80248047 0x86c1108023090a 0x3b419e88cb15c6 0x458c40238b96) (w 0xf443d588050046 0x2012000c057000a 0x410c87ab12aa 0x604380270052))) (q (q (w 0xa4002c9130f55 0x68c52f40018002 0x22c2000c0010142 0x60008163088a) (w 0x8e000800300e5 0x14dc00587850849 0x284119845f0966 0x144a013c023096e)) (q (w 0xc451f809509a6 0x12dc000823308be 0x9e01380410046 0x1eac07388cd00b5) (w 0x9c45880010046 0x5400188b10086 0x8e00a80288003 0x13243d5819d156d)))) (q (q (q (w 0x21c00240278046 0x1dc0138023003e 0x180c4024005802a 0x184016401f8f56) (w 0xccc00c82f90722 0x284002811d0002 0x9e0138091004e 0x4bc04681311015)) (q (w 0x419c801905f2 0x140508043023a 0x540138007004e 0x7a002c07f0003) (w 0x421b80010026 0x401a80a1000a 0x160358b6c8003 0x54000800f106d))) (q (q (w 0x3e0008795000f 0xec06c803902b5 0x72007c00f0006 0x1c1ef8c810442) (w 0x4e000807c800f 0x14c019807504e1 0x76007804300da 0xee401f805f00dd)) (q (w 0x10c0078401081a 0x100c04e401f8006 0x10c20383b9055a 0x12400b40278006) (w 0x83c00f8027001a 0xe540ca80510ca2 0xb940278013003a 0x284010801900da)))))) (q (q (q (q (w 0xe52006c0150006 0x13c19b84050206 0x34007801905ca 0xbc16e400d8142) (w 0x4e0078053096e 0x1642b381fb0081 0x10c107845f096e 0x441b4017801e)) (q (w 0x17c0098786803b 0x15aa009c00f096e 0x12b40fd80d50182 0x7e00781eb041e) (w 0xe6426080650049 0x22541e08007000a 0x1d2450b86c7003e 0x27dc10d806310c6))) (q (q (w 0x294417f801b008a 0xac40287b70b66 0x6402a80a10026 0x4e00180430046) (w 0x5c3c5800b0849 0x2e007820f0126 0x1304003807100f1 0x1d2450b852b0d8e)) (q (w 0x11ac1e081170e26 0x88444a806310c6 0x16cc52889f7003e 0x2c402802b05fe) (w 0x640098203008e 0x8c02180550142 0x3400e804d0006 0x65c033400d8006)))) (q (q (q (w 0x6419b84050ece 0x4007800d0142 0xdc09b81208003 0x10c00883370016) (w 0x34008c055001e 0xc0508001009a 0xc02a4001802a 0x13c0ca8050801b)) (q (w 0x12b409140138006 0x83c009400f801e 0x400480a1001a 0x26001801d009a) (w 0xe6426080710049 0x1b1c3a38007000a 0x86c1108a170d6e 0x16cc1e083110432))) (q (q (w 0x2014015889505fe 0x64005803d001e 0x8c02a80bf0142 0x400480030086) (w 0x44001801d009a 0xc050801d009a 0x2a 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h84 h94 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2475727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4045,(R u1 Z5 1),(R u1 Z5 1)⟩,Z809,(R u101 Z1891 101),Z2795⟩,⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1049 u5 5),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3225⟩,⟨Z479,(R u57 (R u26 Z1242 26) 57),Z2369,Z3521⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2557,Z3926⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z881 26),(R u37 Z1915 37),Z2836⟩,⟨⟨(R u7 Z339 7),Z4152,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1100 u30 30) u150 150),(R Z2221 u123 123),Z3298⟩,⟨Z522,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2392,Z3661⟩,⟨(R u7 Z720 7),Z1729,Z2639,Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z938 u3 3) u20 20),(R u37 (R u7 Z1974 7) 37),Z2894⟩,⟨(R u1 Z389 1),(R u7 Z1143 7),Z2276,Z3325⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1469 u30 30) u157 157),Z2427,Z3745⟩,⟨Z765,Z1773,(R u84 Z2683 84),Z3972⟩⟩,⟨⟨⟨Z189,Z4114,Z189,Z189⟩,(R u84 Z1002 84),Z2055,(R u57 Z2927 57)⟩,⟨(R u26 Z446 26),Z1210,Z2336,Z3412⟩,⟨(R Z620 u5 5),Z1560,Z2476,Z3825⟩,⟨Z790,(R (R Z1843 u44 44) u164 164),Z2753,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z821 1),(R u101 Z1898 101),Z2799⟩,⟨⟨(R u71 Z319 71),(R Z4138 u62 62),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z493,(R u57 Z1250 57),Z2373,Z3548⟩,⟨Z682,(R (R Z1653 u94 94) u95 95),(R (R Z2565 u58 58) u178 178),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z887 u20 20),(R u101 Z1934 101),Z2843⟩,⟨⟨(R u7 Z343 7),Z4157,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1123 u94 94),Z2253,Z3305⟩,⟨Z529,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2404,Z3668⟩,⟨(R Z728 u143 143),Z1749,(R (R Z2644 u113 113) u123 123),(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4096 u56 56),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z947 84),(R u101 (R u71 Z2000 71) 101),Z2901⟩,⟨(R u1 Z398 1),(R u7 Z1149 7),(R u37 Z2285 37),Z3352⟩,⟨Z578,(R Z1473 u157 157),Z2435,Z3753⟩,⟨Z772,Z1799,(R u84 Z2692 84),(R Z3976 u56 56)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4119,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1008 84),Z2061,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z453,Z1217,Z2347,Z3445⟩,⟨Z628,Z1565,Z2483,Z3896⟩,⟨Z796,Z1852,(R (R Z2777 u56 56) u62 62),(R Z4015 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z840 65),Z1905,Z2806⟩,⟨⟨(R u71 Z328 71),Z4142,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨Z500,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2377,Z3610⟩,⟨(R Z703 u94 94),(R Z1657 u95 95),Z2594,Z3943⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4073,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z902 84),(R u101 Z1939 101),Z2858⟩,⟨⟨(R u71 Z364 71),(R (R Z4163 u56 56) u62 62),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1127 u94 94),Z2260,(R Z3315 u124 124)⟩,⟨Z541,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2411,Z3691⟩,⟨(R u71 Z742 71),Z1754,Z2650,Z3963⟩⟩,⟨⟨⟨Z180,Z4105,Z180,Z180⟩,Z958,Z2029,Z2908⟩,⟨(R Z410 u137 137),(R u71 Z1174 71),(R Z2299 u173 173),Z3373⟩,⟨Z591,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2457 u44 44) u176 176),Z3794⟩,⟨Z776,Z1818,(R u37 Z2712 37),Z4001⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,(R u84 Z1019 84),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨Z458,Z1222,Z2358,Z3488⟩,⟨Z637,Z1571,Z2487,Z3908⟩,⟨Z800,Z1867,Z2784,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4059,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R u37 Z1909 37),(R Z2829 u56 56)⟩,⟨⟨Z334,Z4147,Z334,Z334⟩,Z1088,(R (R Z2217 u105 105) u123 123),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R Z514 u3 3),Z1341,Z2385,Z3644⟩,⟨(R u7 Z713 7),Z1712,(R (R Z2616 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1958,Z2890⟩,⟨(R u71 Z369 71),(R u7 Z1135 7),(R Z2270 u124 124),Z3321⟩,⟨(R (R Z567 u28 28) u140 140),(R u84 Z1437 84),Z2418,Z3704⟩,⟨Z758,Z1760,Z2674,Z3968⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4109,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z998 84),Z2049,(R u57 Z2923 57)⟩,⟨(R (R Z436 u89 89) u105 105),Z1196,(R (R Z2325 u105 105) u125 125),Z3385⟩,⟨Z595,Z1556,Z2462,Z3820⟩,⟨Z780,Z1830,(R u101 Z2729 101),Z4006⟩⟩,⟨⟨⟨Z291,(R Z4129 u62 62),Z291,Z291⟩,Z1023,Z2124,(R u122 Z3195 122)⟩,⟨Z467,(R u84 Z1226 84),Z2365,Z3503⟩,⟨(R Z647 u69 69),Z1606,(R u57 Z2499 57),Z3919⟩,⟨Z804,(R u37 Z1885 37),Z2791,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4046 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,(R u101 Z1892 101),Z2796⟩,⟨⟨(R u7 Z304 7),Z4134,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3226⟩,⟨Z481,(R u57 (R u26 Z1244 26) 57),Z2370,Z3524⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2560,Z3928⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4066,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z882 26),(R Z1931 u166 166),Z2837⟩,⟨⟨(R u7 Z340 7),Z4153,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1102 u30 30) u150 150),(R (R Z2222 u105 105) u123 123),Z3299⟩,⟨Z523,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2394,Z3663⟩,⟨(R u7 Z722 7),Z1732,(R (R Z2641 u113 113) u123 123),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4090,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z940 u3 3) u20 20),(R u101 (R u71 Z1988 71) 101),Z2897⟩,⟨(R u1 Z392 1),(R u7 Z1145 7),(R u37 Z2278 37),Z3327⟩,⟨Z573,(R (R Z1470 u30 30) u157 157),Z2430,Z3746⟩,⟨Z768,(R (R Z1787 u3 3) u33 33),Z2685,Z3973⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,(R u84 Z1004 84),Z2056,(R u57 Z2928 57)⟩,⟨Z447,Z1212,Z2340,Z3424⟩,⟨(R Z621 u5 5),Z1562,Z2478,Z3854⟩,⟨Z791,(R (R Z1844 u44 44) u164 164),Z2760,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),(R u101 Z1899 101),Z2800⟩,⟨⟨(R u71 Z320 71),Z4139,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z496,(R u57 Z1251 57),Z2374,Z3550⟩,⟨Z693,(R (R Z1654 u94 94) u95 95),(R (R Z2566 u58 58) u178 178),Z3938⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z891 84),(R u101 Z1936 101),Z2847⟩,⟨⟨(R u7 Z344 7),(R Z4158 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),Z2254,Z3306⟩,⟨Z535,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2406,Z3670⟩,⟨(R u71 Z733 71),Z1750,(R (R Z2646 u113 113) u123 123),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4100 u62 62),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z948 84),Z2011,Z2903⟩,⟨(R u1 Z401 1),(R u71 Z1165 71),(R u37 Z2287 37),Z3353⟩,⟨Z579,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2437,Z3754⟩,⟨Z773,Z1813,Z2700,(R Z3978 u62 62)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4120,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1010 84),(R u57 Z2067 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u26 Z454 26),(R u84 Z1219 84),(R Z2353 u62 62),Z3446⟩,⟨Z629,Z1566,Z2484,Z3898⟩,⟨Z797,Z1858,Z2780,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),(R u37 Z1906 37),Z2817⟩,⟨⟨(R u71 Z330 71),(R Z4143 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z503,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2380,Z3613⟩,⟨(R Z704 u94 94),(R Z1658 u94 94),Z2606,Z3944⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z903 84),(R u101 Z1940 101),Z2886⟩,⟨⟨(R u71 Z365 71),(R Z4164 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1128 u94 94),Z2262,Z3317⟩,⟨Z546,(R u84 Z1425 84),Z2412,Z3696⟩,⟨(R u71 Z746 71),Z1756,(R u60 Z2655 60),Z3964⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4106,(R u84 Z181 84),(R u84 Z181 84)⟩,Z961,(R Z2034 u56 56),Z2909⟩,⟨(R u65 Z415 65),(R Z1177 u95 95),(R u101 Z2304 101),Z3375⟩,⟨Z592,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩,⟨Z777,Z1819,(R u37 Z2714 37),Z4002⟩⟩,⟨⟨⟨Z288,(R Z4124 u56 56),Z288,Z288⟩,(R u84 Z1020 84),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨(R u26 Z459 26),Z1223,Z2359,Z3495⟩,⟨Z641,Z1572,(R u57 Z2490 57),Z3910⟩,⟨Z801,Z1868,Z2786,Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u26 Z869 26),(R u37 Z1910 37),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z336 7),Z4148,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1089,(R Z2218 u105 105),Z3292⟩,⟨(R Z515 u3 3),Z1353,Z2386,Z3645⟩,⟨(R u7 Z714 7),Z1724,(R (R Z2618 u59 59) u179 179),Z3949⟩⟩,⟨⟨⟨Z87,Z4080,Z87,Z87⟩,Z928,(R u37 (R u7 Z1962 7) 37),Z2891⟩,⟨(R u71 Z370 71),(R u7 Z1137 7),(R Z2272 u124 124),Z3322⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1443 u90 90) u124 124),Z2420,Z3706⟩,⟨Z759,Z1761,(R u84 Z2677 84),Z3969⟩⟩,⟨⟨⟨Z185,(R Z4110 u56 56),Z185,Z185⟩,(R u84 Z999 84),Z2051,(R u57 Z2924 57)⟩,⟨Z440,(R (R Z1205 u20 20) u56 56),Z2329,Z3386⟩,⟨Z596,Z1557,Z2463,Z3821⟩,⟨Z785,Z1831,(R u101 Z2736 101),Z4007⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,Z1028,Z2126,(R u122 Z3201 122)⟩,⟨Z470,(R u84 Z1227 84),Z2366,Z3505⟩,⟨(R Z651 u69 69),Z1614,(R u57 Z2503 57),Z3920⟩,⟨Z805,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2792,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4048 u62 62),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z814 1),(R u101 Z1895 101),Z2797⟩,⟨⟨(R u7 Z314 7),Z4135,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1053,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3227⟩,⟨Z484,(R u57 (R u26 Z1245 26) 57),Z2371,Z3545⟩,⟨(R (R Z676 u30 30) u142 142),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3930⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4067,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,(R u101 Z1932 101),Z2839⟩,⟨⟨(R u7 Z341 7),(R Z4154 u56 56),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,Z2250,Z3300⟩,⟨Z525,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2395,Z3665⟩,⟨(R u7 Z723 7),(R Z1734 u33 33),(R (R Z2642 u113 113) u123 123),Z3954⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R u84 Z944 84),(R u101 (R u71 Z1997 71) 101),Z2898⟩,⟨(R u1 Z395 1),(R u7 Z1146 7),(R u37 Z2281 37),Z3328⟩,⟨Z576,(R (R Z1471 u30 30) u157 157),Z2432,Z3750⟩,⟨Z770,(R (R Z1788 u3 3) u33 33),(R u84 Z2686 84),Z3974⟩⟩,⟨⟨⟨Z261,Z4116,Z261,Z261⟩,(R u84 Z1005 84),Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u26 Z450 26),(R u84 Z1213 84),Z2342,Z3425⟩,⟨(R Z623 u5 5),Z1563,Z2479,Z3866⟩,⟨Z794,Z1849,Z2772,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z825 1),(R u101 Z1901 101),Z2802⟩,⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,Z2185,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z497,(R u57 Z1253 57),Z2375,Z3551⟩,⟨(R Z699 u94 94),(R (R Z1655 u94 94) u95 95),(R (R Z2567 u58 58) u178 178),Z3939⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z894 84),(R u101 Z1937 101),Z2850⟩,⟨⟨(R Z360 u136 136),(R Z4160 u62 62),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1125,Z2256,Z3310⟩,⟨Z538,(R (R Z1391 u89 89) u123 123),Z2408,Z3689⟩,⟨(R u71 Z736 71),Z1751,Z2647,Z3959⟩⟩,⟨⟨⟨Z178,Z4102,Z178,Z178⟩,(R u84 Z950 84),Z2022,Z2906⟩,⟨(R u1 Z402 1),(R u71 Z1167 71),(R u37 Z2290 37),Z3359⟩,⟨Z581,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2439,Z3756⟩,⟨Z774,Z1814,(R u37 Z2703 37),Z3979⟩⟩,⟨⟨⟨Z284,Z4121,Z284,Z284⟩,(R u84 Z1017 84),(R u57 Z2070 57),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨(R u26 Z456 26),(R u84 Z1220 84),(R Z2354 u62 62),Z3469⟩,⟨Z631,Z1568,Z2485,Z3902⟩,⟨Z798,Z1865,Z2781,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R u37 Z1907 37),Z2821⟩,⟨⟨(R u71 Z332 71),(R Z4145 u62 62),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1075 u69 69),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z509,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2382,Z3632⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1692 65) 101),Z2613,Z3945⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4075 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z906 84),(R u101 Z1941 101),Z2888⟩,⟨⟨(R u71 Z367 71),(R Z4167 u62 62),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,Z2264,Z3318⟩,⟨Z547,Z1426,Z2414,Z3701⟩,⟨(R u71 Z749 71),Z1758,(R u60 Z2661 60),Z3965⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,Z969,(R Z2035 u56 56),Z2910⟩,⟨(R u65 Z418 65),Z1182,(R u101 Z2311 101),Z3382⟩,⟨Z593,Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨Z778,Z1822,(R u37 Z2716 37),Z4004⟩⟩,⟨⟨⟨Z289,(R Z4125 u56 56),Z289,Z289⟩,(R u84 Z1021 84),(R Z2086 u33 33),(R u57 Z3123 57)⟩,⟨(R u26 Z460 26),Z1224,Z2361,Z3500⟩,⟨Z644,Z1574,(R u57 Z2493 57),Z3914⟩,⟨Z802,Z1869,Z2788,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4061 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,(R u37 Z1911 37),Z2833⟩,⟨⟨(R u7 Z337 7),(R Z4149 u56 56),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1097 u30 30) u150 150),(R (R Z2219 u105 105) u123 123),Z3293⟩,⟨(R Z519 u3 3),Z1355,Z2388,Z3647⟩,⟨(R u7 Z716 7),Z1726,(R (R Z2619 u59 59) u179 179),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,(R u37 (R u7 Z1971 7) 37),Z2892⟩,⟨Z386,(R u7 Z1139 7),(R Z2273 u124 124),Z3323⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1447,Z2421,Z3742⟩,⟨Z761,Z1763,Z2679,Z3970⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4112 u62 62),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1000 84),Z2053,(R u57 Z2925 57)⟩,⟨(R u26 Z443 26),(R Z1206 u56 56),Z2330,Z3388⟩,⟨Z597,Z1558,Z2466,Z3823⟩,⟨Z787,(R (R Z1839 u44 44) u164 164),(R u101 Z2742 101),Z4008⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1044 u5 5),Z2135,(R (R Z3208 u94 94) u125 125)⟩,⟨Z473,Z1228,Z2367,Z3506⟩,⟨Z652,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2541,Z3922⟩,⟨Z806,(R u101 Z1889 101),Z2793,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z817 1),(R u101 Z1896 101),Z2798⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4136 u56 56),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1054,(R Z2165 u105 105),Z3231⟩,⟨(R Z490 u90 90),(R u57 Z1248 57),Z2372,Z3547⟩,⟨(R (R Z678 u30 30) u142 142),Z1651,(R (R Z2563 u58 58) u178 178),(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z884 26),(R u101 Z1933 101),Z2841⟩,⟨⟨(R u7 Z342 7),(R Z4156 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1109,Z2251,Z3304⟩,⟨Z526,(R (R Z1388 u89 89) u95 95),Z2401,Z3666⟩,⟨(R u7 Z725 7),(R Z1735 u33 33),(R Z2643 u113 113),Z3955⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,(R u84 Z945 84),(R u101 (R u71 Z1999 71) 101),Z2900⟩,⟨(R u1 Z396 1),(R u7 Z1148 7),(R u37 Z2284 37),Z3351⟩,⟨Z577,(R (R Z1472 u30 30) u157 157),Z2434,Z3752⟩,⟨Z771,(R (R Z1791 u3 3) u33 33),(R u84 Z2689 84),Z3975⟩⟩,⟨⟨⟨Z267,Z4118,Z267,Z267⟩,(R u84 Z1006 84),Z2059,(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u26 Z452 26),(R u84 Z1215 84),Z2344,Z3427⟩,⟨(R Z625 u5 5),Z1564,Z2482,Z3868⟩,⟨Z795,Z1850,(R Z2776 u56 56),(R Z4013 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z828 1),(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨(R u71 Z327 71),Z4141,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1064,Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z499,(R u57 Z1254 57),Z2376,Z3609⟩,⟨(R Z701 u94 94),(R (R Z1656 u94 94) u95 95),(R Z2590 u113 113),Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,(R u101 Z1938 101),Z2855⟩,⟨⟨(R u71 Z362 71),Z4161,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1126 u94 94),Z2258,(R Z3311 u124 124)⟩,⟨Z540,(R (R Z1392 u95 95) u123 123),Z2409,Z3690⟩,⟨(R u71 Z740 71),Z1753,(R u60 Z2649 60),Z3961⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4103,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z952 84),Z2026,Z2907⟩,⟨(R u1 Z405 1),(R u71 Z1171 71),(R u37 Z2291 37),Z3372⟩,⟨Z588,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨Z775,Z1817,(R u37 Z2710 37),Z4000⟩⟩,⟨⟨⟨Z285,Z4122,Z285,Z285⟩,(R u84 Z1018 84),(R u57 Z2074 57),(R u57 Z3116 57)⟩,⟨(R u26 Z457 26),(R u84 Z1221 84),Z2356,Z3472⟩,⟨Z635,Z1569,Z2486,Z3906⟩,⟨Z799,Z1866,Z2783,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1908 37),Z2824⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4146,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3262 u95 95) u123 123)⟩,⟨Z512,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2383,Z3633⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4077 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z915 u90 90),Z1957,Z2889⟩,⟨(R u71 Z368 71),(R u7 Z1132 7),Z2267,Z3319⟩,⟨Z548,(R u84 Z1428 84),Z2415,Z3703⟩,⟨(R Z754 u95 95),Z1759,(R (R Z2670 u20 20) u56 56),Z3967⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4108,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z997 84),Z2048,Z2911⟩,⟨(R u65 Z424 65),Z1184,(R u101 Z2317 101),Z3384⟩,⟨Z594,Z1555,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3818⟩,⟨Z779,Z1828,(R Z2722 u181 181),Z4005⟩⟩,⟨⟨⟨Z290,(R Z4128 u62 62),Z290,Z290⟩,(R u84 Z1022 84),Z2117,(R u57 Z3124 57)⟩,⟨Z462,(R u84 Z1225 84),Z2362,Z3501⟩,⟨(R Z646 u69 69),Z1579,(R u57 Z2497 57),Z3916⟩,⟨Z803,Z1870,Z2790,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4063 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z873 26),(R u37 Z1913 37),Z2834⟩,⟨⟨(R u7 Z338 7),(R Z4151 u62 62),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1098 u30 30) u150 150),(R (R Z2220 u105 105) u123 123),Z3294⟩,⟨Z520,Z1358,Z2389,Z3651⟩,⟨(R u7 Z719 7),Z1728,(R (R Z2620 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,(R u37 (R u7 Z1973 7) 37),Z2893⟩,⟨Z387,(R u7 Z1141 7),(R Z2275 u124 124),Z3324⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1468 u30 30) u157 157),Z2424,Z3743⟩,⟨Z764,Z1765,(R u84 Z2680 84),Z3971⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4113,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1001 84),Z2054,(R u57 Z2926 57)⟩,⟨Z444,(R u84 Z1209 84),Z2333,Z3390⟩,⟨Z598,Z1559,Z2468,Z3824⟩,⟨Z788,(R (R Z1842 u44 44) u164 164),(R (R Z2748 u113 113) u125 125),Z4009⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4132,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211⟩,⟨Z477,(R u57 (R u26 Z1239 26) 57),Z2368,Z3519⟩,⟨Z653,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2551,Z3924⟩,⟨Z808,(R u101 Z1890 101),Z2794,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
