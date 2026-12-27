import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s2475349 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10200973336) (lf 155653) (lf 155653)) (lf 55528088969251) (lf 14832738501) (lf 7047028777)) (node (node (lf 112711552966797) (lf 15301640244) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125925) (lf 52232641470487) (lf 811091)) (node (lf 30238247673875) (lf 16577405111) (lf 6510321755) (lf 141304291655872)) (node (lf 990879889489084556) (lf 55531042086981) (lf 9445746396616225063072) (lf 3293511))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 774711505958748292) (lf 53331750395977) (lf 4501501009324950700074)) (node (node (lf 1695903) (lf 13893107776) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 48934106603545) (lf 16443539668)) (node (lf 118208171532435) (lf 16845725851) (lf 123709890928845) (lf 3162383)) (node (lf 14966579351) (lf 8412670172895966150788) (lf 59930162520133) (lf 3211615))) (node (node (node (lf 1122439) (lf 11274838056) (lf 1122439) (lf 1122439)) (lf 127005338443943) (lf 5704933395) (lf 1957999)) (node (node (lf 11879587985) (lf 15033983072) (lf 11879587985) (lf 11879587985)) (lf 11879702701) (lf 5973286937) (lf 16577650871)) (node (lf 119307280507017) (lf 1499311) (lf 69825364418591) (lf 3178785)) (node (lf 87046201075363972919820304) (lf 3837319124235667931144) (lf 9003056068993060733092) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 14228488276) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 51133264076869) (lf 17248919785)) (node (node (lf 46730922074131) (lf 15302516836) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 1794139) (lf 893021)) (node (lf 14698127515) (lf 1153027619828400288) (lf 53332690051105) (lf 3326257)) (node (lf 123708011454609) (lf 1794255) (lf 9076870068535266394310) (lf 1105987)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 14832738445) (lf 15638257865)) (node (node (lf 139271) (lf 12214362166) (lf 139271) (lf 139271)) (lf 130303739076749) (lf 4353827965996922093590) (lf 2023669)) (node (lf 47832446984211) (lf 1107986675685179542) (lf 53332555767885) (lf 3219847)) (node (lf 6375612447) (lf 117111747322053) (lf 6778806307) (lf 3244363))) (node (node (node (lf 4630814725) (lf 10469629980) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 12396644407632502292496) (lf 1941613)) (node (node (lf 2214731785) (lf 125357211287616) (lf 2214731785) (lf 2214731785)) (lf 1433771) (lf 5973401673) (lf 974903)) (node (lf 7895918115861830975622) (lf 532509) (lf 1008927827197329612) (lf 3293455)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 57731139018789) (lf 3228003))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 14430150867) (lf 13503516619794991923246)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 123709622509769) (lf 1007723)) (node (lf 828750302635278472) (lf 2089119) (lf 140202833862875) (lf 3326241)) (node (lf 106113677910169) (lf 128106595147913) (lf 61029808365639) (lf 10470088732))) (node (node (node (lf 110511187435657) (lf 15436447846) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 396363501956268052) (lf 1153052362330144944)) (node (node (lf 29139004497941) (lf 17047347326) (lf 29139004497941) (lf 29139004497941)) (lf 3557187621) (lf 14967087323) (lf 572024230805094494)) (node (lf 981871590655615122) (lf 680003) (lf 436900846807679008) (lf 3309885)) (node (lf 3422855203) (lf 1925339) (lf 9076870068535266164902) (lf 1105999)))) (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 10773348927598900822020) (lf 647239) (lf 15638241449)) (node (node (lf 9961593105864873607174) (lf 116560447045686) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907596) (lf 9076798002144061571222) (lf 2056439)) (node (lf 84023517546408279781031942) (lf 106115288604825) (lf 53332555702301) (lf 3285391)) (node (lf 423355959239458838) (lf 125907571875973) (lf 15504023779) (lf 3178833))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 15101206729) (lf 15906726117)) (node (node (lf 5436088337) (lf 13423370312) (lf 5436088337) (lf 5436088337)) (lf 1958063) (lf 6510288981) (lf 7986798679)) (node (lf 18143619768341) (lf 1581231) (lf 1008927826794610844) (lf 3227925)) (node (lf 53328528777233) (lf 8486430125394151096454) (lf 468429893160960036) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 1409076) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 14430134419) (lf 17114718439)) (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (lf 12953460909) (lf 123709622493337) (lf 17114816747)) (node (lf 7969822190145161576584) (lf 1581121) (lf 140202833862815) (lf 3309861)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 4353927054535982596134) (lf 1409159))) (node (node (node (lf 7379382255801213173892) (lf 548916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234467) (lf 9003002018649834406084) (lf 1153051262549885104)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 14967070931) (lf 69826908110942)) (node (lf 6241361941) (lf 1728707) (lf 141302345490641) (lf 3195205)) (node (lf 3615787041520735256611) (lf 6241787981) (lf 57731273498697) (lf 15033491552)))) (node (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (lf 95119098552453) (lf 1695943) (lf 1925227)) (node (node (lf 1695889) (lf 12885450816) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 1777753) (lf 2056403)) (node (lf 100615985504407) (lf 105565532782744) (lf 105180088500219139439820828) (lf 3211529)) (node (lf 10671579287) (lf 8412670172896167502018) (lf 15504007331) (lf 3277139))) (node (node (node (lf 73735) (lf 11544100904) (lf 73735) (lf 73735)) (lf 96218610196643) (lf 8265082710607389065360) (lf 15906676909)) (node (node (lf 14026940557) (lf 14227767363) (lf 14026940557) (lf 14026940557)) (lf 1369121227842846736) (lf 5973385241) (lf 17114783959)) (node (lf 396334361072549896) (lf 12953510047) (lf 69825498701911) (lf 3227927)) (node (lf 53330676293657) (lf 40136939708425) (lf 130307497435301) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 1597612) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468400752277372964) (lf 48933972369429) (lf 131407411994799)) (node (node (lf 10403111059) (lf 14227767375) (lf 10403111059) (lf 10403111059)) (lf 11879653521) (lf 1008925627905638552) (lf 2056411)) (node (lf 87421711769747) (lf 17248559289) (lf 9371954918370892693662) (lf 3309863)) (node (lf 123708011454621) (lf 1695949) (lf 131407143526567) (lf 12214919222))) (node (node (node (lf 95117487743109) (lf 1695796) (lf 95117487743109) (lf 95117487743109)) (lf 1053937981860438178) (lf 1098999269653364932) (lf 974899)) (node (node (lf 83417800140907063963435012) (lf 126458870415456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 64874877435926) (lf 16846119067) (lf 17249067233)) (node (lf 121506840682637) (lf 55530505183301) (lf 8302034753247350751392) (lf 3162439)) (node (lf 15235080355) (lf 7315628109) (lf 57731273269289) (lf 17046757502))))) (node (node (node (node (node (lf 286725) (lf 100065759117336) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 15906480325) (lf 15638257893)) (node (node (lf 918820095555379332) (lf 15435874356) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739125901) (lf 52232641372183) (lf 811059)) (node (lf 47830433718291) (lf 12282290327) (lf 53332555816989) (lf 3162371)) (node (lf 120956816408716) (lf 55531042021381) (lf 1859683) (lf 3342663))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 1026913085091496068) (lf 53331750395921) (lf 16040960235)) (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (lf 1450159) (lf 53332287348809) (lf 1040503)) (node (lf 118209782145171) (lf 16778608794) (lf 123709890928797) (lf 3211535)) (node (lf 1826975) (lf 1630279) (lf 59930162520101) (lf 3244383))) (node (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 6107619411) (lf 69826438324327)) (node (node (lf 14027071633) (lf 15302418532) (lf 14027071633) (lf 14027071633)) (lf 106114751783081) (lf 123709622509781) (lf 1144050110474928310)) (node (lf 101715631349897) (lf 1499295) (lf 105784551419033653416149022) (lf 3244321)) (node (lf 88521357631641) (lf 3837319128084159971336) (lf 9003074083391570215076) (lf 10200743943))) (node (node (node (lf 110511187370117) (lf 14362706006) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 51132995510293) (lf 17248919761)) (node (node (lf 46731190509587) (lf 15435874383) (lf 46731190509587) (lf 46731190509587)) (lf 3557187603) (lf 6376104027) (lf 8188166236)) (node (lf 10671579283) (lf 1597507) (lf 53332689952801) (lf 3195197)) (node (lf 8265006124671624741008) (lf 1925327) (lf 9076870068535266394278) (lf 1597575)))) (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 8707854109071898083468) (lf 15638257833)) (node (node (lf 385041) (lf 13087719478) (lf 385041) (lf 385041)) (lf 792728653582860428) (lf 4353854988144777674774) (lf 2056437)) (node (lf 47832447049751) (lf 106115288719529) (lf 6510321749) (lf 3227907)) (node (lf 2080595991) (lf 125907840344261) (lf 7181492323) (lf 3260747))) (node (node (node (lf 9463472261) (lf 13892812828) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 15101206733) (lf 7315742821)) (node (node (lf 3288473609) (lf 126456722931776) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 48934106505241) (lf 8523800679)) (node (lf 7896026205551489900678) (lf 434205) (lf 1008927827197329564) (lf 3326223)) (node (lf 18143888220177) (lf 98531217821735768159698950) (lf 59930162274341) (lf 3342691))) (node (node (node (lf 22541666164741) (lf 117659019165736) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 14698586323) (lf 13503584176538449985582)) (node (node (lf 1543675923) (lf 13422420040) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 123709622509721) (lf 1007707)) (node (lf 972865490711134344) (lf 17114259631) (lf 123710025195679) (lf 3178789)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 61029808365607) (lf 11274616839))) (node (node (node (lf 110512261177481) (lf 17047060606) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 414377900465750036) (lf 1071986469257216176)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 3557187605) (lf 14832853203) (lf 69827176611950)) (node (lf 1286173) (lf 811075) (lf 436899747296051232) (lf 3326269)) (node (lf 2886000675) (lf 1053962173398220994) (lf 9076870067985174806694) (lf 1695879)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 778319) (lf 128108474212521)) (node (node (lf 1187975) (lf 117659958689846) (lf 1187975) (lf 1187975)) (lf 1062944631225090188) (lf 9076770979996205891734) (lf 2023651)) (node (lf 87421443301523) (lf 105565532897448) (lf 6510321693) (lf 3293443)) (node (lf 10805829787) (lf 125908377247941) (lf 15772459235) (lf 3211601))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 123709085524113) (lf 15906726061)) (node (node (lf 5436219409) (lf 1695811) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 53332287332377) (lf 7986798647)) (node (lf 13745439023113) (lf 1581215) (lf 1826911) (lf 3277077)) (node (lf 53330676293661) (lf 8486466157489704943750) (lf 486444291670442020) (lf 3244399))) (node (node (node (lf 40133852274697) (lf 12215222326) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 14698569875) (lf 16040911023)) (node (node (lf 3422740499) (lf 123158724870216) (lf 3422740499) (lf 3422740499)) (lf 11879686289) (lf 119311307448473) (lf 17114816731)) (node (lf 972878685320454280) (lf 4362477601) (lf 140202699612375) (lf 3326245)) (node (lf 123705863938201) (lf 8560262142083443753096) (lf 4353900032388126785574) (lf 425991))) (node (node (node (lf 7379454313395251101828) (lf 1597492) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204227498147) (lf 990910679573217476) (lf 1007735)) (node (node (lf 46731190509573) (lf 123159664394326) (lf 46731190509573) (lf 46731190509573)) (lf 30239992635415) (lf 16846151899) (lf 17249067247)) (node (lf 3394345040695296950284) (lf 1859779) (lf 123709890961617) (lf 3227973)) (node (lf 11208532131) (lf 7315529805) (lf 57731273498665) (lf 15301927012)))) (node (node (node (node (lf 873787397950718084) (lf 11544002588) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 1827023) (lf 7449976939)) (node (node (lf 1302663) (lf 13087801408) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 53332287348821) (lf 1859795)) (node (lf 118208171548823) (lf 1400987) (lf 123709890978005) (lf 3227913)) (node (lf 1302683) (lf 7822338331541218279556) (lf 15772442787) (lf 3342675))) (node (node (node (lf 188423) (lf 11274715176) (lf 188423) (lf 188423)) (lf 100616656707747) (lf 1728595) (lf 15906480301)) (node (node (lf 10805715081) (lf 14228676692) (lf 10805715081) (lf 10805715081)) (lf 1369129474381430800) (lf 6510288969) (lf 17114783927)) (node (lf 396334361072533512) (lf 17114341559) (lf 53332690001951) (lf 3277079)) (node (lf 53330676293649) (lf 44535120437257) (lf 9003074085041039229124) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 13423181896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468396903785332744) (lf 51132995625029) (lf 9372022478413690945710)) (node (node (lf 115459056910483) (lf 14228774996) (lf 115459056910483) (lf 115459056910483)) (lf 12953460881) (lf 977398781112287384) (lf 8255283293)) (node (lf 10671595675) (lf 17248559281) (lf 9371950412022486253726) (lf 3178801)) (node (lf 106113677861009) (lf 1679555) (lf 135805726941383) (lf 12885426183))) (node (node (node (lf 95118293082253) (lf 14227767348) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 1098999269854716100) (lf 1007715)) (node (node (lf 83418980732527781374738436) (lf 126459138850916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 531454995955236886) (lf 9224371956933029675162) (lf 17249067201)) (node (lf 87971467575436) (lf 55531042054213) (lf 9445746397716005191840) (lf 3211591)) (node (lf 1017906985415508131) (lf 14027432133) (lf 7047258185) (lf 85772107743256))))) (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 13758931085) (lf 128108608659657)) (node (node (lf 918828891648401540) (lf 17046683700) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390243469) (lf 4353854988144777773126) (lf 679987)) (node (lf 30238650343447) (lf 16577388695) (lf 6241869909) (lf 3187075)) (node (lf 120957017759884) (lf 97926090784102505085681668) (lf 6913040483) (lf 3162443))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 53331750363153) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 117660629778496) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 6510288983) (lf 974951)) (node (lf 118209782210711) (lf 4362510365) (lf 123709890863261) (lf 3244303)) (node (lf 1318945) (lf 56630687899719) (lf 59930430971973) (lf 3277151))) (node (node (node (lf 1368199) (lf 109962437656616) (lf 1368199) (lf 1368199)) (lf 100617059360931) (lf 5839151123) (lf 69826438324271)) (node (node (lf 14027202705) (lf 15435874371) (lf 14027202705) (lf 14027202705)) (lf 11879702697) (lf 119311441764553) (lf 2056315)) (node (lf 119309428072601) (lf 2089143) (lf 105785658223678075989245982) (lf 3277089)) (node (lf 106113677910173) (lf 3837319128084159954952) (lf 9003074085041038983332) (lf 10201653272))) (node (node (node (lf 110512261111941) (lf 15033794656) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 414379549934633028) (lf 17248886993)) (node (node (lf 46732801122323) (lf 15436734566) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 6241869907) (lf 2089087)) (node (lf 120407194820755) (lf 565315) (lf 436900847076180048) (lf 3244349)) (node (lf 1335331) (lf 1794243) (lf 8781695141208057757862) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 13892780056) (lf 1335429) (lf 1335429)) (lf 10773132748219717271556) (lf 1695823) (lf 128108608430249)) (node (node (lf 385031) (lf 109963377180726) (lf 385031) (lf 385031)) (lf 1062946280693907620) (lf 9076798002144061571270) (lf 2007267)) (node (lf 84022336846697872777953286) (lf 106115288719513) (lf 53332555767837) (lf 3252619)) (node (lf 6375596059) (lf 125908377215173) (lf 6913024035) (lf 3293515))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 123709085556881) (lf 7315693645)) (node (node (lf 5435957257) (lf 139650862661696) (lf 5435957257) (lf 5435957257)) (lf 1433767) (lf 5973401625) (lf 8523800663)) (node (lf 7896026205551422750854) (lf 173727132581916) (lf 1008927827197264028) (lf 3178773)) (node (lf 53328528777241) (lf 127008023060679) (lf 486445941139456068) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 123156577386536) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 14295916691) (lf 16040943847)) (node (node (lf 3422724115) (lf 13893173320) (lf 3422724115) (lf 3422724115)) (lf 11879686313) (lf 119311441666201) (lf 8523833451)) (node (lf 972878685320454294) (lf 17114259615) (lf 140202833862871) (lf 3227941)) (node (lf 123708011454623) (lf 8560226109437932765320) (lf 61029808136231) (lf 11275395112))) (node (node (node (lf 110512261243017) (lf 12214255668) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664867) (lf 414379549934518292) (lf 1153052362329948336)) (node (node (lf 29138736029701) (lf 123159530176596) (lf 29138736029701) (lf 29138736029701)) (lf 3557072917) (lf 16846135515) (lf 69827176611934)) (node (lf 2214830101) (lf 1614019) (lf 123710025212113) (lf 3350935)) (node (lf 6644097059) (lf 1679437) (lf 1908841) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 909391) (lf 15638012073)) (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 1062946280693858444) (lf 9076798002144061472918) (lf 2023635)) (node (lf 100615582834835) (lf 105565532897432) (lf 6241820749) (lf 3326211)) (node (lf 10805829783) (lf 125907840311429) (lf 15369789603) (lf 3342673))) (node (node (node (lf 882795696314450053) (lf 126454307012636) (lf 882795696314450053) (lf 882795696314450053)) (lf 88859811084653856798556166) (lf 14027399313) (lf 130307900350637)) (node (node (lf 9731940489) (lf 1597519) (lf 9731940489) (lf 9731940489)) (lf 35737416622121) (lf 5973385289) (lf 7986667575)) (node (lf 396334361072549908) (lf 2089153) (lf 53332690034775) (lf 3326229)) (node (lf 35736342700049) (lf 1646665) (lf 486445941139210276) (lf 3260783))) (node (node (node (lf 40134926016521) (lf 12886310976) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 8043744303020015894674) (lf 17114718383)) (node (node (lf 5570224147) (lf 125357748158536) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 123709622395033) (lf 2089211)) (node (lf 1269787) (lf 4362469408) (lf 122610245099679) (lf 3211559)) (node (lf 106113677893777) (lf 745549) (lf 131407277777095) (lf 1105972))) (node (node (node (lf 1207006482650996740) (lf 13422362676) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 15772000427) (lf 1098999269854716114) (lf 974947)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 30239925518358) (lf 14967070875) (lf 17114718431)) (node (lf 88521223397517) (lf 1613893) (lf 141302345474257) (lf 3260741)) (node (lf 11476967587) (lf 6241755205) (lf 7047274569) (lf 15435874311)))) (node (node (node (node (lf 1089541) (lf 10469408796) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 1958095) (lf 7315742819)) (node (node (lf 1433735) (lf 109964048269376) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 48934106603593) (lf 1126035163149254866)) (node (lf 118209782161559) (lf 2056363) (lf 123709890977949) (lf 3326217)) (node (lf 14966579355) (lf 8412634141899923931268) (lf 1876069) (lf 3277149))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 127004935774371) (lf 5839167571) (lf 130307497500845)) (node (node (lf 11879456905) (lf 14362001475) (lf 11879456905) (lf 11879456905)) (lf 97318524526761) (lf 53332287234073) (lf 16577781975)) (node (lf 119307817394327) (lf 17114341551) (lf 69825498701855) (lf 3326231)) (node (lf 87045020344130017658339344) (lf 3837319128084159971396) (lf 9003074085041039229092) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 1409103) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277372936) (lf 51132995624981) (lf 17248936169)) (node (node (lf 15944596496403) (lf 14362992726) (lf 15944596496403) (lf 15944596496403)) (lf 7084346957107568115856) (lf 1008925627905540248) (lf 1007725)) (node (lf 10537361555) (lf 17248559265) (lf 1843297) (lf 3211569)) (node (lf 123705863905425) (lf 1794253) (lf 135805726941351) (lf 12886007872))) (node (node (node (lf 112711552868493) (lf 14362001460) (lf 112711552868493) (lf 112711552868493)) (lf 97318390292621) (lf 1761367) (lf 1007699)) (node (node (lf 83418980840616371454885892) (lf 139653278580836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 64874877337622) (lf 1810525) (lf 141304358772929)) (node (lf 990879889489084556) (lf 46734143692805) (lf 9445746397716005126304) (lf 3227975)) (node (lf 1351717) (lf 14832771277) (lf 7047258153) (lf 92369177608216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 15906611405) (lf 128108608659625)) (node (node (lf 918828892453707908) (lf 105565330604086) (lf 918828892453707908) (lf 918828892453707908)) (lf 130304007577741) (lf 4353854988144777773078) (lf 549504032302579762)) (node (lf 47832447000599) (lf 135801968320663) (lf 51133398294557) (lf 3195139)) (node (lf 2214846487) (lf 97926681079912863791333380) (lf 7181475939) (lf 3195211))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 12396576851988690042896) (lf 9224444023324234498218)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 53332287348761) (lf 974935)) (node (lf 6715326495144419672198) (lf 532533) (lf 121510330736797) (lf 3260687)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 59930430971941) (lf 3318163))) (node (node (node (lf 1630343) (lf 13892911144) (lf 1630343) (lf 1630343)) (lf 127005338427555) (lf 102157552558725185994768402) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 119311441764505) (lf 1040507)) (node (lf 119309428007049) (lf 2089135) (lf 123710025195735) (lf 3293473)) (node (lf 123705863954589) (lf 114912455614601) (lf 1892455) (lf 10469212167))) (node (node (node (lf 92919001391241) (lf 15302230116) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 414379549934632980) (lf 1153052362330144976)) (node (node (lf 15944596496389) (lf 17046683727) (lf 15944596496389) (lf 15944596496389)) (lf 3691405331) (lf 6376087579) (lf 69827243663455)) (node (lf 14698111123) (lf 581699) (lf 436900847076180000) (lf 3277117)) (node (lf 2617548835) (lf 1925315) (lf 9076843046387410583718) (lf 1695751)))) (node (node (node (node (lf 1597573) (lf 116558433779736) (lf 1597573) (lf 1597573)) (lf 10773348921001831055364) (lf 663631) (lf 15638241481)) (node (node (lf 385055) (lf 13893025846) (lf 385055) (lf 385055)) (lf 8707655931444491223180) (lf 8191327264458147414166) (lf 2007251)) (node (lf 84023517438318590189256710) (lf 101717107875993) (lf 6510321741) (lf 3260675)) (node (lf 6375596055) (lf 117111478853765) (lf 106993846205060452603936802) (lf 3342667))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 14027432081) (lf 1639370194860933196)) (node (node (lf 3288604689) (lf 13422362691) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 53332287332425) (lf 8523800631)) (node (lf 1253401) (lf 1581239) (lf 995415378645057692) (lf 3195157)) (node (lf 35736342732817) (lf 7896134315035445444742) (lf 486445941139456036) (lf 3244397))) (node (node (node (lf 40134925950981) (lf 126455112319016) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707362447494) (lf 14698602707) (lf 17114718443)) (node (node (lf 5570207763) (lf 116561655005256) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 123709622493385) (lf 8523833435)) (node (lf 972878684850667656) (lf 1144019870683611294) (lf 123710025162911) (lf 3260709)) (node (lf 88521223381137) (lf 8560262138234951729288) (lf 4353927054535982596166) (lf 1409031))) (node (node (node (lf 6198790635083801870468) (lf 12885426228) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745468587) (lf 119311307530437) (lf 1153052362061512880)) (node (node (lf 46730922074117) (lf 125358553464916) (lf 46730922074117) (lf 46730922074117)) (lf 29140413874196) (lf 14832853147) (lf 69827176546398)) (node (lf 6241394717) (lf 1630403) (lf 123710025179345) (lf 3178821)) (node (lf 3422904355) (lf 5436448837) (lf 7047274597) (lf 14362402902)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 125905692565667) (lf 1712335) (lf 1049465172316979368)) (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 9076798001593970114710) (lf 2056419)) (node (lf 118207768879251) (lf 101717040758936) (lf 6241820701) (lf 3350935)) (node (lf 1319071) (lf 125908377182341) (lf 15772475619) (lf 3227987))) (node (node (node (lf 1105927) (lf 139648446742556) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 15101206673) (lf 15906676941)) (node (node (lf 10805715085) (lf 1695939) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 48933972287513) (lf 17114783975)) (node (lf 396330512580509704) (lf 12953510063) (lf 69825498701915) (lf 3211543)) (node (lf 53328528744465) (lf 44535120453701) (lf 134706081079493) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 1409091) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 1744981) (lf 140203773485287)) (node (node (lf 3025491222364862709779) (lf 126457259802696) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460905) (lf 1008925627905638600) (lf 2056427)) (node (lf 1270064574955216914) (lf 12953526449) (lf 9371954918371161129118) (lf 3227943)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 131407143526599) (lf 12214255623))) (node (node (node (lf 86321394720901) (lf 647220) (lf 86321394720901) (lf 86321394720901)) (lf 15771984035) (lf 1098997070630109380) (lf 974931)) (node (node (lf 46732801122309) (lf 139652339056726) (lf 46732801122309) (lf 46732801122309)) (lf 64874877435942) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 121506572230797) (lf 46734412161093) (lf 9445746397716005191888) (lf 3342661)) (node (lf 11476983971) (lf 7315497029) (lf 7047274537) (lf 15436144742)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 1712209) (lf 7449960547)) (node (node (lf 1433759) (lf 12885549120) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 5973401685) (lf 16443547861)) (node (lf 100615985488019) (lf 2056347) (lf 121510733455517) (lf 3195149)) (node (lf 1302679) (lf 8412670170696942895236) (lf 57731139264549) (lf 3162463))) (node (node (node (lf 581639) (lf 105564391079976) (lf 581639) (lf 581639)) (lf 100617059377319) (lf 6107603027) (lf 1067481769849749676)) (node (node (lf 14026940553) (lf 14362894422) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 6510288921) (lf 16577781943)) (node (lf 101715094462601) (lf 17114341535) (lf 69825364451415) (lf 3195163)) (node (lf 87046200935750735069642768) (lf 3246987285079943315464) (lf 8707908163813707907236) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 1695916) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277356552) (lf 46734814781461) (lf 16040927441)) (node (node (lf 29138736029715) (lf 15034081376) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 1008925627771322520) (lf 1007709)) (node (lf 120407060603027) (lf 141300197695649) (lf 53332690051161) (lf 3309873)) (node (lf 123708011454617) (lf 1925325) (lf 131407143297191) (lf 1597447))) (node (node (node (lf 95118293049477) (lf 15033172020) (lf 95118293049477) (lf 95118293049477)) (lf 130304007577771) (lf 52232775720983) (lf 1007667)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 531454995955236886) (lf 53332555817045) (lf 17248821441)) (node (lf 120957017759898) (lf 55530236715013) (lf 9445746397715736690848) (lf 3260743)) (node (lf 29139809902627) (lf 15906513101) (lf 57731139051561) (lf 11543969816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b2480c38d08e1 0x2042476c8eb094a 0x234a481c4a5097e 0x2342482c8f30952) (w 0x241648284a50976 0x241e243868505f1 0xbda484c10b0a76 0x8bc2e8890b8d06)) (q (w 0x1c113810c921b 0x1c2438687070e72 0x6a384c7230e4a 0x90c13443e787ce) (w 0x71c052490f8c16 0xc6c148491183ae 0x1c843df875a9227 0x1c523adc0910572))) (q (q (w 0x94248ac0070e2e 0x245e134826b03e6 0xf5c38587bd0f11 0x3fc17c4919800e) (w 0x1c386870a9237 0x1c1c3e087228e1b 0x1a7248ec0070122 0x18e42de491f88a6)) (q (w 0x2436359890c9243 0xb5c0528067122d 0xbda48bc311067e 0x7840524923845e) (w 0x7dc1284925839a 0x24a603d80c6924f 0x1caa495c5130acd 0x1e0c38bc0910e2e)))) (q (q (q (w 0x24b603d82948e57 0x245a497c0490271 0x17dc46b49178676 0x24ce0ee80a49263) (w 0x11d249ac32710e9 0x11242464937889a 0x24ee25688d09273 0x24f6292851d07d5)) (q (w 0xb4c14a80b90ce1 0x8bc2e8493f8c72 0x250e0cd84fa9283 0x1ba24a2c5910bc5) (w 0x14e42b349478a66 0x66406c81269293 0x164430385e2824f 0x14340d985669297))) (q (q (w 0x253e2248492929b 0x11be34d846f0b81 0x4a6184819f0251 0xf5c39187c10f0d) (w 0x134c0a749518122 0x211430888d492a7 0x255e307888092ab 0x11b24acc2d70cd1)) (q (w 0x113406d495b8962 0x1fb446d80a492bb 0x16142f785b092bf 0x258e21883d092c3) (w 0x21ba45dc8bb0035 0x14344ad49658622 0x86c309826492b7 0xb3416b885492cf))))) (q (q (q (q (w 0x1cfe3e0873e92d3 0xb4421886ff0ce1 0x10f4234496b8c72 0x11da4b7c49f12db) (w 0x77c0a549718d36 0xf3c1fd83a092e7 0x112c23a497587a2 0x25e616180a492ef)) (q (w 0xa8c4bdc1970149 0x25fe19980a492fb 0x105c20c83a10799 0xbda4c0c3d9116e) (w 0x2616354898385be 0x261e1b6836f079d 0xb7c17749898036 0x26364b4826a9317))) (q (q (w 0x9924c7c23b0611 0xe342e042398472 0x1af424949918d3e 0x1edc3bf4993875a) (w 0x265627d83ea8eff 0x16ea4cbc24304cd 0x85413349998b22 0x267615480a49337)) (q (w 0x267e166821b04d5 0x9aa4d0c2710519 0x2924d1c26903e6 0x16024d2c33d067e) (w 0x11d24d3c43109aa 0xaf405249a98d36 0xc8c0cb899c9357 0x26b629c86ec933b)))) (q (q (q (w 0x52a4bfc33112fd 0x9c419149af83a6 0xd1c1a480a49363 0x26d63c383d69367) (w 0x2924dbc15d12b9 0xeb424b49b984de 0x26f61c685ba9377 0xb0e16182ad04d1)) (q (w 0xd044dfc3430149 0x270e31482909383 0x229a4e2c4d5135d 0x27024e3c1d103a6) (w 0x19fc37649c980f6 0x19cc37749cb8cf2 0x2d403846ef8de2 0x98c132830f0056))) (q (q (w 0xf0405683bc8de3 0x273e21e8486939b 0x27460ce84f50aad 0x274e30d861f0b59) (w 0x275605580a906a9 0x16b24ebc5850b5d 0xf5a22dc68708b6 0x1dba382c7050f0a)) (q (w 0x3dc1c387850f7e 0x1b24233846507ae 0x2766371867d0d96 0xa9606082a50149) (w 0xb1e16d82c70149 0x276e031838f079d 0x277631885930b75 0x1232162c2c50149)))))) (q (q (q (q (q (w 0x17824efc547089e 0x17024f0c64d0b2e 0x278e34f821d072e 0x16441c686050b81) (w 0x279e1c9847093cb 0x27a610f82170035 0x3ec38187bf0e59 0x30405240fb800e)) (q (w 0x8bc2fc825a8e5b 0x17cc117825893d7 0xec01e82fa93db 0x27c6303826293df) (w 0x179a491c6b31245 0x164435e83ad0c0a 0x27d608e814c93e7 0x16ba499c1cb1265))) (q (q (w 0x27a42df49f78cf6 0x130409b49f98c72 0x8bc2e949fb80ae 0x27fe040829493fb) (w 0x1e2a500c2250ba5 0x1e74388c3d70e22 0x1e761c985c28f17 0x11a2501c6150ce1)) (q (w 0x181c2de4a0581e2 0x1a2c30985bc940f 0x7440c24a098d2e 0x283602b813a9417) (w 0x6b45064a0f896e 0x12bc1bd846c941b 0x16c434084689423 0x28562868a109427)))) (q (q (q (w 0x16b250bc11d0925 0x10f42324a198b0a 0x28763c483d69437 0xc2250fc6a9112d) (w 0xe8c2f04a218246 0x28960758a0c9447 0x119a513c6030b79 0x45c06d4a29887a)) (q (w 0x28b608e814e9457 0x242517c5850b9d 0x12f450647238e46 0x28c6320866c941b) (w 0xf0a519c1ad0ad5 0xafc0524a358906 0xe942e942bf859e 0x41c35a82f8946f))) (q (q (w 0x1b5c36c83ea9473 0x28f6112825c9477 0x28fe177868508cd 0x1b8c1ba86290b85) (w 0xdec50c4a4188da 0x290e103898a9433 0x291608281011239 0x2904523c67d08cd)) (q (w 0x17842cb83ea9483 0x119a524c3ad13be 0x163448c4a4b8a16 0x1b41e74a4d8b16) (w 0x29461bd8468949f 0x982529c43d093a 0x4ec177804903fa 0x11cc347847a94ab))))) (q (q (q (q (w 0x11ee078813a88e7 0xa2a52bc3271109 0x1a6c2f54a598552 0x2976197831694b7) (w 0x25ea52fc6410cdd 0x22b24bdc309055a 0x10941e14a61864e 0x299634a847094c7)) (q (w 0x20da533c2df05f5 0x1e3c1eb4a698656 0x11cc22484dc94d7 0x113c2ab4a6d88f2) (w 0x14a2537c493092a 0x5fc0bd84eb0812 0x1b8c17689f694e3 0x1c6a4fbc50b1496))) (q (q (w 0x1b4134471b8f7a 0x29d63de877294e7 0x1c0e3df8703000d 0x29de36586c907ad) (w 0x272453cc1cf0309 0x1ec53c49c99382 0x29ee36386ec94f3 0x29f617b867f0dc5)) (q (w 0x29fe16c806b04d1 0x1a3412086530bc5 0x5740bf4a818d12 0x84c10c8a838036) (w 0x2a1e13881fa950b 0x2a2610982710515 0x2a2e2c885930cb5 0x2a3607f85330921)))) (q (q (q (w 0xa3413782750cb5 0x2a3e45088550c72 0x14ae29883dd0a55 0x16ea298c6031289) (w 0xfa429449458c1e 0xf6c1f285289523 0x2a5621e84889527 0x17162e2868d0b7d)) (q (w 0x19ba54bc67d08c9 0x52254cc41d082e 0x19c0634a9b8082 0x10f41d28488953b) (w 0x2a8608d80a4953f 0xd2e1a5834d0149 0x1f924bcc2d512f1 0x2112551c7cd0c02))) (q (q (w 0xdbc1e549319262 0x17d44274aa586da 0x17a2498c9310c02 0x292553c045008e) (w 0xf2a19bc339066e 0x1252554c40107fa 0x15b421986591542 0x2aa41e88a4907d6)) (q (w 0x135435e83ad13be 0x13ac274848c8adb 0xeb455485290cb3 0x1baa4efc4cd0d7a) (w 0x3fc0a44a498c82 0x77c2954aa18912 0x188c1f54aab83a2 0x2ab63378671080e))))))) (q (q (q (q (q (q (w 0x27d6266830d13e9 0x205c47b88971556 0x205e35186a70d52 0x16fa44bc6110b89) (w 0x1242557c401080e 0x1be45474ab1823a 0x86c31c86710cd6 0x17bc4b488a90862)) (q (w 0x2014036856d1156 0x127c25c88a7114a 0x1f74450889b0962 0x249a547c5ed10aa) (w 0x86c4b3828d04de 0x22ac2f789691152 0x277a4b3c8550fba 0x86c2df456d8ada))) (q (q (w 0xdd42d285831152 0x229421e84650d0e 0x1b8c31489670ada 0x226c27e84570d8e) (w 0x17b442a87dd1142 0x169603688870d52 0x16fe10d85910b7d 0x194433584351365)) (q (w 0x17b43ee88a112d2 0x73c03d8a9c9567 0xd1c1a48663014a 0x18cc1f584e90dee) (w 0x228444d89690ca2 0x1adc36a88550fba 0x3d44108ab3080e 0x15b4452843d08ce)))) (q (q (q (w 0x228444d84fd08ae 0x15b603685ed0fba 0x17bc454863912cd 0x1694456856d1156) (w 0x2a3c16f885500da 0x18a42e2456d910e 0xdd445486e30b4b 0x11b40fe85a90cfa)) (q (w 0x2014078898b08ce 0x2a3c2f684fd0ada 0x15d437b456d910e 0x1b41f583d30c46) (w 0x201428e86b90a9a 0x127c25c88a7114a 0xdd423384990962 0x16bc2d688ad05da))) (q (q (w 0x19ec33e86c71042 0x13f4371832b0d8a 0x101c31488a11136 0x18e445445758c2a) (w 0x12422bac8550aea 0x133435c801b022e 0x10f419188a504e2 0x17141ba839108ca)) (q (w 0x1b543ee889b0436 0x1a0422f85b08b53 0x1b162d086868cc7 0x198c4fb84650dba) (w 0x13a42d4496785da 0x1194294843b09de 0x86c2e283750802 0x1b8a2d4c45709fa))))) (q (q (q (q (w 0x119c2d589f78cfa 0xb7c4b3898b08da 0x11b24b3c4b10d52 0x16a41ba880501e2) (w 0x259c454821b0b8a 0x15d442a88a70962 0x246c4e245a989fa 0x2a3e16f80f51042)) (q (w 0xa4c559c1770645 0x149428e83eb04ea 0x262c19581fd1042 0x2a3a55ac8a11136) (w 0x2a3e078880500da 0x215436a85a9156a 0x36a2d4c6a90aea 0x9c41a7801b033e))) (q (q (w 0x10ec277832304de 0x10041c884650a52 0x86c2e28a0906ea 0x229c25889671152) (w 0x1f7444d8457151e 0x15b42d4857510aa 0x16a644386a909fa 0x22a4504c3750b89)) (q (w 0x7f4258896708da 0x1b5c1f54a8f9316 0x2ad4292851d156f 0x20842d48a8f114e) (w 0x228444d84fd0656 0x221c2b6857510aa 0x100455b456d8c2a 0x1a2c27688a90b86)))) (q (q (q (w 0x2ad40fe82070d2e 0x2154450889b1316 0x16a610382ee8aeb 0x21542ba86391152) (w 0x1db43bb457585be 0x1c1fb8715070e 0x119c33e84410dc6 0x262c0ff820508da)) (q (w 0x15d445384b112ce 0x22643ed83b509fa 0x1ef43d7862e8aeb 0x1a1c1c3861d0ee6) (w 0x53a22fc45f07ee 0xbec12d80ff0092 0x8bc4f988aa8ee7 0x22942668773044a))) (q (q (w 0x1b7422f8465087a 0x22641da84fd05da 0x201407b82df0d52 0x12c4454857501e2) (w 0x5ec03d89b288bf 0x13bc1f7856b034a 0x1b1c2948465115a 0x276437183ed0cfa)) (q (w 0x115c45384b108be 0x227c44c83b509fa 0x208442a87dd1142 0xbe222fc57501ea) (w 0x1dce16f86dd8d52 0x27660a6877781fe 0x208422f84d503a6 0x15d4078880501ea)))))) (q (q (q (q (q (w 0x271c26a89d888bf 0x201422f8967114e 0x15d407a80f11042 0x9cc313445f89fa) (w 0xe442de801b0d16 0x15d631c89f913d2 0x1a442de827b0c4d 0x5412685e30d12)) (q (w 0x193433582c10aea 0x18e429483eb0862 0xb04126427b8b22 0x229a2bac66b0bc6) (w 0x208429284850a72 0xe8c21e849f0656 0x9344f985e7114a 0x15d43288653115a))) (q (q (w 0x2abc2dd82170d12 0x1aa43ee840107fa 0x164442a86390bda 0x17f445485f71156) (w 0x20fc443831308be 0x127c23245758ada 0x3fc17d49d9887a 0x27cc1d68225092e)) (q (w 0xdd434489d9114a 0x164435485c50b7a 0x1aa448d80da93f3 0x13a44fc89e905be) (w 0x15d413d84eb09de 0x228444d84fd08ae 0x22ac2f682df0fba 0x17f445486390bee)))) (q (q (q (w 0x20fc443831308be 0xf4213dc8550ada 0xc441b0445f8092 0x15fc26a83168adb) (w 0x20ac30a81d906c2 0x10c4168841b1532 0x15d40b5852e8aeb 0x207a2bac3d907c2)) (q (w 0x27143e2491b8656 0x271602180410f92 0x1eba4fcc32b1035 0x3dc317838714ea) (w 0x1a1c23383f70b42 0x1bb2547c43d13b2 0x13242bf8aaf8a66 0x1b8c30c8a8f10c6))) (q (q (w 0xcac40d81d9127a 0x10c437f83b509fa 0x1b1c42f885910ae 0x11643434a8f8d46) (w 0x219c10385851316 0x1824307883910d2 0x153c1638aad0c2a 0x1ffc555857f09d2)) (q (w 0x126424f84b910c6 0x1b1c35182df151e 0x21643e8885f10a6 0x10c437f845710d6) (w 0x176434e4459866a 0x99427584ed0bba 0x31c03d82890a5e 0x25c0f0806b0cb6))))) (q (q (q (q (w 0xe841e945d9880e 0x176c34e45dd954a 0xecc27584ed0bae 0x19bc1b78047155a) (w 0xe861b683a089d7 0x13241d084eb0799 0x101c22b86a10bba 0x13ae21886150ce2)) (q (w 0x1764275800912fd 0x19bc4b586a10c66 0xb442ba86150ce2 0x13ae22b86ff0862) (w 0x1764275804112fd 0x19c433786a10c66 0xb44218861512d6 0x13ae22b86ff0aea))) (q (q (w 0x31c204807b0a5d 0x29ec3fc897e89db 0x14cc27484ed0baf 0x2aac26a88170afe) (w 0xb4421886ff025e 0x17660f0836089db 0xd822edc63b0cd9 0x25fa2eec2d10dfe)) (q (w 0x17740ec832b0f92 0xb4437f83170bb2 0x1a429985d68bb3 0x135427688170afe) (w 0x13ac2ec812f1556 0x10c419a84590aea 0x5ea22cc4570dfe 0x36405284eb80f6)))) (q (q (q (w 0x260400d8149033e 0x13b630a899f0432 0x205c276898310a5 0x1141b082c30df6) (w 0x9a413589a3044a 0x14ac16b86150622 0xb0e555812f1526 0x1fba276c4351251)) (q (w 0x25fc3fc87f10a72 0x15d619a88170bae 0x17661ec83e10a51 0x4bc2ec84cd0ae9) (w 0x14ac55582d109da 0x23ca2bac45708b2 0x248a2eec4b1093e 0x18244ef481785be))) (q (q (w 0x115c2ec897e91e7 0x25ae20385289253 0x8bc17d80ff0295 0x14ac27689289303) (w 0x277e22b8aab05a2 0x15d44ef80430295 0x15d622b84591556 0x21ac4efc53914f5)) (q (w 0x26044344a8f866a 0xb7c22b84cd11e6 0x2a3c43148f38d52 0x219441c86a911e6) (w 0x1164161857510a6 0x11b2161c4571556 0x81c43345759412 0x26060ad817a91e7)))))))) (q (q (q (q (q (q (q (w 0xb0c02080691251 0x12e440942c388b2 0x1a8c50f48138962 0xb440ea84ec9253) (w 0x3c40fe898a943f 0x1143ec87c504ca 0x2822552c61512fe 0x1fcc23686390c1e)) (q (w 0x3c44c581fd040e 0x25fc3ec87c50f9a 0x28261688813154a 0x28fa552c6290dc5) (w 0x18a414a4aad83fa 0x282255ac6e303fa 0x176429584fd143e 0x282622c82c308ae))) (q (q (w 0x16ac433860f0b89 0x19f41ba86e30c52 0x262c0fe846708da 0x204c42987ff01e2) (w 0x13bc4b58912956f 0xb440ea807b02f6 0x2adc4b5c4570a56 0x25fc27e84590586)) (q (w 0x282402084570bb2 0x13f422c82c3156e 0x116624185d28587 0x52a393c7b70e4d) (w 0x14ba504c0ff0092 0x1252297c3d907c2 0x25fa55bc6bd075a 0x125255cc4570a5e)))) (q (q (q (w 0x2a92247c48f0d2a 0x119c0fe828d0cfa 0x12560788a3f04ea 0x1fea55dc2cf12fd) (w 0x9ea55ec4b90656 0x259c454427b8586 0x2afe2f686110587 0x2b0637586410cd1)) (q (w 0x5ea561c8ad0e02 0x29403d8ac59226 0x1f745618349068e 0x2b2629585d9158f) (w 0x73c0e189b90521 0x18a456489b982f2 0x1f742ec84fd0dc6 0x86c2e24ac98a56))) (q (q (w 0xdec4548acb8c72 0x2b2433e846506ea 0x13f425a86a9157e 0x22aa564c8a708ae) (w 0x18e456389230c06 0x29f2563c52b0bb2 0x1eb4003862f044e 0x1e143de87bf0e16)) (q (w 0x3941bb8a770f12 0x1b24525846501ee 0x18e44dc8ac70cfa 0x20fc30089671152) (w 0x22643ed85d91592 0x1aa416f87dd113e 0x14ac45384fd096a 0x1af42f1478988ae))))) (q (q (q (q (w 0x180c45286411373 0x29ec29c86eb0b22 0x22b445582250d8e 0xd24454892305ee) (w 0x20fc052860112ce 0x1e244b482d30582 0x1aa416f87dd0bb2 0x1e2622b88a709fa)) (q (w 0x1d0639087bf0e81 0x36a53bc091037a 0x9c400d80a50242 0x1ec0bb807f04de) (w 0x17645498295051a 0x2912090c4570a56 0x11ec12e81b70456 0x20fc02b89fb03fe))) (q (q (w 0x17b409082b312d2 0x1b8c45286290b8a 0x19f421e837506fa 0x11b445481fd0876) (w 0x3c4508898b1496 0x229c25a8789100a 0x227c3ee8887113a 0x9ec27e87db1132)) (q (w 0x29407f8a9a8243 0xccc198896b05f2 0x115c16f8aab0bb2 0x17f42fd884482ef) (w 0x25ac4bf478992ce 0x2a9a4b5c4570bb2 0x1bac30186bd0c82 0xcd449187f90fee)))) (q (q (q (w 0x52c26b87cd05be 0x115c55580430082 0xc443f887890fe6 0x5de4b584fd02ee) (w 0x1fe20f8c22703e1 0x25ac0bb86c7066a 0x12d425888d282ef 0x25ac0bb87d88f13)) (q (w 0x155a0bbc12104f6 0x123c24984e90d72 0x292c21d843d0fde 0x26c3f887c501e2) (w 0x137c4b58043008e 0x48422b85d902ee 0x17aa0bbc27b0f12 0x27ea469c5910d7a))) (q (q (w 0x17ec4b3496b81fe 0x15941db848494fb 0x1d063a08090876f 0x5dc49483350241) (w 0x19c11282688243 0xc444bf861105ee 0x190435e853082ef 0x1bac431822510d2)) (q (w 0x1b1c54782f71246 0x174430d83d68a63 0x1db4434878f045e 0x1c2e287150c06) (w 0x110421f837506ee 0x7f410281ff0d02 0x1f3c4c58a4b08da 0x219c354885d10ae)))))) (q (q (q (q (q (w 0x1c56300862914fa 0x29f443382df0a61 0x13f443286a910aa 0x17640bb883910b6) (w 0x219c16f86a90fa2 0x115c42a885b14fa 0x14c643284fd10d6 0x17643c7c333058d)) (q (w 0x215429884570fa2 0x217619a88548a63 0x1c5441c45318a62 0x1b8c31485c50c22) (w 0x29f44338a4b0cfa 0xdd44c581fd10b6 0x214c3ff80f108da 0x214c298878910ca))) (q (q (w 0x48613d84fd0242 0xdec298c66308c9 0x5744f488a90bf6 0x226c0fe8a3f02f6) (w 0xa4a38ac4b50fba 0x1b5c55987150c66 0x208449e81d304ea 0x226c450889d0656)) (q (w 0x1c56090827b09fa 0x18cc11180191279 0x17418d89130516 0x10dc03d80c702f6) (w 0x1bfc1b0831112fe 0x105c336478985a2 0x2b1403d897f083a 0x1b1c4744a7d85a2)))) (q (q (q (w 0x18a431c86e30f12 0x1bfc19a84fd14fa 0x19b23c4c4571556 0x1b8c3208a8f8c52) (w 0x20dc21b86c70dd6 0x13f419587891572 0xb4437f83350d52 0x19042b9866c8f13)) (q (w 0x1b1c37586330296 0x1043e487f9127a 0x3fc3c487e30fd6 0xb4437f833505f2) (w 0xcac16f84571556 0x18d447e45738d52 0x1194464837b127a 0x18a4371867d0d8e))) (q (q (w 0x2acc148478989fa 0x24f413a86d711fb 0x1c2638480909527 0xee411584890216) (w 0xbb412f825900aa 0x2764514837d01ca 0x1aa416f89ef087a 0x150429f89509537)) (q (w 0x110421f8918954f 0x28fc233820503fe 0x1c542b981209573 0x24f43198a928ae7) (w 0x1f6455d888f1116 0x15cc563c91b111e 0xa4a2b9c1210e2a 0x7f4559867d154a))))) (q (q (q (q (w 0x28fc13a86d708ce 0x3c41958821127a 0x228444e8805096a 0x48413d84fd1136) (w 0xcd43c447158ae6 0x12d40ec86ff14fa 0x1f1424a893c8f13 0x12d427e87890fc6)) (q (w 0x11b41bb8ab8892b 0x1f1449e80f10c32 0x1f343f187e90fc2 0x13f424a82c91576) (w 0x1aa416f84b513de 0x27ec3088846892b 0x29023c4c37b11c2 0x3fc24b86930d12))) (q (q (w 0x238431485c50f12 0xdd41bd86e311ba 0x7f421d867d087a 0x3c451f846708da) (w 0x125420d8419101a 0xa2a24ac4fd096a 0x9d436b8ab3155a 0x12e40788abb127a)) (q (w 0x233440587e51162 0xd8224ac4fd092a 0x1bfc3088789862e 0xa3413789249483) (w 0x18a42e282d11482 0xdd41bd86e31066 0x119c23681fd0cfa 0x209c3e480f1147e)))) (q (q (q (w 0x14bc55e832b0ff6 0x48438a849508ae 0x2b1c27e857304f6 0x28c213dc1210e2a) (w 0x1bfc4bf86eb086e 0x1b8c314878f092b 0x13f419a886b0d8e 0x217c42986a90fa2)) (q (w 0x48613d88550242 0x48213dc6390b89 0x30c562452f868a 0x294320807b0cda) (w 0x17641a083430dd6 0x48438087dd08ae 0x1b1c35186e30c52 0x14be27e852f115a))) (q (q (w 0x15ce16982c1137d 0x1f7422b85d90a5e 0x3c451f452f8242 0x14bc19781208bb3) (w 0x228444d8a928a5f 0x228444d893d0c66 0x26fc090452f8a5e 0xa8c16987dd1142)) (q (w 0x14be090832f0a5e 0x14bc38ac32b1041 0x176625c85d88a5f 0x102620384090521) (w 0x1e3e24f84b91021 0x14be090832f0a5d 0x2152492c5330919 0x486090852f065e))))))) (q (q (q (q (q (q (w 0x132c20f8a351149 0x14be299857b0afa 0x204146863307d5 0x5fc0c281610636) (w 0x1f74450889b150a 0x10c444e493d938e 0x26fe24c84b50b02 0x28c6090850b1279)) (q (w 0x28d60c0831b0515 0x56c33782b10149 0x994036817f0872 0x1f744508121157e) (w 0xb7c45382f7044a 0x28d4040807b0d52 0x1f7444d8121150a 0x2a3c3714a419462))) (q (q (w 0x107c45682b10d8e 0x65c2b589b3014a 0x12c452081a5039e 0x28c43ee88a1114e) (w 0x28c42ae893c9463 0x118c4c5493d8242 0x120c29783bd04aa 0x107c44e88a50c02)) (q (w 0x15ec2be84d50996 0x26cc4568a7b0a66 0x48417b82f914f2 0xb7c35487dd1142) (w 0x271c453893d107e 0x229c4e389bf0a16 0xb0a241c1210a16 0x1aa456185ed0c06)))) (q (q (q (w 0x22b436386e30c52 0x22ac4d982c3914e 0x2284090892314f2 0x24f441f82df0fba) (w 0x95c54d4a318906 0x227445286010a5e 0x14cc2bd84d50996 0x29e44d988ad14f6)) (q (w 0x28c44df82f705f2 0x228444f88990242 0x4bc16f86a90fba 0x95e241893d107e) (w 0x26cc49182c31155 0x228412b81d3039e 0x24f441f82df0fba 0x182c2f242578906))) (q (q (w 0x1a1c2c185cb1156 0x226c45283af087a 0x190411287dd1142 0x124434d85e28587) (w 0x15e41d886650d7a 0x226c16184cb091e 0x190411287dd1142 0x135421885788587)) (q (w 0x1e1c3e087b08907 0x2292297c3d70c92 0x10f42c886031372 0x187c22d86871152) (w 0x1804455852f0c36 0x2274161883f1246 0x14cc320829f0906 0x22b43638a7b0dd6))))) (q (q (q (q (w 0x29e411280ff1366 0x226409082f705f2 0x1aa43ee88a1113e 0x1454282825705be) (w 0x221c28589c7114e 0x1c0453c89b288b7 0x19963ee88a10242 0x28a408480f7000d)) (q (w 0xf540728ab88f63 0x1e943d88543021e 0x1ef43db870b0e72 0x89c32487b30f6a) (w 0x120c161883f1246 0x14cc0c7829f0c36 0x29ec37586e301fe 0x1f6c09082f705f2))) (q (q (w 0xb7c354889f1132 0x22b4363855d025e 0x227455784828587 0x22b436382c3096a) (w 0x1be444386a90242 0x116c44382570cca 0x73c4d987008587 0x1f7445082c303a6)) (q (w 0xc8a12bc88704ae 0x604040827d1476 0x29213ec1970336 0x228444d827d05a6) (w 0x95c09082a30fba 0xb0e03484ec84af 0xf56089845301b5 0x116e16982c10149)))) (q (q (q (w 0xf5c10286430469 0x1c2c3ab8787000e 0x1e8c3d087bd0f82 0x79c28285150a86) (w 0x9d44ca44ed853e 0x10ec146831b063a 0xc7637184670c52 0x14cc18e850b09d9)) (q (w 0x22b436386eb14f6 0x28d4040807b1366 0x262c082810103fa 0x48451c82f705f2) (w 0x227c44c889b0fb6 0xb7c35487dd1142 0xc7640280f10972 0x89412a8a55107d))) (q (q (w 0x1aa417b847b1316 0x69407884b905be 0x116a18ec805063a 0x226c090831d04fa) (w 0x292a13ec7dd1142 0x9f218ec50b13ee 0x1c544438257062a 0x4844e4871484af)) (q (w 0x9f612b87dd1142 0x1e143df87ad0c5d 0x1ec0c2466587ae 0xd041a180a50e17) (w 0x95c3ee88a10242 0x176239cc32b1042 0x2dc453850b156a 0x22b405289110d8e)))))) (q (q (q (q (q (w 0x1f7445083450682 0x2014195882104ae 0x9f639c819704fa 0x16ba39cc6c70dc5) (w 0x18ec14847578d06 0x1f7445085728f0b 0x7ea12bc27d04ae 0x3044be427d8b2a)) (q (w 0x142c2588a3e8183 0x95c53c897e8ae7 0xdec2da47878242 0x1eb628586e28f4b) (w 0x1ec628585fd12cd 0x97a3dac2730519 0x63c53d493d815a 0x8bc12d497d85f2))) (q (q (w 0x18444b388e0932b 0xbdc11282630bda 0xb7c45b8311150a 0x26824dcc6a90a16) (w 0x1fc0ae801b13d2 0x238431c818502fe 0x22dc4dc88470f62 0x1bfc2be47b191be)) (q (w 0x105c20d87b11343 0x1ec4197888e8f63 0x1e1e12b81210f0e 0x1eb23d8c70b12fd) (w 0x17c13049b98d8e 0x95c09087b0937f 0x27262998a7a8f63 0x170a383c707000d)))) (q (q (q (w 0x2a0a4f4c6930d12 0xa3414a827100fe 0x292c33e87ad0c52 0xbea4fbc1fd116e) (w 0x105c4d04a31820e 0x262c4fb88df0836 0x12e412b812101e2 0x1ec44478787101a)) (q (w 0x1bac08084ec8f0f 0x28e417b82f914f6 0x1e1c197825689db 0x1ec637f89a68f0f) (w 0x1e1c12b833514d1 0x246e354891a9343 0x8944b385ed04d1 0xbdc033850b1066))) (q (q (w 0x1bfc4bf883102ee 0x5de16f831106c2 0x180c30d89411069 0xfdc2e28ab90bda) (w 0x292c236868106ea 0x1254418850b0f5a 0x7f410388330c72 0x208c3e386c71316)) (q (w 0x1c2224ac32b1052 0xbdc17c80a70456 0x1c9c048470992fe 0x259e37f88308e4f) (w 0x125407b80e50e11 0x1f1c09781771032 0x25f419588291046 0x246c195881f05be))))) (q (q (q (q (w 0x209c3d8883082ef 0x1c2625884b50656 0x5da3d8c3ad149d 0x95c09089a10e12) (w 0x5de12b832f0f0e 0x208c3e3850b09d9 0x13b636382df1052 0xdd42d588971065)) (q (w 0x13b439c846d0c52 0x20dc4be84951032 0x7f416f832b066a 0x12563fd80f11316) (w 0x13b621e8107090d 0x1c2635e83ad0bc1 0x1e1c12b81770929 0x246c195881f0656))) (q (q (w 0x5dc3c38abd0f0e 0x20aa0bbc257065e 0x5de3c381770656 0x95e37e854d0af5) (w 0x49a24ac5850ba1 0x106c4e841278086 0xec61b783b08f0f 0xeba32dc41d0cb5)) (q (w 0xdbc1d943af86de 0x156620d85588767 0xe7a2adc41b0ab5 0xdb41ce439f86da) (w 0xe661b68398873b 0x155a22ac37108a9 0x177447645578836 0x94602282508bbb)))) (q (q (q (w 0x93a126c0450499 0xa9c493424f808a 0x4ae021812a912f 0x10e2096c0430259) (w 0x1040384439882e 0x1be020806e80e3 0xe6a039c04100e5 0x1a7c4f2439b86da)) (q (w 0xa9620e82a491db 0x2a0248dc41d1515 0xec08749278c16 0x44601d8110821f) (w 0xe9a214c40f0851 0xfc1d443a7807e 0xeae01f83aa8753 0x16a02cc03900b1))) (q (q (w 0xd941c2405b8072 0x150e2098542870b 0x19222a2c4130a89 0xd941c34649882a) (w 0x109e2078426870f 0x163a325c4150c95 0xda4223458f86d6 0x8d601e8234888f)) (q (w 0x8da086c03b0219 0x18444cf4237807a 0x267e2f789d692fb 0x16fa4d0c4d313b5) (w 0x185453f45bf8c0e 0x11ee25c847a934f 0x25d2276c4a109d9 0x127c5144975930e))))))))) (q (q (q (q (q (q (q (q (w 0x27462578a24930f 0x14ba4ebc36b1499 0x1ad4484452f882a 0x276e01d8a449213) (w 0x1a1dbc4a3076d 0x1c4c00344a38e1e 0x1c3e3928090800f 0x242389c7210121)) (q (w 0x1e341eb40918e52 0x1c863cc844687af 0x111a392c79b088d 0x1eac2c744478f2e) (w 0x163e3d4858e8e53 0x1e7a3bcc7bf0ef1 0x1efc389478d8f7e 0x1c7e3e0871e8e27))) (q (q (w 0x1d8a397c7c10e5d 0x1f043b847638f82 0x1c1e3e087068ee3 0x1df23cbc7c11369) (w 0x1ef4398477d8f7a 0x1d363de874c8e63 0x163a223c7bd088d 0x1edc3a7458f8f7a)) (q (w 0x1dd63db87748e9f 0x1e02251c7b70945 0x1e9c3a347818f4e 0x1e3d380068e8f) (w 0xf5a048c7a70121 0x1db438e43d78f4e 0x1cd63b687348e3b 0x1d2239ec76d0e79)))) (q (q (q (w 0x1db43a947498eda 0x1d863b687608ea7 0x6a3b5c76d0ed5 0xdb400d437386e6) (w 0xf6e1ed801a86db 0x6a1b8c3710035 0xdbc00d436386c6 0xf961f2801a86df)) (q (w 0x6a3b6c7df0035 0x22dc00d4799916a 0x1e7e458801a8f37 0x6a3d3c8590035) (w 0x232400d47a99086 0x1ede461801a8f57 0x6a3dec8250035 0x22fc00d47bf918e))) (q (q (w 0x1f7e439801a8f83 0x6a412c89b0035 0x202400d48439116 0x6e460801a9013) (w 0xfaa00bc01707d5 0x641f5400f801e 0xfae3f183ea8033 0xea21d3c367074d)) (q (w 0xd9c1d543a986ce 0xe9e20883a68757 0xeaa1d4c4110751 0x1fac3cd43ab8822) (w 0xec620c83b08f37 0xeca1d7c419075d 0x11444b43b38832 0xd8e3f083628fc7))))) (q (q (q (q (w 0x1db21b7c04706dd 0x1fa43cc476d806e 0xfae3f583ea8f33 0x1e9a3cfc7e50f3d) (w 0x1f343d447a78fa2 0x1eae3fc87aa8f53 0x1ef23dbc7f30f6d 0x1fdc3df47bd8f92)) (q (w 0x1f063f787c08f7f 0x1f7a3e4c7ed1175 0x1f7441247d18faa 0x1fb63ec88428fbf) (w 0x6a404c7c51011 0x1ad4276401b8fe2 0x209619e891689db 0x9c413a80170fbd))) (q (q (w 0x228413a800f1142 0x6400782229087 0xa4414586330c72 0x2874316820e90b3) (w 0x83e381870d0e96 0x292439c0310105 0x222e13782710f36 0x23a244bc36d08f1)) (q (w 0x1f2244dc33513be 0x59c1f248b1802e 0x179434985e8916b 0x17a616f82f88bcb) (w 0x22de40c82071065 0x54c0a484c70259 0x1a2c34c84769177 0x44c0b180da917f)))) (q (q (q (w 0x1a7c2e14163889a 0x24542c486869183 0x14e453587110e42 0x17c06348c38a6e) (w 0x101c2018478918f 0xa4420284789193 0x1c32464c8c90812 0x2402170c2e105c6)) (q (w 0x10d406349018d3e 0x164c34e491780d2 0x1af41d849b58d3e 0x202a4f2c48f0922) (w 0x20424fbc4bf0976 0x202a512c4a90982 0x13ea49dca251276 0x59e36c81670a8e))) (q (q (w 0xd6e18d835b0521 0x2022512c6d909f5 0x1f0251ac01b097e 0x237a51dc809095a) (w 0x2032520c8cd0976 0x292522c8df097e 0x58c0a4834100ce 0xb2c1304a4d822a)) (q (w 0x4641a080a500ce 0x8ec0fd86930612 0x26a2527c2710426 0x1e6448e49a98d1a) (w 0x1a6423a436386c6 0x1ec14547998d16 0x66406c812c94ab 0x16f4201839a81b3)))))) (q (q (q (q (q (w 0x1cac1d541998b82 0xdf4236472b8822 0x29f611389da94d3 0x29f253fc1071149) (w 0x644584a7d8456 0x6400b87bc9163 0x2a0e34d848c9503 0x2a1600b80190f4d)) (q (w 0x1922545c3a3091d 0x1f7a547c0910f72 0x2a4e00c8017001e 0x6400b800f0fa1) (w 0x2ab622084669537 0x35a542c00f1509 0x96a06bc4410202 0x1444ed4ab38096))) (q (q (w 0x125a55ac13b026a 0x6dc09d4a5b94b6 0x14f44a84ab980a2 0xdec5094abd8a6e) (w 0x16142e945ff8bfe 0x2afe359822f0be6 0x2af2561c6ad1359 0x16c2562c4250842)) (q (w 0x3dc48c4ac786f6 0x5c3f64ac981ca 0x1fb64478019001e 0x1e4254dc8791535) (w 0x16ba566c4270e0a 0x1782567c5850be6 0x2a02568c3a30c82 0x22845494a81801e)))) (q (q (q (w 0x22c600788b09527 0x119a4a2c38b1289 0x1ea2569c43f09fe 0x211c0078019002e) (w 0xda41b5868695ab 0x105420986e895af 0x7063a081c095b3 0x119a0c4c1890dd9)) (q (w 0xd5256dc43f09c6 0x150a56ec2b7036a 0x2b6c2a147a18f42 0x5be0b784668a87) (w 0x2b6e23383f508d1 0x2b7e025802904bd 0x1a72570c3f708d9 0x11b2571c37106e6))) (q (q (w 0x4e2572c3f107de 0x174a573c03b0072 0x13fc2b34ae98b1a 0x2bb602b825a95d7) (w 0x2bbe12c802104b9 0x4ea578c1b10ad5 0x16ba579c051036a 0x1aa44364af58402)) (q (w 0x273e35389ce95ef 0x6ae02881ab0275 0x972458c8db1161 0xd257cc25f03ce) (w 0x82412f4afb80fe 0x16542e14afd8096 0x2c061d385d295ff 0xbe2108c74b0421))))) (q (q (q (q (w 0x26ea581c2f714fa 0x18142de49bb8d7a 0x162457a4b058b22 0x2c1e4f787d695eb) (w 0x2c261b4836508c9 0x2c2e20784130ac9 0x1462586c0570785 0x130446745198f16)) (q (w 0x69c08281388f17 0x2c4632286ea961f 0x972589c43f08c9 0x2240468b158576) (w 0x1d8448a8039007a 0x1d7c15d476194d6 0xe0c1048a128ebf 0x2c6603f8184962f))) (q (q (w 0x254258dc2d102ed 0x1c3258ec7c71046 0x84258fca1d0b12 0x1a042e942118e06) (w 0x27ec0c38a0e9643 0x162e2c586869647 0x14ba592c5870b59 0xa6c12c4b278536)) (q (w 0x11043434b29853e 0x61c0c785669657 0x2cbe2208468965b 0x16ea598c2cf1259) (w 0x12cc5254b338d1e 0x2cde30f8686966b 0x25b2514c4a11451 0x1a04232496d8942)))) (q (q (q (w 0xabc1264b398b5a 0x2cf616883609677 0x1ab42428ad10dd1 0x1ab429c86e895a3) (w 0x2d0635786ec967f 0x8bc12e4b438d8e 0x25c63468970968b 0x2d1e34f838d0b82)) (q (w 0x176e169842f0bb5 0x248a4fec6b313f9 0x27f62fc89fd0d06 0x2d2617282e70e0d) (w 0x24625a5c27703f5 0x1baa5a6c443088a 0x39c09d4b4f8cfe 0x10043cc4b518096))) (q (q (w 0x10c41e948bf917e 0x2d563be8a1c96a7 0xb641624b57874e 0x2d660fb8278858b) (w 0x2d625adc20b05dd 0x14cc4f24b59854e 0x16442f34b5d81fe 0x27f61d289fc96bf)) (q (w 0x173a5b0c1b906a9 0xcc1cd4b63874a 0x13fc2848ac896cb 0x1a1433b8b029593) (w 0x2b3e1038ace8cef 0x129c51c8685090d 0xe3c23b4b67820e 0x2dae34085ce96d3))))))) (q (q (q (q (q (q (w 0xbda5b6c6cf12a1 0x10f42424b6f9396 0x2db63668b6c96e3 0x29ba5b2cb650b75) (w 0x16b25b9c48f0346 0x19ec3714b7586ea 0x2de6065810c96ef 0x292a5bdc1ad1255)) (q (w 0x292a5bec43d01e2 0x81c2da4b7f887a 0x2e0e5bb85ac9703 0x260a5c2c4e30a5d) (w 0x2e1e35785e7044a 0x1c1a5c4cb4905f5 0x29f25c5c0e101de 0x80448c4b8d884a))) (q (q (w 0x1a142444b8f8c56 0x2e4e5a487229723 0x2e56259850b0acd 0x247212ac255026d) (w 0x122a48ec22b044e 0x37c3834b97874a 0xb343344b9981da 0x26f634f89bc9737)) (q (w 0xc434f84050735 0x86c2df85bd052a 0x1c225cec5910c72 0x2e7e2c889f31676) (w 0x2925d0c6c70dd5 0x165c3844ba3838a 0x7545d14ba58c9a 0x2e9e101870c9747)))) (q (q (q (w 0x2ea60a98195029d 0xe124cbc30f132d 0x1592381c7030ede 0x15aa5d5c5030a6e) (w 0x253a5d6c16d02e2 0x2ebe08e86c1098e 0x2c7a4a9c11512a5 0x1b343434b1f8b0e)) (q (w 0x159a5d8ca1d0e42 0x16b2281c5030a6e 0xbba5d9c4690d02 0x2ed610382e301be) (w 0xbea5dbca470dc5 0x3d44c3425584aa 0xaa415681fa9773 0x15c25e813a9777))) (q (q (w 0x1cb60c9872c977b 0x179a415c82b1501 0x164410e821506de 0x3d4074880e9503) (w 0x98c05e8266977f 0x2f0e28b8a289783 0x2124426849b1095 0x2f1601783a0909b)) (q (w 0x2f1e076804d0275 0x9aa5e4c1b91779 0x1b41354bcb80d6 0x188e311865a979b) (w 0x2f3e20e841b0ded 0x1abc391853d0dd9 0x55e273815697a3 0x9aa273c04904d5))))) (q (q (q (q (w 0x2f560328bd3843a 0x2f5e35586470dd5 0x2f6603283910799 0x9aa590cb210911) (w 0xb2c02f8bdb8432 0x98c016826897bb 0x6b4289856a97bf 0x10c022830897c3)) (q (w 0x11d4200839c97c7 0x115434e4be588ee 0x2f9e36386e888ab 0x2fa640083271009) (w 0x12120cfc19f0611 0x2fae29c8ac30cfa 0x2fb61bc837f1231 0x28da5f7c4250789))) (q (q (w 0x60a51bc5f10b0a 0x10942b44bf182ba 0x10940dd856a97e7 0x1144091849697eb) (w 0xebe02383ae97ef 0x2d7a094cbe30251 0x14dc5ab4b5f8c0e 0x8644df4b578a72)) (q (w 0xb5616a8bca937f 0x2d7e12186bf16bd 0x2fe634986890b79 0x9e25b5cb6b0911) (w 0x9e6198832303ea 0x68e0d184f10aad 0x2fee2c285f10b5d 0x23a400c80170f55)))) (q (q (q (w 0xdfc10585b097fb 0x30061c6847697ff 0x1ca601c2750645 0x2ea40964c058176) (w 0x16142f88ac6980f 0x3fc0d2814c958f 0x1440258b929813 0x2d4e26a8b529727)) (q (w 0x2ff6474800f17f9 0xec23dac2170f69 0x11c1d943b1808e 0x21ce20288728767) (w 0x2e92542c85f1509 0x1b045fb4ba58c12 0x28863608a2097ef 0x59a515c4511455))) (q (q (w 0xfc395416788a2 0x273e24f89ce8e57 0x289a4a2c6371289 0x1b0450b4a278b22) (w 0x2f563098bd4942f 0x28625ecc61317b1 0xb2c4df4a198be2 0x1ed631a87b4937f)) (q (w 0x2df206bc2e701ad 0x18145cf4b7d8966 0x2a063038a80973f 0x293a4bdcbe312f5) (w 0x20a458e4a4f861e 0x2c761b48b4c9053 0x2e72381c3650e05 0x126c5bf4b4d8c06)))))) (q (q (q (q (q (w 0x2e76008833696ff 0x2daa5abc41316ad 0x104c55e4b6b8d62 0xd8e3b68362957b) (w 0x2a9a3b6c30f1499 0x1ad45b34a4d8826 0x19de1b48676954f 0x241a48ec03d1239)) (q (w 0x1ab45f549078d6a 0x2b162098ac496cf 0x298a5f5c36517d9 0xe45c94bed897a) (w 0x230e20988c29727 0x302e20c841d0bc9 0x303602280470bc9 0x35a5a5c59b1695))) (q (q (w 0x4c52740d781c2 0x2d361668b4c949f 0x1db25abc36716ad 0x14c5f6476d8022) (w 0x230e56b88c297db 0x303e18880670291 0x26f41c684d312e1 0x1a7c4b885ba9823)) (q (w 0x2cce34d8b329827 0x189a60ac1611449 0x305e13a86330c9a 0x17a260cc1610305) (w 0x8bc17d4c1b8d5e 0x2a1a60ec2df0d66 0x248a543c5990426 0x41c1d54c1f9396)))) (q (q (q (w 0x1d063a081be9843 0x308e10281ff0e19 0x442612c0570271 0x442613c7270e76) (w 0xe6401a4c298196 0x75403b81848733 0x149c28f87ec9857 0x30be31885bc985b)) (q (w 0x25fa618c6d70645 0x18cc13a829100f6 0x2244616885305a2 0xd443ec888f0242) (w 0x30ce0ea897e985b 0x21b23dcc0910f71 0x14409c4c2d985a 0x1dac1964c35836e))) (q (q (w 0x30e603f8294986f 0x11b261dc15b02fd 0x12d45d94c3d8a16 0x31062fd8c3f86f6) (w 0x1fb213bc2771861 0x244c0b0863b0c66 0x223c4bf807b0302 0x214c1688c2d0fb2)) (q (w 0x19bc1ff86688fdb 0x24f6059893c87ff 0x1f644478c330fd9 0x30b60708aac8fdb) (w 0x119a619c0ef162d 0x1d5c1774c4381e2 0x58436c89b0988b 0x2a461ef8a909363))))) (q (q (q (q (w 0x5fc0c180b70109 0x4dc5cc8722988f 0x1545314b99986a 0xe24293847094c7) (w 0x312e31e80189893 0x2166148863b10b1 0x30c45dd819b0149 0x295404080190b36)) (q (w 0x4c4d882131512 0xa243134c4d84e2 0x27041a78bbb0562 0x166c61886d70336) (w 0x1ec00c897f1366 0x9c400989b10102 0x2eee0838c248513 0x6e4612c3271001))) (q (q (w 0x314616f8a38989f 0x314e43f8327114d 0x62625c6351895 0x26c40c08c310a4e) (w 0x313c1aa4c5584e2 0x315e3638ac2989f 0x1e7610b863d0f39 0x116c626cc4d10b1)) (q (w 0x66c14480131362 0x220a62cc2710646 0x2204436883b13da 0x312c1494c5b864e) (w 0x3046264c5d842e 0x4c4d882710512 0x315418f8c58989b 0x16ba18fc289189a)))) (q (q (q (w 0xa44145862903fa 0x315652b88ac989b 0x220c62cc3271155 0x2a2416589aa98bf) (w 0x8f454349ab8026 0x318619388869513 0xbda546ca8d0dd9 0x602631c6830cea)) (q (w 0x3c42b94c65880e 0x31a6144885898cf 0x26c41388abb1512 0x10240c24c6b8026) (w 0x2a244d88c6898db 0xd0c009845b04e2 0x31be09088a298d3 0x56c0608181064e))) (q (q (w 0x4c4d8885908b6 0x2a2418f828904e2 0x31744404c7198d6 0x31c44d882710512) (w 0xbf433c82f498e7 0x26c4319801885eb 0xbf422d829085fb 0xa2400c8c3102b6)) (q (w 0xbf600989b104e2 0x316a127c2a1049d 0x27b44434c3184a6 0x7f461888a91156) (w 0x26c4138828918ba 0x101c0c24c318566 0xa240608c310526 0x30c617e801304e2)))))))) (q (q (q (q (q (q (q (w 0xbf413882890f09 0x116c3c24c319862 0x31d6138878498b7 0x20fc63bc3271075) (w 0x3192618cc3118f3 0x84c4d5829302b6 0xa2463a80c11862 0x26ae17e801304e2)) (q (w 0x1e12618c1d50309 0x9c414489ab1576 0x316a3c2c2fd0026 0xa2417e87850686) (w 0x2af23c2c01304e2 0x14943718c530c56 0x60459489d509fa 0x30453d86eb04be))) (q (q (w 0xa4c0ad82b303fa 0x316c42c86c70d5e 0x20ec43788850c76 0x21b43e988711102) (w 0xa2462e82fd07da 0x2a2400989b104e2 0x1e146388c6918d6 0x22042fe883a9357)) (q (w 0xa2462e89ab18cb 0x31c454489b104e2 0xd2462d49ab8f0a 0x9c414482fd1356) (w 0xd0405242898026 0x144c41542fd833e 0x77c0e888df1357 0x26c61f083e307b2)))) (q (q (q (w 0xc6c46f81811355 0x105c20d83d90afa 0x26ae27e83e107c6 0x41c46e86bd14b5) (w 0x15c260813901fe 0x26ac0d289b1101a 0x296e20c841b083a 0x228462dc32710f1)) (q (w 0x1b1c3718a5b18bb 0x23946058609119a 0x1b5435b8bce94b7 0x302c3308a5b11d2) (w 0x18a40518253049a 0xa0c138888f11ca 0xf8c1ec859d0c7e 0x1aa44c1887894b7))) (q (q (w 0x182c6058225179f 0x223c4728a5b108e 0x180c5ac8c0a94b7 0x21e25acc3e30c72) (w 0x31d62d78c6b840e 0x316c63dc32f1141 0x2d644708a5b18fb 0x118c55a4a5b91ca)) (q (w 0x1186459840d08c2 0x2ad6173810105f5 0x26c440684610e06 0x1b8c1fa89ab034a) (w 0x1acc3f386c70c8e 0x16b457a8209045e 0x185c1da85d1133e 0x17b447085850b8e))))) (q (q (q (q (w 0x8bc19a88e90d66 0x128c5d84461908e 0x4d40808107088e 0x26c40ec880d1482) (w 0x26ac272882b034a 0x80c17683790656 0x28642d68bff0dc6 0x21e416f8687133e)) (q (w 0x1b1c2308615119a 0xf8c1ec833511d2 0x22cc3f3840d07c2 0x17b447085850506) (w 0x198463e888f0d66 0x21e2230c6290c72 0x118462e44e5959e 0x139c423446194b6))) (q (q (w 0x267c1768acf0276 0xd7c4d8880d148a 0x13f44158185034a 0x1b1c43c86e30656) (w 0x317437d86ff11d2 0x18e447084611532 0xf64140827f0506 0x296c31483e107c6)) (q (w 0x20ac0ec857c84ff 0x9fe13f885e8503 0xd3a141c60b1815 0x16445c3434f8dca) (w 0x2394121888e86bf 0xcbc4c1888e88c3 0x139e11283271142 0x139c35286a908c1)))) (q (q (q (w 0x24e2230c879108e 0x7f44cf44e78d82 0x1b1c1a288e89357 0x4ec0db89da94b7) (w 0x237c522880d026e 0x228411986ff0622 0xc9c10182ed1306 0x223c35288b3081a)) (q (w 0x16142d6802918fa 0xa0c47285ef0c52 0x124131863911c2 0xb34230866104ca) (w 0x21e442381fd10be 0xc8c0ae879a948b 0x11e4346868b03f6 0x1ce434384fd0876))) (q (q (w 0xcd403f88e90d8e 0x21e419582e91056 0x286446d8c5b1142 0x29143378615119a) (w 0x7f414585ad06ea 0x105c1ec841d133e 0x1614166862907c6 0xa0c47285ef0d4a)) (q (w 0xf84230863911c2 0x9fe13f884710be 0x612141c20704b5 0x18e442f4085810a) (w 0x19bc168863e88c3 0x2a664cf88e0948b 0x105c1ec841d1489 0x31ac54c4a4587c6)))))) (q (q (q (q (q (w 0x226c46e4a9991c2 0x9340fc85e10d7a 0x94c20c80a3083a 0x16ba051cc0b0d46) (w 0x28c35f85e10b06 0x237c54c88e518d6 0x291437d86ff11d2 0x118447085fd18ba)) (q (w 0x9fc3148419083a 0x21e45da880c8147 0x1e6c03f81851362 0x14045f5882b0192) (w 0x1b8c2c384fd0a26 0x31ac57a85af0b6a 0xf841f183d911be 0x7e646687e7081a))) (q (q (w 0x20ac02b81710275 0x6944d881d9101a 0x13f42bb857d0932 0x105c20d83d90dc6) (w 0x7e452d83e107c6 0x7e612488cd14b6 0x7e42f5858318e9 0x106420e86090d7e)) (q (w 0x139447241f98bda 0x23820fcc1f909cb 0xa0446f44e589ca 0x106c1ec87ad0a2e) (w 0x13f41f083e3082e 0x23745dd880c8503 0x130c2688499034a 0x105c20d85770afa)))) (q (q (q (w 0x262c06585e89137 0x1d84535876b065a 0x16d42c3837f06f2 0x22cc2068c6b0b5e) (w 0x7e444786a906a2 0x9fc2f68af50cc2 0x28c30488cd0c52 0x226c46f85130a02)) (q (w 0x1b8c27e828111b6 0x19840fc888f0d8e 0x1824466862904fe 0xcd447440a38146) (w 0xf6431f84e50146 0x18a413f88e107c6 0x217a051c46118ba 0x1bfc33681f985a2))) (q (q (w 0x1e0c6108a6284ff 0x2c3c48a891d1732 0x103402b8bb501da 0x8bc11388b30fce) (w 0x24e2140ca430456 0x106420d86bd098e 0x139656188dc88c3 0x7440bb88db08c2)) (q (w 0x217c4158281101a 0x233452088790656 0x2394301860911c2 0x23a436387eb045e) (w 0xf642f681f9066a 0x223c2ae83e307c2 0x223a0fcc8a118f6 0x7e60fc8c7b179e))))) (q (q (q (q (w 0x10740fc827f11bd 0x7e645080a3082e 0x28444b082ed10f1 0x29ea13fc50b06f6) (w 0x1a1c06782819186 0x18ac43c8bff05d6 0x1a943f387390c5a 0x2fea175c6c70b0a)) (q (w 0xbac43c86e105da 0x222c109828c85d7 0x1fac05080990f36 0x223c5fb84e48133) (w 0x1b1c20c841b05be 0x18b431582808143 0x1b1c3f382818e72 0x2ec429c8b968833))) (q (q (w 0x128c20c85010a1e 0x28417782030e1a 0x3240ae895d01fe 0x1a9445987e7081a) (w 0xcac41588db0b0a 0x2861ec83e107c6 0x264206c2191871 0x217c195882b0142)) (q (w 0x9fc175887917fe 0x211c1f083e307b2 0x23a446f8a410b0a 0x233433686fb0dfe) (w 0x185416b88e111ca 0x7e442386110c16 0x28c20b841d1142 0x8bc17a40998bda)))) (q (q (q (w 0x7e60dd87168143 0x26213fca830bd5 0x454184409998b6 0x19ac1688c5c85d7) (w 0x2640518417083a 0x7dc126409990be 0x7de6118a1c8147 0x31120b7c16d02dd)) (q (w 0xac03943d9840e 0x5b42b343e182f6 0x1ccc07e416d82e2 0xe9424243e38946) (w 0x10660388260882f 0x1e00387510419 0x15a220dc2c902ed 0x11ca20ec56707e2))) (q (q (w 0x2ec0374461871a 0x18fe07882ee89cb 0x19862cb86d7182d 0x215428f85271526) (w 0x1a723a8c32b1042 0x31413444f389e6 0xbc2394761817e 0x20823cdc21904ca)) (q (w 0x21523f3c32b064e 0x20463647eb864e 0x211e3c38490901b 0x217e2c886391379) (w 0x29243cc0991221 0x26441240a58132 0x222e04c897e904b 0x2672447c0991381))))))) (q (q (q (q (q (q (w 0x264499489b8132 0xb1e04c82c69143 0x25ea459c09914dd 0x26422d48cd8132) (w 0x175e04c85d688b7 0x26ca46dc0991349 0x2641a548dd8132 0x30604c80c08697)) (q (w 0x6219bc099066d 0x26455d40198132 0x238604c8a4e91bf 0x1db215fc099057d) (w 0x26400b476d8132 0x3e04c800e802f 0x2e8a162c0990589 0x2645b948e58132))) (q (q (w 0x244604c8b9c91d3 0xc7a396c0990e59 0x26442c431f8132 0x24ce04c8c4a90b3) (w 0x31a24bcc09912f1 0x264638497b8132 0x267604c8c7292ff 0xa223c2c0990f09)) (q (w 0x26417e42898132 0x86c2c889208133 0x24861cb87bc85fb 0x11ca4d2c8f31071) (w 0x19442f149b189fa 0x27060f9824c9367 0x170247bc6b111ed 0x23fa520c5910436)))) (q (q (q (w 0xdd44d848f791ee 0x293e3518a60948b 0x221a52dc0190f3d 0x293c3548327068a) (w 0x29be193883e949f 0x1712094c2490251 0x1a72541c3930c7a 0xcbc5274a998b2a)) (q (w 0x3c3df49299252 0xdb255dc0170032 0xfac567c0170032 0x15925acc3970726) (w 0xcec5274b73884e 0x1aa452787ed170f 0x2e1c40f4a4f9252 0x293c49486a90656))) (q (q (w 0x293e19588349253 0x23525c3c00f0441 0x1f025ccc6010bfa 0x2e7600780170032) (w 0x2e8e22484c51891 0x60c0ca80b703c5 0x2d642e041e382fe 0x2f3e1fa83bc9777)) (q (w 0x228a3f6c7ed103d 0xc9c4524bfb864e 0x195c2cb85ea9817 0x30861018914982f) (w 0x182c61cc6510bc9 0x1e2e25c878a9893 0x130c0ec852304ad 0x1aac35688f484af))))) (q (q (q (q (w 0x1840a748f791ee 0x316e0e781529897 0x316a62ec0690149 0x8ec4cd4c5b80d2) (w 0x31a65f1834a9337 0x19a2635c2490bcd 0xb0a636c667018a 0x243a161c2d3039e)) (q (w 0x643db490f858a 0x2923dbc00f002e 0x19c0524c71839e 0x31ce0a681530236) (w 0x2e6a63ac0171011 0x7240524b9b8c16 0x87c4604c7b83b6 0xe5c23b4c7d872e))) (q (q (w 0x107c1de4c7f8d3e 0x52a640c3750cd6 0x321602e8c83839e 0x6463a4c87911e) (w 0x57406d4c75801e 0x4a600a81289913 0x36a635c59918d5 0x211e2288123108e)) (q (w 0x514645c1cf1199 0x323e159828a991b 0x30524dbc115136d 0x32345384c918896) (w 0x29c608a815d01b6 0x243a09ec13d1915 0xf820a0c19f0282 0x1f420cfc0950336)))) (q (q (q (w 0x322e02e83e1864e 0x9240cf80a514e2 0x4f418481490496 0x135c08e86bf17c6) (w 0x6a42b3413d88ae 0xdec2988a10833f 0x161c2c48ac88493 0x17fe2d882490bfe)) (q (w 0x7f410f82491101 0x13bc54d8401006a 0x1dc53c817b1522 0x24285888f10a2) (w 0xc9c43a87d10c02 0x29c424c8c7708ae 0x214203bc6bf08ae 0x1dc1448401864e))) (q (q (w 0x1de09e8145028e 0x4f61bd82070bfd 0x223c0048c570f81 0x51e4db831f14f2) (w 0x131c2ffcc5710f9 0x1dc193888510f6 0x3cc100870c80ef 0x143450a824901c6)) (q (w 0x2856194881c8f83 0x1de03b8a718fce 0x2b4c56d86cd1439 0x10f40d48b791586) (w 0xea41f78b549523 0x27642b286cd0d9e 0x2b2629c8ac316ce 0x2d561b38b671179)))))) (q (q (q (q (q (w 0x2b0a5b8c53916e1 0x13fc3cb4c8d8d9a 0x2a44649c567083a 0x1e0c3be873d191a) (w 0x2dc44e783a90ef6 0x221443e887b0a72 0x134c193887110ee 0x4bc03b83b5099a)) (q (w 0x1de2e3849905e2 0x1d62548c32710fd 0x1d6611b83ab0f02 0x29aa03bc0771521) (w 0x158c1de83771622 0xeac36386ed0a6e 0x1d143a4877d0e4e 0x11f42e381bd0e86))) (q (q (w 0x180444c87db113e 0x14f453d47438932 0x22b422b84d70e86 0x9723a1c8a7113a) (w 0x1545318af90eb2 0x18043a1808b015e 0xbc426b889d08fa 0x115c45384990b8e)) (q (w 0x34c2d483868e87 0x43456d896f0002 0x1e0c3b8873d16f2 0x273c1d481870ef6) (w 0x229429c843d16e2 0x4bc3a183b5099a 0x22b424c85c705e2 0x2c443324001914e)))) (q (q (q (w 0x1bb42b585370842 0x4363850b0f5a 0x1f6c44f813d02d6 0x227430088ad1132) (w 0x2b12086c499114e 0x29ec375856b0c36 0x434363850b0f5a 0x22643ed816b0002)) (q (w 0x20fc44e886f115a 0x43603b8499114e 0xea43bd8c8d1925 0x1334452853916e2) (w 0x171c000810d076a 0x21bc24c8899113e 0x1dc45388ad107e 0x1d440a3400182d6))) (q (q (w 0x131c45388ad0fd6 0x1dc43780011146 0x603b886f0fce 0x1ef203bc1b117e5) (w 0x2f8c04c8115137e 0xc9440d8309150e 0x43618782430d7e 0x26408a89bf0fa1)) (q (w 0x2144543830917c6 0x26618782430d7e 0x1afc1848be30281 0x6000830f0486) (w 0x273a0a0c3291061 0x315c45241478a72 0x1d0e192881a8b53 0x440ae84eb0149))))) (q (q (q (w 0x1d260208c5c89d7 0x10742b482b71599 0x1cec5bc475986aa 0x6ec5b6872715b6) (w 0xe9429747718352 0xd5420e8759056a 0x191c3b887818822 0x2b0c37786cd0d9e)) (q (w 0x10441b3843d0a72 0xec01f848a8ee3 0x2a1e0e1817a8f07 0x254256dc50d1771) (w 0x3e41bb80cd0b16 0x1cbc5258465003a 0x2fdc391843b0fa2 0x14cc29b853d092e))) (q (w 0x10045fa878514f6 0x21ec1d888750a16 0x1b0408e84c7099a 0x1f4c0b58499025e) (w 0x1b1c5eb887710e2 0xc9c44285ff1106 0x162e5488a710002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,628943363688174656190011351158),(3,163423802697231364241838096388),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(44,9740205143287027277828),(45,9740205152083120300036),(55,756688309946753156),(56,900803498022609028),(57,900812294115631236),(59,3579091737048036646929),(66,66498447125093785481117828),(72,14942214005766452543494),(76,1040432130579177524),(80,56628540153878),(81,819750801170038951),(82,95668115996806),(96,11879587974),(107,382836206641291283),(108,117659959255191),(125,1703885825068828578298268649308164),(134,69822218352269921735942197),(135,10256777031044749778962),(136,10256777044239291965458),(144,121501739647029),(147,100065961246871),(148,74357461265933235666575512),(149,963870386419859607),(150,963870386419851410),(158,141574248110168820057337192992446127349766),(160,123155772080193),(163,572010484829167638),(171,1270067323734286354),(177,117108659921043),(179,1013430877136019603),(182,436900846807261205),(183,396363501955981341),(187,53199119357142800555049013),(196,572024230804463647),(204,604184865318429938479321612420),(207,3579091739248066830367),(209,139653010940115),(213,3246811620502199762961),(224,1947304459941199242945950717706246),(241,67707963330589116440182935),(248,29620711947609596695445539),(251,17614096554156082120614530692296097798),(252,1012664271464551554390421651462),(263,148380726074083323128878091581093799051268),(264,247607957051727731906119254020),(282,10847144907794660253730),(283,10847144912193109418018),(284,70124191579785292424700040),(292,257522057127387096415266742308),(294,819750800968704162),(295,1035927981732987047),(296,1035927981531652258),(298,2393542227302386215730607370190868),(299,9408852905719825440925),(315,15771918490),(316,9224425985281996660890),(317,1044961020786090148),(318,1031417784297619619),(319,609138438938069845619039060134),(320,172883715516346885845134545368490543464452),(321,3837377660033761067016),(324,11611168925),(338,1076457628526428294),(351,869292046472691846),(353,905318643394617489),(354,97318121750662),(355,106114751643782),(362,70125113998062017867710609),(368,14647012061241271173124),(373,9076626847212990832787),(378,3691298838),(382,9003056070092773499049),(398,486442091976237076),(399,117109599527069),(411,106115154182278),(421,140200014643334),(423,864791195691499647),(429,9482689409513252151436),(431,609136625549371938971157192757),(433,3286111874179291240596150509764612),(438,887298196832829572),(439,109412279795844),(440,950348591616016516),(441,1022406185653944452),(450,11953868503918762827780),(451,11953940561512800755716),(460,564564738509745372868581064837),(461,954875284611965060),(462,1026932878649892996),(463,1026937276696404100),(464,1026937276964839556),(467,179226167279687),(468,179227241021511),(469,179227241136199),(471,14362935495),(472,15436677319),(473,15436792007),(475,292183169190877664491053064261),(490,986375739904565395),(491,14942340130748496445506),(492,3984965149811403989012),(493,923326993851793540),(496,89070240825409),(497,1703885830509216145507382959587332),(498,986377388634980484),(499,1058434982672908420),(501,128657491853447),(511,1153052362061488304),(512,1409089),(516,995408229403304106),(518,8707655931444424056965),(523,35667112131297494145056841),(524,4056937535863762914958918949142660),(525,477897147441575265350059556917),(526,436900846807654432),(531,1513254010118275088),(532,1513262256791060496),(540,1008921229187940496),(547,14647120165776485146642),(554,619044377583625478490983923858),(556,292185285143130409415026720791),(557,97318390186118),(559,8560262142083443769353),(560,1031445275444158665),(567,73753035317186206864400548),(569,120960776315076),(573,382835107532316680),(577,8302034753246343725209),(583,999917878962077846),(586,4353927054535982620710),(593,14794586003383372529668),(626,756693258285949060),(627,8191327264458348740791),(629,6420246148357993767059),(630,423386199433338905),(633,9076897086833958805714),(641,4685909893919765954589),(652,2150173130585465956269840052797468),(661,123160135106716),(663,33551602663466231138893870),(664,257522056942901639629253148693),(673,866587045224714681586307809300),(674,12913288357382577635358),(683,1144037465621479582),(684,1144037465621446814),(685,1144036915530088606),(694,9445602257235738886297),(697,436895896656183316),(698,584377824689584564925824147476),(709,628941247809623318616521752641),(711,14647192232167689969698),(722,1044961020786016365),(724,963875881897173056),(735,8707903660212067082409),(738,1062977070777794724),(747,1144020417888829534),(748,414377898519330841),(749,1153052360249286801),(750,123159665344601),(754,1071984270166769830),(756,64874877460502),(767,117656267792436),(785,1144045712898310318),(799,382835108740366361),(804,1648378493627318318),(805,1648386740300103726),(812,9076793500193768792262),(813,1144045712696983726),(816,15772475565),(817,3837377677628765667349),(818,32947139744651717431099458),(827,25088088696799575236804612),(866,36876591420795475506798642),(878,3691397142),(887,8523726942),(888,4706014259377751952948559950749830),(897,207996898847158477818741964804),(898,14352044320389790793794),(899,14499438098204019703812),(900,8781695141208057897161),(901,990887036516016273),(902,14647012050793696116740),(903,14610172612439680614406),(904,14794766178158820032578),(905,14351918195407746891782),(906,105563585773621),(907,15089787958356128956422),(909,3252489),(910,3350793),(911,3219725),(912,14757800630218742456338),(913,14462598659850004201478),(914,15052948535398095282194),(915,14794640053176776130566),(916,15053020601789300105250),(917,3763523139640452431888),(918,797232802361991302),(919,3219733),(920,3252501),(922,3350805),(924,8523710556),(926,3350807),(927,3219739),(928,1947304454500553425822304321011718),(929,94568469504053),(931,3318049),(932,905319193217540233),(934,3252517),(935,3285285),(936,8523391174682335510581),(937,3350821),(939,486445941139071012),(940,144295842370696159163004228405001034473504),(941,23575861470592067547824134),(943,1819489437118480400),(944,8560230603689764896913),(945,3219773),(949,3350845),(950,7859137227051549008019),(952,11601817866735947878391402132773287056640955310086),(953,3691421718),(954,3285317),(955,10133889077),(956,3187015),(958,3252551),(959,3285319),(960,1237835654360820280514395700397278791760945184),(961,531476438982516743),(962,126455448363165),(963,139653010940059),(964,77378373718300619548393624),(965,116561655046169),(966,3187039),(967,117657945448533),(971,14499618272979467206722),(972,138003475005653),(973,4706063786954326470570747131904133),(974,73752924623208766164541603),(975,900808995714924616),(976,14462679751585358856222),(978,3984965149813551734820),(979,94568872820868),(980,756693807639068712),(981,1144003375592931454),(982,67077457846357),(984,574474001664461016664517189785),(986,1058471818326024355),(987,1053967671761666148),(988,13540261456164526620678),(990,729668911339962396),(991,1035916984536039526),(992,540385680683159040822131009498866275033094),(996,954852191243370580),(1000,89070240825396),(1007,864780198695960640),(1009,126456052408487),(1011,12886179893),(1013,12886310965),(1014,106115086336028),(1028,729666712316706840),(1030,7563957798874498990237),(1033,123155503587413),(1035,56628540252201),(1042,77077581325616839629414534),(1044,386269332112014665571836854288),(1045,1053962173263609884),(1057,8043699256026075586624),(1059,76775866352538295909933203),(1062,8265105231901643972648),(1068,8043573144790947397772),(1070,17114169408),(1071,8560329707623531749549),(1081,108312365498509),(1084,1013405584475791494),(1093,12953190534),(1095,12282101894),(1099,604181237950603199147639095428),(1101,1125988427864604806),(1104,1013405584475758726),(1112,1053962173800874068),(1113,628947897159993720095179522198),(1114,986377389238960260),(1115,8412471988114417819676),(1117,527418074038609775691406917768),(1119,138003206545613),(1120,8707894651364685938852),(1121,11602029752402043787644045980056605914803732529156),(1123,62870636635070970534658181),(1124,73752334255336413428293802),(1126,9076626847212655263888),(1129,8781690636508180562086),(1133,140200685731974),(1134,17113940102),(1135,106114751766662),(1136,824253850907336857),(1138,869290396399935622),(1140,76775866352538295910056086),(1142,1040457422299799716),(1145,1026915276597567525),(1147,139653413519479),(1150,75566571584509400610848925),(1152,8449599696438547857609),(1153,117657945514073),(1154,123159665246297),(1155,423386749323370518),(1156,436897548205482015),(1157,64877830266918),(1158,495453140528062505),(1159,69822255308815611099938950),(1160,106115154206864),(1161,1062946280693784716),(1162,15089733908562725355524),(1163,7416383839136856023180),(1164,2150158270771006118228631549427716),(1165,1144045712361414830),(1166,1582191373794258791636246970105860),(1167,9224480056518695936147),(1168,69218862373211118024933404),(1169,56628540227625),(1170,9076770979996205891679),(1171,134705677983913),(1172,974901),(1173,436900846807285789),(1174,8707655931444088512657),(1175,617041529609068566),(1176,126457260343401),(1177,1067479020399337635),(1178,13422362689),(1179,1098999269854716051),(1180,9076798002144061595846),(1181,117661167190105),(1182,468418894219214865),(1183,9445777926758532939921),(1184,35667370430758769427669033),(1185,9224371956933029675167),(1186,1099004218328064201),(1187,1004372544080232558),(1188,4685909894469522219040),(1189,9076870067985375895718),(1190,3579091737048842248221),(1191,9076770979996407218326),(1192,2150158270771006118235229424582662),(1193,64382716314359581811826824),(1194,1049448671051579432),(1195,128106594336820),(1196,9445804952208547520681),(1197,436895897662758932),(1198,117108324352147),(1199,954858789118541908),(1200,56631627382820),(1201,8560302678878136615048),(1202,833258850064269364),(1203,1157531217576067100),(1204,11879653440),(1205,680083678659026964),(1206,391859901389021204),(1207,47834460618772),(1208,124809067012292),(1209,8302007716801951219848),(1210,574473094970082794893887996036),(1211,1098999270056067285),(1212,869292046204256390),(1213,1040432130847695005),(1214,1031425481348817032),(1215,1040426632618418229),(1216,87971601817740),(1217,64874877460518),(1218,3691421734),(1219,50583374045204),(1220,574469467638996418572978274436),(1221,30240126828564),(1222,8560118005452407636032),(1223,9076626847213192241302),(1224,8560320698775009566884),(1225,8523368657784919367830),(1226,3837386668332527419400),(1227,70126220757662197494259848),(1228,9003074085041173471428),(1229,70126146975197199200444552),(1230,1040426632618418276),(1231,59380540940324),(1232,8560248627436069265541),(1233,8560118009301034098824),(1234,1026915284315185189),(1235,905324691513983121),(1236,124809335472341),(1237,90716957892709),(1238,572024230804987991),(1239,8302007697010741919880),(1240,118761551593565),(1241,9408947490659057287334),(1242,9224480051571094888658),(1243,959367336481202323),(1244,69826236915797),(1245,8523395679382683590806),(1246,8707908163813708046537),(1247,6789181034780523896965),(1248,819750800968704165),(1249,792728653582663789),(1250,1013420426136879128),(1251,725165861937872960),(1252,14966317174),(1253,8523595827),(1254,3837319124235667931153),(1255,51682885672982),(1256,3579051196402905620505),(1257,499958389490360388),(1258,4362215433),(1259,255045572327589054522597621764),(1260,50583374045252),(1261,1582191373794443236556237485244420),(1262,1099007517265797316),(1263,69826908004439),(1264,1108014716520554694),(1265,8560320698775009304709),(1266,67103352950441143751065734),(1267,73752924596188818204934349),(1268,1112518865702125732),(1269,3800358072196287201288),(1270,3800484172986323378212),(1271,64874877435911),(1272,69823915520289693616095396),(1273,1040457422434017446),(1274,7933005281335362977945),(1275,109961364119641),(1276,11544002613),(1277,328785314464317460),(1278,463918595274367017),(1279,8707786537483153735837),(1280,6161744002556537618502),(1281,9445795929614049476777),(1282,3247009808025748152345),(1283,73753182900152593737392292),(1284,972865490710093833),(1285,990898031430934668),(1286,3578997135614385790996),(1287,3136275277845557878804),(1288,3726679202636424093716),(1289,31435797948646748888268820),(1290,10469515316),(1291,7969961829224420925593),(1292,486445391383535689),(1293,414379550068875332),(1294,14610298737421724516418),(1295,7416460407477615337608),(1296,968375087236694163),(1297,9076870068535266394183),(1298,999920078253867162),(1299,1099008066954502308),(1300,414379000178352148),(1301,118207836004499),(1302,7969961814929762885768),(1303,4353927054535982620742),(1304,4353823444802960932889),(1305,3579082729849251667993),(1306,8264871011734195830873),(1307,4353895527688249614374),(1308,47832447205401),(1309,7895936130260004798553),(1310,752158315597078536),(1311,3394597273062567346196),(1312,73753035326200002047746217),(1313,454893802491289620),(1314,118761550749765),(1315,553993337607725076),(1316,131400163344502),(1317,436897548071485460),(1318,2576128491667288936085706539925510),(1319,126454307012661),(1320,3726638666391285735444),(1321,454911396825079828),(1322,6494033130150792765585),(1323,17046683713),(1324,792729753295814796),(1325,70730204146716229030150216),(1326,106115288596632),(1327,1153049061915754607),(1328,139650862661685),(1329,31435650374687562276347921),(1330,9113790571682373214404),(1331,531454996156563478),(1332,3394597273063909392389),(1333,15053020595190753755202),(1334,73752740128746430969446552),(1335,105564390989864),(1336,12886179905),(1337,70125113957525223174881433),(1338,3252549),(1339,1582186419313723367543556622385158),(1340,990887036314656913),(1341,8523792478),(1342,1582191373794258791633498526580740),(1343,7896071189864206508055),(1344,74357461333478982599090322),(1345,8560320691627646886052),(1346,128657491853484),(1347,716158662750707852),(1348,127005204226211),(1349,999917878961684551),(1350,609131789255712062669834862615),(1351,274854729019061305799199555590),(1353,1053962173263904832),(1354,4353827965997123420182),(1355,553993337607725124),(1356,9224480056518897189027),(1357,128657491853364),(1358,62870636635070971071570060),(1359,35667112104275346490728470),(1360,3732359554130909325815017267413062),(1361,109962438172777),(1362,15905800284),(1363,436900846740365337),(1364,8560284664479895593158),(1365,995412078834753689),(1366,414379549934125075),(1367,122604070322294),(1368,74357129233564152391721113),(1369,3837107435809445978117),(1370,531454995149824019),(1371,8523395679932774949014),(1372,3579064689608527872017),(1373,1053968771273293926),(1374,2576128492272046993798200480104454),(1375,463926291654434857),(1376,77379960363470937186582646),(1377,69827176439895),(1378,2576128492272047016320048250077190),(1379,463926292661215268),(1380,21103563479053288114964906377971564610),(1381,1044961020786090153),(1382,262470492148165809933201719312),(1383,8634058123378244501636),(1384,40878466961410817424006821977403351122),(1385,436899197540278292),(1386,1053962173263708200),(1387,67078128689202),(1388,69827176611919),(1389,436896998315434013),(1390,35736879570961),(1391,3837233542096906035205),(1392,4021804587618616844308),(1393,75566940622965967837773956),(1394,396363501889232916),(1395,48380659310599),(1396,4353900032386247475235),(1397,3579091738698311180320),(1398,3837251552646923583513),(1399,468400752277372933),(1400,3579082729849251667985),(1401,3246919713490326421521),(1402,486445941138989091),(1403,12214788148),(1404,468400752277348360),(1405,7231902889800170012805),(1406,3837377657284981891077),(1407,9003074083389556687011),(1408,807172572763133262769930436646),(1409,2393517471826331020040672383205380),(1410,9003074084491283210404),(1411,100063477383175),(1412,50583441154115),(1413,53332488683599),(1414,31435318297265438485454873),(1415,3579064697305511960584),(1416,572024230805069871),(1417,414381199403425860),(1418,752698978318211617057430175752),(1419,31435797948646747076198405),(1420,990887036516016261),(1421,58337054090504974547550261),(1422,262469585527588075253608267780),(1423,2048768509300306193827614299308036),(1424,292185285143085369019565654038),(1425,3136275277845490769940),(1426,486447590608248900),(1427,33551602663466231138893873),(1428,499956736397221924),(1429,4501537032622934736915),(1430,436899747295649815),(1431,396363501016350739),(1432,8707732492637753811089),(1433,1062977070777917636),(1434,436895898602250260),(1435,4501537039771236974642),(1436,32644834507276465109377092),(1437,1076460377775333538),(1438,1153027619828375712),(1439,572024230268117079),(1440,69827176415287),(1441,8523595831),(1442,3837386668332997222408),(1443,8560320693277451428004),(1444,14499438109751106387972),(1445,129203757678755),(1446,1040457421427155113),(1447,69826908110899),(1448,3246811622151735681029),(1449,8560302670631463493768),(1450,963840145755930691),(1451,38387305919409498479984711),(1452,1053968221517553861),(1453,454892702778163205),(1454,65289927305007552445276183),(1455,1040457421293019305),(1456,53330676416537),(1457,35667370430758769427931209),(1458,4949492321115697447297210518143141),(1459,572010484896292934),(1460,9002984002601856082053),(1461,33249297426088779860983830),(1462,2576170576490284032236265043787782),(1463,572022030170775590),(1464,38387748641263419956830278),(1465,831925026319303464896424378384),(1466,887268507200036962),(1467,7248568412),(1469,436900846807261209),(1470,436896998315434009),(1471,53332153114644),(1472,3984965149812410720297),(1473,486445941139406916),(1474,274854729019137892834475524142),(1475,70730204146700837344026786),(1476,973056536625205464232729034756),(1477,118780098020886115820675078),(1478,132043018380990154376873807476548587151364),(1479,148379895306585960579731324446134734209028),(1480,4353827965996116631574),(1481,1582191373794627758048966672064521),(1482,436900846605959193),(1483,35667112131297494144983062),(1484,125357748199465),(1485,9445804952208480247977),(1486,1053962173935091798),(1487,69823915659915026832359586),(1488,8523792494),(1489,9002979499001893167261),(1490,129208120172745),(1491,982954919004746136508650536964),(1492,972878685253345416),(1493,4685909893919766347805),(1494,436897547735506965),(1495,968391031162069145),(1496,36541956653704932515147708198584287634233619791890),(1497,32644834507274265884655636),(1498,454892702174224403),(1499,486439343197167636),(1501,604185469892033728732838142116),(1502,3578997135614587117588),(1503,954846687443263509),(1504,8560118005452542083217),(1505,391859898771775508),(1506,1026937276964839561),(1507,3246955748884884955141),(1508,3578997148809330630676),(1509,70125113957525223174865041),(1510,70125113957525223174865049),(1511,31435502800738821360656454),(1512,7951019038277249810684646955024390),(1513,70126146975193350909526149),(1514,8449514110450958409861),(1515,69827176489007),(1516,8449545644995675234437),(1517,70124486732196270763475077),(1518,8560118007651766509701),(1519,8560118009301034123397),(1520,436897547735506969),(1521,135252279746695),(1522,73752887684684622807498884),(1523,69826908110942),(1524,12886147096),(1525,2150185509078721673959301611405318),(1526,3837359656632313913361),(1527,31435650374687562141933576),(1528,120956816351372),(1530,3579082729848782200849),(1531,999917328065290387),(1532,1112518865903722660),(1533,116561118134325),(1534,1144042962843959422),(1535,3837377684774920298501),(1536,9003042551046480740553),(1537,137454725472410),(1538,900812295256481924),(1539,534854781291855219797339029640),(1540,972878684849709079),(1541,117660629778485),(1542,130857454854279),(1543,7121204408760111644817),(1544,8707908163812835532953),(1545,8707908163813036957892),(1546,999920078253867165),(1547,9408947492308324499622),(1548,120960977182860),(1549,69822679785494),(1550,463901001746030614),(1551,572013783833567273),(1552,1012665479947595263106229518340),(1553,119988322805682997972582406),(1554,10201079832),(1555,1744480360882367976155257424183302),(1556,10256777044239291965461),(1557,990898031430869125),(1558,414379549934166035),(1559,9003069581441411858596),(1560,990898031430869132),(1561,31435797948646747076239365),(1562,3579064689608527888401),(1563,224854423273500),(1564,1148545463832068262),(1565,120957017776285),(1566,436897548071370772),(1567,3984965149813551734804),(1568,486444290798067732),(1569,3394597273064513642521),(1570,3984965149811403948052),(1571,8117486221324723634308),(1572,1148544911861424294),(1573,7969822195092963901573),(1574,53199119402182096639008866),(1575,83569393803312),(1576,47832447229977),(1577,15033958496),(1578,17047224446),(1579,8523620439),(1580,126456722931765),(1581,7969898764533234868369),(1583,15436611686),(1584,105565330522165),(1585,6644228134),(1586,125355600715828),(1587,436895896656183321),(1588,1148553157259223184),(1589,9076843046385531412643),(1590,1153052362330144913),(1591,995412078766850101),(1592,6420192104062886551686),(1593,534855083523274103454310801542),(1594,1053962173263577112),(1595,11274821672),(1596,12886278184),(1597,869290396399902854),(1598,8707894651364685750405),(1599,1031443076219551877),(1600,4827797863492606607893446817030214),(1601,7969700589106730508424),(1602,7969700589106730508421),(1603,65288746474670217334145157),(1604,115459258237075),(1605,5977434210898963144769),(1607,779216205030457393),(1608,999920078253891741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475349,get4 s2475349 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475349 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd040048a790149 0x14cc5fb87df0686 0x228c1d881210dda 0x1e1436384c7099a) (w 0xcac3f585a91042 0x162c43788ad114e 0x116c14a40018002 0x190c562458b8c72)) (q (w 0x2de61d28b709523 0x17424d6c9ad1149 0x31c2373c67b0dce 0xc9c40e4bb98386) (w 0x21f262ec32917e7 0x73c0a44c71864e 0xdc444b4c8d80ce 0x324e1d28b66912f))) (q (q (w 0x31c264ac4c710f9 0x2fec43d4c978a72 0x21d45cb887c9933 0x325e64b83271106) (w 0x326e1878c8d111d 0x32340a481c30149 0x19f43764c9d80c2 0x32861d28485193f)) (q (w 0x292651c23f04c1 0x84c13082bd0596 0x329e0f385d2994b 0x32a622280cb0911) (w 0xec450b81a3091d 0x1c0433741a3823a 0x32ae29b8aea942f 0x29250bc2b1142d)))) (q (q (q (w 0x107c2b54cad8682 0x32c60e78cac995f 0x1d241e382a3142d 0x11c658814b0792) (w 0x68c08e86c11166 0xf1e1a180010b8e 0x173c11486431231 0x3cc1f789d70ba6)) (q (w 0xe8c233846501c6 0x14cc248848f0876 0x14344a685030ad6 0x17dc1e3881d0366) (w 0x1f4c43888771076 0x4360811d064e 0x320a1e3c9df18e2 0xd0c1a080a50e92))) (q (q (w 0xf1e25883c68793 0x68c44e8b791149 0x1f742e380010792 0x275e5578490929b) (w 0x119c452843b0cfa 0x208407a850d15b6 0x21bc0008301129a 0x2292180c3c70962)) (q (w 0xc0407f811d028e 0x11c4594147878e 0x68c36083430792 0xc0634f8c008347) (w 0x1b0422489c90921 0xf1c4ef887c878f 0xc9c0a3887b0002 0x121c33e8ac2828f))))) (q (q (q (q (w 0x21f429c84a5078f 0xc9c0a380ff023a 0xf261fb8702828f 0x68a459c60f1821) (w 0x441085a9023a 0x68e437832b0b8e 0x2ec4664147828e 0x1b0408e814f029a)) (q (w 0x419385ff129b 0x183c1e54147828e 0x51c0d145ff871a 0x56c543414798a6) (w 0x1fc64280a50347 0x10044bd87d10012 0x1afc08e88470682 0x4193888310fa))) (q (q (w 0x1f9c40e4847828e 0xca462b884712f7 0x10f41db89d8908f 0x11446438370876f) (w 0xa24452811d0922 0x1f9c3f585330a72 0x1f7400086c70dda 0x21bc0a388ab0d7e)) (q (w 0x11244eb4147908e 0x275e4ef88a4908f 0x23a20a3c14718a5 0x4540a748e9823a) (w 0x2a1e4d18988942f 0x1b41c68613079d 0xb144d08a8695b7 0x2532543c06d0c2a)))) (q (q (q (w 0x312c1b7494d861e 0x4744748a21131e 0x23a612186bf061e 0x265a086c10d028d) (w 0x90c35f86071502 0xf1e29c83c6931f 0x265e0a380011299 0x292510c30f029d)) (q (w 0xd04510811918b6 0x220c650887500da 0xc3c6388539064e 0x53464688cc9443) (w 0x2f8c5104a81861e 0x265c0a3830f0002 0xc3c000814e9443 0x273c5fd4b79828e))) (q (q (w 0x273c43d4bfb8a72 0x14e45bc80ff17f6 0x5325bcc99718e2 0x3fc1a080a50386) (w 0x104033806d192e 0x51c187800116f2 0xc140a74b79932e 0x8545a54305861e)) (q (w 0x326c08a830706da 0x1840368be516b2 0x11dc28f83050082 0x1a2434a8b7908ea) (w 0xc160a380011442 0x53c5d48043150d 0x1774482806d142e 0x51c1878001060a)))))) (q (q (q (q (q (w 0xc1653889970766 0x90c35f830f0611 0xf1e1e38c70860f 0xf1c4828c5b1959) (w 0xc3c54080ff0232 0x43450a43c78d7e 0x1afc5f188e9078e 0x51c1878001060a)) (q (w 0x44a689d6821b 0x6629810d028e 0xe44086c21f15f5 0x22140008a60828f) (w 0x114464440018002 0x1c9c15b8aee860b 0x1cdc39d8b49078f 0x191c1b3853d021e))) (q (q (w 0xb9c4e5803b082a 0x2844868c630ba6 0x24c4474c22f1246 0x23a2482c88d108a) (w 0x224c425894d8bee 0x24160978905099a 0x248c24387711121 0x2b0c5b389cb0cfa)) (q (w 0x1bba3b8c5390f06 0x19fc17b8b710b9a 0x20f442487839682 0x8ac297483d8a72) (w 0x219c1bd885a932f 0x16400f8b1693af 0x6ec115870f0e36 0xd5412c825f0352)))) (q (q (q (w 0xe0c2d8471b8bfa 0x2c1c20a8a8e942f 0x2d044e586ef0d9a 0x2a065a482f69443) (w 0x2b243bd85090f2d 0x10441d486cd0d9e 0x11f45aa8b711586 0x190411285e48823)) (q (w 0x110439880f8950f 0x1cc62328a1d004a 0x1922547cac50779 0x1bbc36682f70456) (w 0x1ecc29c8ac31396 0x1ece5b883a90efa 0x1cdc39d83c70e0d 0xb9c0c78647021e))) (q (q (w 0x307c050890d05ca 0x11621e3c22f1246 0x17dc60f80a118c6 0x2c43a04459845e) (w 0x17840f98b3a8e83 0xfe42da41f38bce 0x2bee193886c9593 0x317a59dc21f0735)) (q (w 0x11f409788e991d2 0x24c40008afb09ae 0x241648288f49697 0x23c25bcc7710821) (w 0x13344828b790ee2 0x40978b4b076a 0x1ccc07c49058932 0x8242208b4b8946))))) (q (q (q (q (w 0x92450884650402 0x2cec4cc4b7986f6 0x19943018a2707da 0x18a429b861b1102) (w 0x1eb453d86eb16f2 0x100443a86c70a16 0xc9c3e9887110ee 0x24140b58499025e)) (q (w 0xdac56c8b1e9677 0x3dc28484ff0cf6 0x290c12485b101ca 0xef25f1c20706f6) (w 0x10841bb86031446 0x14dc320861b0cca 0x1b1c3d68a7b0dd6 0x1674438887710ea))) (q (q (w 0x1a3435083271447 0x241426b86bd1676 0x180449a4b3b8932 0x31c259dcc991676) (w 0x12641da85c70822 0x6ec5104bfb899a 0x260c48487590456 0x14e45a086cd0d9e)) (q (w 0x21ec45c88d911d6 0xed42668bfb1122 0x448285c71676 0x298c53b48d98932) (w 0x2b14469856b0746 0x1bac596861b0c82 0x1b1c28587ad14f6 0x2274300813d1152)))) (q (q (q (w 0x226444f816b09ae 0x22ac2f488a30fb6 0x260c1158225102e 0x1ecc452413d8932) (w 0x205c09e83b5099a 0x2364443886f1146 0x4f624c8001025e 0xc123d9c50b16f1)) (q (w 0x14e45a148d3822e 0x241644888eb11b3 0x6140c1826f0e59 0x87c03f8293052a) (w 0xa243ee88d30fbe 0x4843d687eb0c52 0x4f463c472d8d8e 0xc41ce413d98a6))) (q (q (w 0x2de65ac84789677 0x31c25fdcc6110d9 0x6ec3c04c11898e 0x3042625c22b1442) (w 0x224a608cbfb11b2 0x312c17b489398ae 0x272c37786cd0d9e 0x316e4848ac316ce)) (q (w 0x16a409e80011821 0x4f6629813d098e 0x304601d803d05e9 0x1d62641ca970dd5) (w 0x1d665a086cd0d9e 0x7e2642c13d14e1 0x247417b41a98352 0x3cc1be895a83f3))))))) (q (q (q (q (q (q (w 0xbdc2108996990f 0x1bbc2b286cd0d9e 0x265e3768c1f1396 0x108450e87c10cc9) (w 0x1f06300850d0ad6 0x5bc342844103f1 0x227464387c10362 0x14dc29e861b099a)) (q (w 0x315c53d86eb114a 0x12643ed8899113e 0x444386c70f5a 0x321441f88211146) (w 0x6bc1aa41f9827a 0x4f40a041af856e 0x316a0fcc1f9114e 0x20bc413853913fa))) (q (q (w 0x126440f88191046 0x12143c086ee8f83 0x19f436686cf16aa 0x1f023c0c5391682) (w 0x7e426384d30652 0x2db23e0c001027a 0x42c17b829f0a22 0x2b0c4e586ef132e)) (q (w 0x227429c8077120e 0x221c41f8821114a 0x1f0444f88990fb6 0x134c09e84990002) (w 0x288203bc1f9098e 0x50445341f9853e 0x2bea03bc13d00ee 0x18c0a3413d8002)))) (q (q (q (w 0x247429e87588283 0x39407b82b706a6 0x260c1038a430e36 0x22bc465887511aa) (w 0x743e441479822 0x218406580fb12fe 0x260c4698a43044e 0x21ec47788f11836)) (q (w 0x4bc23e894d1172 0x18c0a745119822 0x234c3c280ff0f7e 0x18e44188691836) (w 0x1bac299864104fd 0xbe4112867f1396 0x43a13fc6bd05ea 0x24c4474471b8e6e))) (q (q (w 0x21d43008a228eb3 0x1d6435e83270b22 0x21ea3acc47d025e 0x26745cf4785864e) (w 0xc9c2ce84011106 0x11f44a687850eb2 0x18141af4759825e 0x23c446786bd075a)) (q (w 0x1d6425884bb10f6 0xd7e097847d129a 0xc9c43887b31101 0x30442588b99028e) (w 0x3fc4e48ab6828f 0x51c03183ad04fe 0x4bc23e894d00ee 0x4189835f0a22))))) (q (q (q (q (w 0x14ba031cc77027a 0xa7c17b41478a12 0x1b343678c4a86bf 0x2b0c3b889830dde) (w 0x21ec29c890916ce 0x1e02288cb5511d6 0x31c429c89cf1812 0x1dc09785dd0a22)) (q (w 0x18c09e80010626 0x1bbc14f81468a23 0x1b343678983076e 0x14e441e84111682) (w 0x2124425883b109a 0x403185111082 0x3fc13f4063827a 0x51e1d68ab7027b))) (q (q (w 0x1bac2d8861b17d5 0x1a0c17282e70eae 0x82450b427f8cfe 0x25d401983ce876f) (w 0x14461d185d2879f 0x8bc05080ff091e 0x2fca2eec5850be6 0x1d6a031c32900c6)) (q (w 0x2d3c17b47598166 0x1e0614c829b0ee3 0x14e4452872d10dd 0x1cb641088a314f6) (w 0x51c44e8be30f65 0x14e445285dd1156 0x22a42fe8a7b0a66 0x1f6c44c812f0e5a)))) (q (q (q (w 0x228c00084b1110e 0x125611784948bbb 0x18c41f80770bb9 0x1cb6195886e8bbb) (w 0x5a031c0630bba 0x5a22eec15d1806 0x39455641698336 0x10f4220810e8337)) (q (w 0x1f061c885c48f67 0x1f4241ec4591299 0x31fc20088d3063e 0xb9c48e484d8892) (w 0x12ec53182f505f2 0x7443a83a301fe 0x1f440a3848d0922 0x234c18f85330a7a))) (q (q (w 0x2134632840114f6 0x21c443b88830d7a 0x4bc41e8449103a 0x264c1d6813c907b) (w 0x21b4194883c827b 0xbe45ae8a7a907b 0x1dc000883c909b 0xc9c41d8063064e)) (q (w 0x1eec2118716907b 0xa7c2e686490a5e 0x242424286ef0ad2 0x19f436686cf05ee) (w 0x129429c8b410cfe 0x192646c887c8847 0xc9c41e87bb9126 0x5a4191483d8002)))))) (q (q (q (q (q (w 0x224e3638ad682d3 0xc7e469831f0fbd 0x213440b813d1155 0x21bc22482df0fba) (w 0x1dc2d4883f110e 0x18e000883d00c6 0xf1a03bca8d0bd1 0x314a09ec5f708b2)) (q (w 0xaf452c406380c6 0x16a610d8bf8878f 0x17a620a84130ddd 0x320a41ec0e5165d) (w 0x1c9c07c829f004e 0x43c39b873b0e5e 0x1c9a397c5e90196 0x1ecc375873b053e))) (q (q (w 0x17a439784670cfa 0x22042fd827e8cfb 0x1e0c208427f90ea 0x3dc5ad44118a72) (w 0xd54059856a8e5f 0xe940fc47838376 0x24245b886ef0376 0x304429c84230822)) (q (w 0x1d620ddc4b10bd2 0xa6c3ac41f98532 0x67a208c3550ad6 0xe0c5a5419f8a7a) (w 0x1a14172846708ca 0xbdc33e82f88847 0x14e40dd8b6e8cfb 0xd540fc856a8377)))) (q (q (q (w 0x67c17b867d0366 0xd944ec41b38f06 0x17a460881b30376 0x17ec12441b38962) (w 0x17bc51741f98962 0x18408688808cfb 0x11943e8842306ea 0x1a1417388d30512)) (q (w 0x1f4c438850b0366 0x436129812f103a 0x1fc10c89690529 0x229446987df0367) (w 0x18a414486ed0a72 0x1b1c41087ad0fd6 0xc9c086442390de 0x31c2086cbfb0802))) (q (q (w 0x2fec0868b550376 0x108a086c3290962 0x18c000810d0e5a 0xc9c3dd410d9932) (w 0x16b2211c4c70377 0xb9c13f89d3041e 0x2134375868305ca 0x21d42fd8b410a6e)) (q (w 0xd44408375071e 0x18410c807f18fe 0x234c14487d1003a 0x1f5422482530802) (w 0x1b1c43b88710fa6 0xc9c4368329103a 0x4086842300c6 0x1c92031c0010376))))) (q (q (q (q (w 0x131c4d641bb922a 0x1f74426427f8d8e 0x1fac18f87148847 0x2294224842316d2) (w 0x1a2403b431f85be 0x229422486c7063e 0x4344378c5704fe 0x60008063110e)) (q (w 0x18e109823d04c9 0xea2000c00118a5 0x15448e410d8ef6 0x4360868a9484ff) (w 0x2de2000c00118a9 0xc7e34c86d90dae 0x108e25f8813101d 0x1b3e36785370dd9))) (q (q (w 0x201a38ac3f51591 0xda41b288b9140a 0x61403f88088eb3 0x1044375481389d6) (w 0x2136025813a8823 0x22be112804904c9 0x22e617084470d0d 0x109c02d871d0f29)) (q (w 0x4ec0568ae50776 0x16e259846d0ad6 0x2dca38ec6410cd5 0x1e5638b8abd0f2a) (w 0x44538c671009 0x2b4c61681f69197 0x24920fbc4b301e2 0x183c5f384df0762)))) (q (q (q (w 0x17144f4861b0c06 0x16ac1fb88a90cca 0x11b4452843b06ea 0x18a45be8ad3166a) (w 0x3c444c889f0f5a 0x228c259850b0d8e 0x232c0fe88a7100a 0x232e00083271146)) (q (w 0x235609d802300b5 0x19aa474c4b315cd 0x17d41d549158c1e 0x2c0a1dfc3bf078a) (w 0x8ac5c949259692 0x10460cf8410929b 0x1b8a4baccaf0cd9 0x18ac371497f8c5a))) (q (q (w 0x15c300825e9307 0x1bb42098410932f 0x114409184908823 0x267631c86708827) (w 0x21624d6c21f0b15 0x3bc42649cf84de 0x27a601d8c26909b 0x2af2398c73108d9)) (q (w 0x15ac30d82b507e6 0x1bac5b087831612 0x6e425986ed0e72 0x6e4474850b0d8e) (w 0xc41cd44118822 0x6e4259841091d3 0x1b1c28588010fa6 0xd4422b88cb0002)))))))) (q (q (q (q (q (q (q (w 0x114c2ee44118dca 0x2fc406d80810d32 0x21fa0f1c15d03c6 0x1b941a884571196) (w 0x127420b44118822 0x18544b144b3887a 0x54c08c874892c7 0x228626a88a1029a)) (q (w 0x292045c08b037d 0x6fe30a82c51796 0x56608f815901b5 0x17762ee86d7002d) (w 0x177250bc51d0a4a 0x15c12e4a218db2 0x57450b817e9447 0x1fc0ae87d0945f))) (q (q (w 0x2966144818502fe 0x16b20c0c8790301 0x116a546c36506d6 0x21640bd8aad82b6) (w 0x2a6c3e8827500fe 0x296428e8525142e 0xca440e828903a6 0x2042ee4ab78faa)) (q (w 0x1740634ac997e2 0x5c0078a5a80bb 0x1e5c3aa823494b7 0x16b4592858918c6) (w 0x18f431a8a9a846b 0x2b9628e8c1495af 0x2cbe36c891f0fa1 0x2a6a4bfc51512fd)))) (q (q (q (w 0x204a59aca590a4a 0x2d2417c48139876 0x11ae340846a9697 0x2cea051c2a70145) (w 0x1afc63542a7880a 0x2d5635b8c169677 0x104a211c55d0845 0x16543ce44138d82)) (q (w 0x2d760ed8c0e8f3b 0x290242fc60310bd 0x180c17e4a418c0e 0x11be34f846e85fb) (w 0x2da251bc6b1146d 0x1ac42594b6789a6 0x299e4948a668967 0x31a23d8c4cd0f61))) (q (q (w 0x4c6524b69861e 0x12562f9849496db 0x32722f9c6730dcd 0x244d646738012) (w 0x26619280988dcf 0x1d024d6c36b163d 0xc9c3a8440f881e 0x116635684588e83)) (q (w 0x1da0a3c6af028d 0x2c2c3ca40779252 0x1d4634f879c8d5b 0x4a23cac60d0f61) (w 0x1aec5b441298d7e 0x125635984948f3b 0x9223d2c5fb0f49 0xa244094249895e))))) (q (q (q (q (w 0x62c4e582f88f63 0x19fc17c418b831a 0x2b8a0c6c1870312 0x28e2409c00f0032) (w 0x1efa4e5c6af169e 0x18b42d64ae382ba 0xfc01e85d29617 0x2c7e51787be807f)) (q (w 0x2d3e036806117c9 0x149c5b4c51f0bb9 0x9fa0f1c1e316df 0x2d64238427f809e) (w 0x11c634c86d70db2 0x3a5b8c44913c9 0xdb25b9c51d0a4a 0x16ec59d8b798066))) (q (q (w 0x2cee2c88603144e 0x30ba5bec39708e5 0x2a1c17a4b938b26 0xf024e5c1071396) (w 0x110c2424a8786fe 0x2e4451c448589c6 0x2e6615384729723 0x2e42465c9291195)) (q (w 0x1b645ac4b91820e 0x2f8e31b85ba9797 0x10a25f2c22505e9 0x602214c7130f22) (w 0x1b5c4da47918102 0x2fce31b85c4936b 0x25225fdc539154d 0x8c44ed44a7894e)))) (q (q (q (w 0x252617b82f90466 0x214440e81d314b1 0x1e5c3d086ec9813 0xca460447a195b2) (w 0x4208880e9813 0x303e35186e506a2 0x202600880091011 0x13f40bd8aa51225)) (q (w 0x21e405287b100f6 0xd041a1880908b6 0x1b1c60787ff0512 0xe623d8c3290ff6) (w 0x2284030821900fe 0x285c18787d10682 0x302455b82890a4a 0x303c3ea881d0802))) (q (q (w 0xe6619383290f62 0x2eca3d8c6150cdd 0x12d42fd87a505da 0x23c29748a186f6) (w 0xd9c55f408f8f42 0xd5209ec6a3027a 0x2c9c29787450116 0x17a429f85410e22)) (q (w 0x1d162828b128117 0x1a8c375808b011d 0x2c243708a8c811f 0xdec4e98745011e) (w 0x1bac4bf8a7b096a 0x612047c6a30d8e 0x19843cf807f16e6 0x235c0e98289145e)))))) (q (q (q (q (q (w 0x2a123d0c82710b6 0x1474292808b0c32 0x74c0a3848310c6 0x14cc2ae881b10d2) (w 0x25fc1298ab709aa 0x1e8436386eb14f6 0x304409e8327011e 0x157435185fd0bd2)) (q (w 0x1b844ec88bc8907 0xd944628a8d028e 0x23c3d084d50906 0x4f42ae8a7b0a66) (w 0x1a8c2fe85e91822 0x3094607832915f6 0x120e1cc8afa827b 0x1d143708b090e61))) (q (q (w 0x12d41bd8a19158e 0x99416688508e63 0x174c4b0822503fa 0x258c5a983a306ea) (w 0x21d426a861500da 0x161432187311076 0x1b1c351897f064e 0x51c3308b9c8e63)) (q (w 0x220c045851d0a4a 0x21c440e88511812 0x1b45a9837513a6 0x1e8441d84d50c2a) (w 0x25fc2998731011e 0x15742f48a7b0dd6 0x22e19386c70d46 0x147429286611535)))) (q (q (q (w 0x20744288c091106 0xca404585ef064e 0xe6409e8c25181e 0xc9c440408b8906) (w 0x2fca045c7850116 0x1c74374408f8716 0x51e5b285bc827b 0x6021ccc40511d1)) (q (w 0x2452142c2850582 0x20451044838862 0x29645f881d71136 0x17a63ea815d142e) (w 0x1b9c0ad81c702f5 0xa242f487d100fe 0x10042088327103a 0x2602398c3290d46))) (q (q (w 0xa54160845b10f2 0x10442f487d100fe 0x1e8635182890faa 0xc8c03f82a90301) (w 0x60634d8695165e 0x13f40b086d9182a 0x18cc31d86e31536 0x29ec29987a10c52)) (q (w 0x1f5436386a30822 0x116c4e747a18512 0x60c0e3887902c2 0x21b245ec7d514b2) (w 0xacc16989ed111e 0x9d433088591106 0x22f428e85251536 0x1e840fe822300fe))))) (q (q (q (q (w 0x220440e87d50512 0x1a8c1298411064e 0x100439884570d42 0x10342f487d08f43) (w 0x6022f4c289059a 0x1b640b082890faa 0x6044e48c148303 0x18ec3718a9b09fa)) (q (w 0x1b1c2f486290c66 0x100435086a3103a 0x104422b8c77064e 0xca43d087310d46) (w 0x30fc370846c8823 0xa4a2f4c5fb06f6 0x1b5c601473180fe 0x16c45c785ac8f43))) (q (q (w 0x1b8a45ec745135a 0x118c2d0c6870b42 0x23a63638ad8918b 0x214248ac9ad0b61) (w 0x14cc276496394b2 0x260643c8b3489db 0x119a4e7c0171025 0xfac4e749ed887e)) (q (w 0x288603583cc939f 0x280a35ac6b51721 0x3ac5e14a2f886a 0x2ade1d48a94954b) (w 0x17e02f82190069 0x152428e81811829 0x17741a387908303 0x16ba3c8c15d142e)))) (q (q (q (w 0x4c3d34a1796ee 0xb1416680110012 0x2b1e08380a0858b 0x2b660c180b702fd) (w 0x2954312842d1535 0x1fc165892d118e 0xf1c43c88dd0432 0x1e443e8807f0432)) (q (w 0x2602216c2890faa 0x18963ea826f04ea 0x231e314845b1225 0x2c0c27e867f0dc6) (w 0x237443c80a714b2 0x21dc19183470692 0x1aa403f801d10e2 0x1f441a2862510da))) (q (q (w 0x60414487d50f22 0x10040c0842d18ee 0x10b646a846c8303 0x1d7415c48d58a16) (w 0x1aa417a8b4b0532 0x26fc30582508573 0x21f418287d117ba 0x3bc15c80ff020e)) (q (w 0x21b40538c4f11aa 0xd1c1a288dd062a 0x1f4c25c8351025e 0x100414488710faa) (w 0xae643f82530372 0x15c58743058302 0x1e4c39183ef084e 0xad433b892508ca))))))) (q (q (q (q (q (q (w 0x313c56e884d0ad6 0x1f4c097886d0d52 0x6e4285887110ee 0x213663b83450972) (w 0x6060c0887f060a 0x1a2402384970fdd 0x152457243058d1e 0x2f42db803491ab)) (q (w 0x1894145829311ba 0x1e443e8807f043e 0x1a843ea868f11aa 0x1004144818108ae) (w 0x21fc42682b9006b 0x245201ac327006a 0x2f628484ff08c6 0x1b541a8803514e1))) (q (q (w 0x6063a18850806b 0x295a15cc20b174d 0x2a1201ac411006a 0x85413144118a3e) (w 0x14261218c4888c7 0x9ea2dbcb5917c5 0x189630a821b071a 0x5fa3a1c51f1831)) (q (w 0x18dc338479182c2 0x235656c889a909b 0x105620a87b90c95 0x97a325c3f50b59) (w 0x17d42e947b9840e 0x2489c6a7074a 0x1dca48ac1dd18f6 0x301c0a74925831e)))) (q (q (q (w 0x3dc05e8248925b 0x12bc2fd8a1301ca 0x33434340bd86f6 0x7c07e80cf019b) (w 0x2672124c1350272 0x8ec5b644af8c22 0x267635b89b29303 0x23921a5c9a70695)) (q (w 0x237c14849a78662 0x1ec44549b384ea 0x295e36b869c9427 0x260a538c4350cdd) (w 0x1b5c5e549838d92 0x22b646588ac95cb 0x29a2465c5f91445 0xf242d840ef81de))) (q (q (w 0xea424486810b5e 0x89c11787070ef6 0x290c06f80ed05f6 0x12b435485fd040e) (w 0x7f44c643c9820e 0x14c0db8138931b 0x18f431a8a929447 0x2c4e112898494d3)) (q (w 0x1f7459ac3270fa9 0xe3c1c48ace96a7 0x29963448a64959f 0x110c58e8beb1615) (w 0x76c4454443888a 0x45c249444586c2 0x10141d04b6588a2 0x184c3e043a18062))))) (q (q (q (q (w 0x120c1588878880b 0x4840ae828502ee 0x15c23d44838c72 0x6940e988050f83) (w 0x120c142889d02ee 0x85c10f87df02ba 0x1f9c3f581210fba 0x131c1878a2c850b)) (q (w 0x1644503448380da 0x210c39887de940f 0x1c2a398c2890bba 0x99a385c52303ae) (w 0x228a516c06d0c1a 0x1f7a5b6c1210a46 0x6140bf807f02ba 0x323c3dc4b738512))) (q (q (w 0x56c45d8049005a 0xd1403f831302f6 0x147c5b488430fbe 0x2db445180010a4e) (w 0x24a41298b730242 0x25b4c2890bfa 0x2da40e98bb9068e 0x649488550fba)) (q (w 0x3c42ec86e11889 0x130c53f823696d3 0x96c09c8299114e 0x15c4cb850108e6) (w 0x1c0c4d683750eaa 0x16bc4cf85b50e0e 0x226438a86e115ea 0x228c5da87db113e)))) (q (q (q (w 0x81c2fe801d16d2 0x1fc3ee88c6803b 0x11cc24c801c846f 0x16d433d83750dc6) (w 0x60c0c982370b5e 0x2da4451885500fe 0x760d285fd040e 0x226c04086d91525)) (q (w 0x5745f887a115b2 0xa243ee801d0fbe 0x3044e1401d90aa 0x149c28f8843142e) (w 0x1f7400e84fd02f2 0x21541038b691146 0x2ab4148401d8bfa 0x285c03f862902f6))) (q (q (w 0x147c0f188430fbe 0x2dcc27e8b6d0a4e 0x20145b488a3003a 0x1f7442a82890002) (w 0x1faa000c2070bfa 0x20144e3801d96e6 0xc7a0bccb6d0aba 0x29a446041938d3e)) (q (w 0x1a7c23c869b0896 0xa440ba889a846f 0x71c43c845b04de 0x1f745b9870b0326) (w 0x44548b6d0c72 0x1faa18fc8a30fd6 0x1cc2142c28504f6 0xa2431c87df02ce)))))) (q (q (q (q (q (w 0x1a1417787eb03fa 0xe444b68a05114a 0xa1407883750716 0x22a425c8b6d0c1e) (w 0x59e0bc831f0002 0x227450781a50039 0x5e418f80f102ce 0x1124600416796da)) (q (w 0x129425d88a5113a 0x1cc20bcc69f0932 0xa16293851f14d2 0x1f7c18fc15d11a9) (w 0x2dcc0c98237072e 0x64e14487dd050a 0x26dc06d8777110d 0x1f7c0ae844d03c6))) (q (q (w 0x22a41448193043e 0x201453c88dc8327 0x78e3ee81fd0bb2 0x29a439883950815) (w 0x1f7c03f818302c2 0x6942b5841f063e 0x78c14487dd16e6 0x22b4090850b0daa)) (q (w 0x445481931146 0x64e3f58167114e 0x64c25881791145 0x44548167114e) (w 0x59e30789bc8003 0x1442b580b304bd 0x44374179836e 0x64e1d286b48003)))) (q (q (q (w 0x2c7a0f1c93315fd 0x76429182891632 0xcac62c8869106a 0xa161c1870c846f) (w 0x15121cac50d1465 0x1e3438987051622 0x8c1f783870ede 0xe541dd80ad020a)) (q (w 0x256c5698a470ace 0x1aa4075813b026a 0xb1a1c3c50d0972 0xa6439543958666) (w 0x143631487388777 0x1b8a2a2c02d018d 0x317a385c6cb0a02 0xcac441471386a2))) (q (q (w 0x1cc649488b88e2b 0xbec07680df1239 0xb7c4948c35026e 0x131c23a4755961e) (w 0x5740bd478d8892 0xa2414a821f0f7e 0x22ac31c82d1134e 0x20d44348a130fee)) (q (w 0x22ac44187f70656 0x8ec23148798e26 0x229e0308bd288c7 0x28ba43cc87911f5) (w 0x25c30a866f0c46 0x293c4414623886a 0xcc419984ea915b 0x20d445587f7134e))))) (q (q (q (q (w 0x22e644188690656 0x2394478851f1631 0x18cc1e387ad1576 0x86403f86290c76) (w 0xa2445c87bf0366 0x1fdc195883510d2 0x1bec47f86c71106 0x2aea45cc7131156)) (q (w 0x2c6431d86330a3e 0x2dbc0bf41b38366 0xa240d987bf02ba 0x6ce45587f7134e) (w 0x21a2222c3110889 0x142c50841b38366 0x20d40d988f101e2 0xb5c22288150e2a))) (q (q (w 0x1c4c45588b910f2 0x222a0d9c8830fee 0x6cc46b83350c46 0x1c4c45588b905ae) (w 0xb0c44541b38fee 0x22ac45687f710d2 0x29741b042c38e26 0xb0c44582db03aa)) (q (w 0x22ac3fb81b3115a 0xe541b042c38e26 0xc5a222c9a7072b 0x1fdc45684450366) (w 0x1c5638988ab065e 0x23d429984c716e1 0x1dcc62b8a7b01fe 0x225438a80bd11e2)))) (q (q (q (w 0x24a447187f5065e 0x235c4418879040e 0x23fc0d9884f0586 0x1c4c45587f7066a) (w 0x88c0168a1e8587 0x16743fb888b1662 0xcac41a88690512 0x21e40d987131156)) (q (w 0x269c0bf402d9106 0x1b8c55d84fd02c2 0xb431486330c76 0x1bec47f86c70fee) (w 0xb0c195883510d2 0xb644187131156 0x14e440a84c711e9 0x13f43768bb508e6))) (q (q (w 0x1b8c1ba858717d6 0x2e0457a85af0e16 0x24a437d88ff0d8e 0x235c05e88f10bfa) (w 0x213c10388e3005a 0xb0c44188790366 0xb0e3fa87131156 0xa240bf8b1915c5)) (q (w 0x2aec03f89b28e2b 0x2dbc293851f0f7e 0x269c38a82890fee 0x2f447882c30c52) (w 0x21a441a802d11ae 0x6cc42782070656 0x1fd438988ab10f2 0xb644188e30fee))))))))) (q (q (q (q (q (q (q (q (w 0x9aa05ec2b91439 0x2b6a0d9c06d0622 0x1fdc50942c389a6 0x170e10f85c28e2b) (w 0x220a3dfc0a90785 0x3c42f447f5846e 0x1c540c245e98972 0x20d40ec81210e2b)) (q (w 0xb447c88830656 0x21a440a80351156 0x20543fa88f0902b 0x1c523fac02d11f2) (w 0x1fd438988ab03be 0x21a441a802d11f2 0x1c4c44181210656 0x23e4441823711e2))) (q (q (w 0x27243fc402d805a 0x130c12b848f046f 0x11c0218a390fde 0xcac3de42578d52) (w 0xcbc59a87de8e27 0x1f6400980090022 0x1f663018c0c8e2b 0x14cc2a68a7b0ff1)) (q (w 0x12c43f787f1091e 0x10c00887c9093e 0x1aa402380130012 0x25ca3f8c4990e2a) (w 0x2d4c24c80410086 0x123c35c82368feb 0x1fd451d8237929e 0x4c00480430022)))) (q (q (q (w 0x126438a86a9008e 0x13a43c647f58fe2 0x123c34486b90aae 0x28d425287ef129e) (w 0x12643f887f50036 0x4c00480430022 0x2d4a3f8c09b008e 0x104021814b03a2)) (q (w 0x4c00480110e26 0x142c00d47f58faa 0x4d42b08906902b 0x8da41ac715020e) (w 0x1f2211bc0470086 0x4400d82370a16 0x205211bc0130012 0x205600980090022))) (q (q (w 0x1ccc40a851301f9 0x158409c801f0946 0x2a9c62882e505ce 0x41c3f080371472) (w 0x4400d87ef0e2a 0x1fbc41a80130012 0x24008801b046e 0x1fc400987f51012)) (q (w 0x1fe211bc7150d52 0x4400d833517f6 0x1fd440487150012 0x3b45ad48158026) (w 0x205640a87dc906b 0x2d2c1aa82990e45 0x15ac00f80ad05ea 0x6e448481350272))))) (q (q (q (q (w 0x1fa401b8107102a 0x24008801b0fc2 0x1fc400987f51012 0x1c8e11b87150d52) (w 0x1e1c2ab84e902fd 0x1f2421d8c428f0f 0x10c008894f0926 0x205602380130012)) (q (w 0x1f5440a86b90f0d 0x159c0d281ad0f7a 0x1c8c3f7848f0a66 0x6c04d80470086) (w 0x1fd440480090022 0x8de11b87f10026 0x16b2391cbfb0e29 0x1f523c3c99f0052))) (q (q (w 0x1c5400f80211316 0x1c543428a388feb 0x213e16f87d4902b 0x4d42b581710491) (w 0x25320b8c0ad0e66 0x92638a87e10fd2 0x8cc3fb860d1871 0x8ce38a8047008a)) (q (w 0xd8c25181b702e1 0x9243e682330fea 0x19fc34182e505ce 0xdc51c8c5105ea) (w 0x1c8c3d584570fc2 0x136440a84870a76 0x41c11b847d09ba 0x1c5435487f11012)))) (q (q (q (w 0x4c00480110036 0x6e419a87dc82e3 0x1eac08381710272 0x1fc400d88090e46) (w 0x4c00480110e2a 0x8ce36e871482e3 0x1f843f4820514f9 0x182c3fb42498e2a)) (q (w 0x18443f98b5b1292 0xd8e38a87e10fd2 0x1f341b182d704c9 0x11402089850492) (w 0x6c0dc87dd036e 0x262c0fe80090022 0x4c40482330262 0x4c63ea87150d52))) (q (q (w 0x96a0dbc9ad0b5d 0x15c4cb89eb0776 0x92602b89948467 0x160c35e83210d39) (w 0x25a42d887f71192 0x88c1ce85fb12c2 0x1e9c3f284490fe6 0x7f400880130012)) (q (w 0xacc4cb422386ea 0x86c13a87cd0522 0x1f94536822316b2 0x5c43f78237098a) (w 0x1ef40c187430f4e 0x262c004801101d2 0x4c40487d503fa 0x1b840db43218e2a)))))) (q (q (q (q (q (w 0x159c20e85fb0a02 0xc1434f85330fe6 0x1fc43f480370086 0xc842dc8222836f) (w 0x4407487bd0306 0x7f44c58a6d0012 0x1c5400988090faa 0x5c43f78237098a)) (q (w 0x96c5c683c48447 0x1f3455180570eaa 0xdd411182a70436 0x6c3f087e914da) (w 0x1fbc11b84c50fca 0x1fc440487a702e2 0x243ea81fd0e2a 0x23f2111c0110026))) (q (q (w 0x18cc36b827505a2 0x88c28f852707d6 0x2d4c1a887a7036e 0x262c06f80e90f7a) (w 0x24008801b03fa 0x1c543f887d5178e 0x1fbc11b84c50fca 0x4c4009880902e2)) (q (w 0x9d4168828c836f 0x147c29383eb0c66 0xa3413a83ea8447 0x175a182c2d113fe) (w 0x24c64885330aa6 0x1fbc11183050643 0xc1638a86a902e2 0x18cc31d832107d5)))) (q (q (q (w 0x2d4c3d38223060a 0x5c43f787150d52 0x4c3ea832b0f7a 0x6de0db80090022) (w 0x10ec4dd89490059 0x10c2b58c43015a 0x14cc38a87e10fd2 0x262c0108b950a16)) (q (w 0x137c3ea80f108f6 0x6c09881b70f92 0x202411b80090022 0x1c5435487f10026) (w 0x1c5442781710fde 0x147c29383ea8263 0x324404083ea82e3 0x1eac5aa8171030a))) (q (q (w 0x2400885330a72 0x6de02380450026 0x5fc040816107d5 0x175a0b8c171030a) (w 0x1fdc0db817116aa 0x22ec18887cd13fa 0xcac3de87a703a2 0x24c02380450082)) (q (w 0x4400d82f10136 0x134c3f280130012 0x8dc09884c70fde 0x2d4c38a86a90faa) (w 0x964055825a808b 0x15ac05483be808f 0x1dfc3938ac506ee 0xa7c30d87e50f2e))))) (q (q (q (q (w 0x1bac26687370e76 0x1ce429b87ef021e 0x175c5968c570d8e 0xcd43b989850ff2) (w 0x142c5a987d50336 0x24c3f087e9006e 0x6c3f887150d52 0x1f24098812f046e)) (q (w 0x4c0088009008a 0x10c2658972808b 0x10c4d740ab8082 0x29243ec41318082) (w 0x2cc1e241718d8e 0x1cbc1bd87b9123a 0x9fc3fb81710fe6 0x205c3fc81090216))) (q (q (w 0x1fa419a8773130a 0x1fc43ea82df0fc2 0x1fbc3f287150d52 0xc4455187cd0156) (w 0x10402187c50292 0x1144e287dd03b2 0x141405e404182d6 0x18d45db87f30a2a)) (q (w 0x1f843f480370c52 0x150c2eb40438c32 0x41c08287a3066a 0xb243e682551846) (w 0xfac13a8043051a 0x5540b0808101ae 0x4840bf81850f4e 0xdc00980090022)))) (q (q (q (w 0xb7c2ae80930fc2 0x7f402287dd03b2 0x1f5402080f11316 0xde38a86a90fe2) (w 0x4c2020c50513d9 0x95c404404389a2 0x4c01b895f0086 0x11404e809b0126)) (q (w 0x1f7438a87d505be 0x4c00480110e26 0x1b0a004cb350faa 0x180c01640118b8e) (w 0xde2e383b08027 0xeca021c5c70cb5 0x164401640458b8e 0x26e2cb802c8127))) (q (q (w 0xb204ec6510059 0x179c01640ab8bc2 0x4262f1802c81af 0xb2085c5e50059) (w 0x171c12841318bd6 0x5c62e387e282ab 0xb20cdc6090059 0x1afc01641b78c0a)) (q (w 0x8de2e386168447 0xb2128c60d0059 0x182c01642558c0e 0xc162e3882484af) (w 0xb2190c6bd0059 0x175401643638d6e 0x90e121802c86ef 0xb21d8c5990059))))))) (q (q (q (q (q (q (w 0x195c01643b38c9a 0xefe329802c8777 0xb21d6c3ad0059 0x177c016423d847a) (w 0x906120802c87d7 0xb2125c24b0059 0x264c0164247848e 0x13664f9802c883b)) (q (w 0xb226fc9f10059 0x16fc016454391da 0x165e2e389308b23 0xb22ccc9270059) (w 0x2b4401645b9960a 0x1756513802c8b7f 0xb22ebcba50059 0x1c2401645df973e))) (q (q (w 0x178e5a6802c8bc3 0xb22f2ca890059 0x1d0401645e78cc2 0x180e42f802c8bd7) (w 0xb2127c5c7049d 0x1e540164307860e 0x181e520802c8c0b 0x23da304c9990059)) (q (w 0x243c016460b8b8e 0xbf617e802c8c1b 0xb230bcb9b0059 0x4a4016464d9296) (w 0x26604c802c8253 0xb20f9c1f30059 0x18c0164651931e 0x194e5af802c80c7)))) (q (q (q (w 0xb232bcb3b0059 0x2784016465b9396 0x1426284802c8cc3 0xb233fc99d0059) (w 0x281c01646b7945a 0x171e2e38622805b 0x95c111824301ad 0x185421a8a208c47)) (q (w 0x1afe262848c8d7b 0x62629e81890acd 0x2462361c7ed110d 0x1b766198041185a) (w 0x292384c3a715d1 0x2418240a58012 0x1c4e004888a860b 0x226a38ac009111d))) (q (q (w 0x2437847238012 0xb1e00482c68de3 0x116a152c0090549 0x2446d445b8012) (w 0x1d0600488dc8e77 0xcda060c0090181 0x240bb43378012 0x1d0e00489e482ef)) (q (w 0x237a1edc00907b5 0x241b847558012 0xf9e00483e686e3 0xf923bfc0091311) (w 0x241b943e58012 0xdb6004836c86e7 0x22d215fc009057d 0x2447247958012))))) (q (q (q (q (w 0x1ee600489788f47 0x31ca306c0090c19 0x2463d47c58012 0x1f3600488968f93) (w 0x195a2c5c0090b15 0x240df46578012 0x1f560048812837f 0x2de220dc0090835)) (q (w 0x241a547d98012 0x1f760048bb88697 0x269a3f0c009159d 0x2418f47e38012) (w 0x1f9600489b2863f 0xe523f4c0091229 0x2422243958012 0x260048b1a888b))) (q (q (w 0x1fbe22483210d39 0x54138828902d1 0x20f407b89ac82d3 0x1fce08c80a48fe3) (w 0x1ade18782430d6d 0x120e2418037175d 0x42a3fac4c50839 0x27437b47f784ae)) (q (w 0x20261d68b648ff3 0x20c4389807b1861 0x295410c88589027 0x13ac18d84ef0036) (w 0xa2403d881302f6 0x1c4c0ea83330662 0x11bc23c401b9062 0x11be34f838d168e)))) (q (q (q (w 0x19fe00980930cfd 0xdca409c31114e5 0x1b41d748158b2a 0x142618785090c1a) (w 0x2642306c2a11381 0x24c0b348258c1e 0x9d431a82929063 0x213e18a826a907b)) (q (w 0x19a242fc6151799 0x18e4308828d0556 0x1dec58048698436 0xdec36e87970452) (w 0x1a04020846d1306 0xcac43f487988ce 0x2194168801a90ff 0x35a00dcc5310fe))) (q (q (w 0xee455f48658746 0x19921dcc96113d6 0x120434340bd817a 0x1084287856a8903) (w 0x105e254841690ff 0x204a441c4c11619 0x24a4474488b85ae 0xc9c19a889e911f)) (q (w 0x220a447c88f11ce 0x86c01648838c02 0xeb406b48958d3e 0x133c00d48978642) (w 0x7660ec801a899f 0x6a37ec6fd0035 0x1bfc00d44d189a2 0x75e0eb801a8dff)))))) (q (q (q (q (q (w 0x6a0e9c1d30035 0x1be400d45238a46 0x1496292801a8df3 0x6a290c5210035) (w 0x153400d442b8856 0x15262a4801a8a9b 0x6a2a5c54b0035 0x15c400d45518aa2)) (q (w 0x153e2a7801a8ae3 0x6a218c4310035 0x10dc00d44338866 0x15be2b7801a886f) (w 0x6a26ac4d50035 0x132c00d44c98992 0x130e261801a8997 0x6a0efc1df0035))) (q (q (w 0x147400d451b8a36 0x151e2a3801a8a3b 0x6a0e6c1cd0035 0x71c00d41cb8396) (w 0x7860f0801a838f 0x6a0eec1dd0035 0x15dc00d45818b02 0x15ee2bd801a8aef)) (q (w 0x6a2bec57d0035 0x15fc00d45798af2 0x14ae2ae852a8037 0x155a2acc55d0ab1) (w 0x157421c45578aba 0x13762ae84dc8873 0x14b2294c55d0a51 0x157426b452d8aba)))) (q (q (q (w 0x15762ae870089af 0x1fa22bfc6111595 0x147c6484701812e 0x202626688088fd3) (w 0x288a445c6151115 0x1abc0c5489b897a 0x16de1ee85b68317 0x105a124c5f90491)) (q (w 0xd4420d44178d62 0x261a880088837 0x25222fcc6ab1941 0x6b41c346b38d66) (w 0x13540ef8580870f 0xb1c1df866e913f 0x10c433848ab814a 0x15ec0618576915b))) (q (q (w 0x22d61d686be8187 0x15da45cc4370e75 0xf2a463c42b0a42 0x151c1d685d70fc2) (w 0x21da3f0c431099e 0x10cc1e84877911e 0x13342a780a50e92 0xeb426483ca911f)) (q (w 0x10cc0f0801a8797 0x1ffc01a88549193 0x13dc27c869c91ab 0x13c627884f289ef) (w 0x2bc279ca3d0611 0x14409b813b01fe 0x260c4bf86dc80a3 0x17f425c850b148e))))) (q (q (q (q (w 0xfe445e44f990ee 0x1f3c2348bb30882 0x1b7643b85fd10ae 0x174a46bc54b0af1) (w 0x2e1a179c68305e6 0x90c32648db8032 0x2c00a82208c9b 0x8862158580802b)) (q (w 0x83a46ec87713b5 0x21dc387420f90ee 0x237e43b8a1c8e1f 0x1c9a048c8770121) (w 0x21dc38b472790ee 0x238e43b8a6a8e2f 0x1c423cbc8770f2d 0x21dc382471190ee))) (q (q (w 0xf5e43b83d68e0b 0x199228cc8770a31 0x21dc4a8466590ee 0x239e43b8b0291cb) (w 0x2c720e0c8770381 0x21dc33b48e990ee 0x23b643b891c8cef 0x2faa478c87717a1)) (q (w 0x21dc5d848f590ee 0x23e643b8a7691ef 0x26b20d4c8770351 0x21dc4f448fb90ee) (w 0x7de43b81f691fb 0x9fa3adc8770eb5 0x21dc11a427f90ee 0x1ace43b86b2846b)))) (q (q (q (w 0x2462214c8770851 0x21dc45e48ff90ee 0x241e43b8acc917b 0xe1a221c8770885) (w 0x21dc3f8438790ee 0x21e643b88788fe3 0x237a05ec8770179 0x24261c2887794ea)) (q (w 0x22d619084491169 0x1f823fcc3630ff1 0xc841d686bf0336 0x146c48046bf8892) (w 0x2e4c5dd47e18896 0x734455490f8d3e 0x2f12455c6ff03c2 0xf2c2c083d11552))) (q (q (w 0x66c26483ad1156 0x13d42ab49158862 0x19640e588d69233 0xe2c12380190e92) (w 0xf2c26c85df07a2 0x10c42eb8321075a 0x236a123c19b09aa 0x150c301894513ba)) (q (w 0x24c34f838d0fc2 0x123c125888e8a87 0x135408e84d9075a 0x19aa123c2470497) (w 0x7d43ec448f877e 0x1b5c31385e7002a 0xecc5c989dd0c62 0x1b6445840158126)))))))) (q (q (q (q (q (q (q (w 0x88c32641f58dae 0x18c60f087128baf 0x1bcc335464d967a 0x1ac13246f38ce2) (w 0x22b630a88ac911f 0x10e246bc2a90149 0x10dc00d48db812e 0x249e21883d0923b)) (q (w 0x24c60e681e10149 0x29ea4a2c45b0cd9 0x19044a249498d46 0xccc38986eb086e) (w 0x12fc32089749297 0xb444a586eb035a 0x2536363894b0a26 0x254619083ad0cb1))) (q (q (w 0xa3405b819711ad 0xb3450140b7852a 0x256e2548c9291af 0x171a359c0a70d65) (w 0x153c00d45c785b2 0x8ac5c241cd839a 0x1a8c17b86eb14f6 0x15243fc495f8d8e)) (q (w 0x16ec1fd86668ff3 0x25d60eb80a492e7 0x19424bcc5f516c5 0x1052183c307022a) (w 0x145c2364651853e 0x263e38080a49313 0x264e30a843107a5 0x63c14f89d30829)))) (q (q (q (w 0x2a5451b85cf139a 0xe942c2837b0966 0x12ce3098990882b 0xc6c0b0880d17f9) (w 0x1e8c19982bf02f6 0xafe389807b0662 0x19aa3d1c6330fc9 0x13542c043eb87d6)) (q (w 0xbea3f2c43103a6 0xa0e16f82831412 0x1e8a406c2091565 0xfa42ee87ab00fe) (w 0xafe14482bf07be 0x1e8e3b980ff16b9 0x16b41db838111fd 0x260c57a86e30cf6))) (q (q (w 0x80417281f08cf7 0xeda0f8c70d11f6 0x11ae079838308d6 0x7bc3d5c22705ed) (w 0x18b446f88ff03e2 0x1c1a0f7c9830cf6 0x2d2c17b8101044e 0x2d41e6467b9692)) (q (w 0x1df438440b58172 0x41c082870f11ba 0x814076898a8e13 0x21ac15f883681db) (w 0x10ac1cd42058656 0x237637f8958857f 0x15924acc2b71689 0x134c0a945658162))))) (q (q (q (q (w 0xb0c440499580da 0x21ec400883b10ea 0x266604985bc8587 0x20822b2c5650acd) (w 0x23e42b340018002 0x6dc2a1499d8aca 0x89417b454384a6 0x1aa4009810b134f)) (q (w 0x11f41d7864105be 0x150e46c84d10a86 0x2aa4d6c4310ccd 0x10ac1d781470d12) (w 0x4c31c86670862 0x27045fc49af8126 0x26ce049810b0156 0x236440d847d135d))) (q (q (w 0x23642a1864112ce 0x1bfc4a545438fce 0x252e3638b810c52 0x3ec27e80cf0b41) (w 0x252c1ba802708e6 0xa0c11386c71036 0x208c354845709a2 0x17f416f812f0f8e)) (q (w 0x20cc52187e703be 0x25fc46288bc81f7 0x2cda141c5fd0d8e 0x39414145a18d9a) (w 0x20b424f843d0e5e 0x150c4198a4301f6 0x1f1c41188d90d52 0x3ee16f892305be)))) (q (q (q (w 0x3ee07d86a91741 0x1f9c141c7a30e25 0x3ee40e80fb1032 0x1fec08387731039) (w 0x1e442ad40fb81f6 0xccc38984370afa 0x1bfc291854383b2 0x1b9423e88d90d9b)) (q (w 0x133c21885808e5f 0x1b9437f85428f47 0x10dc389454388fa 0x150e46c8542918b) (w 0x15f42bd843109b5 0x65e0cb80a489b7 0x252e1d8823d112d 0xd1c1a481cf09d5))) (q (q (w 0x11341b844eb8e82 0x7740e580a48e83 0xfdc1f983bc92cf 0xfde309846e87e7) (w 0x2daa237c6111101 0xb12328cb210ca2 0x118e18784630686 0x2f6a4d7c23f0149)) (q (w 0x24d444e49b780c2 0x328a4ddc32f126b 0xd0c05242bd857a 0x21f41978c0a937b) (w 0x2716605887c9387 0x3165ea80c517b1 0x20724e3c437018d 0x25f404549cb991a)))))) (q (q (q (q (q (w 0x5ac1928181110a 0xc9419389ca864b 0x29412180670906 0xd141a083090686) (w 0xc3c360811d025e 0x19c38081488613 0xd141a08343014a 0xcbc187886f1252)) (q (w 0xc264e18309023a 0x54603381dd02a1 0x25c4df86730301 0x6041a086728907) (w 0xaf44de49c3861e 0x18424189c30432 0x1db41924483861e 0x1f4405280670e02))) (q (q (w 0xd1447083430c16 0xc3c097881d0132 0x29204cc30908fa 0x5ac18783431396) (w 0x292305c3410132 0x6041a08343191a 0x120e241830f0c16 0x1841a1898f0291)) (q (w 0x8ec11f830f0fa2 0xc2424182430d62 0x26403083248c17 0x4bc0b58181068a) (w 0x1b426b4701861e 0x20743ee814d0292 0xc2423e830f0e02 0x5620a4c483047e)))) (q (q (q (w 0x19cc05287d1089a 0x566187881d1396 0xd1404c800b0c15 0x5240ac816b0302) (w 0x266241823f0476 0xebc43a8a9f0ca5 0x99a0a4c6a708fa 0x1f4410e80c5135e)) (q (w 0x184c183899b008a 0x11f4187814900da 0x46408a80ff0612 0x26ec2f88414818b) (w 0x11f4187834b0a12 0x220435381190fa6 0x264184849b018a 0x3140458303110a))) (q (q (w 0x21ec24d8099025e 0x186c4d540c58612 0x29c033865104c2 0x2dac245853b0f3a) (w 0xb1451b83a5044a 0x11f418788750a12 0x26408c80ff0fa6 0x1a9c2f686e51102)) (q (w 0x52630a8309094a 0xf443e8823b0ec1 0x19c18784d31342 0x89416c826882b3) (w 0x1140ac8875146e 0x26408a847d061e 0x19c4408309018a 0x26408c847d0a12))))) (q (q (q (q (w 0x3163ce81490612 0x26407f8c9f090d 0x221429c84a50d4e 0x1f42062c309018a) (w 0xc3c1628463114e 0x8545e0879c8293 0x18440a44159861e 0x26408a8119018a)) (q (w 0x1f4423781588133 0x221435d859d05d6 0x18dc37940c5861e 0x5662ce846f058a) (w 0x25f40ac8087018d 0x272c0b58437058a 0xd343ce806703ba 0x31411d87d1022a))) (q (q (w 0x21e04c830f110a 0x54426883251395 0x264187812f00ce 0x135449340c58dca) (w 0x31438a415180da 0x11bc0a44087810e 0x167404381150232 0x52408c89c2810f)) (q (w 0x1674187846f12fa 0x2e04380610016 0x2940e982bd0301 0x13445d4815303ba) (w 0x602043c30f0132 0x54c0e980870432 0x21e187809909a2 0x21c3e889810301)))) (q (q (q (w 0x2ea40a9811503a6 0x264268830f029e 0x4640e5814c810f 0x21c0338341014a) (w 0x21e04c84d1061e 0x21c045879d1109 0x2a82062c00b025e 0x1af443a849d074a)) (q (w 0x11435880c70742 0xc3c28482c5086e 0xc2443d843d08fa 0x4bc043808b110a) (w 0x77403380950016 0x4c2005c099018a 0xb3442f4087875e 0x31630a81508133))) (q (q (w 0x253a08cc09b0c4d 0x54609181498986 0x5661e984c50089 0x60606a8107088d) (w 0x16920e5c1a10aad 0x26c52b423b86ea 0x10740e589388137 0x165425941cb875a)) (q (w 0x99e128894a84c3 0x8b45eb85f30ddd 0x66c44b42bd8c8e 0xc0e1fc85ac85b3) (w 0x11d2192c7eb10a1 0x1a7c1a5c4490986 0xcf4498857c869b 0x13140e543a18df6))))))) (q (q (q (q (q (w 0x1bfc45641cb8892 0xfe6197832487a7 0x2caa20ac60115d9 0xbbc0ff8c230b1e) (w 0x1bac43541ff9252 0x121e28a8ae08907 0x184400989411071 0x262c0fe85c50bda)) (q (w 0x18a41fc88530d52 0x18ac433861b0c3a 0x153445c83a08917 0x122e24588508743) (w 0x262c37081fd0ae9 0x219c314825510a2 0x275a24ec3f910a6 0x1f3c2368879122a))) (q (q (w 0x214c22b86a910ae 0x218c2fe859d07f2 0x12ce09788d50dfe 0x275c21884c90b01) (w 0x145c40d81d90dba 0x235437f84b309fa 0x17f458b859d025e 0xb9447344b390c6)) (q (w 0x2c5c35484f91572 0x2b1c55b44d78bfa 0x135c2598a53020e 0x237c3be86a90cca) (w 0x215c1fc8853090e 0x6b419644b38f9e 0xe0c2d5805b1316 0x1da401a8c3d0a16)))) (q (q (q (w 0x12cc1fc885307ae 0xe0e24388570cca 0xf4c42d85e910a1 0x20e433289690706) (w 0xd431488570966 0xe0e243812f11aa 0x30542be842b1509 0x145c37f881b03b2)) (q (w 0x30f4299843b09fa 0x1aa4374846908da 0x4bc46a83f910a6 0x218c27e83a087a7) (w 0x4bc46a896d08da 0xdd41e9886b187a 0x1864364861b0916 0xe8402083828743))) (q (q (w 0xe86193885c8707 0xb94173828508d1 0xe8442842858d0a 0xd821ebc86b07a7) (w 0x275c61e86ff03be 0x21543ff831112d2 0x121c332859d0116 0x115c1c1804110ae)) (q (w 0x269c445443b87ae 0x237c14287ff0876 0x167404588550f9e 0x10442b84870cca) (w 0xe0c1fc88530d52 0x7ba142c3d708ae 0x1f3c2858a4b0882 0x17f458b804110ae))))) (q (q (q (w 0x7be1fc88530d52 0x10c426a8aaf0035 0x110445e443b8d52 0x10ec42d89d714a2) (w 0x2c5c0f786ff03be 0x215414288390bfa 0x121c332859d0116 0x1f3c1eb86c70082)) (q (w 0x115c1fc885310ae 0x2caa0f7c3830ffe 0x1aa4375428585ce 0x186c36483f910a6) (w 0x17dc4a0443b83de 0x1cec16e44b38d52 0x4c3348c6d0542 0xa8637c809d0cfe))) (w 0x18a4150843b10d5 0x20e4259862b10ce 0x214c0f7861d0c36 0x2a187f2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,105557411569692),(3,163423802697231364241838096388),(4,869289846576422965),(5,824251650809536564),(7,128657491853445),(8,1144050109400924263),(9,15638241382),(10,9003069581441411383398),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(14,8117432171532124684341),(22,9003074083387744747622),(26,5704785945),(27,13423403111),(31,531481937547378695),(32,50033685340180),(33,1144045712696524903),(34,14362927207),(35,468396903785332753),(40,4989928379744961510708111898476561),(44,9740205143287027277828),(45,240188176051341563911030865924),(46,62870636594534725597626501),(47,7231902892548143808645),(49,70124191570778093102628966),(55,756688309946753156),(56,900803498022609028),(57,900812294115631236),(59,609131789255712062669834346549),(66,66498447125093785481117828),(67,74357719574409956944035942),(69,1026937271796375576),(71,1044961021390299300),(72,1823983139865886726),(73,15369789542),(76,7416419875081774465177),(77,1108019664524034150),(78,17114718310),(80,56628540153878),(81,100067035119783),(82,11678236816),(85,9076870068534930620518),(90,8560194582591139094669),(91,1062946280693858465),(94,2211045117289995720523604235010054),(96,1450145),(97,9445732885817342435424),(98,905332388095271008),(102,4501537032622733172755),(107,9076843043636752203878),(108,117659959255191),(118,247727119315181573),(119,3394597273063909433349),(125,702631366697082908),(132,9076870068534930358374),(133,1071984267951915110),(134,970580657874948922719985008662),(135,10256777031044749778962),(136,10256777044239291965458),(140,9224444023324234039398),(144,121501739647029),(147,100065961246871),(148,7896035226495378194534),(149,963870386419859607),(150,963870386419851410),(152,9076870065234516426854),(158,584377823914875376269286883422),(160,8449514104402369257605),(163,604186074354943536047022768328),(164,9076766475296261193824),(168,74356870965626973914816608),(170,819750800901554279),(171,1270067323734286354),(172,574468561203061794159583101031),(177,117108659921043),(179,1062975421309165769),(180,137453584621731),(182,436900846807261205),(183,396363501955981341),(184,100067035111527),(187,6494033124647932264501),(188,257520848017082000808675057681),(192,119989208389033215431745559),(196,38387896309796549945917471),(197,69822679605275),(198,572022027553349663),(201,3800425643785031442457),(203,11678261392),(204,604184865318429938479321612420),(205,15638012006),(207,4685909894469522038815),(209,87421711753356),(212,15089873537195483340806),(213,3246811620502199762961),(215,35736879603729),(217,70125113998057619821199513),(219,128108474212454),(221,1825629815405912092242252031639556),(223,7416419875631530279070),(224,237703832053155936910962720774),(227,88521357631584),(229,628947896938628286511726772321),(230,77379222417164391754752096),(233,88521223381088),(235,88521223315552),(236,106113677893728),(238,88520954880096),(239,106113677860960),(240,106113677795424),(241,73752924587170621149184163),(247,6346170911995491688468),(248,540385181999502115706661357786036221034500),(249,609136625364764877852272533606),(250,138002938036308),(251,144295842330118956928087767470562292736006),(252,3726679202636424093732),(255,4426863997317726109108417956239614480411164678),(258,139650929770549),(263,18112881600836621668677578244063543300),(264,247607957051727731906119254020),(272,9445723876418326364256),(273,16577388646),(281,17281708413190526589696146536373886992),(282,147019264542846490786566762669879285104680),(283,1049464070926041191),(284,70124191579785292424700040),(285,1044961018638082117),(286,92919941062758),(288,96218610196582),(289,100616656707686),(291,574473397164594652662899458144),(292,3800358072196287201305),(293,574473397164594660909236666464),(294,819750800968704162),(295,819752450236145767),(296,128106594902118),(298,128108473950310),(299,15637749862),(304,8449568162991865888931),(307,968384432145981542),(315,15771918490),(316,9224425985281996660890),(317,1044961020786090148),(318,1031417784297619619),(319,180759195041015678651917811721),(320,172883715516346885845134545368490543464452),(321,869287647083159605),(322,4501537032622934777875),(324,11611168925),(336,51990008840382962769502228),(338,131403519107230),(339,125357748953229),(348,119989614136321549866778630),(350,572014334193295401),(351,7822360849539354624096),(353,59845517798080840665989144),(354,11879653534),(355,12953460894),(362,70125113998062017867710609),(364,1017931726775959654),(368,14647012061241271173124),(373,9076626847212990832787),(377,35667149065308140458106903),(378,3691298838),(382,1099004214770999398),(384,1031443076219551945),(385,3837377684776262672452),(386,9408884418819636011111),(387,8449433037409784758374),(388,100616656592982),(398,486442091976237076),(399,1126020863927492755),(400,16577650790),(402,1573036),(411,12953510032),(421,1098999269787607136),(422,1031445275377049696),(423,864791195691499647),(429,9482689409513252151436),(431,531485782616457263),(433,17114783846),(438,108312768168068),(439,109412279795844),(440,116009349562500),(441,124805442584708),(443,131407277514854),(449,6346170902099685220372),(450,11953868503918762827780),(451,2028481146727829771642927361236998),(458,140750441873568),(460,116561655931021),(461,954875284611965060),(462,1026932878649892996),(463,1026937276696404100),(464,17114169397),(467,179226167279687),(468,179227241021511),(469,179227241136199),(470,118210990497894),(471,14362935495),(472,15235047526),(473,16040943718),(475,3837377684775725506565),(476,3800484182882397790244),(477,140203773485158),(479,16040452198),(483,788225053888381068),(484,137488533294413990221023984883129714417670),(485,70125630574459423805980768),(487,574473094970082794893888233608),(489,2089132),(490,986375739904565395),(491,1409150),(492,3984965149811403989012),(493,112710814679172),(496,89070240825409),(497,1703885830509216145507382959587332),(498,120407396073604),(499,129203489095812),(501,71335183583371458252169318),(505,4021858630813608386630),(507,8449599694788474773668),(508,1499308),(511,1153052362061488304),(512,1409089),(514,8707894637617837539461),(516,995408229403304106),(518,8707655931444424056965),(519,237708969987889299084955287558),(520,8634071639125399011485),(521,999917878961954963),(522,328785315336847385),(523,463922444504809545),(524,4056937535863762914958918949142660),(525,7121222428106892681269),(526,7969961829224621981798),(529,116558433886297),(531,1513254010118275088),(532,29017208385589903601303558),(533,14027432032),(534,240188176162224694735036162068),(536,14027399264),(537,114912455172192),(539,14026940512),(540,941364485729419361),(545,17614380564842424918034215736241602564),(546,140750441873565),(547,14647120165776485146642),(554,619044377583625478490983923858),(556,572013783363805225),(557,11879686302),(559,8560262142083443769353),(560,1031445275444158665),(561,8560320675132556468377),(565,31435797966661145585754117),(567,128104446853172),(568,9261364529220120412373),(569,120960776315076),(573,382835107532316680),(576,36876591371252581406228503),(577,1144008871540342894),(578,4353850486194484994118),(579,490940743599890452),(581,882800092280348692),(583,8707908152265480200294),(586,495452590638030889),(590,425902454651899162860091777044),(593,14794586003383372529668),(595,4685909894469454659609),(599,9445764404414980137129),(609,119311441764448),(612,119311441666144),(613,119311441272928),(615,119311307448416),(616,119311307055200),(618,119310501748832),(620,1031442525658071142),(621,633892403614634591978979000416),(622,977398780306587745),(623,69217792367483099658092646),(626,756693258285949060),(627,8191327264458348740791),(629,1148513023272624275),(630,1004350551364132889),(632,1108019663920160987),(633,609122116668293296292033273864),(635,1108019663920128155),(641,4685909893919765954589),(646,15905841244),(648,7342335623273948921894),(652,262472305979671137239836409884),(653,121510733455456),(654,121510732996704),(656,121510330736736),(657,121510330343520),(658,121509793472608),(660,995415378645057633),(661,121510263226465),(662,995415378107793505),(663,33551602663466231138893870),(664,257522056942901639629253148693),(673,8117436673480471535671),(674,62870636617056572025176197),(675,122610245099616),(676,140202699612256),(677,122610244640864),(678,140202699579488),(679,122609976205408),(680,140202699120736),(683,1144036915529629793),(684,1144036915261194337),(685,1144036915530088606),(686,141304291393633),(690,436900847076179985),(694,9445602257235738886297),(695,122610110832736),(696,141302211158112),(697,436895896656183316),(699,9445732885817342951520),(700,8191345279406278180960),(701,9445732885817342558304),(702,9445732885816805687392),(703,125907236135081),(704,9445723876418527690848),(709,1031419433430794380),(712,8707894634869326946406),(715,109962437927015),(716,134701919838310),(720,4686004480508332490802),(724,9113754549483296104617),(731,73753109117679898526916813),(732,9003074083389892231270),(735,40878466949001495932560044426695204946),(737,73753182891143743201976453),(738,1062977070777794724),(739,9445876990556903710823),(746,1099008066819752038),(747,1071982617677865062),(748,414377898519330841),(749,1153052360249286801),(750,981896880563921043),(751,69218936178212807294337126),(752,8781695138458540515430),(753,1031434277441839206),(754,95119098536038),(755,15772000358),(756,454910296507981849),(757,995412628522975285),(764,4685936917166798069833),(767,8449581680390435315910),(769,1031441426146500710),(770,7933005282983690838118),(771,9003042540048679772262),(772,9003074085041038983270),(774,819752450236145829),(779,9445804952204587901030),(785,1017922379719188582),(786,1031441426146500777),(792,12953329760),(799,382835108740366361),(804,963840145755660340),(805,3984965149814424313933),(806,1153027619828375648),(809,1031433178601300070),(811,73753182891128349166551142),(812,9076793500193768792262),(813,70125003020314914723389465),(816,1108014716520284262),(817,3837377677628765667349),(818,4021867644610805334082),(827,3062407236756957167620),(829,973056536625205465882197803012),(830,531485236082286662),(854,1416241615949024695872086655212401595296907270),(857,43827361287577307082596356),(858,396364600662482969),(859,7416415369282788204646),(863,968391031362732128),(865,100059853537308),(866,36876591420795475506798642),(870,9371909876875651162208),(871,69826908004443),(883,1031419433027993733),(888,574464631271698236443916009613),(892,17249067104),(894,141304358510688),(895,17248559200),(897,207996898847158477818741964804),(898,1751958535203815490),(899,14499438098204019703812),(900,10779734354274032176319467837779868041422905065476),(901,7248552027),(902,14647012050793696116740),(903,1783450743219552262),(904,1806001730732261442),(905,1581200),(906,1499280),(907,1841997538375368710),(909,14462634679850527547410),(910,1062977069368344687),(911,3219725),(912,14757800630218742456338),(913,137449759260816),(914,15052948535398095282194),(915,1805968741356404742),(916,15053020601789300105250),(917,3763523139640452431888),(918,12885426205),(919,7859182256448537813047),(920,540388671385284996306840201641253796888580),(922,3350805),(924,8523710556),(925,17114341520),(926,3350807),(927,3219739),(928,117112149655684),(929,8191327264458147430550),(930,50033685340228),(931,3318049),(932,905319193217540233),(934,3252517),(935,3285285),(936,1031441426414936227),(937,3350821),(938,12953460909),(939,486445941139071012),(940,954846689792385077),(941,1807988106798641053702),(943,1819489437118480400),(944,8560230603689764896913),(945,3219773),(949,3350845),(952,572022031244517414),(953,3691421718),(954,3285317),(955,10133889077),(956,3187015),(958,3252551),(959,70125667436400930001584260),(960,572022027553480751),(961,436899747295928337),(962,14227767361),(963,3984965150914137309189),(964,77378373718300619548393624),(965,116561655046169),(966,1098999269787607193),(967,117657945448533),(968,120960977207453),(970,120407396147332),(971,1769972933713297474),(972,138003475005653),(973,4706063786954326470570747131904133),(975,900808995714924616),(976,15772000410),(977,9445723874768790487136),(978,486444290798067748),(979,94568872820868),(980,756693807639068712),(981,531454995955261475),(982,67077457846357),(984,9445804936813304217769),(985,10256772556582583205911),(986,1058471818326024355),(987,1053967671761666148),(988,106114751733918),(989,963870384339034164),(990,729668911339962396),(991,31435318297265438485389329),(992,3136275284443231682585),(994,65289927187899670831825049),(996,106114550341785),(998,9003002016997143888004),(1000,89070240825396),(1002,75566940623005555088785554),(1004,108312969625746),(1006,95668317429913),(1007,864780198695960640),(1008,8449595192838920413280),(1009,12953329821),(1010,9445723868168767873120),(1011,12886179893),(1012,122060489269405),(1013,12886310965),(1014,106115086336028),(1015,9224471039423098298470),(1016,16783511628191130986471309726858780678),(1017,824254399589310608),(1018,7933059333877948137574),(1019,1071965574308085862),(1020,9445881521097921052768),(1028,9076766468696171503718),(1030,3837377653436489867269),(1033,70125113998057619821215897),(1034,125909316288644),(1035,56628540252201),(1042,1031448573777617060),(1044,386269332112014665571836854288),(1045,1053962173263609884),(1048,1062975420436652134),(1050,454892702778204165),(1054,1058471818124624012),(1057,8043699256026075586624),(1059,609131789255725586113436270710),(1062,9445777926760882086064),(1063,574462213383165519038013177992),(1068,8043573144790947397772),(1074,9076843043634604195911),(1076,9445764386822726983849),(1081,108312365498509),(1083,1463728159052103746),(1087,436897547534540832),(1089,360328107062009881),(1093,905329639316308121),(1095,70125113921492577663877265),(1097,69826907758642),(1098,8707894644215175782502),(1101,436889297707253777),(1103,77379369959587935748825184),(1104,486444290798067765),(1109,8560226105037402456160),(1110,9445795925764081000544),(1111,8560081976655387877385),(1112,1053962173800874068),(1113,1062975420436652185),(1114,999917329072070758),(1115,8412471988114417819676),(1117,527418074038609775691406917768),(1118,141574247927619703263784386341938000871428),(1119,138003206545613),(1120,8707894651364685938852),(1121,11602029752402043787644045980056605914803732529156),(1122,14027333728),(1123,9445732883618118344800),(1124,77379443782593027605930080),(1125,3800358068347996520473),(1126,9076626847212655263888),(1129,118208037331091),(1130,105564660236373),(1131,9445795929614049452201),(1132,69825498636343),(1133,941364485729673313),(1134,8781713156154108223584),(1135,1783483732595408962),(1137,1837526928123854914),(1138,262470491963644309505084358662),(1139,292173798576740436888661393412),(1140,32039744327097051387052036),(1142,163424709428498568361369796612),(1144,970583378695953333385852747782),(1145,1026915276597567525),(1146,262473817026188621641226010630),(1147,4460688068079215394915491723459994948917936146),(1148,158470228893074475671022075910),(1149,30529029805961730265759748),(1150,25993897577256564964868112),(1151,262470491963644302907209203716),(1152,8449599696438547857609),(1153,117657945514073),(1154,7896161326732772384852),(1155,32039854998554296940249104),(1156,262470492258837264976979705860),(1157,64877830266918),(1158,495453140528062505),(1159,8560320698775345209508),(1160,106115154206864),(1161,463924643527991334),(1163,7416383839136856023180),(1164,1144036911503073377),(1165,1144045712361414830),(1166,9445732883614561083488),(1167,9224480056518695936147),(1168,69218862373211118024933404),(1169,56628540227625),(1170,52230493741087),(1172,974901),(1173,436900846807285789),(1174,65289890294415920385376392),(1175,617041529609068566),(1176,106114550341728),(1177,1067479020399337635),(1178,13423345736),(1179,1098999269854716051),(1180,9076798002144061595846),(1181,117661167190105),(1182,468418894219214865),(1183,9445777926758532939921),(1185,9224371956933029675167),(1186,9445804952206936744094),(1187,1004372544080232558),(1188,1040478),(1190,633896633858694368883988733977),(1192,8154447287659701805158),(1193,64382716314359581811826824),(1194,1049448671051579432),(1195,128106594336820),(1196,31435871632023757810442248),(1197,572013784035156041),(1198,117108324352147),(1199,2576128493783130481340192714539049),(1200,56631627382820),(1201,120957017759796),(1202,833258850064269364),(1203,95668317397088),(1204,11879653440),(1205,680083678659026964),(1207,47834460618772),(1208,124809067012292),(1209,633899053370824349284533289165),(1210,783714856452989024),(1211,1098999270056067285),(1212,4353927053985891147849),(1213,12886179868),(1214,1031425481348817032),(1215,67076987985997),(1217,7181475932),(1218,3691421734),(1219,50583374045204),(1220,396363501016424468),(1221,30240126828564),(1222,8560118005450527997989),(1224,8560320698775009566884),(1225,7969898771131109802080),(1226,7859218300091782922393),(1227,328789163828871193),(1228,9003074085041038721126),(1230,16118796223202414173910427583037767686),(1231,59380540940324),(1232,8560248627436069265541),(1233,8560118009301034098824),(1234,1026915284315185189),(1236,124809335472341),(1238,9445804952208547586144),(1240,118761551593565),(1241,4827797863493787298636242756108390),(1242,1108014716319080658),(1243,70124486732196270763614341),(1244,69826236915797),(1247,6789181034780523896965),(1248,819750800968704165),(1250,14362869846),(1251,6493974569610130817120),(1252,14966317174),(1254,3837319124235667931153),(1255,9224480056519232798924),(1256,3579051196402905620505),(1257,499958389490360388),(1258,4362215433),(1260,50583374045252),(1262,1099007517265797316),(1263,69826908004439),(1265,8560320698775009304709),(1267,73752924596188818204934349),(1271,64874877435911),(1274,7933005281335362977945),(1275,109961364119641),(1276,11544002613),(1277,328785314464317460),(1278,463918595274367017),(1280,6161744002556537618502),(1285,990898031430934668),(1286,3578997135614385790996),(1287,3136275277845557878804),(1288,3726679202636424093716),(1290,10469515316),(1291,486445941139406884),(1292,486445391383535689),(1293,414379550068875332),(1298,999920078253867162),(1300,414379000178352148),(1301,118207836004499),(1304,4353823444802960932889),(1307,463926292795432998),(1308,47832447205401),(1311,3394597273062567346196),(1313,454893802491289620),(1314,118761550749765),(1316,131400163344502),(1317,436897548071485460),(1318,2576128491667288936085706539925510),(1324,990887036516016180),(1325,1053962173263970376),(1326,106115288596632),(1327,1153049061915754607),(1328,139650862661685),(1329,31435650374687562276347921),(1330,1112510068736827588),(1331,30240126844950),(1335,105564390989864),(1336,9445804950007443751057),(1338,3252549),(1341,8523792478),(1344,118781315506006526395465732),(1345,8560320691627646886052),(1346,128657491853484),(1347,31435797948640151952490501),(1349,999917878961684551),(1350,59380608049219),(1351,1416241617112200621566693666721034888383152134),(1352,21103746035596512866925192324785225734),(1353,1053962173263904832),(1354,4353827965997123420182),(1355,553993337607725124),(1356,9224480056518897189027),(1357,128657491853364),(1358,62870636635070971071570060),(1362,47834460299289),(1365,995412078834753689),(1367,122604070322294),(1368,74357129233564152391721113),(1370,531454995149824019),(1372,3579064689608527872017),(1374,2576128492272046993798200480104454),(1375,463926291654434857),(1376,77379960363470937186582646),(1377,69827176439895),(1378,2576128492272047016320048250077190),(1379,463918594066292761),(1380,990911776400056467),(1385,436899197540278292),(1386,1053962173263708200),(1387,1067479020399337524),(1390,35736879570961),(1391,3837233542096906035205),(1394,138004078960837),(1395,48380659310599),(1397,3579091738698311180320),(1399,468400752277372933),(1400,3579082729849251667985),(1401,3246919713490326421521),(1402,486445941138989091),(1403,12214788148),(1404,468400752277348360),(1405,12214345782),(1406,3837377657284981891077),(1407,9003074083389556687011),(1411,100063477383175),(1412,50583441154115),(1413,468429893161033796),(1415,3579064697305511960584),(1417,11207630901),(1418,752698978318211617057430175752),(1419,31435797948646747076198405),(1420,990887036516016261),(1425,3136275277845490769940),(1426,486447590608248900),(1427,33551602663466231138893873),(1428,499956736397221924),(1430,436899747295649815),(1431,74357940935341587687309364),(1433,1062977070777917636),(1436,32644834507276465109377092),(1439,572024230268117079),(1440,69827176415287),(1441,8523595831),(1444,14499438109751106387972),(1447,604183655912936430036950655113),(1448,3246811622151735681029),(1451,38387305919409498479984711),(1452,1053968221517553861),(1456,53330676416537),(1458,9076770979995400216723),(1459,9002970490153102155909),(1460,3837377677626752401433),(1466,887268507200036962),(1469,436900846807261209),(1470,1031445275444158597),(1471,53332153114644),(1472,3984965149812410720297),(1473,486445941139406916),(1476,973056536625205464232729034756),(1477,118780098020886115820675078),(1481,1099007517265797284),(1483,35667112131297494144983062),(1484,8412706208291128672397),(1486,1053962173935091798),(1488,8523792494),(1489,9002979499001893167261),(1492,972878685253345416),(1493,4685909893919766347805),(1494,436897547735506965),(1495,968391031162069145),(1498,454892702174224403),(1499,486439343197167636),(1502,3578997135614587117588),(1503,954846687443263509),(1508,3578997148809330630676),(1511,31435502800738821360656454),(1514,8449514110450958409861),(1515,69827176489007),(1518,8560118007651766509701),(1519,8560118009301034123397),(1520,436897547735506969),(1522,11207630870),(1523,69826908110942),(1524,12886147096),(1526,3837359656632313913361),(1527,31435650374687562141933576),(1530,3579082729848782200849),(1531,999917328065290387),(1535,3837377684774920298501),(1538,900812295256481924),(1544,450567),(1545,8707908163813036957892),(1550,463901001746030614),(1551,572013783833567273),(1552,1012665479947595263106229518340),(1554,10201079832),(1556,10256777044239291965461),(1557,990898031430869125),(1558,414379549934166035),(1561,31435797948646747076239365),(1562,3579064689608527888401),(1563,224854423273500),(1566,436897548071370772),(1568,486444290798067732),(1569,3394597273064513642521),(1570,3984965149811403948052),(1571,8117486221324723634308),(1574,53199119402182096639008866),(1575,83569393803312),(1576,47832447229977),(1579,8523620439),(1582,1278017),(1584,105565330522165),(1591,995412078766850101),(1592,14362001473),(1594,1053962173263577112),(1595,11274821672),(1596,12886278184),(1598,8707894651364685750405),(1599,1031443076219551877),(1600,4827797863492606607893446817030214),(1605,5977434210898963144769),(1610,977398227396116532),(1612,14228652116),(1619,35667149065323534627414051),(1620,4353827965996116385811),(1621,4685909893919766388768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475349 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8461e83750915 0x18ac24e82a183de 0xc1424142dd83de 0xb74428832710aa) (w 0x214c35482a10c22 0x1b241c187ff07f2 0x7bc31588670c36 0x1bfc18b844483df)) (q (w 0x145c40d850b11aa 0xa860f783f9176e 0x15ec21585471509 0x150c43184cb0b02) (w 0x1fac37f833510d6 0x74c27e861910a2 0x142c28b881b0542 0x7bc1fc8853176e))) (q (q (w 0x290c40b81fe8543 0xa8446f87cf05be 0x2edc28a88570082 0xfe442988390d8e) (w 0x7fe1eb885103de 0x145c2bd81d31035 0x23542658bb709fa 0x1be40f7854d066a)) (q (w 0xb5c37c856c8543 0x136a0ffc1ff064a 0x1ffc4c384fd09da 0x115c1fc885303fe) (w 0x7fe15088630df2 0xc940ff833d1261 0x206c28b873883ff 0x23142be42a183b2)))) (q (q (q (w 0x13f416eca7b0a66 0xfe442986a90e72 0x21ac0f782a10dfe 0x7bc18e832503fe) (w 0x7fe17287aa83df 0x7e00f802504b5 0x1104150cb0b1179 0x1b2c46f43058d02)) (q (w 0xcd4435431d8d92 0x237c30f86ea864b 0x1aa422e85050d0e 0x1baa1c1c31d05be) (w 0xfe442986a90c36 0x10fc36287448877 0x1b8c21d88ff0c5e 0x214c35482df0706))) (q (q (w 0x1c3418e87af07f2 0x214407280f70f9e 0x3961eb885703de 0x1bac320831b0c4d) (w 0x219c54285930dae 0x5fc4bf862902c2 0x74409086c70e72 0xf4c3f5840110d6)) (q (w 0x1ffc07283ed0a2a 0x7bc07a881b01e2 0xfe442988510d52 0x1e9c615871281cb) (w 0x744090817f02ba 0x3c43ff87eb0802 0x21440f780f51036 0x12d4072c0e503ca))))) (q (q (q (q (w 0x3de37f885481eb 0x206c0f2c32b10a1 0x15345a1886a83df 0xc6e1fc88530a66) (w 0xc6c2bc81d313f1 0xcac505881a8637 0xc7642883a10aba 0x7240ce817d1035)) (q (w 0x1fac1d085570656 0x19b41bb86708393 0x24e408d8037058e 0xc743f581c90e86) (w 0x11d434488510636 0x1124153840307f6 0x11cc1ee83b5098e 0x1ddc0a5411b898e))) (q (q (w 0x27e20e4c3f910a6 0xbc3f581c903a2 0x46c4288473073a 0x1e32017c4c7076a) (w 0x21aa017c02f0d3e 0xe843f5881b0e5e 0x218c1fc88530656 0xbe428802f0237)) (q (w 0x1c9218dc107172d 0x23ec34385af1842 0xc7636387390a1e 0x260c371862d11c5) (w 0xe0e080877286ef 0xa0428086e10639 0x20d42fd88d90d8e 0x3d41c182df0d52)))) (q (q (q (w 0x1f3c42b83f910a6 0x23d402683c08503 0xbdc1d582e50e1a 0xa7c323877d156a) (w 0x2af429b86eb11be 0x12ec2fd86a911b2 0xe760ce8918863b 0xfe442988d90649)) (q (w 0x1344263832590c6 0xfe43b9885287a7 0xf4c0a680ff10a2 0xcc405243d783a2) (w 0xe72201c15b07db 0x100c0348743066a 0xf5c09f852307a6 0xac3d3413f8892))) (q (q (w 0x234c09f827702f6 0x149c28f8a8503a2 0x7440e48523064a 0x362015c85107a6) (w 0x299c112817f05b2 0x3fc42d83f910a6 0x52c034808481b3 0x219c479896101b2)) (q (w 0xdd41c4838d071e 0xbc23989a910b6 0x20e41e981d10056 0xae1eb88510622) (w 0x392017c6ff0fc9 0xac43080698962 0x29c473402f805e 0x1ffc042c0ed0e26)))))) (q (q (q (q (q (w 0x215c07a88610056 0xfe442982df0d52 0x311c093841c81b3 0xdd41c4838f12c2) (w 0x218c262844908e6 0x4bc31f88610792 0x214c16f88570f9e 0x167412989a507f2)) (q (w 0xbc3ff413f90b6 0xbe06c885b027e 0x4ea045c0350115 0x8e1c280270046) (w 0x4140c5853d0321 0x4fe26787e081b3 0x1da0a5c49f01c9 0x72a0e4c4490642))) (q (q (w 0x1a0422141cb8642 0xb660838c1c84ef 0xc964b486150cd1 0x1dea1cec9510395) (w 0x1aa455f83a70cf6 0x1134224812c8793 0x3660d380d8825b 0x13242a688c90e75)) (q (w 0xf4e1208812834f 0x3da1ebc1210fc9 0x277420840f78802 0x1a7c1c689011746) (w 0xf241ce44038892 0xed442b87cf005e 0xac3ff80ed08fa 0x100442a832b1036)))) (q (q (q (w 0xfe4429806910c2 0x219c3078402805f 0x2144195881b005e 0x1a443086e51072) (w 0x185420181ee805f 0x72c3598712873b 0xb7c41a86e510ae 0x219c1fc885310a2)) (q (w 0x206c01587ff073a 0x1a4430802f03ca 0x72e07b840110aa 0x155413c8331037d) (w 0xfa436c87e902c2 0xbc0f2881b0396 0x215407b806910c2 0x100442a83590802))) (q (q (w 0xbc37d886a805f 0x20e2017c40110aa 0xbc0e488170b8e 0x1b1c1fc885310a2) (w 0x215419a871310d6 0xf5c42840f78802 0x1a407284b90ffe 0x3dc43081ef0802)) (q (w 0x394430402f805e 0xbe0178499098a 0x1a6017814b10c5 0x1a4430802f0235) (w 0x143c47d402f90a2 0xbb406f8a170b5e 0x39657e88ec80d3 0x30a07bc0a70e25))))) (q (q (q (q (w 0x1c4c53d84c30a66 0x1bfc1d0886b0d9a 0x21441fc88530d52 0x2184291840110aa) (w 0x7bc017885b01ea 0x52e22484dc8237 0x219c14083a110d5 0x3d4430802b0ffe)) (q (w 0x100442a802f10b6 0x6fe08d885103de 0x16842e581ed0e51 0xa7c38b87250d0e) (w 0x1b1c53d86eb0a6e 0x21ac0538101020a 0x1c4c51c898505f2 0x46c0df859d066a))) (q (q (w 0xac3ff885105be 0x1aa43e780f510c2 0x100442a83f910a6 0xae0f7802f10b6) (w 0xbe23c814b08e5 0x98207ac8d910d9 0x30140a7411b842a 0x10c415f414b829a)) (q (w 0x6fe0e38974829f 0x7f45db823b1879 0x72e258850b0ae6 0x79621f850708c9) (w 0x1194220843f11fd 0x7be27f846483db 0x24e2069c0d30911 0x2c409c423b8986)))) (q (q (q (w 0xf2a029c0530786 0x2162130c4310336 0xb44015427988b6 0xafe01a88008503) (w 0x2bc09c42d190f6 0xe862e1802a873b 0x1bb213dc27b0055 0xf821e5c6a30a82)) (q (w 0x1e6418f8473071e 0xac40e828914b2 0x12e443d84990652 0x285218fc4c110ea) (w 0x21ec25f831f0a46 0x171c1f6431f8972 0x734015864d14ba 0x1b9437f84310d7e))) (q (q (w 0x21d425f8499025e 0x21ec256887d0982 0x73618f886f0972 0x73444286fd034d) (w 0x21f425f831f10de 0x69e2608875095a 0x261c4ec802701f1 0x22042fd887481f3)) (q (w 0xf5e4b3801a839b 0xb4626a84cf05a1 0x14a2058c0b10f7d 0x5521f6c3db07ca) (w 0x25c05f83f99346 0xaa05fc4390ec2 0xd447544018436 0xec41b944039022))))))) (q (q (q (q (q (q (w 0x3c00b836e8763 0x101c3ea436f8032 0xc04230844d0896 0x85e10b802a8823) (w 0x19c42be854b058d 0x1e4221dc6ff1156 0x227a221c1d90a3a 0x128409b44458862)) (q (w 0x2e2c0864137820e 0x180c015410d820e 0x12ec531871688bb 0x6340c844618a7a) (w 0x62e29e8b2d0316 0x6363aa87e302ed 0x646309821b0365 0x21b210dc6110b51))) (q (q (w 0x10c41eb44838016 0x1226352867c87af 0xaa245c51b1535 0x18e4015449d927e) (w 0xe0454b897e8943 0x12b62ed802a8703 0x22aa259c63712e5 0x1dc226bc4310336)) (q (w 0x35c2f082250c82 0xaa26dc3ad0642 0xacc465418d831a 0x13e62fb890c89db) (w 0xaa048c0910ebd 0x259c11041e383c6 0x1ecc39e88e289ff 0x143c4144505887e)))) (q (q (q (w 0xdac2e945078e16 0x2bc12e436786ce 0x2002054c8f90152 0x81453040af834e) (w 0x221c184883e834f 0x99c4d0877e840b 0x20241d6806d04a2 0xa2c01545098642)) (q (w 0xa7e14f89848517 0xaa137c26f0055 0x8402d441b8836 0x3c42b9850b08f6) (w 0x14ee112876080b7 0x150e35a83a30cb5 0x1dec09b804b0e0d 0xb9417383a9021a))) (q (q (w 0x4360838a39152a 0x4de28585311879 0x28407f8a8b05e5 0xb3c01543a99246) (w 0xb36166802a859f 0xaa165c2cb0055 0x84c015421f843e 0x86610c802a8427)) (q (w 0xaa298c63b0055 0xa5401545558c66 0xa36146802a852b 0xaa2bac63d0055) (w 0x204015407d80fa 0xa46148802a8103 0xaa147c28f0055 0xb2401542938526))))) (q (q (q (q (w 0x9c6138802a8593 0xaa03fc07f0055 0x9cc015458f8c6a 0x9d613a802a84e7) (w 0xaa160c2c10055 0xa1c01542d385a6 0x9b6136802a850f 0xaa03cc0790055)) (q (w 0x25f4015407b80f6 0x116e22d802a8b4b 0xaa0bbc1770055 0xd6c01544098812) (w 0x16a6421802a86b7 0xaa2e1cbdd0055 0x26fc01545c78ea2 0x176e626802a8b97))) (q (q (w 0xaa2f0c7b50055 0x24cc01545f190b2 0x180e3cd802a8be7 0xaa144c2890055) (w 0x2a0c01542fd85fa 0x17762ee802a8c17 0xaa2c5c58b0055 0x1b9c01541418282)) (q (w 0x1036206802a8c37 0xaa30ec7a10055 0x15fc01546258c4a 0xf1e1e3802a8aff) (w 0xaa02fc05f0055 0x178c01544af895e 0x18be58c802a8bc7 0xaa30bc6170055)))) (q (q (q (w 0x179c01540098012 0x17962f2802a8bcf 0xaa031c0630055 0x181c01545918b22) (w 0x18ce44a802a8c0f 0xaa31ac8690055 0x20f4015416982d2 0x18e64a6802a8c6f)) (q (w 0xaa05bc0b70055 0x31f4015463b9592 0x18fe46b802a8c7b 0xaa326c64d0055) (w 0x251401544eb89d6 0x26604c802a8ca3 0xaa339cad70055 0x9e4015467b936e))) (q (q (w 0x6460c8802a84f3 0x16f2015c21b0055 0xa8c145421b8be6 0x3c1f0428b8552) (w 0xd440142a3802e 0x119a2f9c8871122 0x22f2071c44101c6 0x19f62fe837b096a)) (q (w 0x189a33fc6111725 0xa8a139c59b04e6 0x69c44242a38032 0x33e06787208b37) (w 0x9a2353c43514bd 0xd446743f987f2 0x111c46f46bd9016 0x155413a828e888f)))))) (q (q (q (q (q (w 0x10bc29446c588b6 0x1b362508c128d93 0x9e236ec91b0cd5 0xb7c36146e784ea) (w 0x9bc14646ef86a2 0x10ae215884c8de7 0x1bf608180dd0269 0x17f41e4822f1019)) (q (w 0x78e10b81e28793 0x19aa380c72d0001 0x2e243ae470791b6 0xe402582bb0e12) (w 0x2ca412d804704b2 0x17dc11786a906ce 0xffc0538438808f 0x2040c2404b8cde))) (q (q (w 0xd9e3f180088577 0x20621ffc3310f91 0x7243a1822f1116 0x14cc4168449098e) (w 0x3ec53d8009105e 0x69c11280ff0d8e 0x24a419a898505f2 0xffc19786c30dde)) (q (w 0x251a0d3c32b06a2 0x176446143ff8d8e 0xb8449486ed017a 0x2f649486cf11be) (w 0x10544cb82990121 0x69c4104299884a 0x1fec2ecc3270656 0xcbc40b881e8e13)))) (q (q (q (w 0x24c2394c8190e43 0x69c3fd833100b6 0x1ca4129841b034a 0x1ca619a88368837) (w 0x111220dc41b1039 0x106c4bd44458dfe 0xea635283a88837 0x2baa397c2cd1159)) (q (w 0x27f4087473b8a6a 0xd544ea818700b2 0x1c6417380a1006a 0x9744918b490e6e) (w 0x16611785f715de 0xc8441b80fb105d 0x1b8451f40a186c6 0x43e25c80f107b2))) (q (q (w 0x94c41988b70e12 0x15cc3188008830f 0x1fec01a80f11042 0x21cc14a43d98bb2) (w 0x72c14086ff093a 0x1fec01a80f11042 0x7f413d84a10bb2 0x106c0c3801307b2)) (q (w 0x434197881e830f 0x10c42c084c9105e 0x4840e586ff09ae 0xd425c80f11042) (w 0x24a420d88230f8e 0x18044198709104e 0x4360c385ed0bfa 0xa540cd8033073d))))) (q (q (q (q (w 0x10bc03e866b0816 0x207203ec53105a6 0x2314337410d821a 0x1b1c52441878dfe) (w 0x61c1cfc6a30397 0x206416b841b04ae 0x6940bb4187821a 0x61c40e805b80b6)) (q (w 0x43440c82d706a2 0x1fec0d3881c821b 0x2072086c729021a 0x208401a87fb0bb2) (w 0x20243bf410d821a 0x61e128806d04ce 0x1fd20c8c2c90321 0x28440f41a78892))) (q (q (w 0x22fc263882e8143 0x1b6441b882b01f6 0x99e086882d0daa 0x2821ecc4a10ba9) (w 0xfc45e740a18446 0x2af220dc4850a32 0x16dc415442f857a 0x28404980130136)) (q (w 0x1216086882d0d3e 0x78c2ba863d07b5 0x25c4225844d0a5a 0x25ea1edc69f08ee) (w 0x135e40c881d0e42 0xcbc40f80fb0e51 0xf6c262882f12f6 0xf6e086882d071a)))) (q (q (q (w 0x18f42ba858f1055 0x112c22681e30f7a 0x434416869f0d36 0x78c1ed847883c7) (w 0x434416869f071a 0x1466572847687b7 0x24c04d82670d39 0x434416869f0142)) (q (w 0x1fec07688ec8137 0x29ec04d89850a7a 0x1c8441b881f014e 0x32419a832f0e26) (w 0x20643de881d0e82 0x208c200821f042e 0x26e4bd810d105a 0x24c5f783751181))) (q (q (w 0x2c3c4c2822f11da 0x434416882301da 0x99e02b86010976 0x27ea2b9c32f12f5) (w 0x207c13380df0202 0xf6c41387fb0ae6 0xb3c14642678136 0xf6e13882cf8e26)) (q (w 0x128440e85d904cd 0x2e437d86dc84cf 0x1844439849d0b7a 0x2e616482950afe) (w 0x20b434f828d04de 0x2064164809b021a 0x26e250897b04ce 0x1212133c9291039)))))))) (q (q (q (q (q (q (q (w 0x1a72242c6990db2 0x284086882d0d3e 0x5a449040a18126 0x284225844d03c6) (w 0x286242810d105a 0x20da0f1c6ff0c99 0x12164bd833514f6 0x2e2050c4d70141)) (q (w 0x128405084010c6a 0x99c04d86ff0502 0x434416869f12f6 0x28619a897a8137) (w 0x1fec28381810b41 0x1b3c1bb85d90dc2 0x26c419810d1046 0x1c3c38b87730dde))) (q (q (w 0x1f1c36386eb053e 0x20dc3518485124a 0x29c197881f0142 0x247204dc97b0e26) (w 0x26c37f84c303c2 0x207c29980fb105e 0x20b41978713090a 0x20dc351897b021a)) (q (w 0x20ea04dc81d0142 0x76404d40a18622 0x1cc04a812c8173 0x1194104830480e7) (w 0x9f207dc50b026e 0x1fca086c24504da 0x259c0a9814d00ce 0x4de291809a825b)))) (q (q (q (w 0x61e2668321030d 0xa2a10ac2150471 0x18bc23981bf0066 0xa2423a874100fe) (w 0x16a211cc7e70a46 0x5fc191851d0a4a 0x74c14487df02ba 0x2a4c292863a848b)) (q (w 0x9143ef86d70db2 0x26a0a0c1410512 0x161431141d383a6 0x1fe42cd42458b06) (w 0x1124262830084cf 0x9f6212831c84db 0x20fa145c219078d 0x24a457b429f8002))) (q (q (w 0x9e613782788603 0x21ba182c327053d 0x100c452431d98de 0x135e35e889c890b) (w 0x141e41f80351091 0x21b22b6c1df0ad9 0x134427f45738656 0x6541a5812a89ff)) (q (w 0x6562a589428257 0x168607580e910f5 0x175621b82db0cd9 0x3a607481370695) (w 0x329a1d0c3910741 0x14844f3458d8b1a 0xc9c05746238d3e 0x76415d4631825e))))) (q (q (q (q (w 0x2bc290832b0136 0xaee3c5812f097e 0xaee15d86311139 0xa2431785dd0f3d) (w 0xcac04d81d90886 0xaec25f8327113a 0x31720ecc12f015e 0x1e2c0ec82bb8a46)) (q (w 0x18a431c4443897e 0x26c27e86ff0dc6 0x12fc3c581d90a46 0xcd42cd86c70d46) (w 0x220ecc443113a 0x76440584b103be 0x72423f88d08887 0x233c491877314f6))) (q (q (w 0x1b1c49484990886 0x110e197888d05be 0x223422182831089 0x21d40ec880b065e) (w 0x110e28f809a8507 0x29223fc6c7167d 0x136a247c45b091e 0x48c40844db8d1a)) (q (w 0x88c27b80db022a 0x63404d445388a6 0x6fc22d8176831b 0xb7c44383410686) (w 0xb4c38a88868a3f 0x190430f866b12be 0x1b1c44c86a30dd6 0x1a8c28a851f0d0e)))) (q (q (q (w 0x26c25086c70862 0x310c0a088048a3f 0x10f4195809b0a3e 0x21bc45188a5093e) (w 0x2a4c2a385788283 0xf441c5839109ca 0xeb4264824704c2 0x10c418e85e70282)) (q (w 0xcac14f414184a6 0x98608b814a848f 0xf4630687071381 0x147e0f986910329) (w 0x47c291c4f701b5 0xebc28f82230cae 0x2942a5857b0986 0x112c28d843b086e))) (q (q (w 0xefc1d9893116b2 0x1a7c30489990126 0x1124291411f8dfe 0x163c31e43b38246) (w 0x5660ac83cc8877 0x1baa1b3c3670bb1 0x147e38983570d4e 0xab61df82ad0215)) (q (w 0x11d2291c1850135 0x151e22584d10a36 0x152e16b86ff0ad9 0x17522b6c32b0319) (w 0x13f432087390c52 0x784557857d0dd6 0x1b1c35186ff086e 0x15b61a8856c83c3)))))) (q (q (q (q (q (w 0x1032284c4d30a11 0x15342cd440d858a 0x4e420f845e8a9b 0x107429980ff0ad2) (w 0x11240cd88b5075a 0x1a6c311441d898a 0x17fc4ee836f0b6e 0x133c1c684310c1e)) (q (w 0x166a09fc69f027e 0x32c47e445f8df2 0x131602b8bbd0272 0x19ea08cc2750231) (w 0x21ea2b4c2cd04ae 0x5c414745d58656 0x584364805c8bb3 0x68c0bd80a508b6))) (q (q (w 0x21f22eec7dd00fe 0x26c06488d301f2 0xa5c2ee40f99002 0x1cd407c87d11002) (w 0x142c2588b0911c6 0xa241938785006a 0x2922ffc3290136 0x166c1a387dd00ba)) (q (w 0xd540cf841f0566 0x1e0c0d487170ad6 0x1f740c2405d80fe 0x68c02e82970bfe) (w 0x1cd407c87d100fe 0x12c42858b0911c6 0xc9c40082890fa6 0xca404d8785006a)))) (q (q (q (w 0x1fc0d1861a80bb 0xca404d80351002 0x12c428583811102 0x166a07cc3270f0a) (w 0x234c275887d13be 0x22020c2c8010136 0x6a628589830c36 0x9e43ee85dd12c5)) (q (w 0x18a4206807f0346 0x6a402e84e10e16 0x1f4403f80f90346 0x26c4008289030a) (w 0x1e1401a8329064e 0x3e61a2859a80bb 0x17602e86a30602 0xec01e8a670fad))) (q (q (w 0x1a7c1ef85b68077 0x15d42c782a2830b 0x4942a784908347 0x15242cd41258d82) (w 0x1e140d1863c8353 0x6fc04d4279806a 0xa2602a8958837f 0xeba1a2c2750c4d)) (q (w 0x1036184865308fa 0x762045c08b0f09 0x87420241d98982 0x10161908808843b) (w 0x23a015c4a10055 0x164c21d408f8c1e 0x11c634f84708877 0x12ba02fc07900bd))))) (q (q (q (q (w 0x12dc07744af859a 0x2de06080b681df 0x432231c61108c5 0x1b5c08c410d842e) (w 0x12de36c891e8233 0x92a179c67905e5 0x10fc0f741b7836e 0x86e10b821a83df)) (q (w 0xf5a125c3690a09 0xd9448443d789aa 0x4b6187812c86cb 0x1cea1edc21707b5) (w 0x743f3443f8936 0x560098014803b 0xe0224dc6b112f1 0x1a7c20843818a2a))) (q (q (w 0x130635186e88823 0x1e1a275c4a90bf1 0x180411945058b0a 0x7b658481ec8467) (w 0x13120c5c6af0315 0x1b542cd44bd897a 0x152635d859a898b 0x166a2a7c6b90b35)) (q (w 0x1b4c2cd45758da2 0xd8e1b1859a8b6f 0x166a2eec6fb0b35 0x2742cd45f98dea) (w 0x17fe327859a813b 0x166a306c6550b35 0xcd42cd433b8676 0x154e2a9859a866b)))) (q (q (q (w 0x166a19ec33d0b35 0xd242cd433f867e 0xd1e1a3859a8693 0x166a1ddc3bb0b35) (w 0x1bdc2cd45518aa2 0x156e372855a8b37 0x1562021c6e50085 0x1b942ab45598dca)) (q (w 0x4637280108aaf 0x26a2aec6e50ab9 0x57c04d415d82ba 0x5d60ba809a82bf) (w 0x26a0adc15b0135 0x149c04d416182c2 0x206040809a8a4f 0x26a0e8c1d10135))) (q (q (w 0x75404d41cf839e 0x1fe03f809a83ab 0x26a03dc07b0135 0x70c04d41c5838a) (w 0x147628e809a8387 0x26a292c5250135 0x71c04d41d783ae 0x5fe0bf809a838f)) (q (w 0x26a0c1c1830135 0x5ec04d417d82fa 0x20e0b580828137 0x14b20bdc16b0a55) (w 0x2a3411a416b82d6 0x14ae0eb8722846b 0x272296c49b1149 0x18340cb461b846e))))))) (q (q (q (q (q (q (w 0x1a242cd80c30af6 0x161424d40c38d16 0x19b430d8670832f 0x22922b7c4cf0ade) (w 0x190404e889d032e 0x30c2cd84cf0986 0x1a2c344851b0352 0x2272061c69f1152)) (q (w 0x231c26784c30a5a 0x17fc04e8a930b0a 0x1a2c344859b0c82 0x30e061869f1152) (w 0x1ec20cbc5550ca1 0x14742be452d858a 0x71c052461b83ae 0x7ee34b81fa8c3f))) (q (q (w 0x2940eb8433018d 0x1f7a145c07f0516 0xa2a10cc2130432 0xb140b487df00ca) (w 0x1960ad815d02c2 0x13ec0ca834f0351 0x14ac0be41958a3a 0x6542d480810a4a)) (q (w 0x1a2c03283230552 0x1ec06340658d1e 0xa2e0b0817e832b 0x1f7a154c15d0c39) (w 0x7dc51f452b84e2 0x5743ef41f781e2 0x6860d085568c3b 0x58419144938926)))) (q (q (q (w 0x11ca313c27102d2 0x110c4bb462f826e 0x18d628d89768c63 0x12ae1d284ab0781) (w 0x123a31cc19b1359 0x148a247c1c703ae 0x1ec0be463b80f6 0x9c40fd86268c9b)) (q (w 0x193e3518ba083f7 0x157428d85711449 0x193c320866b0cd2 0xb341cb8a990f2a) (w 0xd442bf84a10056 0x2e4c54d844b0db2 0x15c6200860b0d3e 0xd82327c19b14e1))) (q (q (w 0x1bb2329c31103a2 0x68445a46558d46 0x1a2406b41a1834e 0x5941ea40d78d1a) (w 0xdbc0554165802e 0xd8c34b85b70aea 0x15262a4859a87ab 0x152233cc2a31525)) (q (w 0xcf4052454988be 0xfe4033833d867e 0x11b2158c2b10086 0x1ce419a468d81d6) (w 0x4c2347c62909fa 0xdbc00c801706e6 0x153c2cd400f801e 0x122c43d41318a9a))))) (q (q (q (q (w 0x1a3c20386788917 0xca418e46a78aaa 0x1a9c28d851d0d1e 0x309401a87848d1f) (w 0x13a42ad85f88d4f 0x13a6347801b0cda 0x148a2adc15d02fd 0x172418145f9854e)) (q (w 0x2b14547856b0e56 0xc0e4e9871711c6 0x101419083b109e1 0x11245b381a1116a) (w 0xec61f783648343 0x2ffa278c5f90c5d 0x2e6429145c98d06 0xf4e1e987c88bf3))) (q (q (w 0xa52341c07f0a45 0x1e420383fd0a8a 0x2ac09883ae80f3 0x101e04e859a87fb) (w 0x96c1198a8711d9 0x15c0808105020e 0x8a42c6825a820b 0x446088870d074a)) (q (w 0x5ae1f483df02d5 0x4f620f85630279 0x174a119ca810ef5 0x7c11983a71216) (w 0xb0a00fc5f7045e 0x312119c4a9093e 0x11f4022883b1586 0x77c37f801a8587)))) (q (q (q (w 0x15e419481d28a8b 0x14cc2a2886f0576 0x21d443d84310dda 0x1a9424c84a9093e) (w 0x192c1bb45459586 0x14fc52687170c5a 0x74c40045638a82 0xaec0d78add0af2)) (q (w 0x23fa0d7c08b05a2 0x20040d280b90dfa 0x11142be820907ea 0x2bd44cf85ad0e72) (w 0xa0433686290d1e 0x10c40d7886f0dfe 0x16142fb87d310e2 0x2e8432186411102))) (q (q (w 0x34c34341af8d4a 0x8a41bf88f504ee 0x21d41d28a37139a 0x14cc29f8563035e) (w 0x2e8437686430c8e 0x17dc35287d310e2 0x34e44085851586 0x34c0d7c545015d)) (q (w 0x21d409f887a81a7 0x34c25284a9093e 0xfcc1fa87388a8b 0xf0c1de8055149a) (w 0xfcc1f8873880ab 0x103c1aa82b7149a 0x315c1d2832900aa 0x15045d086470c86)))))) (q (q (q (q (q (w 0x15635285f70dda 0x10c4335834308b5 0x128402a887512ae 0x21b4320832f10de) (w 0x4bc22c8c571742 0x167435287d310e2 0x199a02ac54501a6 0x2e437f857d0d1e)) (q (w 0x21ec3538aa510de 0x16744ab8431027e 0x40c08843439002 0x2cc029873715be) (w 0xfbc526879711be 0xe9444180570956 0x14cc29f834310ea 0x1bb432086430c8e))) (q (q (w 0xf2c22c8c571742 0x17dc35287d310e2 0x154400854501a6 0xb342508c8080ab) (w 0x21ba059c6110afe 0x134431783290a96 0x27341ba837b10f6 0x2cc44085850ac6)) (q (w 0x1bb432086430c8e 0x17d41d28c571742 0x1f4c43882c310ea 0x15441d81af0d4a) (w 0x130c532823a80ab 0x34e35182dc8167 0x4462aa85311535 0x1c4a0d7c07b0149)))) (q (q (q (w 0xcd445442c383aa 0xd0e3548a3085bb 0x23fa1e1c19b09b5 0x1407e4227844e) (w 0x20429140038006 0x13e404e40fd8a4e 0x1e0404843f18c82 0x2ae433b8a4a881f)) (q (w 0x23b4207825c88b3 0x23b409982f484bb 0x1602099c45904ba 0x1934389425d89d2) (w 0x9fc12f445982c2 0x1166161845884ff 0x13c226dc63b0e25 0xb1a274c13709a2))) (q (q (w 0x9c41f642c7867e 0x574294840900f2 0x1ec291809b02c2 0x23bc2b6888080f3) (w 0xd1c052433f9152 0x7160ea81c507db 0x1ec13a850d0521 0x13f422185270f6e)) (q (w 0xe5426d871306ae 0xb0c16e833f1152 0x1ec38941d59152 0x9d42aa829105bb) (w 0x102614087b706af 0x1024145c4430515 0xd7419f88a901fa 0x220419381d51152))))) (q (q (q (q (w 0xcfe3d184e883ab 0x7560ea832b1101 0xcf21ebc55107ad 0x292204c5dd0c9e) (w 0x48400e44f18692 0x326409b801c8243 0xa82286c1d30242 0xa863408441076e)) (q (w 0x148a1dbc50d10dd 0x6be1a48347035e 0x1f42220c34709e1 0x1436262862702ba) (w 0x21d22a2c4c50c4d 0x11522c6c3270f4a 0xd8c13385830192 0x4c42d68381117a))) (q (q (w 0x13141bd84b51432 0x81c10487d310ea 0x17f41f88a8d0b1a 0x115c350845f03aa) (w 0x21b4450888c88ab 0x3e4436458d81f2 0x75422a858c8c77 0x4c4126808688ab)) (q (w 0x131431383470b06 0xdec1dc85b106c6 0xbc422f832710ea 0x7b2043c5fd07e2) (w 0x19f425a82850db6 0x80443887d310ea 0x81c2d585a30412 0x18b431586a9010e)))) (q (q (q (w 0x21c193863a810f 0x3a043c1d508aa 0x11041268267095a 0x131431380f90bce) (w 0x2741b1845f068e 0x10dc1698670801f 0x117c0078441046e 0x654052400f8c52)) (q (w 0x116c328860d0e92 0x160400d868f0aa2 0x117c04384d50862 0x832043c3b703a6) (w 0x16243f887050e96 0x16d42d68b25004a 0x12d41bd85fb1882 0xe043a2800f032b))) (q (q (w 0x754422837b096a 0x3e04387cb1082 0x1a3c15185ff0ca1 0x16042a881a90a4a) (w 0x135422f84310036 0x3e1db81d3001e 0x4dc0e9845f067d 0x3e0078c990037)) (q (w 0x4c44438c511389 0x267c04e84c501f2 0x2a4a043c45f100a 0x18340cb86510a62) (w 0x75c2bb80a50352 0x1e8c21884cf038e 0xfb20f6c13708be 0x16042bd84370aa2))))))))) (q (q (q (q (q (q (q (q (w 0xd8c203424d88be 0x15f420f8883074a 0x934261856f138a 0xfb2126c4c508be) (w 0x934169c1c703ae 0x21c31489970566 0x326409b81ed113a 0x7542fe820716d2)) (q (w 0x6ba043c00f100a 0x21c43741ed85a6 0x152402c85f2810f 0x65c33685510566) (w 0xdec35e84310c72 0x4c4201878f1436 0x1a3c15185750bfe 0x201c27e851d0a4a))) (q (q (w 0xd422f84570f86 0x75c291405983da 0x4c61a480a500f6 0x5fc291807f0a19) (w 0x1641938c99026e 0x3c04382d303aa 0x27c1eb400f98f2 0x21e396800e80b3)) (q (w 0x3a04fc5310815 0x13fa007c0870652 0x179c1a38a9b0a42 0x1a1a043c4c504ce) (w 0x65e49482e90dbe 0x15f2126c1d30039 0x2a4c0d4861b0c3e 0x19bc2aa85310c1a)))) (q (q (q (w 0x227430a84310e5e 0xc7412688050bd2 0x99e4b48c9910de 0x2ce43a285150329) (w 0x11a20cac37b0bf6 0x99c0ea42e981c2 0x99e195845f001e 0x198c10781e705ed)) (q (w 0x38c315868501e6 0x654232846d03ca 0x22643ed82050d52 0x145c25a837b1436) (w 0x1a3440241958bf6 0x94c1bd84b5032a 0x99c43741958a2e 0x13c200dc01b03cb))) (q (q (w 0x1f7c03f805f078e 0xde436588ff0192 0x7f4101820b06ea 0x285c5c186e31306) (w 0x131431388990fb6 0x4dc1a08130841f 0x1534061834a8263 0x4c444340c388be)) (q (w 0x201406188a518a2 0x79409b886f0036 0x13a200dc86f0656 0x16429640c383a6) (w 0x2a7202cc431013a 0xb14052807b0866 0x4c60e98349068e 0x74c03d8067138d))))) (q (q (q (q (w 0x7961948441059a 0x79464c80351849 0x7760ee891c83cb 0x3e00781e50035) (w 0x7b202cc45f00b1 0x6c194800f026e 0x6e1408788801f 0x20ea0f2c32b1001)) (q (w 0x148411041ed8656 0x3e19a800e8443 0x174133c24710dd 0x18a457a88fe867f) (w 0x66c549866b09c2 0x17f444c87db0bce 0x23fc21f801e876f 0x1a141728a4b02de))) (q (q (w 0x12c407186a91246 0x1f41db416f8a2e 0x75422d80a5086a 0x22740b783470692) (w 0x38c235898306f6 0x17f41f8838101f6 0x221c28b817b0962 0x1f6c44c829f107e)) (q (w 0x1f60ea8c99001e 0x31a0b7c07b122d 0x3a063c0a50e92 0x110203ec07d00ba) (w 0x3e403e43b7839e 0x57464588ba80fb 0xd24220807b0136 0x309419483b70a8a)))) (q (q (q (w 0x58454d43d78626 0x1f407c83d687db 0x6ac483407d84ce 0x3ac4e883810082) (w 0x144c0d6856b1306 0x8241f14041897e 0x2ef409c8101020a 0x17f401a832700ae)) (q (w 0x40625f81b915ce 0x143c2c388770045 0x1c2c50b85b50b5e 0xec45c141ab897e) (w 0xec6385856b1306 0x13f415181610305 0xa5436283b10a62 0x6ac22d81fd0412))) (q (q (w 0x6e401a8af50202 0x12fc19388710bfa 0x15c082813887af 0x14d41e441058bfa) (w 0x41443a89070336 0x107c14a866b03fa 0x15ac2b383f108b6 0x18a4315862d0dc2)) (q (w 0x1104053807b07ae 0x6e4573886d0692 0x3e41938871097e 0x1f4133800f03aa) (w 0x1f663c82670652 0x462082c3b7035d 0xedc0bb41198776 0x21bc195896910de)))))) (q (q (q (q (q (w 0xa4403d8440835f 0x2a4c2d485550777 0x25a408285270886 0xf5e4d187d88793) (w 0x20140d783c91931 0x21ba0d7c86f0656 0x94c64c896900b6 0x142c25f842c87e3)) (q (w 0x1f2075c1ad01d6 0x2921f8c00f07e2 0xd241a382f70a76 0x100e12b809d0cd6) (w 0x1ec03f81710831 0x1102203c295051a 0xb7c41a84030d66 0x24a444c8887062a))) (q (q (w 0x18a407c812f10de 0x83e437832b041e 0x102e12b8b1304c5 0x229220cc0691889) (w 0x13ec29985530636 0x155433c844b02c2 0x7f420584070a62 0xcac26287db0832)) (q (w 0x221c16f8835076a 0xc5409784bf1252 0x83c370850109fa 0x83e07c886f025e) (w 0xc52035c06b0881 0x185450b898d01f2 0x55218dc89d00d6 0xb7c1348403068e)))) (q (q (q (w 0x21bc4948887062a 0x25a418d862901f2 0x227403586150a8a 0x263441a84188637) (w 0x1f6c443831505be 0x3e4370812f10de 0x1854035831b0a02 0x4bc4b4820f113a)) (q (w 0x9a2107c86f0656 0x3e444383151626 0x19e2035c06b10de 0x227218dc5270886) (w 0x83c2f685fb00d6 0xfc44b481af025e 0x1f400781d5035e 0x17c286809a80d7))) (q (q (w 0xc9c22083b700f6 0x41202fcb8306ea 0x3094194805f09fa 0x2a6c13a83ba80bf) (w 0xb3408285270886 0xca402f8629064e 0x2a6a02fc05d184a 0x41429384430bce)) (q (w 0x309419485ef064e 0x3c0ea805d00be 0xa8a007c06b00fa 0x14340c185270886) (w 0x95c2f385c300bf 0x9d402f41af80f6 0x17bc0aa85db0b96 0xd1c03d81af0b0a))))) (q (q (q (q (w 0xbc418a85450882 0xd464c812f059a 0x754194863b064e 0x1ac007832700fa) (w 0xbac10c86b6801f 0x29202fc30f0486 0xd82035c1cf0386 0x1ee41e9407d838a)) (q (w 0x1b412881531752 0x70e1648652835f 0x71604e82810811 0x23ea0d9c2510365) (w 0x1d5c2d78675160e 0x1f6163807c841f 0x1f210cc28102ed 0xcd4007407d8bba))) (q (q (w 0x9461bd80fa801f 0x1d40b980d102ad 0x109c3c9871f0e7e 0x4d459683b10c5a) (w 0x144c5a88a0d1572 0x17f45f081ad1256 0x3b44734075897e 0x1812068c6a305be)) (q (w 0x7340c381b30066 0x1882019c1d50bde 0x35409a41578c86 0x61e161836082e7) (w 0x6ba0d9c1d11329 0x23920d7c965099a 0x12e42a142a39756 0x6ce18881b2858f)))) (q (q (q (w 0x10a03cc0790e25 0x124c24642ab8556 0x107c31f42eb8cb2 0x3c39c856b0c52) (w 0x3c2ae850b0962 0x1bcc0354347834a 0xcac0fe862906c3 0xd1c44e81f90f5a)) (q (w 0x3c36381d502ee 0xc921a3c86f0a16 0x1a8c39c86290396 0x157444e850b001e) (w 0xdda1d8c00f0116 0x6540f783b7986e 0x2fa402d83b106f6 0x20fc44c8969068e))) (q (q (w 0x3c36381d50116 0xf3a0cac50b0962 0x133401985850a22 0x23643e8887d080a) (w 0x21b433d89a3044a 0x1854036888b0132 0xa0400786a303aa 0x21d2019c32f0622)) (q (w 0x79c17f434786ce 0x94342824b000e 0x6245088465050a 0x18b43e9887110da) (w 0x7e43d685a30c56 0xd9c019834706f6 0x1a8c0ea812f065e 0x142c258800f0d8e))))))) (q (q (q (q (q (q (w 0x1b3c1db4007832a 0x3c36386a30067 0x12c40ea850b1612 0x1c2b6880101d6) (w 0x1e007808b032a 0x1c41d83670329 0x1ff402d883a81d7 0x654140800701d6)) (q (w 0x1e2003c00f0116 0x3264140832b03a2 0x1c4a075c00710f6 0x786007819583c2) (w 0x104a0fcc64304ed 0xd040df4277955e 0x1fda17fc32b050b 0x139a1a3c3af0396))) (q (q (w 0x1a8c01b84c31392 0x252400743b1801e 0x40c00188f4876f 0x14c4e687330276) (w 0x158c38881b513aa 0x1ce431683b70a7e 0x126c32183290836 0x21c443a8bd7074a)) (q (w 0x76401f86c710de 0x17bc00786a30b0a 0xb84240400383aa 0x14fc2b188df00a6) (w 0x106c39c862d1292 0x2ffc1d286470c86 0x226444e832b0936 0xec44e28003064e)))) (q (q (q (w 0x115c2c285ef007e 0x76435186c703aa 0x1f42029c00f17d2 0x179415d860304ee) (w 0x3c35186c710de 0x1f7a0dac4c30486 0x179409b86030ab6 0x6d419382ff0656)) (q (w 0x90c12b82cd0986 0x1a8c0298243068e 0x221a029c00f03c2 0x76444e88a50326) (w 0x5740df864c8327 0x35c3e683bf00e2 0x8943fb8bdf04d2 0xb7c1958343026e))) (q (q (w 0x95c166886f110e 0x2bea06bcbe90bca 0xc544e280d70cb6 0x95c1d7800f17d2) (w 0x8e4344807681af 0x3c363886f110e 0x5f203bc4490986 0x1a2415381270256)) (q (w 0xca449c80b30e86 0x2bec15d8b410a66 0x112426186c700ee 0x221a03bc00f006e) (w 0x130c363886f0392 0x422059c077001e 0x190407f89a917ca 0x2d042998ba10e86))))) (q (q (q (q (w 0x1b1c0598afb0576 0x1124261800f0d46 0x1de03b832104ae 0xc9c001c0031389) (w 0x35c5f484570326 0x14e0f0805300ee 0x1bb429982850af1 0x1de00786a30d8e)) (q (w 0x10c4437832b026e 0xca403b40b3899e 0x2cc02940778576 0x133c218807703c2) (w 0x19411c407780a6 0x2ce43784cf0656 0x141427183f506c9 0x19ac31486e30b5a))) (q (q (w 0x2d045d086410c86 0x161435186c715f6 0x35e00781d50bde 0xb3422b86bf0166) (w 0x49e30a8431076a 0x150a06bc45701ad 0xc9c4e28afb063e 0x2cc06b812b97d2)) (q (w 0x10c430a8077024e 0x7841668053076a 0x1cb43174053801e 0x190c2b189cd06ea) (w 0x1b1c1d284eb0b9e 0x1f6c44c84d10d46 0x3c0ea84a90bf6 0x95c1df810a80ef)))) (q (q (q (w 0x4b414b823f00ee 0xebc12284d1113a 0x1de0ea830908fa 0x78403b83270905) (w 0x264a03bc05305e2 0x1b404c895307ae 0xb3418780770c2a 0x93203bc05309a2)) (q (w 0x14c437832b026e 0xca406140b383c2 0x15602a887c8187 0x2ce02980c30165) (w 0x25840fe8a0104c9 0xd3a061c5850bde 0x2a6c28d89770b32 0xdb41c485e702c6))) (q (q (w 0xdd403b80c300c6 0x78435180c50746 0xb3430a81d5001e 0x13440368993071e) (w 0x1ea03bc0530166 0x259c05280c70656 0x146c4bb859902ca 0xdb403b85e706de)) (q (w 0xe241c780c300c6 0x3144c983a306ea 0x2cc218861500da 0xb34351805309a2) (w 0x31e2029c00f03aa 0x1872029c05303c2 0x18e291817f00fe 0x148c0ae807f07c1)))))) (q (q (q (q (q (w 0x5741b6407782fe 0x148c239817f00fe 0x78a059c7990c4e 0xcbc0298253062e) (w 0x2e437f80d28187 0x3a063c00f026e 0x1bfc06181df01a6 0xa340fe83b881a7)) (q (w 0x1a3c24582750bce 0xa0437f822101a6 0x115c2b9832b10ea 0x75406184d103be) (w 0xe7c33640d380a6 0x1bfc22284310d1e 0x3c19780d30502 0x134405940c38186))) (q (q (w 0x30e06180c681a7 0x21ba063c3290e59 0xa1403b40d78256 0x2e82085c13710de) (w 0x30c06341278c8e 0x23a429f8416825b 0x8a41bf88f506f2 0x126c51b84ab0c86)) (q (w 0x7542fe800f0b0a 0x5d4148416380ae 0xb0413787230c52 0xdd40df81d71702) (w 0x1a2c313847300c6 0x21bc09b85fd0472 0x4b406181d500a6 0x4a417f806282cb)))) (q (q (q (w 0x58c0968319026e 0x1f6c26188a5176a 0x2fa40b284cf113a 0x14c061886f04a6) (w 0xe74068416383aa 0x265c0b186c3020e 0x133c452889d00ae 0x81c0b284990986)) (q (w 0x14c0ea8be910de 0x30c44c812d001e 0x74c00e886e82c7 0x4b409b80c302c6) (w 0x1c8c0ae83e082c7 0x1dc23981d7071e 0x59609b87990c4e 0xb0413781610be1))) (q (q (w 0x17e415381bf0306 0x94c09b816508e6 0x596096805302c6 0x392085c1290215) (w 0xbd409c82e706a6 0x41c51c8add0796 0x21d402b810b10da 0xc64438887d0006)) (q (w 0x59424c84c3099e 0x30c22b8be9064e 0x58c129812d0d8e 0x14c00781d50bfa) (w 0xc0e980d28007 0x1cb2001c12d026e 0x14e00780030116 0x2272061c0f3162d))))) (q (q (q (q (w 0x7fc38640998132 0x396320865081a7 0x1c4c19984371742 0x1a8c39c86290dfe) (w 0x14e28b800f00a6 0x14e02980030ba9 0x17cc18a898d1315 0x11ec024834110de)) (q (w 0x3c42f4889d0c2a 0x6940e981bf17d2 0x14c0ea896902ee 0x22c0f0886f107e) (w 0x283a079c00f0006 0x123a070c67d01c2 0x17ca085c4310336 0x7f41a08ba1008e))) (q (q (w 0x2274137828d0216 0x30cc1c081a501c2 0x17f435182c10fb6 0x22645f484b903aa) (w 0x784007808b01e6 0x38602981bf0006 0x19e40b086d90e45 0x75c07085310aaa)) (q (w 0x22f2070c1e100a6 0x12e461982a105d2 0x43c437410b8bfa 0x12e41c0810b0b56) (w 0x22643ed8be90bfa 0x3cc001808b03c2 0x27a087c1d5001e 0x1b6436b86790102)))) (q (q (q (w 0x1ce427e80630c4e 0xdec44e8431021e 0xe04070810b06ea 0x3cc0298be90972) (w 0x7843ed889903aa 0x27e00780030116 0xa8445e80cd08d1 0x17f410485a30b56)) (q (w 0x3c045886e819b 0x784090800303c2 0x27c0e980030116 0x3262029c00f00a6) (w 0xe001805303c2 0x14dc65585650379 0x1d9c3b487110e8e 0x142c00784570116))) (q (q (w 0x115c045832d0006 0x2c2439c862d0c56 0x12c4363850b0312 0xc00786a303aa) (w 0x14dc49e890680a7 0xc007816d175a 0x27bc11382fa813f 0x2b4c23386850496)) (q (w 0x86402940e19612 0x4bc22b808b03a2 0x27c07040f3801e 0x21b412880cd01c3) (w 0x1ce4316862b0fa6 0xcac36381891612 0x12c407185fd08d6 0x142c00786a303aa)))))))) (q (q (q (q (q (q (w 0x4bc079832f0006 0x115c0038002819b 0x22c0668266800f 0x1c129800f08ae) (w 0x14e2b68052819b 0x115c04581f70065 0x1ce4316862b0d8e 0x12c400786a31612)) (q (w 0x1c001850b03aa 0x1d740f7879681e7 0x23412d8b150b56 0x3cc01c803d0112) (w 0x18ac22b808b00a6 0x2c242fe87390c5a 0x754258800f000e 0x200a01cc0030a16))) (q (q (w 0x624316862b01c2 0x94407180c30d8e 0x2c243e180fb0b56 0x17f435184b10e72) (w 0x142c007800703aa 0x10401c832f0006 0x7542588b090072 0x33400380030a16)) (q (w 0x22640208be88073 0x7540668039053e 0x3c22b808b0006 0x21d2003c00704a6) (w 0xe641d887d035e 0x3c1a888d90d85 0xa0403c403d8006 0x744029c0030083)))) (q (q (q (w 0x112419082ea80f3 0x179c1b78b9d098e 0x3f400780030886 0x179c5ce408983a2) (w 0x2cc0bf84c702c2 0x2260e880fd0112 0xcc0ea407980f2 0x3c36380030d46)) (q (w 0x13f464a80b28067 0x22e0e883510066 0x31d201ec03d00f1 0x31d203cc5270886) (w 0xd7426d408d82c2 0xa042f3818700f2 0x1c4078253062e 0x33627e80328187))) (q (q (w 0xa01ec03d0185 0xc46c808901d6 0xf41a886c3001e 0x3f4046817e807b) (w 0x179c03cc2c300f2 0xcbc01e8007101e 0x203c0e88040807b 0x1b0a044c0070006)) (q (w 0x22a046c351102e 0x3c04687ed11b2 0x22e044803d0006 0xbe436780d5088d) (w 0x13f439c89830c5a 0xc00788d9000e 0xb7c34384db03aa 0x7540e886ab0b0a))))) (q (q (q (q (w 0xbaa061c00f0d8e 0x54c5a785f90d12 0x6cc2638449006e 0x3c41d80a110fa) (w 0x236406181d10006 0x3c001808b0fda 0x2002045c03d0112 0xf6045803d011a)) (q (w 0x1ff403c82c906ad 0xcbc044808b007a 0x14e1618052807b 0x16b203cc5330751) (w 0x1c0ea88fb0e06 0x22e25188f68113 0x140428786e1041d 0x1b0c07680d102f2))) (q (q (w 0x12fc1a88207176a 0xf40ea80030bfa 0xb0c26d408d801e 0xd4404680cd0187) (w 0x260c31680bc811b 0x3c00186c70e72 0xae404540cd83aa 0x1b8420c88fb0406)) (q (w 0xe0c06685010a1e 0x20d446c86a3000e 0x754007800305be 0x169c06f898a8117) (w 0xb7c41a8739019a 0xe12066c1d5001e 0x1cc42d988f70eea 0x1c4c580df11f6)))) (q (q (q (w 0xb7c41a88d90d46 0x3460ea800f0006 0x167c34383830375 0x1a8c00380d10406) (w 0xb7c41a88d90d8e 0x7542fd800f0006 0x334280850f0dc2 0x1b0c045c0030116)) (q (w 0x33601e83510076 0x2c942d780290709 0x1d9c53a87110b0e 0xa600381d50eca) (w 0x1c9c068c6451741 0x1df438883ab17da 0xcb43b287670052 0xc06c88d90d46))) (q (q (w 0x9409d4029801e 0xa2070c021004b 0xcc280850f0dc2 0x1c9434340298006) (w 0x16cc106800503d2 0x1a8c0ea8007070a 0x15845a14005801e 0x16ca075c003001e)) (q (w 0x14075802301c2 0x29d43a687110b0e 0xcb43b287670ed6 0x236436384bf000e) (w 0xcc280850f001e 0x75401485fb0006 0x6040678134800b 0x3f41f6817e8053)))))) (q (q (q (q (q (w 0xcc27e85e70586 0x4e2067c351019a 0x8c17989610042 0x236425f8007074e) (w 0x7542f7800f0006 0x13401289608043 0xb9c386802106fe 0x3ac014868705ca)) (q (w 0x1c4446f8a750efa 0x1b1c25f86a3000e 0x7542c2800f11b2 0x86001850f0a02) (w 0x834196874f0ecd 0x267c28285d103d6 0x1a8c315864302ae 0x17bc2c2800f0d8e))) (q (q (w 0x84019402583aa 0x3341a880cf004a 0x1f4c3f6803d011a 0x961978053019a) (w 0x14e42b081730375 0xc25f800f000e 0x20d2014c19714f6 0x80c01440338b92)) (q (w 0x1b844cf850500d2 0x1a8c2f7803f0a02 0x75400780030b0a 0x21f445a88748053) (w 0x1363218ba0807b 0x1cf461a8c291571 0x6244c1837711ca 0x1b1c371862d097e)))) (q (q (q (w 0x75400786a30006 0x1a1c16f887080a7 0x3c351836b06d2 0x3c36380251112) (w 0x22c4434025865e 0x185a045c3270076 0x3c351808d8396 0x94045883b019b)) (q (w 0x23441d40cf8c52 0xc2ae86a3011b 0x1aa070c025001e 0x17ac30b8063077e) (w 0x384193829f0bca 0x326431480cf17d2 0x3c001855d000e 0x1444340cf804a))) (q (q (w 0x16012808b0fb6 0x35c20e804b0eb5 0xc00782cd04ae 0x2b9c09780071932) (w 0x313c5d087810c82 0x6e441d886d01b2 0x4bc25f808b000a 0x3c001855d0d46)) (q (w 0xd52002c0cf004a 0x15845d082350536 0x143c4d88b4106ea 0x14240e687390a02) (w 0x21b446c887d098e 0x1c64c883b10de 0x1b1c00186a303aa 0x1aa025c00f004a))))) (q (q (q (q (w 0x131c3c680b30b32 0x221c46c88a50bd6 0x1c64c8003064e 0x940028be90096) (w 0x12c53780cf001e 0x94067800517d2 0xb9c57781f0800b 0x237c1af822b053a)) (q (w 0x2e843678b270a5e 0x1a8c00185fd1822 0x754316862b001e 0x14000832710da) (w 0x40401e404b804a 0x23645a08add0a66 0xc0038c9910da 0x33e0ea8025001e))) (q (q (w 0xad415b83750605 0x131c01e83551362 0x14cc29e855f0ac2 0x23645d0894910fa) (w 0x33c5f4886d0fa6 0x1ce457a83270e16 0x142fe80010096 0x1a8c0ea80071932)) (q (w 0x3c01286c70006 0x12e012886e800b 0x1b8443a84bb0f05 0x190455e86690c2a) (w 0x1f4c5d0894917ae 0x1a8c41d804b059a 0x1436380030aba 0x754316862b0c52)))) (q (q (q (w 0x2f9a067c00f004a 0xc94320848916ae 0x3c3518003113a 0x754316862b0c52) (w 0x8c406a81ba81af 0x1c4c287730d9e 0x3c00188d90d46 0xb7c34380d717fe)) (q (w 0xec1938c61053e 0xc2ae86a3019e 0x17bc2c2800f0d8e 0x33e01281d5000a) (w 0x307c55e828916ad 0xaf400181d5157e 0xfc193886d001e 0x18ac31680cf0002))) (q (q (w 0x1614012800f0d46 0x33e0ea80050bde 0x21b43e9804d0041 0x33c00786a30e72) (w 0x2dd44d84021800a 0x2fa402a84c70e72 0x1b1c0038c990042 0x17bc2c2800f004a)) (w 0x8606781d5000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,105557411569692),(1,1867872),(2,1026920777444245532),(3,1867861),(4,106113610194997),(5,824251650809536564),(7,1867902),(8,1112506767919538279),(9,15638241382),(10,1099007517063970918),(11,128657491853459),(12,128657491853475),(13,9445602260534206660760),(14,990897481875718197),(15,2393579374873551648491361030807558),(16,1026920775028211740),(17,802211744924353257518410235929),(18,15302402076),(20,8412179219504895008793),(21,16577765545),(22,9003074083387744747622),(23,73752592523261496807063649),(25,3837377671029682544645),(26,5704785945),(27,13423403111),(28,477891100340280185868410847272),(29,12214247431),(30,8191313691528535801908),(31,531481937547378695),(32,954869234612838428),(33,1076488965479981159),(34,14362927207),(35,274853821217828904958502928409),(37,125348620959772),(40,4989928379744961510708111898476561),(41,37884864084408839743141105775264604166),(44,7416352310089361440864),(45,53196315114235139595763737),(46,14227873857),(47,609127254935216706321675763776),(49,8117432172631837638684),(50,606651374856641442168424628252),(52,17946687563788351765350593908302725124),(53,95668317397020),(55,756688309946753156),(56,900803498022609028),(57,527426234952074045781106040964),(58,30528955991944596948197396),(59,990880989201309724),(60,65289926827572663012483113),(61,9731940380),(62,106115221143580),(63,9463439388),(64,13758472220),(65,918813498284212253),(66,477880520911053362521295888409),(67,77379111457431686516310068),(68,37885188637626028564694090926505639940),(69,8412580088799998418969),(70,77379959890561088797179944),(71,125907840344228),(72,2361403943107344596998),(73,15369789542),(76,58035228504519832748228672),(77,87971266134044),(78,16040050790),(79,310355133012428528012848769524904008851477),(80,869296443176157224),(81,100067035119783),(82,11678236816),(84,17281262133321416560663844531669762054),(85,9076870068534930620518),(87,10201276468),(88,3837319124235667644433),(89,990910679572807708),(90,8560194582591139094669),(91,15839035553),(92,106113677393948),(94,95043827631324189314992213101654527154276816144875524),(95,38551851406509712621966464366888673377),(96,1450145),(97,14765531164),(98,905332388095271008),(99,1572893),(102,1153051262281130086),(103,1026920777914007580),(104,69826908086319),(105,982960056939488508080921034756),(107,633894215970143627183099805760),(108,572010482681241625),(113,414379549934198803),(114,1153051260938862703),(116,73752408055763575509295125),(119,414377899861417989),(122,819724957680066612),(123,1581073),(124,1499262),(126,117111746986012),(130,120956547743772),(132,9076870068534930358374),(134,125906363736227),(136,15906586676),(140,129758143692902),(141,1031441426146468003),(143,39715473597214220588024473990514655328),(146,7969961829223414095968),(147,69826908053551),(149,574468862844135293222097043521),(152,7416352310089361391644),(153,6378258778879056875219040088756936767605369559606966595141636),(155,121510329843740),(158,4787223123837444722041542645784609),(159,125908377215072),(160,38552257074509128810296097880612012073),(163,604186074354943536047022768328),(164,9076766475296261193824),(165,65289373785574159936569476),(167,954878033189175392),(168,74356870965626973914816608),(170,819750800901554279),(172,70125556787483128968052839),(173,10671579164),(174,10403078172),(175,120406926319644),(176,14698111004),(179,1062975421309165769),(180,16779002019),(181,129207448117277),(183,7416383839136856023068),(184,100067035111527),(187,792721501052207157),(189,121510262743069),(190,990879889287643164),(191,120957017735196),(194,1044961022799683789),(196,38387896309796549945917471),(197,4685909894469521956895),(198,869241461622087708),(200,1031434828539830425),(202,12953051232),(204,604184865318429938479321612420),(205,15638012006),(207,4685909894469522038815),(208,604179726793288143515446722657),(209,130307497607233),(211,968391031363125350),(212,122610244370528),(213,17946687563788351544075255957703360537),(219,69218936178213356043026528),(223,95668316930076),(224,237703832053155936910962720774),(225,1153027618821578780),(226,110513871634534),(227,88521357131804),(229,16040058998),(230,125357748199476),(231,88520954880028),(232,106113677860892),(233,88520954478620),(234,1867876),(236,13422501913),(238,9445732883614091321440),(239,106113677860960),(241,12953518176),(242,10200784920),(246,11274616861),(249,609136625364764877852272533606),(250,138002938036308),(252,172881887543903900103584405902558645764100),(253,91270472294428),(258,7084238822330750910504),(264,247607957051727731906119254020),(265,11342749859),(266,70126146939164004134969480),(267,15369281699),(268,869282694717505589),(269,9003056068993060913315),(270,1062975419631083653),(271,15369281669),(273,16577388646),(281,59845517820607085140049944),(283,1049464070926041191),(284,9002984002600647262261),(285,9076798001594171441248),(286,92919941062758),(288,96218610196582),(289,100616656707686),(291,105564391079989),(292,3800358072196287201305),(294,66498004317632432917880860),(295,819752450236145767),(298,128108473950310),(299,15637749862),(302,633890590004517199761728847968),(304,534855084113614949259064533124),(307,12886278208),(310,125908511531209),(311,1433771),(312,1400995),(313,1126030764565946531),(314,1925291),(316,8449626719130453811225),(317,127558718357668),(318,11602029736067659326807039755094706603395811319814),(319,17281444724529682606452437474557018130),(320,1581233),(321,900826036869734472),(323,15906250893),(324,31435871668058053327265809),(325,120410818740252),(326,129754184630436),(327,1062946280492531852),(329,129753781928076),(330,129754184581260),(332,1967594299905833838603212238823430),(335,105564391079964),(337,1416241615948943546426631198513611734683615238),(338,131403519107230),(340,15771787292),(341,1076488965278654567),(342,127556637810790),(344,39715433032384131882314864019211755623),(349,121510329843777),(350,572014334193295401),(351,83568588496948),(352,1450159),(353,12953329692),(354,11879653534),(355,70122383470058210811371545),(356,12953460905),(357,11879653521),(358,1450153),(359,129755325481124),(360,977391626500972596),(361,88519142539292),(362,70125113998062017867710609),(364,3800421122591875735577),(366,12953165852),(373,609133300449902632736692101217),(378,3691298838),(382,134155787903078),(384,1491063),(386,105564390989852),(387,8449433037409784758374),(397,1053963823135326236),(398,121510263521344),(400,16577650790),(410,1581182),(411,12953510032),(413,12953510014),(414,12953190526),(415,116561118822497),(418,1126030764565946594),(420,1302654),(421,1098999269787607136),(422,1031445275377049696),(429,1157554859559575692),(432,8707655926496084828188),(433,16576921702),(434,32039855012065095822385156),(435,106113140432949),(438,108312768168068),(440,116009349562500),(441,124805442584708),(443,15053092658833045274690),(451,2028481146727829771642927361236998),(458,140750441873568),(460,116561655931021),(461,954875284611965060),(464,9003074083391570256005),(467,179226167279687),(469,179227241136199),(470,118210990497894),(471,14362935495),(473,609140252142318315476933337235),(481,74054639456641084067463223),(483,96218610172044),(484,64382384205395766142304284),(488,39549320097733549837842482221934747745),(490,9261337509270549151846),(492,134155787862118),(493,129757741588643),(496,89070240825409),(497,1703885830509216145507382959587332),(498,120407396073604),(499,129203489095812),(501,71335183583371458252169318),(505,4021858630813608386630),(507,8449599694788474773668),(508,574459795531526292528778248295),(510,42540367076656659825509152104693678176),(511,122604070289518),(512,15369314469),(518,8449509606301105332326),(519,314472435651596187739407646726),(520,619044377325407096303517343945),(522,328785315336847385),(523,463922444504809545),(524,17946687563788351765350599955885113348),(526,532378599608658535335627849753),(529,116558433886297),(532,29017208385589903601303558),(533,9445777926760680521824),(535,172881056776406533322533137784650936221702),(536,14027399264),(539,14026940512),(540,941364485729419361),(541,129207985938565),(544,1179774),(545,121510733455388),(553,604183051560571944536686379032),(556,120960977477660),(557,1450142),(558,125908377215078),(559,17248010336),(560,67959357408044335892045904457857572870),(561,1031424931324518553),(567,128104446853172),(568,1130529415317094613),(569,120960776315076),(575,69826371133527),(577,761192454027657268),(578,963886881375977558),(579,490940743599890452),(580,60480052568134),(586,495452590638030889),(589,495452590436966473),(590,1153049063324942481),(592,1941733),(595,4685909894469454659609),(597,31435871731112847029248008),(599,140752857989289),(601,77380255538428507475165389),(603,1108019663920128147),(606,16118633916873586934130557658840899600),(608,69827176546398),(609,119311441764448),(610,2056318),(612,119311441666144),(613,119311441272928),(616,119311307055200),(619,954873085051469896),(620,1031442525658071142),(622,977398780306587745),(623,69217792367483099658092646),(626,756693258285949060),(629,572013783833829449),(630,6530611312989726621721),(633,609122116668293296292033273864),(635,1108019663920128155),(636,60480052191273),(641,4685909893919765954589),(642,486445941273698309),(643,954868685393428505),(652,9261364529219851952338),(654,121510732496924),(655,633895425228112763313156210806),(657,120957017620508),(658,121509792972828),(659,121510330736668),(660,995415378645057633),(661,864785146498285632),(664,1941709),(674,10939777052),(675,1098998719897084000),(677,106114214731872),(679,16577650814),(681,122610245099646),(682,1941739),(683,1004422574275289185),(684,1004420375252033633),(685,120957017677852),(686,141300130111585),(690,436900847076179985),(692,828755250437464166),(694,12952707125),(696,70126147105793888993419316),(698,16846250110),(700,8191345279406278180960),(703,15369535657),(704,9445723876418527690848),(709,125905088528524),(711,15906726117),(712,1062975419295539302),(715,109962437927015),(717,9445859000902036996222),(720,116550178906133),(722,125906430795912),(731,16846119038),(732,9003074083389892231270),(735,40878466949001495932560044426695204946),(738,1062977070777794724),(739,125908377247907),(746,14227767325),(747,1071982617677865062),(748,71333338764831306229579879),(750,17248559230),(751,69218936178212807294337126),(752,129207985635491),(753,125907504537702),(754,11342733414),(755,1925222),(761,954868686333870134),(767,16040943742),(771,1099004216314503270),(772,9003074085041038983270),(773,1044961021927202980),(785,8449581680390569566304),(786,125908377215145),(787,16778551324),(792,1098998720098902044),(793,1062975420436389990),(794,1098998720098902112),(795,129207985537164),(796,9445804952206466400352),(798,1062975421309165701),(799,1153051260939215017),(804,963840145755660340),(806,990879889287684124),(807,9445804932963335544934),(810,8523825246),(811,73753182891128349166551142),(816,1108014716520284262),(818,4021867644610805334082),(825,130307497607220),(828,128657491853504),(829,8560118009301034016901),(831,1099007517063979172),(833,120957017563164),(851,14228324417),(854,1416241615949024695872086655212401595296907270),(858,396364600662482969),(865,100059853537308),(870,1044961022128595140),(871,69826908004443),(883,1058465770475077772),(887,869294787197820956),(888,574464631271698236443916009613),(895,17248559200),(896,12885426217),(903,1783450743219552262),(905,1581200),(909,14462634679850527547410),(910,1062977069368344687),(918,12885426205),(924,8523710556),(928,117112149655684),(937,3350821),(940,954846689792385077),(941,1807988106798641053702),(945,3219773),(949,3350845),(956,3187015),(958,3252551),(959,70125667436400930001584260),(961,436899747295928337),(966,1098999269787607193),(970,120407396147332),(972,138003475005653),(980,756693807639068712),(982,67077457846357),(989,963870384339034164),(992,3136275284443231682585),(994,65289927187899670831825049),(996,106114550341785),(998,9003002016997143888004),(1000,89070240825396),(1004,108312969625746),(1007,864780198695960640),(1015,9224471039423098298470),(1019,1071965574308085862),(1034,125909316288644),(1035,56628540252201),(1042,1031448573777617060),(1048,1062975420436652134),(1059,609131789255725586113436270710),(1063,574462213383165519038013177992),(1074,9076843043634604195911),(1087,436897547534540832),(1089,360328107062009881),(1093,905329639316308121),(1095,70125113921492577663877265),(1097,69826907758642),(1101,436889297707253777),(1111,8560081976655387877385),(1112,1053962173800874068),(1113,1062975420436652185),(1125,3800358068347996520473),(1126,9076626847212655263888),(1132,69825498636343),(1134,8781713156154108223584),(1135,1783483732595408962),(1137,1837526928123854914),(1138,262470491963644309505084358662),(1144,970583378695953333385852747782),(1151,262470491963644302907209203716),(1153,117657945514073),(1154,7896161326732772384852),(1155,32039854998554296940249104),(1159,8560320698775345209508),(1160,106115154206864),(1161,463924643527991334),(1169,56628540227625),(1173,436900846807285789),(1174,65289890294415920385376392),(1175,617041529609068566),(1178,13423345736),(1179,1098999269854716051),(1181,117661167190105),(1188,1040478),(1194,1049448671051579432),(1197,572013784035156041),(1198,117108324352147),(1203,95668317397088),(1205,680083678659026964),(1207,47834460618772),(1208,124809067012292),(1217,7181475932),(1218,3691421734),(1220,396363501016424468),(1224,8560320698775009566884),(1230,16118796223202414173910427583037767686),(1231,59380540940324),(1236,124809335472341),(1241,4827797863493787298636242756108390),(1242,1108014716319080658),(1244,69826236915797),(1248,819750800968704165),(1250,14362869846),(1255,9224480056519232798924),(1256,3579051196402905620505),(1262,1099007517265797316),(1265,8560320698775009304709),(1274,7933005281335362977945),(1275,109961364119641),(1277,328785314464317460),(1280,6161744002556537618502),(1287,3136275277845557878804),(1300,414379000178352148),(1301,118207836004499),(1314,118761550749765),(1325,1053962173263970376),(1329,31435650374687562276347921),(1338,3252549),(1341,8523792478),(1352,21103746035596512866925192324785225734),(1355,553993337607725124),(1356,9224480056518897189027),(1357,128657491853364),(1365,995412078834753689),(1367,122604070322294),(1368,74357129233564152391721113),(1374,2576128492272046993798200480104454),(1375,463926291654434857),(1376,77379960363470937186582646),(1377,69827176439895),(1378,2576128492272047016320048250077190),(1379,463918594066292761),(1385,436899197540278292),(1386,1053962173263708200),(1390,35736879570961),(1394,138004078960837),(1395,48380659310599),(1399,468400752277372933),(1400,3579082729849251667985),(1401,3246919713490326421521),(1404,468400752277348360),(1405,12214345782),(1407,9003074083389556687011),(1412,50583441154115),(1417,11207630901),(1425,3136275277845490769940),(1431,74357940935341587687309364),(1433,1062977070777917636),(1440,69827176415287),(1444,14499438109751106387972),(1448,3246811622151735681029),(1451,38387305919409498479984711),(1452,1053968221517553861),(1456,53330676416537),(1458,9076770979995400216723),(1469,436900846807261209),(1470,1031445275444158597),(1471,53332153114644),(1481,1099007517265797284),(1486,1053962173935091798),(1488,8523792494),(1495,968391031162069145),(1503,954846687443263509),(1508,3578997148809330630676),(1514,8449514110450958409861),(1515,69827176489007),(1520,436897547735506969),(1524,12886147096),(1526,3837359656632313913361),(1530,3579082729848782200849),(1531,999917328065290387),(1535,3837377684774920298501),(1551,572013783833567273),(1554,10201079832),(1558,414379549934166035),(1575,83569393803312),(1579,8523620439),(1592,14362001473),(1595,11274821672),(1599,1031443076219551877),(1612,14228652116),(1620,4353827965996116385811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475349 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x22942d684c71489 0x1ce45f4888711b2 0x3264010808b064e 0x94001800f000e) (w 0x75400285ef0b0a 0x3fc44d4005819e 0x18a42ae808c8043 0xc00786a3004a)) (q (w 0x156241883a809b 0x14dc02982b516c1 0x2b9c37084a70ace 0x3c00184bf0372) (w 0x11242638ab080a7 0x2b0c4a4887d0a66 0x22e00786c70006 0x88c026805317d2))) (q (q (w 0x1417880071932 0x21d2026c04b004a 0x107c562883b0c7e 0x2f5c37085670ad6) (w 0x309425f81b9007e 0x1b1c001855d0d46 0x12c3158629001e 0x75402685ef0b0a)) (q (w 0x141788055004a 0x1e0c35640558096 0x17bc3518585007e 0xc007819f03aa) (w 0x2fd42178948811b 0xaf4316862b011a 0x17bc2c2803f0dc2 0xc00786a303aa)))) (q (q (q (w 0x21f4360808a811b 0x14c5f4808d094a 0x3264025804d00aa 0x141788003000e) (w 0x1574066404d804a 0x94001829f001e 0xa3403f852a80a7 0x37c17781fd052a)) (q (w 0x75405e80c905c6 0x1f6c3148003001e 0x256c1024055804a 0x1b845ff805517d2) (w 0x1b1c2ae82f101ae 0x4316862b001e 0x1614001829f059a 0x13401280530bde))) (q (q (w 0xc9c0ea80050c52 0x2b0c4e2404d809a 0x1c64c81cd083a 0x6e425f80250d8e) (w 0x3c0258c250006 0xf6299803c80a7 0x1b1c0018ac31292 0xe8c5f64055801e)) (q (w 0x190400187f70eb6 0x25245d0829b0a7a 0x12fc57386a3189e 0xc0078c250372) (w 0x20ec121805300aa 0x1402580071932 0x14f425e4053804a 0x313c56e8949056a))))) (q (q (q (q (w 0x6e436380551586 0x14c0078c250006 0x9417880071932 0x1aa029c0050096) (w 0x22a02ac0b30682 0x1c64c80050446 0xe9a029c02500a6 0x1dbc244847f0ef2)) (q (w 0x1c1b280230c86 0x7540078003097e 0x125c010875a80d7 0x14cc29e84490d82) (w 0x2b0c6278949138a 0x1b1c0038c990006 0x1a8c01f800f184a 0xed401b86c717ae))) (q (q (w 0x14142c285ad00d6 0x140428781d50bde 0xc0dc804d0e72 0x3c002804b184a) (w 0xf8a010c053004a 0x2f2410081390196 0x16b4035802100ae 0x1404287803f0a0a)) (q (w 0x12fc0dc899f0e72 0x3c3518007184a 0x1614025804d0006 0x860ea80530bde) (w 0x14e423f81f9082d 0x134c263887510fa 0x80427e803f00aa 0x20ec4cf87390412)))) (q (q (q (w 0x16142f780210016 0x1c64c804b00a6 0xc00786a303aa 0x2e0268025000a) (w 0x227420e8ac31149 0x1b1c0038c990bf6 0x940078be9097e 0x2292010c1d50006)) (q (w 0x4d407f8103034e 0x80c10582ed0112 0x1c64c81ab113a 0x1ce428785010fb6) (w 0x7540078003097e 0x30412b82648097 0x1a40fe813b0092 0x8402580330832))) (q (q (w 0x14042f28063034a 0x2fa425f873909fa 0x2c026800f03aa 0xc14f82430fb6) (w 0x1fda010c005004a 0x14e41d784c10c82 0x84102805f08fa 0x1417882230486)) (q (w 0xa7c000800f0d8e 0x1ce2010c0250006 0xa60078be90052 0x814187895b0131) (w 0x844cf81fd0052 0xc0ea8001053e 0x3c012800505e2 0x2c193800b009a)))))) (q (q (q (q (q (w 0x22641938870800b 0xf2002c025000a 0x6b425f8b7b094e 0x140018513001e) (w 0x2dec13e886c8017 0x1ce4210862b15ce 0x6b425f800b0ad6 0x3c36381d51002)) (q (w 0x2e00280030a26 0x23fc1008299013d 0x2b9c281818901ba 0x12fc03a8b510ad6) (w 0x144c3638007035a 0x3c00286a30bfa 0xf02010c1d50006 0x844004025809e))) (q (q (w 0x4ec073820c8043 0x174c05685b103ce 0x3c5ab89070046 0x6b40ea8585000e) (w 0x237c53a8003000a 0x140c13e83770ea6 0x6b425f856b1256 0xfc00285130d8e)) (q (w 0x3c35185850006 0x21b440081d50bde 0x1ce4315862d0042 0x144c00781d50016) (w 0x1c43d80050006 0x12005c86f065e 0x2e00580218656 0xc00780f50071)))) (q (q (q (w 0x8e0ea85fb0bde 0xc843e88117108d 0x3c35185690bca 0x2d5c5004029898e) (w 0x1a8c43a86ed1116 0x7542c28003001e 0x15ac0938ac48067 0x3c35189831256)) (q (w 0x75400280030a26 0x2e8432388e4807b 0xcc01e81b10d9e 0x21f441d87d30052) (w 0x2840c5898311b2 0x1ce431686c70d46 0x140018513001e 0x2c436802303aa))) (q (q (w 0x1a8c1e181a08047 0xbd2014c003001e 0xddc1d184610456 0x19542998537091a) (w 0x211c07f802910ea 0x21f422484c70642 0x1a8c2fe886d11b2 0xc289800f0d8e)) (q (w 0x1bb2019c1d5000a 0xc00786a316ae 0x6c409e82a2807f 0xfc1da803d046e) (w 0xa0455f84950c8e 0x18b43e9886d0066 0x1ce44c181890c52 0x1a8c0ea802304a6))))) (q (q (q (q (w 0xc289800f0d8e 0xfe2011c00b000a 0x20ec03686150662 0xa0443a80a10072) (w 0x2afc5ab8c1e8067 0x1ce4315862d0052 0x21d443e886d0066 0x144c01184bb094a)) (q (w 0xc007800503aa 0x84c14640038016 0xc437400b84e2 0x21ba001c32f0042) (w 0x21ea001c0030042 0xe0018021000e 0x21c2002c3290009 0xe00280030042))) (q (q (w 0x18cc41d40058b3a 0x1fba003c0030942 0x21f400a8a9b0db2 0x4c0c2869f11b2) (w 0x243a007c0030126 0x193c4e083af0aa6 0x2ac2cd809705b6 0x177419e83d50212)) (q (w 0x4c0c28363013a 0xa010c0030126 0xc845974023869a 0x21f431e83db1536) (w 0x1a7c46c84a10bce 0xc0498013030a 0xa0408f86688053 0x4fc37f80130942)))) (q (q (q (w 0x8401480338006 0xa6003886d04a6 0x1f441b184b70345 0x278c2b886330bca) (w 0xc049869f04aa 0x8c009812a8073 0xe4194800f026e 0xc097886f10da)) (q (w 0x4642e38678801f 0x112c13c81a30fa2 0xd8c262869d089a 0x24c34f886f001e) (w 0x1922007c0290006 0x44c0a68547098e 0x19c3e480a506da 0x137c1358241047a))) (q (q (w 0xb2430383110ce6 0x9544f184010c66 0xa600180930d3e 0x112426385190fdd) (w 0x24c34f88d910fa 0xa401980398006 0x1a7c17e402990da 0x16dc208403d8006)) (q (w 0x20c4269858f0ce6 0x2a6a01fc00306c6 0x82025c5b70aea 0x1f42010c029007a) (w 0x24dc19484710c4e 0xe426882bb16fa 0xa6001886f0d3e 0xf640c283d10211))))))) (q (q (q (q (q (q (w 0x1a7c00984a1013a 0xf400183630126 0x117c0434039807e 0x21b401080290072) (w 0x982007c00f1002 0x8944324021898e 0x18041ba84150782 0x21d430481fd00ae)) (q (w 0x1a7c22e84a107b2 0x4c05788010126 0x1a7c01740298006 0x13dc00b402f8006) (w 0x195c330811512ba 0x61422e84a1075e 0x88c049869f0026 0xcbc00740398006))) (q (q (w 0x88c0148006807b 0xa60ce8556800f 0x12442298a2b0576 0x47426387d10f1a) (w 0x18f410b847d0892 0x1a7c25083d90072 0xc09782230126 0x1fba01fc86f000e)) (q (w 0x4c0c280390096 0xfc00180930d3e 0x1e007803d000e 0xa007c69f0005) (w 0xe3400140398c26 0xfe1c58002807b 0xa025c49d0005 0x1284001404d8c22)))) (q (q (q (w 0x1562c9800280a7 0xa02fc5950005 0x16f400140698b8a 0x1d62dd800280d7) (w 0xa043c3970005 0xe4400140898726 0x23630780028117 0x255204cc5c10005)) (q (w 0x1694001409f800a 0x2ae13d8002814b 0xa056c0050cc9 0x264400140b397aa) (w 0x3065998002817b 0xa064c5c70005 0x2d6400140cb8bc2 0x33e63f8002819b))) (q (q (w 0xa06ac1990005 0x162c00140d79166 0x37e5be800281bb 0xa070cb930005) (w 0x26d400140e7828e 0x3b6312800281d7 0xa079c57f0005 0x12bc00140f595fe)) (q (w 0x406572800281f7 0xa081c21d0005 0x4c001410b8bc6 0x43e22e80028027) (w 0xa089c4d90005 0x141c341158bbe 0x4662dc8002822f 0xa049c0930005))))) (q (q (q (q (w 0x2094001402d805a 0x4860b38002823f 0xa093c9dd0005 0xc1c00141298c6e) (w 0x5600a80028257 0xa096c00508dd 0x26cc001413587ee 0x4ee0db80028273)) (q (w 0xa09ec5d70005 0x46c00141478966 0x53623180028237 0xa0abca990005) (w 0x14108416385fa 0x59e10b800282cb 0xa0b6c21b0005 0x18f400141738c16))) (q (q (w 0xae015800282eb 0xa0bcc5910005 0x100400141818322 0x61610f80028307) (w 0xa086c10d0005 0x9b40014187842a 0x64621580028317 0xa0c9c6cd0005)) (q (w 0x19fc001419787b2 0x6761ed80028333 0xa0cfc40d0005 0x50400141a18742) (w 0x4fe09f80028283 0xa0d1c43b0005 0x23c00141a78c46 0x160028232811f)))) (q (q (q (w 0x332001c8150005 0x1f640b18015096e 0x4c049805300ea 0x56007819702ce) (w 0xcac31885e70199 0x43c00a832109ba 0x4c049805300ea 0x1c00781630066)) (q (w 0xce36c8156802b 0x574066844302fd 0xdb419581d10bce 0x65c0ba807502ce) (w 0x4c049800f00a6 0xa2a00ac015000e 0x12ec141410f83a2 0xcac0b1829e82af))) (q (q (w 0x540038327001e 0x57c2a984fa800f 0x110c31883e509ba 0x563a0800f0b6e) (w 0x6ae00783b307c9 0x36a0d7c087005d 0x6ac0918bf70052 0xb6c12e40298892)) (q (w 0x25604a86ff086e 0x11d449680730295 0xb2039c0df001e 0x7cc08c402d8306) (w 0xc84049819b075a 0x39e00980e68297 0x1c1ee80930296 0x12dc3ec41ab805a)))))) (q (q (q (q (q (w 0x66c08c807502ce 0x24c07340758126 0xccc2ac40e7800e 0x59c34a879509f6) (w 0x39c0d0811900ea 0x1d61ee80930356 0x1c4c025835905a9 0x5e414a83990306)) (q (w 0x1c12b81830592 0x7cc05182ce8097 0x24c0cd83ad0226 0x21d44e8883a8147) (w 0xcac073c87b1002 0x1a2400384590146 0xe6414a41138096 0x1d2055c0ab0233))) (q (q (w 0xcac22c40758226 0x1d636c80750f76 0x44e32083ff09f5 0x21ea03ac05300e9) (w 0x1c02041a19372 0x1d40bd82c30083 0x44c0844075800e 0x59c0c289c10f2a)) (q (w 0x4c14080ab0662 0x28c22780070126 0x1a8c19086d90096 0x23c406888e28097) (w 0x1df41d58a6307e6 0xcb43b287630ed6 0x12c436386010342 0x21c43e988751076)))) (q (q (q (w 0x1a8c003887b10da 0x1c0bd80408147 0x1d4003804b1556 0x1eec2b689048097) (w 0x14c003804b00eb 0xb6016814a8097 0xfc1b68275002d 0xb240bc8103051a)) (q (w 0x1a2c0b481150306 0x4640bc4017805a 0xb600381830592 0x28c09985370ac9) (w 0x30b407780d90c02 0x21d441d80e70a16 0x200443688710fa6 0x1a8c003842310f6))) (q (q (w 0x212416f808481a3 0x1d642b68891101e 0x1c211835101a2 0x12c00b802d0d46) (w 0x142c458408588fa 0x18a429885550e72 0x12c003808501a3 0x1a8c36780a2810b)) (q (w 0x103c13f82588147 0x7f40f983a314c6 0x24c00982810156 0xb41a886a3000e) (w 0x62405180e30c02 0x21d441d84b10a16 0x21ec43688710fa6 0xb41a886a3000e))))) (q (q (q (q (w 0x744020402d8d8e 0x12c00b802d0656 0x1d4042832108fa 0x5e025800701a2) (w 0x179431480b700c5 0x1b1c19581830f5a 0x17418e886f04ce 0x5c016c0071932)) (q (w 0x1a2020c335002f 0x2a5c3d6403f807e 0xdd431484b10a16 0x213a025c09900d6) (w 0xb2c0bb81cf0176 0x95c0c1832b0882 0x21bc64c8017048e 0x5e020800700ba))) (q (q (w 0x24c04e80130211 0x1a2c0cb404186c6 0x1d608a81670c4e 0x2160b082dd0135) (w 0x59c313868b01a9 0x26e58980408133 0x1b1c0f186ff0a3d 0x28e00b830104ae)) (q (w 0x31416683eb04c9 0x60c029806d0862 0x95c4378035184a 0x58a05bc0071932) (w 0x19600386a700ca 0x1940e985e500c5 0x1c05b8327063a 0x714032c0170146)))) (q (q (q (w 0xd409888008147 0x2de0038c9910de 0x1c05b809b0be5 0x5c03280a300b2) (w 0xa1c0bc40598216 0xb140ad817d0732 0x21ba032c00702ee 0x117c1fe409b857e)) (q (w 0x28e1b18093013a 0x27422f814707a9 0x28e051868b0126 0x19c204ac0950e25) (w 0x1bfc218828100a6 0x2ee00b819b016f 0x31628e85251535 0x179c5a085330af2))) (q (q (w 0x26c36381d30862 0x3264437886d05a2 0x9345f440d1800e 0xc7403a88a5058e) (w 0x32640688327110e 0x1c00b819b0176 0x1bfc00d407580b2 0xa040298ac08037)) (q (w 0x9205dc0130dfe 0x24c04c402586fa 0x5c0ca4099800e 0x1144313837081a3) (w 0xb0433540d58d32 0xf141d1841f0272 0x4c1be804f004a 0x63c38d402580a6)))))))) (q (q (q (q (q (q (q (w 0xbdc17a82e71692 0x21f41908109044a 0x13e3e988710126 0x11f41d782ad0271) (w 0x1bac3208025009e 0x12d400980531682 0x20ec01a86c70c02 0xc04437886d10ea)) (q (w 0x2fa2012c0071932 0xd60d281d30f82 0xc7444e883f003a 0x34464c8025064e) (w 0x164003801700ea 0x117c0298638804b 0x4c051404f813a 0x5c012804f809e))) (q (q (w 0x21bc00b80ba804b 0x9418086c70652 0x9200bc017009e 0x2aa00bc0170656) (w 0xd6c326402580a6 0x1661ca871300f6 0xb403ac32f002d 0x22c0c28068813b)) (q (w 0x1a8c0e5813c80d3 0x50441f408b802e 0x1c353819b0116 0xa9437883c68117) (w 0x1940c181c7037e 0x196121813d04ae 0x5dc07f82b309e5 0x180402b803513f6)))) (q (q (q (w 0x2274032883f0632 0xc745f480f10116 0x88c03a8c9910de 0x27400386a7002e) (w 0x19403a872c80cb 0xcec032c0070d4e 0x141c3fe408b802e 0xa7c1218040813b)) (q (w 0x22c032801700ba 0xcac032804f000e 0x1c0458c990136 0x127c29985be8083) (w 0x10c443e8579087a 0x88c04982d10276 0x156c3e840658026 0x31434180650132))) (q (q (w 0xb40e980130bce 0x1c64c886f0d8e 0x67c036812a8027 0x1d41828012805b) (w 0x4e00b8041005a 0x4a032c32910dd 0x13a009c075018e 0x22e003886f00ba)) (q (w 0x1d4027805d053d 0x5c020802d000e 0xcac04540078026 0x1e03a8013000e) (w 0x1a5c4e784430269 0x2f40b980e10d26 0x4e01c800f0306 0x2f416a891106e5))))) (q (q (q (q (w 0xe416481830166 0x273a00bc30b0236 0x1d040ba81a30a62 0x11e434d86990896) (w 0x2b0c5ce402d801e 0x149c221808d024e 0x3c3638011005a 0x46003818b007a)) (q (w 0x3c23c86950059 0x1a5c02a89ce805b 0x46008807c8083 0x4402f8167023d) (w 0x21f2008c013062e 0x21b4400883b158e 0x1540904013800e 0x149c22181111536))) (q (q (w 0x42027c03d005a 0x5544474011865e 0x1d640b800680ab 0x60c01c8531007d) (w 0xcc402a8712807f 0x1c0c182c90072 0x1c4c0b8888e80ab 0x14a4277807d8646)) (q (w 0x60c01f81f50186 0x1d442480390592 0xcbc003889110f6 0x58403e40118022) (w 0x12c34986970082 0x152025c0070072 0xfc025868b0c4e 0x14a2025c2c90306)))) (q (q (q (w 0x2140888059011e 0x7f4023405588ae 0x20ec27c82c300aa 0xed41a8886d1002) (w 0x1c008804b062e 0x11c1a8818c808f 0x2122008c32f0022 0x35c43d8047902e)) (q (w 0x6041a880530d86 0x20ea025c32f000e 0x2b202ac3510432 0x1b3c00f807d890e) (w 0xcd432188d90e72 0x2436187d309f2 0x12c402a86a506a2 0x12c458480070a16))) (q (q (w 0x74402581810a16 0x5bc19b404b876a 0x12c00881d10502 0x23405b40118022) (w 0x21b2008c0110097 0x1f4c400887b022e 0x11f40c5832b10e2 0x56202ac32f0022)) (q (w 0x21b420f8107125e 0x6b41958be110fa 0x240c0f28007007a 0xe40088055002e) (w 0x1684514887c802f 0x2dfa01cc5130656 0xe44008811177e 0x4402a80170baa)))))) (q (q (q (q (q (w 0x4e1958012802f 0x2dec43e85390675 0x240c00981e50656 0x4e02a8011002e) (w 0x1f200bc16701e9 0x12c4321801f15a6 0x1f4c436887b09f2 0x1b1c19586e310e2)) (q (w 0xcd400386a50a26 0x7e23e83b503da 0x1b0408e81db1199 0x60400f830d13ea) (w 0x4e009818b0022 0x1eea00fc08d0325 0x4400983350656 0xf400f4011865e))) (q (q (w 0x44025401389a6 0x5c403882648023 0xa54043828d00f6 0x4402980f30306) (w 0x4b400fc00705ae 0xa340cc82aa8073 0x107c02981830cd6 0x3c400803917c2)) (q (w 0xb5c096801102ae 0x2b144ce4039800e 0xa5c0c48619078a 0x149c54d83750092) (w 0x11dc0a987c509fa 0xd440e8878d0c62 0x1f4c438800f0d56 0x112400888750bea)))) (q (q (q (w 0x1c2638311025e 0x29403380828097 0x18a40c18173052a 0x19ec02585130e72) (w 0x4b416b80390622 0x440ab86c70f76 0xcac026801e8073 0x60c131404b8072)) (q (w 0xd443618985044a 0x15616b804d0622 0x60c146817104c5 0xe2033c00700a6) (w 0xe2025c04b00aa 0x9201cc04b0656 0xb24012c183009a 0xe601c804b8022))) (q (q (w 0x191c46580f70121 0x200427c822f01b2 0x1f4c41d886d10ea 0x156003801106a2) (w 0x190c2e683f31579 0x29c39c88450c8e 0x205c5d0898514f6 0xb0c02c871309fa)) (q (w 0x1c00885970d56 0x1b0c00889f700a6 0x1bbc449803b06a2 0xc5c02a80070d56) (w 0x2dec3238a908077 0x21d440084f917c2 0x21c43e9883b10da 0x444fb832b000e))))) (q (q (q (q (w 0xd1201dc0390076 0x2a6c34986910aaa 0x18c417585270c82 0x131c3c684f90892) (w 0x20ec43687bb001e 0x1c008803710f6 0x68c15487a880ab 0x3f40ce881715aa)) (q (w 0x1b0c0878053000e 0x224202cc1d106a2 0xe402a8059008e 0x2a6a01cc0070076) (w 0x28ac0b5808909de 0x6743e8878d08ee 0x131c39c80cf0c52 0x1eec289800f0892))) (q (q (w 0xec01c832b10f6 0x13d406d4039865e 0xa40918bf70082 0x6bc01787cd0112) (w 0x1b04224800f006e 0x59c035402f800e 0xa41f3404780be 0x110c54d80410346)) (q (w 0x3c01b802f0a4e 0x62014c0070d82 0x256c43e402f8196 0xea02ac00710ea) (w 0x21fc056403b865e 0x142c0c486cf0152 0x16600386ab0d8e 0x103c3878aef01a5)))) (q (q (q (w 0x13e4323822f0d56 0x1094578405f800e 0x190c02c80e300be 0x21b427c822f0c8e) (w 0x62439c87d310e2 0x1b1c28585f50962 0xcbc003883b0d56 0x115c09783510096)) (q (w 0x176202cc01110ea 0x3cc02982630732 0xc4402682d70306 0x16202fc0070022) (w 0xe601c803b06ce 0xcd200fc01f0095 0xcdc00f40398072 0x3ec21b804d0386))) (q (q (w 0x16844c4401f8dfe 0x1304299823b10f6 0xee36380af1002 0x12e158800f0331) (w 0xec050832f00be 0x23741ba8641003e 0x14c079802b0306 0xb5c0268011006e)) (q (w 0xe443e80071076 0x7c197801a8077 0x20a00dc0390172 0xabc0aa828f001a) (w 0x294132830b02e2 0x107c21b83c50092 0x60c334819106ea 0x1bfc02680f301f6))))))) (q (q (q (q (q (q (w 0x36003828100a6 0xec00dc32b0035 0x1c4c55781dc80b3 0x1bfc35284cb0d8e) (w 0x12c334405f800e 0x60c197831111d6 0x17c4258177009a 0x14c140805903be)) (q (w 0xe437f803b06a2 0x3400f403b800e 0x4443a883b0bea 0x24ec00d800d800e) (w 0xe4008803b08fa 0xdc002800c8037 0x252002c0070022 0x11f4004884909a2))) (q (q (w 0x4bc002854b03be 0x1601c803b0036 0x1bac004c43701c9 0x14c37f8339066e) (w 0x464b58148801b 0x13e200dc00f01d1 0x21b438983330012 0x1bfc029832f0013)) (q (w 0x248c361401f800e 0x1c1a8800d0dde 0x1c36386a5003e 0x14c37f8008803f) (w 0x1b1c352800d000e 0xe400f832b000e 0x2fa002c335000a 0x3ec07982cd07f6)))) (q (q (q (w 0x26003804d01da 0x10ba006c0051269 0x21fc27c82890c86 0x2d0443887d31076) (w 0x1b1c19381b915f6 0x2fa40068597097e 0x21ba00fc005000e 0x14443883f00ea)) (q (w 0x7c0c587ba8073 0x15740048039064e 0x102004c005062a 0xac0c1806b0c6a) (w 0x69c026800f00a6 0x7e00484490986 0x2941ba80490955 0x7c4e2800701e6))) (q (q (w 0x4fc00685f5062a 0x1c0028be90012 0x3c11c886e803f 0x20ea01dc0050986) (w 0xc9c57d8b4100f2 0x1c36384c30076 0x20fc16c886e8077 0x1060028007110e)) (q (w 0xe9402086b515f5 0x17d400f803b138a 0x2409f81d9001a 0x26002800717d2) (w 0x19a00fc2cd00b5 0x27201dc04d059a 0x17cc18a803b102e 0x1c0048c990136))))) (q (q (q (q (w 0x25c0214009800a 0x2240cc86690872 0x3cc0c182cd01da 0x134007805301f6) (w 0x141334041800e 0x234023804e8093 0x62025c053001e 0x3ac01480c90066)) (q (w 0x15400786c10892 0x12419383290096 0x14004855d0082 0x12ac45789128053) (w 0xdb42c18151138a 0x11c1ba808700d6 0x3cc0158183059a 0x17d401b800f00a6))) (q (q (w 0x1c026813f001a 0x2fa40148009000a 0x6c0084033800a 0x5c01640118d82) (w 0x3c029832b026e 0x444e284ab06ea 0xdc437883f00ae 0x1c09f800d0bea)) (q (w 0x2be40b24011800a 0xadc654802704be 0x15041f7842915e6 0xe9427584ab1106) (w 0x20ec02b8023138a 0xaec5eb88710fa6 0x17d40198011064e 0xa409f81d9001a)))) (q (q (q (w 0x245f486ab0d8e 0x7a008c005000e 0x1419580490002 0xa3413781be8003) (w 0x14c0c182cd02ee 0x5dc11684ec802f 0x283c59180350382 0x1c3ed832b01e2)) (q (w 0x6fc0bb401b800a 0x354092845b0682 0x135c04680690992 0x14c36080510036) (w 0x2742fb83190012 0xcac07884b9002e 0x1a9c04d8be90002 0x1c00280111932))) (q (q (w 0x139405a85228013 0x23403483cd00de 0x6a00fc0530862 0x135c50783a50162) (w 0x1144b78375003e 0x2742fb8009090a 0x418e832b002e 0x1a9c25c809b01e2)) (q (w 0x1c5f480111932 0x6a427d4001800a 0xc221801502be 0x21c06686970d36) (w 0x3b4070804700d6 0x4026818301e6 0x1414f800f00a6 0x21bc02d80168007)))))) (q (q (q (q (q (w 0xc64c8253059a 0x1414f8005100a 0xc002872c8007 0x21c00a80cc8007) (w 0x3cc07680e1008e 0x3c000804d0306 0xc6c23c400980a6 0x23401e80c1024e)) (q (w 0x460028053001e 0xd240fe807b01b9 0x20ec43682490882 0x4400680f9000e) (w 0xc00083270012 0x1da004c003184a 0x2409b854505a6 0xc19480030002))) (q (q (w 0x5d2000c0030d4e 0x20fa001c08712e2 0x31da004c0050082 0x142ae80090082) (w 0x400283c88013 0x24437883f0656 0x15d4139400d800a 0x11dc1b680cd0bfe)) (q (w 0x131c0678b650c62 0x14c007854f0892 0x1c0008013006e 0x296c22181048023) (w 0x3cc0c180890332 0x4009800f108a 0x107c38e849a802b 0xdd403583bd0b06)))) (q (q (q (w 0x13416680f30306 0x1c1d285f500a6 0x3c638801518ee 0xca400680090022) (w 0x2d941b64009801a 0x21140c980470056 0x129425d809f11a2 0xdc0298499001e)) (q (w 0xc00380010026 0xe004849900a6 0xdb2004c0050e01 0x33c08086270042) (w 0x1124263831308ee 0xdc007887d175e 0x1c00280010026 0xc0048253064e))) (q (q (w 0x1ec3738a9a801b 0x11041a485270886 0x41298c57020a 0xc004800d064e) (w 0xe00180090652 0x64c0c181990199 0x400184d1001e 0x134400782388013)) (q (w 0x21bc00280010006 0xd2c039400d800a 0xc268800f126e 0x13400440118002) (w 0x4001800f0a8e 0x42004c00d18ee 0x1602008c0050626 0x9cc4b3865d0cbe))))) (q (q (q (q (w 0x1344007810d02da 0x4400085550006 0x11cc4d487cd019a 0x134449b80df0f32) (w 0x24129800f0a8e 0xaec0008003027e 0x1dfa001c003001a 0x2c0a281430206)) (q (w 0x21bc00e80250076 0x134029805d063a 0x140018001059a 0xc42ec82648013) (w 0x4003818300c2 0x10c03681868017 0x41ee83e90736 0xaaa006c003000e))) (q (q (w 0xe641cd828f07be 0xba007c003000e 0x117c006800f007e 0xdb40a780fb0cd6) (w 0xb3407980090016 0xc029804d0306 0xc002833e8013 0xcac0e980628017)) (q (w 0x14005831d10de 0x312006c0030002 0x74c03f86830252 0xc9c03287d1001f) (w 0x4004800b001a 0xf843ef400d800a 0x36002800d030a 0x9c40fd824f0519)))) (q (q (q (w 0x59c02980390652 0x1e004800d000e 0xc3c0a6867b06d9 0x402682cd01e6) (w 0x14195824c8013 0xc74437800d8002 0x1400380090016 0x4e1f080118006)) (q (w 0x6141938065001d 0x2c00980050002 0x1e00880070012 0x1b5c14980810031) (w 0x19413886270db2 0x14c0028167064e 0xd82003c011000e 0x740298183059a))) (q (q (w 0x4437831d0656 0x32004c003000a 0xc7443780090016 0x5fa004c003000a) (w 0x57415481d3018a 0x14000832700ca 0xc003800900ba 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h28 h30 h56 h58 h60 h62 h64 h74 h89 h90 h93 h95 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475349 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3942 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,Z868,(R u101 Z1936 101),(R u60 Z2667 60)⟩,⟨⟨Z293,(R Z4028 u90 90),Z293,Z293⟩,Z1109,Z2183,(R u57 Z2926 57)⟩,⟨Z496,(R u95 Z1374 95),(R u62 Z2332 62),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z702 u94 94),Z1729,Z2487,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z911 u90 90),Z2022,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z331 71),Z4069,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1161 71),Z2227,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨Z532,(R u93 Z1493 93),Z2366,Z3382⟩,⟨(R u71 Z749 71),Z1763,Z2547,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3985,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z950,(R u57 Z2074 57),Z2806⟩,⟨⟨(R u71 Z368 71),Z4090,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1212 120),(R u60 Z2243 60),(R u121 Z3041 121)⟩,⟨Z581,(R u95 (R u93 Z1590 93) 95),Z2401,Z3469⟩,⟨Z782,(R Z1842 u164 164),Z2591,Z3868⟩⟩,⟨⟨⟨Z181,(R Z4008 u22 22),Z181,Z181⟩,Z1017,Z2128,(R u120 Z2896 120)⟩,⟨⟨Z444,Z4121,Z444,Z444⟩,(R u57 Z1244 57),Z2276,(R u62 (R u30 Z3178 30) 62)⟩,⟨(R u93 Z635 93),(R Z1658 u94 94),Z2439,Z3551⟩,⟨Z804,(R u101 Z1895 101),Z2641,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,Z880,(R u101 Z1940 101),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z303 7),Z4036,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1121,(R Z2194 u171 171),(R u121 Z2930 121)⟩,⟨Z509,(R Z1391 u89 89),Z2340,Z3320⟩,⟨(R u7 Z714 7),Z1749,(R u57 Z2497 57),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3969,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,(R Z2035 u56 56),Z2753⟩,⟨⟨(R u7 Z339 7),Z4073,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u95 (R u71 Z1169 71) 95),(R u60 Z2231 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z541,(R u62 (R u30 Z1516 30) 62),(R Z2376 u126 126),Z3388⟩,⟨Z768,Z1788,Z2557,Z3769⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,Z958,(R u121 Z2093 121),(R Z2829 u56 56)⟩,⟨⟨Z387,Z4102,Z387,Z387⟩,Z1219,Z2254,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R Z593 u74 74),(R u95 (R u93 Z1595 93) 95),Z2411,Z3475⟩,⟨Z790,Z1854,Z2606,Z3898⟩⟩,⟨⟨⟨Z185,(R Z4012 u22 22),Z185,Z185⟩,Z1021,(R (R Z2141 u58 58) u170 170),(R u120 Z2907 120)⟩,⟨⟨Z452,Z4131,Z452,Z452⟩,(R u30 Z1293 30),(R u101 Z2304 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),(R (R Z2460 u64 64) u176 176),Z3603⟩,⟨(R u1 Z819 1),(R u101 Z1901 101),Z2645,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z889 u22 22),(R u37 (R u7 Z1971 7) 37),(R u120 Z2686 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4041,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1126 u94 94),Z2219,(R u121 Z2935 121)⟩,⟨Z519,Z1437,Z2344,Z3324⟩,⟨(R (R Z728 u31 31) u143 143),Z1754,(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3973,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u120 Z2054 120),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z343 7),Z4080,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u95 (R u71 Z1175 71) 95),(R u60 Z2235 60),(R u57 Z3013 57)⟩,⟨Z547,(R u95 (R u93 Z1581 93) 95),(R Z2381 u126 126),Z3415⟩,⟨Z773,Z1814,(R (R Z2565 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨Z158,(R (R Z3999 u22 22) u90 90),Z158,Z158⟩,Z969,(R u121 Z2106 121),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z398 1),Z4106,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1223 120),Z2262,(R u121 Z3142 121)⟩,⟨Z597,Z1606,Z2418,Z3495⟩,⟨Z796,Z1869,(R Z2616 u179 179),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z189,(R Z4020 u90 90),Z189,Z189⟩,(R u93 Z1054 93),Z2164,(R u120 Z2911 120)⟩,⟨⟨Z456,Z4135,Z456,Z456⟩,Z1341,(R u101 Z2313 101),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨(R u30 Z671 30),(R u101 (R u65 Z1703 65) 101),Z2469,Z3633⟩,⟨(R Z833 u145 145),(R u37 Z1907 37),Z2650,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,Z902,(R u101 (R u71 Z1997 71) 101),Z2700⟩,⟨⟨(R u71 Z322 71),Z4065,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),Z2223,(R u121 Z2940 121)⟩,⟨Z525,(R (R Z1446 u90 90) u124 124),Z2351,Z3352⟩,⟨(R u71 Z742 71),Z1759,(R u121 Z2529 121),Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3980 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z944,Z2059,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z364 71),Z4085,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1205 u22 22) u56 56),(R u60 Z2239 60),(R u121 Z3037 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u95 Z1585 95),Z2388,Z3425⟩,⟨Z777,Z1822,Z2586,Z3824⟩⟩,⟨⟨⟨Z163,(R Z4004 u22 22),Z163,Z163⟩,(R (R Z992 u28 28) u148 148),Z2121,Z2845⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1227 120),(R Z2272 u124 124),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z626,(R u95 Z1639 95),Z2433,Z3505⟩,⟨Z800,(R u101 Z1889 101),Z2633,Z3906⟩⟩,⟨⟨⟨Z285,(R Z4024 u90 90),Z285,Z285⟩,(R Z1072 u69 69),(R Z2168 u74 74),(R u57 Z2922 57)⟩,⟨⟨Z461,Z4148,Z461,Z461⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R u101 Z2322 101),(R u120 Z3298 120)⟩,⟨Z693,Z1724,Z2483,Z3642⟩,⟨(R u65 Z853 65),(R u37 Z1913 37),Z2657,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3943,(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,(R u101 Z1937 101),(R u120 Z2674 120)⟩,⟨⟨(R Z295 u69 69),(R Z4029 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1112,Z2188,(R u57 Z2927 57)⟩,⟨Z497,(R u95 Z1384 95),Z2333,Z3317⟩,⟨(R (R Z703 u74 74) u94 94),Z1732,Z2488,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z914 u90 90),Z2026,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z332 71),Z4070,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2228,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z535,(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2368,Z3384⟩,⟨(R u95 (R u71 Z751 71) 95),Z1765,Z2548,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,(R u57 Z2076 57),Z2817⟩,⟨⟨(R u71 Z369 71),Z4092,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1213,Z2250,(R Z3050 u124 124)⟩,⟨Z589,(R u95 (R u93 Z1591 93) 95),Z2404,Z3471⟩,⟨Z785,(R Z1843 u164 164),Z2592,Z3895⟩⟩,⟨⟨⟨Z182,(R Z4009 u22 22),Z182,Z182⟩,Z1018,Z2135,(R u120 Z2899 120)⟩,⟨⟨Z447,Z4122,Z447,Z447⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u93 Z637 93),Z1659,Z2444,Z3599⟩,⟨Z809,(R u101 Z1896 101),Z2642,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z884,Z1957,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z305 7),Z4037,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1123 u94 94),(R Z2195 u171 171),(R u121 Z2931 121)⟩,⟨Z512,Z1425,(R u62 Z2341 62),Z3321⟩,⟨(R u7 Z716 7),Z1750,(R u57 Z2499 57),Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3970,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,(R u120 Z2051 120),(R u62 Z2758 62)⟩,⟨⟨(R u7 Z340 7),Z4074,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),Z2232,(R u57 Z3010 57)⟩,⟨Z544,(R u62 (R u30 Z1519 30) 62),(R Z2378 u126 126),Z3390⟩,⟨Z769,Z1791,Z2560,Z3774⟩⟩,⟨⟨⟨Z155,Z3991,Z155,Z155⟩,Z961,(R u121 Z2096 121),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z389 1),Z4103,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1220,Z2256,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z594 u74 74),(R u95 Z1597 95),Z2412,Z3488⟩,⟨Z791,Z1865,Z2607,Z3899⟩⟩,⟨⟨⟨Z186,(R Z4016 u22 22),Z186,Z186⟩,Z1022,(R (R Z2142 u58 58) u170 170),(R u120 Z2908 120)⟩,⟨⟨Z453,Z4132,Z453,Z453⟩,(R u30 Z1294 30),(R u101 Z2307 101),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),(R (R Z2461 u64 64) u176 176),Z3604⟩,⟨(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),Z2646,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,(R u37 (R u7 Z1973 7) 37),Z2689⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1127 u94 94),Z2220,(R u121 Z2936 121)⟩,⟨Z520,(R (R Z1442 u90 90) u124 124),(R u62 Z2345 62),Z3325⟩,⟨(R u71 Z733 71),Z1755,(R u121 Z2519 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,Z2055,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z344 7),Z4082,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,Z2236,(R u57 Z3014 57)⟩,⟨Z548,(R u95 (R u93 Z1582 93) 95),Z2382,Z3417⟩,⟨Z774,Z1817,(R (R Z2566 u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨Z159,(R Z4000 u22 22),Z159,Z159⟩,Z970,(R u121 Z2109 121),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z401 1),Z4107,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1224 120),Z2264,(R u121 Z3143 121)⟩,⟨(R Z598 u74 74),(R u30 Z1620 30),Z2420,Z3496⟩,⟨Z797,Z1870,(R Z2618 u179 179),(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z190,(R Z4021 u90 90),Z190,Z190⟩,Z1056,(R Z2165 u74 74),(R u57 Z2919 57)⟩,⟨⟨Z458,Z4140,Z458,Z458⟩,Z1355,(R u101 Z2316 101),(R u95 Z3246 95)⟩,⟨(R Z674 u142 142),(R u101 (R u65 Z1704 65) 101),Z2472,Z3635⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),Z2651,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3961 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,(R u101 (R u71 Z1999 71) 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z327 71),Z4066,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),Z2224,(R u121 Z2942 121)⟩,⟨Z526,(R u95 (R u93 Z1487 93) 95),Z2356,Z3353⟩,⟨(R u95 (R u71 Z745 71) 95),Z1760,(R u121 Z2532 121),Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3981 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z945,Z2064,(R u120 Z2795 120)⟩,⟨⟨(R u71 Z365 71),Z4086,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1206 u22 22) u56 56),(R u60 Z2240 60),(R u121 Z3038 121)⟩,⟨(R (R Z572 u28 28) u140 140),(R u95 Z1586 95),Z2389,Z3427⟩,⟨Z778,Z1831,Z2588,Z3825⟩⟩,⟨⟨⟨Z164,(R Z4005 u22 22),Z164,Z164⟩,(R (R Z994 u28 28) u148 148),Z2122,Z2858⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4115,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u120 Z1228 120),(R Z2273 u124 124),(R u62 Z3166 62)⟩,⟨(R u93 Z628 93),(R u95 Z1641 95),Z2434,Z3545⟩,⟨Z801,(R u101 Z1890 101),Z2637,Z3909⟩⟩,⟨⟨⟨Z287,(R Z4025 u90 90),Z287,Z287⟩,Z1103,(R Z2169 u74 74),(R u57 Z2923 57)⟩,⟨⟨Z462,Z4153,Z462,Z462⟩,(R (R Z1365 u28 28) u155 155),Z2325,(R u120 Z3299 120)⟩,⟨(R (R Z699 u74 74) u94 94),Z1726,Z2484,Z3644⟩,⟨(R Z859 u89 89),(R u101 Z1932 101),(R u60 Z2661 60),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3945,(R u1 Z15 1),(R u1 Z15 1)⟩,Z878,(R u101 Z1938 101),Z2676⟩,⟨⟨(R Z296 u69 69),(R Z4033 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1114,(R Z2191 u171 171),(R u57 Z2928 57)⟩,⟨Z499,(R u95 Z1386 95),(R u62 Z2335 62),Z3318⟩,⟨(R (R Z704 u74 74) u94 94),Z1734,(R u57 Z2490 57),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,Z2029,(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4071,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),(R u60 Z2229 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z538,(R u30 Z1512 30),Z2370,Z3385⟩,⟨Z758,Z1773,Z2553,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3987,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z954,(R u57 Z2080 57),Z2821⟩,⟨⟨(R u71 Z370 71),Z4093,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1215 120),Z2251,Z3105⟩,⟨Z591,(R u95 (R u93 Z1592 93) 95),Z2408,Z3472⟩,⟨Z787,(R Z1844 u164 164),Z2593,Z3896⟩⟩,⟨⟨⟨Z183,(R Z4010 u22 22),Z183,Z183⟩,Z1019,(R (R Z2138 u58 58) u170 170),(R u120 Z2902 120)⟩,⟨⟨Z450,Z4123,Z450,Z450⟩,(R u57 Z1250 57),(R u37 Z2281 37),Z3211⟩,⟨Z638,(R u37 (R u1 Z1666 1) 37),(R (R Z2456 u64 64) u176 176),Z3601⟩,⟨Z811,(R u101 Z1898 101),Z2643,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3950,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z885 u22 22),Z1958,Z2683⟩,⟨⟨(R u7 Z312 7),Z4038,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1124 u94 94),Z2217,(R u121 Z2932 121)⟩,⟨Z514,Z1426,Z2342,Z3322⟩,⟨(R u7 Z720 7),Z1752,(R u57 Z2503 57),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3971,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,Z2052,(R u62 Z2770 62)⟩,⟨⟨(R u7 Z341 7),Z4078,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u95 (R u71 Z1172 71) 95),(R u60 Z2233 60),(R u57 Z3011 57)⟩,⟨Z545,(R u30 (R (R Z1521 u22 22) u29 29) 30),(R Z2379 u126 126),Z3412⟩,⟨Z771,Z1799,(R (R Z2562 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨Z156,Z3992,Z156,Z156⟩,Z964,(R u121 Z2100 121),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z395 1),Z4104,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1221 120),Z2258,(R u57 Z3116 57)⟩,⟨(R Z595 u74 74),(R u95 Z1598 95),Z2414,Z3491⟩,⟨Z794,Z1867,Z2613,Z3900⟩⟩,⟨⟨⟨Z187,(R Z4017 u90 90),Z187,Z187⟩,Z1050,(R (R Z2143 u58 58) u170 170),(R u120 Z2909 120)⟩,⟨⟨Z454,Z4133,Z454,Z454⟩,(R u30 Z1305 30),(R u101 Z2310 101),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u30 Z664 30),(R u101 (R u65 Z1692 65) 101),Z2463,Z3613⟩,⟨(R u1 Z827 1),Z1905,Z2647,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,(R u37 (R u7 Z1974 7) 37),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z320 71),Z4045,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1128 u94 94),Z2221,(R u121 Z2937 121)⟩,⟨Z522,(R (R Z1443 u90 90) u124 124),(R u62 Z2346 62),Z3327⟩,⟨(R u71 Z736 71),Z1757,(R u121 Z2523 121),Z3696⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3975,(R Z87 u74 74),(R Z87 u74 74)⟩,Z940,(R u120 Z2056 120),Z2786⟩,⟨⟨(R u71 Z361 71),Z4083,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1187,(R u60 Z2237 60),(R u57 Z3015 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R u95 (R u93 Z1583 93) 95),Z2383,Z3420⟩,⟨Z775,Z1818,(R (R Z2567 u58 58) u178 178),Z3822⟩⟩,⟨⟨⟨Z160,(R Z4002 u22 22),Z160,Z160⟩,Z973,Z2112,(R u120 Z2841 120)⟩,⟨⟨(R u1 Z402 1),Z4108,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1225,Z2267,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z599,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2421,Z3500⟩,⟨Z798,(R u37 Z1875 37),Z2626,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4022 u90 90),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u93 Z1058 93),(R Z2166 u74 74),(R u57 Z2920 57)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R (R (R Z1362 u28 28) u31 31) u155 155),(R u101 Z2317 101),(R u95 Z3257 95)⟩,⟨Z680,Z1712,Z2475,Z3637⟩,⟨(R u65 Z843 65),(R u37 Z1910 37),(R u60 Z2655 60),Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3962 u90 90),Z35,Z35⟩,Z906,(R u101 (R u71 Z2000 71) 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z328 71),Z4067,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),Z2225,(R u121 (R Z2945 u89 89) 121)⟩,⟨Z529,(R u95 (R u93 Z1488 93) 95),Z2359,Z3359⟩,⟨(R u71 Z746 71),Z1761,Z2541,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z947,(R u57 Z2067 57),Z2798⟩,⟨⟨(R u71 Z366 71),Z4087,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1209,Z2241,(R u121 Z3039 121)⟩,⟨Z579,(R u95 Z1588 95),Z2392,Z3430⟩,⟨Z779,(R Z1839 u164 164),Z2589,Z3854⟩⟩,⟨⟨⟨Z178,(R Z4006 u22 22),Z178,Z178⟩,(R (R Z995 u28 28) u148 148),Z2124,(R u120 Z2890 120)⟩,⟨⟨Z441,Z4117,Z441,Z441⟩,Z1229,(R Z2274 u124 124),(R u62 (R u30 Z3167 30) 62)⟩,⟨(R u93 Z631 93),(R u95 Z1642 95),Z2435,Z3546⟩,⟨Z802,(R u101 Z1891 101),Z2638,Z3910⟩⟩,⟨⟨⟨Z289,(R Z4026 u90 90),Z289,Z289⟩,Z1105,Z2170,(R u57 Z2924 57)⟩,⟨⟨Z465,Z4157,Z465,Z465⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2329,Z3300⟩,⟨(R Z700 u74 74),Z1727,Z2485,Z3645⟩,⟨Z864,(R u101 Z1933 101),(R u60 Z2662 60),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z879,(R u101 Z1939 101),Z2677⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1118,(R Z2193 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z503,Z1387,Z2336,Z3319⟩,⟨(R u7 Z710 7),Z1735,(R u57 Z2493 57),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3968,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,(R Z2034 u56 56),Z2748⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,(R u71 Z1167 71),Z2230,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z540,(R u62 (R u30 Z1513 30) 62),Z2373,Z3386⟩,⟨Z765,Z1787,Z2554,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z956,Z2086,Z2824⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,(R u120 Z1217 120),Z2253,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z592,(R u95 (R u93 Z1594 93) 95),Z2409,Z3473⟩,⟨Z788,Z1851,Z2594,Z3897⟩⟩,⟨⟨⟨Z184,(R Z4011 u22 22),Z184,Z184⟩,Z1020,(R (R Z2140 u58 58) u170 170),(R u120 Z2906 120)⟩,⟨⟨Z451,Z4130,Z451,Z451⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3225⟩,⟨(R u93 Z644 93),(R u37 (R u1 Z1672 1) 37),(R (R Z2458 u64 64) u176 176),Z3602⟩,⟨(R u1 Z814 1),(R u101 Z1899 101),Z2644,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3951,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z887 u22 22),(R u37 (R u7 Z1962 7) 37),(R u120 Z2685 120)⟩,⟨⟨(R u7 Z314 7),Z4040,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1125,Z2218,(R u121 Z2933 121)⟩,⟨Z515,Z1428,(R u62 Z2343 62),Z3323⟩,⟨(R u7 Z723 7),Z1753,Z2511,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3972,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u120 Z2053 120),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u7 Z342 7),Z4079,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),Z2234,(R u57 Z3012 57)⟩,⟨Z546,(R u95 (R u93 Z1580 93) 95),(R Z2380 u126 126),Z3413⟩,⟨Z772,Z1813,(R (R Z2563 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨Z157,Z3994,Z157,Z157⟩,Z968,(R u121 Z2102 121),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z396 1),Z4105,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1222,Z2260,(R u57 Z3117 57)⟩,⟨(R Z596 u74 74),(R u95 Z1604 95),Z2415,Z3493⟩,⟨Z795,Z1868,(R Z2615 u179 179),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z188,(R Z4019 u90 90),Z188,Z188⟩,(R u93 Z1051 93),Z2145,(R u120 Z2910 120)⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R u30 Z668 30),(R u101 (R u65 Z1698 65) 101),Z2466,Z3632⟩,⟨(R u1 Z828 1),(R u37 Z1906 37),(R u60 Z2649 60),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,Z897,(R u101 (R u71 Z1988 71) 101),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z321 71),Z4049,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,Z2222,(R u121 Z2939 121)⟩,⟨Z523,(R (R Z1444 u90 90) u124 124),(R u62 Z2348 62),Z3328⟩,⟨(R u95 (R u71 Z739 71) 95),Z1758,(R u121 Z2525 121),Z3701⟩⟩,⟨⟨⟨Z88,Z3979,Z88,Z88⟩,Z943,(R u120 Z2057 120),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z362 71),Z4084,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,Z2238,(R u121 Z3036 121)⟩,⟨(R (R Z570 u28 28) u140 140),(R u95 Z1584 95),Z2385,Z3424⟩,⟨Z776,Z1819,Z2584,Z3823⟩⟩,⟨⟨⟨Z161,(R Z4003 u22 22),Z161,Z161⟩,Z976,Z2117,Z2843⟩,⟨⟨(R Z410 u137 137),Z4109,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u120 Z1226 120),(R Z2270 u124 124),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R Z625 u5 5) u29 29),(R u95 Z1637 95),Z2432,Z3501⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),Z2632,Z3905⟩⟩,⟨⟨⟨Z284,(R Z4023 u90 90),Z284,Z284⟩,(R u93 Z1067 93),(R Z2167 u74 74),(R u57 Z2921 57)⟩,⟨⟨Z460,Z4146,Z460,Z460⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),(R u101 Z2320 101),Z3258⟩,⟨Z687,Z1723,Z2482,Z3641⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),(R u60 Z2656 60),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,Z909,Z2011,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z330 71),Z4068,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),(R u60 Z2226 60),(R u121 Z2980 121)⟩,⟨Z531,(R u95 (R u93 Z1489 93) 95),Z2362,Z3373⟩,⟨(R u95 (R u71 Z748 71) 95),Z1762,Z2545,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z948,(R u57 Z2070 57),(R Z2804 u126 126)⟩,⟨⟨(R u71 Z367 71),Z4088,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,(R u60 Z2242 60),(R u121 Z3040 121)⟩,⟨Z580,(R u95 Z1589 95),Z2394,Z3443⟩,⟨Z780,(R Z1840 u164 164),Z2590,Z3866⟩⟩,⟨⟨⟨Z179,(R Z4007 u22 22),Z179,Z179⟩,(R (R Z996 u28 28) u148 148),Z2126,(R u120 Z2891 120)⟩,⟨⟨Z443,Z4119,Z443,Z443⟩,(R u57 Z1239 57),(R Z2275 u124 124),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z632,Z1651,Z2436,Z3550⟩,⟨Z803,(R u101 Z1892 101),Z2639,Z3912⟩⟩,⟨⟨⟨Z290,(R Z4027 u90 90),Z290,Z290⟩,Z1106,Z2177,(R u57 Z2925 57)⟩,⟨⟨Z493,Z4161,Z493,Z493⟩,(R (R Z1367 u31 31) u155 155),Z2330,(R u120 Z3310 120)⟩,⟨(R (R Z701 u74 74) u94 94),Z1728,Z2486,Z3647⟩,⟨Z866,(R u101 Z1934 101),Z2663,(R Z3941 u22 22)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
