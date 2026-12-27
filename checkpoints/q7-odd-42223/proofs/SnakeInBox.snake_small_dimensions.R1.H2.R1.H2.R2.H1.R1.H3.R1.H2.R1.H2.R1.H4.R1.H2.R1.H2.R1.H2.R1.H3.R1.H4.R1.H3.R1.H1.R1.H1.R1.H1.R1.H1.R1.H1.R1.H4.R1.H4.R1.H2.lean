import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2402385 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783085) (lf 14967087323) (lf 69826371108926)) (node (lf 14295670941) (lf 35738356211743) (lf 140202699612375) (lf 3178821)) (node (lf 6375596055) (lf 127008023060679) (lf 9076870068535266394278) (lf 126454038577176)) (node (lf 15369412773) (lf 12396576851988690042896) (lf 17248919761) (lf 1695811))) (node (node (lf 9740205138888510980100) (lf 3691405331) (lf 68725987057749) (lf 17249050849)) (node (lf 118208171548823) (lf 140200686117023) (lf 9445746397716005191888) (lf 3227987)) (node (lf 53328528793625) (lf 119310502125705) (lf 15638241481) (lf 138548935098396)) (node (lf 11879637157) (lf 6107586579) (lf 67076786634802) (lf 14228774996))) (node (node (lf 647215) (lf 855785096552431766) (lf 139103053766813) (lf 3211529)) (node (lf 119307280507017) (lf 1153027620231119024) (lf 1876069) (lf 3244399)) (node (lf 123705863954589) (lf 128657491869900) (lf 15906726117) (lf 100067638165556)) (node (lf 11745468587) (lf 47834326425623) (lf 8523849851) (lf 138552693194836))) (node (node (lf 10805715085) (lf 12819194011) (lf 53332690034775) (lf 3260709)) (node (lf 10805813403) (lf 55531042021381) (lf 1062977070777794724) (lf 15033171975)) (node (lf 8265006124671624773776) (lf 14832738445) (lf 1957999) (lf 13893025846)) (node (lf 1433647) (lf 119311441764505) (lf 8389501021) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 12953460909) (lf 14967070931) (lf 9445881521099734106334)) (node (lf 14228553884) (lf 69823216672815) (lf 9371954918371161129118) (lf 3211591)) (node (lf 12819112095) (lf 1646665) (lf 1908841) (lf 98966515908636)) (node (lf 125906229502117) (lf 14027432081) (lf 1153052362330144976) (lf 15301640259))) (node (node (lf 109961364504713) (lf 12416622757) (lf 68725987057693) (lf 1157564759124213952)) (node (lf 117658348617879) (lf 17114325167) (lf 9445746397715736690848) (lf 3244381)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 7449960547) (lf 12886310976)) (node (lf 11879637129) (lf 14698602707) (lf 2056419) (lf 15034081376))) (node (node (lf 1695889) (lf 1107989974220062870) (lf 139103322218701) (lf 3244303)) (node (lf 7969822190145161576584) (lf 1153027619828400288) (lf 59930162274341) (lf 3252619)) (node (lf 88521223381137) (lf 7315529805) (lf 139104127639725) (lf 12080242740)) (node (lf 1433771) (lf 47834259308566) (lf 8523833435) (lf 126458199326806))) (node (node (lf 14026940553) (lf 16778772634) (lf 53332690001951) (lf 3309863)) (node (lf 121506572230797) (lf 117111747322053) (lf 61029808365607) (lf 11543969816)) (node (lf 1859751) (lf 663631) (lf 13503516619794991923246) (lf 138550679928886)) (node (lf 7449468967) (lf 123709622493385) (lf 140754468946156) (lf 7449468967)))) (node (node (node (lf 188423) (lf 12953460909) (lf 9224371956933029675162) (lf 9445881518900173848766)) (node (lf 47830836387863) (lf 12953575607) (lf 53332622934096) (lf 3195211)) (node (lf 14966579355) (lf 57729259986953) (lf 7047258185) (lf 109961632350236)) (node (lf 1324114368627269638) (lf 15101206673) (lf 1153052362061512880) (lf 116561655005256))) (node (node (lf 112160656195725) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 1677901832) (lf 9371810785588483047582) (lf 7181475939) (lf 3244383)) (node (lf 53328528744465) (lf 876621) (lf 15906726059) (lf 1695916)) (node (lf 12416491657) (lf 50583239802948) (lf 17114783975) (lf 16912449615))) (node (node (lf 113261375897744) (lf 12953526455) (lf 121510330736797) (lf 3211543)) (node (lf 14698127515) (lf 811075) (lf 486444291670442020) (lf 10469212167)) (node (lf 123705863938193) (lf 14027432133) (lf 16980484301) (lf 123157382692916)) (node (lf 95119232770189) (lf 9076798002144061571270) (lf 2072827) (lf 126458870415456))) (node (node (lf 7674638256168252833928) (lf 8389140533) (lf 105784551419033653416149022) (lf 3195197)) (node (lf 1302559) (lf 116561924391109) (lf 468430992672604198) (lf 10201096216)) (node (lf 55528894275589) (lf 1712335) (lf 17114718439) (lf 13893107776)) (node (lf 16040452267) (lf 1008925627905638600) (lf 2089087) (lf 16040452267)))) (node (node (node (lf 13745036271621) (lf 1450129) (lf 53332555816989) (lf 141304359002305)) (node (lf 47832447049751) (lf 106115691372719) (lf 123710025212113) (lf 3342667)) (node (lf 8191210140627843104918) (lf 468418346611163144) (lf 1908967) (lf 117658213859356)) (node (lf 12282355879) (lf 6107603027) (lf 1007667) (lf 126457259802696))) (node (node (lf 385041) (lf 30239925518358) (lf 139103322218715) (lf 3293443)) (node (lf 10268893321) (lf 141300197744825) (lf 1876195) (lf 3342691)) (node (lf 87046200935750735069642768) (lf 1695949) (lf 68726792478821) (lf 15302230116)) (node (lf 1044936279761125512) (lf 14832836821) (lf 16577781943) (lf 117661971955796))) (node (node (lf 5435957257) (lf 106115288703129) (lf 9298167940976811344028) (lf 3326235)) (node (lf 2214830107) (lf 55531042054213) (lf 1062977070778040516) (lf 12885426183)) (node (lf 123708011454617) (lf 14832738501) (lf 139104127590573) (lf 139650057355316)) (node (lf 1062946280693907620) (lf 9076798002144061472918) (lf 2056427) (lf 138553766936676))) (node (node (lf 369322658980085779) (lf 173731159212060) (lf 123710025195679) (lf 3326269)) (node (lf 6375612447) (lf 56630687899719) (lf 131407143526567) (lf 116558433779736)) (node (lf 1482917) (lf 1712209) (lf 16040960233) (lf 125357211287616)) (node (lf 8781505959783715651750) (lf 1008925627771322520) (lf 69826438225983) (lf 8781505959783715651750))))) (node (node (node (node (lf 155653) (lf 12953460911) (lf 14832853203) (lf 572024230268092478)) (node (lf 12080873624) (lf 69823350956087) (lf 122610245099679) (lf 3227973)) (node (lf 3468267126628559306774) (lf 117661570236615) (lf 8781695141208057757862) (lf 138548666662936)) (node (lf 12148121765) (lf 123709085556937) (lf 17248919729) (lf 14227767363))) (node (node (lf 10268844169) (lf 1482805) (lf 53332555767837) (lf 17249050817)) (node (lf 118209782161559) (lf 12819292335) (lf 8302034753247350751392) (lf 3277139)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 1908937) (lf 139648446742556)) (node (lf 11208532105) (lf 102157552558725185994768402) (lf 2056439) (lf 14362001487))) (node (node (lf 9961593105864873607174) (lf 1107989974287311014) (lf 123709890928845) (lf 3326217)) (node (lf 10805780617) (lf 1153027620231119008) (lf 57731139264549) (lf 3285391)) (node (lf 106113677910169) (lf 1679437) (lf 16980484331) (lf 105565196386356)) (node (lf 1417387) (lf 52232641372183) (lf 8389615723) (lf 139652204838996))) (node (node (lf 14026940557) (lf 16845889707) (lf 69825498701915) (lf 3309861)) (node (lf 88521223397517) (lf 97926090784102505085681668) (lf 1892455) (lf 15301640199)) (node (lf 1368229) (lf 15906480269) (lf 69826438324327) (lf 116560447045686)) (node (lf 3288719399) (lf 123709622509769) (lf 68727664902236) (lf 3288719399)))) (node (node (node (lf 4630618117) (lf 11879686289) (lf 16846151899) (lf 9445881521099734106302)) (node (lf 1237015) (lf 69823216672799) (lf 9371950412022486253726) (lf 3227975)) (node (lf 14966595743) (lf 44535120453701) (lf 7047274597) (lf 100066027552796)) (node (lf 1368103) (lf 15101206729) (lf 1153052362330144944) (lf 16912449603))) (node (node (lf 95118293082253) (lf 12349513892) (lf 68725718556749) (lf 3162371)) (node (lf 117659959230615) (lf 17114325151) (lf 9445746396616225063072) (lf 3277149)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 4501501009324950700074) (lf 1409091)) (node (lf 15637880999) (lf 119861130461395) (lf 2056403) (lf 15301640271))) (node (node (lf 1433759) (lf 106115288719541) (lf 123709890863261) (lf 3260687)) (node (lf 1269787) (lf 565315) (lf 486445941139456068) (lf 3187075)) (node (lf 106113677893785) (lf 6241755205) (lf 16980484325) (lf 13893009460)) (node (lf 15772016811) (lf 51682885550102) (lf 17114833147) (lf 138552827412566))) (node (node (lf 11879587985) (lf 137451705548954) (lf 69825498701855) (lf 3326247)) (node (lf 10805813389) (lf 125907840344261) (lf 61029808136231) (lf 98966247473176)) (node (lf 1859755) (lf 647239) (lf 13503584176538449985582) (lf 12885450816)) (node (lf 7449600047) (lf 123709622493337) (lf 140754468946140) (lf 7449600047)))) (node (node (node (lf 319495) (lf 11879686289) (lf 1810525) (lf 9408965512754617893054)) (node (lf 47832447000599) (lf 12953575599) (lf 53332622934048) (lf 3244363)) (node (lf 12819095703) (lf 44535120437257) (lf 15638257893) (lf 10469629980)) (node (lf 1433767) (lf 8265082710607389065360) (lf 1153051262549885104) (lf 117661166649416))) (node (node (lf 112161729937549) (lf 34638307581975) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 17593863946248) (lf 1581121) (lf 13060772241828668530754) (lf 3277151)) (node (lf 53330676293657) (lf 745551) (lf 16040943787) (lf 14228488276)) (node (lf 828759099600830600) (lf 6174711890) (lf 17114783959) (lf 16913129596))) (node (node (lf 1187857) (lf 106115288719513) (lf 139103053717661) (lf 3227927)) (node (lf 14698143899) (lf 1613893) (lf 486445941139210276) (lf 1409031)) (node (lf 123708011454621) (lf 14832771277) (lf 16980484269) (lf 125356405981236)) (node (lf 130303739125901) (lf 8191327264458147414166) (lf 17114816747) (lf 138553498501216))) (node (node (lf 1812127763) (lf 8389140509) (lf 105785658223678075989245982) (lf 3244349)) (node (lf 2214846491) (lf 125358017413317) (lf 495453140528185382) (lf 109961363914776)) (node (lf 160532187619332) (lf 1695943) (lf 16040911023) (lf 116561118134336)) (node (lf 12819226791) (lf 1008925627905638552) (lf 69827243663455) (lf 12819226791)))) (node (node (node (lf 40133315338245) (lf 12953460881) (lf 68725718605909) (lf 17249067233)) (node (lf 84023517438318590189256710) (lf 106115691372703) (lf 123710025212065) (lf 3178833)) (node (lf 1318945) (lf 468418346611146760) (lf 15638257865) (lf 123155772080156)) (node (lf 15503581351) (lf 5704933395) (lf 811091) (lf 138551887888456))) (node (node (lf 647185) (lf 34088551759894) (lf 123709890977949) (lf 3326211)) (node (lf 14563877015) (lf 141300197744817) (lf 15772475619) (lf 3178861)) (node (lf 87046201075363972919820304) (lf 1794253) (lf 68726792429645) (lf 15436447846)) (node (lf 1044936280432230536) (lf 990910679573217476) (lf 16577650871) (lf 123159530176596))) (node (node (lf 5436088337) (lf 12416622745) (lf 9298154428528259072156) (lf 3178785)) (node (lf 6241361947) (lf 55530236715013) (lf 1062977070778040484) (lf 1695751)) (node (lf 123708011454609) (lf 15906480325) (lf 130307497500845) (lf 105565330604086)) (node (lf 1062946280693907596) (lf 9076798001593970114710) (lf 2056411) (lf 138553901154406))) (node (node (lf 12147990681) (lf 173731159113756) (lf 140202833862871) (lf 3277119)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 135805726941383) (lf 117657945423896)) (node (lf 1876133) (lf 53331750395977) (lf 17248936173) (lf 126456722931776)) (node (lf 1450033) (lf 1794139) (lf 69827176546398) (lf 1450033))))) (node (node (node (node (lf 1161964988953313284) (lf 1450159) (lf 16846135515) (lf 141304358953151)) (node (lf 14228357272) (lf 69823350956079) (lf 140202699612319) (lf 3342661)) (node (lf 10805829787) (lf 126457663258823) (lf 9076843046387410583718) (lf 139648178307096)) (node (lf 15369347237) (lf 15101206733) (lf 17248886993) (lf 14362001475))) (node (node (lf 13490069641) (lf 3557187621) (lf 68725987057741) (lf 141304224555201)) (node (lf 118209782210711) (lf 12819292319) (lf 9445746397716005191840) (lf 3342675)) (node (lf 18143888220177) (lf 7969930299079227113608) (lf 1925227) (lf 12081004596)) (node (lf 15637733541) (lf 14430150867) (lf 2023651) (lf 14362992726))) (node (node (lf 1302673) (lf 1107989974287310998) (lf 139103322218709) (lf 3162383)) (node (lf 12416393353) (lf 1153027620231053472) (lf 55531981545509) (lf 3309935)) (node (lf 123705863954585) (lf 5436448837) (lf 15906726061) (lf 12080144436)) (node (lf 15772000427) (lf 51682885648454) (lf 8389615707) (lf 123159664394326))) (node (node (lf 10805715081) (lf 12752076954) (lf 53332690034719) (lf 3326245)) (node (lf 10537361549) (lf 97926681079912863791333380) (lf 61029942616135) (lf 16912449543)) (node (lf 1400997) (lf 8707854109071898083468) (lf 69826438324271) (lf 117659958689846)) (node (lf 7449485359) (lf 123709622509721) (lf 141304224653533) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 1450157) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 30238247673875) (lf 11732417495893667069982) (lf 1843297) (lf 3342663)) (node (lf 10671579287) (lf 40136939708425) (lf 57731273498697) (lf 105563585773596)) (node (lf 56628540203047) (lf 123709085524113) (lf 1071986469257216176) (lf 13422420040))) (node (node (lf 112710479126669) (lf 1499191) (lf 51132995575837) (lf 3187075)) (node (lf 1253401) (lf 140200551833775) (lf 1859683) (lf 3162463)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 16040960235) (lf 13423181896)) (node (lf 11879620745) (lf 1744981) (lf 1859795) (lf 15302516836))) (node (node (lf 1695903) (lf 12416639157) (lf 139103322218653) (lf 3293455)) (node (lf 1270064574955225115) (lf 581699) (lf 486445941139456036) (lf 3219847)) (node (lf 123705863938201) (lf 7315497029) (lf 15906676941) (lf 116560312827956)) (node (lf 1925291) (lf 122610110881991) (lf 16980599019) (lf 139652339056726))) (node (node (lf 14027071633) (lf 16778608794) (lf 69825364451415) (lf 3178801)) (node (lf 14832345229) (lf 125908377215173) (lf 495453140528414790) (lf 100065759117336)) (node (lf 124256223805604) (lf 778319) (lf 16040943847) (lf 109964048269376)) (node (lf 12819243183) (lf 119311307448473) (lf 139105000063196) (lf 12819243183)))) (node (node (node (lf 581639) (lf 12953460881) (lf 53332555817045) (lf 17249067261)) (node (lf 30238650327059) (lf 12953575583) (lf 53332622835744) (lf 3260747)) (node (lf 14966579351) (lf 468418346611163204) (lf 15638257893) (lf 13892812828)) (node (lf 1499303) (lf 1728595) (lf 1007715) (lf 123158724870216))) (node (node (lf 112161730035853) (lf 34088551858214) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 2147688456) (lf 4362592289) (lf 15504023779) (lf 3318163)) (node (lf 53330676293649) (lf 876623) (lf 9224444023324234498218) (lf 14362706006)) (node (lf 1044936280432230564) (lf 5704925252) (lf 17114783927) (lf 17046683727))) (node (node (lf 2214731785) (lf 12416639129) (lf 139103053652125) (lf 3277079)) (node (lf 119857371906203) (lf 46734412161093) (lf 130307497681093) (lf 12080021511)) (node (lf 106113677861009) (lf 15906513101) (lf 15906480301) (lf 126455917625396)) (node (lf 130303739076749) (lf 9076798002144061571222) (lf 17114816731) (lf 139653010145376))) (node (node (lf 3422740499) (lf 8389042205) (lf 123710025195735) (lf 3277117)) (node (lf 2214846487) (lf 125358554316997) (lf 495452590436827174) (lf 10201194520)) (node (lf 160535408844804) (lf 1827023) (lf 17114718383) (lf 117660629778496)) (node (lf 16040452263) (lf 977398781112287384) (lf 69827243663423) (lf 16040452263)))) (node (node (node (lf 40133852209157) (lf 3691421747) (lf 51133398294557) (lf 17249067201)) (node (lf 84023517546408279781031942) (lf 140200686117047) (lf 123709890961569) (lf 3211601)) (node (lf 18144022470681) (lf 114912455614661) (lf 15638241481) (lf 125354795368476)) (node (lf 15503646887) (lf 6107619411) (lf 811059) (lf 139651399532616))) (node (node (lf 385055) (lf 105015642742935) (lf 139103053766869) (lf 3350935)) (node (lf 88520954929289) (lf 141300197744801) (lf 1892579) (lf 3309933)) (node (lf 88521357631641) (lf 1794255) (lf 1639370194860933196) (lf 16912842876)) (node (lf 1044936280432214152) (lf 1761367) (lf 1144050110474928310) (lf 125358553464916))) (node (node (lf 5436219409) (lf 12953526425) (lf 9298167940976408625308) (lf 3277089)) (node (lf 6241394717) (lf 55531042086981) (lf 1044961022799544484) (lf 14227767303)) (node (lf 7084274890716363292816) (lf 13758931085) (lf 139104127393965) (lf 12214362166)) (node (lf 1062944631225090188) (lf 123709622509781) (lf 2072701) (lf 139653412798566))) (node (node (lf 14295474329) (lf 1564735) (lf 123710025162911) (lf 3326271)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 135805726941351) (lf 123155503644696)) (node (lf 12148121765) (lf 53331750395921) (lf 16040960177) (lf 138551351017536)) (node (lf 167129056133136) (lf 6376104027) (lf 69827176546366) (lf 167129056133136))))) (node (node (node (node (lf 2483101701) (lf 12953460911) (lf 14832853147) (lf 140203773386943)) (node (lf 14228553880) (lf 69823350956063) (lf 8265145767599913156766) (lf 3162439)) (node (lf 10805829783) (lf 126458200178887) (lf 9076870068535266164902) (lf 11544002588)) (node (lf 15369412773) (lf 123709085556881) (lf 17248886961) (lf 15033172035))) (node (node (lf 13490135177) (lf 3557179428) (lf 53332555702301) (lf 17248821441)) (node (lf 100066162573463) (lf 17114325175) (lf 9445746397716005126304) (lf 3178845)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 7449976939) (lf 12215222326)) (node (lf 12416589991) (lf 14698586323) (lf 2023635) (lf 15033172047))) (node (node (lf 1433745) (lf 1107986675685179542) (lf 123709890928797) (lf 3211535)) (node (lf 14564139161) (lf 9445602264933327044768) (lf 59930430971941) (lf 3342703)) (node (lf 123708011454623) (lf 6241787981) (lf 139104127639781) (lf 109963242962996)) (node (lf 15772000427) (lf 51682885648406) (lf 8523833451) (lf 125358687682646))) (node (node (lf 11879456905) (lf 16778772650) (lf 69825498701911) (lf 3227943)) (node (lf 14832345243) (lf 97926681115943859833552900) (lf 61029808365639) (lf 85772107743256)) (node (lf 1400999) (lf 1695823) (lf 69826438291503) (lf 123157516910646)) (node (lf 4228243495) (lf 119311441666201) (lf 1153060609606910172) (lf 4228243495)))) (node (node (node (lf 73735) (lf 106114751766673) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 30238650343447) (lf 11732696719620923834398) (lf 53332690051105) (lf 3162443)) (node (lf 12819095707) (lf 44535120453641) (lf 7047274569) (lf 10469531676)) (node (lf 1324087980348203014) (lf 14027399313) (lf 1153052362329948336) (lf 13893173320))) (node (node (lf 112711552966797) (lf 34638307680279) (lf 68725718556701) (lf 3195139)) (node (lf 2147688470) (lf 140200551833759) (lf 6913040483) (lf 3211615)) (node (lf 35736342700049) (lf 647245) (lf 15906726115) (lf 1409103)) (node (lf 15637815461) (lf 51132995625029) (lf 137455464104146) (lf 15436734566))) (node (node (lf 1695919) (lf 101717107974297) (lf 139103053717709) (lf 3326223)) (node (lf 10671595675) (lf 680003) (lf 468429893160960036) (lf 10200743943)) (node (lf 106113677893777) (lf 7315628109) (lf 15906676909) (lf 117659824472116)) (node (lf 97318390292621) (lf 135804653084887) (lf 16980599003) (lf 125359358771296))) (node (node (lf 14027202705) (lf 4362510365) (lf 69825364418591) (lf 3326257)) (node (lf 990879889489084556) (lf 125908377247941) (lf 495453140528414758) (lf 105563317338136)) (node (lf 1351717) (lf 909391) (lf 17114718443) (lf 12885549120)) (node (lf 12819226795) (lf 123709622395033) (lf 140754468831452) (lf 12819226795)))) (node (node (node (lf 1122313) (lf 1581233) (lf 68725987057755) (lf 141304359002337)) (node (lf 47832446984211) (lf 17114341567) (lf 53332488618016) (lf 3293515)) (node (lf 14966841503) (lf 468414498119122952) (lf 15638257865) (lf 116558702215196)) (node (lf 1892519) (lf 5839167571) (lf 1007699) (lf 125357748158536))) (node (node (lf 253969) (lf 34088551858198) (lf 123709890978005) (lf 3285391)) (node (lf 10805780631) (lf 35738289045536) (lf 15772459235) (lf 3342687)) (node (lf 87045020344130017658339344) (lf 12175328519692063703106) (lf 1941613) (lf 15033794656)) (node (lf 1044931881714614408) (lf 6174711876) (lf 16577781975) (lf 17047347326))) (node (node (lf 3288473609) (lf 12953526453) (lf 8265136760400524181660) (lf 3277083)) (node (lf 1286173) (lf 55530505183301) (lf 130307497435301) (lf 12214255623)) (node (lf 123705863905425) (lf 14027432077) (lf 139104127590605) (lf 138550545711156)) (node (lf 792728653582860428) (lf 9076770979996205891734) (lf 2089211) (lf 126459138850916))) (node (node (lf 5570224147) (lf 173727132581916) (lf 140202833862875) (lf 3309885)) (node (lf 4228128799) (lf 1630279) (lf 131407143526599) (lf 13892780056)) (node (lf 1417381) (lf 1958095) (lf 9372022478413690945710) (lf 123158187999296)) (node (lf 16040583343) (lf 1008925627905540248) (lf 69827243532351) (lf 16040583343)))) (node (node (node (lf 40133852274697) (lf 3557187603) (lf 53332555767885) (lf 141304358772929)) (node (lf 100615985504407) (lf 140200686117039) (lf 141302345474209) (lf 3342673)) (node (lf 35736342749209) (lf 110514274869385) (lf 1908965) (lf 126454307012636)) (node (lf 15503646887) (lf 5839151123) (lf 679987) (lf 14227767375))) (node (node (lf 647199) (lf 135801968320663) (lf 121510733455517) (lf 3178761)) (node (lf 119307817394327) (lf 869299194036617376) (lf 1925347) (lf 3211631)) (node (lf 106113677910173) (lf 1925327) (lf 1639378441399517260) (lf 17047060606)) (node (lf 1400875) (lf 52232641470487) (lf 2056315) (lf 126458065109076))) (node (node (lf 9731940489) (lf 864792845495992472) (lf 1826911) (lf 3227941)) (node (lf 414348759850500108) (lf 46734412128261) (lf 1062975421309026468) (lf 14362001415)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 9298226494919463764140) (lf 12214460470)) (node (lf 1062946280693858444) (lf 119311441764553) (lf 8389615709) (lf 139654889193596))) (node (node (lf 14295670937) (lf 35738356211759) (lf 140202833862815) (lf 3350935)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 9076870068535266394310) (lf 125354526933016)) (node (lf 15369347237) (lf 53331750363153) (lf 17248919785) (lf 139650862661696)) (node (lf 11879702701) (lf 4501428942933745877018) (lf 69827176415294) (lf 11879702701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeea3f0c1790455 0x118424947e385da 0x167c11b47e58832 0x11a414087e7878e) (w 0x11541a047e98132 0xb641d847eb8882 0x14640ce81ba8fdb 0x1fc60a982c48fdf)) (q (w 0x1fce0a8814100a1 0x19b23fac26103b5 0x10c0fe86450d96 0x1fe6106858a8fef) (w 0x18ea3fdc2ab00a1 0x164231dc0050c7a 0x6f23fec3910432 0x1a4a3ffc1bb02c6))) (q (q (w 0x1419b86310d92 0xd02401c2dd1003 0x89a402c4390892 0x152c2f44807843a) (w 0x1431986309013 0x18bc36686468c63 0x2c2405c0050086 0x95c160480d8126)) (q (w 0x204601581de901f 0xe4425348138432 0x153c0c484da902b 0x206601187fe902f) (w 0x974150821700a2 0x51c0ad80509037 0x207e0828050903b 0x193a410c4290925)))) (q (q (q (w 0x2ba31ec0430c7a 0x1b2c31f464f8126 0x208e02180210c8a 0x209610b8143058d) (w 0x209e1cb842f0765 0xf42414c1870455 0x10ec1a0482b874a 0x114c2f6482d8896)) (q (w 0x20c61d283d4905f 0x124a419c45f0bf5 0x434053483588ce 0x20e62e885ae906f) (w 0x20ee211812d0925 0x17a241ec3a507ad 0x114c2f5483f8b96 0x91c08980a89083))) (q (q (w 0x1b3434848438486 0x211602183370c8e 0x1642423c11101a9 0x85c2c54849842e) (w 0x213631284aa9097 0x213e1f781590191 0xeea428c7a100a1 0x142c26748538b5a)) (q (w 0xe2c1954855895e 0x216600483b690af 0x216e12d825d0e85 0x6da42ec1830e71) (w 0x108c1db485f841a 0x61429081b690c3 0x83410b872890c7 0x60c12b81b290cb))))) (q (q (q (q (w 0x16cc1ea48678412 0x217e0c1885e90d3 0x21ae1c586270b25 0xed2436c54f0422) (w 0xd4417a486f872e 0x17a21a8c32b0652 0x96c3f048718aa6 0x21d6430874c90e7)) (q (w 0xcaa43bc20300a1 0x6ea43cc37106e6 0x90243dc2030332 0x654028887d8532) (w 0x21fe1f680c90286 0x7b4440c10900a1 0x220e0ca824083db 0x14243ec19910f9))) (q (q (w 0xd8c0184885852a 0x8d2443c1d703b2 0x201c3b14889843a 0x22362e882689117) (w 0x6ca447c8650379 0x201c3ad48918326 0x22560bb888e9127 0x225244bc195048d)) (q (w 0x224c42d48958a46 0x226e40386ec9133 0x91444ec5a304d1 0x226e128889a913f) (w 0xfbc1f688750ea1 0xc042db83d690eb 0x9f444687569143 0xc92451c2b704e6)))) (q (q (q (w 0xce41b8837305ea 0x22962918746864b 0x179a453c5710c15 0x6f2454c35b06b2) (w 0x164a455c183041a 0x179a456c20d0aa6 0x136a457c5370826 0x223438148b18a96)) (q (w 0xadc13988b384fa 0x22de0be822a916b 0x136245cc55909b5 0x5ec0dc48bb896a) (w 0x22fe0f78050917b 0x23061f7814d0191 0x6ea461c2710e79 0x4f40288193040a))) (q (q (w 0x70c0ec48c58192 0x23261388702918f 0x1dca465c19900a1 0xa4412248cd8296) (w 0xa7c1508050919f 0x1d34437874e8543 0xe2c1f784aa91a3 0x2332469c44d029a)) (q (w 0x1c2a466c0c900fa 0x1c54386871710fe 0x14414d888290ff 0x1dcc3d0876310fa) (w 0x21fe43f88cd07da 0x22ce15b82711165 0x1734466c5cf0681 0x664151824091ab)))))) (q (q (q (q (q (w 0x23660bb81d691af 0x3ac02881c903fe 0x91246dc0c9027a 0x72413348dd854e) (w 0x23860ff805091bf 0x70c1368887020a 0x21d4064874b02ee 0x9cc3ab85d10e4a)) (q (w 0x42445f487584de 0x224245fc26904da 0x41402881ff02ee 0x238e06488bf1123) (w 0xf9c38b886f0e31 0x174447188e587da 0x1c5413887210e0e 0x238243ac8750e12))) (q (q (w 0x70c1338887021e 0x174445188e782ee 0x1d2c13987250eae 0x41445f48a384de) (w 0x1c24403870a91d3 0x21d643a82551146 0x992451c4670bfd 0x144475c1c10526)) (q (w 0x22442e8877d0286 0x1744474489191c6 0x1f020b0c1610efa 0x99c2e887d310c2) (w 0x50c02881c10526 0x22441f783ed02c2 0x80c31182c082c3 0x1cf40a180510526)))) (q (q (q (w 0x22120b0c1610e52 0x188c16448858526 0x2254394873d10ca 0x188c456416182c2) (w 0x1cc43b887b30a46 0x21d413a816106e2 0x14c02a80570116 0x58600b8009000e)) (q (w 0x80c448c5230ffd 0xfb4064814300a2 0x1d443a588610e9a 0x14c0458743109e) (w 0x2342427c0170012 0x584427489587ce 0x15402b808b10ea 0x5c004800700a6))) (q (q (w 0x95412e889882c3 0x15c045887502c2 0x24003805300aa 0x21f43854161802e) (w 0x3240a1880700a2 0x2394386825d0e2a 0x14c0038009002e 0x21d40b087090116)) (q (w 0x14c0038009002e 0x586045805700aa 0x22fa427c1ff03ad 0x38446d873d0ba2) (w 0x148419248758192 0x9c403e887510f2 0x21bc4038764864b 0x1d961f383ed1116))))) (q (q (q (q (w 0x21d606782a5113d 0x1443d2c86f0f49 0x1d9446b887510a2 0xc9619283ed07ce) (w 0x1f7a445c2b104d1 0xd0244cc5d10bae 0x39446c48d181a2 0x17440ff81c104da)) (q (w 0x14440387690e4e 0x23660e1826c83ff 0x201c3b487270ba2 0x21e20ffc1ff019e) (w 0xc9412a81ff0a46 0xc9412a876504e2 0xc9621083b683ff 0x9a43b2c0cf00a1))) (q (q (w 0x9f415b487991be 0x14243cc5d110f2 0x213e06780e5109e 0xd040d3802f03ad) (w 0x16a42ec85db02da 0x70c42788db84da 0x1d2c460872502ee 0x14c045816103fe)) (q (w 0x230600b8009000e 0x1d3243cc74b10f1 0x21e43ab832500fa 0x22c0ff88c10ea2) (w 0x1c029805500ae 0x7fe0b080170012 0x21e623d85b30c19 0x148c46248c18c2e)))) (q (q (q (w 0x2316064814b0ee2 0x224e12a825d1125 0x14c0038017118a 0x21bc3ba48c58116) (w 0x23960a5877311c7 0x2214476c217057d 0x1e9647187a511df 0x21fa3fdc2a90ff5)) (q (w 0x23943d2487f900e 0xf9c1f680d710fe 0x1c029808b118a 0x1c44980170012) (w 0x1f444a80c88f4b 0x1e9442d87430296 0x2400b816103fe 0x213c13641618116))) (q (q (w 0x1cb42e881c302ee 0x1c443c782710f36 0x70440f41ff84de 0x8241338269057e) (w 0x9d43cd872d0ba2 0x1db412e878f110a 0x52c12e88ee8f4b 0x7fc3b687a50e22)) (q (w 0x14c0b0878f0e8e 0x3ba0b0c8730036 0xa8c13341d383a6 0x70440386ed03ff) (w 0x174445980cf00a2 0x1b9c13887030dd2 0x14123d2c6f704de 0x1c0240fc3010b6e))))))) (q (q (q (q (q (q (w 0x1bfc1a888550602 0x224e348833690ff 0x76244ac3ad0109 0x217c0d381670aa6) (w 0x12e426d485f8306 0x217e42f87e09167 0x231622686210bd5 0xeb4437887f0df5)) (q (w 0x34445f80ee90ff 0x151c01983410fd6 0x61c25c84db0aae 0xa0c23948e38ba2) (w 0xadc24a86b1082a 0x26c3298633076e 0x231437e83f3077a 0x217c2e888e310fe))) (q (q (w 0x22543f0824d0dda 0xdc0018001075a 0x1e9437586f70076 0x6c379800900b2) (w 0x1c029805500ae 0x600c8161002e 0x1ba445a85d111cd 0x1be404086f70dce)) (q (w 0x15c3d286eb0002 0x584003805300aa 0x6c37985230032 0x236a000c01902c2) (w 0xfce0c1822b0386 0x60c1f981c3109d 0x1c0c13986e70dd2 0x1c3d286eb0002)))) (q (q (q (w 0x1bdc02b805500a6 0xf6a000c01902c2 0x8243ff43f38602 0x1e9630c883e8c67) (w 0x174441fc1c304cd 0x226c31986e8909f 0x5c00380010dde 0x18ce00c81610dd6)) (q (w 0x18ca42fc2ed09b1 0x58400d86f30a46 0x95c3f0401b8032 0x4377801b0c67) (w 0x1d92000c01902c2 0x7040ff40198382 0x33c15282688037 0x7fe00d805102c3))) (q (q (w 0x21c23b2c5630bf5 0x5343bb487f8c42 0x16642ff48958296 0xc5c02c83149137) (w 0x23161cb83c6916b 0x236e088840d0911 0x238e29385290995 0x239602b8055056d)) (q (w 0x17ac2a185511199 0x1b3431748cd8bde 0x25c0c6880a91cf 0x133204bc237046a) (w 0x1a3c19b48ef895e 0xe3c028462d8c5a 0x23ce12e82c691e3 0x164a43bc21b10ed))))) (q (q (q (q (w 0x172c45348f58a46 0x23de2d4860a914f 0x150447cc4b709b1 0x23f6102805091f7) (w 0x14247fc0a107a9 0x1b0c33d490180d6 0x854479467b8c96 0x101c06a48f382aa)) (q (w 0xd7c29883409207 0x241e1488268920b 0x23342f4835911a9 0x4400982389213) (w 0x243605182469217 0x179a487c08b015d 0x20162d484b7100a 0x13c2488c02f03bd))) (q (q (w 0x18dc34a49138316 0x1a563558637866e 0x90a48ac6210fa9 0x2f40d94917832a) (w 0x28c12a82449233 0x247616983b69237 0x21ba48fc2d9076d 0x166c1da492185b2)) (q (w 0x108c48f4923899e 0x249e09980ae924b 0x132a494c48f015d 0xe5c1d8492b895e) (w 0x1a4e3498336925b 0x61c497c2570455 0x24ce1cb83b29263 0x8aa49ac19d0485)))) (q (q (q (w 0x12bc2764937849a 0x191e32380429273 0x125a49dc5610b1d 0xf0c18c493d8252) (w 0x83c10080508787 0x250617c84f0927f 0x210a4a1c093046d 0x167c1d94843832a)) (q (w 0x24aa4a3c227128b 0x234405492b85b2 0x165c1d9480b811e 0x252e21083b29293) (w 0x21f24a6c2d90769 0xc841ed494f921e 0x14cc2c6432187aa 0x9140f9888092a3))) (q (q (w 0xdfc18c4881848e 0xc861d2832092a7 0x17b24aac21d0471 0x9c43bf49578a6e) (w 0x1a6634c833692b3 0xa24adc0170169 0x1222032c0650186 0x30e1eb83d90752)) (q (w 0x241243ec25110f9 0x16ac2f585e90806 0x16c425e85ae920b 0x16c42b884fe92bb) (w 0x258601381ba92bf 0x12341c6c90d05 0x17fa315c6cb0c56 0x11841e249638b82)))))) (q (q (q (q (q (w 0x940dd4461873a 0x5bc40349658432 0x25a60e1816c92cf 0x25ae0bb81c303ad) (w 0x12dc2bb496d8056 0x117c1ea496f896a 0x12d44af49718116 0x117419d845892e7)) (q (w 0x117628e84d888b3 0x163c28e83530725 0x25d602885750b16 0xec24bbc3970791) (w 0xa5c16349798b2e 0xddc1b8859092f7 0x150425b84da92fb 0x260612e82c892ff))) (q (q (w 0x183e30885a30c1d 0xf22308c02300e1 0x26161cb898385f2 0x1424c3c2150591) (w 0x183a156c2ad055e 0xabe43b82a108fe 0xa6614d829900a1 0xc8a4c4c5611065)) (q (w 0xf1a1a9c35906a6 0x56422c498b8116 0x14b41a0498d8296 0x263e2c8859306be) (w 0x13824c8c1990485 0x26560b789938a3e 0x914121809f1195 0x265e14882be9197)))) (q (q (q (w 0x104c4ccc9490bc5 0x165c2f1499b8a6e 0xedc1d984c9133b 0x3a4136499f900e) (w 0x1de416984e081d3 0x201c0b7899f076e 0x268e2ec83409343 0x1d6c4cd84131341)) (q (w 0x4fc162499b8a46 0x11643ea82a112ea 0x164c4be886d071e 0x21b6108854f0a3a) (w 0x183a4bac0170655 0x56c40e82a10aea 0x148c4c749a18936 0x269e0128070934b))) (q (q (w 0x26a6108852312f9 0x26924d5c11b0589 0x86c15749a58e62 0x10ec416856f134a) (w 0x1642157c38b0e62 0xb124d2c5170ae2 0x1fc438e49ad852e 0x165c2f182970992)) (q (w 0x251c1d983b704ea 0x12342f8886d0826 0x189c10885dd075a 0x21b613a87068fe3) (w 0xabe31387f1055e 0x21dc3f8c27d0589 0x12a422f847d0bfe 0x54c499873507c6))))) (q (q (q (q (w 0x189c20982750e0e 0x1cfc2e087310716 0x13e42d749af855e 0x6dc201840509fa) (w 0x1c401581d508b6 0x11c0ad80250aee 0x2214162440386be 0x7c4135449d893a)) (q (w 0x12a440e826b83ee 0x263c20284070802 0xe2c3138591093a 0x164c2c885450806) (w 0x26a4108838b0a46 0x100e2ee83ad0c4e 0x26ba24ec5550b1d 0x9a2157c2af0806))) (q (q (w 0x76a201c405080e 0x14dc2f140198032 0x5bc2cb81df09f3 0x104c07689470766) (w 0x17741d6845909fb 0x15c447b895e9353 0x26be0b7894691ef 0xabe15782111351)) (q (w 0x132439c851d09c1 0x165c16985e30a6e 0x201c0b783b3076e 0xabe20982af0e4e) (w 0x10a325c6c30c95 0xafa147c28f0cf6 0x70c132467b84ba 0xf624d9c0cf1363)))) (q (q (q (w 0xf624dac5b70602 0x76a1e9c3d30b4e 0xabc4cd43d989f2 0x13e64cf8778855f) (w 0x15842c5499b8a3e 0x153c0c284e0936f 0x26a643289a89373 0x196e32286cb0cb5)) (q (w 0xf1209bc043026e 0x10a185c4910616 0x62c0dd465b8cb6 0x221428f82350046) (w 0x26ee12e82bf04fa 0xa5c43b80cf04d1 0x14dc4c949bd8bae 0x252c2cb85e3137f))) (q (q (w 0x201c0b7899f0e72 0x1cdc39383b705a6 0x7724d4c4131352 0x176407489af0a8a) (w 0x9d4386882d038e 0x3a64d484130ee2 0x2112416c20909f9 0x1c724d7c46f08da)) (q (w 0xb4c16c85e3137e 0xecc1db816f0b2e 0x20b413a8711128e 0x3a620982af01d2) (w 0x24ea157c9bd1359 0x9f444285fd0722 0x14dc4328627058a 0xabc39f85c10bc6)))))))) (q (q (q (q (q (q (q (w 0x189c39881530826 0x20b607487291352 0x24ee2ec853104cd 0x3a6074882d10d9) (w 0x13f2416c54f09c1 0x94415f44fd90ca 0x17640e382669353 0x26fe14889a8937b)) (q (w 0x13f44e0c2750e19 0xafc24f82c09387 0x17741d6845904a2 0x100430644598522) (w 0x294122449f880a 0x82422c49c58b76 0x116607484fd1386 0x13f614882510581))) (q (q (w 0x26344e1c253057d 0x263614885dd075a 0x53c09f894f00a1 0x253e12882bf0236) (w 0x1ba24e3c45f07a1 0xa44398898d129e 0xd24a7c86d042e 0x1ca24c6c61106c2)) (q (w 0x3a60748459129e 0xf941bc83c30ee9 0xf0e22f84a5094e 0xf0c4b187fb0efd) (w 0x8c01385090eda 0x62c0d981b5002e 0x1dc411a823712ce 0x22543bb827d043a)))) (q (q (q (w 0x31c25243c381d2 0xaa44b68050818f 0x117c08b89630efe 0x1ddc13e8771018e) (w 0x3a421083c3112a 0x62c4cd81b4818f 0x9f410e823512ce 0x9840eb43c3818e)) (q (w 0x3140db426181de 0x87411a818b1336 0x31c1e1896704fa 0xac4b38260818b) (w 0x1dec28c8502818f 0xe5c2d084ad09d2 0x62c3b887750606 0x16b428042618ac2))) (q (q (w 0xc142c285b707aa 0x9841f283d30946 0x9862b0818b0ee2 0xf0e1f7838b0945) (w 0x15a434886cd0d7d 0xf0c1304459866e 0x31c3fd426188be 0x1dc407485dd0c52)) (q (w 0x17f40458260818f 0x3a411a823712c6 0x1d6c3bf85c1043a 0x314063861b04fa) (w 0x1fec31440c78eb6 0x1774063814d0292 0x3163ad80c50ee2 0xec2063c1c502d9))))) (q (q (q (q (w 0x2194062426185a6 0xf0e2ec8266818b 0xd0406881d304c9 0x231a0e9c5550a8a) (w 0x1dc407481d312ce 0x99c06889a28b0b 0x70c0ed494f84ca 0x3ba4cdc02b12db)) (q (w 0x7444a740198032 0x231c4cd8019005e 0x75c0bf84f88033 0x1440e0826501c6) (w 0x22540a4813d0842 0x620bfc7710b0a 0x84c470401983a6 0x1dc40bf89b303a3))) (q (q (w 0x642062c75b018a 0x199c34883370ac6 0x1ac435786c90d9a 0x7a420d842b08e2) (w 0x10844ce894a82ff 0xeb4111808683a7 0xe2c1f184a0810f 0x31404344f988f6)) (q (w 0x151446840c59382 0xac4cd80ef0aaa 0x6415182a500a2 0x3143b880e91382) (w 0xd0401783d88033 0x16fc2ed85d90382 0x4f421081ff00a2 0x27043b888950292)))) (q (q (q (w 0x14f200cc019018a 0xcdc34786cb0d76 0x6600c8086818b 0x13321ecc5c10bc5) (w 0x16a4280453d8b3a 0x1ae03581ec8b0b 0xb2200cc8650031 0x7b612e86110b02)) (q (w 0x1fd22c0c421128d 0x221401580ef03da 0x1a3e16c831483db 0x7b600c80e903d9) (w 0x762348c4210bc5 0x4044b141c5838a 0x19ea35dc28b046e 0x265a0f6c01903da))) (q (q (w 0x267c3d6489584a6 0x8d40c581b50a3e 0x9744b382bf04fa 0x23463d48421043a) (w 0xdd44688627094d 0x22543b048d186e2 0x6407481ed11a2 0x18bc0024087810e)) (q (w 0x18be0cd81f883db 0x17f2468c5a509bd 0x250c11a896302fe 0x18744d6417f84fa) (w 0x10844cf871c91c3 0xb24313871b1376 0x19424a7c21d04ba 0x10a473c00511ce)))))) (q (q (q (q (q (w 0x9d44a7464b8c96 0x21c00c82750e16 0xb1244ac019112a 0x108438d862702fe) (w 0x874389870f0da2 0x264c38e417f8b82 0xedc29b82d30992 0x1c8c35d817f07b2)) (q (w 0x5bc10e827511c2 0xf1a0bfc6e7100e 0x23861cb86bb8126 0x13fe2db830109fd) (w 0x21c00c889502fd 0x21c13a870b04ea 0x1c5200cc019137e 0x66043801904ea))) (q (q (w 0x13ba043c47b0949 0xdd446d417f895e 0x236e0738902912b 0x121a2bbc3770aed) (w 0xdd4245448786ea 0xdd61ba84888917 0x25ba1c9c3710725 0x4404d448986ee)) (q (w 0x276008809c8137 0xbf217dc01505f5 0x5417f42fd802a 0x86007802085ff) (w 0xb9a171c2cb05c5 0xdb423842e78596 0x11ce1b6847288e3 0xb922b4c36f0ad1)))) (q (q (q (w 0xda41c042e58596 0x15ae1b7856a8703 0xe8a259c2d10965 0x4c0c843a3859e) (w 0x63e009818e8323 0x23ba43dc25110f5 0x148c4b248ef8a16 0x209612e88249207)) (q (w 0x23a2411c00f1045 0xdbc22c48e9809a 0x253e31389a088b3 0x263a405c0111015) (w 0x954465496592fa 0x18d631a80049197 0x10a002c6390009 0x191402146398c92))) (q (q (w 0x10e32680428c8b 0xe8a19bc697066d 0x1a941d146498d46 0xe8e35083a28c9b) (w 0x1a1a259c6b90965 0x1b2c35646878d96 0x191636586448d2f 0x7b2338c6cd0ce1)) (q (w 0x1b3444941ed8d9a 0x1a2e364868a8d43 0x197a329c6c90ca5 0x1b24333465f8d92) (w 0xe8e36483a28ccf 0x18d2330c6c30cc1 0x1ad400246358d86 0x10e35a8042800b))))) (q (q (q (q (w 0x190a19bc6b5066d 0x19fc32c46438cfe 0x199633f86648cb3 0x19ba335c67f0cd5) (w 0x19fc33c466f8cfe 0x19f633f867c8cf3 0xbf217dc2cd05f5 0xb3417f42fd859a)) (q (w 0xbee1b582fa85ff 0xbfa17ec36b05f9 0xdcc18242ff86d6 0xc0e1b98302860b) (w 0xaba183c373060d 0xa7c40d42af8c3a 0x140c2d285068cff 0x1a8e10e82368a07))) (q (q (w 0x1a9620385db04d9 0x221402880cf04c9 0x1ad623188008d5b 0x806100820f0d59) (w 0xa9c107c5d704cd 0x1ae610f86308d5b 0xf4c1ea85b70609 0x1b262ed84108d87)) (q (w 0xf0e0e183c30681 0x6ca33dc2090cf5 0xa8c02880230416 0x16941238243013e) (w 0x70c0bb819502da 0x1b3631e86b68d97 0x206e1c8861b0955 0x137426d835b05e1)))) (q (q (q (w 0x10c36285689127 0x263e3b8834092df 0x173c2f7855d0a92 0x1d2c46649978bd6) (w 0x266e1cd83b2919b 0x1cc44cec5510681 0xe6c0468078933f 0x118c235884480f3)) (q (w 0x268e2a985ee9343 0x13c2491c2d91245 0x1a2c17e49ad895e 0xdec4d049b38c72) (w 0x107c34c49bb86fe 0x108c1d949bf882a 0x27263b083409383 0x272e09981270e35))) (q (q (w 0xd024e6c08b0161 0x18b434d49cf8e96 0xa1c31c49d18702 0x11ac04e49d3850a) (w 0x4400780b093ab 0x27661c2859293af 0x11724edc3971381 0x10541d9445d85d6)) (q (w 0xb442d049dd8732 0xdb42fd49df859e 0x196c09d49e186de 0x3dc07c85fe8277) (w 0xed41a582e48cb7 0x1a040f6839b0766 0x2724f1c6450c8e 0xe5c1cd89e591ce))))))) (q (q (q (q (q (q (w 0x27a6233809c93cf 0x27ae1cc83fd0765 0x47e08f8101015d 0x7b4357c6af08e1) (w 0x27be31087a693db 0x27c616782cb0769 0x10ca4f9c9eb08e1 0xe5c43783b30696)) (q (w 0x192c35386b308e2 0x10ca353c9eb0c8a 0xed2359c6370d56 0xeda4fac3b30696) (w 0xdb424a49f7869a 0x1433b49f986d2 0xd1c1a283b693f7 0x245630a891493fb))) (q (q (w 0x27fe008800f0165 0x17f2500c4150925 0x27d43594a0383ca 0x28164f583b30d67) (w 0x2d246ac6f711a9 0x49c0574a07825e 0x282e07f80ae9413 0x191a506c24b0455)) (q (w 0x912507c28b0512 0x265c3944a118116 0x17342e789ce932f 0x28562a587389427) (w 0x267250bc38b094d 0xe14253499d8f5a 0x26762a5899c9433 0x286e2e685cf131d)))) (q (q (q (w 0xd022f3c54b0bcd 0x117c2ff4a1d8f42 0x28863d98340943f 0xfca503c8e5140d) (w 0xea42d743f38b6e 0x1e2437188449447 0x1cac42246e38f56 0x137a3c4c72f0da6)) (q (w 0x289629b85e1123a 0xec2513c90b0dad 0x1242514c2cf0596 0x10c2515c36906da) (w 0x15942fe44318d2a 0x28b61cc83b08d2b 0x8aa517c3370d79 0x84400c4a318312))) (q (q (w 0x15bc2e986089467 0x28de2cd84f0946b 0x116251cc4b10995 0xe6c2d04a3b83ca) (w 0x3d40808492947b 0x29061cd83b4947f 0x205a521c5290b41 0x166c1d84a458972)) (q (w 0x8441644a478996 0x292e23385fa9493 0x20aa526c2830bfd 0xe2424e4a4f88f6) (w 0x8840f642138426 0x12762cc85fc8713 0x29a528c38b0659 0x1a2c3494a53820e))))) (q (q (q (q (w 0x8da52bc2fb14ab 0x23f252cc21d0506 0x5c411348fd8432 0x7b434482fa94b7) (w 0x29761cb839b09e2 0x179a458c51f1161 0x12d42824a5f8ba2 0x298e1ac84e094c3)) (q (w 0x17a448485a909b1 0x4a40574a658a96 0x210e126884294cf 0x17a24fdc9fb04f1) (w 0x53c4c34a698b9a 0x29ae21e85ea930f 0xbe42764a6d8b9e 0x29c617b83ca94df))) (q (q (w 0x29ce1e385971145 0x16ba53ac5c90bf5 0x166c2764a778976 0x5c0fd81b294f3) (w 0x29f62e4884494f7 0x8d253fc3a50775 0xe5c1e24a819136 0x29f62e38a7c9507)) (q (w 0xf4c06181171389 0xf4408a80a68187 0x16a426d43d787ae 0x15fc2f64a858bda) (w 0x16542f14a878bd6 0x2a2e0c584f29513 0x252a546c1291041 0xa1c4224a8f872e)))) (q (q (q (w 0x132a549c2851523 0x167c1e44a959512 0xf242cf8238952f 0xf2a54cc09305f2) (w 0x148c2c84a9b85f2 0x16402a8494953b 0x182408b860a953f 0x1822550c5710b62)) (q (w 0x25ca551c47b0c36 0x148c4db49738a26 0x2a8447849b78a56 0x61426d48f1934a) (w 0x20aa552c4b50a9e 0x4fc0284aa787be 0x2aae10689109553 0x2ab62b684bb0a01))) (q (q (w 0x2abe10b82570369 0x13fe2b684bb09fd 0x17b2554c14f1551 0x22ea558c4550aa2) (w 0x18542f548bb8a26 0x18844564ab38b96 0x18542d888a6915b 0x7940f184ee956b)) (q (w 0x2ae612a87ee956f 0x2aee315868105c5 0x229c43b829f11e1 0x229e2e58aa10b62) (w 0x20f2478c4130bdd 0x2af605185bb07c2 0x6ca55fc4b11001 0x104c24b4ac18316)))))) (q (q (q (q (q (w 0x19242e385a09587 0x118c24946498d26 0x166c26544198832 0x16cc5114ac5876a) (w 0x15643d24a238baa 0x7bc0f9816c958f 0x17442ed8a209593 0x165c50f84109597)) (q (w 0xc042834a1f872a 0x2402283c5b70a36 0x16542fd451b820a 0x240617c846709da) (w 0x1df238ac7150681 0x6e2566c27504de 0x91a033c1b500ce 0x7405a4acf833e))) (q (q (w 0x2a608680a895a3 0x24242f485a909bd 0x940de49098a96 0x2b5601381bc95a7) (w 0x17fa56bc52d0aed 0x283c3238ad988d6 0xa7c2ba860a95b7 0x2b7e14882c095bb)) (q (w 0xbd2570caa9057d 0x104c2f54ae386b6 0x2b9e13e85fe95cb 0x17f2574c4230925) (w 0x245a575c2850ace 0x28dc1e44aed8522 0x4a42148496946f 0x2bc62e085fa95df)))) (q (q (q (w 0x44e12381130485 0x119c45185970789 0xb5c16d880095e7 0x1434257894095eb) (w 0x2bde1bf84949283 0x2be61bf8135092d 0x14024d6c50d1359 0x2aa257dc4bd032e)) (q (w 0x2bf616082c30406 0x2bfe0cc82a30485 0x19e03380290371 0x271614c89c500a1) (w 0x21ee023802910f5 0x2982580c413123d 0x261c14c4a618a2a 0x148447c4b0395fa))) (q (q (w 0x2c162df85ec91f3 0x295e233846314ad 0x90a583c5bb0151 0x16e45304b098522) (w 0x29e41e44b0b833a 0x5960b2826c94f3 0x2c3608b840906e9 0x133a587c7b70681)) (q (w 0xd0216dc2db02e2 0x299a588c4370886 0xfbc5284b138126 0x2b2e2ec8aca962b) (w 0x268a58bc7310681 0x154c50a4b198c46 0x22ee2a588ba942b 0x23a227fc51709fd))))) (q (q (q (q (w 0x154c4cf48e9808a 0x11762a6845c933f 0x2b72551c5b31545 0x14344954add8c3a) (w 0x1e611080789257 0x2aaa47bc5b111ed 0x9543654aab8aaa 0x279e00889e68d97)) (q (w 0x2aea453c615114d 0x144c5524abb8596 0x2c0e1288b02954b 0x295a576c25115d9) (w 0xdb44d04a5786da 0x26be1b689ae9343 0x2bd24ddc36d1375 0x166c52e4af58596))) (q (q (w 0x28161b68a0494bb 0x278a353c36d0d4d 0xdb435a49e393e2 0xdcc1bb85028d6b) (w 0x279e16789e686e7 0x297252bc2cd14ad 0x27c45024a5d859e 0x1ad64ef86b4940b)) (q (w 0x222a58dc0d10d91 0x222e06884810906 0x71c2a2856d0a69 0x15542a28a20963b) (w 0x2c861d283d6963f 0x25a625e817712d1 0x15062a685411441 0x17a2591c0590169)))) (q (q (q (w 0x11042f54b258a86 0x2ca60688268964f 0x70c3524b2b8bb6 0x25b41af85451392) (w 0x251a4b6c21101da 0x9b2596c16f0826 0x25b43934b2f8bb2 0x2cc610b82c892db)) (q (w 0xb24161821b0541 0xa4c0e582669667 0x1b1602186c48397 0x7ae2ff81eb0bf5) (w 0xb1259ac5430bdd 0xb645624b37842e 0x2cba59dc5111673 0x15144e44b3d839a))) (q (q (w 0x1fd40688b3f8aaa 0x1d84442802b01de 0x1fd6393821112da 0x1fd44b580e51361) (w 0x76a3fac7270422 0x99406880e3167e 0xd542c5496d8382 0x175c56e43558b22)) (q (w 0x2aa44b687269363 0x1fd43b0813f10ee 0x2b7652b84ec92db 0x1fd40a7888512d9) (w 0x17442f547f58ec2 0x83a59fc44d12db 0x14f4113420f852e 0x3442ed88d89683))))))))) (q (q (q (q (q (q (q (q (w 0x17a41af85ea91b3 0xba422883ba9687 0x15742a48340968b 0x7dc0ea8534968f) (w 0x43c0ff82b11592 0x1fec25f8b2f0bb2 0xbc0158341110a 0x1baa0eac1c311b2)) (q (w 0x250a29ac1331192 0x14d415b4ac9843a 0x2d262e888408a6b 0x75c29b816f0999) (w 0x7444b54b4b83b6 0x25a25a7c0cf169b 0x7541e14969832e 0x7720eac8d9005e))) (q (q (w 0xf0e0e181d502ee 0x23641e18b47163d 0x25c64b885fe8787 0x3ba5a3c59d0469) (w 0x11ec1814b5186be 0x2d56074877296a7 0x7541a08b4f165d 0x99246cc8d90386)) (q (w 0x2cbe0e181d5169e 0x2d340ee80cf16a1 0x2cbc4b5806b02ee 0x75646c81c303aa) (w 0x7760898aff00a1 0x23664c3888515f9 0x148c2bf80651491 0x196557825710ce)))) (q (q (q (w 0x1c521b9c51906e5 0x9c4139874b0102 0x1e8419e833f0672 0x1e3e291878f1256) (w 0x13f43b849878f5a 0x8e24c3c98715fb 0x1d2a597c221011a 0x70c3984b4d84e2)) (q (w 0x24c2cf8982969f 0x17c415849839286 0x2d5e0b788ee96a3 0x2d6628f8187155d) (w 0x2d6e10e82830469 0x25f60d581a712f9 0x2d7630e82710ee1 0x2345afc67b0ded))) (q (q (w 0x5c40eb863b01c6 0x1b6e3c086db02de 0x1e041b38699044e 0x105c1388771041a) (w 0x8742e085e3084a 0x9d438a8b4f04ca 0x2c7c2a787ad0a6e 0xcf419f87310aa6)) (q (w 0x25a43d74b618672 0x24c5af4b6391de 0x1b6c0eb864d01c6 0x168403b8b6302de) (w 0x9f41328b610962 0x2d3c10e88890472 0xcfc13a8715041a 0x1ea421084170672))))) (q (q (q (q (w 0x178c13887710c4e 0x1eb45ae87b70b82 0x1cc42a98b1f0a9e 0x2d2a36dc537067a) (w 0x994257850b01c6 0x94414887af057e 0x1b6c3b047b7833a 0x9d43b887150f6e)) (q (w 0x2d3c19f833904e2 0xcf42a98b1f041a 0x62c398854f0f5a 0x2d2e12688b68f6f) (w 0x9b413285d70562 0x136072804f009a 0x75c4438183125e 0x1d2c10681830092))) (q (q (w 0x13e3988b4f0f6e 0x1f823dbc5bb1055 0xb043b84b5d92fa 0x1d84444827d0f1e) (w 0x14643d7897d0316 0x8341bb83710b22 0xdc44c3859092fb 0x2d743a5897d06ee)) (q (w 0x13c2c885190f5e 0x83429b837106ee 0x1eb419e8553163e 0x2bf2027c7310a9e) (w 0x1ec443497d84e2 0x60c12681b30052 0x148c024897d0e96 0x8341b883770b22)))) (q (q (q (w 0x9345a6877092fb 0x23bc0b781b504a2 0x83429b897d0afe 0xdcc3d7854f0f5a) (w 0x2d4098880a92fb 0x9743d486f70162 0x1b6c3b8818d0c4e 0x1d843c0836704e2)) (q (w 0x132c0068b4f12fa 0x12bc19e8553163e 0xdcc3d7850b0a6e 0x5c0da854f0f5a) (w 0x834027857f036e 0x1321b3c16f0e62 0x221c1b3874b155e 0x75c02780490afe))) (q (q (w 0x2d3c398820d02de 0xdc43c785908093 0x9b2026c20d06ee 0x1c54072816d0b52) (w 0x1dc4032874b04ea 0x5bc0eb8049009a 0x14dc19f833911de 0x1eb41b987af041a)) (q (w 0x154c58f804f0a9e 0x1265a78731067a 0x762026c3c109e1 0x1cc40e1804f82ee) (w 0x1960248771042e 0x7621b3c1350c79 0x5f402481c3041a 0x18b433681fc86e7)))))) (q (q (q (q (q (w 0x2d341b987308aff 0x5f4463437380ca 0x17442f4858702fb 0x17a2336c7b30092) (w 0x12446346db8b0e 0x1d8613787148def 0x174402486db0ded 0x1e8422987608db7)) (q (w 0xcf419f8339128e 0x1b6c0b785ed0826 0x124336874b0ba2 0x1941b987310f66) (w 0xce622685ee80cb 0x1cc219ec5d10bd1 0xdc41bb858d041a 0x22c2024c0650092))) (q (q (w 0x22c1e54065830e 0xdc6233883a867f 0x23121b9c5d10bd9 0x52c15f437788ce) (w 0x2c1c120425384a6 0x104c4ab466d8486 0x1bde17c83c48db7 0x5ca398c0290365)) (q (w 0x1a32002c0050cc6 0x19e413c46638c76 0x1d2e2dd891a8d1b 0x1c523b0cac30bd9) (w 0x1dc6229843d089e 0x1c84228843f1441 0xd1c24a47818f82 0x153c39e478f8926)))) (q (q (q (w 0xea458d47a1942a 0x1eb61ef87e28f53 0x12ee25d85d91639 0x1a6034806f0375) (w 0x1be1dd88a905e5 0x114c3b881c70e0d 0x1ece4ac87de8f5f 0x2b3439082710e19)) (q (w 0x22a64618728910f 0x1dea463c5d712b9 0x1fca48dc7db04e2 0x12402847f38092) (w 0x19fe024867e80a3 0x7fa442c0491109 0x12445f41ff8092 0x2076024881c917f))) (q (q (w 0x21da402c0491009 0x12448248778092 0x22060248880920b 0x232a0e8c04903a1) (w 0x12415748cb8092 0x253e024894e855f 0x1fea150c0490541 0x12415647fb8092)) (q (w 0x1ae024806a855b 0xd0214cc0490531 0x12410043418092 0x1b2e02486ca8403) (w 0x23f249fc049127d 0x12453248fd8092 0x229e02488a692af 0x30a4acc0491551))))) (q (q (q (q (w 0x12458140c38092 0x25f602489c492bb 0x146a484c0491211 0x124570451b8092) (w 0xf0e02483c2930f 0x2cca4e2c0491621 0x1240ea4a658092 0x77602481dc83ab)) (q (w 0x1faa46cc04911b1 0xe943d640498092 0x113c4c747ad888e 0x14062b885008fd7) (w 0x2aa60c5827d0481 0x2b0e25a818509b9 0x2b863dd844d0e2d 0x179a57ec57500a1))) (q (q (w 0x22c0594b038c2a 0x15c428b8588960f 0x15c455145898716 0xbbe17783409623) (w 0x12a258ec3810921 0x10f45874b3387c6 0xf7c5a24b0f889e 0x14444914b45874a)) (q (w 0xeb43b88780969b 0x2d3e1a583148f03 0x20425aec44f0681 0x1f025afc20b0aba) (w 0x1c2a5b0c77304e2 0x161455147f58fea 0x14642b885028b0b 0x15c428c858496c7)))) (q (q (q (w 0x232646486ee8b0b 0x9f42b0845f0c1d 0x22f60ca88bc96cb 0x1412465c2ad1195) (w 0x23f43f7419f833e 0x2da60a4805096cf 0x22e25b5c2eb09b9 0x66c02848b9830a)) (q (w 0x1fe628c87f896db 0x2dbe0aa814300a1 0x1425b8c38f1349 0x183c2d581f311fe) (w 0x186c58885850ffa 0xf9423d85710a32 0x67e25e819e91ff 0x17ea5b9c3a71635))) (q (q (w 0x1c725bac1eb08b2 0x22ea1b8c7c706e2 0x48c2494b7785e2 0x230e461872496f3) (w 0x17b2567c5b9159d 0xd645bb4b7b8aa6 0xbf41a28a5486b3 0x24b424885c70b92)) (q (w 0x295623388a315e6 0x4400a89770dbd 0xb34579878496fb 0x26ce1b589b296ff) (w 0x2bda5c0c4671505 0x3045b34af78256 0x6742dc82470226 0x9f412140c184aa))))))) (q (q (q (q (q (q (w 0x2e0e0ce85b91146 0x2e0c2cb898b048d 0x1dd4233819d0b72 0x2e0e13787069317) (w 0x2e16124816704cd 0x2e1e2a5851d09b5 0x273a5c4c65313a5 0x27d453e4b8b8aa2)) (q (w 0x7345588340971b 0x1744134826701a2 0x2e462d18b7a971f 0x1c625c9c0d10681) (w 0x2e5e3a78b9584de 0x2e6600880150795 0x2e6e38f82f90e21 0x16825cec54b0bd9))) (q (q (w 0xf125cfca4b09ce 0xb34167878508ce 0x258c15a84929743 0x2e9602d81369747) (w 0x2e025d1c4211745 0x16ec44b4ba785f2 0x2eae0518ba984aa 0x1c7a5d6c3ad07e2)) (q (w 0x2ec63aa8baf84de 0x17f457585631341 0x2ed62e88b9c9767 0x171c2e485670afd) (w 0x17fc30082b70f1e 0x15fe233870f0e26 0x1425dbc255112d 0x148c0dc4bb991ae)))) (q (q (q (w 0x2ef648180509777 0x2eb446b8875032a 0x17415b4bbf84aa 0x1254211857f1783) (w 0x2e325e1c4670926 0x1c4c2ff86010ace 0x4d4096870f0da2 0xe5c2338bc30246)) (q (w 0x2e0c2098b90971b 0x1c225e1c4670926 0x2e5c2338bc315d2 0x2e5c5d88b8d056a) (w 0x2eb41f380c1177e 0x23f43ff4ae9976e 0x9c5dbc523171b 0x2ba25e2c2551787))) (q (q (w 0x9cc3ab4ae98176 0x2f264438709178f 0x16ec5e5c0a3112d 0x220c1528bbc979b) (w 0x2da25dec8d7032a 0x9545de413d827a 0x2f1e1378bc696d3 0x1d3c5e7c2710f95)) (q (w 0x2da404588c497a3 0x2eb41f38bd108ce 0x1f41f84ae995d2 0x9bc38b4bad9752) (w 0x2f561f0874d17a7 0x118457b878f1521 0x24042b1856715e6 0x1d3c17c850f025a))))) (q (q (q (q (w 0x1d143a487470e12 0x15fc38c49018daa 0x154c383457f84de 0x2f5e13785ed1523) (w 0xfc448085d10772 0xee65748bad17aa 0x1d543df807d175d 0xee657480c10772)) (q (w 0x2eb42338bd5172d 0x240a1dccae90772 0x235c43a8851032a 0xfb43a68bd304aa) (w 0x2e6a1dccae90772 0x2e541e58bad84de 0xee25cacbb11202 0x221c48043b98176))) (q (q (w 0x1d5413887da97a7 0x2f425e9c07d17a6 0xfc45e98bd188ce 0x2f4e1dc80c11752) (w 0x2f561f68b610e99 0xbe45ecc2710f35 0x2f3e48d8bcf0796 0x1d543a38a9b0e9d)) (q (w 0x22c0518bd1179e 0x3041dc8bd517a6 0x21d45c643b995d2 0x21d601382550a46) (w 0xee45df807d0ee5 0x2e364ed877495d3 0x166c2ff8aa909e1 0xbe4554c3c50b2e)))) (q (q (q (w 0x1dcc1f6876d0a1e 0x1c345d48775171a 0x3043bd825515d2 0x23143ba4ae98772) (w 0xfb454d876c971b 0x28c3ba8b8d0ee6 0x3043bd8ae90116 0x2f343ba40c18772)) (q (w 0x9541dc80c108ce 0xee603f83f08183 0x9543f04a9b9752 0x1c6a060c0c115d3) (w 0x2da41f8807d04de 0x1ddc3a880bb1752 0x6545dd40c18182 0x95454d802702f2))) (q (q (w 0x1ef2060c0bb0182 0x2e9c3a6437186e2 0x2e8a54dc74f0e8e 0x1b2c39f4b6988ce) (w 0x5dc0e881b2971b 0xfc405d8bbc83a3 0x2e8e5d58255075a 0x1c8a5d3c07d0f85)) (q (w 0x2e8c5d38ba984de 0x1c8a5d1c0c10efe 0x1f0c1cb807b1382 0x2e8c3ac83b907da) (w 0x3045d587cd0faa 0xee62318a008183 0x1c92500cbc10929 0xc8a5d1c5ed0aa6)))))) (q (q (q (q (q (w 0x21125d3c2ed0a3a 0x9a23f2c78f0fca 0xc2c4964b0d961a 0x103c1d54bbb872e) (w 0x1fae21e87ea881f 0xcaa061c0a30185 0xe541e24bbd871e 0xcfe19f8aa8977f)) (q (w 0x2aa638b8b9b1701 0x2c5a573c45f15cd 0x2d0c2f484410a8e 0x20625e0c5d10bd6) (w 0x17440b0805111fa 0x206628f825515fe 0x2f3e28782f9067d 0x1f5c3cb8bd188ce))) (q (q (w 0xc1406188190f8e 0x22f240cc2550182 0x2f560138bd38a42 0x9545e54bdb84aa) (w 0x17440b08bc49797 0x9bc55448199032 0x2a6e5cb8bb11536 0x91413e8bad15e5)) (q (w 0x9542338b950116 0x119c48087549553 0x30c5cb8aa91203 0x2bce12a80c1060a) (w 0x2e5638e826f0ea5 0x206640c8af317b6 0x9f439a846714e5 0x32404581d5122e)))) (q (q (q (w 0x58402880230292 0x29ce12a8aff0ba2 0x142c17c8467067d 0x2bce3aa87470e9e) (w 0x30418280c314e5 0x2aa45cb4a7384aa 0xc140618af314e6 0x29ce40c82550182)) (q (w 0x9c260852306a1 0x3045e5807d060e 0x13c2554ca731032 0xbdc5d884af0a16) (w 0x91c0c588190186 0x95455480a30182 0x14c13e857e8147 0x32444082450236))) (q (q (w 0x91604f8bb68187 0x2ebc01382550186 0x15fe2918bbc8187 0x29cc55480a30185) (w 0x148c19540c38182 0x4b440cc49506f2 0x30c3a7870908ce 0x9c55480a3060e)) (q (w 0x22f2051c0c114e6 0x1e42061c7c70a3e 0x220646283cb05f2 0x5242d181611771) (w 0x22f612a80c10192 0x30c23388810116 0x235a539c5bb04aa 0x9540b080510172))))) (q (q (q (q (w 0x29cc554c0230b46 0x2eec2098b9c94e7 0x1f5c3e4879908ce 0x16ec2d18a730f7e) (w 0xbc426c4a738146 0x29ce03e8a7295e7 0x22c4628bd30f79 0x119c12a8027117a)) (q (w 0x9c03e85bb0186 0x30e0518a7304aa 0x16ec539c1d50e69 0x22c55488bc975b) (w 0x22065d684671102 0x1efc3e489210f31 0x6ea3e4c5bb1102 0x8fc291888191fa))) (q (q (w 0x168c12a88bd02c2 0x1f406187c9004e 0x2f5454d40c38146 0x28c2dd825506e2) (w 0x16ec5cb423f8186 0x2e6c287833e86e3 0xdc4233826f0e22 0x1d3a3e4cbaf04aa)) (q (w 0x1f262dd87c91202 0xca617685210651 0x8fc3e48027172a 0x28c2dd83070182) (w 0x9c194423f8186 0x30c1b880a28653 0x124c2098bd686e3 0x9c12a80c90236)))) (q (q (q (w 0x9bc3888027048a 0x954285833f05f2 0x2062122cbaf08ce 0x1c24480812d004e) (w 0x3041b88467048a 0x28c2dd83070b46 0x2f2a051c23f0186 0x8c5b340c38b72)) (q (w 0x16e412a81dd0226 0x1db2051c0a3033a 0x9542338bcf10ea 0x8fe04f8bc283bb) (w 0x32444181091785 0x1db411f802704aa 0x2eac3ba8467179e 0x30612a80c10ef6))) (q (q (w 0x304061c0c31315 0x230a051c2550146 0x2f2405180c183aa 0x2f0c3b6423f8146) (w 0x119c0ee8bcf013e 0x1dec12a8bab0eea 0x8fc0618743110e 0x1cda051c2550146)) (q (w 0x77605180c383aa 0x77438d826f0eed 0x20a2051c0a30ea2 0x9545e741dd84aa) (w 0x1f84051423f88ce 0x1802051cb8d04aa 0x17d4277424589d6 0xb64396433f8b42)))))))) (q (q (q (q (q (q (q (w 0x266c0f643718e72 0xdbc4b745f59452 0x226c30085c7144e 0x107c35047c9949a) (w 0x171c2e48a550d12 0x2e04451836b05fa 0x140a40cc3bd16fe 0x64243ac5610316)) (q (w 0x1a4c2fe81e90cce 0x10542ca84b1168e 0x134c48f84cf069e 0x156419e44cf85b2) (w 0x194c001809a917b 0x28fc32386390bea 0xd141d8400395f2 0x25be2df85fc9203))) (q (q (w 0x262e2498ba50921 0x133a52acbb50ef9 0x17445bd44cf90aa 0x44009823a9537) (w 0xd9e09183669553 0x14fa5aec43d16b9 0x215416e8a2f945e 0x22545864b8d91de)) (q (w 0x1a6244ac9b51142 0x124c1d8834506ce 0x2e740f484130922 0x165c2e385c9046a) (w 0x17fc44d86010b7e 0x17cc56e43678506 0x158c5c645f38b8e 0xb6416e85f30bfa)))) (q (q (q (w 0x12bc285846310aa 0x18041b78366936b 0x1fda1b3c2831552 0x127411a4add80ba) (w 0x2b74586c1e303ca 0x108452a4b8d88d6 0x150c4cf4a558826 0x11042a18a1c974b)) (q (w 0x2eb62f58b430bd2 0x29f25d7c10f01a9 0x8742d08b5b031a 0xe5c1cd809a976f) (w 0x28be1a48a2e9773 0x1164363837d0c79 0x7a4275837d8ad2 0x1fa41e28601092a))) (q (q (w 0x165c2e385c9046a 0x119c1418a4d0b32 0x2eee25e88388d8f 0x2ebe1338baf04d9) (w 0x277e3c585c113bd 0x2dec0e1843d175d 0xffa5dec7290ba2 0x25c435143ff873a)) (q (w 0x2f0e03e888692e3 0x9bc38583c30e4d 0x2f16051875b0bba 0x28c5e288730e81) (w 0x133e28884ce978b 0x63449586db0005 0x14645568b168007 0xc39d85b71562))))) (q (q (q (q (w 0x62c39786d30e52 0x91440c46db877a 0x1cd418484671702 0x2ddc39d424587e2) (w 0x26c32a864b031a 0x104c22a899b15f2 0x29641b38b9d08d6 0x1b4c39585d116b6)) (q (w 0x1ca413787070e5e 0x15ec2814aad8e5a 0x17b42f583cd0a32 0x1cec1d484411636) (w 0x2ab439c80030db6 0x1cbc36985d114b2 0xef40c5826f0e0e 0x1ca41418b5b048a))) (q (q (w 0x2d6c12283e70e5a 0x2f1405687290506 0x91616c84ce8007 0x2a12001c0030e65) (w 0x17d432846db8a3e 0x28fc1db809b001a 0x2aa436d84131336 0xa0c2ac8185100e)) (q (w 0x239c04d45f594b2 0x7f433789be91cf 0x28fc52682b70b8e 0xf401b846b0246) (w 0x48e1418aa911ce 0x7f61b7836d0c01 0x2e52337c2830246 0x17740b888e78786)))) (q (q (q (w 0xb644734a858446 0x27c4337839b076a 0x19be52c8223015a 0x2a1433783c30e21) (w 0x2b413785f5100e 0xef45e280030bba 0x119c1b3466f87ce 0x4d404b43678bea)) (q (w 0x25e36388190fd2 0x1774473c3c3172d 0x201c54280970446 0x2b45bf81fd06ce) (w 0xa0c10e890b0006 0x19bc1f88309178a 0xd9e25b88b0812f 0x1b6c2208455131e))) (q (q (w 0x264a337c559030a 0x19bc386886105a6 0x171c4df490b8ab2 0xf401b8a3f15b6) (w 0x18d40f686550136 0xf0c3864adb8c76 0x242c3bc892516ef 0xf9c3b6822702de)) (q (w 0x2dda485c21d0bba 0x25c485877513b6 0x25e0018bc50bba 0x1dcc13783c30e2d) (w 0xe2ee8003012e 0x17f432a81e90c95 0x7f41d985971772 0x195612d8828812f)))))) (q (q (q (q (q (w 0xc485c8730e49 0x226c275823496ef 0x119c40c8b810c02 0xd9c4e74bb98506) (w 0x61436d844108aa 0x17741e143678ab2 0x125a5e5cb771793 0x108c41d82b7171a)) (q (w 0xc5e58709025a 0x2f1414181fd1552 0x2f2e12d88b6971b 0x1d0a5bbcb77171a) (w 0x2ddc5c6c85b0fc2 0x21cc3a64b778006 0xe0018b7717af 0x290426781710245))) (q (q (w 0x1ce41b8872b0e5a 0xa0c0fe8a59155a 0x2c5c48e88f88247 0x1794209844108aa) (w 0x1c1c2e88bc1173a 0x4d42f98a00899f 0x2544fa8bb70b42 0x12bc52d8adb0736)) (q (w 0x174444a873b0a16 0xc2426787390e56 0x87400180ad0246 0xa0c0fe8aa904de) (w 0xef45e28a590116 0x48e5428806812b 0x4d415b805d092d 0x28a44cd8ada899f)))) (q (q (q (w 0xa0c0fe8a591552 0x16ac2df89708bcb 0x17942098b9116f6 0x2b404a85f50246) (w 0xef45e282830006 0xbe40f487c88007 0x1fa45c08601026a 0x2aa423386c71772)) (q (w 0x1cd204ac28303fa 0xc5bf809511ce 0xa0c2ee80a316b6 0x78c56e4003978a) (w 0x125c0f28adc8247 0x11ac5bc4135856e 0x8d404b82368bcb 0x119c04a8a80812f))) (q (q (w 0x48c24b40958506 0x179404b4123856e 0x17ce1418097899e 0x1c222fac6d5128a) (w 0x1c942fa84231792 0xe5e280ad0006 0x25e1418aa9012d 0x26fa001c8730005)) (q (w 0x16842e382790cf2 0x266c5208807098a 0x1de452d8adb0736 0x1dbc2ee870d0cde) (w 0x1ca410e86d90ed6 0x21840068ada8beb 0x17d4211899b100e 0x1b643b5876f015a))))) (q (q (q (q (w 0x19ac0c845f58d46 0x171c0f4898b137e 0x228c04c860109d6 0x17d423389db1702) (w 0x1dbc05688890d46 0x24e22fac6d90ed6 0x158c295466f8a16 0x9f442787288a57)) (q (w 0xc5e285f50d8f 0x1cca001c003171a 0x1d3413787170786 0xc3b988730bba) (w 0x9c403d87408007 0x1c1c03d88c28beb 0x1fa60ea87088f93 0x213e38681d51151))) (q (q (w 0x251404b4895971a 0x239e21180ad012f 0x1da249cc2751719 0x9cc38545f58bea) (w 0x17d63ad87690bea 0x1c1a4a2c07b0e41 0x754443498b80f6 0x10842cf85f29403)) (q (w 0x28043f489451296 0xa0c0568aa90f92 0x17ce2fa88e70bea 0x17cc3be89391129) (w 0x1d32051c0030146 0x9cc38b827100f6 0xc05187730f82 0x28e2298a9a8007)))) (q (q (q (w 0x1524027c20d009d 0x17445bd87af0ee2 0xc137807d0e0e 0xbce1798a7e8be7) (w 0x273c2a481c7009d 0x1c945d1843d089e 0xc2f9807f0ba2 0x17ce0018bc3009f)) (q (w 0x1d5c139807d0e11 0x1fc001804f0be6 0x18ec326404f8006 0x17d628888e28be7) (w 0x13c001807d1779 0x13c00187431786 0x30c38d400390e6 0x1ddc31dc26f009f))) (q (q (w 0x1d4244ac0030f93 0xc44a88e790e6 0x17741e1873e8007 0xc3bf826f0e46) (w 0x24e64398758912b 0x24e244ac003112a 0xe00188950f66 0x1ece00889270d9d)) (q (w 0xb3c16583b50f05 0x172423185fe859f 0x12dc0b788b08f07 0x138225bcb17128e) (w 0x156428f8185123a 0x2e7422a8441096e 0x1c4f344b78ba2 0x2d449389470766))))))) (q (q (q (q (q (q (w 0x2f2437488958266 0x76a458c5e50006 0x110450e81c30a92 0x82c0158b7b08aa) (w 0x22c4399801b10a2 0x1d8a0b0c5d102c2 0x17940b086ed112a 0x296c56d41618006)) (q (w 0x214610e8a2b0dfe 0x48e2f28a2b0245 0x266c04a84b710a1 0x296409181330df2) (w 0x584116828316b6 0x48e00182cf0f66 0x17440018b7b0dd1 0x27a454f41618826))) (q (q (w 0x19043288021006e 0x25341da82e103da 0x1a8201bc59f043e 0x131432085a10b8e) (w 0x12de4a683b50042 0x12dc2cb8ad913cd 0x27e449380b511ca 0x21461138a5b0266)) (q (w 0x131454f85f70b41 0xa1c4f383b5096e 0xdc52d822710a2 0x4cc4fc8927016a) (w 0x12545c089d4896f 0x1a041728313061a 0x240f6862b0ca2 0x17de2cf821f076a)))) (q (q (q (w 0x58425b83c30e71 0x2e7420a841f0bba 0x202a1e1c4130ba2 0x239440381e3000e) (w 0x58409980b5056e 0xa0c5ad8a5903fa 0x156436d41618786 0x2a6c39943c3830a)) (q (w 0x1ecc091841302c2 0x2ec2091c003059e 0x1c4441183f315d6 0x164189845f172e) (w 0xedc00383950b2e 0xecc24b84931266 0x2d438985e5128e 0x1c5c493808b0266))) (q (q (w 0x78c40541618446 0xadc4728a5b0c57 0x12dc141821d16b6 0x104c20f83c3172a) (w 0x2d449383b902c2 0x1c5c38987070266 0x1ecc13781230dce 0x48e0018223059e)) (q (w 0x11c201bc0370bed 0x1ac44e985ff023e 0x1bf40ff80530c62 0x1b843c387a70006) (w 0x1cdc137871b0ba2 0x23c4f68a4c82c3 0x340b0876714b2 0x24cc1db85970732))))) (q (q (q (q (w 0x1e1c4cd89470766 0x58600186fd0dc2 0x274c21983fd0bfd 0x14c17086b90d52) (w 0x167c0ff89f5076a 0x201c11387670b32 0x1c6c37087870f4e 0x82c2a988108787)) (q (w 0x82e0b785d103fe 0x17de05a8a7b056d 0x18042cb85c71409 0x4bc40581e90bfa) (w 0x2d6c52c818b0bee 0x82c12f87670506 0x1f3c1e1816f02e2 0x1cdc0b08413173a))) (q (q (w 0x1774111826f0e36 0x1bf42e887870f4e 0x48e09187bb0006 0x8209ac1350bf9) (w 0xda0b0c1ed0c82 0x201c4a38227083e 0xde09980b5124e 0xecc2f285970269)) (q (w 0x1e84408420b8266 0x24421e1c7d903fe 0x1f641e18acb0ab6 0x7ec105841f096e) (w 0x1b943c582230a6a 0x1da40b789dd0f62 0x164411420b84e2 0x1c1db84970626)))) (q (q (q (w 0x274c32f81748787 0x2b2c2908b6a8ab7 0x7c0ff8bd90b52 0x12dc3ec855b00a6) (w 0xa1c14283c3083e 0x5bc4ee87690416 0x1b943d88037000e 0x4cc05a82710f16)) (q (w 0x14d4472862a8417 0x1c1058283046a 0x249c05a8037044a 0x1e2c37287b10266) (w 0x9c444388a90fa6 0x48c11180031192 0xeda01bc12316c2 0x100c22b412385ba))) (q (q (w 0x7162a481c48417 0xf0e31886a90865 0x82e2f58b430415 0xd662f383591175) (w 0x6da219c5d11759 0x204c0ff44b7802e 0x17de139871a8ab7 0x2792315ca9f0165)) (q (w 0x123c05a80af0012 0x226c45183b508d6 0x201c2cc859f043e 0x1b643b58947044e) (w 0x1dcc00186ef0eee 0x19cc13c4641806e 0x1dac06b89fa8ca3 0x1aa600685dd0db2)))))) (q (q (q (q (q (w 0xe0401086430d3d 0x2d402c89fd0626 0x1c32321c3b7092e 0x3432181290d52) (w 0x1bbc3bb83b71336 0x23435146a98006 0x156c339875b0c62 0x5c439482790aa6)) (q (w 0x1bbc2e88a550ef2 0x177436c876b0006 0x1ddc211870d02de 0xdc3b986410d52) (w 0x2c722adc0370d8e 0x190631e89a10d3e 0x1a7e3bb85810ef9 0x2bc41fc8305138d))) (q (q (w 0x234429385130a3a 0xd343bc80c509c2 0x1dd41ca82d30992 0x2a3c4ee894b076e) (w 0x1dac3b786910a6e 0x1ddc3b984210b82 0x156c3be869f02de 0xde00180370ee6)) (q (w 0x2bac16a82df13c5 0x130445d87011766 0x179436786f10dea 0x165c2ff83b705a6) (w 0x61c36d42d58766 0x2c142ff42df8a96 0x177447789b50a6e 0x67411a86ec869b)))) (q (q (q (w 0x1bcc38085070316 0x1bec48f89b50ac2 0xe5c37f85ff0bfa 0xecc16a859f0b2e) (w 0x1bc437a85dd099e 0x1bec40f86f285ab 0x12f43768095048a 0x1c041268519032e)) (q (w 0xb7c37f834d0fc2 0x1bc437a82d50826 0xb5612687e0848b 0x1bf412282830dda) (w 0x91600180370dd6 0x1c9216fc5510bdd 0xd9e48f875306ce 0x104c5da8b4d0ea5))) (q (q (w 0x165c130436786ce 0x15844e785fd11f2 0x2ed42c684550882 0x1ea2130c5230a96) (w 0x2ac44e744e18882 0x1d5427f85d109c2 0x1d3c1308753136a 0x125c22f846706f2)) (q (w 0x1d243a285dd0926 0x9863a882b703f6 0x141c068816704d9 0x1d542a1857b139e) (w 0xd3446685ed1562 0x17443a487450ea2 0x18042938a2e869b 0xee447789b5092a))))) (q (q (q (q (w 0x20641a6874e8a0f 0x104c5da87530a0e 0x1d243a285dd04c2 0x2542130c7470ea2) (w 0x9f45c7434d8a86 0x914099836704c2 0x190a130c0370ea2 0x218405a83678012)) (q (w 0x98438485078846 0xdc3a882450266 0x19142e3869484c3 0xe0434e869b0d42) (w 0x9ec33c86988ab7 0x1fda34ec5c70b92 0x28a434fc69d1406 0x7f406b85dd056e))) (q (q (w 0x125c1bd8af90bca 0x91409989ff006e 0x28a44fe855a8d53 0x125c2f283b903fa) (w 0x4cc4ff84cf0266 0x1caa354c2450d52 0x17742df869d16f6 0x1b1e47280b48b7f)) (q (w 0x17f423581e50fee 0x104c4ff85bf0bfe 0x4cc15b81fd083e 0x91435480d7006e) (w 0x1b6e4ad81b68d53 0x28a42cb89010d39 0x125c2f281fd026a 0xc4c2ad47a98266)))) (q (q (q (w 0x133c43089fd016a 0x28a43d485e5092e 0xee609983b903fa 0x104c2118a9b0e0d) (w 0x1aa42ee80370772 0x156e122813313fe 0x1aa6325867504f5 0x2d404e80591711)) (q (w 0x124c24b8467015e 0xa0c099899b13f2 0x4cc4ff855b050e 0x12c417247a9848a) (w 0x1d41cd85a1076a 0x2a7c0008467013a 0x2bc05a89bf003e 0x19e4341865313e2))) (q (q (w 0xa0c13d85bf0ce6 0x104c4fc86a9083e 0xa144ff87a90846 0x914099855b050e) (w 0x2d2000c0370bba 0x274493407580ae 0x27614189d30ca6 0xa1c4cd849308ce)) (q (w 0x125c591813313f2 0x2d213dc13313fe 0x7f434f428590b2 0x2d41b383b68ab7) (w 0x2bc1268a1086cf 0x23f40d945bf8b76 0x75438d41138226 0x1aa647286a68d3f)))))))))) (q (q (w 0x2522027c001009d 0x7a436646b38d66 0x8d447285fd08e2 0x1d9c141808f149a) (w 0x24cc2cf83991696 0x2dec20983b31292 0x2bc05a86e10f4e 0x1cdc238c5d1024e)) (w 0x41228261009e 0x3 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5152358504695070872769140565221412),(1,139653010686105),(2,2435204425252457201668),(12,53199119357137852752724021),(13,137451235827885),(16,1188989885118226436),(27,9371954912322101698613),(33,14942214005766452543494),(36,139103926198429),(38,31435871780660140518457367),(40,11678236816),(50,139103590695093),(51,8560190071292917219480),(52,1044950024864448657),(53,12819243169),(55,5192923331760982463072209833967816),(58,26940182568977),(60,382836206641291283),(67,77380661308244735987212448),(74,450648561273711394740486283319),(75,38386973855492675274727448),(77,10256777031044749778962),(78,172879561029765995751894428631037441605638),(81,139102516519069),(84,117658147291287),(96,138550545981505),(97,15033671776),(98,32947139744651717431099458),(99,1058470168857198756),(116,995364242830393397),(137,9076626847212990922888),(143,52231164649497),(145,55531511914573),(154,21103969127245360779339412009533030406),(155,1582186419313723367543556622385158),(157,1947304459941199242945950717706246),(158,95668317429913),(176,21763099804354644795244548),(178,16778567834),(190,129754520223917),(191,495453140528439334),(199,161631833538599),(200,161635054764071),(207,1108013067185733815),(226,1139539910153576612),(229,137454725636271),(232,828757450333339784),(233,68726725288021),(234,1417373),(238,125906363785369),(245,69827176415279),(246,1769950938648330244),(254,8523472958),(255,1126000523767685264),(256,869292046472790173),(261,77380587633860630587883676),(263,17114341546),(265,1153052360249286801),(287,55314001523069623900758089),(297,7121298996998213705881),(309,137454993924250),(317,38386973855492675274792985),(322,414377897109954565),(327,311984466314865308045613858822),(332,106115691372688),(336,140200686117008),(342,140200551833744),(343,140200685863069),(359,1736771),(362,1499317),(365,3837377684774920298501),(367,140754468700365),(369,11953868503918762827780),(370,11953940561512800755716),(371,11953940565911115702276),(375,1053968221517553861),(377,68916889258322026468835528),(381,179226167279687),(382,179227241021511),(383,179227241136199),(385,14362935495),(386,15436677319),(387,15436792007),(389,29319919527919614859747397),(400,74357129229059452648472713),(402,68725986992196),(404,8449581680389965529241),(411,14942340130748496445506),(412,1153060608667295901),(414,17181941996),(415,314468205850267247214774861862),(416,15705260236),(422,9335110974766774091947),(424,70126110225840184923570312),(425,8560284664479895593158),(426,1153052362061488304),(428,77380587633864480019611848),(435,436899747094331417),(440,1026930677746671685),(441,16980476124),(442,1144037465621479582),(443,572010484829167638),(446,151102985252886795056965713345359145844742),(448,1513254010118275088),(452,14499438109751106387972),(457,1008921229187940496),(465,14647120165776485146642),(476,21104009692064568340934676937311461382),(481,20604981276272197532594120831765889028),(489,999917878962077846),(491,74356907868128918665347224),(492,69827377856604),(505,8523395679382683590806),(511,4501428942933745917978),(513,14832853182),(519,117661972979867),(524,572010485097168925),(536,2150173130585465956269840052797468),(537,1153060607056126036),(556,33551602663466231138893870),(558,125909249663177),(560,53332421566534),(568,42041379074635767403669241711003148313),(569,12913288357382577635358),(579,1008928926708973726),(580,1144045712361414830),(581,1144036915530088606),(590,69826370846771),(591,9445881518899032973502),(601,1837526928929357923),(603,1044931881714614281),(605,15772475565),(615,436899745752399889),(624,1139532766214021277),(636,9445881507354093740233),(638,140750441865392),(639,129208120172745),(640,9408947490659057287334),(641,1071984270166769830),(643,436895895246839833),(653,97318457319579),(661,38387896264766051968630826),(666,76168968148188647481917488),(670,486445941139071012),(672,1135037413594972284),(685,172884046971397962338405818104344674959366),(692,1648378493627318318),(693,1648386740300103726),(699,1144045712696983726),(703,972888033719361672),(704,563003285439946788),(706,9408947490108898730150),(708,9445881513402145972425),(735,7932955736241768497177),(754,572010485164548127),(755,1153060609606852828),(761,222855202075917003446466691076),(762,499958389288804420),(763,1008892086827352129),(775,1153061708313116862),(776,7674638256168789745804),(789,3579091706258489786385),(790,14352044320389790793794),(791,8781690615065086386346),(792,1787965337157812228),(793,1581237),(794,1805979735667294212),(795,14794766178158820032578),(796,14610172612439680614406),(797,123151745294389),(798,15089787958356128956422),(800,1416241615949024671113285869504796097314422790),(801,3579082728196762968068),(802,14351918195407746891782),(803,14462598659850004201478),(804,4460688068078809726915169061851819083729092626),(805,14794640053176776130566),(806,15052948535398095282194),(807,47832447057945),(808,217711624323100),(809,3252503),(810,15369412761),(812,3350811),(813,69827175915551),(815,3252517),(816,3285285),(817,1472713363241877508),(818,3350821),(819,3252519),(821,3350823),(822,7010591510957521068184),(823,60480052568134),(824,3219773),(828,3350845),(829,869299193298288793),(830,3350847),(831,1148545461281874073),(833,3252549),(835,3187015),(837,3252551),(838,224858449903644),(839,3837377677628564643910),(840,563017030879158357),(841,14610298737421724516418),(842,572024230066503727),(843,3187039),(844,15053020595190753755202),(846,314474251217145008018149507100),(847,123156912930844),(848,14499618272979467206722),(849,34088551882774),(850,14832853162),(851,2515256504055474295104290727002118),(852,168796006655774278669228028077543606263814),(854,17114259626),(855,14462679751585358856222),(857,20605528933519751054439308646318358556),(858,21103969149529793270989606748201992196),(860,14647012061241271173124),(861,423386199232012313),(865,8191327264458147430550),(866,13540261456164526620678),(867,292768062787231761),(868,999920078253867162),(869,12282339481),(870,12949965645805820968966),(877,8560081975006120378393),(881,564532698138107373520033136656),(891,463922444504809545),(906,1053962173263609884),(920,60453080175275388739715216),(933,118210252169369),(944,9335178530952758034464),(946,572024230066839646),(952,1139539363417989148),(960,1053963823134769180),(961,69825498669118),(964,51987721358538431929761808),(967,53332622811168),(976,130307496837220),(978,140204713017537),(982,8449622213886928822429),(983,1139532216055193628),(987,8191327264458348740791),(996,123158187999285),(1008,1507509),(1009,8449599696438547857609),(1010,1182071540700682063872091161532213784660279302),(1011,423386197889835030),(1012,98967656759324),(1013,9335106465120168443968),(1014,454914145604223049),(1015,1040432681274704008),(1016,1153027619291398207),(1017,123706736386205),(1018,106115086336028),(1019,2877912777171212042246),(1020,1153052362330136749),(1021,17114325136),(1022,1153052362061652113),(1023,127555698294920),(1024,262470492037476332790507159556),(1025,17614319690375003757726382730969661444),(1026,9445872506202757030113),(1027,3691421732),(1028,140754468946149),(1029,193138595433891991701994733572),(1030,47832447000584),(1031,1153027620231094448),(1034,9445746397716004733073),(1035,1044961022799421613),(1037,9408852908468805566609),(1038,123708011561121),(1040,563003286043754525),(1041,23576710020813959689478148),(1042,1153027620230914201),(1043,68725315903517),(1044,15369437365),(1045,9076798002144061595846),(1046,1044961020786090148),(1047,1139548160517644445),(1048,9076798002144061595798),(1049,122604070322286),(1050,572010485164728352),(1051,100065961246871),(1052,139104731545810),(1053,436900846606229533),(1054,9076770979996407218326),(1055,16778772653),(1056,1153060609606721693),(1057,1108003168359719064),(1058,2150158270771006118235229424582662),(1059,122610177507483),(1060,1153052362061512897),(1061,1153052362330144961),(1062,76472860116369143835926688),(1063,1135012663509032988),(1065,1022438076189417668),(1066,56631627382820),(1067,8560302678878136615048),(1069,101715093749812),(1070,125356473622628),(1071,8707908163813708046537),(1072,53332018757661),(1073,8449514106052710547592),(1074,1450048),(1075,869294245496012936),(1076,9408839395470833500310),(1077,8707908161613006905520),(1078,94568469995573),(1079,5839167556),(1080,140754468946093),(1081,1482905),(1082,1044962120431427623),(1083,12953460894),(1084,9445881521098324631742),(1085,8560190076241860485272),(1086,106115154436246),(1087,139104999973037),(1088,1044936279761076360),(1089,104465954168982),(1090,12953575568),(1091,138551351279669),(1092,34088551882790),(1093,619037425337775936796051751069),(1094,16980099226),(1095,1044936279626678336),(1096,110513268064392),(1097,8560320698774942449828),(1099,135252279746710),(1100,16845357180),(1101,69825297104947),(1102,16577446042),(1103,855785096552333462),(1104,8523368657784919367830),(1105,572024229395619902),(1106,128105184821300),(1107,1148557008704184513),(1108,138551351410741),(1109,1044936280767832200),(1110,1139538264174756013),(1111,1153060609605869661),(1113,129757943210148),(1114,468414498119122961),(1115,12349513901),(1116,1139538264443338925),(1117,139103724937412),(1118,140754468774061),(1119,137449759260816),(1120,9408979025751650787518),(1121,138550546104385),(1122,51682885672982),(1123,17114652882),(1125,1148553157191868560),(1126,1153060607593185332),(1127,1107991623554752662),(1129,9445872500153563455641),(1130,1139548708125474840),(1131,101167352111254),(1132,140750441873565),(1133,14832353435),(1134,1148553157259223190),(1135,16778772655),(1136,423386199433338905),(1137,499958389490360388),(1138,35738288791561),(1139,123155570753588),(1140,16778535071),(1141,106114617548954),(1142,106115624272032),(1143,59380540940324),(1144,140754468831325),(1145,1153027620230865041),(1146,1153051260939215024),(1147,9445881511203122495678),(1149,129208187396292),(1150,1450142),(1151,9408947490108898730137),(1153,110513267982481),(1154,140754468626603),(1155,137451906982042),(1156,140754468774052),(1157,11543978036),(1158,9076766459352336089241),(1159,10133700633),(1161,752158319288533062),(1162,141304223744096),(1163,135252682408119),(1164,55617081703874596701413527),(1165,1135033562820296757),(1167,55531511914569),(1168,55531176370249),(1169,468429892288585764),(1170,454916894383218717),(1171,53330676228118),(1172,436901396898586646),(1173,486445391383535689),(1174,50583374045252),(1175,12953493668),(1176,15369511093),(1177,6174728277),(1178,1108012514678341815),(1179,12282405028),(1181,15906726078),(1182,436899746758762521),(1183,106114751766686),(1184,463926292795432998),(1185,391847256133091353),(1187,50583239565348),(1188,8255144021),(1189,68725986992210),(1190,55531042127945),(1191,1148541614870241441),(1193,3837359656632313847816),(1194,30240126844950),(1195,140754468798693),(1196,106114550341789),(1198,140750441865373),(1199,1148545463832297670),(1200,8560194574893215695001),(1201,69827377741886),(1202,9445777922363506688176),(1203,11073413173),(1204,1892525),(1205,11812577420),(1206,17181941980),(1207,137997233012798),(1208,4990007617582793217391283436707893),(1209,140203236565190),(1210,8560262142083443769353),(1211,47834460635158),(1212,67626139820100),(1213,9445881489759491457184),(1214,7932969247590541803664),(1215,129208187396260),(1216,1153027619291398297),(1217,3800421132488084480025),(1218,463918596079820822),(1219,7121298997547969659037),(1220,131406605836410),(1221,99517346291740),(1222,547232368000786663275567980689),(1223,1053962173263904832),(1224,1107989974287311023),(1225,129757741613220),(1226,129757741613093),(1227,1153060607593283648),(1228,68726725247061),(1229,6174711827),(1230,1139541013557887076),(1231,139104127631578),(1232,2576128492272046993798200480104454),(1233,140754468700333),(1234,9445881510651823202480),(1235,7674750854956036792460),(1236,869299193969508512),(1237,1153027620231053345),(1238,463926291855884326),(1239,2576128491667288936085706539925510),(1240,140204242903215),(1241,30830265051100522454581254),(1243,5192881226988386567067845855559722),(1244,127558718357677),(1245,2576128492272047016320048250077190),(1246,15772139693),(1248,53332018872349),(1249,7121298996998213730457),(1250,128657961754837),(1252,1053962173263822902),(1253,1008892082800304153),(1254,10133643272),(1255,1053962173263806516),(1256,262470492148165809933201719312),(1259,204807),(1260,9445795942809799860400),(1261,53332153114653),(1262,6510305365),(1263,138546988474418),(1264,8523825231),(1269,6376087637),(1271,141304223498319),(1272,696387),(1273,12913153249393488076830),(1274,5704925261),(1275,59929558425677),(1276,6510207008),(1277,37479135666517004599214084),(1279,2147688455),(1280,138551351418933),(1283,35738288857105),(1284,35736074264598),(1285,34636764012569),(1286,106115154485412),(1287,118479416146543790589607942),(1289,1139548708125704244),(1290,16980484196),(1291,9445746397716005068960),(1292,9445746397716005101728),(1293,1139548708125802560),(1294,1053962173800874068),(1295,75565981279679744934830142),(1296,1135035763589218428),(1297,140202900938967),(1298,8449626689443103350869),(1299,12214222855),(1300,6174711875),(1301,6510313551),(1302,50583642480708),(1303,37480722275692617059123266),(1304,125906430894253),(1305,58337054090500026745225269),(1306,1153061708850094302),(1307,3837386685926659637270),(1308,486447590608248900),(1309,33551602663466231138893873),(1310,549493036313624595),(1311,53332488216599),(1312,5704810515),(1313,549500184615862322),(1314,127558718234797),(1315,3984965149814021595204),(1316,1153027619828375712),(1317,572024230268117079),(1318,572024229194113079),(1319,77078097811945552831226054),(1320,8560302678878136598664),(1321,100066363900055),(1323,38387305919409498479984711),(1324,571992890495377430),(1325,55528894382085),(1326,257522661147534504764930834436),(1327,140754468774108),(1328,1108012517295702182),(1329,8707908163813372436644),(1330,1153061705292906656),(1331,53328260309014),(1332,140754468831467),(1333,1153060609606770901),(1334,140754468692181),(1335,4058752127208774099017),(1336,109407715909654),(1337,14362583126),(1338,69826371108955),(1339,1126035162545316050),(1340,4058752127208035762198),(1342,2576170576490284032236265043787782),(1343,990910679707459780),(1345,51682885673030),(1347,139105000038620),(1348,68726725304412),(1349,752161617890566214),(1350,563003286043729945),(1352,139104126992412),(1353,21103644591356310488466182758950109190),(1354,4612172464368527310916),(1355,47833453846550),(1356,3800421132487614578713),(1357,16980345005),(1358,1153052360450842800),(1359,53332622319625),(1360,1153061709118496927),(1361,1148555359906701527),(1362,15504023725),(1363,9076798001594171465926),(1364,4161200135),(1365,112711553024157),(1367,1044941228570099876),(1369,17114833116),(1370,140204712976574),(1371,468430992672432175),(1372,1040432131048939656),(1373,25390246441303524050518020),(1374,968391031162069145),(1375,2048768509300306193827614299308036),(1376,828759099466383399),(1377,1044962122512498861),(1378,486445941139349572),(1379,1148557008569901229),(1380,391847256133115929),(1381,16845996156),(1382,138551350435869),(1383,127005942538390),(1384,40134322102277),(1385,8560194574893215678609),(1386,8560194574893215678617),(1387,1144045712898310318),(1388,572024229395415071),(1391,1153027619828457648),(1392,9335047913369357680668),(1393,130307430449349),(1394,140754468946013),(1395,122608365330554),(1396,12282405017),(1397,572024229798092847),(1398,16510361783),(1399,563003285104205849),(1400,69827377872990),(1401,71335183677961896250147016),(1402,262473817026211141840734928902),(1403,436900845800628241),(1405,135255904026855),(1406,140203772854416),(1407,135252279746735),(1408,121502813560905),(1409,1148557009979482332),(1411,83015275585544),(1412,1107991623554752678),(1413,127008962560183),(1414,571991241227903023),(1415,9372085528807870210174),(1416,1148555359436939479),(1417,436896996301971481),(1418,8560302670631463493768),(1419,128657491853484),(1420,139102986444973),(1421,999920078253867165),(1423,1135037412856406140),(1424,74356907868130567932788888),(1425,44532368613393),(1426,140754468946155),(1427,1153060609606770845),(1428,137453651869853),(1429,14698397853),(1430,121507108528181),(1431,30239120105491),(1432,140750441873568),(1433,77379554490086765215948960),(1434,140754468823260),(1435,140750441922720),(1436,486445941139349577),(1437,59380406591561),(1438,1925274),(1439,140754468741277),(1440,486445941139087396),(1441,140754468946125),(1442,968391031631978653),(1443,54429986775078),(1444,140754468642973),(1445,12282405037),(1447,3837341646082565283910),(1448,7084410011900531949695),(1449,1148541615004516551),(1450,8154415749262129758261),(1451,90716957892709),(1452,125907034874022),(1454,139103926198485),(1455,9334975834339407011985),(1457,140203236311206),(1458,1153061699789250623),(1459,1040432681274556552),(1460,4686035998007800537153),(1462,127004801482896),(1463,106114550341785),(1464,9445881510651353235601),(1465,999920078253891741),(1466,314473646127153998485709750338),(1469,139104999932077),(1470,14361993223),(1472,572010484829167686),(1473,94568469504053),(1474,1126035159525023894),(1475,1139536614974365860),(1477,9335119983066211582004),(1478,105563384447028),(1481,128656551944347),(1483,963869286773473345),(1484,6308945927),(1485,8486403079599613861916),(1486,139105000005852),(1487,314473646016451012196487979058),(1488,117656267792451),(1490,16980484314),(1491,8449581680390435315910),(1492,1144000075715321909),(1493,14429905049),(1494,9445872513898197000276),(1495,137453584597148),(1498,16980418780),(1501,139104731586770),(1503,116004785676358),(1507,138550545227805),(1509,12148121753),(1510,118209849516185),(1511,55617339782617703566205001),(1512,55617339782617703767531593),(1513,1031434827935965320),(1514,1031434827935965337),(1515,116558500888628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2402385,get4 s2402385 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2402385 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a72027c5e50269 0x17043c583b9083e 0x91629d85e2826b 0x1b9a130c5390bc5) (w 0x1796374827303aa 0x1d42ad47a98e06 0x4d42ff82b708d6 0x1ec41dc8423083e)) (q (w 0x1d609989ff0f16 0x13e2ff836d009d 0x27fc03a85c10842 0x1c8203ac7a90266) (w 0x9ec211813583aa 0xa1c04e427b8e7a 0x4cc24b8b231336 0x10842e089e116d2))) (q (q (w 0x1ea409989ff04f6 0xc01b800100ea 0x1b9c0ea86e88003 0x7640e0848880eb) (w 0x6242a788170b1a 0xacc1d68000813b 0x5bc11540018be2 0x1792143c00104f7)) (q (w 0xee62f882b30006 0x122639381d50e15 0x9cc14187b3849a 0x4cc4ff804f050e) (w 0xa1e21085c10772 0x26f45558b2b139d 0x9f413988c30e12 0xa1c2ee800102de)))) (q (q (q (w 0xacc2f883ad006e 0x1bac36a8133009e 0xc2e08421050e 0x17c415983ad006e) (w 0xc12686ec850f 0x9343b443b98566 0x204e09986429023 0x1c2c2a8893b1725)) (q (w 0x204c20984230bda 0x174412680b5000e 0xee40998811111a 0xa1c13d828304fa) (w 0x13a13dc5f10002 0x4b4211804f9292 0xacc2f880030d9e 0x9a40f7826c8773))) (q (q (w 0xd0427080d11116 0x17442f685510a86 0x25437d80970826 0x1bc43f0824d0dda) (w 0xa1c38183b90dce 0xacc2f8800304f6 0x17fc235855a812b 0x13c211841f0d3a)) (q (w 0x4cc15b80b511ca 0x27fc027c1fd13e2 0xa1c13d80950266 0x17c415983ad006e) (w 0x8631f8020812b 0x3440ff8b5f139d 0x2c40940978ba2 0x4cc21180df10c2))))) (q (q (q (q (w 0x9a44de80968017 0x2c38487250ba2 0x1d042e882690196 0x40b7827d0506) (w 0xc37582870eae 0x17c415983ad006e 0x1bac36a804f012a 0xdc0018287012a)) (q (w 0x62f882b3075a 0x17da005c1811165 0x13e000873703aa 0x1a7a04ac1e50fed) (w 0x1cdc02787d308e2 0xdc3a880030dfa 0x42f882b3075a 0x13e2dc89348003))) (q (q (w 0x25e01385231629 0x1c7206fc3970ded 0x148c42b41ff80f6 0xe601c813884f7) (w 0x136209cc38505e1 0x188428f854b100a 0x23f45698050850f 0x6640da42f18a46)) (q (w 0xee629188fd05e2 0x11c65658b291441 0x132a26cc7f301dd 0x273a270c2cb05a2) (w 0x25b45a185490872 0x152639285d1067a 0x2d0c2a38439162d 0x1c522adc5e90bd6)))) (q (q (q (w 0x10e41a0463f8872 0x2d0c34fc5430d3b 0x1744367c5e90bd6 0x11242ae85ee8de3) (w 0x17342e787148df7 0x156e2e8855a9027 0xcf22abc557162d 0x16ec48648178aa6)) (q (w 0x91621582449033 0x171c2e485970d65 0x1f8436587248d67 0x1c1a40fc07504aa) (w 0x8c0d94851916e 0x216625a88b890af 0x2c7a2a0c54b0a81 0x13043d0488b8aa6))) (q (q (w 0x67e2dc819e8f43 0x2b0a44ac5b511b9 0x186c2c448b18a2a 0x15fe012857e8b13) (w 0x2992459c0151365 0x16cc2c248b98c3a 0x10ce5a484328b0b 0x2afa464c5b311fd)) (q (w 0xda451742d185a2 0x23761278bcc91a3 0x156a378c6210de1 0xdbc1be455b917a) (w 0x1ace2e086b286fb 0x19023f2c9f90fc9 0x188c4ab46419456 0x232e2da88ca91f3)))))) (q (q (q (q (q (w 0x8da28ac51510b1 0x3ee07e80fb1136 0x3d432d8599046d 0x3f624e894281eb) (w 0x12762dc819d0491 0x166600a801309e1 0x1e5a42ccae90f51 0x23523cbc50f0a16)) (q (w 0x154c19c45518aa2 0x179e31085e691ff 0x8ea456c5231159 0x21d604980fd10ea) (w 0x24061fe839d0789 0x250a486c39d078d 0x3c18c4911952e 0xb4c53f400f802a))) (q (q (w 0x24460498910802b 0x24da48ec5db05dd 0x17345ae4935830e 0x24e6298826c926f) (w 0xd02039c073015d 0x25461dd894585d2 0x256e2e88ae50925 0x8d411b818d1015)) (q (w 0xa0c42c87689367 0x9cc111881e90b3 0x21cc376481f90b2 0x1c9240fc283103e) (w 0x1abc5ba48598fd2 0x2162357c9e10d42 0x280442cc75704e6 0xacc40f89b59186)))) (q (q (q (w 0x26f601388aa903f 0xacc00180010df1 0x207c37889bf8be2 0x267c5958706903f) (w 0x271e59a85ef0aa6 0x18fa469c62111a5 0x2d0c2f589d38a86 0x23fc39649d58bd2)) (q (w 0x18fa47fc6210e22 0x1bec0e285ef0672 0x17bc20983b68673 0x188416c8b3b0a6e) (w 0x1abc01e84588c7f 0x26fc37887a8807b 0x17ac2a885ee8f53 0x197401c82b68aa3))) (q (q (w 0x11bc31b8a3b08b2 0x28b201cc1fd08da 0xe401e465d8836 0x178427040398bfa) (w 0x238c32e80391452 0x17f4122896305b2 0x1ec3a340398b82 0x9bc3ab403d8e22)) (q (w 0x1976139873d1796 0x24ac4f1c5e1076d 0x834392492b85b2 0x5bc0dc81b704b6) (w 0xb4c27888550316 0x9c13d8b1505ee 0x24ac01e83ef0a46 0x1c1a0dcc271095e))))) (q (q (q (q (w 0x148c12d807b1156 0xf413dc859004e 0x9c424681b90072 0xf4138827a8073) (w 0xe613880390a22 0xe401ec1350e79 0x207c3d489bf0cba 0x4d621c89648073)) (q (w 0x247c3a3838b1159 0x21cc39288cd0826 0x1ea44df826f0c42 0xbd404b41b98072) (w 0x1c1c37d863f11fe 0xe40dc87a90c42 0xe43108b3f137e 0x17341a04039937e))) (q (q (w 0x268c43f86fb0872 0x1ce413987d90c42 0x1d4a04bc039137e 0x6e637f827103fe) (w 0x188422689a30e71 0x25c38e81b90fb2 0x163201cc9bf0072 0x26f204bc38b0a46)) (q (w 0x2f5a0dcc25b0a46 0x7fe01c86f904de 0x1c5c13dc1d50e65 0xe601c81ff0c7f) (w 0x7fe2e784390bcd 0x2bca2f3c51d12ad 0x18842ad465d93b2 0x1174565455b8002)))) (q (q (q (w 0x7a4353481f8b52 0x34450f83b490b3 0x150440f82d30876 0x12e4005889309ba) (w 0x147c0c387690506 0x41d68721126a 0xed41ca8b1a8a83 0x178c1698b170826)) (q (w 0x2c51284dd0a9a 0x29344bf845f0972 0x934244851f030e 0x207e3f085c10e0e) (w 0x20b404e838b0271 0x207c0c4851f041a 0x42f883ad0a82 0x6dc0b381d8813b))) (q (q (w 0x5c28f8187041a 0x9cc05a87a10e7a 0x26d42ad809d024e 0x136204ec2b30ab6) (w 0x9f4595413983de 0x230a0c4c45f12c6 0x230c50085418fd2 0x18842a4455b8566)) (q (w 0xce23f4c0010a93 0x154c10685ef165a 0x2cfc38343398c42 0x156c3f486210672) (w 0x18844d143398002 0x9bc2a48bc68ab7 0x2ce219cc0010672 0x152628882d913c6))))))) (q (q (q (q (q (q (w 0xeb4042c0ad0109 0x47c04a47e983aa 0x207e1b883b4812b 0xd040e4844b09b1) (w 0x136659e8b2b04ca 0x8dc1f1859f103d 0x128c08c808b0156 0x9341418a4d08be)) (q (w 0xb4028822b0f66 0x9941a081c9070a 0x2cf40bc80011656 0x169c1d488428157) (w 0x11c02286c90562 0x1632019c0330682 0x8ac0b681ab034e 0x2442131c5a904c6))) (q (q (w 0xf8c193873505ee 0x14442f08b388563 0x1ce41b8872d076e 0xac400b880c864f) (w 0x1c9a158c3e30e6a 0x148c15888fd054a 0xd742518327012e 0x117c2b08033070a)) (q (w 0x2ac13e89630bfa 0x2b407580ed167a 0x27400085f10566 0x2ae3f485c10672) (w 0x3bc21d844b162d 0x17f42b0809700d6 0xc9c59e84d904fa 0x170404e80010156)))) (q (q (q (w 0x176449c40ab8fd2 0x16a40bc816c8f67 0x1fcc45f81c903e6 0x40a8833909b2) (w 0x1ecc2af836301de 0x2ac29b83d90826 0x157a055c7e9013a 0xca0f9c7b306c6)) (q (w 0x2cf42f8847115ce 0x8ec09788588067 0x117c08c808b015e 0x20441418a4d0bfa) (w 0x724028822b01e2 0x1ec435986e504ca 0x5e4000848d0f16 0x24c35740f18672))) (q (q (w 0x159c0f485650476 0x281c35341198bfa 0x14415287690232 0x27ac131826d03de) (w 0x17f42ff8561023e 0xe1401680f104fa 0x1acc0bc80330686 0xacc05680eb01da)) (q (w 0x1e2c3d88001091a 0x1fa40f980ab0dca 0x4e2016c09d0672 0x2b2c510826d0876) (w 0x2d40f086a88067 0x112c077811b0fe6 0x9f42ff811f0066 0xb43598b3d09b2))))) (q (q (q (q (w 0x2ac3d8878b0dca 0xee2016c001091a 0x2b8c1584033849a 0x117c2b084a3012e) (w 0x1c9c1418a4d0bfa 0x5e447e85230066 0x236c07083270716 0x27400083ad0b82)) (q (w 0xb439e80cf0672 0xb63f487070fd2 0xb40008621167d 0x25c31089d4812f) (w 0xb6000802d0ba2 0x156a04bc19302d9 0x204445b40ab889a 0x2542ff40eb8506))) (q (q (w 0xb8401040958bfa 0xed44fa862d05b2 0x2542cb85c70b92 0xce407582b711ca) (w 0x27c409380b513fe 0x1cf404e87d90f62 0x4378802d04e6 0x2d0c59f89d28043)) (q (w 0x18842e885e90bd6 0x256126866c805b 0x2764f085c10f61 0x1c6c38f8b110e31) (w 0x186c43c40eb8e46 0x1cd408cc5d701e3 0x238208fc73f0e6e 0x5ac2d7412f88be)))) (q (q (q (w 0x175c59582670756 0x1cfc0ea87228273 0x21120f0c5d70327 0x2e120f7c7850dbe) (w 0x1cb20f9c7270b6a 0x18c41f180b5003a 0x14c1c386390946 0x14cc58b844b00a2)) (q (w 0x16cc23d861303e2 0x27fc39b872b0e6a 0x32c1338079107e 0x193c13480cf1656) (w 0x9f415a827f0502 0xac60e4805084c7 0x9f413480e104c5 0x24c15a80ae84c7))) (q (q (w 0x9f438d80f10e32 0x7ca078c27304c6 0x9a408f83bd0152 0x3c401080ad107e) (w 0x20fc39f40f184fa 0x9f401080f1023f 0x3c6139802103c2 0x191c03c828503d9)) (q (w 0x1b4c210805100a6 0x9fc14088df0e56 0x33c06580f1056a 0x252078c27d04d2) (w 0x2b4078872702ce 0x20fc13e826904ce 0x243c44a409584fa 0x25441f870681e3)))))) (q (q (q (q (q (w 0x9cc0f0827d04e6 0x103442340958042 0x2a0c08c87a283c3 0x843da836b06da) (w 0x7ce09989f88233 0x9f408c82638f4e 0x23f44d34095812a 0xa1654187a28233)) (q (w 0x1e8c0f7432786d6 0x13bc18882fa83df 0x9c42a0431189ea 0x25604a85dd04e6) (w 0x2df219cc0f71415 0xdb41934343877a 0x4442068486864f 0x17a434f8ab28223))) (q (q (w 0x186c43c87cb1686 0x107c09143638bae 0x100c2a183408247 0x18545598b430bd2) (w 0x27fa1c3c5d70f96 0x1a721d5c6e10266 0x17a42f582670a62 0x107e3e586171686)) (q (w 0x16cc5a1849f08ad 0xe641d9444d9182 0x14c420189c888e3 0x99c5598b430bd2) (w 0x121e20989328807 0x13660498a090059 0x17ac2f4893b0091 0x17441d6820a8093)))) (q (q (q (w 0x1506099864e8a63 0x11042adc52d0681 0x182c2f58b430bd2 0x2d0c2ad85e88abf) (w 0x127e30585eb093e 0xe5440580090769 0x5ac02885af00a6 0x33c05780b50392)) (q (w 0x1da413f826704d2 0x2543c587b104fa 0x1d5c2d982b505aa 0x1b322adc0950f96) (w 0x20ec24b847300b2 0x9f41b1461393ba 0x184c05a4363812a 0x1b94010827f0502))) (q (q (w 0x9fe21180950f62 0x1f4c13f85bf0ed1 0x9f42ad872106c6 0x2543e58757056a) (w 0x193c3b4427f8bae 0x59c1244281812a 0x16d413382690152 0xad413e80ad0502)) (q (w 0x2a62eb827f077a 0x9fe2e888c1083d 0x2a42e886150abd 0x16cc1c3428184fa) (w 0xa0613e80950502 0x9f42e886150415 0x25413f8281075a 0x17aa105c0a904fa))))) (q (q (q (q (w 0x1854024427f889a 0x12605485d104fa 0x16d429884d90805 0x174413e8615093e) (w 0x126054820b0092 0x9f4159883f1151 0x122054c5d70092 0x2a42e888c10c76)) (q (w 0x267c478420b84fa 0x117c240856f0926 0x16cc30a860d0c16 0x2a42e8820b04fa) (w 0xa065398b968417 0xad402482230416 0x104c30a89c68417 0x2a413e826f1266))) (q (q (w 0x1cfa024c0490416 0x9f408f40a98aa6 0x8404a87df0ba2 0x2dec39f40498092) (w 0x112c50c40958ba2 0x47e304856f0682 0x82e50b83f50949 0x20521b1c5230ff9)) (q (w 0x90a08fc11f0876 0x1fcc08f42a7854e 0x182430685750ff6 0x744d9411f8bae) (w 0x11ec5994387803e 0x13e2201c61b0716 0x1214306441f8c36 0x2ce445783b6889b)))) (q (q (q (w 0x2672240c51105b2 0x135457144858a86 0xe1e1c380b4893f 0x148c43483a912c9) (w 0xe1c3cd841f07c6 0x49c0248a090116 0xe1e3c587b108f6 0x143c27782311411)) (q (w 0x127c51144d58b3a 0x942c98965065a 0x1e6c20f83e30a46 0xeb447e838709aa) (w 0x1f6c55185610556 0x21e43fd83911622 0xe3c47a43878bae 0xd8e3038362893f))) (q (q (w 0x129c252838d07e9 0x1366205848a89ab 0x21c227cc8b70e7d 0x11ec08f45318c2a) (w 0x1fcc40d87fa8ab7 0x156c1d681390552 0x1ecc20785ae8abf 0x23f42c7452f8a5e)) (q (w 0x11fc24c852f0b7f 0x10ec1a08a350ade 0xd8c08f452f8896 0xfd42ad81390ff6) (w 0x2b42ad852f0abe 0x884002411f875a 0x47e30d811e8273 0x16cc44e80e10415)))))))) (q (q (q (q (q (q (q (w 0x1fec3f984d48417 0x82e2d9820b0552 0x14c004830d02c1 0x14416680b110de) (w 0x33c0e4891100f2 0x181444e82670196 0xd0c470845f0416 0x24c02483ad015a)) (q (w 0x16d424485b30e6a 0x2cf41a040cb81ae 0x32c225843b01ce 0x1cf2065c11f03aa) (w 0x11ca073c7371296 0x1c41bc84950126 0x1fec07280e10d6e 0x78c133826d0c7a))) (q (q (w 0x167c2d7823502d6 0x23c00b80e7072a 0x2d44ee81fb00ae 0xeac13182b7124e) (w 0x843f0824d0e4e 0x15e39b81330092 0x16d439a85410e4d 0x75439b80570b66)) (q (w 0xd9a02bc0c10196 0x1429e40c18842 0xed40048388800b 0x8d4188859f0d12) (w 0x1fdc0f281e3168e 0x1c4c368870f01d6 0x2bc472808f0126 0xadc2468021016a)))) (q (q (q (w 0x1c72065c2730092 0x143c29b854f1672 0x3ac201871102fa 0x123438580930e32) (w 0x147c002871c81cf 0x6dc2f080090a12 0x88400b83b3076a 0x8dc058818b0b3e)) (q (w 0x1c3c10680e70476 0x1c1c0c1870b0da2 0x46c02480210e12 0x16139870b0196) (w 0x144e580c10e35 0x1c243838b4b04e6 0xe1c3e5400584e6 0x1430d87210126))) (q (q (w 0x282402b82b3110e 0x221c00287690e42 0x1f4a024c0570566 0x1c8409380490a0e) (w 0x15c1598887000a 0x1d5c12680f08093 0x1439081270092 0x175c1598057110e)) (q (w 0x1265d285e8800b 0x174455986150882 0x296c3214057800a 0x174430b86ce8197) (w 0x141c38340e7800a 0x15c2e885310e6e 0x1c92073c0e7000a 0xb44e540eb9706))))) (q (q (q (q (w 0x1402b80e7024e 0x14010873e800b 0x226443f402d83aa 0x1c8c13987df0e7e) (w 0x15e0108005005a 0x143ea81270a0d 0xb439180570042 0x18c2002c0050042)) (q (w 0xf74527402182e2 0x15e2e58b02805b 0x6d2073c43f162d 0x2e6c1e540f182f6) (w 0x5860ce8b62823f 0x1c62043c3dd010d 0x14399411f823e 0xe445b6858482f7))) (q (q (w 0x107c2508107060a 0xb451a89c5010e 0x11ec1d288690b66 0x204383402d87ba) (w 0x1cf4461817b04e6 0xdbc362856a810f 0x78e1a584ca82f7 0x13c20f2c24b0485)) (q (w 0x29da105c2f90a1e 0x5e4506424b8ba6 0x17fc13e826884c7 0x10d435586370b8e) (w 0x2c6c22f84930f1e 0x2e941fd83a701a2 0x1cbc39585d10bda 0x114c06b81330bba)))) (q (q (q (w 0x6540e842cd8e66 0xf1404c88b283a3 0x17645d74311878e 0x14642d885008687) (w 0xd9e0e6826686c7 0x16d412189030559 0xe1e47589588487 0xa9a1c4c0810dcd)) (q (w 0x28c37442a78b6a 0xeae13983888147 0x16ba21ac4670795 0x982225c5b7074a) (w 0x176448e42618b86 0x135623388e08913 0xf2a280c0370efd 0x24c4888a7916ca))) (q (q (w 0x14f60ea87288a5f 0xc0a2a0c16f111d 0x4c405943cd879a 0x11144b6455b803e) (w 0x294a2afc48d122a 0x3fc04d40b7816e 0x25b204dc239046a 0x55444240ff8c32)) (q (w 0xbd22c2c2c90582 0x2a24266435d86ba 0x92e2d8824a8c0b 0x14be28782f90a5d) (w 0x132c00681391365 0x4e628584af11de 0x10ca303c6230bd1 0xe1c07746138c42)))))) (q (q (q (q (q (w 0x1cec0ea871e8c2f 0x1c0234ec2750c77 0x20403d87bf000a 0x65442b88ca8d3f) (w 0xa6c43b46a784aa 0x18c2354c2c90586 0x108c49e46ab85c2 0x1ade2d9860a8d5f)) (q (w 0x18b423982890d29 0xb9434086970c8a 0x1640478009068a 0x252424986af0626) (w 0x2d4057886113ba 0x173459242e58846 0x173c2e6899e8627 0x100c4a7841e88e7))) (q (q (w 0x23c08e80ae8807 0xce407c87e6823b 0xf6207cc08f015e 0xfa45d3441f8a6e) (w 0x12c0af462d8716 0x105c2f14695808e 0x147442f45c58b8a 0x1abe1a784968d2f)) (q (w 0x1dec139869f0e3d 0x21fc39d469f8c66 0x1b1634f87db0ba2 0x1efc00085310fb9) (w 0x18cc3bd86c50d9b 0x1cec34f87db0ba2 0x17445bd873a8d8b 0x2eba367c69f0fb6)))) (q (q (q (w 0x114c1a0873b038e 0x1b14367843d089e 0x1a7e34f87db0ba2 0x17442a9882f0d99) (w 0x246c137871f0e76 0x1b16159869f0eaa 0x1b12366c3970fd9 0x38c0ed46c5891a)) (q (w 0x38e4ac83870382 0x1d52367c1d50e75 0xcf234ec69f0d3a 0x1a743ed854b0c46) (w 0x3c236fc6c50ef6 0xa4412940f1832a 0x1b7e36f87d684a7 0x1bc630e88f31195))) (q (q (w 0x148c2c88ad7093d 0x1f6a24fc38f008e 0x1dec311869d8d3a 0x205c39d47018d8a) (w 0x1c7e38f82750fb6 0x1c0434f875512b2 0x1a523c2c6c50ef6 0x97424687850d9e)) (q (w 0x2e9234ac6c50ef6 0x17ac367c5e9087a 0x16123c7c5d10f0b 0x1e3c3df47b384ba) (w 0x1b7c13a89250fb6 0x18ec380869f0eaa 0xabc24f88848c77 0x1e6446c8695058a))))) (q (q (q (q (w 0x1dec38082170c76 0x1d54380871f0d8a 0x86c442463b8d3e 0x1a7e01086928d2b) (w 0x6f6013825d0379 0x21f2194c3ed0651 0x24ea05fcb6f017e 0x21ac32e46c5852e)) (q (w 0x200a2a5c54b100a 0xedc238899b02e2 0x36c03c465d928e 0x16842e386b31002) (w 0x21fc3e846b3875e 0x18ee39d85d10c76 0x175c30681e104d1 0x161434a82c283c3))) (q (q (w 0x18ec34e469584ba 0x23c09080ae8c77 0x1b7e27582388d3b 0x1c06477800d0995) (w 0x14c2315c1310c55 0x9f44a1471f8b96 0x106e20d84708e77 0x1ada238c27d0581)) (q (w 0x16f235bc2970bae 0x144c31d45bd89c6 0x1d563f7863a8a27 0x15da182c4e30609) (w 0x138c183457789c6 0x12d625a863a860f 0x18ea27dc4fb0c75 0x141431d45718ae2)))) (q (q (q (w 0x140e281863a8a0b 0x18ea28bc5170c75 0x146431d45b98b72 0x16de2db863a8a33) (w 0x18ea2d8c5b10c75 0x12f431d419d833a 0x13de27b863a897b 0x18ea2b6c56d0c75)) (q (w 0xc0431d45738ae6 0x65e0cb863a8603 0x18ea0cdc19b0c75 0x257c31d477b9142) (w 0x1efe4d2863a8f33 0x18ea317c62f0c75 0x229c31d47d192e6 0x1f6e550863a8faf))) (q (q (w 0x18ea3eec8bb0c75 0x13fc31d47e9956a 0x1fb647b863a89ff 0x18ea3f7caa50c75) (w 0x25a431d47f394c2 0xfce1f9863a9007 0x18ea25dc4bb0c75 0x67c31d4805918e)) (q (w 0x2036458863a833f 0x18ea40ac8c90c75 0x2d9c31d45898b12 0x1fe63fc863a9037) (w 0x18ea40fcb710c75 0xd6431d482d959e 0x20ee5dd863a86b3 0x18ea28ac5150c75))))))) (q (q (q (q (q (q (w 0x13c31d48479616 0x215e57d863a809f 0x18ea24ec49d0c75 0x2ae431d485990ea) (w 0x47e271811e90bf 0x18ea0b0c1610c75 0x92c31d436386c6 0x112e225863a8497)) (q (w 0x183a24fc4e3093d 0xf42271c575053e 0x196c249463b87be 0x1fd43ad486988d6) (w 0x14447482be90e3 0x7545d74875910a 0x85430848798386 0x25e0e480968c23))) (q (q (w 0x13a43fc01f12a5 0x448a488f84aa 0x902000c7bb0fa6 0xaec43b8893813e) (w 0x188c3bb42bb84ba 0x1bc2000c7d30002 0x85c2c2429d853a 0x26dc3ca458584ba)) (q (w 0x6fc25882d90992 0x76432e83b71292 0x1cdc58c85530826 0x201c0b789090f9e) (w 0x85c37087870f4e 0x1b8644282688cbb 0x1d5412380171399 0x1d9a123c19d0b72)))) (q (q (q (w 0x1f4c10b865d09fa 0x251a000c7bb0002 0x43e444fd91e2 0x1c6c2e8882e8003) (w 0x1f4c39b855304de 0x24dc2f4465d8002 0x1bc631185531632 0x49440547558eee)) (q (w 0x1d52092c0b50162 0x600087d30cba 0x85c2a1856d0b15 0x1cda32ec5190c46) (w 0x2d744a840018002 0xb0c101851a8eab 0x174456f8291120e 0x1134028420384a2))) (q (q (w 0x18cc3a8444d8542 0x12e4032451b8002 0x43f0875080cb 0xf6c19083048f0f) (w 0x160c41b840d036e 0xdcc1368baf150e 0x5ac0b48b5d12da 0x16942d484bf097a)) (q (w 0x5f20b4c179074a 0xadc39b81fb0aa6 0x20e42d987d50506 0x9343b389cb02d2) (w 0x143dd83a50f0e 0x1d4428d87770dfa 0x1d4404087d30002 0x1bf400287bb0002))))) (q (q (q (q (w 0x2aca0b4c51b0eee 0x1f5448a83218d9e 0x1dea206c5d10fa6 0x1464281458387be) (w 0x15840c584eb0b4b 0x244407e823b05ee 0x1f4c20680930506 0x146c3bb80050f76)) (q (w 0x9343b381690f8a 0x1bf400087510f0e 0x5a400088e682d3 0x5a60a188768003) (w 0x24fc0e780cf0c2d 0x9744b041cf8402 0x240c14c804e8403 0xaba027c19d04a2))) (q (q (w 0x9c181440d92b2 0x146e12a81611036 0xd8e25e819706c5 0x5e40cb8519155d) (w 0x26c420681e08c2f 0x16e458441e18c3a 0x30c2fb8000881b 0x1b3e2918ad48bef)) (q (w 0x147c0ec81f10b15 0xf5a37ec1850a9e 0x1c6a3b3c5b70602 0x600080c304ea) (w 0x30e0838105113d 0x43a88183125d 0x62fb87770e6e 0x203a083c5d50899)))) (q (q (q (w 0x246443e444d8412 0xb022fbcb6f0332 0x4fc4ac893f0526 0x1774443471b9492) (w 0x1a7e34f80c48e6f 0x168229ec53d0e6d 0x9c429e43bf877e 0x9bc05186e68a7b)) (q (w 0xc3818705137e 0x1416640a38a7a 0x114c54d80010146 0x114c04a42cd806e) (w 0x28c00282cd0f86 0x2540ea873c812b 0x1ebc1a140958a7a 0x9bc54d843d0ee2))) (q (q (w 0x88c01b888701d6 0xde04a8ba9012a 0x1df204ac33915b1 0x28e01b853d0ba2) (w 0x1df40518b7b0e51 0xd0a051c0370a7a 0x10f43f587290386 0x1df428080a308a6)) (q (w 0x125a01bc53d006e 0x13b2051c37b084a 0x20a166c36b06de 0xce631683070f5a) (w 0x7f2280c0050f3e 0x234c389453d8506 0x18b6138826f0f62 0x85c43584d70379)))))) (q (q (q (q (q (w 0x9c528862d0ede 0x8020dec51f07de 0x218c3974201842e 0x83439744d7804e) (w 0x1c4a26bc4d70c5b 0x125408d8129055e 0x439bc36d06d2 0x7cc3b787b50dea)) (q (w 0x135e00084d70dea 0x1419384030edd 0x6f437a83390f3e 0xce611187b509ae) (w 0x23e43b78501006d 0xa201c2230dea 0x27420181bd0402 0x62c3c683390be2))) (q (q (w 0xdac16684f50a1e 0xb32001c51f06de 0xe00187ab0a16 0x1eac0dec51f12ad) (w 0x278219cc003095e 0x1ec2201c0030b2a 0x54c15744d7958e 0x2ac3d882710ede)) (q (w 0x9d426b876e8157 0x1cbc055871304de 0x12bc3d584030f6a 0x143cf40ab8006) (w 0x1a5c2a7872e89af 0xc25787ab095a 0x1ed430a833889eb 0x108424843398806)))) (q (q (q (w 0x13d43cf83390f62 0x2ac000836d06d2 0x19940ba82268673 0x124421082e70d0a) (w 0x24197836d06d2 0x1244209805682eb 0xc5418c81750f62 0x419c878d0a1e)) (q (w 0x1eac20187b50156 0xda4001859d095e 0xb32001c36d06d6 0x5d61e280ab8b36) (w 0xdac1b4850d0d1d 0x37403e871285cf 0xda4248833993f2 0x1084515440386da))) (q (q (w 0x13d43ee87b089eb 0x144434745018006 0xda428087ab0ccb 0x100c37a450186d6) (w 0x1c4c157876f03e6 0x1ed4280879f01ba 0x46c1b683690922 0xda418a40dd93f2)) (q (w 0x37606e82d306d6 0x1eac201c7ef0e5d 0x37600180dd0a22 0x27e4311827d1355) (w 0x85c280c09d03fa 0x123406e85f1006e 0xa1c0ff82ee81bb 0x1cba0ffc2170a96))))) (q (q (q (q (w 0xc5416c879f0de2 0x19740ff87ab0a22 0x27428c836b06d2 0x7fe00180dd0002) (w 0x1bd400286130105 0x9f41e287a30e96 0x1d7c4f081fd0b2e 0x27bc0ff876f0a7a)) (q (w 0xdb41b58223013a 0x183a0fec0dd0002 0x186c2b887ed16a6 0xb426b86f483ff) (w 0x142016c61b102a 0x140c2d4819b0fb6 0x1dbc01683030f32 0x186c3fe81ff0542))) (q (q (w 0x14640fe87b50ae2 0x37400083090006 0x1ed400187d6805b 0x294206ec02d0f1a) (w 0xfbc013858915c6 0x3743b780050dea 0x1e7c3da80030a2e 0x376016878d0abe)) (q (w 0x7f62db83010a09 0x16ac2e685cf0ea9 0x18940ac869483ff 0x135e4428266850f) (w 0x1cbc0e086fb1596 0x18942ee815b103a 0x85c09a884c8a0b 0x1e3428b85050716)))) (q (q (q (w 0x4d63128003005a 0xb43c68003009d 0x1e8c470879e809f 0x1d7c09a83e307d2) (w 0xdb414386f5009e 0x67a027c02d0f1a 0x165c1e287a30602 0x1dbc29e89e10ebe)) (q (w 0xdb41b580dd009e 0xc016878d0a2e 0x1f5c28087b4809f 0x4d6311858481bb) (w 0xb43c6800301b9 0x37610b804f0002 0xa1e3f482ab11f9 0x1fa430a881f0ff5))) (q (q (w 0x3740018037050e 0x13e016878d009e 0x13c06ec5150e5d 0x188401b404f8006) (w 0xd7c53140378c2a 0x15d435b8110850f 0x138c2eb814f0dc2 0xabc0a9861d12b2)) (q (w 0xabe1f480008223 0x20a9c1530001 0x188400043e98c3e 0x111622280008a03) (w 0x21f5c3eb0001 0x54400045058c4e 0x5360a6800082a3 0x2223c4470001))))))))) (q (q (q (q (q (q (q (q (w 0xe0c00045158c36 0x112622480008707 0x2221c4430001 0x11ec0004385870a) (w 0x11de23b800088f7 0x223cc4790001 0x11f4000447f88fe 0x126624c800088fb)) (q (w 0x224dc49b0001 0xe34000438b8716 0xe461c88000871b 0x21f7c3ef0001) (w 0xf9400043e387c6 0xf761ee800087cb 0x20acc1590001 0x10e40004437886e))) (q (q (w 0x10ee21d80008873 0x223ac4750001 0x5140004147828e 0x5060a08000828b) (w 0x20adc15b0001 0x12ac000415782ae 0x128625080008957 0x2252c4a50001)) (q (w 0x128c00044a7894e 0x625480008947 0xe4a1bac48d06e9 0x12341fb4393891a) (w 0x115e246845687ef 0xfe20afc48d02bd 0x12341f843f9891a 0x1236246862887e3)))) (q (q (q (w 0x2b8201bc623006d 0x147c4dc44a9888a 0x157e21f8b728a97 0x7fa271c61d09c5) (w 0x94435441ff855e 0x18460aa86108b13 0x802061c1090185 0x11408c41098a46)) (q (w 0x78614b81e08233 0x3d2100c25d0bed 0xacc51940f581ee 0xb9609482e481ef) (w 0x17de1f781590955 0x14443b85730b21 0x12ac085815b0c27 0x11142f5461b8942))) (q (q (w 0x188c189444583fe 0x188621c83408c3f 0xb7a312c5eb1686 0x18942e783410892) (w 0xb7a30fc6230c3e 0x173c1a084910826 0x18961b683690b9a 0x18942f584130921)) (q (w 0xdb430f83690c46 0xabc0f986f48c3f 0x7cc3b7462587da 0x185422246278c3e) (w 0x1fc3da86f50c4e 0x12f40cb81fc8c4f 0x189c3cf832703fb 0x12d40c08b86864f))))) (q (q (q (q (w 0x1dbc1d680050072 0x67c3b344b58c3e 0x189418083a500fe 0x1dbc19384b50f3e) (w 0x2efc2d746258c3e 0x1bd425e81f303fe 0x1dbc1b6836b00fe 0xc9c25a879f0c3e)) (q (w 0x1d7a0ffc6250f46 0x16c42dc87b50a7a 0x7fa193c61f0ede 0x1d220ffc3270a2e) (w 0x1b8a027c1ff009e 0x10401f803b01ba 0x37619a8333065e 0x1e7c2db83a51075))) (q (q (w 0xc541e282d903de 0xec1b6836b06d2 0xccc1978041007e 0x13c3c68511066a) (w 0x3764f0859701ba 0x7fe1b583690cc9 0x3743da85cb06b1 0x1e343cf81ff0dc6)) (q (w 0xcbc199803f009e 0x185419a803b0082 0x1ed2027c0dd0f6a 0x13c3c280dd0c2a) (w 0x13e06e87b50b96 0x93c3b780050de9 0x1bda06ec22b141a 0x1e8c055c36d0156)))) (q (q (q (w 0xe2c2c9422b8a1e 0xdb41b58174849f 0x2ae28780aa82eb 0x4b437a807b0e25) (w 0xc3a489f903e6 0x18cc3b74327809e 0x13c0018749064e 0xc9e22485ee809f)) (q (w 0x13c1acc4490c41 0x13c4f7896c896b 0x14f418984b48a7b 0x1282027c04f13de) (w 0x18ea036c4a500da 0x92c1a043138602 0xb4c1dd8443086e 0x12d604e87b48497))) (q (q (w 0x2ae055804f0fa2 0x1d7a0bac51102e9 0x27404987b502c2 0x1eac0b0c1750796) (w 0x1bd43c683030156 0xf741f582af0f46 0x2ae027836d06d6 0xc541ca824b0f69)) (q (w 0xdac1b483c5013a 0x14440bac04f06da 0x110c250424b8156 0x28d425a4315870a) (w 0x16dc17984370682 0xfc01d824b03de 0xcd4199832f0082 0x1eac055804f062a)))))) (q (q (q (q (q (w 0x183c25a41ef8f1a 0xd044b2856d00d6 0xe2c2508001086e 0x2ac18a81ef0a2e) (w 0x12bc166406b809e 0x1ac125c50b03df 0x13c04e406b8f56 0x23ec21b8340859b)) (q (w 0xe2c176851d0942 0x1ae03580ab062a 0x57402881c9041d 0x104403f8081020a) (w 0xe9c21b84a500da 0x16cc11541058baa 0x4141a08a350b62 0x2ac18a82cd0f6a))) (q (q (w 0xb43a4806b0f1a 0x13ca035c06b0f1a 0x19c0c581970a1e 0xc241b7836b00fe) (w 0x19e0168749030e 0x11dc04382ef0a95 0x1dbc37a809d0f6a 0x13c035825704b6)) (q (w 0xb43a4818712fe 0xb628f80670a3e 0x19e20084090775 0xd04221885308b9) (w 0xbb428e88fb00ce 0xb43c6409d855e 0x1efa016c06b013a 0x1ed423f81ef11fa)))) (q (q (q (w 0xb43d5838b059a 0x92c0ba409d80d6 0xb43d5809d0f1a 0x5843c6409d8f46) (w 0xfac15783cd0dea 0xdb41b587a3013a 0x1ac01687ab009e 0x11ec16687b4813b)) (q (w 0xc8a04ec06b013a 0x11d418084ff128a 0x140a055c38b055e 0xd02082c5910352) (w 0x15cc2b6805108f2 0xc8c19582e9020a 0xe2c157806b0afe 0xd0422184aa820b))) (q (q (w 0xc7c02880670216 0x96157806b004a 0x19e20584090b5d 0x13dc012832d128a) (w 0xabc03584fb0ae6 0xcb20b0c1050716 0x81423c8025128a 0x1ac0b0859111fa)) (q (w 0x96082838b055e 0x164447e847f0969 0x1e341c580250ada 0x27428485110a16) (w 0x1ac01687ab009e 0xb3428a87b4804b 0x28ac012c025005b 0x27619c802480d7))))) (q (q (q (q (w 0x940f987370edd 0x1aa012c2cd0f6a 0x9601286f5013a 0x1ec401284f50f3d) (w 0xb6016806b809e 0x27618083e30645 0x1eac01281ff0f3d 0x18b43df41058806)) (q (w 0x4143c684b5005a 0x1ac1c54105809e 0x19943c64105820a 0x1e7c1b58369020a) (w 0x41620187ab004a 0x1d2401280dd0f3d 0x206ec1050006 0xf4c01680b70716))) (q (q (w 0x1d2205bc0dd07c6 0x2dc082800302f2 0xc46e8748816f 0x56c00040dd820a) (w 0x6640f24161871a 0x1dbc0b0897d0532 0x93406e86f5000a 0xb4012879f0b76)) (q (w 0xf8c08280030e92 0xe0c0a3800081bb 0x17541ea8341014e 0x1ed430685ab0ba6) (w 0x3741f1802d059a 0xb1c0508876814f 0xf8c01381590192 0x1ed42d980a68143)))) (q (q (q (w 0x1d2412b80a1059a 0x28601681050006 0x58405082a10969 0x2861f1802d009e) (w 0xc3a486550071 0x1e7c00286f5020a 0x116c25040a7804a 0x288c26e82eb063a)) (q (w 0x61c290807b0972 0x2dc1f1802d009e 0x943cf80050dea 0x1ed408280030e92) (w 0xb6050876f014e 0x1b8a050c24b0209 0xfc01d80a1005a 0xcd4199832f0082))) (q (q (w 0x1432a86f4805b 0xb43c682e70dc6 0xccc01f80250f3e 0xcd401d8041065e) (w 0x28608280030e92 0xdbc1b58a8b16b1 0x1b8c28780030e92 0x943cf810505ce)) (q (w 0x1041978333007e 0x2843b783350076 0x12d2001c02d0f1a 0xa14027800308f6) (w 0xdac1b680250f3e 0x61c42e400380d6 0x1ba40028728804b 0xee28f8a44805b))))))) (q (q (q (q (q (q (w 0xfe2ce823109e1 0xc9a020c0d70105 0xc411404f8c46 0x286001863880d7) (w 0x1912053c0030d25 0xc02140b78006 0x37600186468087 0x18f2082c0030c95)) (q (w 0xc34c41758006 0x65e00186a0830f 0xcda0f2c0030c6d 0xc21841ef8006) (w 0x31600180c483e7 0x283a0ffc0031089 0xc09d42058006 0x83e001828e8277))) (q (q (w 0x1922115c00315e9 0xc09b42318006 0x92e00182d0826f 0x1fda142c00314f9) (w 0xc549428f8006 0xb4600189b2859b 0x2742173c0031001 0xc35942e98006)) (q (w 0xb9600182e485d7 0x49209cc0030271 0xc34f41258006 0x15602a813a8007) (w 0x112a18ec6310141 0x1a0c053431f897a 0xc4a196c2e3064f 0xb12189c5b7074a)))) (q (q (q (w 0x2aa197c15b0436 0x16dc180863b0a2e 0x51c30940ab874a 0xbd2199c50502b6) (w 0xccc04e84ab06a6 0xe2c28b83e30602 0xcd625485ea85eb 0x221219bc6c10ad1)) (q (w 0xce652482c102b6 0x18321a9c8fd0b21 0x93a1b4c5b308f6 0x151450e424f8a46) (w 0xe44000436b8aaa 0xdbe291858a86db 0x14219ac6150669 0x1c5a1c1c14702b6))) (q (q (w 0x75438b438d84e6 0x14c43e043cd84e6 0x9ee13d838c87a7 0x175c1e982970ee6) (w 0x1f021c6c5d7107e 0xf361e683d3902e 0xf343b982570e35 0x77c03088848807)) (q (w 0x95c0c1844d1492 0xf343b982110a6e 0x102e1f184a08813 0x95c19c842907b1) (w 0x84420187170812 0x1f0c1e6877307a6 0x83447a4339871a 0x146410681b4871b))))) (q (q (q (q (w 0xf360c1824d033a 0xb04161814710ed 0xa640ad8588828f 0xf4e02982d08587) (w 0x85c4b2440384fa 0xa6416044098a46 0x113610c849e8863 0xa5609f82950589)) (q (w 0x14219cc3390e65 0x143c537445b82a2 0x11e60f4817a88bb 0x4040f488e302f5) (w 0x25dc4a084ed116a 0xbe425782d901be 0x4062828a4881bf 0x127e3bf825709f1))) (q (q (w 0x12d64398705000a 0x2c3c21e81cd0685 0x73413987de839b 0x12d43e180810e46) (w 0x1376139877e839b 0x1f0c26e80810e45 0x7341b944b5896a 0x1f7c05486330efe)) (q (w 0x2a624f82b3096a 0x16ec14c899112f9 0x127e2b9862e839b 0xe2c0a683ef0955) (w 0x13760548758896b 0x22240c589670365 0x64a279c25d0046 0x674206419384ea)))) (q (q (q (w 0x1414425440d84a2 0x2bc02a80b089eb 0x149c0f489a080ab 0x258c2fe823500a6) (w 0xb0a27bc27d110a 0x141416042c38a0a 0x94410b82c30583 0x13e601b88bc8587)) (q (w 0xb1a27dc037102d 0x82a27fc50502b2 0x165c2cd88a30466 0xef418486f7023e) (w 0x1a2c19b411f88ce 0x165c2e383c505fa 0xcde23388a30c02 0x116228ec05b0921))) (q (q (w 0xcdc54f831b0696 0x158417b85030a12 0x13ac1be84910316 0x8d40f48597078a) (w 0x171c3f380991136 0x2aa41de8ba10c02 0xc6e23388a30b92 0xc6c02186690321)) (q (w 0x8d41e281e909d6 0x180444d80990b2e 0x119c55487e71146 0x8d632a88c28133) (w 0xc6e03f86330ddd 0x1bac3a383290ea5 0x4d437f43378e9a 0x142c41487790fb2)))))) (q (q (q (q (q (w 0x1486287850b066e 0x1f8412b825b0ddd 0x1bac09a87428a63 0x103a298c5310a7b) (w 0x99c0b585af0636 0xc6e29e85d1111a 0x103e04c82830a61 0x14c601b88170e51)) (q (w 0x4d437c86230f1d 0x264141840f0a62 0x16542738a4a881f 0xdc4ab877889cf) (w 0x4d44ab86fe8a7b 0x142c18d853d0c46 0x8cc273833f0a12 0x119c4628b81045e))) (q (q (w 0x16f404c828304fa 0xe5c2f8822d077a 0x13419f431b881e 0x166c27383c4809b) (w 0x13411c433f88ce 0x167c11783c6809b 0x165c2758a4a845f 0x8bc1e383cb0472)) (q (w 0x264233831b0126 0x292c2b085a48637 0x62c18d83c70b2e 0xbdc04c822f0472) (w 0xc6e23380930796 0x62c1198a710a05 0x140e28e8492881f 0x85c162811b12b5)))) (q (q (q (w 0xc4228ec6ef0c46 0x140c1cb83b10616 0xc6c09a851c8617 0x119c04c827d0506) (w 0xc442988b8c8623 0x9f4141831b0a3a 0x1c92188c4670132 0x292a18dc2ed101a)) (q (w 0x24c11783cb0dbe 0x119c1de8307066e 0xc443ab85c10132 0x107e209841e866f) (w 0xc241d683370635 0x216c476431b8982 0x2a0c28188b2866f 0x10841178b81173e))) (q (q (w 0xa241458467072e 0x190228ec5c10132 0x9841ec85030a76 0x24c03e86ea8a63) (w 0x158c28b840f0472 0xf2a29ec561045e 0x142c026823309d6 0x119c04c822f067e)) (q (w 0xa2429e84588a97 0x1094384854b0e8a 0x292c2988429082e 0x264144828b08ce) (w 0x1d3418d87530b82 0xc443ab83090a3a 0x7fa18dc7450daa 0x364293837b07fe))))) (q (q (q (q (w 0x208457b83d90922 0x3662e084670852 0xdec049890d03fd 0x140c2488527026e) (w 0xa0c23383d90926 0xffe04c82890516 0x158c11c8519081d 0xa0c09b81ff0126)) (q (w 0x1b543a282890516 0x1baa09bc561045e 0x46c09b8131066e 0x119c141874304fa) (w 0x3641ff8425082e 0x292c04c828b0512 0x1b5418d87470b82 0x4de18887570e8a))) (q (q (w 0xcde3a1814b066d 0x4dc19b864f0dd5 0x364384828304fa 0x292c04c828b0512) (w 0x1b5418d87470b82 0x4de18887570e8a 0x1dcc3bc84210d99 0xc443be80811052)) (q (w 0xce218dc0990506 0x96c37784d50102 0x17c4246870d0636 0x95c04c83110506) (w 0x364578431b8fc2 0x119c5cc83bd1742 0x36412b877c81b3 0x264144828b0506)))) (q (q (q (w 0x3663f0831b0622 0x139c1a282850b41 0xc2c1d885030922 0xa2c1cb84231506) (w 0x2e641de8ba10512 0xa162338099045e 0xcfc27284eb0099 0x8bc144828b1166)) (q (w 0x964290404d88ce 0xc1c278877d0e06 0xcc41a4837d07b2 0x1184119859b0702) (w 0xa0c0268435078a 0xef45d080d90622 0x124c0948491050a 0xa2428180b70d36))) (q (q (w 0xa2c23381371732 0x1fc3e040b78132 0x4a405b8af10e06 0xa1418884670926) (w 0x2c4c38140b7826e 0x2dc21487c100fe 0x2de09b8311050a 0xa1639080810f81)) (q (w 0x24c315804d0795 0x19c413b430b88ce 0x8e427582fd0d12 0xbf434580a68637) (w 0xf042d084e70a52 0x140c21284170636 0x4dc06c8283009a 0xef45d085c1016e)))))))) (q (q (q (q (q (q (q (w 0x119c5788099045e 0x3661c486f8809b 0x8be03d807f0e2d 0x364049804d0869) (w 0x4dc1888285045e 0x1ec381422f816e 0xc44541804d0e42 0x8bc4708137016e)) (q (w 0x13ac0c8404d88ce 0x10c2cb86691496 0x18ac4aa83c70796 0xa2c23387030126) (w 0x289c18880990512 0x2de026822d043a 0x2c4102801d03d9 0xf1c1cf862b0616))) (q (q (w 0x26403a809308ce 0x874513831113be 0x9d42338af1045a 0x18fa05bc04d016e) (w 0xc444ef83ff0842 0x2bc4116821d144e 0x8be026827508ce 0x52c142c25d11d9)) (q (w 0x8bc28e87730e2e 0x264141827d04ea 0xa12117c0b7009a 0x1c840a582fd84fa) (w 0x8bc3be87c113b6 0x2dc18880990506 0xc4417e877c845f 0xc2e05b80990506)))) (q (q (q (w 0x97428c819b0369 0x10d218dc16f040e 0x1e6c17c820b0466 0xc6c19f825d0d9e) (w 0x2dbc403816f040e 0xa0c3be80b7009a 0x82e18583110132 0x213c04c82fd016d)) (q (w 0x82c13a80990506 0x18ba119c04d0622 0x1bf40e087790a96 0x1c34454813d041a) (w 0x158413e85f1091a 0x119c13a823315e2 0x13418880b70416 0x1c7217ec0990506))) (q (q (w 0x47c2a587110652 0x9f41de862f060e 0x2dbc0e082070ac2 0x119c1178af10e0e) (w 0x2dc11982fd0296 0x13410582750132 0x2662e38a42809b 0x47e01b88170e0d)) (q (w 0x19ec13e84f31109 0x221c0ac87070412 0x1c3208fc04d023e 0x56415985051662) (w 0x47c384804d04b2 0x1fc5188038840f 0x1c34383825b015a 0x47e08f8709040e))))) (q (q (q (q (w 0x1c1a103c6330e19 0x3f411d84eb1006 0x24c10382831222 0x2cda07ec11f0dce) (w 0x1a340c342078a0a 0xa2c14480548413 0x3f43848a590d46 0x1b4408f86e70126)) (q (w 0x16f428c40fd809a 0x5ac0b38067036e 0x3bc02f816504da 0x129c24584d901a2) (w 0x81c14a88850722 0x111c2828153042e 0x17c41de804d00bf 0x45c2454067845a))) (q (q (w 0x3be19d8385094e 0xabc08fc38b0955 0x82e1c8888482d7 0x129c252838b07e9) (w 0xeb440480388467 0x5140284295800a 0xa4414242fd82ae 0x2b0205fc0bf0617)) (q (w 0xa6415f431b8046 0x6cc198c0230653 0xaee12a82bb0402 0x32401181a90651) (w 0x6645b78255017e 0x8f415f40bf8576 0x95404f887716de 0x2fe15d8199017e)))) (q (q (q (w 0x2fc2c481690401 0x5a62ca84ee817f 0x3ba0d4c51f0ea5 0x90201ac03506c2) (w 0x9540d180230532 0x4d43cd40ef817e 0x8060bb872c8347 0x11e453c42bb817e)) (q (w 0x8fc2064329946e 0xcde4c684aa847f 0x13fc28282990722 0x2fc0d7825502ee) (w 0x8fc1f5807d02b2 0x8fc0bb8734847f 0xc1455e82bb017e 0xa7439f423f881a))) (q (q (w 0x8fe11f80bf02ee 0x25741c880350c21 0x56427f85050532 0x1ee414e87c317a2) (w 0x103412a81771032 0x8fc05f81a5035e 0x224a01ac5230576 0x1ffc43b81a58536)) (q (w 0x58e05f825502c6 0x58a0d0c1a11385 0x2dbc0d04035806a 0x58e14880bf0332) (w 0xeb40bc82530111 0x9540d28877017e 0xcc201ac03502c6 0x6b412a80ef017a)))))) (q (q (q (q (q (w 0x90201ac0bf006a 0x3c447e809f054a 0x2f612a81950113 0x6d205fc20d0e59) (w 0x2fc396819502ee 0x1fc01c40bf84aa 0x8c465879d01df 0x3c601a876d015a)) (q (w 0x2a40ca85b50225 0x954056807f0072 0x147c07880350eda 0x268a054c179017e) (w 0x1cb43cd8453006e 0xe413782710e22 0x86446540f18f3a 0x1d1c10080f10d4e))) (q (q (w 0x2b405f851f0152 0x1dd2054c0350eda 0x3ba05fc03504de 0x2b405f874f03ba) (w 0x2fe01a87750f9a 0x3be05f807b0e31 0x1304078c07d0071 0x1f3401a8775015a)) (q (w 0x1f2a05fc0bf0e32 0x1dd4138873509f2 0x3bc3a780bf0f8e 0xe4403840bf806a) (w 0x44e0ca82a681df 0xa5205fc0bf04aa 0x2eac05f4163806e 0xfc45e98038817f)))) (q (q (q (w 0x14401180c900fa 0x235c152813d0eb2 0x2b436580eb112a 0x4f605f83bd04aa) (w 0x220a0bcc50b02fd 0x1d6209ec255027a 0x6863a685b506ee 0xc0c3a38985108d)) (q (w 0x2fc12a8bd5077a 0x143406f41a58116 0x954121851b0152 0x1d4c04f86d5077a) (w 0x1d6409e80bf034a 0x68412a89168153 0x37e09e80bf0116 0xe406f823d0151))) (q (q (w 0x1d3409e80ad034a 0x6cc2938b568153 0x232c02980230652 0x62c53c83cb08d2) (w 0x146c47e894105f2 0x1b541de82550e8e 0x1d4c09e809f0116 0x148c05f85090be2)) (q (w 0xcac0ca806881bf 0x1a6011825507da 0x25040c582190375 0x95418380690e8e) (w 0x1d4c05f80a9077a 0xef428d80698046 0x37c05f813d013e 0x2a415689168153))))) (q (q (q (q (w 0x2202054c2550b6a 0x67a06fc19904aa 0x9c181874717a2 0x2fc1de825501be) (w 0x223c5e888a481bf 0x95406f82a3033f 0x2a43ac813d013e 0x9f40cf40df817e)) (q (w 0x9541e385970bfe 0x1d64233813d0116 0x206a054c0bf0152 0x14401180a900d2) (w 0x4f404f825501be 0x1a428f80bc80d3 0x13040d480bc80d3 0x2f60e880ea8153))) (q (q (w 0x63c06fc66b030d 0xc5c2b3856305ae 0x2f3c23689ad09da 0x1d64257850d05f2) (w 0x2e43a388cb105a 0x8b400b80270046 0x1d4c3a280bf04aa 0x51405e40b98152)) (q (w 0x1a41f582550192 0x2f2064c0b900fa 0x1f405c80c9013e 0x1a428a409f84aa) (w 0x2b404f80390eb2 0x232c3ac40b98152 0x2a4056809f0072 0xcdc07684aa817b)))) (q (q (q (w 0x1c60ab802300e2 0x1c412a80bb112d 0x1d642da88fd0722 0x2a4056809f0072) (w 0x1a405e80450172 0x95402281d080d3 0x1a605e80690046 0x1042038c20d0d9d)) (q (w 0x19b444e409f821a 0x46205ccb090153 0xe0c16340bb871e 0x24c1d140bd8a0a) (w 0xe9c03740c980ee 0x155a037c43d0b9e 0x4541ba410d8a8e 0x466180877b1056))) (q (q (w 0x7f209ec2d50e49 0x185419041458a2e 0x113c58b419f8b96 0x2b4078873e8343) (w 0x44c111872901d6 0x3ae2608255027a 0x3ac39c82550111 0x65407587390a3e)) (q (w 0xdc2198b828113 0xb409e87291152 0xf7453f40898112 0x62c0bf819c81d7) (w 0x44e13a873c81e3 0x18742718383094d 0x23b4070889c82ff 0x1c1c044825115da))))))) (q (q (q (q (w 0xf7c08c419d84ea 0x14141274119874a 0xdc1018088834b 0x2220cec19d0e7a) (w 0x22609e819d0522 0x51a09ec6230e79 0x10ac4fb41478a0a 0x1c9c4ca8806833b)) (q (w 0x14e439c85370112 0xe140838b168353 0x11ec0bf84e30722 0x944c941078b66) (w 0x1ce429b81a90e4a 0x4a413b40258a72 0xb842648643100e 0x19dc00283250842))) (q (q (w 0x314044872703de 0x1cb20bfc19d0e56 0x21940bf81a50a92 0x1429b872b018a) (w 0x5fe0ce80ad005a 0x2c6c2538385162d 0x10bc282870702a6 0xc9422f83950826)) (q (w 0xb42fd83b5076e 0x104c08341a9815a 0x187443783b70e6a 0x1cfc19280ad005a) (w 0x149c01282d30352 0x5fa012c5250b86 0x25ea012c0250836 0x1ca4432825d02b2)))) (q (q (q (w 0x22e2083c51504e2 0xed20bfc15904b2 0x6a62cf82210d56 0x5fc39482731315) (w 0x9437481070e4a 0xe6c31841078e7e 0x252c05380c505c2 0x1b4c20d819d064a)) (q (w 0xb22083c1070e56 0xdc4192850502b2 0x1ca4374825d10ca 0x67406284c10072) (w 0xeb4012841b0e56 0xe6c04d417f820e 0x424117894b0316 0x14dc432817f034a))) (q (q (w 0x29c0d486530dd2 0x130401c87290da6 0x106c395819d018a 0xeb401280890e4e) (w 0x88451e409b820e 0xe2c1f78000818b 0x209457e858a820f 0x187433f821711e6)) (q (w 0x2e28f800a82ff 0x52c476827d0bf9 0x5fc39f82750e0e 0x1c94138872904ba) (w 0x1ba429b851f0016 0x1ce429385c3004a 0x5c09b0a72 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9445732883617782431840),(1,2211045117289995720523604235010054),(2,5704785945),(5,94566389489749),(7,57179973951495),(10,990910679707459653),(12,53199119357137852752724021),(13,137451235827885),(16,119989614136321549866778630),(22,105564660236373),(25,905324142563459230),(26,12953510041),(27,17249050677),(28,1026937271796375576),(29,15369412781),(30,16912449564),(31,3837386676579804274711),(32,12080840733),(33,1823983139865886726),(36,140754468946138),(38,69825498636343),(39,1139540461855711328),(40,11678236816),(42,237703832053142425012367704070),(43,140204712960220),(47,76774685711365335999029344),(50,16980418741),(51,7859182256448537813047),(52,824257698123489332),(53,2656538328690782707716),(54,9445732885817342435424),(55,77380587534778690275287240),(56,905324691782402201),(57,17593998188563),(58,10200776728),(60,382836206641291283),(66,14228357145),(67,138550008356889),(68,1499308),(74,572024229395161113),(75,15168037028),(76,572018182752714802),(78,70125630574459423805980768),(79,75566055071195379098968215),(80,1783450743219552262),(81,563003284903239712),(83,1783483732595408962),(84,9113547357509070930072),(85,968391031362732128),(91,684616968858951735),(92,7121298997548439355544),(93,110511657197708),(94,7121298997547969658976),(95,12282175574),(96,563003285439774745),(97,101167351996575),(98,549493036313665555),(99,1058470168857198756),(100,119989208389033215431745559),(101,250093207781356214958407548953),(108,815235101075144728),(110,1765436344710070278),(111,1328620170230988866),(113,8707732494287625265309),(115,8634071639125399011485),(116,995364242830393397),(117,990910129817288800),(119,6493974569610130817120),(120,824250548412547173),(122,69822679621663),(123,7121222423156741546037),(124,47832447049753),(125,571991241227755547),(126,702631366697082908),(127,140204712886465),(128,869295894763405408),(130,1805968741356404742),(131,9445732875368223940704),(132,110513871962265),(134,1139541013222342828),(136,17114341533),(137,138550008258589),(140,628947896938628286511726772321),(142,30238650376217),(143,9445723876418057928800),(145,55531847458893),(146,19949305372671016888762372),(151,1004350551364132889),(154,16980123801),(155,6641399877020267503668),(156,17946667281369377905569510500142809094),(157,237703832053155936910962720774),(158,141300197589116),(160,88521357631584),(162,14430052454),(163,106115624271968),(166,88521223381088),(168,88521223315552),(169,106113677893728),(171,88520954880096),(172,106113677860960),(173,106113677795424),(175,5940563246247708852321),(176,77379443782593027605930080),(177,9335178471028568891445),(178,16778567834),(180,554003234286264358),(181,9445723874768790487136),(186,1841997538375368710),(188,60480052568102),(189,38085258972452033805811718),(190,129754520223917),(195,1837526928123854914),(196,1004423123963994237),(199,161631833538599),(200,161635054764071),(201,139646433468469),(203,1769972933713297474),(205,11745419366),(207,17114833109),(208,9335106465120504160428),(209,900826038614851656),(210,1062960025931481184),(220,110513066713241),(222,17181941989),(226,1139539910153576612),(229,137454725636271),(230,968380035106267280),(231,990898032773275805),(233,68726725288021),(234,1417373),(240,17114775745),(241,3984965149814424313933),(242,1806001730732261442),(245,69827176415279),(246,1769950938648330244),(247,1824016129241743426),(249,262472305979671137239836409884),(255,262470491963644309505084358662),(257,140754468479159),(258,14462819345579271913478),(259,106115624075360),(260,37480611523162883175743516),(261,114911918678112),(263,38083524784854321131028486),(265,1153052360249286801),(277,32040260867454665727557638),(280,544517586435401577992574348369483201396754),(281,633892403614634591978979000416),(282,1135033011722723393),(290,563017030409297997),(291,828762948562108441),(293,30529029805961730265759748),(295,1153051260469248096),(304,68726658211932),(305,12953510069),(309,137454993924250),(317,116556621840449),(319,633902378470293652773843484828),(320,117659824472129),(322,106115624075417),(323,1044961022464073892),(327,220701672521990150),(336,140200686117008),(343,119311307448416),(344,11476910224),(352,869299194036617312),(353,12953509984),(358,2576128490155725788161253572739078),(359,1736771),(360,255035597656455968619560566788),(362,1499317),(365,3837377684774920298501),(367,140754468700365),(369,11953868503918762827780),(370,2028481146727829771642927361236998),(371,32039854976030797620887556),(372,32039854998554296940249104),(373,95041635233895652659154045618623165882651001401425924),(375,1053968221517553861),(376,905324691849511070),(377,68916889258322026468835528),(378,633894216818887559941291032672),(381,179226167279687),(382,95668317397088),(383,179227241136199),(384,118210990497894),(385,14362935495),(386,13423403111),(387,14362927207),(389,106115154313369),(392,1139480531223371831),(393,999917329072070758),(394,9445732883618118344800),(397,6789194542829754523687),(398,19948973259214048160956420),(399,137453383622758),(403,1463728159052103746),(406,262470492258837264976979705860),(407,1153027620230799456),(409,8560226105037402456160),(410,9408979025742992670748),(412,140751716917332),(414,17181941996),(416,15705260236),(417,129207247388828),(422,9335110974766774091947),(424,70126110225840184923570312),(425,1153052362061512862),(426,1153052362061488304),(428,139103926198368),(430,125358554259597),(433,2089062),(435,16779141310),(436,9445881521097653338208),(437,1067472972682731604),(438,9445732883614561083488),(439,1153052362329890992),(440,1026930677746671685),(441,16980476124),(442,1144036915529629793),(449,106114550341728),(450,14027432032),(451,869289846644121754),(453,14027399264),(454,1153051260939215021),(456,14026940512),(457,941364485729419361),(469,7859128210504095899672),(476,905324692453490846),(479,4501446958981254103063),(481,20604981276272197532594120831765889028),(486,100617462063206),(489,359033743667864827568477904900),(491,74356907868128918665347224),(492,69827377856604),(494,119311441764448),(497,119311441666144),(498,119311441272928),(500,141304358510688),(501,119311307055200),(503,119310501748832),(505,8191322758109136601190),(507,977398780306587745),(508,977397680794959969),(513,472936922368302842318548049924),(516,9445728381117667025089),(517,77379443800615123703898208),(518,12953509990),(524,572010485097168925),(527,130306959990909),(536,9445602261634725052560),(539,121510733455456),(540,139103053766752),(541,121510732996704),(545,121510330736736),(546,1153060607123595360),(547,121510330343520),(548,139103053652064),(549,1126024166086713446),(550,1153061156073644135),(555,8154442781860312612961),(557,783714856452989024),(558,495452590436966473),(568,1153027619828400191),(569,16980599021),(570,122610245099616),(571,140202699612256),(573,140202699579488),(574,122609976205408),(575,140202699120736),(576,9445872513890747326537),(578,139104127500388),(579,14831771733),(580,138004078960837),(582,1157564759123951713),(588,122610379268192),(589,122610378874976),(590,104465886789734),(591,855780697969082470),(592,9445732885817342951520),(593,8191345279406278180960),(594,9445732885817342558304),(595,9445732885816805687392),(596,1139532208202743836),(597,9445723876418527690848),(601,1837526928929357923),(602,9445723868168767873120),(603,1044931881714614281),(605,15772000358),(606,1859686),(615,436899745752399889),(619,137451906875536),(622,17046683700),(624,59380608049219),(625,140202632290479),(634,1071986469257093216),(635,2152281908490562766520595165889521123907223558),(636,139103590260789),(637,16979959861),(638,9445872506193091928100),(640,17249050720),(641,53332622934033),(642,17248559200),(643,436895895246839833),(649,15638241382),(650,17249067104),(651,15638012006),(652,1908838),(661,38387896264766051968630826),(663,77380660758732454326886425),(666,76168968148188647481917488),(672,1044936277747040293),(676,68726255427657),(680,1153060607592955928),(685,436889297707253777),(687,122060489269405),(693,1648386740300103726),(694,16040943718),(696,17114718310),(697,16040452198),(699,1144045712696524903),(704,563003285439946788),(705,7933059333877948137574),(706,17181450393),(716,57181517660167),(722,130855172620390),(728,17114783846),(731,16577650790),(734,1144050109400924263),(735,1153052362329948318),(738,68726725288027),(754,83571272851480),(755,140754468774089),(761,222855202075917003446466691076),(762,499958389288804420),(763,77379369959587935748825184),(770,4612172464368527310884),(771,139105000063169),(775,1153061708313116862),(779,12953493606),(781,633895425929192633554361434208),(792,1787965337157812228),(793,1581237),(794,1805979735667294212),(800,172881056634402425068398018199786461724678),(801,3579082728196762968068),(806,15052948535398095282194),(808,217711624323100),(812,3350811),(813,69827175915551),(815,3252517),(816,3285285),(817,1472713363241877508),(819,3252519),(823,60480052568134),(824,3219773),(828,3350845),(830,3350847),(833,3252549),(835,3187015),(837,3252551),(840,563017030879158357),(846,53330005188633),(849,34088551882774),(850,14832853162),(852,1153027619828457632),(854,17114259626),(855,490945691066671136),(858,21103969149529793270989606748201992196),(860,14647012061241271173124),(861,423386199232012313),(865,8191327264458147430550),(866,140203639267521),(867,292768062787231761),(868,999920078253867162),(877,8560081975006120378393),(891,463922444504809545),(896,3984965150914137309189),(906,1053962173263609884),(911,17114833069),(920,60453080175275388739715216),(925,860235361274970137),(944,9335178530952758034464),(946,572024230066839646),(947,65289927305008105422782566),(952,1139539363417989148),(957,7969961829224621981798),(960,1053963823134769180),(961,69825498669118),(962,140754468946133),(964,51987721358538431929761808),(967,17181941973),(971,125357748199527),(976,15906676860),(978,140204713017537),(980,954846692409614360),(985,140750441808025),(987,8191327264458348740791),(1008,1507509),(1009,8449599696438547857609),(1010,144295842370688724872495736458395047297030),(1013,9335106465120168443968),(1016,1153027619291398207),(1017,1108011415703437414),(1018,106115086336028),(1020,1153052362329661542),(1021,17114325136),(1025,1417318),(1026,17114480742),(1027,3691421732),(1032,1135008823070654518),(1033,1139548708125507612),(1035,17181941933),(1040,563003286043754525),(1043,68725315903517),(1048,9076798002144061595798),(1049,122604070322286),(1050,572010485164728352),(1051,100065961246871),(1054,9076770979996407218326),(1055,16778772653),(1056,1153060609606721693),(1057,1108003168359719064),(1060,1153052362061512897),(1064,101167217737756),(1066,56631627382820),(1067,135255904026726),(1068,574464024742419781414476505113),(1071,824255499100815462),(1072,53332018757661),(1074,1450048),(1075,869294245496012936),(1076,572024229395660831),(1078,94568469995573),(1079,5839167556),(1080,100059853537308),(1081,1482905),(1082,9224241332749740654736),(1083,12953460894),(1084,16779002029),(1085,8560190076241860485272),(1086,106115154436246),(1087,3837359656632313913361),(1090,12953575568),(1091,138551351279669),(1092,34088551882790),(1093,130306759041148),(1096,110513268064392),(1102,16577446042),(1105,572024229395619902),(1108,138551351410741),(1114,468414498119122961),(1121,138550546104385),(1126,1153060607593185332),(1127,1107991623554752662),(1128,4575283480919508918338),(1130,1139548708125474840),(1135,16778772655),(1138,35738288791561),(1142,106115624272032),(1143,59380540940324),(1144,140754468831325),(1149,129208187396292),(1150,1450142),(1152,51133398310982),(1154,140754468626603),(1157,11543978036),(1160,391851654649405465),(1161,752158319288533062),(1167,55531511914569),(1168,55531176370249),(1169,468429892288585764),(1170,454916894383218717),(1172,436901396898586646),(1174,50583374045252),(1175,12953493668),(1176,15369511093),(1177,6174728277),(1185,391847256133091353),(1186,1053962173867958469),(1190,55531042127945),(1194,30240126844950),(1201,69827377741886),(1202,9445777922363506688176),(1205,11812577420),(1206,17181941980),(1207,137997233012798),(1208,4990007617582793217391283436707893),(1210,8560262142083443769353),(1212,67626139820100),(1216,1153027619291398297),(1217,3800421132488084480025),(1219,7121298997547969659037),(1220,131406605836410),(1223,1053962173263904832),(1225,129757741613220),(1227,1153060607593283648),(1228,68726725247061),(1229,6174711827),(1232,2576128492272046993798200480104454),(1236,869299193969508512),(1238,463926291855884326),(1239,2576128491667288936085706539925510),(1245,2576128492272047016320048250077190),(1248,53332018872349),(1255,1053962173263806516),(1259,204807),(1262,6510305365),(1263,138546988474418),(1273,12913153249393488076830),(1274,5704925261),(1277,37479135666517004599214084),(1279,2147688455),(1283,35738288857105),(1289,1139548708125704244),(1290,16980484196),(1293,1139548708125802560),(1296,1135035763589218428),(1300,6174711875),(1308,486447590608248900),(1311,53332488216599),(1312,5704810515),(1315,3984965149814021595204),(1317,572024230268117079),(1318,572024229194113079),(1323,38387305919409498479984711),(1325,55528894382085),(1326,257522661147534504764930834436),(1327,140754468774108),(1331,53328260309014),(1332,140754468831467),(1333,1153060609606770901),(1334,140754468692181),(1338,69826371108955),(1340,4058752127208035762198),(1343,990910679707459780),(1350,563003286043729945),(1352,139104126992412),(1354,4612172464368527310916),(1356,3800421132487614578713),(1357,16980345005),(1358,1153052360450842800),(1363,9076798001594171465926),(1367,1044941228570099876),(1371,468430992672432175),(1373,25390246441303524050518020),(1378,486445941139349572),(1380,391847256133115929),(1381,16845996156),(1382,138551350435869),(1384,40134322102277),(1397,572024229798092847),(1399,563003285104205849),(1400,69827377872990),(1407,135252279746735),(1408,121502813560905),(1411,83015275585544),(1414,571991241227903023),(1417,436896996301971481),(1419,128657491853484),(1420,139102986444973),(1424,74356907868130567932788888),(1425,44532368613393),(1427,1153060609606770845),(1429,14698397853),(1431,30239120105491),(1432,140750441873568),(1435,140750441922720),(1437,59380406591561),(1440,486445941139087396),(1441,140754468946125),(1442,968391031631978653),(1447,3837341646082565283910),(1448,7084410011900531949695),(1450,8154415749262129758261),(1463,106114550341785),(1466,314473646127153998485709750338),(1477,9335119983066211582004),(1478,105563384447028),(1481,128656551944347),(1484,6308945927),(1486,139105000005852),(1490,16980484314),(1494,9445872513898197000276),(1495,137453584597148),(1498,16980418780),(1507,138550545227805),(1512,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2402385 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc2012c1111151 0x16cc0f0409b90ee 0x12940a687068223 0xf944cc8413085e) (w 0x2c23d8111005a 0x8d41b841118a2a 0x10bc4378707096a 0x1ca401689990826)) (q (w 0x1cd428a800b0bba 0x14544c0417f8222 0x8ca0cec17f042e 0x1ba44998413025e) (w 0xeb40448727033a 0x4be08887350a2a 0x138c374845f0d75 0x5fc097838302b2))) (q (q (w 0x1c9c0888735072e 0x10bc1ec41118112 0x129a097c1530e0e 0x9f44b1845f0416) (w 0xf6420982c502ff 0x2c0978505042e 0xe2097c1110e7e 0x1ca40168005046a)) (q (w 0x1774088873f025e 0x2e00581d3075a 0x1c92088c57303f1 0x9f41034025804a) (w 0x9d40128706825f 0x1ca2012c5dd0446 0x21b4392419d8a0a 0xdca0d4c07f00fa)))) (q (q (q (w 0xf8453f82f306b6 0x6b40d4873c835b 0xdc52f41a98612 0x1f439287070226) (w 0x1cfa089c1a900fe 0x94454870700ce 0x19e044872704ea 0x1cf20d4c07f0e49)) (q (w 0x1cd40d4806780ce 0x13439f41a98226 0x1c9c52f80570a02 0x2e942f741ad8112) (w 0xc441f5850100de 0x6a40d6819f0e7e 0x1cd418480890e4e 0x1854043406f8226))) (q (q (w 0xc72043c3e90e52 0x2c445a839f003a 0x2a640c680f90792 0x143c39a809305f2) (w 0x1cac36985b10b66 0x16ba089c0890e4e 0x1754089819f8972 0xe9c169806f0dd2)) (q (w 0xe9c244819e8227 0x6b62d18b9c8353 0x6a20d7c8370d85 0x24c439441ad835a) (w 0x6ce13a82730e4a 0x11d436188370d91 0x1e220e8c3a707ba 0x1254145856306fe))))) (q (q (q (q (w 0x117c4b181eb0bf6 0x28c0d987070abe 0x1c9c39f85c107f6 0x6242af41b38112) (w 0x7440d981290e0e 0x1bc374873f0612 0x22439e85bd0112 0xcbc06982b08313)) (q (w 0x1ca4282826904ce 0x216405b827d0506 0x16dc28987350606 0x6a42d181ad0312) (w 0xc2417781130e7e 0x224393806f0dd2 0x6044038724816f 0x34e044872702de))) (q (q (w 0x44e13a89310e49 0x6260898bb50e79 0x1ca45da82730e79 0xf3c2d741898312) (w 0x6a61d285db0abe 0x264c0d4854d162d 0x1cd453f80d30972 0x2dc0c48707009a)) (q (w 0x4ea069c0890e4e 0x7c1388ac90512 0x3e405780b10e4a 0x24c38386d30102) (w 0x3ac39a80890e4e 0x6245da873d01a6 0x34e05b806f0dd2 0x1fca07cc0810e49)))) (q (q (q (w 0x25541e4818b05f2 0x1cd404983090606 0x169c07c80890e4e 0xfa4454413b872a) (w 0x1c94402852f066a 0x4ec1dd83f70102 0x1ba41d683090e6a 0x2dc044872700de)) (q (w 0x35c069873f0bae 0x6262d9819e8277 0x1cfc2eb813b074a 0x15c39e413b81a6) (w 0x15e383872504ea 0x14ba0c4c5d70311 0x1bc3748805010e 0x1cd41fb80890e4e))) (q (q (w 0x1bc18483bb0312 0x15e02b873e80df 0x15c0c0854d09bd 0x1bc2d683a7162e) (w 0x2dc069873f0276 0x1be33380a080af 0x109412585f30b41 0x61a043c5c107b2)) (q (w 0x28613085e30a76 0x123c0ff856315e1 0x16841d080a1084a 0x19a42e08191095e) (w 0x79c0ba8043041e 0x9c405786a30ab6 0x874597808d0d3a 0x105c2f080868087)))))) (q (q (q (q (q (w 0x140c0f5831c810f 0x21a429d86b5016f 0x170404382610bc6 0x10c10e8a5b009a) (w 0x1cac04487270016 0x7418b40438da6 0x2cbc17f86310456 0x29c0f485670d16)) (q (w 0x268414484630bfa 0x1cca00ec511009a 0x1401c40d381f2 0xb8c00480b48277) (w 0x3ec23581028303 0x4b43634189811e 0x2c340c4819f851e 0x4b436986e9056e))) (q (q (w 0x1cfc14180810e0e 0x1c9404487270c2a 0x1ccc3c78501006e 0x1e3c01b872500fe) (w 0x242c016412d8e66 0x17a2016c12d0566 0x1e842e8802d006e 0x2c9c5d241a98bba)) (q (w 0xe439f86150ba2 0x9bc38383ad000a 0x17a4016812d0352 0xe439f86150ba2) (w 0x4b41d680050352 0x43421c896c805b 0x1cf41398706821b 0x204461412d805a)))) (q (q (q (w 0x1cf40058733025a 0x16dc4b8402d805a 0x16dc08c412d874a 0x6a6432836e8233) (w 0x11120d6c0d30e0d 0x18cc39441b38c46 0x46c05741d1805a 0x1ca4282816b03bb)) (q (w 0x1c9c39a8093005a 0x17340d041e18112 0x188c5d285e90bde 0xcf20d0c02d0e52) (w 0xb43948623021a 0x10e42e68b16821b 0x188c02785ef0bd2 0x122027c02d0e52))) (q (q (w 0x110422a8b170b9a 0xdc4430404992da 0xa2c0c441fd8982 0x2c39e41218242) (w 0xda40b082a08313 0x6720b0c3e308f6 0x23ec073419d805a 0xe9417687e3168a)) (q (w 0x39c089870681cf 0x39e291802d0e52 0x1ca413a86330e49 0x13dc4c34113805a) (w 0x2c5c29d85d90396 0x1b4c209845107b2 0xb439485c10e56 0x224393800b0e66))))) (q (q (q (q (w 0x261c20188748403 0x29fa0e5c5d90396 0x46410081cb128a 0x296c43285f10e56) (w 0x22439380f9043a 0x1f437480e70e72 0x2c39981130e0e 0xb439486230e7a)) (q (w 0xa4c17840e7833a 0x344595848302ca 0x1c1c07385db0abe 0x1cf400587330226) (w 0x39e01687290c46 0x2c5c08cc5d906cd 0x6765958b4502cb 0x44c38380e70572))) (q (q (w 0x188c39e800b0e66 0x1cfa073c02d0e52 0xb439480e70c3a 0x9d43c2873c81cf) (w 0x74439241cb81ce 0x1cf20e5c7070396 0x1c1c0e585d10226 0x39c226812c8397)) (q (w 0x72c044872701f2 0xa5c442873f0b82 0xb4394873d04fa 0x2c5a07cc1cb033a) (w 0x21042e685cf168a 0x3e607381cb01f2 0x1ca2096c0e70091 0x676073802d0b0a)))) (q (q (q (w 0x2eba0e5c5e70e71 0xf5c2e883a9120a 0x67404485b70602 0x1ca2100c0e7025a) (w 0x12da105c02d125e 0x63443281250a46 0x1cac3698a5d0316 0x2243938309005a)) (q (w 0x1074175873e824b 0x4944e083b302c2 0x1b4c1058725043a 0xb7401687290e56) (w 0x13340b784cb05c2 0x12bc28580890e4e 0x67437481cb0402 0x1ccc073812d0e0e))) (q (q (w 0x49629b847301f2 0x104c02781290c85 0x104c1db82e10bde 0x1c1c0e581250bde) (w 0x3e439980e7025a 0x1ccc0c4819d0dd2 0x3cc066404f81f2 0x61c03c865900e6)) (q (w 0x32c172407385ce 0x32e0948423043a 0x18642e5829704fd 0x2c39e802d0e52) (w 0x39e02783df0e66 0xfcc035828905a1 0xe542cf845f00b2 0x124c24b808b0012))))))) (q (q (q (q (q (q (w 0x2bc05a89c110c2 0x4a4073873f0242 0xc2439587070846 0x1ba41ef873307c6) (w 0x224393804f07ce 0x1ca4005813c8013 0x1cf40048049005a 0x13c1ef87330016)) (q (w 0x10f43628b168013 0x172c3d285eb1686 0x6cc026873f0c32 0xb439480890e4e) (w 0x1cfa027c0090e6a 0x121c016872901fe 0x2439a804f0e66 0x24c0ee812e80b3))) (q (q (w 0x1c9c01687291592 0x17dc37440e78112 0x744392838b01ce 0x13401687290c46) (w 0x1cd4044872700b2 0x13c39984870012 0x624027c0090e6a 0x14141c5840880b3)) (q (w 0x1ca402c8733086e 0x19c39a40e7805a 0x13c02c87330012 0x1fc0f086e881e7) (w 0x1ccc00480f30e4a 0x1c92073c0e700b2 0x1cd402c873300ce 0x6b2027c04f0012)))) (q (q (q (w 0x1ccc03f86e91626 0x22439380e700b2 0x13c11180090e6a 0x6843118a6a8013) (w 0x1cf42e8802d0e52 0x1ce2027c7070226 0x1ca4311810d0902 0x1cb4005873d005a)) (q (w 0x285430340598012 0xb4394805903fa 0x24005873d0ba2 0x13e02787330e0e) (w 0x166027800b01a5 0x258c1ee845f00d9 0x1cfc02f827d110a 0x2242828025040e))) (q (q (w 0xb4394815300b2 0x1cf40058733088e 0x46402b405f809e 0x24396800b0e66) (w 0x9439f40578e7a 0x1f437487390086 0x24396800b0e66 0x1cf402f8059009e)) (q (w 0x114421f81648013 0x2c399804f00ae 0x12ca012c0090e7a 0x19342d0809909d2) (w 0x17f423181e902ea 0x23404785c112c6 0x222411b873f00a6 0x9f414b88851286))))) (q (q (q (q (w 0x17c00484c1004a 0x1f43748059043a 0x1b4c39e800b0e66 0xb439480890e4e) (w 0x188c0244009809e 0x9658085ee8017 0x13c016800b0e51 0x4dc3a040098012)) (q (w 0xb60a0845a8017 0x5ec35f8465032d 0x13b40f489a10ad6 0x10e2578599135a) (w 0xec2024c1e7031d 0x118c53a404f882a 0xe7404881fe80af 0x16617c86f70796))) (q (q (w 0x7c18c805b0165 0x17e311820280b7 0x19e1c585170139 0x22628181eb0c81) (w 0x22047c5431715 0x140c06e40998422 0xe943b3409d83d6 0x61c33e828c81a7)) (q (w 0x39e17e800081bb 0x1bfa079c1850011 0x3d408140f9800a 0x11ac1458a3f01f6) (w 0x14dc071801881eb 0x3ee0748691039e 0x39a034c0690e81 0x153c00440e78716)))) (q (q (q (w 0x40e28085ee81ff 0x174443c843d1535 0x242f287030f52 0xb744bc8244821b) (w 0x49610980088227 0x112446a85010bd1 0x14042a883590a86 0xe2c28b8332825b)) (q (w 0x4de08686ee825f 0x2209ec3390e99 0x26c2ff41018202 0x26e282845f08fa) (w 0x1d6a0a0c1d50011 0x75c00440bf817e 0x5960e0800882c3 0x1ca07bc0f70011))) (q (q (w 0x171c1da89f5001a 0x1c32140738b2e 0x5ee2c08421016a 0x32a063c4bf018d) (w 0xf4c44240cb809a 0x5f4004418584fa 0x244417b885882fb 0x60e0c18008830f)) (q (w 0x220c4c20d0011 0x1564004417782ee 0x6762a98008831f 0x220d0c5550011) (w 0x77c00441ad8a8a 0x7060ec80088367 0x220e5c55d0011 0x76c004402f805e)))))) (q (q (q (q (q (w 0x70e0e18008839f 0x220e3c1c70011 0x219c004402b8056 0x6e00d800883a3) (w 0x220eac96b0011 0x2c6400440198032 0x76641f800883af 0x220edc88b0011)) (q (w 0x31c00441b98372 0x7761c38008818f 0x220efc7f90011 0x38c00441e18976) (w 0x79e401800881c7 0x220f4c8790011 0xf34004403b8076 0x80640b800883fb))) (q (q (w 0x22101c4fb0011 0x714004420b89f2 0x8361c68008838b 0x22107c36b0011) (w 0x3ec004407180e2 0x2638f800881f7 0x8461ad835f0775 0x1de2109c1c3175d)) (q (w 0x16ac0f440f981f2 0x8ae09882048433 0x1bb207cc0f90f79 0x8be3ad8763000a) (w 0x8ce37980050f21 0x8d638180050f81 0x8f6442815b1661 0x8fe159821d10e1)))) (q (q (q (w 0x9061ee843705e5 0x2f2121c5330381 0x85c28f825110f6 0x64c10187de848b) (w 0x15b427a425389ba 0x85c128824684b3 0xd54029839284ff 0x2e4c0ee428b8b22)) (q (w 0x3dc07181ad0342 0x176c0ec40e38132 0x3545b7829303bb 0x50c0b2829304ca) (w 0xa56142828d96de 0xe941f081090d85 0x3dc38c845f0e2e 0x62c04580fd12c6))) (q (q (w 0xa5c44482370326 0xc2c438823f04fa 0xa5413a82b3051a 0x6840ee87148327) (w 0x2720eec275035a 0x1ae443481970d6a 0x118c05b423f814e 0x1af205bc869047e)) (q (w 0x8020f7c53f03de 0x64c390423f8c46 0x7740e0428d847e 0x21f4385880702de) (w 0x22c04c829302ca 0xa34373811b015e 0x77611f872101ee 0x1b9c0ee817b0705))))) (q (q (q (q (w 0x1c8407b811b051a 0x18cc38440f7847e 0x21cc38440f781ee 0x3dc38680050dce) (w 0x77607b870d04e2 0x93a146ca910e41 0x80c38442938312 0x1c8400286e710e6)) (q (w 0x3de07b870d03ba 0x16dc39180fd0e31 0x64c44341dd8b62 0x5ec08d8018852b) (w 0xa661d2858282f7 0x1c642b0896f0895 0x77414180fd10ae 0x14641b1870b0e46))) (q (q (w 0x1c5c42884bd049a 0x221a0eec70d01ee 0x77414ec7090406 0x7cc1a38b4e83bb) (w 0x82c44341f39202 0xa8401d87088543 0xa86439829c8077 0x15dc0d581a706a9)) (q (w 0x1c5404b816d091a 0x84c1a185a90bae 0x1f8411485dd03ba 0x70204bc29d0386) (w 0x23f409c81ab8a6e 0x9b413e810f11ca 0x1c2c04b85db03b2 0x1c740ee870f0da2)))) (q (q (q (w 0x1f8411482230076 0xa740e18133016a 0x25e14e82d50e1a 0x25e04b82a10dcd) (w 0x31e0e281a7018d 0x1dc41b980970519 0x1c843f08229018e 0xa7407b8717012e)) (q (w 0x3dc2548102812f 0x1c2a063ca91012e 0x3ac38c80fd05aa 0x25c2e085e30826) (w 0x12bc28584cb05a6 0x1c8401d871d03ba 0x3dc38b829d018e 0x1fec0298138812f))) (q (q (w 0x1ab40ec870b04fa 0x70c04b87230bae 0x1c3c36882a10dce 0x88c01d871d03ba) (w 0x6240be403b853a 0xee01d8537053a 0x51a04bc3a70431 0xea063c505047a)) (q (w 0x1e0416f40eb8c66 0x3dc38b85cd1026 0x3f601d87210c46 0x17a42f585430f01) (w 0x188c07b871701fa 0xea07bc03b0e42 0x3ac38480f70326 0x2cda01dc0eb0106)))))))) (q (q (q (q (q (q (q (w 0x3ae28280838706 0x47a07bc1530075 0xea07ec2af025e 0x1f401d4103888e) (w 0x221a087c42900fb 0x53401d411f8282 0x1ec492803a8273 0x51e1bf801c80f7)) (q (w 0x1df2040c0810075 0x8020a6c74316aa 0x5644c041538a02 0x69e29b8b3a8327) (w 0x163a0e2c4750815 0x1df20eec3910436 0x5940414213846a 0x73612881cc8107))) (q (q (w 0x6be23a81af0821 0x86622382730075 0x292a10dc1530f35 0x110401d42298b82) (w 0x3f628280fc847b 0x38e2ee80e30529 0x61f184750001 0x64a146c50505e9)) (q (w 0xea0c9c2170a0a 0x14dc0ee40fb81f6 0x17f4209856107b2 0xcbc04d827d094e) (w 0x1704282839102b6 0x77624285e88137 0xacc2e0827501f5 0xa5623d825281f7)))) (q (q (q (w 0x1254059837912e9 0xc043bd845f0116 0xf7c1d285170626 0xa8628a8252853b) (w 0xec0a982730f81 0x54c3e042a58282 0x1f04032874c854f 0x1d82032c7c10416)) (q (w 0xec09382a7033a 0xe43e085d10282 0xb543b1406580ca 0xdc3a6420b8506) (w 0x1f0408681bd10e6 0xa3a042c0850072 0x48415b805d161a 0x43412681330ec6))) (q (q (w 0x1b7410588730fc2 0xdc5d6405d80ca 0x1744042805d0e9a 0x1763e081530f82) (w 0x17c409e848d0549 0x9c4159805d0bba 0x243e0405d80ba 0x17602e825304f6)) (q (w 0xea032c2750e99 0x82e13980858282 0xd8414385870365 0x63e2e88b9d031e) (w 0x63c22b81c30d49 0x17445ce81bd01e6 0x3ce0a0820b0eae 0x94c10580090ead))))) (q (q (q (q (w 0x17400280f30072 0x17440b182528073 0xe4137803c81e7 0x24079403d8416) (w 0x2602e8039007a 0x4400989550dad 0x4e13780848023 0x16ec052847d07a9)) (q (w 0x21623b82528073 0x1df2016c02d0075 0x1743b940a582a6 0x17609d805c81e7) (w 0x17f209dc2170349 0xa4405c41418b82 0x13e1cc804e8173 0xcb2073c3ef01cd))) (q (q (w 0x2ac14641638596 0x44e2158112831f 0x2c320d2c0350489 0x12bc38041bd8512) (w 0x1564eb80548417 0x10a04ec8690139 0x2e6402c40438a1a 0x9162e5825280b3)) (q (w 0x94a126c3df1061 0x16d4129426f8bae 0xa1e2d9825284f7 0x94a146c5d304a5) (w 0x16c412942a58baa 0xab630a8252854f 0x94a158c57104a5 0x15d412942b98ade)))) (q (q (q (w 0xa5e14b82528577 0x94a14fc29f04a5 0xaa412942ab8556 0xb1e1f482528553) (w 0x94a164c47f04a5 0x182c12942d18c1e 0xb7e306825285bb 0x15da129c60904a5)) (q (w 0x17c41ba42e58be2 0xbb62f8848c85d7 0xea067c0cf0075 0x34401d40e581ca) (w 0xbbe22a803a81a3 0xea017c02f0075 0x52c01d42f588a6 0x5260a4803a8297))) (q (q (w 0xea0a7c14f0075 0x3b401d40e181c2 0xae015803a81db 0xea09fc13f0075) (w 0x54401d42fd8876 0x35606b80d48077 0x572018c0d70061 0x35c0af415181ae)) (q (w 0x5760d685be81af 0x263a0afc8fd1539 0xbc0d9423d847a 0x5b62d4816c8603) (w 0xbaa11ec2ef0479 0x84417942eb822a 0x3441364211874a 0x1b0a136c1c303d2)))))) (q (q (q (q (q (w 0xf741438295049a 0xac42d2424d874a 0x244411d82f90316 0x1dd4049876d0606) (w 0x70c0b6826c8477 0x18e031839282db 0x10f4509808f0bd1 0xc4a047c8cd089e)) (q (w 0x34a175c29905d6 0x45404f40d387be 0xa941468340813f 0x31e12b80c6822b) (w 0xd4a177c2bb05a1 0x94c16e8499022e 0x212208bc519054e 0xb76291838b0a0a))) (q (q (w 0x1df2080c3830201 0x60c0da42f387b2 0xf640bc82b08617 0x8d20bcc5610efa) (w 0x3e40bc823584e6 0x4041a0843705fa 0x21cc185818b03ea 0xd7c29b841302a6)) (q (w 0x3fc2be852d0af2 0x4dc00282f28203 0xce44cc821282f3 0x104c0a98341086e) (w 0x14b42bd835f0a6e 0x84e07f805c83eb 0x95c080825b03e9 0x2cec3cd41018202)))) (q (q (q (w 0xbbc1c141f58fb2 0x263a12dc5050936 0x9d413989cf018e 0x10dc1af81ad03b6) (w 0xa1c12942ef8206 0xb645234253852a 0x1e6c3ec87c10a22 0xc4613a82fc8617)) (q (w 0x291c18bc13d041e 0xc5a18cc5370826 0xc2c150831905b2 0x54c209853705de) (w 0xd041888746862f 0xc2c1af852d0202 0xc5c0a984130a6e 0x121c3c8431985de))) (q (q (w 0x45418c82530f26 0xbbc18b82a106be 0xac408a8116862f 0xa841af83170f2e) (w 0x94c49987c6822f 0xbbc3de82a10826 0x4561af8117022a 0x4041a083110ea5)) (q (w 0xc2c08b81150a5a 0x14dc209815305de 0x1f2a08ac0ff06be 0xa7c12d41179266) (w 0xaac168425b8706 0xe2c150815f0592 0xa844b2415f822a 0x15f42bc81150716))))) (q (q (q (q (w 0x24cc3a7429f82be 0x104c08b841301d2 0x4f413a87c081d3 0x53412d800101d2) (w 0x10dc0a981010716 0x57c08a829f05fa 0xbf407382350542 0xaec14f8401086e)) (q (w 0x54c150811502be 0xe0c000811681cf 0x104c1ec81530716 0x101413580e70a6e) (w 0x54c0bc82dd080e 0x3a607385370826 0x54c07483d90f81 0x10dc07385370826))) (q (q (w 0x40607f830a81d3 0x104c0a980e907b2 0x3a621b80e70a6e 0x14dc20981530201) (w 0x14dc20983d9086e 0x564083410181ce 0x10040a9877d0202 0x3a407384370426)) (q (w 0x39c29b841307b2 0x3a428282f281d3 0x104c0a984370426 0x39a074c0e70a6e) (w 0x3a40ed8101883e 0x49c03f870281d3 0x1145a881d8820f 0x68401885db008e)))) (q (q (q (w 0x2040be81d503b6 0x202022c2b305aa 0x7ec0224107820e 0x20441418107056e) (w 0x1f82022c05d0fc2 0x67c15b41079022 0x10f40f441158266 0x174402e819d06e6)) (q (w 0x1d4a022c045024f 0x6741b9414d8026 0x57e1a2816282b3 0x9f4141849d0e81) (w 0x7ee1ee8210833f 0x49c108c0130ead 0x53c15f4045808a 0x85404580bd14ce))) (q (q (w 0xa440e688cf15fe 0x16ec01a870304a2 0x13c402682fa817b 0xee40cd8769095e) (w 0x49e0c5879b05e2 0x9f414d88890ed1 0x62c093813f057e 0x5bc3cd8523036a)) (q (w 0x22140ec41278132 0x201c3b4419b8056 0x2a457f41b5806a 0x72413240a98332) (w 0x11c02580d701c2 0x4fc1118040808f 0x11e15f804700a2 0x88c0238041029d))))))) (q (q (q (q (q (q (w 0x176c06a4041857e 0x50c0e4826509ae 0x1040a5815516de 0x1d5c10b82bf0582) (w 0xa043ba40418fc2 0x35613781d8808f 0x282044c8690111 0x26bc0ba853b03c6)) (q (w 0x81a070c46f08da 0x50e07b817f01ee 0x1d4c13e81a50e81 0x29e433781410126) (w 0x54c3ab850f05f2 0x33c13441558e8e 0x5fe156820082eb 0x3e6439808101f1))) (q (q (w 0x6963ec804502fd 0x72613782a911bd 0x5d613782ab02e9 0x35613e828301a9) (w 0xacc07c82730349 0xe601c803281f3 0x10c20d2c14f00a1 0x1aa409f814f10ee)) (q (w 0x7360498238829f 0x15602a865b015d 0x170420b84630111 0x129c080858e83c7) (w 0x3e431987788403 0x84e29b817c81f3 0x17a210ac42907b2 0xd840d942178b9e)))) (q (q (q (w 0x13f40eb809902de 0x85c1a080f90ea6 0xd0422785ee8447 0x29a411187bd042e) (w 0x72c1804217942a 0x85e31182168397 0x1141228a6d03b9 0x3e40a980090bba)) (q (w 0x1d4c01b82170ef2 0x221459b400981f2 0x53607c814c83bb 0x99210bc0991351) (w 0xafc43b80cf0386 0x17640f440cf8296 0xbc0e7414b8682 0x9b42ed814b0342))) (q (q (w 0x5343bc80990386 0x1d4c00487d904ea 0x404250400981f2 0x52e29b813a81f3) (w 0x5360fb82ab00a1 0x1460e4817500a1 0x1c0a0bac26f04d9 0x4941a0412d825a)) (q (w 0xae4129412582ba 0x1b40a8415d851a 0xa9421b809f094a 0xf7418a815d0682) (w 0x1b614a824d074a 0xd044a281a106c9 0x21403081250572 0x5ac1c5810b02a2))))) (q (q (q (q (w 0x76c04284a080c3 0x177c2d0409f81ce 0x10bc48f40e7844a 0x12841f187748217) (w 0x6844c780851266 0xe2c1498101035a 0x10bc004810b0eda 0x21615080f302ea)) (q (w 0x4963a1827502e9 0x54609280810109 0x9bc0ec827d0475 0x9ec421415d8612) (w 0x40403084a08393 0x1db4157838b0526 0x1b40e4875b02ba 0x21403f86ef0542))) (q (q (w 0x1860528151024a 0x9bc129814d05bd 0x1d0a042c295050e 0x8c07741018102) (w 0x1440c481390056 0x27c127402384e6 0x3be0c483ef0716 0x1f2c07789210f35)) (q (w 0x8ca011c0f30046 0xac05d81b3034e 0x60c0c480510076 0x9cc00280130dd6) (w 0xee0798005025a 0x93a011c2a10046 0xdb2077c38b01f2 0xf9414a808502ae)))) (q (q (q (w 0x2403080230542 0x54c03080090076 0x79c06a89828047 0x9cc03e80228077) (w 0x216030821100c2 0x216042807f0045 0x1baa07cc01300c1 0x1c0c01180f90756)) (q (w 0x5d2042c061010a 0x53603080f984e6 0xa84036803b0f95 0x4c3ab80810f36) (w 0x27c149403b815a 0xec15782a10716 0x184042814d0046 0x53408387568047))) (q (q (w 0x54c03080130046 0x1d8c564813c8047 0x18614b80228077 0x9bc163808304cd) (w 0x142011c02300c2 0xa9c2d740518292 0x602030c4ad095e 0x133421284b1064e)) (q (w 0x1b62e2860509a6 0x125c130815f1529 0x14400c40858b8a 0x9d43be88650e86) (w 0x1db2028c77d0e86 0x5260dc809f923e 0x1463be842100a2 0x3ca0a6c1450ee9)))))) (q (q (q (q (q (w 0x9d4377805100fa 0x3cc03f877d0e86 0x302028c6ef00a2 0x8c07981750252) (w 0xac0b387308183 0x1df20a8c1b30382 0xc3c0214125824a 0x212021c0a306fe)) (q (w 0x14dc021806d000e 0x9840f3817d016a 0x10a40948a8d15de 0x21941d6876b0102) (w 0xa9c15888568087 0x49402185090a16 0x243be80510182 0x74c07940438046))) (q (q (w 0x1b6139807c80a3 0x10a042c1e1139d 0x21cc01e40a381f2 0x28c38180430046) (w 0x4c03f8756807b 0x10c051803d0e06 0x2adc34e8114807b 0x79c04b80610a16)) (q (w 0x4cc06a82b704de 0x1d5c04081070dca 0x4c00280f30146 0x8c0048043007a) (w 0xb840b88854800b 0x160bf80048047 0x1d0201ec14d0ed9 0x4fc0d240438026)))) (q (q (q (w 0x24c14c874e80c3 0xa643e540978116 0x1942051c08b0126 0x11c456440c18d72) (w 0x9bc14b81d881ab 0x21cc06c4005800a 0x1ae144806a81b3 0xa44054806111d9)) (q (w 0x156c037406184a2 0x1be597808d0322 0x1e203bc077015d 0x7941738657019a) (w 0x33609485068153 0x3e619c86230f81 0x141407b810302d5 0x4561028962820f))) (q (q (w 0x496442802b03a9 0x158433782f706a1 0x9c29183e70352 0x1db43ba819d006e) (w 0x24002805d0efa 0x5360138890827f 0x4fc12e88650346 0x4fe002804d00ba)) (q (w 0x8fc3e581450f35 0x13402e813f007a 0x5bc121403d800a 0x1c0a09fc5ef047a) (w 0x31401041578406 0x2a403986730962 0x201c09189dd04f2 0xb3c0ab80cb0242))))) (q (q (q (q (w 0x8b4008805d007a 0x874004800514b6 0x9601b80248043 0x27ea01ecb3b0011) (w 0xb644928a41059e 0x8740088a5b0042 0x1402e8009045a 0x62c0b485fa8043)) (q (w 0x217c0dd85610a16 0x148c12a84670352 0x2fc0ce8037004e 0x243be876d0eb6) (w 0x8fc3b44027800a 0x13f2013c027006a 0xdc06681a9027e 0x1df43b68137033a))) (q (q (w 0x822039c865000a 0x198a054c0050b8e 0x89c2d081270736 0x142c01b80a90182) (w 0x2774011814f095e 0x9fc4eb82cf0246 0x55c066887104a2 0x2194004802700e6)) (q (w 0x8e010800500ba 0x2fc01b88f11259 0xd443840278efa 0xb6401e8537004e) (w 0x92013c009124a 0x96004877d033a 0x16ec2b1883307a1 0xe543e583050006)))) (q (q (q (w 0x91c49181230152 0x1c0c01e894d10de 0x9440a780370dca 0xfe4167802510e2) (w 0x24940278a41004e 0x8c184851105b2 0x2402e88650042 0x6e43ab4003800a)) (q (w 0x865c681350f36 0x72c50d80ed0bd9 0x6740c181b3019a 0x143be8743026e) (w 0x18cc3ab402390ca 0x84011823f004b 0x4d403d87568043 0x742013c009171a))) (q (q (w 0x7040b3802b0052 0x24940c185370366 0x8c11f8757007a 0x21940108309004e) (w 0x1402e80030012 0x188c101813c8007 0xe00187c101e6 0x125c29b83790419)) (q (w 0x86210800507b2 0x46c00285dd05da 0x10840048019013e 0x8c0a487428047) (w 0x502011c4210012 0x65c0d482050ac2 0x14dc29c813103c6 0x241ec80210226))))))))) (q (q (q (q (q (q (q (q (w 0xb92010c421000a 0x14dc0d481c10a66 0x7f401980510096 0x1dac3b680210eb6) (w 0x4dc2ee82ed0db2 0x1402e88650046 0x19e413b40218306 0x42c013c04f0142)) (q (w 0x5ec3a1802105b2 0x1dac4328023026e 0x142e0800900ba 0x532010c0030842) (w 0x1a42011c25d0132 0x142e087470426 0x8c48f80e30132 0x8400184210012))) (q (q (w 0xa607d80048047 0x17040b381ab0d21 0x1bac0c18aaf000a 0x9a019c5230132) (w 0x108451480050b82 0x277417340278012 0x266c01382e113ae 0x33408985391452)) (q (w 0x14004803307b2 0x542013c0290842 0x95c1ec80cd0a6e 0x9c3a386f30306) (w 0xa404c8421000a 0xa63198740804f 0xc0108023004d 0x2448f800500ba)))) (q (q (q (w 0x33a010c0030842 0x97404c8275024a 0x85406c402381e6 0xc05680230e9a) (w 0x840798099000a 0x19bc2fc82368047 0x2240538a570192 0xf64130853b03c6)) (q (w 0x170400484af0b42 0x2bc2013c21d000a 0x2aec2b1808d1252 0x10942f084cb02c6) (w 0x12bc2858027082e 0x14004821d14b6 0xc40d88160804f 0x1f2c18380d50656))) (q (q (w 0xb940ad847503e2 0x6b407e84ab0942 0xb7407481db0342 0x41c15785230276) (w 0x141404c80050716 0xb0c3b486330eae 0x3a40fd403182a6 0x6140b780830382)) (q (w 0x296c2828099100e 0xf2a019c21d0012 0xbe422e89430bf2 0x12bc01987cb0126) (w 0x143cd821d0f16 0x54c3ab87030ed2 0x90451040338012 0xe1430d403d82a6))))) (q (q (q (q (w 0x962025c5050886 0x12c120803d03b6 0x44201ec51907ba 0x9f40c580eb0106) (w 0xf43e58943039a 0x1da410e80310066 0x141404c87030586 0x64c0a986330eae)) (q (w 0xc60028045014a 0x141413a81030285 0x212019c031000a 0x14641ee804b0482) (w 0x3ac041849e807b 0x1d3c181885904fa 0x6240028519007a 0x168c133403d8a0a))) (q (q (w 0x26c44280831642 0x12e002850507ba 0x13e1e585f91221 0x1d3c04982f902aa) (w 0x1d1c01e83050096 0xb0c0638741000a 0xc401980c70dd6 0xb744c480ee8067)) (q (w 0xc42e08033055e 0x64c2828189000a 0xa8c0b281f88067 0xd0401781d4807b) (w 0x9f43a18bc70232 0x4c13a80548097 0x258c0f582d50096 0x1edc045845f08ea)))) (q (q (q (w 0x17041ee85bb107a 0x12e0028137060a 0x16415a801f0169 0x158c2e08aeb12c6) (w 0x1400484af08ba 0x17e450380e080a3 0x7cc1ec853b00a2 0xbe422e8563178e)) (q (w 0x1d0c3a2874715d6 0x1425785990b82 0x372028c0090a16 0x1bdc1e5839d0122) (w 0xefa02ac2f912c6 0x384053805b0d72 0xf6429d805508da 0xbe42b3856303e6))) (q (q (w 0x1db413a845d05b6 0x11c02880130ed6 0x142c2cc804b05aa 0x170400483ad095e) (w 0x79c1168005026e 0xcc018818902a6 0x15608f87428097 0xbe422e8093009d)) (q (w 0x13e3b687750eb6 0x168c0f48437035d 0xe941ee83051642 0x144023405983ce) (w 0x16e139808080a3 0x12bc027801300a2 0x1409b8009075a 0x54c025805903ce)))))) (q (q (q (q (q (w 0x2512025c0330062 0xabc553832308ea 0xb40cc803c809f 0x17fc2b0845f0946) (w 0xf600285c10282 0x13c40c5817702d9 0x9f408c804f05ee 0x9d4081803d807a)) (q (w 0xabc1c581890e86 0x142c25785bb0a46 0xf2027c0090156 0x54c0278219178e) (w 0x148c157838b0312 0x2ac28584af0b76 0x60c01c403d8012 0xe615783a5007a))) (q (q (w 0x17ec23680df0091 0x16342b0814109de 0x132c29b85390a76 0x142c183832305a6) (w 0x142e08009095e 0x1dac3ba803d83ce 0x148c157838b0312 0xcc0258039045a)) (q (w 0x1d1401e40498062 0x12400982d50e9e 0x624018822d0072 0x148c157838b0066) (w 0x5426540398096 0x1d0c0be853701d2 0xabc0c48153023e 0x24055850b095e)))) (q (q (q (w 0xff41a58162802b 0x14dc2f184cb0416 0x5042b085630b1a 0x17040218a4d0506) (w 0x14004850b095e 0x2ac00a803d80b6 0xe2c1848189075a 0x5c05840158a46)) (q (w 0x24c15783070656 0x1260f387750eb6 0x61a01ec3ad0079 0x4dc02380430506) (w 0x12401e805b0087 0xe2c2918039002a 0x62409b804b0612 0x5601880050066))) (q (q (w 0x540a9807f00a9 0x1fc3a140338066 0xc403680328073 0x2b2c0cd4015802a) (w 0xce02187428063 0x163201ec5670281 0xe2c291806705ca 0xd740b281c70eea)) (q (w 0x6cc0e088270eda 0x5e429b88650216 0x3cc21785dd0012 0x1400a805d0306) (w 0x54002805d014a 0x1d0c13a80a48087 0x5402e80430093 0x1c43b64043800a))))) (q (q (q (q (w 0x17443980488097 0x10e0218005002a 0x9f4442831b1111 0x12612e8099050a) (w 0x1d5a027c1930085 0x27cc301405182a6 0x4742fa86b104fa 0x1da417386310106)) (q (w 0x5c40e085970736 0xed4161853702de 0x1e2c0fa89231242 0x141428882d90dca) (w 0x14410d81530132 0x14004841d085a 0x156027812d0086 0x2402a891f0435))) (q (q (w 0x16842e382e680ab 0x36c1d784c500f2 0x245a08171158a 0x874216841d000a) (w 0x2cdc39d87ca80b3 0x164285812f031e 0x241618769043a 0x1e2c372804f025a)) (q (w 0xe2c106853702a6 0x15402880430a0a 0x76c0e28116809f 0x14141c5820d01d2) (w 0x10c02a804f02a6 0x1562d18248809f 0x2413a891f0e8d 0x52c1ec4059885e)))) (q (q (q (w 0x13c217800500b2 0x13e02186330086 0x1f0403286330085 0x10e027801502a6) (w 0x6b41a085db04d9 0x174432817d0342 0x13e00a8043000a 0x5c41cc839b0785)) (q (w 0x144416c8923076a 0x14dc1a7813b0f36 0x1660a9878b0dca 0x148c255800112c9) (w 0x1f2c10d83e30716 0x60a98933123e 0x77410d802b0175 0x141400080591676))) (q (q (w 0x13c00480510132 0x772000c04301ee 0x158422f82010722 0xb1413e814112c6) (w 0x10c07b80990a0a 0x294000c0050002 0xae002801500ba 0x8bc12f8541100d)) (q (w 0xa8c02a40518e86 0x22c02881990036 0x148c05a80af002e 0xb409b85490eda) (w 0x219400c811b0272 0x43a180430012 0xac027801500ba 0xbc0184001800a))))))) (q (q (q (q (q (q (w 0x1ee404d88848033 0x81c161827d0076 0x10c07980f70a0a 0x400a81530f82) (w 0x400a86f9000a 0x5400080f30326 0x561d680210003 0x1d1a00dc4630139)) (q (w 0x792010c74f028a 0x14ec33a86710036 0x241ec826104ee 0x6e00285c10002) (w 0x1f4011c0230001 0x2aec265402b80ea 0xb600a80090496 0x1a8c058813100d5))) (q (q (w 0xb4017c08d015e 0x6ca016c001000a 0x5bc07280d1041e 0xfe41eb8807113a) (w 0xc241ca8185060a 0x87452d80270b42 0x1402687b90b82 0x12bc04c80ad0002)) (q (w 0xac3b181e70012 0xc600a87c10dba 0x5401886330e99 0x2bc11586a28063) (w 0x2dc0f1808d032e 0x17041ec82610a76 0x14000821d14b6 0x1784016403b8012)))) (q (q (q (w 0x48401d8417084a 0x14004800114b6 0xa24351402d843a 0x4002808d00de) (w 0x98429d80b68077 0x1400085c107b2 0xec04380438012 0x4840268015005a)) (q (w 0x14000821d14b6 0x131c403402d8012 0xee004800507b2 0x130c2d0802f0be5) (w 0x1342e08015100e 0x410e8a5b0242 0x105c0048511000a 0xb6000802d0076))) (q (q (w 0xe842ad818d03fd 0x10c29d808d165e 0x296c09083d904c2 0x12bc2d08015004e) (w 0x142e080090002 0x1d940ff402f843a 0x2bc2ad818d091e 0x10942f9808d165e)) (q (w 0x9c2d0802f082e 0x87452d802d095e 0x2400a804d0242 0x9e00280010b82) (w 0xac159801110e2 0x133400682e2805b 0x1a0c0f284b11472 0x5400486730cea))))) (q (q (q (q (w 0x8142b28140801b 0x79417f887f020a 0x19d4338800d0d16 0x48402682770ce6) (w 0x2d2006c0050002 0x1784006402f800e 0x400d8417084a 0xb8c0b984d0801b)) (q (w 0x45201dc009002a 0x40028131091e 0x60401784d08087 0x794258803b0086) (w 0x19d433886830cbe 0x109400a82770ce6 0x1444000801b082e 0x2ba017c009001a))) (q (q (w 0x25c3a3403b8192 0x2dd42478081015e 0x34288802f0a72 0x170400d8417084a) (w 0xb400280010012 0x2ca006c2b30056 0x60401f8855000e 0x4026801505f6)) (q (w 0x2b44004850b000a 0xec2d082210c62 0x65c341868b0086 0x142e08015014e) (w 0x109420b8009095e 0x198433a40078002 0x23bc105817304ee 0xee004850b0a72)))) (q (q (q (w 0x3401d80070035 0x36015802d0566 0x1fd200dc0810da9 0x36016801b001a) (w 0x3404c801903a9 0x2b4030400d8062 0x17ca006c00d0056 0x54233848f00ee)) (q (w 0x37200cc001000a 0x17ec4b181eb0ac6 0x82c07380950032 0x105c21285e111de) (w 0x12bc28585990b82 0x6600480050002 0x6e3a783130e8d 0x400182f503ad))) (q (q (w 0x702006c00d0bba 0x2154015c16f0386 0x79c04c80090596 0x142c2708537001a) (w 0x36004800d03ce 0x2bc422f80810035 0x40ef85610452 0x1400a800d01e6)) (q (w 0x1d6a018c537005b 0x460098011004e 0x21fc00e82cd0eb5 0x3c053868b05fe) (w 0x50411485fb00ae 0x77c2c9856106f2 0x170400081890a32 0xc40048511000a)))))) (q (q (q (q (q (w 0x2429c853b0022 0x1df2007c537001a 0x4da00ec005008a 0x3cc007802780fa) (w 0x1400082ed002a 0x1d6a007c00d003a 0x3400886d9005e 0xa74145828e805f)) (q (w 0x140c485190066 0x2b400a80f30002 0x5040de856113fe 0x1d0414181210a6a) (w 0x4401781330102 0xbb400a80f3015a 0x3400e80050002 0x43c1ec402f801e))) (q (q (w 0x400a80f30063 0x4dc002800d003a 0x3c002800d005e 0x5408080f2801f) (w 0x133c147402f801a 0xa0c00381210a6a 0xbc57580810e82 0x3cc05680110b32)) (q (w 0x142e08001002a 0x14e4007850b095e 0xce004800d003a 0x15843378a5715e1) (w 0x14000876d0352 0x2429d85390a6e 0x3cc01980268077 0x9e0068005002a)))) (q (q (q (w 0xa0c00385630281 0xf6404087410daa 0x74002801501e6 0x3c013802f001a) (w 0x3e0188136800f 0x400a80f3000e 0x9c002800d003a 0x1c008800e800f)) (q (w 0x4002801501e6 0x1e013800d003a 0x1144cb80370201 0x1400385dd05ea) (w 0x1e00a800d01e6 0x67c007c08b0ab5 0x15840a08057059a 0x14dc17681df005a))) (q (q (w 0x3400e853b0a72 0x434099800913fe 0x7f4000802f000a 0x1fc0344011800e) (w 0x540798011004f 0xbc0068007045a 0xb5410687468023 0x124c24b83791376)) (q (w 0x4cc2cc8aeb0bc2 0x41768007021a 0x14e429b80050b82 0x4428584af005e) (w 0x9c006801d0012 0x1c116801501e6 0x89a008c02f001a 0x1405b821f0056))))) (q (q (q (q (w 0x3436c85370002 0xbb401d85e105b6 0x14ec29c80050b82 0x142c25780010312) (w 0x44006801d03ce 0x4600880130012 0xbea013c22d004d 0x1a0433782290d0e)) (q (w 0x540b181810ac6 0xae00480050002 0x16ec1ed800f051d 0x11c22f846b074a) (w 0x4451853512c6 0x742e0801501e6 0x2c1a007c005021a 0xe942dd83db061a))) (q (q (w 0x119c2fc80470cde 0x400a80f308be 0xc241828009000a 0x158c1bf82cc805b) (w 0x3c01685fb092a 0x166400a80f30102 0xc2418285c115d6 0x82c25784cb0056)) (q (w 0x105c21280090a16 0x4099801107b2 0x14003802f021a 0x9c0f3800d003a) (w 0x1c00a80f3005e 0x641ec400f801a 0x12a00cc005026e 0x6405f825517a2)))) (q (q (q (w 0x240f388ef02de 0x74003822d0002 0x3c0088005001a 0x3400e800f04e2) (w 0x4616a8742801f 0xbd40228997006e 0x14003800f0bba 0x1e00a800d01e6)) (q (w 0x3cc00980810e89 0x34003876b002a 0x117c319801a800f 0x140948a8d106a) (w 0x3600380010852 0xa2007c6170dd5 0x14e44ff8a8d028e 0x3424b83d906f6))) (q (q (w 0x1704004800f0252 0x1c0008429000a 0xc7c2ed82ea801b 0xba2007c001000a) (w 0x1c09480139646 0x208420c81470002 0x10a42e08129092e 0x12bc0008599000e)) (q (w 0x66004850b000a 0xa400c86330dd5 0x341ec85390a76 0x421480050012) (w 0x51c009400d800e 0x14e429d8a8d0832 0x1d8c09483d9092e 0x5400686dd0df2)))))))) (q (q (q (q (q (w 0x10a400285c10012 0x1db2006c0070002 0x64546800f028e 0xf643ba83490a72) (w 0x1d6c094804d092e 0x3407986d9026e 0x1c00a85c10852 0x3600080050012)) (q (w 0x3600680250ef9 0x32007c623011d 0x23443574013847e 0x4a4002841903de) (w 0x56200cc001000e 0x64292801b8fd6 0xd3400d401d8bba 0x6c1ab80628037))) (q (q (w 0x67428c81b30382 0x1dd4069800110ca 0x14000875b009a 0x4a429186da8037) (w 0x960c18001000e 0x1064053865f02e5 0x40038129000a 0x9c2e3852a804f)) (q (w 0x59c012876d05ae 0x82c26581c1037e 0x219400e819d11de 0x12bc3a18183000a) (w 0x60c00d80090a16 0x4c09b800d0e86 0x3e43a64013800a 0x177400a801301e6)))) (q (q (q (w 0x65405c400d801a 0x125a009c00d04a2 0x6421384cb068a 0x3400980108033) (w 0x7c1028888801b 0x28c0db879b0316 0x4600b86e50a32 0x168411885c70031)) (q (w 0x2d400884af0a16 0x2c4c2f9863102de 0x18d40f680150832 0x296c13a86e5044e) (w 0x2bc0468009043a 0x1c0008129000a 0x1c13a87690132 0x4413a87028023))) (q (q (w 0x460068203000e 0x44009c2031599 0x1f92008c00d000e 0x24402985630ace) (w 0x30c06b80f108ce 0x85c05c87cb0a16 0x1b9412880bd081a 0x1c0c0048a670252)) (q (w 0x1400082750522 0x44009805f000e 0xa008c00d000e 0x44000800704ea) (w 0x2c0104003801a 0x14442858001000a 0x295c489400b8012 0x143a380890212))))) (q (q (q (q (w 0x2425786d50002 0x26ec102803c801b 0x208424b819706fe 0xf6429d82610832) (w 0x1c0008429000a 0x159c0ff40118012 0xa1413e87830282 0x34008811b0256)) (q (w 0x3d413086d503ce 0xf6429d85c100fe 0x1c0008429000a 0x1d043ab800b0012) (w 0x3a000c00300fe 0xe4000800300fe 0xaf402040018006 0x6d40b787b30092))) (q (q (w 0x97404c800704ea 0x2413a87688013 0x40018135000e 0x2e13a80068013) (w 0x2400582030ef9 0xd400140018002 0x2b3400340018002 0xc03f87430406)) (q (w 0x8c00140018002 0x9cc02240018002 0x1daa001c005000e 0x2600180010c66) (w 0x1d1410e820313bd 0x4002875d0012 0x17c3c540058006 0x98c3a2800704ea)))) (q (w 0xc000876b000a 0x2001c51f0003 0x12e4000400581fe 0x1c26d8000800f) (w 0x1800502ee 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h30 h44 h56 h58 h59 h60 h64 h74 h81 h84 h93 h94 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u17 := (R u81 Z811 81)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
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
  have u89 := (R u121 (R u93 (R u81 Z1279 81) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have good : Claims4 f s2402385 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1210,(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z485 74),Z1559,Z2420,Z3632⟩,⟨(R u7 Z723 7),Z1799,Z2642,Z3955⟩,⟨(R u81 Z899 81),(R Z2034 u56 56),(R u120 Z2899 120),Z4082⟩⟩,⟨⟨(R Z164 u20 20),(R u57 Z1251 57),Z2341,(R u120 Z3304 120)⟩,⟨Z526,Z1589,Z2482,Z3701⟩,⟨Z765,Z1853,(R u84 Z2689 84),Z3978⟩,⟨(R u84 Z997 84),(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4115⟩⟩,⟨⟨(R u7 Z316 7),(R Z1388 u89 89),Z2365,Z3352⟩,⟨Z581,(R Z1654 u94 94),Z2541,Z3821⟩,⟨Z788,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 Z2780 120),Z4017⟩,⟨(R u93 Z1051 93),Z2185,(R u57 Z3106 57),Z4138⟩⟩,⟨⟨(R u71 Z362 71),(R u93 Z1487 93),Z2383,Z3493⟩,⟨(R u74 Z679 74),Z1732,(R Z2593 u122 122),Z3925⟩,⟨Z808,(R u101 Z1940 101),Z2806,Z4040⟩,⟨Z1129,Z2253,(R u30 Z3178 30),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1219 84),(R u101 Z2313 101),Z3258⟩,⟨(R u74 (R (R Z491 u66 66) u73 73) 74),Z1571,Z2432,Z3644⟩,⟨(R u71 Z739 71),Z1818,Z2647,Z3962⟩,⟨Z908,(R u120 Z2053 120),(R u120 Z2906 120),Z4091⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u74 Z1328 74),Z2345,(R Z3313 u124 124)⟩,⟨(R (R Z541 u67 67) u73 73),(R u93 Z1594 93),Z2486,Z3745⟩,⟨Z771,Z1868,(R u37 Z2712 37),(R Z4002 u22 22)⟩,⟨(R u84 Z1002 84),(R u121 Z2102 121),(R u121 Z2939 121),Z4119⟩⟩,⟨⟨(R u71 Z322 71),(R Z1393 u89 89),Z2369,Z3385⟩,⟨Z597,(R Z1658 u94 94),Z2560,Z3854⟩,⟨Z795,(R u37 Z1908 37),Z2788,Z4023⟩,⟨(R u93 (R u81 Z1060 81) 93),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57),Z4142⟩⟩,⟨⟨(R u71 Z367 71),(R (R u93 (R Z1496 u89 89) 93) u94 94),Z2389,Z3505⟩,⟨Z687,Z1749,Z2607,(R Z3941 u22 22)⟩,⟨(R u81 (R u65 Z853 65) 81),(R u37 (R u7 Z1962 7) 37),(R Z2829 u56 56),Z4048⟩,⟨(R u7 Z1148 7),Z2260,(R (R Z3206 u94 94) u122 122),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z1223 120),Z2325,Z3262⟩,⟨Z500,(R u93 Z1580 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u71 Z746 71),Z1828,(R u60 Z2661 60),Z3968⟩,⟨(R (R Z940 u17 17) u20 20),(R u120 Z2057 120),(R u120 Z2910 120),Z4105⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1355,Z2351,Z3321⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1604,(R u57 Z2493 57),Z3753⟩,⟨Z776,(R u37 Z1876 37),(R u101 Z2736 101),(R Z4007 u22 22)⟩,⟨(R u84 Z1010 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121),Z4128⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u84 Z1425 84),Z2373,Z3424⟩,⟨(R u93 Z635 93),(R u37 (R u1 Z1678 1) 37),(R (R Z2566 u58 58) u178 178),Z3897⟩,⟨Z799,(R u101 Z1932 101),(R u120 Z2793 120),Z4027⟩,⟨Z1108,Z2217,(R u121 (R u93 Z3138 93) 121),Z4148⟩⟩,⟨⟨Z386,(R u30 Z1513 30),Z2404,Z3599⟩,⟨Z705,(R (R Z1760 u66 66) u97 97),(R (R Z2618 u59 59) u179 179),Z3946⟩,⟨Z884,(R u101 (R u71 Z1988 71) 101),(R u120 Z2837 120),Z4069⟩,⟨(R u71 Z1171 71),(R Z2270 u124 124),Z3211,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z152,(R u120 (R u84 Z1227 84) 120),Z2333,Z3294⟩,⟨Z512,Z1584,Z2463,Z3670⟩,⟨Z754,(R (R Z1843 u44 44) u164 164),(R u120 (R u84 Z2680 84) 120),Z3972⟩,⟨(R u84 Z948 84),(R u57 Z2070 57),(R u57 Z2925 57),Z4109⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2358,Z3325⟩,⟨(R u74 Z574 74),Z1639,(R u121 (R u81 Z2523 81) 121),Z3774⟩,⟨Z780,(R u101 Z1889 101),Z2758,(R Z4011 u22 22)⟩,⟨(R u84 Z1020 84),(R u74 Z2156 74),(R u121 Z3040 121),Z4132⟩⟩,⟨⟨(R u7 Z341 7),Z1432,Z2378,Z3449⟩,⟨(R u30 Z655 30),Z1726,(R Z2588 u122 122),Z3909⟩,⟨Z803,(R u101 Z1936 101),Z2797,Z4033⟩,⟨(R Z1124 u94 94),Z2221,(R u121 (R u93 Z3149 93) 121),Z4156⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R u30 (R (R Z1524 u22 22) u29 29) 30),Z2412,Z3604⟩,⟨(R u7 Z714 7),Z1773,Z2633,Z3951⟩,⟨(R u84 (R u81 Z892 81) 84),Z2011,(R u120 Z2886 120),Z4073⟩,⟨Z1177,(R Z2275 u124 124),Z3231,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u84 Z1213 84),(R u101 Z2307 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u74 (R (R Z487 u66 66) u73 73) 74),Z1560,Z2421,Z3635⟩,⟨(R Z728 u143 143),(R (R Z1813 u67 67) u97 97),Z2643,Z3958⟩,⟨(R u84 Z901 84),Z2048,(R u120 Z2900 120),Z4085⟩⟩,⟨⟨(R u84 Z184 84),Z1288,Z2342,(R u120 Z3305 120)⟩,⟨Z529,(R u93 Z1590 93),Z2483,Z3703⟩,⟨Z768,Z1865,(R u120 (R u84 Z2692 84) 120),Z3979⟩,⟨(R u84 Z999 84),Z2086,(R u121 Z2935 121),Z4116⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1389 u89 89),Z2366,Z3359⟩,⟨(R u74 Z583 74),(R Z1655 u94 94),Z2545,Z3823⟩,⟨Z790,Z1905,(R u120 Z2781 120),Z4019⟩,⟨(R u93 (R u81 Z1054 81) 93),Z2188,(R u57 Z3110 57),Z4139⟩⟩,⟨⟨(R u71 Z364 71),(R u93 Z1488 93),Z2385,Z3495⟩,⟨Z680,Z1734,Z2594,Z3927⟩,⟨(R u81 (R u65 Z840 65) 81),(R u101 Z1941 101),Z2817,Z4041⟩,⟨(R u7 Z1135 7),Z2254,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u84 Z1220 84),(R u101 Z2316 101),Z3259⟩,⟨Z493,Z1572,Z2434,Z3645⟩,⟨(R u71 Z740 71),Z1819,(R u60 Z2649 60),Z3963⟩,⟨Z917,(R u120 Z2054 120),(R u120 Z2907 120),Z4099⟩⟩,⟨⟨Z287,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2346,Z3317⟩,⟨(R (R Z543 u67 67) u73 73),(R u93 Z1595 93),Z2487,Z3746⟩,⟨Z773,Z1869,(R Z2722 u181 181),(R Z4003 u22 22)⟩,⟨(R u84 Z1005 84),(R (R Z2112 u73 73) u97 97),(R u121 Z2940 121),Z4120⟩⟩,⟨⟨(R u71 Z330 71),Z1421,Z2370,Z3386⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),(R (R Z2562 u58 58) u178 178),Z3866⟩,⟨Z796,(R u37 Z1910 37),(R u120 Z2790 120),Z4024⟩,⟨(R u93 Z1064 93),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121),Z4145⟩⟩,⟨⟨(R u71 Z368 71),(R (R u93 Z1497 93) u94 94),Z2392,Z3506⟩,⟨(R u74 Z689 74),Z1750,Z2613,Z3942⟩,⟨(R u81 (R u65 Z856 65) 81),(R u37 (R u7 Z1971 7) 37),(R Z2830 u56 56),Z4065⟩,⟨(R u7 Z1149 7),Z2262,(R (R Z3207 u94 94) u122 122),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1224 120),Z2329,Z3263⟩,⟨Z503,(R u93 Z1581 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u71 Z748 71),Z1831,(R u120 Z2674 120),Z3969⟩,⟨(R u84 (R u81 Z944 81) 84),Z2059,(R u120 Z2911 120),Z4106⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1358,Z2353,Z3322⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1606,(R Z2511 u17 17),Z3754⟩,⟨Z777,(R u37 Z1879 37),(R u101 Z2742 101),(R Z4008 u22 22)⟩,⟨(R u84 Z1017 84),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3037 121),Z4129⟩⟩,⟨⟨Z334,Z1426,Z2374,Z3425⟩,⟨(R u93 Z641 93),Z1712,(R (R Z2567 u58 58) u178 178),(R Z3901 u22 22)⟩,⟨Z800,(R u101 Z1933 101),(R u120 Z2794 120),Z4028⟩,⟨Z1112,Z2218,(R u121 Z3142 121),Z4151⟩⟩,⟨⟨(R u1 Z398 1),(R u30 Z1516 30),Z2408,Z3601⟩,⟨(R u7 Z707 7),(R (R Z1761 u66 66) u97 97),(R (R Z2619 u59 59) u179 179),Z3948⟩,⟨(R (R (R Z885 u17 17) u20 20) u22 22),(R u101 (R u71 Z1997 71) 101),(R u120 Z2839 120),Z4070⟩,⟨(R u71 Z1172 71),(R Z2272 u124 124),Z3225,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z154,(R u120 Z1228 120),Z2335,(R u120 Z3298 120)⟩,⟨Z515,Z1585,Z2465,Z3689⟩,⟨Z758,(R (R Z1844 u44 44) u164 164),(R u84 Z2683 84),Z3973⟩,⟨(R u84 Z950 84),(R u57 Z2074 57),(R u57 Z2926 57),Z4112⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2359,Z3327⟩,⟨(R u74 Z576 74),Z1641,(R u121 Z2525 121),Z3810⟩,⟨Z782,(R u101 Z1891 101),Z2770,(R Z4012 u22 22)⟩,⟨(R u84 Z1021 84),(R Z2164 u122 122),(R u121 Z3041 121),Z4133⟩⟩,⟨⟨(R u7 Z343 7),(R u84 Z1434 84),Z2380,Z3469⟩,⟨(R u30 Z662 30),Z1728,(R Z2589 u122 122),Z3918⟩,⟨Z804,(R u101 Z1937 101),Z2798,Z4035⟩,⟨(R Z1126 u94 94),Z2222,(R u121 (R u93 Z3150 93) 121),Z4160⟩⟩,⟨⟨(R u74 Z478 74),(R u30 (R (R Z1525 u22 22) u29 29) 30),Z2414,Z3610⟩,⟨(R u7 Z716 7),Z1787,Z2637,Z3952⟩,⟨(R u84 (R u81 Z894 81) 84),Z2022,(R u120 Z2887 120),Z4074⟩,⟨Z1182,Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u120 (R u84 Z1215 84) 120),(R u101 Z2310 101),Z3244⟩,⟨(R u74 (R (R Z488 u66 66) u73 73) 74),Z1562,Z2424,Z3641⟩,⟨(R u71 Z733 71),(R (R Z1814 u67 67) u97 97),Z2644,Z3959⟩,⟨(R u84 Z903 84),(R u120 Z2051 120),(R u120 Z2902 120),Z4087⟩⟩,⟨⟨(R u84 Z186 84),(R u30 Z1293 30),Z2343,Z3306⟩,⟨Z538,(R u93 Z1591 93),Z2484,Z3706⟩,⟨Z769,Z1866,Z2700,(R Z3999 u22 22)⟩,⟨(R u84 Z1000 84),(R u121 Z2093 121),(R u121 Z2936 121),Z4117⟩⟩,⟨⟨(R u71 Z320 71),(R Z1390 u89 89),Z2367,Z3382⟩,⟨(R u74 Z586 74),(R Z1656 u94 94),Z2551,Z3824⟩,⟨Z791,(R u37 Z1906 37),(R u120 Z2783 120),Z4020⟩,⟨(R u81 Z1056 81),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3111 57),Z4140⟩⟩,⟨⟨(R u71 Z365 71),(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2386,Z3496⟩,⟨(R u74 Z683 74),Z1735,Z2600,Z3935⟩,⟨(R u81 (R u65 Z843 65) 81),Z1957,Z2821,Z4042⟩,⟨(R u7 Z1139 7),Z2256,Z3198,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 (R u84 Z1221 84) 120),(R u101 Z2317 101),Z3260⟩,⟨Z496,(R Z1574 u29 29),Z2435,Z3651⟩,⟨(R u71 Z742 71),Z1822,Z2650,Z3965⟩,⟨Z935,Z2055,(R u120 Z2908 120),Z4103⟩⟩,⟨⟨Z288,Z1341,Z2347,Z3318⟩,⟨Z546,Z1597,Z2488,Z3750⟩,⟨Z774,Z1870,(R u101 Z2729 101),(R Z4005 u22 22)⟩,⟨(R u84 Z1008 84),Z2117,(R u121 Z2942 121),Z4121⟩⟩,⟨⟨(R u71 Z331 71),(R u84 Z1422 84),Z2371,Z3388⟩,⟨(R (R Z623 u5 5) u29 29),(R u37 (R u1 Z1672 1) 37),(R (R Z2563 u58 58) u178 178),Z3868⟩,⟨Z797,(R u37 Z1911 37),(R u120 Z2791 120),Z4025⟩,⟨(R u93 (R u81 Z1067 81) 93),Z2201,(R u121 Z3136 121),Z4146⟩⟩,⟨⟨(R u71 Z369 71),(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2394,Z3545⟩,⟨(R u74 Z696 74),Z1752,(R (R Z2615 u59 59) u179 179),Z3943⟩,⟨(R (R u81 Z859 81) u89 89),(R u37 (R u7 Z1973 7) 37),(R u120 Z2833 120),Z4067⟩,⟨(R u71 Z1163 71),Z2264,(R (R Z3209 u94 94) u122 122),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1225 84),Z2330,(R u120 Z3292 120)⟩,⟨Z505,(R u93 Z1582 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u71 Z749 71),(R (R Z1839 u44 44) u164 164),(R u84 Z2677 84),Z3970⟩,⟨(R u84 (R u81 Z945 81) 84),Z2064,(R u57 Z2923 57),Z4107⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2354,Z3323⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u30 Z1609 30),(R u121 Z2516 121),Z3756⟩,⟨Z778,(R u37 Z1880 37),Z2748,(R Z4009 u22 22)⟩,⟨(R u84 Z1018 84),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3038 121),Z4130⟩⟩,⟨⟨(R u7 Z339 7),(R u84 Z1428 84),Z2375,Z3427⟩,⟨(R (R Z647 u69 69) u73 73),Z1723,Z2573,Z3903⟩,⟨Z801,(R u101 Z1934 101),(R u120 Z2795 120),Z4029⟩,⟨Z1121,Z2219,(R u121 Z3143 121),Z4152⟩⟩,⟨⟨(R u1 Z401 1),(R u30 Z1519 30),Z2409,Z3602⟩,⟨(R u7 Z710 7),(R (R Z1763 u66 66) u97 97),(R (R Z2620 u59 59) u179 179),Z3949⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R u101 (R u71 Z1999 71) 101),(R u120 Z2841 120),Z4071⟩,⟨(R u71 Z1174 71),(R Z2273 u124 124),Z3226,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨Z156,(R u57 Z1239 57),Z2336,(R u120 Z3299 120)⟩,⟨Z519,Z1586,Z2474,Z3690⟩,⟨Z759,Z1845,(R u120 Z2685 120),Z3974⟩,⟨(R u84 Z952 84),(R u57 Z2076 57),(R u57 Z2927 57),Z4113⟩⟩,⟨⟨(R u7 Z314 7),Z1384,Z2361,Z3328⟩,⟨Z577,Z1642,(R u121 (R u81 Z2529 81) 121),Z3816⟩,⟨Z785,(R u101 Z1895 101),(R (R Z2776 u22 22) u56 56),(R Z4015 u22 22)⟩,⟨(R u84 Z1022 84),Z2170,(R Z3050 u124 124),Z4134⟩⟩,⟨⟨(R u7 Z344 7),(R u84 Z1437 84),Z2381,Z3472⟩,⟨(R u30 Z668 30),Z1729,(R Z2591 u122 122),Z3921⟩,⟨Z805,(R u101 Z1938 101),Z2799,Z4036⟩,⟨(R Z1127 u94 94),Z2250,Z3158,Z4161⟩⟩,⟨⟨(R u74 Z479 74),Z1553,Z2415,Z3612⟩,⟨(R u7 Z720 7),Z1788,Z2638,Z3953⟩,⟨(R u81 Z895 81),Z2026,(R u120 Z2889 120),Z4077⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u120 Z1217 120),(R u101 Z2311 101),Z3257⟩,⟨(R u74 (R (R Z490 u66 66) u73 73) 74),Z1563,Z2430,Z3642⟩,⟨(R u71 Z736 71),(R (R Z1817 u67 67) u97 97),Z2645,(R Z3961 u22 22)⟩,⟨(R u84 Z905 84),Z2052,(R u120 Z2903 120),Z4089⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2344,(R u120 Z3310 120)⟩,⟨(R (R Z540 u67 67) u73 73),(R u93 Z1592 93),Z2485,Z3742⟩,⟨Z770,Z1867,(R u37 Z2703 37),(R Z4000 u22 22)⟩,⟨(R u84 Z1001 84),(R u121 Z2096 121),(R u121 Z2937 121),Z4118⟩⟩,⟨⟨(R u71 Z321 71),(R Z1391 u89 89),Z2368,Z3384⟩,⟨(R u74 Z588 74),Z1657,Z2554,Z3825⟩,⟨Z794,(R u37 Z1907 37),Z2784,Z4022⟩,⟨(R u93 Z1058 93),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3116 57),Z4141⟩⟩,⟨⟨(R u71 Z366 71),(R (R u93 (R Z1495 u89 89) 93) u94 94),Z2388,Z3501⟩,⟨(R u74 Z685 74),Z1737,Z2606,Z3939⟩,⟨(R u81 (R u65 Z849 65) 81),Z1958,Z2824,Z4043⟩,⟨(R u7 Z1146 7),Z2258,(R Z3205 u122 122),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1222,(R u101 Z2320 101),Z3261⟩,⟨Z499,(R Z1577 u29 29),Z2439,Z3661⟩,⟨(R u71 Z745 71),Z1825,(R u60 Z2655 60),Z3966⟩,⟨(R (R Z938 u17 17) u20 20),(R u120 Z2056 120),(R u120 Z2909 120),Z4104⟩⟩,⟨⟨Z293,Z1353,Z2348,Z3319⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1598,(R u57 Z2490 57),Z3752⟩,⟨Z775,(R u37 Z1873 37),(R u101 Z2732 101),(R Z4006 u22 22)⟩,⟨(R u84 Z1009 84),Z2122,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4123⟩⟩,⟨⟨(R u71 Z332 71),Z1423,Z2372,Z3390⟩,⟨(R u93 Z628 93),(R u37 (R u1 Z1677 1) 37),(R (R Z2565 u58 58) u178 178),Z3895⟩,⟨Z798,(R u37 Z1913 37),(R u120 Z2792 120),Z4026⟩,⟨Z1105,Z2202,(R u121 Z3137 121),Z4147⟩⟩,⟨⟨(R u71 Z370 71),(R u30 Z1512 30),Z2401,Z3551⟩,⟨(R Z702 u94 94),Z1755,(R (R Z2616 u59 59) u179 179),Z3945⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),(R u120 Z2834 120),Z4068⟩,⟨(R u71 Z1169 71),Z2267,(R (R Z3210 u94 94) u122 122),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z141,(R u120 (R u84 Z1226 84) 120),Z2332,Z3293⟩,⟨Z509,(R u93 Z1583 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u71 Z751 71),(R (R Z1842 u44 44) u164 164),(R u120 Z2679 120),Z3971⟩,⟨(R u84 (R u81 Z947 81) 84),(R u57 Z2067 57),(R u57 Z2924 57),Z4108⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2356,Z3324⟩,⟨(R u74 Z573 74),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3757⟩,⟨Z779,(R u37 (R Z1888 u5 5) 37),Z2753,(R Z4010 u22 22)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3039 121),Z4131⟩⟩,⟨⟨(R u7 Z340 7),(R u84 Z1431 84),Z2377,Z3446⟩,⟨Z652,Z1724,Z2586,Z3905⟩,⟨Z802,(R u101 Z1935 101),Z2796,Z4032⟩,⟨(R Z1123 u94 94),Z2220,(R u121 (R u93 Z3144 93) 121),Z4153⟩⟩,⟨⟨(R u1 Z402 1),(R u30 (R (R Z1521 u22 22) u29 29) 30),Z2411,Z3603⟩,⟨(R u7 Z713 7),Z1765,Z2632,Z3950⟩,⟨(R u84 (R u81 Z891 81) 84),(R u101 (R u71 Z2000 71) 101),Z2858,Z4072⟩,⟨(R u71 Z1175 71),(R Z2274 u124 124),Z3227,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z159,(R u57 Z1245 57),Z2340,Z3300⟩,⟨Z525,Z1588,Z2477,Z3696⟩,⟨Z764,Z1848,(R u120 (R u84 Z2686 84) 120),Z3975⟩,⟨(R u81 Z958 81),(R u57 Z2080 57),(R u57 Z2928 57),Z4114⟩⟩,⟨⟨(R u7 Z315 7),Z1387,Z2362,Z3351⟩,⟨Z579,(R Z1653 u94 94),(R u121 (R u81 Z2532 81) 121),Z3820⟩,⟨Z787,(R u101 Z1896 101),(R (R Z2777 u22 22) u56 56),(R Z4016 u22 22)⟩,⟨Z1023,Z2183,Z3105,Z4135⟩⟩,⟨⟨(R u71 Z361 71),(R Z1443 u124 124),Z2382,Z3491⟩,⟨(R (R Z674 u10 10) u142 142),Z1730,(R Z2592 u122 122),Z3923⟩,⟨Z806,(R u101 Z1939 101),Z2804,Z4039⟩,⟨(R Z1128 u94 94),Z2251,(R u30 Z3168 30),Z4167⟩⟩,⟨⟨(R u74 Z482 74),Z1558,Z2418,Z3613⟩,⟨(R u7 Z722 7),Z1791,Z2641,Z3954⟩,⟨(R u81 Z897 81),Z2029,(R u120 Z2896 120),Z4078⟩,⟨(R u84 Z1209 84),(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z1209 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
