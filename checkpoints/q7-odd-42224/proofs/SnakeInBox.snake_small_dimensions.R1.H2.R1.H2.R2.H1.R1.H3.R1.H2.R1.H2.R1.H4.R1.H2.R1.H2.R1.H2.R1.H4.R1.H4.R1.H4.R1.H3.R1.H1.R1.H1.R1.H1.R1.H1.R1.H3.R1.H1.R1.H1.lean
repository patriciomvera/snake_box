import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2444573 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (lf 11208532131) (lf 106115624206496) (lf 8707908163813707907236)) (node (node (lf 5435957257) (lf 3375485) (lf 5435957257) (lf 5435957257)) (lf 32438747488291) (lf 7315628109) (lf 132507057873125)) (node (lf 100615582834835) (lf 11216124826914795126800) (lf 122609976533143) (lf 16779067602)) (node (lf 8117288054694580748428) (lf 139100906021037) (lf 139103322218653) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (lf 11611185315) (lf 125908377247941) (lf 1044962122311188646)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 62127843385361) (lf 9298240007368016167084)) (node (lf 10330320810210796666888) (lf 132504104607889) (lf 1008925627905638600) (lf 16846119099)) (node (lf 14966595743) (lf 1564735) (lf 140202833862875) (lf 3195163))) (node (node (node (lf 110510650499205) (lf 3342687) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 44535120437257) (lf 16175145189)) (node (node (lf 46731190509573) (lf 138550679928886) (lf 46731190509573) (lf 46731190509573)) (lf 130303739076749) (lf 14430150867) (lf 132507192058031)) (node (lf 1269787) (lf 4228325431) (lf 14967070875) (lf 8523604031)) (node (lf 53330676293661) (lf 140200686117051) (lf 1585320401323032608) (lf 3391789))) (node (node (node (lf 95118293082253) (lf 3506539) (lf 95118293082253) (lf 95118293082253)) (lf 15637815463) (lf 7969930299079227113608) (lf 9224444023324234498218)) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (lf 16040468655) (lf 121510599237829) (lf 132507192107241)) (node (lf 981886983952621714) (lf 172627486793754) (lf 68725718556701) (lf 3260675)) (node (lf 123708011454621) (lf 9371806279240076607646) (lf 15772475619) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 55530505183301) (lf 1892455)) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (lf 102816082665643) (lf 15906513101) (lf 130307900350637)) (node (lf 118209782161559) (lf 12953460911) (lf 999917878962077846) (lf 843863)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 139103053652125) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 954875284611965060) (lf 62129454243941)) (node (node (lf 945840594210685075) (lf 138550008840236) (lf 945840594210685075) (lf 945840594210685075)) (lf 26941055082509) (lf 132505178579145) (lf 9298240007367613317292)) (node (lf 10330428900450345582600) (lf 169328549208100) (lf 1008925627771322520) (lf 25502392412)) (node (lf 12819095703) (lf 69823350956091) (lf 140202699612375) (lf 3391773))) (node (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (lf 1324114368627269666) (lf 12101532530700077006856) (lf 1925227)) (node (node (lf 99516071190675) (lf 138550948364346) (lf 99516071190675) (lf 99516071190675)) (lf 8707655931444491223180) (lf 14430134419) (lf 140203773452463)) (node (lf 10404368998033204142098) (lf 104465886920854) (lf 68725987057755) (lf 140204578693311)) (node (lf 53330676293649) (lf 140200686117039) (lf 123709890961617) (lf 3457327))) (node (node (node (lf 918820095555379332) (lf 3408241) (lf 918820095555379332) (lf 918820095555379332)) (lf 96768164659336) (lf 8560262142083443753096) (lf 62129722712109)) (node (lf 7822122132367603810436) (lf 16040452263) (lf 972894631594852500) (lf 132507057856721)) (node (lf 10478164982626875817996) (lf 855787295844155546) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 123708011454609) (lf 11806208975238511067168) (lf 1876069) (lf 3440955)))) (node (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (lf 29140078338083) (lf 55531042021381) (lf 131407277777095)) (node (node (lf 11879456905) (lf 3383707) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 15906611405) (lf 132507057823917)) (node (lf 118209782210711) (lf 11879686289) (lf 119311441764505) (lf 17114833147)) (node (lf 2080595991) (lf 103915996946589) (lf 1826911) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369347237) (lf 179227241136199) (lf 1621357445551800392)) (node (node (lf 46730922074131) (lf 123157382692916) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786292748) (lf 132505178579089) (lf 62129856929839)) (node (lf 119307817394327) (lf 1387139475112755220) (lf 6376087579) (lf 139105067180221)) (node (lf 1318945) (lf 69823350956079) (lf 1008928926708973726) (lf 3522845))) (node (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (lf 12282355879) (lf 119311039013063) (lf 15906726115)) (node (node (lf 117110136283283) (lf 131955757547606) (lf 117110136283283) (lf 117110136283283)) (lf 3288719403) (lf 186923151433796) (lf 1974385)) (node (lf 120407194837147) (lf 104465886920854) (lf 68725718605853) (lf 140204511576254)) (node (lf 106113677910169) (lf 140200551866551) (lf 1013431976714764496) (lf 3309873))) (node (node (node (lf 1302673) (lf 3506545) (lf 1302673) (lf 1302673)) (lf 127555161342088) (lf 1925339) (lf 62129722662989)) (node (lf 1237015) (lf 35737416622125) (lf 6376054807) (lf 1085498367919587504)) (node (lf 121506572230805) (lf 1126004372998013082) (lf 139103053766869) (lf 3514795)) (node (lf 8265006124671624773776) (lf 11806208975238511067168) (lf 1603338648727093284) (lf 3326271)))) (node (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 112713432342661) (lf 127008828350631)) (node (node (lf 14027202705) (lf 98966515908636) (lf 14027202705) (lf 14027202705)) (lf 1053937981860438178) (lf 1712209) (lf 139104127590605)) (node (lf 963870386419851410) (lf 132503030833297) (lf 123709622493385) (lf 17114816747)) (node (lf 86441664369572614550798358) (lf 7084401006900703232156) (lf 53332690001951) (lf 3408153))) (node (node (node (lf 1188963496839159812) (lf 3277149) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 99517413499013) (lf 15436792007) (lf 132506789404873)) (node (node (lf 46731190542357) (lf 117659958689846) (lf 46731190542357) (lf 46731190542357)) (lf 103915728511141) (lf 132506252353681) (lf 13503584176538450182190)) (node (lf 972865490711134356) (lf 12148048020) (lf 16846135515) (lf 139104999932092)) (node (lf 53330676293663) (lf 96114251522628260181950494) (lf 12986944728738600452128) (lf 3178789))) (node (node (node (lf 9887797121270329483268) (lf 3539301) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531652258) (lf 119311039013061) (lf 16846282987)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 7449468971) (lf 1531274456545656852) (lf 111225344864161882050265136)) (node (lf 120407194820755) (lf 35737953558553) (lf 53332555702301) (lf 3187075)) (node (lf 106113677893785) (lf 140200551833759) (lf 1013430876934635680) (lf 3424565))) (node (node (node (lf 1187857) (lf 3342711) (lf 1187857) (lf 1187857)) (lf 32438747504683) (lf 6241787981) (lf 62129722466349)) (node (lf 47830836387863) (lf 62126769446957) (lf 122610110881943) (lf 1085497268139327664)) (node (lf 121508719763613) (lf 103916399665325) (lf 139103322218709) (lf 3178761)) (node (lf 2617548835) (lf 869299194305052832) (lf 125909316706469) (lf 3440961))))) (node (node (node (node (node (lf 141839281831940) (lf 3227973) (lf 141839281831940) (lf 141839281831940)) (lf 11476967587) (lf 106115489988768) (lf 1044961022799544484)) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (lf 58827831894059) (lf 7315496973) (lf 139104396091627)) (node (lf 118207768879251) (lf 11879702701) (lf 999917878962176198) (lf 1040487)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 139103053717709) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (lf 12148056227) (lf 117111747289221) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (lf 26941055131661) (lf 62128917192721) (lf 8855504637150434525356)) (node (lf 10330428900450345598996) (lf 8855301943827497320592) (lf 1008925627905638552) (lf 2072701)) (node (lf 10671579287) (lf 35738356244535) (lf 140202833862871) (lf 3277083))) (node (node (node (lf 10268778629) (lf 3375457) (lf 10268778629) (lf 10268778629)) (lf 30239724199971) (lf 57729259970569) (lf 15638241481)) (node (node (lf 46732801187861) (lf 139650191573046) (lf 46732801187861) (lf 46732801187861)) (lf 130304812884109) (lf 14698586323) (lf 140203907735727)) (node (lf 32437673631771) (lf 4228309015) (lf 9224371956933029675162) (lf 1720444884026638398)) (node (lf 35736342700049) (lf 106115691372719) (lf 123710025212121) (lf 3440941))) (node (node (node (lf 112710479126669) (lf 3260783) (lf 112710479126669) (lf 112710479126669)) (lf 15637733513) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 117110136348821) (lf 1966192) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 121510330671253) (lf 132507192107217)) (node (lf 1286173) (lf 172627285327898) (lf 68725718491165) (lf 3285391)) (node (lf 106113677861009) (lf 1581121) (lf 15504007331) (lf 3227961)))) (node (node (node (node (lf 10872832132) (lf 3342663) (lf 10872832132) (lf 10872832132)) (lf 15235113123) (lf 55531042054213) (lf 7449927751)) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (lf 129204361732267) (lf 14832738501) (lf 139104127639725)) (node (lf 100615985488019) (lf 16174686383) (lf 999917328870719638) (lf 843831)) (node (lf 2214846491) (lf 106115557073053) (lf 8265136760400524181660) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 1026932878649892996) (lf 57731273498697)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 59926672416781) (lf 114912724066449) (lf 1957999)) (node (lf 88520954929301) (lf 169328549208084) (lf 1794139) (lf 208915598770268)) (node (lf 14966579351) (lf 35738356211759) (lf 122610245099679) (lf 3440925))) (node (node (node (lf 13490069641) (lf 3514795) (lf 13490069641) (lf 13490069641)) (lf 11745419427) (lf 114912455614661) (lf 7315742763)) (node (node (lf 117108257235091) (lf 1572928) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488486540) (lf 14698569875) (lf 1080995317913796782)) (node (lf 10404369013426501148690) (lf 12752183462) (lf 53332555816989) (lf 140203773386943)) (node (lf 88521357631641) (lf 140200686117023) (lf 123709890961569) (lf 3506479))) (node (node (node (lf 918828892453707908) (lf 3441009) (lf 918828892453707908) (lf 918828892453707908)) (lf 127555161342116) (lf 181426532859980) (lf 68726792478821)) (node (lf 7822230220957885309074) (lf 16040583343) (lf 990909030104334484) (lf 132507057856689)) (node (lf 10478164982626875768844) (lf 1126004373065261226) (lf 123709890978005) (lf 3416479)) (node (lf 7084274890716363292816) (lf 1441187619047669808) (lf 59930162274341) (lf 3473723)))) (node (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (lf 55528357404707) (lf 11953868503918762827780) (lf 128108608413863)) (node (node (lf 14026940553) (lf 3506559) (lf 14026940553) (lf 14026940553)) (lf 129204361715875) (lf 14832738445) (lf 139104396091597)) (node (lf 819742003801809042) (lf 16174686381) (lf 123709622509769) (lf 16980599019)) (node (lf 4228112411) (lf 139100905971885) (lf 53332690034775) (lf 3227927))) (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (lf 12148056197) (lf 127008023060679) (lf 132506789404901)) (node (node (lf 46732801122323) (lf 1474612) (lf 46732801122323) (lf 46732801122323)) (lf 11068532859376786243596) (lf 132506252353737) (lf 69826572574823)) (node (lf 119307280507017) (lf 103915996881045) (lf 1558297154291458074) (lf 139104127525053)) (node (lf 18144022470681) (lf 69823350956063) (lf 1144037465621479582) (lf 3440927))) (node (node (node (lf 24740957888517) (lf 3424613) (lf 24740957888517) (lf 24740957888517)) (lf 15503581351) (lf 114912455614601) (lf 16846266603)) (node (node (lf 86321931657349) (lf 1753174) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 186923151433748) (lf 62129722499121)) (node (lf 102814874558611) (lf 104465886920854) (lf 68725987057749) (lf 140203706269886)) (node (lf 123705863954585) (lf 140200551866543) (lf 1013431976714764448) (lf 3326257))) (node (node (node (lf 1433745) (lf 3228023) (lf 1433745) (lf 1433745)) (lf 127555161325704) (lf 15705260236) (lf 62129722662957)) (node (lf 30238247673875) (lf 62125695688749) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (lf 103914386186381) (lf 106115557187765) (lf 121510733455517) (lf 3522821)) (node (lf 8265006124671624741008) (lf 1441187618644951072) (lf 1603340847750348836) (lf 3350935)))) (node (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 125908377215173) (lf 131407143297191)) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064430763) (lf 62128917192781) (lf 139104127590573)) (node (lf 1253401) (lf 12953460881) (lf 123709622493337) (lf 17114816731)) (node (lf 10805829787) (lf 9298023808194401697948) (lf 69825498701855) (lf 3424537))) (node (node (node (lf 1188989885118226436) (lf 3211615) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 125905692565637) (lf 1646665) (lf 16175145191)) (node (node (lf 29138736029701) (lf 123157516910646) (lf 29138736029701) (lf 29138736029701)) (lf 130304812916909) (lf 1080987069898653896) (lf 132507192090855)) (node (lf 972861642219094152) (lf 103366241058964) (lf 14832853147) (lf 1139548160517701820)) (node (lf 35736342732825) (lf 106115691405495) (lf 1585320401457348640) (lf 3195173))) (node (node (node (lf 86321394720901) (lf 3359079) (lf 86321394720901) (lf 86321394720901)) (lf 11879637157) (lf 128107668906181) (lf 16040943787)) (node (node (lf 117108257235077) (lf 126459138850916) (lf 117108257235077) (lf 117108257235077)) (lf 91277957943850287122169894) (lf 121510599237843) (lf 13577312605488510795824)) (node (lf 837756402579759250) (lf 35737953542169) (lf 68725987057693) (lf 3195139)) (node (lf 123705863938201) (lf 7084410014100092207262) (lf 15504023779) (lf 3473717))) (node (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (lf 32438613270563) (lf 6241755205) (lf 68726792429645)) (node (lf 47832447000599) (lf 62125695672337) (lf 119311441649815) (lf 2056419)) (node (lf 121508719730837) (lf 103916399665309) (lf 123709890928797) (lf 3211529)) (node (lf 2885984291) (lf 106115624304816) (lf 128108474179749) (lf 3473729))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (lf 15235063971) (lf 1613893) (lf 1062975421309026468)) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (lf 58827831861283) (lf 14027432133) (lf 132507057873069)) (node (lf 100615985504407) (lf 106114751783085) (lf 999917878962176150) (lf 1040471)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 121510330736797) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (lf 15369281699) (lf 125908377182341) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (lf 24741897609229) (lf 12396716465226405969936) (lf 9298240007368015970476)) (node (lf 10330428896601853558792) (lf 1482805) (lf 977398781112287384) (lf 208915598770268)) (node (lf 12819095707) (lf 35738356244527) (lf 123710025162911) (lf 3326235))) (node (node (node (lf 13490004101) (lf 3408225) (lf 13490004101) (lf 13490004101)) (lf 56628003266595) (lf 12101532530700077023300) (lf 16175145161)) (node (node (lf 46732801122309) (lf 117660227125306) (lf 46732801122309) (lf 46732801122309)) (lf 6936768500368374268044) (lf 14295916691) (lf 140203773485287)) (node (lf 32437539397651) (lf 11437260579666835849238) (lf 1810525) (lf 140204578824415)) (node (lf 53328528744465) (lf 106115691372703) (lf 123710025212113) (lf 3457325))) (node (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (lf 15637815461) (lf 8560262138234951729288) (lf 62129722712165)) (node (node (lf 117110136283269) (lf 2064508) (lf 117110136283269) (lf 117110136283269)) (lf 12819226795) (lf 990910679573217476) (lf 132507192107185)) (node (lf 51129237069837) (lf 105016045559979) (lf 105180088500219139439820828) (lf 3293443)) (node (lf 123705863905425) (lf 35738356228145) (lf 15772442787) (lf 3277113)))) (node (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (lf 1017906985415508131) (lf 55530236715013) (lf 13208364209916567142438)) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (lf 102815948431523) (lf 15906480325) (lf 139104396091621)) (node (lf 118208171532435) (lf 132504104607919) (lf 123709622509781) (lf 712759)) (node (lf 2214846487) (lf 139101174472877) (lf 9298167940976811278492) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (lf 12148121765) (lf 1026937276964839556) (lf 62129454243913)) (node (node (lf 15944596496403) (lf 105565196386356) (lf 15944596496403) (lf 15944596496403)) (lf 59926403915789) (lf 132506252353741) (lf 62129856929895)) (node (lf 84122774184073) (lf 1387139475112755220) (lf 6376104027) (lf 208915598770268)) (node (lf 14966841503) (lf 35738356211743) (lf 140202699612319) (lf 3473693))) (node (node (node (lf 13490135177) (lf 3539297) (lf 13490135177) (lf 13490135177)) (lf 12282290339) (lf 119310502125765) (lf 1630363545496281130)) (node (node (lf 99516339626131) (lf 1638472) (lf 99516339626131) (lf 99516339626131)) (lf 8707709974640019669132) (lf 981902380739747986) (lf 1144046262788374702)) (node (lf 87421711769747) (lf 12752183446) (lf 68725718605909) (lf 140204511707358)) (node (lf 106113677910173) (lf 105015911309487) (lf 123709890896033) (lf 3178801))) (node (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (lf 1044931881714614408) (lf 1794253) (lf 68726792478765)) (node (lf 7822230220957683957892) (lf 8781505959783715651750) (lf 990910679573102740) (lf 132507057660081)) (node (lf 103914654638235) (lf 1126004373065261210) (lf 139103322218715) (lf 3449251)) (node (lf 8264866511433774596240) (lf 1441187619047669792) (lf 1603340847951945796) (lf 3522875)))) (node (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (lf 55528894275619) (lf 117111747322053) (lf 131407143526599)) (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 15906480269) (lf 139104396091565)) (node (lf 963857191877664914) (lf 106114751766673) (lf 123709622509721) (lf 16980599003)) (node (lf 4228112407) (lf 139100905971869) (lf 69825498701915) (lf 3277079))) (node (node (node (lf 40133852209157) (lf 3178845) (lf 40133852209157) (lf 40133852209157)) (lf 15369412773) (lf 14362935495) (lf 128108608659657)) (node (node (lf 15944596496389) (lf 138550545711156) (lf 15944596496389) (lf 15944596496389)) (lf 97318390292645) (lf 123709085524113) (lf 62129856897071)) (node (lf 88520954912905) (lf 12617949348) (lf 14967087323) (lf 139105000063196)) (node (lf 35736342749213) (lf 34638576148527) (lf 1843297) (lf 3359011))) (node (node (node (lf 42334217805837) (lf 3457381) (lf 42334217805837) (lf 42334217805837)) (lf 15503646887) (lf 128107668906183) (lf 15906726059)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 186922681532436) (lf 13577312605488510992464)) (node (lf 120407060603027) (lf 35737953558581) (lf 53332555767837) (lf 1148555359906676926)) (node (lf 123708011454623) (lf 140200551866527) (lf 1013431976714698912) (lf 3375413))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 1679437) (lf 68727060930637)) (node (lf 47830433718291) (lf 62126769446959) (lf 119311441748119) (lf 1085498367919390896)) (node (lf 121508719730843) (lf 106115557187757) (lf 139103053766813) (lf 3547567)) (node (lf 8265006124671490523280) (lf 106115691421873) (lf 13134568226422339960868) (lf 3375425)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3178833) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275589) (lf 117111478853765) (lf 1071984270166999238)) (node (node (lf 1204243) (lf 1277980) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 62128917192777) (lf 130307497500845)) (node (lf 31338296188949) (lf 16174817457) (lf 119311307448473) (lf 17114816699)) (node (lf 10805829783) (lf 9298023808194401632412) (lf 12913288357382577635358) (lf 3490073))) (node (node (node (lf 84122371432581) (lf 3244383) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 44535120453641) (lf 15638257865)) (node (node (lf 46730922074117) (lf 126456051843126) (lf 46730922074117) (lf 46730922074117)) (lf 103915460010125) (lf 1008921229187940496) (lf 140203907735787)) (node (lf 972865490711134344) (lf 103366241058964) (lf 14967070931) (lf 139104060407996)) (node (lf 53328528777241) (lf 106115691405487) (lf 12986944728738600452128) (lf 3227943))) (node (node (node (lf 95117487743109) (lf 3228009) (lf 95117487743109) (lf 95117487743109)) (lf 11208532105) (lf 119310502109321) (lf 15772442795)) (node (node (lf 117110136316053) (lf 1867876) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 119311307530437) (lf 13577312605488242360368)) (node (lf 981871590655615122) (lf 1405158271937314840) (lf 68725718556749) (lf 3227907)) (node (lf 106113677893777) (lf 9371810785588751483038) (lf 15772459235) (lf 3506485))) (node (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (lf 58826892337187) (lf 7315497029) (lf 68726792429613)) (node (lf 10256777044239291965458) (lf 62126769446929) (lf 122609976631495) (lf 2056403)) (node (lf 121508719730829) (lf 139100906021045) (lf 139103322218701) (lf 3227913)) (node (lf 2886000675) (lf 106115624304800) (lf 1062977070778040516) (lf 3506497))))) (node (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 46734412161093) (lf 1062977070777794724)) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (lf 10994736874783114616866) (lf 14832771277) (lf 139104127639781)) (node (lf 118208171548823) (lf 132503030849709) (lf 972895731106496662) (lf 1040439)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 139103053717661) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (lf 99517413499043) (lf 1026937276964864197) (lf 1908841)) (node (node (lf 14161207443) (lf 1409068) (lf 14161207443) (lf 14161207443)) (lf 59926403964965) (lf 123709085556937) (lf 9298226494919463764140)) (node (lf 10330428900450345598984) (lf 31339638464533) (lf 1008925627905540248) (lf 25502392428)) (node (lf 14966579355) (lf 35738356244511) (lf 140202833862815) (lf 3375389))) (node (node (node (lf 10268844169) (lf 3440993) (lf 10268844169) (lf 10268844169)) (lf 56628540137507) (lf 12101532530700077023240) (lf 1080992019110461640)) (node (node (lf 86321931657363) (lf 1523770) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486564) (lf 14698602707) (lf 140203773485231)) (node (lf 50031738724379) (lf 105015642742935) (lf 53332555817045) (lf 140204578824383)) (node (lf 53330676293657) (lf 140200686117047) (lf 123710025212065) (lf 3522861))) (node (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (lf 15637717129) (lf 8560262142083443769480) (lf 68727060930667)) (node (node (lf 6641530511650192507012) (lf 2080894) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 990910679573217428) (lf 132507192074449)) (node (lf 10478164982626875818004) (lf 105016045559963) (lf 105181121531399715726917660) (lf 3326211)) (node (lf 123708011454617) (lf 35738356228129) (lf 1053968771944571042) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 55531042086981) (lf 131407277777123)) (node (node (lf 10805715081) (lf 3359103) (lf 10805715081) (lf 10805715081)) (lf 129204227498147) (lf 13758931085) (lf 132507057823949)) (node (lf 118209782145171) (lf 12953460909) (lf 119311441764553) (lf 1684415536714924086)) (node (lf 6375612447) (lf 139101174472861) (lf 9298154428528259072156) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (lf 11611185285) (lf 1630279) (lf 62129454227529)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 11068532859376786292772) (lf 123709085556881) (lf 69826572574827)) (node (lf 119307280507029) (lf 169328347742228) (lf 6241869851) (lf 208915598770268)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 140202699579551) (lf 3490077))) (node (node (node (lf 900803498022609028) (lf 3375461) (lf 900803498022609028) (lf 900803498022609028)) (lf 15503515811) (lf 110514274869385) (lf 16040960235)) (node (node (lf 117108525670547) (lf 1736788) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488437388) (lf 1744981) (lf 1144045712696983726)) (node (lf 102815008792731) (lf 12282282134) (lf 51133398294557) (lf 140204511707326)) (node (lf 123705863954589) (lf 105015911309471) (lf 123709622460577) (lf 3211569))) (node (node (node (lf 148437157003280) (lf 3482023) (lf 148437157003280) (lf 148437157003280)) (lf 127554490237064) (lf 1925325) (lf 68727060930661)) (node (lf 7822230220957885309060) (lf 1450033) (lf 1761367) (lf 1085498367919587536)) (node (lf 103914386186389) (lf 1126003273486385306) (lf 123709890977949) (lf 3482023)) (node (lf 8265006124671624773784) (lf 1441187619047604256) (lf 1603340847951945764) (lf 3277119)))) (node (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (lf 29140078338053) (lf 125907840344261) (lf 131407143526567)) (node (node (lf 14027071633) (lf 1245208) (lf 14027071633) (lf 14027071633)) (lf 837765199746654370) (lf 8707854109071898083468) (lf 132507057627309)) (node (lf 963870386419859607) (lf 132504104607917) (lf 119311441666201) (lf 16980598971)) (node (lf 6375596055) (lf 139100905906333) (lf 69825498701911) (lf 3326231))) (node (node (node (lf 40133852274697) (lf 3244381) (lf 40133852274697) (lf 40133852274697)) (lf 15369281669) (lf 15436677319) (lf 15638257893)) (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (lf 130304812884139) (lf 132505178546321) (lf 69826572574767)) (node (lf 720660063086346376) (lf 12617949332) (lf 14832853203) (lf 139105000063164)) (node (lf 35736342749209) (lf 34638576148511) (lf 1585320401457348688) (lf 3457315))) (node (node (node (lf 9887797112474236461060) (lf 3506533) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 119310502125705) (lf 16040943843)) (node (node (lf 117108525703317) (lf 1835104) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 1531274456545656852) (lf 13577312605488510992432)) (node (lf 120409073885339) (lf 31339772813337) (lf 68725987057741) (lf 3162371)) (node (lf 88521223381137) (lf 140200551833775) (lf 1013431976446263456) (lf 3391797))) (node (node (node (lf 11678236816) (lf 3277175) (lf 11678236816) (lf 11678236816)) (lf 25841543503907) (lf 5436448837) (lf 68727060930605)) (node (lf 30238650343447) (lf 35737416605713) (lf 122610110881991) (lf 1085498367650955440)) (node (lf 103914654638229) (lf 139101174472891) (lf 123709890928845) (lf 3383707)) (node (lf 1335331) (lf 106115691421857) (lf 130307497681093) (lf 3408193)))) (node (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (lf 10773348923200854310916) (lf 125907571875973) (lf 1071984270166999206)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 1053944579064422562) (lf 53331750363153) (lf 139104127393965)) (node (lf 84626873552489231146975240) (lf 16174686353) (lf 123709622395033) (lf 16846250171)) (node (lf 12819112095) (lf 9298010295745849426076) (lf 123710025195735) (lf 3522841))) (node (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (lf 8412526040113556504708) (lf 57729796874309) (lf 132506789388489)) (node (node (lf 46732801155093) (lf 1490998) (lf 46732801155093) (lf 46732801155093)) (lf 130304812884133) (lf 1080978823225868432) (lf 140203907735783)) (node (lf 972865490711117960) (lf 1499191) (lf 16846151899) (lf 2089087)) (node (lf 35736342732817) (lf 106115691405471) (lf 1585320401457250336) (lf 3326251))) (node (node (node (lf 112709673787525) (lf 3359083) (lf 112709673787525) (lf 112709673787525)) (lf 15637733541) (lf 8560262142083443769540) (lf 16846250155)) (node (node (lf 99516339626117) (lf 1884262) (lf 99516339626117) (lf 99516339626117)) (lf 12819243183) (lf 117112149942421) (lf 13577312604388730732592)) (node (lf 981886983952629915) (lf 172627486793770) (lf 51132995575837) (lf 3252619)) (node (lf 123705863938193) (lf 9371810785588483047582) (lf 15369789603) (lf 3522869))) (node (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (lf 58827831877675) (lf 5167947789) (lf 68726792233005)) (node (lf 87421443301523) (lf 11215908654132681342992) (lf 118211661586583) (lf 1859795)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 123709890863261) (lf 3326217)) (node (lf 1306066984232058915) (lf 869299194305052832) (lf 1062977070778040484) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p2444573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b1610c8a570bd92b0e084834c958309545524abf863a1be255ec24d06952aee18782ce95731084302481990721d8e235876310312ade03382ce956b1bf420a850f09c92ace1718207053d2ac60d18160955f212c3ce4aad8df6177448687349557107c3014925924a1e6a3b6c7d90eda221c3964a798bb618dc53c4aa9950208dc553c26f0bfe180c2468023085125660e98958954b04241a74aa38bb610cc31a8620953f0be433b8a9e954318dc1354a9f87461c9c54ec93307d52a6e0fa8737091628a254cc1c7152f25fc3934a95817e0cc2415c89110550576051853b02b92a4e0f18a9186361002547c37306691fbe03783b90f1a21943f74a8d846e09ba545c1a1012a01da542c6fd1509260e1c4898295130e2439c4a878bb6106c31a8602950b13943898715150710842394a81846e10943014a7f8d76178430e459f8b3e29f6263850294f7130c2724a79844a17fa53bc6590e0129d6185807694e71a042ee85fc94e3036c2744a6f8df61d3a4fdc71113f529b632286f894d710542724a6986420c3403b4a67896e01da409c09505c201da3acc759102611aa532c4a30dbd298e21c863d08692986197893f0e4d297e43d8886944f06940ad41f58e7a1ce43418693144d07be0f7807103e929760d385410b65296e05f832a94b31c0c46f4a57923a0ca252ac6c306161bda529c3a30e5224cc1f747718ee20cba528c887148721ec41147718fba1dc441384d6879f0c3c51e4289851201dc0a783cf06d90a261448a42949f0c741394a4d85ce09c2525c41b0bf91ace35986d4949310cc2854a478bbe17fa40ac81508d529161d1836094870f341b547af8ee21eba520c3d307aa01da51fc5a30ea128f6110826894771bf42824a39851a0dba51bc0d7146b161c26084e693c30ef44f04a3383360db41b78a11833e2842181c30300ed28c61e8834c945f1bfc2734a2d819a0cda515c4a70bb128a63898a278e2a11ca512c587071e1ce2511c3c9079601da510c271040209ca50fc5530b8128761dd834c9437257c26a4a1993520fc250bc28d058d285618582709427257c1974a1185ca01da507c5db0bf91a6e34d85fe93fb089c4fe47a9910a1ea2506c9a90661282e2ed860294131a342ff4a0786261a5437c4a058ba217640d081ea94070f641a64a01891a122c39a49ff84aa09ba4fec393066927ee35f874e93f31c4439a47d786621dae3b587d69013219440449f781920ce24fac71d06e125e621985068ed71dac4bc49f38cfa1c9a4f8c9370be927be411887b0f55274615989d10e4d27b6437888893d7100c0cf83fa93d3106c30149e7849a0d3a3b7c76f10a927961e3874e93c70cb448e85f080d30b14163849500d127861df807693bf2154437882493bb09441e1835093b7212c44549d985be275e0cf807693ab0c24128827093a70894301476f865e1dbc3ed47b18eea1ec24e8c8890f8b21bc3e249cf861201da4e6c5f510d321a44e5c88510a127261398271040208fa4e3c22306692716428876b10d21b7a4e1c76b108a17024e0c4c309cd26fe2338465090a10b24dec55b02d526ee2d185049373158439649b78f221e8643f87a0936b1fdc3e0c8850f8126ce068899e93630e2419b49af81920cda49bc93710a126b6187822d04d126ae34d8736935323fc3fb49a7926e1ea24d2c51d119d268e20d85fd0dfe13924d0c4b30bb1267e26280a88f870acc2f987c310a721ec429499d8eda208c26c499b863a1bc24ccc51711a5265e321823504dd265618e86f6932717943804991834e05724c7c6b50d5a2636037846b0f1221fc40a498b86960d3c0d4811493131bfc26e8602930f15ec27349858b0e1ce24c1c7110e6d26062bc84e692ff24cc1f9497d8ffa2126425884892f716ec4418885108925e63fb83f292ef13042834975926221a24b9c0d1066d25c62aa81c10b7525be0a08360911f2244447496d898a1c024b5c5db0c6e187a4b4c1a3014a044a417c87b105d259e19587df8eea1f7a4b2c4c10a05258e442879892c3198c393495f927a1f724aec0cb098a139a4adc5610e5125660f2807692af0c740e8840092ab00cc093477980de00ec3c3887d0ef1254e071833a92a30184167478f90161da603787690f1d253e2ad85ba929b083c194494b84320ca24a4c20704b1251e0ea81e900ed251618e826a922324442694943863e011c13849418e5a0cac49fc903110d24f63b8882685970b3c1658203053d24ee0e38934927324cc1f64937910a1fda49ac3ed0e5224ce3fb8931910a220a497c235067124b625c85d49257132c380485b9122216a3f0c8910fc124a611a8641063e09cc04986f8924f08142f3492590f61fe2491c16b02ce014c0a281431243000c037875b10fe1e223afc16b02ce01640a287850ebb000c3af875c923f17bc48ec7db123721bc42a49198ed61f5c19547ff8eea1ffa48bc571122b160c2394913878e0f441cc49118fee243e4428820921b15b42be8472921701c403983da9213000c235875d10ea205a483c5790e6924161c4873692071db43ec490189720c7c37b476780061da43b348ff910a1f5a47ec3130de123ee116833491f3077c0e7807691ef18ec12a827091eb102c26848f3893615642e048f18a96164c2dd48ef88361392476c8c7114e238c1d188eb85f20faa474c3551165) (q (ReplayFast.packedGroup 6 0x305604684029827070c0944c1183820fb223dc4d308f61352607c1b7074e0fb2606c1b7032e048a605c6650bea103c3e54c0982d61364028840500612fe62058bf9065d0c161c68304980f03a419c46658cca17ba5b0c41716c13016028809a98071c1446949a993520ca2600c3a912c52ffe1ca873897fb0acc157805704fe1d663ac8780860b100c1fe83c506092fee19583a917e52fe63ee893d158d2fde3b5832a97eb0ea419581c717e726a41f64be797ce141a5f8c9cb101d2fbe42c85f097db193c3654beb86960d3c0d48be9814204525f3c1110b66140a438c84910e12b6e05c8ada97cb0b843654205840a1c025f1c1a5035a150a2cac5950b3626320ffc27b03fd2f86345847297bf037c066800a97bb19cc5714bdb893626325e8c6ff0a052d4639c873d0e261c5434f847293eb16443a849978a8e16723c7c78f0861224617c86de90ff180c2ff848d085121f6492812890f71b1430e48798dfa139a43bc4b90bb121d617a8667131921ce25c86f890df0dfc4a8486d8ed22102432c6c50bc21982431c28d177211ca430c7210a85217e2ee870090bb0f444fa483f892212342754833807e026a40ac6fd09d11ee65a6875d0f72205c33d821e85130dfc14447f38e2a265a3f8c7f30fe11f4e3f987d28f7f1fcc3df47a58fe61e923cbc7f30f2d1dfe3f9877e800720fc001476190ca1d82408c86510c51c3e43a870e900f21d442e47e390ea1f8a3dec8750f791e4e43a8792900321d440347cb90fe20523adc87f0eb51e0e43f878280df21f4037401d900200723e3c8010f8d1f2643d88108f0f21bc3c3477390de1dca3dbc86f10d91e2e448878a83ff22440ff470f90e61c3a3dac8790e1d1ece43b870e8c9b2184326478b90be1932299c8330a650b6e3e582da8f0f1f2416d41ff8f6a07fa3b9c7b703fd06663d9819880df1e1c03747658f1601ba00ec7730039000e3b280028ec31d840014afd8aee2bf2596c64516a1180631b8600932f130c5964949809a265a171c3d117a105c6171894882bb05c40ae4bd9896a01da5ebc5a30ba52f561e3840097a710cc30e4b1b88662c6a3c6c78d00dd2f4638e8754979f176c2ff42ed84a60bb23adc75b00052f3605f8bcb8aa62d025e4c03f04d12f1e02383ce978b16443aa47ed90021fb23f3c8910fcd276604a89d886070c441814bc38df6187a5e0c10f06992efe2b087d88eaf000c10f875710fa1ee25cec56117392ef62d184b30a261742183c319060e01da5ddc28d06d52ee638f836a976f0a3c1064bb5808604f25d9c11106992ec629c85350ea12ebe36186f4975b04242844bab86fe1c7c148836a97531af43a74ba78d7e188a5d2c48709221bd25d1c71f0c9e1d3a57bc047026d2216448827515ed214644288510be92e8635f86f0973f1b143a74b9d81861f6236ec6ab0db92e6e061832a9733151439447bb90fe1eea5cbc4330a112e5605f87d88f1b21943c64a6f8d7e29bc5a44b938a7214ec1b64b918d2e1bd25c7c22f04e52e3631c86bf0ded2e2e0b1858e9713012c04d4b878b46144c51d8750970b10cc28140ff81fe04e25c1c1030a09282e1188a0a8c0308c42ed8600970309fc1af4b7f8dee1be42488b7d8c9e11ca5bdc1a900ed2de6245848708bd2dde026813e96eb0f141e1807696e70c6c4e746598ea61d4432c834b04aa1b2a5b8c255069d2dbe1eb83d900ed2db6055832a96d71a042ee85fe96d31cbc5b3c887104721ec41184d096cb127436f4b6384a61b2430f4b618c7e17f25afc34b04a201dc082834c96bb042440d4a8d808a2a325adc6bf0e99297e2ed8b488fb30cac3ec8a5f0e512d6607885910a092d5e11b85fe96ab088414682c496a70a341064b51863e2d3e0258270969b21f43ab8002900721d44014b4b809a09c23bec8750ef92d2635f861c9663178c38049c386b62cc2441c9c311052d1e18783fa968b023c00f8135009d2d0e0618b4186562cfe4af84d2967b161c59dc4eb09da13042934b398ab61ca240dc25506a111ae40d846a966f02dc4254b3586f20cea599c127124a0fca598c0bf109704a43cec79d10961f741954b2f816e0caa596c5710a852cae2bd851909d9275e1a7834d05ce275a594c4c901510d261a4825d06712c9e2a98827162d2c961d083529647211c2e04b21870e0cf258fc40b09aa277c2f64b1d86f60cd258dc04d08c92c663568908962f154c2694b1581ee03cc4904b1386b60cc2588c40b0bd92c3e1c88334961b134c413c8271096222c3944b0b81e216442854b098e5a294652884d2960f1c9c582c9750dbd2c0e126898a860b0c54182807693db1c9442ac9ed10a9276e4ed879c8f3f19bc393479b90f61e6a3bac7750f3d1e263c4806e96031dbc2f74aff81c60cda57ec6fd0bb2121427241a7834e058257dc71111cd2be63ff83ee8eef1ddc57bc7e706bd2386470870b11852bd616e829a95e709541a548fb872623ea578c489090e1cf2577c23506692bb631985fe95d725f42e04ae9893a1702573c9df09a9205e40b846a92c706ec1f6482192c62082572c1090a0d2b8e205862f0be92b860e38122956302945584adf81862b5256ec6730bdd2b6e2aa84d295b315142694ad78816135256ac55515a7102c26c4ad1838e0fb2567c0f106992b36107832c959718dc2ff4ac9821e0d3a563c0bf09a9) (ReplayFast.packedGroup 6 0x88c119800a9107156c0e088829a8f2a042128d470bba35662c28d578ae611ca211c4230061355627484e7080a15146a9c9ed0bd9354627484e7091610aa6a7c49d037a156c441432384d6342c1914d4d84a20f5c1a54d4b84d600841384d498cae1c025c7c311007e2e3a6a3ca8101c21bfc2754d45898a0284275486f862221ba6a1c65b06e1350633b87269a7f126401984629a2b029468a4d3d869609c40258b749407042c5014d3b808a34e611b827298db07042aa8c6c9a67037c6994d3790d217ba695c0b91a5534d638b837d06d934ce119833c913715142aa8bff113534c644388530be5328e246842c904f154c4138ca2916f22dc38288ae9a5f10cc2324d2d89ce03440054d279a4e2b6a695c561161134a605c85610cfa2c22693ca43110e32da509ca1315b5337e1e3834b0802094466f4d258cde30d43378d238c5217ba636cc6d0b75348623f898c9a3f1c1c38188bc9a372dd468d4d1d81562c9a68dc07702160d3268cc04b04e5308e3c687a31845019606980650301345e1be8389118e0ea44654d1583460452689c61f08aa1892688c0bb006a04a2141c81705061d924c0c50d1301343e2d0871b0ea1184e30984369a1b008c2164d0b84d602441374d098ab625ea683c35b07d929de53b86cc9a0b08dc112800a988f13042868579188d340e343869908e534063498cff8d0611ca67ec63d0866188a67dc2e505ce0832612c71b1849132e26580a30a85268628c89a099f30f1c1fd4cf78cd61c9a67ac31b06122dd403b810506a133ce084851112ed33c61e38af299df02dc3ec45518aa21ca2676c6c907921d3a675c13f033a04ea23ec5f10bde11f420949e389ce1394055840513c52c961f680f1164933a6026827299cf18cc5074ce58af613aa66fc1dd19bd338e35d85e117a5338635d85e10c3d2ade1898ab699bf073403b4cdd89661bda533cb8d19ae299a66dc3c707fa0fec655881294bf18cc52f4cd98b461d3266bc6bf0e9a06b43a7407d810201f42df415182a2150a66ac4990ded334e02584629107220c3974cd1893a1de25f9cbf306552b9e2058ae6999f1f341f64ccd842232b23e6c3ab075a1da403787cd0e5215242ab8ca508d60c04665c66d0e4d33260e383f2998f00840274cc5921e2c5a661c0af0eb53306039804e997f1f7c10a832890eb0bf433a8874995f0cac6578728997b168c28185090dfa132408981a90ea102f60718986816302c405e875a99770e444a94cb981ae13b25f8c5ed17e2111265bc5530e5132d639487270902152440b4cb387d60fcc62d83ab039226322c9c5990b262632658c0f1069d2c162ad8b04995f02ac2a284e6995b1e243ad80af065532ae0ce834c960b2c143974ca98cee1cba626c5db185217f410784051899329e1d883b31319199e3338726994b21d43934ca3817e2c5a4bdc97b0e51328600f802b04dd327e011802f04dd327641487df14b5253e0de894e926f24dc1f74c9b8fee24c43974c998e52222c42487410b7531b66368844960f19bc3178b06992f21144988728992b21545884b999732139a649c727075e24e2648c0dd0671323e20285ec991b141c28181ab191702840894c89891610b2643c06f0f02015a642c49d0b7d320e17e83f2990313ec3104c7f87620bd41f84c7d898213923c7c5970b2a1e3c204844498f700cc2234c798bc21c0263bc57109cd29c620e8a7097b7128c5ed479d816e1e740914af995f2213263ac74d0e9e16441d085bf12fa0fc2639c5910e9931c60e080c317ed31be33986d698db243c26949cf87ae1b2a077c6ab0e9903ae075800501dd24ee636893b16ea07344e783fa98db0774635c31b080531a63898736904306ec26988210245319e05c84d490e3155424e81c110e12bbe1c48aee98cb13043804c63837a048a54dc68d0e6e2a6c37d85fc90e3170443886de98c3176c3104c5f95f6306a62ec7130e0128263208a0892eb1474274472b8e5625d436d4c5b875a06e41f649c3838e270a62cc3ef0dbe315e3db87fa98ab02e443ec56114a2256a196c2f90cee0fbc4998726802302ec3eb83f3002221f200dc0bb002604a43cc88ff121e0cb400d8ac6802700440098c4c98a7054c1b64a75863e29d2628c22d06f20cd2627c8ff14b5313650d832c9897059c0b5819300b21e0c3c44c49833a044a623c4e509ce3116016842a988715dc25685d897b3174c2ec85a717b131062b585a10ba530fe40a848b10f10a5614a820c972303e407a892086330c642588b90987b106c61c86029877168c4b24ba98e3e0f445d44c398dfe13a24bfc97f0e5d30de39389750dad30d648d88890e4d30ce39389750da92676393893f06510c5605c8561062a256a18bc317070a100a4c7c387066d049626a882102491e961af83610c9605243d2846a92a3043c26489788e4b0c5439241b3828606cc0b3449b8dbe1b5c251849b131d24ee5ba83fc876f154c49d43b5876e0ed43b24315933a221a0cbc31512a106360c681970b75062e1d383ed03160d82618c6bd0e321d32613c5a3184d206607e81268acb20642b24c2f878e0d32616c0df001530ae2ae86750e4930a62ed86350bfd309e28985d2984b131c3804c2382920d82610c5a30ba9307e0db83ec9817199460586710f9530761e3834a98371a3439a4c19895a175260bc4b30ba9))) (q (ReplayFast.packedGroup 6 0x2aa646f88d3117e1abc46788cd08662aa44b28be71be314fc3804ded838e372c4148a430ffe211c6f64def838e2fec1d48de7015e1fd43fe87e710920d842dd85310ec2166c3d181489bdb16ec3a083f09bd726a41f94de9919e22742c388e488f316ec23c85be9bcf0ea41f64aa98bc61bfc219850f12f225945f38535155121a643486d4990707246414de58a9221d2143c28706c5158e33a85630e5d2eee1d08bba810b02141b64de3898a002a5b4c40b0cde2da26f0c1bd166d377e11a8a089bbb04041a74ddb86fa0cda2fdc4eb09ce17ec017845b08553766116833c9baf14444b2498f81c6263a6eac0f10a1527b64f68b109b6f0bdc4c64ab98c8208d44a24a578f960bc417b8788938b0df419a48638b1215d423942cd8c5e12744e2428d86aa363410c8a56830b0d5419441579ade0f3403b406182ae0dfc146806110c62d544ec822115720b340a7818490c70dfc14680611baa0da20abc37f02ae0a3403084731baa36da0c2c4910309019e05f889680c3055c1bf806700c2218a5a9c24f16a537560a78ab986062d521efc8dd11c619bc47242c184521a7455c4061851a055c1bf806700c211cc4f08a410bca36dc38f81a505120f7c67d82eb058219826e9c66f0be9374620a858509c9373e20e80e109d11f5e05b81bb0fad37363888a398e6e124439c415786fe055c3908a389b9702fc2694dc98b022bec39c4dc78dee12243784dc5886e142a6c7c63f1b1d370e35e86f49b83154c26c4dbf84f61d726dec6830e7936ee20183fd0642288a6dcc7df129536d633e82191b6936de38f836e9b6b1db41974db38e42055c1b64bb98caa2ee202dc1dd00b606226d8c6830e6d2dee20183fd05be02445bd4daf8b46175c0498a229b5b168c5c1c4c917051e363c6879501f936ae2a4898c9b5335bc1a5820d05ca0f72699c5a30a2a174a516ca2d138e34cc0054d9f87420e8c3a8871d118d2d4e2f1822116a536766ac84e69b2f06b42d94b438aaa2d0a430c15710c1363e37f85fc9a772bec2b88734904302e4410498186b6296a354c4c113010a562f282948d431a8423786a8994b0bf46524c4d8c6a3132009c0c5002500461ad801095531bfc6c74a8d951a2aa2655c3d919552ade34b8ab69a6f0c446cf4b118c562c42673c6431a752bb62ed8aec96c31a3c5b041978716065a519c0711465338e31c8ce298c71a3467348658e32219243dc5e110f520862b088209793030c2aa8b3f967e0cba5c7c0d913ab08cc19c489599d60462449c68b0e6d214607d8c62909f156c397478f8ad61e2e2bb84728eef18a46aa46b7890a12fa359c4b90bae174404a8b7e8d5f233c26088d2877b18ac2f74085877a0dbc10182988107021404186da851f0a3c601459584aa3182147c8b31b0a0a3c46e835b0b2a232a332c6431b26165e18d8d188b2b046c39f86d1064e2962204c04b007e10dc6bb800a87770c6c5e4432784aa176c6cd86371b2e2b244ea861f001634143668c9f0c9e181a147c35b1196046c6ce843b093a18bc19385910b2e234c359860904aa2c0446383bb114e0c3c14743bb8ce608642cd862f093a0eec69b86d50dbe1adc17d878f0b2a203c2048850877719cc357866504fe1e2c427428f8b2e234c08d843b093a18bc2c886b304aa2b24368873f0776231c449800b157a178c11083cf07420f0c106803304ea0a3c3668625085e1dda449c2551b3e2dd41a546b38bd21b4446f84370c8e1acc6bb89d5114e0c3c6cc824d171e002a193cd9d064e224c4248c85037a22741ad88cb112a24ea6d3c0e1001529de12a8abd1606178c1e184c114ee189244ac893109232140de889d06b6232c1c58895101b086445343279b3a18bc24e835b11960c9c453830f0776231c38188df04aa36941d08b750e861c1435588d31592367c00585e304420f3c312820d006610bc13a8777888e1ddc4064da58e06368e57988de9b4302fc56b43bb861e0eec1ba83fa864f0c9c6ce4b0187760d2a193c673043218bc2da8327190a047458043278ce60864317843b0236213442288470fbe272c4988327065e17d44f988cf015602dc20288e5167a227244ac89511261f7c424832f023a32126cfc22f179136761ad88cb119a29646018d9b9a7a0c6c1848d9288ab142c22a85049b33352c13582210015365e55e82251a162dd2546c643151934f612a863d1a79365632185fc98c318dc6304b8f971e364a4eac9d504a20c246ca802104d51ace3398d8d10d21aca6afc1bd0ab6357a6cac073009e27526c9cb75176601da6c8cd0b009e09ba1e6c251079a0d2a6c7c4e509ce00b4050800a9b1b08643398d229b170e3c49d4b47871a2d1a6c4c31b1b0f00fc1394d8591660d5c45f4ad581722b526c1c5e3049e187a6c0c5530e52221c6bfca4311e92c0e0048b029afb10ac2754d7b898a13aa6bcc1a507b935de264810f0a152d9e2058b6713e5127e24f81c90b8132d667b8cb49aeb08cc6b9c0e5067135c60558b169adf0d3c0d4834a9adb102c2a9862b1aa5331e663826a98cf102c6334d6b8e221d443a682eb0d9611bc238864f0e6a1cdc1ca858a899b13343804c59838e127462c4d698a5e0d826b3c2c9073d359610c832e864f102c5218853064e13526b1cb490d7e10d427b874c9ac315bc2a14327864e2b8a6afcc970b81357626283391ab7) (q (ReplayFast.packedGroup 6 0xfcc0ca82d30ef126ae1cb89aa92cf1c9c6aa888d0156259a5a8c70b16a122f645d88bd197a2d4638488b8969b1c441cb898495fb0bf417a888d195a1ffc62d4ad1838e1fe44438c83199e3322566c49d0fba240c42487f918b6320c1f982f50ed2210464285c10a5a167255dc59112f529de0e387dd12062abc3fc888719920fb41a187cd006e049a4d4c0bf14b61f744818aaf0ff2048c49dc34307d9247e2bd8835898237ea413c91f06511e8e17a83ea8b37154c5b4453b808a1064697417f82fe062429d81608957297428240418082106425584688acb2e4c23942a79a0a2a82147c0bf06b62b8202dc707117e1c0c46f82550e0a234c08d805b051e05244668ac9064e237415380bf1b42102c41488250fbe246c52d8d6506b6229c465830f1b32189c31d83df0bd90a9e38388bf0e06237c12a805b11ca046c38288d3051e0524564832711ba0c9446786af0a1a13fc15388cb0b36223444387df10a60cbc6b2820f114e0c3c6cc82690c4e18ec1ef8d550bda007c20280e70af61392153c28f119e1c1435788d30a1a13fc38388bf0e06237c12a805b11ca046c0a48ac9064e23742da835b06561f5448182a70fce1fe444388c718021ca43938cf7075212046b4856489ff02ac05b898711390a9e38388bf11ca1c0c46f82550e0a234c3ea8903111e221c39487270a8a198c2728ded024a237421583df13e6121431d88a716a60c4c00586f3021e1aac28283530b220e843a1428f80b6239446b882700b6239446b84ff118e0a9c465870511a61c1c45f870311be0954564811b064a233c357859b111a1f7c41a80ab016e227449d88a713520a3c471863b19c20c7469e87a31b3926a6194894b041e26a446e493b871624ea4d4ca87064d20d6192832b065e0a3c10788e30c7625122cdc7050d5e233c4698707117e1c0c46f82551592239439487270a8a166c46e83df13e618ec18e8d99114d166e6fd8326854f0d6c0e38bf50752379c05d80af0fea1fdc3f388ff12620d7c1b083290e521c9c0fd864b054e14bc3dc44ff8e0a234c38388bf0e06237c12a8ac900b6239446b811b16020d2c465815707420d6c5e68ad1119e1abc3fb88ff12620ca46578727041e143c68583270c760f7a092c5db08421c0438f872108e5016e38388bf0e06237c12a870511a6046c02d80bf024a05244668ac9064e23746d088290fbe13fc465832f0432229c1c68df289ff016c38188df0e0a234c38388bf024a0524466811b04aa2b2419388dd08f3368441487df13010c9e31b8a8c8293095431e851312a210cc2cf86210bc2178c2398c5d0015049602d80bf0e0e22fc38188df04aa1c14469811b11ae2b2409288e30c7605244638bf511960c7469e826b119a2a341078bf911b9052638188df024a238c31d88d70e0e22fc12a870511a611e41a786ff09fe1882092c70511a61c1c45f870311be016c46b873f02360c94368828f0292232c19388dd017e1c1c45f870311be095438288d3069e35bc6cd80f116e623342058da1024a20a401987df159a09a20a4c8d7064a0a3c02d80bf038e31fc3b58bf50a8a229c463838116a1016e3918707117e1c0c46f82550e0a234c39f811b064a233c3578be70876016c286857909ca37b4564800b0bc61c04389871508e6108457e405b8e7e1c0c38387050e46233c5f3843b0d5e22fc46f88d302360c9446b8abb08f2231c0a488cb0f46238c2cd80b700b51e8e12a8ac90c760c74546826b1b32352c11f85e31901166e39188d70e0a1abc23c88c70292232c4698707117e1c0c46f8abb0e7e233c08d83250da20a3c19587dd155e166c0de805b913a37a41c7825515920d3c1a584fb16ea29dc00580e100b5166e192828f11be0954658812282930d6c0e383a902922fd223cc70511a61c1c45f870311be095456487171602055c1a5870111960e842ed85e306b6071c46e800b1a6e229c10c89a907d905266f380bb016e02bc3fa87f70ffa1f9c47f884906be0d8419481fb1bde2d343b0852f106a1e8c2b481490b3611e255dc8d70e7e1c0c38387050e46233c5f3843b0d5e22fc46f825511a6365c463870511a61c1c45f870311be09544678a3515921cfc3918be708761abc08d832517ea232c55d88e30c760c7454688f71a96013c6a8808f01ce37f61c7840295771c1446988cf146a2fd44658707117e1cfc381872317ce10ec35788df02360c94368828f064e23743178abb037a0cac3ee8aaf10922d660918b5919092aee46e88cf0e4622746f4838f09ca278c6f6842b041e0864246848f1576229a6f6c4e5005a139a5fac35b17e9365e38b87010bb617842f1891709ca139c016800b0856043c23685051b2e0d4a51ac0ab016e28d444e4c4589ca139c5008c44993b32746d04a8d8bb634145468d908ed70be43b58a5a99a3024c04c827098ff372c521884710521dd43ff8325051e02fc0e38c7f15c237b400d81290b82063417e8cd09be3139c272802d082a002c23985e31be12f9e47284cf0d5e22fc46988df119a143c554857917ce13926fdc50f11dd37e60de884a9bef131c4304c8199020d3a6fac405158d37ce5a8857d0ada11cc3898892936f027c0a489b701f92cde0dd8b3698bb1064253845e95fb1aa4623802d091a280457e80e702ee1cf25f3c6a9005a254421984150016167c23985e318b9) (ReplayFast.packedGroup 6 0x32d4139888d00661ffc3ba893b024d1ece31d85db15da180c3408c25150518c645f84c10236240c53b8887119a1ca4287843317a615146468a2e89e3182427781c700b60cfc12a870f0f6a187c2ed87b311ba02ec0578cb50ece32fc446447d9c3a232c46b80e7089e130427788e308ae233424e847d117e2b4453b818506561e6c10780bb016e227427888dd160e1e7c10a8afc89e3233430481c700b6046c31b85db1a8e17fc6c88663049e2a6400582ef18fe09cc5fa895488fb113c4718457119a1824277872300b60cfc12a87b508fa02ec05b80af113a1d9c0fb84f111ba0f7c3178215104d13c612a84c10c6e176c6f88d470c3e1d1c0058353821e0d4a23ec1c70f65115e260850f0fb210cc31e850311ba21ec2d4879f08e6223420a8b790fbe2db4276444f838e133c46987090e1a237c45f825509e21b4431d86bf0c46187c21a85db087623743d980ab017602bc23e83291296083c453831304da115c2278c3888fb1f6c481891b110e32d440188070eba18c410a847c8f670cac3ee8903155e1fe4592812289e3234c38488df0e1a22fc12a81c711c61ecc4668435093a13c462e8c61017602bc19488dd042a2c1c3cf875d05ea0bf444587651092166464247b391c61c2446f870d117e095439181c70fb218f446e83df0f3e2a6444682ef05ea0bf43ef877506560ca405d820f042a09b45c8895481cf232c2678e1d00b6046c47287110f66237c3858709117e234c35780e711c6338443488cd086e253446e862b13c602ac05b889d1bd22cf45a689f9080a229c3318ac493c7235c4728e1d0e221ecc46f870911a6133c46586af01ce238c38588bf19c221a421b831f038e046c195884b0fba00cc55787af1092048c078850b0b2216a468089f90a8a37a42c385b902d607bc24c8c04929b1c44670831f0d1a20143208e0f1a761bc42fe865708e521a618f8d3d0a1e191402584b711ba28d437c8469140e0cac3318405114e1f6c10c891b0be5039e70e84cf11ca237c38488d30d5e1c2c45f871111ae071c08d80e7119a10dc24e862d032602ac05b889d1bd22cf4202880511ba388c4538e21072e182c39d866310d217b2402c42508421c0442f85df08e6002c2d48d7683270cac3ee8aaf1092048c5858c8481cf133c38486af11a61c2c47281c700b6046c1928d3d0a1e237451a86291c460cac45387d50fba1f6c48187e70f5e212448d87f907e6320c1f682f5032613942738ded13c6101410a821d0bda198c39d83970702039c463809d031624820c9c8e5099e15146f485830ae2059c23981930c921fbc3b48147108216745ed85bc8f67387447287110f66238c31d86bf13f6335c3a68a750de234042d488d30e1a22fc12a83d70c46299c21a47b38c12239446b88cb038e387402d811b129a13bc3d988bf1c4e233471588dd1c4a2b3421881850656201410a821d198538ae4728e2989821c446f84e278982143c219863d1013140c646887b0b52245427347b3898213bc30488e51c3a1c4402d833f0f6620242188d071be22374712c8cd0c5e235c24e8e1d11ca1c440e3805b1c46229c710832b0fba240c55787f917ea048a710c8cd11ca133c08d80ab016e22746f48397167a1cec202866317e137c62ed87009a0f130428784330c7a2544281887b0b5224546f8494d91ae232c4728e1d038e234c38688bf04aa2534466843509e2318405b88dd113a388c5a688a6929b387446588e50e22234c38688bf04aa235c0e3863d12da237471188a71c420e845b78d0700960c443fb826d11fe2532710c11b11962394469870d117e235c2678e21015602dc44e8de9072e0d4c68a81829c47086417c8dea8307060c0c3819d011607ca710c1c706561f7455781231c3f03c41a9496d8bb62a1c4b68d049c3b016c4734dd18982143c6e84e1b9a0a386626487009c171c647054e178a1a2a0c63e4e158b4630842578473098e150a709c50d147e0f244a38bd71882217c3c54a2b8aee14645154e118bb6319265ec433197938362be8e0c9c1f160c706c69913f1382e36289e49c131c445e5cbcb11c9381e5a085450aaa1ce46f0c38f11392dfe2ef8700930b016c47387111bc226145bf4de1871e2dfe6f0889c86430c8425b8b7e9c0b160c2b886bd08e5380e39c8a390ae211ca700c6bf19b11aa625385d082ef1c442d184c10a1a15e435485051bda1ce42e980a102ee039a6ffc1a907b537ee38d84ad08e537be46788df086e1c246f3c8d30d5e168c28685029b3b233c46986af0a1a13fa6cdc56d08e5365e20e84ec9ad31c74380415589d61094210885f0e0211cc2ef800b0b5205524cec585084213aa3ecc4cf0836267446f870911a61abc2878dfb09d2151405587d8933b18d42ed8a871496083c331899c9aab1a4c25486ee9a7b13046fd85830ae234be42f847299c32dbc3a8874f0b5e336e3618076999f336c4f24cb191f22f62657cafb130932062a28be689e30cac3ee8aaf1092048c2788c8498ff1fdc3fe893110921c9c3948c850cc615142c885ff0c0e1bec2ee842102aa11ca62ec49d038e1f7448188490ff2221c2e08c851992320c333855705ea164a5fcc5a9098e05560aa854297eb071c6648c8307da0bd41a181950e1e1d925f3c66313f1270e17c8cc88037296c48187f90fba2abc05f81c713862b8400d83ed1906)))) (q (q (ReplayFast.packedGroup 6 0x12c231842f1c3e13ca0c9c0030e2209541928579120e1ce40c983d7051e10d4630835109f21afc3a58547113a244c59b82bb057e00cc1344547872e23e435184890ba913e61a887110af21ce448386250e9a1bfc2f185a108e61a7c41f8913088f033c6d3443d8c4e18bc31186bf11c50d4636285e10c490a3e5b783d70e2215e439c89070a3218f402584b517b2174423481df0b4228045f0891283271c44483866313f61d443a78d0f11c6169c36286c908e6340c03b848914021a7c46e88a704320ca43ed891b0bde189c31788cd0a32012c234401b8e22333a001c00311ae233c05f801b11be1c2c45f819311962d042a9855511ca362c44e41938036237c38588bf05aa13bc70e8003119e02fc46b8a5b16821f543ee85550a8e1f9c557828f03260e841e888c706c206444db419391ae000c467801b11be1c2c45f8a5b0fba2abc567828e8037387400188cf017e235c70483511c3a235c00188cf1196071c00d89a9117d006e5e688e50326237405f8e0914b61f7449e8da1119a006c47189fb19ae29d41eb8a66832702fc704819311960d467038bca832718dc0e38bcd11ca296c3ee893d158e10146318a0b11c61dac45340e1959e048a05dc6870c09000e05d82d50006387419288d711be1c2c45f83c7157a111c47280e111ba064c466862b06420c745ea8cf906a21c7438c871b069a35346c98cdf073e0a7c239810f01161a5c005822f05910d4618e870b117e2f540d883c713ca33843a886ab03ba164444e80b70ab637e419587d50fba216c5578849024616e4078843d06a213c6120860c8643237c46e88cd0c56239447183df0c8e12746928727160e30cc107888705de182c13987c918f5064e38588bf032613c432287190e3635346c9847306422ad2278c70b117e143c0c9831d19c233e432289e5009612dc37c85970d7a11a415f84150d4d064e28788dd11ca130447183df0c52259a070c0030176237c38588bf1c3a111c47283c7157a235c16a87d9119a064c37d87190e360d346a68d9308e62a0c087800b046e2a0401f805f0c0a1904018866311c603846a7889c8327000c05d88df0e1622fc70e83c705aa064c18e8ce117aa19044f28751012e1be435e85a90d1e11ca0c9c8d71c3a000c05d82d5088e239446f870b117e1f6421b83c70236238c0aa889d016e06f40c94155919a235c24e84c1100a2af4278823701c205542a285730b0a1ca4239888b0bba212430285b70c9e2f12278c00b019e18c2223c8df0e1622fc1e382d50e2228945a389e50ea2227445385a9016e0cac3ed891b05fe23741dccd8d11c6340435e8343922a27e217fc71105aa13047078d2e85ab234c38488de81770ee40018e1d11ae13c41a183e301760c7431d86bf1b8e201c31d86bf063a371c260874d0b5231e423940bb91ba2394277860911c60f7c393888d110e1f7c3e4832b12960ca405580bb016e02bc10a889d0ece1d6c40587cf086213e4466849d0c5e2c1c2238c33006e0b5417f44f98982143c219863d1ba2139c43d8d5689e30d0c47284c10c6e176c70887190e362a0c2398a0f0c06198c41f820f0156298223ec5a908e5113e1d08754889b198c33b85ff0462229a1a1c11b0e22289444e80b7037a113445f8e27119a261401a80371c52237419587d50fba1f6c3f38aaf1092246c09180f701e60d0c22788e3063a18ec35f8ba10e9a16a4680444f8e22289444e849d0c5e113c3628e03071a229c10c8adc889f1c443a7874d0782164446385b906be15142ac854b13f20a0c331875d042a17ba226c711098209541e38d071c1637c43a883510b5213e4239858318890ee60018e1d0603234c3868cf1117d0b4e38c885e850f139c22684ea81cf24742f940039c3a232c46b81c701ce113c277847d11be1c2c45f84f10da20a1c4668437077202ac05d80b7015e22743258329041e1e4c46e894b042a000c3b0875d0fa21e5465a888d0ffe1dd466483ed05a60c023c9c11b0c821eca325c8d71c3a113c27788cd077202bc05588bf038e1f744818aaf0ff2221c66483ed0e4e1ca416984810a8a152441388dd196a33dc33e879308d61f4c180c30100da00dc40c43b9838e016c195884b0faa1f7448180370fce2abc3fc8887024633241f687270e522ce40ca82d3090215243f7898d136e192c1b142878da2113c27781c70fb2237414380ab017602dc057889d0772240c194894b042a000c3ae87d1196a223444587ff109233241f683a105a60c04043850f0982374427385450ae616f423985910f6b1c6435e87548773143c260888717310a1e0e3805b06561f543ee89030fce2abc3fc888719920fb43938729167232d467b82d3090219f42a4879308d61efc3e987f1060201b403f83b9023e03f44db8001050d13c623e88df0e1622fc70e88cb11ae039c2278723038e238c0c980ab017602bc27888cd086e127431687b50a8a155c2a4882711ba0f7c6928215163230ca413c4c102362cec2108805100f1c6438d84728f6b325c57447b38c621bec38c87778e362a0c30146318982201442f8d59167513c6471844f09821c8c28787d911ba0f7c3bb419391c61304391832b1206221c39383df0fb2233421b819288fb387446588d701ce113c0e3847d0c761afc27888bf0c620cac19480bb015e083c3d988dd12960854453875d0626) (q (ReplayFast.packedGroup 6 0x233c001805b11ce062c18085a30c6e176c5b1894714b61f543ee87e7127a372c5638545080a308417186c50a5e0e841e08a230e8e231c4b78e148a5f343c23984890bf90b8e3a687530e321c6c51184af08e5064e0c5800300b6239c08d8325060205dc2d1850d0982259421988cd032633c4297889d016e0cac171863b0d7e2404511875285c7237447288e307be18bc171452f8a1a07842bd8bd685c7168c28684c10a0a1f6c481891b110e17b439684050a8a13b45eb80a103aa044a0c9c52f1c25062e001805b0326239c16a85a30316237417188e50ab2233c52d87dd120624f44438da10f3e233447185130c8a12cc2e885450e5a198c33e86f90c170c4c45345598c160b8c0c5819311be1c2c45f800300b6239c16a85a3099e14342608def0a0a156408886c30c8a12cc03b86b30ad61742305c2e311ca062c46e819311be1c2c45f800300b6239c16a85a30c96233c52d87dd120624f44438da10f3e233447186450c15192e171818b0326237c38588bf0006016c47382d50b46133c28684c11bde1414088855914ea191466e455991ca237400188e307be18a43cf888d110e1f7c429832b0bda02ac05b840516562272171c18b11ba064c46f870b117e232c001805b11ce0b542d1811b064a1c440bb8a3f119e0e841e883d716de02fc52d88c700f21f543ee89030fce1ebc49e87f906c20d7c6d088cd0a2612d42eb85d1036223e42a2857d0ada0fa444e84d708e60b440d98147081e19244c6418b8326237c38588bf0006016c47382d50b46156447282e30c96233c05f8a5b0fba24f40c588e30d7a1b0c6e58bbf0a8a227447c892d0baa2dbc25682899a1e11ca0c5c0030326016c47388cb0ab2239432588cf14b6240c44387f90faa1f9c05f88df0e1622fc6158b9d0e4e1ca444e86630cee1534453818b0462231c38e886f05110b8e2ac88e50326237c38588bf1196000c02d88e705aa168c17188c70c96233c05f8a5b0faa1f7448187e7127a1fe44438dcb08f615340c588e30c82182a0c5c18b0e4e199c43a8bf707d6070c1d2898c8c97133c3ec8dee8c171d4c300c90116dd15660c988df0e1622fc001805b11ce0b542d1811b064a1c440bb8e0d0ace28fc46783d714b61f7449e85590d0e27e42a28dca8ab31b2c239856d18bd064e2ac805b0326239c00188cb117e233c3868a5b11a61f74481893d110e192c46e86370bb6182c30f86c50d7e238c56384050c02239470686a9984a11ca325c8bf0e1a234c02d88e70236368446686318a2632f230ac79f11c9182e129824114b6240c44387dd127a1f543f080030e1a234c30586c50d7e186c471861511ca37d430046158b4638346cf8473068a131c6ea460b94b6240c44387dd127a000c2d180bf1b962b1c2a284050ace23945df889d11f218044718cd90baa1c646fd46018e4e198c33b8601114d159e388874c89ff1afc27f4559899e016c0c988e7064a046c00188cb117e1c3446986af0b4605dc286850311ca10cc46685670d561afc30d86150c22238c2ac88dd07be18bc3cf888d11121f7c3db81850dae083c177826a8ab3234c28685a3099e1abc2818433151a00242ac4567832622fc38688d30006016c47384cf064a046c0bb88e50c1625ac27f88dd11c6159c3cf460b899e064c45f870d0d5e016c473800311a6168c286850504a633643a9871d1bfd159e001870d111a1f7c6ce832a8ab3133c35788d30b4614342828a81001602843808c250e3230fc23944ff8c76192a27cc62514c6187a1a9c63b174d064e70e819311ca13fc4678a5b0fba24f412a80030ab205244668da1158e237420286370bb613e4301861f0e8e0d4c682455994b6240c44387dd127a02fc00185590c7a182c46e879f11c6159c35f8bc28c17258462644ff91ca13fc27784cf000636741958903110e18c431d86370c16238a318c2550c6223743cf88e30d7e192e5e18cd88c6313046f8852f8e321c6c29744ff84aa239427f88cd086a318446e843d0006046c318863b11c60f7c3cf888d110e1f7c429832b0bda02ac05b8405113a15ec27584c5131518c663088dd11ca000c31086230dfe1afc47183df0f3e223444387df10a60cac2f680ab016e1014672889c89ff0954001863d09fe0cac48188870c62146437d87190e36187c23987450aee1aa2318c56712da182e3cf88dc89ff18f412a84fe8acf18f447186bf0966335c4808a5500ed13fe28c80ab016e13fc44e86ff09862cac30f84150d8a11ca297c78b1c2d13e631b85db1c36180a147c5130c7a10cc5e886208327000c70e87110e460cfc30485b500b6046c192819309de05dc51f870f119e0e841e88b6f106e02fc52d88c700f21f543ee8b410fce24f41af836108f614bc14181430acd064e46580031c3a095419288d30326233c05f8a5b16821f543ee85450fce20ac49e847b158e0a3c1d083d1118e0d7c1b0852f09f2156646684351b42151e63088dc89f31c4439c873516de01e41e888c7080a095431e804b096a118c234842f09f21d2c2ea81df13b2244c15f826c89f30aec3888d130e9a176c2c885a111ba13cc239841101f203d434f82831b7e229a15dc6c50bc2344a147c8d31c3a232c0c988cf14b61f7449e8ac7080a1f5441580030e2209543a8874f1a1e16442d386c50d9211cc03b8e0d095e237420588cd0c7a) (ReplayFast.packedGroup 6 0x86410a828100160c0406584c90742233c5728555085e04cc195822f0ce21d7c13b87e70f4d0a0610a8219043a02ac001889701b600b446784610aaa10bc099832b045e19c42f5875f13de135a117c555045e103c3af87a70f5a1ec43f3885b0f6e1834355827707420f941d38755093616440a3853284ef0d841af8145028e050c3ae8282845f17b44ef84d682671f543ee885b0f5e24f4306816702d6135c35a86ad028e050c69041318006225c084804d027a075c44e8095012e01e40d8813b01560934120832f0faa1f743ed87e710b61ebc49e891b0262002c180809d01960e84467836106be15540a3814309ae05ac23f801705061d741408285131904c6055804d01b600ac0168ce7119e09cc23088dd0aaa189c322842f02ce238c306814702861ad46058788825f000c44b82d504aa04cc09888d7025e239420e810502020c8402381e506220aec45388e30cee1c9c44688870fbe214c19780ab027e146c28f88cf119a10d45ee8546825f04c446b8003112e0b540998255083a0414080832100f2011c0f283110576229c47182f9045e146c28f812f119e233421a8c6106a22374317867308162c7c3e180c300a20d8c44e422f8006225c16a841d020a0c8402382bb11c609540808311114e07940398133064a04fc055832f0fb6246c11788cd086a31841a888dd09be2f74467422f8c7a2f6465085810af203b2098c003112e0b54099825511a6107409880f1020a0404472832100f2011c18888a70576238c17c822f0cee274431e843d0e4e27fc66889a5110222344438d050aa62c9c41587c71486237406280c301660abc2688405081e118c02b842f0f0a1e04279875d0b3209dc037443d84aa011c18888a70c7a2cb44ff8cd111c63414234867711ba064e2028d310e4d04ce12a834f041e09540808321008e0c4468588a70c6e086446e41318006225c16a825503261074082810102660c8418888a7026208bc47182bb94ea23da098c003112e095408081330622229c03c8131025e18f44d282bb165a27fc13888e31a0a0bbc359441d96e20b520c9c2d504aa000c44b8325069e0404190841d008e0c44466843518c20d4446e843d09be233c20585f110b2215c3ef893d065e2b7c05581931139137e3888e03122e3114261834b08e6244c500864a883b000c44b82d504aa0d3c19081010c7a01341388cd1012a11a409f8405015610741978a1b119d1076388841d09be2cc400546b3811a23743398363179222721b1c16310c606040c481410706231c558852b0d660cbc06280b30daa0d841b183a5074e09ec49046d58fd21fac42987c50be6103c5fe46b38faa1f6c3f387c512360d8415985f3074a0e9c332c47f002e321a117c2d5119a10d424e8c6111ba18bc339822e862334dc1888a3d001508be16a85ef10a621ac36a86df0d560bbc17c84f904d2229c2f1822f0015192e2c38cb88c63264c239452f89de154c46786af0a220102278c71b15051096302869d0d1211cc2b58a7a8773095c310438b80ee2dbc5d94375990217b2190cb6f16bd0bfe64a879e846f00f409f41ed8092064e0eb813e80b7016c47381558e0e22fa075cd1f11c1016e00188e7112e1c0c38288df1582234a020c5450ab6139c00dc0d71139000e192805b00060d6c6c288e711960f1c0c982d5003635346c989471521006e00183251b0a016c473835b11960f1c55e819305aa0c04006811b11ae03ac46e8041119e02fc00d88e50aa62c5c584882907be19ec335867d0f620c745ea88a707f606c4655838b06ea22740f688c7137a059c03c8059028e1d6200dc0030082233c05f80eb11ba235c1928d8500b6239c1ad88cb078e006c5a3838f114e227410c8a12808303ac00188d7064a361402d88e706b6232c1e38abd03260b5418088df02aa0104190831d17aa0fec11b871d0e321c6c6a68d9319be0a7c1cf8473011608bc34b82c8846f000c1ad88cb064a064c6c2805b11ce0b5446f88d701d605540208321078e2af44f286bd0bce3192022c67d0ed9010626083c7157a0c04287841d00821c7438c871b102a35346c98dcf1bda0a7c239802500560c6c2488d6707f501061e38abd060201143a889e50b5216bc3558b73046e338435e8645008211ca11bc8e511ba238c1ef862918661c9c69284991102083c230885b04d210bc278415580060c946c2805b11ce0d6c46580eb11ba064c46f82d5078e1c4400d8b47071e1d444f288a7113a16a410c80b7065e1f6c48d83b881d7000c46b83251b0a016c473835b1196064c16a811b02aa233c05f80eb164e2392075c3c7157a0c0411b871100360e3c3a880eb0b5216bc6818b7313f210042c5848b03da017c01f803082ab064c00183251b0a0d6c465805b11ce0f1c16a852f086e2af41808237084a0bfc47286310b5216bc5b983fb02aa1bec38e87190c0a337c239869d073d05561e3852f157a0c0411b815511c619046c48ce082ab235c466811b093a05546af889c8c631d4437d8a811a9a190432c42ff85aa1c4417f85598b521d42297cabd060208dc1a582510cc90c065e0800a8327016c00188e706b6232c1928cf11b09062e31d86631741000e0c5800300b6239c0c982d511be1c2c45f8d4d1b26251c18d8bd48327062c001805b11ce046c0c988cf060233c431888cd0a5e327446e452f8326))) (q (q (ReplayFast.packedGroup 6 0x4ce023813c825f078c0e8807680fb02340c0406d89d2008c6a8405b8212287200cc20f0b2d004e0018897025e22fc38688d30032145446b8517119a1444467870b11be232c1aa805b0026238c35f81b900da23746c088e51a0227e42a2807d11ea229c6dc882880db004c4718003112e04bc45f870d11a6006428a88d70a2e1c2c46f805b0bb618cc0fc8d630e222392009c003112e04bc45f870d11a6006428a88d70a2e233428888cf11960d54385805b0e7e127403688dd0c5e102c6c0801311ca243c4e5837511e901b60018897025e22fc38688d30032145446b88cb0a22233c38588df06aa176c03688e50aa632dc0998887041e290c26884050c6e180a036c8cb025e22fc38588df0bb6000c44b870d11a6006428b88cd0a2a235c24e86d10a22233c1aa805b0e2201b4453863705f231c444e80410d561b1443189f90e72198c1c186db18ae23b2020c74d09ee187200cc12f117e1c34469870b11be000c44b805b0032235c10a804111c508562d186bf19b206e43a986fd0e3a1c64282890b08e6041c25680770ba20b7c5d240418082237402d8003112e04bc45f870b11be1c34469801911ae00e447288cb0b46367c1aa866f0f3e223444387ff0fbe214c1f6832b036202ac2eb8547119a0a3c5cb84b509bd010602d8003112e04bc45f870b11be1c34469801911ae00e447285a311960d5402086c50d9225642eb8d33090e11cc2b78c41113a2e74467404180b6000c44b812f117e1c2c46f870d11a6006446b85a30e9a1d4c37e871d0a0a242c083807705ce25aa01cc5a30ace1b143648959121a34ca00cc05b025e22fc38588df0032238c35f88cb0072239438683550006225c0fc88dd042a010444687df1296087445340418e5232dc46786af0081087631d88fc842b016c09788bf0e1a234c38588df0d7e06e446583550cc61c9c44687df1296229c34b868508e507e602d812f117e1c34469870b11be1afc0dc88cb0006225c2978729111a1f7c0c2820f15da1a3c0f2c68108e506e638d85a90e990066465803911ca04bc45f835502661b4438688d30e16237c02d801911ba0f7c3cf821d042a223444387ff0fbe214c641828518b60cac3c480ab0eb6151c05988cd08ae233a00cc8cb0072239409788bf06aa04cc107870d11a61c2c46f8003112e016c2ed852f0e5222343ff87df19060a1462d832b0f1200640dc8aca803300642ed820f0da20d5445388ed11d6084438e83a11b3e1d6c3a785a90c6e02cc36286031506233a0dcc8cb0072239409788bf06aa000c44b870d11a614bc394888d0ffe0a1462d8c830f121eec09987df0656006444087e10bd2016c150841d0b52131c6cf850501e2087c0fc83448073016c38885b5025e22fc38688d30e16237c46583550072238c35f874d0b5234044fc8545037223740f288cf00fa229c10c83290fba24f447a88cd0866338c31c8b7908e501f63888cd70d7e01f41838ba508e5079638889f9098231e448b41b98bb618cc6318bd30dde1bc45008099097900e609788bf0e1a234c38588df11960d5402d803911ba06e4453807d01de233c23084d713f2218c44e40ef8e22130448b8c4509ca10cc500847d12c901f638886c50d1621940f2874f0e9a0a2c0d683da8073232c09788bf0e1a234c38588df06aa000c44b805b0bb600e4467806d114e0be4638889d00fa18dc5b180ef1a0627e45078b570b1210a2077c7110b52131c2ba85430ea2218428281a307b501f63888433154618d443d824f1636218c500841f08e62fe4005406d9196016c388812f117e0d5415089ab09ae227201cc12f117e1c2c46f85db1196016c388870d11a60d540018897146e34f444e88cd0382127431b843d114e0be46f583f3041e1fec2ff87b70cc6340c36d85a901dd004e001880f108a111422484310026202c400877f107a00e4036849f132e01f22a3c62f0bda101420588cf0d5e13a2299c1030275137e083825300ed06e61aa82190ce6388c17c8329037207240e087db12061f1448d87f9056617cc142866489af070463880c30aaa0bf417a832b0fba240c3d7893d0ff205ac26b83ed08fe005c62544618cc61a7c34584730b52131c281842f08662334317849d08162fc221ec2310d35107634e868908e50d8e20b8602857704e409f8291820e011c03b428587561e8a141c1d700ed04ce194813312061fe44438c5b0e4e379439441e585222192099c3291bd6240c0dc81c90ff2221c1f587270e52199c1d586751b5504c6388874e825f016c0018897119604bc084834f0006225c0978ac10212093414183210266011c472813b027a0a0405581e5113a235c2ad8285026210dc6798b0d119d0a1637e834d0e921412141c24d0006225c0978ac111be042451888c70a22145c28a88cf119a235c1908003112e01e40388047050222740e080c30aaa134c49e882914861f7442b87b1108e0cbc0b58ae9041e00544718a7504e6190446e8b1104320854241875e8503075c09b80d3018e002a099c003112e04bc0848321008e04f4099822f83ca235a099c003112e04bc1908109008e04f40eb889d027602ac3888ac1026210dc6798509119e164463641318006225c0978109009a04f40d8813b015609341208ac111be28c44638079012e02540eb889d0262083c13986270c86191446e88e3043a) (ReplayFast.packedGroup 6 0x18fc2ff418f872e32ba0c5c48b18c61a34214802f15d905fe06480d9001504ce680873a825b132408780a914ba35da082c33904663542076c4c9021e12ac05440d79486126459140c584aa178c1118da88167271c19b8083843a0cd202dc71318f101262f183b8804300840178462807b0344072800a8073300c4734019800622da009c3c715260c82001c0030026225c00c82d511be1c0c38588e7051e22fa00cc003112e004c01c88e5007a239c00c81e303b2079c0978a23113a235c36487530b22156c0d8897a803300f4473803911ca000c44b8013020a13bc02488dd003226642888515119a233c46b85530b3623d44718a430d7e36ec443805b0e5a0fd40c54019820a00f44738003112e004c00c88e30d7e36ec02d83c914460fd402382bb0c7604f41398a210206087202dc17f08010066082803d11ce000c44b8013064a016c511801911ae168c6d68bd71b5e175c09f82e3095e1b14239859f188215bc30d8611194203b200cc03911ca004c01e88e700b6288c1e4804911ba19bc0018897020a04b439388cf111a166c15d87df119a02ac197863d0031016e082803d11ce010402d84730106235c2d18bd7090e175a041c083119e00f44738041020a016c2398003112e012446e803911ca166c46684330c7a013429d89be810700f447381050072239402488dd0cde04b2024c10509de00f4473803911ca000c44b801302660e841e583c11446231c03c808311c601244cc85110a2a233446788d70aa612745868729018602cc440888711161f9c521884906be0d842688a1f0b6e101c0c7853118461e9416882d90e55020e53480c48093004c01e88e702660f2c5b98039002600f447381331446041400188970806035c46780490206020c46b85a317ae36bc2eb813f05c612bc0bd858f0b3e186c1534083807a239c082803906562392024c003112e00f44738105002604cc1e58049119a00e4472813d1b5e020c46b40d78026100c0018897007a239c0828133079601241e085db00720c940d7813d027e040c06d80d700160e7c11481d117ae138c21241d18bb60b0400984030da200f44738133144612ec04d82c314f106be009803d11ce04cc5118003008e225a099c105007a239c00984010266238c35f817f94d216bc3a941338026100408284ef007a239c01c88e50006225c09989990a22145446688cf11ae053c0414133807a239c08280130802000c44b8133029f041c5b941338802176c09e863716e62d8c2d78a3b0515041601e88e70006225c00988d30e1a041445f40ef84aa33d2062c6bf0c6606e43788dc703c901262ed8635086601245e9887b018a1d2c53e8472818b18d4219841708c9016e38d855880831c645cf403d80722394001889700261c1c38288bf11a6042402d814f118e07442888515119e235c2a98729161a220405587e7026e206c1d08b7506c200f40a0834f04ae2ca400540398006225c00980c50e2233b4097804111ba07e445f870d11a603bc01c8999119a102c10a83cb0782288c09980ab018606bc44e8103071e30540bf41338026135441487df16e6100c1c6880d065d00e619280130006225c062871119da04bc02081f9117e1c3407784cf11a600e446b88dd042a0f2c511813302062dcc15d840301560e341c788a7113a03b410c802b065e36243ee863d127a2b7c4664133800604cc44b421583f222fc38688d30026000c44b80c50e2233b4097841c81df234c38888cf0d5e144463c80ee83f3004c0018897018a1c44676812f03f101062ed80c50e22085445f870d11a60104148830509ea1c02148c0c500261c446768003112e085445f870d11a60a440204305842a22fc38688d30006225c0208103020e004c09f863716e62884139821d8056002a020c2150006225c06288bf0e1a234c2ed80130e220c1421883cb144618dc0238b73008209c4510874b0c3608742854431917e1c3446987110026107620087510b5e2dca182c2150006225c06288bf0e1a234c009871119da04f4145804714450a2e2008751012216bc03b4215802603140018897020b0f1c2008105103507e61e38401069a04160828b72818b000c44b801311ce1c1c38288bf11a604240a78305018a229c46e821903a2144428b88cf119a102c0fc8b75035e286c19741d18026000c44b8707117e1c1446981090516053e0f18b75069903160098003112e239c38388bf029e2dd431b8047018906be05580c3026e22740488dfc829f000c44b81d111cd031612a8cf504e1020e20e849d0aa6000c44b8729161a220444388891116031406180b30fce290c3db8849113a134450f85b7080a164410a88bf0bb6000c44b80130c6e010c5b18047144601dc0d78141029a053c00588c703ee093c11283610eba25ac30383b50d56198c041441d80062b0444b432b9a3a000c44b85db0c6e2d8c15d40498bb618d45518bd300920ba403b412d8026000c44b8511051e22fc26088dd0e4e220444687e70fbe107405580db01960cac6b2800b0682229c1278b53079e0c3c6cc8bc7118e04b4511835f12ee141413a86110b5e0bb403b441d8982144409f8375808601346a84307808604fa147c3c715850a2e1a6813d043f011c5ba421d898e13240058d03007a04dc016802b0c090856055813683f3000c44b81d18e0e22fc3828b5d11a5)) (q (ReplayFast.packedGroup 6 0xec41d98035006e1da42a6888d0fbe33343d6454d8e4e1ca42a4846a86ff08d46b9872a817f0e841d488c7052a1ecc0ab88e30cda227440588b306fe2e542ae854d017e313c3cc859f006e304a2cfc3b10766167a405c235163919b63d98acf1041085e10b821110150dfe453823106fe209a2cfc98d14b624fc665446b8cfe19b42354125898204943c7871f10bd049628684c118fa04942cf47618a9a2c3205ec155017a235c472873f07c61d8446383a918062054467881700061074459889d01c6128a40bc7b302361cfc1f1835b116620dc14a84a301ca0344071800b10ae0e7240ac7b310560eda3b0c0bd11ae23944068c030ec2107444e8815119e1fac3df48158f661e8440b88b28ec31ecc0e3835b10560f3445988cf106e0de4453832d102919d668487610b2203c4285881b086d0a563d9835b10561cac4598d75119d02f60aa87b3052a000c4598675119e046c39f83e3180620dc260850d094602f407280d1073a1cac0058857849a35bc1ee8cc103ad20de4b980b28ceb05543df815711c6300c38186749057055c47187b30e7e0d6c4598703007219d646f8b7104aa18ec407810f0ce90a560aa88dd052a1efa413cab710330dfc5d58db308e50a5647287b30236300c2778817119e1abc286845718a2039406888a70016356c33e89f3049a0a5436a88870f1e189c4298c8f18f9205e1e68157102b238c52c880f96e2095431d810f0f0a356c685480d874236923e8c37b12a5167e3e8859e8ec302dc3b08b388b3f13042cf885f1c2d02be057878c90170d6c1d983b11959201640b835b194e1d7401b80af109520061ad81bb016e2fca3f8c35b037602dc50683ec8fdf37b469640cf8af6261c6f680cf00151fae1bd8afe8517038c6ae80bc8197032c14547d98c8a29d451047d781b6365a3eac579188a241c2618d00824b049421b47d3805e002a3e8c6fd0e3e1c8454184e4846f036c11b47cf88c215e46808879120d1f2606c823d06711f0e2b7847282af055c3dfc00311651eee0c8809f0f1908761a68335066e271c087821c8efb1974359c20b0bcd0cf61be8d35066a0cdc4e3802b0146002a17fc83d0efa00ea0abc15502ae1ecc08d873f099e0f8c381803911be095400f8ddb09450b7e1ca8a2c82af000c4598707117e1b44381873f07c6239401c88df04aa2b241a58d6f1ab6055c06283dd00160bac16f896b19fa352c46e83df119a189c17f415784aa055c68586370c7a23744668b690ac22274359833c8f67225c38387030e7e1ecc01c44298aaa070421447b391be2b0445f443d912e111445942fd8c6e10f200ec0b500390b0e11282c28393072417e47a786b61f5a0e2c63d0f4d0076206801c82670e0c0994081838a0202147c717051d03ae45e80ea8f5b0d6c19447a78a2e2c6a3d2c51d14e108560258214872f0de41cb47a38e221ce23d0c35b17991e560f18af68583177c16047938712271a247c3851bb100a62478028887b176c21e425786fa095a3c5c01700b11e160888076837f06fc1f9477f837602e4091476d8c6e2f3a3b5c2f9153a35023b3c95f15ad17ae32885e6849306dc2f541fd83fa09223b0c9db02451d7e0dd84de8eb724cc4ad4759940210b200ec053043600d400e8bee803f0d2c1a78d6f0142356c05989c5072a0f7407482df003e09a2303c235067202ac19a83e305862f7c303414d8c8a29d43a4825104d5042e085814d01511d263228a751a3201da39dcc531ab51cae55e83008e1f1c2446946d7845a0cd41c8831511391ace05586b28dab32846c846b38cde102c393888714861352308c2350c211a7668084730d3715f439a468983ea15f42b684731a0231a233ac30b1ab609aa325c62f041e192a11cc2f918dd089e11c8227001519c62f18665971e002a330c9c51b51192e205866f186a374a218c39313fa10c2308c68d155a2822306c54d0e51181e43e889c83cb0df40f244f785e213da2f5c1c30f1117a61158a468b6f071c05c8555031116665ef889c8b1f0dec51645898992043c28245598c82237219ec37b0679151e3d487988a7735bc53a826889470ce411982231ab60c0408784c9159202a41738d7887e30cdc0518335040700ac101800a81031fe43fe879b1092020409442fd85fa128c57583f083130fcc4d38166830f23ec45341338e2e04cc2ba8df6804f009c0108187031212dc0cd81f28a5f1e843c444f7999636da26fc5611269000600080fc8317306c0c58c6289af2e4c2c544bb881e1362255c20f1411129662d8a5719650116022894a88fb11d425240bb8bba02ea230c4c318ed0b6606e82d9098a115e19c8235020911263178673093a2242222c9c7086305fc19b442995f22ba220fc97d12e10b3610c867305f20b345ee441d8382156c49a4417883e181a203c20f1a450ee60838508872f089c50b432b845608f4005408181021702014c02908550c166a8802f09d10b8e171829105b10b8e026804301ba0ce411182351bc6354216cc0dd06722e3c111800a8587093455e85df1b520d9410642918192040409d428f87061ce439b8bb910c5085632282148517036c00542838bba198212bc3811145085625b846683f31aac3a141e586f222a20ecc41b0c7e117a09cc109027604e404789d683af0884181826883a3011c0eb81368397072c14141af8d1a) (ReplayFast.packedGroup 6 0x61a024c5190af21bf45358a28804f055400088cf02ae238c013863f003e1a3439f8049113a02fc0018703007222cc46f84170866033409640bf8d1a2ab42c08b611452306a024c001119e055c47180270c7e007c34687b30e7e012446b80030e0600e410b88b311be164420b84331aed012646787b3017206ec0b1882b0002055c47180270c7e007c34683e309661a2455686f90dde06bc5b082ef041e0ae402488b307322a5438b87dd1206306c3d787f90a8a15b41f4816708e60e840a08d428093007c01380bf119d009e0aa87bf0266233c0ab88e3003e00043d9811b0e7e0f8c06b889d072a1a24381803911be18e44a8843319c601244318bdf004d035e09988cf02ae238c00087b3037602e414588d70aaa08c406b84d285170004467815711c604cc259823084770bbc53642318e7e1c0c01c83b311bd04ce09987be845322cc46e8219114e19145034133919e055c471801f00021ecc08d873f07c604cc114889d072a1a24291870311be18e42198ce30092218c5ef812d004f0cec013800a845320ac00087b303760fb43fb890f04522b6c46b42298e7e144c01c4133803e233c0ab88e300021ecc08d873f07420ea468b88c70d1234d446b852314ba1c0c3a088df19c6085c44e88630265085e05c8c6c803f007c3df40ed8836190c6a380ed044a111c6bd800a81db106c4c489e909d6177c223401f87ba000400f82170189007e46e87bf02aa007c45383dd0e7e0f8c303401f842e23943d9801f11ae071c1ee80010e7e27cc44687ff106e2034382832d07de234c47182ef0c8a15346ad833301d9085e1ee80cf80021cfc2878038803f007c19588b2803f00041ee801f075e106c28c87b3042e08c44538425047608a4107800b0fe21314067889c8463085c3d9835b00020f7400f83af083623943b5828b11c6223431f87df0c06083c3d6421780020f7400f83af0836146410b88a704621092195c01f00020f7428c80c483b30ebc28c84b30c7e0764525832b0d021e3a1d7c5190dfe17743c788ee842f0f74000801f08361464145888d0ffe1f7c3218217113a15ec59588ef088e1bfc4e942178f660d6c0dd80b707e62c4c17b8216865720d44778439098a0cac543428b87ba000400f841b11ca14643948d410e4e151447186631b1e23ba062c41b0c8608d43018c3d0bbe00f200fc7bf11ca237400083dd0a32133c3d984a10516229c00f88bf075e08b465d889d0376324c1f6866307be1fd425986450626223c37986ab0cc1007e46e828b114e12841ee88e500021ecc39f83e30c22231c41b822d07220ce444e80e501a2300400580c5003e17a2330c73f0e861c0c38280390b22237c3578b848c230f7414588a706f220da145c15511ca27cc44687ff094200041ee85190f6620341f681bb05162272250c3dd0f661cfc1f18359117e1284453860798a208b419c80e501a2002c0628a588bd3238c32283130a9912861ee80010a320a2c41b83e305420e7447287b307ba20dc4f9888710a622343ff867d09420d6445f80010a321fac44e81bb065a0fbc47182ef0c8a15341078d5b06661314274859f880a17ca2a6c33904d6039406884a3849a002a250c7b306b2203445f43dd91ca0f7446784a102a9105e2f4832b082e002a250c7bf0e7e181a1eec8cf11ca0f7446b8707117e20543d988d70aa6071c64c448185a20d7a1eecc0302aa000428988cf02ae238c2598a59076710cc4a886390092117c233800b083234321d8ccc9136a0aba14ac4e504ef105423941f98f061e2a092c6ff0bc61fba00fc7f712621c0c3cf88da80031efc0008c030e061c1c46f88bf04aa2b2405940018f66049446b81c70002300c39f83e306fa345c1ca889d03f2007c14a827685871e3413c835e852b0f8c1ac88bf09460b0c01e41f980020e5444e837d1a2e1ecc09288d7038e300c39f83e3003e07e413bcc110ff21e6c0aa84a3015603940688123001603c44f341f9803e00041be8c030f66046c39f83e306b222fc14a84a301ca0344199800b13ce093406281110daa0f743238073009e14ea00fc00106fa300c3d9811b07c6007a0fbc5df18c9049600081250d12238c0ab8837119d007e39f87030e0e237c45f8255003e128a092c001180613bc09281f7119e1abc2bc850d0fde2a145bf41f7824a000405fc157017d04960008395113a345c60187b302360f8c46e812512c61fd444783b10af213042868c470fde139423a8485080a12340fb88e3188628142e880950b2207e437a41f783ee00041ca889d06fa231c68b87b312c61fec3db87f713961fd43f38393114e2334317867305f21b7c2fa84a1043609da1d8c7b312c61fdc48788dd119a319c467412580020df460184ef0f66046c39f83e306b222fc41588cf0d5e128c2bc850d06661fbc12680c50cc21b5437d87d50c8d02fe30888e2817b19541b740af85f208643d3400180020552030c50b12d2150a000c7bf11ca02f4000823506721cfc1f1833505862f7c44e87b3015e1d7c03040af9056018601e88ce80030cfc05e88e5119a1ecc1d083a9118e300c2778295017e233c357812511ae071c1bf88b30cea227400088a700c22064223899c8003071c1d883b30b3e02bc44687270e52332c2a684810a921e5c27b80111666000440240af838e1ffc3ba8cc90252049c17b80ae8b3f))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc156428f8b460a3a158c025076e235c158832a87cf28b444e421791f224b40ab856f08e61c6410b43e58c8a24021eecc170a4a174a1d2c70d117d0c0623986c5055b1c2c46f428f99b21af417583db11f206940ff8473098e3582120c4910ba9085e3a686bd08e607fe2bf8c1883f3239466288d6832b07e43c441678f361dfa090c0f10efd03860dd80b902cd01ee05c877500f604a2012c025042d01ee05c81bb0eea1ec43bf816702d601ec3dd40838afa1a7c4fc4081990a00dc1ee4025800622cc00080830102239457d80cd07ca0f9c1d0841f04ae0df41c988c7114e0e941d3834d0696000457d83e302362274579824d11be04c42da81ef0e1215541a5824d1a9a02e4120834d01e2000457d88d306022ecc1c5800d046601e419c8769004a210407088e3032a210c42688450eea1ec4487812102d6248c26c8779088607fc1568870832b155405c800112e22ba42ce87790a620a3c09040e194ea06540708832826304c446b87510e9e169c08a8be9014e0ce43808235040d107e1ca825687e318a424d421d843a07d21eec86d0b3904ce2f38700810302041ee813311650ece03f877886db14f438042578e9e1ce45d881e48267095c1d084ef0265079651c81e486d70e545ff87370c9e218a19ec1c701721dfc147c547082d095e0008afb07421d443a783a1117e0e8c4638d350a820df41b58a390cb611ca10ec7370aea3402101c3951b91052e1048009099904c651f88d6810302041d183a1026204cc45c413187ba020445983a10746000457d8a3f029604c405f88d719921fe43cd834d01e20b7c3bf889c8263000457d8a3f1176071c0988751113616442d485bb109a1ffc4e188a5072637340f2cb7d0e6d052e0008afb147e0f8c08d88bf11c633843a8874f0b521af402fc34d021e017a070c6e70e9d02060408083076622bc14788ab0742020c45a8a3f11621d442c885a901c20e0c12b8899083e270a070cdcd0e6e2e8c2394081918e0a3c04183a10102038419e88d481c3109404183b30742087404183a111b2071c0a581e506f6270c44f87f901721e6c070414b86d60d3419b8335021e080a040c28f01060ecc1d0808106fa0fc2040c42501060ecc46088d907560eb40e3836d03ca0dec4e182f9113e1fe43fe80b90aaa16dc3cd884915c202042dd809f0a6214bc0a5436d810623641d0836d0282163c628889f11520be42db442581060ecc1d08a3f11aa0df451c87370e720dac32a8d9a843b0df410e44178aaa059a1f8c36b0e9e28e439c865b0ac90f7604188e4851f238c1d0808307ba0ecc46388b301060e8426783f111ca0df40fa828f09ad0fc6472837d14710f761d98a3f11aa22bc46888c506fa28e439b87a30d06366a1d9c7110e3a23221d4c00f0ef1020e001808285631c6438d88e311a6227415884728107020c459433b91661e8446b42b988e611d44c640838002020c47340df904203c406f42b18b4612b42bf87530baa1b0c47c415791f215fc49640df8b461bf45c38dc48107055c1d0808315e60ac416a834d1a9a1c6438d8785021e037c36888d70cb2071c2a98aba81bf0f8c08d805f976611cc471872b1ab629d4258805f007e0ce404d80df03dd0ac61d0808302ae2af41588af311be0ae462a859906710ae610782351a4a2372158c34b1a9a2af438c871b08e6238c2568c550b32227419c857f11f2097c12d85d50e8a371a031c8e30e361c642398abd1a9a0a7c1a68af30b462ecc3c2810f00c61cac3a98a751ab602cc0b1805f032a0e7437082c880c70d346a68abd0e321c6c2d18bb30f0a11cc20488e3113a29d425c81df00c6026a041c083118e0e8c45f42318ea21d3c2d38cda82af055c10bc00111cd055e04188c707460e840ab42078cae179a0abc15711ae071c2a989f512f50656395838b0466361a0abc8bf147e04ce57982d4819f29d45c440a385de2e2202bc727110e290c44687c7038609243c180b10562028c02b40b184fe09ec05880ce817b15044c840a38aba085a041c08303760ae202bc2b1055e005402b408380020e840998359019a315405e822906da0dac19b834b0146081c04140cd86b222fa05ec71d017a230c45080cd157a30b2099c2b90266055c15c8561067608c40ca88208677158405c888d0f6205ac1558d2a865728fc46942b98742000411481af06da0fc41b5428b8e762272118c60d09ee19fc397422986f6227210bc47f09a106be38e88e683431d3c47340bd8e3a02f4450415798a2229a099c75b07e5033e3b0847b131902f61bd833681771c7c05e40498e2a15b460d400180020552013c0bb122d007e05b81c708360be44e187a70ff21ff4107879b10922a1c09485bf087234fa000c001003e009c02480cf025b106c2bc8519075e23bc2618d031b2901263df801f004e012444e80e7872a20da024c049019d035e63e87ef082a28a431840cf8e7e033c19f8027099e000421d87050e062aa2067c0cf004d01263d988dd003e009c00085790a32012406b88e30f9e12cc34480ab120e26842e886631a02068426184e5080a04b4459822901ce2c4a096c0010666053206bc01f0f6606ec46e80d711660d6c05b80af17f6229c46383811be5035e00080270a32007c2bc87b30376133c40680bf07de1fd4381888f0cc2237c355812504aa052427c40bf85f2) (q (ReplayFast.packedGroup 6 0x4a457485bb031a003c29882ff0b39037e02b803b00ba0e940008afb02c6133c1f1808301be1afc66b81b90b1629d45d240df855a22fa041c73913f234040dc84c70b521b0c2a1875106ce289c0ac83da80bb235c05c802503f21fdc608403b80ae017423d80b903760094144802500ae06ec10b805d08f6000457d81e50e7227e401d875107a2048405c81bb02c60f8c17780bf11660e6442582bf05fa095401988dd04da11e431e88cc8077015c10b805d08f627e40008afb004a06ec05c81e50b42169c68180df11ba01e404184730c921a2c11d88a70a9e157c17c87cb07d21dec3fb87f9121e1e6c26a8ad70252104401d408380ae085c02e847b004a06ec0f28083114e0be4090c3e90ff21e6c090429f84f209143c342898a8a2d0445980bf00fd079616a800100ae085c02e847b15f61b4419f80b90376009427785a3147e1d341eb8b6f0d9601e4238864f03ca1cd42a2828911660e4c11d4289817206ec012898112321f743fb87990f5e0fa43bf80e105ea1eea11dc8a705f201fa090c12116e108c64ec808f04e1037e03b8b6f0d921d3a059cb6f0461017610b805702c60004471805d15f602cc2d08b5b009102ce02b821700022bec16f80b903760094680869d083e1cd435e84b90a8a1bd4177807f92220fa2024c07f0872133c08d856d0092168468789f907ba1d341ec8b6f0dc21b8c04785d10a4a118c3ac8021029901fe16f80b30b4628fc61883d90d3a15b41f2405d91c6015c05c81bb004a23942b0805d11a6134c410881f105203e43f387ff0eea1ec41f4812902d601fc00780df0e3a2c2446382ab090601643c0835f05a201ba06fc02500ae06ec47285610172238c26988290ffe0fa4177821701be1afc3a78b6f09721bd40b3c6631611037e471805d05a902ce5d483d10511017602e85a318621c6c23981ff042e168c618871b08e61c7402b88e50376058c01283e301be2dbc3a38319073a02cc11d83e88167015c10b80df0e8e0f5c46f85a318621c6c23984ad0e3a1bf42b082ef01662e941808bbd1199017610b8ce1097228fc1e883d71c02168c6188057056211cc26388e5118e13bc2b0833f0376009411d83e900ba198c3968881111a1f9c240807a80bb0bbc4728163099e0f8c08d80b30df20e741cd82cb053e043c15e805d180d02ce2b080b903760bbc05986f900a20b2c0b580f102ce1eaa1f2c4c71c02168c5de8543086e35dc0ad42b191ca085c51f83d1118e338425c83d71c02168c61880570ac202e40dd8163004a0f8c1588491092608ec1f482ef0df202cc1ce839b053e13241f284d2853f1c04165810f044e0b24105829e8597142c22a843681670bbc37c80b3059622cc4538db50ab108ee2b080b9122102ce11d84371aee02ca158c8e5147e0f444638ce10972380446f83d70b4630c42778561067e02e40b1802507c62ef449688cd086e27640458d770602125c1588405073a0e6c26c83e5844e207c44282c88603198c34789ed11b90ac605c81bb004a125c1658405114e136441487ff00f60bc41f44217874a000402b821708f62bec51f85a30ace06ec1f188bf0562080c2be856d06010ac60008afb004a0f940f2838106fa229c15882f9143111ee0dd802509be2392101c20313f10f962b684c70a860d9c39c42df8d261a6a10bc0010236238c10b8afb05be0e9219dc70d11a50b7e2d18e0118621a742b68bbd048310dc212421791ca015c0dd802509bd07fe25686bf0c76371c3a986ef13b20902058c6630cfa1564439405781620d6c02b817d91ca047645980cf85be227202bc0570162033401284cf02360cec44e88d7145a071c2a98391114e25ec19687290b22238c446888711161ffc42483ef0b820bbc24c8b0d01560ce46ad823511ba208c20580cf080a23342918645171a10e422f40cf9a9a0e2c03884c9021e1624054852902da05cc0674057816203341ad8025099e046c459889d145a0dec1c88d4d118e229c0be88e3065a19dc17c81b7023a1c9c44687c703fe2c0c2cc833900ae083c13c82ae83ff23e42d1838b03fe1aac0dc874d0e3211cc2bf84af0ba907fe39388890f6e221c5218c370db612642ea85d70a8a144c26c843f119905f644e8d4d11f2085c58183e50b3215fc2b7817d067211cc20f86bd09720c7c0ff8900842f168c10b838a87cb0f742d085a700ee29d425c88770a4a0f9432280cf0d7a21cc24a84728163000c058425787060f4412b444787b216c2221c21915c5080e51f85a30406067c2b382eb07b50e961d288d2840728fc2d18c271216159c2ea86e30405109626385a900c102c605888b28407122425f40b1913a080c058436b833e0f6a058c0b100022bec5ff8545004a235c1b581c707da1ff44248c730b75080e00080b10406227220fc47316de1c6411840b181621efa1dbc6fb04a6290466b83da8563296c459426787a20d2a0ffc267013502c61f381ff01622392124c68f0c7e1bba058c025113a0dec46383b711ae0e44453811b1a9a0ac42778b030b320ce411a88dd0cfa00943938881111a221c3f387ff14860fb41f58c0f03860bc412480b106bd0ac644e88d30b460e2c10b876b11c507fe0ff88e4851f24e439341ff913a22fc1bd8391114e1c3401288c7076e235c45f8a9f11c622741f188d30b460ac4147871b0e3211cc0ff88f905ce) (ReplayFast.packedGroup 6 0x231c1d183ed0fee24c403f89f311b901fe1d181c707da1c3400786af0fee24c4467807f1a82238a03fc23501c619045b5807f0e02176c15640e181c6058c1f1871d06f61f446ad82350516054c4cf88dd0742060c33e83ed0a8a326a058c67d04320ef204fc50d187501fe37d86fd0e3617fc41f847280f718ec156405f801e233c45f88d70af6000c45980e30e1a234c357850d09cd015e46780f101f6234c357850d137501262d6815080770f443a8874f017a1b2c052881a801f000400788e6804b23e40ab87c31259005e49283ec801f003c066835b1166353402b80b90376009426783e3023600ec46b8555002e09545798b711ade2dbc02488e318aa239447d80bf07de10a43fb88cd121e012c31e84d9064633442028d5b08d2043c29140498d7e18ec53a8cd10ded005e02b800f0076235c2aa80cd06b622cc0dd80250002133c1f1804915f623ec453801711c635ac17c859115f216ea00bc8fb11be353405c84cf0236005c331868d0d06340446e807b07a22dbc14d807f00be148c21c8215119a18ac58f405f96de0f6402f8c25124e053203fc5a90a7a2c0c2f5870080f72af43a885eb06d9005e47d8d4d02c6133c08d87370e6a0df402c83d916de29d400b8c310536018c02f82d480c712dc536405f8a5210dc2c485090a06356c1a386ff0a76083420440598da235345d8834d0ea21d3c0d586bd00ee017c2d8404980ae00ec46b8555017206ec01288e503f21fdc42283ef0b82012447186d31a55012602b800f0076235c2aa88e5037602e40fc88450b82126401287f707de0bbc46f835b1166012437c86631a5501263228641119a23742058d6d0dae19f4453403b801e03341ad88b300ae02e40dd802500020f8c08d803b11c6012412a8af316e20f445b780f1118e01e462a88e515f623ec05f88a700b224344fc866300ba234c5f58339041e08d446e86a308da12bc03d82310baa1d2c05c874d0c46164421784f3105a243c269854f00c501ee313863d163e2332031c831105e1f1c15982af02ca09fc13c81990571017612a8059121a27e447d8af316de2dc46a685a302922b242b38d5b064e0c8c351860f095e1c0427a85d080b31b142f0805b06a21d3427e84f88093003c01d80cd1a9a015c00088df0092239457d805917da1d342d1870e80b3003c066811b06b616d402b88b300760124472800115f601645b7807907a2231c47d88a711c602fc46f80b90e6a15142be856d08e6192456c80b90376009441488250f6203840b581b3028a051c0298055131a242435a829e80b322cc55e81310699012647180b9037600942b0804907a22dbc463807912b60c54196888d0ffe1ec41f7816b03660bd423f81948093353432c85a305a900ee00780cd00761afc579863b0c0100ee00780cd00ae058c00088df00762bec059804909720c7c6808dc30d3900ee02b80b911ca15840b38057001e23942b0835b1166033405c81bb004a0f8c02c803b07b20f445b78a75118e01e425c88730dea189c32286410d56233446e840b09b2354c4148825127a02c433d866b0f62246c070816b036617c40a28147131a00543dc81fb048a0b6a02cc8e506b622cc06683e305de00ec5b78873062a191432088cd0816237201dc6d10e121c3c195871d00c5005e3a58535174a162a007c057007602e40dd8025099e235c02e800f002e1b441f687f70ff21ff448c879b109222cc3bf897101e216445b88d6a802f003c00080570076017457d88d70376238c00b89fb0d7e335c1eb874d0b2229d435f8555099e299c466818b11ba2b5452188470c7633542dc401780ae00ec46b8555017206ec012807f002e10e4469803b099e046c29188df11c6003c02b805d11ae155405c805900f6198c3468d0111ba2ec42698b6f104a085448d8b11119901ee47188df002e234c02c800f0002015c01d805d15f6235c2aa83e302c6046c0f780b90e6e01ec61887510e9a0f445b786ab118e2d040c688b308e614dc3808b031252179a03dc5350b620f640d5834c80b3015c01d805d11ae155405c81bb000227e462f86630d2a237445384d305e20bdc41488250eea1ec448d877f025205ac58880f90751005e471800f067e000402b803b00ba2bec46b8555017206ec01284ef19c201e403d83e90fea1fdc3fc87e70f52243c48c879b082e05ac26c88b30efe05040c8809f08fe005c07e87910f06016416188c707a234d203dc00100ae058c01d805d15f6003c47180df09de0cfc46b8555037604840ac8695114e0bc403d882915b50566007800100ae00ec02e8afb0ea20f44463874d0d5630c4177816301be338403c88d70aaa0f8c08d81ef017206ec2678737031a11cc29584c7039203c43bf833d0f322abc0a187a9121e24640b584d9116611fc0ac41c98a0a142c165852908a21be20c6c2ef00f2155405c81bb08ea121c249809b006604a43cc8aaf0f52246420b816b036622cc0a381598726229c17882ab054619344c6412185de000402b803b00ba2bec471800f19c20f8c0b1811b03de02e40dd84cf0b52162c237848709262e9404d874b006604a43cc891900be22ca06fc73913f2317c3418d01098e16a42a1875106ce289c00485e71849003e02b803b11ae155405c81bb004a00041d284ef01be238c0e483ed0fee1fe43fe87a90f36212420b816b0efe))) (q (ReplayFast.packedGroup 6 0x15c03788e305f21c44260889d03760f8c08d805d11ae270c3fd87b700f6143c466844900822374316807f9be2237a03dcd4d071601c400788cf106e0df4463889d00f602ac230833902be356c087899e80f7238c4e187fd10921fec3db87f90f361fdc3d482f9001e233c26081bb16b2233406288dd0ce601ec2a28917031206cc02d814707e2237a03dc4c10e221c044fc812501ae2fb40dc405d9a9a1c442d1890700ba2fb42b3406f8e221cfc041806f122627ec3a78e0501bd01be3888ce1063e01cc04184c10e7e1c0440780df122e1ccc35e85e50de200f419c8d5b04be2b2202bc8e5001e233c260889d0376229c1f1811b00ae0be433b83f30fee24c439785450ab6235c28685a30ba214142e98111012e07aa02bc8e5113a003c46783e311c6012446b855b00ae33bc4594057898220dc1ce8d4d0e3a0f446b4880f0e9e0dfc55e8206809313bc467805f014602cc21b4041893a1b7463a40358082009439f800f119e229c45f889d00de0be402488d713861fe43cd8057116602dc3d380af10a2083c46e88d3006a0204466403593861fe43cd88510ffa21243fd81bb15d223cc2a5803480af22fc19d88bf0092235c02b89c30ff61edc3fb89cb001e233c08d84c100f623743398449119a143c07988df0c52027c076807e81e7143c2608433101101fe4e187f90f3601fa076c00f119e270c3fd87b70892233428784c101e225e4156407b801e233c388823500f6020641a80278836009a03dc00f119e130427788d713861ff442487f90f361fec0dd88bf0e7e046c4668ae911e615142a5803501562cec210870110be176c1208472806b321417c812902463034040803501e616741d5883d10761d743e5824304fa1ac43c340578676189c4e187fd10921fec3db87f90f361fdc4e582f90376003c46784c100ae23743398449119a18f428788df00f601fc04fc0ab191e13a203fc1bb024501ee260862701e203dc165849b0b22152c2dd40578c6e0ab2024c1bb001e233c45f871100ae15e439c8049001e233c2bc88bf0e220f8c03f406f801e233c47188bf07c601bc03d833a810736c4701407b8e22020c2b889171a021af461886f10b5e29d2037c07b117d01261be879d1165010601288a7113a239402088dd00de19f40dd804880df239402088dd114e19f4012889d117e238c04f855b0e5e223444587ff109230441d083a3118e1c7403788df0d7e1d54073c591129d01be45f8025114e239402088dd013e227433e855b0e5e22343ff8c110746231c0dd897f05e20bdc62d806f103a0e8444588490eea039c07680fb10a2049c05a83b281db1c7446988e30ea21d3c2c885a90d7a16f423e847281cf19f42ad872f110e214c4468775037625fc17882f70c560ef400e88830bda03861098441162a049a04fc8e3117e003c46783e30236235c04f870b11be1afc48080b301c210d4259851914aa281403b878f0e32335a070c6bf14de2d241db862281671afc2d181b9186207fc23940a38b462ef4618878e813f01ec471405f9bce233a020c0250f7e229c44e88e5117e08d402086630cee238c57682ac8083229c0dd804100930be454b4041837622fc020855b0e5e223444587ff109230442dd85911b3d010600788cf046a238c3208b6b0092010446b40498df61dda020c00f119e0764024804111bd012652f8e010869010600788bf119e182421b809f0675009602f800f119e229c070858717ce003c46780e7116603b446e802511ae071c10c85870e22046c19487db1206246c3fc89c311c61cd468084c3009229d402083a107ae2dbc05980a307d102ce38887351a02130c46e80b30c8a299c02584b70872167c23140b38a4e3112051c7110b0e1cd4680821d037216a435f86e30fe6237c0b9816d077a028c46640419a021c443a7875113f61b0c37186e10b52237c21c8077077a17cc466840519a5009610c800f119e161c38881630e7e241c12b8663118e0ca43ee87db12062abc3e2891b0f6e1fe401288e305f2348c15982af11be09fc13c80b3036206dc0e1876910ce1ae407c88cd0a3228ac6208cb108e60f5c02040f98c5e17d436c8477081a321a059c00f119e058c1f483a1074e1d3c3a88d0f00821b242d3847311f201dc23a8a2b00f2321c68888cc804b1c440598d010d0601cc2d0802481db003c46785870e221c8c0b180f911c6048446b89c30ffa212409686630cd219e409888cd01da190c4d14131838e003c6428ae90a5a1d8c41c8568825b235c00788cf01ce22cc4e187fb0f6e1fdc47f81c705f2161c08d812d0262052201bc8d3119a10d424e80370b2a1b6c5c886b511bd05265fb83290156083c23084ed145e340c20d85ff119a189c5b2413181da149a096c4c1106a37c446688df093a18b436f41218b0e03e43888907024204b46818687086a16846878595139e159a070c0e100bd0486260850d0b46247c6f8843712c9038645388e50f7e003c467883701c60ce46ae8d5b046a237433e81210e361c64239858501c10486085800f119e1c0407085450af616142b981750e5a235c239899f111a071c32b810f0ffe0fb42d8844e81c32374107819309d5017e02f80e10f7d03f610c818481f31c4460d40e1801e058c3918de90e222ffa03fc2030675017e02f88a7117e23943df800f119e071c2da811b01c2) (q (ReplayFast.packedGroup 6 0x191425b8cd284230e24201420b8d860f243a942078c122f92102c6090ef9080e3b688de81bf037c46f42018c122fb2020c04111bd049609288de83ff29fc46f41fb9b06237a0fcc6090bd507d633888de83e7165446f41ef85fa237a02dc05b11bd03be07788de83db25ac46f40eb8c1203aa0f5c35111bd07160e288de83cb2dc446f41e389f2237a0ecc2a711bd075e52488de83972f4c46f41c995da237a0e1cc6311bd06fe4ff88de836f30a446f41b585da237a0d9cb3111bd069e54388de83332a8446f419584a6237a0c9c61b11bd064612788de831f10cc46f418d8d82237a0c5c6c911bd062636288de830b1aec46f41838bc6237a0bbc25511bd05d631d88de82e718dc46f41718c7a237a0b6c63511bd059e31c88de82cb18240b8415d8c1209620acc62511bd055e31188de82a7187c46f41518c42237a0a6c61d11bd052635f88de8277186446f41338c2e237a098c609124d04b62f088de8257176c46f41298c1210e2093c6090d9d048e30486468243182421b411f8c66237a08ac6810ddd043e10c80ba82071384271813e81f70e3444940f9805604da07bc0431a7103d6260851109cd02ee5738bdc810b376c4e283bf02ba02ec04240f382860d82076c2b505ba0a6206fc04d0c7a09ba06bc541034d031626481030a0d02f62ad8ca8810707d40418713122d02ce20183fb03c6278203ecd5109d2001403e40af81a2115a051c7191a921d3a050c6670aa2158c4c68ca5037d027e09580a11891027637f85e50529004600888e6810318fc54d407d804600a203dc4b70ded01be14d820c80d315441f583ed036a329202fc1c107e501761a58b2d16dd01661b282e5052d015e23684710d45012638b8738807711b423886a6806f000c4564029912a04ea012c0e3004a00a46ae84ea8053038c19c8025005208ac2fc87d3098a0172014c0e306720cdc0128029082a00dc3e98d4d00b2357408584e70bf601dc287851d08ba146422c803b04aa096c024809b02e6267c02b834708e61ed432c403b869e09c468a807c806f10540718339001200dc100806907b22dbc1a784c109ba07b408a402981c60ce4017833706f60094014842b08da121402c803a80bb13ac16984f10e01009601280e31ab9009657f81750b0a15cc2bd80e300de01ec004810b08e6267c38c805d021e0ce438080490cae1d5402f802480f711cc38c87010bca2754005406f8b0a15cc169847280bf138407184e915fe05d42c285730af601a4017805f001611cc4cf8719021e1c0402486570e9901a64038204804b038c26284eb004a043c4cf8175066d00962c2857308e6131438c87010cae15ec1ec802480bf042c005405d8e3231e202cc0e3131e0cdc6a6833902da05e40e588f91aba08cc11184e709d6002c4cf810b021e07cc2938095011e116c20a8271068e0954024865900ae1ed423940578e36150a024c5b10a7e11c4099403b83022ac41a6834f16de096c12e809a806f08041a54035875a307a019c3ab05e20faa013c1fb0ead005e2d487f28023004401387bf001e233c41b822d07220ce444e80ab01ca03440dd800b049a279c55e8d6f01e20e840eb8033002e047a013c011004e22fc00788cf0e2200d41c088c707461cfc0c7889d0726200445940359126380a013c8bf067600443df88e5117e003c467811b045a00dc471803b07be009c0dd804911ae156c01a872f118e223438e8379166a1ffc01e8bbb182101262d18d9f051d00ee00788cf045a00ec0dd804911ae015c466850f0189015e2ad81bb001e233c6a7866315d221343ff8cc918220bbc1d188c7166a0e5c01e404989de003c467805f0b46367c02484370c6e176c226828e8093190c1d789e8807708b4587889c806f08b446784c1117e0c4c02488d7004e058c01a88c70e3a0de459a870101ca034401e8209041601a45a98b5506de02244b480bd059609b201ac3a30839009e1168cbb113900962d8874c803f19bc6a74011806a009401380570e22234c44e81bb114e003c46783e300b222cc05b803b11ae017447182f913861e9c05780110ff21fec3fe821111ba1e6c3db8849024604a447888f301ea242432486691c0600dc489864313ea007a02ec7110e7e020c48983990ea21d3c4fd86bd122e27e462f8d01098615046b486b310b900ee4598711114e0f8c2bc89070e72198c48983991a1e1d3c6808d030c9e238c46e82f904320cc43ed87c512360abc6c6827511be2174364803a80b3003c467871111a606ec1f1811b106e0df458188c7007a357419c820f1ab608d4119809d11ba016447182f90ce6017446b89c307621fdc3fe827b04fe1f0442482b311e223cc029890880bb15e448387ef09d620fc02e40598e222c0c01e8339046608d46ae870100de01ec29380810ae20162040c9f9050e01042f5407b8e222c0c01e8d5d067208d4119806f09ce118402cc91700b2111c618406f8af20b7c3e784eb00bb14642154057804e009400788cf006a0f8c08d87bf106e2c0c1ce83cd1462345401e885d1aba0a6432e8d68808309541a94027804a00d402b8711001e233c260889d0376229c08d806f11c60be402e88b302ee02dc46b89c3015e1e9c3fc87fb0ffa2374107879b0f6e21246f888df004e143c466862d0081009e2608b59119a009c477405d914e009401a800f119e) (ReplayFast.packedGroup 6 0xc601b801311960004473800d09de00c46a6806f018205dc06f8ddd086a0194005406f8026232c00088e704fa128c1334065830607ac03740318062004c46580010642239a018c00d09de00dc0548435119a010c45380c102ee07cc0df826911ba189c04a808d00ca11b405d84cf084e2e3c01888b30156043a05dc6730086001c00988cb119e03bc4ea8237006222cc14f8405043227342244065808603040bb8269011a004c465800111ce003427780a9086a07ac003847300ca233c077842280cb001403880131196000447380c102ee099c0b0800d09de00dc054843503d611cc45381f311ba010c1348095037e189c46684cf02162e3c459821901760ac4032410b806e229c339801311960be4166859b10e205f2084c02d027d00de01b8139001a03262778ddd0e1e05da01bc01311960004473826f006d030600684ef0e1d02a600684ef0e1e08ea01bc009049a0c44190402f85860cac1a94027842e00bc3a440198eba03044914015828e050c4c6400d91a6042409a8517001a04840f2400d827a234c09a85110a2e0d3408583a1006e04242858591001a2b2400c8251015202ac0648001119a233c473889d116628c40e08555118e25c442688450fbe1ec4487832f02d60054013400d91a604244f3800b11a6042409e850b00860034085859111a604d42888517069a0e8401b810913ce000446688cf11ce28c45b788c7050222740e08971108a243c4268b8f004f233c4598adf018615543ef87ed0f620cbc0b58417028a0d7c1528026827b234c08489e7099204e60058b8f0f7d04d6469836f0212279c005813d027204d414887be86df234c09c80d90f7d04f608588d3021204f40268047154a09440bb836f00ed0d3608588d302120c4c552825102ee0d344eb8077043e0dbe0d6812117590d36023822f0279042e56188d2806f234c00980370212279c0f2834f069a05fc12881390a2e048433280a982720c4c08484c9021602a46bb81a50a820dbc518815e80332a9426482510215004e009839b003111a64cc88cc843f013417f813c820314d41b640ef8196233a00cc17701de006410f8268803300640808d5a803305dc5528da3078e006205dc8b3119a237446788a7113a030c05d4461825a193c63281e2881b0c54260840c88bb08bc0e9807687330a841cc445b8e9a1d445b78a4105d60daa16fc22f05be0d9222cc2df0679115617b82f10ec9113e1a9835105ba1492226c29f05322572223c2ff16ed110e1868175032a09aa1f4c12b0bfd0b86026851d027d07b60bb8b0083b307a40ea8077031a06540f6407f82ee01fc1f4817303b235bc26282e114ea0c0c68283228857001400480d10fde13ac14b842a888319f439742578c8a0b7423441d1832a2852080c0c90202095a085c101018e0744085807688730a6439a443794ea1bd20efc1df00ed10ce2fe84850ddd10be1f2837d0e6d10861618242883f0cac20ec2af08e50b460ea82d106c9106e1a8848706c90da615787348337112462b83ee81db0fec1fe8b731466066c38f8369151e271c0764411828a051c484440d857a140a163c2cf058e022c508440983aa07a403b43ff87ca306a1f9c12b046a05cc4a48aa687e30b941b243b78c8a0eda1f6ca750ded041606e810486df15041b743b183d207541d84115830a045210ec4c1043904960928c6481eb03d44ae802880cf019c46743eb83e605dc564843487d305dc0f643e580062bec00088b315de232a1eec38906690c2618e83fa84030e244c183fb07fa0c741848a8b04021d4a0a7c301009a079c09e814f08010f6616f81e906c90f5e11a89f687a30b94511421d831e08721e6c351012e0d221dfc2af0e790ede16e86f8852b060c0c8829487670a6439c43b180ee29a40c686f681d71c2c075435586aa2e6a1d7c673088500d61ac80348513191414440c58a2e0312124c4a904910eae1ab8a5a875314743eb439b8e06239a1cbc5b50a410e2e2da852283e316d40f843818b6a16321bfc5b50b150dee2da852686f316d425e436f8b6a16ca1b6c5b50b610d962eb88d686a7175446b43518ba6235a1a4c5d111ad0cf62ec88d683d307a446b41cf839e235a0e9c1d311ad07560ea88d6866315bc46b432b8ada235a194c56b11ad0c9e2e588d683cf079c46b43158a1a235a189c51511ad0c0628988d685ff147c46b42fd8b9a235a17ac5c911ad0bb62e788d685cb12e446b42df896a235a16ec4b311ad0b6e2e388d685ab171446b42d18b4a235a165c5a711ad0b0e2d088d6857b168c46b42b9895a235a15ac57711ad0ac62bf88d6855f15f446b42ad894e235a155c57b11ad076e0ed88d683bf077c46b42a78b02235a151c5c311ad0a7e28d88d6853315e446b41e183c2235a14bc51911ad0a560c7815085172dcc2004289863a2d2a043c5c10b76021c2c94287861e0e141fd427d820228c2137c047064109b63228ce884bf088c0c8817512890976111833881670dcc05942598a220b6212bc9dd0f2a04bc5ba8349026d09560bb8b2d04a72dd46d1424f8916121c23442458bbe002a062c18f0189072634681c8848705243a641d982ee01fc26281d8848305d418e8683030a1bc2089c113035206741ff421f843e368a11dc17701bd08c60ca80768457037407a40f181e21e5210ec50f0a0501261be8048842f)))) (q (q (ReplayFast.packedGroup 6 0xa8402c403b854200ea110c227114d07be0f788a6841710c44534205891e229a100c2a115e907e61e788a683ef26b445341f385422722035c2a100d507b615086a483d70a8435341e585421a8a0f1c30f114d077e150823e839f0a8414e41bf85420e720dec2a1073d06ee34288a683731a544534199857e229a0cbc22d114d03b61c888a681670e14453409586e602cc04a80ec830712fc1b241059aba04120bec351090e12fa0bbc5e504960a4c106416d858a229a0b0c317114d057e20c8758827b0e4c453413986a20f3422d4135846a0d8a098c68f086504a611e816d1555049634888a6823b0a5c14c8d7c82130b7408441118e2636c2087c2191791042e510815c821311741b240df853231f415e896508960d22064cb6f0ea103062ad80c0812f119c4df8465012e0422060c1c112fd02fe1c688a681770c544b240a9839e077a053c45d0679028e17d8a64813b361444b4099802e22fa04ac31b13c1024637d812d0e6e28e4351408d832a2d2a044c4c1062a139a03fc64114e501be06e82e08083013402040658f7a1d9202ec12b0c06181408f86a480b705d437b404b841610241a9403f8e020a6421c803f007a07e42fb84ea807f0024104898a807305c414a40378a3a0b8a012c2991889005e00b839b003d005e3df8025049a094400b8037003e004c44b83c70072016c5e0872b1ab600fc1e38201009600c202dc70f003d00e600b87bf003e0f1c10088e5006e00941288031185e0934009889700ee346c0ce8d5b07f200e41c388cf1a4e2272025c8e50072233c65b8553110e290c6b88887148622343d88b21113a02e40de8c088083190c139403188121002012c017003e30741cd4017806e007c009889711960004007803111ce233c4598025106e353402582671ade0d2c020807700b609ac19c80d117d600f40ad84c1002e0e7402e82d30bbe0b04354405d84d20224135812300ba1c046128bb708e61d1c18c405d840a179416486970dc206e4239401789821c4400b87010bbe179409189171a0227e202dc04b0082232c00088e70026225c01888b304ce003c4678837004a007c11682351ab60ccc1198223073a2b242628d510e220dec38081f90871012e0098897119600c4459800f119e0004473824d007a275419c800b140608b400988971196003c4678031116620dc00088e7004a007c11a8d5b06661314025839d146235a4052820510b9012e26280250e22376c380813108e2057c4d98347014501060098897119600c4459800111ce353400788cf106e009401b801f04ce35bc03b804b04d209c411682351ab60ccc1ce8ac9098a1c44380813108de11c432b85fb05320db43a64037803e004c44b82ef006e233402d88cb0002003c01888e7119e22cc0208025106e01746a68d6f0696099c44e88e3060601dc1d0839d0376229c048809900ca2374339862900de0ce410782651ab62b240948463080a24dc2fa406f8e22099c6b7802501a22fac01e815b0a1e130400b87010bca245c04e40658c8608d4191405b803e1c0c4738b73185e044438740378f7e00dc18e88e316e60c3c4538013112e35bc126825b00820f7446788e50cee0ce46958598806f004c44b88cb001e00c446788b3008235bc01b8a7511c50106126825b007300f419c40378026225c465800f119e00c445988370002239c01282ef1ade099c181839d0e2200dc4978beb03ee00f201bc8cb0002239c0098897006222cc133800f119e009441b839d0e22229c1a583a1069e007c31686d11a9a10ec46e81230ce60c8c62c8d5b06660a640538439107e10aa00fc013112e05dc02086d1006e232c000800f0062239c46788b3004a07946d188371ade353413383a116de007c177830313b20264453839d0e2201fc46e8673007223343178c59053210e41a984610d460af424680648073232c00081710646356c053805b122e351420a82770d4634ea00fc8cb0002239c6d18b6f02ee007c4668171169d007e44b88cb001e233c41b800111ce368c5b7817704ce009444e803911ca0e74116819904d20ce446e808f01262fac00f82bd062a0d9201cc8971196003c4678da30742000447386d111f602fc38888a700fe2374339862f18b20a6421c806f062a049201bc039006e2332037c17700de193c32881e280df1a8448b86a3091a0d3c032cd45131500e60bb817106960f145ba8b73169d00de0098041006e07b40bb843b00de237403280390f7e368c19c83c301ca03445f5800b0982060c10681b30cbe0a6a01cc177069605dc1e387bf1ab62b2401c406f82ee368c0b983eb16ea341468540658026225c4678041006e229c03288b300de02ac05c889d023a2c8432588e480df22cc573840b17ba13541078a4307ba221c30a4065919e0864033876f075d00de12986d100ca05c44668173061e05dc44b80731a6e0d3c1a583c7006e2b2400583110442060c5db808f0112024c10686cd02b2140427d806f056e2dea037c6d1032e0b3c44e838d11ca0f7c6a7836480cb0c3c0bb8d9904e22b241a58b75078e0f0c025843502a2055c09686cc8083238c0ba81770f7e35bc53a826b1ab62b2401b88cb0002239c020805d086900de4698da3078e1c14473403180020d6c00840138062238c060817702ea004c465800111ce250c1904031801a03240188d5b0f7d) (q (ReplayFast.packedGroup 6 0x9dc0258282809f1bdc13982e5009d01863228ab903d608145a281f680970884013c20b08e5008601f802102922bec14182b90a6a1ce2010c08502ce00846aa802719fe266a013c021010a059c0138a6900f61bdc03b8167032a055c22981c4804f009c0d581a303521fcc025402780e2008408783ff01020e246f080bf010a059c01780270dfe130c0a6804b07ea0fdc5ba86f70422114422981f31b0a2ed444b40278e2a043c5f18027009702041c48de1010a00bc12a8957013a0842010c085021e061401084a90dc6012c23940218042009e0018186804302041c48de1010a00bc12a802103260844144809c8043021415b86e501021cc4349818d030a043c1ff8389017e059c017810d004e0184674804d004207ca030c47300ee0e2c26385ab01060182087c10f0ae2160c1208472821f02046f08389021e072410781c3080a151446788b301861dc2087c0810712378405f802f11ba233c08788b28103044438a87370102021418e840307f6067c0b3815f0dee114c0e2811282bf06340c98b2d00ed044e25b86ed13d601da086c45f1a1a119a041c78503ad02060868083010a02040ca8113004e01da089c31d0612067c201410d82221c5439c85350a6e1cdc2368083010a02040b3802f02ae063437286e302be0954144838b03ae044c002810d085a085a108c8cf168622ca088c085022211cc2548693056d061e45983890105021600182b90e2a22cc00b8389030e2a24482831d136208445a283fb033e07140428286857309043df847307121a4c57882b782ea2afa03dc16700f50ac62608315022e1412155c29f0036096c27342a7825a06241418159022e10d20b1c163073106fe0b181be83e3058c0f842a582c60dfa150c163070106f60b181bc81d3058c074406b82c601aa0adc16302b506060c0889c853b0cc444e41cd839a22720bcc1791139034e069889c82f705ec44e41dd83ba227214dc58711390a561c1889c85270e5444e4291870e2272063c0c71139035606a889c850f1cfc1f041278e7e049a142c75511cd0a0e3a688e685031d44473427d8ea6239a13bc2cb11cd06260c488e684cb1b1c473426187a6239a129c3d511cd090e1e588e6846f0f24473418b8316239a118c3c111cd08b636188e68293052447342218e36239a105c71911cd009e18f8026810b0ddc04242019aba115a084c357165d02be17f8108802313140574001800200420fec7211255025e0cb809683a30c7c1294129825604a2020c2350081047e17f82de822b047c08a41c582ea07420dcc9d904590676389819c823b0cac08e41a585ae07f2066c0cd119504d63218134833b1a1c141417f82e22d2a034c355120601a2079c3a701e505be16188e682db233c09cc00f112d047638a8a88822f0af447340c5863a032204bc0b303c605b201cc8d30072063c0b8817f009a26640e28ceb012e03141188c9e81db045c06e88cf0416239408e80ed113a02ac43e411d935e088419a4117832e0ce2009c70d002622fa085c1f703c62acc0b640fb86920ab423940df8242140a04fc329138100be06f802f0e2a0cac54487be80971c5439a402f805e239c025824a8113067404f8089022d037e017824b11cd02a6132826104020ce4106803c80ff117418982ba8097012c054807f113903260f3840281530a9c1c78dbc80ff012c3418713120a22cc21c88cf01861cd407d854500fe237410c8b3e80ff030c2ee84ab065e1f7449e84d9080a01fa025cd0108e60efc01fc3890f7d00561af836104f20052017c02f007e0b0c680403f815200fc02583d101bd00be13b811d007e042c0f38277005e107401f80c90216012c1658a6900ee1bd43a58a92821700fc388843902720324204816f0096042c1658a69076d05be09c803f019210240178277083904e613b811d857227e419584728217012c19e82bd0a4903261868bae807f00fc054c277083d00fe4fc803f0e223404161832b027100fe13b803f058602a43498472815300fc15189f8807f1c44121803f05ca032414080a881bf1d4c37189f881531c44121803f05ba048417a82b904ee11cc212803f057209dc239871105ea306c17282ed089e0ecc21c810b0fe6130c37186ed0dd21d4c52081a500ee0b9c054839902de352c08e40a987662ffc054403f8e2200fc3a840a986fa10ac0ad403f919609f413b803f001e02a444b403f84fa09dc01f80a9845e107c1a9403f84ee00fc11b88ce807f09f40398711048609dc34981b908e600bc054803f119e0ecc1b387f2807f1c4448588cf0766037c261803f07310a06189870e84fb1c4413b841f08b60d4a13bc7110d7a1d3434186bd13f21a0c16582d5086d09be38588be8497000446540e381c622720afc45f08ce057c68641478fd2221c1af83610e5a09e40a381430495099e21088e6842f085c03b41db8aa62d9a050c1db113901a63fc8887050a158c05083ad00d1096e155889c83c3078444e42538c8a01ea06fc40d062a037c09040c580720314005425181b20c1a126c2eb08b9092e3b4846a847f331c138423d85ce100211dc33901aa06fa11bc73f1a760d0a085c711037210e2031c10b04e1009e0388063042e009c651402d89c600b464440578542015a048c2a101210176150805c845b0b1c4534227850e229a042c2a1010903ee07d88a680b3) (ReplayFast.packedGroup 6 0xaac1ba8031020606fc072845c801b03e400688cb119e003c44b802f11c62bec46e8017117e0414189802b0186107c0c4828d116610f41be80b081a72bec14081a104ee0312058c0d301b5020e0748896801b232c4678139119e03e40828313022e2e0c277800d1196237445f88e5000622cc6ad810d010623343858038810713bc0068313022e10ec06f88e301d600ac14080b1045a052404183da81bf045c189843b01be19f45c182f90c5e043c07f8c3681bf2e0c37f80df03e9043e1d082f91ab60c4c08885611952223444387ff14860fbc56981b10156043a088cd5b0626028406a810f84a201fc67d800a821b06bc11d8444820b005c1d2405b8292016a07fc6ab050903e646580e902d9020e090808281d708bc1f8400585ba00141db40e981da1efa072c2db04c2099413e40db805e2bec08b8313018600ac14082af05d60dac48581828163045c0d7802b01620a02069c11700560a04175836b07b606a410f40d191ca2bec09e83b280630ad401840c585fe062c0c4845d00ee107c22c40c395f6045c0158351049a0a0205dc20b054d02c617580af84a601da02fc7f9110e017c60882f70f9900160028348813b062c22e407d9aba01f204dc1e918d5015e02b82a4811b05241424085817e012c02e4083862609dc1dc407b88220d82036c8e311ba18bc466406b82560fa40f68189041601860a6802b086901760a481a0809f0234097404185360a5439c4029852e0374026844d005100b600788ce8057045c1414007822e02ea002c005000e1244239864f0ca6005c1378084800b0014003c24b000e1efa002c5390a6a0a0c19488cf053a00bc472800500562e744594023802e09ba003c70302ea01040158491005e0c7401680110dee2e2c17e847102c201ac0f5800704e60174011804e808300ac02080d102ea0c74016820105ea1bda020c0410ca61a04015806102ea00b421a8315098206cc00580e500da0c145274061808205d40ff4041892200c619484728057005c45f84910c9e11cc29c802b0e160522004c897001e232a003c27304da27dc0218c910105001600286e10dca00bc248864f0f7e01ac13582e9002e11cc29c8329053a00ac0a4815d0012001c104803103d624bc43f804101d100c607680c708120582015c64f08e61b84372802f00d609ac17482730dc6049c12583b104be04cc0b081eb00ba24ac011800a800b00ac0178491000a198c2a288e508e622cc194829d119e030c52889b880571244002807b00561c0c13e853508e500ae030802f09220014035802b0062182c18586eb14ea1bb40f581ad0f920f5c0578365053e020e122887e806300bc2488005005600c403d802b005e1244002806b04da048400b86f704d60b5417282f505ce01dc0d4850916a101ae11a81eb032d01860158005092200bc04180318c8207ac076402b800a01ec00b8491005e031c18e802b08120bf437b864100c207ac1738226805700b418e802f080205840f58641046a2ae402782e7000e0572002c017092200bc23886530ca202c404e80c7063a00445c5800509b61c02008c1e10522100a002c0170162031c18e809d0d0200ac00286550ca206ec248825b002201ac0058223009e08340bb86e904c600c4204809b06ca06b403b40b18d02124400b802b08e200bc3df80b101420c9c06940b1892211c43408017005601ec05886e90f7e031407583650496045c38740c5805e031414880db053e2e2a075c31316a102fe121823700ed02c600b8681005606ec238807b0922151401780bf063a031437b82f501b6239446688dd1166110442a80b081b70a44069cb8b01ba041205fc0170d021efc2488005005611c403d802f017e0b5417a80d300162e0c5a840d384460ce416c8b8b01a902fe04186530dee29d405f82a304960a0a05fc365049609da015c645005a031c041802a805b191416e899480570bfc0268447005a095a002c0bf0c8a02fc374800508e201ec00b8491005e048401580c70086036c07582a3053e0c4c1258b8b04fa034c09b81a9023103ae063800506ca2ed40d581190496045a06dc0c70086001416d80a1064e2e2c06d8dd7005100ae03d8121017e1bac00b802b064e079c075402b800e005c20080ff02ba0434021802b04d206a407c410d800e005c0ae809d04660eec03b8703048503fe3818236805700140218269005604fc09b8313023102fe003807b002e02fc18e86f71a960bf411e815c817f11c400b8491005e031c02180bf064e0bd4151829f04961bdc13e8b8b14ea034c0d48136818f033444b40bf810609443df408383a60bf41f6407b810606ec329847100f605d400b8491005e021405f86ed05fa0b9417a82dd03f6092c201840113c20434005810f013a077c0de8443018e03fc03b410f852200445c5410d9a96065403b81a9176a02741488233171609cc0728d5d00d902fe0ba86f7063a092a042c1750506068416a81ad07d9020e248808100f600bc24881eb0c1605d4041826b032a092c20481610f7d020e00b8199032e0274062824a80f705d4248802f024a1a04040807b046a092c18e81d90806100437b82e513c206f414e847280f71244340807b02ea09ac0ca812b01021bdc12582d505fa0b9417a82dd080201dc0d4814d08e610d429b85048103012c133847280f7124418e8a750496))) (q (q (ReplayFast.packedGroup 6 0x382006c8e50cfa213c4438853119a003446780dd0672083c44185ef087e17ca006c67d109e221c2ad8d7e801300040098005004a237400c80090ce60be404c889711ca0d6406040098876070447188970012026400b88e5019a19f4427855b0182009c02f888d1112222c17882f7118e214c3ff87b1109206bc4b1803507421d940148149001900a6401802902d205ac0a080b5015a0dc43ae82750426091c3b9402980a6015415484130be50066012801905f2001446e86730002004c0e0809911ca213c060888d0ffe0d041f74019809a1efc0008013004a00144718645002e006446789a501ba111403780f519d635740df81f1049e29d43ec87a5035e2cb410a82a10052002c09d81fc8053005c4718645009a09b41388063005e356c0b2807300ea0dc40f880a5026d00660128013000a070404c800111ca23742ad867d109e22043f3888d0f620064463804d11c6008c0d7814900ba07140e880ae8033294c1d1835f148a03cc17882f704f6051400c8454800300a4000889680531efc0098025000a070446e802905f200c401b88cf01ba376c04c88cd118e0e8c0cd40378062009401482f911ba19cc00980050da201b443888cc8063009401482f9000a237433987bf002607040268031119e269406e8d5d00de00dc07a8ceb1bb602644ba891703e2231c202833912160e8c107802b07de18a44f8403191ba133c04c844506fa231c01880398e1a00e2018c2f903820e8c1f787fb0f6e1fdc4e587f50fce19cc69186290bda084c10d8239081e1ab403d402991c600143df8afb002e11141be8023005100be5268062805305d40a4805d0506242c0d68a7500ee016c6e3819502fe0de2009c013019e1efa009c025000a237446588e50132005c33e80290026002444b80c7119e071c0718027118e08a419b402787460a3a009c8dd000a0094465802711ca026401480d5002611146ae802f00de14740bc84e6805f0094465809911ba001401482590675004e46588e5013200a406a88e3119e154c2208881110e222c3f38a43109200bc11488c707460d7c13c827f03b6233402686450026294c17782731ab600c446984690a6500c6268840f010d004e0d8813f002611a2017c8e501321114014c8b311d203f448180450ff2221c2ab854919ee1292013c0991196009417c88dd0ce6001419f802711ca225c0638a98804f1efc01380e3004a237433988cb000a111411488c7074623943938889065a1edc0d8844905c22332013c8cb119e003c44b88dd119e1efc465802505f2001406a80270452231c47285530b36294c46681b1009a04fc3868468804f1efc06a8336804b232c041800180020262008ca390e6e015c39c400d81ce0a12002c00d000a00fc04d80bf15f60ff4023827d05b61ce2003c7371472193c0f2400591ca003446e8031002209f40148025008e001c3df822706e619f469488cf004e0a5c00288e300820754204826500a200bc239405184420ca4261809f0996056c2a1404184fa1aac200841b06a20d941778545065212643968473111200ac3db86290db1009e00688d3023609f421a802703aa10240f4881303160ba41168123047d009e13e804706e6089c200831d0636009c23782b5040e0d4c35b82810df61bf405484eb02a200f60c8803c804f12fc1a9832908e61c240154007804a00a408d801111ba0034018801705021bf4110820b08e6001c113867d004e233c2b080410e5a23344438301055a214c2828503000a0b44645818f11c6101c19c4027862a0ad40134041817215842058724800f003401880110502082c1108473035e09f402380250052005c04c88b31b0a06f405b810903c601044818401110e001c204404787fa0fec0ea8812804b004400681e107fa0a444598025020901061808005055a0f7c1a485451281001e0c5822d02420f7c00389b9119d001618e8004804b00340f080290236004446e80310132009414088cd0442082c239841b062a233c0338767075500a6008800d0062026444b81e705160cec0f38401063a2a4c18982d1029e05f2008c8dd001a00c404c83a10462090c05f8b730082004419d401586be0d8413c81a502860192008c11b00f2231c00b809b00221efc0598015119e0c5400383d9024200a200ac67d017215840a3872d148622043f3835f04fe12ec00a401180221efa020c897020a23740068031017e047c466824316e603240238231046e0c4c03f80eb079a02ac1ef854502f61cb44438a4315a603bc4678a2101ba001c0de861303f100c608b8104805f0ad407d402b841606240d04029862a009c15a832908e6082c0c4802a804f045c158808906a1009608b81e106020f641b28351017e0ab414e80270501006e0768896801b0264465800d112e00061ac8000801b0cfc006803105320a7c00d80dd045600a403e401b8062003422688cb005e238c05882f915f60ecc21c866305322374459821901fa0a343ed87c512360acc028801b02c600941d4817101a6002c0fd825301890096006803105320a7c06180b115f610e4331802f11ba10d403680250bea1bfc20284ed0196064405d815903ca062c24480a680370a7c22682990142006c020818101ae0d42058c72301a21efa018c0990062232c19f8897018e0002018c00d053e03a400188b301ba11146ae84e709d2) (ReplayFast.packedGroup 5 0x11400983688003003401a803100220064246801d001200042cb802103d900760a48175003a0b74013803d0101008605f802a803b007401881490082012a00ec03102920182002c0330f7e001402288bf0006233c018804f00420074006802d11c6232c011837d001e0be449588c7112e0e8c01c842903222334023800a80671efc0028293005b1efc19280050006007421e802d1195001600188cf000a232c0078897006e1efa002c003119e23942a98031006a1efc008800d000a00640198663080a225c39680b9110e290c6e04037800600e401d81910cc900ce0018039007606540c8812f0016094402380d9006e010c1cb8b73020e04da006c0110065000e001800c800301ac0004051833a0002027c1ef0001013609a8000808f04a4000404587ca0002020c131000100fe2178000807b0454000403b87ae000201cc3f3000100de07b8000806b05cc000403384060002018c12b000100be0db8000805324bc000402784920002012c87f0001008e68180008043377c000401d95de000200cc60300010056112800080271a640004011846a0002006c8b3001a000406e812b02e62a041eb825d00150036000812b02e62a0411a81a7067200f46c8400585220f9a000c0990e0e00143df80010013065c0f180b3044e100c11880bf0372022c04780970caa042a003c12d0312054a002c0070046001446e800911c6003400886730132239444b80bd1a9e222c46688491a56233c4a78591043a0cea008c7bf064a046c00083e3000a008c003800911c600541ae87e510221f8c00688dd0ce6025404c88e5118e02f400888811112233c3f387b701ba004c466806d003212740518c3305e60ed45c086b8802b003446e800911c619cc3df8001000e008c00280950132239446380bd110222243f087e70f6e004446780dd04ba004c466806d0032127461980a305de1aac00a802b0802073c0da812e802b0e8405f801501e20d12008c00511ba1efc01184cf0b3600e4466400d8f7e003400040098f7e00040038023000a05240ba831d0de2371c37b803b009607ac0428093050604b4038827306da38646ad40078f7e008c000800515f62a241c480210122001c0d08283048604040048c650021004e0268171134a0b846758b73009d0036148800d06362dcc05f81cd07f9003614883fb0806077405f40098f2616644d8400191961efc0098025000a23740008009001a19cc17c80198da201b446688e5093a2c12006c1c111c6233404c801711ca19f4427855b111a221c44587ff0eea214c424800d112e031c4b18883129e127c01380330742164446381af011a18ac1de85ed003a)) (q (ReplayFast.packedGroup 3 0x232c00188cf0052238c00788bf004e002c44b4007800e23940028155003a00044658003119e00a447188bf004e00c402640078006233c00088cb001e22fc0028155003a238c4728029004e225c003800b800600c401a8011171e0092003c155003611cc0c4804b000a007447180011196000c467800f117e23940148027112e00c40b880470396001c0a5803b001500a600188cf0002232c00788970f7e03540144027916623a4034401b88e211b400188cf0002232c007800502aa00743df801b03da0032000c00502aa00043df4021808a0474011890480330114195816f06a202741414013807e012419580228013) (ReplayFast.packedGroup 2 0x2e22fc385801f00060014467815500021efc01080131196003c44b80070012008c00640098012011400e832b02de0a04141890b031612fc22e8352800f001400081550012011417f80d30032008c2398737005e062400a805100b2013a000c00711ca00140aa801d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444573 : (runProg 6 (evenMask 217) (s2444573,get4 s2444573 0) p2444573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h59 h60 h64 h84 h89 h92 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2444573 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),(R (R Z1657 u92 92) u128 128),Z2590⟩,⟨⟨(R u7 Z341 7),Z3873,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1034,(R u37 Z1913 37),Z2780⟩,⟨Z522,(R Z1205 u20 20),Z2214,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨Z700,Z1535,Z2371,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z891 84),Z1755,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z415 65),Z3979,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,Z2030,Z2801⟩,⟨(R Z568 u44 44),Z1228,(R Z2270 u124 124),(R u121 Z3150 121)⟩,⟨(R u71 Z740 71),Z1553,Z2411,Z3443⟩⟩,⟨⟨⟨Z180,Z3757,Z180,Z180⟩,Z917,Z1831,(R u84 Z2686 84)⟩,⟨⟨Z458,Z4048,Z458,Z458⟩,Z1121,(R u121 Z2093 121),Z2839⟩,⟨Z599,(R u59 Z1348 59),(R u101 Z2317 101),(R u59 Z3230 59)⟩,⟨Z774,Z1583,(R (R Z2461 u44 44) u64 64),Z3528⟩⟩,⟨⟨⟨Z287,Z3808,Z287,Z287⟩,(R u84 Z1003 84),Z1866,Z2748⟩,⟨⟨Z484,Z4161,Z484,Z484⟩,(R u71 Z1165 71),Z2154,Z2886⟩,⟨(R Z651 u69 69),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2348,Z3323⟩,⟨Z800,Z1605,(R u121 Z2525 121),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),Z1724,Z2594⟩,⟨⟨(R u71 Z361 71),Z3877,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1051,(R u101 Z1934 101),Z2786⟩,⟨Z529,(R u84 Z1213 84),(R Z2221 u123 123),(R u59 (R u57 Z3013 57) 59)⟩,⟨Z704,Z1539,Z2375,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R Z1760 u97 97),Z2648⟩,⟨⟨(R Z436 u89 89),Z4015,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1088,Z2049,Z2805⟩,⟨(R Z572 u44 44),(R (R (R Z1310 u25 25) u30 30) u58 58),(R Z2275 u124 124),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨(R u71 Z748 71),Z1557,Z2420,Z3452⟩⟩,⟨⟨⟨Z185,Z3762,Z185,Z185⟩,(R (R Z940 u3 3) u20 20),(R Z1844 u44 44),Z2700⟩,⟨⟨Z469,Z4063,Z469,Z469⟩,Z1125,(R u121 Z2106 121),Z2850⟩,⟨(R Z621 u5 5),(R (R Z1388 u89 89) u92 92),Z2332,Z3253⟩,⟨Z778,Z1588,Z2472,Z3540⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3827,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1017 84) u92 92),Z1870,Z2757⟩,⟨Z488,(R u71 Z1174 71),(R Z2167 u122 122),Z2897⟩,⟨(R Z676 u30 30),(R Z1494 u89 89),Z2354,Z3328⟩,⟨Z804,(R Z1627 u30 30),Z2541,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,Z869,Z1732,Z2626⟩,⟨⟨(R u71 Z366 71),Z3881,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,(R u101 Z1939 101),Z2792⟩,⟨Z538,(R u84 Z1220 84),Z2253,(R u121 Z3132 121)⟩,⟨(R u7 Z716 7),Z1543,Z2382,Z3424⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,(R u84 Z903 84),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2672 u20 20) u60 60)⟩,⟨⟨Z444,Z4027,Z444,Z444⟩,(R Z1100 u30 30),Z2053,Z2810⟩,⟨Z579,(R (R Z1314 u30 30) u58 58),(R u37 Z2291 37),Z3193⟩,⟨Z758,Z1562,(R Z2430 u103 103),Z3458⟩⟩,⟨⟨⟨Z247,Z3776,Z247,Z247⟩,(R u84 Z948 84),Z1849,(R u101 Z2732 101)⟩,⟨⟨Z476,Z4143,Z476,Z476⟩,(R u7 Z1132 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2859⟩,⟨Z629,(R (R Z1392 u92 92) u123 123),Z2339,(R (R Z3260 u123 123) u128 128)⟩,⟨Z790,Z1592,(R Z2482 u128 128),Z3550⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3831,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1901 101),Z2765⟩,⟨Z493,Z1184,(R u59 Z2189 59),(R Z2907 u128 128)⟩,⟨Z685,(R Z1499 u89 89),Z2361,Z3337⟩,⟨Z808,(R Z1631 u64 64),(R (R Z2565 u49 49) u58 58),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,Z882,Z1751,Z2636⟩,⟨⟨(R u71 Z370 71),Z3962,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1072 u69 69),Z2011,Z2796⟩,⟨(R Z545 u67 67),Z1224,Z2260,(R u121 Z3142 121)⟩,⟨Z728,Z1547,Z2389,Z3433⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3746,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z907,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2679⟩,⟨⟨Z453,Z4042,Z453,Z453⟩,Z1113,Z2057,(R Z2832 u39 39)⟩,⟨(R Z595 u92 92),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2310 101),(R (R Z3207 u122 122) u128 128)⟩,⟨Z768,Z1579,(R Z2457 u44 44),Z3488⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3783,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z969 u67 67),Z1855,(R u101 Z2740 101)⟩,⟨⟨Z480,Z4151,Z480,Z480⟩,(R u7 Z1145 7),(R (R Z2143 u44 44) u58 58),Z2882⟩,⟨Z638,Z1400,Z2344,Z3318⟩,⟨Z796,Z1598,(R Z2487 u128 128),Z3566⟩⟩,⟨⟨⟨Z334,Z3857,Z334,Z334⟩,Z1025,(R u37 Z1907 37),Z2769⟩,⟨Z500,Z1197,Z2203,(R Z2911 u128 128)⟩,⟨Z694,Z1531,Z2367,Z3351⟩,⟨(R u1 Z814 1),(R Z1653 u92 92),Z2577,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3635,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z843 65),(R (R Z1658 u92 92) u128 128),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z342 7),Z3874,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1038,(R u37 Z1915 37),Z2781⟩,⟨Z523,(R u84 Z1209 84),(R Z2217 u123 123),(R u59 (R u57 Z3010 57) 59)⟩,⟨Z701,Z1536,Z2372,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z892 84),Z1756,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z418 65),Z3999,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1079,Z2031,Z2802⟩,⟨(R Z569 u44 44),Z1232,(R Z2272 u124 124),Z3158⟩,⟨(R u71 Z742 71),Z1554,Z2414,Z3446⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3758,(R u84 Z181 84),(R u84 Z181 84)⟩,Z928,Z1834,(R u84 Z2689 84)⟩,⟨⟨Z459,Z4049,Z459,Z459⟩,Z1122,(R u121 Z2096 121),Z2841⟩,⟨Z602,(R u59 Z1360 59),Z2325,(R (R Z3235 u61 61) u64 64)⟩,⟨Z775,Z1584,Z2462,Z3530⟩⟩,⟨⟨⟨Z288,Z3822,Z288,Z288⟩,(R u84 Z1006 84),Z1867,Z2753⟩,⟨⟨Z485,(R (R Z4162 u60 60) u124 124),Z485,Z485⟩,(R u71 Z1167 71),Z2161,Z2888⟩,⟨Z652,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2349,Z3324⟩,⟨Z801,Z1606,(R u121 Z2529 121),Z3583⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3651,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z856 65),Z1726,(R u59 Z2611 59)⟩,⟨⟨(R u71 Z362 71),Z3878,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1053,(R u101 Z1936 101),Z2788⟩,⟨Z531,(R u84 Z1215 84),(R Z2222 u123 123),(R u59 (R u57 Z3014 57) 59)⟩,⟨(R u7 Z707 7),Z1540,Z2377,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,(R Z1761 u97 97),Z2650⟩,⟨⟨Z440,Z4018,Z440,Z440⟩,Z1092,Z2050,Z2806⟩,⟨Z573,(R (R (R Z1311 u25 25) u30 30) u58 58),Z2276,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨(R u71 Z749 71),Z1558,Z2421,Z3454⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3763,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z944 84),Z1845,(R u37 Z2710 37)⟩,⟨⟨Z470,(R (R Z4076 u60 60) u124 124),Z470,Z470⟩,Z1126,(R u121 Z2109 121),(R Z2855 u103 103)⟩,⟨(R Z625 u5 5),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2333,Z3257⟩,⟨Z785,Z1589,Z2474,Z3542⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3828,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u84 Z1018 84) u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2758⟩,⟨Z489,(R u71 Z1175 71),(R Z2168 u122 122),Z2898⟩,⟨(R Z678 u30 30),(R Z1495 u89 89),Z2356,Z3331⟩,⟨Z805,(R (R Z1628 u30 30) u64 64),Z2560,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,Z871,(R Z1734 u33 33),Z2630⟩,⟨⟨(R u71 Z367 71),Z3885,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1062,(R u101 Z1940 101),Z2793⟩,⟨(R Z540 u67 67),(R u84 Z1221 84),Z2254,(R u121 Z3136 121)⟩,⟨(R u7 Z719 7),Z1544,Z2383,Z3425⟩⟩,⟨⟨⟨Z141,Z3741,Z141,Z141⟩,(R u84 Z904 84),Z1799,Z2674⟩,⟨⟨Z450,(R (R Z4031 u60 60) u124 124),Z450,Z450⟩,(R Z1102 u30 30),Z2054,Z2811⟩,⟨Z581,Z1331,(R (R Z2299 u41 41) u61 61),Z3204⟩,⟨Z759,Z1563,(R Z2432 u103 103),Z3463⟩⟩,⟨⟨⟨Z264,Z3778,Z264,Z264⟩,(R u84 Z950 84),Z1851,(R u101 Z2734 101)⟩,⟨⟨Z477,(R (R Z4144 u60 60) u124 124),Z477,Z477⟩,(R u7 Z1137 7),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2875⟩,⟨Z631,(R (R Z1393 u89 89) u123 123),Z2341,(R (R Z3262 u123 123) u128 128)⟩,⟨Z791,Z1594,(R Z2484 u128 128),Z3551⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3853,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u84 Z1022 84) u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2766⟩,⟨Z496,Z1186,(R (R Z2192 u41 41) u44 44),Z2908⟩,⟨Z686,Z1527,Z2362,Z3338⟩,⟨Z809,(R (R Z1632 u30 30) u64 64),(R (R Z2566 u49 49) u58 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,Z1752,Z2639⟩,⟨⟨Z386,Z3963,Z386,Z386⟩,(R Z1073 u69 69),Z2025,Z2797⟩,⟨Z546,(R u84 Z1225 84),Z2262,(R u121 Z3143 121)⟩,⟨(R u71 Z733 71),Z1549,Z2392,Z3434⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3752,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z909,Z1818,(R u84 Z2680 84)⟩,⟨⟨Z454,Z4043,Z454,Z454⟩,Z1117,(R Z2058 u103 103),Z2833⟩,⟨(R Z596 u92 92),(R (R Z1339 u89 89) u122 122),(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨Z770,Z1580,(R (R Z2458 u44 44) u64 64),Z3489⟩⟩,⟨⟨⟨Z284,Z3784,Z284,Z284⟩,(R u84 Z997 84),Z1858,(R u101 Z2742 101)⟩,⟨⟨Z481,Z4153,Z481,Z481⟩,Z1151,Z2144,(R Z2883 u64 64)⟩,⟨(R Z646 u69 69),Z1406,Z2345,Z3319⟩,⟨Z797,Z1600,(R u121 Z2516 121),Z3568⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1028,(R u37 Z1910 37),Z2770⟩,⟨Z503,Z1198,Z2205,(R u121 Z2939 121)⟩,⟨Z697,Z1532,Z2368,Z3352⟩,⟨(R u1 Z817 1),(R (R Z1654 u92 92) u128 128),Z2583,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z847 65),Z1712,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1041,(R u101 Z1932 101),Z2783⟩,⟨Z525,Z1210,(R Z2219 u123 123),(R u59 (R u57 Z3011 57) 59)⟩,⟨Z702,Z1537,Z2373,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z894 84),Z1758,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z424 65),Z4000,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1082,(R Z2034 u39 39),Z2803⟩,⟨(R Z570 u44 44),Z1288,(R Z2273 u124 124),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z745 71),Z1555,Z2415,Z3449⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3759,(R u84 Z183 84),(R u84 Z183 84)⟩,Z930,(R Z1839 u44 44),(R u84 Z2692 84)⟩,⟨⟨Z460,Z4057,Z460,Z460⟩,Z1123,(R u121 Z2100 121),Z2843⟩,⟨Z605,(R Z1362 u25 25),Z2329,Z3251⟩,⟨Z776,Z1585,Z2463,Z3531⟩⟩,⟨⟨⟨Z291,Z3823,Z291,Z291⟩,(R u84 Z1009 84),Z1868,Z2754⟩,⟨⟨Z486,(R (R Z4165 u60 60) u124 124),Z486,Z486⟩,(R u71 Z1169 71),(R Z2164 u122 122),Z2889⟩,⟨Z661,Z1475,Z2351,Z3325⟩,⟨Z802,Z1611,(R u121 Z2532 121),Z3585⟩⟩⟩,⟨⟨⟨⟨Z35,Z3652,Z35,Z35⟩,(R Z859 u89 89),Z1728,(R Z2617 u49 49)⟩,⟨⟨(R u71 Z363 71),Z3879,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1054,(R u101 Z1937 101),Z2790⟩,⟨Z532,Z1217,Z2250,(R u59 (R u57 Z3015 57) 59)⟩,⟨(R u7 Z710 7),Z1541,Z2379,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z901 84),(R Z1763 u97 97),Z2653⟩,⟨⟨Z441,Z4019,Z441,Z441⟩,Z1095,Z2051,Z2807⟩,⟨Z574,(R (R Z1312 u25 25) u58 58),(R u37 Z2278 37),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨(R u71 Z751 71),Z1559,Z2424,Z3455⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3764,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z945 84),Z1846,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z472,(R (R Z4111 u60 60) u124 124),Z472,Z472⟩,Z1127,(R Z2112 u97 97),(R Z2856 u103 103)⟩,⟨Z626,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2335,(R (R Z3258 u123 123) u128 128)⟩,⟨Z787,Z1590,Z2476,Z3545⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3829,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1019 84),(R u101 Z1891 101),Z2762⟩,⟨Z491,Z1177,(R Z2169 u122 122),Z2901⟩,⟨Z681,(R Z1496 u89 89),Z2358,Z3333⟩,⟨Z806,(R (R Z1629 u30 30) u64 64),(R (R Z2562 u49 49) u58 58),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,Z873,Z1749,Z2632⟩,⟨⟨(R u71 Z368 71),Z3886,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,(R u101 Z1941 101),Z2794⟩,⟨(R Z541 u67 67),Z1222,Z2256,(R u121 Z3137 121)⟩,⟨(R u7 Z722 7),Z1545,Z2385,Z3427⟩⟩,⟨⟨⟨Z156,Z3742,Z156,Z156⟩,(R u84 Z905 84),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2676⟩,⟨⟨Z451,Z4032,Z451,Z451⟩,Z1103,Z2055,Z2813⟩,⟨Z583,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z2304 101),(R (R Z3205 u122 122) u128 128)⟩,⟨Z761,Z1564,Z2435,Z3477⟩⟩,⟨⟨⟨Z267,Z3780,Z267,Z267⟩,(R u84 Z952 84),Z1852,(R u101 Z2736 101)⟩,⟨⟨Z478,Z4145,Z478,Z478⟩,(R u7 Z1139 7),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2880 u64 64)⟩,⟨Z632,Z1395,Z2342,(R Z3263 u123 123)⟩,⟨Z794,Z1595,(R Z2485 u128 128),Z3563⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,Z1905,Z2767⟩,⟨Z497,Z1191,Z2200,(R Z2909 u128 128)⟩,⟨Z688,Z1528,Z2365,Z3339⟩,⟨Z810,Z1634,(R Z2567 u58 58),Z3614⟩⟩⟩,⟨⟨⟨⟨Z61,Z3689,Z61,Z61⟩,Z884,Z1753,(R Z2641 u123 123)⟩,⟨⟨Z387,(R (R Z3977 u60 60) u124 124),Z387,Z387⟩,(R Z1074 u69 69),Z2028,Z2798⟩,⟨Z558,(R u84 Z1226 84),Z2264,(R u121 Z3144 121)⟩,⟨(R u71 Z736 71),Z1550,(R Z2408 u39 39),Z3437⟩⟩,⟨⟨⟨Z178,Z3753,Z178,Z178⟩,Z910,Z1825,(R u84 Z2683 84)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,Z1119,(R Z2059 u103 103),Z2834⟩,⟨(R Z597 u92 92),(R (R Z1340 u92 92) u122 122),(R u101 Z2313 101),(R (R Z3210 u122 122) u128 128)⟩,⟨Z771,Z1581,(R Z2459 u64 64),Z3501⟩⟩,⟨⟨⟨Z285,Z3795,Z285,Z285⟩,(R u84 Z999 84),Z1859,(R u101 Z2745 101)⟩,⟨⟨Z482,(R (R Z4155 u60 60) u124 124),Z482,Z482⟩,(R u71 Z1158 71),Z2145,(R Z2884 u64 64)⟩,⟨(R Z647 u69 69),(R (R Z1420 u20 20) u60 60),Z2346,Z3321⟩,⟨Z798,Z1603,(R u121 Z2519 121),Z3569⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1030,(R u37 Z1911 37),Z2771⟩,⟨(R Z519 u3 3),Z1202,Z2207,(R u121 Z2940 121)⟩,⟨Z698,Z1533,Z2369,Z3353⟩,⟨(R u1 Z823 1),(R (R Z1655 u92 92) u128 128),(R Z2588 u122 122),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),Z1723,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3876,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1046 u5 5),(R u101 Z1933 101),Z2784⟩,⟨Z526,Z1212,(R Z2220 u123 123),(R u59 (R u57 Z3012 57) 59)⟩,⟨Z703,Z1538,Z2374,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,Z895,(R Z1759 u97 97),Z2647⟩,⟨⟨(R u65 Z428 65),(R (R Z4014 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1083,Z2048,Z2804⟩,⟨(R Z571 u44 44),Z1302,(R Z2274 u124 124),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨(R u71 Z746 71),Z1556,Z2418,Z3451⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3760,(R u84 Z184 84),(R u84 Z184 84)⟩,Z932,(R Z1843 u44 44),(R Z2694 u124 124)⟩,⟨⟨Z467,(R (R Z4062 u60 60) u124 124),Z467,Z467⟩,Z1124,(R u121 Z2102 121),Z2847⟩,⟨Z609,Z1384,Z2330,Z3252⟩,⟨Z777,Z1586,Z2465,Z3534⟩⟩,⟨⟨⟨Z293,Z3825,Z293,Z293⟩,(R u84 Z1012 84),Z1869,Z2755⟩,⟨⟨Z487,(R (R Z4166 u60 60) u124 124),Z487,Z487⟩,(R u71 Z1172 71),(R Z2166 u122 122),Z2891⟩,⟨(R Z675 u30 30),Z1476,Z2353,Z3327⟩,⟨Z803,Z1612,(R Z2537 u97 97),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,Z1729,Z2621⟩,⟨⟨(R u71 Z365 71),Z3880,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1056,(R u101 Z1938 101),Z2791⟩,⟨Z535,(R u84 Z1219 84),Z2251,(R (R u59 Z3024 59) u60 60)⟩,⟨(R u7 Z714 7),Z1542,Z2380,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z902 84),Z1765,Z2659⟩,⟨⟨Z443,Z4026,Z443,Z443⟩,(R Z1098 u30 30),Z2052,Z2808⟩,⟨Z576,(R (R (R Z1313 u25 25) u30 30) u58 58),(R u37 Z2285 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z754,Z1560,Z2427,Z3456⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3775,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z947 84),Z1848,(R u101 Z2729 101)⟩,⟨⟨Z473,(R (R Z4137 u60 60) u124 124),Z473,Z473⟩,Z1128,Z2117,(R Z2858 u103 103)⟩,⟨Z628,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2336,(R (R Z3259 u123 123) u128 128)⟩,⟨Z788,Z1591,Z2479,Z3546⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3830,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1892 101),Z2764⟩,⟨Z492,Z1182,Z2170,(R Z2906 u128 128)⟩,⟨Z684,(R Z1498 u89 89),Z2359,Z3335⟩,⟨Z807,(R (R Z1630 u30 30) u64 64),(R (R Z2563 u49 49) u58 58),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,Z881,Z1750,Z2633⟩,⟨⟨(R u71 Z369 71),(R (R Z3957 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1070 u69 69),Z1957,Z2795⟩,⟨(R Z544 u67 67),Z1223,Z2258,(R u121 Z3138 121)⟩,⟨(R u7 Z723 7),Z1546,Z2388,Z3430⟩⟩,⟨⟨⟨Z159,Z3745,Z159,Z159⟩,(R u84 Z906 84),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u84 Z2677 84)⟩,⟨⟨Z452,Z4033,Z452,Z452⟩,Z1111,Z2056,Z2815⟩,⟨(R Z593 u92 92),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u101 Z2307 101),(R (R Z3206 u122 122) u128 128)⟩,⟨Z764,Z1565,(R (R Z2456 u44 44) u64 64),Z3483⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3782,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,Z1853,(R u101 Z2738 101)⟩,⟨⟨Z479,(R (R Z4150 u60 60) u124 124),Z479,Z479⟩,(R u7 Z1141 7),(R (R Z2142 u41 41) u58 58),(R Z2881 u64 64)⟩,⟨Z635,Z1397,Z2343,Z3317⟩,⟨Z795,Z1597,(R Z2486 u128 128),Z3564⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3855,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1024,(R u37 Z1906 37),Z2768⟩,⟨Z499,Z1196,Z2201,(R Z2910 u128 128)⟩,⟨Z690,Z1530,Z2366,Z3341⟩,⟨Z811,Z1635,Z2573,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z887 u20 20),Z1754,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z398 1),Z3978,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1075 u69 69),Z2029,Z2799⟩,⟨Z567,(R u84 Z1227 84),Z2267,(R u121 Z3149 121)⟩,⟨(R u71 Z739 71),Z1551,Z2409,Z3439⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3756,(R u84 Z179 84),(R u84 Z179 84)⟩,Z915,Z1830,Z2685⟩,⟨⟨Z456,(R (R Z4047 u60 60) u124 124),Z456,Z456⟩,Z1120,(R Z2060 u103 103),Z2837⟩,⟨(R Z598 u92 92),Z1341,(R u101 Z2316 101),Z3211⟩,⟨Z772,Z1582,(R (R Z2460 u44 44) u64 64),Z3525⟩⟩,⟨⟨⟨Z286,Z3801,Z286,Z286⟩,(R u84 Z1000 84),Z1865,(R u101 Z2746 101)⟩,⟨⟨Z483,(R (R Z4159 u60 60) u124 124),Z483,Z483⟩,(R u71 Z1163 71),Z2152,(R Z2885 u64 64)⟩,⟨(R Z649 u69 69),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2347,Z3322⟩,⟨Z799,Z1604,(R u121 Z2523 121),Z3570⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1032,(R u37 Z1912 37),Z2773⟩,⟨Z520,(R Z1203 u20 20),Z2211,(R u121 Z2942 121)⟩,⟨Z699,Z1534,Z2370,Z3359⟩,⟨(R (R Z833 u25 25) u49 49),(R Z1656 u128 128),(R Z2589 u122 122),Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444573 ok2444573)
