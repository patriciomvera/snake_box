import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2486796 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16644489270) (lf 286725) (lf 286725)) (lf 11879686315) (lf 9076798002144061571222) (lf 16980549861)) (node (node (lf 14026940553) (lf 125358553464916) (lf 14026940553) (lf 14026940553)) (lf 9076653869361651925142) (lf 123709890928845) (lf 572024230805094494)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 128108474425541) (lf 3227987)) (node (lf 441380254091886627) (lf 6241755149) (lf 8389500973) (lf 125354526933016))) (node (node (node (lf 73735) (lf 12885450816) (lf 73735) (lf 73735)) (lf 16040452263) (lf 136903762043093) (lf 17114783975)) (node (node (lf 14295474323) (lf 126459138850916) (lf 14295474323) (lf 14295474323)) (lf 1531963) (lf 105785658228184424664121374) (lf 17114603713)) (node (lf 4228112411) (lf 1728707) (lf 9076870068535266394310) (lf 10201653272)) (node (lf 1368103) (lf 1712209) (lf 8523735143) (lf 123155772080156))) (node (node (node (lf 2751668233) (lf 14362001475) (lf 2751668233) (lf 2751668233)) (lf 4362477609) (lf 8255168603) (lf 8389615723)) (node (lf 84023517438318590189256710) (lf 138551351525548) (lf 53332555800609) (lf 3162383)) (node (lf 53328528793625) (lf 98531217821735768159698950) (lf 860201) (lf 1695751)) (node (lf 6715398561535624495238) (lf 5839151123) (lf 60480387940400) (lf 123156577386536))) (node (node (node (lf 1302663) (lf 14362001487) (lf 1302663) (lf 1302663)) (lf 12550824099) (lf 68725718605853) (lf 16846119099)) (node (lf 48380189523976) (lf 69823216705583) (lf 7181492323) (lf 3326241)) (node (lf 106113677910169) (lf 1695949) (lf 16040960235) (lf 16912539772)) (node (lf 32438747504683) (lf 14564368595) (lf 2007251) (lf 125355869110316)))) (node (node (node (node (lf 548899) (lf 12482797626) (lf 548899) (lf 548899)) (lf 3288719403) (lf 1777753) (lf 2023543)) (node (node (lf 1812127763) (lf 139652204838996) (lf 1812127763) (lf 1812127763)) (lf 106115288719529) (lf 139103053717661) (lf 572022031244836926)) (node (lf 51129505521691) (lf 4362584096) (lf 1892455) (lf 3277151)) (node (lf 1859747) (lf 15906480325) (lf 59930162339885) (lf 139648178307096))) (node (node (node (lf 1122439) (lf 116561118134336) (lf 1122439) (lf 1122439)) (lf 35737416622125) (lf 136903762043033) (lf 16577781943)) (node (node (lf 14228357266) (lf 16644882534) (lf 14228357266) (lf 14228357266)) (lf 9224227823600260169882) (lf 123710025162911) (lf 16711950529)) (node (lf 6375858207) (lf 6778626117) (lf 9076870068535266164902) (lf 11275395112)) (node (lf 56628003282983) (lf 794705) (lf 69826438291503) (lf 138548935098396))) (node (node (node (lf 24740957921293) (lf 15301640259) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766697) (lf 14832853203) (lf 8523833435)) (node (lf 100615985504407) (lf 35738356244535) (lf 3579091739248066953248) (lf 3293455)) (node (lf 53328528777241) (lf 5436399685) (lf 136904835899561) (lf 14228185172)) (node (lf 26391030841352) (lf 14295916691) (lf 974947) (lf 138549740404776))) (node (node (node (lf 927837191354318982) (lf 15301640271) (lf 927837191354318982) (lf 927837191354318982)) (lf 65425170161703) (lf 68725987057741) (lf 8389607532)) (node (lf 10268893321) (lf 96114251527134608856825886) (lf 15504023779) (lf 3309867)) (node (lf 123705863938201) (lf 1794255) (lf 9224444023324234498218) (lf 92369177608216)) (node (lf 58827831861283) (lf 52232775720983) (lf 2023635) (lf 139649520484396)))) (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 6510288983) (lf 7986798679)) (node (node (lf 1466515) (lf 16644751446) (lf 1466515) (lf 1466515)) (lf 136901614297257) (lf 69825498701915) (lf 17114587327)) (node (lf 414348759850500108) (lf 12953575601) (lf 4353927054535982596166) (lf 3285391)) (node (lf 11611218083) (lf 663631) (lf 139104127590605) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 4362477615) (lf 136904298930329) (lf 16712114393)) (node (node (lf 30238247673875) (lf 17047683198) (lf 30238247673875) (lf 30238247673875)) (lf 12550774941) (lf 9371954918371161129118) (lf 3195139)) (node (lf 12819095703) (lf 6778560517) (lf 7047274597) (lf 12214919222)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 1076488969238724782) (lf 102265856147496))) (node (node (node (lf 9887797112474236461060) (lf 2031683) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 417827) (lf 14698569883) (lf 114248139091603012690067514)) (node (lf 118209782145171) (lf 35738356211759) (lf 436899747296051232) (lf 3277079)) (node (lf 35736342700049) (lf 468422745127436356) (lf 1925227) (lf 15033491552)) (node (lf 57177826205704) (lf 8043744303020015894674) (lf 1007699) (lf 105564659515436))) (node (node (node (lf 3288473613) (lf 2031695) (lf 3288473613) (lf 3288473613)) (lf 531458844581576726) (lf 51132995575837) (lf 16980599021)) (node (lf 14563877001) (lf 106115691372703) (lf 15504007331) (lf 3211591)) (node (lf 123708011454617) (lf 1925339) (lf 7315742765) (lf 105563317338136)) (node (lf 129205167038635) (lf 4353854988144777773126) (lf 2056371) (lf 13087719478)))) (node (node (node (node (lf 872488965) (lf 126456320278586) (lf 872488965) (lf 872488965)) (lf 16040468655) (lf 53332287332377) (lf 17114800375)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 136902151184537) (lf 69825364451415) (lf 17114833121)) (node (lf 2214846487) (lf 680003) (lf 131407277777095) (lf 3187075)) (node (lf 11544101026) (lf 1712335) (lf 1135037413930401964) (lf 10469629980))) (node (node (node (lf 2751537157) (lf 1695811) (lf 2751537157) (lf 2751537157)) (lf 35737416605713) (lf 6376104027) (lf 16711884985)) (node (lf 47832447000599) (lf 16980123821) (lf 53332690051153) (lf 3350935)) (node (lf 18144022470681) (lf 116561924366530) (lf 7047274537) (lf 12886007872)) (node (lf 127005338443943) (lf 5839167571) (lf 7449747505) (lf 11274936360))) (node (node (node (lf 9961593105864873607174) (lf 17046683715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840803) (lf 68725987057755) (lf 17114816747)) (node (lf 1253401) (lf 69823350956063) (lf 1859683) (lf 3326235)) (node (lf 87045020344130017658339344) (lf 468422745127419912) (lf 7315742763) (lf 15436144742)) (node (lf 101716168335497) (lf 48384216547396) (lf 679987) (lf 13892943916))) (node (node (node (lf 3288604689) (lf 17046683727) (lf 3288604689) (lf 3288604689)) (lf 105015777091751) (lf 105181121531399715726917660) (lf 2089087)) (node (lf 32437539397651) (lf 140200551866543) (lf 59380608049250) (lf 3244363)) (node (lf 1335331) (lf 6241755205) (lf 8389501029) (lf 13892780056)) (node (lf 59926672416811) (lf 119311441649815) (lf 9224480056518695862450) (lf 117659958689846))))) (node (node (node (node (node (lf 548869) (lf 138550679928886) (lf 548869) (lf 548869)) (lf 11611234445) (lf 9076770979996205891734) (lf 16980549845)) (node (node (lf 14027202705) (lf 126458065109076) (lf 14027202705) (lf 14027202705)) (lf 9076626847213796245654) (lf 139103322218709) (lf 572024230805094462)) (node (lf 981871590655615122) (lf 1581121) (lf 15369789637) (lf 3277149)) (node (lf 1368227) (lf 7315496973) (lf 7315497005) (lf 126454038577176))) (node (node (node (lf 188423) (lf 13087801408) (lf 188423) (lf 188423)) (lf 16040583343) (lf 119311441764505) (lf 17114783959)) (node (node (lf 14295474329) (lf 16644866148) (lf 14295474329) (lf 14295474329)) (lf 549473243359494186) (lf 105785658223678075989245982) (lf 16980582625)) (node (lf 6375596059) (lf 1859779) (lf 9076870068535266394278) (lf 10469212167)) (node (lf 25841275035683) (lf 6510223437) (lf 7449927727) (lf 125354795368476))) (node (node (node (lf 92919001391241) (lf 14362894422) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 6376087579) (lf 8389615707)) (node (lf 84023517546408279781031942) (lf 138551351525532) (lf 53332555735073) (lf 3211535)) (node (lf 53330676293663) (lf 963883583311200390) (lf 136904835916005) (lf 1105999)) (node (lf 8486285992611741450374) (lf 102157552558725185994768402) (lf 60480119504944) (lf 125355600674856))) (node (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 12550824083) (lf 53332555767885) (lf 9372081034554964132026)) (node (lf 396334361072549896) (lf 69823216705567) (lf 6913024035) (lf 3227943)) (node (lf 123705863954585) (lf 1679555) (lf 16040943843) (lf 17046683655)) (node (lf 32438613270563) (lf 14295916741) (lf 2007219) (lf 126455380754476)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087752250) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 53332287348821) (lf 8523800679)) (node (node (lf 5570256915) (lf 123159664394326) (lf 5570256915) (lf 5570256915)) (lf 106115288719513) (lf 9298167940976811278492) (lf 4686022498755334094910)) (node (lf 51129505521677) (lf 35738289045536) (lf 61029808365607) (lf 3318163)) (node (lf 11476983971) (lf 15906611405) (lf 68726792233005) (lf 92369446043676))) (node (node (node (lf 1237127) (lf 117660629778496) (lf 1237127) (lf 1237127)) (lf 3288719405) (lf 136904298930389) (lf 16577650871)) (node (node (lf 14228357272) (lf 138553901154406) (lf 14228357272) (lf 14228357272)) (lf 12953542829) (lf 140202699612375) (lf 139654890193088)) (node (lf 12819112095) (lf 5167947781) (lf 9076870067985174806694) (lf 11543085063)) (node (lf 56628540153895) (lf 6510223377) (lf 110621361574202983892762670) (lf 139648446742556))) (node (node (node (lf 24740957888517) (lf 15302418532) (lf 24740957888517) (lf 24740957888517)) (lf 106114751733905) (lf 14967070931) (lf 8523833403)) (node (lf 118208171548823) (lf 35738356244527) (lf 436900847076180000) (lf 3326223)) (node (lf 35736342732817) (lf 5436399625) (lf 136355080093924) (lf 14362001415)) (node (lf 57177826205734) (lf 14698602707) (lf 974931) (lf 139649252048936))) (node (node (node (lf 1187857) (lf 15302516836) (lf 1187857) (lf 1187857)) (lf 65425170161687) (lf 53332555702301) (lf 8389607516)) (node (lf 12416393367) (lf 96114251522628260181950494) (lf 15772459235) (lf 3277119)) (node (lf 123705863938193) (lf 1925327) (lf 1941613) (lf 94568200896536)) (node (lf 10994736874783114616866) (lf 52232641470487) (lf 2023603) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 53332287348761) (lf 7986798647)) (node (node (lf 1728659) (lf 138552827412566) (lf 1728659) (lf 1728659)) (lf 136901614297241) (lf 69825498701911) (lf 140204578824383)) (node (lf 50579682598924) (lf 1581241) (lf 4353927054535982596134) (lf 3309935)) (node (lf 15369314467) (lf 647239) (lf 139104127590573) (lf 105563585773596))) (node (node (node (lf 1140924421) (lf 16644571200) (lf 1140924421) (lf 1140924421)) (lf 35737416605737) (lf 1117015867454570708) (lf 16712114361)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 16980074669) (lf 9371954918370892693662) (lf 3227907)) (node (lf 14966579351) (lf 55531042086981) (lf 57731273498665) (lf 12482723847)) (node (lf 100616656707747) (lf 123159329751244) (lf 1144045712696787118) (lf 105564391079976))) (node (node (node (lf 9887797121270329483268) (lf 2031811) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 417811) (lf 9224371956933029675162) (lf 16980599019)) (node (lf 118209782210711) (lf 35738356211743) (lf 15101321437) (lf 3326231)) (node (lf 53328528744465) (lf 468418346409820168) (lf 7449976939) (lf 15301640199)) (node (lf 12416524455) (lf 1744981) (lf 1007667) (lf 11543273516))) (node (node (node (lf 2214731785) (lf 2031823) (lf 2214731785) (lf 2214731785)) (lf 531454995955236886) (lf 68725718556701) (lf 16980599005)) (node (lf 7969822190145161576584) (lf 140200686117047) (lf 8634112179769926238370) (lf 3227975)) (node (lf 8265006124671624773784) (lf 1053962173398220994) (lf 68726792478821) (lf 10201096216)) (node (lf 837765199746654370) (lf 4353854988144777773078) (lf 1859795) (lf 12214460470)))) (node (node (node (node (lf 4630585349) (lf 16644522042) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 5973385241) (lf 16712130791)) (node (node (lf 14161240211) (lf 16644833376) (lf 14161240211) (lf 14161240211)) (lf 136901614182553) (lf 52232909938719) (lf 17114833089)) (node (lf 4228128799) (lf 811075) (lf 128108608413863) (lf 3219847)) (node (lf 15302197410) (lf 1695943) (lf 1957999) (lf 13892812828))) (node (node (node (lf 22541666230281) (lf 1695939) (lf 22541666230281) (lf 22541666230281)) (lf 4362477613) (lf 6241869907) (lf 9187586568371679461560)) (node (lf 47832446984211) (lf 16980123805) (lf 53332690051105) (lf 3178765)) (node (lf 35736342749213) (lf 125358017388738) (lf 860261) (lf 1597447)) (node (lf 127005875314855) (lf 6107603027) (lf 7315529777) (lf 13892911144))) (node (node (node (lf 1187975) (lf 17047249022) (lf 1187975) (lf 1187975)) (lf 12550856883) (lf 53332555816989) (lf 17114816731)) (node (lf 18143619768329) (lf 34638576148527) (lf 6913040483) (lf 3178785)) (node (lf 87046200935750735069642768) (lf 630851) (lf 7449960547) (lf 2031623)) (node (lf 128104447402121) (lf 50583239802948) (lf 549504032302579762) (lf 116559775957036))) (node (node (node (lf 5436088337) (lf 17047347326) (lf 5436088337) (lf 5436088337)) (lf 101717107859607) (lf 123709890978005) (lf 69827243663455)) (node (lf 50031738724379) (lf 140200551866527) (lf 57181383442500) (lf 3260747)) (node (lf 2886000675) (lf 7315497029) (lf 7315693645) (lf 116558433779736)) (node (lf 26391299309580) (lf 122609976533143) (lf 16980582645) (lf 123157516910646))))) (node (node (node (node (node (lf 286727) (lf 139650191573046) (lf 286727) (lf 286727)) (lf 1417357) (lf 9076798002144061472918) (lf 16443547861)) (node (node (lf 7674638256168252833928) (lf 16644735060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653869361651826838) (lf 123709890928797) (lf 572024230804963390)) (node (lf 1286173) (lf 35738356162593) (lf 15638241477) (lf 3211615)) (node (lf 1400995) (lf 3984911095072614285324) (lf 68726792429645) (lf 16644243480))) (node (node (node (lf 319495) (lf 12885549120) (lf 319495) (lf 319495)) (lf 1450033) (lf 136904298930391) (lf 17114783927)) (node (node (lf 10470228114) (lf 138553766936676) (lf 10470228114) (lf 10470228114)) (lf 549473243359494170) (lf 123710025195735) (lf 16980582593)) (node (lf 4228112407) (lf 1613893) (lf 8781695141208057757862) (lf 10470088732)) (node (lf 30239321546787) (lf 663629) (lf 8523735087) (lf 126454307012636))) (node (node (node (lf 83572548509830) (lf 15033172035) (lf 83572548509830) (lf 83572548509830)) (lf 4362477585) (lf 4501428942933745877018) (lf 8389615675)) (node (lf 100615582834835) (lf 138551351410844) (lf 53332287299617) (lf 3244303)) (node (lf 18143888220177) (lf 1035941177349128326) (lf 128108608659625) (lf 1695879)) (node (lf 1384489) (lf 14430150867) (lf 59380607877168) (lf 126455112319016))) (node (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 68725987057749) (lf 2072701)) (node (lf 48380659310600) (lf 69823216672815) (lf 7181459491) (lf 3195179)) (node (lf 88521223381137) (lf 1794253) (lf 16846282987) (lf 17046757502)) (node (lf 58826892337187) (lf 9003002018649834406084) (lf 2056439) (lf 16644407340)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 5973401685) (lf 8523800663)) (node (node (lf 369322658980085779) (lf 125358687682646) (lf 369322658980085779) (lf 369322658980085779)) (lf 136902151184567) (lf 1826911) (lf 17114816751)) (node (lf 17594132414476) (lf 4362469408) (lf 61029808136231) (lf 3342687)) (node (lf 15235080355) (lf 8707854109071898083468) (lf 139104127639781) (lf 94568469331996))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 123709622493337) (lf 16712130793)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 12953542813) (lf 140202699579551) (lf 139654889996480)) (node (lf 10671579287) (lf 6778691653) (lf 1908841) (lf 11543830572)) (node (lf 56628540137507) (lf 663569) (lf 140203773485287) (lf 94569274638376))) (node (node (node (lf 42334217674757) (lf 15435874371) (lf 42334217674757) (lf 42334217674757)) (lf 450611) (lf 16846151899) (lf 8255266875)) (node (lf 118209782161559) (lf 35738356244511) (lf 436900847076114464) (lf 3211543)) (node (lf 53328528777233) (lf 7047012361) (lf 128108541542568) (lf 14362402902)) (node (lf 57177356419080) (lf 14430134419) (lf 974899) (lf 100067101294636))) (node (node (node (lf 1140957193) (lf 15435874383) (lf 1140957193) (lf 1140957193)) (lf 279253416822489110) (lf 68725987057693) (lf 68727664902236)) (node (lf 14563877015) (lf 106115691405495) (lf 15369789603) (lf 3350935)) (node (lf 106113677861009) (lf 1794243) (lf 7315742821) (lf 100065759117336)) (node (lf 10994736881380318601250) (lf 52232641372183) (lf 2056419) (lf 105565330604086)))) (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 5973401625) (lf 7986667575)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 106115288604825) (lf 53332690001951) (lf 9408965512754617893054)) (node (lf 1286299) (lf 565315) (lf 4353900032388126785574) (lf 3228023)) (node (lf 15369347235) (lf 778319) (lf 130307497500845) (lf 10469531676))) (node (node (node (lf 22541666164741) (lf 138551351017536) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 1008925627905638552) (lf 16712016089)) (node (lf 30238650343447) (lf 16980074653) (lf 9371950412022486253726) (lf 3252619)) (node (lf 14966841503) (lf 97926681115943859833552900) (lf 860263) (lf 12483354682)) (node (lf 127004935774371) (lf 114912791199888) (lf 7449976881) (lf 11274838056))) (node (node (node (lf 112711552966797) (lf 16912449603) (lf 112711552966797) (lf 112711552966797)) (lf 3959873587) (lf 1810525) (lf 16980599003)) (node (lf 6715326495144419672198) (lf 69823350956087) (lf 15101321377) (lf 3195163)) (node (lf 53330676293657) (lf 468422744456331272) (lf 7315742819) (lf 15301927012)) (node (lf 11342766217) (lf 414379549934633028) (lf 811091) (lf 13087637548))) (node (node (node (lf 3288473609) (lf 16912449615) (lf 3288473609) (lf 3288473609)) (lf 531458844581478422) (lf 68725718491165) (lf 2072827)) (node (lf 1269787) (lf 105015911309487) (lf 1876069) (lf 3342663)) (node (lf 8265006124671624773776) (lf 1679437) (lf 59930565189677) (lf 13087473688)) (node (lf 1053937981860438178) (lf 4353827965996922093590) (lf 1859763) (lf 13893025846)))) (node (node (node (node (lf 4630618117) (lf 138550948364346) (lf 4630618117) (lf 4630618117)) (lf 16040452267) (lf 6510288921) (lf 16712130775)) (node (node (lf 10537345171) (lf 138553498501216) (lf 10537345171) (lf 10537345171)) (lf 864792845495894168) (lf 69825364418591) (lf 17114800353)) (node (lf 6375612447) (lf 1614019) (lf 127008828350631) (lf 3277179)) (node (lf 15302230178) (lf 1827023) (lf 7449960551) (lf 116558702215196))) (node (node (node (lf 1677860873) (lf 14227767363) (lf 1677860873) (lf 1677860873)) (lf 3288702993) (lf 8255152219) (lf 2056315)) (node (lf 47832447049751) (lf 16979959965) (lf 53332690018337) (lf 3195149)) (node (lf 53328528793629) (lf 1630279) (lf 7047258153) (lf 1105987)) (node (lf 127005875298467) (lf 5704933395) (lf 60480388137040) (lf 116559507521576))) (node (node (node (lf 1302673) (lf 14227767375) (lf 1302673) (lf 1302673)) (lf 12282388643) (lf 68725718605909) (lf 17114816699)) (node (lf 17593863946248) (lf 34638576148511) (lf 7181475939) (lf 3211553)) (node (lf 87046201075363972919820304) (lf 876621) (lf 7449960491) (lf 2031751)) (node (lf 15637749897) (lf 50583441154116) (lf 2023669) (lf 117659287601196))) (node (node (node (lf 5436219409) (lf 117661971955796) (lf 5436219409) (lf 5436219409)) (lf 7010591510958326464662) (lf 139103053766869) (lf 69826975227967)) (node (lf 10404368998033204142098) (lf 140200551833775) (lf 59380406698052) (lf 3293515)) (node (lf 6644097059) (lf 5167947789) (lf 7315693613) (lf 117657945423896)) (node (lf 59376849494058) (lf 9076798002144061571270) (lf 16712114405) (lf 125356540198966))))) (node (node (node (node (node (lf 286739) (lf 105565599039546) (lf 286739) (lf 286739)) (lf 1433647) (lf 9076798001593970114710) (lf 1135043461982748884)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 9076653868811560468630) (lf 121510330736797) (lf 572024230268092478)) (node (lf 18143888236557) (lf 4362584112) (lf 9003074085041039229124) (lf 3244383)) (node (lf 1466531) (lf 14027432133) (lf 68726792429613) (lf 138548666662936))) (node (node (node (lf 581639) (lf 13893107776) (lf 581639) (lf 581639)) (lf 26941189365801) (lf 123709622509721) (lf 16577781975)) (node (node (lf 14228324498) (lf 139653278580836) (lf 14228324498) (lf 14228324498)) (lf 549471593488007194) (lf 140202833862871) (lf 16980385985)) (node (lf 6375596055) (lf 5704884293) (lf 9076843046387410583718) (lf 11274616839)) (node (lf 30239724216359) (lf 6510223437) (lf 69826438324327) (lf 16644276252))) (node (node (node (lf 92368641532038) (lf 15033983072) (lf 92368641532038) (lf 92368641532038)) (lf 106114751783081) (lf 14967087323) (lf 8523833451)) (node (lf 118207768879251) (lf 1564735) (lf 436900847076180048) (lf 3260687)) (node (lf 35736342732825) (lf 8486466157489704943750) (lf 136904835915945) (lf 14227767303)) (node (lf 26940786663433) (lf 14698586323) (lf 1007735) (lf 16644374568))) (node (node (node (lf 1695919) (lf 15034081376) (lf 1695919) (lf 1695919)) (lf 34638307581975) (lf 53332555767837) (lf 68727664902236)) (node (lf 10805780631) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3244331)) (node (lf 106113677893785) (lf 1925325) (lf 16040943787) (lf 85772107743256)) (node (lf 58827831877675) (lf 1761367) (lf 2023651) (lf 138550008840236)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 4228243499) (lf 48934106603545) (lf 8523800631)) (node (node (lf 1237139) (lf 126458199326806) (lf 1237139) (lf 1237139)) (lf 101717107875993) (lf 53332690034775) (lf 17114718399)) (node (lf 50579682598938) (lf 1581247) (lf 65427854647335) (lf 3228003)) (node (lf 15235113123) (lf 1695823) (lf 130307900350637) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 125357211287616) (lf 1630343) (lf 1630343)) (lf 3288719401) (lf 136903762026649) (lf 16712130777)) (node (node (lf 17044108140563) (lf 16913465468) (lf 17044108140563) (lf 17044108140563)) (lf 16980123835) (lf 8265145767599913156766) (lf 138555109933248)) (node (lf 14966579355) (lf 5704818693) (lf 7047274597) (lf 12214255623)) (node (lf 56628540203047) (lf 6510223377) (lf 140203773452463) (lf 100066832859176))) (node (node (node (lf 42334217805837) (lf 15436636262) (lf 42334217805837) (lf 42334217805837)) (lf 483379) (lf 14967070875) (lf 8255135803)) (node (lf 100615985488019) (lf 69823350956091) (lf 436900846807679008) (lf 3227927)) (node (lf 53330676293661) (lf 5973352457) (lf 136355080077480) (lf 15033171975)) (node (lf 468400752277372936) (lf 14698569875) (lf 1007715) (lf 102266124582956))) (node (node (node (lf 2214731789) (lf 15436734566) (lf 2214731789) (lf 2214731789)) (lf 531458844581576742) (lf 68725718556749) (lf 8389492828)) (node (lf 119307280507017) (lf 106115691372719) (lf 15772475619) (lf 3227973)) (node (lf 123705863905425) (lf 1925315) (lf 8389501035) (lf 102264782405656)) (node (lf 129204227498147) (lf 65427317907479) (lf 2056403) (lf 12214362166)))) (node (node (node (node (lf 106663500726406) (lf 125356808634426) (lf 106663500726406) (lf 106663500726406)) (lf 7449600047) (lf 6510288981) (lf 13798732086115580952630)) (node (node (lf 14161207443) (lf 125359358771296) (lf 14161207443) (lf 14161207443)) (lf 136902151184553) (lf 69825498701855) (lf 17114833145)) (node (lf 2214846491) (lf 581699) (lf 4353927054535982366758) (lf 3252619)) (node (lf 15369347241) (lf 909391) (lf 139104127393965) (lf 13087506460))) (node (node (node (lf 1677795333) (lf 139650862661696) (lf 1677795333) (lf 1677795333)) (lf 3288703017) (lf 1794139) (lf 16712016057)) (node (lf 47830836387863) (lf 12953428125) (lf 1843297) (lf 3285391)) (node (lf 1318945) (lf 125908377247941) (lf 7047274537) (lf 12885426183)) (node (lf 100617059377319) (lf 1728595) (lf 7449944113) (lf 13087604776))) (node (node (node (lf 385041) (lf 16913031292) (lf 385041) (lf 385041)) (lf 3691405331) (lf 53332555817045) (lf 16980598971)) (node (lf 7895918115861830975622) (lf 69823350956079) (lf 8302034753247350751392) (lf 3277083)) (node (lf 53330676293649) (lf 468422745127436296) (lf 8255283307) (lf 15435874311)) (node (lf 15637749927) (lf 50583441154130) (lf 811059) (lf 11543371820))) (node (node (node (lf 5435957257) (lf 16913129596) (lf 5435957257) (lf 5435957257)) (lf 101717107957911) (lf 105180088500219139439820828) (lf 16980484317)) (node (lf 32437673631771) (lf 140200551866551) (lf 486445941139456068) (lf 3195211)) (node (lf 8265006124671490523280) (lf 7315529805) (lf 68726792478765) (lf 10201194520)) (node (lf 1417261) (lf 4353854988144777674774) (lf 1728691) (lf 116560447045686)))) (node (node (node (node (lf 1105927) (lf 139650460008506) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 123709622509781) (lf 16712130743)) (node (node (lf 14295441555) (lf 139653010145376) (lf 14295441555) (lf 14295441555)) (lf 1116998273120780440) (lf 105784551419033653416149022) (lf 17114800321)) (node (lf 2080595991) (lf 1630403) (lf 131407143297191) (lf 10200743943)) (node (lf 15302230184) (lf 1958095) (lf 8523735147) (lf 117658213859356))) (node (node (node (lf 2751602697) (lf 14228676692) (lf 2751602697) (lf 2751602697)) (lf 35737416572945) (lf 6241869851) (lf 8523849851)) (node (lf 84022336846697872777953286) (lf 105565599924380) (lf 53332689952801) (lf 3326221)) (node (lf 35736342749209) (lf 6912925767) (lf 7047258153) (lf 1597575)) (node (lf 127005875364007) (lf 6107619411) (lf 60480388137008) (lf 117659019165736))) (node (node (node (lf 1433745) (lf 14228774996) (lf 1433745) (lf 1433745)) (lf 12282388627) (lf 51133398294557) (lf 16846250171)) (node (lf 48380659310614) (lf 69823216705591) (lf 6778806307) (lf 3277089)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 4501501009324950700074) (lf 16912449543)) (node (lf 8560118009301034123400) (lf 119311307530437) (lf 2007267) (lf 123156845821996))) (node (node (node (lf 2951695242168969035784) (lf 123159530176596) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 9076653869361651925158) (lf 121510733455517) (lf 69826438225983)) (node (lf 10404369013426501148690) (lf 140200551833759) (lf 59380608049220) (lf 3342667)) (node (lf 6644129827) (lf 7315628109) (lf 8389501005) (lf 123155503644696)) (node (lf 59376849494028) (lf 8191327264458147414166) (lf 16712114389) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p2486796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30601180c08d630bdc358491b863e246a19cc31d0671011e0148046808b00a402243b387320eca06bc02b01ad035601580d4838700b40e145b1873e16c20e0c02d038112c61ce84b087a30c841e8433b863a0cea2d9c39f0b6513ce19184f2896b0e7425a44af873a12ba259c39d09650d1e18f834686870c7c1a14345863e0d1210ec21d142525461ce895094b3168452bc4db0a2529560cb881694a70ee405c83f28da31b44363c6c700b11ac6312865d0d29002e358800a94a316f42e2859f048623ba527c48d0d29293631f8666949703441404a4988e6247a523c0fd054d291620085f30a451b9624683fc8dab1c6c36a86e501fa001c0f54a438c56034c1404a41894e1a5251fc0cd07fd28f650b806904b600ac016827c942f203c50b4a3b88aa247a24ec49d093223ba36dc6db00b128e6263834907e128de2cd852a82b301640ac86db8d821c6436d44058356168428b43ff87fe17a42024711801a02a2375c22f04860ba617486eb00b11b1e38886c6946b205440f8493102528ce05682729463031c2004a2f92ae19aa497c28104fe03244974a2d836e09fa515c3b907ad28a62cd86828893112422383fc944f0bc41778068921f00b4017852885ff092c48742fd85fa0bfc03443b587320ed2512c5810cdd288e021808494430ee41fa4a1f8752171250ec4e90a41286e2e583d6943318fc3354a178e6a01a250ac0ad091a1002509c56703e9256e2ee85df12b528461df848f07e1283e31f86848ddf1c5c3774a0d88ca282e2bc866e941306ec291868f04fd281e05c80e0920b16044824a05815a0fd2501c33f06a1244e14489129403100c20283cb096127fe4568613100927f644a8615100927ee212840093f31ab42fd863a93ef19144fac46d0cd51bfe37f835e93e70ee44f149f1883203924f7c53d03a127b60d0828683b30a040ec828682570a0c140821f025527ae2f9852a93d30b1c14349e7877210344d849e58a6a0cbc4f285150a2206b42ce88c493cb138427188c493c711941eb49e1816a02c435a49b3865a26ca4efc0ad091a101a4edc54913b527760d988ec93b715e445349d9867e14524ebc14909a1275620e89be931710744c549d38af219a2361c6c300b1274612a82c9139f02e430a8270939b136c28849cb8b9227261f2832509f5271e0aa889e938b028c44449c3837609fa4e0c6a3113d26fe1d484d0937b0cf429349bb8b9213ea4dcc0d105051be637c835e936f051c18449b5848201040e849b389b613da4d8c32d07b126be23383d6935b033420149ab8976037a4d4c32d0a7613fa4d3c1a1039526961488280934710640aa80de934310a431d499f84660c324cec32d09f617541ec499b900a26661648308932f119c4c8c4171321265620c898a93270cb44854991865a0f724c7c23b061926060aa8980931b0b1c13f498b829226024c4c1970fd1261e3e5898584820c324c1c41b13030104072497f819a0a3c140497d857620da4bdc32d09f525e60d9827e8df71c0c35bc35f0d6e1bea4bbc1a705b609ba4bac0ad01bd19b633689738b9e13e24b8c54107520d5a4b7c0cd050525b62c0816a92d7008c012827292d313e44b3c5cf0cd125960d581ca820717e415483c7025a040a4b1c1ab0a720732175c05905d61bae36387110dd5258625283cb07f9257e064806892bb15942fc495b8376149a4acc66712af17441eb49558b42124c3434953875e17120bbc63f0cd105ce0b9805d02ed2546097844f09611a261dc83f28d0f1a242e38686929f192c151494d8b9a174c342494b8b9e13ea10cc2210432077a4a4c60f05be09c24a3c3b7080125162d085bc8def1bdc1af494384aa0b2415242fb8c4a0a0217cc2f905f601a2369c2df106d1ae6369835f0d721bfa4a0c4930d0924fe15a88ae822b0454154493d85ee0a0249dc1fb03fe15640f6493989b613ea49bc18303bd24d623284d092670bb4140493183660a0a497c1b700d124b630f863a9257028c3d34925805e249247ec8fd0f5924a62748506924f17f431d49258bf6246c31d49238cba0aa2490c63f0b0e19a248fc6450cd524761ed85d10cd5246e30d861d068d24660d9825d050505c60b8843101e5244e0db891305de245e2f58284922b06cc12e827c825704ac034491385de09f2488c247036e077a487c24700d12436236811292170ee41ec4909894e241e3118400920b065c3e849038d9a240638d86d491ff004405448fd85721f2247dc71b0dc920fe41f801691f30a6c14a883291ef17cc1f248f58e92217c034480b90161cd400b48f390fe222434e888491e3142c34148ef80b20d7c361871b0ded23b613f82830262035a475c2d5060d23a6217863a91cf0f1420148e588ce053c26548e38cae17e2470c4e90a8a148a46fc14706192376246868091b70f1c2fc48d9878a0ff246bc4730cd5235612688cc91a7184c28985d704e5234637a86cb80b21ae436548cd8c262332467c32507b123360d5826e9197055418443cf879e17e235ac00b00b21ac438d86c28d67002c35a86b2919302b413848c789b613e2462c00b06be1acc38b86f882d71914334415f82d6057c03448c3865a0f521b7c36f002d230630a80b908260fd245fc0bd092a0b4c1f985d904e122f61d3846b09a122ee22d848f099522e640d87e5116f0b2445ac23b060d) (ReplayFast.packedGroup 6 0x265415b87a880971aa444e881d0f0e221c20c864b049e21d442a875f1516012c0208541130625c40e78ad115ba1bd41a0404b95be192c1dc860d1566124c1eb85db0d020b8c17084630ab623ba01ac035011a012c40d4ae5857a1e9a4e3c48d0d731684305868080971e1444288710eb621444e388330d4e226c20c82b905761f943d382370292119c45e80df021e0f5c56f80f701f20ee402580c30ae21ae2571c56d15c3137427c4adf8776115c1eb4add82821b2c10985a50b8612fc3434adb8b3e15b42df4ad985c61a124e3c241061a055444d83070d320b3c458408d811a271c3bd4a9f91be1e724e3c6a50d4620a443f823584822b32046c035138e2a7a025c23503fe07f4027804b011902be11b8a86811b093c0f181e103ce1be437f86b30d960ef407c80af011929fe4138a7e95af20bc541c41b15052b5630c861f10092b4e011802101c1296e16788ca938f1a944e387ed14b6201a55bcab70805296e3528ad3046e296c3e84ad3950229843528ad315aa14b42a1883115530ea45544ad38d4a2b4c56ac82f008227ba569ca6108322b4c02089f094b71a9415e8a5b0f252b4e540864b14c21a942fd861f15a22a844184ad18a6e168430585c3097e1a024e3c6970d4609044e38acf902a2b360aa830c95970b5c16c86c4938f0c1c18682cf138d2b260a38ac7859e0c22562c32d06a92b0e32582cf12812b0605680e0957f09fc1418131157b023c06b4abb82aa051c3d04ab98752170a55bc0d309620ff255ac21f03852ace32589409563192c5384aaf8a42149c11085b2955b1484110818303812a7e54f876e955708dc2be8a1e955316842e14aa789b625ea552c45708c61bfa551c2cf060d2a862a083a915312a7e35286970ee21e2454ec2cf14e92a6e2cf86c8953313a42e285c30ad6166c2838521152f0c9453dc33d06a12506306894094e3182c2d08682806b29c401a88870f0e29ec40e4a958c2606ac2998a94935702e41dc841913552a5626d8514952706840e64a858082258c20c8a8b008215044c181cd12e205040d388d093571e5c4d583d6950714fc4ce4a7b915e20d434f86a9113a22cc20c82df0c96183c12a89cf119a09bc4558925034201042a083a915062a14452403594e200d440386a5103500d65388a7b106600d416f869b116100d63c28871110a2144419869b0d4e22c444d8a8f006a2a4615d87a6951f0ae43f24a8d8922125c4774a8b8076054c07240358832183c0a480df006a0392543c041151527ae4f5840694f729c453d8a8705be2a0211ac235009207fa545c54103a12a1e3528a6115022a1c4144a89877a0f5a543c2550c96183c20c80410a820ea407080b91056187446687d510620684541882f150b150c2748a290a452a0e196835895031a9434b883694ff0054009871a94fb183c0d3826e94f71a943b84a798a8216fa538ca71115e1e1440d82c9136e29b43d382bd0fc929c65388a77103929c653b8a710edd29de1648a7584820c1a539c57d135129c63518697102a207c0aa82d504820c2a537c3a711dd240e07e8903018129b6119830694d70054009880a94d30054009871494cf010420e897093c3069c4f04a658e12127a531c01500261cea530c6a514bf1a8c416485b83c21ad201ac03b006a0954137885b13c306944f04a5d8082038252dc6a50d46262c4164a13846e1712468c39311a20d024f2c23b0b89249630d861d111d248e2be85c480ff01241d5807e9237183c137485b84aa069c0f0826f0b8e0a8a42bc6210b5a1482429c46d029e043a427c2310ade23ba425c6cb0e19211e330845290870ffc2008627068913ae30284eb0bf120fe12d82f7124520ee131826106d9094612882530d65208e2bc87c28fe3093413847d5849a09ba292c5250bce14a23dbc61313c91e5e30a8a128eeb0e6c49240178ea2005a3a4c7610f2d1d1639087748e771d7439d471d8e621c7238dc7390e351c963a4883e8e331d3438c47178eb21c5a38ac7250e291c3e3aa870e8e171d9438547018e521c0237ec72d0df90dce3a283728ddb007c376431f805e0c7a39fc39b12350d1e1cd834686870e6c1a1434587360d1237bc7450ded0d061c9831706810dce39f8372802b00541b9401380260dca00bc847002d1e5e42b80168eeb1dd400b473b90a6005a38ec7f1002d1c6e41180168e33210c00b4717909e005a38ac797002d1c3e42580168e17216c00b47018f6e005a37ec7d5002d1bde41d80168ddb1cec00b436d86da005a18fc31f002d0c86190801686c70d8c00b431d863a005a191c323002d1b8637686e08db31bb436c46bf8dda1afa1afc70b06bd016638580588c2f1c5c30b44e78e2e139a1e1c71707851b8e38b86e28d9f1c5c36746f38e2e1bca364c71b0ded002e38d800a8d7b1c6c35e46c18e321b02328c71d0ca1185e38a861689cf1c3c27343c38e020f0a1afc6fd06bd016636480588d831b0402c46c58d8a01624f2c32713c928e62088a388dd70904375492f851e24ba4f0c02313c126d62a089b4917f185445f4a538a66231a509c40f14a5249618f892493f718744fd494984aa2522488c289122105c614c8170817f008c05f41b1804a06c21e1c3190785139e18d84e68b570e5c2d544a3872a128a24fc395093d12861ca84a0866b0c5419a4341804e0d02061c0230185)) (q (ReplayFast.packedGroup 6 0x14242d0860b068a2fac2468a3507fa17dc13f8b9903421ec42a48a57102d2fae30585a107520b5c16c852d0e66202440686810c8e192457488ef17d6205c2a487b117e309045dd4ae982ae133a554c6970d461a944038bcf13f214b440f88150e6620244068ae90f62151c2a48819102e2aa4122823117d62fb25f7c3c507c92fb62d08a710d0e191c5464beb875215ec4a24ae98d4a29d440348c98c9223ba33dc6970d461a944038bcf13f214b45eb88c90a12150c2a387b10482205440b881f17d6167c12083a905aa183c3998809101a19ec3428941092e12441d4860f0b8a15ec57486f9007e1bcc1a089708cf7167c2d282410e662024406867b0c92133c2e2814302ae15ec4774beb95722052464c697103e2064352880705aa1a8c39a8345119225525f3c0ad07fd23262d082d50c1e29c434385d3091a23241ff4955903e20544aa881297bb17542884bd78d461a944038697179e207c40a840913f22f5c5ee8be7103216845ed841710221a5c40f8b8917d312343434be78d2e1a8c352840913f2201c40a85470f62107420b82410ede20440518b9f0f212f961418be384be2f8612e831e97bb207c40a82c705aa1fac5ec8735068a2f725efc6490d012f76204841d082e1dbc5bd881097b71cd41a24bd98812107420b876f102203345bd851b05092f5e40a8bd58822204a5e9c25f17a309744054a6f875e29ba5e7c81f0c3e186c30e87eb1032204c16a895510292f3629a8510979702e420989cf0bb20fca5e4c413177d2f1e10782ea978b0cf41fb46d989d2149c0c186d89787136c298897a97830ee41f84a03865a280a5dfc0b901bd0d361a685c2977b166c5ddc3a90a82170a5dcc0a30f212ede15e8790976b136c2d08bb3867e14424ecc4db13b12ec64088baf885e1dba5d6c46714552eae16387f0975302e43f84ba791d61faa5d2c2bd0f9d2e8e12088ea9743093416a88cc973f053c1864b9d835609ca5cdc14901bd175e19f85d6973314dc1208ab90b421a5c40f4b97832a0dba5cac80f0b1a16445354b9389d2149a5c8c0ad091a210a5c7c2d3171b050c1844b8b82aa27c25c4c61d084223625c2c21b17092e1e072801b07b12646307899091b717fc46d4b85831607d209cc0e100e604e401b86b49323093416a82708c5b2e143e48549114a151c45584db132214b431686370d521a7441a88b30c1616840a3841b0612144c06f82c705aa0684056828510052e164c886a916ba20d2499c25b12652e0e284854c8d7b043c089812100a61af43614b81834226325bfc0df142a132a4c8c0d9113a1e1c4c889950f91264644e84670a9226444524b7d86760f924afc28b144e09fc14081bf12bd2b862ba8ae089370fd41fb83c10d66126a5bdc62b019a239a5bcc25d04be0c7224dc6f909361b12059c0b701661ad22ebc53916f2175c4664b798c2606ac28a4b77894e23625abc63f16ad2dd60d58b67849a2d9a59bc579166d2dce31f89d296e318345b7c4930d012db620b83dd15be0c9c47749638082258a36cc61b0a4e148411081c081fb0a9404482a3054a156407e86d90dfd2dae22e866a96d316043344b678c262d9605c827296c71f7c15b87a096c31aa444c4b5f881e242a5aec24111bd2d6e2078a2a96b30b7c5594b5788ca199a5aac41913c52d4e12a82df11990b7616e82db0d892d462f08506969f11cc50c4b4d88ca19aa596c86516592cde1208b370b7d2cf65958b3c969712345074b498232049c2654117859a045c1844b47842a08340e54117822e0a925a2c11901c12d0e26e84f692ef09544bb4b418df2137c3594b3f8e461e544774a478bb20ef45234ae98d922c4457488ee967b2cec477813f05b20c2259dc22d05ae0c1a59cc62909e206f42914b37965619a4337830d060e1904321846f027e085c4774b358aa623ba599c25511992cc616f8682965f1d8c42c88ee965b1d3c42288ee965708fc58f46fb828202d407144778df611da17dc2f305f5047e08f82a4965311bc2bf8666964f25ac3974b2587220e5c2de4ad395a62bfc4774b2390d221243a988ee9643232c3e04b1f82a20c3258ec03d01c92c6e0a886c4871b1744326864f0e061bfa02ac05507192b9e5718ae70af61b2258cc877002a004c3a44b1785721f6a0a2c03b028a039258ac0ad05012c4e11b82410fa12c4617382e50d8527b616389ec961f05342684a9b8b8a2a6c1d786c295ef053c184447995ee0f5c3818478961b0b3c5364b0b804600840714b0987220e5c2e14b0786420c8c2fc4b058426072a581c391072a133a580c3a708c6131a381c3d706f20f6223cc6b70e0611e2222c3bb01f6117c57b844495ff0c6418a83d895fb04fc166830895f708b4165830695b3192c57a8ad901bd2be609f812701bd2bde1dd843907ad2b66325812715b12bd608d811d0d092bce36d815c95e30e5c1ca868095df0c6418d85da95db192c24b8ad8953717142df83a715352bae32582e115d316943414ae795c613fc19986c88ab700d43d887c90ab61f1a568c7bb15a12b762cd8522946f068451b455b8ed21a942ad87b295a3005400987008deb0b3c558455b8d461a5c3e08a5b0f95012e1638682806b00d402588ae811b2a0c452404b8f0e012c459869f0d3a20d411a889c809720740258a9d1069012e3c388870d52227402582370fce) (ReplayFast.packedGroup 6 0x309440a8155185624d62108811075224d2615c1550c3e30a631d8291184d309604c881d180b15e46024c0197b21dbc5ea861f0c6a300440f869d102a05546078c25184f26143d84c25903214b404c881d0e6a15241a288171826204446c8c15891a2e52609c5791365300604c881d0c7e30041638a750f62151c5388818980318d431b86790132207431f83030d5a3004068861f18262f4413f4c1397b21dbc31a86370cf2026440e863f06061ab460080d1015a2f5440581b314ba1ec2600c3030c3e304a5ecc61f013220741498bd90d521a74218881f0c7618fc60a829317b21aa4403861f086218ec2968099103a1a7440f863f17aa1ccc404880d0c1a300440c85a1176a205c2a487b102ee15bc610857f184612743404c23807e0eb460c4c2185ae29c2600cbd90d3a207c149861f086218ec04c881d0a86300260fc3a9098d2f6604c881d102a2f6421788110852204c5ea89f2983b14d460dc5a30b85306629a833f06ad305e40a846517e7286440f4bd98526205430f863b17b22fcc60780990e6a1ab41a28c11819a26b41ff85f70d220a02607c52d0132303c40e4bf3819a0a4c30f880f0d3e2e945f9851b17a60a0a5ecc61f052618ec2968815013220745ec8819181f150c2a388170f620ea42bc8c0f013219a440e4c0f813220742bc863f103e1a7c4038c03848217125ecc813102a026440e8bd90c7e1904321881f0d3e201c30f82930c7614b45ea8099103a1ccc404880d07520cfc601881108ca0d441ab832d064e205c2a487b1048200fc2e185a311de050c24a84cc9807026440e8c03177219ba601c099181e20725ecc815013220745a688110cd62ee62368bb8843f1004141821f026a0c025eac099103a2f5440a869d103e2f642fe8c0196e6205a4e6c52f0c1616844e64a598a5e29625ecc099103a2f5440a869d103e18fc5ec830318061dbc60084090c3e18ec6088811081a305640980cd1827304c20183ff0bee12a41408283043e0c02609c099103a1cd41a2854313a6205a608cbd5102a026440e869d103e300c3b78c0d181f15e42c088170f9e027c5db4c0d813205dc40e4bb58c1a2ed25eac09917b20c0c601876f1802102430f84b70d5a105c4088bd5019a0f14483869117a60a02605c28118131a444834bd997b2201a603c579102d2f6635488150d3e300c3b78c010812187c20b84111022204c2ff83c5019a2f6431d840117e60bc4258854316fb0d942238b7c9807187c60084090132207439a8c030af2160440b87cf124e150c1a2841b082a204440988e701a22eda601c099103a300c602c69d02ee207a601c41d10293006146880705261dbc14889b50f612ffe22a866a97b3102440a861f101e1cd414980cd05022e942f1863b17b20d125fec15501c52fee2ff881117f311943374bf788da13425f9c429051a187c40787350d521a7c1a28ba4976f06544054ba784ba18a40de8286813302645fb876f05361ec435288070d2e207c5d38bf30fd61a8c40a8bb70482207c16a830a97ef2fcc3f58697103e1a9440382d50d46232c40a4bcf88062f3c1fe4bf38d461a944038099102a0a4414987b1046a1dba5ebc3c508062e245e7c1331763023c06a4baf94e2173c2884a9b86161a1c4a0814302ae16942cf864911de2a6c537837f098d2e9e3e7823b05262e9a5d2c3ff080628042fb813514851b0619f85168d7713a42fd83670b1a19ee19c850680a31b0435d8050874f0d9419d40998d2e207c35288070d4620545eb8bb1074e026424b814317290e9e33d8bd70d461a944038697102a0e9c5d78a35085210843b7881102aa2e925d7c6a3102a0e9c33d8bd70d4a201c58084cf102205545d74bb18cf62f5c35186a5100e1a5c40f881509220ea426784c702aa115c5d84ae9848a0c3204cc0990cf618d45eb86a30d4a201c34b8bcf103e20541d4853b0a6a150440b87b115d2167c5f981970f9e08ec2e04bf38ae22fe2574c819102e13a440a83a9103e1ccc404880d0d922ba451a84290ede05545f98bfb17ee2a325fdc155048a0c2a5f9c2c705aa1fac0dd828517330fe42934ae98e6620345fa8ae90d85026633d8bd70d461a944038697103e20543998809101a02645ca814302aa055c3b78429085e204c40883a916022fd43618b9917e61b225fac2d70b4a1a1a5f9c457098d2e66323859f16e12e561d484ce9193191c4644aa98482072a04cc67b0c6a2f5c35186a5100e1a5c5e785fb091a28d421484210ede20445fa8325065a205c554881909d2141c5ca86770ce20f2c22985f90132061c4054aa9865a205c40688090e661a8c40a8697103e1a94403815515522fcc1d48b990f62170c11d8bf9832e1f3a5fac80d10121ccc35188150d2e207c5eb867b146a108440886a5100e10a43b7815515522fcc1d48491092e2fd45cc87b10b8608ec11887cf0d86065c573881697eb2034404873317e60ea424b849317e9295652a87ce97ef0b5c118830a97eb0d442e1823111a12fce1d485a50b3e2a345d2c46309a12aa61d48155048a170c33f830a8cf71a5c40f86a3102a1a944038bd7179e27e42968aa90cf620642a188170a8e1ec45f982410752133c2e2814f0afa2e943c84bb7829e2eda5f9c2410cfe2eea5f5c157061919ee34b881f0d4a201c55482c70cf61fac3518bcf13f214b45eb88150e6a))) (q (q (ReplayFast.packedGroup 6 0x3194372881318d30b545d446e58bfe10ac61a87b10c3a0f1431d85470dc9319600d87eb0c1e204440a8c350f62085404c881d052e201c16a8ba910260f143f880ad169627ea5d4c60f1751317e39a801b042a036461a87b118ca31a44038c670d3e089425b82151026104c62f87350686006c3f580b90c2a30d43d880d9146a31b440c854707e6176413981a103be149c61484ef0b66017c0224c6d8826317262fc01b0fd6085440980b90c2a186430d8a3518bd319e2ff861d0842319a634cc6518da204c2108c6898db085420e815500361fac05c80e298cb27c46324c6b85aa283a632cc350f62026440e8297100e1ccc404880d048a213e1188c651892213a632c6690cde30b4321846911dd318e122884f8afe213a4f8cc350f62006c3f58c65102a27c414b8b8f100d27c66358c63102610844f84c6b98c6204c63489f193e22042634c61d186a1ec410a80d900361cd42ff8c678c76151c1a28c4293e308546328815028227c2632c21518ca04fc354880698cb006c3f58215016a037410a4c6380361fac126801b0fd608544e782d305ce201c630c69f103d317e40c8c5d867e0fda62dc705094130d610a8c35082a010400d8a070fd5312e22c84690d911ad60a980e2834b069c0d286b481ab04cc06a4c359896201c61a82150082204c00d80d9083a316c6218971867a25c262dc215083a026440e8c5997b6204262bc32f07b1314e2ec83f498870f14210861d179d30de19f8a20986711744774c178482287a603c041039d2ee6307852703421f525dbc5ff11d108563b78bb70f620a6c04c881d042a186434e8815177220442ff842f0c762cd4621866e9773026440e82150d3a205430c829b141a205c628842910260ee420b8c32966b026459a881c842b207c10a8bb9100d2cd62a48c06842b006c3f58099103a1ccc404880d05aa0c1c18480790c7e19ac0bb837f0c1e18fc3ea8a0f0d062bd410a843916692ee614d8c170132207461b88110bfe314c31d86a90c3a20545dc8813146a31561d48411098d314e40f8099103a152440b85790d5220546218a4c986f026440e8c3708ca30d2628c549124d305e04c881d086210bc60b4c4f8cd619a41bf84590df1312e1208c4a989b0c24307863f0cd612ec5074c4b80361fac04c881d0e6620244068307061a0b4416a82d3103e1a7440a83a902ae15042e286cb0afe15bc37f8c4988b2311e321866a982f305c4084c418a7e0cb44a58b4c976f1dbc04c881d188220546218c47176e201a623cc41102a006c3f58099103a310c3998809101a0904337856f0afe19ac3218c45860e0c345c782d102ae23ba621c46517722042620c01b0fd61aa434e88071746207a61fc57913511b6630d85430db130f630d8543124d2fae11f8bea9877173c28a4c39865a0d4261bc81f0132286440e4c358d522052619c09913c6207260dc495091e23ba59ec3351679303e0a380e4980b18fc5b44bfb815a28825edc465145d24e62988938966f14f459b4bd98af20cb427f46e59032182c04c881d0c7e16843408bdb0dc925562328a188037026440e801b0bfa205c2bc8bfb12a9231e29788c692ab026440e801b0bfa205c60288148a5314f40e544998ad605da00dc01b102a1a7440f8099103a12643d881770132295440e449980362054354880717b226d43b74335893218344aa401b866a14a400d4bd587be2de42fc4bd385ae202e16c88ee8ddf14dc60d452981322074234857f013219bc40e43358132207422c880b091e2f5460f401b8a522f4c3d881bb1032202c607833f0c2206845ea8099103a20244068c2d0df21bbc29a83a906a2306428a801b09b60cd2616c56f185930c6118884f11de30b63208668981f202c5ea809913e620725e9cbd90ede2f4c40f869f046a201a5e9c80b0926183404c881d17b21dbc5e981530282303c0bb4c278b4a167c4774c0f8132207431f8733101220342b788ef0b4a1a025e9c80b09262f545ca452997b21dbc294828d100e05545e98c268a5314a44058c0f10322f643b78bd30f622f540208bd1867e25c2294c80b07ce2f6430f8735068614a412f8bd092ab1684340452997b21dbc25b880b07ce187c13f82c71196201c34f82ef12aa2064293852909de16ca5e8c73517a223b25e9c291096e202c1f38bd3100e1a7c40f8a3518592f4e30f829117b21dbc0aa8bd304fe30be1638308985b183404c881d0c7e187c5078b71058e166c2d0827f103217d42a3852294ab16042bc8a5498570ea429a89449853151c2944c258d1e088c1804bf38342145a49ac0ad01c5202e4058bf31021202e04c881d102624d4403869f103e1aa440a828d0c3e108431d852d0752202c2a48547102e20642bc89449017204c49a88070d52205434f881f0c3e0a34210863b0132207431f87351016150c40c83450b42182c600c8dd11b1202e40983c5103a207c31f8735102e15342bc866708aa11b41f2879101420cec5bc880b06ca0d9c27886630bf12fce04c881d102624d440386a9102a11945dbc69f17e524d65ec876f0c3e026440e8733101220346008c25102e24d440a869d084a207c31d82910f622d743c88bb7102218fc0bb866b165215bc22e8b3c976f02840bb8581176e1f3a49acc0117b21dbc5ea861f02aa30a40aa8099126a2072612cc01013220745ec876f17aa) (ReplayFast.packedGroup 6 0x1c40368537039d03fe236861915aa186c456861d112a06ac12688790ec62164304814f171e27243ea82d104e602ec07f823f061903fe36386cb0dae19bc335895f0aae03fc37f8383022127261648b32835f17443344139827227240d74b678486072a4e4c6190c3622b430e8895067e2b5430486a3116614d44e486690b9e14540d581930f9527262c081950fd106be09c842b0c32186c45688a70a62187444a833f09b61824288859b035d07be23d8481002906be43d85e50bd217742f389c909f21cd423d84810ad622cc00a85690b0e07bc3f441ad866213ea09cc6190f56187444a861b115a21e43b1885915aa1c2c043809f0f1202e45b38989082a06bc0d6813896cb1e241268b649313105406f43b58b0226221c3c3e509ae0e1c1da4cef910a0f144484b7b8812107420884170f0a22445bd888499db14d419f8bdc99d701ec03c85c097bb2f741fa4ce98502034439d4ce781421e9a672c1bb0c523332671c1bb032626e439d4ce1999e1f9266fc1b30e7533463158cd099ab22a431481bb04fe25e466a4cdd85da096c13f4cdb8506336612e8cd499af18ac4dc828304ba1cea66ac25f0e75334e54788ae99a326e4667c1910e7533362a28b92981b15146064c6f8a022de446d455b8cca0abc2ad4a978c7e11a422c8c270d010e9e2ff8421078a0e9c54b83e4874f17fc30f8421078a2adc1d383e4862300ac39c831118dd332e0cb87da999322ac15d87a4998f0ae43ee4bd58a4e14942fa809711db327c476491189d2148455783670ac219ea1a1c4e9086a0d0c2908aaf0aca15845ea8506808b017c02289109487289c521806885eb096c0db82f504fd331612d80989987023c1914311862209f25bec61f0bb20f1421085490a8e0d145c48b7d156d33062bc84f8997f15e43fe8581197b065c3e64cbb8a6a16845674cb989e206d429145d98c3a17624eec01113b932de1e680d1080d17662ff85d8986b06ec30f8c350a46177c31d43ab8756055c2684cb58756133a659c0a10e89276629889d899630a146274caf86520cc44624cad892625042e883f082630a0c098827e995718fc340455f8b3a079c2af4ca9857a1f42653c3d10bf132962be88c6994710741d48bf6994311b40a784d0993f00ac016828297ef05245fb4c9d812a20fa61dc6111875277612e89dc9937097c64d497984ba25e264dc08f050132662b5850681af097412f8724812b025406b4c258376148c13f82830262309264bc1970fbd32562d085790a5e16fa649c2b50ecd324615a8098991f053c3b34c8d8c7e29c2645c59b0a493226415823b0fb9321e642823b150220d2642c7e70d2e1fa2641c82904761f6a640c5810af21f7c63fc197112d31f612e825f0e3531ee12e825f0e9131e6156809898ef10644f94c7590521a944434c7385be2ac2638ca61113931be014802d03bd31b612785da98cb0ac43b54c618af2231a588c60f16221b0c24b8684949b15e45264c598c162962067c25f144e01a4067828086330c6418a83da825b189431588b10926224206bc12d01ad2f8612e81bd0505011e02380f292bb146c1a2490f969a1ef210cc41b145d066e008819a803708642f185470376256c13f802f050617ec487801b05da0b140c8831f01a20d0a487c2a1037608642f1827f0a8e177c291828302620c3c61242198376151c10c895d121e09fc2fa825d17c1243e2a3890f0376088c5348527168300bc1a14a698376311a487c1bb0a8e30a4487834292bb08640dd800d12ba0d0c614495d8376025a347c63f13e9025e12f827f04461a3c1418097188e25742d94219837608644dcc25f137108662a3863b186a29a410c81bb188e2d042934c478bea13bc13f868f0b6530d60dd85471852148c1fc85f505053036274819317c30c7c2934a698a8e18ec0dd8a6916830fe45f0828294d300a40dd85470a4e17b42fa84f1160d1e6e3cd8a688acf096c30d84e90a8617f42938aaf0a4206f432f85670bf20aa404d8320922f186c2a3895b0c7509f648b827c966b17443404acf867e183424985110b9e1a022b9c8730b1a164453142958cae198458c42858c8215cc334424b89ba2d02123c2950496091c513806901920a1252ac0cd0c56108c473495f88c2311a40dc45b0922131a406c62912bd202604c881a8e6b180c24189c880fb082c26884cb00fa04a4362473389d2180428346e580ee01cc267421581b60c2204ccc350f62026440e8a5504291766210863a842b026440e8177103e085434f8806842b1b9440688090e66026440e801b0fd61cd42ec8075109e232c10a4a358612213e169884e93e319042bb86688e6b085456686e58d3a20522ecc01b0fd61b942ec88070e6a23ac34e881e8e6b085437285d9159e201a2eccc61186a1ec414b821501b2006c04c881d0e6a1aa440a89f118b230d43d88c0d166a1aa440a89f10132207431f8679042a006c3f58813146a02e430783f307ee2dc42ec833d0b3609cc0d0850d0a4a206262ccc6718b127c661a87b1052e085406c801b0e6a1064209881118ce204a372c6e513e2006c3f58099103a1ccc404880d18ca2054354869d100e207c636863f0c1e0b542da868298db0914337846f08ba30c2632c6e5042a026440e8c5f88ca106451746e59022317c40a869d103e2054354880700361fac10a8811102a)) (q (ReplayFast.packedGroup 6 0x209c53a82cf06d70ad440441698cca19e41b08399073a0dac35681691aae343a1b5c3610d52219c4aa80a310bd0da61cd839d085228fa1b0cd4f10ee3564413869f10f60d841b4836b0f361aa434788669ab309041b0836906d61e6c6a7887707320e7446f8779061a04dc0a788670d3a343c43d8d5788aa28626aac53d1aa715e44b44d4f86c20da41b58d4f0f35354615987d89a9f1a8c43386a5104e35360a789849a97124c4724d4990de34ac4354d47855e20226a2c2b3101134ae2a18d2a9a8705240724d418772124c69fc33f07e134f605683f696cb0e741b0839f16c934ee06282829a730b2457b4d37832a1bda69ac1570d9534ce0d5826c9a6305ac40741c18736019c1cf861b0a422cfc27881c09a5f0da41b5839d06c20e7c322863f09c61ac443d4d2d847223ba695c39b073e186c50e41d98c3e00c4628840901c602b40ec491b849a0b5448d4b65858e0b245b286949a531b2411482390d85349e11981fc84af095c058827293d7189c4f54c3184aa30c2692c17710f5345e15a8d169a47348c65287de9a473294690ccbb0fb9347e34b887a9a2f064c4528d1711560ac465287e69a2f06441568d1705220a6c15a87e7106a200c3c3823b159a227434e88eb1165345e30d84f1036a151c2938d1d056a345a68ec5d91681345e68b88869a3704c417a80689a3310945a04d1783221f9c0c98a731149345609280de84eb22a42d088b084db09d42e6826c9a2718a40de8ba701d609fa688c61f051a3372687c43109ad34364c88d0b942a1a12684c61f052625ba683c8a30af222ba682c7c30f9231843e24d0384821f02680c63f128133fe2a0853b0f8533f612689ce99f72d042954cf9905a20dc65d8830986b1f043df8c350f8933de3fe88a1174220ba67accf50a7a14dc4504cf58f8614bc3e24cf388522d02678c7e50d3a1fa266bc5c70cd132de3b1869d0e9d32be41b869d105932b6402869d0ff5319e3bf869d0f1130d665d87ca98630b7c48d4c29848608bc4ee4c2788ca247a518c3cd1461306e45382d50ff9304e12d862b078a239c5c489770056254433088db0552063c6614bdd8b0a2f5e234866e979711644774bb585160a0236dc6db02b525364a688cc973b09343098b9c97570ac44044add83422b725b6c46716a30ee420583d6908f04044234aff8be62d4201dc03b0d6911e657f84789223186c4884a478776291a4aec54712b9006e314801a96cb197432c865b09c52cfe1cd839f0a492a6e2498a9a964b09146184a51964a294218cc31916d911e61ca8478922317f4488407d960601f2599c53518252cbe30e8bd6948f17445234aab8a822aaa56ac28919ad2ade18a8cae9553183465640978c52025a546c29718cd29be1cb8c2694d70e445374a63872a306a0d2c0250349282630a8bca93e71894504464f882e2c02059c023016512761ca849c888b193c22249dd872a2a324e4c61117b9033e00680ce9373102c4f943358c920cd24d9c879165d26b63cc8b3e92ef18ac55b407f829a01fa095cc9f025525761488c349273003c4ee46ef845e1bba48bc52f1769242e3218b6a91a314c44d948578522245a00dc29100351ede31589ac8e7f186c61446eb804e2342096c61f02591b5e31589b88aaf18ac65b451589de215a271c80f14d5126e4398a62887b00b44ae42958cbe0a521a3c02f0e7d0d16017834685bb00bc1a242db860e0c3416581570d8906b60c581c2817b14dc55440bb88e60f5a036c61900da1f2c30e88950c3622b456a86090356093419f8273017602f443c876310b214dc0d588cd0a2a072c0e686eb09c6090c01c86b305b904e63548aa9106d021e04780f280db1864036888915aa187444a861b115a18240d688a703261c2c043813911661a8c44f840d067e21e43b1885914221edc08841398c3206b4453806d0272064c38580870c3a2254444861b115a0cfc43c876310b22b542ee85e705b60c94283856b0f6e19bc21e866885b701b430c861d112a2224206890a835b18640368889065a186c49c88ac8273186403688890c3622b42a481159786229a036c6190c3622b456a81150f9606ac30e88950c122d94051806c822b04e456a86190c3a225403680a30f1202e430480a10e1606145d581148273186440f861900da04e4050870a82732b5412a861900da028c3c4861d112a05e40c887e9139e186409c88a715aa186c456861d112a01b430482db0a620cfc26d88790ec6216405187890172105407088c7035a00f42ba8589093504562f285eb02290ed616487f0827301b430c80a103261c2a036c6190f5604e4036889f0aae20dc1da86a511650ed630c861b115a11b4630866f076a229a2abc61915aa187444a87ab0272227c1138789013e1c2c036814f061a08ec0c887e8844f02e42098b9a82230ea429a835080db186403688b315aa186c45687cb03561eac09c889f0c121f54540814f05920264159899f0fd103fe11b81ca80db186456a861b115a187444a87cb035609343d58139113e21e43b1860908da03fc03687d504e602f42ab81110356089c29c81ca8aaf2b5430c87cb0c3622b40d5860900da1eac09c889f01fe20dc236861d112a1fa4155855712ee207a2abc24d10f21d8c3ea8273017a044648f82e880db18643d58139113e1f2c2368ad50c3622b40d5814d0226) (q (ReplayFast.packedGroup 6 0x239c13d85268ab70154302860d0c1619e406c86090ab61aa4146892d111e0f1421085d905ba239c5c48977005611342238c6f07c924b630284e90a8630f42ec8d1d0686219e01685268ab7182c307860d00aa1ffc3fc854306261762046c6a511550156305805513d202344418b61132a24b4664408d93d20154046855b0d5221fa2adc9e9011a156c440847f110e12a458b455b8cf2015420e854312fd023604680550a86156c20c867912fd156e02a89e90d52015404686790a86244419e84e90bfa26d4020841b0a8231c44338354811b02342ad4ad78b9214f4660455b950627a402a86a9112d02364f485cb16aa071406c855b011927a602a89b50c1619e4418882915ae20a439b88250b8e150c4f48a61122220d4020841b0a820cf446b898301c20d5c08c83ad15e608bc54349e98a8620a420c897f922225c60208970925b11943fa487b88ca286a431cb990505015602a888489531724254405580aa22bc378c9b510661b760578a8e895315f429e84f882bb286c2338a9080ab218c033860b115213a44968a1908ba11540bb837f0ad6171c46b87a70b962d5444d860f1002183444889b510661d6c42888710c12010420d898301c20f6408c80ad064a1bc42838aff0bc6100c200887b005e12a42528af302ba081c36e80690d9215442bb849b0fca0ec402a492d936a20cc2e58b550b8e235c3d38a1908ba05dc1bf856b0c1e2004306860b11522144438860908120f64192832d0082260c45180e1023213a405686f10a0e178c43d815d0dba1b242bb88e9856e1f9243dc06700d601e40e481a1050e149c0178a268de32144438852d185a1bfc36486e10de205741a0807b06ad21de23f88a290e72a74404486f88fe225a435c5cb08360f64433c177064a3262431ca831145217e120852910732e0453a482784b627a2407c8af113a109444947f58b96106c1eb439f86e211f41cf47d9856226b2243c8030fee12243c7447f8b8e274a1cfc8870f52121c23f8b18873b096c141438f8056330a033c873071e21dc03386a310cd0e6e2a3861b053623a2033cd1f073a21bc59f806707360e7c39f81a116c90e761ce8cbb12fd1de6148892c873b25fc68f8827071e21dc2fd806707360e744318b890c3a217c3bc829b0852314431d886b0a8e21bc37a880f10f623423bcc97f1a3e209c3fa85a10a6a0e3c43b86a310ce1de43ec823b15711de61c788770ef21a8c4bf886702aa0e3c43b8ac710711fd61cd839d10c6347c413861d12fe019c1cf886f167e1cfc2a387f50342148416a85f3080e02b41364d1f871e1a9443b4b658fea25fc48d8826961f14d419f8415017227224bfc38f1a3e21da43dc57d1aa120e6159880e82230cfc08847bb8c56096c4bf474182ae2ba21d7c3af161d0e3e439838f104e1d044378d2b10d615e434f8d248e830e3c413869f10f605dc0338c611071019e03387ba871f0e3c40786450e82274c43547418e8221bc03387bb07360e7c2a284e90a4218845b2474198c21d041c78d308e831d044354d2f887e318a3a0c0670f7616043a04c0388b2318a1c7c38f16c92cfe03387bb0376151c59f4b6590f618fc03387bb0cd215e441cc58110d61d060cb87d88def10a41ff438f87360e741cf86b10fea1bdc5b28309071e182430a887310c61a741e68867080e05540638778871f0e7c1ce86b10fea2d941848c0310721d041c787f1023234bc439869d10ce34de2348459164934be3fa8c0304761f6403387bb0cde15e40cb886a96cb1fd433c8b648def0e7c1ce86b10fea300c11d87d900ce1eec0c886f69a1f15fc5eb4c038cf20c1c5b2cb6500da21ca59bc57f0cdd019e033887286d315fc1b0c4750cdd07062da81d082d306ac52c406780ce1fd40b488770d4a1a5c4138ba310f505a60b4886700ce07141b0886f1a560704435852d0af20ea41b48c03104d0da634f887b06c221bc6958b7310d50d861b4882706c2019c3fa869f10f62d4c1ccc2ad10110da6332816900ce1fd41818ba10d5a01b45b288d482d3019c3fa86a30d3a1aa443b887b104e18fc5d089d31a91019e41c874107360e3c1ce80671712155c1b4885f0ef205a443d839910ce1a8c3548877104e2cdc43581770b0234dc3ec43998732209c352887700ce0da43bc839b073a2e2462f885e8733019c1b4877907360e745c4885f096e05a443d8361060605543568ac706d505a634b869d10ee317c433406790c6019c3bc839902d221ec34f8235104d05a60b48862967b174435c41698732124c30680670ef2104c0b488390e8215041d48cbb0f3621bc4138d2b0d4a21ac43b8d2f08b211a42bc86810b4a133c57a8a508f3705545ca439982d2019c3bc88390e820e3c43386a30d3a1aa443b887b104e34bc1cc842b10be2cdc237886b1a5621bc59e856f02ed0e6643386a9104e090422a8399073a135c09b830c82d305a43cd88670d46343a3cdc1690f36343e43b8d2f0ccd1e6e03387790f3621ec24984130d4a209c0aa84ca82d30d84687886b0afa05a43ec4d0f9a5621bc6a78d0f10cd353e35188771a5e19aa687c79b197621ea3cdc39d073e1a5c3588877123e203a0b4c579057a21da033c2930c3e07140b4887b0d2e1a7c43b88271a5e274c4358d2b00ce0b1c53a406780ce0e741cf86950be209fc0c181c282d30d840b488770d4a) (ReplayFast.packedGroup 6 0x554563898f10120acc3f142778102015430680d90c1209dc2128d190f7e0a442a381bb0c622f5213bc8cf086a06ec2a3829104ee0204204867901b2182452f895d0d761b5c4048c0d0fea0c440dd86d70d5a011462385b310c609741b74a5f8102102430685cb1116278c44948cf886a06ec2a382910102183430488cf0bbe178c2ff886310f9233e21a82770102036414881bb0a8e18342e386090ce6221c43e86d7181a19de4e98880886b09dc040840900aa18342e587bf0f821f2421089e30f7909de30480d9010217ec13b82910a8e06ec33986a5081218342e58677086a1b5c60686bb10121fd44d8882e8feb172c16788cb1362225a35dc1bb052225742a3825b05ea29a443144358c1202042fd82770522151c06c81bb0ce610d233bc2910376102443e885d0e8e20f4414887f12ba1b5c0aa859b07523034440853b172a170c2de8491092e08c4122857b0ada23ba339c4211a3a2f5213bc0550f820154040860d0f7e10843de82770d4a1eca13bc05502aa1aec56384670cee1ec2040c0550c1e02043d78ac10c1e09dc04087f70b961fec20c867313c6200a339c60f04ee02043fb87fb0d4a1fb40aa86bb158e119c40483fb856a1e3a040c0550c16182404084a915260fea282cc5f11550fee3058081113209dc441841900aa182425480838b9626c2040c0670c12183402a850504ee19cc46785df0bc617ec2fe8a5f0522215c4ae85470376006c3548c9f04fe0a0c612822307f6346c0af808109ae11543fa8a19110d0206040808303bd297e2e587bd0f8625c620d89b0919f19cc351805504ee04dc3de867314be1f2447187c310d713a443546738c1209dc33c86730bc617ec46782910a8e06ec4fc830f04fd233e02a85cb0f7a1f045aa87c88d77106450d467380aa04dc3e082770f7a10642e586731362238a339c055026e1f0413b87bd0832182430685050cf218ec14687b30d5a055456387b104b6195c35d84e90bf20f2c33946bb8f86265c33bc2b50f1519ce3de85cb0d762b442c888cf15fd14163df83a79682215a13bc60f0b8e141422a8277074e120c3358802874f09dc30780550f5e182c30685ff074e1ffc2a385d9052e1fb4304850508aa0f143fd8155083a2dfa13bc5050c16183c30680550bfe0e9c1e2867904ee0b745c4844709a625da13bc50508aa17fc02a85c7026e09dc241866b0f9109de2ff81370c1219e430580550c1e18341d385050ce611541e280550c121f0420e8a4d0f92122413b878a8ce70f142ff88e30bb21de414686ad0f8611f4339867709d225dc39985f9005e2de2282c60b0c1e183402a85ff074e14143d7897115831a8c40189e9997e05da4b8c60f00aa1ebc30587ff0a8e176414b87ed078a17fc33c86090ff61ab40aa8ac71012195c4f485f909d225c43fe49e98122098438e45058c160154304850513d212a4549c6a316e622aa4f4c50500aa17fc4f486a314bd2a3e2a385d894bf2a3c2a38a5e951f1de43518a5f96e61f224f4c5050d52182c307860d00aa17fc1d383c507ca182447185d90ef21a8c3e187b30f920cdc274897f005e2de42fc81770b021eb40ca831f01a202844fd878b094a2b24568865f0f61141630486790c16183c02a860d0bfe0e9c28287c505ba0a44473802b16f91416305860f0c1a01542ff83a70a0a25c629d827a8a0b015428288e38a8e150c3e145058c16183c30680550bfe0e9c1e283e50cf218242ec8779051a1ab43e187b30f8213a40aa897f158e00bc3d88b7911c512a63e288a1052231421d3c7bf111e1fe409bc5470ef1015609b805511462b5c02a8137115e228c4da883309522a3a13dc421078a17fc4e5405584f604dc305805515ae228202ac13704f6183c02a8ad70ff901560e28055026e09ec4da839f0a0a33fc33c86a9051a11fc2ec8897152610741d48809147619e41d345058c1a04dc13d848788fe22321cfcad7105d09ee4da827b073e1aa4638439f94be20d213dc60f00aa010409b83d3083a0ea413d8505073e262c243439f80aa010420e827b026e0ea428289e90842350c1e2841d096e0f4c33c839f12e225da549c4211a220bb428d8c1293d3015430688930912350c3cf4505838a33fc2ff8505084226f61c38bee8a0b183444981d1046e331a13dc6090cf2183c30681c5136a01541d4841d096e04dc67f87ed105620d41e28421074e1154244879304ef05245bf4137826e115413b8809123e09ea09bc13700aa183413d889113d2226c20f860517de0c94020860b1152171c33485050a8213a430481d1039a16ec0d089bd06a527a609b8055008209ec2e3841d16d21f940ca8d430de3339c39d455b8a0e0e1e192835884f704dc45781370de109de3058137115213a4306805507a633bc3078801112226d441986050b8e1824176825b0bf2195c32f8661115e126c5ff83370c0a0f94204841f113601046a187a701421cec5608ba6826f156c4da80410c1620c402a860d1056150c2ec83c509d2183c3f686050cf218242a089e9152627ec13d82770a4617e42b285b300be04dc240847b14fd04de1e289fb015a10843028387026e0372549c42109d2150c2ec897f005e0f1430284a509a60f9419b8b7914fe17e42b28a930a4527a64da855b0c12015430588310c1e1fb4306882b09d2150c21085d912fe0cf4533882c92ff))))) (q (q (q (ReplayFast.packedGroup 6 0x2b343a08b03061208c413581251a9f185c3624d499132184c3fd450f8a720d5c28781cc9a8b220c308887c8cef171c33b4d319156184c4014d2b8fee184c4414d25910e1f6c15e879c8ab719a42b5855a9a3f164453f4d1b85ba2f3a637c8a10c261ff25eacbd518dd33fe41586111061339e3cf86110f49338e2e38bff04f5074e0e98ccc99c310743cd4cc9882a223a663c7fd0c2a2232661c0ad11cd32fe3e286110f7d326644c86111115325e446861111412f563098bd498df1ffc30a888e967f2cfc4494c138fba18443f14bd58c221fe25d2c4210856222c30a87fa967f18444554a35990219a24aec1550e8228d456648c192ba1a7c34b88c1106a2cfc23f882e967f257434f88c1167e1a5c41a890519ad23064ae869d0d2e230444e886f1182257434e8b3f0d2e227466b8581192d035606a83fc91832e9459f829100aa0c5e0aa85cb0b8e1d0456683090cd219ac61682310afe116420e8b0b16062e5409486cb11de1c3418b87ef1182128a5d2c155167e0a444ae869700aa200c3af88750c2a10741d48b8f0e820c3411886cb0e1a2e542688439094526664cc8808967f257434e869f0d2e2cfc5b2cb6517312dfe11a8b7e973301542e58caf106a2e065aa882896cb2d943e08b7f8f92317c3de4b658b8e08d43a7884510ca21fc44e8d0311ae1e845958a75061a19a43358c2d1652046c2c0845d11de1f7c57d8baa967f257434f8b3f0f66257434f8697106a171c02a89d3105e32bc31b86390cd219ac2b58455008210741d4854106b2156c19288f696c3208c66b4b3f92ba1a744da87c115831a5c3e481550e4e1ed43dc85c7061a0c24334866b0afe11645928129083a2e524aec05512ba1fa456088b30b02335a58bc155131d257602a895d158222cc0cb8a4295af10740aa8acd061209ac4278ad5807a038a560c05512ba0a5c41b86a3113e05541488805083a037c135830892bb257402a828d100a185444a87cb01b2172c35486a5113e22cc5aa88891527310c52fc33d14cd27d62e389f494b72a0c4534a4388fe229a17fcc2d15a5019e03382fe83df019c0f7424780ce091a067c067019d28f60338a42944f019c5d2480d80ce2032009c0670025005603380149437019c51342fd80ce0bf217cc06705f124be033892e9403019c51e412b80ce04aa4e5c067140101a6033806882bf019c0af495d80aa20dc4da87ca91d3317c444487b80aa1a8c11a889e90d7172c431c465118517363f68613106112963c786130f4908263f686151055020e11786ea8103200c30a889280ab020c04085cd00aa1f1c104860b1152183c400860d112206ec36b8609094a3034303473591d21e9a2e6c08100aa1f1c30588a90c1a224430788010106178c2ef81bb10a221c430482891066218c25b8209115e17341e9841b145e181c237845d0a8a148c2cd8197181a1f9406889f1050e1adc163870906121a1c09f849e8b9b0204442808101060824252c60508a722bc68381768413020404185cb0c06180444289711145020e04080550f8e020c229808100aa1f1c30588a9010622bc2e58209083626c4451854510d508260408083115e01543e3860f10020a24419860d112212943ad885110e2171c2e6888519de107c39a8809158e2bf450c8177059e05441bf82a3054a0c1c2ac843f041223ba39ac60f1002096c457860b1152182450c817708aa0f9413b8d06894b020404180550f8e218c229c60d1122183c400860b115206ec36b88af0c123034451892119c109de27483370bf2197c330849a8107183c04088010c1622a402a87c70376183444885cb0c121cd420d80830dae09da041c735010201543e3860b11521834448860f1002020c20d85cb0b8e1734144883310f620241678a1b08aa0a941ec89b101ea0c9445185450e6615cc25283cb0caa114a43dc08100aa1f1c30788010e6a182430588a90c1a224420d85cb04b6195c1ec89b1064a228c2a284e90e6617e41e5857284ef30344d888a28107183404088910c1e200430588a900aa1f1c13b8735113610643048ce30106228a3facd450fc909de39a808111361064307880100aa1f1c13b87f510111cd630780811002182c45480550f8e06ec30688910b9218244428cef10f6107c24183e512ba1b5c39d825d09e217e432986550cae126c19b88a30d4e3094296873492bb020402a87c70c1e20041448833110a1834677889110f6182c454895d10120b3c56381470f4e22d40508ce092bb107c241860904b6195c2fc84e9114614ec4e548cf85661f9243dc08111361834677886310f6202452d88331122183c400860b00aa1f1c46781491521233e20e88a90376037c0568ad490f7183404088910c1e200430588a900aa1f1c0dd86d70c12096c32b85f909e21cea431c60f0102226c40080550f8e218c13b880890c702043078801113610743fac25b010201543e3860f10020a2441981550c1622a40dd860911960b1c4ba82868d770aec052443581be28545ca42778512296c41940818c1e09dc0408435100502063078277010218343fc84210fee10943fd840910f510d613b860f010218343fc84250ff61a9421a87ec8c6335143e6443582aa2b1c404898f06230acc3e6427781021024306860b04ee223c21084251106226443d88ab0c1609dc040860d111e109444c86a51062) (ReplayFast.packedGroup 6 0x322666c827e98f713a45d285f8985f0bdc12d8286974b06ec5f18ccc895b12b42004b99836e01a24efc0d1050d09ae06b826b1066035c1e988a90c222244677889b02aa0b7420e860901be277c5ca426b8a12035c4198b9907ce035c44d841d02aa1d6c02a826b01bd2df62748b7c9733035c41988910c2a200439a81bb1136055461780d71066224430a88011136104c0aa80d70c12037c0568b7e96cb0f342fc47358e6a035c3e349358902107c0f78013063e236239ac73516ca24d25c0c41f16aa2fba5bfccd9050d2df666c85f896cb035c02a86a111612d5619b83730026005418e4ad78b923302548ca91115d05760ae89e3115d1cd606b889b126a010420e8ad70e6a22ba56bc0d70576350c3d347358b8e350c5b4873494b706f4583493d84b624f251ac08f014924d606b8833136a1f1a2adc8850c1222a416e8611112233bc253841f07f90c5e32e8316868731ec401431784b617e2071c0d700aa22c206bc343146a1a7452d80e301ae17fc2fe893507ce0c5c414882f166620c218bc0e301ae17fc2fe85fb062e156a49ac0e301ae17fc49a8d44951f00ac0178402926b317c64c486b9166229c444886b113d038e071834381ae17fc2fe85fb00aa1a7c47488b3111210641a140e3926a038c2a380d70bc6177c51a869d13e6296c06b85ff0b96156c5c0855b14b6317c547455b81ae17fc2fe855a951f296c06b85ff10ba20f43a387f715ae21fa52dc0d70bfe17f42fd85cb114a25c44434a3581ae17fc2fe80550b96229c4b8888881c728d434f80e2946b038c06b85ff0bf61a745b249358c66035a460c47f110226e4446487b90fa18543fb40e381ae17fc2fe805501c519ce015802d04f9038e3e580e3114d156e2e5887f12e2225a18bc31718be22046308882862f221c43a875f1269038e541888881af015406b83170ab6038c2e6c8e9195d156e2e6869f13fd0d0e02a85cb1112218c45340e380aa230407180d7062e151c1a1855b0cca19cc34f8b988ce701542e58a8e868719cc2ec869f04110c5e2ad85c7062e015446080e301ae0d0c47986690ad632b430985cb0c1216042bc850f18a2152420483d9064a24a433bc1970fc5143e453869d112d0d0e65686130c1219cc5d2869d0c76151c44c431780aa035c18b855a81af156c33280e31182143c34f80d717321a7c06c860906860b7467f84211712239c34880d112f21c6a06bc50f0d3a038c2ad85c7146a038c28788c10ab621ec62f80d7110619dc63088808cef21ec071855b18be335c2c08cca81af151c33b84e901ae27ca43dc60901b22304071850f0686156c34e887b19321084628886e90f710740718a5b0a9218d40aa8609118203641a182dd0ab607145aa887b18c2325a5aac60908fe12a252dc60901b2230407183430ab6176452d8ac188fe325a52dc8c10bb20554287869f01c6296c308819719120c3252dc60901b2230407183430bb218ec204855b0eae213444783a902aa13445ca8acd0e8230b4234823114c5143e2ad80e31182015406c85cb14b620dc35488e90a1e2a3e5aa88888a1f1d94304850e87df0fbc4564a5b8ab6038c02a85c714b6222462f889f0cd216042bc89bd19e1296e02a860901c623042ad83030cca1ab4215863b13b6335a49ac155083201542e58b8b07ae00f422b89a3172a2b3409384a30462212a2adc0550ab6356407189350d3e1a5c41a89c102aa263c64285cb032e354249ac055138222cc5408155131e321449a89bd832e229a49ac997057a1eaa2adc0e3118201542ad86730d2e02045478d308ce720143098615115a2a3c44a455b81b2015446080e30ab61a5c304834311561844449842105ba2e24348897911ce03443a4455b8c12270425b87650a1f2df444a8611115a0d0e09b8547037619ca071c8c100aa171c1a180e30a1e32b4309861511d232bc2ad88f30cd611bc22e89350d3a1f0453a8c2d16560b441698b2c926b1f2c44f88ad112a109461e8a5a8ab732b430a86130c122e9431d852d0ab523a6354869f113d156e2ad869d113211fc61e88968ab722b444a8c3d19c6229a287c0e30a1e1a7c2ad8c5f0cca2dfc414455b8a1e1a7c07183431182156c3d786130c2a1f143df8421187a2d822adc2350fda082430985d91062150c1cf450f81c60d0c02a87cb11d201544028615112a0364549434380aa0d0c287869f0d3a32bc3e08d03150d143e1a180550f96227c3548041106e09042a081d10f950d0e0718c5f06861a7c07188c10b8e156c31a89350f66274c020841d075220bc61e850f106124d6332815516fe08d420e89350a862d8249ac2dd197e21ee60a8b888f3702b40d082c704f9156e1a1869f01c623042e386090c7610243cd88290f66274c2ec80410a820ea44178cff09d2156a3cdc79b15820d0a3cdc8c10c1218ec20489808687038c02a87cb11d2015420e8041096e230406c85c70c120d0c29686350752274c453892d05ba22b43088895078a2e244bb844713790fbe3088894868701543b284b7118203642e386090c76176444a8611115a274c1a188a681c701544e0887b0d2e1a7c41a87c90ec20554020841d0f361234071889316fe10841e289351085038e20e804107de038a4e0cd5b138222ca6adc6970d3a227243dc0550f9622cc43d8a809ab3222434b88869aa325c4452426b82aa)) (q (ReplayFast.packedGroup 6 0x35c20aecb4d0ef504e60ae81391162183c400413993fe27f402a827b0c1210a409c829b0a8e314431d85fb101612dc4e2860f114e11fc4e049c58ffa11fc401480b93fe04e42a3805504f627f4214829b0c1218ec2fd85d918a2202c4e2889e9017183c3fd87fd0fee200c1fdc4650b960cb420b83d48273202c40287cb13fe2ef41fd8541027209a453a480b8c1e1ebc4ff8bbd07f6015413d86a310061504120860f0fe61fbc397880b03a21fdc01f80a314ea2cec0bb8c2d0f1e0b642bf895f11dd27fe4ff860b0c1e1ffa5dec8370c1e1fb21fdc3fb0f962ef444f8543114e090423f8b9f11661eac5558d77857a1fa24e2c8b30b8e27d433587ab08ca27125dec3fb00aa09ec44f87cb0d5a19941208bbd114e2e7c3d580a30ab635626b9c53d134d2ef63e582410c1213a42a081cb03422ef42914d6b857a1f321fdc60f0f5e09043568a9d01321fec5cf83fa93fb27f4307860d0ff109ee3c4860f0ed9057602a860902ba09ec45887850c16183414788a9112206ec6b2c0cd19b509ee6b28d6b086235cc6ba81db0bc209ea0edc4311aea0334148877905ba1edc1ff85f709aa34240ed80f29aeb06ec09b85e31a1135ce21883a707dd35c667487869acb0a4402a86091aca35ac21480cd144e35b43bc85e31a1235be0dd82dc9adb151c16e4d6b8c1201543498d650a8e06ec14886d7181a1e042ec877b1ad314ec4ddc32d1375359e4aa87869acb0a4430483ef0a8e06ec6ae83a719e6358e29385250bea09fc1118a6893db0c1c4f681c8904f027439d415d82ba20cc3e388271161156e2e4855a904f01543c2860d112203342a082410c12072c54e8a750342209c4044d5f9432322e236892a96ff20245b0c14f158d1fd60a7830d158e08cc3fa463383420cf4645448794ea06841638b7e873f0ad415e8809161a1f9213dc2dd0f6d05760ae8d5f0c66358c218827b106e1ecc41a860b106230f41cf427b82ba357c3198d63086212dc304827b0f962704120847f114e30f449383ef0a5a0b7406687b707fe17dc26a8d0901e6068401881ce84f705746af86331ac610c4304860b0c1a121c13d88ab0f8a1d5c426886d08fe2284493852d05ba2954405888284f718cc0ae8d5f1ac610c43068487187a033413d8b6102ba357c3198d630862183424380cd187a09ec23f815d1abe18cc6b18431187a18342438541019a09ec49a88690ea621244058880926b24d42ec427b8f92229433e8541078a09ec26989fa890f0fbc4498c3d090d358e02a87890d261e1c306877d084a30f467446339abe015414987690f121dc4349878700aa0a4c38f87730eee18cc31b85411ac61dec405c24114320c340e8845d08de01cc53a8b3b185a202a6b1c05508fe1e04274860d0efa18241e28a9d0ede096c0bb85f90ad6198432f8b551251357e351815c9abb1e24306877c9ab7146c5134ce988fe1e020aec15d0d5932fe3de892d92aa1f2233ec5c9110e156c452451f92aa21f20aec15d00aa182428f867d0d260fbc214854d13f119f60ae86090cfa32fc21480cd13f224b45134cd78f6631c44178aab0fa132fe0ae851f0cfa19942e48cbf19ae1f2c6ac855b114d335e304860d0f7e20ac4468a9d198a217a65fcb650c1a20dc3e5889f191f0904186814f16fb028c3d54b658f7e222c41589df84820c340a7897f81461e7a33ec0550ed21dfc3c4877104822eec33e8a74926b2954496c51b10ef2f8c684451f8bf6057402a860910ee30f42a186550ce2150c02a86090ed2147c3bd48778c121a4c1f787358852033416e8a2687df0fbc305860d111d1a4e3c4860b0f0519c667989108cab30f4217892c82bb0574356465392aa1dea0aec05505261e2430587830ee21da431b86330b9218240ae877b0a3e1e042adc53d12f5147e3b882410efe15041d484171531057602a82930ed209043c4860d0efa182c3c1877f0c6e18e431986090a8205743c0827b061a1224647415d878a13a44bf8be30bf2194c32a867116aa1cca071ccd919d1035e16e88d880ab035c2ad88a30b961a4c06b80e302ba015428f88b08d2725c4442455b81ae357c66b451f87a6156a071c0e300aa035c45888851ab6228c39a815d01ae1a6466088ae81c70f4c02a80d701c622c40ae87350c12200430a889119de129c34c841f07fa22bc49a851f10ee30340088692926b035c304815d00aa22c434c88af0e6a24d44708876926b035c07188010c2a0154458815d0e6a06d4349c3d319de2244253841f120e181e047873a83df11ec49a40e381c6357c39a80d7115e07bc44286931982181a349c7350376035c2e5860916fa25c4451854509d22d9429185f10d26277c6064b7d9aba1cd20f7c0d7115e32fc0f7860510ed07be0ae80d70c1221dc1e2841f094e241c06888d916fa0c7c32c865b03de2e0265fc73503762d0406b86090e6a333465f4d6188fe22ba6afc15d0d32038a5b2c1bb09d230345d28b649abb035c2e58609168225c466688a284d716b4277852a82bb035c44d826b110a035c0ae88a31ab7172c4b8415d81ae10642e58d5b02ba20ca6adc73501ae05540cb8d51931e1f926a1c0a10e7533fe44886111151338e2fa81bb17c6149a135c26b01c6338c34d80d7197f32fc4574cf18ad605aa671c0d70d36335e457873501ae330666b8581032e1f9265fcd0719ad) (ReplayFast.packedGroup 6 0x8240ae8801032e1f9411d869911362e7c3d38197056a22e2104c0811066082445787c70eb6214443886af0a8212dc560420981021f1c09c86990412226a16dc92b110908262a080811066057440086150c262c2409c408182ba04e416d80810d2e34c402a8209053618245ea842918a211fc63742098eda184c3c1408185b6057409c867900aa151c040877111f2082421485d90d2e30f44148835105e0fec657408185b6057409c80810a8e19e434b836b10160a6c2ec89c5094a143c28d84ac90f70b441188306895b217441e8747135d12964528d691ab10dae040860906d60a6c2148c5086d71a5c34e80550eee1dcc38f876d0f0e26bc3bf40818c12151c02a836b05362edc43d8697010219e434e851b09590dae3b686150ef90b6e0ae813905b60dac34b8d310b8e1a746a489f5094a028c5a68d2a86d704e40ae836b05b61a5c41a86790b8e32bc59f8b4d10512cfe2e3866b08da028c3c9436b8272057434b836b0f5e1f2439387b50f721a743e089af8b8e2d945c78669180619aa1b5c1390d2e19e434e89af06d62274287c47f0a1d0dae09c815d06d6150428483e7161319e412081d1061a008401f814303962eec5848307168e09a46a749af8d3a19e44d7889d196e21944228b3e935f13a42a18609135d2d962e3830d0286055c18386690cd630b4168857f17952a8657b878a946f0acc3d649af848215040e58add17e119f62a18b9286d719e41b5869d095b32b430a888a86d70dac5ea82091682150434b808108fe2a84663436b8f5e18543df42db80aa171c3b6829d0c2618543c1877d05b61094210877f0ef61a5c5a6878685b71a5c61e880a82bb04e402a860902ba1e1441982db06d6033430b84ad036601543c2836b0812108c2138885113601543c285cb104e26bc3d344ad836e01543c2836b019a0a3c3ae8609095a010c079867d02de226a33ec6090eba01543c2836b036e12b414780cd008603cc0b287a70cfa0b7452a8b7b07fe221424688e4895b0334147892f00d217dc256467d819a19f24f9c1bb0c2d26ee539888486d701543c28cff037626ec0628ccf06d61f924ddccff0cfb06ec147860919b5185e1478cda890f0df400e805086d733fc3048b41199a228c29d857d0b9213e216dc15d106628dc16d80550f0a033445487c70c12121c05e42db827228dc1f3805502ba1e1406688330f8e18244dd82db115e0dac44d84a7084e100433e8cee86d71b8445742db84ca19e428486170d32226c120875b10e20c345cf81430f4e0b6c1b549e38902126a370c0550f0a171c4f9467d8b8e235c12084e900aa1e143ae885110e218241868a750cd62ca4616811b08ba1bfc370815b00d601cc0e8852d13c6178c33e4a3782ba20cc3e38139146e226c34c88af0eb621444388b3f8a822b0251bc15d0f8e057409c8833137633fc2748b410a8228da560c24100aa171c0e8830d007e072c53a8669185a084c08d857f0d8e23bc36f895f02b52a862748a37848218240e58a3717e126ee45189bb1ac127ce4fa866b0f4e11944f649bb8d32226c1208b9f114614f44dd87a700aa1e144f6c0a31109278e0e489ed0342032429185af00d1243e0de85268cfb09042e388d700aa1e143ae885110e2182453a830d0cd22ca4616866b023615ac2c0845d12521f9437f81950dc2336418e815b018a01cc4f6451b8b8e2d320aec1390a3619f4148860902ba10a40668c091ada2a843bc415d8d2e19f433c80550f0e319c0ae854919d1057602a82910b8e17640ae467d852201542e38609121e19f44f1843118a21a5c64b89d3167d278e4878c9900aa19f42e58697167e27cc204842f13c63512497cc9f05fa24ba4f9c90f0d2e2cfc148860918a22b02487c609121e06ec2a3829113e604dc679873f0a4e16bc62349f38bbe178c4f9490f80aa18241488939121e1e0434b847f0f0d243e0dd82910bfa33344708097063d146e09c869d0a3521be4f3882e8a3704e402a86090a36243c4378b650ee130262148293182121be487860910de2d96149842905ba3042437c69710dd26862758b54921f1a5c59f8c990b96243c6a288c113c5243e64c80550cfa27d40518ce68cfb1df430887828a3704e402a867d0a361dc44168293085224d44148697106a30f41fd882e8a3719f409c8609121e150c34b880b019a10a41498c110a36342413e85f71811243e13281390cf2142433e83e70c2e1824487869713420a4c21480cd0c762a862f185e11815268602a85c70eee1dcc3bf878719621e02487c1390cfa18242fe869710de0a4c4d0486f80aa1da43c380550efe1c7c3b987770b8e19a42b7857f1ae119f609c886f0a5a150c33e882f0d2e2b5c41a467d90de150c487880b0cfa2d9455087c10f9210441d48ca101461e2a550c5430a5a171c550889713a62272550c3a9154135c612085c717e229d43a0830d0cd6085c08d8bca954309045cf85c501461ea42bc87a2921f1a5c09c486f827221bc416860900aa1dc41498bb71052171c34b8b4d106921be09c869710de17f42ff867c9183105c208887c90df04e434b8609121e202c1498bb70cfb19f443788c10cfb19f43e4490f8d2e2d0430484e90a4e14840d0859b15420a4c5db890f0f82340c5dec5410395243e2e38bf1121e1f22550c60900aa1da43bf877d04821044550480b80aa))) (q (q (ReplayFast.packedGroup 6 0x1c4421980cd0c560b74204828303661e9c472848d080e155c190465587a610cc066828f013a33643158cdf050511fe08f840908fe20cc41b882d106210a4217882b1a8220a223fc11f08fe226c44f8899052610a430f842f111621fc19f8655113a1a2420487c1169e1e844878c028cab226c32a86899012340c5514655913210a4445833f085e21fc14984090f82187c48782b30fbd11fe08f86550d1222c44598429085e11fc44a4b6585621fa255ac25b073a2ad4140490f84b629b41638bfb05011a26344840904ca03645b28429085e331c3de8883110e217441e833f0a721a3c567879d0b4e243c3ed82b119b52d964428d5f115d243e249863f14da0b641f883f7078202fc3678c4e8d130f4c65f8cb508521a244048955121d1a2620484290c3e0a4c1e989550d122d92673c955112532d64aa88ae8cab047c204865511621f2c4568293085210bc44a8889048f14e419f8247046628840e5879b14d9091e5b682468cab047c20486550f8e1f14214842f0f7e35043de4655823e32d432a8b7f19ce10a42178cc710161f6c1598cda99cf221421188911016233c66d4b7f8f4e10bc3ce4655881219542148ce70f3e322c5bf4ce789262394660cd410f49322e1598c8a996b32d46608cc7056a336e5618808998f2244217887c998332d41e98433196f0ad404c8b0d15860af43ee41ad843606b265ac429084619c2658c2b10fcd32be15887da99330ad44034c9780e61b6a645c79f10161f72637c7031191319e3258a28988f124c0dd862912821a04163859b04fe17d467d4c4189d220ba0a6c14d1969302e11f8aca981304ec0a586c498070ac43ef4be5856220525f0c2d917192f062498bc097b3008c0138a210e952f5611981ca90ef028c43b4bcb8962101a56bc62917c1296e314825b073a195c64f8a5a823f102408f8693113620cc4588ad70846224424980a30f4e2cfe0a78b9495af1a4c14781bb0c5235942194693851e06ec3148cf30a8e358a08fc693023e2b5c2178409167e20ac4168829175a1e4a59fc42f167e227c44a888916da1eaa59fc42f19e6102459f888b10fe0ee44d88911112d2cfe2178b3f12aa1a3c3ce4b3f881210bc5848cf316ca2a74488809905662cfa5b2c893110e352c3d44b47911a352c3d14b3f967e2aac6a6878c967f1f8440587a296131efc3de8d4b0f152b5e2178cf30526102428f8ac1906e1ecc416882912aa20d415e87d112222aac417451f8a3e227c3e58889158222cc6208911114d2b0615e87e912222aac453451f8a3e1f0437089af11391b8615a8a428a3f2b0456b851f12aa1b843ed82b113e92b5e4aa87bc958318a44ff868914872a7404c468984b60ad415888930d121f9a4ffc7bf0f9227f615a89f5958602624e2c1f7033126be43f8911112e24c62a08bd89223150c488490f9586224a47cc09d0e911a26443823309260c1c1638281015a1a2245cc09d0e3121de04e87248dc318a40fb86e11102150c2e48198823f226c41988b10f8e047c435c7a70d1e1fd4457411f8146047c442480b829e267a39ac8e511091b8629f86bd8b0e25a2349c4290846226c41988b10f8e19c64428655823e172e3d3814f158e20245a788af073f0acc4cf87e4823f25541cf88ae81fb047c07e45c989e2243a2c9c0d11ab61b5a2adc28f019a295404f8be312621c5a28dc1910e39143e10981ce895b15ac2c98b130b8909ee13d8a54890f0a3c0dd8be5199910f614781bb04f90fee3758356848f35dc3d541398376091a027c583009e07fa040c1bb048e077a02ac1390102015434d88af0d42226c09c86e086fb336439d81bd04fd09ee04f831e80ab04e402a878511620204187860f10020a2c3068891019a182466c8280841305b40b0806882bb22cc30788028273020402a86090d521a7c09c815d0d260fbc39a89fe82bb0154040869f0d4a1aa40ae827b041210a421084ad0f0d08262048d5d0412121c217886b0c1a21f41fd888c84f7020413d815d00aa1a7c35286a9060618241be85e30bfe10f4256851b0b92156c307850f114d156e3fe83fb0fed146e066830f176912b63c0877f07f61dea21ec05511661e1c4528c750c1e200c6ba855b0f910df613d815d00aa1a7c09c86a50c1218ec296837d0a3610f425645c98ff6183c44f44ad895a183c521443d8d3e1aa40668a27087a21da28dc05515ae1e02287c3fb111112b656b87fc894b0334499437d8c1218ec2a3805511661f243c388a50c1e200c49a855b110d09ee354869f090e1a94104805502ba04e413d85ff06f9121e44f860d11150df6104837d0c1a11fe4dc888886fb147c44a427b8c1218ec296827b0c1a2b5c453427b95ae2232104c8b30c1a224a0aec0550d3e04e435286a90a8630f40ae84290bb21e243c3877b12aa1dfa0aecc3d0a8618244fe8d5d0caa19c209cc299051a09ea040c0810412228c09c815d11361a646b0415d81020824451815d100220cc3ad8871094a11fc24387e506fa2b92252c081115e082445183fb010222bc02a87850b8e2214645866a890f17242be898f0476050c0ab814f03fe13f443d848686fb172c0a78b9f08ce0914118811307b60c241be801d0d7911fe040815d100220cc02a8785110a028c3d3814f131e1f94159899886d7064c39d420981020dac4578cc104110dae04081391066) (ReplayFast.packedGroup 6 0x3ca0bcc179023e0d14344867315351a2608f8179068a19cc3448873051e187c62888971132289c691819118f9289e43f8673051e187c628889717862262339c673074d1a260bc83450c3e047c3448a2704f62d1c0628411051e187c6288b98944f21cc46046898d1205e414783450c3e047c6288a2704f62d1c05680c51732124c5548bf4968f0a3c48c809f19821c62513c179051e0d1430f811f0d1221cc6288b47144e124c65d888311ca1e92344c11f02f21a2466b80a31181335e051811f02f20d14147861f0d12335c06480ad013a31446738cdb15521c5c441897912aa345c1804ce78c3e0bd404c8ac31733223c5cc81910e31336e44788b903222e6266bc28f013a187c48c88b9198332ec38b4345868a226a63ec09f002d2cf659e83f284f70a3c31580cd123209ea344c62b0d110d161a288af18fa1a3c3d34c7d915e25544f64c4f8b3633ea623cce710f90d161a288329817027c38d4345823e05e41a286731122104444886290376185c056828f09260fcc2e88c46967f06ec3148c0c8feb0ee420583f28ce706ec314828f019a1fd436b86728d130274627434582f2302c3158345167e22a4448812d0d1231f264fc73b032232943f24b3f981618ac59f4c7d910a102c2e54c0b981631f2645c28f019a10cc1404c7d82f20a3c08f82dd0fea224463e82dd11521a265bd8aa9015a1a2263ec8c11122124c2e54c4f851e03343fa867392320c7a1cec02b005a01840318673073a0c02605c11f02f20a3c16e87f5167f0ad466d889095af34843f1485f861a087e03786da82f3087c3e0882d02f2187c08f829315ae30f444b8a9d102a096c42f4ad78f82187c149824111322a7440a825b060e0b1c13f89ad834202f22c9ccc10f39087e2c9821f135a27d641a80a30d1e1e4a4d6c593043e20d44aa8828843f164c3d98179023e26b410f882b13ea2b5c4038c7d15660b1c30f8293050209fc06281bd0e352b5e30f82930bf618ec61e882f0a5a248e15983a90fa22c4c49149f58b26047c54d8178935b05e430f811f052617ec31d852d0b261ecc39b882501b220a44fa880715ae30f4417832d082e0ea44d6882b06b22bb45758493007e2e54263846702b12b5e08f8a9b85ba33e4435882a93eb164c0bc811f052619944fa8c3d0566335a4fac2931a92277e67c882a8b271ab40bc8593023e087c4ef87bf13ea047c0bc821f0f7e124c20882b5167e1e2a4efc179148605e42c9811f043e2b5c08f8179056a087c1498c3d0c3e2edc4ef849304b609046058b9f048214b439187990f2a2a6c1638c219ae609fa605c7a308222cfa54dc41104822a6a56bcad713ea0ad4249841119762fd659f87a495b732ec3d24ad7911e16845f8447f856a1e7a10fc293013e11fc10f4a7b995e1e7249fc9551149164e35681790c3e0a4c08f86650bf618ec2c987bd127e238c1968417075226b44ff8b08935b14b453d886a927f21cc61a4593823e05e4149893f0c3e17ec31d85931486187c14985fb0c76230461e852d056a2d1c51384930dca2cfc3ce46e5892623045a3832d11ca09041d4864f098e0d645fa84cf15b6115c37281431359289e627887c8b27187c149811f0b26147249fc873127e220c4478ac30816124c04c88e5056a1e9249fca43056a32ec645487385ba21ae30f82930feb03345134179913605e44194735824a0fca228c45107a105e63e38179014621aa0bcc885196a1f1c0bc88a90fea1e9c04e8cd90e76344c1638a6d0fca0ac4439451d8c5203345138ad7063d12f6314825b019a0a1c47383c50a3a251a0bcc17911350e7e59d8c090612302c1864179906605e41cf8d44843f18ac06683c50866087c140439f873e05e223fc6570c06096c31580cd078a0e7464f8b07031a251a0bcc4bd10122214167864b0f8e1d6c438824f161a2b1c23f814302ae02743418c2100b21cec4a785a70dd205e40f544bd897a14246a48891110a102c2498735127e1e9a6a4c62b019a2ad40c1839c9a5732d444244bd906612f44428d2b1a8b20241678d3d814634c657b87a69a5712f4442839f8f8e028c3d3814f073e32fe34788ae928f195c30185f8897b20cc075811f197e202432582cf15862b1c448862b0d0a12f424684bb128e0f5a65fc7c7127e1e9c0a78467133e32fc3f2493f92aa24fa67fc955106932fe1598a19115d12f6167864b0d0a12f456345cb8e6a1e9a23fc5cb0f8d10ce2fb8be30f6d047e23f811f113e10cc44a8cbf051e187c217888908122eb43d580ed013a24643854cbf823e22c25fdcca50fd110ce21488b0823f11fc14784330c3e32fc08f889917f62464214888b085e0cfc48785350b4202a412f8bf305052fee214888b067e10bc43f840917f533a624e86b8997f10cc30f842908fe0a3c08f80ed123232fc4188cbb105532fe2178429081232fc441888f092623943d2809d0e2d32fe65d84290812331c45c879f029e119c4df4c4f932e1e7a5a3cb4711012e66691888c886710cc44d490f813a005a219c833023e102421988a9110a108c663833f092634f44874aa9867e245624983f6921f22142118cc7023e22a423f84090d130a3c34482c7122a1c4604f873a8d130cfc55446558ce62e6413e443387a610cc066862b023e0b7423f84090caa1a242fb8407091a23943d3468987a6047c23f8655051e)) (q (ReplayFast.packedGroup 6 0x1fb404184ad05be201c2c6861b1362302a327c2630bf11636095817913bd12b641587b30fda193c30d809f0e3626c4559880687c7020c1e3812b02f20fec3d981150fda12b416f880707c6277c2c6882f0a7a248a338c49318a912b608a812b02f220ac24987b30fda19c4256458d8a861ccc2c68d1e8ce317a42f987d50d0e063e0d08c4e82f3020c1fd812b0f6604543f683c50c3a05e416382df100e195c04f871b04c219c44d884ed031e20c441782a9152a254419e8b8882f304ac3d9811502f2020c1fd861d078a1fb404f871b129a201c3258a14929b0f144d8894d1061285668587f0919b2e4434243fb906604ae095811507f6233416a811502560fec4668af7189a1ea2466c8030d1e1e3a188c8550c7e2bba095c1150256020c3d782d501462a82095c12b01060c4452180a305660b545368af70f190c460418115119a047c051878f029e267c188494d929a28546994a3385aa3432518c09f0e2926c62788670919b028c57b878e8ce309844a343fb8146020a1dec2d51a7904ae0418115014619c44004083825620a467f812b022a1fb41de82df100e20a4041882b056a2db43c9408382560fec08a8179119a123441487b30fda105c1d48083049a14240d582dd14660ffa466c12b10520ef408a87ed05be201c4d888cd10510d162d083449363119c15a8792925b1fc43ea8683015a06842cd8a44877b0ef435648cd882e307a256c94d10610ef61fd812b022a23341de8829082e1ecc3f68737104223541d48831095a0ea42a08417065a0d643f88c1f16021a1c01f811914ad233641484170f661fb446683a9010720c404184ad905e150c36c833d0a820d4425683250e65020e1d48541082e124c24b832d13620d4412180828c67102c31943bd82560ef4414464f91aa20c2095c11502561ebc16a8af702561ef4496812b0f1604541fd81790c9e1ebc24684930f7e28c43de861d0f5e264405684010be60ffc19e891b03420b541d48417158214ec61c4ac18c3a238c15a852318ce0262518c4930f7e123416a82dd07fe02b43f8464f825604543d787bd1462050c0ab864e955b1a1c342864914dd193e16a87270f6a1ee434386850b4a193c4644a3182561ef41dec4171729069e1dc83bd018104ae09589fd034d0e8e20b89be834f04ac1fd8115034e0c2e3478802834f053c563899f06220262095c3fb02f204ac185879d034e0e8a466ca710ba623320d3c48d09261e7c30e8a310f2a1c8c16a8a6d0f1a2e8455681a70f452ab60ca871487470c2c09583fb0f3a0b544aa86e514da1ea404c82b30f190c2e1d186ac834f124c24b839505aa105c196853f13221f540d3830a879f098c1e746e1856202621d1c6e107f50c2e18583a29363105c4d84a5788ae29ba513cb410db118ce3ea8bc10c661a1a095c3fb022a1fdc3c7811502560ad404c8b0d1ad526c629e832d07520d642e18351007e16942d086ea935f0ac43e646e58c961a122ebc33d17cd12e60d58a5687f720cc1fd814f097e0b5418443fb8bae1e9a185c4bb09720c2c11f81c707f5175e69587c7097e0b5415e8a6d0fc905e60bc842f113605e4217883302f210bc4d74179881204540bc87fb105a21fc16a85d7085233cc44583b90f821fec43f89b1112e1b6446a88988baf226c0bcc1790812175c3c98833085220ac5d688288baf05e420485d70f8e10a458445d782f204544d784290812175c57b82d5029e1fdc3fc84670926132a2ebccf308521e3c5bf879f05aa175c3d286d90dc927fe0a18d348dcb1e8c29f86e50f3d27f616a8af6935f05e44d7426d8046009413649af897e19c616a8d30897f04544004179814604540bc87fb0f8220b425f8cf30ce222745d089af113119c637087c0897f226c0bcc4bf085204540bc87b30f5e1efc16a8d0113fd05e625f811502f210a4679882b105210245608d41106105e66798429081219c44fe8c4702f2124c16a824d12aa25ac42a887511aa22ac36c893f0faa22fc4a082410c9e27bc0d3803f119127f62148cb68ce31fdc095842913fa1fe225fc7c70ce220ca1d1c3ab16921bac1aa8351038e0e8c18588c9097e1a12439c63f165229ba435c539115119ce1bf84fe8a3f2ab4293451d80f61b6a0bcc2d51a02221a095c9551005047e16a82cf0fd5045608f8179022a04ac1478a270c3e314433988a7115a027c385819117f5091e62586c282cb2e7c3d5412b82f21f2c0958179106e1eac6a6889e8257028c08ac1791112047c0958a270ce622b4149861f18a20452095c11f02f22224513851f048e04ac01887cb113e20dc43c876302ca1eac28e8293187a229c123886b067a14fc562451f825605e408f8889144e21cc44a81790062147c44f4b478c8a31b2554cb65103d147e20587cb17a222b2095c1791112091c3e5889f106e21e43b1812b02ca1eaa123c417113d04ae09581791112289c149889f023e091c44a840b023e289c149812b048e14760bc8837144e0a4c5a0851e848f027428e412b82f222243e58837144e227c43c8763023e04ac3d5841702cb119c0a7830d0612239411f822d02521b2c3868b6d07ae0eec251412b8526227c095889502ca1194459840b115a091c3e5416596a22252095c61f052603340798165086604aa54dc2b5103d289e0bc88b08d13027438543458a26173c35c417582ea) (q (ReplayFast.packedGroup 6 0x1dc408a84670f26118c20c8adf19321cdc410864b0d0a030c25d8b1c822b106456f8737104220941eb85d10d0a1a0c24b85a50b3e29ac26881530631030e34186d10d0901f6044807d022a030c3bd887f110e232c167809905ae0b6442e883d0e8e2b343478a190f3a11a422c8caf13e234b2061c11500fa1dd4061889d11ca0b543fd82cf0132096c30f82c711e20544595830d0f8201d41488b1501b923c650c84730f4211740bb837f059e026416b82d9165a27c460148e58c7e1a0c184830702ee28641068151027e0dfc2a9845d16591b8631f868306122cec5958177143204fc361837f0aa6117436440c380fa04543ba8c5f02aa2b1c04c88cb058e0b54401861f04b6030c3e48291050202b44d140c385b20b5462f88750ebe106437087a9073e030c4d146e198be05544cf87e7158e1b8245fc63f061a054450c8b29185a30ca3bac0891ace1dfa08ac11510fe02243bd815500fa1dd456380988eeb0acc15a8c83153d045603e8089022a1dfc3ba82b3057a205416783e28eeb1f7c11d847d01320ad446f87a08c6702b44d243e395760c2208ac07d011218cc0aa8ac701321dd415982b505b20b540aa84190e822c5c08a89a316062b2c3c680c38d9e0f8c23380c28eeb232c31946d1892e29ba319c07d011218cc1678099056a1d9c339c14f0747119c1d146338c66022415e82b30ece2d843b746338112132e45a876a895b27fc552407d910a01f4044889b1ace317c457407d81121e1444d888502aa2b1c404807d08ce063e15a87a680fb02243c2889b110a10640aa875b17c2232c18689a309960b5403e84930d9e030e54480c282cb0de4339411580461d1c4d1871e8113059404488b10c6622cc08a889f095a20dc40287750fd2247c335866f103e190432186d10f96063c1c182b10f56053c089418f971e21e442c8763031d1dd643c88590ec627c43ba846908b2164a437c29b18a1164e5c785928eeb27c443c88590ec619ac33786430b161b443e582331889063e0c78c448da301b414d89db176d18ce0448889113e105c319418f847e063a319c08902ca227c4598bdb1111164e6948c448b1b161c33744ad88da2df20c7c22d1365059608a8089100a20dc44f887910b21d8c2c6806d0bf60594217818f05360e6c11c8bb718a222b444a852d114e136c19f80a30f56053c1868231048a104427d8329117e284457188ee831f20dc64787ca82cb02242c6806d022a227c444859302ca0a6c62889f9095a229c2968aa71159059641b889f0f96059415e8d4d0f5505963e58837113e1fa411981650fd220dc0c788048b27222441b8429112a2db43d585931aed04ae2a384f10255164e4028889085222545b687ab031f063c45a40bd835602f20d2c03f0349163604488b0831f0b2454d40f18c7e0b5407887f107d6283a044c0890d5905e616a891b031e1a0a078c24d05aa176c478891a811303c43018089105a04543fd82d5010605e4217829b073608e444c888b0a6a12fe19f81b58b422eba078c08301e205e414d84ad0112226441681b50dea20520dac089022a1fec416887f010603c40bc829b095a22642d085fb05aa1d3c4228865056a1e84184814b027602a4341887b036a1744464888b081a1c0a078c11501121fec416887f02f210a444580830536102416a80f11236264c18381a1112e08942a481de88fb08ec551417991360226044817913ea05e404480830c0612fc415847d073633e225fc0890106108c23e829b047111f641981798d5a02243018083022a05e4217829b073608e41de80a313fa180c1cd8adb12fd0ef63ff834799761fe211cc2390c0618745c488e718a204cc258836508fa08a619d8bee82f312fc1de80898d5a05e4044822910520b541a38829056a0af404c8c8315450d1e57b879c847335b43ba408984720224114842919e620ac67c891110dd08e6044808304520a6c25689df0112020c114829b02f21874628882f0472265c3c9423981060a6c2568831056a31cc4034089882e05e416a8af702f2020c114829b047212b404480d9068e32442864089810608a414d8179047212b414d861d18a2022415a82b30f4a1e8c652878c81130f9c06c8088847303642148cf30471146e29d857d0752279211cc34701320ad4159879f0f1a08e448885928113022404c450d95b61e7a256c5470c3627e21a3cac3011108e616a849312362f0434381a10b36143439f8a73114108a6442883302f20b5404180d90452102c57b82391a6108a616a8229057a34c2114c2d50452119c3d382b51012192c4a08088845308a41a387e4845308a43f24239856a08e21a3c40b09260b541a3891b17821a1c28688a90a8a29cc451423990120226325824d05aa26441528aed0d0a0224221890284532a243ad887105aa26441838b8f047208a436880c087f70e5c1ca8686868f124c16a863312362f04343850d115105e625f8083053604543fb81790f9a146c2c684ad0fee1fe4205829b18a20d1c1fd458d8c3a3144256451b8fee10242148cf30ff20fec256ca730ff90fee3fb89111a821ffa0bcc083022a1fdc0cb87fd02f2265c3c743e38926102c47241b5853618741e680c70c7635b42014179822a020c04e851a825706d42934083810604543fd882d1a0623aa041c12b02f227d4041417987c605e41fd812b022a) (ReplayFast.packedGroup 6 0x18b42d08c6108e2200c16a85d688e318b42f085dd0bc6029c1488775101e21d442a875f0a5e12dc49684710b4229c434385d10c8e12340da833d08f20ff42078892901f12dc48b880e925b0b1c13f81a114b118b62f085dd0bc6177c05387750c5a2dcc3c388ab074e200c16a85470fe2246c05681a10a46149c2cd8687091a27ec5a04873946605e2316c0a70eea1424630875f10aa21d43c386f50536329404c87e705621ea423882c705aa200c4d18ac483b7029c3ba81db0132192c167862d114a1d4c424824f125a2b1c09f8151054a1a0c507844310e524b63c086f508620a6c55a88a08c5b0b3c32580a70eea18b406c8b730dea22ac476892d100518b605387750c5a1e1c218829b0dea2ad4455462d8c96274a0edc0a70eea18b44528753109221a40ed80d91596323445088ed134e1ff2565c86910921d4c47841db8c7e029c3ba878108620a6c55a88a114e2029c3ba843105362ad44508679058e306c30f825b03b60a044e1888c8c5b029c3ba8acb01b22dcc56a862d115623b44018971925a17444b8492d814e151c3ba824d0c361a142468add125a273c4494add896e273c40748ed852223b2316cad5014e1dd42d08ca50fce18b440185d78d0e09342978775096e1234634880f112606d42eb82708c5b12dc4f3880f0ef218b415887a895ab029c16382d51006187c148825b04fe06840dd8a5911551b4609f86d09597029c565829b16e61e1a565c0a70eea2dcc3af885510ea1e1c2188ab5115632943f38acb05621ea4238ca710ba2191c324830706120914118813b11de0ccc23883da9597029c3ba8431156a22ac16382d51006187c12d81db158b0a044e1889295831f8c3b58431156b186c2a3863a954f08ec46f40a78eea1a8c05346ed872a1bb2550c5dd0bbe0b545dc4a9f85621e3a54dc4990a0d047608e86da8a9b0a4c2a646e1827e2c6a053c0a70dc226d43e440a78dc21f2405387870fb329d430d82c7059e0b5404c88030526096c13f8281037a03143a446e18c7e1b843ec8a9b02ee1a0c2da830695371ee43da872711e12a5615188bf82f606c23ecc6e114ea18fc335845d08de0b3c04c82d905ae2d741208c05185a22fc18681510fb129ae61e8d1912211b8631f8af10dc11bb663587f28dc318fc05387750dc21da437681771046264c14987af0d0616d447546ed8c360b1c16782d501321ebc149825b050209fc06281bd0e011b8653a80a70c360b1c16782d501321b8438f872f0526096c140827f018a06f437646e18a821b82522cc0518c91b863ba84b70dc2090418689e580e6074247fc46f166d1b865a788fe814f029c37087c911562e844018293136a1e1a370c0a70c7e1b8439387b50f721f144f28a7111e318fc16c88f116d627d6631817693cb18fc3b48293148e1eba4d3c63f16520b54475887b061219ac6168245027e30ca370c0a713ea0a4c4d3875710da21343c186e1048223c24d3c0a713ea0a4c1208aa30132269c4f24025804200940e749a794ea0b5c16c89a7180a0ac445fc2410fa61cac3eb88be93cb14dc2d0871f0eee2792053c0a7148a1f244558a579742200a522c0a70c7e29143d787c5148f0b545384a45814e27d64fa8a4397461ffa4fac24117421cbc3f987ef14ea0b5c16c88bf17421fcc39785a10a6e27961208b4f0eea12dc18688ff00f6170a053c61f014e279439387b50f721f243e2863f083628bc237845d0dea29c404c82c704b60a0405689f513f30b6459249f582ee15bc4fa8bd3060d27d60a88ad493cb26d405349a796ba090439187990f2a29d4478c2d705b222fa053c0a70f921f1460287ad0dea02645a782b10f15029e30f80a70f0e22ac1208537154623c404c48ff84822cec53a830d05b21b6a478c25b11e20ac44d387e691e322ac1e988f111fe2ad2478c0ad019a23c444940a793ca187c3ba80a70f0610c45a789270f4a14b430f809d0e2e09744d387e30562290a4d3c23314da0b1c4d3827e814f0904551809904b6187c1e98a7502ee0b1c2c08281015a029c06689f511e22d3c158879e93eb23c43ee40a784b60a0404780a693cb341430f89e51156229454e80991073096c41c8a5893cb33d44f28d53114127961208aa3013232544efc1770b021f845a782b10f45038e315897901c5270e05688f0934b0e9424e43a7886235d41d349a385ba10c40ed85e10f6d15362a6863a932710c461e497f8c3e10c4628495188621a8c61e88aa929b14e43e34923884e28fa481c3b9081a34fa476c1bb0a8e187c09b84251a321cfc04b8ce311d9240619f85a10a6a0cd42e185bf0a220ddc1d684e111dd23c62068c3691cb18a44e147758cf20f4c18180348da3054436144d198622b7434141e9879a0344200407d88322c2a01ac08900fa1dc44168829083200d45ed8834822b15fc53740c38426144a01ac0c3058e01f44168829022a119c3c98833006a1ecc15a880705be1fb40f4882f135215f465441e98c3e0a444bc88070c9615240f4883105ba168435c8b71091a20ac2ab871a83d313a45d28c24806b022403e8829105a045423387930cca0ad401a411580fa20b4061808910521dc420c8115020a326420c8a8907ba0f5c39b8821104a2bac17183a9065e13440a986c30632240400581e9148d12ee6528830822b1e4c0a489be818701f4414882d0112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11461e285ff00aa2fbc192894b1465110e02a80a70ef6063c3b682d50d461dfc23e877d08a2110a23ec18f18860cf44e6418f8bfe19e409b82910d461e0c3bf8239031d11c613683ed0ed20154053877b0bfe18fc5b987810a921de43b682d507f61df4078867f0d061e0c0d0859b0c3623821fdc61d0c7e01541e28a3284db0fb43b483fb0f0e0154053877b08561dfc210877d04da1db44fe876708a30ad4561876e84db10845a0842b0efe17fc30f8291127209b43c181bb0e7e025c3a243fb80aa029c3bd842b0efe10843be83ed0ed21a3c3b383fb0c3e0a4449c8cb287f71db416a8d0087db0fb41fd878688872bdc3b343fb953a1dbc12086a30efe2e7c64943ed94ea0b3c3b787770ee61c7c08a8a450ecd04562a082d904820fa44af8177029604521f4c24102ee15bc2bf85c312be0eb45e9439f90ce159a1c2c76b05621dba199c25b184109b6210818f99761df2085c61f073d02ae44980cd0f0d01e602a80a7021602ac03c88090eb621c4563864b08fa093c0a3813f129e0a9457586830d0a110c368859f0da9042e05582cf101102ae02a80ab0216029c0c740ab80f20f4c06c81050155026e04d845082170154238407980aa01e2084c693026d01e62eb80790eea12dc0858108820f1e9c45a82bd060e08c4083417d82322bd42e98270823b09b41fd8c090dc61bd412a864b152a30c203cc10b116a0c1c1848a75027608c412280790eea12dc08580a710021d6c42888710fca09344c88c090d861b2c36786e30e1a069c48d811d0b6e1a1c3418649097e0fa424f411d8f8e21c4428811d0362065c0be88a315ce19242ed411d8b420fb453840798216175c03c8775096e0426053830704620422083c3fb0f9e1cac083410990121d6c4388107823a1b9203cc5d702160c1c184813b00f2233c05388090eb62144325824f0dea22a431481bb054a1a0c08480fb020e166c2da85b914de23841c283331145233e08580a70c590476184830700f20472439c291119d020631480808c27181443944878c52121a2afc5710abd12e630984b8909b18944264903852624d2252c62b094923c602a8a1482f301540bc41d985220762467c62914d114763158c8a81030a2404042e585ca29f21a2c3910a390c6e3058344836b182c0da4239884208e2078c60d01e1092e18d824a897b108c25e437d8c520df2439c62918f521b63088cec8abf19342af45338c56304225cc53309712136147892e827318a409c480f8bd6338a3f8c6051701156e315855a8953187c25441698c1605a21dac05507691f56149897e8f77184448147578c222762252c28b09490c5e31283168e97097468946ab80aa1fc233fc0550fa907a631581e88257186c09546778c4a30ba323c625127909ae310826a8b9318a42e4439b8bfe0e6a316ca750f8d175e238810b014e1556159845f916a1f921cfc6291151094e01580d300d1042e1678471014e1e144048253031e029c3e38471014e0b3c40482d510020b1c3dd8891073e042c1ecc2450297052c186439f8f761034448410b814e0b6416b82cf073e0c141dc880910e21d6c428870307ae117c08588ef119e15c40ff439f859e20241a4c30d0476233a129c0a7059e20240c780a7059e202416a88010482094c12d82c7081a0f643c24253814e1d6c438878505aa214412082d905ae0e7c18686cf029612fc1a480bf034e094c54487030bb6117c4778a6f0aaa29e225fc5d118dd0d260538241059e202416a880104b60b1c1a483d991220334315828703422ef21a4c241077228841f983d90cfe15041a485c287db1a1c0da85d30c9209c41f6849e88e3029c1d3c67906061aaa1a6c2b10f4d0c460108c9683b718ac4b740a78eea1a8c1888775014e076c2fe84bf01b20e9c45588ed10060b543164311897e029c31f834d13d20b5412687f100460c4457889a6869b18fc25f80d9074e029c0ed85490bfa1dd430f829111da11c4664886d0eae21344478a2f08de11742eb82cf198a0d322ebc3090d0604fc0a88a6e869b0ee41638281015a28841f980e113f219fc1a5834c897f0e9c0ed80a70eea19e41e985d70f0e12fc45545d787a619e43ba80a703b60e9c2eb8a6b053630140cb876a8baf301433b44bf853629aa23cc33915350e9e3ba86a3014e11e41d382910a120b743ba85a10bae0b5425f84250fe202b45f483fe874f11e405381db0a9217f43ba8471074e12fe29a84bf0c8d0e9e3ba81db0bfa029c2a4847108f20b5432383a70baf200c3f9872f0fde175a323c8930e96218442085d688f3029c23c829b05221e1c3b682d5191911e623c877503b617f4053854908e214d464684bf112518b645a81970fcd11e63ba81db0bfa029c2a4847105aa029c0ed84791006177e6028cbc88f3076c053877512fe0e9c3be44718c3a109431d41db8eea1a8c0ed43a7814e0a4430f82c7059e026412d89c30501076e0ed85e10bba178c2ef80a70eea11c44528753109221a431f83a70bae22842a384790ffa2a8468c887288f3151c14881bb04fe11e429145d791e232321d3c63f0bc217742ef80a70eea1e0421885d711420e9c43987fc8baf1bd44ef809888e3076c05386790c5a11c45b988ab0bae200c16a89708baf151c2ee85e30bbe0c0c148801b037609fc0988523058e088c18088b5196111e61638a2888e3) (ReplayFast.packedGroup 6 0xdf2280c2d5136d132e21585ff0c3e096c1488137115632943f382b10f5226dc163827f097f068462c404b80aa04742ff863f009610841fd8b730ffa12043e1813711420b745c485a111b912064da80e688a728a459c404b823a039c33c845316e6223424080e7111a10543e180550c3e0a4402588970926340416382cf1012096c4728281114202b462e404b8522187c446863f00aa17fc07380d911da22842d086f51012012c12d8415050202b443644bd8c7e2bc2013c02700420d5a25ac3970a2112063fe8c1b1751114e5b98453111911ee2498ce088a7039c20a8a7501ce0b3c4048041181e1e8c1588c050fc10fc6050801687db0ac43d043a18c9623344a4439d98a6273a1bec48506030f94050831c84ef0b3c5d5427586ca111c1144223883a105444541a5820a02920c7c439077e0fc208ec055014e0474443413183421d5a08ec055014e04565b98880820f11ec4f140e781d604c40e280e710020b5408a80550cf20c0c3c28089096e063c4048ac715d60474083418f822a03ac073880105aa1552098c0eb01ce200416a83ec81e3064c45140e7831e03ac3c280f1013e0dac0c781a501d61e14078867906060e745a0828f013e039c404864b14e222a408581bb0c2e032439d837d09e20c04111852a81cf096c07588a30a7604540c7878501e2015433c8303011210b41ce8b41051e120c301809f0e7606cc0c887e50afa3294454810b09e226c452d852b02620f1c073859b096a135c1d085bc834b03ac4518785051e03c404f82c7059e202412d88e5193e22a20c7c3ed01d61f1c02a867906061e14044811501e2120c0d282cf10120904216809f0e760b1c0c7874b11220b5c2a0875b10a219e44548275067e170c13b83a5075a173c2708ce8834b04540d283ed81d618b20d2c0eb114603c43c282c7059e20242a781a5097a2d0404f85c90e75069645482dd122e069214ac37d115108fe11f814a822b03c41f6811501d60a543c243ed81d6114a1ceca550c5603344f982dc852b064c38842778b422f3208ac0eb0f8e045453a41a594aa22420c7c60504b60f1452a8bef0c5609dc16e411581d60b5c16c87c7115e1e1407888710eb621441208177185a15fc495895f029623ba078c0eb00f22212075c6790606063c13683ed0bfe0694075829b0736314430480890d4603c44558c05032e2b02078c5490bfe1de42ec80f110060a5444940f18a9217fc3bc863f148e177a075c1a507da0c0c33c818f04da015404480f1073a03ac3d787c505aa186c2a184e90d4604543e440eb8606015433c80890d4603aa08ac3fb16822ee2075c3030cf209b412080eb1aae23ac40140eb81d622ac401861b0a8613a416a811507ce2d0428f41158ec217fc04f889317de0c7453681950fcd03ae07583e716821b6452140eb80aa1bb433c83030112249424083c507f61fbc39787ff0146264c3c780eb0802123408a8a0e8903090447587f8873b015433c8303011217fc136861f05262edc4a889931aae1f1453a867906060e741678809097e0fa660287e281e3063c02a86790606022435180f0852b0b5429a833f036903c60c783ed034a19e4181826d01e21f2452b87610a12015433c8303011217fc30f8293176e0b742968a550b4209044498aa3067e202412d83e90fce12fc23d8481052a132c58c43e980aa29b41638bf304fd03c60c783ed034a19e4181826d07d203c439480550cf20c0c04485ff0c3e0a4c5db8c050f5a1bd43d8825b097e11ec2408ad10cbe132e275844387922e5a1f4c18f07da069422180550dda16841208ba30a6e29d40128c050fde047c3e683e9153d110e33c83030bfe09b430f829308862eda25fc09f04b6114423e8195064111f61f285010bf111462f7865f0cc22d541f244438a120b7452a852d0cf20c0c1ce863f00aa29d454e8c05058e202412d828104fe03140d081ad08a2110c5ff83e501460cdc280831d0206197c330801488a3168436087dc834b06940c780550cf20c0c04484510d4622920d2c451031e0fb40d280550cf20c0c044839b0d4622ac65287e70322027c3a441a5831e114423e84be807300e40d244bf80aa19e418180890d461f243ec88aa88fb063c228847d194a12fc3e487ad05661bd440444bf994a2e8c54e8631100511f602a86790606022430f82930d461f2454e8839103911460c783ed08a22dcc60287e1013e06443874451831e0fb45b987c308a22284120847d11d61ff223ec61b052629d416382cf1012096c140827f018a06f438744518f8617fc181867904da142467b861f0a9903c63d783fb01e21efa221c5f30bde0ac408143ed860619e40c7826d00aa022405384430fee0fb42288055014e2e8c3de8471980a332a1f6c055014e0c0c33c808907da2202228c6a3110d110e02a80a7107a21743a386790606022430f82930d46221c22188810faa264c49387bd110614b454e85a114ea204460283e914f5110e02a80a70cf20c0c04483ed8d462dcc443426d88620154044418f80aa029c3bd83ed0ed209b42388787031e1db416a8443032e132a221c3ed0ed209b423884430f0e0154053877b0d461dfc0c7876d05aa0154053877b15862bdc3b787671a2e32ca221c4710f0e09b41f6876900aa029c3bd818f0f02110c3c1861b0d461dfc3be853b0eda114424489fd0ecd)) (q (ReplayFast.packedGroup 6 0x21c43ad841b145e11ec22a84730f4e120c0af82530b5a126c1e5884710120bfe32282cb08a5094e20d8a2f08e61e9c3ad88710b3622a416e853504a6082c16585bf10120ac42c087e484a7106c2418a2f08de117423d805508e21894132802505fe0bac23f88ee82bf106c2418a2f08e61e9c22e84550b36129c3ae84710cca0d941b384810b5e06ec0af837504160b2c404867704a60ec426b83f919ca341c451853b0b7d0dd6616837489030d9c2418a2f08ba21c4238862504ca00942d888a905ba081c17f84808907046c68a448186ce0d94438875b00aa0dd4175847f8c82138463642ff945e11bc22e83b7080e02b406f813f05fd11c623882c908fe1a74400447188e211fc16982d118be2194422874f185a23fc4858b25163e2cb223fcc5f0ff511c623884b7004a11fc656880088ff171c2e984b7004a0b441698b2711fe0e9c23f83e38c8619041f1447f8d3a21c2238c80908e2235c3c786690b0226ba23dc15115d111c616882d30d3a214422fc75b10e20fea229cc2d145e2dac23783e286eb21443ad887109360dd447743fb92160fa661688ff07c723bc5928b1e877b083c0fe43a790a2211434e8858866b226c448862314810b5e485828511de11bc2c2866e84b309640f1894e8497092c27d42cf801a1d1213bc1931a85039e62f889a812f124c504402584ee202416780e7012e009456487a7057a117a13bc02501ce025c15982b5014f1f9455387a6812f039c01282d7074e025c35184210cf208e4148861d014e09dc404864b119601541e28a330ff5025e16b80a7004a039c19a83bd1012025c465888b19fa1fea04bc64b0bf6036430f82911272232c1488b4114e222640dd873f012e005a1dec223077a0f8c0aa83e887c726dc15a87a0877b26dc23f43a787f600921cfcc3d05b90b5e053802501ce0b5c40486a3153a2c8216bc6a304ef0ad41f140a7804a039c06c8679058e0b3c16a880904ee029c16b861d07f60f1413c8c4305ba13a41cec9b1128e0df6131831e85af17ec181805505ae0df435187fb1682152433c83bd09d20e7a1bec5490bf6187c148825b056a1de414086a3157610244ba42d78cf20e9a053c0e7004a0b3c404827701b219e418182d7014e108413c829d187a0b746214279878a108430e865704b6251c27482dd04f2120c2b342d781ce0094167880905aa0b5c3fc833508f61fea19ac6a300490b5e13b82b50d462d041638679066a19e41be8c3484ef0b5433c8277073a0fec351823905221ff43fd82b50f1e0b540aa872f0fde0b5c221c53b083a039401e8b95117a2b8c4ee43fb8cf20c0c02a83a78d4600d21cec2b505aa09dc351839d1576088c55383a70ff21fec1f4c49317290e9e351801b05662b5c3ef439d8f3e1e3c3d0801b15b509de15a82770d4628dc1bec24115760c3213bc2b50476237c0f7c9b50f15029e02a80a7056a1ef43ce8147133e0acc3ed4025804a0e9a0e9c8cb1135057622c811d8b1615dc37f404b91962272012c11d004a1d8402585fd01ce036433c8079110e10ac1be85490ef2057440182d503a60f1430e827705ba13a40f783a11011074e012804b06fa01e444380e71682224c0e9839d1155074e21585fd0c36074c55a439d8bfa01e4443842b0a921de4401841505aa19e40ae833f07390df601284810f910096012811c84f3187c1e28a8f04b617f416e88e7171225dc04784470cc22fbc2fc84ed063905e63308b54823f1384288402588e2012c2fe80e701b210ac01285490ef209e430d81791012047c564837d078a0fec54785010f1d0df62a484e90c3617f4215877916820df40958ccd1772121438e802d07920c020bcc54909d210ac30d85fd0ef218fc33c81ef04ee05e41cf41ef968207bc1318261063d0e7e30d812b155e1c7432f854c84f3012c2fe8471085600942a4877901ce036416e827704f10df63c78ba90f3d0b6618182c484f3039c13c8c8d0ffe2ea4447427985aa177a13bc42b165d0096238842b0096039c06c8303004a202413c829d187a09da13ccac904ee150c1678055085618fc2fe8679180a2a7439487ad0f1609e45a083c508a60df213cc4e90a8617f4215861f0b922abc221837c84ef1bd454e87c4804b11c4215804b0606039c06c8279053a30f40128c8d14861f12012c4710856012c18180e701b209e414e8c3d0aaa0b7416a87ff180a009413b87cc84f310ac2fe86790c3e096c16c854309d230f40f78b410a4e09e419a41ef878a17e432f845109a607ba19ac4e90a86187c1cf42d985b2323453a87c485b3155416e825b0c3e10ac2fe80e7066a121422882770ace0b641f44567878a258427587f08aab14d42a087c485b30b5c16c8055180a1eb43e9872b0fae1f741208900866b0b7401287c516ba1e92012c2d90c7e00943dc87270f6a1e2c0a3830d066a1efc4e38b88866b0cd44fa402580aa18fc1208b5d1656009457881770f2a15fc2b78bd3143210e435c454f8c3a239a2a6c3c90c9d14060c9837c873b02e41ce44d18c1e1342265c055006911c602580e700aa029c2388055014e26d43de404b8096047633c83030d59012e02584810f92229408e842b01ce132c40482cf0c96093c2808803139e224c1e2861d11e1140621585ff026e29c445544cb88561d842ff84cb10060b5412685010f52273c44983c51a2e) (ReplayFast.packedGroup 6 0x274a038c8af014e200408780710cba2662087c85110e21d6c0a3813f0f4e0ac440482c908e101c61848801115e043c44d80a70592202442888710eb60c344278071121a0d32087c0a70f8e012c40088af021e0b640258801021e12dc18180d9110a0a7c16383e70c460ec419a824d00aa03740188273061a068411281df0a32065c4548c61114511ee0a3813f0f4e0ac44048471849e191448f82a5060e34bc334445f901222bc32289d30691114e0568988886b0ac4404840f85960b341dfc24f0c8a015448f830d048a016461686690dd2318c1df843f168e0a9c0bf81ea87f713342dd866e87f32144438875b06c2226c3f889d311450fa61668361923e34dc1864349832e228a182c9b705a60c344af8c6306c22c9217fc2b1014d09de236866e8167048442940a784ee1a5c05980a685b3262444842c1883a10d213bc2d9016702cc34b80b305fe012c06c82770fce1eb416087e10af209dc3f380d900960bfc05987ad05820e343f042c185221f6c31285490bb224e405086fc84ef02cc13b869d162e1f0213bc0b3058209dc2c0857d114909de0c9869d060a09da160cb1705fe02cc16083490d3a22741c6889686930a4434e862501b215242ec8939060b2c5c1f842c18166012c34e8b1710fd09de0258679162e23ca059c7e501661a641a441518a6a1712059c2ff04ee228c18182c1115e0a843f2858710e21d6c1328679016607f41868151060d09de13b87c681af18941e2841f094e184c06b42ff85fe1a5c17f87e50692200415a88090096043c1da42ff85fe0c1458b87cc860b0bfc0aa8309060a1f9c17f87d70fa61cac1decacd0e82213a182cb1705ff0bfc1de8679138219e465683050d3a1f7a182c69d116a1d3c4328845027e0b4418283e38b0219bc33483e3070207fa1dec04b1002226c08788af0fca1f1c438875b05fe015412680b30b0222d416886e10dc609dc4518ca504e622fc0fe43b1883e2dda1c6c53b12d109de025827711090d0e2c388c685ff354434e898f0fbd074e44580b91311043e44280ad01722244677841f121101d61e584ab0801012e012804b116201d42fd85fd116630fc4534075804a012c087804b004a01d41c687ca80eb0094025807503a6225467e8805081e12dc458885910f21d8c06c88ed115a0d0c4e041d38096009403a81d314ea1f2a0e9c2ff009600944588425096e0364148877903a6270217fc04b004a22c440282ff0d4622ca17fc0750d5602d4025802510b221e43b182fe83a701b44768c5113b6229c46888ac821f043c44f404b80ea012c34b869903a50d2658b889a82bf093412787ea809701d41a4815f00950e3603a8a7486930e3462f874f10ca211403a8348871b1a744288075061204fc18388710eb602ea1a4c309060e04fc05d43438f7628bc57c845d08de2c9418342ff90f60fea129c2f704fd043e03a88ca817723fc4858b24816708ec3f2407580ea02cc01280bb1382119c5ad825280eb01d401287ab0166009405d8075116627040aa810e84a701d401288b1004a02ec4e0841902aa009403a88790ec60ef2087c2bd131e1fa2059c075004a22c203ac0750d2e043a03ec09b107d01d603a8155068501d6428887100fa103c02a83b904a60ec406f80e505fe2024165824f061a2e1c1eb807501661b2c381838d0bb613940bf8ad3087e0a9a17fc349021d01f60878699021e0bfc03e815511350bfe20c82fe80fb0d0c438807d077b0c3410580e509060c3403a83e88687043c17fc6991135081e5ca803d05fd043e10380bb021e0d0a103c0bb077a081c0aa810f10060fe4012806d01760b1c18682410f9218cc06f43f98832081a087c0bb040e106405d83bd004a043c4d589c0821f0b4c1688025017621d43af820702aa2e2c1868075021d0fa60aa8025021d0ef605d88ae874f205416487fa86eb166c52742ff9096128a140c2c9100506360c68011194d081e44e815f8d3a22ba087c6c70e122b7c2518b9481cf119c08740bb804a02ec3b1887910b20fe401280bb103e015442c88790ec6039c1dc840f04a628bc1d384730f562d94105837481cf02ec01288950836009405d881f116221e43b180e704ca28bc23987ab02be1f2c1f48b6482bf207c12d806d058e0a444bc828101a21c2a073c0250176216443c8763100a0b4416983fa8177057c05d865d18be2194422874f07f2205205dc15f077a0ee4207805518be2194422874f04a60bfc0af847101ce01541de83b9081e094c62f874f108a21941f38265058e20541d38a2f040e11cc3d080bb0f820fa460140bb8c4a036414880bb12f2191c34a8095026620fc25782b106e207d205dc62501b20a444bc8647012a02ec41f87a1056208721dec15f18be2194422874f077a0fe616582cd07f50ef60af8c5f08e22024073888b0e9e21943128265058e0ef43e08d0307d21f7c46f83ec87d31604012899f1a4e054609f8151178d0ef612d829112f20a04068801682bf01540af863d0cba202416582cd049e2bbc34e845e82bf1a740af43b1881e0f9c5ec43a7945e11741f4415f80aa057c1dc840f04a628bc239845d10a21d6c43887a707d2082c165880905621f941bac5810779094e094873482bf1a7401284b7074e1d6c438815f0f8e09042a080410a1e0904186813f07f5057e16384b7066a224401283a7094e))) (q (q (ReplayFast.packedGroup 6 0x27c051871b032a0b14351869701062a020b9c189105e00d43d982030ee207c43c9898b14c205cc41a4189806a015427a819f0336062401a87b30a7e20dc34b8d531069062633c81d90112062425b8a6083b3029415e818996e620d201ac189006a06443e88193105e20cc2a384ba831320cc01a801100aa06440ec80a50306064c41782030a7606220ecc0a303b20b1201ac71b014200d441a82c5032e20bc0e9c579071900d6419871b006a065c1598807105e02843c9809f0ee2015439b8821150229845758149088500d6419871b0142067415f80a10f26027c3b88093011e2a045308697006a074c41582790fd9080e2ff883284030b8415182110d0507c605180a10ee21c6c5438195162505ce4af8173105a11b44c5866f0ee216040afc09f02be1f420b9cc2d00aa1cdc412882108561a7441b81770c7e28642c0837f08aa1f440ca871b0126027c04883e50ee2140c0b98a870bf2090c11785b508a223bc34182e3100d076634b86a301110626050871b032206240c387d10afa329427f8831064a04ac30d852316820f142108bef0bf21224242868d0d59074e39c8149083a089c5ca882b091a1084421417380da186c30f861d10621fb441580b9027d057e0ca871a828f10845f7413f8b4214dc0d588d281b71a04343820b119100d620984930c1a0f9c5a08671075232ec5ca88310282054c06d803507e5036e30d8737104217442ea843b0d02166c537837906fe036c1ac84f7008220bc4718a1c81b714b429d8c410a4100d62498413172a05243c98cbb1062186c0a981410ce20ea41f38b41096e183439b8821015a02e406d87ed006a0b1c556813f06f213a41ac853b105d00d633c8ba7006a028438d413f8d0e2ab42cd83790a4214b41ac412782922752089c0250fca1a943e8410d8c42147a06ec2f705da22cc012883481af049c35540d18d2a1a742574037806e0cac1ac40a790f622d416983e280a7014c34b8084812b0f7c57f4085810a014c34e87c102aa1f2404a88090e4e1ed43dc8146812b02143e48053012a1a743e0815504ca0a8439387b90cf2029c158878b08da0c24566810d02520fea04ac0850f92014c06b830301b21ebc14e869d0f82055404a8bc90f7d025606c85d90a5a02543e1882312d102561e284210cf201b461e8d1a810b014c06b80a70046021404a8b4101a2224c34e889d0cf201b40cb88a51196055414882c7022622ac4c480ad026209f2068c67900a601b4148869d0446036449c880901ba0342089c2910a8e06ec47285f50a4d03760aa8645049e0154186891f01ca11a422c802115de2c0c57e8b2481a3014c34e880907e2037204ac08500a6035c01182910cf201b421085d91ada239c5c480d10d2225e43a4867900a601b414885d91ada2e2434889790842239c06888090d3a025406e891f08da1c5206ecabb0f422114432874f01b9025633c806d052217646b68b890d2225e421083c5151e17fc51d8300810b014c06b8023052219e4036869d014e0c0c06c82a10cba096c17b82f50c8e23944bc8113056202540b98abb107e07c410082030b621ac40998a01095e0d9446d83b309e6076404241138cf201b414882f712f2191c2ff83c5071e0c5a011c13f022620240af821500460a7c3fd402385920ed401180b9016a224c430884108e1044e17f813f014e085455d81d3032e044c3c788030ffa11b450541138612081c209879f0226224a103c20701be02e444941d39576074c3fd42158d3a014a103c15501be039401180b9042a218442083bc827f014c33c869d040e20240af829f027d037606e8308853f055402a8b2706122bf416487ef0fe60d84401413f93822114432874f074e0c2409f8470822711b4186820b0e820b4c0898c2d0cde257c1c185791645081e33c805301ae108434e80a70562081c55d806d078a0b02103cabb13821fec42288650e9e0c143d0412197621002083c25f1495035e02588870f7a20f43a3885d00a6029c0fb81070522048443e80d702aa081a06bc04b01ad081e1038809081e0c22103c4530c8d0486029804b0f7a20f43a3885d0d3a21fc0aa8121028f0fa41844121852219e4036880905ee191c4bc80d10e49041e025888700961fdc41e874710ba257406bc67911e501c62bc888080a7014c34c889b1196029c029869900e20acc40482cb059a093c44d8891082601540aa87c710a221c43ad82bd0f4e065c451830d048a037c45e88bb11de193426e85db07d62e52038c6991136232c34c889b0566202457282cd059619e41f388710eb610740aa80e5137e116c103405380a622bc053885110e21d6c23d830900a7029c3e38053028e1e9c158845e80a7029c0fb88af00a6196c32c865d10120b2c16680710c7a012c442810710a221c43ad83f9077e2242029c05300e30c0c3574053814e1f1c03882650cf2035c02988910eb621c442888af1312037405b88df021b08c412282ea80a71d6c4388851115e035c06e8809096e0b1c02588850cf20f9c1e2841f094e0cd4483859b015a014a06ec2cd123e0c3423a84611649014e13281f70542065c457875b10e221444af8c2d1a0e19bc23a80dd0dfe1afc06f8053069e1702029c231048a0bac090810d0032014a06bc8af009622143d3885110e21d6c0fb80d7086a224206bc0d70562228c404810f8c8a) (ReplayFast.packedGroup 6 0x152404687550d2e1d842bc817511a21c920bac75d00c2016c014802b085e028c0ba40bb8eba0a6c007800d0e360094036870b066a1cf43a1801f176e1a5c39280bb0ec10e36007800d004a014c3854225869e08943a6803b0e521d74007800d002e0d9c1c1c69f0eba018c017802d0eca16cc65d8382870f16cc1db83838e7e1d62112c75d0d3e1d7430e803b0e520a5c007800d069e005c1b3806300c200bc016802900561d942d989cb0e7e023429a85a1075218d40ef82250b850d3e3ae800f001a0cdc1a6c71b004a0e0a19bc6a90eb9091e20a833501722ff201dc5410eba0cdc01d8761069a17fc6a982470ea90d360e2875d066a0994017800f001a1c9436c89310ea900ee007800d00761c6c012834e866f003c006803b0e3602342a0824112ca0cd20b3c0f302ce02a2167c69f0eb9091e2a18337125100ee3ae869f007505c620a8a0680770d9c1b2875d00c600bc016800f0b660e341c382470eb2186c29585430be61d540b882cf06362a3c3a684150d5200ea18dc6350eb900ee19a800f0eb205c416787650c1e018c030805b0e7a1d0c00f800d002e12c41a6874d0172124c5ac8097142e0b9c1578761149a00ec54b41718eba1d940308029001e00ac0068171002e12c41d4834d0e9a124c208831b085e1c9455584c70dfa119415c87608637003c006875d005600a40b8801705320cd430780f30402059c3b087150c7e15e42368666848f091c1db8720848f1d943ae833500c6018402d800f001a2dd43a6831b08421094392801716a626541238a1686370cd45ba874d0eca06ac017802b07fe123418d438780c60d9c2d9838d0eca0d943ae833500c200bc016800f0056149404683b7059e2dd41da874d0eaa18741c386a913950e1e3ae833516ea1d3430e804100c200bc007802b001a1024212801709620ea4203838715fd0ede3b2875d00c200bc014800f005600340b88017096232ec37b874c876b05a419a438d805e00b429685370a4a1d621b0c52d0eba00bc01685390a7e1d643aa861b17250d5e1d685c2869b00bc016802b13d50cd639883350eba0d34352800f001a1c6c012834d001e00341a7c70b0d2e1d721a6c76106ae1ce41a7874d06c21d7439c8731005600b413e82f30eca0b1c1a68645001e00343548941002d0d86398828d0eb90d5e3ae800f001a00943858357059e0d3c3a68085001e0b3c1b08751004a00341c1c69d0e150d86209898086af1d841a6800f001a00943ae870b0d3a005c031806100b6003c00689f7184e1c5405188f4869f0d343b086450e6200bc007800d069e1c941ab871b00961c84012870b169a1d44253892286af0154398802f005a00ac3ae828d050609f42fb82c705e6101c5a58764869f00bc01588e708421d721a6c73100c6018402d8a17069a00ac01686770eca003c006825b050e0bb4012871a869b1cc419ac61f0eb9091e1568714847304cc023408d9152023444c86a90d3a0d82039c07306ad02ee5c780bb0705036e1d4881b0ce2124c23584cf029a04f453780db0b85085616682cb048e247a046c08d1151043e2328417145d02360468883021e105c02a84b704020e32087c08d11061e0c02588310d4a1412046c08d021e22a41de8819096e015405187a5077e08063528214821f10743c1408d9152043c1de8819066a20c4046869f0f06223c210824f096e01543ac88ad0c960804576834d0f8a2a3414b84a90472274c455434d95161bac533408d877a206419a88311152028c04687a4866b223c01288ad066a028c3d2814f061a09043e28af70ab60b243ff43358f0608d419a410f877a20641a788a1069a043c455434d915212dc02a834d0f4a1a941db82150f050d360518783076a08d41a6434f877a20641a7878307c61e94050871707d222ac15d8831136a0d321f4c64516d206543f143e38f0622a404683b6877f27dc455434f91520ef440c80a30f4a0d3c3e2808d1a9a20c2046c9f701190d3e454842f09ea071414d834f18a212a441886a500da1ffc45582df1a010ef61de87e307c622ac1df8783162e09bc41882ad0f490f8e1df8783077a1f8c157883102aa267c1a643bf877a1f8c05187a5115209bc45584b700aa1a5c1578088877b0ac43d283bd056622ac23687171416065445043bd85621e9404f878305560ede4188b5d06990ed615d8830840b08140ce43b183ce07f21d3c24f054d0e3e23284c6871b2f6c4554383985a23fc4858c4486ff119c4eb4361915a0094418434f91520d3c14d842f18a10d3e454802500d90d36012805311590cd6029878282bb19ac0ae8668865720d42c08177106d031e1e680c7080509be2368a248297192c152894f01ee03e442d40c184e609bc09280c0802b30b44af836911de2c940a5401386e60054009831d06420f92182c60d16790c062fb83b7140a0a0a17fc4291a1217dc3db42f58b4606a428b42e385be0e82170c64b16610b6614980cd0c8d0b062ca858f14fd0846351869704210a8e01e86b4853f14e46034279806a0842129c0351051085634b80888423132c41b420b89261e5a0bcc65f02f1081e121822f11dd080e32f85f883e3004405241d98c4a094a0cdc11b0621048e17182a502461a120c4c24504621b6a08fc59d023d05ce012888900961e22041c4290c3a21ba01ac833031220bc01a805502e6)) (q (ReplayFast.packedGroup 6 0x33cc26943738fbe22d441687df11360dbe474836d980a0c721b1c2dd0bf10d86239866e869f009444f833b838a014a0a5c25902950cd61fc810b04ba17e218ec31d11350c8e166813b06110b8602a82e086430a3c281431d93820094638431b91aa0b7c6a342fd815e1f0217cca7505a60b4400a42e38c3a10842ec8d6d11cd0b3e1e283e90bf1003600682e284d700341d04139801a04e2104c00d04110206006808080cf00340334247801a28f2105c00d151908060068b7882eb003422840d5801a2c1a05dc00d10750296006831c811b00341b64085801a0dba03ac00d064101a6006836280c7003450d4061801a0bf202dc00d05f100be0068068805b060c0e1402b852610a4299401f8c6a11ea00bc04b0e4a005c3a4860301b20094385802b0912029200bc66500961c9439d80250e160214017802d001a00bc012870b00961c9439d85ff00da0364190832306c60db41b7831f0026029422a8485002e055448f84e3062e037c38e801f01721c62017c00d004a1c2c02587250e7617fc03680d906420c8c1b1836d06de0c7c2048013014a1154242801708261c6448f8bcf062e138a015c00d06c60db41b7873b00561c6c02580530e4a004c204802d8856260400b402b81b21aea014c62b0f6e03342138bca803f0354201400f88e62562006c00d001e1d7400f81c5005a1d141c6871b005200ac1c34029863600a2016c00f001a0d3c00b801f0eba00a41d4808d0a921c3c296806300c2016c0168409085210bc38c8a0311e900b600f875d0536003c00680290a921c3c046834f00c6018402d802b0e160b3c34b81750e922ccc47a402b801e00343ae808d069e005c030802f005619e465d850d0e3100a6007800d00ea007c01680290eba0a5c0ef82490dfa0d3c00b82cf0e16023435287490b0230aa03ac01f038a003c006834f00ea005a046c01f038a003c006834f002e1d74031802f005a0ef41f1845f0706158c2d982cf00eb1c6c05d838d0e8900ee5ac8d46803f0cd4007800d003e082c38c8615069e005c3ae803b0e921a9410082470e8900ee00f800f001a082c38c875d0bfe0d3c00b803b066a00bc01680750e361a7c385860f0c7e32ec24983e3011a0d8419d85790cce1154340859b07160edc31a88f684171d74017802b0842153a03ac00f001a1c0400f8241061a003c006834f002e053c0aa871501461d1200fc00f001a1c043ae803b00c6018402d88f50672082c38d80250e161a5c00f87190772003c0068749069e005c232841707ad007e007800d0e36012c3a2875d004a01b4385803b005e00b4015842900ea0ffc1b9848d0aa2007c135420b869e1d74030802f001e00ac006869f0d4a1c2c3a4820b0e8a12b438c84290a1b18744e544ad801e00341a7801708ca105c1dc8cbb11860d82105c00f001a1d7434f870b0d4a1d241a7801708ca0cd41d4841700c200bc0158a0d04161c3c1b087190c3a131c4e5848d0c6a101c57f856b1855007e007800d069e005c1d484170e7a1d0c00f8b95098e1bbc2564509882a03821b0c755011b0d84046410d821a02321cec39d01191346268808c8a0b32e4046410982120232281c8e50119140655a808c89f7339404644f393260232278c9b1011904ae095808c89df142428644e98a1221aa272cb3f0119137628f808c89af289c04644d392220232266c6d9011904e609c808c8997142460944bb901e02321f7c50907dd10f621e808c895724a4046426b84d60232254c5c901190206040808c890f121c04644a399f6023224dc90301190e6e1cd808c835b14240d64137826e0232241c8730119120642b808c88ff3034046401b8036023223dcaaf011911c6399808c88bf1cfc0464453987a0232228c80d0119110e28a808c886b2a64046440f92b602320dfc1bf011906e60dc808c837b06f404643fb8b5a02321fcc4f1011906ee0dd808c87e3150c04643eb8c4202321f4c62701190f8e30d808c877f151404643bd8a8e02320e1c50903850ede295808c8717149404643898a4602321c1c52701190d36290808c866f13bc04642dd89d20232112c5090a95059e28482dc807700ec3ae800f001a0d3419b803b82ce003c006801700760e241c5875d00c6018402d822511ea17fc0a3874d0706091a1dac23713dd091e007800d0e360e3402082468707003c006801702ce0cd43ae805b00c6018411288f50bfe00ec1c58389028e1d3405c841d06ce0e0c52e872887070e0c3ae43878d3e1c2a1b0c75d005e00b430d867c844b00ec2b5822513521d52112c00f001a005c0b3841d007616445ed876082cf003c006801706ca1d7419a8265005e1c841128729076a1c941b0816708521d341db8755059e1b641c343b7877200ec1db87610b2e29cc39643b7882e218a0b3c7210eba003c0068017044a1ca41da8361053200a4015816686c3003c006871b06c200ec2b58c16876b0894394800f001a005c01d838907161d742ff81470e9a028c38a83b51a9a1c6a1dac3350c2a1d74007800d002e1a7c10087650d1e1d82112c3650eba018c030805b0536089447a839b02ea0b3c1c3c3b7011908963ae836706ca018c017802d044a0e1c1678225801e003400b803b0eba15ac05d85470a920234468875480771d74007800d00761ca41a78017044a1c6c012870b071a1c8414d80bb0a8e) (q (ReplayFast.packedGroup 6 0x5c17542ef85160a0c5da82ef00590fe627d81bb0dae2d02108c6a504210fde5da80c505290dfe20d83a906fd0fb65758aed07520d441ac803f0dd508ae2d1822b0b850ede223844b07c909ae307826a803f1a7c00f41238c96048a0bec11b02f90ece3088d3e85eb14dc17a43a78a822d9a1d0c60d12290a8e20e82a286df0a6c1b7439f896e1ab21cbc4b709150e5625b83b2872712dc2584391896e12ba0b7c4b70965003e0b7800e82c7058c007438f883e003a1b9c427001d0db626a800e86af129c0074353885a003a1a7c431001d0cd634c800e86471aa400742f98d42003a111c425001d07d6215800e82ab1a7400740238d4e003a00bc871072a0e5c02a8323002e21d41a9832300461ddc0aa800e8047008c0fa41658d46005a011c22300461ee40b2837308a60cd2111c29305321fcc412802510f2088c43a869d001e008c3dc8241072e0e442e08d4d14ee16043cc880905621f5a111c299104a009434b8878804707d40e2866504460a6c14b82910eee2094012802310f1088e0b2805505f21ddc191800f0446217420c834e84470c8c1de83e3072a0e4c68e85d910c2088c1fb80ad01721fcc0dd82830bea0e0a1a7c323069e003a17cc16507c60e541c8839b10ba0be44348c5109e610241b642f982ca0e6c42e8323141a003a0b2c871072a0e5c02a82f906ae0e3c3dc829b02ca21a42a4839f06a620921cfc871004a0dcc0368926871f0e3c43c82f900aa12f21c7c871071e1a7c412438f90e20e5c34e8bf1001d0dce1ca8391081210bc218885d06db0e3c007416580aa05921abc7770646003c1ab8155904a05541ca8391083a133a1abc2f900aa21c41ca839706a71a7c6558878869f0e541c8838e864721c434e86a9064621e219acd5510d10c8e012882482cb136c298816485f321c40fac87503ea0a86351800e84f3059c62141f590e221d425b80178d4a1a5c00b4165872612d2044c3bd07e21f2c6aa88a6802f07d413c802511660594458806d00aa02240b9800f0f12055417c8323078a108433a82a1002e10740478c1508010c8e01288b10f12055444a8413177e201400d898685f309e4012805501121e2417c800e863b0d3423d856109550be601288b31162055415e8c8706190a8601288b100da17fc0aa84f1066a266c4044165801e09e402a8089004a1e240aa81f5131e0094458800f0f120554642830d004a09043e589bd001e1e2429a8ae30a6a08c4122841d02aa037c5ca89d51196049421c8165136507d633286ac80f33554459405985be1342007c059105a003c1b6831d00aa016441681f50f822194422874f0c8a093c4e98897185a19ac334857f1136150403c869f113e168457586b9024610e41038357165907ae20a8c1880f307d43e085410ad601e430282dd07c60fc42558117064a1dfc0208a87039a16ec0d08353067a0e0a08bc299176d016618e81f50f82045c40a82a11a060c343a7884510ca29d416682cb0c8a093c4e98055020a01e41e9800f03ee30b433586690afe11dc21f843b0a82176c1d3817f03d61b9c37484e700b201ec5b3850b0b850a8618e8117102a07d43e08865108a1d3c3d081bd95f60c8c00a4117822e1fec0fa8d0300f21f04432874f0542226c30f8025113e01540de87a114ea0c345ae823f02361dfc175842f05260b641098217176e222c294852d112e1b04229411790ca21143a781f50f820c7417c87a1001e29dc5f2407983ea1f04007831d10ca21143a78117102a0d3c416807905f20fb203cc34f105a0c7444d805510fe012c3bf81f51a0601e444f8117102a219442287fb05260b64323888b015a242c47f8c2d0d6e1c241cf837306190e7e1a7882d03ea29d43e043738772046c250840d07e50d3e08b88150556003a03cc117102a21fc0078079069d045e18e864510fe07d446b83731a060c7443f839f11fe045a1cfc31d10fe117448f4117863a21fc32288d706e607d43e08865108a1d3c2a08c2d049e191437f811715f60c344f286ca86e7003c0fb8b6310590db6155881483eb07d41b686790b9a226a1b6c36d113d0dbe2a4861f085e249a1b6c31d001e2dcc63f434f855620b20fac89b03ea0154181834f0efe022433c831d053601b45db852d0a92354c44b41f5863a21fc1b681f506c21e821b6cc8106390bf614782d5818a191a107c25f1a7507d61a7877f001e064448741bd8562003a03ec10b19b9003e44d87df06da003c3fd820f05aa225c44f802b063a1f7c2c082930c3e0364432874f00fa21fc34f8bb7105a14b42a483f104761f045ea81a903a229d44cf816b007e0bac09d819a80570a4c214839f005501f61e9889f05aa225c18e87df0b02083c00787fb052619a45a0888b0bfa0c74322881504b607640d082fd05ba0fc422181bf037a0c5c0fa807c85fb14d419f8c3a85af096c0ec42d58fbe14ec35e831c841f083c3ef421f936a014a007c7df001e083e44d877f063a16040bb82fd069e23a4416400f9136036418e87df0b020dcc43288450e9e003c3e0823703fa07fc0bb820f0b9a0b4c17c821f133d003e18e87df0b020dcc43288450e9e0dbc16a823b05a60b44036800f112e32941cd887f03fe0c3403782d6801f08ec18e829b01b21604432874f0a9231445db840910fe003c42f81fe86df1f7c1b7882c871b0a6c1cd838788a6) (ReplayFast.packedGroup 6 0xa2404087e504fa0adc0f8860681030a241a188a3010a0bb4040408592da2022040c27d011e0daa03ec2c705e62ac44584075819e1cea008c00f00221e12030c00f0f0a0184008c011106501863e3828919aa1f1c007807500c21f9403e880905e622c432582c7114614ec2be875b10a2093c0b68259054a2b8c27f82bb06520cc427887a680eb0a241fc836a80c30a240dd8cd1051206ec0858cd9157d010e0858939168213ec0ce4011804a014c458400f8f8e010c00787c7002601840088827057d01863e3800f00260dac3f288a3057e29cc4f6404399b2004c419802511620a3c16a8cdf03b100be2b88450801f1f1c01780131066009445880290e76097c4268043104e1e9c09c8b6d001d00be0088cce801f02040078163051e00bc0db8191004a01d432a806111621c2c30f820e81030a3c040802500ea03cc1a788b119b2213203ac0c5032201d439d408181020d3c14780251162189404281bb041e333a042c34f004a22c4312828f032200a40cb88a30e7604c41074081851e020406281910e760a3c0408025018a064403ac1550e15018e21d8c5a80530a3c01480cd0c562464031816703761b5c18f4063810a00a403a84230852102403380630c560334203848d012602742e5409380520334315807508520a3c48c873a810b00a4147862b019a24642fb85e10bde0f3406a4075851e00a431580cd123202143db80c700e90216014828f010a35bc0ed4085886600a2033c0670052033414783730866076c0db81bb010200bc09a8167147d0206021800f01e5019e01480cd051e18ac08389190a3a10a439d406380520a3c31580cd1232004c38d801300520a3c36b81bb079a059c3db8429106500a60338891077a00a44468063194a1f72031c19100c61894147871903ae083a033c029111a018c312828f00ce136c2988891176e25ec43e40679682103c0848890805300a440980630cf20a3c448836f09ca21f434b8c27112500a60318625051e0bdc17e802880c7004c4158025112900a64bc8718802702041478167002609ec066862b094a244c0ea891910120824079840908520dcc428875b110a209c66c873b01c61e9c17d82470126155c16382f100aa093c23388b100d600a4246864b086e0a9434583dd01ee169c2d4832708a1004e040828f00c603140648067002603bc042806300260314040834f0d3e02a40c981750e3102a6031801301021a7c1f7834f085e102405680a9186e0d1a054c0130102331c5e1888c8027004c074806280270a3c03180c900ce03140408013010b1cec0ee8936802703c414780630192019c062808101b2187c628869f0506075c688801301460aec19081910449004e34f861f051e314403180c5010202a42ff86a5002606441bd808518c222ca042ccbb18c2224a009c085011a01a41cb80128507187c1478937176e0c8405440f181e2018a112c37b18c202ac4f3888683bb1cec0c9822481e303140408023064622bc39d8c6101e1018e147891304120754079828f0102077466c889105f622c4141806304fa06843ab88a30046065c457814b980a1f92031c1dd11220a0c1a9888507720a3c66c82fb11621d6c428840901020b1c03182ed00d6202448b88a3032e064c3f28827049e1e9c62b814a850707741478cd905f622c44488cbb01010776204842f03ba0d3a0eac28f03aa010c031827c83bb1a7c147861f1232020419082830342077443e834799762222141c28304be02a20eec28f0c3e24cc40489190102077444a8757114e059427e88b283bb0204190820508ce192c51581dc86431a2465d88b8840b13bc3d541dd88ce187c04080d90e3222540488535068d05d665d870a82731c4444240818102010c0ee84bb02e90206040813882db20244578d0702d504e618783208103020402e85f704be097409c80cd087a0bcc5f1808d005104e608585f50376128c12f825d010205b402f848702720814511808500d216cc1ca82f8810302041de828f02ea018c12f829486f7229440b896d0fc10dde1bd837706a10f261e480748a2307dc162450f8f2e11943c342678342099c5e2838a82b3036c0ac8b948a1b110c532450b82ca22ca118c231183901f614481bb00f9140e1f882dd0711091e3158063145a091a27ec4e5010626e444a44e580da0d3c62841b58b4227240da879b0a2d121e24380c509c913ce0fb82be823b04745eb44f181f203ec25844e7859a2e32271c2dd00b113564a480fd02d51346126805504e512f64b384fc896f088c5a044b58bfa01b42fc44b3804a31d21a3c05516da0f5c3be85d50532168428982e114e206844c68346837b00941084017802e06f20a5c0170295057600b815c81b7005c06d4215802e08520c4c0170311081e00b82068337005c0cd4015802e0052053c017014d047600b811c8963005c462424b802e092a01cc01700710c4600b8310895f005c2c944ad802e27fa0acc01702b1129e00b86da8943005c55b448b802e2a92244c0171621121600b8bec80a3005c028447b802e311207ec01701f90ba600b82e88633005c18c4477802e2bca228c01711dd112e00b8476888f005c573435f802e0d7a221c0170d6d10ee00b86c88873005c37f4431802e1b2a216c0170d8d10ae00b86c2884f005c4f04425802e1be220fc0170d89106600b8c6285d7))))) (q (q (q (ReplayFast.packedGroup 6 0xac649f88a681171914127805509ce2bec5f5891f02d6107c218846908b210e42a984e10ab20ac42ed808b054d0ade119800303a10ace3c3804b110d0ac629c8bb285572dc417087f8844b08943b341f796a620220b6c1f702d90a3e0fb8c8280230b04008428383ee2e1213dc1f70b3109261248010833f07dc0cf427597560042139c4830705035e09480d683230644008425f85921b4a11cc88101461e8a110c7850d2e1a9411c41c38442070a12ac57d142509460cb8768848f084c17542398f1200943b8423185421e120a5c62b0295089611287690ee22e7c11d8196844b35343b8421d946a239a10dc5e50bd6179c1f182cf112108362e2820d0b790856453820f804a20ba101c2bd002106560ca8010823b209c3d340218562004200cc9f10239000e0018233060e085c5dd400384662fac0128307061a050c010842b11f6000c2568b9f13e200641758203023b0574321811d08f5080e21588fb00120d6c028893a80330154322824f0405000e01080030002006449d89f10429080e57782148257187403680251055010e2d082371775006e1d483e7168204ac2498411052e006c40184c708ce1ea447c850e8037010c00d81f386461a7c65d88b28087010c30882ad01320c8c34f88b30b42192c5b7404380260f9c15b8042832f065c00841f19ada1762029c0530ed10776270855e83b7125408d84ce80e701ec03941d784aa0b7c4a741d587f206ec23f41d387be18d41f182dd003e0d34100856509d506de16e831c836715841a6419d8b3602de16e83f1016d0666155801082df01740b7816184ea0e4a02ec05d02c208e2045c08b0785063e159801082eb0adc008416d843a07cc10d838882c71e8c0e987a90d4a1e9a0abc2b90021052e1c788d8827315d42c4843a826b12445ef40c3842e030a098cab3105504be11e8952825b0aec01a4113801e200202cc64b00b104261d685c4820f113c097839081e70f141f488f081e31b8c20f40d389da09842fc40b787d60d32054c6810d060b9c24f40758cea01d2040cb0505d501f61c78bee80c3042c03040758c020d8a030c3370405004603e87e701021f94008869f00ea1fa4347878c8023018400840938a6e101203ac31301a6004404080d90fca01d43d680b70fb6024c13c80a88127034c3e680b70fb61f942ff80810d3e1fa4280842101261f7203ac7e50d3e1fa40e2807501e2187408340f18fca034c3e687e901e21f6c0e280f3020f034c04087e51a42135a079c24d00aa108422981ab02ce330c13940f181a61f34008807d0fce02043958c771509038e1f8843481a70044069806180c21f42069c07d0fce02dc3ed80d303a61f82069c7e50bfe0a3434f861f0102038c054816708420f142ec88e71712034c1c9844d076e1124100847c81c70a341f88d1d09f603ca05bc07d0fce020462f801081272d641cc407580fa1f9c6aa87e080d70fc4255406180c226d43d6405b882a0cfc0c783f5076610ec05b8c5a80231f94008809300ea1f6c3b5805b0f5a1f9407187d105321a7c03587e1070e1f4434f87e908ca1f4c39585a1185615fc2b784170752131c6148bba80d7024c03a806a81c71f943b5805b0f5a01d43ed80930cca0c0c1cf80f10f9a28343f0802b16821f742a080e307e203ce254819881e31f94012806d01261994181839f0ed6016c3d6824100ea1f6c2328a7714ea2024163865d01df105c1d48bbb06ea131a071c0750fb6105c1d487e708ca131c24784950ed6016c3d687d30e56038c3e840cf882e0ea4232833f098e123c1a8866f064e15bc067843881c72c4c19f8417075211941a8866f137e0c9c2b78157183a114203ac76b00ea024a067c3a90462104425689be81271f943f38113190901d6051878d0fca016c3d680750fa21a7c191868f0fd101d63f280250fd235340aa405b8fca016c2a487e100ea1fa434f8155190a1a5c50687db01460b1203ac0930fca016c2a487e11ada00943e883230b42182c690861d08521a943f38a0d0c7e30043ed405b8fca01d43f2829b0102024c3f3805b019e1f4407187db0bb202a2071c69f0fd2119452640cf8fce016c3f2829b010200940368bb700d728343ed405b8fc2024c3f2808100b601b401287d1010602a202dc7e701261f9404184cb0fba17f414d80810fa61cac5db89270fb6230423283b9067e02a43e8826d14220ea429a84c7091a12541a88325065e0c9c337856b0ade1064283842509b217b412882310b86176c531859b0c8a01ac34a805b101102a634f8d210fd1024e3f2807d0102024c3f083e3077a0a6c493839b0fb610245ed87e681271f941cd87db010201f450687e681031f94008c1550646004203ec7e500eb1a5c08987e880c3009419d87e880231fa401287d0801f1f1c007801100c2024c03a805d157a0a2403e40758f8e004404080610c4a06cc0db828900e9024e14482f301c501f666c82fa80c31f1c0308011012622bc15c8093115e22c4011807d0fca32944518289015218ac062ccbb112102a664d836a812722c404982ab0295024e40488b10c9625b44e983490fc9023e0b5880881031f1c0088061001e0204457807d011e3364144827d015a1e1413f8247112218944588023025a104c182408f80fa0a2402e827d191218ac55e407d85da01f440440818f8e0044030800f061e) (ReplayFast.packedGroup 6 0x16c0448117071a045208bc0890cca0e7c14c87bd1aaa220422980890f7a016c332839f0532059c65d887d0c3a017405680cd027e1fda044c05b01122862053c1f117110226236814680b7016c29a808880b7022402d853b114d016e02d8889023222c40ea838d0f11016e08c81171166022429688b100b621643b1853b0a6a229c1cd8789032e029c41b8323052e10742ec81251129046604485410f95022645881191112073c0448409085e10843c4889502c622cc02d80b9025a2e6c03e412d80b604b415a89d1103d058e02d88590ec6049605c83a9049a13444e782a3185a3124687821303b6114208bc665042d022610b81cf01120c0c332839e8113046444488b10bfe01b441b8a81116602243e582970a02314463088a68113073c4588089150222cc6aa88a7038a1e2402d8265022e297c2664117916204644448089150222cc3c481c51aaa229c02d826504f2058a044c11911120864458806d10de1f2c0a381cf02322224458806d00b61d8c0b988b30752353441b8117011206ac46a8b9d0dde0e9c09289f705d105ce0e78d4d02e5086645388b11aa6142a0e7c8b100b621643b182190b9a073c117c01500f9073e45885cd0232086442c8105045e207c010823b039d029e11d80a6845f046444488b10b9a086402d88590ec6191416480a3123e1aac3c480b512860c1c0b5843f083108664e088b0823322c410c89c11162086408c85cc831305d403e41198432075402d88590ec6046400ac87b002a04ec1698308823301f402d822f03120b4c08c86aa845f0c0c02d830d061208ec12f8aa88313016c43d807d06061d8c0c48345060e171412f85811551087618881d08433043c10bc50b1161082615d8b6d00f907d6239821883ab012c41b88b10d4a23a462f88b282e720dc35288b0810f08240434079804201f202dc05b02e60e7c0b988b300b601e43e5880500261e2420e83a903aa2fdc03e41d582ea05cc459805b12da09bc15e41af855a01f20b9c66500f22014285800e828f028c03e41378512075202dc05b054222c2033c2b500f9016e45888b300b61e2403c87cb100a0a4427288a718c2019c1f3834f1682120202dc0790f962014148806d11660364191883702e617fc0fa81370c7631444ed88a709b607d403685ff0c7614b402a8859035e19a432084f70cde0c94194845500b6051c44a41ef857601f20e7c58116d2190c32081ff0cde0e04225407983de01e44da878880f3073c10b8079114e01f40ca868880f3073c10b807d040601e210bc1cf03de20142a0807d046629b416381cb034222c4036829304fe097434441ef9162073c03e883702ea25f44598581106e05ac63c40cf846e160406741cf9162073c4598a81116235344e041cf900a22c402a88590ec6355445381ef08da11cc44481f50b9a09042a08017047e29d41868b5d02361e241758293039d07be2a0880511623554453805510b21d8c33781ef0606090400b823f14ea0c345ae811b0f120bac149826d039f084c10b8453039e170c1a5851683df22c42c088370332247c04c41d382360baa088c4110221013e11b804e836f080c03e4163912a2d0415c84cc819f150450f407d8f4e01f43d486a50d2e033a086c15503ea12dc26940cf8f5600943c9407d8cca01f415f87a280fb01f40b1878b021a06dc06787ab004a1e4c0e9879f0c3a10a40b3832300ba02b409f80cd0f1d017620183ff079601741c941d3821a033c3d583e7004a1e4c2778322819f058c3c5810d00fa1e5439181550d3e1e4c06780bd0f1e022c3c889ad05ad033e0b1878b0d3e1e4c0db8155021a14dc3ca8723019e1e7c01581ee836f06dc34f81d306450816117847683a70434162879d02ce081430e84210439043603e845307e20f8c0b1878b021a2edc1a78cf3070e02dc34f859b17e21e4a086c767021a06de3c980250f560bc40aa410d8bfa0b741f8807d08a604341f1869f05ca1e7468e81d3036d0b9662f8322821b0f8c03e816309ba33cc68e87670f3a012c172869f0f2501f60b1878b00fa0a6414987930f1e043453b8098821b01f414c879302c61e2c149878f017a01f414c8793004a1eac32e8697057e1e8c3d4863702aa0a4c0b1878b05ba150415b810d032a2d0418f83cd04c612d20f7c0bd0f1d01f63b3807d051a1e4c0b181ee85e31d9c3c98163046a1e2a15fc1630f1635543d4407d80fa058c34f829c80fb1d9c0b1878b0f5600943c9828d0f1e258c3d580250f260a343b3807d057e1e72172c767057f1eac012879302c61e2c54182bf0f4501f63d580250f260a343c7876702c61e2c2a0804105e21e8c03e87a90f46058c3c583b502ad01f60b1878b008217fc3ca87230af20b9454381cd0486293422a84ff00821e54192833100fa109c284879e85cb0934172857900820ea420e8a4d08b211a437d8a5085e31eac012879302c61e2c15fc4cd14be0c8a0b1c2f102c61e4c17982bf0f46146c0b18793004a1eac19d8767032228c2179c2bf0f46058c3c982f1004a1eac3ce8a0d0d2e1ea2178c1630f2600940aa87aa82c70afc0b142c598be1d9a15fc549032e0afc3c980250f5601b419d8767053613945db86970f3a1ea4160c46514490afe15f86a50f510afe34f87ab180a065a030c37107a2018215ec81f055a1eaa15cc80516ea1f2a00cc4ad0031)) (q (ReplayFast.packedGroup 6 0x1d0400c84310286009400082d105a61d0411d8b9f061a10c4215814311f624ec002804d003a0f741ed84c5077604fc2574005885623ec49d814d00a20d740f6400185a20b4c20f86cf049a08ec5cf805500960004003814d02f607940bf84d10182069c20585db07aa001451c414d83fa07ec2c180508287122c261813f8ae217042ae81fc801322d4164880904762e7c03e82b505822152002c009000a1104328842d0886118c1d5412589ce1d0411d8307059610c422b8463091615c40924119910a01c601288f3004a016c30c80710bfa046409f87bd048205343bd814307e2353403e8541075200844048a770fee00ac4608434829b04fc11a87bc828704640a68d2500fa04fc3de883d0e8e050a0a6c13f1a9a1ef20a1c08b04e904fe08c819700e1046601281191ab104ae2cd8ab88233046406787bc824b0c340a18beb15f60ec422841198b020c0c147802500b61864038833b0ef621bc67983a90b8a170429a819c80e3220408c888700e214ec08c8969110d046644280ef804a03a634b805a818f0d5c02d40a785ae0a0c41f409d88f608b4228408799e2202203dc2df04d5017e159883480af19943ad885109ea20cc683816b1012017c45a823b0b1a2da425e82d305a20c34321864106f2015c228405f90661d6c4288021045d01760f181e70961010e021878680af01bc0ff404384761dcc183830d023616040128c2d0cde23fc485836108860d7c23286df0e26056c02b8ceb00f605442d5401b84c6098439d801b00630554006401b84c6098443b82ad0e3600c4380801b08ca28343878a25032d00c613082630e7621dc2f885eb00620904006846514ea0b1c077403184c2098c00dc2b50e9100460128832801b00341e9805b004a0844021801100362834006401b801a0044539805b00860034008805d0036017c0188d6d006a1874041c0c703221d2202fc429006900c60128835053209240f988930c3a18ec2f08031097e077a018c16701d2100a00dc025106a0a641de801b082e0ea4196853b112610a402f803106b1017e124819103be06e4043874880bb1f2442a875f0086016c006801100ba200c0b4808280bb010c02d800d00221d7c42a87c90a7a0cb420b83a906a20cf401288350532015430f805f006a10a4066805c80bf0ea41ac803f004a03640cc880907da2bac576805e810714f420b832d07520d6401f8351010616942cf808908621bac24586708113015406b817d1729020e29e8417065a0ea41ac805513522eec09a856d0af6071c10382e70cfd017e24981588087016c0128043064620d2021c05b16e6004602f800d002210a4136834f0106010c104888c808709b41a7805b001a0a641e983870086055a041c00d002210a41368299069e0f4c02d8083070e255401a408380220d3c158800c80bf0034008834f00be0594158405f869e016c006826d053210a41e983870b420224009819700be0abc404864b0555017e1a784291976224c2c08b56808f2d4c271402d833205d44048a4900f90046006808300b618fc33283d3004a00b402382150bfa0fc419588d700fa017c008806b032a0274052405f85ba0d9423c4047814e0c8a016c05b0106029c012802d064620ba016c1670cca003402d8025024a1034191812b105621bc1958047005a0db451f40478f6618fc08c402d852621bc0b380cd05fe011c02f802c824b016c0b3863f004a049430f832302561fb409f87b316d2065a09fc33f012504c65a9812d873201f2092c32310de016c31f8665001a00943d9832b024a20ac096811982321fb2096c63f138e28fa092c0250f6614d4305833f01261fb414981b48127182c049411991ae2d4c08bc07d0042201a065c68f0311029e02d800d12aa020a044ccbb0f7d020e041800d07a606f402d408380b6009441a88a50646016c0128835053200341e9838702ce036465d88930c3a020c02e87c9015a02ac09f8802806b32ec449400d814e028c044811700b6029c2178035038a009441a8323019613d4096829902de015406c807d0232202409283e70c3a0f1420080ab001a200a092c8550ebe14fc02a80db1125046601a805b004a022408b88350646032c555819881b7104406d4117819613d40538035038a016c08b81190d4a2edc1508b831556080c092818f02bd049603e80250fda126c415818f100e192c2088493004a0ea439b8821024a15ec338845b029a133c09e8a6f16e104961d4853f00aa19c4012820d0e6e2084235845b031e2944576880682330a8402d8025006a029c21780cb022e0a6414987ed02320ea429f813104aa063a08bc3e305421a9408b40cb814e049435280a7085e00d4044812506460a64096805b114a114c65d8167112618741e28b8911ce031c3db80cb072611343a4880301a607da0afc2a1085e0094098c80705be192c0798130814f0224259805a806b022402d802518ea016c01280350d4a02243e4839b053210bc044812d064607cc449808305c6029c0658160825b17ec2ff88868113016c0128089085e20a41a782990852331c65d838711022dcc02d408980b60094044882900b600940968b73105d04b602d80250cca0cac0af412580b6009401a408981120c8a08cc167197604fc661882a822f32ec0954115980a0662044c05b0112045c08a8c6119762204041887c822b) (ReplayFast.packedGroup 6 0x13404d4001800a01443e4882304ee001400081470ed1001604d8001020e01443c38d4d028d0006015800102520142000c001013600ac02880e900aa355402f875f10aa22bc149853d0482001404c81cb14ea1d0457d84e703420b1c215827d088e02b4055848f0fe90016457829301520374199400181d2014404d800500a200ac09480510056026c0008a74800b22bc3e3880110a21d6c5f58004800303e4094824100022e7c03c40f98132309c07c41298f92208c5fc405180b6014208cc0af0f8d023e0d7808e80af02bc3de4051800e015c04d804d00a1015e08c81c501d200c4007805680a301443c24057915e015c4004119823201443e34119820e0462093c6030bfe22ba08cc051022f001c457410d84621e1a083cd5501d1040e0338808820314ec074c10101d22294081868f114603040818107075220bc0268781020203a4452810d0ffa00a42088ca0821b03a4452810110921d4c00a4107914603a44528101020611b408381270f01041e01f87c3105e040c6a68101820204640834101822e04344408101105d0436083810d01d20b04452411981d230144524117835e205c07488a512da041a086c0511145041e083804d0f02051c083810301d2229408c846500f2247c40b4107831220ba081c8a300a20c8c107410187a6013411c878081fb08ec5cf40e981fa20bc01280e9114503f635288a281f30a0440e40eb8a76228a063c34d0ac2007a03fc091034900ce16f864b03ae0a9412c8ae103c203e407b80fb094213fc2c481f90496031c019807e818f10ac22881391685026e0238832812f0f8c1f881b300c101ce02a80b90926104c03983f30b362cd2039c0b90926025c04d84d080c7100c09980ea808f094c1e98211020e00c43b8841b01fa1ecc0208835008e059c02a88210e6e260c0708103015a0434237845d00c620ac11183ff0202031a031c537067e1eec08f82f500e61274031410d820e00c43b8841b145e20d2083c10f1069040e20d8041168a260a080c41b169e18fc2d08055121628bc23786810d06260c094810104860812080c537053e30b42e181a9075a1142023c103105e011c22981070219011e4108103105e059441a8c2d11fe242c21286f3008e1dc462f80fd0f6617340bb856b00c20c945af83410a82010420d8354808f040c41783f107c6059441a80fd0f660a4c3f681070b9a04046028047022d041e081882f07c6059441a82dd0bfa11945fc8c270cd628942b588070c7a17440308325032a02941ea8263081617e41e6882a820b14f40d584b914a616d40e540fd81fa20bc081c165106a28342e6863f13a620d2080c3d3042217345a7883481fb059441a890501fa1dc40188bf9106903f60b28835032e30142e68c5f106903be082851081430414279407d814201f2076c6790cc503ae33c839281c719e42d9405b85f2016a06ac3fb00b5034617b805a81931a6c02d40c18d3e016a05bc3eb00b502a6312805a814f197402d40478c96011a051c60d0369027630780a8813709a4133408b8bd20c02038c60508f9004e00982ee803f18bc00f406f82ae00aa035c661079d0116009804480c317f403540538bba086a021c3e30a05003634b800c807f1a7c006402b823220a200cc87b009a08ec45a81ff061a0b4c0378019094d008612680550592191448f894302d609c421f857f01f90076239891d062a005200dc04d01d601b4021809d003601f40a7801d0a920a6c5db83a300e1007600e801b00fa008404e801b00fa053c07789850f910086029809d0036353403e401d81de0c0c00d804d01d6016c036804305860a4c01585fd0cba096c17b82d70c8e0b5406a84ed01a6062c081809b0551006e021804d01d601b402d801d007e0a4c323801b01da21ba00dc04d01d6016c0368043013a007401f802105260b5400d81d905ee0b642fe808b085e028c16e8061062e026c05340a38cba06b41548101020e06340e1869481170134075805b00da010c04e801d007e008411d82930c8e032400d81d905ee0b6432e84530a6a06b415481010256034201fc04301460074077809d00420006038803f049a01544b58000807f0b04401401d803a20244b680ef008600fc3e4819311f100fe077801d101200fc40182c914d900fe07788550ebe010c02680eb00b600ac4498b41007d0076404804301de0134075805b003a03043af8855100600ac4498b41011600fc3e4408b832223e201fc04301161504120809d08220ea402680eb00b62fc450f859b0aa602dc3dd8c190b460cfc24a848f007e0ddc22840c19012030404e8c2700e103060518042803b02740218a77003a309c045c0a302310076077801c8007000c0e440538f6a1c9c00a87ae80870134075805b02aa013407787870116021402980430232013418180eb00b6089403685fd0cba32cc06983c507c218ec0c98183030a030414e405381160134077878701d6016c2968549056e014a045c04d06060894010813f1012013402180ef0f0e191433583a90a82090407587730e3e01b42fe830d01161304071413f809a0942021c04d01de1e1c1818043044a309c1c240c1993a19da002c285171e001204ec02500a3055402d404d804a087c02d401d832e1f22004c411137d001e19a805a800b2f74624809c800322d4164823b0232002418682d105a6))) (q (q (ReplayFast.packedGroup 6 0x1ee1be82ce80870044021806580160a2c4578053013e0a54030c2ed0109014e07c800a8087214404e400b8016011c02186a50015010e00580470182002c023805300861e1c602800b017e0f8c023805301ba001403284dc80a70f8c05f800d01ba0a3468e863b01820d3400f809706e21584000808f04020252021c00b008e03040058053008612640238061015e1f22032c3131a3901861f180bf001a037414b8d1d018e18ea021c05300160f8c05f800d01ba018403d89c509ba060c0c38d1d1682010c31c83c5059e02ac2b280ed01c61134032812080f7018405f83e3008e0c8c00680dd052e00c42ec8d1d0c760f24052834d003e0dc42b2809504c63014404880316b2224a029c00b008e06644048053017e0f8c06e808700b2200a029c0bf07c6011c191800d01ba0014030805f09ba02941e48d1d168218e404882cf0156202403e807b1005002e029878500fe002c083805b0f0a014c132811300be0402082c05f0791002e428805304ca002c11081130dba0042005c0530f0a002c03fc265015e044a005c8af0022014c3c282650226150431f80550082002c20484151122017c39d819903d22024246816b03821a02005c78500a6099408988af00221d6c02a805f0332202400586f080a7214408288af0f0a041c0ab811900a602dc08288af020e01cc03a807f03dd01ce01883c880a702740088023013a1e1440081090cea003406e810d01c203a4039889100a60b3c02c82631011043608c8784821304146698010820b21443328105013a0422023c01b008d042602d81078f0a01344194105820a041c13786f0820f00c406741058f0a001402f87c70203262c37840cf819e1f1a04ec8af013a301407cc05f0e2103c604f80e8813b22bc602809c81d700c4378409d915e18fc4008785000a1f1c075868f143211d42308c2d02ee10ec0208171150e1c142da809c81d7017c37840d38cc2034a03ec68f00f9025e08580dd07060d340df856501c5000604b80008037006c000406180c20002074c36b0001034e069800080eb01d4000404380860002070c3bf0001037616e800081b711c400040bf87e20002055c179000102564d08000811f025400040838cf60002038c071000101b65aa800080bf065400040458ae60002018c193000100a62838000804b17f4000400d8c0a0002005caeb123e05ac4af84750ade023a004c001021604da002c197000300c4014800b000201bc0ab800100de0404074802500da0014055857900110016002800d004a262c036400d80020094036800f0c3e0114006868f0bfe01b40008167006a10841e2805100660d941144045800201bc007803f001601143b488fd004a328c036400580620014014c0250002002c036868f00bd001605f80830052001408280e8800b0004037800b02ae0004036806f004a001434780aa800b0004037803f000a036c3e4820b1125036e03682270049020e04180bf90020004012806d02ca0c2a041c00100de002c00280bf0052055c000806f007e020c03640bf800200140378029017e059405540bf82ca02fa014c001000a00a403740bf800201bc012806d0f920a5c1de85d9044e224a05cc3c1017d011630f828d03760ef40228d1d07060e2c19b80e281571e1c01f88ae80630094074899700d900960058001004a00c2006c00b00020094006408f828a2b64228408984860422037c025013501b600080250016001404d8157064622ba031c5e304022fba02fc06f110d0146224803380c60ff2018c189013500a60058cd2801b055c04d400b80023014014800d001602bc018810c8053003455580e8801b03a402f800b0002009404d8323001600a40008025013603a4028800d00661f24401861f194a0ef40dd8d1d008a09cc22f40518002002c012809b005200fc2ff80e900661f243c38297194a14041de842100e6224a014c0e9005200ce0b2800b80da0004012809b115e008c07483a901d60954457800100160094011809a80170004089860f00a2049c45780eb0eb62144074857d194a002c3c280ab0066202432b84f909b21d6c428871104c20b3c06d8890806703a40008113049a03ac3ad88510065002e07483a900023294307857d083a25cc097820d011213fc27c84890662137c047800a80a326ec074400d801a0142055c001004a2a4404d409982ca1f22047c257016206c415180f080db03a402fc9210001014614b87ae801b0a34007400180be0034000805100da022e2368199123e202202fc05f0001020e3c38041083a038405c8a93112501b600681890001017e06080c9115d00a65398886801b00a400680010182014413788ae80530004060800d01d200044578587011d00360648000801311b4336400181360004028851b01d1000604d8009000200a40268221038a00340894029813601440048029031e34e44044029836e002604d804d000a22bc02a805101361e1c000829b01d2017c093839b085e051c0a7806d100600a4208833f022200243ab832508aa068404583e480db01440a780e9073614bc02a88550ebe21ec0368411067e2e5445e830d023e0914531406d80da0a6c5db8d6d085e020c449405f81d20144015853b082e2672002c0e90a76354c0744001800a1ecc02680050f8e00040068768800b067c000809b036e353402840018002) (ReplayFast.packedGroup 6 0x4c00581671886008665d877d1082107400b40138002002c0b38c43001b062465d83a90efa10745fb81570069002e006805b001a002c010802301f2000400784e9051622140098891067e10340514021801a002c0108023980a008c457402180021684013880100aa21440ab88af0c7e008446a82e701261a0419f8024804f009c3e380310239009e00081311001002e3c2800b001e009c36e88ae804f1e14005800d180a009c44281f50311009e00085a10c7e1e14007804109d20154428875b02ce1a04246814b11220cfc20a802703d5002e0008785001a059c400800b115e055c0f782af1012000416f864b0a6a1684126805510a21d6c67e86ab112202b405a80b103ba0a9412c868b01f6123424f850d07fe1c1c1d28409006e1aca005c0010b4220043c2800b161e2242005c00d100221441f38029001604b2014c0010c7e1ae406b8024802700041b9862b019a10cc00940279846047c17a89a4804b257c61683690a19004600287c8801b003406488af002209bc457808b002322bc0088188804300143e3401f97ee0622008c1af01090036006801110a2105c0ab8017800214d4000860b0b4204d41d48c2b004e170c11585830ae208f4242845113ba046c5ca4011996a003644280010022059c0068a5501890036006801104ca1e140108112801b22140008017002209940b3801f01b229540128851115e22444a68b7b005200344044029800218fc017860b067e2844014402f8b1611a433340298002093c56785a708761b340008493067e182c09183b301720e82012c0cb115d007e00f8001002e0044132875b10a222bc3c281130c7e1074020894d000203940a98141039a05740d48430803f004413287850226262c0c440178022071400740118002005c00f802500222002012c0f1110900864c581ee803f005c00f875b10a21e144008157000214d41d485a10292107430580df01ca02d401e8135117a2514115802e803f07bc00bccbf05b6005c00087851002258c3e34017910a32fc075401186361f1a005cc730003004402380110d4a004400080468013221c651877a8003004419180010016002400b837f0f0d002e00480110016221c3bd8ca30645005e4aa80288013005c00883e3017e009400580dd008e0a3431d800919e60d3400f83670ac2020a004c011008e005c1918009004200e41608787015e026200bc011008e005c191400180220f8c05f80250016037414c863b19e6007c1b383390001005e0088047002e030201cc00b00ae1dea014c0c10021005e010802912aa200c008804707c602fc06e80168053002c6028886804300440c4804680230044010802900220084011402d83de00a2010c02d0042003c01c8833101600b4010800f007220cc119800b110a21443ad85410076202453682cb059a287c3a081250ae20c6201dc067002100e6010800f005a0044005888510a21d6c11b82af1012093c01c8467082e11144ab8a8907ae0f7402785d5065e01740fe81fb054e15c402480f709e20c640d18180807307bc008402d802200b40ab8028805b002c442802d106619cc0db8010805b055c008c021001e1d6c13288af005a00e400888330b0215044b6899f14da03fc044811b048d00e6457802d0042018401680390042003c0578784805b22bc010800f001622143ad8265007600b400888330a8209041868a750236010c23983d9123e0202021c021001e0904186854100162214025807910122bec10e402d915e002c0168884807300840858068804300e40108043000d00860058885008a20cc45788010eb600740228833115e2004428875b0033008440480790b020062022c0430072016a021c0390022008c457863f001622144008851049a010c40482df11ae247c22e846f09a9010e08a8010807300ec400800b110a214420b83a900861f1c2a0804508ce19cc4198157046e072c54481d10072035c09e84c8808b200402187c70076019c40481ef10660b2453681b680870014022804301fa20ca021c03b00860322022c03b000a2004022880903de22dc419404580ce00ea021c043101220040058885082e1d6c0228467183e125c17085a50b3e0ebc18c4045802207bc01d404380220abc01dc00b110a043c457401780b204b2006c68f035d002e005800d007e011a006c00d002e008c014c011000d005e00b800f007600a44198d4d00f900ee00b810b0022002c1878068802f003400b8007001a005c0118010802f014c00b803b00861f1c00581470052202c4194043801a011405b80530cea0374070807301b601d4074806d04c6035403285688077005c05b800d00a6002c1e38075017603240214017801a004440080170076224200bc00d1002002c21180171012192c16f80f280cb0374070803102d9010e050814680530324006401781ba0fa41e2806b0016037421183e9073a00ca006c065001a002c0778146801b01940148043001a026c03e875b10a222bc00780171011003605b800d01ba096c05381050bf10196032802880d30a2c66c83f6805300a4029804300b6026c3ad8851115e20042c08015003100a602988af010a014c4578043019e029c05b800d01ba038403d80d500620f242fc80bb04c601b4034827b005101ee06e834d001a141403d8b4080fb051c005406b801a0f1c03580d30119)) (q (ReplayFast.packedGroup 4 0xcc404800500f2000c0108a6d133e2fac0e940058012002c00b8001001e1d6c019826515ee2e7c5f5822d01660baa000c0090032001c005800104762e7c00c81030016005c40088b70003002c00b8801000a000200cc00b002e2004428875b115e007400c400180021f1a001c00b0466000a00dc01b144900d608d8012802b049400a4033984e0052004c00900dd007600e8014800302f400040118022066a018c0e7002900be0d6800080572db400a402983ba0002013c3190029009652480148047235c00a402183520002006c0cd0019007e29b8000803711cc00ac015001200aa00ac015001201bc00d8006802b00240068001002e20cc428875b00de22bc0a38711002a044c2a0824107b229d4186805f0276160407f816b03520baa00dc009002e20cc00d80fd001a005c07c401b828e003200bc009008d004e00085cf0c8a030c1754011809a002a006c0090016006c083400b8136002600580c1001600fc00583230016004460280090d4a1e1a004c011001a002c009837f0d4a0022009c41d180a07bc42a8016802300340ab80110ca61e1a008c00d02ae004c4438189132a0042009c41d0752007a006c0010016059c009828d0046008400081670016004c146800d0047187c5c483c5084217640198051089a018c03840138002) (q (ReplayFast.packedGroup 3 0x1400d800b0012005c000800f000a08cc001826500aa1d6c00f802d115e16042e28a75133e074403b80350cd100160048003002e00140068809004a045a006c017001a063c457400d8016002400b8001001e090400f800504ca01543ad8a7507b20c3408d8013004500160058003002e000400780791012007c1208a7515f60c3400881d08007002c0028809002e0004007800310a21d6c3a08029002a139c57d80268007002c00b8001001e35340db8002800b002400580030cea005c000800f038a02a4068825b000a053c018802b01ea2244154800d005e0a1a002c0670007002c00480170002003c132875b115e) (ReplayFast.packedGroup 0 0x48017000222bc00180068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486796 : (runProg 6 (evenMask 217) (s2486796,get4 s2486796 0) p2486796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h36 h56 h58 h60 h64 h74 h82 h94 h100 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486796 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4047 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u94 Z1104 94),Z2219,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z367 71),Z4134,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1390,Z2366,(R (R Z3232 u64 64) u191 191)⟩,⟨Z635,Z1603,Z2570,Z3701⟩,⟨(R (R Z833 u18 18) u145 145),(R u37 Z1914 37),(R u56 Z2768 56),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4065,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),Z2252,(R u121 Z3036 121)⟩,⟨⟨(R u74 Z473 74),Z4153,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1447,Z2406,(R u128 Z3300 128)⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1703 65) 101),Z2641,Z3896⟩,⟨Z917,Z2011,(R u56 Z2811 56),Z3973⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4087,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u56 Z1200 56),(R u37 Z2290 37),(R u57 Z3110 57)⟩,⟨Z515,(R u94 (R Z1548 u90 90) 94),Z2448,Z3382⟩,⟨Z765,Z1791,(R u56 (R u36 Z2666 36) 56),Z3918⟩,⟨Z964,(R u57 Z2080 57),(R (R (R u56 Z2883 56) u64 64) u184 184),Z3992⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1279 121),Z2339,(R u121 Z3150 121)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1568,(R u57 Z2499 57),Z3475⟩,⟨Z790,(R u101 Z1889 101),(R u101 Z2729 101),Z3936⟩,⟨Z1025,(R u74 Z2147 74),(R u121 Z2933 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4051,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1132 7),Z2223,Z2999⟩,⟨⟨(R u1 Z398 1),Z4139,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1425,Z2374,(R (R Z3236 u64 64) u191 191)⟩,⟨Z656,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2594,Z3754⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 Z1937 101),Z2772,Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4070,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1184,Z2259,(R u121 Z3040 121)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R Z4159 u60 60),(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1499,Z2415,(R u128 Z3309 128)⟩,⟨(R u7 Z725 7),(R u36 Z1724 36),Z2645,Z3900⟩,⟨Z924,(R u56 (R u36 Z2028 36) 56),Z2824,Z3978⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,Z1219,(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨Z525,Z1554,(R Z2457 u176 176),Z3388⟩,⟨Z771,(R u36 Z1819 36),Z2688,Z3922⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u121 Z2100 121),(R u57 Z2920 57),Z3997⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4120,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1359,Z2343,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z574 74),Z1577,(R u121 Z2516 121),Z3524⟩,⟨Z797,(R u101 Z1895 101),Z2748,Z3940⟩,⟨Z1041,Z2177,(R u121 Z2937 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1145 7),(R u36 Z2228 36),(R u57 Z3013 57)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4144 u60 60),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1429,Z2385,(R u128 Z3247 128)⟩,⟨(R (R Z676 u30 30) u142 142),(R u128 Z1641 128),(R Z2615 u179 179),Z3823⟩,⟨(R u82 Z891 82),(R u37 (R u7 Z1962 7) 37),Z2796,Z3964⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R u56 Z1191 56),Z2268,(R u128 Z3090 128)⟩,⟨⟨Z496,(R Z4166 u60 60),Z496,Z496⟩,(R u94 Z1534 94),Z2432,Z3319⟩,⟨(R u71 Z748 71),(R u36 Z1728 36),(R u36 Z2650 36),Z3906⟩,⟨Z940,Z2052,(R Z2855 u120 120),Z3983⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4097 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2320 101),Z3129⟩,⟨Z535,Z1558,(R (R Z2461 u64 64) u176 176),Z3427⟩,⟨Z775,(R (R u36 Z1839 36) u164 164),Z2700,Z3926⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2112,(R u57 Z2924 57),Z4002⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4126 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1364 u28 28) u155 155),Z2347,(R u128 Z3186 128)⟩,⟨(R u74 Z587 74),Z1585,(R u121 Z2529 121),Z3644⟩,⟨Z803,(R u101 Z1901 101),(R u56 Z2757 56),Z3945⟩,⟨Z1058,(R Z2191 u171 171),(R u121 Z2941 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4060,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1165 71),Z2236,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z430 65),Z4148,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1439,Z2394,(R u128 Z3293 128)⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),Z2626,Z3866⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u101 (R u71 Z1988 71) 101),(R Z2803 u120 120),Z3969⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4082,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1196,(R u37 Z2278 37),(R u128 Z3097 128)⟩,⟨Z503,(R u94 Z1541 94),Z2437,Z3328⟩,⟨Z759,(R (R Z1760 u66 66) u100 100),(R u36 Z2657 36),Z3910⟩,⟨Z950,(R u57 Z2067 57),(R u56 Z2869 56),Z3988⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4101,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1253 57),Z2332,(R u121 Z3142 121)⟩,⟨Z546,Z1563,Z2488,Z3449⟩,⟨Z779,(R (R u36 Z1844 36) u164 164),(R u37 Z2710 37),Z3930⟩,⟨Z1004,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z2928 57),Z4007⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4130,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1372,Z2353,Z3211⟩,⟨Z605,Z1594,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3665⟩,⟨Z811,(R u37 Z1910 37),(R u56 Z2764 56),Z3950⟩,⟨Z1080,Z2205,(R u121 Z2945 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4048,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u94 Z1110 94),Z2220,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z370 71),Z4135,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1391,Z2367,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z647 u69 69),Z1606,(R u82 Z2577 82),Z3746⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1915 37),(R u56 Z2769 56),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4066,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2253,(R u121 Z3037 121)⟩,⟨⟨(R u74 Z479 74),(R Z4155 u60 60),(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R Z1469 u30 30) u157 157),Z2408,(R u128 Z3302 128)⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1704 65) 101),Z2642,Z3897⟩,⟨Z918,(R u36 Z2022 36),(R u56 Z2813 56),Z3974⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,(R u56 Z1201 56),(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨Z519,(R u94 (R Z1549 u90 90) 94),Z2450,Z3384⟩,⟨Z768,(R Z1813 u100 100),Z2675,Z3919⟩,⟨Z966,Z2086,(R (R (R u56 Z2884 56) u64 64) u184 184),Z3993⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1280 121),Z2340,Z3155⟩,⟨(R (R Z571 u28 28) u140 140),Z1569,(R u57 Z2503 57),Z3501⟩,⟨Z791,(R u101 Z1890 101),(R u101 Z2738 101),Z3937⟩,⟨Z1028,(R u74 Z2152 74),(R u121 Z2934 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1137 7),Z2224,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z405 1),Z4140,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1426,Z2379,(R Z3237 u191 191)⟩,⟨Z667,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2607,Z3756⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z2773,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u56 Z1186 56),Z2261,(R u121 Z3041 121)⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4160,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R u94 Z1528 94),Z2420,(R u128 (R Z3312 u120 120) 128)⟩,⟨(R u71 Z739 71),(R u36 Z1725 36),Z2646,Z3901⟩,⟨Z926,(R u36 Z2029 36),Z2832,Z3979⟩⟩,⟨⟨⟨Z264,Z4092,Z264,Z264⟩,Z1225,(R u101 Z2313 101),(R u57 Z3118 57)⟩,⟨Z526,Z1555,(R (R Z2458 u64 64) u176 176),Z3390⟩,⟨Z772,(R u36 Z1825 36),(R (R Z2694 u100 100) u120 120),Z3923⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u121 Z2102 121),(R u57 Z2921 57),Z3998⟩⟩,⟨⟨⟨Z334,Z4121,Z334,Z334⟩,Z1360,Z2344,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z575 74),Z1579,(R u121 Z2519 121),Z3610⟩,⟨Z799,(R u101 Z1896 101),Z2753,Z3941⟩,⟨(R Z1046 u5 5),Z2183,(R u121 Z2938 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1146 7),Z2230,(R u57 Z3014 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4145,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1430,Z2388,Z3252⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u128 (R u94 Z1645 94) 128),(R Z2616 u179 179),Z3824⟩,⟨(R u82 Z894 82),(R u37 (R u7 Z1971 7) 37),Z2797,Z3965⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4076 u60 60),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1193,(R Z2270 u100 100),(R u128 Z3091 128)⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,(R u94 Z1535 94),Z2433,Z3321⟩,⟨(R u71 Z749 71),Z1729,Z2651,Z3907⟩,⟨Z945,(R (R Z2058 u100 100) u120 120),(R Z2856 u120 120),Z3984⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4098 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 (R u26 Z1245 26) 57),Z2325,(R u121 Z3136 121)⟩,⟨Z538,Z1559,(R u128 Z2464 128),Z3430⟩,⟨Z776,(R (R u36 Z1841 36) u164 164),(R u37 Z2703 37),Z3927⟩,⟨(R u82 Z998 82),Z2117,(R u57 Z2925 57),Z4003⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4127 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1365 u28 28) u155 155),Z2348,(R u128 Z3187 128)⟩,⟨Z597,Z1586,Z2537,Z3645⟩,⟨Z807,(R u101 (R Z1904 u69 69) 101),Z2758,Z3946⟩,⟨(R Z1070 u69 69),(R Z2193 u171 171),(R u121 Z2942 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4062 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),(R u36 Z2238 36),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z431 65),(R Z4150 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1440,Z2395,(R u128 Z3294 128)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),Z2630,Z3868⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u101 (R u71 Z1997 71) 101),Z2806,Z3970⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R u56 Z1197 56),(R u37 Z2281 37),Z3102⟩,⟨Z509,(R u94 Z1542 94),Z2439,Z3372⟩,⟨Z761,(R (R Z1761 u66 66) u100 100),(R u56 (R u36 Z2659 36) 56),Z3912⟩,⟨Z952,(R u57 Z2070 57),(R u56 Z2875 56),Z3989⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4102,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1274 121),Z2333,(R u121 Z3143 121)⟩,⟨Z551,Z1564,(R u57 Z2490 57),Z3469⟩,⟨Z780,(R u37 Z1874 37),(R u37 Z2712 37),(R Z3933 u60 60)⟩,⟨Z1006,(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4008⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4131,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1375,Z2356,Z3225⟩,⟨Z609,Z1595,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3666⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),(R u56 Z2765 56),Z3951⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2214,(R u121 Z2973 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4049,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2221,(R u121 Z2980 121)⟩,⟨⟨Z386,(R Z4137 u60 60),Z386,Z386⟩,Z1392,Z2368,(R (R Z3234 u64 64) u191 191)⟩,⟨Z652,Z1614,(R u82 Z2583 82),Z3752⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z1931 u166 166),Z2770,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4068,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,Z2255,(R u121 Z3038 121)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4156,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R (R Z1470 u30 30) u157 157),Z2409,(R u128 Z3303 128)⟩,⟨(R u7 Z722 7),Z1712,Z2643,Z3898⟩,⟨Z919,(R u56 (R u36 Z2023 36) 56),(R u56 Z2815 56),Z3975⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4089,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u56 Z1202 56),(R Z2299 u173 173),(R u57 Z3112 57)⟩,⟨Z522,(R u94 (R Z1552 u90 90) 94),Z2453,Z3385⟩,⟨Z769,(R Z1814 u100 100),Z2677,Z3920⟩,⟨Z970,(R u121 Z2093 121),(R (R (R u56 Z2885 56) u64 64) u184 184),Z3994⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1341,Z2341,Z3158⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1571,(R u57 Z2506 57),Z3519⟩,⟨Z795,(R u101 Z1891 101),(R u101 Z2740 101),Z3938⟩,⟨Z1030,Z2164,(R u121 Z2935 121),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1139 7),(R u36 Z2225 36),(R u57 Z3011 57)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4141,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1427,Z2382,(R u128 Z3239 128)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2613,Z3757⟩,⟨(R u65 Z853 65),Z1957,Z2784,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1187,Z2262,(R u128 Z3083 128)⟩,⟨⟨Z493,Z4161,Z493,Z493⟩,(R u94 Z1529 94),Z2427,(R u128 (R Z3314 u120 120) 128)⟩,⟨(R u71 Z742 71),(R u36 Z1726 36),Z2647,Z3902⟩,⟨Z932,(R u56 (R u36 Z2030 36) 56),Z2843,Z3980⟩⟩,⟨⟨⟨Z266,Z4093,Z266,Z266⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2316 101),(R u57 Z3123 57)⟩,⟨Z529,Z1556,(R (R Z2459 u64 64) u176 176),Z3424⟩,⟨Z773,(R u36 Z1828 36),(R (R Z2696 u100 100) u120 120),Z3924⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u121 Z2106 121),(R u57 Z2922 57),Z4000⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4122,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1362 u28 28) u155 155),Z2345,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u74 Z576 74),Z1580,(R u121 Z2523 121),Z3613⟩,⟨Z801,(R u101 Z1898 101),(R u56 Z2754 56),Z3943⟩,⟨(R Z1049 u5 5),Z2188,(R u121 Z2939 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1148 7),(R u36 Z2232 36),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1437,Z2389,Z3263⟩,⟨(R u94 (R u74 Z684 74) 94),(R u37 (R u1 Z1666 1) 37),(R Z2618 u179 179),Z3853⟩,⟨(R u82 Z897 82),(R u37 (R u7 Z1973 7) 37),Z2798,Z3966⟩⟩,⟨⟨⟨Z155,Z4077,Z155,Z155⟩,Z1194,(R Z2271 u100 100),(R u128 Z3095 128)⟩,⟨Z499,(R u94 Z1536 94),Z2434,Z3322⟩,⟨(R u71 Z751 71),Z1737,(R u56 (R u36 Z2653 36) 56),Z3908⟩,⟨Z947,(R (R Z2060 u100 100) u120 120),(R u56 Z2863 56),Z3985⟩⟩,⟨⟨⟨Z293,Z4099,Z293,Z293⟩,(R u57 Z1248 57),Z2329,(R u121 Z3137 121)⟩,⟨Z540,Z1560,(R u128 Z2471 128),Z3443⟩,⟨Z777,(R (R u36 Z1842 36) u164 164),(R u37 Z2706 37),Z3928⟩,⟨(R u82 Z999 82),(R (R Z2138 u58 58) u170 170),(R u57 Z2926 57),Z4004⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4128,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1366 u28 28) u155 155),Z2349,(R u128 (R u94 Z3188 94) 128)⟩,⟨Z599,Z1590,Z2541,Z3651⟩,⟨Z808,Z1905,Z2760,Z3947⟩,⟨(R Z1072 u69 69),(R Z2194 u171 171),(R u121 Z2943 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4063,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1171 71),(R u36 Z2241 36),(R u121 Z3028 121)⟩,⟨⟨(R u74 Z467 74),Z4151,(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1441 u90 90),Z2401,(R u128 Z3296 128)⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),Z2636,Z3870⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 (R u71 Z1999 71) 101),(R u56 Z2807 56),Z3971⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4085,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u56 Z1198 56),(R u37 Z2284 37),Z3105⟩,⟨Z512,(R u94 Z1546 94),Z2442,Z3373⟩,⟨Z762,Z1765,(R u56 Z2660 56),Z3913⟩,⟨Z958,(R u57 Z2074 57),(R (R (R u56 Z2880 56) u64 64) u184 184),Z3990⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4114,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1276 121),Z2335,(R u121 Z3144 121)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1565,(R u57 Z2493 57),Z3470⟩,⟨Z782,(R u37 Z1876 37),(R u37 Z2716 37),(R Z3934 u60 60)⟩,⟨(R u82 Z1012 82),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2930 121),Z4009⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4132,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1388,Z2361,Z3229⟩,⟨(R Z621 u5 5),Z1597,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3668⟩,⟨(R u1 Z827 1),(R u37 Z1912 37),(R u56 Z2766 56),Z3952⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2217,(R u121 Z2974 121),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4050,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1129,Z2222,(R Z2998 u90 90)⟩,⟨⟨Z387,Z4138,Z387,Z387⟩,Z1393,Z2373,(R (R Z3235 u64 64) u191 191)⟩,⟨Z654,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2588,Z3753⟩,⟨(R u82 (R u65 Z845 65) 82),(R u101 Z1932 101),Z2771,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4069,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1183,Z2256,(R u121 Z3039 121)⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z4157,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,(R (R Z1472 u30 30) u157 157),Z2414,(R u128 Z3306 128)⟩,⟨(R u7 Z723 7),(R u36 Z1723 36),Z2644,Z3899⟩,⟨Z922,(R u56 Z2025 56),Z2817,(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4090,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1213,(R u101 Z2304 101),(R u57 Z3116 57)⟩,⟨Z523,Z1553,(R (R Z2456 u64 64) u176 176),Z3386⟩,⟨Z770,Z1817,Z2682,Z3921⟩,⟨Z976,(R u121 Z2096 121),(R u57 Z2919 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4119,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1358,Z2342,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z573 74),Z1572,Z2511,Z3521⟩,⟨Z796,(R u101 Z1892 101),(R u101 Z2742 101),Z3939⟩,⟨Z1032,Z2170,(R u121 Z2936 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1143 7),Z2227,(R u57 Z3012 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4142,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1428,Z2383,(R u128 Z3246 128)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R u128 (R u94 Z1636 94) 128),Z2614,Z3769⟩,⟨(R u65 Z856 65),Z1958,Z2786,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4073,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u56 Z1189 56),Z2265,(R u128 Z3084 128)⟩,⟨⟨Z494,(R Z4165 u60 60),Z494,Z494⟩,(R u94 Z1530 94),Z2430,(R u128 (R Z3316 u120 120) 128)⟩,⟨(R u71 Z746 71),(R u36 Z1727 36),(R u56 Z2648 56),Z3905⟩,⟨Z935,(R u56 Z2031 56),Z2850,Z3982⟩⟩,⟨⟨⟨Z267,Z4094,Z267,Z267⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2317 101),(R u57 Z3124 57)⟩,⟨Z531,Z1557,(R (R Z2460 u64 64) u176 176),Z3425⟩,⟨Z774,(R u36 Z1836 36),(R (R Z2699 u100 100) u120 120),Z3925⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 Z2109 121),(R u57 Z2923 57),Z4001⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4123,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1363 u28 28) u155 155),Z2346,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z581,Z1584,(R u121 Z2525 121),Z3635⟩,⟨Z802,(R u101 Z1899 101),(R u56 Z2755 56),Z3944⟩,⟨Z1056,Z2189,(R u121 Z2940 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4059,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u7 Z1149 7),(R u36 Z2234 36),(R Z3024 u60 60)⟩,⟨⟨(R u65 Z428 65),Z4147,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1438,Z2392,(R u128 Z3291 128)⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1672 1) 37),(R Z2619 u179 179),Z3854⟩,⟨(R u82 Z903 82),(R u37 (R u7 Z1974 7) 37),Z2799,Z3967⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4078,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u56 Z1195 56),Z2276,(R u128 Z3096 128)⟩,⟨Z500,(R u94 Z1540 94),Z2435,Z3324⟩,⟨Z758,Z1755,(R u56 Z2654 56),Z3909⟩,⟨Z948,Z2064,(R u56 Z2866 56),Z3986⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4100,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 Z1251 57),Z2330,(R u121 Z3138 121)⟩,⟨Z541,Z1562,Z2483,Z3446⟩,⟨Z778,(R (R u36 Z1843 36) u164 164),(R u37 Z2708 37),Z3929⟩,⟨(R u82 Z1000 82),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z2927 57),Z4006⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4129,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1370,Z2351,(R u128 Z3198 128)⟩,⟨Z602,Z1592,(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨Z810,(R u37 Z1908 37),Z2762,Z3949⟩,⟨Z1076,(R Z2195 u171 171),(R u121 Z2944 121),Z4041⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,(R u71 Z1172 71),Z2250,(R u121 Z3029 121)⟩,⟨⟨(R u74 Z470 74),Z4152,(R u74 Z470 74),(R u74 Z470 74)⟩,(R Z1443 u90 90),Z2404,(R u128 Z3297 128)⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),Z2639,Z3895⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 (R u71 Z2000 71) 101),(R u56 Z2808 56),Z3972⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4086,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1199,(R u37 Z2285 37),(R u57 Z3106 57)⟩,⟨Z514,(R u94 (R Z1547 u90 90) 94),Z2444,Z3380⟩,⟨Z764,(R u36 Z1773 36),(R u36 Z2663 36),Z3914⟩,⟨Z961,(R u57 Z2076 57),(R (R (R u56 Z2881 56) u64 64) u184 184),Z3991⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4115,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1277 121),Z2336,(R u121 Z3149 121)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1566,(R u57 Z2497 57),Z3472⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),(R Z2722 u181 181),Z3935⟩,⟨Z1021,Z2145,(R u121 Z2932 121),Z4010⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4133,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1389,Z2362,Z3231⟩,⟨(R Z625 u5 5),Z1598,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3670⟩,⟨(R u1 Z830 1),(R u37 Z1913 37),(R u56 Z2767 56),Z3953⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2218,(R u121 Z2975 121),Z4045⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486796 ok2486796)
