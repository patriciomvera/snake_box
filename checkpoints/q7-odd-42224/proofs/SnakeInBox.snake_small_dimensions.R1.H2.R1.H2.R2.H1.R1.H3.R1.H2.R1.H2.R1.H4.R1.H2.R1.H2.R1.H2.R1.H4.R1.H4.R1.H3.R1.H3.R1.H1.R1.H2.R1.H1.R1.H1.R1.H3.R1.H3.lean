import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2366479 : Store4 := (node (node (node (node (node (lf 1204357) (lf 35737416622121) (lf 53332555735073) (lf 131953475846196)) (node (lf 99516339658901) (lf 549473243426603050) (lf 132506789159081) (lf 138553901154406)) (node (lf 2214846491) (lf 468422745127460872) (lf 2072789) (lf 2214846491)) (node (lf 30239724216359) (lf 5973401625) (lf 3227941) (lf 30239724216359))) (node (node (lf 1188972293469110281) (lf 16174686377) (lf 59930430971941) (lf 116561118134336)) (node (lf 100615582834835) (lf 4362592287) (lf 139104396091597) (lf 100615582834835)) (node (lf 35736342749213) (lf 14027432133) (lf 8523849851) (lf 35736342749213)) (node (lf 1384489) (lf 123709622493337) (lf 98966247473176) (lf 1384489))) (node (node (lf 148437157003280) (lf 270245118056103956) (lf 1071984270166769830) (lf 2080894)) (node (lf 101715094462613) (lf 140200551833775) (lf 140203907735727) (lf 101715094462613)) (node (lf 123705863954585) (lf 132506252353737) (lf 572024230805094462) (lf 123705863954585)) (node (lf 8560081976655523119240) (lf 139103322218715) (lf 1277980) (lf 8560081976655523119240))) (node (node (lf 14027202705) (lf 101167352037526) (lf 7047258185) (lf 123159664394326)) (node (lf 87421711769747) (lf 1153027620231053472) (lf 132507192107217) (lf 87421711769747)) (node (lf 93469629776035) (lf 531476438982516758) (lf 141304358772929) (lf 93469629776035)) (node (lf 3288719399) (lf 1576312652513853470) (lf 117659019165736) (lf 3288719399)))) (node (node (node (lf 9463472261) (lf 62126769446929) (lf 436899747296051232) (lf 1490998)) (node (lf 117110136316053) (lf 4362575901) (lf 16040960235) (lf 139654889193596)) (node (lf 6375596055) (lf 128106595147913) (lf 1745077) (lf 6375596055)) (node (lf 1324114369164197927) (lf 5973385289) (lf 3260721) (lf 1324114369164197927))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 59380608049188) (lf 126456722931776)) (node (lf 118209782161559) (lf 69823350956087) (lf 16980484301) (lf 118209782161559)) (node (lf 53328528777241) (lf 14832738501) (lf 68727732019293) (lf 53328528777241)) (node (lf 468400752277372936) (lf 1008925627905638552) (lf 109961363914776) (lf 468400752277372936))) (node (node (lf 11678236816) (lf 101167217803412) (lf 1908841) (lf 125357748158536)) (node (lf 119307280507017) (lf 1144019320927797406) (lf 1080995317913796782) (lf 119307280507017)) (node (lf 123705863938201) (lf 1008921229187940496) (lf 141304358756543) (lf 123705863938201)) (node (lf 1400875) (lf 139103322218709) (lf 123155772080156) (lf 1400875))) (node (node (lf 10403111059) (lf 101717107974313) (lf 7584161833) (lf 138552827412566)) (node (lf 18143888236565) (lf 125907840344261) (lf 141303419314385) (lf 18143888236565)) (node (lf 11342749859) (lf 999917878962077846) (lf 141303419248833) (lf 11342749859)) (node (lf 7449468967) (lf 140202833862871) (lf 131952670539816) (lf 7449468967)))) (node (node (node (lf 10000375941) (lf 11879702697) (lf 123709890961617) (lf 123157516910646)) (node (lf 7822230218758660702340) (lf 8389107741) (lf 1941613) (lf 7822230218758660702340)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 974935) (lf 14966595743)) (node (lf 127005338443943) (lf 6510288921) (lf 3309933) (lf 127005338443943))) (node (node (lf 756688309946753156) (lf 3691421747) (lf 64878568865895) (lf 1638472)) (node (lf 819742003801809042) (lf 4228309023) (lf 69826572574767) (lf 819742003801809042)) (node (lf 53330676293657) (lf 1712209) (lf 68727664771132) (lf 53330676293657)) (node (lf 128104447402149) (lf 14967070875) (lf 125354526933016) (lf 128104447402149))) (node (node (lf 5436088337) (lf 531458844581576742) (lf 57731273498665) (lf 139651399532616)) (node (lf 119309428007049) (lf 35738289045536) (lf 62129856946225) (lf 119309428007049)) (node (lf 106113677861009) (lf 50583441154068) (lf 140754602934462) (lf 106113677861009)) (node (lf 11879620749) (lf 139103322218653) (lf 138548935098396) (lf 11879620749))) (node (node (lf 46731190542357) (lf 101717107875993) (lf 128108608659657) (lf 131956428636256)) (node (lf 86322065875085) (lf 1026937276964839556) (lf 9445818464107209818288) (lf 86322065875085)) (node (lf 12148088997) (lf 1777753) (lf 3293449) (lf 12148088997)) (node (lf 16040468655) (lf 140202699612319) (lf 105565196386356) (lf 16040468655)))) (node (node (node (lf 13221666949) (lf 132503030849705) (lf 9445746397716005191840) (lf 138550679928886)) (node (lf 47832447000599) (lf 68723570810909) (lf 16175177963) (lf 47832447000599)) (node (lf 12819095703) (lf 1794253) (lf 8523800631) (lf 12819095703)) (node (lf 127005875364007) (lf 123709622509769) (lf 3252619) (lf 127005875364007))) (node (node (lf 10537279629) (lf 33538661720085) (lf 131407277777095) (lf 1867876)) (node (lf 18143619768341) (lf 106115691372703) (lf 140203907735787) (lf 18143619768341)) (node (lf 88521357631641) (lf 123709085556937) (lf 140754468831452) (lf 88521357631641)) (node (lf 101716168319113) (lf 53332555767837) (lf 92369446043676) (lf 101716168319113))) (node (node (lf 11879456905) (lf 105015642742935) (lf 7047274537) (lf 126458065109076)) (node (lf 7969822186296669536392) (lf 141300197744817) (lf 508967238012370992) (lf 7969822186296669536392)) (node (lf 8265006124671624773776) (lf 1761367) (lf 141304359002337) (lf 8265006124671624773776)) (node (lf 129754184630412) (lf 9298154428528259072156) (lf 105564391079976) (lf 129754184630412))) (node (node (lf 99516071190675) (lf 106115288604825) (lf 128108608430249) (lf 131956697071716)) (node (lf 720662262378037388) (lf 15436792007) (lf 974899) (lf 720662262378037388)) (node (lf 125905424130181) (lf 48934106603545) (lf 3326223) (lf 125905424130181)) (node (lf 12819226791) (lf 1144036915530088606) (lf 117659824472116) (lf 12819226791))))) (node (node (node (node (lf 1335429) (lf 62126769446959) (lf 436900847076180048) (lf 138550545711156)) (node (lf 117108525703317) (lf 549473243426603034) (lf 1080992019110461640) (lf 139653412798566)) (node (lf 2214846487) (lf 110514274869385) (lf 2072757) (lf 2214846487)) (node (lf 56628540153895) (lf 53332287332425) (lf 3227943) (lf 56628540153895))) (node (node (lf 92918464454789) (lf 12953460881) (lf 7248609381) (lf 117660629778496)) (node (lf 118207768879251) (lf 8523358271) (lf 16980517101) (lf 118207768879251)) (node (lf 35736342749209) (lf 14832771277) (lf 1024123) (lf 35736342749209)) (node (lf 26940786663461) (lf 119311307448473) (lf 100065759117336) (lf 26940786663461))) (node (node (lf 1302673) (lf 32988905898004) (lf 127558852591782) (lf 116561655005256)) (node (lf 119307280507029) (lf 140200551833759) (lf 140203773485287) (lf 119307280507029)) (node (lf 123708011454623) (lf 123709085524113) (lf 572024230804963390) (lf 123708011454623)) (node (lf 8560118005452542083208) (lf 123709890977949) (lf 109961632350236) (lf 8560118005452542083208))) (node (node (lf 7674638256168252833928) (lf 855785096552431766) (lf 7047258153) (lf 125358687682646)) (node (lf 119857371906203) (lf 9445602264933327044768) (lf 132507192107185) (lf 119857371906203)) (node (lf 1351717) (lf 122610110881991) (lf 141304224686305) (lf 1351717)) (node (lf 4228259887) (lf 123710025195735) (lf 123156577386536) (lf 4228259887)))) (node (node (node (lf 10000343173) (lf 11215908654132681310224) (lf 123710025212113) (lf 109963377180726)) (node (lf 99516339626117) (lf 8389140541) (lf 15906726059) (lf 99516339626117)) (node (lf 6375858207) (lf 114912455598217) (lf 138553767657652) (lf 6375858207)) (node (lf 100616656707747) (lf 48933972287513) (lf 3178833) (lf 100616656707747))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 15369543845) (lf 131954281152576)) (node (lf 100615985488019) (lf 69823350956079) (lf 9298240007368016167116) (lf 100615985488019)) (node (lf 35736342732817) (lf 13758931085) (lf 68726792364093) (lf 35736342732817)) (node (lf 468400752277356552) (lf 977398781112287384) (lf 116558433779736) (lf 468400752277356552))) (node (node (lf 1187857) (lf 1499191) (lf 62129454243941) (lf 126457259802696)) (node (lf 119307280490633) (lf 1581121) (lf 1144045712696983726) (lf 119307280490633)) (node (lf 106113677893777) (lf 1080978823225868432) (lf 140203773386943) (lf 106113677893777)) (node (lf 15772016811) (lf 123709890928797) (lf 125354795368476) (lf 15772016811))) (node (node (lf 84672462880915) (lf 101717107974297) (lf 62129453998121) (lf 139652339056726)) (node (lf 33537319477269) (lf 112713432342661) (lf 9445818464107210014928) (lf 33537319477269)) (node (lf 99517145063587) (lf 122060287959190) (lf 1157564759124345056) (lf 99517145063587)) (node (lf 7449600047) (lf 140202833862815) (lf 138549740404776) (lf 7449600047)))) (node (node (node (lf 11074117765) (lf 12953460911) (lf 123709890896033) (lf 125356540198966)) (node (lf 7822230220957885309060) (lf 35738221977629) (lf 68727060930661) (lf 7822230220957885309060)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 974903) (lf 10671579287)) (node (lf 127005875314855) (lf 5973286937) (lf 3285391) (lf 127005875314855))) (node (node (lf 900803498022609028) (lf 434227) (lf 531485236149411878) (lf 1736788)) (node (lf 963870386419859607) (lf 8523341879) (lf 1648379043718676526) (lf 963870386419859607)) (node (lf 53330676293649) (lf 62128917192777) (lf 563017030879117372) (lf 53330676293649)) (node (lf 101716705222823) (lf 122060556427418) (lf 131951596797976) (lf 101716705222823))) (node (node (lf 5436219409) (lf 531458844581576726) (lf 7584161895) (lf 117661971955796)) (node (lf 6789122479188201341064) (lf 35738154827808) (lf 62129722499121) (lf 6789122479188201341064)) (node (lf 123705863905425) (lf 5906276372) (lf 1153061708313116862) (lf 123705863905425)) (node (lf 15906250893) (lf 121510330736797) (lf 139648446742556) (lf 15906250893))) (node (node (lf 46732801155093) (lf 106115288703145) (lf 128108608659625) (lf 138553498501216)) (node (lf 121506572230797) (lf 127008023060679) (lf 9445818464106941382832) (lf 121506572230797)) (node (lf 11342749829) (lf 53332287348821) (lf 3162383) (lf 11342749829)) (node (lf 11745452199) (lf 140202699579551) (lf 1474612) (lf 11745452199)))) (node (node (node (lf 13221798021) (lf 132504104607919) (lf 9445746397716005126304) (lf 139650191573046)) (node (lf 47832447049751) (lf 1564735) (lf 15906726117) (lf 47832447049751)) (node (lf 14966579351) (lf 1925325) (lf 7986798679) (lf 14966579351)) (node (lf 819750800968704162) (lf 123709622509721) (lf 3187075) (lf 819750800968704162))) (node (node (lf 112710479126669) (lf 32988906012708) (lf 131407143297191) (lf 1884262)) (node (lf 18143619751945) (lf 140200686117047) (lf 132507192090799) (lf 18143619751945)) (node (lf 106113677910173) (lf 132505178579145) (lf 2089087) (lf 106113677910173)) (node (lf 128105521160357) (lf 68725987057693) (lf 98966515908636) (lf 128105521160357))) (node (node (lf 14026940553) (lf 855785096552431766) (lf 57731273269289) (lf 131955623329876)) (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 508966138500743216) (lf 7969822190145161576584)) (node (lf 11208532131) (lf 64877494992983) (lf 141304359002305) (lf 11208532131)) (node (lf 129753781928076) (lf 1826911) (lf 1376296) (lf 129753781928076))) (node (node (lf 117108257235091) (lf 864792845495992488) (lf 132506789388489) (lf 138553766936676)) (node (lf 990879889489084564) (lf 1646665) (lf 1007667) (lf 990879889489084564)) (node (lf 12148056197) (lf 53332287348809) (lf 3227927) (lf 12148056197)) (node (lf 16040452263) (lf 1843297) (lf 123157382692916) (lf 16040452263))))) (node (node (node (node (lf 1335443) (lf 35737416572945) (lf 436900847076180000) (lf 139650057355316)) (node (lf 99516071190661) (lf 549473242755448858) (lf 1049465172316979368) (lf 138554572243056)) (node (lf 4228128799) (lf 128107668906183) (lf 1876181) (lf 4228128799)) (node (lf 1324087980348211239) (lf 6510288981) (lf 3309863) (lf 1324087980348211239))) (node (node (lf 92919001325701) (lf 16174817457) (lf 59380608049188) (lf 123158187999296)) (node (lf 100615985504407) (lf 35738356211759) (lf 16175177933) (lf 100615985504407)) (node (lf 53330676293663) (lf 15906513101) (lf 1040507) (lf 53330676293663)) (node (lf 26940786663433) (lf 123709622395033) (lf 105563317338136) (lf 26940786663433))) (node (node (lf 1433745) (lf 12416622757) (lf 1071984270166769830) (lf 117661166649416)) (node (lf 88520954929289) (lf 864796144030826654) (lf 140203773485231) (lf 88520954929289)) (node (lf 88521223381137) (lf 132505178546321) (lf 572024230268092478) (lf 88521223381137)) (node (lf 8560118009301034123400) (lf 139103053766813) (lf 116558702215196) (lf 8560118009301034123400))) (node (node (lf 10134659219) (lf 104465886920854) (lf 57731139051561) (lf 126458199326806)) (node (lf 119857371898002) (lf 1153027619828400288) (lf 132507192074417) (lf 119857371898002)) (node (lf 55528894308389) (lf 122609976533143) (lf 141304224686273) (lf 55528894308389)) (node (lf 7449485359) (lf 140202833862875) (lf 125355600674856) (lf 7449485359)))) (node (node (node (lf 11074084997) (lf 11216124826914795094032) (lf 123710025212065) (lf 116560447045686)) (node (lf 117110136348821) (lf 4094074909) (lf 16040943787) (lf 117110136348821)) (node (lf 10805829783) (lf 128107668971721) (lf 1040503) (lf 10805829783)) (node (lf 127004935774371) (lf 5973385241) (lf 3318163) (lf 127004935774371))) (node (node (lf 110512261177481) (lf 132503030800529) (lf 1062977070777794724) (lf 138551351017536)) (node (lf 118209782145171) (lf 69823350956063) (lf 1957999) (lf 118209782145171)) (node (lf 53330676293661) (lf 15906611405) (lf 68727664902236) (lf 53330676293661)) (node (lf 97318121824421) (lf 14967087323) (lf 117657945423896) (lf 97318121824421))) (node (node (lf 5435957257) (lf 34638307581975) (lf 7047274597) (lf 131954818023496)) (node (lf 119309428007061) (lf 35738289143856) (lf 1974385) (lf 119309428007061)) (node (lf 123705863938193) (lf 1744981) (lf 140754603065566) (lf 123705863938193)) (node (lf 15771984035) (lf 139103322218701) (lf 126454307012636) (lf 15771984035))) (node (node (lf 1220629) (lf 106115288719529) (lf 7047028777) (lf 125359358771296)) (node (lf 51129505521685) (lf 125907571875973) (lf 9445818464107210014896) (lf 51129505521685)) (node (lf 125905424130211) (lf 118761685827734) (lf 1157563658807279808) (lf 125905424130211)) (node (lf 11879702695) (lf 140202699612375) (lf 139649252048936) (lf 11879702695)))) (node (node (node (lf 13221601413) (lf 16174686383) (lf 9445746397716005191888) (lf 126456051843126)) (node (lf 1237015) (lf 68723839311925) (lf 200119438671981) (lf 1237015)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 8523800679) (lf 12819095707)) (node (lf 100617059360931) (lf 123709622509781) (lf 3309935) (lf 100617059360931))) (node (node (lf 900812294115631236) (lf 450611) (lf 64878166204454) (lf 1753174)) (node (lf 963870386419851410) (lf 8523341871) (lf 1648386740367253550) (lf 963870386419851410)) (node (lf 87045020344130017658339344) (lf 53331750363153) (lf 68726725247036) (lf 87045020344130017658339344)) (node (lf 97318121824393) (lf 1810525) (lf 138548666662936) (lf 97318121824393))) (node (node (lf 14026940557) (lf 531458844581478422) (lf 62129454243881) (lf 123159530176596)) (node (lf 7969714099905612644488) (lf 106115691389105) (lf 508967238281003088) (lf 7969714099905612644488)) (node (lf 123708011454617) (lf 50583441154068) (lf 140203706269886) (lf 123708011454617)) (node (lf 96768433094796) (lf 139103053652125) (lf 98967321215016) (lf 96768433094796))) (node (node (lf 46732801187861) (lf 106115288703129) (lf 132506789404873) (lf 139653010145376)) (node (lf 121506840682637) (lf 14362935495) (lf 9445818463007429755056) (lf 121506840682637)) (node (lf 15369314469) (lf 48934106603593) (lf 3244303) (lf 15369314469)) (node (lf 12819226795) (lf 1008928926708973726) (lf 109963242962996) (lf 12819226795)))) (node (node (node (lf 1122313) (lf 12953460905) (lf 9445746397715736690848) (lf 1572928)) (node (lf 1252030385236410391) (lf 4362592311) (lf 16980484331) (lf 1252030385236410391)) (node (lf 14966841503) (lf 1925339) (lf 7986798647) (lf 14966841503)) (node (lf 1035923583082487970) (lf 119311441666201) (lf 85772107743256) (lf 1035923583082487970))) (node (node (lf 10537246853) (lf 32988906012692) (lf 130857454854342) (lf 1966192)) (node (lf 396334361072533512) (lf 140200686117039) (lf 140203907735783) (lf 396334361072533512)) (node (lf 123705863954589) (lf 132506252353741) (lf 69826438225983) (lf 123705863954589)) (node (lf 6789194545579406164104) (lf 68725718556701) (lf 100066027552796) (lf 6789194545579406164104))) (node (node (lf 11879587985) (lf 104465954168998) (lf 7584161893) (lf 138552693194836)) (node (lf 7969822190145161560200) (lf 1153027620231119024) (lf 132507192107241) (lf 7969822190145161560200)) (node (lf 11476967587) (lf 531476438982516758) (lf 141304358904033) (lf 11476967587)) (node (lf 129754184581260) (lf 69825498701911) (lf 109962437656616) (lf 129754184581260))) (node (node (lf 99516339626131) (lf 833265998702641304) (lf 132506789388457) (lf 139653278580836)) (node (lf 990879889489084556) (lf 57180510879817) (lf 8188248114) (lf 990879889489084556)) (node (lf 8412526037914533249156) (lf 6510288983) (lf 3178785) (lf 8412526037914533249156)) (node (lf 16040583343) (lf 53332690051153) (lf 125356405981236) (lf 16040583343))))) (node (node (node (node (lf 10872832132) (lf 62126769446953) (lf 436900846807679008) (lf 105565330604086)) (node (lf 117108257235077) (lf 4362575925) (lf 1080992018976014504) (lf 139654083887216)) (node (lf 6375612447) (lf 119310502125705) (lf 1876149) (lf 6375612447)) (node (lf 1324114368627277863) (lf 53332287332377) (lf 3178801) (lf 1324114368627277863))) (node (node (lf 110511187370117) (lf 16174686353) (lf 6980149284) (lf 125357211287616)) (node (lf 118208171548823) (lf 35738356211743) (lf 15906676941) (lf 118208171548823)) (node (lf 35736342732825) (lf 14027432077) (lf 2072701) (lf 35736342732825)) (node (lf 468396903785332744) (lf 1008925627905638600) (lf 1245208) (lf 468396903785332744))) (node (node (lf 1433759) (lf 12148056213) (lf 130857387475110) (lf 123158724870216)) (node (lf 119307817394327) (lf 1144019871287591070) (lf 140203773452463) (lf 119307817394327)) (node (lf 106113677893785) (lf 132506252353681) (lf 572022031244836926) (lf 106113677893785)) (node (lf 8560118009301034107016) (lf 123709890928845) (lf 117658213859356) (lf 8560118009301034107016))) (node (node (lf 10403094675) (lf 106115288719541) (lf 7584161865) (lf 131955757547606)) (node (lf 1286173) (lf 117111747322053) (lf 132507191877809) (lf 1286173)) (node (lf 160535408967717) (lf 122060287959238) (lf 141304224555201) (lf 160535408967717)) (node (lf 4228243495) (lf 123710025195679) (lf 126455112319016) (lf 4228243495)))) (node (node (node (lf 13221568645) (lf 11216124835161333678096) (lf 123710025113761) (lf 117659958689846)) (node (lf 7822230220957885309074) (lf 8389107765) (lf 130857723322538) (lf 7822230220957885309074)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 974951) (lf 12819112095)) (node (lf 100617059377319) (lf 6510288969) (lf 3342687) (lf 100617059377319))) (node (node (lf 110512261243017) (lf 132504104607889) (lf 1892455) (lf 139650862661696)) (node (lf 118209782210711) (lf 4228309039) (lf 69826572574823) (lf 118209782210711)) (node (lf 35736342700049) (lf 14832738445) (lf 68727664902204) (lf 35736342700049)) (node (lf 92919941079177) (lf 14832853147) (lf 123155503644696) (lf 92919941079177))) (node (node (lf 3288604689) (lf 279253416822489110) (lf 57731273498697) (lf 138551887888456)) (node (lf 119309428072601) (lf 35738289143840) (lf 62129856946257) (lf 119309428072601)) (node (lf 123708011454621) (lf 6174736469) (lf 140754603065534) (lf 123708011454621)) (node (lf 128654538793122) (lf 123709890863261) (lf 131951865233436) (lf 128654538793122))) (node (node (lf 29139004497941) (lf 106115288719513) (lf 132506789404901) (lf 126458870415456)) (node (lf 51131384602653) (lf 1026932878649892996) (lf 8892402629997261095088) (lf 51131384602653)) (node (lf 12148056227) (lf 122060220711062) (lf 3350935) (lf 12148056227)) (node (lf 12819243183) (lf 122610245099679) (lf 100067638165556) (lf 12819243183)))) (node (node (node (lf 11074183301) (lf 106114751783081) (lf 8302034753247350751392) (lf 131953610063926)) (node (lf 30238650343447) (lf 68723839311901) (lf 139104396091627) (lf 30238650343447)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 8523800663) (lf 14966579355)) (node (lf 127005875298467) (lf 119311441764505) (lf 3342703) (lf 127005875298467))) (node (node (lf 9731940485) (lf 1482805) (lf 531485236149411878) (lf 1835104)) (node (lf 1253401) (lf 106115691372719) (lf 132507192090855) (lf 1253401)) (node (lf 87046200935750735069642768) (lf 1513271053890756624) (lf 16980484317) (lf 87046200935750735069642768)) (node (lf 97318121808009) (lf 68725987057749) (lf 139648178307096) (lf 97318121808009))) (node (node (lf 10805715081) (lf 105015777091735) (lf 7047274569) (lf 125358553464916)) (node (lf 7969822190145161576596) (lf 106115691389089) (lf 508967238281003056) (lf 7969822190145161576596)) (node (lf 123708011454609) (lf 990910679573102740) (lf 141304359002353) (lf 123708011454609)) (node (lf 129754184630436) (lf 8265136760400524181660) (lf 100066832859176) (lf 129754184630436))) (node (node (lf 86321931657363) (lf 101716973658265) (lf 132506789404841) (lf 126459138850916)) (node (lf 121506572181645) (lf 15436677319) (lf 1007735) (lf 121506572181645)) (node (lf 99517145063557) (lf 5973401685) (lf 3293455) (lf 99517145063557)) (node (lf 16040452267) (lf 1144037465621479582) (lf 116560312827956) (lf 16040452267)))) (node (node (node (lf 40134926082057) (lf 11879653521) (lf 9445746396616225063072) (lf 109964048269376)) (node (lf 1252047977422454807) (lf 4362592303) (lf 16175177957) (lf 1252047977422454807)) (node (lf 1318945) (lf 15705260236) (lf 7986667575) (lf 1318945)) (node (lf 1035927981531660455) (lf 123709622493385) (lf 92369177608216) (lf 1035927981531660455))) (node (node (lf 918820095555379332) (lf 29140413874196) (lf 130857454854310) (lf 2064508)) (node (lf 84122774184073) (lf 140200686117023) (lf 132507192058031) (lf 84122774184073)) (node (lf 106113677910169) (lf 132505178579089) (lf 572024230805094494) (lf 106113677910169)) (node (lf 8560118009301034123428) (lf 123709890978005) (lf 105563585773596) (lf 8560118009301034123428))) (node (node (lf 14027071633) (lf 104465954168982) (lf 62129454227497) (lf 139652204838996)) (node (lf 1269787) (lf 1153027620231119008) (lf 141303419363565) (lf 1269787)) (node (lf 11476983971) (lf 64877092331542) (lf 141304358904001) (lf 11476983971)) (node (lf 3288719403) (lf 69825364418591) (lf 116559507521576) (lf 3288719403))) (node (node (lf 86321931657349) (lf 864792845495894168) (lf 128108474212521) (lf 131956831289446)) (node (lf 990879889489035404) (lf 57180510822408) (lf 2072805) (lf 990879889489035404)) (node (lf 1368103) (lf 5973401673) (lf 3277089) (lf 1368103)) (node (lf 1450033) (lf 53332690051105) (lf 126455917625396) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p2366479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c22c0c5990b0515ee2cc85808aef16642bd45738b3615ca020c577008115ce2b980408aeb15d4020470984e21c223a0c5610e811fee1bb83508e4f113421246eb846a1c9a372c26d0dd511ee23d86e48f7711dc3dd468b8ff61a2a3c0c781101120ee2b083e90831202614788090b8120e61de87c08f0b0bcc3c24837877a1ea23d7c0730f851e063d7878090670a3c11d47818f0201cc2d34831804606f23dac4af0a811ebe30e87af04de0b6c3e58039056e1f5c07e82b90f6a01dc072831d106605723d7c61d10620b843d785610c12186c11888050c8120d60e681d69067124441948318fae20c2419c523051e14ba3d7c7af0c6d20c614d878100da03ec06f82330a460a3c14141ef8a4620ba02ec05d03dd20be1db8530905b02b412f4809877a20222c9c3eb0836139c2a94215844e08540244589839a05822bfc5890b2615fa415c0af04bd20a61198818904f0cb419781d8904b0e343f2482387360daa410c0a906d1207e01780dc903b1484296481b8466204240cc0730479205e191832d09e1205603987b89027059433c481180e6203e147823c901b0a3c3f3480b84fa0b92404c0750f71201e2af84bd09d915f62be8040900b148427e4135808204d42bec5730b3615f2401c4ad09d92006039828f0f711ffe2578436849b09341af4445895a111230dc50d0c351ff61c2838d0b5d1fee1c283770cc11fe628885130c1d1fde11882508feb129427847f388ea12f427947f18c1e1fbe1bb87a88fdb059421243d981ce0f623f5c2990fd301d435347e784621ad23f2c07306a11f8e00e83148fc30bcc1b347df86ee0d3a3eec29904791f6e0b2823e8fb3046403547d7876a1e323eac0a906d51c2612f825d014a1c223e9c0a101a51f460c7825c8f9f13cc27a87cd865a122418f46838a1a1a0a3e5c2b9056e01223a1c56108de1d0a2bcc57908da115c2f345798af21772374c2290dd11f2616082c300911f1e05480da8f8b00a403141918322131c21f41a7803a069a3e1c4f904791f0629085308f7f02543dec3db06d51eee0c884bf087d1ee6392823c8f6f14842a147b58072051407f47b383c209423d8c193005e07123d7c3b70f191eb625e843c8ddb09b437647ab843a0b723d4c07506a11e9e29187a5877614c23d1c27304911e86284865e8f3f01bc11e479d891213ca22fc16508be06aa3cdc233050e08f23ccc06f0ef11e5e280865e8ddf098412f81f90ddd1e561db8523051614c23c9c46108451e4614e82ce8f1f0dac183836e8f1b0a3c37b478b8a061a223c4c5230a591e1e1ba83528f0b00bc189478385e610f2352c1650d491e0614786b28eff0f6c1b7477d82ca19f23bdc0990a3e094a34bc22304260122105c20b0d2e01023bcc28d04791dde0b2872e822f045c0724775832609723b9c12d05a51dc61dc83508edf01b41a8476d8536097a3b5c0ad04c11da614487688c37144c30d4769824e0b3a3b3c0a906d91d9603a876387721d861c183548ebf02a412f475d85360972341c50f0d051d6e054827104bd1d6603983528eaf01cc11f4755845613d23a9c0c503791d460bf8434855f060415782508c970504325446b88d60ccc180474f81520982238c2f308e2110a35dc2dd05ca0afc35d474d88e606fa3a5c5170a421c523a4c4930a5d1d1e088874580ba01223a1c4bd087a15341f482f48e8312f4279821b057e0fac2a9473f892e13aa39ec4b708791cee1f183668e7302940244737823e0b3a39ac4ad087d086610c80488e67064c21f421b845e086c0244731868a01220f8c05d03e2012237cc0a90df11cbe119828704751cb617c847905e9151e290852e88ab146425784550d190fde08b83b107ed013617f804d05f90e2e039838b06a515162a384f70a891cae27c84fb0a851ca610e87188e4f146415982528e4b13ec298472385e60dba390c5030b411c7e11a829d05051c76281862c8e370fa42a8471982d206f238bc3b706a90906119828d04811c561ee85428e2714242ef47118a1216aa387c341074a107a386c2bd057e0122385c1c502b6071a384c18f00911c1e14a85b48e0b05b40e147038a0617aa380c221094613d237fc1710442071a37ec19303851bee25e854e8df30bcc1b646f78a4614c237ac18b04c11bce15d854e8de3113421346ed831e1bb20f7c1ef0ddf043c02446ed856e096a375c217031e0712374c21700911b9e18a831306420bc2372c49f044a0d042b484f48dc70a5c29a46e185e6110a36fc3a300f6036236ec3b9070a0d5236dc27704f217c236cc34106291b5e1a0841e8dab156431246d3845613b2368c27504ee1762367c5030a121972366c22b09e51b2e15985428d930ee4363c12d08091b16239843e8d87049c16946c18326110a35fc3bd0a61192e0a980488af31164325456f808215bc2bc46bd8776101235dc14b00911ae611282e08d6f050c0ab80488d6b059411d46b3846608f20aec1dd03b205740e746b182620b3a357c34708351ab601c81dc8d5704b416746a9846608ea353c23104791a96118823e8d47010c02282c48d43148c297469f84f20b9234ec5230d370a2c29746998082083434bc5730b36161a34ac14d027a0122349c4c10a9d1a460b58177000d1a3e23b819303891a360c184328d17194c1be865488a71a2c33b84530cf11a2e22e844d0cfd) (ReplayFast.packedGroup 6 0xb7416f821711ad2496056836e866b0cd409984089247113c21a492187ba0d6a48fc2610232097248ec11d06dd246e17282dd057a235a48cc18f0582097248bc1bf001a0712299c5230a651ab610f86ac922b0ee42024693857a1a4a28ac4931039112e28a844a922700bc0e34911887e0c14223490f87ca1542486c4b7088d065e0cb826088cb035c00580da8387119444e417d800200140be4059837e01640e1490b80ea01bc2d5490985320a4c31649078a421e92482c17902da001a183c30705e9240e14a8901840e0b3247fc1f503f2058236bc39f0dad20d624c883491fb064c13048fb8142098247cc27911ef08a410b87cb0092098e052826291eb028436f436d81520e5c1b647b987760a6403787b891e71244478c3b50a7123be26382bd0a9d23b61c287a987721ea237ec2710df923ae179874091d309c405280da91cf09c40c981c501ba0364086821891cb16042ba48e387120d4a470c1e503c210ca46fc19311bb09c43a746fb8aae1bea380c5630e01236e03a878691af052c46b4783896e1e0a46cc4b7087d235e09d80488e631fcc4698730918b0aec16f82dd118a07c23d6c46f0f5923561f4855d0a99234e25e854d023a153a174c07105d12346118823a919f088427648cd84621dea465c2a90a321fda464c231059a09440d1823a918f047c069424380de090a3f6c4930fd92316086825e81271f2c04948c382e600f40ee81d50916073a460c1290d7922fe0fe82c6917b0dac13081f9023a0b1a458c5151161112e22587fe916312bc218411b876a14c2049c69705b901961b6836702360194058408f811e000404948af829622b611482e4914f0a9c44fc125059d08661168218913b05942134893878e0cf420f486f89f6150239cc26f0f96097412f81990e71206e13582608feb0cc42774227844e0cfc3fa474187d20d9a361c5210b270aa428c854288f70894172438783f6066a1bcc37906a50bee10386c285d30de41a8427f870e1c5a0b3c167110621bc31985a708d2206c291846908b211b4231844905f6227c44e847b04fe20a429785f50bfe17ec24883410ad213ac20d8741095a0f6c29f860484ff1124286851104fe0ba422488930576157c2c9447b851e17d423d85fa913b17f4147889c913f17cc400c3b710010ba61748674913b20a42fe481b90361802174c50d0a221a0c328866b06820e64179843d0e760c3c25b82e9063d21be437816691271984323866f05e61eb2437c463113d21a611186ac8e8712ec27841678b4e18cc0b388af1106059c45642fb915222ba0b3c1670b4d04061508101059d07461dd85c482cf18cc44181d102cd0ac629182910d7d0746291886d00da01c40e8410182020a0a157c235055d025e11a8097056109fe289850f10de186c30986170c22185417d874283a317040e888730a2618220b3c8b1110622f40b3861d0a560e3443483b7114e0d4a0b3c883117a227445583bd02ce21b403685070c7218f42e0842702c603fc01c824904fe1f242a8854f0982224a455c3b70c6d059e11b8167092622aa45ec8830a4614bc145861c917708943c048b9876e1f0245bc0df01f50aae10082ab059922762d38883113a18cc45688af905217ca456c28f0be522a6145828f0be12276441889d0c66148c45488af115a14c245ac5690c6d22ce1598540915f22bc29588b083a3074407f48b1871a0d3a457c5230a5a22b61db86370ad218f2454c8a90c3922ae283862691530e34291828b10d214c41db83530c6e18f42ae88a78c82143415182cf01720d7c1f048a5840a04bc169489d913a220a0e8c03904ce1f2c0e848a38726190a450c749113f141c31c408b8116001a44ec507113715ec31c4887876e0d3a0e8c24903a20b6a437c5130ff2186c30888870c1515ee249842282cf0a2c1038523071a1d2443782d3025e21a41a980bb035615d42bd8166913301b41a9489785761c6a44ac29b059d2166133858785ca216416f420f8b0e083a2c9c2e10b26086a449c3eb07ca012401c88429107220c31f42b18562094a448c2bb04b9220e4418632911f13fc32b488d8546222e10382870599220e44185a6911312a418f4887873220ea442c51106b9220e43680731103140c2f9487f812a097a43ec20710f704c416948798952127418f48778a2617ba355c2890d5521d6143872090e713f411a860890e3156c2b386748dab1b54317486f8542048c420486d871a0d4a077c0ef06a121ae15082ce90d3080414f82cc90cf18142ad85f090cb13fc31348638a4a08cc27e44b1820a041c2a142b58a4a0ad4258854090c301cc3cd485f8546150a42ec2a310a1216e0d1842690b30ae410d409180ce02423b4c2a30ed1215e17282df05721a5a22fc01f08bd215629282a30e29214e292871490a314943da484f85460b3238ac5170e291ed628a87b4909b14740c184510869212e232842689b70cc426d4849894614e2423c4910a71211602085950965210e07f80fd00fa0392420c20705a120fe00f846a8227146412840b5898610f2034c11300d202d22c7c3470aba107a1f0c7b7059e0b3408383e1009e15bc2c7483d8986123a2a4c41f0a92105a404c5b7072619422cdc59b0b5e0e4c323459b87220e3c2d440238046018a2ccc5e5092617a22c6c23104a5160e24c831e8083163402045718b1a)) (q (ReplayFast.packedGroup 6 0x144427c866302ca14043ab865288e303bc08283390a1a13e4344867d02ca14043ab865e867311c419c44d9851a1742238c5610a26144427f84698c32225c33443398a1a13fc3444105820a11a4039833888d3041417dc34d016e220a12ac46d08c61922082c10504aa195417d85c50f7201bc32e87db111d0bee077850f0cb2144c30683c90cb611a417d865702ca1fb4212865d0922156c29c89290de60f14261831e85f703bc28786590a2618341e4865b0722144432980b709fe197417d883f0c850bee238819911ae1f5c0b342558a0a0bec287823709f2136412a883289b30bec28281050a26136430480ef046e13e41e4881310651b5e28887f90792199a26cc2fb0a0a11a43f6863888bf130c22342fb8a0a140417d43c98abe12f437942fb8cf609fe231889c817b04a405e41e789861bca082c50d0cbe143427c85010d1214144d4867c81df03bc0f385df00e604142ec41e784fe267428880ef0bc2143c2f381e70a9217a20f3c0ef0bb214042f5829509ee1d2428285e481df1444287827f133a079c1b8839301de18a431188eb0c3d079e13f899d01de079c310807305f618b419cc4f9101d0bee288862307d2143c31485590a9a130c17d83018c3e070c43242fb85e60e6439d831f079a0ce420a41e78a22188c1f4850f0c520e541b382f30c3e007c23682fe82370e643f040ef860203ba082c2870f8503be13f899d09f203bc08282950236079c17d83c908be1ad432b445f87d20e541b3854905ed0f2628785050a92196217dc5110a1e13e417d83c883cf08dc27c865b04761414409411b852a144428784f703ce15741a0845f07d20e6408d841488bf144427c81a907931ad433141e78cce196c26c867e820b03bc28985110a1e09fc4ce810503ce0f2422f86810cd21a142a4c4bd11a9117e287845f0a2225fa1e4c1050a22143c1e4865d0d0219a426cc39f11d50f2628783c908bf0fa42a6850108bd0f26288850f0ca61fe43328667073e0f2437d83410dae0b043f987470829079e08281e705f60fa427f865d0c321a04342839508de12f41b5855304b210fa22fc659097a196a17dc2f50cca1eb433341e78a0a26ac32c41a98a0a194a082c5590aba1a12077c5130a1e13e4103846905f60a5448182d3047a229408280bb0352079c07742fb840e144413f899d05f61fd422f855913021c6c14d888a88bf19ec22f864e85f711a417d82070a22143c13f899d0fea21f42ac898107d21c6c2a6829b095a210440a84d9023e19642e683310a912606280865290fb13e433d82870d691fd627f87f4902b0e6447547f58a0a197213fc9a704fe189432a830189f20a1c40c427f934e0c0431085d900e61fd413f862c8feb01cc27f87db0c4d0c064d3830110c2177a180c9a7135a0c0440a867b13021972180c9ad02620e44288850f134e267427c828710fa264440c8659097a11bc4d5864308da007c16981ff093e1fd418049ad934e13e427f828710321ddc32b49ab8ca6196c17987ac934f176c28084f90a0a269c31686271353059441949a78a0a269627c8287134708ec4d0c1650c71267e250833b09d51df6282877c85cf0b9c18f499d8a1a19024cdc4c10091205640a8632933313e44c748c5918a1bca4cbc65507a217123d7c7af0c85265627b8748932712f421f4991899a0fec43e49678c2e147433f487d90fa17ac40a85de90fb02dc11b84f9131e21f44b3498f903219724c6c20705a5262e27b87a492bf257c30c4989823a04641b543af81f203fc1d780e4930f175c30989810c1924261fb836a8e9b24242e882950b7d003e482874c801705cc0e0800f00160d5a4c2c6e905b202bc12d4983851e1d223edc4f90fb526060b284f90ead25fe32281c30cc525f602b803085f70a4c17d497b85460a1c1674979853a0b324bbc0750f3525d6099820905a52396136825c84870a64121477982aa0b7a004c0f9001200d21aec2330ef106261ee835c81df23940c440eb81d603ba4b9c1a102cd25c60af819a92db0ed44b6496f87a214e24b6c11f08351e8e0b887a2822708d4089496b87aa0f1418f49698cae01cc2d849678cb618042d988150ce1095633b81650bfd093e12a84f9049d259614a88b892c71efc2a14961852a144c464495f852a181a4aec1d903aa12444adc1630849204e2f488130c0125661e58416894f180410385d48937126c253831e92af18043da85fe92ab13dc29741138566044a4a9c385076e25461a8842500da058c124494f829e059a4a6c32106ad252e279832509d9252624b8538928f05c4124453f8a8607ac29f4595808216524a2c5090bdd250e1da834e928306ec276493f892e0c7a49ec91f04ba05840fa82c6927709bc12f493987d20e6c20c457d8afa04da2a4c3cb073e152249bc16f02f6001a39ac17f0e6924d62528582926709e401480d291cf11dc47348c38a2e2482457c26d115d221600188c28df30e7437c46e584da1b923d3c2910f4d1e6611987989063087c418444f889e108a349c55f0d2521c61bb88848f0711d43c146d590e21b52498c565109124be16682d3053e04cc2ba4815876e0a5440a483182e620c2182c36f060a0daa493c1930dc311e437048af924e22bc3e5492d88e6110a372c6e5031e085c496800d037d24b602280330dc924ae3e5882b009124a61ea8538924f) (ReplayFast.packedGroup 6 0x64c47c422f845e13d230dc151027e012230ac477119d15b61f6854c87a7020c356834907a62532152c2a504060b322b4c3530472109a269c4f7105d119602487c910550e0e3e4870886f7062c3824159808a05621b9c383110d095e12b83730706191212bc65306f6190a015c02b00910416309895f0c32265430b40ef87060d3a05dc27111f90186012846501b2017400b81bc80b31c1c2d2403387da1542007c56d0176143c289800f0ac200cc33288970c2900ce05d856d001e158428980ef016e13e43dc83e904ae00cc269851301de02ec007856d0ac202dc3dc83e904ae00cc27c86290f3e16f2019c56107d2095c019828f0c3100ce2b083e904ae00cc11b871b11de1c34030828d0b7900ce28086290c320a642de400f8a2202ec2b680ef0a1a02dc27b861b0d0619ac0c98927001e016433e8569020a197c1ca86770d121d24343847711b21b9435b803311260f8c18f4033924e11dc37286b704da064c1b580af0dd21a3c48b803300b6107233bc50d0f2e041628681048ad30a3445785d280b309b40c9876b124e11cc48286e500b224aa007c61b04da1a0c0c985110cd61dac16583fb09ee15a436a89850d0e1a24007828f0e9219f2314c395029e0f2c41d42578576154205dc4f90c5202ec28782570176143c28986150ada1a0c33283e901de0e541b3836b05ee02bc33b855d09020d0410c8415077e1f3a33bc0bb0a1e140434086950cee18a44ca867e8d2b02ec287862909f2141412bc8190cb102ee31484f90176095c28984d39032183221cc5590a99095e05d861b0c5215b427b85130ff2140430c85050c261d242a48616817718a427c87190d2a095c05d88190c4102ee077819309f210e43708747097a263c27c80bb1032196a05dc7c309f21ebc233823d12aa0bfc17e80bb09a60b4a3a3c0ef0ada10e427c86c511aa26643ab87468f870e34451475789ee13e411e874900e6196a3a3c0b712d208f221cc5110f85095e28286950e3203bc0c986290ada13e43a383e9072a0dac1b380ad015e1d5c25e87e10872265412b44398ada03bc27c823d00de10e42e547e18ada03bc27c823d00de10e42e8475781de1a5431481930e3214143a3856d09f223543ab8257847a01bc12b85ce8eaf18a438c869501de064c28287470eae13dc3a4856d0d2a18a407781930e3214143a384f9047a01bc12b85ca8eaf03bc2b684f9047a01bc12b85d08e8f144407784f70e8e19a2396c4470e5a10fa220c7490cce11dc25e84408d2b1c64314850d09f21a2434a850d0a2219ac0778193016e1b8432888090a0a064c27b84f90cfa11843a4868708ee088411d81630ead1c6631484f90e321f8414d82c30582140440c86290ada0fec27b84f9009208f4036806f132e1714141814d116d1f0e27c87c28fc314442b685590c5213e438d85010f87206432947198a1a18a427c85010d2b206432f46298c52144c3f646298c52155611b87f484af0fa41ca836703260dac05680af0872155416087c904ae1a5410f883112b2001c02d871888730f2c263843900921a5410f89590016016c0038169038118a62b680ef0a1a02dc11b86290ab21f841f485010e361eb4160855900c21f223d6c2870fe501861e886950836018402a80ff01fa22140484629850e18ba2b6c0ef133a15b428785130c521eb432c861500e61f0c1368801051e1a02400c55b11891eb628980ef133a18a43d686088fbb0a3c33446298c5213e440c856d0c6518a628787dd050e18a23fac287115218b23eec5130fba1fb614386068fbb03bc3f0856d03261f7437087ec8fe70a342df47ed850e0e2c30f47e18a220a1c31147dd850e18822b6c99d01de13dc2b687dd0a1e144c30a82bb04da141433b87e10d020a3c3a4867f0abe08ac16e47e181de144c287861504da0aec2ad87aa8ccb143c28886648fbb144c2b6899d0c121eb407747b98ff21eb60c98733857623922b6c61d0a1e18ec2898609133a15b425e80ef08ee1cca3abc1c10b37007417f456d83860a5428984f70ada185c3a485050c2515b60e185270ada1d5c14a899d01de02dc27b89270b36141429787ad0ce21d2433647ad852a04c443d82cf053615441ed840709a618f23abc1c3052a14444ce80ef09ee1fe40c985050e8f198c3a485e90ccd1bce280862c8bd311dc4c941c38a0218fa0b3c1670cf21184326416788ce117432441058c3603bc34185110cd6249c1c5865081df143407781050bda144428985e10bae0aec0b385610e35059e28681050bda03bc28985d70a1e179c0b381c30bbe14142f28339079217a219cc4f71305070e08285e31002059e08285e3072214342f680ef0a26175c15d85110bc2143c2f385eb0ab6079c2a883ed063e14042ef87e5095223c2082c1c30fae03bc08283390ac2059c37982bb057a144c3fc83e90d6e10641ca89868de703bc08283390ac21c6c234c5110c690ce60b3850d04fe19f20b3c1c30fae03bc0828339016e1bcc1a68469057a1adc0b34469838603bc08283390de601cc234834d0a22158405b871b129e171a379c5130de60aec282860c8de714442b0871b035111c601d80fe88d313e43ee43398386143427c85051022197a0e1c10501de0ce423885610a22144c23485130ac21bcc1f4871b05760afc15e861303861adc024860b06861bee1cc841c8de7))) (q (q (ReplayFast.packedGroup 6 0x2607480090326206c05086910326206c06480a9079100260cc8625001216fc35b87a70c591ade28180e8833300240cc85c90cea03a428186730a420a5c29883bd0d6b142432a419983321902356c2970f49074635681d1052e17142e383dd10e1074635687c111720742356c1890cd106660cc868786e215a20ccc0e90152206c0cc826b032e0e743434695852e20e2343c26b0152097c1638467001a0922238c2cf025a11c42e2446780f2021400340098c3a18dc074850300121a24233803507461e5432f44678a061a241b88397110e197a004c0e90012119c1d1867d8a0619de23985e9854614843a58653051620ba233c009006a03a2004c0e904d6064404080a9073a0022074c46704e203a4317862511be16b631185250cf903a634385fb0cea16b42e487ad04661494151897b0f3603a414145ad8d0e19d42fd8467016e039c2d686770d2a0bd419c867104661494151897b056a17a234ac271032602a43b58665032e0a6c00382cf00fe0094463468788ce190446f868390aa18d233ec1930eba1c5233bc271032600bc23c81c503fe1d74166446788ce1872325c1650a0a189a233c4670c6d17b6090812b0ae917a608082cd009e15f22d6c2870bf50ab6156889e8b3b0e742b6c9210c6915a6461863489f30eec27bc2970f8111c645c85d088d723b42e0446788ce11ac1f984f708e2181227bc4f70bda197c3be872e89ef18cc1cb84ef88e6134e3e082a312f60ffc3db447390aa19a2238c5f7072e11be42a85f888d7119c234c5010c65119e3208371082e0fcc45c86030a4a0a8c22fc97b0a860ffc1a7441789fe17cc14384170bb511060cb80068873175414a85ea882f08cc4d143f38516155430143d3850e1752004c26104be034c0cc82c70086045400443c98dfa11e401ac509074d0036021810f01a6003401a4339832611dc2214191818e0642199c07700fe001a191c2a30d550c064b580fa83cf033c0c8c1450ddd02b6056806b07ee2492082c0ad121201aa05dc269032605ac49e400f8a1e003c31d40b585ee1d9a02cc06d0f3500ce37a8006801f144c007899d0066016405d87f90b46175c1f4839b016a152430b810504f215840aa883b083a0c8c456834a820b144c05d8607133a1fe400785a300b20fa427c84cd0322079c30681050ab210e4143823d098e01d432585bd07a224e20f3c0bb0a26064430985010c32257c4ca41918a2602ec303899d0ff2003c2d180330bae02d4305846700b20e6c1f484f708e60a1c0c8864b09fe1864282860d071214c41da8683082d0166019899d0a2601643fc85d70666079c30b855f097a08ac23b8807129615b42c141e78a2601640f3861306020ce430c41e78a2601641808619051e079c30843338a2601641e483330c250f2628980590602257c308899d0ff2003c2d180330bae02d4305861909ee13e41b987490c1a185c1cb84bd08ee088411d898b0a5e058c2de849107a613ba199c51300b20c044af86110c32144c0f3c5050ad101664ce833303261ccc199819303ce237419981930602267400784f70b6a01641e485b10e9217a42d943c98602003c2da85af0a0a134c2d5402185fe013401041e780662674288800f0b5a178413881931122144401985e103260c04334800f0b5a267427b8623052a079c17a892d0882198a180c0bb0a2626743fc80330bae0f2430b800f0b4602d43058611060213fc30943c9897a11dc2ab88d30432252c2b6893f09d90c062308300816b0e74179802f08f21e1405a831506420c7c1f68366817719f423480a901760cce01985da86030e3c19982fc83cf00bc23c86fd0353058c3974033860200cc0d4899d03ce144c00787f90b4618641cd81550fae20ea180c1a9133a0aec007851103ce1584180826f0ef10c062b082bb0e3616b20f3c0330a2613e40f386110c320a3c269860d0a0a11aa0f3c1e70352267415d83010a2200cc3348661079213dc1f9882f0ca50fce28880330cd213dc1e481a9133a1b5c3a485050cc50f264ce81a90576079c01985110fba0c06054893a83cf003c4ce81a90a26168c01985b5051e16bc27b83c90b661d242d88505105e16aa019c301133a06a42ad88ef0342144c01981e709fe184c23181650a0218343ed80750b7a212c212860b09220bcc29c896b107a25c422f41e784de2002019c301133a06a42ad88ef0a26003c2d182bb03ce154401983f3063e140427f85b100921f6c036890b0b3a235c1ea8470860326740d4855b0a22003c3fc85ad04de23120d4c00f035211a4180839b0b4d0c0623481a9001e11bc2d28625072e188418086770c590c0623784690352003c2d2839d060115a6269860c88df18dc0d482870ad219f4234839708de18ca2b4c4ff134906a6289867d035218244ce846907d21f520d4c4f903521a1c31381650ad2155411d456983521a1c313816509f208ec34385010c421a1c31283850352189c23185688d0f06a44d2446b8d6a184a0d4c1a908d618dc27f846f89a618fa235c4ff0aa906a60d485050c4106a633e899d0a2613dc27c81a90a0a183432a80a9050e13fc32e86f906d6190c1f9846d071e11ac32d84bd08de14bc248821509de1a0e19882fc88d70e3c103823d05a601b408f80d5003a11aa0d4c511035119f600785a68cef13dc147882e8ccb09c40c9825a8c53) (ReplayFast.packedGroup 6 0x6a61db85030d01065e03c80a101b105661388219045a029437788e8806b05642e38503006905661388081032e14fa082c18b02b1032631b80c9020a18b42f881d1035216fa0e8c02700120744176421f82e6001a0ccc3af0c050326013827100120664064821f0b59032601380c905db0bb431143098dbe0c0e043800685db0f741be835a819300243b381d105ee00240644195832a189a0ccc009004e0664138821f03261cb448f88bf04b9087e0c9827101521dac33286f500c2001a0ccc4ff0a02009c13882ed0606066410f844d01521d4413043038cae17f447685ca85db009c004868303a309c402b807703a106660cc83dd0d160d6a0f3c02f04e211fc1bd831506260bb400380a101b6017c37740c984e200bc05480db01921d6a0e8c27101520fdc02b4197814201dc06c4027804e18da0c8c26b0152065c02b40278c3a079c013810504d601e404080850112140c0c883030d16074404a8197832e119a0c8c5cd0cb2064434043038152110210fc45f0cb1084635585c083cf0024082826b00ae140c23985090bd10416082846f03ce0fcc27741e7820a1404345856c820b02a400485250546041201ac0e70cd20a5c0f340278c6e187401a8027001208440368089043e21543cd85f8843f02a445e825e842300d401380090422015c28483f309de17ca108c5010069079e33489070b8d00d601381e7006a19dc108865d06120a8c145808108e1084605482110102206c0bf821e806b079c01383030d16140c01a430980b217da181c503042302a402c82610baa05fc10842658cd206442e3421f842217ac0c885b88423116421a41e7804e079c00480570ced079e01381e70a06002442a80570bf1079e0138633046e00241c28057006b248401a40578152036406b80570ddd06a63a68906804f06a42ec826b0be2009c31082330a021554325823a8353009c1358009035217dc15188550bf202a41b5850107b61edc30141a9804e06a42ed85550c66141426987770cf506a601384688183014c203402784d6009c03680c10be2176405a8233047e059443240c1804e0304135800900b2149415188550a861ef42fc41058f7a150a013c0270c3903a63d485be816b18b42aa88b8804f0e1442a826b069a009c01ac2a301d1009e013826b0be5009e0f38009006a009c0d480a9042210bc0548009016a09940bf87670606041431c8195889a10d2082c42d09360fbc3c74027801210bc05a8035004e06a408280a90056001c0ca88ff04c9084608e836a83cf002421780b5006a0c243b34035801202a401a80d480130024320415982d206f4067c211043e0122064c10f02b20b1a061c289050e16ea056c007004a04e41088173031e06f2028c079006702140194009801218da01ac11f12f5002605680c300120254054862307ba16740674009818602b402883710012188c01a83a30c42032403680810ee216fa064c3a30c4200bc1ee827106e2034c08f80c9122a16fa064c271005e079a004c00900a20dc41cb839d0c420bdc06485bf09ef0ee41a740c3815a014427b80a1018609c429fc691049113de056866d00a214fc35a83dd0746194c017827103ce171c1dc850309ee19a235ac02f074609c41b881e710aa194c36485c683cf02040f3467582fe248a336c0ad006a14fe028827100120e7412f82f70efe0a6c09a40c981020322056c009015a14fc1ed83dd0c4602a41ce82f706dd14fe05683710a7e025405483610c45167643886228a7f0144138876d026904e6012807f028a034c09c8048826b14942a140ad815a02a409a83dd0c6902b6056853f073a0e8c42a86528a7f04d41ee83db00120bdc1b78634828b00a40a280d283cf079c0694191852e0ee43e040ad86e21674004805106e20644056806d06a20ee43cd85ba88d7231c16740ad80a209c41a683a70152097c13081f90316002417b80ad000e0094069810f058d117e2ff88ed0b9906461a683a7015209c40c8807707ef01fc0194191869a0e9c17b80c8826b149442f40c9815209c412f8261032207e40698029123a0122028c05101921e84028862f0cea03242818689076e1a2437b828b0d11014609a80c900a2033e284862080a304d431280c906e202dc281862d0a420edc06785310c460f7420280eb00a104d609a85e30012032435a866f08b2140c33983f70f820ef42e4808104d609242838163084e19b21fbc28b0ce504d642a80c9026a033c2848652819f032400480ce87930ffc1674135826a0dc44904135826a032400483c91172033c33443c981920024067828b0cd1033e13580a9073a206c12f82f703f2033a09ac5030193032430e40518a7e101420184b100a204d2064c0c90c6d0c8e16682cf040a15f2064c0c906e20c8c30283c9124217e21e4c603072e17dc1d7c28b11710c8e320832306e215b2191c3970c661904064830192ca18fa0cec3b90fdd032630e86370c8203240548686819318dc0648640833317e42e388ed0ca50326064868681d317e4329852508bd032606482610012097c0fc839d05ee033e48e82c681930e5c07480c9019e0334004839d05ee0dbc1ed83f701f60c0429b81cd091e12b4151854481930e5c06480e9864616ec23585c481930334004839d05ee02b406780cd019200f400340c981920ebc1328047033903261d7811501f1)) (q (ReplayFast.packedGroup 6 0xbbe1ba835a837f05c40df42ed86ea0d7a156c04f03ca1a62074c0e90c6d0a0e08987350a810996281863e8117022c2e841ab8c3209a42f540e98a760b2c1a682a301d1007e00f846d035503a600480e904ca1ac413dc28b0c7d09963ca85b484af209c1978817047f07dc0ae41a584d221fa074c50301d217ca0ccc4a10a7105de119823e81d3187400480e90b5e218432a40e98012028c05ac6330eb2169a051c3910ffa16aa004c641014602d407480a302ee19cc0048611019314840cb40b5814605dc31280090c2202d40644197846213f205ac6550ce602dc34a85c9016a0f242fd417b859e013c0f284b10af902d61548231052a163405a88ca82ef140405182ad0012028c30882310caa189415480b70b1a232c14380b5859a0b3c11e81e1009e040c03a857c8147028c284800902ee181c05185f1016a18b40d2817b0566188c141862c82f718b41cb82ec82ef028c2848009016a05dc30185ef04ae0a2c3014177801202d4304816b846209ea05ac50101470324004817b01461834310865d09f2171412b8295079217da051c17b0192002418480a30c5a148405a82ef0fd6187c36d85f10a0e189c01782910e920dec31540a3832e09941c285690602066413b8171075e0924017806d0e2e1744040824901b205ac0bb80a3000d0c2630386190a420c2435685bc86130c2430c419784ca065a1bdc4810dfd0bbe3f585f10db605c4124806d0ec509961dc82ee832f065c05ac5bf016a1b6c1b485f0832f0dec1b88301070e230c0cb8265079309dc1b44387873a0e1c1d7c19902e2092403680810ba2170c1db8760870f09dc0cc437b8c0e18642de8309861225942f783698102251a184c27712ca17ba0bdc63302f61872181c44d086105ee281817a85df0e141a7417b8be60e142b4817b05520bbc292813285df140c2f986330c3a1a1c1ce817b06e213fc3978631055218e41a7835308c208e4167840105f90ab628185fa8193032431b416f80f60c0a099c9630b190326004816f0c0e04cc06485010c5a0ab4176c1a50c450ab630382ad0a1217c2156c62d05660a0e118828284f7201431f422d825a0a5c16741978c06065c2fc416f845a04cc0b7800904f50a0e12987bf0f6d09ee4a285090c060a2c12b416f801208dc099822d02de175c21c85eb04af148415487c10792164a0b7c6090a0a05bc11b867b02ca0fcc468422d8a0204ca053c0a706d105be154816e8423125c44441838306116421b413382661872102c1e103ca21bc1284133840a04cc33b420582f60aa406481918a4a258c37541338a06105c09985df0baa25942f54133882e05ec15481910266180c1f988b8832317dc0b7865c82670aa4099417b80121822064c0c90c6d03a628485fa8193187400480e9072e03242e0819102f503a6074863682b3081409582d081d303240ac85bf0c4203a4158862c81d30dc407481e78a0617c2074c0e90c41064615486aa82b3032400481910b82079c1548619052e05620f3c471052e18fa0c8c0c903220aa41084191801218342de88ed0313140c2f740c9801202dc07380c9072e064430885e30c4a198415481890ce61edc1ef828b055e0c8a0d2c2b30e9506460c880c8832f0f743614191872e1a1a0c4c5010191005600a82ee82f7215430740c9819218da0b7c295119103262ed861d054603240048191034a02041b883a703121834281865d0a4209240bd816f000e028c03580df046a0a2c14141898c1218c42838255032e06220c8c1910c3906961ce86868323002430484170be604ce2aa88c88193032431280090c220aa42f1827b0266064433785030ce614842a084ad034a24420d4c443087a056c1c341338bc6189415483710c8e11b428181330ce506960bf811282670bfc089828b034a0b32064c0c90c39030602780c08193176c06483711185032615180c9001209ec28381a90266194c45c81d18a0619a2099c371073a18cc12a82ab085e0b3c09982ad059a081c45c81d10a06065c32741d1908a15120d4c67d0c120dc41ce850303520a2c36741a984aa06240cb828b0c9d065e17e83fd069d0626292859281930dc4490800904f60dc4064865903520d3a064c009019206241ce860f0bc2064622c81248313182c2ee857902490326004827b06e203220acc60d11721862064c0c90bbe0d3c1db87028193002422d80c9024b060c21a40c98c1a0d3c1db85030c3102fe13880a900ae1bd418440098012190201ac0bb006702840034027824a21aa004c0c90a1200d4312802704e203240048033032216b2019c0350c4a18841c28027001200cc01782f712421d9c31140338012009c13880c9032e00d43128621070a00cc4908622806b009c01a8029019209c400480bf00f2028437780d6817f009c01a80c9004a09c400386f5017e14fa01ac0c9004e09c400481970a1200d40ac84790d221bf20acc271032609740cb81910a12056432a86910d1606f402e889901b9056613881930322206c04a825d032e142412b81890ca6191434881bd00ba037403680810ec6171a01ac0350012009c13880c9032e00cc17c81590d0619c442e866e82b3079c138848102b21b9c0bb81c6806709c4054803300ad00d617b8009004e09c406481970ece00d4330868b06be025401980d8806b002401382f70ece032412b89210069) (ReplayFast.packedGroup 6 0xd2028c5210a1a0fbc22040358a4204d434a8034808313fc00640358a1a0832006c633008200342e581350cf21104028804108820034151867b051600d2006c041001a184c34a867b0a0610a42fe4041826a110407680eb0082038428182870207158c0bd40e18a060a1c300404181d60384151800d008211041fd850d026a0b34167804f0242040c27d87b30af903ae14480e105460034020813501d504ae2ff82f30bf103b607082a3001a01042d3844101da04ac09b85eb0ba20f241954137851604ae31f803587f600d2090c04f0a8212c40f28136806b148428687b70a8200d416640ed826a0a24075c50d059a0b3c0958121040a1a62070c00d0c11010609a844101c201040c3863c8177140c30040518ac60c22020c4410b4e0384293850d08c604d40ac8609109a01442a0854509f6094c1288109030201042c884950845014605d8051052603aa05dc50d08c6056409a84fb04a2060425985970ade048442d82d080a312b42868051026a150c1ed863d0ac603b41d28341083a105408f83c105a207fc05d40ed8a0617d2075c159026a0aac16781211089038621680e10c7e0fec145850d05560b3c081832281c310b41fd82ed0c310146286846302b204d41c480eb0402014427d885b04a1014628684630a82150c25985970ade042442d824e801b18e42d3800d0546110402880ed01c2061e2b183090b81038603a829311c60384318410791e20d3a076c563030e041c28185d501da17d41a0832e81db03b414482ce81db0e242ea8271023e03b42fc839b0152226406b41078ac6041c0c3c50302f70c242dd41078a06041c14480e0820f0fec2fa838901d60a24100838902b2118c09a82cf02420cdc17e40ed8f0e03b43ef40eb859a03ac16840e186820e942b182cd059e07fc08f870f083a0f041ed8545095a02ee10884f080a304d431e400d854a10e428682a308820fec165800d0aaa0b34292817b0a8100d60f28106801b14341bd844107f60ab4135818701c200342e885eb0d0214940288375032611dc2a082f508890036135853b0596074405d82b5006a24dc0a480a11036035c12f820903f20e9400682c6855b180c19582ac841b150416682cf03ca013c2588137841a15fc09b42a5887225dc228850d06f614ec165826b030e038434a86810bd6082415280a50f760b1a228c6950c0510e621c85b5054611041fd82ed85160ab6290850d026a0bb415644418a1a14ec165800901d216aa21cc6950b6910de11a877a866f15cc2c5833685071464141441782fe112a19cc01506ad0cbe24087008037006c0034309894625ba15ac2cb0a7602ec12440358b720ce410488e7004a00d205dc08100f202142dc80bb000d074619785e681c3143407482b5030e14940e883090bd61744028808102920dd4334864f06ee115c070859b01a50c260c384168603115c226864883a30c042f582a30a0e1434074805103a20c220c3c27b0a4a10b42868186885b1494180863e856b16d415a84178516143409a82a305590ad6286828b0a420c040c3c0e907f60a8c1764135826a061c03982b4830f17cc2818186880f149443943d38c72117421342b590da04d2152c2690ee9082613488fc83130e6417b4187899a14341bd41358a1a0ad407482a3026a0fec0c38189050e0b341678209020615f20c4c4cd05460dec0748135080e0a94281852502261bac2a1854112ae05fc04a83db095a208c3964135899a0dec15180e907f604d40c38525056a150c083828703110a96266837b054603a41fd8187054a149415a8543020e140c1e944078a4a13341bd82a301d20fec0c38406854b13341bd8503111a17ca081c103096213ec12941878512105c15182cf054a10b420b85ed0b0221740c3442d8546081c14482cc882f04d4266837b082e0622214c07505261a9a20bc29300ea04d41c3c6a70c1104d61c380e907f60a8c20b8287059a080c0838134882f1334440837a870f169c20b84cd06f60a2415182cd03fe10a427f8386885325dc266837b0a0614942a08957095a13440c986c5084617f220bc28905460b34266837b099a140c4bb84a6880f0ad42a18875020f0b3c166804f020d060e28e81828803118421443fd8a3a0ff21fbc47907ed04ce007813286730e9419c405184d60142064c5170191003608c800c87fb114434643f7873a1e12177c51b05dd0fce28d892287c3054449943df801e16321eec00f0fed028e1fd80a286570b2c1f94015865600520f9c1f312e10e1e138844908a61ec40b340af815e01221bdc37b0c7d0dd61d28374830f061c089437b86f60e1c0d082a305160ab6290854101d20fec15682cd03ca0f82156c5210f6e150416682cf07be0ab21bdc2a3051614842a0837b0a5d0dd60178374870f0e1c1ee85eb111a1a121eec38707ba18f21f7c3fb05d90f7615189030bb50ebe3ef8668870f18fc1c3863c85db0bb42a14387870e175428385210b321a6a1c3c2070516213a083c1070af9022e2e8807d01150dee26882cc85db0aac16781070645038604a80a905da19a2055c0ab01c201aa19cc39b05ea0ce21bac149010203721b4c5210a810cbe290830106d21732028c39b0152014402b430981d2140c21782f90c9e0e9401783090f6a1a120e8c38903a20d7c04a8503103619d433d430989021b62180c2970d7d)))) (q (q (q (ReplayFast.packedGroup 6 0x13e610c84f287030e0432944ef87820f3418f44b5916a055c0a184b489b3073424e81d689a70f1c268c3bf063d132e19e841e8993055c3e54465890614e209fc13f08c9131e1a181570839130e19e83c7082912fe20c805f082912f61a084f480830d3401d804086430c541898321063d12de20a841f0222055c25ac04904360cdc279410185160402259c2cb117512c6291898288eb09e423a413f84de04fa016c043005904c628c813083ff14640ff421184de08420efc26d03bd0fee1fd856a874f0fec1d343a987f60ea21ebc3fb07ad0d261fd834887eb0fec1fa441d883a18da20dc41b0c6d106620c8636882b105431b441f883e18da0a9c1530c6d055e0ab8636827b04f431b4141828218da0a1c1430c6d0f8e1f1863687870f0c31b43c1878218da1dfc3bf0c6d05560aa8636872b0e5431b439b873618da1ccc3990c6d0e961d286368827104c31b4411882218da1a3c3470c6d103e207863686870d0c31b4341868218da206c40d0c6d102e205863687d70fac31b43e787ce18da1f2c3e50c6d0fa61f48636867b0cf431b43c7878e18da1e7c3cf0c6d0f361e68636894f157431b43cb879618da0a4c1490c6d0f461e8863687430e8431b449b8ac618da24ac5590c6d12162b08636829f053c31b44838ace18da1cfc39f0c6d11e6193873e88ef155c23b428385660a0a23bc1810c81090e0b2824288b30a2c4bc412588b2143c09244758c36063c3a986ec8873120448943ef8d260fbc10d843888e709ac1f087cb04bd11b6163854e827f11b409f821a88e30b1c2a6446f864e123a1b6c3230aca08ac24b832709d90d4630d80da817f02fc152836c851b08cc146823a821b23c41a840b18162046408682e088db119416e82b70c351196137858688bf09e416c82630dd1116e257800f0261114e04c86ea83db0b7c0f6810d0e8911460f6819a888f0eec29a442f88ae22c21bcc32306f103ae21780ea830f061c31d4283850618ea222c73d0c750826104863a835306a431d44438c5218ea220c6150c750fde1fb863a887f1c8c31d443d922218ea21dc90d0c7510e6398863a885b1e0c31d442591b218ea1f7c8d30c750fb639c863a876f1eec31d437b885e15e21bcc6c10c750dd621d863a831b063431d42f385e618ea19bc4bf0c750cbe263863a8657130c31d4327896e18ea0c9c1930c750c8e23b863a861310bc242430388ea18ea0cfc42f033d0bee223863a85f310fc31d42f7888618ea176c43d0c750b462178452858f12f431d42b5885e0be2156c42f09950aae2178482854b10bc17b42a38d1e18ea150c29b05b90a7e17082df043a09f214cc28d0fd10a56193834a806b00ec01a429385321f9a13dc067022d09a614886a084bb0874172424f88c60d444798424842300bc05482010dda186a106c1650d51031e30d80c70dd908160178279038d08061ce87c681a30c44068830e83ff149436541f9876a124440e41e5877a14520efc2e505be0ae437441d1877a1fea0d5c3bd069d069603c87d2832301bc14c86a6831308cc419418788ea12dc27640bf805e0e5c05f4009801e0d9c39d83ed0011045e1d881168303003c431417b82f60a3c26c417b8c060a442dd4167801e14442fc413785660642098c5251165049e2a7812383ea123a090c3b70e210406291828102020b340ef86988237144422b84348207099c12e40b98b2a12d2028c269128d00ee01d8051050e17ca028c5030c7e0a2c01dc0510c8200ec288838d02420d4c05c835e807700ec31a40e98662135201dc03b071a1d642f9403b81d2140c28381230496046c0818685120217ac0d5891908ca010c16782cd023e049c09881ff0ba219cc01c817103aa0774245803b0955040e281811b0a0e19ec09b81030ce504de2a488d50d0212b4097c50f0605046e09b812f0a0e0fa431c817b0c76046c0b3815882f711340acc57b0c7904be0978137820618da097c12307d2152409b855d11aa13041f480af0242047c35783b50ded048e08186370a0618fc1f4812f0a0e048c08d8167113604d430b4123825e141c0748123120218f2091c453113603a4166867f12ce048a097c1030c6e03a42a4812e82472384091412f8aba235438d812f05ee05641b88740825f1cdc097415989820fa42ae82f706de04640248347059e25b41a7414d889e193a09bc36f03120daa087c10f058904be2ae834107d21bea091c0e9059e0b34091812f0d3100ee18c83cf0076210a09ac5230a2621ca090c0e9059d040e07486b081db155c42440eb891a07dc26440e985f603a414a882881d317cc07480510c8103a614d80eb0516148c14f82a101d222ac29840e981d2148c14588a10c7903a6291828b069a02dc2ae80ed0e3615442a7890f07b612e41588531076a03a4169811f12e6163c1d581030b8e16e40d288708207047c1a3810310e202e41bc410380860c7c2f0803b005903a61a680e9029a1702074c04b099a03a2076c55d0aa2153c1f5899a81d70a74304402d843200b2070c51106b5014607080510c7d0386070850d05460b3c091811f059a013c09a834d016e14843e08541076a0794074c9730d31014628680e9026a140c3b4886100a10386070850304f500b6016806281c30a2428680e9026a0cac14380518206180201ac0410c7e1a5401a82a300a100d622083fb0546) (ReplayFast.packedGroup 6 0x14c1054057886210d40f4818480a3068c26b4033916a1164171402d868a00b2012c2210871008e23184268033113421940178a02180a009c2710c6a015c1ce8013054a064c3a740138c6a015c1cb8025003209c43b5818f00a201e403680a906de0f6c14d80170066008c03080130e5608f2030c5f7006a1812011c0250c6a0064138876b031e014403c802300ae0e5c00b853b002618cc03d85ba804b18d405482710dea001c31a80a9008a005c0198271004a021c09c8061023e04b4069806d010a1acc2dd40878c6a09c40c7874e80c3005c31a8061003101ee31a8057073a18c402283b9002e23b431a803300ae0e5c01a80a906de01ec28c860480f7146417e40578032015c31a811f002e0186019889480af006431a80a904e2036c01780290e9e063c0c980570091011600c8635015209c41cd874f031e064c02286ef009206d402bc11d054a2082022c02902a6036a00cc75b0c69005e0088635008a09c405486f500ae001c03f85bf010e188400b839b07720dc43b740178c6a09c405486f500ae001c00b875b00c2064c1528766802f09c40128201008a00641fb839d0022022c2f88017001e02a43af802504e2018402e817f038e112421a40578c6a004404585f1001e02a4138876b105a05fc0c98057005e08041ce86ef00ba017c0ca847f038e10ac18b4057802218d404585f1008a01ec31080770b7e09c43b581930c3e0a943b387650735011613880a90dea0114003876b105a015c0c78193073a0a940284045815209c401280d30142011437740a1802209c405481390b7e00440548271004a03641cb8621011617c403a86dd0735022e13880a90dea00441048467017e015c310839b073a187c28183730c59014613880a9015601ac49281150762038a019c27101521bd40198051002217c413880a90dea004404587ac80a309c405486f505120a2c02880c30117008c05640518a06022c028403388ce0142009c01307061902011c2710e9e063c055401380520164050827104be0a1c14d846a8023004400981b704e206bc06280a4802709c4011874f0026004410280a1043e00440b6814500660e140098205012a008c13882630dd2071422482610a1e058c1af84270cc500ce00881690022004c138815501ba005c01982048027008c138825911f6031c011827104c61ba40e28145069a09840088007037a05e4009830d074e0d1c1554023802209c40c781ad0c3606740ad40138026008a0adc18f0c36062c0a281d100da056c0ef817b06660aec0088175046e063c30d8011035a05fc0b182cb0f0208440d882610a1e159416887ff04b505ee008818b0666091c15d829b04c2181429287b50c0211cc2b2817b03de180a108c2410ba106c612085d282b700440c7861b057105160d8815b042e08440038145014217dc0e8806d00ee1714008816304810ae60d68554842f056c0088173042d056e008827102b623dc38542638572098a10bc217000d096e00881630c0209042e7420584e2081212cc1690021085e050807b03a106c600881b104e223ec1088169000d08460b98010840b1bb41a841d184e21bb430d80d2835f004413881af00521f2c12d41b5805e0e9406d40118022077c10b8474833b096416d40a5805206f2008c011033a063c30d8271014a036c01481b5037b1f2c16d40a5833a063c30d8271014a096437482da833b09c422f81bd00521f2c1f64011818e098413880110736121445a83a50742120c10282db05361f2c01481bd038e062c12c844901a601b4221819d06660744321865b085e197a0e8c1d10ba622c42e7419d8cce21443354011818e09c40ce80110dd208a422f80a50792062c0da80d302de0e9a008c01104c20674063827105b61f2c15d802907f6071c27f82aa8023031c138822b0a5e15943e58029037a071c0c5825908fa13a406987c50022155c2858145000d0676138819d045610e20cec19d040b08a416c8708833b0e8c108802f04c2031c165827105b608140de829b0f960aec12c847f02fe062c1f083fb0a06156442988670cbe0ccc0ce45598cce1564335419d833a174a2acc44b0cc5155e03d800688871a14344842f0c9d0fb623a82da84c309c40c9844304c206f401483ec84c305a40c9827104c2028410f455584e20b6a0a0c153028201222a4c153068610722a2c1e10d31150e1cf85418682107a29fc5a1051e16d2299c3a5103d14be13c822b05b5085e10b861a8a4f1b442d282730b3d083e2b9820e8a2f0df41ac85130ad9133e136848303be145c0a186e905b911ce136822b08e622d416e4473916a145a1f9c8b50da50f263e587d112550bf63d083c90b6e0e341e485b7007618bc1a9806d0f45042645a847a81730bbc1af83f30862113c02682fd021207a426780b887931e2c284865f04ee14bc328802f07920dc41c284730102149a298c48106820c5a1e4c3c90ba6142432f834f0a12197c1de878a8a5f1e2c284865f07120d3c1de83c90ba511ce15885d2828b01e405084728157028403b81450156012222bc4570861149e0a480dc8a3b0f94238451987b60fa41c786c68a2f1f2c0ab81de847f0bd417641d9847e076228ac21305b9144618c831d09551416148854689f7085427844598286055c02442cf868e1072080c2910a65013e22c82cf009e040225ec4810979)) (q (ReplayFast.packedGroup 6 0xf3c2e043098786170209dc13b0b8100e601c85c081eb03d42e040f781ee170201ec03d0b8101fe03f85c08297052c2e04147828e170203bc0770b8101f603e85c0810302042e0430787aa1702078c0f10b8103ce07985c085fb14ec1fd42c98a760b22156c53b05590be629d83f885b3153432042d18aa21902163c54f0c810b0e2a9864085830fac32042bf890a190215ec32b0c810aee1f886408573131432042b7857e1902157c2bd0c810aae1608640854f0b0c320429d865e190214ac2bb0c810a362608640851312e43204283858e1902131c54b0c8109862af864084bf156c32040b98a3602e212dc297088d095e18d8256836705a40d9424d8a36115a04dc51f013503661d280d882db0c6c0b6407b845601ea11cc3a50a9105ce24b846e82b70e4c318400d801a18ca081c055052902ee08680ba81db0f9432040e1807618cc28080cf835e18fa04fc633013b00ec2d34087892a190201ac267010e040a013c0cf013a17cc02080270c6600d41c2803b06a60d3c30480e104720ed445380ed0c7a056c14e8577013e0f7a067c72f0be502762f9872f008217cc013809d09fe26842ed409d8c6600ec2d3838501c2004a020c24d0c7d009e2f9824d004d00d60208640804f0f6c3198287006a009c1c2834f0c120ffc3c84027870a003c14380270076092c2d380cf0026056c2bb809d06bd033e1c2834f0bb60ffc4c640358c660a1c01a86410c7a18fc47685c108ee03b42a684b912d500de02180cf006e05cc0ee424d835a18ca123c4a70c81091619887e284830fa4320423f84f2031a11ec22b116a082a068c4e109ba034207fc0ff0b8103ee07d85c0845f0e641f1841c810b099c45a88590992021210fc345045d050e45a8142842f0f142e04211821a193a061c5130185048e2848122841b14242f941e7815618e20d7c2330a46003c27e41998a061e642f7418f87c6063a093c8e30be9048e1c6838080df01c403785f6821b126c08683c11091043627f85030332125c24d8123021a140429c83d103d2049c3208633035e00343d685f08333126c0cc41af824e19040d78633001a17c410685d8821b126c091810d03330c7c2778198821b049c32084970a0218cc006861f03ce0e2424d82110b8201d4086421189360f4442441af8c4e003432b4123824608420d3c17f034d048e10f85c10936125c2818501024e13fc29c83b5035e08fc112823d05c2048c10b82410b4e04fc12282c9023a036417a8259049a091c3064259892e11bc0f9843a849b060c1848802848f1fc42f7424588220e9427884f506120c9a120c7990c660ba42fc4217844a126c24b8539076a087c2e085030a0209042d381a3042d090624b849b0a7208f41708123024e090211fc225092e14040d785df0936140c2ea8539076a087c2e08127047a0b8409187ef0bc208fc2d38241827e0e6c4c482c8847f1e642ea41af8936087c2e085010a0608ac10585a7035e085e3cc85f6835f08ac24d84970a7208f417285030416169c1b68217054a0ed410f85c100e21fec11f84f109ea12340dd81ae847f102c20883670f3217e2091c4bb024508f622c84130e85087e24d83d11291085e11584bc84230c7c1e68930841f01c41aa420b82aa1a7a093c1270936128c2778538824f126c25c854d092e12e424d83eb09f60fac24b849b068e049c02442098be21f5c3164205903a18b2101c0cf02e6075206bc00f10ed023604685c081a7035c18380d2840314743204009873a00bc240842d05e600241904149829217020f8c3b507760d5c041c0830b8107be1e585c082870e7c0a18540829f053c2e041ed89261a720f5c5b5086e19a20f0c165051906160c284d703c2078c1ee41b389b206cc2c441e9844212f20d2c26b034904de1d6831e818309bc42b861b056e1452025c1fd0281007e12581a10c8202dc2af8225024a07bc00f891b04fa07a438682bd048a07aa00fc137058e157c16583910a261334025870d0aa60f6c46085c3003e025c15780c1041d012e28984cd009607b42e1801f012e0abc10741ef8abe092c05b816303d21c3415e81eb0b8207b61c888c107b611c20f5c2c70abe089c11281a1029621a435d849904fa142418f8973075a11c20f4c55f08d906260b2818883a30c9c1f941cd80de1aca052c8b5072a0efc1f1841908b20d9c15283b68137026c05241c7894a0c7a0e2c0130c1d06f62da803b0cb9017602e84f0836f073424741b18c0e183401d85a281bb037432b41af89ca13740eb40dd81ba189a0d6c385110d068e038838d06a906761c4834e832b0d2c20e418f873610620c5c1bb05f106160f481eb07b905ee38e85f082f31a5c170417582aa09d4084416d8952159411282571261056e4ba8027125e080c2ba414586860eaa0a1c341060612d2043c08704bd03661a080d8809f0a2c11a829d009d04e611284f4826f157c1f7411b875a107208ac3a50831037601d85b081b70dfc289824d023503660a0841c818f120c12e40c584da20043204057872a0d9a022c5db0c1201142d3402180ae00842b8858481870e5409b40bf8a4a0a0a056c14303e20b72055c49308ba108a052c2a704a5003601d800c80c3135c03084d481430d041d2841c810b22d416f808505b9022e03a835c810f07b416e40858286086a03dc8b5097901e6243823e80c3) (ReplayFast.packedGroup 6 0xed440e803100320efc06e83ad021a18b402f8155014102260fc801880bf006424883b5103a1244086849f020100c61df801909220ed40868031103a1972018c01909220ed40868031103a16d2018c309076a068a00cc10d048e00c4044828d01620eb41df830901b2006402f81bc8033091c044828d006202c41d680d906120efc086801906820824057822f083a0dc431983b501ce180c3f285b481cf0ed43eb85f905d21682058c7cd0113091c04440af88b20abc0574031893e0cb4248810d0062040407386490cae0e24058848900320c7c2fe8837061102c607380310cae192412380cb0cc604a417783db016104a6123832d023708042c140e7848e046c180846104aa0a0c07385dc8237124421141018c9e1e4c33d40cb84820b6202bc24100ad02be45a840d015e1162044c32d09320c7c1d682d8810b1f0c1c485a88063126419684d0803312242698489065a0c7c319830900620064044827504ce0b2c25683b5010a068c29381830b4500c600c808904ea09cc13384e10912137c26e84ad065a04342da831f02360efc1848283096a18cc0188071045e238c3274089803212b4086808904d609dc28480cb0c5a046c14180dd893e0032065c489065a037404484df003209dc13584e1065a12441da810d07b20eb41488547051a050420e849f0195021624883b5027d017e24883b50dc5006600c80850a12017c24f8089021a122426f832d092200341468283020219ec49a83ad01b20532080c3b50a6a0a5c06ec309063d017e24f8019011212241968491076a0434316831f0c4e0eb41df863300be2074141844d12a102260868489065a12441da831f077e0c2404481010c59022637181bc8033127c271848909ba0cb424883b5021a13340448137034206fc0bf81fb02520c7c1df81b101ba144c00c804f03790066256862d103a006414141378112127c24484ad065a12441da810d026e04a418f83bf0c6606c406e81390bb218b40c1813f903a0a0a09cc4ad007600342cf83fd050504de256810d066e04dc146408989c613742568491076a043404481fb066e0a340df8137903a046a044c4e309ba050404481bf02ea127c270848909be0cb424883b5019604dc20e40cb821a12b41b883a107360e9431980cb05060dec09c81830c16113c30941398bca178405c85dc823717ac0c18618811305d424f8489065a12441da810d0112067c18f8283077e032e00682048113050427084df09ba0cb408681710dfe092404480810196046c1ec412988b2042208ec14f05c9041e15b82af009103be2408341116a1b32073c32305b20b1c205811d09f103460938632817b080418f40b1848e0b62057c28d0585017e1b883770faa188a02dc29505a100c63198275076a043402d8491103a00c403885b480b70cb41848582806320743fd86688003140c2b2800105060b6401883ad126100c62b2800105060b1c15b821b055e0124018831f021a00042b28283058e0adc16c83f5052a086c1578049006214041b684971292096427880e706c60d9402d805f05ca09f406a808b80fe01dc021c1b7000d00c6250833f09e1001630585ef0c1a0e2c2d140018946010c00282f300021594280810d02ee140c018813f0b4e01bc05e40318062145c306808b0bdd00c6329860f053217e2002c00106321404021856509fe0c0c17b82ed066e02bc002803104f207cc0d4819b00060bc4068821f02ee00fc0ed403180860c0c1768337000a186c2b2847a800b128c021830305ee1404000850305da02bc0028565021a05dc29c834b076a0cc405180ef0811001619b83190aca13fc181810d033609f4002800305e2041c10f853900620eb418983110752139c058843e820f138c27082e512fa0c42057c0af126102f636e8632815f140c2b2813f0b4e010c18182ed066e0004280810d076a085c29b83ad0252087c05783a9014602f41228408815f02bc21f40ef8252169a000c043060615940778107000204e4222831f067612844cf821f0a720d2c19b8329062200c409f819b05ed04e602183030aca04e41ba899f063e125c11281868273010c181856502f903be0218565060603bc0be830302be0dd40b9899f063d03be021830305da010c1818565064e03ba083c501008615941818007020e04e40bec42501dd04e6181856502720cec18f8327092e08942764139860604342b28479063e1284175834b09ea13ac2288375027e0ea4187410780861594181842d01df0c7c19d84a1027102f62d3806f0179010e2808631008604343198107077218cc077810c82ef085c29c416d84f2051c1724107842e24c2021c6310aca05b424b810d06360c9c281836d09fe041c2fb86570bbe05940bb806d1262089407384f10692015402f804301f303e40ee817d01c9041e2b2810d071e05b424b810686970c8c3aa416d82da0c7a1a2c62b021a18b21a1c39504820daa199c03901f9005600a80fe865f020c0f7835686570af416c82fb04820bd2190c03900c50aae38482ab00910a9e15382d0827b106425f813d00910b9e2058219893213ea0fac28d058d0176144848f058e07d4024834700ba107a088c3410a86120420a811101da08643ce82e681cf039c1eb403f81ce00fa071c0e701c5023e073808e81f303e42e040fd81fa170209ec13d0b810c5e1e885c0861b))) (q (q (ReplayFast.packedGroup 6 0x136011863900ba17ac2d380770099022615e82c680ef169c04481e10c050136011815504960afc026865d00ee01fe17081290d2d01de15f810700fe01dc11c81b70c9d01de1da8241075d0176011863900ee017404482910a46167c15f87490b660534112808708b20abc04dc2c302be03b449a4087844a0afc17082b7010e041a044c2bf02aa09d40d1405d80460afc31c80890152167c0558155074218f4112809b0172017416184190512134202ec023057e02e416080ed063e073c24c805c81730f1c265409b82aa0afc15b809b020d02a631c80770046029c054829301630afc300814d058d02a615f82b7020e1a5c0ab81e10125029e24982688113022403b409b868e054c120805e812718040a6808681130ac43194077804601dc15f809301120502049c2bf056e1a5c08e808984ea169a043c347044e08640b9808381da0c7a03bc0230c72053c15f80770baa167c3eb807f05c208940df407f829e0afc15b8107055e1a5c03482e480ef053c15f805700ee0b84112880d0c0101de0a7824b057e0adc08382af0d2e0b9413e806906120c3431e814d068e086418f4069807203fc1998077019a045c09e4057892606c2027c0b10d2e0b0402d404d8046053c28482bf009a09f414f819f05c901360f78023029e0afc1d08083002a0cbc20f80fb061601a2014c26f0125008e01485010045011628480e10be5008e30e802301c2083401440238b4e015c0268029015218fc0148023034218e4055863d048e013c03f8359008901fe12382210342071403a816701120c9408d4075889a18c41bf802080af1424014404d8c7e18e40268247037d01362f9861d00520e840118639015618f4027804d0482015c0f984c3054a02f2027c3a10221013631e82f50c6a0134141832305d90136118844d013618c41bf80db009a04e2014c023009e1874319803b0b4e01d428185f312ee09c40438149062e06d4155802900720ccc08280ff00ce01fc00340758046013c30e86390c6600ec2d380b90736012c18b8075010e090406582d103fa12b41ac810f0472012408c80a704ee04bc0954075850e01d41c340b98c721874319804f021a18f4440803b0b4e021c31a80b901ba0e944bb808702920c5c29c841901da21e206ec10d010e182c3c388db00da052418b80ff0a72040c43c80ed083502e622e8429062e027e423842281130a0c19184f2809f013c04f861c809f18e4011861d0c7e02e4027824701b9013e1ac80130736090431981a103da18f41108089032a0ef40ce804e832b09041cd8149032a10640dbc3b50339054e0a982ce81130d0404484bc832b18f41ac801303420654027c04f0c1502e605c82470c7a07b431f40b9817218ca0dac2c1054d02e605c863e832b05241d281b6817307b431e80b9089a059c24c84a5017902e60f6863d084612440f481670c6a0ddc05c863082e305c413b8100821f043404382410736012c06582d1079a07f408786a30329046612080cb05a207f408782c5023206d20b3c2830881008e2ed81670a12008c0fcc63903c217ca0b3c1bd04ca18cc0b38023052e0ef437b41678c7202740b3871c83e70a2406541db8432089c18f41cf85120b0417341678c72027428486330562008a02cc38d00b1027613f85f080b30594127404b810e0904065841900960b42011c0230c3a027431985090be603842d34023804605240b385d90bd6021c08683170a7212742548503063e01642ea41678046059c086863e802f142400b41678c72008c0b38463029218f4103863f010e0c5c29c8491093a12a418f80ed09b6106a0e5c27f0c71059e0a4862d010e0c5c29c8503092221e42f880ed02ca106420083a50c3d008e31c80230c66059c0dfc0ab0c79059e0f78149048e150c00a40a982ce02a406b41b7848e0d0420e841f058203b41868031063e0a2427d40238bb618740a481b7048e008c1d28341083e107401882c1042a13ec146802b06420122011c149037a02040118163049209ac34e86090c620e241a783b50a5614a407d80df0e3d008e0118638837b18e413f85f2836f187431e80d583da18e2034c41901aa090403441b188c6108a0d4c26d0352087405841a9852a09b43e884588113022420a411183d200bc04481110a6102a6054834283470b9416f819f856e1a5a0cdc21d04da0b6a00ac1ef0742020c00a418f85c20b0434b405981da106420d83a50206016407f40038006073c1014187878205540c740f785760ec434b833301e7041c17040e9890e0bd405f82ed01da12b4074841a807b089441a81d703ba072c07a80f701e600e401e804905c21f64003417d81da016a03ec07d01fd017e02f841e82ef098413a814705be0b9415b821a82e7106c04484f082bf0b8420784f0829b12b40c182828127215c09d814b0125050616e82df0426116209fc157115903f6114810680fb053c03e841b022e03f209cc28712c20f742a282cc826f0a6c0838295068e17bc20d841f046a09041d085f90ef61682094c2c105a1029e1cd82c1014d0406040824881cf090416840dd8d3a124c31e40d9852a0b1a058c295057e0b8a01ac295006902be0f78395029e0ce407f40a1814218fa00ac015065d0286280800c80bf00c420e84f1075a0be41314031926a006424883b5021a0efc06e8031116a0812018c0190922) (ReplayFast.packedGroup 6 0xc31c8009001e000401985db000218f4051825f043a031400e80d7005617dc2d5860d005a14dc10b8307063e022415e829b020e0f7401c817f03160772016c25f059614e424884a9093a061418f809700c212b416382d905ae03da015c94304be027a007c0030012001431c85db018a003c266844d0146097c10e801d00560ed429b802d07b6100c2028331023e0a7c083803900c606e40ee402d84be0b6416880eb020e00e44ae402b84be113404f400f843a097c31e84a31262003c015815d007203d4083829e80570874015801c8013001400485da805700f41448940804f00d4304402184e6007411486e9020e04ec16f401d85ba0b940a58106801f097c15781f48013051c13c825f05be03f40b64005800a1404002861d004e000a002c61d005618fc30e8005000618e401d804100120074284800f0b41007600e820d052e0eec12d8725084208ea00ec1710be6003e34e84210e5d002602085a70c7a0074016820d052e0eec31e87250476058c004863100421822004c2970776003c392823b02c604b4169822d03c618f411081a1114e1a643188053005e120420481c106fa05fc31a8435001100b6211822102e217cc0228529008618c43048271005901160b8878d0be500861388024803b169c0d0802102e20072010c38f077604b414b8773045a1af419a81e302161a6200ec69d071e18f411081a10be6003c3c680450c120bfc0108271003a0a8a022c5290087003c0cb403b81aa1872016c3a3005e120421c88f503e2006e385801a800b0014280802d0bb2000c00280278a06009a01bc07300b100b60028469000a140c1a6802d004e000a016c0050c72140c04e402b8076011431940058bb606f42848004804701240158062803309ac0b18937034a069c47d40058082000e0018023000a0afc02e82c6800b000c01182bf020e055c11182e480070014011801904f2169c13982bf0a0200b412080e7056e041c15782d7006e14e425f841b093a0e6402a8003008601bc3cc80d080870ccc04880fe806f0afc01680e7020e0adc14d850104f2169c1368273062e0f041e6808f01c614dc01b80d7033208d4129809500b60c7a016c2bf04f209b4139802d053e116402185390952127404182d080870afc02582c3057213ba016c2bf0a0209e41368273056e041c16b80b3008e023c021802d04f20afc2808273020e0b5c023808f04da0adc05983c101c613bc24e803700b701ac0d980068087041c15b82bf01da098c0718043009b21e429c40438a6e01ac01b804309dd011e18b807d005b12fc0a2841a8033006401182bf000a0a5406c817d00b6011c02584590a720ae44444019800a0064016404b857e0b042068178803300640118155008f008c15f807e8033001400c802d8a0609f200cc02304ea02dc002810d057e0b5416b82af020e0a6c31c8019005a08e4243804d008e0e6c065804b083a015429b836703b20a941ba832a808f140416c84ad008d013605c827f0bdd011e17a80d70c6608d4128829902fe17540c182f6805b0f6c120802c806718e422e863c805b140431980d7005a0ddc1ad402d8bc207842fc4019862e01a2002c63f009a008c0d48005009a008c15f80190c7a08ac016803305c6011c14682c3081e0afc11584f1058603b4049402d809a006431e8005004608ac15f802d08b20a3404d402d804609cc13c82bf053d0066002804d004618e405382bf043a02a2002c02d0032008c0838157009a0adc3748295057e017c1a3817308360a2401884f5027e00c403d829b04e609e40dd82570a460a440eb81c9063e0a041df82350009017e0f3863c805b0064011810702ae013415b86e9055e0afc01c802d00be0d1c0f9841b0062057202fc023057e013415b8107003204fc0ab86e90c7218f422e849300be0cc426a84ad05b1017e01c841b00c60c340dc81dd03aa122c255402d8dd2082c01c815700ee0d1c016805f083607bc1d5407780721ba431c863d0926148c29683b5066603fc03380e5063a14440ae40198046041c15f804d027e008c1208263020e055c02682b70dd218e415f827304f201dc043852305221d2431e834701de13c402f83ab0032073409b408780460134139810702ae01f40f7850a80fb00e4199827b01fd01de13c827304c6041c0ab853f0a461d24043863c80bb02b416f404d8c7e176c026805d00fa008c15f805b00ed01f601182bf009a017403b80350162116405e8601051a01f205ec6390046013402e8077057e0a541608697048602a2058c2bf052a063a03ec2bf01b101de01182bf00ee0b4415f82c101da1a5c1708459081e01f430b828d09f6024e10c81c680fb0afc1608697015201f405880930a1206ac31940938482048a03ec191015101de01182bf056e041c34b8157019a01f409a8617068e024c05e817308360ed403b820f0c65024e1a380ed04c6076a03ec02302ae1a5c15f80390c12024c31e814d068e13ec00c807c819b041c0ab82b70d2e02dc15f8237101502f61b884c702b5017602b8638809f12c431c404d809a008c15f805d0b4e013c30c40b9857e175c2cf804f84de0554027405d809a008c15f863900ba168c05585b30172116414680d8817318e401182bf052a02ac35c85b28153053c17040778c2e0a24269405d80460afc02e814104de182202ec2950c11)) (q (ReplayFast.packedGroup 5 0x124c2a385091151002e05086f2801300140038639002a070c24985050001001e00280010c72001c05084930516151a003c0090de6005c00280010b4e1e640f780070a02003c30c4007829e0004136819b05361f2c29282330f6a00e4199819301fe037c0338831050a001c0e4816902c1002628485f3009e00162ed8013001600140048509003600042f98609019218d200dc001074214842f98609055204ca004c0090c3900560a480148027002c1d0863d044209c40098481005e009447a801b0a61004e005801306b218f417a83790026092c05b80010a1a01d431c400b801208342d380e10c39002631e823d0c7a002428485a108e614242f780010016114c2fc400b81860002004c63d001211cc304400980021434086816a800b18f4086800101420d142f5823d021a142400085b508e6186400280090016114c334400b86460e5401180a5001624d40e84023916a0f1c19e84b68017029418f4009821a180c2da861900021434327815b046200243348099049a1dec29e836080130e54152879900ca02ba002c10d08e618642848603116a08940008341000a0e7c240807b01de00c449a84a50932050c20f8415055a055c1f181fb03ee19a415a800b00120c5401f81b903a90086006861c803f1434203401d831a1ca2007c2b3018607aa002c8b5029e07bc2a14003916a09cc115811c8003007431c800100ae00140118003004e098431e4003801e000c00e8001000a007c31e401d8002000c3d380050002008c31c801d0066056200ec2610042176a007c00100061e9c00180010046001431c801d08c600ac249802d0242003a016c27512b60402015c023000a18f40bb85a6803b000c0008023000a0b2c31c8527003a00cc31e849312a600ac2cf85ab011a1e8a015c1710e25008e2f981af0001007613082250039003e2498788800309940e1800080130a8446640018c7e0004004800f0bee1e642d5400f80060ee4051834e801300042f9863903c2001400480030baa23b42ef400984f2097c12e87ab02a2041a000c63f000200243198639000a097c2f980370b4d000600481a1000a097c31c8147018200ac000800f0bee1834352806d005a00d410b830701120c7a007c00504be18e40a38463034200f40118217060e0c7c24e8089057a022c0074023800a051c12f8539005a1244254849d00da0c7c09380f705b20b441d984ad053a0adc07884d50d2e0cc4011403d8c7200ee0b283d2806b001401682170a6e003a016c25f0a7203fc01c81d301e50006002802b000218f2015c00504be030431c8009024a17bc0b286f0801f001415b81070d2e00e407c4009800a) (q (ReplayFast.packedGroup 4 0x1e00186390076000c0038001099a005c0a781a1001e120c18b84650052124400485030bde21e408981ff0262061c0bf83db095a106421e8078801f18e400084cd08c6068430182750102040400c861908aa1bac08981ff026202fc04a817f07b612b4243830501a60bea003c0051105000e0078007002e053c00180130c7a12cc2f940138c7202ac003c003002618f400e810d044a22d42f5820b0b4e209400b88b5044a082c2d3814f03be0b8400083b50716001c1a080ef00f6106c0fe893507ce0b22009c017029e000c31c80050002133422e80210baa17ac241831708ca124443c888300360054009845b03fe03a41ed81148043007c267863e803f007c00040038002002c00b80210c7a000c2ed402183ce099200bc0050c66005c2d3807110d9005e0008017001e05d431e863903ca099200ec0bb0c05005e0fc82b1001e0004002800d002e006c14c801480370554008826f0bd6120c42b401782aa175430186db018d00560aa85d7047e1862009c5eb0906061c026400f8002002e0028020801318e42318001095e1c9c028844a800b08340e58004800f08443264005800e001400085010bd618e429087490a120a3c2ea4007800a000431c8009000e004c00780010016004e0aa82790a6600bc000863902de007420b8728801f) (ReplayFast.packedGroup 3 0x10006033c2f9400189fe0002001c5070003000c31985090be60604000400380020d34006861d00060e1400280070c7e18f41a783b51261001e0018385000a0d3400380b70c7e02d4440400780060e1427b800500020d34006800702f6001c00280090e4216d2004c007003e133400180010052220417e400780020d34006861d0b4e007c01e80110bb500160d68003800a18cc000800b0c72000c0038189002e053c004800f0be609d4084863c801f002400380010006005c0a7850d000a25cc1da863d0062089445a80a905360da425684f1068202141a740098c72000c231857b000f18fc003810d0c79))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2366479 : (runProg 6 (evenMask 217) (s2366479,get4 s2366479 0) p2366479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h22 h28 h33 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u67 := (R u33 Z3913 33)
  have u86 := (R u33 (R Z4003 u22 22) 33)
  have u29 := (R (R u33 Z4051 33) u93 93)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2366479 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1187,Z2450,Z4030⟩,⟨Z478,(R (R u29 Z1469 29) u157 157),Z2692,Z4160⟩,⟨(R u7 Z707 7),(R (R Z1843 u35 35) u164 164),(R u122 (R u121 Z2978 121) 122),(R u7 Z707 7)⟩,⟨Z922,(R u60 Z2233 60),Z3491,Z922⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u86 Z1221 86),Z2554,Z4070⟩,⟨Z522,(R u29 Z1556 29),Z2793,Z522⟩,⟨Z761,(R u101 Z1932 101),(R u57 Z3106 57),Z761⟩,⟨Z970,Z2262,Z3942,Z970⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1313 u58 58) u154 154),(R Z2643 u113 113),(R u33 Z4101 33)⟩,⟨Z575,Z1597,Z2841,Z575⟩,⟨Z791,Z2054,(R (R Z3233 u64 64) u191 191),Z791⟩,⟨Z1019,Z2358,(R u33 Z3966 33),Z1019⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1391 u89 89) u123 123),(R u60 Z2661 60),Z4140⟩,⟨Z626,(R Z1656 u94 94),Z2888,Z626⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2195 u35 35) u171 171),Z3300,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1135 7),(R (R Z2404 u39 39) u45 45),Z3991,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1202,(R (R Z2461 u64 64) u176 176),(R u33 Z4036 33)⟩,⟨Z482,(R u29 Z1503 29),(R u101 Z2729 101),Z4167⟩,⟨(R u7 Z723 7),Z1854,(R u122 (R u121 Z2982 121) 122),(R u7 Z723 7)⟩,⟨(R (R Z943 u3 3) u17 17),(R u60 Z2237 60),Z3548,(R (R Z943 u3 3) u17 17)⟩⟩,⟨⟨Z184,Z1225,(R (R (R Z2567 u34 34) u58 58) u178 178),Z4074⟩,⟨Z529,Z1560,(R u86 Z2799 86),Z529⟩,⟨Z771,(R u101 Z1936 101),Z3166,Z771⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2272 u124 124),Z3948,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1335 u89 89) u94 94),Z2647,Z4108⟩,⟨Z581,(R Z1605 u93 93),(R Z2855 u103 103),Z581⟩,⟨Z797,(R Z2059 u103 103),Z3247,Z797⟩,⟨Z1023,Z2367,Z3973,Z1023⟩⟩,⟨⟨(R u65 Z424 65),Z1422,(R u60 Z2665 60),Z4145⟩,⟨Z653,Z1750,Z2902,Z653⟩,⟨(R u86 Z891 86),(R Z2218 u105 105),Z3310,(R u86 Z891 86)⟩,⟨(R u7 Z1148 7),Z2414,Z3995,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u86 Z1209 86),Z2472,Z4043⟩,⟨Z490,(R u29 Z1510 29),Z2753,Z490⟩,⟨(R u71 Z740 71),Z1867,(R u60 (R u57 Z3002 57) 60),(R u71 Z740 71)⟩,⟨Z950,(R u60 Z2242 60),Z3816,Z950⟩⟩,⟨⟨(R Z188 u67 67),(R u57 Z1239 57),(R (R (R Z2615 u35 35) u49 49) u179 179),(R u33 Z4079 33)⟩,⟨(R Z540 u67 67),(R u29 Z1565 29),Z2815,(R Z540 u67 67)⟩,⟨Z777,Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190),Z777⟩,⟨Z1000,(R u101 Z2317 101),Z3954,Z1000⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1363 u28 28) u155 155),Z2651,Z4113⟩,⟨Z592,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2863,Z592⟩,⟨Z801,(R (R (R Z2140 u41 41) u58 58) u170 170),(R (R Z3260 u123 123) u125 125),Z801⟩,⟨(R u86 Z1114 86),Z2371,Z3978,(R u86 Z1114 86)⟩⟩,⟨⟨Z453,Z1428,Z2676,Z4149⟩,⟨Z683,(R Z1763 u97 97),Z2909,Z683⟩,⟨(R u86 Z901 86),Z2223,Z3357,(R u86 Z901 86)⟩,⟨(R u71 Z1165 71),Z2424,Z4019,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1215,Z2484,Z4048⟩,⟨Z503,Z1519,(R u86 Z2783 86),Z503⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),(R u57 Z3012 57),(R u71 Z748 71)⟩,⟨Z961,Z2254,Z3854,Z961⟩⟩,⟨⟨(R u86 Z287 86),Z1305,Z2626,(R u33 Z4091 33)⟩,⟨Z547,Z1585,Z2834,Z547⟩,⟨Z785,Z2048,(R (R Z3208 u94 94) u125 125),Z785⟩,⟨Z1010,Z2342,Z3960,Z1010⟩⟩,⟨⟨(R u71 Z366 71),Z1384,(R u60 Z2656 60),Z4135⟩,⟨Z596,Z1641,(R (R Z2884 u64 64) u184 184),Z596⟩,⟨Z808,Z2170,Z3293,Z808⟩,⟨(R (R u86 Z1126 86) u94 94),Z2380,Z3984,(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨Z469,Z1437,Z2683,Z4154⟩,⟨(R Z699 u94 94),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2922 57),(R Z699 u94 94)⟩,⟨Z906,Z2227,Z3390,Z906⟩,⟨(R u71 Z1172 71),(R Z2434 u103 103),Z4026,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1191,(R (R Z2456 u64 64) u176 176),Z4032⟩,⟨Z479,(R (R u29 Z1470 29) u157 157),(R Z2694 u124 124),Z4161⟩,⟨(R u7 Z710 7),Z1848,(R u122 (R u121 Z2979 121) 122),(R u7 Z710 7)⟩,⟨Z926,Z2234,Z3501,Z926⟩⟩,⟨⟨Z179,(R u86 Z1222 86),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z4071⟩,⟨Z523,(R u29 Z1557 29),(R u86 Z2794 86),Z523⟩,⟨Z764,(R u101 Z1933 101),(R u57 (R u29 Z3112 29) 57),Z764⟩,⟨Z971,Z2264,Z3943,Z971⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2644 u113 113) u123 123),Z4105⟩,⟨Z576,Z1598,Z2843,Z576⟩,⟨Z794,Z2055,(R (R Z3234 u64 64) u191 191),Z794⟩,⟨Z1020,Z2359,Z3968,Z1020⟩⟩,⟨⟨Z386,(R Z1392 u123 123),(R u60 Z2662 60),Z4141⟩,⟨(R (R Z649 u69 69) u93 93),Z1657,Z2889,(R (R Z649 u69 69) u93 93)⟩,⟨Z864,Z2201,Z3304,Z864⟩,⟨(R u7 Z1137 7),Z2409,Z3992,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1203 u22 22),Z2463,Z4038⟩,⟨Z483,(R u29 Z1504 29),(R u101 Z2736 101),Z483⟩,⟨(R u7 Z725 7),Z1857,(R (R u122 Z2998 122) u124 124),(R u7 Z725 7)⟩,⟨Z945,Z2238,Z3689,Z945⟩⟩,⟨⟨Z185,Z1226,(R u122 Z2587 122),Z4075⟩,⟨Z531,Z1562,Z2800,Z531⟩,⟨Z772,(R u101 Z1938 101),Z3178,Z772⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2273 u124 124),Z3951,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z334,Z1341,Z2648,Z4109⟩,⟨Z587,Z1606,(R Z2858 u103 103),Z587⟩,⟨Z798,(R Z2060 u103 103),Z3257,Z798⟩,⟨(R u86 Z1053 86),Z2368,Z3974,(R u86 Z1053 86)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1423,Z2666,Z4146⟩,⟨Z664,Z1751,Z2906,Z664⟩,⟨Z892,(R (R Z2219 u105 105) u123 123),(R Z3311 u124 124),Z892⟩,⟨(R u7 Z1149 7),Z2418,Z3997,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u86 Z1210 86),Z2476,Z4044⟩,⟨Z492,Z1512,Z2764,Z492⟩,⟨(R u71 Z742 71),Z1868,(R u60 (R u57 Z3003 57) 60),(R u71 Z742 71)⟩,⟨Z952,(R u60 Z2243 60),Z3823,Z952⟩⟩,⟨⟨(R Z189 u67 67),(R u57 (R u29 Z1242 29) 57),(R (R Z2616 u49 49) u179 179),(R u33 Z4085 33)⟩,⟨(R Z544 u67 67),(R u29 Z1566 29),(R (R Z2829 u39 39) u53 53),(R Z544 u67 67)⟩,⟨Z778,Z2028,(R (R Z3183 u58 58) u190 190),Z778⟩,⟨Z1001,(R (R Z2325 u105 105) u125 125),Z3956,Z1001⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1364 u28 28) u155 155),(R u60 Z2652 60),Z4132⟩,⟨Z593,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2875,Z593⟩,⟨Z802,(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),(R Z3262 u123 123),Z802⟩,⟨(R u86 Z1118 86),Z2373,Z3979,(R u86 Z1118 86)⟩⟩,⟨⟨Z456,Z1431,Z2677,Z4151⟩,⟨Z687,Z1799,Z2910,Z687⟩,⟨(R u86 Z902 86),Z2224,Z3382,(R u86 Z902 86)⟩,⟨(R u71 Z1167 71),Z2427,(R u33 Z4020 33),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1217,Z2485,Z4049⟩,⟨Z512,Z1553,(R u86 Z2786 86),Z512⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),(R u57 Z3013 57),(R u71 Z749 71)⟩,⟨(R Z964 u67 67),Z2256,Z3866,(R Z964 u67 67)⟩⟩,⟨⟨Z288,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2639,(R u33 Z4093 33)⟩,⟨Z557,Z1586,Z2836,Z557⟩,⟨Z787,Z2049,Z3211,Z787⟩,⟨Z1011,Z2345,Z3962,Z1011⟩⟩,⟨⟨(R u71 Z367 71),(R Z1388 u89 89),Z2657,Z4136⟩,⟨Z597,(R Z1653 u94 94),(R (R Z2885 u64 64) u184 184),Z597⟩,⟨(R u65 Z840 65),(R (R (R Z2191 u35 35) u41 41) u171 171),Z3294,(R u65 Z840 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z2382,(R u33 Z3985 33),(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨Z470,(R Z1442 u124 124),Z2685,Z4156⟩,⟨(R Z701 u94 94),Z1818,(R u57 Z2925 57),(R Z701 u94 94)⟩,⟨(R u86 Z907 86),Z2228,Z3425,(R u86 Z907 86)⟩,⟨(R u71 Z1174 71),Z2435,Z4027,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1199,(R (R Z2458 u64 64) u176 176),Z4033⟩,⟨Z480,(R (R u29 Z1473 29) u157 157),(R Z2697 u124 124),Z4163⟩,⟨(R u7 Z713 7),Z1852,(R u122 (R u121 Z2980 121) 122),(R u7 Z713 7)⟩,⟨(R (R Z938 u3 3) u17 17),(R u60 Z2235 60),Z3505,(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z181,(R u86 Z1223 86),(R (R (R Z2563 u49 49) u58 58) u178 178),Z4072⟩,⟨Z525,Z1558,(R u86 Z2795 86),Z525⟩,⟨Z768,(R u101 Z1934 101),(R u57 (R u29 Z3118 29) 57),Z768⟩,⟨Z976,Z2267,Z3945,Z976⟩⟩,⟨⟨(R u71 Z321 71),(R u122 Z1329 122),(R Z2645 u123 123),Z4106⟩,⟨Z577,(R Z1600 u93 93),Z2847,Z577⟩,⟨Z795,Z2056,(R (R Z3235 u64 64) u191 191),Z795⟩,⟨Z1021,Z2365,Z3971,Z1021⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1393 u89 89) u123 123),Z2663,Z4142⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1658 u94 94),Z2892,(R (R Z651 u69 69) u93 93)⟩,⟨Z879,Z2214,Z3305,Z879⟩,⟨(R u7 Z1139 7),Z2411,Z3993,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1205 u22 22),Z2465,Z4041⟩,⟨Z485,(R u29 Z1506 29),(R u101 Z2742 101),Z485⟩,⟨(R u71 Z736 71),Z1861,(R u60 (R u57 Z3000 57) 60),(R u71 Z736 71)⟩,⟨Z947,(R u60 Z2239 60),Z3756,Z947⟩⟩,⟨⟨Z186,Z1227,(R Z2590 u113 113),Z4077⟩,⟨Z535,Z1563,Z2806,Z535⟩,⟨Z774,(R u101 Z1939 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z774⟩,⟨Z997,(R u101 Z2304 101),Z3952,Z997⟩⟩,⟨⟨(R u7 Z341 7),Z1358,(R u60 Z2649 60),Z4110⟩,⟨Z588,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2859,Z588⟩,⟨Z799,Z2117,(R (R Z3258 u123 123) u125 125),Z799⟩,⟨(R u86 Z1056 86),Z2369,Z3975,(R u86 Z1056 86)⟩⟩,⟨⟨Z440,Z1425,(R u60 Z2667 60),Z4147⟩,⟨Z665,Z1754,Z2907,Z665⟩,⟨Z894,(R (R Z2220 u105 105) u123 123),(R Z3316 u124 124),Z894⟩,⟨(R u71 Z1161 71),Z2420,Z3998,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u86 Z1212 86),Z2482,Z4045⟩,⟨Z493,Z1513,(R (R (R Z2777 u22 22) u38 38) u53 53),Z493⟩,⟨(R u71 Z745 71),Z1869,(R u57 Z3010 57),(R u71 Z745 71)⟩,⟨Z954,Z2250,Z3824,Z954⟩⟩,⟨⟨(R Z190 u67 67),(R u57 (R u29 Z1248 29) 57),(R (R (R Z2618 u35 35) u49 49) u179 179),(R u33 Z4087 33)⟩,⟨(R Z545 u67 67),(R u29 Z1568 29),(R (R Z2830 u39 39) u53 53),(R Z545 u67 67)⟩,⟨Z779,Z2029,(R (R (R Z3184 u58 58) u64 64) u190 190),Z779⟩,⟨Z1002,Z2329,Z3958,Z1002⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1366 u28 28) u155 155),Z2654,Z4133⟩,⟨Z594,Z1637,(R (R Z2880 u64 64) u184 184),Z594⟩,⟨Z803,(R (R (R Z2143 u34 34) u58 58) u170 170),(R (R Z3263 u123 123) u125 125),Z803⟩,⟨(R (R u86 Z1123 86) u94 94),Z2375,Z3981,(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨Z459,Z1432,Z2679,Z4152⟩,⟨Z693,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2911,Z693⟩,⟨(R u86 Z903 86),Z2225,Z3385,(R u86 Z903 86)⟩,⟨(R u71 Z1169 71),(R Z2430 u103 103),Z4022,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z141,(R u86 Z1219 86),Z2486,(R u33 Z4065 33)⟩,⟨(R (R Z514 u3 3) u9 9),(R u29 Z1554 29),(R u86 Z2788 86),(R (R Z514 u3 3) u9 9)⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),(R u57 Z3014 57),(R u71 Z751 71)⟩,⟨(R Z966 u67 67),Z2258,Z3939,(R Z966 u67 67)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2641 u113 113) u123 123),(R u33 Z4095 33)⟩,⟨(R (R Z572 u28 28) u140 140),Z1588,Z2837,(R (R Z572 u28 28) u140 140)⟩,⟨Z788,Z2051,Z3231,Z788⟩,⟨Z1017,Z2348,Z3963,Z1017⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1389 u89 89) u123 123),(R u60 Z2658 60),Z4138⟩,⟨Z598,(R Z1654 u94 94),Z2886,Z598⟩,⟨(R u65 Z843 65),(R (R Z2193 u41 41) u171 171),Z3298,(R u65 Z843 65)⟩,⟨(R (R u86 Z1128 86) u94 94),Z2388,Z3987,(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨Z472,(R Z1444 u124 124),Z2686,Z4157⟩,⟨(R Z702 u94 94),(R (R (R Z1839 u34 34) u35 35) u164 164),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),(R Z702 u94 94)⟩,⟨Z914,(R u60 Z2229 60),Z3469,Z914⟩,⟨(R u71 Z1175 71),Z2437,Z4028,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1200,(R (R Z2460 u64 64) u176 176),Z4035⟩,⟨Z481,(R u29 Z1501 29),(R Z2699 u124 124),Z4164⟩,⟨(R u7 Z714 7),Z1853,(R u122 (R u121 Z2981 121) 122),(R u7 Z714 7)⟩,⟨(R (R Z940 u3 3) u17 17),Z2236,Z3545,(R (R Z940 u3 3) u17 17)⟩⟩,⟨⟨Z182,(R u86 Z1224 86),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z4073⟩,⟨Z526,Z1559,(R u86 Z2798 86),Z526⟩,⟨Z770,(R u101 Z1935 101),Z3158,Z770⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2270 u124 124),(R u33 Z3946 33),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),(R u122 Z1334 122),(R (R Z2646 u113 113) u123 123),Z4107⟩,⟨Z579,(R Z1603 u93 93),Z2850,Z579⟩,⟨Z796,Z2057,(R (R Z3236 u64 64) u191 191),Z796⟩,⟨Z1022,Z2366,Z3972,Z1022⟩⟩,⟨⟨(R u65 Z418 65),Z1421,(R u60 Z2664 60),Z4143⟩,⟨Z652,Z1749,Z2895,Z652⟩,⟨(R (R (R Z889 u2 2) u17 17) u22 22),(R (R Z2217 u105 105) u123 123),Z3306,(R (R (R Z889 u2 2) u17 17) u22 22)⟩,⟨(R u7 Z1146 7),Z2412,Z3994,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1206 u22 22),Z2470,Z4042⟩,⟨Z489,(R u29 Z1507 29),(R (R Z2748 u113 113) u125 125),Z489⟩,⟨(R u71 Z739 71),Z1865,(R u60 (R u57 Z3001 57) 60),(R u71 Z739 71)⟩,⟨Z948,(R u60 Z2240 60),Z3757,Z948⟩⟩,⟨⟨Z187,Z1228,Z2594,Z4078⟩,⟨Z538,(R u29 Z1564 29),Z2811,Z538⟩,⟨Z775,(R u101 Z1940 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z775⟩,⟨Z999,(R u101 Z2311 101),Z3953,Z999⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1362 u28 28) u155 155),Z2650,Z4112⟩,⟨Z591,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2862,Z591⟩,⟨Z800,(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),(R (R Z3259 u123 123) u125 125),Z800⟩,⟨(R (R Z1075 u69 69) u93 93),Z2370,Z3976,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨Z452,Z1426,Z2674,Z4148⟩,⟨Z668,(R Z1761 u97 97),Z2908,Z668⟩,⟨(R u86 Z895 86),(R (R Z2222 u105 105) u123 123),Z3328,(R u86 Z895 86)⟩,⟨(R u71 Z1163 71),Z2421,Z4017,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1213,Z2483,Z4046⟩,⟨Z499,Z1516,Z2781,Z499⟩,⟨(R u71 Z746 71),Z1870,(R u57 Z3011 57),(R u71 Z746 71)⟩,⟨Z958,Z2253,Z3825,Z958⟩⟩,⟨⟨(R u86 Z285 86),Z1288,(R (R Z2619 u35 35) u179 179),(R u33 Z4089 33)⟩,⟨Z546,Z1584,Z2833,Z546⟩,⟨Z780,(R (R Z2035 u38 38) u39 39),(R u122 Z3201 122),Z780⟩,⟨Z1008,Z2341,Z3959,Z1008⟩⟩,⟨⟨(R u71 Z365 71),Z1373,(R u60 Z2655 60),Z4134⟩,⟨Z595,Z1638,(R (R Z2881 u64 64) u184 184),Z595⟩,⟨Z804,(R Z2165 u105 105),Z3292,Z804⟩,⟨(R (R u86 Z1124 86) u94 94),Z2377,Z3982,(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨Z467,Z1434,Z2680,Z4153⟩,⟨Z696,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2919 57),Z696⟩,⟨Z904,(R u60 Z2226 60),Z3388,Z904⟩,⟨(R u71 Z1171 71),(R Z2432 u103 103),Z4025,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z161,(R u86 Z1220 86),Z2487,Z4067⟩,⟨(R (R Z515 u3 3) u9 9),(R u29 Z1555 29),(R u86 Z2792 86),(R (R Z515 u3 3) u9 9)⟩,⟨Z758,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3015 57),Z758⟩,⟨(R Z968 u67 67),Z2260,Z3940,(R Z968 u67 67)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2642 u113 113) u123 123),(R u33 Z4099 33)⟩,⟨Z574,Z1589,Z2839,Z574⟩,⟨Z790,Z2053,(R (R Z3232 u64 64) u191 191),Z790⟩,⟨Z1018,Z2356,Z3965,Z1018⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1390 u89 89) u123 123),Z2660,Z4139⟩,⟨Z599,(R Z1655 u94 94),Z2887,Z599⟩,⟨(R u65 Z849 65),(R (R (R Z2194 u35 35) u41 41) u171 171),Z3299,(R u65 Z849 65)⟩,⟨(R u7 Z1132 7),Z2401,Z3990,(R u7 Z1132 7)⟩⟩,⟨⟨Z477,(R Z1445 u124 124),Z2689,Z4158⟩,⟨(R Z704 u94 94),(R (R (R Z1842 u34 34) u35 35) u164 164),(R u122 (R u121 Z2977 121) 122),(R Z704 u94 94)⟩,⟨Z917,(R u60 Z2231 60),Z3472,Z917⟩,⟨Z1182,Z2439,Z4029,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2366479 ok2366479)
