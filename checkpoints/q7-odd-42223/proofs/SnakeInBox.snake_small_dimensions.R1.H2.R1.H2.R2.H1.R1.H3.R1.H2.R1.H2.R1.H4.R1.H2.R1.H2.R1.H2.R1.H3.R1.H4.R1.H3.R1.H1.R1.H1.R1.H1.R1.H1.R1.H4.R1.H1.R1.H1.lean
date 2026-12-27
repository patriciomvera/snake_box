import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2448948 : Store4 := (node (node (node (node (node (lf 286725) (lf 7449468967) (lf 12913288357382577635358) (lf 3318163)) (node (lf 3422724115) (lf 855784546461073558) (lf 7047274597) (lf 139654889193596)) (node (lf 50579682574348) (lf 4362469408) (lf 17248919729) (lf 50579682574348)) (node (lf 12148056227) (lf 15101206729) (lf 9445872513900345131228) (lf 12148056227))) (node (node (lf 10000375941) (lf 1369121227842879504) (lf 53332622835744) (lf 109962706092076)) (node (lf 99516071190675) (lf 16980074677) (lf 8255299691) (lf 99516071190675)) (node (lf 12819095707) (lf 179227241021511) (lf 2056437) (lf 12819095707)) (node (lf 1324087980348203042) (lf 51682885550102) (lf 9445881521099733975230) (lf 1324087980348203042))) (node (node (lf 13490135177) (lf 3557187619) (lf 6913024035) (lf 138550679928886)) (node (lf 118209782161559) (lf 69823350956079) (lf 16980484331) (lf 118209782161559)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 16980549813) (lf 53330676293649)) (node (lf 11879620745) (lf 6376104027) (lf 3326211) (lf 11879620745))) (node (node (lf 3288473609) (lf 1482805) (lf 9003074085041038983332) (lf 138551887888456)) (node (lf 720660063086346376) (lf 105015911309487) (lf 1648378493627318318) (lf 720660063086346376)) (node (lf 12013838499) (lf 14027432133) (lf 8523833403) (lf 12013838499)) (node (lf 1053944578930204834) (lf 8389369933) (lf 3326247) (lf 1053944578930204834)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 123710025162911) (lf 3244399)) (node (lf 10134659219) (lf 1107989974220062870) (lf 15638257893) (lf 10134659219)) (node (lf 4228128799) (lf 141300197744817) (lf 1071986469257216176) (lf 4228128799)) (node (lf 12148121765) (lf 1008921229187940496) (lf 69826438225983) (lf 12148121765))) (node (node (lf 13221666949) (lf 12953460911) (lf 123710025113761) (lf 100067638165556)) (node (lf 1237015) (lf 16980123821) (lf 16040943787) (lf 1237015)) (node (lf 14966841503) (lf 15436792007) (lf 2056439) (lf 14966841503)) (node (lf 15503515811) (lf 9076798002144061571222) (lf 17249067261) (lf 15503515811))) (node (node (lf 9887797121270329483268) (lf 3691405331) (lf 15772475619) (lf 117660227125306)) (node (lf 963857191877664914) (lf 69823216705567) (lf 16980484325) (lf 963857191877664914)) (node (lf 106113677861009) (lf 1794253) (lf 17114783959) (lf 106113677861009)) (node (lf 1044931881714614408) (lf 14832853203) (lf 3162383) (lf 1044931881714614408))) (node (node (lf 5436219409) (lf 29140413874196) (lf 495453140528414758) (lf 1867876)) (node (lf 972865490711134344) (lf 140200551866527) (lf 16040943791) (lf 972865490711134344)) (node (lf 15235113123) (lf 15906480325) (lf 16980598971) (lf 15235113123)) (node (lf 59926672416811) (lf 138553499295962) (lf 3277119) (lf 59926672416811)))) (node (node (node (lf 4630585349) (lf 16040452267) (lf 140202699579551) (lf 3252619)) (node (lf 7748434236364146507923) (lf 549473243359494186) (lf 1908967) (lf 7748434236364146507923)) (node (lf 4228112407) (lf 55530236715013) (lf 1007715) (lf 4228112407)) (node (lf 15369412773) (lf 1522266157846519826) (lf 69826371108926) (lf 15369412773))) (node (node (lf 1188963496839159812) (lf 11879686289) (lf 123709622460577) (lf 1474612)) (node (lf 47832446984211) (lf 1564735) (lf 59930565189677) (lf 47832446984211)) (node (lf 53330676293663) (lf 468418346611163204) (lf 2056419) (lf 53330676293663)) (node (lf 127005875298467) (lf 123709622509769) (lf 17249050849) (lf 127005875298467))) (node (node (lf 112161729912964) (lf 12550840499) (lf 486445941139456068) (lf 117660629778496)) (node (lf 17593863946248) (lf 106115691405487) (lf 16980484269) (lf 17593863946248)) (node (lf 1008911880453079184) (lf 1679437) (lf 16577650871) (lf 1008911880453079184)) (node (lf 32438613270563) (lf 9224371956933029675162) (lf 3293455) (lf 32438613270563))) (node (node (lf 14026940553) (lf 34638307581975) (lf 131407143297191) (lf 125358687682646)) (node (lf 10404369013426501148690) (lf 9371810785588751483038) (lf 140203773485287) (lf 10404369013426501148690)) (node (lf 55528357404707) (lf 15906480269) (lf 16846250171) (lf 55528357404707)) (node (lf 8707655931444491223180) (lf 69825498701915) (lf 3227975) (lf 8707655931444491223180)))) (node (node (node (lf 2508919334607006007301) (lf 8781505959783715651750) (lf 1843297) (lf 105563317338136)) (node (lf 1677893637) (lf 12953542837) (lf 15638241481) (lf 1677893637)) (node (lf 10805829783) (lf 112163609419908) (lf 811059) (lf 10805829783)) (node (lf 8412526040113556504708) (lf 1761367) (lf 140204310388927) (lf 8412526040113556504708))) (node (node (lf 110511187370117) (lf 12953460881) (lf 9445746397715736690848) (lf 138550545711156)) (node (lf 100615582834835) (lf 69823350956091) (lf 59930162339885) (lf 100615582834835)) (node (lf 6509830161) (lf 119310502125765) (lf 1859763) (lf 6509830161)) (node (lf 11208532105) (lf 123159866687688) (lf 3195139) (lf 11208532105))) (node (node (lf 1433759) (lf 12282388643) (lf 9003074085041039229124) (lf 1638472)) (node (lf 88520954929289) (lf 106115691372703) (lf 9298226494919463764140) (lf 88520954929289)) (node (lf 2886000675) (lf 6241755205) (lf 8389615707) (lf 2886000675)) (node (lf 129205167038635) (lf 8389369947) (lf 3178789) (lf 129205167038635))) (node (node (lf 7674638256168252833928) (lf 34088551759894) (lf 9076843046387410583718) (lf 139653010145376)) (node (lf 2214813717) (lf 35738289045536) (lf 16040960209) (lf 2214813717)) (node (lf 55528357404677) (lf 53331750363153) (lf 8389607516) (lf 55528357404677)) (node (lf 4228259887) (lf 69825498701855) (lf 3260747) (lf 4228259887))))) (node (node (node (node (lf 141839281831940) (lf 7449600047) (lf 123710025195735) (lf 3342687)) (node (lf 5570207763) (lf 1107989974220161190) (lf 57731273498697) (lf 5570207763)) (node (lf 1302559) (lf 12953575601) (lf 17248886993) (lf 1302559)) (node (lf 15369281699) (lf 123709085524113) (lf 2089087) (lf 15369281699))) (node (node (lf 11074117765) (lf 11879702701) (lf 53332488618016) (lf 1409068)) (node (lf 99516071190661) (lf 16980074669) (lf 7449960491) (lf 99516071190661)) (node (lf 14966579355) (lf 127008023060679) (lf 2007267) (lf 14966579355)) (node (lf 1324114368627269666) (lf 122610110881943) (lf 9445881521099197104318) (lf 1324114368627269666))) (node (node (lf 900803498022609028) (lf 3557187603) (lf 15504023779) (lf 139650191573046)) (node (lf 118209782145171) (lf 69823350956063) (lf 15906726061) (lf 118209782145171)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 16443547829) (lf 106113677910169)) (node (lf 15637815461) (lf 6241869907) (lf 3350935) (lf 15637815461))) (node (node (lf 5435957257) (lf 29140480991253) (lf 1892455) (lf 139651399532616)) (node (lf 7969714099905612644488) (lf 105015911309471) (lf 1648386740300103726) (lf 7969714099905612644488)) (node (lf 11476983971) (lf 14832771277) (lf 8255266875) (lf 11476983971)) (node (lf 1053944579064422562) (lf 139103322218715) (lf 3178801) (lf 1053944579064422562)))) (node (node (node (lf 10872832132) (lf 16040468655) (lf 140202833862815) (lf 3285391)) (node (lf 14161191059) (lf 9076653868811560468630) (lf 128108608659657) (lf 14161191059)) (node (lf 6375612447) (lf 17248559281) (lf 1153052362329948336) (lf 6375612447)) (node (lf 11611185285) (lf 1728595) (lf 69827176546398) (lf 11611185285))) (node (node (lf 13221798021) (lf 11879686289) (lf 123709890961617) (lf 102266661453876)) (node (lf 30238247673875) (lf 16980025517) (lf 9224444023324234498218) (lf 30238247673875)) (node (lf 1318945) (lf 1646665) (lf 2023651) (lf 1318945)) (node (lf 12282355879) (lf 9076770979996205891734) (lf 17249067233) (lf 12282355879))) (node (node (lf 112711552868493) (lf 3959840803) (lf 15504007331) (lf 138550948364346)) (node (lf 963870386419851410) (lf 96111964126363120197550110) (lf 15906676941) (lf 963870386419851410)) (node (lf 123705863905425) (lf 1925325) (lf 17114783927) (lf 123705863905425)) (node (lf 127554490237064) (lf 16846135515) (lf 3211535) (lf 127554490237064))) (node (node (lf 10805715085) (lf 3557064724) (lf 468430992672604198) (lf 1884262)) (node (lf 972865490711117960) (lf 140200551833775) (lf 17114718439) (lf 972865490711117960)) (node (lf 8338730055520019054755) (lf 13758931085) (lf 17114816747) (lf 8338730055520019054755)) (node (lf 26941055082509) (lf 138553499295948) (lf 3350935) (lf 26941055082509)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 1008928926708973726) (lf 3187075)) (node (lf 1220629) (lf 549473243359494170) (lf 15638257865) (lf 1220629)) (node (lf 6375596055) (lf 1459208065542299652) (lf 1007699) (lf 6375596055)) (node (lf 15369281669) (lf 14698602707) (lf 141304358985967) (lf 15369281669))) (node (node (lf 1188989885118226436) (lf 12953460881) (lf 9445746397716005191888) (lf 117659824472116)) (node (lf 47832447049751) (lf 35738356244535) (lf 68726792478765) (lf 47832447049751)) (node (lf 4362346521) (lf 468418346611163144) (lf 2056403) (lf 4362346521)) (node (lf 127005875364007) (lf 123709622509721) (lf 17249050817) (lf 127005875364007))) (node (node (lf 148437157003280) (lf 12148170915) (lf 486445941139456036) (lf 123158187999296)) (node (lf 17593863929864) (lf 106115691405471) (lf 15906480301) (lf 17593863929864)) (node (lf 1335331) (lf 6241787981) (lf 2056315) (lf 1335331)) (node (lf 58827831877675) (lf 1810525) (lf 3326223) (lf 58827831877675))) (node (node (lf 11879587985) (lf 34088551858214) (lf 9076870068535266394310) (lf 126458199326806)) (node (lf 120409073868947) (lf 9371806279240076607646) (lf 140203773452463) (lf 120409073868947)) (node (lf 55528894275619) (lf 1712209) (lf 2072701) (lf 55528894275619)) (node (lf 1433647) (lf 53332690034719) (lf 3162443) (lf 1433647)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 53332622934096) (lf 1245208)) (node (lf 3556974613) (lf 12953542829) (lf 1908937) (lf 3556974613)) (node (lf 12819112095) (lf 125358017388676) (lf 679987) (lf 12819112095)) (node (lf 1368103) (lf 51682885648454) (lf 140203773386943) (lf 1368103))) (node (node (lf 13490004101) (lf 1466419) (lf 9445746396616225063072) (lf 139650057355316)) (node (lf 118207768879251) (lf 35738356211759) (lf 68726792233005) (lf 118207768879251)) (node (lf 6510092321) (lf 8560262142083443769540) (lf 1728691) (lf 6510092321)) (node (lf 15637733541) (lf 123159866687640) (lf 3227907) (lf 15637733541))) (node (node (lf 11678236816) (lf 12282388627) (lf 9003074085041039229092) (lf 117661166649416)) (node (lf 119307280507017) (lf 140200686117047) (lf 1957999) (lf 119307280507017)) (node (lf 3422871587) (lf 7315497029) (lf 8389615675) (lf 3422871587)) (node (lf 102816082649251) (lf 68725987057741) (lf 3211559) (lf 102816082649251))) (node (node (lf 1204243) (lf 105015642841255) (lf 9076870068535266164902) (lf 126459138850916)) (node (lf 6241394709) (lf 4362584112) (lf 16040960177) (lf 6241394709)) (node (lf 55528894275589) (lf 14027432137) (lf 8389492828) (lf 55528894275589)) (node (lf 7449485359) (lf 69825364451415) (lf 3342667) (lf 7449485359))))) (node (node (node (node (lf 1204357) (lf 11879702699) (lf 140202833862875) (lf 3178861)) (node (lf 5570224147) (lf 1107989974220161174) (lf 7047274569) (lf 5570224147)) (node (lf 2214846491) (lf 12953575585) (lf 1153052362330144976) (lf 2214846491)) (node (lf 125905692565667) (lf 14027399313) (lf 69827243663455) (lf 125905692565667))) (node (node (lf 13221601413) (lf 12953460911) (lf 123710025212121) (lf 117659287601196)) (node (lf 83572884127876) (lf 12953493677) (lf 4501501009324950700074) (lf 83572884127876)) (node (lf 12819095703) (lf 14362935495) (lf 2007251) (lf 12819095703)) (node (lf 11745419427) (lf 9076798002144061571270) (lf 9445881518900173848766) (lf 11745419427))) (node (node (lf 3020005381) (lf 3959873587) (lf 15772459235) (lf 105565599039546)) (node (lf 118209782210711) (lf 69823216705591) (lf 139104127639781) (lf 118209782210711)) (node (lf 123705863954585) (lf 876635) (lf 138554908639412) (lf 123705863954585)) (node (lf 96768164659336) (lf 8255152219) (lf 3178761) (lf 96768164659336))) (node (node (lf 3288604689) (lf 3557179428) (lf 61029808136231) (lf 1753174)) (node (lf 972865490711134356) (lf 140200551866551) (lf 16040943847) (lf 972865490711134356)) (node (lf 12013854883) (lf 15906513101) (lf 17114833147) (lf 12013854883)) (node (lf 1417261) (lf 139103322218701) (lf 3244337) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 11745452199) (lf 140202699612375) (lf 3309935)) (node (lf 10403111059) (lf 1531963) (lf 15638257893) (lf 10403111059)) (node (lf 4228112411) (lf 1153027620231053472) (lf 1153052362061512880) (lf 4228112411)) (node (lf 15369347237) (lf 6107619411) (lf 69827176546366) (lf 15369347237))) (node (node (lf 1122313) (lf 1450157) (lf 123709890961569) (lf 105565196386356)) (node (lf 30238650343447) (lf 138551351525548) (lf 1941613) (lf 30238650343447)) (node (lf 4362346527) (lf 44535120453701) (lf 2023635) (lf 4362346527)) (node (lf 15503581351) (lf 9076798002144061472918) (lf 17249067201) (lf 15503581351))) (node (node (lf 112711552835717) (lf 3959840787) (lf 1876069) (lf 139650460008506)) (node (lf 1253401) (lf 96114251522628260181950494) (lf 15906676909) (lf 1253401)) (node (lf 123708011454617) (lf 1925339) (lf 16577781975) (lf 123708011454617)) (node (lf 127555161342088) (lf 14832853147) (lf 3244303) (lf 127555161342088))) (node (node (lf 10805715081) (lf 1098977826827436180) (lf 128108608413863) (lf 2064508)) (node (lf 3959644179) (lf 140200551833759) (lf 16040911023) (lf 3959644179)) (node (lf 1351717) (lf 15906611405) (lf 17114816731) (lf 1351717)) (node (lf 59926672416805) (lf 1826911) (lf 3178821) (lf 59926672416805)))) (node (node (node (lf 4630683653) (lf 16040452263) (lf 1144037465621479582) (lf 3219847)) (node (lf 29138736029715) (lf 12819325099) (lf 15638241481) (lf 29138736029715)) (node (lf 6375858207) (lf 125907840344261) (lf 1007667) (lf 6375858207)) (node (lf 125906229502117) (lf 14430134419) (lf 141304358887615) (lf 125906229502117))) (node (node (lf 9731907717) (lf 1581233) (lf 9445746397716005191840) (lf 125356405981236)) (node (lf 10256777044239291965458) (lf 35738356244527) (lf 68726792429645) (lf 10256777044239291965458)) (node (lf 6509830169) (lf 468418346611146760) (lf 2056371) (lf 6509830169)) (node (lf 1035927981531652258) (lf 119311441666201) (lf 17248821441) (lf 1035927981531652258))) (node (node (lf 1302673) (lf 12148170899) (lf 468429893160960036) (lf 138551351017536)) (node (lf 88520954929301) (lf 140200686117051) (lf 139104127590605) (lf 88520954929301)) (node (lf 2617548835) (lf 7315529805) (lf 8523849851) (lf 2617548835)) (node (lf 96218878664867) (lf 68725987057755) (lf 3211543) (lf 96218878664867))) (node (node (lf 14027071633) (lf 34088551858198) (lf 9076870068535266394278) (lf 138552827412566)) (node (lf 102265185853586) (lf 1581121) (lf 1144045712696983726) (lf 102265185853586)) (node (lf 29140078338053) (lf 53331750395977) (lf 68727664902236) (lf 29140078338053)) (node (lf 3288719403) (lf 69825498701911) (lf 3195211) (lf 3288719403)))) (node (node (node (lf 11074084997) (lf 35737416622125) (lf 53332622934048) (lf 138548666662936)) (node (lf 29138736029701) (lf 16980123835) (lf 7449976939) (lf 29138736029701)) (node (lf 14966595743) (lf 1630279) (lf 67076786634802) (lf 14966595743)) (node (lf 56628540137507) (lf 51682885648406) (lf 9445881521099734106334) (lf 56628540137507))) (node (node (lf 10268844169) (lf 3691421747) (lf 6913040483) (lf 105565330604086)) (node (lf 100615985504407) (lf 35738356211743) (lf 13429720636300764741676) (lf 100615985504407)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 9224480056518695862450) (lf 35736342700049)) (node (lf 11879637129) (lf 119311374549144) (lf 3252619) (lf 11879637129))) (node (node (lf 1187857) (lf 12550824099) (lf 8707908163813707907236) (lf 125357748158536)) (node (lf 88520954912905) (lf 140200686117039) (lf 69826438324327) (lf 88520954912905)) (node (lf 3615787041520735256611) (lf 7315628109) (lf 8523833451) (lf 3615787041520735256611)) (node (lf 1053937981860438178) (lf 6510321741) (lf 3227943) (lf 1053937981860438178))) (node (node (lf 1543675923) (lf 105015642742935) (lf 9076870067985174806694) (lf 138553766936676)) (node (lf 17593931038732) (lf 4362584096) (lf 17248936169) (lf 17593931038732)) (node (lf 10773348923200854310916) (lf 15101206733) (lf 16980599021) (lf 10773348923200854310916)) (node (lf 7449468971) (lf 52232909938719) (lf 3277139) (lf 7449468971))))) (node (node (node (node (lf 1335429) (lf 11879702695) (lf 140202833862871) (lf 3211631)) (node (lf 5570256915) (lf 1107986125593821334) (lf 7047258185) (lf 5570256915)) (node (lf 2214846487) (lf 17248559295) (lf 1153052362330144944) (lf 2214846487)) (node (lf 125906229436579) (lf 15101206673) (lf 69827243663423) (lf 125906229436579))) (node (node (lf 11074183301) (lf 1450159) (lf 123710025212113) (lf 139649520484396)) (node (lf 98966046916740) (lf 16980123829) (lf 16040960235) (lf 98966046916740)) (node (lf 14966579351) (lf 15436677319) (lf 2007219) (lf 14966579351)) (node (lf 12282290339) (lf 8191327264458147414166) (lf 9408965512754617893054) (lf 12282290339))) (node (node (lf 5167751181) (lf 3691405347) (lf 15369789603) (lf 1523770)) (node (lf 819742003801809042) (lf 69823216705583) (lf 130307900350637) (lf 819742003801809042)) (node (lf 123708011454623) (lf 181426532859980) (lf 17114783975) (lf 123708011454623)) (node (lf 127555161342116) (lf 14967087323) (lf 3178765) (lf 127555161342116))) (node (node (lf 5436088337) (lf 3557179412) (lf 495453140528414790) (lf 1835104)) (node (lf 972861642219094152) (lf 140200551866543) (lf 17114718443) (lf 972861642219094152)) (node (lf 15235080355) (lf 14832738501) (lf 16980599003) (lf 15235080355)) (node (lf 26941055131685) (lf 123160135155916) (lf 3309873) (lf 26941055131685)))) (node (node (node (lf 2483101701) (lf 12819226795) (lf 122610245099679) (lf 3342703)) (node (lf 14161207443) (lf 279255615845777434) (lf 15638257865) (lf 14161207443)) (node (lf 6375596059) (lf 55530505183301) (lf 1153051262549885104) (lf 6375596059)) (node (lf 12148056197) (lf 5839151123) (lf 69827176415294) (lf 12148056197))) (node (node (lf 40133852209157) (lf 12953460909) (lf 141302345441489) (lf 109963242962996)) (node (lf 47832447000599) (lf 138550948823212) (lf 68726792478821) (lf 47832447000599)) (node (lf 35736342749209) (lf 40136939708425) (lf 2023603) (lf 35736342749209)) (node (lf 15503646887) (lf 9076798001593970114710) (lf 141304358772929) (lf 15503646887))) (node (node (lf 112159850864772) (lf 12282405043) (lf 59930162520101) (lf 1572928)) (node (lf 17593863946260) (lf 106115691405495) (lf 16980484301) (lf 17593863946260)) (node (lf 123708011454609) (lf 15705260236) (lf 16577781943) (lf 123708011454609)) (node (lf 127555161325704) (lf 14967070875) (lf 3260687) (lf 127555161325704))) (node (node (lf 11879456905) (lf 1499191) (lf 135805726941383) (lf 2080894)) (node (lf 6107389979) (lf 7084410014100092207262) (lf 17114718383) (lf 6107389979)) (node (lf 29140078338083) (lf 14832738445) (lf 17114816699) (lf 29140078338083)) (node (lf 11611185293) (lf 53332690034775) (lf 3227973) (lf 11611185293)))) (node (node (node (lf 4630814725) (lf 16040583343) (lf 1144036915530088606) (lf 98966247473176)) (node (lf 3556941843) (lf 9224227823600260169882) (lf 1908965) (lf 3556941843)) (node (lf 10805829787) (lf 125907571875973) (lf 811091) (lf 10805829787)) (node (lf 125906229436549) (lf 14698569875) (lf 140204578824383) (lf 125906229436549))) (node (node (lf 10268778629) (lf 1450129) (lf 9445746397716005126304) (lf 126455917625396)) (node (lf 87421443301523) (lf 35738356244511) (lf 68726792429613) (lf 87421443301523)) (node (lf 4362346513) (lf 114912455614661) (lf 1859795) (lf 4362346513)) (node (lf 11879637157) (lf 123709622395033) (lf 3162371) (lf 11879637157))) (node (node (lf 1433745) (lf 12550856883) (lf 125909316706469) (lf 139650862661696)) (node (lf 84122774184073) (lf 106115691372719) (lf 130307497500845) (lf 84122774184073)) (node (lf 2885984291) (lf 5436448781) (lf 8389615723) (lf 2885984291)) (node (lf 102815948431523) (lf 6510321755) (lf 3277083) (lf 102815948431523))) (node (node (lf 14027202705) (lf 30239925518358) (lf 8781695141208057757862) (lf 139652339056726)) (node (lf 119857371898002) (lf 35738356162593) (lf 16040960233) (lf 119857371898002)) (node (lf 55528894341157) (lf 53331750395921) (lf 8389607532) (lf 55528894341157)) (node (lf 3288719399) (lf 53332690001951) (lf 3244363) (lf 3288719399)))) (node (node (node (lf 13221568645) (lf 35737416605713) (lf 436900847076114464) (lf 105564659515436)) (node (lf 3556941829) (lf 12550840493) (lf 7449960547) (lf 3556941829)) (node (lf 10671579287) (lf 56630687899719) (lf 2023669) (lf 10671579287)) (node (lf 56628540203047) (lf 47834259308566) (lf 9445881521099734106302) (lf 56628540203047))) (node (node (lf 13490069641) (lf 3959857203) (lf 7181475939) (lf 1490998)) (node (lf 118208171548823) (lf 69823350956087) (lf 15906726117) (lf 118208171548823)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 16980549861) (lf 53330676293657)) (node (lf 15637733513) (lf 123159866572952) (lf 3285391) (lf 15637733513))) (node (node (lf 2214731785) (lf 12550824083) (lf 9003056068993060733092) (lf 126457259802696)) (node (lf 119307817394325) (lf 140200686117023) (lf 69826438291503) (lf 119307817394325)) (node (lf 11208532131) (lf 3984911095072614285324) (lf 8523833435) (lf 11208532131)) (node (lf 1053944579064430763) (lf 8389402717) (lf 3309863) (lf 1053944579064430763))) (node (node (lf 1812111379) (lf 135802505322663) (lf 1908841) (lf 139653278580836)) (node (lf 50579682574356) (lf 35738289045536) (lf 17248936113) (lf 50579682574356)) (node (lf 11611185315) (lf 14027432081) (lf 16980484317) (lf 11611185315)) (node (lf 4228243495) (lf 69825364418591) (lf 3342675) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0e1ce851b04e9 0x1a1605983f7057a 0x1a1e24881af0399 0x1a260c0818f0015) (w 0x8842e486130bc5 0x8b4283468b80a6 0x1a3e2ad85768d1b 0x170600185c30b81)) (q (w 0x17da348c4ad0aed 0xc1a385bb0c22 0x1a5609d82fc8d27 0x8f413346978562) (w 0x1a6e11f82648d33 0x16ee00185bd0b75 0x14c2dc86150b95 0x1c428745bd8006))) (q (q (w 0x64424b8237039e 0x66c0b681c68d3b 0x14f234fc46908a6 0xacc34a4397872e) (w 0x1a8e09982fc8d43 0xbf2352c19104d9 0x8fc13346a7827e 0x8dc01e81cc8d53)) (q (w 0x1ab6266845a8d57 0x656266819508b5 0x66c357c235038d 0x1ace11681c68d63) (w 0x99235ac1630369 0xf7c20e46b782ee 0x1aee24b865c8d73 0x170e02985c30ba5)))) (q (q (q (w 0x17122e9c3d30af5 0x14c01985c90c26 0x1af609983008067 0x1afe11a81430619) (w 0x31a360c3690631 0x11d2361c11f011a 0x1072362c443091a 0xafc17d46c78276)) (q (w 0xa1c09280c88d93 0x18542fa46cb8506 0x1b3602983470b96 0x3da367c2c50b1d) (w 0x8d428646d18246 0x1b562a0866c8da7 0x115236bc2350a0d 0xd0236cc43d0902))) (q (q (w 0x12640e446db8702 0x8d430f46dd831a 0x15241d4461f845a 0xcfc1b0831a8dbf) (w 0x57c0cc46e18682 0x16a371c1cf039a 0x6ac0e646e5844a 0xb5c14046e7844a)) (q (w 0x1bae08d805a8dd3 0x14bc14446ed8412 0x6ac37482d70ddf 0xb4e169805a8dd3) (w 0x73a378c23d04e5 0x964143461f8c3e 0x156c2bc46f3834e 0x1bde25b85768deb))))) (q (q (q (q (w 0x15bc14b46f98aaa 0xbe615982f88df7 0x167a37ec3b70ccd 0x15942c046ff89d6) (w 0x1c0e0d781ca8e03 0x1c162a582ed0509 0x1c1e0c4822d039d 0x1c2611684d10a1d)) (q (w 0x1162385c4c908b5 0x60c0e5470d8886 0x8b40c681ce8e1f 0x1c4e0d5805a8e23) (w 0x73a38ac2cf0509 0x16a38bc1cd02be 0x10ea38cc2dd05be 0xa1238dc381076e))) (q (q (w 0xfd42c7471d85ca 0xb4616882d28e3f 0x1682169c0610601 0x9a2390c4070a92) (w 0xba402d4269847e 0x152c142472385ce 0x1c9e2fa83468e4b 0xeba394c44708b5)) (q (w 0x1544142472b8646 0x1cbe10981cc8e5b 0x162a398c5150af1 0xb1413a473389ba) (w 0x85410581cc8e6b 0x13bc113850c8e6f 0x1cee2d886668e73 0xa4239ec5150b1d)))) (q (q (q (w 0x48407a473f8ac2 0x1d062aa857681eb 0x1d0e19484930649 0x16f23a2c6150b71) (w 0x9cc058819f033a 0x10f4229474784ea 0x1cc105805a8e93 0x1d361c2805a8e97)) (q (w 0x143a372c2390dc9 0x159437f474f8936 0x1d46298859e8dff 0x1d4e27581af08e9) (w 0x16a3aac22700b5 0xe4c1d24757817a 0x130428244038806 0x16a3adc4e70eb3))) (q (q (w 0x72a3aec11d00e6 0x182c2f4475f8326 0x14c16685e98b9e 0x524119830c859b) (w 0x114c28885768ec3 0x1d9606082868ec7 0x117c1b4801f0631 0x1d9e0c981cb08b6)) (q (w 0x78a3b4c31708bd 0x17e20f1c20d02c6 0xa0a2dfc3470b7e 0x3640e245f9834e) (w 0x1db611a850e8ed7 0xa123b7c12b0601 0x123422d47718182 0x1dd615882828ee7)))))) (q (q (q (q (q (w 0xd1a3bbc0c10755 0x30c14345f78bee 0x1dee15882848ef3 0x99a3bec13b0601) (w 0x1e0611f877f8136 0x14a3c1c5650cdd 0xacc35145cb8b96 0x1e1e18f846a8f0b)) (q (w 0x1b2a3c4c0af04e9 0x2ac2de46cb834e 0x8f413240ad815a 0x1e36020833e8f17) (w 0x19fa3c7c5290505 0x147c136467f892e 0x1e4614082850372 0xa1c14282130dd5))) (q (q (w 0x1e4e256857a8dd7 0x15e22fdc5fb068d 0x1e5e2ad879587be 0x1b400d80dd0085) (w 0xeb41c9841481bb 0x133c2c044158756 0x11ca3ccc5290a3e 0x7323cdc54709d6)) (q (w 0x18442f7479d8082 0x184c2db80028bdf 0x1e862aa858e8f3f 0xfbe1c683ef0735) (w 0x8dc3d1c03f0399 0x14fc0c9845a8f4b 0x1ea625481dc8f4f 0x1eae221844509e9)))) (q (q (q (w 0x1e6a3d6c73104cd 0x15542bc479b8886 0x1ec61b1850e8f5f 0xfa23afc03b0ebd) (w 0x11621f4c3eb0692 0x13cc23a43eb892a 0x148c22e47b3835a 0x14a42d1446188c2)) (q (w 0xf403c45a38b4a 0xbac176805a8b4b 0xb6416b805a8f6b 0xd9c1b1833a8f6f) (w 0xf241e383a48f73 0xdb4253834e8f77 0xa0a3dec50d0a1e 0x2f438947bf8356))) (q (q (w 0x117a3e0c2850506 0x110c22e47c3803e 0xfc03c445d831a 0x123c275850c8f8b) (w 0x1f26269850a8f8f 0x173a138c271073d 0x17a402945cf8c16 0xe9c29683ac8bd3)) (q (w 0x13340c68460874f 0xffc1fd86cc875b 0x182e24b850e87f7 0x14f23e5c03d01c1) (w 0x167a0b2c16702ca 0x3041d3416789ce 0x1f3e277850a8f9b 0xf2e1e583c70b41))))) (q (q (q (q (w 0xa123e8c5350b41 0x181a3e9c551018a 0xd1c27085f50c2a 0x8c4111805a8beb) (w 0x184c30284bc8fab 0x17621a3c3470be6 0xc0be85b70c26 0x16de0618284897b)) (q (w 0x5aa2f9c51908a5 0x1cc3764605888e 0x1f5e1f685a68ddb 0xa3ecc0350389) (w 0x17a416545b98b72 0x152c2b785a68597 0xc3a285d48bd3 0x173e2e780528007))) (q (q (w 0x11ca2eac3230f19 0xc323a2c54d0646 0x1ea23c6c2db0b5a 0x83435a47a98422) (w 0x17a617285e88d6b 0x1c420cac5430329 0x91439a4711892e 0x1d2624087488e6b)) (q (w 0x11723adc5a90eb5 0x151c3d9445d891a 0x1e9624d87a48f67 0x14a2e6c5cd00a5) (w 0x174402945c98b92 0x17462fe839080a7 0x17221c8c5ff0721 0x18542dc45c98c26)))) (q (q (q (w 0x17f630a87268b73 0x17722f8c6110be1 0x180402945dd8c22 0x17862f585e080a7) (w 0x5f22f5c0290631 0x16ec2ec85f7096a 0x94027417d8f3e 0x3ce079800a8bb3)) (q (w 0x11de23b852b08f5 0x17da2ffc23d04e9 0x15dc1ec83e10aae 0xd403c46018af6) (w 0x6fe0df828280f3 0x184612082430b75 0x184e12f825d0015 0x185612b82e50df5))) (q (q (w 0x1bee27884490955 0x1c9e1c385ab0a1d 0x1b0622f86c108b5 0x5760e8844102b9) (w 0x1f6e1f883f90d99 0x486090812907a1 0xc823eec43d08d5 0x1f6a3efc5cd0be2)) (q (w 0x1c7a3edc37906ea 0xae438f47e18ac2 0xb0c2e647e38ac2 0xae435147e58582) (w 0xc5424584588fcf 0xc5618a83ea8fd3 0x163a164c2c90b1d 0xfe416443eb8572))))))) (q (q (q (q (q (q (w 0x42c2c742c98ac2 0xc05a410b8212 0x16cc2d486568007 0x4bc15b82fc816b) (w 0x1fb608880ce8fd7 0x11a23f7c13f0601 0x133c1a747f18336 0x14fc26485808fe7)) (q (w 0x1fde1f6858e8feb 0x1caa3fcc13d0b99 0xb6c392472b8a9a 0x1fee162858c8e4b) (w 0x153c22581b108e9 0x15ac2ce47fd891e 0x145c23547ff89ce 0x200e0fd85f49003))) (q (q (w 0xadc17e81050525 0x6562218194820b 0x1472402c3370a09 0x152c0b3449f893e) (w 0x201e2b885ab05ca 0x8c6118837f0f91 0x91e12382490b71 0xff62fb83fd0b99)) (q (w 0x1f2612c825b0015 0xe841c785bb07f9 0x93c14343fd873e 0xa140d987569013) (w 0x14542c6480b8506 0x203e1c08342901b 0x1c52063c119018d 0xafc13a471584ae)))) (q (q (q (w 0x8dc3aa4811847a 0x8340b181dc8eab 0x83609882fc82c7 0x125c3854813857a) (w 0x205e2218478902b 0x33a40cc36708c1 0x94c365481b826a 0x207618f84668d97)) (q (w 0xc6240fc13b083d 0x82c27a48218056 0xe72105c50f0a0a 0x208e05787890a36) (w 0xcca412c51708cd 0x157c3664333805a 0x20a61888610904f 0x1162413c55d104d))) (q (q (w 0x4a43e948219042 0xe9c1d584150a76 0x16ac3a8847c882b 0xa123a8c54709d6) (w 0xfdc16647d18fa2 0x4d435c43f787ea 0x7c01581ca9057 0x6c01381ca905b)) (q (w 0xb0416186cc905f 0x20ce25785f69063 0x1f4608c811d0fa1 0x99a2f9c5f304c9) (w 0x17342dc8611012a 0x27430848358b96 0x32a41bc26b04ca 0x5041804839824e))))) (q (q (q (q (w 0xaec0a086cc9077 0x20f617d83011026 0x15dc1ae83d50bed 0x15642bc483f8af2) (w 0x6d2421c3d51083 0x1bc2422c443088e 0x146c1cf48478336 0xf541ed85fc9093)) (q (w 0x1b3425d82209097 0x15e42bd85570ab2 0x15da426c5c90bc6 0x884427c5570966) (w 0x21341ea83db0bf6 0xaf42e185c90bc6 0xfc19e45e38576 0x18c02f8420909b))) (q (q (w 0x1674094859e80bf 0x1e6a031c4eb0a8e 0x18c3a6479b8912 0x11243a2474d8f8e) (w 0x12240ca485189ca 0x110c29f8458832b 0x5dc11048538912 0x215e0b985ba90ab)) (q (w 0x2166132851908a9 0x16e442dc09704cd 0x21760b9817b0c22 0x1bfa384c5b10e11) (w 0x73a37fc5a90a8e 0x153c141485f8082 0x7dc2344861835e 0x17742e6486383f6)))) (q (q (q (w 0x1a408a85cc90cb 0x219e0fc8423083a 0x3ac07381190ea9 0x39a434c1af039a) (w 0x3a2435c0eb0232 0xb742cf486d817a 0x17b4189486f89e6 0x14542bb45ed8f3e)) (q (w 0x5dc25b82650f3f 0xf641f0883290e3 0x1cc42dd88338aee 0x25c04f85150482) (w 0x20ca439c26b04ca 0x20ce28a87310c22 0x17dc420c3d91081 0x16ec30084b5095e))) (q (q (w 0x5ec4198267012e 0x21ba300c87302e6 0x26c3d648338a8e 0x2f4144486f87be) (w 0x8cc11287b700b6 0xf5c1f8841c8513 0x1ade11e86b690eb 0x21de2ab84af0aed)) (q (w 0x1534249832308f5 0xa06377828088f7 0x1bbe0c981830015 0x1e523bcc25b0ef1) (w 0x26c30d48798aaa 0x71c03781ca90f7 0x21f600f831a80df 0x3a2236c46d064d)))))) (q (q (q (q (q (w 0xa1a43fc0e50036 0x16820d8c2590362 0x322440c4050ada 0x7d42de4883823e) (w 0x50417b829102ae 0xbde01f81ce82af 0x163a253c4a709e9 0x13bc2cf488587f2)) (q (w 0x106a444c2dd110f 0xda418d488b86e6 0x1c2a446c33d0637 0x64c0e7470b8322) (w 0x1632448c03b111f 0x68226fc2c109be 0x234441489382b2 0x220e0b785ba811b))) (q (q (w 0xcf244ac1af050d 0xe7a44bc03b062e 0x9642fc48019002 0x22660c581ce8bf3) (w 0x226e0e3801d0399 0xbae0d582eb0505 0x227609a83df0845 0x227e2b782e50b3d)) (q (w 0xa0a450c4ad0a0d 0x1a4a451c287024a 0x20fa452c30f0622 0x10f43c348a790ee) (w 0x1082454c4830f0f 0x50421148ab86f2 0x30c1d748ad86f2 0x74c25248af872a)))) (q (q (q (w 0x11dc27f81c6894b 0x120c3ee44ff835e 0x112c0d484748fbb 0x8cc01a81ce9163) (w 0x22d629d83a49167 0x95c0d582e10505 0x1bc02181ca85c3 0x1edc3e9805a916f)) (q (w 0x15c02186e69173 0x22ec00e81c69177 0x22ee37381ab044a 0x1d7a40bc48d102d) (w 0x62c3ec475f8932 0x22f611982f68fb3 0x205e0d7854f102d 0x22fe295851f08b5))) (q (q (w 0x114a412c825073d 0x206a241c43d0906 0x63c13648c1815e 0x81c0da48c38146) (w 0xdac2ec4207839e 0x1bee2b586fa8bb3 0x2142429c4c910a5 0x15444574851891e)) (q (w 0x1de62a88778915f 0x1fa218ac4cb0629 0x14fc40a47e98886 0x1dce2218772902b) (w 0xbaa3bbc5510eed 0x16b444442eb8a96 0x224624c88909113 0x1f6244bc499112d))))) (q (q (q (q (w 0x92c0ae422b8456 0x1f4617687d082bb 0x1b2a3afc75f0ecd 0x124443446cb8012) (w 0x1f462a587d08ecf 0xd3a3ecc4ef0a0d 0xbc2434c4cb097e 0x228c141816b041e)) (q (w 0x231e1ed857a918b 0x12fc22d48c9896a 0x59e2b581669197 0x162a306c0530c19) (w 0x9aa466c58f0406 0xd9428348cf82ee 0x14d444443658a1a 0x234e04f861091a3))) (q (q (w 0x9aa46ac2c504e5 0xb8402d48d78136 0x91446a42e19146 0x87410f85ca91ab) (w 0x64435748d98bfa 0xacc17d46af892e 0x2376256874091b7 0x9da46fc21f0d99)) (q (w 0x5042e148e180fa 0x238e15886a68283 0x55a41dc21f1075 0x4c17d82fd00fe) (w 0x1aa415c85610526 0x1fe11f82c90d36 0x1a520abc0690d99 0x15443b842c9857e)))) (q (q (q (w 0x239e10d877c91cb 0x9b2474c0b9050d 0x64440a48eb849e 0x23be05483a091db) (w 0x15ea469c8d304d5 0x5542de48f187c2 0x16f618f839a82ab 0x1dc62a882570ee1)) (q (w 0xbf2479c257050d 0xd4c21048f58572 0x2a438a4353883a 0x1c403b81cc8e2b) (w 0x1bbc3af88b691ef 0x17f245bc48d0886 0x110c35648f987aa 0x13ac23a46ad831a))) (q (q (w 0x66c158828091f7 0x23fe0fc883491fb 0x167c20884ef00b5 0x1fd2480c7b50b42) (w 0x13043f949038b52 0x1994191879a920b 0x13ac2478504920f 0x143c3a585049213)) (q (w 0x241e483866a8e97 0x1f2238ec2570e39 0x1c8244dc1af1136 0x13ac23b490b85ca) (w 0x1d0c23a490d8922 0x10342d0447d88fa 0x200e24e88028e87 0x39c37680270389)))))))) (q (q (q (q (q (q (q (w 0x1d7a487c03710fe 0x1bb4070475f891a 0xa04143889b105e 0x202a417c037035e) (w 0xfb42d1480b8f6a 0x542488c2b109b6 0x69c387491380ae 0x24563da87c08e1f)) (q (w 0x1f4e02d87b50fa5 0x214c19283371211 0x141a19bc79b0992 0x245e282807780ee) (w 0x1a1a279c4f308f9 0x76437d49198eaa 0x2fc01e805a8df7 0x167248dc0e501d6))) (q (q (w 0x1a3248ec56d081a 0x50c02d468d8922 0x10342d3491f8292 0x8e428749218ada) (w 0x249620885a09247 0xa223a1c56d0e85 0x2f43824289835e 0x1f1e1c287c6924f)) (q (w 0xa1a494c1af0501 0x24ae0d7882f0f92 0x1f2219bc5a9066d 0x149c29c81af0ebe) (w 0x2c248882e8ebf 0x74015833c925b 0x112c0c088c4867b 0x2462462c1af049e)))) (q (q (q (w 0xa1c06dc8a301b6 0x153c24884790a72 0xac3b9492f835e 0x24c642984c90632) (w 0x24c20d8c54f0361 0xae434a436786ce 0x234e46982649267 0x216a106c2c30419)) (q (w 0x4dc2e6485b8486 0x4e44554935825a 0x86c248889a8273 0x24a414382b105f6) (w 0x22ae0d7854f0182 0x99417d823b0ee9 0x1c0c0e6816d0436 0x6bc2a780410926))) (q (q (w 0xa0c29c847c8477 0x1c7c2c582b109b6 0x1c0e1fa81af0a9e 0x3043bc81b11259) (w 0x24ba0d8c1af0a9e 0x22ac11d892d864a 0x95c06d88f28477 0x18ca455c1af0a9e)) (q (w 0x22ac31581b10fc6 0x8ee333823b0c76 0x22ac32285610e05 0x194c32b81b10ca2) (w 0x28c00541b18476 0x11f2328c0a10477 0x36c4044653842e 0x153c0d8824f035e))))) (q (q (q (q (w 0x6c610f830081b7 0x2a3f1c8790cd9 0xfaa455c197030e 0x161423443eb8ac2) (w 0x1fdc1d745858a22 0xa02497c38b0a26 0xac43b847138e26 0x23d417e89378c8e)) (q (w 0x13742fd48f58276 0x209c2e188750b16 0x23d41dc493986a6 0x209c39986cc91eb) (w 0xd4c10682c100d2 0x21d418082fd0842 0x19ac399c3f50276 0x23d41da893b8cca))) (q (q (w 0xb0449c40db81b6 0x4ec09c820d05fa 0xd4c0ab465b8cb6 0xb0c26e83010842) (w 0x163c2c584df0276 0x196c1ce8513071a 0x27c4418220871b 0x14c13382650bce)) (q (w 0x4e428d82c10fca 0xc041ce820d05fa 0x197c339813b10b6 0x11aa09cc38d0c6e) (w 0x144c28b858f11fa 0x36c32742218736 0xe36150864681b7 0x162e00580a304d9)))) (q (q (q (w 0x179e2dc85db0341 0xbc206dc0db0ccd 0x712178c11b1226 0x19ba31bc17f0faa) (w 0xd6c2f640db81b6 0x39403686ea86b7 0x196e2a880c101ce 0x39c19380390f91)) (q (w 0x154406084150cb6 0x19ce15c86468073 0xd0220ac0c10829 0x23bc11048f5870a) (w 0xfd4110c485063e 0xa1232ec65d11df 0xfd409c80a90d2e 0x95c33986948273))) (q (q (w 0xc9c20a86650272 0x22c29e413981b6 0x73c1a180a708ae 0x1bac37680751122) (w 0x3a412b85690ee2 0x115e24c80410182 0x6ac1d4875d1121 0xa14140853b0f92)) (q (w 0x19ce02080c101d2 0x3a4339845705e1 0xe433480410182 0x1d4375445781b6) (w 0x2c3e480b901d2 0x1c3c1a0833f062e 0x19c2339c0410932 0xca4339867b0e66)))))) (q (q (q (q (q (w 0x115e06d813908ae 0xbc647982f10501 0x19ac21e848108d5 0x115c20a831d0cf7) (w 0x10407482f10336 0x4e606080db0272 0x24ea22bc49b11e9 0xc7c32c41398272)) (q (w 0x154449d46ed8742 0x66c33d41398272 0x30420a8287063a 0x149c06d86691276) (w 0x4e609c853f0a3e 0x24a4379890f0015 0x6bc2a780c10ef2 0x2a417880e48cf7))) (q (q (w 0x144c133839d0126 0x19ec0d787030a2a 0xbc61fa80db0a9e 0x192417e82570ee9) (w 0x153c319813b00fe 0x228c48c4649835e 0x194a381c54f035e 0xf4005805b0896)) (q (w 0xa0c05c8703006e 0x6bc2a782871146 0x95c1f5862a8ca7 0x19241fa82f10ca6) (w 0x193c09c80db0cf6 0x19c209cc6670fc6 0x1a240e242f18cba 0x2e445483eb8336)))) (q (q (q (w 0x192643580e70eaa 0x194e404819b0f0d 0x2f4454875507d5 0x196432480a10ca6) (w 0x125c23f82f10cca 0x1bac43642f18cd6 0xfae3aa8237017a 0x192605080b901cd)) (q (w 0xbc41f58689039d 0x105409c8649049e 0xbc633380db064e 0x1962329c5510cc9) (w 0x194c32ec66b11de 0x8ea178c2f10cce 0xe606080390de6 0xfac370818f039d))) (q (q (w 0xca4339824f0936 0x36c09c86490072 0xc5c005403985e2 0x192419f86e10e1e) (w 0xca4461849b031f 0xbc401c851f0aa2 0x1c0c06d8139049e 0x199201cc139049e)) (q (w 0x8ee33380410cba 0xe40208327082a 0x154411d40db81b6 0x2a06dc03901b6) (w 0x202417080b9118a 0xf406d854f035e 0x4e41278039006e 0x212c2e540398cde))))) (q (q (q (q (w 0xcc206dc84f0af2 0x4c40a041398fb6 0x50629788b48263 0x9ca11dc21f05fd) (w 0xbc60fb81fb101a 0x118217fc25f072d 0xddc2e14317862e 0xcc627085f50c1e)) (q (w 0xdde308816f04c9 0xe5e2dc883b0b95 0x22fa1f5c0390c7d 0xb243274415831a) (w 0x1926221870a8593 0x122164c2c907d5 0x40404f835703d6 0x175c2e380f101fe))) (q (q (w 0x1a446985cf0b92 0x234a024c42310ce 0x3c62e585cd10ba 0xe4207fc4910c91) (w 0x13143d341018b82 0x2841364357888a 0xb24333439184aa 0x1940fb81548593)) (q (w 0x55617d82fd0de2 0x19e21cbc16f072d 0xa8c31343eb8d2a 0x216c04f878b072e) (w 0xaf433c823d04ce 0xfac159864d0576 0xb2432b80390c86 0xa84350864c87d7)))) (q (q (q (w 0xe432186570cf2 0xfae16483eb0c76 0x4c2ff807d02a9 0x216c024830080fb) (w 0x237c41e40498276 0x1220aac813109e 0x15e403e85590576 0x99c409878b0dea)) (q (w 0x1a041ef8679047a 0xe4321867907d6 0x552024c2c90cae 0x189c25d883d043a) (w 0x155c2ac864d053e 0x19e42bc857b0ab6 0x12431d80390c86 0xb2432b83eb0d02))) (q (q (w 0x19e41f5868107be 0x236441e40398592 0xfc42c740499026 0x3c41a42c98abe) (w 0xd9c42943eb80c2 0x213c46f43678fea 0x84610884f4898b 0x163e45187550389)) (q (w 0xc622e0c4cd0a1d 0x61c3944025804a 0x131610e84c4830f 0x171e00d8029101d) (w 0x19422e7c49b0db5 0x1544060865b0de6 0x8ea2ebc24f0766 0x12b43a4423b826e))))))) (q (q (q (q (q (q (w 0x18ee01e80ea8bff 0x20b205fc0bf01d1 0xca42e74207840e 0x39c06083288c87) (w 0x39e1db80410b9e 0x16a2e7c3b31259 0xbde24d875505ee 0x1d5417b81ab038d)) (q (w 0xbc00c46498936 0x1f200cc04502f2 0x5640d1402f820e 0x1fe20acc291008b) (w 0xffc2e64651825e 0x194e2a8876487ff 0xbf434c802f0f15 0x31402d402f9022))) (q (q (w 0x197612182668cb7 0x1c72339c03d0389 0x152448e46798a96 0x1b6e2a489208cf7) (w 0x1f2a0c3c543030d 0x122435646e18292 0xfe01f84568d5b 0x175207fc53f01fd)) (q (w 0x153c4054457876a 0xa262a782888bab 0x13fa379c53f1261 0x123449544ff8922) (w 0x1bd62a58900891b 0x173a381c54f1189 0xc4400c45cf876e 0x115e24984568033)))) (q (q (q (w 0xb82385c54b1229 0x153c24642e184ae 0x1c3e2a7882e891b 0x620c7c041031d) (w 0x5d41cb40198132 0x15840ac88d48133 0x20343c44159848a 0x1c762a78894872f)) (q (w 0x1ca633a80c10c39 0x56427085e10c1d 0x1cfc2c682010946 0x1baa0acc24511aa) (w 0x63a048c0910a5a 0x39c1db849b0b8e 0x28c0cb826c81cf 0x1d9c01e82e0831f))) (q (q (w 0x65e2a785cf035e 0xa4445484df1125 0x173e2c484668b8f 0x190a399c16f0d25) (w 0xedc020877110c2 0x190e015800a876f 0x1d9624d87550e2d 0x1e223b3c4451195)) (q (w 0x90c0be47759092 0x99c3a088771082 0x1e1e0b9817b02ee 0x17ea3bac0af0ee9) (w 0xf543d3c4bb0966 0xd741e088028f97 0xf423edc7410f5e 0x208a361c3af0d86))))) (q (q (q (q (w 0x67405647f987ea 0x2b61398275033e 0x188a0cfc24f11c9 0x20263238803853e) (w 0x120424388610cbd 0x173c110465f84ae 0x1994335843d063e 0x197c12b877110c2)) (q (w 0xac430d86470cb2 0x19a415f863f0572 0x197e02087068b9f 0x191c31f8257076d) (w 0x186c15f82b90562 0xe430d43b78b9e 0x202e2c182f50b9f 0xbc434543b7876e))) (q (q (w 0xbec17e8137025a 0x1c6c1f187bc85e3 0xbec17e821b0256 0x1c6e24d83810b62) (w 0x19b4406c6f90cd1 0x22a412581a0901f 0x1a322e3c4df0b8e 0xa7c32344ff89fe)) (q (w 0xc9427f866b0b8e 0x19940c4863f0cb2 0x17ec2f0858d09b6 0x12b425a84af07b2) (w 0x13fe2aa85770f5e 0x13fa32fc49b0cbd 0x197c178863f0bae 0x3ec3c342f18c46)))) (q (q (q (w 0x18c417e88730f5e 0x19a4336880f05e2 0x1c0c05c800a85e3 0xffa27fc24f0e3a) (w 0x88426f823b0bba 0xca407386590b8e 0x230c33284ff0cd6 0xbd4137824f0bae)) (q (w 0x39e32385610b06 0xbec0f381e90905 0x9142b081590e7e 0x56438d865882b3) (w 0xa8432380e70c7e 0x39e33482f10a82 0xbf4469821d1269 0x39c318817705f6))) (q (q (w 0x24c0cb40e78cd2 0x161413386470cd6 0x16342c885150ac2 0x4b434581f703f6) (w 0x18c417d82fd026e 0x1c241c0865882b3 0x18fa0cbc47f090e 0x18c40cb8159005e)) (q (w 0x19a407386230556 0x186c1db880b05e2 0x39e1bb85ba805f 0x920acc82108b5) (w 0x6940b5402586d6 0x1f9432881b0832f 0x92c0e8873e834b 0x79e25d857a83a3)))))) (q (q (q (q (q (w 0x167a0fdc4a902c5 0x150c360423b8f52 0xdae1e786d085e3 0x1f12061c0c30e59) (w 0x4243f643b78eaa 0xce03080328213 0xbba1ffc2e50505 0x126c3ad411b8236)) (q (w 0x2a41c583ae8953 0x13fe1c2874e8717 0x12443aa88f70a19 0x1c8c443458589d6) (w 0x3dc30a45c780b6 0xe4c20683a881ef 0x1b7c19c83ae8baf 0x1b460bd88568673))) (q (q (w 0xd3c11b84cb0e4d 0x1b7e27784e700b6 0x1c0e133809501cd 0x15ec28a83db0bee) (w 0x1c262ac884f0aee 0x15da38dc5651205 0x1e7c133809d0e12 0x17dc1ea85788e13)) (q (w 0x1c7613288370a2a 0x1c9e25d84b303da 0x20fa381c6110e05 0x1a6a396c5f70ab2) (w 0x12dc334475b83da 0x1c9c3f747878cda 0x60c0e347098e12 0x1e7e0d7890c8e4f)))) (q (q (q (w 0x16da3e2c09b0d31 0x14e423c45b784b6 0x1a8a23cc1af10c2 0x15bc39087ed8562) (w 0x87c2f186a68e43 0x2092405c13f0602 0x1d44335831f090a 0x9dc27183250336)) (q (w 0xcc123860f0656 0xaf400685cb0b86 0x34410f821d0562 0x160c18082fd019e) (w 0x213c0998665015e 0x18fc33686230e42 0x1e1432342778cce 0x18fc405863f04ee))) (q (q (w 0x242a13bc66d0c46 0xab6156860f8ade 0x1c8640381dd0c29 0x7b418f815d07f9) (w 0x1fac2bb80330976 0x3439086470ab6 0x19ac0cd80cf01a2 0x218414180a9011a)) (q (w 0x87417e82b1050a 0x93c1758301043e 0x213c2a580cd0d96 0xab409986230cca) (w 0x3da006c66d05ea 0x16dc141840d03f6 0x15bc17285a10b3e 0x1e1a019c24f0a96))))) (q (q (q (q (w 0x156c2bb84ad0d3a 0x1f4c02a80330c8e 0x19b4311824f05d6 0x1e04323403384ee) (w 0x143a0aec60f01ef 0xd3c1bf81fb8996 0x167c20684e70dea 0xab62a5856f0b42)) (q (w 0xab4323875b0d1d 0x21c41588669092e 0x4fc180821b0d4e 0xcc318815d0cce) (w 0xce13b866d0c46 0x152c2b7823b0c29 0x156c3f580da82bb 0xa14046815d0c8e))) (q (q (w 0x1fbc15881f9043e 0x152c31180cd0d4e 0x2340068666811b 0x152c066824f0d96) (w 0x36336803304ee 0x167c440840b0dbd 0x152c2b782e50b42 0x19a43c08647092e)) (q (w 0x199a019c62310e2 0x3431880330e12 0x36336862304ee 0x202c019c5ab0ccd) (w 0xcbc228408d8c46 0x1e1c068843d0fba 0x73c24284970cd2 0x66c32480350cb2)))) (q (q (q (w 0x2a433586890016 0x21842db85f90506 0x1542a582e50cf2 0x93c17587d3046e) (w 0x3463cb8646806b 0xd609f866d006a 0x27404a83d50e65 0x4241a9841d0e3a)) (q (w 0x1aa206dc13f022a 0x17341668703013a 0x874353884f01b6 0x36e09f8301043e) (w 0x40c376803f00b5 0x23e2081c2cd07ee 0x15dc2bc85cb0976 0x2a4081855b0fd6))) (q (q (w 0x2184142866b0652 0x87c10e86a70562 0x213c33283bb0602 0x18c4127803505d6) (w 0x16ac333813f01b6 0x34046863f0a96 0x160c06686230cda 0xd610e82fa801b)) (q (w 0xacc3c4408d8576 0xdac14b40db848a 0x6c2081c00902d2 0x1834271415d827a) (w 0xc7c242846a82d3 0x64424b81ce8363 0x7d40f4868a8477 0x15dc148810505f6))))))))) (q (q (q (q (q (q (q (q (w 0x12dc2bd41e98ab6 0xab60d684f284ef 0x81a166c4b70ec5 0x93c0614207803e) (w 0x155c08a81568187 0x15e4415842306aa 0x1fbc0fc88410af6 0x1b820abc13f07be)) (q (w 0x32e00280210196 0xcbe2a584910ea5 0x18da1a9c4970b81 0x2cc3ef436b834e) (w 0x3821bfc39d0736 0x2405b81990142 0xd3426c4009800a 0x131c1a740b78692))) (q (q (w 0x151c47d439d89ae 0x16321fec49107ef 0x7f6163829103fa 0x152c14187a50f69) (w 0x131e12786a4858f 0xf6c2fb44d78a86 0xffa279c84f0af6 0x1f6c17d43ff8a96)) (q (w 0x16ae2aa87a10b1a 0x143229ec5710a79 0x24441d04571870a 0x16de0578775104a) (w 0x17060b681770c3d 0x227a2fcc09b1181 0x156c28e460d89d6 0x167c10784aa8c1f)))) (q (q (q (w 0x187e2b087fa841f 0x31a31bc0131069 0xeaa063c0d50112 0x218205dc3950176) (w 0x22ca06ac4911136 0x158428e43ab8326 0x126418b46a5847e 0x100c2068038862f)) (q (w 0x72a201c393074a 0x1972249c0410926 0xc7c2db4095812a 0xb4c06945b7890a) (w 0x1976368883685a7 0x90413583eb01a5 0x99c18082c30582 0xfae099809b0d46))) (q (q (w 0x1b2e2bc87cb0aed 0x7dc03288650089 0xbf41398291020a 0x156c159824511b6) (w 0x69c339870a808b 0x55c34a410584b2 0x1ba448f80e082af 0x2e4050804103ef)) (q (w 0x1b3e2b086ce8dbf 0x15d62ac83d50ae9 0x23b2381c19108b5 0x16a43804709888a) (w 0x18400788fe8e3b 0x34c17e83010222 0x904135813f019e 0x44604d806184ce))))) (q (q (q (q (w 0x223a390c1a70e4d 0x23443854727806e 0x1e342a58761123e 0x13fa399c2350b5a) (w 0x15c24d850d094e 0x1b442fb44a7870a 0x1a4c1ec87ac8ea3 0x99c135824102f6)) (q (w 0x26c25784b5012a 0x1d6e10b84f48ea7 0xbf2111c2230fb1 0x8d43054107820e) (w 0x1226244866a8c17 0xc9a343c6870cd5 0x118c27a432788c6 0xca6231832889eb))) (q (q (w 0x19aa221c4430cd5 0x11bc33544498892 0x13ae275866a88df 0x19aa239c4730cd5) (w 0x11dc335447588ea 0x6d623181b488ef 0x19aa35ac4630d69 0x122c335448f891e)) (q (w 0x153e2a7866a8917 0x19aa248c4910cd5 0x151c335454d8a9a 0x6be0d7866a8a8f) (w 0x19aa225c44b0cd5 0x13c433544e589ca 0x13b6276866a89e3 0x19aa191c3230cd5)))) (q (q (q (w 0x11c433541a98352 0x6b60d6866a88e3 0x19aa0d9c1b30cd5 0x1ecc335445d88ba) (w 0x1e1e3fe866a8f0b 0x19aa3d9c7e90cd5 0x18c335479b8f36 0x1bfe37f866a80c7)) (q (w 0x19aa3b9c7730cd5 0x1d1433547cb90a2 0x1d363a6866a8e8b 0x19aa105c4630415) (w 0x20cc3354195832a 0x11ee23d866a8fb3 0x19aa395c72b0cd5 0x11f433547db916e))) (q (q (w 0x1236246866a88fb 0x19aa387c70f0cd5 0xcdc335445788ae 0x1f7e484866a866f) (w 0x19aa386c70d0cd5 0x246433547e99252 0x1ab6356866a8ff7 0x19aa346c68d0cd5)) (q (w 0x1bec33547c78f8e 0x1d7e3af866a8df7 0x19aa362c6c50cd5 0xa2433545d58baa) (w 0x1bce379866a8513 0x19aa07fc0ff0cd5 0x205c335436786ce 0x201e430866a8ffb)))))) (q (q (q (q (q (w 0x19aa405c8b10cd5 0x11e4335479f8f3e 0x16162c2866a88f3 0x19aa103c463040d) (w 0xff433543f787ee 0xcbe197866a87fb 0x19aa06ac0d50cd5 0xab433544938926)) (q (w 0x1836306866a855b 0x129a108c4630421 0x118c3ad44a788c6 0x13bc16e85a288c7) (w 0x126c1c2884c8cd7 0x203e04d881a8eb7 0xfe61fc810b0839 0x1fac31b82b50069))) (q (q (w 0x8fc132816f04ce 0xf7c2bd403582ba 0x18de11985a482bb 0x65e12e81db032d) (w 0x124a03ec10700f9 0x165423e4107835e 0x6bc14382830182 0x76e29385230a8e)) (q (w 0xa0223ec2b1108d 0xc243728595817a 0x1cce16d87328613 0x1eda3f5c7b70619) (w 0xbba408c0d5007a 0x4a439182090f6a 0x167c2ce8507122e 0x206e2758491102f)))) (q (q (q (w 0xade15b812d05f9 0x16a42b285471035 0x208e2a5889e9043 0x1682412c03d01d1) (w 0x111c47640f581ea 0x11942488476905b 0x9e418e84db0336 0x2bc15f8775072e)) (q (w 0x9e6275859c815f 0x1dca0c7c24f031d 0x13ac2cf43978992 0x110c1fb47758a8e) (w 0x222402d43f78912 0x20ce223800a905f 0x352101c20309c5 0x6bc11a87a50f6e))) (q (q (w 0x1e9612b83fe81ab 0x12dc0bb84810ec5 0x1edc3c880e0906f 0x93c37486e1123e) (w 0x1e4601e81ce8dc3 0x1d3241dc3e103cd 0x1afc02d474d8dca 0x18ee0a4863a8d7f)) (q (w 0x1da2307c2450c1d 0x60413647698932 0x6a41fe418184a6 0x23743b942538896) (w 0x96c47443fd8322 0x20f60f181f08897 0x6d2423c49b10bd 0x2e433c4849842a))))) (q (q (q (q (w 0x99c03e82749097 0x1f1a03ec23d0f16 0x1a1a2ffc4ff0bfe 0x1dac37446879022) (w 0x1f7a3b5c91f0356 0x1d441a347c786f6 0xf6c10684c48ea3 0x20d21eac7af07aa)) (q (w 0x87c030809d06ee 0x8340d2813f0602 0x4fc18086a703f2 0x199c08885ce80c3) (w 0x4260848884813b 0x1c7c02f88cd0595 0x3c084800307ea 0x9ac34c85150482))) (q (q (w 0x26c09a826701a6 0xe04a880f0f02 0x199c04e86190cae 0x8d43ce400f8072) (w 0x27607d82668073 0x3e2d485b1001d 0x206207dc4e50eb1 0x16bc333410986da)) (q (w 0x6962da86668223 0x199a0fcc4250ccd 0xdf433342cb87ca 0xdde203866686db) (w 0x199a1bec4050ccd 0x102433343e58816 0x101e2138666880b 0x199a1c0c3810ccd)))) (q (q (q (w 0x10bc33343838706 0x102e21486668813 0x199a1c3c3870ccd 0x10ac33344258862) (w 0xec61d88666884f 0x199a1d9c3b30ccd 0x10b4333414d829a 0xf8e1f186668853)) (q (w 0x199a0a3c1470ccd 0x53c3334145828a 0x52e0a58666829f 0x199a215c43b0ccd) (w 0x10d4333442d8866 0x10c621b8666885f 0xfa2219c4390ccd 0x106420943e98832))) (q (q (w 0xe2620c83888827 0x5421f3c41907cd 0x10641dd41518832 0xefe20c83be8777) (w 0x3a1dcc4190771 0x125c1d6400f8b66 0x10662d6866a875b 0xe20a4c1490c6d)) (q (w 0x1541db40398936 0x10d602a8584876f 0x14320fec56103f9 0x10de02d86e509da) (w 0xd0419f8361069d 0x10e61bb87cc867f 0x10b221dc3810a1d 0x1c6203ac42f00ea))))))) (q (q (q (q (q (q (w 0x6441c84585870e 0x16c61f285a28b5f 0x10ca063c0c704d9 0x19021c1c383029e) (w 0x111c36045b5854e 0xb6c1d5806f036a 0x6442a1871905ba 0xddc1d983a48757)) (q (w 0x186629888148b9f 0x1b1231bc23f0c8d 0x1de41924657835e 0x992333c7fd035e) (w 0xdb421546378c6e 0x5b42b486368cd7 0x64431846c58c32 0x186630c86c50eb3))) (q (q (w 0xc4c2f7c5ef0bed 0x9e62a382788d8b 0x6940a78147086d 0x1e76165834e886f) (w 0x12741a347df87c6 0x1d041ec849d86ba 0xf663d7844d03ca 0x1d02270c60909c1)) (q (w 0xf64334802f0ea6 0x195e2a7865687b3 0x90c28e808304cd 0x1432227c6d1089e) (w 0x1d4e1f2859b0eaa 0x186c37e814b0865 0x1d5402d8353001a 0x96c3e048118702)))) (q (q (q (w 0xdc01e800b0f6a 0x20662a58105039e 0x20d62a483770b41 0x191a21dc49b0875) (w 0xccc0e2484d8d1e 0xcce18f88a90336 0x236c17e806503d1 0xd3a0f4c2450566)) (q (w 0xd3a428c4d30986 0x10943f548538ffe 0x1e5c0a64425870e 0x2176153866c90af) (w 0x10ca42bc30d10ae 0x13042834861870e 0xe1c02d834f09d2 0xe041a0486586da))) (q (q (w 0x186c16886be90cf 0x1afe14c863110de 0xf7c3c9849b0a0d 0x213435f822909d2) (w 0x126c28384d9095a 0xdec0f2844d0cda 0x1be433744e9870a 0x16a433646bf8e32)) (q (w 0x220630c87f48f27 0x1f9c442c38d0c61 0x19b4440802f07d6 0x1dd4471837c910f) (w 0x16a444c56d04f2 0x142a447c147029e 0x1c2c30d48918faa 0xaac347866c9127))))) (q (q (q (q (w 0x1a3244ac29f0c8e 0x7a4327468d89d6 0xa7c323863f054a 0xf43f881c49137) (w 0x136c21e866f0e16 0xd4c2858669005e 0x1fc6242822d0c36 0x150c1d6818f0631)) (q (w 0xe1c385866f005e 0x186c32f824f06da 0x1f44093842e913f 0x1f4c142805b077a) (w 0x19bc158854b05d6 0x227c06687e70d46 0xe1c127829f0c8e 0x15e41e987971136))) (q (q (w 0xa1614f86470ab6 0x152c0df819b0b1d 0x10f433782b108d2 0x19a43f386a309b6) (w 0xd4c3f8850f0a16 0x12141428189045a 0x12b414f86470cb2 0x6fe44d824f112a)) (q (w 0x1682142c22d0e9d 0xa1214fc2ed07ca 0xa160df8895095a 0xe040ab865f0c35) (w 0x1dea0dfc1bf050a 0x124435942858112 0x6fc44d8189035e 0x15b42b5834e837f)))) (q (q (q (w 0x13ac24787c7102e 0xa940df864e85db 0x6fc155866c837f 0x3b40778692837f) (w 0x163e454866881df 0x215c0b686730d7d 0xa6425b86470906 0x6fc311823510ba)) (q (w 0x87c17c44838cd2 0x9d40598747026e 0xe7a32fc2450566 0x144c2ac88a50162) (w 0x12dc228857710ee 0x2c618f8481087a 0x19ce0bc831108a9 0x19b415086470cbe))) (q (q (w 0x186c241864f0162 0x163c0cd819d0b6e 0x120421e81bf0c46 0xba058c6690c7e) (w 0x1be442e40af815e 0x2bc2c7c64f0907 0x188c31f80b10cde 0x163a057c669037e)) (q (w 0x19a40df8623005e 0x6fc24186228163 0x162435144838cd2 0x120c32784670442) (w 0x19a4240843d0162 0x5a2110c0af063e 0xa4c148810f03a6 0x174100851b0a26)))))) (q (q (q (q (q (w 0x1ed423386ed073e 0xa0c32380a90562 0x22a40cd83ff050e 0xc7c1958481087a) (w 0x6fc311866f0a96 0x2bc110824f0cd2 0x53c20c88b8815f 0x19b42ad879506ee)) (q (w 0x1e3414c82a70c8e 0x93c39280c50dca 0x314241866e818b 0x191a062c0af0cca) (w 0x886150810f8fce 0x19b4062864f005e 0xf4445780f4850f 0x24142bf840d0726))) (q (q (w 0x3041df40f58aa2 0xf1c1c987bb075e 0xdda148c55107c6 0x16921ffc3ed0d8e) (w 0x1a2447587cd01be 0xdbc351861b046e 0x16841a782b106c6 0xa441ff87ff115e)) (q (w 0xa8407a858107a6 0xa1c33787830dea 0xcac193866d0daa 0x193c05786650aa2) (w 0xf7c41a40c5818a 0x154c2ad864705ca 0x1be42bb857b0cde 0x6fc31180c5096e)))) (q (q (q (w 0x31605786650cd2 0x15cc37c800d0cdd 0x87c05640df8c46 0x6412282b305f2) (w 0x2b615086470266 0xd3c06383630865 0x1ffc0a083a70d12 0xecc1bb80bb0f76)) (q (w 0x1a841c640f58a92 0x18fc07a83e90267 0x3d6066802f0cde 0x15d4228830f02a9) (w 0x4cc33684b7011a 0x31a099c481087a 0x5041d3842f0d12 0x4cc1d983770176))) (q (q (w 0xc9c0df862301ea 0x19a4062863f0656 0x334017866f0a92 0x173a05dc0af0cca) (w 0x11442ac830f02aa 0x1b5425b808d0aee 0x19bc2a480bb0a4a 0x188c21e80cd005e)) (q (w 0xc9c0578665037e 0x1204062863f0656 0x2b433640af8cd2 0x188c057861b01be) (w 0x31431f8669037e 0x2be42e864e815b 0xa6442640bb815a 0x6fc31180bb096e))))) (q (q (q (q (w 0x2b633480ad0c9e 0x1ef205dc1010a39 0x10cc1e3849b046a 0x1bf41c0814d0856) (w 0xd3a062c0ad0cb2 0xf1c33682cb0952 0xe0437e84330856 0xbc33780ad0cb2)) (q (w 0x9dc06680c50c9e 0x6fc311842b07a6 0x19641c086fd0cd2 0x126c39c40c7815a) (w 0x5140a5805b01bf 0x193c017866f018e 0x2b432c8381018a 0x5b42ff40c5819a))) (q (q (w 0x1d5406f81cf00b6 0x1964334849b0082 0x2e438240c7815a 0x73434481b504aa) (w 0x126c02c88470e2e 0x1dbc00440df8082 0x193c10d80410d12 0x93c4934009846a)) (q (w 0xc74446850481eb 0x1c234846b09b6 0x72c0cd80f5036a 0x126c02080df0012) (w 0x19a4240843d037e 0x31c02c80ad0cb2 0x1cdc36f81b48013 0x217c38b850d0d12)))) (q (q (q (w 0x126c02082350072 0x24337802f0c9e 0x2606680ad0cb2 0x13a2058c0cd0161) (w 0x1c5c2b981b509de 0x188c11a803910ba 0x240628669037e 0x2b432c80410936)) (q (w 0x2282063c0b10cde 0x5b40da874909de 0x126c4238717039a 0x31c32788e70082) (w 0x31433480b10cde 0x19ba062c0ad0cb2 0x31412780b10e16 0x2b432c8009070a))) (q (q (w 0x1be4110866c8013 0x6fc31184830c9e 0x19bc004861b0cd2 0x8d435e864e8163) (w 0x316004861b0436 0x18fc0cd824f058d 0xec433280db08d2 0x136c1be842d0c8e)) (q (w 0x1434482857f0542 0x120421e83810876 0x2b432c849b0cd2 0x186c0df800d018a) (w 0x1a7a063c0b10012 0x143c28684ad09b6 0x2b432c849b087a 0x37e3348481018a)))))))) (q (q (q (q (q (q (q (w 0xfb42c084f90b45 0xdcc211842107a6 0x4fc17e82b101be 0x342a08783018e) (w 0x160c004861b037e 0x227442e40b18162 0x2b432c83730702 0x2c432780090c36)) (q (w 0x11a40b686b08013 0x143425684db0e92 0x120421e80090a1e 0x2b432c849b0cd2) (w 0x26058864f018a 0x1bfa056c2cb10a5 0x191c499866f0fda 0x2442e864f0542))) (q (q (w 0x1d5443240b18cda 0x9e4031837d0ea6 0x31624885650dfe 0xa9c150810f0c9d) (w 0x2433680c50cde 0x31433740b18162 0x24153864f005e 0x193a063c0b10cda)) (q (w 0x1bfc15882a70d2a 0x31e063866d0012 0x31c337802f015d 0xc0c2d840af8162) (w 0x1bdc31140b18dca 0xa64323855b0cd2 0x21aa063c0af037e 0xd0c3aa831b0146)))) (q (q (q (w 0x1041c086fd0a1a 0x1f2c1b484d88147 0x18c20940df88ae 0x37c2bb855304f2) (w 0x186c17680b70146 0x11fc243800d0cb2 0x151c33484b70ae6 0x193c406866f09d6)) (q (w 0x6fc31180af018e 0x1e4402d40a38012 0x18c32382e70eaa 0x154c2ad816d0eea) (w 0x12dc24885770ec6 0x6fc311880d0cde 0x2433480af0146 0x28e006861a8013))) (q (q (w 0x193c406866f0012 0x188c0578573018e 0x20143864009837e 0x2be275879b0912) (w 0x15b403187d90e99 0xc5405784bf069e 0x2be00484430a86 0x1c34282836102b1)) (q (w 0x110c244854305da 0xff205bc4eb0012 0x2407f866d0a86 0x193c0578324818f) (w 0x1e6c275800d0cf6 0x3fc0df80c70cde 0x150c0c8877310d2 0x64400440df8012))))) (q (q (q (q (w 0x2bc3a0866e81eb 0x1dcc25682a70cda 0x2be004854301ea 0x8d405787270d81) (w 0x110c244854301ea 0x2be06f861b0012 0x2dc192867b10d1 0x243cd854709d6)) (q (w 0x31c33740af815e 0x6a400540af815e 0x6443b484930722 0x186c05784430a86) (w 0x19b2057c00901be 0x2de00484c911ba 0x186c31f82bf0d45 0xc6401488c3098e))) (q (q (w 0x116c105853906c2 0x64424b84610ece 0x2405b85830a86 0x186a063c64f015e) (w 0xe040ab80df8722 0xc5c3b3800b0416 0x150c150866d0322 0x61c3278583015e)) (q (w 0x2dc00480c7092a 0xe0435380de81eb 0xc5c3b3800b0416 0x160c2a182610eb2) (w 0x31c24a8187015e 0x191c15c80b70012 0x1eaa05bc64f01ea 0x237422d8507042a)))) (q (q (q (w 0x64424b86af046a 0xa9c33685430b06 0x10c205bc009016e 0x1e541e983870fee) (w 0x8ea063c5550af2 0x1ce206fc23900da 0x51c02d84190816 0xa64323855b0f2a)) (q (w 0x2dc33780df092e 0x37e00482a70cda 0xb741d582df05ed 0x64424b8235061a) (w 0x2bc05b866f01be 0x15cc00640df8012 0xa8406d864681eb 0x19bc0df80f50cda))) (q (q (w 0x36e06f864f016e 0x1bf41c081450865 0x1b040ae837d05ee 0x111c2568869032e) (w 0x944461800b030e 0xe4424b80b70cde 0x3d600485430322 0x3d407fc1e90c8d)) (q (w 0x37c32780db0c36 0x1184103800a81eb 0x64424b882d0722 0x19b4080c4c90a86) (w 0x2406d861b01ea 0x2b206dc26f015e 0x2b62a483e306ee 0x4942eb8339077d)))))) (q (q (q (q (q (w 0x13bc1e383cb05de 0x42440b853707ce 0x125c40a810108c2 0x1c6c15080ad0322) (w 0x2bc00484c90c32 0x19942a4826f01be 0x2b605b866f01b6 0x15642fd87a7118d)) (q (w 0x213c02e85c30d96 0x15bc2e3808d1026 0x152407ac1e90c8e 0x2dc33780db0cca) (w 0x37c32781bf0c46 0x199420880ad0cda 0x40605b866f01b6 0x15bc2d082e901e9))) (q (q (w 0x6fc31181e90c8e 0x19942a480df0c9e 0x19b405b866f01b6 0x28a07ac101015a) (w 0x22ac22d40a38766 0x14dc1c9839510d2 0x21a43a541018a86 0x19ec2778810821f)) (q (w 0xe042198119021e 0x4041d283a9064e 0x24051854906ee 0x36c33280ad01ea) (w 0x2dc33780df0c9e 0x2424b81bf015e 0x2b624b80088147 0x2be22c83610a09)))) (q (q (q (w 0x15b443480ad0e05 0x19bc00485430a62 0x1a7444940ad816e 0x93c0df8573001a) (w 0x28c31f80b70cde 0x36e00480df0c9e 0x4243da83cb069d 0x205c27381910d3a)) (q (w 0x2b4051863f0a96 0x36c336871b01be 0x125c00480b70cde 0xf7c1be40db8012) (w 0x191c172857b0b42 0x18fc2a585770ab6 0x2b405b866f0146 0x13243368869095a))) (q (q (w 0x2062004c00901b6 0x5bc24b8623045a 0x3c42e586690b72 0xccc33240a382da) (w 0x125c32c86f50cd2 0x2064423853508fe 0xc0410d80690e16 0x18fc051805d026e)) (q (w 0xae415982b50cde 0x1a6c009816d056e 0x18c4354809710f6 0x7d414740ad8012) (w 0x8fc03e863f0146 0x25c43d869b0026 0x28e00486310d52 0x28c33785610525))))) (q (q (q (q (w 0xbec17e806501f2 0xadc11f86a9015a 0x28e32380090c62 0x19ba056c2b300f9) (w 0x121440e40b780fe 0x37e3aa850a81b7 0xbc1c0853f02b1 0x1e04482844901f6)) (q (w 0xb2c1f187df0922 0x15cc062866f110e 0x188a062c0090c62 0x136c1ec8657101a) (w 0xae4022863f0b1a 0x19b42ad80090c62 0x10d42ea40f1818a 0x3d619781af0a72))) (q (q (w 0x206c44488510019 0xcbc07a85310c36 0x11431f854705ea 0x31433680f10cde) (w 0x240568630818b 0x188c428868c81e3 0x3d430d8889006a 0x2431880f10c7e)) (q (w 0x2431880c5016e 0x16ba01ac6470146 0x5413540a38a86 0x5b44234017802e) (w 0x28405c86e0816f 0x72c11381b48143 0x1c01b8727031e 0x1a02062c1910a86)))) (q (q (q (w 0x69421240b5816a 0x1edc3df88b881e3 0x10433140f58aa2 0x210442d875081f3) (w 0x17b207dc4b5095e 0x15ec04b8359114a 0x155c2ac826708a2 0x4062bb85150a22)) (q (w 0x1cb2084c49702b1 0x12bc13288591052 0xafc03e410f8ec6 0x6940a6830c824b) (w 0xc842f884e08267 0x1644289855d0736 0x106a09fc3f50e3e 0xd642fa406780ce))) (q (q (w 0x11fc09f805f066a 0x66c26d831d08ee 0xe6c23283310836 0x1cf413982010a26) (w 0x16442ae86830166 0x17e1fa871f0abe 0xcd401880010345 0x209c2e285df06b2)) (q (w 0x17c2e4805306fe 0x11dc198847f0836 0x66c100831d08ca 0x157426d82730736) (w 0x1cf405985130abe 0xfd4341871f0b22 0x16cc44040018ff2 0x17e38b88488063))))))) (q (q (q (q (q (q (w 0x193a059c29d0c59 0xb1415f8647053a 0x110c22d40018002 0x19e033841c827f) (w 0x247a0a0c1930ed1 0x43f14159844a 0x63e0cd88d48003 0xdb42188129082d)) (q (w 0x16ec49a41a38692 0x5ec07d81008353 0x8742e640fb82e6 0x85c08d4101843e) (w 0x16742d087b50e46 0x3ec439411b8a3e 0x52c0a2805a81f7 0x43c227883e828b))) (q (q (w 0x121c1ed8577095e 0xf43f5410f8af2 0x1a1a0dfc1c50ed6 0xdc00541cb8512) (w 0x19b20fac25b04b2 0x21e433742078f2e 0x82c2d9866c8417 0xc3409985ad0417)) (q (w 0x8d40e2876b04f6 0x145c1cf41f583ea 0x4ca10bc31f0362 0x7d4472830b0772) (w 0x8861858847060e 0x1982112c8ef0349 0x1ca211cc2250b66 0xbd405a82390b66)))) (q (q (q (w 0xf042f087a6816b 0x15e41d081a10d1e 0x7542ad86271002 0x54c0cb816b0c9a) (w 0x19dc331800b063e 0x8940e5415383e6 0x188437c86ba83e7 0x7cc005816b03aa)) (q (w 0x16c06680b502a6 0xa0405480b9017a 0x1c2c3db87c10a56 0x7140208037007a) (w 0x194c18481c708fe 0x89613781cb03ea 0x189437c84970ce1 0x894005816b03aa))) (q (q (w 0x2f402d80b502a6 0xa0429580a90172 0xf438587b70f82 0x71423f8041006e) (w 0x9bc18481c70ca6 0x2d60fa81cb019a 0x247c31d875701c9 0x84281807881cb)) (q (w 0x1b9402d800b039e 0x69c05c80bd01ae 0x2d40d580e5123e 0x3d433241538442) (w 0x7d40a980e9007a 0x88405a81ab123e 0x10432c81f302a7 0x2d40d5891f01d2))))) (q (q (q (q (w 0x211c32c41d58442 0x7ce0ea80bd0dca 0x11fc0f9831f1001 0x2f406b86e5039e) (w 0x66c0a981d50152 0x88405a81ab01ca 0x1c9433740d78396 0x66c0fa82170152)) (q (w 0x2a606b81cb016a 0x3e639280f901d1 0x3e405e86e5108d 0x7d448f80d70152) (w 0x196411080b50356 0x209407a40a98152 0x16b433b40f58182 0x247c07a80d70152))) (q (q (w 0x7d411080b50356 0x1c2c16d87608153 0x1daa05ac0a903ea 0x1d8402d40d782b2) (w 0x165207ac0bd04fa 0x6fc07cc6e50606 0x2a407a41538152 0x21b207ac1530356)) (q (w 0xc3438981bd0772 0x54c06b80a90ec2 0xee4074415981ea 0x35c0ac87b7007a) (w 0x129a0acc39901ea 0xc320dfc7b70606 0x5640df81d5846a 0x72c05480d7016a)))) (q (q (q (w 0x10437e80e882b3 0xf40de87ea837f 0x6f60a980d70152 0x1440d1c36f0345) (w 0x19f401082a903e7 0x3c424b80c70b4a 0x73c3db82b10732 0x3a40ac81d50606)) (q (w 0x35c05a80f501c2 0x19820fac1bd0152 0x22a402882a9018e 0x169401081f50346) (w 0xac41cc819b01e2 0x6fc0ea83030f6e 0x3d407080e902b2 0x35c0e580b502a6))) (q (q (w 0x19fa0fac1bd0152 0x73c0fa86631152 0x5640df81d50606 0x66c05480b50396) (w 0x35c07a81bd02a6 0x191c352863082b3 0x19a421e892f0012 0x19d20eac3270772)) (q (w 0x68c06380510552 0xecc07885a50042 0x8d418687b70562 0x6f407480e102b2) (w 0x2d405480d701ea 0x125c13f82b103aa 0x211c18682cf039e 0x3d40de80e9046a)))))) (q (q (q (q (q (w 0x72c05480d702a6 0xa02054c0b50cde 0x2a40dc803d0f6e 0x16940f781f2816b) (w 0x38401381a501e2 0x2a4374891f016a 0x3a447787b70466 0x1c94332891f0cde)) (q (w 0x2e43bc86e90502 0x522063c1cb04b6 0x6943db838703e6 0x19bc477814d0266) (w 0x5fc32986650e66 0x70c0e5800b02c2 0x169206bc0a90376 0x4cc07587b701e2))) (q (q (w 0x19bc33288ef029a 0x8c0fb87330182 0x196406380d7004e 0x2a40dd81c30396) (w 0xb642ca40c78936 0x57c07c871681af 0x1be411c40f18152 0x10243ad83b881eb)) (q (w 0x73403c827d0ec2 0x304372805b0652 0x8c0fb80e5017a 0x2a40e5802b004e) (w 0x8e06386e7123e 0x1c94186820b0265 0x191a03cc0a9036e 0x2a40b682cf04d2)))) (q (q (q (w 0x39403c828081cb 0x2e431881f70126 0x8c00580a104b6 0x31c373891f01e2) (w 0x2e400e800a8047 0x1e60548023016a 0x19a433780f50c45 0x35c02d82eb0cca)) (q (w 0x5840bf81830372 0xf43db830d00f2 0x30405481c101b2 0x72c0118041016a) (w 0xb8c3b381de8047 0x2f445182810a3e 0x1c841028755045a 0x9640d381830c0a))) (q (q (w 0x286242865880f3 0x10e2054c0371131 0x3c33640b58766 0x2d401a86470f2e) (w 0xc9c33280c10cf2 0x1fc49b8694816b 0x12c41e407f8cde 0x193a063c34b06d2)) (q (w 0x2d403f40d78046 0x3043f4819f0c62 0x19a203fc0d70cca 0x149c29c87c90282) (w 0x1fe03f866511ca 0xbc31880b50cdd 0xc743bb83b5019a 0x35c0cf844d08d6))))) (q (q (q (q (w 0x120421e82810336 0x14ec03f80c10fd2 0x1c4a03fc66511ca 0xea443f84050296) (w 0x14ec03f83b30f92 0x19942a880c111ca 0x52c13d86ea80ff 0x1544060887f121e)) (q (w 0x2d633283b300fe 0x36601e814b01d1 0x6fc09483270f99 0x6bc06c86eb00b6) (w 0x2d43e486530356 0x19942a880c10766 0x1a5406b40b580fe 0x1fe05a807f0562))) (q (q (w 0xae3ad802b05ed 0x2d603c87270015 0x30602086fd10cd 0x14e414082ad0ead) (w 0x1fc1cc870b0f6a 0x24206bc1af0a9e 0x10c2048c055022e 0x211a06cc37d07c6)) (q (w 0x126c06040e5845a 0x1edc37287a28183 0x47c1e840f185b2 0x3e61c283b681eb) (w 0x47e0d2888f0619 0x14f20a5c499039d 0xcc3ba41538892 0x57e019883482b3)))) (q (q (w 0x904121801706b5 0x5e13288590be6 0x112c17086ef00dd 0x5862a78489035e) (w 0x119c23582010341 0x68e2b78158833f 0x16b420c888f0861 0x6ee0d2843a8373)) (q (w 0x3c60d7848f01e1 0x17da0dec24911c1 0x22020e1c5570ab2 0x1040a541cb801e) (w 0x5400880d28297 0x118626 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69825498636343),(1,572010483285401625),(4,2097333),(6,1148556454987833369),(7,17249050677),(8,11953832472922518978585),(11,468429891416006692),(12,454903697558937605),(17,12953510041),(18,13423386765),(21,7416482926025575112837),(23,125352848924696),(24,139103590645953),(25,17249067104),(26,17181392961),(28,110513871962265),(31,118760746303633),(34,563006032876888119),(36,32040113293503725050454061),(41,222654191878160),(47,72241877830976194833612903),(48,4685909879623766089753),(49,1153061709117907046),(51,53332622934033),(55,127554490237073),(58,9445732885817342435424),(59,9445804952208547651729),(60,1044961019913592985),(62,35738289102901),(63,12282175574),(70,35737819275309),(72,55314924013426486591783059),(74,3556974611),(76,240180014621494573192085487634),(78,51130847871009),(80,13422633063),(81,125906229338259),(84,1044931882184286341),(86,35738087776309),(87,633899053370824349284533289165),(88,9445881514499107070048),(89,1139513522142052404),(90,8560320675133026148498),(91,110512731004965),(93,302086991589014615815912308740),(95,7969961801734012739720),(96,110514207400032),(97,968378385771700371),(98,8560320674031970852967),(99,507614962566603457268829946001),(101,529896674200265659208277532805),(104,12483272801),(106,110513872101478),(107,1148518520562253926),(108,77380661434344975260450912),(109,495452590436966473),(110,109961968525449),(111,1153052362329948318),(114,110512529768601),(115,1787958192144269316),(119,3911052049635980042244),(120,905329640792842342),(121,986391133604241540),(122,75566055071195379098968215),(123,12482682905),(124,110511657197708),(125,563007134804385836),(127,102262970523703),(128,1783461189855322142),(129,75566239552130970614644899),(130,9408663733091710558361),(131,905324141422518374),(132,9003074083391570280648),(133,69827175915551),(135,4612235513113774465077),(136,141304358510688),(141,633902378359590674180397605008),(143,869299193499730016),(144,9224362949183414984863),(146,69823350890549),(152,1842025578270933025),(153,869299193499557984),(156,2576128494387741050672339195822126),(159,9003074085041038721126),(160,1099004218328031365),(162,95668317397088),(163,106113677910112),(164,936854835633987724),(165,1031434827398938777),(166,106113677860960),(167,106113677795424),(168,864779649745551457),(169,74357940975869038209417318),(170,309514329593226966059486396461),(171,68725986828313),(172,1148555356684468320),(174,8389492833),(175,1148555358362910816),(176,1031427131287216230),(177,128654404575399),(178,9224480056517621768355),(179,1153061708850094270),(180,4649079464410648657936),(190,2535571103424877847793002120101892),(192,134152566628500),(195,1062977070777671843),(199,91817744228407),(202,125906229502054),(203,1017916331868324003),(207,88859885128367218314625058),(209,1148522371134308448),(210,17248559200),(212,2398283913859013165060),(214,11745419366),(215,12282290278),(216,463924643527991334),(217,100617059360870),(218,819750800901554279),(220,9408839397669386854496),(221,1062960025931481184),(222,30239120072723),(223,905311496300576864),(225,217711691915340),(229,139103590645813),(232,571991241496305699),(237,9482775006494145585254),(241,128655344099495),(243,68725651382317),(244,68723839295543),(252,122610379333728),(253,9445777926760882086064),(254,69822948196399),(257,1648386740300103743),(259,16912228411),(262,69825498456095),(263,5192928283521803768455752859795631),(264,1144045712696500327),(273,9445881513402212671661),(277,95118897062021),(280,1153052360249286801),(285,125906229526664),(291,216057726263300),(297,17114095718),(312,3210102802482041643047),(315,68726255484973),(316,1153061709118423142),(322,9076622340863443492927),(335,77380661420849018107584608),(355,1148528418180448422),(356,69825498669118),(357,139103053652064),(358,563007134804320292),(360,106115691405456),(361,292751569643012113),(368,1107988324952621200),(376,70126147164357730204156036),(383,75566940623001157109244051),(394,1099004218328064201),(397,130307430326404),(401,118210990497894),(403,13423403111),(404,14362927207),(407,140202900643942),(411,1148557008570073190),(414,8560226109437932511365),(415,70730720718609487465332872),(419,4021867644610805334060),(425,1153047412648313005),(427,1139539913912131717),(434,1153052362061488304),(435,77380587633871626845093990),(437,824253850504642696),(438,14027432032),(443,140202699579488),(446,140202699612256),(448,14027399264),(449,77379443782593027605930080),(451,14026940512),(452,941364485729419361),(453,9076798001593163866135),(456,1098977825887821971),(459,1139544861512597606),(462,130307497607341),(470,15369535661),(472,119311441666144),(473,119311441272928),(477,119311374155873),(485,9445881518899032973502),(490,4686035998006323847213),(497,139103053766752),(498,140202699120736),(499,121510666272865),(501,69823350874137),(503,53332421566534),(507,140203101831270),(508,572024229395660831),(509,38387305910397901178519568),(513,74357018553099709329178777),(515,122610379268192),(517,122609573568608),(521,1004422578033639521),(522,1112518865903722669),(531,121510599204960),(532,121510598811744),(533,9445723876418527690848),(535,9445732885817342558304),(536,9445732885816805687392),(537,9445732883617782431840),(539,8560226105037402456160),(541,1153051260469248096),(545,15369789542),(549,1107986124788408467),(558,1062975419295572070),(560,1062977070777794724),(561,1144045712696664167),(566,128106528039079),(567,135805726679142),(568,131404995551334),(569,9076870068534930620518),(570,9076870068534930358374),(572,9076843028243052683366),(573,1071974922304405606),(574,105014568083509),(580,15638241382),(581,128108474212454),(582,1031424930250670182),(583,15638012006),(584,1908838),(590,4095668131704727093292),(591,549500184615862322),(594,36876296268389996135145517),(606,3689546993468761587716),(610,37782252619199738525622302),(611,1099004215442186388),(619,125906363785364),(623,572024229798092847),(626,16040943718),(629,17114718310),(630,16040452198),(632,140203773485158),(633,14610384315711524388909),(634,1144045712696524903),(639,1153051260469248145),(675,17114783846),(678,16577650790),(679,16577388646),(696,9445804950007443751057),(706,1148532816898154592),(709,73751153519577967013077138),(721,1153061708313116862),(722,7674638256168789745804),(725,572025878998425662),(730,869294795788353590),(732,216056316706820),(733,218255339962372),(734,463922444504809545),(735,220459195646028),(736,8559901795280186941477),(737,224853215133712),(741,215507366297616),(742,217706389553168),(744,1801489334743490578),(745,14832083052),(748,13221625997),(750,3252519),(753,37782510824076075449327632),(755,1992455546986249207812),(756,1148548761762881719),(757,112163609419925),(759,178677753790540),(763,217710416576588),(764,436896996302168089),(765,224307486343244),(766,216061149134924),(768,8389435445),(773,1153051262348558529),(774,9445881518896750977126),(775,563003834994483255),(776,218256615301124),(777,12550824068),(778,1148520721598988442),(780,16980599013),(783,69826370822199),(795,12482682916),(801,108312969625746),(804,110513200857246),(808,1783461189653897241),(811,130857253134438),(813,968374536876777616),(814,1787984580960264210),(819,1031434278112747622),(821,9445723876418326364256),(825,3837377684774920232965),(834,436896996973273119),(837,220701673461628944),(838,1153061708178497638),(840,15905824890),(842,6510092350),(843,12818587713),(844,3691421716),(845,3959857188),(848,53330676506679),(849,4362584089),(851,53330676531225),(853,127554490146961),(854,134155787935846),(855,125907034874022),(858,100067035111527),(859,55529028624429),(860,68725987065888),(864,73753035317191153793925252),(865,41543364890752995782598201984075350168),(866,3911115109379162546180),(868,69823350890544),(869,1837537375631974445),(870,3911115109377417396240),(871,69825297080375),(872,1787984580960362514),(873,1153052362061512897),(874,16443154556),(875,1153052362330144961),(876,56631627382820),(877,1148548761561784510),(878,8449514106052710547592),(881,70126110063690805182267524),(882,12953460894),(884,106115154436246),(887,15369281682),(888,34088551882790),(889,1139536613497962598),(892,69827377799213),(893,9408902456309097799782),(894,119310501748832),(895,140204712640614),(896,9445881522748867313884),(899,127555496943752),(900,139103993372853),(901,1148518522240049296),(902,9003074085041038983270),(903,8560113493055747694694),(904,15369347208),(906,1107991623756079127),(907,127555161317512),(908,140200686117008),(909,140204712960220),(910,1148557009576886492),(913,140200551866512),(915,1044961019443748997),(917,8191322758109136601190),(919,1044940128723001480),(920,8389361715),(922,69822948237334),(923,131407210209416),(925,17249050720),(927,571991241496346666),(928,8523849836),(929,9445881518898898723006),(930,8781695138458540515430),(932,59380540940324),(937,77380661339771582109180000),(938,1450142),(940,15369281588),(941,110514207752337),(942,122607426191521),(943,125906363768934),(944,1153027620230865041),(946,110511858630792),(947,1099007517265797284),(950,1153051262549885121),(952,968378386040152217),(953,1099008066819752038),(958,6510092336),(959,3557179417),(960,3959857177),(961,16980598910),(962,1148545463496335462),(963,1071967224515027046),(964,391847256133091353),(965,3691421732),(967,1130507972357013670),(969,17249067132),(970,8389607521),(971,8389402683),(972,1153060609405452493),(973,140203102093414),(974,1139539363418030176),(975,140201021595750),(976,69827377741886),(978,140200283398310),(979,1837537374759501869),(980,131403183644834),(982,68725651185684),(983,8523849820),(984,9445795942809531424944),(985,9003074083390160969830),(987,106115691372688),(988,8560284664479895593158),(989,9076793500193768792262),(992,9076653868811560362128),(993,73753035317191151377784965),(994,3691421721),(997,129207046316134),(999,9445881513400602067119),(1002,11879686302),(1003,9408965512754617630815),(1005,73752924506089333772664934),(1006,463926291855884326),(1007,139103926198368),(1008,572010484828979259),(1009,16912474209),(1010,1783495275789672464),(1015,53330676416537),(1017,139104127631578),(1018,1153060609606852828),(1021,100615918256230),(1022,125907370434662),(1025,12550840364),(1027,104465887019110),(1028,12147179564),(1029,1108016365787439206),(1030,125352849416237),(1031,53329870921750),(1033,53330676473887),(1034,139103590695076),(1035,633902378359595186579071369408),(1036,9408884413322547724441),(1037,77380661420849021664624742),(1039,436900847076114497),(1040,1148557009039655014),(1041,1153061708312830135),(1045,68725987065881),(1046,139103590326435),(1047,9408965512751597469840),(1048,38387305887873854989656080),(1049,125909316288644),(1051,563006585048571949),(1052,1004420376862843026),(1053,8389238829),(1055,1783494180103602273),(1056,1024091),(1057,8389402715),(1058,1031449121452834983),(1061,1148520721598849171),(1062,12483272812),(1063,8389484589),(1064,15906586797),(1066,91882088771732427979923472),(1069,434195),(1070,12953493628),(1071,1044945626281050265),(1072,9445732883614561083488),(1073,468430992672432175),(1076,15906676954),(1079,68725986730009),(1080,68726255165485),(1082,69825498669088),(1083,8389484645),(1084,8523849825),(1085,10200981525),(1086,125358017388681),(1088,140754468774108),(1089,14646953510047129419780),(1090,16979017780),(1093,114905475432540),(1095,106114550341728),(1096,9445804952206936744094),(1099,1031438677367636101),(1105,1107986125593821343),(1106,32040260867454665727688722),(1107,1783494180103561313),(1108,463926292795432998),(1110,436899746289295377),(1116,7932969247040450445456),(1117,8560190076241860485272),(1118,1044945627421900945),(1119,1112518865903722660),(1120,436896996301938708),(1124,68726255525965),(1126,69827176415279),(1127,55528894341140),(1129,26642653220),(1130,69822948237350),(1131,3557064729),(1134,15905841277),(1142,139103590695093),(1143,6752080344761731047497),(1144,8389492813),(1147,127557375934609),(1154,16980484314),(1155,1148543812550574166),(1165,7969961809430661243028),(1169,9445795942808658911377),(1170,77380661420849020255322271),(1178,217707664752673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2448948,get4 s2448948 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2448948 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104a00ac4a1093d 0xd1a091c3cf0246 0x574211855706aa 0x431f415d8f2a) (w 0x1dc1c441d58cca 0x14540ba826480ef 0x5d6279857701ce 0x158414981d101dd)) (q (w 0x206c372850681df 0x18c2a384eb0922 0x141c372881683bf 0x18e031854709d6) (w 0xc020f9c1ff0341 0x121c228845503da 0x16f20f6c13b087a 0xe3c029839f0226))) (q (q (w 0x8040cf85e70bbe 0x52029c31f08ce 0x172c2dc8247071e 0xfbc02986850092) (w 0x12618f84670402 0xaf4210832d033d 0xf042104053822a 0x7d645683790227)) (q (w 0x7de30487e509c5 0xcb428e815b0fb9 0x107421083c50786 0x121c21e83f300a6) (w 0x1f740ad819e80a7 0x10841e1832d0a3a 0x16242c382bf083a 0x7dc2ee805302d2)))) (q (q (q (w 0x121c0fa8345087a 0x5a60f682fd00a7 0x56e0ad82470341 0x119a089c1130845) (w 0x1624200419f865a 0x11a419681690842 0x4ec0f687dd1152 0x87c10e85c30c06)) (q (w 0x5a621e84870efa 0x54041808701f9 0x1004210832d08ce 0x6842dd8049057e) (w 0x12c43a4817103d6 0x170c301830f0d9a 0x172c09d816902b6 0x87410f85cd0bba))) (q (q (w 0x121c0f683110efa 0x14c0cf4049887a 0x14e243843d0226 0x20404180150bf9) (w 0x6842f380fd0bb6 0x80a00ac17103d6 0x1d2425885fd0c0e 0xcb43ee8467002a)) (q (w 0x204c08a810d0842 0x10f40298049041a 0x121c0f68311061e 0x1a543be821d0276) (w 0x1262438672802b 0xddc1d2853302bd 0x18aa029c3b30a92 0x233a040c6390166))))) (q (q (q (q (w 0xaa431140878136 0x3f60ea866e8167 0x188a086c2090b3d 0xf7c40f41138546) (w 0x56e14d8622822b 0x1f6a0afc22f0c45 0xd9a0b4c667035e 0x19c2e5419f8c32)) (q (w 0x1c8c2d34067919a 0xb1439f41a18ade 0xf6c0f341eb848a 0x556421808d02aa) (w 0x42c25d83c10989 0x1e8436487af05fa 0x42e15f85550e82 0x6c209bc1370d99))) (q (q (w 0xc7c288851304e2 0x1e9c47885fa83cf 0x87c42785c31082 0x1d7c40341ed85f6) (w 0x7de38b81b483eb 0xe2447b805700e2 0x806286836503ff 0x188a102c18d0c45)) (q (w 0x14fc0cf4185830a 0x12640c6885e8413 0x82e24b8414831b 0x7b2106c4cd0c45) (w 0x4b604682fd025a 0x155426f82c10b55 0x1b2c098830083db 0x4c60f6855507aa)))) (q (q (q (w 0x9e210bc48f0e89 0x188a10ec03306ee 0x132c05742218462 0x5dc00b40af8912) (w 0x10da112c481002a 0x7d2117c381091e 0xaac31140f181e2 0x8ce00486308463)) (q (w 0x8e61c084950a1d 0x3aa11fc2a50c45 0x18f2044c0e90112 0x39c0e140e980fe) (w 0x62431142478976 0x8b611686228313 0x188a0f7c1ef0c45 0x62c311417f82fe))) (q (q (w 0x92626886228317 0x188a127c4d30c45 0x79415742518986 0x7860f281e084ab) (w 0x188a0ccc1e50331 0x134311404b8096 0x7c60f88622809b 0x188a0eec1e503b9)) (q (w 0x76431141d783ae 0x1460f2805083b3 0x188a134c1e50dc5 0x1c1c31142718dba) (w 0x9ee388862284e7 0x58a13ec1e50f51 0x8ac311416383ca 0x9fe35686228457)))))) (q (q (q (q (q (w 0x188a140c3ad0c45 0xe74311428786a6 0xa3e1b586228513 0x188a0cac1950c45) (w 0x88c31142918df6 0xa6e22e86228447 0x32151c7d50c45 0x1a34311400d83ca)) (q (w 0xa96428862283cb 0x188a154c8910c45 0x39431140c7818e 0x2a6054862281cb) (w 0x188a0c6c18d0c45 0x13c0f8420b8416 0x13541658700809f 0x125c3b342ab8a7e))) (q (q (w 0x7ce0f98468855b 0x19442a42038406 0x80c17d82fd10c6 0x16e42f286090bb6) (w 0x10f424082430c22 0x1742032c17302f6 0xac18d40838106 0xae02a84ff0eb6)) (q (w 0x70a0b9c1f70399 0x19740e1c8a71192 0x22ec08f41cd812a 0x7ea0fbc235092e) (w 0x91c41f41fb86da 0x39e0ba884f01ce 0x10ea0bac54b053d 0x9240ef4203845a)))) (q (q (q (w 0x57c0c641df801e 0x90e1068772831b 0x12720efc56503bd 0x15542c687a10782) (w 0x194416942478e82 0xabe2a48742853f 0x5a2159c14f10c1 0x1ff4192839900fe)) (q (w 0x13e35a804e82d3 0x15341918403067d 0xed4020849b0f96 0x20c425d8740856b) (w 0x210441d84c4856f 0x4b609682bd0602 0x5e428886c508a1 0x9dc166857707c2))) (q (q (w 0x9de420884f096e 0x55631f81550cd9 0x149c29c801d0f85 0x3841d18838803b) (w 0x4343ae40e181d6 0xb2c285866b0f32 0x83a075c73b099e 0x1c7402d85230a3e)) (q (w 0x159439d8407070e 0xf9406f83e50982 0x37e26084e70e76 0xa54107c0350c9d) (w 0x168c2ce852b0956 0x1cec06f84e70982 0xacc38c42bd8aca 0x1cec06f85a3057a))))) (q (q (q (q (w 0x2c410742b389ce 0xa5415984270a16 0x14ac28f84ab0e02 0x130406f859d0b46) (w 0x2c62b2873b09ce 0x44a06fc723041d 0x1fd431f86690d6e 0x2431887df05ca)) (q (w 0x2c42b2873b041e 0xace3ef8430852b 0x1a62084c53f0211 0x13dc0b942bd90f6) (w 0x10a4039806d0e02 0x13bc2a5851f04f2 0xa5439d85a10b46 0x3643ce406d8aca))) (q (q (w 0x1cec058806d0862 0x1cec05882b280db 0x1e641e8834e80e7 0x16c0398429022e) (w 0x168c29684ef00da 0x159439d82950b42 0x13e4380406d8162 0x15942d085a30a3e)) (q (w 0xe1c21380df00e7 0x83a036c73b00da 0x146c13240df8e76 0x18c432c81770b7a) (w 0x37c089866507da 0x7e438e85410dfa 0x1fd4334806d06ee 0x1b40fc873b0aca)))) (q (q (q (w 0x21c08940df9042 0x186c3348631041e 0x1fd438e854101be 0x1cec2b2806d03f2) (w 0x1b6036837d120a 0x1cec13c837d069d 0x37e26780b10aca 0x1d2408bc4c90cd1)) (q (w 0x8ca06fc0df095a 0x37c0bb81f98e76 0x1c7206fc1170492 0x1d621780750236) (w 0x159439d837d07c6 0x1d208bc0df00da 0x37c03685650e76 0x13bc086850a80eb))) (q (q (w 0x45c058834e821b 0x10f406d8664822f 0xca401f86690cb2 0xddc26d84eb00b6) (w 0x1d4075810d023a 0xaac1b687990cd6 0x1b406f81170596 0x1f3a01fc5650e76)) (q (w 0xddc1de406d8452 0x20ba03ac1b90856 0x1c74039851f07ca 0xe1c38c85650e76) (w 0x2c406fc7df007e 0x43605887de81d7 0x1d41f286e50375 0x1b4447810d0372))))))) (q (q (q (q (q (q (w 0x1d601f873b01d6 0x16c285859b0ec1 0x1d40dc83e50dca 0x1e7439d803f00da) (w 0x534058873b01b2 0x2c406f803f00ea 0x6e42c2807280db 0xfe086803f0e76)) (q (w 0x1b401f837d0fe5 0x3dc30d403f8162 0x142c24884630266 0x1cec01f82350a1e) (w 0xd3c3f9829d06da 0x149c29a858080db 0x7ac0e980ee80e7 0xa0c31482c5048a))) (q (q (w 0x4cc30d801900e6 0x124423184f5042a 0x10ec287850b0c5e 0x1b431a862b046a) (w 0x1e6444080b3053a 0xd3c1a882cb06da 0x1fcc01f866f0e76 0x12c4229406d854e)) (q (w 0x8d421d4075887e 0xd2c22281088163 0x1adc33440d98982 0x18c405880d901bf) (w 0x2cc39d84c1054e 0x1b603680230c7e 0x1b430d80f703f1 0xecc48d406d853a)))) (q (q (q (w 0xfac01740b1828a 0x3ae32780090c62 0x1cec036803f0cde 0x220438487de80db) (w 0x22207bc06d0e76 0x235c30d86fd028a 0x60c0e0800b044e 0xab41ab823902da)) (q (w 0x3dc318849701b2 0x220429f84c90fbe 0x3aa036c73b00da 0x1cec03683e31102) (w 0x16ea01fc03f0cde 0x66126824b0032 0x8cc33481770c6d 0x220401f80b3053a))) (q (q (w 0xfe39d806d07c6 0x18fa036c09b0c61 0x186c03686310d32 0x26e0f082188113) (w 0x248a06cc6910ee5 0xe1c28740eb870a 0x129207bc7b70606 0x58c30a41098962)) (q (w 0x1dc282410d8f4a 0x45e29a878e80ef 0x79208dc3770cdd 0x21c42c1803300ca) (w 0x15dc256823d10ee 0xa7c3f240658a2a 0x19433781ed0f42 0x98c32e817d0782))))) (q (q (q (q (w 0x21dc438809502f6 0x14542bb87310482 0x1960e6877f11ae 0x91a04ac8030c61) (w 0x15e415c802f089a 0xbea08ec6470ac2 0x7b409e812f0d16 0x47432382b905fa)) (q (w 0x83c39d866c825f 0x162a09ec2f5051a 0x23b4051882d0a72 0x1b5430d802f0eb2) (w 0x83c336800f0c62 0x4f435382f5051a 0xa84318413d8572 0x19b409e8884829b))) (q (q (w 0x844231829682c7 0x15a440a83970a72 0xad407e417b8a7e 0xa5c23186f302c2) (w 0x60c0c9827d0c26 0xf9c1a683cd02f6 0x143c283861b06c6 0x125c00780610396)) (q (w 0x58c089803f0992 0x191c2b4858305ea 0x3e10d866d027a 0x4f432383eb0299) (w 0x3c3be40618cda 0x19b401f8061005e 0x17740f98160801f 0x24d424e85190482)))) (q (q (q (w 0x9bc2268841013a 0x15542bc81ed0aee 0xbec15c86470602 0x210409b4061801e) (w 0x186c030809d8966 0x15dc2bc835d03da 0xbec16183010aaa 0x2744014061801e)) (q (w 0xb0c32380610c62 0x7b417d83010572 0x15542bb857906ba 0x210415b4061801e) (w 0x87c03f83fb0f42 0x15e41ae81ed0966 0x27600785550aee 0x1a2c105805d0f81))) (q (q (w 0x91c12b82b10586 0x15e4030809d023a 0x15542bb81ed095a 0x18630d844d001e) (w 0x191c03e810b0129 0x18431f81e9057e 0x14040a54061801e 0x2c22381870d82)) (q (w 0x64405185430466 0x14043b9409d8c62 0x64404e80c50e4e 0x27631882330a86) (w 0x6fc07ec13104f5 0x2e424680a10082 0x86c09587270016 0x18fc03c82fb05fa)))))) (q (q (q (q (q (w 0x3c23f809d024a 0x10407e80c08173 0xac40fa80a10652 0x18fc03f83990172) (w 0x11fc04e800f024a 0x91a030c61b00c2 0x15542bc82bf0216 0x29414286a28143)) (q (w 0x28431f84c70052 0x116c23088bf0a72 0x125c0c88577095a 0x184066844d0aaa) (w 0xa600786310a86 0x2560078095025d 0xa603083eb0051 0x19404a800f101a))) (q (q (w 0x3c0148669005e 0x19bc0ab8032801f 0x19a40328233001e 0x16a408980348053) (w 0x3c33780290cda 0x8ac147800a8053 0x35c2258055007a 0x18c2017c547035e)) (q (w 0x73c139816d0f16 0xbc31f822d0922 0x68a030c00f0cde 0x191c15886d10386) (w 0x19b40f4807d0f16 0x196007866f03be 0xcc36a87971011 0x18c411981890722)))) (q (q (q (w 0xbc31f807b00ca 0x2a017c00f0cde 0xdc017806584a6 0x19a4007866f00c2) (w 0x19b2017c0290c36 0x191c07d80618226 0x1a84404407b815a 0x18c411980958066)) (q (w 0x1ee007866f00f6 0x83c2d482070065 0x1ec31f884b0c8e 0x1204007866f05ea) (w 0x41445182a280f7 0x152c0bf8259034e 0x66c0d886588143 0xdc0c581c501ca))) (q (q (w 0x10f403f80a10016 0x15ac2d340a1845a 0x1340a8834f01c2 0x1b6c15281f10042) (w 0x22a4332854900a6 0x15c02c82150426 0x66c35a81b50cb2 0x2a40e280e508da)) (q (w 0x8b400580370316 0x16c20881a08043 0xa940f840378a92 0x136070840d00d6) (w 0xdc02686970b4d 0x2c435086470ade 0x19bc2a4863f045a 0x254004404d801e))))) (q (q (q (q (w 0x3c337804d014e 0x1360bf80070c7e 0x191c10786a10065 0x14e007866f05ea) (w 0x19bc026803d006d 0x249201bc1d7001e 0xf427e805b0e46 0x11a40cd81c5038e)) (q (w 0x8b42a4803709b6 0x3c337856f02fe 0x13608181a0806f 0x5ac01e852b0e46) (w 0x36c0cd84db038a 0x9742b7843d1152 0xb9c277804c80d7 0x152401b8057032e))) (q (q (w 0x75c12e806b0cca 0x39432c80530ade 0x8b421e802102fe 0x19bc03d80a10c7e) (w 0xbc17a8481001e 0x8633480290c36 0xcc33688370465 0x19a4007866f007e)) (q (w 0x89411940298042 0x5413b866d0b52 0x19bc00ac4810052 0xa63348021001e) (w 0x1e7c29c82c70649 0xe64014832f035e 0x1832014c00f0cde 0x16a41198035044a)))) (q (q (q (w 0x1fc30d800d007e 0x3c337854b0052 0x1f2014c0210cd2 0x16a437f82330562) (w 0x3c33780290c7e 0x18fc06f8020805f 0x55401940358052 0x19bc01780350466)) (q (w 0x540148021001e 0x19a4010800f0cde 0x86019820e802b 0x1c341b081b70a11) (w 0xfdc24484cb027e 0x15b4107834f0b26 0xbd4290856b0ade 0xa600a800f0cde))) (q (q (w 0x272017c5a9033d 0x3430d85e30de2 0x1df410f802f0cda 0x9fc197819b0c7e) (w 0x110c007866f07ee 0xc92017c0150912 0xbc01ac79b043a 0xa4007866f002a)) (q (w 0x19bc1cc8906805f 0xde00a802f001e 0x54c047808b01c5 0x1bf4323804104be) (w 0x554022861b028a 0x18fc3c2866d001a 0x13c4405800b0cae 0x122c007866f0a8e)))))))) (q (q (q (q (q (q (q (w 0xbc00a84430282 0x169c23e863e809b 0x14e2a385e908ea 0xa243d98291069d) (w 0xdc19b804c80d7 0x136007866f002a 0xbfc221814100c9 0xa42a3804d069e)) (q (w 0x540178443062a 0x190a026c00f0cde 0x1ac386818505fe 0x151c026820d0486) (w 0xa4221800f0cde 0x13600a802f0916 0x156c34d816d01b1 0xcdc336804d0c8e))) (q (q (w 0x54007866f006e 0xcc1978154806f 0x13ac10b8195066e 0x54221800f0cde) (w 0xdc1198631005e 0xe043a98278805f 0xa40aa803302b2 0x3430d81610916)) (q (w 0xbc29f800f0cde 0x76c30d4037802a 0x83c007866f001a 0x191c022863f05ea) (w 0x54017853f0cda 0x1e2a01bc037008b 0x6f404688130132 0xfdc01a819b04ce)))) (q (q (q (w 0x186c0b0863f047a 0x19bc01b800d008a 0x18c429f8029001e 0xde00a802f0a86) (w 0x1ae432383ed00a5 0x13ac01a87970276 0x110c007866f0912 0x18c429f866d0052)) (q (w 0xd600a802f0a86 0xf7c09d83ef02b9 0x241c18e80630066 0x3c337879b041a) (w 0x14fc3368029089a 0xd42458037005e 0xbd40104029802a 0x8ca010c00f0cde))) (q (q (w 0xbe007866f0066 0x5bc15d80970351 0x1e2c03e812d0026 0xfc336802f0d32) (w 0x7c0da81c8805f 0x88c0fd8319000e 0x83411682810406 0xbc10284970066)) (q (w 0x54007866f04de 0x7ec1a740078052 0x5d42d0875506fa 0xb9424b803302ce) (w 0x15bc003863f0a96 0x54007866f0042 0xa1c1b98114800f 0x77403c861a8043))))) (q (q (q (q (w 0x18543368021001a 0x13bc1f681230e36 0x208c2d082af0796 0xb942b7854b000e) (w 0x5424b800f0cde 0x3c086866e8043 0x2064437861a805f 0xce40182050c62)) (q (w 0xd630d886f0c61 0x36007800d0cdd 0x186c03c872701e5 0x19b4019802f001a) (w 0x1c1a780210b52 0x5424b800f0cde 0x1dc402a84128043 0x16a4006861b0f82))) (q (q (w 0x12ac0b385e903b2 0xd3422284bf09ce 0x15bc2a58007002a 0x3c33782e504ae) (w 0x125c42580b4801b 0x16a43d8871a805f 0x55c33640338996 0x84017861b0066)) (q (w 0x125c007866f000e 0x186a006c00d002a 0x86c11b870b0fde 0x1c007866f001a) (w 0x1e5c3c9400d84ae 0x83c323800f0cde 0x3600382f5001a 0x12b420f820b0fad)))) (q (q (q (w 0xf7c2f1857b00d2 0x18fc00a800f0cde 0xac4003813b001a 0x67423484db00c2) (w 0x5422684bd0882 0xa4007866f0ade 0x27c04b86950efa 0x1c318878b0d32)) (q (w 0x402010c00d0c7e 0x1ad40f8402f9106 0x17402085d904e2 0x1a2c32c820d0502) (w 0x5b40178021090a 0xaec43d8097013e 0x204c34c878b0436 0x18c400a877d0d2a))) (q (q (w 0xa4003800d0c7e 0x3c2d4866e8043 0x272014c0210012 0x19b40ab861b092e) (w 0x5401082610052 0x18fc07f8007800e 0x3c3378793001a 0x1e00382f5041e)) (q (w 0x363728143017d 0x193a007c37d0cdd 0x8c45d4015800e 0xa611682868043) (w 0x6ea017c85d0029 0x6440a54033846a 0x1162a78478806f 0x242026c4970189)))))) (q (q (q (q (q (w 0x110c05740538232 0x1762b1810880ab 0x7da030c0230195 0xc1c07b40638046) (w 0xe003800280cb 0x19a015c2370055 0x15bc337406787f2 0x1ae2a5866e80d3)) (q (w 0x19ba03cc5490cdd 0x15b4337407b8ad6 0x1fe2a3866e80fb 0x19ba045c5ad0cdd) (w 0x166c337408d8b2e 0x2462cc866e811f 0x19ba04ac4eb0cdd 0x13bc337409789ce))) (q (q (w 0x27616d866e8133 0x19ba050c2d50cdd 0x103433740a58822 0x2b616e866e814f) (w 0x19ba057c2df0cdd 0x44433740b185ce 0x2e61f2866e816b 0x19ba05fc5a30cdd)) (q (w 0x168433740c18b3e 0x32e2ce866e818b 0x13d2066c583082d 0x160c17940d78b06) (w 0x36e04c80c081b3 0x16a071c2510551 0x123c2b840b98172 0x18fc011861a81cb)))) (q (q (q (w 0x3ce01f86b70006 0x8ca07bc4910ed9 0x3cc33440fb8b66 0x3ec2d982090166) (w 0x11c187835e81e7 0x1caa023c4b907ba 0x21f41a040fb8cb6 0x75401f40fd8676)) (q (w 0xf9a07fc0f301aa 0x186a080c7bb0f72 0x16cc11981038006 0x15341918101076a) (w 0x3cc07f803f091e 0x3de2d980f68203 0xe4c20780fb0d85 0xd3c02d83bb0a9a))) (q (q (w 0x10419e826881f7 0x3f401580fb10be 0x2cc247803f0b66 0x13940808031054e) (w 0x13ec2be84cf09da 0x752015c0f301ee 0xfc06a802b0646 0x49c07a402b81e6)) (q (w 0x3de06a81d481eb 0x3d428f803f075e 0x13e42d985810a4a 0xdec272834f0ace) (w 0x3cc015838500b6 0x3da07dc10109da 0xfc1a780fb081e 0xe1402d837b09ca))))) (q (q (q (q (w 0x3de01584ed01e6 0x48407a828b03a9 0x11c42b385810a4a 0x3dc191834f08de) (w 0xdec27c805b00e6 0x1394276802b070a 0x404079803f0b66 0x3fc207872a8057)) (q (w 0xe4c07f407381e6 0x3d2039c07301ef 0x159c080807301ee 0x1e1c16b809a80e7) (w 0x11ec0ea409b8366 0x16c04d803f035a 0xd3403986e501ca 0x2cc14e80f30b66))) (q (q (w 0x241436b40738056 0x3cc247802b00e6 0xaf4119402b8b66 0x1401380e10c7e) (w 0x14340388269039e 0x394104809d0196 0x2bc37280ad00b6 0x30418282a70166)) (q (w 0x1fc2d98783012a 0xd3a002c4910056 0x312013c07d00f6 0x1432039c06b013a) (w 0xb5c181838701ae 0x694369409b8f6e 0x16a070c49b0702 0x19b2079c0af015a)))) (q (q (q (w 0xfc25683d30af6 0x3de15e863e81eb 0x14416883870291 0xfc33640fb84aa) (w 0x3fe003865481fb 0x142c1e380cd011d 0x42066c0f50866 0x4636c87490972)) (q (w 0x1e0440787150c95 0xc32080c0230c3a 0x302082c09d016a 0x312084c0950116) (w 0xdd4023410b8236 0x43611a8036808f 0x1fc07980270211 0x14341b283870213))) (q (q (w 0x1e40914111812a 0x30603480bf0182 0x44e21880f50a15 0x10aa08ac08f0861) (w 0x17c28340cd819a 0x46605080c480bf 0x8d424880b50221 0x1cc08d80c88223)) (q (w 0x1ba4141811704b6 0x1ac0a3888f0356 0x32604e80b50046 0x123c07283650211) (w 0x2c406d40e58116 0x78c0f840b180d2 0x1a6034811881b7 0x42611080e3069d))))))) (q (q (q (q (q (q (w 0x42208bc09901c1 0x2bc07980b5070e 0xe1c0664109802a 0x4660a786e5077a) (w 0x426047800f0211 0x1694030837100a1 0x142c06683bd0dca 0x23c084838701c2)) (q (w 0x2bc37280b50236 0x18600a80f3029e 0x7141e481650369 0x151402581ef069e) (w 0x4640a7803d0b4a 0xe2c13a403d8dca 0x18fc32382450c1e 0xcc193823f007a))) (q (q (w 0x234048809701ea 0xe1c089843d0862 0xac433480b50222 0x1b94056809d0142) (w 0x54079814f015e 0x174c218403d80c2 0x18401e84b7070e 0x5405a80f3029e)) (q (w 0x2d4119403d8cd2 0x56c25b874902ee 0x93c1a7404b8222 0x142c05f800f01c6) (w 0x952007c0b5046a 0x2fc205800f0012 0x47c18680590132 0x2d433482350096)))) (q (q (q (w 0x412007c03d002a 0x42a01ec0c9046a 0x1f1430e404b80f2 0xfc007866c80b3) (w 0x8f42e08264801f 0x964451876480c3 0x1cbc0b9408d834e 0x24605280c4811f)) (q (w 0x1adc04bc0230c7d 0x2863188669002a 0x284052c08b0011 0x21c30d40a1802a) (w 0x21e33480a10c62 0x21e04380a50029 0x254330823501c9 0x29605980148143))) (q (q (w 0x141a056c66d010e 0x56c06840af8132 0x3c00a8087017f 0x29c062400f815a) (w 0x1c3a03ec07900fa 0x2340cc87fb017a 0x153c24881070082 0x11415887e0810f)) (q (w 0xb843228087064a 0x6bc2a783990d56 0x124406f863d01d2 0x3a022c00f000e) (w 0x112043c4b70e82 0x19a022c6690902 0x17dc2dc83f107ae 0x1d428a8241013e))))) (q (q (q (q (w 0x216c132826b11a6 0x11400bc017008e 0x116007866902ee 0x19a4240802b0cd9) (w 0x19a40bb8017001e 0x3c0818045001e 0x5c43c800e802f 0x18bc4528138802f)) (q (w 0x66c23280ed0072 0xb2414981d10946 0x7f446a86cf0c3e 0x1584162824503d6) (w 0x18e400284810102 0x3c33480070c5a 0x8c314402b802e 0x5c003862d0056))) (q (q (w 0x4425c85ee8057 0x14240874900ea 0x19a4003862d0c72 0x91405580ba8023) (w 0xa7432385610e6a 0x21d421e817102f2 0x140158617026a 0x5c003862d0c72)) (q (w 0x600780010cd2 0x191c162824501dd 0x4425c8049053a 0x10f4000874900ea) (w 0xac30b813510ea 0x18b431c80050902 0x19a400b800f000e 0x24c12d80528003)))) (q (q (q (w 0x1edc069800b061a 0x1924016803b034e 0x5b40e781c7117a 0x16cc31780110936) (w 0x1c31682350c72 0x20c04280ce8023 0x16fc00c851d0ba2 0x17200cc43d0bee)) (q (w 0x11c477801909ba 0xa7432385610022 0x1409a8875087a 0x3c003862d0c72) (w 0x185c00086290cd2 0x19a437c80170056 0x3c37c80fd001e 0x362000c02f0cd2))) (q (q (w 0x3d427684310252 0x38401980d5061a 0x8d40d28381045e 0x21c00040118532) (w 0x8c431640018cd2 0x6611f8638802f 0xae00080a50cd9 0x19a424d804100c1)) (q (w 0x43c32c402d800e 0x3c2aa8669005a 0xb411f8630805b 0x400a802b012e) (w 0x54000823e8057 0xb43008630805b 0xfc336802d8cd2 0x1952015c02b005f)))))) (q (q (q (q (q (w 0x66000802d0032 0x5a016c0010166 0x601680190002 0x40178103001d) (w 0x5a2000c0070056 0x2007c00101e2 0x150c00040178932 0xae0c880008033)) (q (w 0x2016c4c90001 0x834000402f892e 0x11622d80008077 0x2023c4cb0001) (w 0x12fc000404988be 0x17613d800080a7 0x2030c3150001 0x225c00040678dde))) (q (q (w 0x206434800080eb 0x2041c6af0001 0xa0400040858d82 0xa60148000810f) (w 0x2046c23b0001 0x1dcc000409389ae 0x2ae2218000814b 0x2056c7fd0001)) (q (w 0x1c9c00040b38cce 0x28e05180008177 0x2026c04d0001 0xdc00040bd8c32) (w 0x15602a8000806f 0x2062c29b0001 0x81400040c9831a 0x18e0318000819b)))) (q (q (q (w 0x2067c1fb0001 0x182c00040d3855a 0x7600e800081b3 0x2018c0310001) (w 0x20cc00040df85e2 0x38e086800081c3 0x1902000c8450001 0x29c192405980b2)) (q (w 0x1dc06584730102 0x2542488055004e 0x9e03f80ab0116 0xc6202ac02b0149) (w 0x12440af80c50176 0xd2c06d40778192 0x31403b81c7004a 0x9624880cd02be))) (q (q (w 0x1f8a02ac01900a9 0x39a03bc015000a 0x99400980bf10b6 0x18c411e884304ce) (w 0x14009c63f0cda 0x2841958026800b 0x1542568299109a 0xa9c00280770032)) (q (w 0x92002c015000a 0x10ea012c03b02b6 0x9e0d2823511ba 0x9415e4077800a) (w 0x2ec07d40258c7e 0x69411a80cf0266 0x18fc01282bd00ff 0x18c400280770922))))) (q (q (q (q (w 0x1e33680070c9e 0x14012c1110029 0x237402a4007800e 0x7c0464055800e) (w 0x124008823501be 0x6401580ab0922 0x1c002805501fe 0x1401f8005004a)) (q (w 0x1e01a866c800b 0x1ba008c0d50009 0x149c45c80b300ce 0x2b40078021064a) (w 0x1400881af0922 0xc3184005802a 0x14c429080608007 0x1b94057805a801f))) (q (q (w 0x8601d80328023 0x19b4003829901a1 0x1e2c11a80b6800f 0x5ca012c631012e) (w 0x8d404582550162 0x4201ac0050046 0x4607580f30122 0xed4020800d006d)) (q (w 0xa5a006c007004a 0x14a412a87370182 0x1ad404781730a5e 0xe411a808b006a) (w 0x10400b800d03aa 0x8c00280070192 0x1e00380e3000e 0x3c1a7400d804e)))) (q (q (q (w 0x3cc03e804b00f6 0x2d41d8811b0706 0x3e405c400f800e 0x223c02380510862) (w 0x2d408b803300ea 0x8600383810042 0x82012c21501ad 0xca4003803301ea)) (q (w 0x19b40068005001e 0xe001861a800f 0x2f401680170021 0x3603c80070b66) (w 0x3e03688c10c51 0x199400785f90c7d 0x1ee2007c003001a 0xf1c1f383290776))) (q (q (w 0x1cc0188017001a 0xc2d980bd001e 0x3630d8005000e 0xfc00682a7000d) (w 0x17c01c400d800e 0xb42d98041046a 0x340028017000e 0x7fa003c00d0046)) (q (w 0xc411a850f06c6 0x1c01785b3005a 0x3e3f1800d800a 0x3c13780970005) (w 0x10c06383188007 0x1740e3801f02b6 0xbc11a80cd010e 0xfb4034400f800e))))))))) (q (q (q (q (q (w 0x22c3cb882b0c56 0x1e22008c6390c2e 0x1e54319851503ce 0x185c314801100f2) (w 0x1400386390c5e 0x1eb404f80e6802f 0x1641ef884310b6 0x3e0078003002e)) (q (w 0x1cc06c83ed1115 0x1e542bd8553095a 0x44080808b07be 0x3e001800f00d6) (w 0x3e00780230025 0xd8c1f3400d801a 0xf1c018802d01b2 0x2f4018800d00e6))) (q (q (w 0xe00780030b66 0x1404d805300c9 0x3dc0d2800700c6 0x363188003005e) (w 0x3e01f802f00fd 0x33c1c3804f038d 0xa401180cd0152 0x57c01d81a5005e)) (q (w 0x34007c00f000a 0x3d408a400d8006 0x3cc1c380d90a1a 0x222008c235016a) (w 0x3c0068003007a 0x38404240038006 0x64003802f009a 0x1400180a30056)))) (q (q (q (w 0x6940048002801b 0x94002400990f2 0x20c0c7864a801f 0x4e00182a70532) (w 0xc00382a70cc1 0x4e0048012802f 0x2400985b50005 0x4618280108013)) (q (w 0x374021801d04d9 0x4408f830d00ae 0xac0178235011a 0x22c0018019000e) (w 0x60402385ea8023 0x40da80450092 0x20c11a82010132 0x1c045802b005e))) (q (q (w 0x1400480030032 0x600680090022 0x6c18380c30015 0x8d40468093034e) (w 0x2600180010106 0x5c00488ef0ce9 0x140018001054e 0x1c4021400590f2)) (q (w 0x24c007801b0a1a 0x20c11a802f011a 0x64003802b01a6 0x14004c0030002) (w 0x3741864005801a 0x1c11a808d0126 0x27404580030002 0x694001c001000a))))) (w 0xc00840058012 0x540008023000a 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h42 h44 h56 h58 h59 h60 h64 h84 h92 h94 h106
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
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
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u120 := (R (R (R Z4136 u42 42) u56 56) u106 106)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448948 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1148 7),(R Z2408 u39 39),Z3756⟩,⟨(R u1 Z395 1),(R Z1388 u92 92),(R u60 Z2649 60),Z4167⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2900 120),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,⟨(R u84 Z892 84),(R u120 Z2054 120),Z3205,(R u84 Z892 84)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1205 u20 20) u56 56),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4005⟩,⟨Z469,(R u94 Z1533 94),(R u37 Z2714 37),Z469⟩,⟨(R u71 Z745 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z2931 121),(R u71 Z745 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3260,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z1244 57),(R u57 Z2503 57),Z4048⟩,⟨Z529,Z1562,(R u120 Z2781 120),Z529⟩,⟨Z778,Z1869,(R u121 Z2979 121),Z778⟩,⟨(R u84 Z1008 84),(R u37 Z2278 37),Z3327,(R u84 Z1008 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1288,Z2593,Z4112⟩,⟨(R Z593 u92 92),Z1590,(R (R Z2829 u39 39) u56 56),(R Z593 u92 92)⟩,⟨(R u65 Z845 65),(R u101 Z1932 101),(R u57 Z3118 57),(R u65 Z845 65)⟩,⟨(R Z1074 u69 69),(R u14 Z2349 14),Z3506,(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1163 71),Z2415,Z3821⟩,⟨(R u65 Z415 65),(R Z1392 u92 92),(R u120 Z2674 120),(R u65 Z415 65)⟩,⟨(R u7 Z713 7),Z1641,(R u120 Z2908 120),(R u7 Z713 7)⟩,⟨(R u84 Z901 84),(R Z2059 u103 103),Z3231,(R u84 Z901 84)⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1217 120),Z2470,Z4017⟩,⟨Z493,(R u94 Z1541 94),(R u101 Z2742 101),Z493⟩,⟨(R u71 Z751 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2935 121),(R u71 Z751 71)⟩,⟨(R u84 Z947 84),Z2219,(R u120 Z3292 120),(R u84 Z947 84)⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1251 57),(R u121 Z2525 121),Z4057⟩,⟨(R Z541 u67 67),Z1569,(R u120 Z2790 120),(R Z541 u67 67)⟩,⟨Z801,(R u101 Z1891 101),(R u121 Z3037 121),Z801⟩,⟨(R u84 Z1019 84),(R u101 Z2307 101),Z3382,(R u84 Z1019 84)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R (R Z4134 u42 42) u106 106)⟩,⟨(R Z597 u92 92),Z1595,(R u120 Z2836 120),(R Z597 u92 92)⟩,⟨(R u65 Z856 65),(R u101 Z1937 101),(R u121 Z3138 121),(R u65 Z856 65)⟩,⟨Z1080,(R (R Z2378 u78 78) u106 106),Z3610,Z1080⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1171 71),Z2427,Z3854⟩,⟨Z436,(R (R Z1469 u30 30) u157 157),(R u120 (R u84 Z2680 84) 120),Z436⟩,⟨(R u7 Z722 7),Z1728,(R u57 Z2923 57),(R u7 Z722 7)⟩,⟨(R u84 Z905 84),(R (R Z2086 u33 33) u42 42),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z905 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u120 Z1224 120),Z2479,(R (R Z4025 u42 42) u106 106)⟩,⟨Z509,Z1553,Z2760,Z509⟩,⟨Z768,(R (R Z1839 u44 44) u164 164),(R u121 Z2939 121),Z768⟩,⟨Z958,Z2254,(R u120 Z3304 120),Z958⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 Z1268 121),(R (R Z2562 u58 58) u178 178),Z4071⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1581,(R u120 Z2794 120),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R Z808 u78 78),Z1905,(R u121 Z3041 121),(R Z808 u78 78)⟩,⟨Z1028,Z2325,Z3388,Z1028⟩⟩,⟨⟨(R u71 Z367 71),Z1358,Z2639,Z4141⟩,⟨(R Z625 u5 5),Z1603,Z2843,(R Z625 u5 5)⟩,⟨Z871,(R u101 Z1941 101),(R u121 Z3149 121),Z871⟩,⟨Z1125,Z2385,Z3645,Z1125⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1177,Z2435,Z3945⟩,⟨(R u14 Z451 14),(R u94 Z1527 94),(R u84 Z2689 84),(R u14 Z451 14)⟩,⟨(R u71 Z736 71),(R (R Z1760 u97 97) u106 106),(R u57 Z2927 57),(R u71 Z736 71)⟩,⟨Z915,Z2170,Z3255,Z915⟩⟩,⟨⟨Z182,(R u120 Z1228 120),Z2486,Z4032⟩,⟨Z522,Z1557,Z2772,Z522⟩,⟨(R u14 Z773 14),Z1846,(R u121 Z2943 121),(R u14 Z773 14)⟩,⟨(R u84 Z999 84),(R (R Z2270 u106 106) u124 124),Z3319,(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1276 121),Z2588,(R (R Z4105 u42 42) u106 106)⟩,⟨Z577,Z1585,Z2804,Z577⟩,⟨(R u1 Z823 1),(R u37 Z1910 37),(R u57 Z3111 57),(R u1 Z823 1)⟩,⟨Z1058,(R u14 Z2339 14),Z3488,Z1058⟩⟩,⟨⟨Z386,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2644,Z4152⟩,⟨(R u14 Z653 14),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u120 Z2888 120),(R u14 Z653 14)⟩,⟨Z883,Z2029,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z883⟩,⟨(R u7 Z1137 7),Z2392,Z3666,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1149 7),Z2409,Z3757⟩,⟨(R u1 Z396 1),(R Z1389 u92 92),Z2650,(R u1 Z396 1)⟩,⟨Z705,(R u94 Z1634 94),(R u120 Z2902 120),Z705⟩,⟨(R u84 Z894 84),Z2055,Z3211,(R u84 Z894 84)⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1212 120),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4008 u42 42) u106 106)⟩,⟨Z480,(R u94 Z1535 94),(R u37 Z2716 37),Z480⟩,⟨(R u71 Z746 71),Z1799,(R u121 Z2932 121),(R u71 Z746 71)⟩,⟨(R (R Z940 u3 3) u20 20),Z2203,Z3261,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R Z189 u67 67),(R u57 Z1245 57),(R u121 Z2516 121),Z4049⟩,⟨Z535,Z1563,(R u120 Z2783 120),Z535⟩,⟨Z790,Z1870,(R u121 Z2981 121),Z790⟩,⟨(R u84 Z1009 84),(R u37 Z2281 37),Z3328,(R u84 Z1009 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1296,Z2594,Z4113⟩,⟨Z594,Z1591,(R (R Z2830 u39 39) u56 56),Z594⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R u57 Z3123 57),(R u65 Z849 65)⟩,⟨(R Z1075 u69 69),Z2358,Z3545,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1165 71),Z2418,Z3823⟩,⟨(R u65 Z422 65),Z1393,Z2676,(R u65 Z422 65)⟩,⟨(R u7 Z714 7),(R u94 Z1647 94),(R u120 Z2909 120),(R u7 Z714 7)⟩,⟨(R u84 Z902 84),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z902 84)⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1220 84),Z2472,Z4018⟩,⟨Z496,(R u94 Z1544 94),Z2748,Z496⟩,⟨Z758,Z1818,(R u121 Z2936 121),Z758⟩,⟨(R u84 Z948 84),Z2220,(R u120 Z3298 120),(R u84 Z948 84)⟩⟩,⟨⟨Z289,(R u57 Z1253 57),(R u121 Z2529 121),Z4063⟩,⟨(R Z545 u67 67),Z1574,(R u120 Z2791 120),(R Z545 u67 67)⟩,⟨Z802,(R u101 Z1892 101),(R u121 Z3038 121),Z802⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z2310 101),Z3384,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),(R (R Z4135 u42 42) u106 106)⟩,⟨(R Z598 u92 92),Z1597,(R u120 Z2837 120),(R Z598 u92 92)⟩,⟨Z859,(R u101 Z1938 101),(R u121 Z3142 121),Z859⟩,⟨Z1088,(R (R Z2381 u78 78) u106 106),Z3613,Z1088⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1172 71),(R Z2430 u103 103),Z3866⟩,⟨Z440,(R (R Z1470 u30 30) u157 157),(R u84 Z2683 84),Z440⟩,⟨(R u7 Z723 7),(R (R Z1734 u33 33) u42 42),(R u57 Z2924 57),(R u7 Z723 7)⟩,⟨(R u84 Z906 84),(R u121 Z2102 121),Z3239,(R u84 Z906 84)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u84 Z1225 84),Z2482,Z4026⟩,⟨Z512,Z1554,Z2762,Z512⟩,⟨(R u14 Z770 14),(R (R Z1843 u44 44) u164 164),(R u121 Z2940 121),(R u14 Z770 14)⟩,⟨Z961,Z2256,(R u120 Z3305 120),Z961⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1270 121),(R (R Z2563 u58 58) u178 178),Z4072⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1582,(R u120 Z2795 120),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z811,(R u37 Z1907 37),Z3105,Z811⟩,⟨Z1032,Z2329,Z3390,Z1032⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2641,Z4142⟩,⟨Z644,Z1605,Z2850,Z644⟩,⟨Z873,Z2011,Z3158,Z873⟩,⟨Z1129,Z2386,Z3661,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3951 u42 42) u106 106)⟩,⟨(R u14 Z452 14),(R u94 Z1528 94),(R u120 (R u84 Z2692 84) 120),(R u14 Z452 14)⟩,⟨(R u71 Z739 71),(R (R Z1763 u97 97) u106 106),(R u57 Z2928 57),(R u71 Z739 71)⟩,⟨Z917,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3257,Z917⟩⟩,⟨⟨(R u84 Z183 84),Z1235,Z2487,Z4033⟩,⟨Z523,Z1558,Z2773,Z523⟩,⟨(R u14 Z774 14),Z1865,(R u121 Z2944 121),(R u14 Z774 14)⟩,⟨(R u84 Z1000 84),(R (R Z2272 u106 106) u124 124),Z3321,(R u84 Z1000 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1277 121),Z2589,Z4106⟩,⟨Z581,Z1586,Z2806,Z581⟩,⟨(R u1 Z825 1),(R u37 Z1911 37),(R u57 Z3112 57),(R u1 Z825 1)⟩,⟨Z1060,Z2343,Z3500,Z1060⟩⟩,⟨⟨Z387,Z1378,Z2645,Z4153⟩,⟨(R u14 Z665 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2889 120),(R u14 Z665 14)⟩,⟨Z884,(R u120 Z2049 120),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z884⟩,⟨(R u7 Z1139 7),Z2394,Z3670,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1158 71),Z2411,Z3810⟩,⟨(R u1 Z402 1),(R Z1390 u92 92),(R u60 Z2655 60),(R u1 Z402 1)⟩,⟨(R u7 Z707 7),(R u94 Z1635 94),(R u120 Z2906 120),(R u7 Z707 7)⟩,⟨Z897,(R u120 Z2056 120),Z3225,Z897⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1213 84),Z2462,Z4009⟩,⟨(R (R Z488 u78 78) u106 106),(R u94 Z1537 94),(R Z2722 u181 181),(R (R Z488 u78 78) u106 106)⟩,⟨(R u71 Z748 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2933 121),(R u71 Z748 71)⟩,⟨(R u84 Z944 84),Z2217,Z3262,(R u84 Z944 84)⟩⟩,⟨⟨(R u14 Z264 14),(R u57 Z1248 57),(R u121 Z2519 121),Z4050⟩,⟨Z538,Z1566,Z2784,Z538⟩,⟨Z791,(R u37 Z1885 37),(R (R Z2998 u106 106) u124 124),Z791⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z2284 37),Z3351,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2613,(R (R Z4132 u42 42) u106 106)⟩,⟨(R Z595 u92 92),Z1592,(R u120 Z2833 120),(R Z595 u92 92)⟩,⟨(R u65 Z851 65),(R u101 Z1934 101),(R u121 Z3132 121),(R u65 Z851 65)⟩,⟨Z1076,Z2369,Z3547,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1167 71),Z2420,Z3824⟩,⟨(R u65 Z424 65),Z1447,(R u84 Z2677 84),(R u65 Z424 65)⟩,⟨(R u7 Z719 7),(R Z1657 u92 92),(R u120 Z2910 120),(R u7 Z719 7)⟩,⟨(R u84 Z903 84),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z903 84)⟩⟩,⟨⟨Z141,(R u120 (R u84 Z1221 84) 120),Z2474,Z4019⟩,⟨Z499,(R u94 (R Z1550 u78 78) 94),Z2753,Z499⟩,⟨(R u14 Z761 14),Z1819,(R u121 Z2937 121),(R u14 Z761 14)⟩,⟨(R u84 Z950 84),Z2221,(R u120 Z3299 120),(R u84 Z950 84)⟩⟩,⟨⟨Z292,(R u57 Z1254 57),Z2541,Z4064⟩,⟨Z546,Z1579,(R u120 Z2792 120),Z546⟩,⟨Z803,(R u101 Z1901 101),(R u121 Z3039 121),Z803⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z2311 101),Z3385,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1338 u92 92),Z2630,(R (R Z4138 u42 42) u106 106)⟩,⟨(R u14 Z605 14),Z1598,(R u120 Z2839 120),(R u14 Z605 14)⟩,⟨Z864,(R u101 Z1939 101),(R u121 Z3143 121),Z864⟩,⟨Z1089,Z2382,Z3632,Z1089⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1174 71),(R Z2432 u103 103),Z3868⟩,⟨Z443,(R u94 Z1475 94),(R u120 Z2685 120),Z443⟩,⟨(R u7 Z725 7),Z1750,(R u57 Z2925 57),(R u7 Z725 7)⟩,⟨Z908,(R u121 Z2106 121),Z3246,Z908⟩⟩,⟨⟨(R u84 Z179 84),(R u120 (R u84 Z1226 84) 120),Z2484,Z4028⟩,⟨(R Z519 u3 3),Z1555,Z2770,(R Z519 u3 3)⟩,⟨(R u14 Z771 14),(R (R Z1844 u44 44) u164 164),(R u121 Z2941 121),(R u14 Z771 14)⟩,⟨(R Z969 u67 67),Z2258,(R u120 Z3310 120),(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1271 121),(R (R Z2565 u58 58) u178 178),Z4077⟩,⟨Z573,Z1583,Z2796,Z573⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),(R u57 Z3106 57),(R u1 Z814 1)⟩,⟨Z1050,Z2332,Z3424,Z1050⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2642,Z4145⟩,⟨(R (R Z646 u69 69) u78 78),Z1606,(R Z2858 u103 103),(R (R Z646 u69 69) u78 78)⟩,⟨Z881,Z2022,(R (R (R Z3179 u58 58) u64 64) u190 190),Z881⟩,⟨(R u7 Z1132 7),Z2388,Z3663,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1184,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3958⟩,⟨Z454,(R u94 Z1530 94),(R u37 Z2703 37),Z454⟩,⟨(R u71 Z740 71),Z1765,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 Z740 71)⟩,⟨Z932,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3258,Z932⟩⟩,⟨⟨(R u84 Z184 84),(R u57 Z1239 57),(R u57 Z2490 57),Z4035⟩,⟨Z525,Z1559,(R Z2776 u56 56),Z525⟩,⟨Z775,Z1867,(R u121 Z2945 121),Z775⟩,⟨(R u84 Z1002 84),(R (R Z2273 u106 106) u124 124),Z3322,(R u84 Z1002 84)⟩⟩,⟨⟨Z334,(R u121 Z1279 121),Z2590,Z4108⟩,⟨Z583,Z1588,Z2817,Z583⟩,⟨(R Z833 u145 145),(R u37 Z1913 37),(R u57 Z3116 57),(R Z833 u145 145)⟩,⟨(R Z1072 u69 69),(R u14 Z2344 14),Z3501,(R Z1072 u69 69)⟩⟩,⟨⟨(R u1 Z389 1),Z1384,Z2646,Z4156⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2890 120),(R (R (R u14 Z673 14) u30 30) u142 142)⟩,⟨(R Z887 u20 20),(R u120 Z2051 120),(R u94 Z3193 94),(R Z887 u20 20)⟩,⟨(R u7 Z1145 7),Z2395,Z3703,(R u7 Z1145 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1161 71),Z2414,Z3820⟩,⟨(R u1 Z405 1),(R Z1391 u92 92),(R u60 Z2661 60),(R u1 Z405 1)⟩,⟨(R u7 Z710 7),(R u94 Z1636 94),(R u120 Z2907 120),(R u7 Z710 7)⟩,⟨Z899,(R u120 Z2057 120),Z3226,Z899⟩⟩,⟨⟨(R u65 Z69 65),(R u120 (R u84 Z1215 84) 120),Z2463,Z4016⟩,⟨(R (R Z491 u78 78) u106 106),(R u94 Z1539 94),(R u101 Z2729 101),(R (R Z491 u78 78) u106 106)⟩,⟨(R u71 Z749 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2934 121),(R u71 Z749 71)⟩,⟨(R u84 Z945 84),Z2218,Z3263,(R u84 Z945 84)⟩⟩,⟨⟨(R u14 Z267 14),(R u57 Z1250 57),(R u121 Z2523 121),(R (R Z4056 u42 42) u106 106)⟩,⟨(R Z540 u67 67),Z1568,Z2786,(R Z540 u67 67)⟩,⟨Z794,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3036 121),Z794⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z2304 101),Z3372,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),(R (R Z4133 u42 42) u106 106)⟩,⟨(R Z596 u92 92),Z1594,(R u120 Z2834 120),(R Z596 u92 92)⟩,⟨(R u65 Z853 65),(R u101 Z1936 101),(R u121 Z3137 121),(R u65 Z853 65)⟩,⟨Z1077,(R (R Z2377 u78 78) u106 106),Z3550,Z1077⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1169 71),Z2421,Z3825⟩,⟨(R u65 Z428 65),(R (R Z1468 u30 30) u157 157),(R u120 Z2679 120),(R u65 Z428 65)⟩,⟨(R u7 Z720 7),Z1724,(R u120 Z2911 120),(R u7 Z720 7)⟩,⟨(R u84 Z904 84),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z904 84)⟩⟩,⟨⟨Z156,(R u120 Z1223 120),Z2478,Z4022⟩,⟨Z503,(R u94 (R Z1551 u78 78) 94),Z2758,Z503⟩,⟨Z764,Z1822,(R u121 Z2938 121),Z764⟩,⟨(R u84 Z952 84),Z2222,Z3300,(R u84 Z952 84)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u121 Z1265 121),Z2548,(R (R Z4070 u42 42) u106 106)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1580,(R u120 Z2793 120),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z804,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3040 121),Z804⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z2317 101),Z3386,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z366 71),Z1341,Z2637,(R (R Z4139 u42 42) u106 106)⟩,⟨(R u14 Z609 14),Z1600,(R u120 Z2841 120),(R u14 Z609 14)⟩,⟨Z869,(R u101 Z1940 101),(R u121 Z3144 121),Z869⟩,⟨(R u94 Z1119 94),Z2383,Z3635,(R u94 Z1119 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1175 71),(R Z2434 u103 103),Z3942⟩,⟨(R u14 Z446 14),Z1499,(R u120 (R u84 Z2686 84) 120),(R u14 Z446 14)⟩,⟨(R u71 Z733 71),Z1754,(R u57 Z2926 57),(R u71 Z733 71)⟩,⟨Z910,(R u121 Z2109 121),Z3252,Z910⟩⟩,⟨⟨(R u84 Z181 84),(R u120 (R u84 Z1227 84) 120),Z2485,Z4029⟩,⟨Z520,Z1556,Z2771,Z520⟩,⟨(R u14 Z772 14),Z1845,(R u121 Z2942 121),(R u14 Z772 14)⟩,⟨(R u84 Z997 84),Z2267,Z3317,(R u84 Z997 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1274 121),Z2577,Z4078⟩,⟨Z574,Z1584,Z2798,Z574⟩,⟨(R u1 Z817 1),(R u37 Z1909 37),(R u57 Z3110 57),(R u1 Z817 1)⟩,⟨Z1054,(R u14 Z2333 14),Z3446,Z1054⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2643,Z4146⟩,⟨(R (R Z647 u69 69) u78 78),Z1614,(R u120 Z2886 120),(R (R Z647 u69 69) u78 78)⟩,⟨Z882,Z2026,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z882⟩,⟨(R u7 Z1135 7),Z2389,Z3665,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1196,(R (R Z2459 u64 64) u176 176),Z4002⟩,⟨(R u14 Z457 14),(R u94 Z1531 94),(R u37 Z2712 37),(R u14 Z457 14)⟩,⟨(R u71 Z742 71),Z1773,(R u121 Z2930 121),(R u71 Z742 71)⟩,⟨Z935,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3259,Z935⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z1242 57),(R u57 Z2493 57),(R (R Z4041 u42 42) u106 106)⟩,⟨Z526,Z1560,(R u120 Z2780 120),Z526⟩,⟨Z777,Z1868,(R u121 Z2977 121),Z777⟩,⟨(R u84 Z1006 84),(R (R Z2275 u106 106) u124 124),Z3324,(R u84 Z1006 84)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1280 121),Z2591,Z4109⟩,⟨Z585,Z1589,Z2824,Z585⟩,⟨(R u65 Z840 65),(R Z1931 u166 166),(R u57 Z3117 57),(R u65 Z840 65)⟩,⟨(R Z1073 u69 69),(R u14 Z2345 14),Z3505,(R Z1073 u69 69)⟩⟩,⟨⟨(R u1 Z392 1),Z1385,Z2647,Z4157⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2894 120),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,⟨(R u84 Z891 84),(R u120 Z2053 120),(R u94 Z3204 94),(R u84 Z891 84)⟩,⟨(R u7 Z1146 7),Z2401,Z3706,(R u7 Z1146 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
