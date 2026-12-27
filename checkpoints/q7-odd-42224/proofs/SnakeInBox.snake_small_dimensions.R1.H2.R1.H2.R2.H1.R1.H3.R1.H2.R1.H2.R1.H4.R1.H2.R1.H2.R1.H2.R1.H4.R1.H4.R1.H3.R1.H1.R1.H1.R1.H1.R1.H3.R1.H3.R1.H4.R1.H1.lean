import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033491552) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 53331750395921) (lf 61030076833839)) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 53332287234073) (lf 140754468946140)) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (lf 8389140525) (lf 123710025162911) (lf 3309863)) (node (lf 53330676293657) (lf 56630687899719) (lf 9076843046387410583718) (lf 3514795))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (lf 129205167038635) (lf 5839151123) (lf 1153052362329948336)) (node (node (lf 11879456905) (lf 1695796) (lf 11879456905) (lf 11879456905)) (lf 3557187603) (lf 136904298930329) (lf 17249018081)) (node (node (lf 14563942553) (lf 15301640271) (lf 14563942553) (lf 14563942553)) (lf 516143) (lf 123709622460577) (lf 3473719)) (node (lf 1335331) (lf 99135754527527676485877768) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 119311307530437) (lf 2056371)) (node (node (lf 29138736029715) (lf 123157785346106) (lf 29138736029715) (lf 29138736029715)) (lf 16711688361) (lf 53332555767885) (lf 3449251)) (node (node (lf 121506572230797) (lf 16644751446) (lf 121506572230797) (lf 121506572230797)) (lf 680003) (lf 15504007331) (lf 3342663)) (node (lf 55528357437477) (lf 1925325) (lf 15906726115) (lf 3539325))) (node (node (node (lf 6198790635083801870468) (lf 13087604776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226795) (lf 9076798002144061571270) (lf 1024123)) (node (node (lf 117108257235077) (lf 138551351017536) (lf 117108257235077) (lf 117108257235077)) (lf 1126002723126591642) (lf 123709890928797) (lf 3277079)) (node (lf 12819112095) (lf 117111747322053) (lf 1062977070778040484) (lf 3424597)) (node (lf 1026913085091496068) (lf 15906480325) (lf 139104127639781) (lf 1105972)))) (node (node (node (node (lf 1597573) (lf 2031623) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 15101206733) (lf 16040943847)) (node (node (lf 1695919) (lf 117659287601196) (lf 1695919) (lf 1695919)) (lf 11879686313) (lf 136904298930391) (lf 8255299647)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 8389042205) (lf 1843297) (lf 3506473)) (node (lf 106113677910173) (lf 127008023060679) (lf 57731273498697) (lf 3424613))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (lf 1053944578930204834) (lf 14698602707) (lf 1007699)) (node (node (lf 14027202705) (lf 15301640244) (lf 14027202705) (lf 14027202705)) (lf 12550824099) (lf 9150593986187843141784) (lf 1157563659344150720)) (node (node (lf 10404369013426366930962) (lf 2031823) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105565935485086) (lf 9445746397715736690848) (lf 3309885)) (node (lf 11476967587) (lf 119311039013061) (lf 15638241449) (lf 3391859))) (node (node (node (lf 22541666230281) (lf 116558702215196) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 990910679573217428) (lf 1126035161941164210)) (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (lf 16644571304) (lf 68725987057693) (lf 3178761)) (node (node (lf 990879889489084556) (lf 16644833376) (lf 990879889489084556) (lf 990879889489084556)) (lf 1728707) (lf 57731139264581) (lf 3457353)) (node (lf 55528894341157) (lf 1925315) (lf 16846250155) (lf 3441023))) (node (node (node (lf 95118293049477) (lf 116559507521576) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 9076798002144061472918) (lf 1007675)) (node (node (lf 954846693886673028) (lf 14227767363) (lf 954846693886673028) (lf 954846693886673028)) (lf 4362559517) (lf 139103053717709) (lf 3424537)) (node (lf 14966579355) (lf 117111478853765) (lf 1892455) (lf 3359063)) (node (lf 2751782947) (lf 15906480269) (lf 15906676941) (lf 12886007872)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 11342766245) (lf 14027399313) (lf 17248936173)) (node (node (lf 3288473609) (lf 16644407340) (lf 3288473609) (lf 3288473609)) (lf 12953460905) (lf 123709622493385) (lf 210014908956734)) (node (node (lf 10330573015638421438472) (lf 16644636744) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1564735) (lf 53332555735073) (lf 3391797)) (node (lf 106113677893785) (lf 1646665) (lf 15638257893) (lf 3359079))) (node (node (node (lf 73735) (lf 16644243480) (lf 73735) (lf 73735)) (lf 7315267629) (lf 51132995625029) (lf 679987)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 16846135515) (lf 3227907)) (node (node (lf 102815008776339) (lf 123159530176596) (lf 102815008776339) (lf 102815008776339)) (lf 4362477601) (lf 7181475939) (lf 3440961)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 16712016073) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 126454307012636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 1761367) (lf 17249018103)) (node (node (lf 46732801187861) (lf 12885549120) (lf 46732801187861) (lf 46732801187861)) (lf 138001528610987) (lf 123709890978005) (lf 3244303)) (node (node (lf 4228128799) (lf 138553766936676) (lf 4228128799) (lf 4228128799)) (lf 55530505183301) (lf 59930162274341) (lf 3195211)) (node (lf 95119098552483) (lf 5436448837) (lf 59930565189677) (lf 10201653272))) (node (node (node (lf 918828891648401540) (lf 126455112319016) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 48934106603593) (lf 16846250171)) (node (node (lf 2080579607) (lf 15033172035) (lf 2080579607) (lf 2080579607)) (lf 8389091381) (lf 9298167940976811344076) (lf 3244315)) (node (lf 1318945) (lf 125907840311429) (lf 13208364209916567371846) (lf 3490135)) (node (lf 6912532515) (lf 778319) (lf 15906480301) (lf 647175)))) (node (node (node (node (lf 2483101701) (lf 102264782405656) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 5839167571) (lf 17248690353)) (node (node (lf 5436219409) (lf 548916) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 119311307448473) (lf 141304224751841)) (node (node (lf 10805780629) (lf 14362001487) (lf 10805780629) (lf 10805780629)) (lf 4228341807) (lf 12986944727638820388896) (lf 3522869)) (node (lf 123708011454621) (lf 44535120437257) (lf 16712016103) (lf 3506535))) (node (node (node (lf 1122439) (lf 10469408796) (lf 1122439) (lf 1122439)) (lf 130303739125901) (lf 12544200349672429731908) (lf 2023635)) (node (node (lf 10403111059) (lf 12482895930) (lf 10403111059) (lf 10403111059)) (lf 170428463464470) (lf 9224371956933029675162) (lf 3293443)) (node (node (lf 88521223397525) (lf 138552693194836) (lf 88521223397525) (lf 88521223397525)) (lf 12953460897) (lf 15504023779) (lf 3342661)) (node (lf 55528088969251) (lf 647245) (lf 1925227) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 11274715176) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 12617969311018801217558) (lf 17249018073)) (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (lf 855786745484361882) (lf 121510733455517) (lf 3358995)) (node (lf 6375596055) (lf 55531042086981) (lf 13134568224772871192612) (lf 3178833)) (node (lf 125905424130181) (lf 14027432133) (lf 68726792233005) (lf 11275395112))) (node (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 48934106505241) (lf 8389501021)) (node (node (lf 84023517438318590189256710) (lf 15436636262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362510381) (lf 6510338135) (lf 3178785)) (node (lf 35736342732825) (lf 8412634141899923931268) (lf 13208364209366475784230) (lf 3375457)) (node (lf 127005338427555) (lf 1827023) (lf 139104127393965) (lf 14228185172))))) (node (node (node (node (node (lf 1106053) (lf 15301640199) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 53331750363153) (lf 7449960495)) (node (node (lf 1433735) (lf 11543371820) (lf 1433735) (lf 1433735)) (lf 12953460911) (lf 123709622509781) (lf 139105000063196)) (node (node (lf 711652314142883974) (lf 13422420040) (lf 711652314142883974) (lf 711652314142883974)) (lf 8389140509) (lf 1008928926708908190) (lf 3375401)) (node (lf 53330676293649) (lf 98530627489893313900199942) (lf 9076870068535266164902) (lf 3539297))) (node (node (node (lf 11074117765) (lf 10201194520) (lf 11074117765) (lf 11074117765)) (lf 129205167055019) (lf 14430150867) (lf 1153052362061512880)) (node (node (lf 14026940553) (lf 14227767348) (lf 14026940553) (lf 14026940553)) (lf 483379) (lf 136903761928345) (lf 17249018049)) (node (node (lf 7969714099905612644488) (lf 15302516836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 516127) (lf 9445746397716005191888) (lf 3506487)) (node (lf 2617548835) (lf 99135754527527676485861384) (lf 128108608430249) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 109961632350236) (lf 22541666164741) (lf 22541666164741)) (lf 1062944631225090188) (lf 121510599237829) (lf 1859795)) (node (node (lf 46730922074131) (lf 125356808634426) (lf 46730922074131) (lf 46730922074131)) (lf 16711688345) (lf 68725987057749) (lf 3482023)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 811075) (lf 15772442787) (lf 3375433)) (node (lf 29139809902597) (lf 1794255) (lf 15906726059) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 109962437656616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 8191327264458147414166) (lf 8389615723)) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (lf 9224227823600260169882) (lf 139103322218701) (lf 3326231)) (node (lf 14966595743) (lf 125907840344261) (lf 1044961022799544484) (lf 3473749)) (node (lf 1026915284114751620) (lf 13758931085) (lf 130307900350637) (lf 12482723847)))) (node (node (node (node (lf 1204359) (lf 2031751) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 14027432081) (lf 16040943791)) (node (node (lf 927837191354318982) (lf 123156845821996) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766673) (lf 136903762043081) (lf 7449862207)) (node (node (lf 10330573015638421454868) (lf 123158724870216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8388976669) (lf 53332690051153) (lf 3522857)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 57731273498665) (lf 3457381))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 14430134419) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 15435874356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 1794139) (lf 3162371)) (node (node (lf 102815008792731) (lf 16912449615) (lf 102815008792731) (lf 102815008792731)) (lf 105015844126878) (lf 9445746396616225063072) (lf 3350935)) (node (lf 15235063971) (lf 114912455598217) (lf 136904835899593) (lf 3506547))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 972894631594852500) (lf 16712130791)) (node (node (lf 29138736029701) (lf 12885450816) (lf 29138736029701) (lf 29138736029701)) (lf 16644374680) (lf 68725718556749) (lf 3326217)) (node (node (lf 990878240020267148) (lf 138553498501216) (lf 990878240020267148) (lf 990878240020267148)) (lf 1859779) (lf 59930162520133) (lf 3490121)) (node (lf 55528894275589) (lf 1925339) (lf 9224444023324234498218) (lf 3473791))) (node (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 16980599019)) (node (node (lf 954848893111279748) (lf 14228676692) (lf 954848893111279748) (lf 954848893111279748)) (lf 8389140539) (lf 121510330736797) (lf 3473689)) (node (lf 12819095703) (lf 125907571875973) (lf 61029942616135) (lf 3408215)) (node (lf 3154452519) (lf 8707854109071898083468) (lf 15906676909) (lf 1105987)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 11342766217) (lf 15101206673) (lf 17248936169)) (node (node (lf 5435957257) (lf 138550008840236) (lf 5435957257) (lf 5435957257)) (lf 11879653521) (lf 136904298930389) (lf 210014103650366)) (node (node (lf 10268893333) (lf 138551887888456) (lf 10268893333) (lf 10268893333)) (lf 4362592315) (lf 12986944728738600517712) (lf 3424565)) (node (lf 123705863938201) (lf 44535120453701) (lf 136904835916005) (lf 3408231))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 7315234853) (lf 46734814781461) (lf 1666398938913718322)) (node (node (lf 10403094675) (lf 12482797626) (lf 10403094675) (lf 10403094675)) (lf 4228276247) (lf 14832853147) (lf 3252619)) (node (node (lf 981871590655615122) (lf 125358553464916) (lf 981871590655615122) (lf 981871590655615122)) (lf 1441187619047604256) (lf 6778806307) (lf 3522881)) (node (lf 1351717) (lf 8560262138234951729288) (lf 16712016041) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 16644276252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 47834326425623) (lf 16712130793)) (node (node (lf 46732801122309) (lf 13893107776) (lf 46732801122309) (lf 46732801122309)) (lf 138001528610971) (lf 139103322218715) (lf 3260687)) (node (node (lf 2080595991) (lf 16644882534) (lf 2080595991) (lf 2080595991)) (lf 55531042054213) (lf 13134568226422340206660) (lf 3244363)) (node (lf 125905692565667) (lf 6241787981) (lf 68726792478765) (lf 10469212167))) (node (node (node (lf 253969) (lf 16644374568) (lf 253969) (lf 253969)) (lf 35737416605737) (lf 48934106603545) (lf 16846119099)) (node (node (lf 5838675991) (lf 15033983072) (lf 5838675991) (lf 5838675991)) (lf 3959791645) (lf 9298154428528259072156) (lf 3277083)) (node (lf 53328528793625) (lf 125908377182341) (lf 13208364209916567371814) (lf 3539287)) (node (lf 6912598055) (lf 909391) (lf 139104127590605) (lf 1105999)))) (node (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 58826892337187) (lf 6107603027) (lf 1153052362330144976)) (node (node (lf 10805715085) (lf 1597492) (lf 10805715085) (lf 10805715085)) (lf 434227) (lf 136903762026649) (lf 141304224751809)) (node (node (lf 10268876937) (lf 14362992726) (lf 10268876937) (lf 10268876937)) (lf 4228341791) (lf 123710025212113) (lf 3359031)) (node (lf 123708011454617) (lf 99135754527527676485877828) (lf 15638257865) (lf 3539303))) (node (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (lf 130303739076749) (lf 12544200349672429731860) (lf 2023603)) (node (node (lf 12013723795) (lf 13893058618) (lf 12013723795) (lf 12013723795)) (lf 170427658059798) (lf 1810525) (lf 3326211)) (node (node (lf 88521223397517) (lf 123159664394326) (lf 88521223397517) (lf 88521223397517)) (lf 1153027620231053472) (lf 15772459235) (lf 3211591)) (node (lf 55528894275619) (lf 12175328519692063703106) (lf 7449976939) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 102265856147496) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 12617996333166656798742) (lf 16712016089)) (node (node (lf 117108525670547) (lf 125357211287616) (lf 117108525670547) (lf 117108525670547)) (lf 1126004372998078634) (lf 139103053766813) (lf 3277077)) (node (lf 86441664369572614550798358) (lf 55531042021381) (lf 13134568226422339960868) (lf 3342673)) (node (lf 125905692565637) (lf 14832771277) (lf 15906726117) (lf 11543085063))) (node (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (lf 11215908654132681342992) (lf 53332287332425) (lf 1711436586065690716)) (node (node (lf 87421443301523) (lf 2031683) (lf 87421443301523) (lf 87421443301523)) (lf 4362510365) (lf 6510338079) (lf 3178789)) (node (lf 53328528777241) (lf 8412670170696942895236) (lf 9076870068535266394310) (lf 3408225)) (node (lf 783718705347707014) (lf 1958095) (lf 9298226494919463764140) (lf 14362001415))))) (node (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 12396576851988690042896) (lf 7449927727)) (node (node (lf 1433759) (lf 13892943916) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 119311441764553) (lf 140754468831452)) (node (node (lf 963857191810515078) (lf 13893173320) (lf 963857191810515078) (lf 963857191810515078)) (lf 3557138461) (lf 1008928926440472734) (lf 3408169)) (node (lf 87045020344130017658339344) (lf 98531217785703672605851654) (lf 9076870067985174806694) (lf 3375461))) (node (node (node (lf 13221601413) (lf 13892780056) (lf 13221601413) (lf 13221601413)) (lf 129205167022243) (lf 14698586323) (lf 1153051262549885104)) (node (node (lf 11879587985) (lf 14362001460) (lf 11879587985) (lf 11879587985)) (lf 417827) (lf 9150593986187843240136) (lf 141303956119745)) (node (node (lf 1269787) (lf 15436734566) (lf 1269787) (lf 1269787)) (lf 106115691405487) (lf 9445746397716005191840) (lf 3522871)) (node (lf 6644097059) (lf 128107668906183) (lf 16712016101) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 10469629980) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693858444) (lf 121510330671253) (lf 1859763)) (node (node (lf 46732801122323) (lf 126456320278586) (lf 46732801122323) (lf 46732801122323)) (lf 16711491737) (lf 53332555767837) (lf 3514795)) (node (node (lf 720662262378037388) (lf 125359358771296) (lf 720662262378037388) (lf 720662262378037388)) (lf 1614019) (lf 8634112179769926238370) (lf 3408201)) (node (lf 55528894308389) (lf 1925327) (lf 16040943787) (lf 3383707))) (node (node (node (lf 95117487743109) (lf 11274936360) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 9076798002144061571222) (lf 1007723)) (node (node (lf 702645114753925252) (lf 13423370312) (lf 702645114753925252) (lf 702645114753925252)) (lf 4362559541) (lf 123709890863261) (lf 3375385)) (node (lf 10671579287) (lf 112713432342661) (lf 1062975421309026468) (lf 3490133)) (node (lf 1026915284316102788) (lf 15906611405) (lf 139104127639725) (lf 12483354682)))) (node (node (node (node (lf 1335431) (lf 16912449543) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 15101206729) (lf 16040911023)) (node (node (lf 1187857) (lf 125355869110316) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 119311441666201) (lf 210014909087838)) (node (node (lf 10330573011789929414664) (lf 125357748158536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11658630516849915559964) (lf 53332690051105) (lf 3309873)) (node (lf 123708011454623) (lf 8486430125394151096454) (lf 57731273269289) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 125354526933016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 14698569875) (lf 811091)) (node (node (lf 1204243) (lf 2031668) (lf 1204243) (lf 1204243)) (lf 102266595197074) (lf 6376104027) (lf 3187075)) (node (node (lf 102814874558611) (lf 16913129596) (lf 102814874558611) (lf 102814874558611)) (lf 1581121) (lf 1859683) (lf 3375425)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 136904835899561) (lf 3539315))) (node (node (node (lf 40134926016521) (lf 123155772080156) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 990909030104334484) (lf 16712130775)) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (lf 1531963) (lf 68725718556701) (lf 3162383)) (node (node (lf 990879889489035404) (lf 126459138850916) (lf 990879889489035404) (lf 990879889489035404)) (lf 1613893) (lf 59930162520101) (lf 3539273)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 1941613) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 1777753) (lf 16980599003)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 3959857197) (lf 139103053717661) (lf 3490073)) (node (lf 14966579351) (lf 125908377247941) (lf 61029808365639) (lf 3424599)) (node (lf 6912548903) (lf 663631) (lf 16980484301) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 94568200896536) (lf 873787397950718084) (lf 873787397950718084)) (lf 11342749833) (lf 8265082710607389065360) (lf 17248936113)) (node (node (lf 3288604689) (lf 12482723892) (lf 3288604689) (lf 3288604689)) (lf 12953460881) (lf 123709622493337) (lf 1720442135247568958)) (node (node (lf 10805780631) (lf 14227767375) (lf 10805780631) (lf 10805780631)) (lf 532543) (lf 12986944728738600517664) (lf 3473717)) (node (lf 106113677893777) (lf 40136939708425) (lf 128108608659657) (lf 3424615))) (node (node (node (lf 319495) (lf 92369446043676) (lf 319495) (lf 319495)) (lf 97318390292645) (lf 48933972254741) (lf 2056439)) (node (node (lf 12013707411) (lf 13087752250) (lf 12013707411) (lf 12013707411)) (lf 4228177943) (lf 16846151899) (lf 3260675)) (node (node (lf 981886983952621714) (lf 126458065109076) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953575601) (lf 7181492323) (lf 3547567)) (node (lf 24741763391523) (lf 8560262142083443769480) (lf 15638012073) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 138548935098396) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 12617996333166656897094) (lf 16712130777)) (node (node (lf 83417800140907063963435012) (lf 116561118134336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 102816351084699) (lf 123709890977949) (lf 3293455)) (node (node (lf 6375596059) (lf 138553901154406) (lf 6375596059) (lf 6375596059)) (lf 46734143692805) (lf 13134568226422340206628) (lf 3260747)) (node (lf 95119098552453) (lf 6241755205) (lf 68726792429645) (lf 10470088732))) (node (node (node (lf 385041) (lf 138549740404776) (lf 385041) (lf 385041)) (lf 26941055115281) (lf 53332287348809) (lf 1135045110511911098)) (node (node (lf 5838659603) (lf 15301640259) (lf 5838659603) (lf 5838659603)) (lf 8389091373) (lf 1826911) (lf 3440927)) (node (lf 53330676293663) (lf 8412670172896167502018) (lf 13208337187768711561254) (lf 3277149)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 139104127590573) (lf 1695879)))) (node (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 5704933395) (lf 1153052362330144944)) (node (node (lf 14026940557) (lf 13422362676) (lf 14026940557) (lf 14026940557)) (lf 3959857203) (lf 136904298930377) (lf 17249050849)) (node (node (lf 14563877013) (lf 15033172047) (lf 14563877013) (lf 14563877013)) (lf 516155) (lf 123710025179345) (lf 3408183)) (node (lf 123708011454609) (lf 99135164195684672269221896) (lf 15638257833) (lf 3359083))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (lf 792728653582860428) (lf 12544182333624451366932) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 116560715481146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170428463366166) (lf 53332555817045) (lf 3350935)) (node (node (lf 121506840682651) (lf 125358687682646) (lf 121506840682651) (lf 121506840682651)) (lf 565315) (lf 15369789603) (lf 3227975)) (node (lf 29140078370853) (lf 1695949) (lf 109412288176133265261609002) (lf 3441021))) (node (node (node (lf 110512261177481) (lf 105564391079976) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 119311441748167) (lf 1153058410315186392)) (node (node (lf 86321931657349) (lf 126456722931776) (lf 86321931657349) (lf 86321931657349)) (lf 1126004372998078618) (lf 123709890928845) (lf 3211543)) (node (lf 10805829787) (lf 97926681079912863791333380) (lf 130307497681093) (lf 3375445)) (node (lf 774711505958748292) (lf 15906513101) (lf 16980484331) (lf 11543830572))) (node (node (node (lf 1302673) (lf 11543273516) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 53332287332377) (lf 1153060609606910172)) (node (node (lf 118207768879251) (lf 2031811) (lf 118207768879251) (lf 118207768879251)) (lf 8389140533) (lf 6376087639) (lf 3309861)) (node (lf 53330676293661) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 3440993)) (node (lf 1035920284480454790) (lf 1712209) (lf 1957999) (lf 14362402902))))) (node (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 14027432137) (lf 13503516619794991923246)) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (lf 97318390276241) (lf 136903762043093) (lf 8255299679)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 8389042221) (lf 1004422578034032798) (lf 3457321)) (node (lf 87046201075363972919820304) (lf 98531217821735768159698950) (lf 1908841) (lf 3391845))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (lf 1053937981860438178) (lf 14295916691) (lf 1007715)) (node (node (lf 14027071633) (lf 15033172020) (lf 14027071633) (lf 14027071633)) (lf 417811) (lf 8265118743802991411352) (lf 17248821441)) (node (node (lf 10404369013426501156891) (lf 2031695) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115691405471) (lf 9445746397716005126304) (lf 3244349)) (node (lf 11208532131) (lf 119310502125705) (lf 15638241481) (lf 3359091))) (node (node (node (lf 40134925950981) (lf 13892812828) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 990910679573217476) (lf 1728691)) (node (node (lf 29139004497941) (lf 16644522042) (lf 29139004497941) (lf 29139004497941)) (lf 12886278296) (lf 68725987057741) (lf 3547567)) (node (node (lf 990879889489084564) (lf 126458870415456) (lf 990879889489084564) (lf 990879889489084564)) (lf 1630403) (lf 1876069) (lf 3424585)) (node (lf 55528088969221) (lf 1794243) (lf 15772442795) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 13892911144) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 9076770979996205891734) (lf 1007707)) (node (node (lf 954848893111279762) (lf 647235) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362559533) (lf 139103322218653) (lf 3408153)) (node (lf 12819095707) (lf 125908377215173) (lf 1062977070777794724) (lf 3539285)) (node (lf 1368103) (lf 14832738445) (lf 16980484325) (lf 12885426183)))) (node (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 123709085524113) (lf 1076488969238724782)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 11879686289) (lf 136903762043033) (lf 210014909087806)) (node (node (lf 10330573015638421454856) (lf 126457259802696) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11658900736126495326236) (lf 53332689952801) (lf 3375413)) (node (lf 88521223381137) (lf 8486466157489704943750) (lf 57731139051561) (lf 3539301))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 1744981) (lf 811059)) (node (node (lf 82814444134824463330082835) (lf 16912449588) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187621) (lf 14967087323) (lf 3195139)) (node (node (lf 120409073885339) (lf 117661971955796) (lf 120409073885339) (lf 120409073885339)) (lf 4362592305) (lf 6913040483) (lf 3408193)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 128108474212521) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 125354795368476) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 990910679573102740) (lf 16577781975)) (node (node (lf 46732801155093) (lf 109964048269376) (lf 46732801155093) (lf 46732801155093)) (lf 105015911211163) (lf 105181121531399715726917660) (lf 3211535)) (node (node (lf 2214846487) (lf 16644866148) (lf 2214846487) (lf 2214846487)) (lf 46734412161093) (lf 55531981545509) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 68726792478821) (lf 3539327))) (node (node (node (lf 918820095555379332) (lf 125355600674856) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941189365801) (lf 53332287348821) (lf 16980598971)) (node (node (lf 1677910035) (lf 14362894422) (lf 1677910035) (lf 1677910035)) (lf 3959857181) (lf 139103053652125) (lf 3522841)) (node (lf 14966841503) (lf 117111747289221) (lf 61029808136231) (lf 3473751)) (node (lf 3154436131) (lf 647239) (lf 16980484269) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 10200973336) (lf 1089541) (lf 1089541)) (lf 11879653513) (lf 1728595) (lf 17248919785)) (node (node (lf 5436088337) (lf 12885426228) (lf 5436088337) (lf 5436088337)) (lf 7084346957107568115856) (lf 136903762026697) (lf 17249050873)) (node (node (lf 10268893321) (lf 14228774996) (lf 10268893321) (lf 10268893321)) (lf 4362592303) (lf 12986944728738332016672) (lf 3506485)) (node (lf 123705863938193) (lf 44535120453641) (lf 128108608659625) (lf 3457383))) (node (node (node (lf 581639) (lf 94568469331996) (lf 581639) (lf 581639)) (lf 130303739125925) (lf 51132995510293) (lf 2023651)) (node (node (lf 14161191059) (lf 109963645616186) (lf 14161191059) (lf 14161191059)) (lf 170428463464486) (lf 14967070875) (lf 3285391)) (node (node (lf 1286173) (lf 16644735060) (lf 1286173) (lf 1286173)) (lf 12953575585) (lf 6913024035) (lf 3178821)) (node (lf 29139809902627) (lf 8560262142083443753096) (lf 136904835670185) (lf 3375485))) (node (node (node (lf 110511187370117) (lf 94569274638376) (lf 110511187370117) (lf 110511187370117)) (lf 11879702699) (lf 12617996333166656897046) (lf 17249018089)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 138001260044443) (lf 139103053766869) (lf 3326223)) (node (node (lf 4228112407) (lf 16913465468) (lf 4228112407) (lf 4228112407)) (lf 55530236715013) (lf 13134550210374361710628) (lf 3342667)) (node (lf 125905692598437) (lf 7315628109) (lf 68726792429613) (lf 11274616839))) (node (node (node (lf 385055) (lf 11543150636) (lf 385055) (lf 385055)) (lf 35737416572945) (lf 53332287348761) (lf 2072701)) (node (node (lf 5838725143) (lf 15302418532) (lf 5838725143) (lf 5838725143)) (lf 8389091357) (lf 6510338139) (lf 3522847)) (node (lf 18143888220177) (lf 7822338331541218279556) (lf 13208364209916567142438) (lf 3318163)) (node (lf 127004935774371) (lf 1695943) (lf 130307497500845) (lf 14227767303)))) (node (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 6107619411) (lf 1071986469257216176)) (node (node (lf 10805715081) (lf 647220) (lf 10805715081) (lf 10805715081)) (lf 3557187619) (lf 123709622395033) (lf 17249050817)) (node (node (lf 10805780617) (lf 15034081376) (lf 10805780617) (lf 10805780617)) (lf 4228341791) (lf 141302345474257) (lf 3424567)) (node (lf 8265006124671624741008) (lf 99135754527523827993837576) (lf 136904835915977) (lf 3211631))) (node (node (node (lf 1630343) (lf 10469531676) (lf 1630343) (lf 1630343)) (lf 1062946280693907620) (lf 12544200349672429617172) (lf 2056403)) (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 12953395353) (lf 68725718605909) (lf 3416479)) (node (node (lf 86322065875085) (lf 126458199326806) (lf 86322065875085) (lf 86322065875085)) (lf 581699) (lf 15772475619) (lf 3260743)) (node (lf 24741763391493) (lf 1794253) (lf 16040960235) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 11274838056) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 122610110881991) (lf 2056315)) (node (node (lf 117108525703317) (lf 16644571200) (lf 117108525703317) (lf 117108525703317)) (lf 1126004372998013082) (lf 139103322218709) (lf 3227927)) (node (lf 10805829783) (lf 97926681115943859833552900) (lf 1062977070778040516) (lf 3391829)) (node (lf 1026915284316102818) (lf 14832738501) (lf 15906726061) (lf 425991))) (node (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 48933972287513) (lf 140754468946156)) (node (node (lf 118208171548823) (lf 16912449603) (lf 118208171548823) (lf 118208171548823)) (lf 4362444829) (lf 123710025195735) (lf 3211559)) (node (lf 53328528744465) (lf 1630279) (lf 8781695141208057757862) (lf 3490145)) (node (lf 1035923583015338118) (lf 53331750395977) (lf 7449960551) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7e37082df00f12b7607988be8d5f1abc00049e186a60e7a4bdc1ed0415029605289e08f4f18bc158479f8f8a1e9a140c28f0502022a3a8c67105b5016e02d897a87770eec30387510f6a1e7a56dc4650c8615f256cc2cf04792b5e1f283e704812a8645d8aa095ab204c0e2882c95a70f6c1f2862095a317ac2b34acf86120bc441d46f9886610e2234c46900f10e4e289839308a9061603c818508d31b343d986f8865701fc03e832a88c7118c31c84688da7193c1c484688c83010409142df8f421b4a16cc2df0c820b62566c29b148927fe2598acb028a01a44ff4acb896212cc16e4ac9918213e445f497b882225ea55cc31113052ab65568ab886fb0d141be4ac786220cea3c8c7c50f211c1e158870704112b1651f870705612b0e1a68566886718b42198556958303f42324abf883210ea55ec5fd0c452aee1bf8ab09573188c31283e50b7e0f3255bc311156b17f43474ab387be0f6c1d64ab1869a0eb2557c1c9037a21ba556c345068e0eb2555c3fb07ea188a554c41908b12a9e1e584f0954b169c2af4aa381da1192550c7e501152a7e07684f508c92a7629c853b0c1d17162e28226953707642b04a9983a2087c11e4a97843e06c254ac12d028d260e33086908d571ecc35580008edb092415b475f8f760d343af84388d831454360876c8853119c23484290a051d5e3ab83ba8e2311f406784c30222260c3884a938a5e162c51f8a730aa92a4614d82ba951f13b42244a8d88060e821d3c465074e11aa545c5350a6e25a2544c4c308752a1e314843a950b03c407786b2950707145014a7186a629c2388c7110ebe277e158863108751c1e4ef8706950303cc15c4a7f870215d252ac28b04fe022a377c48114a91ba63d886e88d8f1b1c37746cf8d9e01e208ec63f088e04742264a7d8b3e1972361c6c30e0d29ee1ee83db0d0929e62c8856094ef032452a47538ea60eea53ac9830ebd29ce3c3870494e314bc2a94a6f8a1a042a536c041041d29ae23e8181021529a60688a67898a2982532c5570c5a10f2530c47b14c1298e1a989d694c30d4c21f4a5582f6295252fc1d70ac129761a6843e94b7127452cc5ab0cb9295e23f8a55809e0442529c69b0d0929462cb8560949f033c21e47558522189235bc3bb0d6e1d52526c06d04891bb63c086ec92d718f429d896b0cf925c64b886e8949708841214a498a72193c1c485950b01291e325859f146529160f682b6948700cc01a82ba947f162c0f68208941b07b42c6820a9417282c33f83df14191da626b8a3e83cb1f143b441df83be001c0f24a41814a022a51fc425089928f62ee861a9477182429f857a9473176c29d855e946f03842254a3586c2111a3a7c2950506022a356c6ad0e9e0eea505c6850d0217742f68a0a94670e244f886430b0128c6048808f066528be0b484b70a0528b620c8456945718ac3484a29915a07144a747618f621d82513c31d0571289634e89dc94470d9c2af4a21871211aa50fc75107751afe35f875f087928762f388da9437087c1704a1981be285e27684230891278e19289e2942b13e43484a1382ba27f616e82e102c227f2508c27d0115283e2d8865c941b19ac505c66d0799127e206849f0a55282617c82e510f1281e4c0843c940b0bf44194a0385360ac2500c2f905fa224a4ffc2ab055200524fec261011527ee29c855e93f3173430f49f78bce15824fac5cd097619f24f9c3e107be19f239fc7a10e7d27c61c4864f08cd27be325864d071d27b631b856093d718d416e49e986ce158a4f3c01513cb0d141a383b280df08f411f83e900dd278e193808a8f171e2c3d2876293c3096c0b0808a93bf1b0c38a47878f761e1a4eec5ef0cfd276e212844893b30ed41d983d906f91b06360877c93af106421e499f933e1d7a4eac289052221ea4e9c66f13a317d433f49cf8c86158a475c8eb0029273620683b493970b1445649c98946127c4a449c7938a21cc161885c938b0b1415f88de93871fe448b808a8f131ec43c448b5916a1f9400a49c18522188a4dfc64b0b2619724dec68d13771f0c3bc49b9857626de4b98702936b14f42b149b382161c6e38d87c50dc926c603c83bb0d9e1ed43a844418c8611042b149af89c211224d6c5a50cb926ae22689a987c21a124d3c4931341269633789a389da1a024d0c4df08911dfe3c0877e933f1eec3bd499d8846119a3cac7b10f291c963638724933713140be85148f871f143e149998f2a1ec43e449978cde19223c8c7910ae526560b280b90205264e3e4871f8f621c7a4c8c7c9131f1ec43b6498d83da15ca4c5c181066526262f5828f048a027431247198d8e1c624c3c42308c12616086871113071eec37349818d8a1c5a3d3c7a70c651b2603c80530d9a1ecc364497f8ae618bc15d497d80ce091236bc7410d7b01e435e86d692f7019c05547658b4a17ac2b046c58d8a1d92115c245048206a411547b98f761ee24bcc42d0c9125de3c289758f8a1e424b9c7c50e3525c63d887308d67000403c86af0f6a1b3a358c0010d661ac24b7c7a50f151cce363873292db1eec3af496b89a6138c1e6496980020eec35887af0ea5259e26f867c8e271b04389429388260a4c31149658f761c424b1c2cf048125860cb818b01150f261e4801492bf07b42b9895d8c5e0ada4adc0f308ee11624acc367088d) (q (ReplayFast.packedGroup 6 0xf4c1e8843e86970d241a586488e53000439443d588760f5421e44cf8d6e1dd4267473788361e7a366c341067a10f2256c5f50d0511a620d84ad08750d7636686cf0e6e1abc20e843b087a0f541ae418788d2061a5b5c3f307e21a325b4c34106861e7a18fc66909f60c7a5b3c6850d0219ac33685ed16c7219c5b14b65865a0b1a5b1c009002600443bb4b61819e07145ab4b5f816603a25aec41b097a10ea18fc31f0d212a961b18aa48b2b0d8c2ca855e8d5700243554b5b8aae1e3c3c687190d8a0ac43188a4e9613234c5844b598bea1a125abc47f16512bb60048aec96ab00cc018810c96a70dfc2fe857a96a31bdc38a47598a5e162c2aa46ad880a1ab43ac4b4f893a22725a6c0c9098a284c373896d14c12d2e2f985e116190c4e334831314292c364508b0c969307042aa4b47830205e44264b458c9a2c0a5a1c1e50dc92d0623e80c9098a10ea59fc66914292cf629c85930ac12cee1a68556967303140698968966f0d4c2ab4b3588721aec599c4bd09821d5a18dc40307fe2c6a18cc0f305461c3c38b897303ca1bb454082bb08b2043418d831903da013c0248b318d721cf41c24b2d83da162c5964a6f81e6106423e870f0e2e079437686c514dd2cbe0f68b2d8a5e15d2537cadf14de10ea595c48b14b12ca62c7835314c92c9e2d2861c95df00245774b2588da11fc32e859f116d2c8e2cf857c964324a434285dd0bda27bc58fc66d0d0127be00489ee963b21fc1584af592522bf457a4b1b89ee13ec4d84b19809205fc0884b178086082a057c41d01de02ba572c91715fa2b9258ac8850bda2be60048af8962700443c04b11883a10ea587c8a10d0a1a042ee85ed0cda2c36009801100121e92585c8d30d0a1a04335866d0bda2c26009801100121ea2583c9930d1d2c16244865c95e322ec5784b038b3e2c06245865c95e32bf457849e18b1e278257fc5ef0d092bf634086850cd619b42fc800895f7192c53e4af98022004c3b84af78c86118257ac6810d0a19ac33685f913dd2bce00980110f592bc634086850cd619b42fc8aef8026004445a4aed802600443cb4aeb85d22122574ca4515cf23ac49a4ae58d021a14335866d0bf21aae00986aa955b0bcc40849e583d6279250fc0f311ed041618c810493df004c00887aa93d71a6c34c88d893cb07a4542490183822a4a47ec355087d23e6391874b08b123de08686e512e6289a0dac1e9036a082a36bc3ef0dae0e1a479c5930a7223be2b1856107c20dda475c64b0d2e05962cc865c820b0a8c0f582b68173059405c810491cb019c11e48cd8c7e11223a8c21f0ea2004a44dc2ab159613ac09680110ce20b72207c28b081e02aa43fc9650e3912e633984b890c3118c232864f07190a8615582a9078d0a7e14f82a10d6121061f283e1089909fe13f828b1001207e31d89ea81f70aac21380fb026202f2400c9e3011604ac16c47f985520b823fac64708991fb641a81c5109d1f5614d82b88df70a6c15b457f8afe18dc2c146ab80221eca0e7c6ab0d621bec3a985d5039d1f16120823d0bbe17ac009800903c11eee46982210012234c10f822100221ea23dac08113c9005640080148f5f203c3d747ad8fa21eb23d5c80b0f551ea63f487a88f4b1f843d247b38ff223aa3d0c7fd0f411e76403879c8f2f1f543cb4781900a1e023bbc7d90eed1dc63ee87708e571fbc39543cd8fea0f321a3c03f068d1ec61fb89ee871f0fdc1c7438b87ee0e2a1c6c3f707190e1e1f78386870b0fbc1c2438387de0e0a1c3c33f070d0e1619f838487070cfc1c143cd8fda0f32009c0130799002600483cc802300441e6401591e600523d7c90100291eb640f80148f5723f400a47a9919a00523d2c89b00291e8647780148f3b23e400a4797908200523c0c8f700291dde43080148ee321fc00a472b91ca00521e3c3c700290d1e1a3801486930d2400a4345868a00521a5c34b00291aee39586ba8dc71cac37146cb8e561b2a03cc77700f100063bb80008d6b1e8435a46df8f5e1b7a39ec7af0e791cd63da8a1e8d5f1ed435746cd8f661b320adc73502b51c2e39a870a8e8f1ec43a346d58f761b523a5c7810ee11d263c0874a8def1e943cb46f58f4a1d222dec7c50b7902be3e280ae8c671eac31946d98f5a18ca36ac7a90c6516f63ce85bc82b71bdc0ad46d18dea056a057c6d9015d01e636a80788d9b1b3403c46b98da201e2000c6b900011ad635a80008d771aec000439388ea0e4a4ffc3c713fd2a2e5558aac950b00cc54243bb87e60eea53bc3431515284e23d8a7694170d1450549e5810e284a4ecc9e513b11b2601886c895bf11cc56f496b869625aa519c64f1465291e2458a46949717945254a278546289a0fac03503e910161f6840486bb0cf41ae460787e6181a1afc33d06bd014e018805280a300c40284387806e0e1a1c2c03707090e0e01b838281f300cc07c4a9d87f62a724f7c34713dd0dde1a2837680c300e403040638072018a20ac3f50829041601d8104820700ec08141fb807a07ea0ffc03d03fd140e1fc850286eb0d141ba4379868a0de21bdc34506f515161a585448a0f0fe4283450587f214121c7c347071d0e2e1a3838a8c1f0fec30741fd807a07f21c6c3470719171613185c4945f0fe4517499580762652571c52f0ae52b8632783890af52b7e20c80f308ad) (ReplayFast.packedGroup 6 0x183a608c5b11601301e06386ee980b189430d825d15391d660e287589807115c3148a1497df0dfc22d4b398c622e2a578c4bd09822ce2577c1a7177922ee31a855f0ac227cc394c02b06ed03ae44a872911620bec504883b01d6179445d47398d761ce253ec64b092e29f245dc8bb15e217e46084a1795e221e24adc96d08751ca650b88bf180e2304161881908ee1ca42c3869b0b6616942d8859910b6230c45b88c5009e0e0457788bd08320d4c1cf874303ca256a577c8bb180617742f68bef163e2bba50bca170586206250bca17182503ae45d86850cfe136c2778c0481cf039c00280ea981319ac33f4a17912a302405f80c7019e20ec45e8487142d30263948c09180e23043948599118a161c45988b916b22a0c2d288c296b30a6c24081ed009e308438787170e2a25cc37686c3148a2c64506820d036e070c1258a848e531a6c45d88950e522314325865d05860b0440c885b16b222fc2458487116e22f45928c2296b31a6c39488c50c960b0442d82c310321974236889511761f9422880f316b222f424b88b70716013c60a80bf183a300c340863f0cda19ac4208aee982b0a6c610810d03ce1b9c2c089650a722a0c4614b598536301c46080cf14de0ac45418c1911851ca634d8729160222fc5ac8c12960319345804b598e520b0c40c8895180e0cb434d8c1504f622f406781ed053623040798a6f05760ac4541871d037a230c4b68879175612ec5ac427b83da0a6c46087e50fc622cc45c84970cba19343d88ac9117e11dc07982bb0e3a1c8439187870dee1d2c22b862d084215cc302827b00820ecc1a683671186307e0e2855684f70a6c15d87230dda1c843618c210416043c06581bd02e605fc13d47298d36225414d8c15180e230445b82c30582206442d81ed009e307c45f87290c9a22f4563c4870cb91ca645b82c310320b0442d804f0d3607b460388c10902225414d8c15065a19dc3f188b3019e30840778c250dda284c08881710e521c3c38a89730d862914563820c8e53033c15881bd061f06dc0e18729061d309606788bb0e2e2a0c611cbf91185308615d871b0219307e240838101e60aec39087230dea1bb43a583a1021e143c22d4c1b898a306a60ec49b09da2064063883a9837106421d845512da1daa60acc1511861a6c45d8bf8983306cc0de8b3d0bea21e260ac69b180e230460a88c50c96197416182c11032216c44a858f116e2c0c24b88bf117a305e0678a6f150530562c58c138582216a608c4db15dd303e2c98b04964b163c3258353164930363628722980f3034603869911761a04336866b0bda2bba606cc071176138c26985dd15dd301e34c8c06964b2c945adc0cf16b5302e0b1850694eb29d40854c098b6222da603c8bb0cfe1a14336866b09c62bba602c66b15dd300e33f86850cd62fba600c49d0cb92ffe34c8b0497df22ec26b8bee97fb05ec0854bfb8f8628523ccc3810f312fe62f3867f141618f42af4bf789be1a643404bf583a6076c1e44bf38a7216025f8c0ed09ea21825f7c4e915dd27de2d489f697db0bf417588948f17193424389868ab70d4c2c78a610f16156a5f5c1cb05612fa6155812d05b92f9e5408bb115bd2f96350865d0b3216c41c64be385360c5415c4b5b838a2d6c317862d140e0ac25f0c3830e7a1d4a5efc0c90b0e16642d985b10b4a255443a891312a211fc1a9852f115e2d6e0e28b5a97bb10341db4bdb89c2037c2244bd983da29142bb8bd78dee1c825eac447089217460148378881f17442074bd3883e10844b44bd1854a0a9c35747998b1a1e64317862d148a2ec422a479983da15d43cd87990e4a1d2c522863108a92f3e1b38563179b190c22546c188fa1b0456f4bcb8f1e2f2638c8a02978f16341c0839f07420d341fe855f0c3614b42fe8570978b0a3419d4bc389f21a325a9c1e50f8611545a9868c9783013c2c681ed141a06d415d820d037e09d45424bbf8bae2d225dec64b0b0215ec133c26703f52c163268b04977710f45dcca7502192ede1a9858f0aa618b421c4bb58d42103424e852a976703240bc8a5691f311fc20c838101e623e415d4bb18e961c8a5d7c6a514b526f64de8512975311cc261867b0f6e1ef43df81e50ec21dfc5d449d788e6275a5d1c47d09862e8c33d4bad8dea1d8a5d5c473157d2ea6261841909f22a2422b81090a292e9e18e82a3167e264c5404ba588fa2a225d1c7bd0ec210fa5d0c28b12f9103e2988b4882b3019c207414f829e056428a4b9f849a0eea563c26d158d2e76316857497371d4c29986b0970b1e1c4b6835b038e299213dc6cf00f21abc386827b17092e6617582f1112d2e5e03c870d04f52e5620d8438972705cc078810e97230fb41f88512971f0d0419e84388a6f14cc29b4b8d8cda2d8a510c64f14412e2e15b89e505712e2629e8564970f01a40164b85841e068c1064b8380da0faa5c0c0c308792dfe4968013001200443d746ab922e1aaa267c66d0cd6209400484ce96fb179c33e4b7b8cd619b4589c5e716252de613a820e96ef17b45844b13924617b4009800916252dd62f388a896e7179c4464b718cd619b45864b6f84da0cea5b6c5f90bca2c32368caf3150a1b3c27d81730da12bce19183210d9d14de0dc8554899f2094335866d15e511a6234843b07aa133a135c5370ae907f60fe826a8eeb))) (q (q (ReplayFast.packedGroup 6 0x2ae03280050056007411a823705ba02ac1f5813d0265328e27c8be6984b07944ba8c2508b1328607187aa993f0d4c21e4be189f213dc5f04c9d8b2e2fca64dc5e10cfd2b965728886871700fc1c54c9983b61e925d6cbad0871325e2778684992b100c0c1851899272a742af4c91825a052a53fc5890a5e29fa646c40307450d461a8835712d11a36297858906a6314464685568527198434640a78c3a188c1ee80a70829018e031807f0526104c30785bf0c4931b63128c6d0c45323e4bb85708c6711643a58632991b1d2c3c64c8b89d613640044c89889611241ef8378990f0bd445782ed11250bd617882f510ed0c5e18b86050d1d256e0be84c512b5321634b894a99071a5c49c4c818d461a5c4704c7f8d46237263ec8d50d3624e263dc6a30f5131e64f5894a8437086c2de4c778eba079427c8ade98eb2bcc3678c7389f61a424adc95b0a2931c63bc87b70a2619ec1fe85cd0c4931be35188d898db16fc3074a0b941631b44988477125d31b623e84731275282e413882b08de20a22b2c5e7141619fc31e8564874b15f41d285849343120c4d04c6b8a7e18242c2437d803e0df2634c4cd175530ee23f858f1875316e002800f03c12bb618482fb11c1211e4238aec989f267c28949c18d3e2702520c4230906137c5ea415d82ba2902622c9290bda17744f74c15809e12040884bc38cde19cc5bf426584c209940d842ad8026004400483cd055a0d2a5d7cc6b05752e6e543867a96c310f43168552964b14c45cd47a78f4e155a581c24d049215ca564c1bb0d61297e2c889fa930b13bc2f686829167065445948c78c1214fc57048c381d6231a45bc289149922ce0c4808a80e3051c0a283e700e11f9629c85eb14bd1f8e5ce845484f7108c243844881d709ec42d80eb11922fb416088b08b072614541427b84f623142cc88951606114413d88c50c96313c4588b25117a2ebc56485828d6707ac0f486b28b07311458180f304f623143258b25117a31b453e8c4f11622ebc4608477116e013c63480eb1192160c15d87230e3e1bb43a587c9021e115c0b88629142a0c445e28b608b07311458180f304f6231432584510fca2c9445e8c6d14fa0e2c62788b1175e230423b88b7009e30540658c6901d623243f188b31172079c0f485810a5a14e446181c50b1e160c540871d0e461e1c3a585570aaa115c1a885cf17a5160e59288bd04f623146368a7d116e192c58184510fca0e2c0f387e3188a03cc62788b1175e230423b804f182a030445980cb03d21abc2c185fd01d6232445c8af308ee05fc087866118b62f0a636cc4f0d4622c25d7c6a509261972592cc45160603cc2288c6904f623143258c4f116203ac46487e508e6033c59288c318da23045d788b70716013c60a4c6d819e11cc20c80f3151215ac537876705621b1c635c20302192c96581827b118a192c62788b1188a305c46086a50cba2c9424e88b6981b05b40814b03917e09ec462864b189e22c460688b70d462c0a606c27b118a166462788b1117e09ec462864b181a121c633c6a30cb930366228391189e22c444a827b118a03ac46488bd0d462c94461853913122d86183887893130a342f5855f0ac218940ed83d906ed09ee62280eb119207b44c4827b08da127424b848b118222f445f88950ad703cc14d8c35181a0aea13dc98903da313c4588c450402041c07588c90fca09ec2c3858b11861a8c52c8b010f6222fc04f80f3112a19844608ac9053611dc15d87230e3e1d2c3e4845b0ad61a3213dc895053626240f68569189e22c46228201020e03ac46487e50d4616c45b088bf071e03cc04f82bb11821c7423b896d186a09ec45e4b61931216c462788b116b31a8c580498983da15a462788b1188a1f9445b838d009e163463288bf0c9a1a8c4c4865d0b4a2254461829b038a2834381870512e625b43c382bb16c203b46334989912a0a6c62281ed116e163463288bf0912230424388bd08da313c45886a301d6232445988b91876033c4618b590b4a0ac41838acf036621e414685eb1312293420a862498d30a6c44a4c67933a22f2632c0f308f20e0463184590c6218b415d8bd70ae9318e3b9876f0e4a1bdc15d862f0ae93186399877298bf11f4261851498bb2f44367409f893a1a8420683ad076a007c030809f01422ed429484af1515316e36387ce98b318c422c49bb8d2226ec28a4c578846121c326878b133a02c40b6844918ab12bc2814c538b9e06e44b44c5181e60e045544c4f81d62fb44644c4d8d422c12625c10d1893030c06686ae960f2f4415d4aef8b0215ec0f385fd160e1bea524c59f0712292429c8aef1679311e0e28a92988b206407588c905862fb44584c43862a1bea620c1ed141a0e542ba4c3f8c96059261ec497141d30ee1a98b5a987317f434a4c37897610ea61ac419019e2a22619c5a10b052eb65d683a292b7256c3bd4999933215da1c9c77f072610e2600c5b1180126d62d289b48c2f1a0430b86829863192c32e4c2f8d0618f42b040eb8d2e03aa4d9c9b30fa902c6233846102da02c40814c2d8f862ad2601c7230e3e1d2c3e48c028e531ca42af499f933e10e2613c665184d30ae20c84549853108c2234c278cce26c2612c62d0ae1308e29f8648983b03cc23b8a810c62115a60cc62d0ab1304e2d2855f07b20976312861b04ba) (ReplayFast.packedGroup 6 0xb0c41249c18e1607041398a3e8bef17dc1fa83fb1382234c17c88a09437286c4424ac58602234a50dc307114128462d4829115551fe63ac88a08c2b1a8c49445f78b6624a2169c4ef09b6004a12dc69909ce1a0211dc49d09120e2a038c1ab001a001c045812b00e107de2cf8ae0835706ac11d86150be207da0d5c23b035622b20abc157021508ee30a800d043e08ec12d827f05a5096e30a800d043e08ec2fb87f9014a096c0e88a11048604ac681425b985a096c42e82fd10b11fe610f82d28bef1854006821f04760b6409583cf85020b4a12dc21f001a0f3c12d87f905b10f3e30a821f04760b4e2f8824084b7185410f823b04b617c4121425b801a029413683110c2a0f3c6168ced000e286c10f823b0bee06cc675865f05a605240a284bb09ca02fc67a825b112e236c46e829b1589096e100867704b60bf445588a31152173c297858b03da28fc381870512ea1f0c4b685750d22298419f47f982560a0230accf7043e00340038a1b00261fe4095861499ef00340038a1b0bbe004a3a8c1ab001a001c50d821f047617dc45441f78c9608ec10f8243034e1d420d5ccf703ee30b411d821f001a001c50d8ceb19ce18d433880130be2090c0d381ab05fa237a591c64b164533de00680071436087c13f81f70476339a670c0cf098611f433d87c10f7a1c643b089de8ea3087c11d81ab0481185610f823b048200340038a1b19c21d420d5c21f001a09fc0e881ab0b3215f42c086150cba33741634c2d8476087c0068007143633ec67b8243048206cc0d381ab03a209b413f828119d604ac31a865f0cde0b644ab88af10ea238418880a519fa05144aa80bf0b322a0c2be8c2d0e1d341639983329a070f940a44cfd862a33f2680c43d13022a0a67fc0cf106133f651f89b7159933ee6748cb299ef00340038a1b043e08ec2fb89510cde33aa54bc4eb029908ee0068007143601b411d875083ef07dc54b4a11801a2a641438a108bef074c2fb824284b7096c17e88a910b22a4c455425b90ea254454989548173059c052825b0116028405c812299d70aa410f82db05c2059c11d800d000e286c1408cea99db087c0068007143633b43a882d900da04ac1408a9919cd33b6006823b19da029467b8167050133e63308a1499df33bc1994cf7843e00340038a1b02921fe427580128bef178c2fb4cf5914e33ce17e88d899e30a6c5404cef8302281440b4ced8476087c0068007143633ae6758ce684cb0e2c2c2423b843e00340038a1b055201b4033801313c6150c3fc867102ce0ca413282690476172a675c21f001a001c50d82a903a22a64472806d0026150c3fc826502ce022a674c5f90bca004a673c2410be21f122fbc5f7002533962ef824099c70bf443a4ce184b609fc1944cdf86c213ac223436986d2038c2254cdd891e128c1c54cdb8cfe0f943404cd9809a2a3266bc31d056d2a9e1e08aa6943704bc33982a11435256624b895899ab033c21d4b85819a2e12669c0c31621334619282d8999f188c1ee861c999b130c21f4ccb80d20912664c17f0092043a663c32504460b6a662c2c3013d2e6e4b687b91735330e4b689de8ff319c43fc4cc18bb61582222c4450abd32fe10e823c997b19cc65dc12f05b932e626d8680996f177433f4ac188562b0265acc83141d1326264817d09f211d44dd4c8b838606dc3584c898bd2176c5bf4bdf97be21523cdc52f03da162c2ba879b0f2a1c943e48c419456291254bc2a90a82074454b4a6d8892322c644416582ca22ba4c3c423130e02c40b68c89000a040a0b2ca6d0b4a25442cc89550b6621d42d889130b0e05940768b51838a14bc14d81ed05761c7439087870d861bdc620855694db193432e43b78b1614bc0e286c312de1d642ab85cd069a18941db826d14d90cbe2c5832e82cb19345078164865f14bc0f68a8316a215d20b2c64d122605944ce89390cba161c2d285990b6625444aa8875115e0d4c29781c51876155c41987850f1e0b0c4b9870b11c20a6c522832f147d05963268165071932ce2f885df16fd304e097814a979b08842ef86090b9512e609784b88d9b288c1b38499179911a6366846897c317a4609433f867e2f825f2c7b117c902be06180ae9343108c4d04c5d87ee0fec2bf435d8d9a0d72234c3f108d131062c68c408ad711dc2b54031806231721a8c33d06a10c6e1f8831a8d6700d43594b3986822ce258dc3f116352f861f88be08d1b11e43464cb18b221f925e9c34117a51d46154875098a311c462848b78be222da61ac47d1869027e2d8809e97cb00fc5f24159833a05625b3c69f16cd02be15380ae94e316245384a798a7229e2600c6a1180130ce3258c328b2b14e42ca4aa58bd22a9236bc0370dad2c562f78b148f6b01f43da4bdb892a2f6a637c6a118dd231e2cd88c694bf179c52f4b738bde2dca595c64d165532be34f8afe95f3221457c49ef925227ba07dc0d901f52f0e3388bc28f6300fc3d8438f807e0e3a1c6c03f0719297631a863716fa179c25d8a5d0abd3176024804318b92c7614d80cf163a0aea656ca810e4a1b624eec69713b923be31b88ee93d318dc2d589e8995708841704ca98c6a18ec16d4c638bca19fa5cec0f308ee2ff222cc2bb18c61c8422c86f71739329e0f68ca686af0d5c0e58556994f16346324bdb8c722f6a652c7310665)) (q (ReplayFast.packedGroup 6 0x12f439a405180a2081a6a6c4f918552cc61f78b30904b17e44124d4b806600dc55487fa9a9312b4578ca5f07be350208ec4ed01be0534335866d15e204741b683e306f114ce1a9878712da07142994d47940222bc180887699c7338c42c4a0994122254173887695e319b4335800909de01ac0a645338aae1be459485310a662bc237cc3530f0e25b437c8a609a8b05d428a4d4397da2324457485b90b621626a0ca5f0bce0ddc0158a789a7f19bc33f44c992721984264495b90d621a441a84f912b50e4e20c87c70f9a25b43a583929a7b035c06e87ae92b710644ad4d3b884a12e269cc14d005a13bc1ba4d3789b213ac5864c238cd6308a0b1c42908c605a40b181449a6b04b405e495b81a2256a696c4e9146f00240098d2c86e70dcc51b4d338dae0e82698c30910a513c61ef84f09a5f22442f885df13dd0d961b289ee970f03745c34d2d80221eb268ac0090022004c3c04cf7906a33dc42b4751909e223426d87510bca34522cfc59f091e1972695c59317e5063e06e80d70f55016e147818f00b5292630d80a90c3907de52485390c2207da2d0c5a10b6e0e32690ca0510352a2e2688a8a9943036c6504b998bca27ba464c8c917320bf445848c99192238241dcd2105f60b9441d48bf92860bc445f4d2992720bc445e48c985ca2322693c00b0006003440782fd0f51349646a82fd1271348e46a82e51179348645882ef1079347e26d84ef13dd34762748d168caf04bc68b415f885e195c37e409b828e052c0af809b033d337e211848519bd346e17788549a33002400880130f41345e00880090026005268ac01100121e02689c30513a2221a688c4050a250db61b9836d1a1f0f34008801306893436008801300121e72601c4eb1805342e3408cdb09ae27ba684c0130e55216e172885a96ef17745bb4d078bda101c30d4d03807600fc23341659a06122c0b24d0390ea244c67ec951187624e267dc6810bca136c3554cf789b617945b14cf58a72075c2b143f988fe0fe2676c4e91611174626f85d099d712ec2274ce999d2218c2c4887099d3163c2c5890e930f108c4c38466981b0aac00a42d3981a1182043c08705a501c604380708357021c0d543cf810e0f3a3a8c0870ea129b60438a6c99cf021c6744cd7810e339a05cc087017130b60438c2c9997021c676415d810e05722b2c0870ac90ab604382ac9167021c4594bf9810e2fe2004c08700110046043801095fb021c57e489b810e226a52ac08714a909fe043827e8f8b021c3e24801810e2002009c0870025029604380a48503021c1404429810e10a23a7c0870e9d25ae043896a93fb021c4fe49e3810e278a045c087011525860438960839b07341c34cb392aa0bf446e4c6180da08f456b80270299317650088e1060e21ea601c0e306de113a1b8c1db06e2159a5fdcaed10aa0bf441e4acb810e2b2c0088009079a0d2a12dc68119b619fc12d84d3108e179441b4bcd85de230a57bc44700521122570c4d709d227ba2e8c447089227cc2e84ac592de154a555c309060e20f443d84d909d62c24549c53f0ce22f32539c66b0cda27ba4c5c909125e30ec49e492d93020ac2494cc3b121d24962d28c4c924729cc2ab491f85ca0be446188910cde12b248dc957129612244a149178d4205921e5c3cb09ae1bf2482cb730bd6224a30ac61512aa224c4a8859915a1234e33889551126228629f8bcc90cf24dc42984ed12ad0f4e28a83d30a2d209633786828dfb24e442a84eb09b22dfa32bc4ed09ae13a442346518cde18862f786828c2b19bc5b9868287f70bf417d82e512ae214c4d288c287f30d4c52743f789f2300a1fac69b0cfd073635d87408003000437e81cc877b01a40a541ad817e160a081c1ad03f502263e787251599021e1fa83fb077a24a45498923122e234c0438825058a219c4508089038a2494081862104da33f2081c9290c2a2282043c92907ee021c1fc8107120a194432c86570206246a32bc3bd07ea0fec49489050cae187c1368697125a1984350891f122e234c18a8aab1315241649483bd07ea0fec30d85b30b3216c44338925120a2b14653891a958b24a432d8653020e0fdc04383f902071184231842b0205245e549892312520ef41fb83f507f20fec35182c10586186c0448867104a22842d88925120a329c61d8916811324a42cc8088922f246c3c5891695272a4c4504aab97f61cb2549c3bd07ea0fec49485a50c36185635186970c2a24b250dc01f00c1270627c8a151456189c15884370aad221657b85848ff307b415e43c583aa332a1e1c2a319ad0ef649483c3078a0ef44918b130bd6286c64445f798c211521dec5f70b9a27041de85990b62241449287f911090ef62a383c5077a17ec34b8885038208042e683f507f6188c136808915262492044c3f701120fec55549c18bee08041fb83c301120fec2f78cb3138224942cc8aab8c9615ec62e854103f527062e689c09423071410549c1914219841fb83c3078a0fd41fc83bd07f61d643c487bd05fa234c14686a30c4616c44828309108e270448f867b0986245c3c582c31236329c41249c187ea0fe40cc865b0a5117de1e188670bee17bc65988a112520a242d98aab0d46185617e88d28bef219c44285f7125a22141e283bd0bf62b1430a8a108ff31fe40e0878f0e1627044698a0d009e) (ReplayFast.packedGroup 6 0x14ec6ae8bf505ca28b44614b7180ae2e1a53fc0930a3128b606b8a2c87a31a4434986290cca199c30283d302ea0f4208ec4d71a3900d601a849b023a237a4adc1ed14fd047601a849b023a10bc6b284c985f622b201ac11d006a236442682fb114d126633b8c85030b16945fc4035823a11b401a883d11be123c2518cdd11ae13e444b88cf11aa217455f80d118361d9c1c0871911ba2a0c4e988da806b0474236803510e6123c4ad8858806b04742368035091e128c0c28b71062a126449784c9120d12660be84c5060623fc4a1891309f210644cd879913761de43c1877b0cca199c3e1873312da1a4c199849908712dc62368d6510aa212c4218315072506165b88184973f05f4174833301d609cc33789dd110d2dc617480eb0ed319bc4ee8d5889330d3c5cf418599ba128c247846d1aca212c421831509f21e6442889d31086213c18a884b09f21e64428883f108a1f4c5b88838806b04740c24033806600d415e4185915a0bec429411d830a126c46f818509360474354849b115a126c1fd411d823a06121f4c6211121047627680df0932048408e8683029a1ab41f485dd19da1da4226801100260f34004834899db00941bc4ac58cf210e2504c86310d60e4c43a86971411290e18a8a43113a0e4c4574a4389f20c5414d82fd148623fc4958913158a25544e98ced16e3166467449d38c96164c4e94a4380660fdc5214b3593ba223a532c5151ac2144a0aec1ab0fd228b43d481db00d2090c122814d029608740ae4a2d855603f469a48a18cde18844508d1e8ea30bf44ab46db88a21b6a39ac39f0736081428883328a1f32540a786d7073e0e6c10283ff0666309c28786908db722b417c88911222202447d8927020e1b6c4a78a290b1e0d4c299871d0ef61f5437d81e90e6a1c5c38a86c512de29942ab8433018a034c2988b348e6b202447d82e51506230c06280d30cde1ad431086e10976053c07c46db85f222441cb8d4882c3058419440d586a625b437c8a61087206e40e3841d0d6a1b6c06a461389de2dc228bc93709f2106449388fb101222b44a98acd18821c7c1fb872d0eba1de43e480f7142a1a4c33286670c0a0f4c1e8c1830d7a309c599851307a210e2023ca2912a6011c48842678a8e22b417c8891072e2dcc35684ef1a3e099c29d85610abe076c1bb43978cde359a133c5e713a21ab43098d1f0a76172c1108d66830b061446c8267114e0bf44a582f91ada222a133c1851291069e2c0857b034e099a0c2c13708da041c164848f0946337432a86590cb61d4446888cb0fce217444b88d511ae233c27c8cfb06460c8439a88dd13a6236c0e2858f0a661dac382877b145a353415a820b009a0e5c0c285168e6b0c8419184f903da0e042c68d4d0ede079437a86f70ef233642bb818515e617fc39a4cfb91aa13e4467885d0fce232c4688ac511ba274c67488da958b0e045668bb11a991d463a8886910b20c5417e8875141221644e0863d0cbe2bba504c86310d621c41c08d4d131e1f2450a865f13831a0466d867f09b617745b147518ea2228c17c88871a46349469f866f0bf233ea3a8c9c1062a274c5048751113a0bf4172891301d619bc3408cdb0cfe136c17c8881035623d62f2801100121caa3a8c3930ea223fc47a858f15891d461c984f9026e1d442c78ac5115e20344958ce8872713e4261839319f133a62c785330e3a1f1c37d8d810d252b16562863d0cbe19ac5de8aef010e2c3a562c353083213e4340867f097617341c98439142a1d8c3138ac48ea322a467682e501d619bc3408cdb0cfe0be43a84a09914a24643fd88ed121224f42c785330e3a1f1c6af86fb03ce16042bf863d0bfa27746a949d38a722ef42c08007034e23ca4e0c3151ad213e44e98a09113a243c4868acd188207b467481c50e3e1c0c38787790f0a08243e489c106621452504c4f90f3222ac65982e501d619bc4ee8d7893a713e45048799113a0bf417c82e5122622044e980ea941322ac65982e501d619bc4e88a089ad3229449f89190ff623b4484829b1ad229142c6871d0a662fe449e4d75812a35d26c1c2b7057203d43594d818bfa079c2bf4d3980d234e26b1c35b0aad13c6034814d028a00b425984f0988325cc3e18c40808f163449388fb101224dc4a783530a5e155c3c2878f12e625d43e1870b148a257c50682a5054e28ac3028047009a358a69ac42b1a692e1e1b581db170d35fe07087a89afb0d9c2d783b2951f037c5474d7b8b6a35ea504ca090cde1a0466d867f09b617845a582f915f1266e237899a919b037c4664d7b88220ed2676c2fd12a1308e611844909ae33b26bcc8ab05f2223a366c8db143a1b325dfc52f0b162efa466c4ed119a1a0a6bbc52f183f162c60f46cd8b4e1b326bac0990a2d1afe3c983530d7d306e0688c1a9ae70ba417288389ae3229417d884a9adf037406b8014862f1a3c18b85ff16351a1e31386870ae535b634b89dd0bde19ac336868509de345a6b5c5eb050209126b4c2fd1285359e17288c29acb214c24d88489ac71abc27d86ce9ac3025c0c246ad8bce1a0a1e9c33307a6145c13b86ac9abf229417c88889abb179c2d385609ab70ba441d88949ab3355443b8d5785fe20e26aac2f905f620da6a9c68f0d26198427c8942957f13140688abe9aa303743d24d4f8bd6251239ac51507a6)))) (q (q (ReplayFast.packedGroup 6 0x161c2d285b1115203fc3568bd70d0d035618a80d5173e1cb46208ae681ab0bec262831502fa1a5c47580d50c6a19340fc8c411a4507e63bc82ff1142337206ac65d115616c4620889d0ef211ec28a405b82ce04ca019c033008e20e417e82e505f22154075883700af19bc4ee4033862600cc69288a280670c4c023803309f2015c452803500ae07e4457864d09ea2b0419f81070fbe22643f088ab1a8e22a42cc80d500b6227206ac4c30cc20c5423d80d50e3a1dec64a83d30cf61ef43b08789176d0f4e27c84fb09ee0fc42e785d516361d5c0f586e3056e0af415380f8867f16943f088ab1a8e17ac53c83d313f507e632684fb09ea0c5408388af0cc2130c3ef889901fe0e440fc88a90b161ab438e87210f721bdc33d8b2f0b9e175419f41f985d603ac3268ac11a8e06ac5b887a481ff22643ef856909ea0c5444e838d08f6118c23080ed082e1fe438e87230e3e25b43bf87c9087232541a7831680af13e417e894305f20bf4449880f101a23fc27a80350c9a2b0402b89550b3210d44a8850b1226016e1c4805b0da6118407f864301162ef40fc85808a1713e427d83f1062a11ec1a9858f0a661cbc38e87450ef61f1c5f186fb03d6142a21ac5470a7224142b0855f07a7076c0e9834480af13d43268ac1062a0be444985691aa62544699880f03561ebc028c06903b62dc46b5838d01fe118a019c313062a011c01a80510066015c45784c313061f1c3e6896d0e961dfc45588a50b3211bc20c85730663144c21c8d4d07fa2aea02bc3150ad231041c7875d0ef222bc45284c308de10642b98513087216c41fe8ab080670c4c0288047062a00d4083864d06620f4c45786610986260c3e787c70e4a1ee418080330cf60bac2e680eb145a226445588a910ee16640d587a500d2035444e83890b3e015c36d83b50c32091206ac47b0b1e03521e9c315115e198426189830f8e1ee4180867b115621dc6a185cd035628b464c8a788663193418a81ed06620f440758a2d115e22a44c183010f361f3c43b837f0e4a06ac3fc87a501da0374034816287a319a41e189930d210cc618a85690c9a22bc4c182eb06021f3c0758725145a1fe443b80ed03561e9406e806916e20e340b14051808e0c5408382f905fa23fc406892b11260b940758435128611bc20c83d112aa234c287859912a207142b983910bee1654390872312e61c7c361874b0efe1cb43e48d4d0d221a4c1bf83850cca199c2fe874107a615fc36581830662079c028459585360c545f186fb01ea03dc0f485948bef034c1ad8d008b2b360c357827703061cec19983850bed15ce237838b1485143e32581ab0bd6347429c8b710b2a1ebc5e18b7f055625e21e8c46f062a1e645668c410e3e1cb43ae87790f920f4221ac2fd062a0be444980471256203447f82e501d606ac69e803508a2193451687af00d22ba44a8843512aa16642878913022b0e2402b81630db60454278450f886a0c5423d83530b1e33a4299837f0e5e1c743a2877b0f8e2f8c37d81eb0e6a143a21ac1c5062a2b342c584350e3a14cc2b94ae9912617ac57481db14f22552574c5a50a8e19342b48acd0e3e1f244c18691101e224c482866901d628b40d587af00d2076c5b885611ad60e3432180ff08cd14ce23d853286270c5402380350cee2cd46af80eb0cd22ba43e78691062624bc32688a3190632d432e88eb0b4a24d46a4893295d30a8c18a872515d1357e59a80470cee19bc6418d5d8d02336c33f84db0bba1aaa6accd5908c12cd60238b351aba03ac17388770d2e2774309c613161d357659a8047183719bc67d4b359836011c59a8d3385ca03aa59ac047006a19bc18a82f9030a34cc6a988eb166935663218bbc9aa7071414d81ed159a162c297871d0e4225943c386f715061a1c21986d48a17142c2874d49853613d42b481ed159a0e3438e872108c21bdc20b858b0a5e1a1c36a4d3393ba223260dc047062a00d460d80eb054619a434887cf0e4a29141728d2391d622aa60dc0470cde306c67d4d1d8716274a67dc697130a1a0433f84db0bba2c3260dcc1b008d33764ee888882c319bc06b82ab025a2fa41708221043a05840a2814700da136c0084c1b85f22e1e33786970d0219fc26d85dd16292b8e155812d19560042256c66f095a136c277806903b6292c00441858d2e0612023c04711bd2a8e0f68ae2933707b41e14977829e2992386c09904f301e43868278914313e44cd40478992011c42946ad8a5e162c0f68451148a1fe415380ed01f2118c36e837f17a215d44bb86ac8db7276401583b28d5b071c6b145178532191c55182b88a1b03b4356450b8a1a142c1998277040a34ca023c873008e22b444282e505fa230c4ab88a1126e250423784f9062a254c3cc8516808f011c1cbc7511159011e4398315008e24dc456888508f624441cb894f14521b6c21ac58b159a14bc38e89650f0e2a0c21a8556872f202c1cb4885915a099e17c8890808f099c49388fb101224dc456894f14520be44488047072215cc36dc95305ca22844614573862a07b42c58acd0a5e1c74390872312e61c7c4b687870dee1dfc39687c90eb2155c2ba857307a216ec1ac833e808f24dc18a86db008d1ab632782bd0572079c3158a2b0d1e13d42fe8884877b03741de4267901622b417c889104ce0e5e1cb86ad1a3e) (q (ReplayFast.packedGroup 6 0x2c242f086971a7d0a6642e88eb05c5090e547883d05320aac12187a885c7235c27c88dd071e07b4566871d0e421c8c4b287870dee1d2c16488cf0b620b8c05f811b15060ecc1b388da85c7112c366834d1aed0b2623a858d07021f8a132c58b0a5e25d43cf868915450456104804d0066109431f811482c718e432189730f861bec34981e70bfa099208ac67719022ddc33f40fb80660134104885d006a108c326889702c60c4418e88b10cde03ec05f80d901c21ea4154811502ba14f40d788dd11b60b8c1978a2f06fe1e2a07dc897143220f4326842304f6112c26b84e916120a6412187a901f6140c560424380560094525830510f5058e104885d006a00cc02688971432193412180bf01b203843d4883b084604540ae853d11ba236c0b1833e8487082401a8033009a09ec26b84e91612225c50c883d060a090c43d42998a860452121c66b13b9013610488de808f108c4708661008e0c74458842311c2037c224844b097613ac26c8c5d0cf61eec14c85cd0485011e14d87e912e61f0c0268acd008e237214cca2d19961ea2104c2990412338a14cc20905d20a64457830310710a6601a82c904120ba40198315053222bc180833105d603aa198c661114a21dc67c87c70f72332c3f080df0172112422584bb09d6136469b867b0ce208842e68ae3068a090e034802b048502e666580df0c8e18fc212842706360d2460180690012088417080b912c608f42e6802b19d619ea14cc03500660b2410482e9115e037c13d84d909d62c3425d864d060221dc33080df0846112c681831517da28b4665867104420d141b480690056090c2e685c10cf619243db829900990ba61048bfb062a0ba218dcccb0c8e18fc212842706920b6c601822100110ba61748033041200d418d42659646099218dc2fd1192280466582f901be04dc217880f128613e41898449089613ac26c86fd17862b8c1a28369122611d43cc88d28627203c66580df0c8e18fc21284270692300c034800904420b6c17080b90f890ba601980df059209ec26c84eb006a19341048a011192037c211844b1a0628b4665834500d2002401582210bbe090a104c2c9006600d4104831301d60c6c1748838863703ac547842505ce21dc5b688cc8627306c0fb4209859200cc699820900ae355202dc2db00b60b82104c697134907de41c87691ab5058e4b98c41153e1fe20aec541022b0aa44cb40518c0e0eec3d184010d7901364b987c305722fc44c1404793e20e2428640338066225c01988d506262384261866100a20c8419187e711a2011c083829b0612013446b84f908de1064532877903ca1f0c3cf8d4d052614b42b688dd0c9616645a9404d8066235418988e10cc20c2441e8051063a22c442e84c318ba06ac116832106460c443f388cb11a2011c01a81070c9a28b43d4801701ba01a40ae88db038a058c46e8599022a233c23d858f06a614cc0fb87050e8a13d4026820906fe0e6c66c831b0d66173c062855a841319346ac404d8412082c0268b96822b01a406e864d022907de23d85330ef629920b1c29b03da162c0fb871d0f260aec59780ed06fe058a0fbc58b0a5e071414d89650f0e07dc36a415d945a06ac3d480dd0c9a16942f581db06e205742b08aa70c7a191456543138066014418e88b1008e19dc3378897190207e64ee86810cfe21ec5bb84db060a20f20fbc4331505014601988d5008e00d40fc88e10986014446b84f908de106467c83930f8e1f34467896d0e961dfc2d8833080a300cc46a81f9008e00d444b864d11c2130c330885d0fce232c468810705360c4c27a84f7158201442cc81f711b607141e989650f0e1ee4541867b018a034c2ea8b250daa105c21984610b1e0e2446743d38e3a1f1c3ea86fb0d1e03b40f385fd15b507de2cc88e10cc20c2441e864d098626fc0fb88cf08f60f4c38e87b90cf6317446485cd03562cf40ed87a887a714e43ea86fb01da079c232857d082e17f4308868f13f61d7c3e3405189ea2384184883d0fd223746a988db18ba23240d580510f510c4e18484c30fce23444c187cf0f9a1c943bf87d5159a1bec07688dd03ce07ac52388cf08f625da0fcc033112e00cc46a804710ba00d40fc8312867f1c3c5414313862600cc46a80d10cee21740238035190223ac46e8c410e1e280c54181b30aca236a189c033107a225c02386770066217401a8313190223ac46e81ed07a222c433786810cfe136c5bb431391aa21740fcc4f911ae193433b8c8111d6197446e85a51aa6236a07fc3f70fa900ce01980ff05f6216207fc03319c600cc41a8047006a03fc27a84f910d6193434b88eb0cba16c41c684610c7e270207fc03310b2011c0198835006a03fc475887081ff00cc023803501fd05f60628b1081ff21a434b81f9062a05f434b85690fae217c432865d0b4a16c44378863071a0d4c23d8a09067e03fc23d83130eba10e219fc4170c52119c34880ed0f9e1c943ea431388f6060c0ba831512e61f0c621869103e618a461383ff189d05f634b817d0cba07e631a89c082fb16942d8886f10c60d4c23d80d501ff12ec42d866f0c2d03564dd85150c52267a019c047006a00cc06a82fb060622ba06ac0d511460c545cf872d12e62b3457340d585f6131406a81070d2e23ac45581ed09f213ec27a83150fbe2264452864d0cba) (ReplayFast.packedGroup 6 0x1ae416481b3038a322c4a88905015a169456885610f5e00a400f80250c7a191427887b51ad50b26067847d04ee0bf449588ff03020a6c501870f0e2e25cc3768b8b0086044213bc277163225c46774299883a1e7a13dc02d1a410366067818108fa26cc078829b01b1099613282678cde3572132c2fb1091090e01682c6841303cc07f420595e22df20b1c05505ca03ac33782fb05f2058c4ee883682c7081402a407580ea060423e8a3102221b9437481630efa2ccc070420585f20b945c380ea83eb0abc5c541ef8d2e060e4c286810cfe136c0c1419f8a7615820c1c5dd146d015e17c881505ca015c075417592ca330a02ac0550ea105b60c08cd501fa18a406a41638cca25cc3e182b70d1e17fc0fa41238cca0c54301868f0f9e1ccc392876d0665036618a870f0e2e1c4c4b986ed0e620adc0888333049228c4102827880ab0b94461866f00aa12ec17c83e880ab00b441889371292060423e880905f60be4429889101b2253c0918a2902c61d743b3876112e61ccc3be831500aa310a0b1c1cb037600b4418894905ca230c337847d019e202447d892716ba334c21f86b106b21d4c2dc8d1f0c41048e17d885305f2224406c894f005a20c44a48937019e048c0aecbc90ecd035606a868e824711f40678181101223ec66a8bab087e29844ef84170c5225041ac89110e1e1c5c3e186ed0efe29ac08885190a2a03b404984f51442254c18a8316824318a43328468822b1ed40cf405581fa2e4402a40f986820cf44748a4f1039036633b82e5118630b4337891f095a13bc26d8ae30f55034e6c0868e805b00cc162802c818b19dc6428cb6805b252401982c511be00cc16288ad005a031435483fa818b00cc16288ad00660b140168677085e0bec17c82e510ce0314448402d80660b14016407783561ea2039c7bd0f121d8460c8438805b00b401988df12ae0bf44e5402d80660b1449b802d11bd017e0d181f4805b00b445640558666057428c402d862a01dc01984c910a601cc4a084f908de106407f80f701da0be444880d9129e00b43ae877900aa10ec21c8515017e0d4c0b8891100be048a016c03301b2253c20c846f09f2202447d8927062a25cc0f287c3188635343488693167e15bc332866704a6230c0288115005a244425d8353189d01ce264807304ce11ec4888853024200ca039c4c910a601dc01982f91122036403980558976359c016c0d90cee045461681610f5601540ea80dd00d200b441283748173034c1ad8a070171031632888c280e7253c44884510992214c14d814f00e61cb43a1875d0ef205f407e80c5024203e2062c31517c6031462140fd89f6351207cc71f0f92253c44883150992214c4058809124e19dc100891106a6298421c80bf082e18a4348868f09ea218407e80d502e203e43d58c2d1acd03e602a81d51a7103561998519049a1c32039c29b129e053c4488451062a132442989730f862f8c62180730f061dec3be873312da1d1c0be80c509f605d418f80d511860d4c08a8910818b202447d8927020e03e436e86e10dbe1abc39f81ef03e21ae41728387030628c44618333022a02644888353073901ce4b98c4317c61f0c14d894f029e041c0628072829f034c1ad80b9130210fa062c97317c6053c6218891062a13244298809124e19dc10080ad018a05f43b382e50e32230c5018115185a06cc3d5805501ba34e40b885191a0a0576124870c80e7053c0f380ed08a2202447d892700e605740f88c9512a624442d18a3282bb01cc07c81ef05bd03860c183330132146205cc0d317d501de03b89cb006501de05c88de80e71aec35a86af0dc203e403b8073029e31d43328b32817302e401980e1094a132442981219ace045602f8677185a05843d581d500d2292c68f83bd025e03741b2802c81b3075c2fa80d881c3123405c8033022a19dc17d82e510a6230c61681610f5601540ea80dd01c104560eb85f505f6214c06cc0d91a3e14ec4fb40e1824234e206cc5a9185d02e644882f911bd00d613e8cbe806700cc453803311b200d4026c2fd129500d601a803311b20be44458d6d05f62132023c71d0f0e155a01ac949006700d40198209009a03644708047112e057405c84491556232205cc89711c2198421188d709f202e407081628173108c47087e90f6e0c1c43d8bfb01722322023c209008e225a07dc7cd0f9602263a586f70591011e104885d11ba07b406c88e10066013401a829b01f6011c46b808906220c74458815d08960d3417488db06e6112462e8bfb1996226c3d4404781f623740ae844b022a0d3446d81c50b1614bc2ab87850f121ef40238bfa82bb037c5fd41158c9a09ec2258367071a1e2c233816d18a903ee47088dd0846235c04480e1863a22c418888e10fd2317418d8309107902260448cf881b3082444b811501f601341048033006a0a6418e88b101c2192c0ae824301b235fa121c64b0892112c61184d709d2090c58440e1841200d4019804d01f6045414c831d11620a6c46b885d11ba07b417180bf01b203843d4833115060cbc387897304ca0cfe22982ba866319bc33b88db0a7a320450e85a5088a2df2171c20910ba23740f680350066013407d811505320c74458829b11ae112c1a682e311b60ba60e2858b0a5e155c3c2897312ea099415d8453165d0b8e22484d709d2))) (q (q (ReplayFast.packedGroup 6 0x11c418a829b068225442d289bf12aa163456681ed07021e6438e872117b211644b686f50dee17fc07682fb05f211a442a8905017e064c3208bc686830b8c0268875115e244c250891712861a841a08c3f12a90d0618a84711aa61e6219ec3c117c10b8e17e82e286672f94198c40d093a16c41d683b5023e0df45598bb481a71dcc4c787250f92034c15e431f893a2f9404f4317994e2292171c2df05c507de1a9841907020e7c3a2896d0f0e07da174c95d0ae90b8e026881701af0c0443b87e106062fb441c81ab0326035c15784d509ca09e458687a5044201a466b814502560a0216fc10716c90b264b08148855f06ac0a6814700d204b43d2429f825a09e40a3427b809e083213cc4d509ca09de5718671002109c659084e309a627bc6228c0884931a7412442558d3a16a42f3896b0abd035e06b8d50849b16d44e642498bce25ac4fb41f7958a29c20c0c52f0b162d22026c32d085e010c02688a6813704b404d8c91017a01b431f842d15c502462e78554809b0cb42178043115a0cb42178043009a22bc04880e182ba20e2048c32d026e07da026c32d085e010c456832d085e010c2618661005a205c0c0847d062a26ec27c88a517da0c0c41c83010cee1934026885901c20cb42178043009a2164261802d062a2fb433b8090809b0cb402642478bd616942b38a4d048a0096012837681ab26445154091812222bc33087790f061dec3e187330f721a3c677867b0bfa09b42e685b30c39024610088af0cc2205c23e84c3030226ec27c88a50c9a0c0c41c830110ee16cc14480910916035444e40e18b66196404840d5915e198440b847d098606044dd84fb0602227c3ef8519192a0ff412a8cef01aa09e43e787c7048e0924392896d0f720adc33d86310b9a10e430f834d06a6324c454409190ee0a2410081ab115e198440b8181137613e445284fb09ea227c3ef87e101c21de43c1877b12e61f0c39986c70f72145c3478cef0cf609342e682790122044408780bf01da34d41e287a481c30a241008661137613ec27a851907fa095467780e101aa09e43e787c704921c943dc82bd0cf603b42e6846508560f141a442558cc21cb439787c30f721a3c33d85fd13f103f61a9807380e619ea06ac0fd01a908ae56b83e715a6098c115424f8dd232920fcc4310ab107be41a88570d2e27742f786850cda19ac2778b62839f1a043378a1682db163c37c416b84c6183a0aec6970c2633ea080c66f01d502b634b81ef099e024e27785ed0d09010e01680431036234446587e711b21fa446a80cf012623845fd8c5d11920c1c08081b3055e02b418888df02ba236c0e281bb039621744ea88b702d6173411f82450f7601a4339812f05420b720b5c4c30cc211f45d1867b1736153c1ac87b70f7a1b9c3bd879f0ec2014c0b6841b083a05fc35786bb0d9e1d5c12a824f0b7905760d585a50bd6158431e86450a760b745f4812f0f520dc458440ad88fa238426182af03662fec4648c5d03560c1c06787e71196234446f815d10ba275445b814311b606ec0e5816b0b9a173c11f82450f7601a425587a9015a073a0b5c4c30cc211f43f388cb11a22ea45d1867b1736235c2a7835906a61edc3de86e70ef61f1c32688cf0f3e1d84029868f0d22122c20b841b083a05fc0b984f508c21aec35783890eae1b3c30088dc828722dc2d981ab0fd217ac5688561047e09144be81f90c86191410e87bb00d2022c0b5816f059e12e41a28143017905760d98c5d038a236c2d285eb14f22b4446e834d087e1d744b98acc820300b446c881b08fa23842618bfb119231741838661019e1f9c46588d119c205d446f85cd0e3a1dec3e3804d10ba2754080831102da07e446d85cf0baa090c190815c8487033c23e84c302ea1dec0bf8a7f0e2105764d8815d16b907e62d981d70ac222dc31e86450a7632ec58441018b66173433087e711961a3c3488a150bfa16ec27a88d70c3e0ff428c817f0202236c2ea8b1b04a61bea080c5b303561fa40eb8561116e08fc122897d0c86191429d8b09043a01a404584b9078e04040a18d3483471af458d875b1a2105b627d815118bd036610082c6812719dc021809301b1058e33b8093990201d2029c47d087e146408880930eea0e6420280530d961d6a091c5f5185d036602188de80eb07e4337866d0cd620ec5bb8c97161101563378680809b0804121404382c634940b1804d062a058c5fd805504f6060417280eb18ba06ac17c82fd1256203447f8d2708fa033c016804319c616cc14480d903660abc45b89b305be03bc1388cef00ea09e41238123049a092437d871d0e461c7c4b686ed0efe1f24088816d0d1e010400c84bb166618a410c86bb149e07fc0dd834d0ad2185203ac0cf08fa060417e85b3051206cc13889b301da328c4a180ef1256203447f8a3102221b9437489730efa0adc6ba81e7034613d410c827703961abc35d86ff00e909de3268951120a2b442b0801f06ee190c1d342718e5a1cc44b986e9056e04440fac1e70082086206cc2fd1256203406780d91405010e17c82fd1256203447f818108fa033c13b82c904e233bc396872f0e6225cc3e186e90222010c0fa896d16ba25940ba82b1098218ac14f868f0c061d4a164c0cf08fa060416482df81e226ca164c0cf08fa09dc17280eb03560bf4495880d11fe) (ReplayFast.packedGroup 6 0x3302054c02b0689015e02b88ad065a20c401682fd12ae0b9417d81551185015e02b82c500ae0fd406b80a9065a00b4080805707ea035c054832d005a10cc2188bdb17f502a61968433005a02a4455864b086102a6196802d086602a445781138d32137c218863516f902a62b4832d005a216421986610d4216944928431114a18dc31c8635062a07b419e811309a22c342ed89ed144622742c68381023217f430e85cb0c3602a412b8235052d04664cc868e822707b44ac8449113a04642c683810a4a13d44c187cf0f961c9437b82e881af015c162811300ae0fd406b832d005a10cc17d81011192317442a825f01be0c4c4d7411380ae0fd417e80d791520b14196802d01ae22bc2198d23065a00b434c885909be10cc0f681d902262294171889507861c8437b895b113a16c424f840d023e0ed2171c66f05c6259c1398332822719344d081131339035e16280d6886b1a8461f43f580ae0fd4000832d005a0bf4080893887eb0fd44514433894200b21cfc423134219345ff85a10161015e40b839f00ae20ca218c6a1135910b606d80e30f5910ae2f684ce880b33e4414409b8136100627583fb89b209da1fac00111590fa62ea855287a704b416780e9004e23921a5c87f150506be2e381af0a890586004801306950556196883110a6064c273888502c206ac056c18f0159054e3e1897302aa054c51582b881570efc05541438512050a1e8c46f157d0f2e2378d4c83472e440d140ab80fa02aa0a1c1d7028501461f98050878f0c741e8434386862c92138c69d04e1099e4d28266877b162c55143a787ca33da1cdc58d16a10e6601b8b3086fb01746bd43418b2e33d212fc489122d09561608cc484930cb46a1411d89be0472123c547120908ee21783ca842319bc1fa41f78bce32220ecc23b17c904861f18cec8207097c08140d397a20ae2056c14d00d21eaa000c04d015a0004069812104920e644558d230c9608ec1088c9c824302b400085ad02420764069832d19650766056800101a616b445581218fca351a069c001015a013421785690d4224941c780d30492179c12a81d912d60482069c569009a0004492838f015a0b140698a0503ee091c489849d049a300450082150c6e1d92123c2fd01a507de14d831505fa250c5408bb118a1034e2b480ad000216b42a3804d085e1a84492838f01a62dd4124825512d62a6c090c33d06ee127410a824c81a702b402680010ad224941c780d3113a12741268c01042a18dc3b28d4681a702b400088af060620e421783911a8e0a240eb82468003034c0268001020222a2069c04d0002040406941178bde34fa069c04d000202b40698117058a16cc5ff8817114a03cc070847f02f2032453a8a62822f1a6444e88ab093a2bea069c04d00021a64056842f0ad2034c2d98bff071e045c44e849d081a093460083ad0c6a27cc1be4117809a02b42d98bff0d3211fc45280f318a21dcc3b5872512da289c53180eb01920d02069c0ad058a205a000c00112a20bf44544001809a02b41628509000220cc08b841908e622bc0678315053604845408be7195a0bec38e85310735000617e81f7009a02b4455864b062a227c3ef8899074e19842d986a104022c14600865d114a22741c5846d083203cc1a980d315be13f418083bd0eba1e145318439018603342658679164a156465682a500010ef64b987c3057a1a3c0f385fd186507de1d38661015a16cc02686a1040214bc1e3864d11321f7c4528315083232b41808d47054a0a9c1de81f7169d0ef614487df113214bc2b48201085e22941c78419195a0a9415381f7113a10341d6824d0c4a17c41be41f788e6162434683bd03ed0f1e18a804d0d4202b43ef88990a5e0e9c33085b304022c14600865d114a227423684190d1a16241808cad03ee0a9415383bd808a00021d3c0ad058a0e7e17e881682430a6c18a812117cd0e6e4b6846882430a6c067847315020bec38e896d024102f62388a62815b02b402680bd02022162199c5cd120102b605e8185009a02b424e842f06660c7a1ccc101009902b602680bd0202013405e842f06b602b2198c5f315f102b6056833111390e4e00880091a110cc602680bd0d3222a419880eb06eb05746b9433186a6163c23f866f066220e40648bb30dce25b43c3843f13ea2d821b9c88119ce23d21b8c66b0cda211a1b2c3311aae0b8a056c04d017a0404056435b8d3216942f3892512d615842af802b06ee096e1e08d1d17c102b602680bd0d3210bc05684a104b616942f3865d12d622ea12dc0bd009a128447588ab113a013434c858d11520d4c12d88770bde2894342866b0cda138c58640ad809a02f434c80ad10220d6c17f881486b717bc512868509c6133a12dc52f04e607044918a3e82030b94080869905f60be412d4349981e3472171c877059a19bc69f81cf19b61794171434190720cc6273805485c7134c58640bd809a02f418f8331009a0b8c08b8451017a20cc43a842f122633f468e8ca712a90cc617188ae822f142448d8917128502f6171880f009a1a8421784a1122e22bc1a085b1081a0cc452d8be50c6e18ec31c83b5154a046c08b811f176a14a4257850705f232245bf8169112627b405e8bf48663128448b8331071e16c425086a118610d0602682e310ea22bc25089171286106435085091226)) (q (ReplayFast.packedGroup 6 0x178c0cf437d8bf22e621b9ccb71a150d9e498848712750d863b9876f0e4a1bdc15d862f0af10d1e27584d91a2d072e0e58ac88477130425e843704750d0e0d98a02862b12d42834303819231a2180c8810bf20dca17fc945121630ec43642fd8bba2c4a17dca4517ae2cb217cc9f30be627ea0b0ccdb0cfe16fc1e6816085d3106c21d416180220582172c85509ca252a147c40b051e10ca16fc3f104e10abe23984511a962d0c5aa415782a2055a0d2cc4917a2069436a4273931621aa138c3ef1856246212dc92504b506960d282ba824b0494057426589ea2b7a129c3d5136109265b58661125508ee1a18556842719b400841b184a61a3a0bcc0ff0686155c629855282ab19c4655402587c6009208cc7290ac104063358d1481ff12fc5ca40a588561a1202bc00b00061eb2026c0c501fe0134217867700ae13244334057818a0c5402b80ff009a0294080894901aa250424281191109040606281008233188431f8a3514e501360628937009a040613880ff872e031605280c501fe040432682e48203029406280ff091619342118d0300ae041c196810118ae046417e82fb10aa337c1b488c91a8e06ac1718347047609da08cc0a5018a122c07f8057020e040462b864d0846340c457830310720c0466f836910ee2fb40d582e307f60d1a080c0a505be16dc62680c481ff031432680a518020922062c0a5018a192c08082e501fd0356079847701a903fe02b80c5020205e412f8154818b0294080811900ae031418a869705ca18d44d182ff01fe35c2062c0a50202046417c8677036218d464280c5023a1a020d8c0a505f219dc24b82df0b6e099208cc057023205540bcc31502f2250c45780ff81e611dc07f417985fa0abc45241558882252a08cc0a50202125c1c782df0b6e04641b38d7d075a05e41b384970b6e197428f8215139e256208cc101014a125c1c782df0b6e10343508c01049a0df41d686370c7618e401c80590426085c10a83610c4a188c2df860f0bf6098c0d882e900dd04060008057020e24bc18a80f302aa04041398a0b01ab13e406a410182020462051c4970b56028a1bac69718210be624e84df17ee18fc335866d15ee111c1b08d0e85cf223c0d582770f390abe23b82ae81470d9c1d983ad0146018400e801b179d0b9634b8c3c84cb321432e4249865a0922127c0410f0e08d659d83b282f308544f440a582f222b46b380a5046a10bc0bc88ad0cee19bc1328891049e1882132c17905f222b211ac179046a013449b424f85f6219a06ac3f71502035460e4235814a09c40bcc057020e0294127826502f20b9c243839e82f302940c28265062a029402b837502f2230c17288a5174e229a0bcc235085e19bc34b826705fe35c4079820902f2213217fc83905fe277443b437584ca093c0528699092616cc32e86390c6a114a0bcc179018e26ca127c24f030a02921b2c945126230ec453424f86ca02941278057020e0994173c48711d61192132c0a504ca230c34b800105ce221c57f89dd096219ac35584ef15d50d960528697049e12240008375014a0d9424688c286eb108c52084df1352111a1b2c69902020d921b6c6970b4a192c4758a5f1476110c1b6866d16f9044e2498112849f0c540528057049e230c1728374891b0b94451446f8cd60472234c84b194e2142139c0011261093e132842f0cde2fdc11a869704ce336c33f8681168e177426b801100122d8c0098d19162a1cac02780f304e6093a132c32d0002228c021869904c911961c68c5688a71a642e8414b8bb2174c3ab40a5814a0e5a06cc1210899029602b80a501b2052c16f810708a60004232893888a7244c4a5848112860c5410488ae868b2e9c46143139286329c489414b81b202940a583450c6e0c4c6a34345800224e42498430829703640008939014a015c492834510e90366052805701b2052c16f810708a6119662b838d1962351a229c23508820bf4157c661114a0c5407984f9055e2852220c2fd114d08d611a890b046a11dc48441a78c96164c29c857b034e2ef42b0856308820aa42294463921624ec653894688a716fc32484358ce60db20a5c2fd02950c4e0eb87648297036416f814b17d90bae326899c82970c0c0a58d46852f03cc14b414b829620e216fc2df00ad0a5e4b981e505d50926021811881b30bf408c40a580ae055414b8435014a0924489894b0902041c18a82fb0412250c243842304ae0e342b48855101e10bc19682f918ba234c0d586fd05c5029621a829702aa036443a8d6709260cb417d885509c2203c62e831303560ba421387af01c6075403480a502990b8e1718448888b038c0a6443585fa0a5a219c5f10c490c4e18d831287eb036c0718014852f0a5c45743459226250c653825f12a90cce090844e849f093c08742eb98b22a0214bc15500ae041c1758303118603641998487084619346818d47107206ac12b838d152634dc536829718510cce181889d114a21646a3883908f20c54079814b114e13e467c82af87ee264460e414b83561f8424984e105d2109c18d87a501c6075403482af014b052c0528ad881b3015c083832d01b10c4e0d582e989c226bc171c447052f2bdc06d834484bf124c21a4257890e19344c34235890211e449d4155865a04640008d24823f10242f88b828233000445140d78a76) (ReplayFast.packedGroup 6 0x10c163801b0059010e4e285b3112e206c05086550086233c05a8c01092e235c46c88d5019e29bc031807514060a2447081b3008a07d42b54043912e0c6c02188db01ba2fea021c8970636010c46b89c50b66028440d88c900ee1424249811511a901de4708391094e01dc5fd4197809605fc0874077860e01da021c9c50b6602840218896822b2bb408a418b818e2e7205ac5b1091602d20b7c58f170a1e1c4b6816d1652030c11d4163819a23f20a8c40704b9050e2c6827a823f1b6439282ba808712242438042816b028400d80b482371a243cf401b912e006c04d87e900ea23245fd80630356064c14f87a900d205340a284e509aa04ac58487bb0502339205ac02d0143026c00d881b0142233c05a88d9090230fc32e88dd0c72193446b80f309f20e04653842b10ba1dcc0f286c7112e010c22484bb0236238427681d1173a20f208dc09b0cc231c41448062822b0a6c1a9847f019e1f9c4688419017a03cc5dd875d0ece012c4b986c719e20aec085815704a2061a05ac5090142233c40d809b00361f9c4688c4d187e197446b88dd0c7211e40798897053602d446a80cf18a223e43b981f30d8e1c94086810b19e201d4576804b02a2061a05ac9a7135e2fea050c09b0036028420680b5187a076418f8639076a112410b8a8a822714bc2c58c8f0eb102d646a881b013602d42398c1111ad02d6050889711aa206c067840d03b231341da83ad11ae01041a680f308322eea050c8970136010c60888d7058e028403a88e08143206c46c8309174e0c1c41e88b100ef21ec4ea839e808b11f406780f3177230d200dc01b112d00d6050807f082231b200dc035119e16c4089801b1036046c02287b1139a00b2022c09b006a233c2d881130cb9006e01a88cf013630440228107022600d4467801b01361fa4206811500ee03a407380b50166018c13c852b0a46065c0c5831513f9045604d80751191044e01a88cf0916235c251881b0136125c46a849d11b211b405f8c7708322a245d588e109762c2a01ac035112d03de12b8487187e0e3201ac035008b01dc0214035817e026c01a88db008a0b14250889710ba02dc61f88dc816f2a0c38a896f0d86163c0e2852f065e28341ca8556808b0e4400d8035008a0dec04d889701d2039c05b80b5016601d4464806304f2047c13b8673197a12e4170816f043a0ca203bc01b013601d44648bfb00c6036c03b4063813601d462e4045806a236c12f88dd0b12124c0ec804510360e4400d809b04ae235c2428c650b66079c32e88970c7218d4229806305123172031c063043100d601a88d50926011408984310c6e1d942464035885e00d4162889701ce037604d807518ba050c464403590ba249446b8471083210bc0ec85a50722006c05f809b0fce2344465889713a60a6c46e83810b1a329c0f68459103603dc250843106b618dc47788e104b606cc330811914061c1c2f585db0e1e1c5c43d8b090f3e1b141378275095614d4129401b804e00a40b1801b11b60684246401b912e006c014811511b2085446781630042009c3f48c5d11922fec06e80e31036235461d885d078a22dc01a85df001204bc0f14215893a085218dc075112d08562d88bdc822b0454470816382c6225a08ac677022a23540718bfb112d04562178509022906862d28ad081371a8404d81158086225a04dc897093e1a84016869711922fec0d5809b042a1ea40348397034200241b784eb0be20fac3fa844d029a102c31f8114834331bc350802d1036127c34b88c917f606ac04d87a90636233c54985df11ba0e341e28c570342217218dc7e9092e0da4211831b11ae12b618880d4873f06ac04d8215073e1ea2252c53d0ec90f1611689d507890696261866109f2106406a80f30d822b7c191832102fe1dcc3b586cf0e4a25b45d280cd0349127e34b848d98ba225a114c22905c110d63388434890b217440d86a1063e30fc4678ca711b9119633185cf0cf510ee653892e886706ac40a442b89f2116a164c2c90d010d2635289bf09260d22164c4d71a5903f62eb80fc849b088413f8240846f22cc10e8cd0842b06ac04d80e30f51078e26a82c883bf03245ce41d1819e031c46a84ed1079068665388d681cb125c05187b114b1011644b843b004e01140ef81e118b603945fd81ab1191039633b842b005a03942198464808b237c16285b3112e10ec46d80bf0366206c02288d90926313412f81d911ae237410a80f31406093438788cf12e6079423c83810b1233c422d868b1849011621d8027008a003c11b81e2808b206c44b802703661ea40d081d1035221ec0228307190101162d980bf14061c3c38b897303ca1bb402288d70c9a2b1a022c29b017e1f9c46888cb08ee13e40798cf108ae289c15d810b021a0c441288323084222c40bf8ca90d7230f43588045119d10ee46f81850875098634282610d01119627689a30d0a09863368ce6845318f429d8229044e098416e4441890e0e2a11bc897004e07443d480b3016a036c5fd883b0cde0b8411b868309ae13a43dd443b912e009c5fd8c5d01b6074c3d44437890e30a2219cc8111bd10ae34e84df161510964f5867e8137036c04d43fb809a224434d887a826b109c2128134841f071410743f789ae2d8a1cfc1d500d20f1445b83970bbe002204dc2ab01350e5e26c8c12833f))))) (q (q (q (ReplayFast.packedGroup 6 0x15c3fe8133801a002c00187b3009a1fa440582c10fb21f84101813e816f0034001800b022a002c04083bf03fa02dc1ee83e510161a9429581990266000c00687970a46141c3268d030c8e18fc19b87e105ba0bbc45a421783fa02dc1ee83e1101600fc01c849d075d07f605b83dd07c2202c01f803903fa1fbc2d883b08413202c01f803d0c9634aa0fec80b00f6020c0408209138602dc1f283e1086e1ff40fe8107001a000c0058015078200fc01e81ad0bd217c43ec8217044e201c32585990b0203545d3863d0c8a0c4416d8aa0841307f405b81ad0bd21f644028c3b0fc1080e1c8880b007e080465389d3100d07f63e8815182b20b0c40540b78782202c01f80390fd61fcc017800d0006002c05b8587035a1f640a887ef080e080c24584a30762125c24e87fd00ae0f7c3d98015009a31ec0d281fd101d06b600680030016082408a41518b0e202c01f803d0b1a163c40388050c962fca05bc80b0106020403d800d0006002c0268c7b016e270c0d681510fde01343f4880b058601343f482090fb2001c0f6880b001600340018c7b007e015c10b8c65067a16943fe86370cba120c62b41ad901601ec0418081016e270c02687e904121f64005800d000631ec1e0803f007a192c53e85990b0230fc16187ef0c7a190c322853908da121c02b804f100a1ff43f080f3044618941ed83d9035a1132111c7e101060034001800b051a0cd43ee822705b60bb445a40b7809a1fa410487d90016202c006800318f600fc01e8039016e201c32585990b0214e461f880508da0b0c02b87e118762d6c3f7834d080e0ec205bc00b10160034001804d18f61fa41e080830ad2183c0a887ef0fc202dc06782c30fa102de10487d903da202c05b8223164e20120a8c3c10b620542111c29b04da0a343ee81bd0e0d085e1c8880b007e003402b8257194e1ff2104c2c11015080e405803f007216c41da41fd8d0219b434285ed079907d625f82e883e7136427583cc83c7013c4bd41d181962faa0acc00d0016000c08a413f9876201208ac04d0f51001e02688dd04f2001c4a940e784d2183a003c00701ce21c2003c1d1027e25544178007128e22ac40381e306120bc41838cb3126a2144462888f0332045405984e509aa34341738221049a09fc2f1833b047a25344f1801d02b224a2059c14d0166047a0e8c007128e1a940e8413f83a2001c4a38699027e24d426f81f2827f001c4a3813f05820c7a09fc007128e1a6448788ab105e0b044388c3b129a001c4a3821703e504560d588070229039e02682c111b902ce0738139016604ac09f80e914aa009c56c833a827304e411b41f391561a0402a868503ea23142fc82ed111d00b6161802c80e319bc34d8680800f013446e81f31156001c462807105de2142038c07112aa024c0fa82030d0101c6455800705e22312003c8ab04ee0944438804d11ba0a7c003890f00e207f45e2888f12a60b0c4178c3b126a2694183895483fb013446e8279062209444388007121e0e3413b8547115620bc1658481187624d412b8209127d01c6403804d11ba0a7c1288871000e243c45582770672064419b88b3031220bc61d8935134a25540fe8307111e08dc10e812f02760f3c6864007809a2374128880704b60b144f18007050601c40fec671198e182c11182a903f901c602688dd100e094414f825b058a278c00382830676254c2d8823b00e2189430e840704c6343409782d880e3255414f82770a8e013446e880700e217ec686812f046d01c645585f1060e223a003c04d11ba201c128829f04b60b144f188b3011620045e2812b103e0bdc113800f000e01c40748c3d12a50bde02688dd053e201c128825b058a278c045812b103e22cc5e2888f100220bc455827710e207142e182cb042230f44aa89350cc2175c67042c580fe0a5420882cb0b6231b214fc85111560c241828955022e223a11dc66f04760152101c67f09b6080a128c04d04a22372144c401028d09de4a6804d11ba22ac14489550bce1a7c13b8d3f10a20bbc4624289809a2374455880706120c1c1788851111e23140d58289022b019c034806d13c61e7408a8be88513201c46e85eb051a0934120816b12a631fc593427b916608dc10e813b0481096e026825a84f30b0c4a942778bce1a7c64b81f50cfd096e4a982c311b9094e27685e70d3e1a12128c2c112a508ee26d84ef040619fa028c6070f4613dc27d80510776131c28c817f0d79085e27184d303ea326c6864215870a0e6439d81eb160d080e2ee8d0c83eb19b43358d0c83e71a8c4a941e392aa0c1c18482f11966223c42888c5033213840d581d90f3a036c14f41d980d211120e8c04d11b9047e11b8148822b19cc3388d0c81bb1a7c33f407983da1b5a02fc53914a1006607980cf05361d743b3897303ca1c643638cf105762aa4158810d0216055c1288baf0032023c364807907021c0402f40b596420dcc3358ae081431e1c36a83570135022627c872101121c8a04dc421083e2f4c1a883e880ef01dc5678d1a80ef22bc17b883880eb02fc063864b0d3629f403a867700ee19fc340815f0a7e16fc2c240778cee18fc335837102be26aa03ac4ed13461a1431f866d0cd61134420800906f1018e00d88de80bf080c02f401b8136006a022c52f03da047a021c52f06a6163c4918a0c8037) (q (ReplayFast.packedGroup 6 0xec4126400d84c221b400a8945001a242c0fe8949114e0e6c0768215194e20ac1618cf2842b00b4217893b06ce0baa006c945001a252201ec02d04d6005418482f1109a0854460400d8a5e0984436858b002a00b461e8c11114e18e4330804d1276071446c825905860a6c0f680bf10560034079834d007902ae055823c805b25240168015045e230417888a6845f09ac02688d9051a0b4c4268281129208bc13589311056013446c828d04c221b40bb80b7114e0cec14380cf062225141a5827e845f09ac16989311056013446c828d109a098443680150cee25240bb88a7019e0a8416a88c105020cec188825f159a2a9c38e80e712ca18741178d4e85ab229c178801485a7229c1848014854309842d885a505fd0a1e14685eb04460c541b886250752262213ec28704fa015a144c12d05110a061358237041217c42ef865684c3013413088d884d709ac4534115844a045213fc82b19e224ec18d890b01ee0d9213dc177129109ae00a830711150986160894884bf213403a8067035606540a6811f1ade0fd41e942598a5e0a6c0f68a83065e1c3c4b9833f0f3d05de0268c6e802b229c00a89488223044408681771509095634f85ef195e11bc33f421583560fd2109c07505b904761548c0c802b252c00a8931023a00044f5411d802a24c40008015129612644a28213039224c424c88d9058620ac08e890b019e25143ff88f1058208bc14d886d0e1e25cc0f283751276282c20c80f3150202e458e858315520c8c0f680490429084e498849911b20b0c415811d1216033c4a282c110da08bc1ba87170d8a20ac49887ff123a24ec505841906322eac25d81ce823b23641c882c105fd00564a5804d18f2013446c8255023a01c4075801505da222a00ac26115fa294c34080150bf2084a12ac66b18c6268c445830510990936161882a845f236416088a7150621b2025c04b1519082e0f6852f0536033c58e8a03065e1c1c07980f10e1e1c541c189750d861d045818a1100921af20d8c20b045e083202dc00f043e06ac02d40b383621bea001c003016504e60018138846f000c13d411f8006047a11ac0030499082600182368153000c05441f380060b8a0d6c0031ad5056600188b282a3000c150413380062952091c00313cd045600183c88157000c13f408b80062002041c00313fd0206001828080f7000c3a740758006278a02bc0030115011e12c81fa807f088c14f856280770e0c135403989da268c5bd8684805f000c1ed83e500d204ac09e8a5518c209144b1821d05ae0b54055808a801b125c225400b818e2ff2003c2d308cd000e0d6880b001a000c005802f000e1cac02687a900721a8c1ab40398006003400587a500060034005804d0f52202c161829b00060034005877703da00bc40580070e56125c01d87a1007e00e43d680a301e61e0415d852f0b16071438e87870b6208d201ec0470575001e006800b0006202c02687a9000e0b0c3d64007801a002c001804d0f52015c3d7802f00f600ec3d0880b0eee00fc01e804f194e03cc1b680070f4a01d42c1405780160034001802f00761e84405877702b2005402b8081007e00f428281510f5a329c5d38279070a230c1e687a506121e5c0f98d3a8077202c01f803b090e0baa03dc00d0006002c0ac8015101600fc01d846d08ea0bac3d0402f80060034005802f022a1a8c405402f90160034001800b005e1eb41618114805f00340058003005e1e8403d80830102270c3bb880b007e00e43d281230f0230ec395848b0b622762091c00b0006003440580810f4a00bc3d0864d0eee056401f803b16560e54091865b0851048e006800300161e844058b2b0e56013c03d80830102270c0678159002a11f40918bf90f5d048e00680030016202c595872b00f6020c04089c302b200542618133036606f40918770826728340ba87048247000c02b880b16560ddc0d0402f801a002c001807b010602044e18159002a11f43bb880b0fe600bc20c81330e561e9460b829b019e1e0400c8a6f0b562a2466a82b10f5e12ec0d981bd02461dc20acc1ad1016020c040807b007e0034001800b0eee056416187ad04aa1cac104878104be1e8412b89c318761e9212fc00d0006002c0ac803f1016095439582c30f5a1ddc653825f026508260068003001600fc40582550e560b0c3d68777124a0d2465387a0800f2014104800681cf15a4073416b8ad205aa0d7c569035d00d62b4803480eb01d400343498692001a02fc05f000d0be617c8006876315a423143af8ad211a20d3c1a7000d0db61b68006874b28ec003439f987e001a12fc25f000d0e6657d8006840b081400343979a3a001a1cac9d3000d0e3e6a0800686830d04003438d9526001a1c4c3a5000d0e16635800686f723cc003425d8ad209721b9caef000d0dc64fd800686df231c003435b94f2001a1abca7d000d0cf652f8006866b15a419e4329977a001a18fcb3d000d0c6e5a28006862b26fc00342f78712001a174c60d000d0b9e3048006858b1504003429f8b26001a141c64f000d09e6325800684ef167400342698b36001a0ffc56903fd098e2bf800684b715f400342518b02001a11dc5690a89088e29c8006842f15a41c742038ad2183a0fec569071904fe2c88006816f16640034057842e1fbc0fe880b001a02dc25084930912) (ReplayFast.packedGroup 6 0x241c1ca892f009e24cc07981c50b1e160c06380c10196212413389390cc2102c0f381e904a21abc29680910e3a1b9c3828a81021e083c04a83d281231e1c04880a088170a6c4dc8a1086db0db4566440983da0a8c0f189b7056d100621d890687eb044c163800c87e717c42ef86aa80bb017410c434b865a0d2c1848939070a344a1a5c30918f90b9e01e8135071506a611182e701ae28e42ed86710b960e340ee81a901510bae25b82ea831b08bc0ce818d0695061e0ce82950675023e0478186870b06141c243f18586205a062c0c50035044602688de80030004088420b8002082a028c00100a1069600081a48137000404d401980020062050c001014105be000816e82f300040bc414b8002052a1f7c00112d100c6000803086a300041a843ed80021aca1f5c00116710f960008bc0830f00040c343e180021b421eec00117150d76000835c87a7000457943cf800226c21e6c0010d6d0f2600086bc878f000436743c5800227921ddc0010d710ee60008a768763000454243a199fe24da1c2ca73115a179c33788c305de214c18f8c968707098416a41dd800a003c0ee437b82b205321afc69f06bd0db64db81e286cf0f0c15d8add10310d9618f80b48007000c5e2806700e90d86026887a85af098412f82d686bf093434240018002227a1a5c05700f60d261748622868f27240cd82d48417162c10541e38b1a078a025c4810095065e2408196867f136469d4077859a01da18fc69f00590c6628484a885ff142425342fb8a121052175c5090a050b8e2848504801b149c00642df8a4a003216bc52300190b56295800c833b0674006418d831a0032169c4ff00190b1e26a800c8543134c006419b8336003214ec48300190a1e28e800c85031484006427f8826003213dc40d001909c628d800c84d7140400642618812003212fc4dd00190966272800c849b138c006424989c200320c9c193001908f6273800c845f1a9c0064215892a00320edc4df00190666250800c82cf1a7400641578d4a003209ac48900190476249800c8227066400640a78d32003204fc4910019017e1738a3c80530a0c17b825080030004493401f83ae017a000c0a70226219409a882300020a6c08e890302ae24540678c3b1242088c14f8349001a027c3a687190d8e0ac43778c15036606f44228171063e158c1bd88830052007c2fa84f0813f0004089811d10ca04d4411890302ae245461d8921053e11fc027809f07de0fb41ce834d050e0cf444183071255055e0ab8919013e0004243839e82af04d4411811310ca0474481804f0536239c1dc87f107e20fbc1f6847901e6116c3b9876f0d8e1c9437a810d05760e741d080cf0182032c0f4858f0e720d7a08ec09f026a208c0898865000209e41f883ef06ae2454067831b123204742398c2b001a1dcc52d87191506248208ec135104611f4067829b0226219448c82df01e629bc3b982b10d8e1c945d7409f8d4600b201ec49d001900060ab802d007a0034411800107e20fcc1f783ed013e219408e89030902163402783a10e861f0c149411d807a027c0068927023a208c0b3847703b5059e432882303da059c0edcb591231059e1f883f307de03cc1b0845a813f0b04493403d807a249c35280a6807b000433b892707e60fbc053803d160a0b042c3886503da15dc3ca87c9049100f616088231232085c4328ca7013e240a000c92712560004236803d03fa240c0ab8823090211fc23c800d122a246432684230162268201ec03d02af249c09ac2c3014f0134468403d8002249c4958823007a1a6408e8b01009a246446884730582245443280e5014e248208ec5b1124d00f600089271256003423b837512310006495803d122a000443289270227013416088d080030fc408982710ed625b43b9871912321064493800111a21a6c1618823019e335425d807111720a7417682b11106071434285f51241044e493811d0226249c1f7869b05862cac4118921019e0cba08ec92707e60fbc1f689030b1a04741618823009e0e843a1897503da15da08ec9270227000446840a78536249c1f983ef02260bec2e6831d0422230a01ec92b007a003426f892707e20134468807111720f1c0f682c110c900f6493892b026a1de43e180a7026a1de44ba81e50976249c4958509023a0fc41f983ef07da26f401686270c5200f422a858712322c0416181fd18ad04d609a892a814f00b45b58071014d04d61f883ed0a26249c08e84bb00aa22e41768aff1105047634d802c814f19a445c403d87de0fcc2b8403386ae110432e402d809a018a00ac15718e5003600a8945001a00b4217826110da09ac4a48177016e0d5c453839f121611b41b3849b1056013c0798583058e031c146884d0066056417480a6806700b40068949016e09e40bb8357073e121c1c583a5093620ac453842f06ce03cc485826110da013c00a894508da160c063884d068e09ac163828d00662f140a6814704be04840b38135089900ce01e88a6802b00cc135800d0bd60d6c00a88a703b6047417888c0806700b4135800d0bd604fc1b88033086a0b544604033805a09ac00685eb06b6074c09f83710152109c111864904f22522006c27b001a00cc4a4893b005a10bc1b3864d135900ce006802d04c2252410a80e5058600ca10ac45112920984436804d11b2))) (q (q (ReplayFast.packedGroup 6 0x21f4027858f07e609e405b83a5009a0c2443d88370816160c5d380d503ce032c06088c30646098c12883ed05d20b14046822701150fce65383b4876f22441da81070c9a304424389ad01ed0e3e00c8c348697069c18a433183da2a4214fc29f06e1092e1b0824b10ed0be65d388788497224416082f9106e0ed4125888d0cee0edc0c688570662222460b888709da2e9c0e7433190ae223433b83b711220ed40838331110230ec07b888686630dd444842f9876a092c4468891031a031c17c885715061c5c3768c07031622041ba888885f30b04448424b91220b0443b83b5112219dc1db8331106e063408387db018e092c072834b165611f4262888900322eaa125c85707e60ed406383850cee0edc448818d10fa220460386e50dd625cc36186f504960c5417c838516fa0e3c221833c84971204027829b0a8e16340f68acd141a30840a1824b036606dc0e183b1191a2dcc56143f38b4a2242198c3850cfe1a0426d85e106610f9600c83f8831b22441b08157031a222432681350cba22441b08157111204d416088570c9a26b405b85b103fa22044448391111a0ed4083889104ae21dc61d8886831b22441b0818d07330b0442b418d88a222441b08157076a041c100818d111a16941cb8881007a09ec1f98398872f08042288391194e0c5408e8396831b21dc448836102ae0ed41f2818d1876329c443827907ef047432e418d87ca1144448836102ae0ed43ed8881007a09ec1fb8357031a221c16a80cf083211cc00c8c3687ef220410083b5020e0fce10b803487cb0ed444880b70b62329c44043b5876a20521dbc3fb11250eae1d58890876b224402682c310f50ece44882c106c10eb601e839887571a8c1b0439b953a04621b5c7170e2a1b144b78b6083e709240f9434f869e0f3a19bc52f0b122cda03dc07b028d027e04f827b05a90c9e178883281eb108407a8456825720644088433085901ee095807a863f2dd406e4021828e00840a442b583ce0ad45f78262856718c4159845685cf17741fb410b863e045a047c10b011e043215bc1c30196280a01dc0f301e20eec1d8873d0075034e5e880d3056e03bc0f486ae82630aac109813100ad09be5c983ec827b04f4104426782a2084a12dc47d0986033c670862b125a2a1a107c1c7162d080e14f822304b506fe1888acc82370b9c01e8394822b157c1ec861a820701d416d40d783120c9c19d407f8dee0ef2028c04d11a901060058936803b07b402781e3028606d40df826f04ea0ec2005c6a311460b0c160882710d20a6c02881ed00161c3c38a89730d8625bc56682bb064203cc497801d110e0a346088907009e16340f18a11036624cc2d285eb01ae18740b5823e803b193447483e5120e122c65a8b2b177e24ca005c2c110d201440f688a305360b0c41386a3020600742368041091624bc07982bb0e461bb4005884900fe221c1768307117a099c49c407f91460b04434805102060074020848b125e13e414d81ed0586209c07982bb0e421bdc38f87c90d46196c03f85fd0e3a1e1c146861d0b9a17ac3ac893280ff0ef41498933030a24e2020c01d0cb6040c02882c110d2228c3518907008206cc0de81c5110e24cc146819f13122b442f58c050c3a0f64101807f05f50106081805111460b0443482c3104e1a8c0f1836d0e120c4418e86ed117a301c424826712720c1c443828d066d0076081805111460a6c16088690586209c351801d135a24cc29781c50082241c0fe8ca703c60db41cd892f0e0603b44ba8467077a105c08d40418d46040c507801d858221a402881ed0586209c45186a30c6e1ec4329864d125e03cc6538907006a104408a83b30082018400e85631266162c20541158d460b0c16080510f62194c41388690c9a24bc6538907006a13e407988a308ee0a6c0f682bb0e461d2c22b862d0e3a1e1c1a683ab022a0dac60f8932822b01441618827058221a4326892f194e241c35187b10ca600d420380f308ee228c14d81ed05761c8c376800b10921c7c3e486350c76276408a8cf917f224e208ac311063a22f465e8be905b60454355410380a20b0443482c3104e1a8c10781030f62194c326892f194e241c1c4c27b006b0eb41da80351435083e01e81350801040e02882c110d20b0c41388a30d4626b44998a83018e2124089810306220c7419d8bc5117a09b44438c47060e1734108893882070714566836d0e42241c2d8827b076d025609a865c80a3014416688a31a5202dc3518095110e0a344ee85ef195e19ac336862507b61aaa04ac05105da228a028c8a30d4622f402889390cde27741338887060a2122028c20f012a22f405b82790586209c16088a30d46014449981a904460c2442483f3154a2cac355892f025e03541888cbd05b20aa40a8810306d60e242af85eb0b890fce02889330446228c05b86a313120c1c4434051917a228c35183070612221c424828d00a20cde5e28237041204bc1f94051917a228c04a8307110e0e341618827058221a418488490cc2083c23680b70d461fdc474831100ea0cdc033828f00061aac25d84b3028a02fc541870f0e2e1c4c4b987c30efe1ef437d89830d1e11940f58050841f02dc13c8c66812b22f405b827911460b0416188270d46025432e40a182260cea04ac0b704f20a6c43487f711d211b401e82e7026a) (ReplayFast.packedGroup 6 0x4541ef83e301d20ba41bd41cf809e1c0c3ae87b702c619ec2e685d30bb208c41198371040e0d340f482b683330e141024197820e216404b80e100fe0e442288ca707160bfc0d38ba71129025e0268897030201fc4d6839f0582193442c82c3012e2292070c04d112e060403f80e1135a0b043268859058622941cb881681c3013444b818100fe066409a8817114a0e5c1754097994e205a006c181009a225c175809700fe11fc46188990fbe0384373800d02de07040308117009722bc261838e801b1f7c44c807f012e0384374877d0dd61bd436186e70f721b944ba804f040211fc2178391115216940068403009616341ca837f073a0d341b8833d0b9a22bc3308129898619ea025c2010722012c1bf83950ff207b44bf81430d1635d2006c8a90fbe226403f809701c21b9c4b686e50f86230c00688a50c9a11fc0e7812906aa058c66684bb00aa22ba094c7df1132230c00688a50c9a025c03f80e10dca1f0c45481cf0dce25b4374847f009a225c0948197083a2a24457866f063d04a615c82bd07d6034c15382a503d60f845a08b5d0d621bc409441cf819a030c0cb82b9057a1fe431581e707da080c27d8c38832f0c8c1e983ed160d0386027847f032e04345c980cd01860fb415e82f30575025e461800d114a193403f847f009a225c0ab81350cba0b042c38859009e025c41c80c9021a1b9c05e89ad115102f63c3896d009a225c0ab807f08fe22643ef8353170a2d5c64f81c10452073c457409780fe013444b800d114a0b0442c813502ae19340ef88af135a22a40bc803180fe013c23f88990fbe0e3c1d986e7021e0e7c04b8030801b01fc23f842f0722013444b845108320e2c07080bd08ae314427a82c1072a2164454804f06a62eec0648839001a22bc0efc23d00e100360268897085e01fc1c884510716055c160839510b2013c20c847f11520d4c5dd80c91072044c06180cd0b1e09e444c87df06d21d8c05b86f5074a0e8c1fe800d07ea096458640bd809a225c070815700fe11fc44c87df0ee61dac363896d017a22bc181883902260b0442c804f072e043445480cd0186163c1b440bd809a225c0ab807f1a7e01c4150823d169620e445480c90179038644c87df09f2069456f88af0ee61b1c0ef80e080ff0ed4457807f113a125c451848b114a106401e84f9070e205c56f876b12da2d0407043b580fe227424588a5092e228c1c38817007a22643ef81a4871f163c23f835312da1e1c5c2838e8767013c2c7847f06a62eb41d1874512da1e1c5c2822882f3013c2c7847f06a622643ef84bb0996133441c811305aa0ff41d1874512da1e1c5c28229170205e21d5c04f0b1e11fc1a988990fbe1d0c1cc83a3097613341fe883902260b521ccc58f08fe0d4c3ae878502c60e3e1148438870f2274251807e86d30d4c20c84390976132c0bc87850f1a07943a48457074613d41fe800c8343068403041238b1a0a5452486250bfa0ff45d683a30c5a048c3a14361851a01820e7c0611186073c33782a1049a318c58642eb858221620c0c6a303010a3e02682c3112d02060408cd680ff01fc0c0c04d112d028e147806080ff22743518a0f0d460b0442c82c3102e16c444c87df0c6a193413c87b1114a00d407983fd04f611dc27c82eb00fe22a407280a311461dcc3638725199200c203fc8990fbe0be4390818100fd0be62c584f908ee03cc0f682bb0ff20acc3b986c70e16332410782f397a20f4a0c0c5ff0b1613e423b80f303da22643ef871d0e421c8c38f87870d861bb43a5877f0f92083c6648adf08ae03d4451841f03020c8c1e983cf0d5e144c1eb853683031a8c4c188af13ba268c030883903020bcc2e68d3f11850bae40b80f310b20c8430287f90e421c8c37b874b077a028c454403183da0aec3fc82a506420c8c1e980311895028e40b80a315be228a162c04f08fe163c1a9839111321f7c452838b083203cc1288bbb03ce033406182bd0e3a25b43c38439099605e207ec66108f6130c0e080fc8073236c4998951109e1a7c01c42b7887210740b9c41b07dd056e0ad893702b6002c46a415b80c6056c276869f161d056e03184ed06ca01c407582ed00c1054e0b9832302a5026e316809a82a703c40a984fb02b50a660b482ea84971cf41c342298c5a10741f48178844f0a9c14c418d87a60f72091c1ed0f21023611781130492027a030c3ab11220d841cc8061076a21dc067818d0496224c261847d06c2224443e87db0536022c4448c111102013c0468cd302c6048c0d981750e221c74382817102fe05cc1ee83ed044b0c445b78206824722441da887700c21f6c0c6824b1126022c4448c11110230ec44685a508fa033c0468ccd069a28e42b38563136a17a431e864515f20bd418488c3106e04bc114408d876a22443ed818d0496224c0308877011622246088881009e0a6c067847d10fa1d743b389730e321b1c15b82b1163204340db83dd06420ec2045c47d071d01864438877076a0edc44480f30766215c030808b111a22441db8061071622041d98857111206341da8ca7062a069c17c4061876a0ecc1db88891122092c449818d020e30f42d8849706ae18ec31c86350f620c2401a8837174e0354203841106d2230c1888061197a0b6c5f48123044a2be2045c3b7071622040c683b5111211dc448824b1126)) (q (ReplayFast.packedGroup 6 0x203400080f30b06009c20580cb01823324137404382ae0474089824905be276c2838169028d00ae2438939091e20cc02688e10cb623fc40682cd08da000467e80cf005605c460a86e50dce259450181bd00c200c442a8043024a0822015c4871272123c419865b0002033c67e804f0402122c236804b005606f425d84c51406215438b87150dda1d243618a5703c614441ca837f08be11741ce84b9069a07dc1b8404b800220cc67e8939009a238416680610062215402584bb0005012e030829b019e013c02688e111fe203401980430e1e1c5c4b986ed0d8a2c640b183dd06222f12021c0cf009a0c3c5014033819e05f40778bb88063033c60384c50dce25b40ba843f03660d3412385668057013447088ff009e000414d80cf037a0ac40ba87170e3a1b9c38286c5021a2c640b183c5044a0f72011c1d700c1007600e824d05c900765bf823d108d0036456800191321f7c026889700fe060400e88a900020e7c160846d10b20b0c40b804f004600ac4528135169a20e400680f1006200cc1a9858f0e3a1d141e1810513c2323403c4031809a225c0c0800105822164011807f003a22a41618817073e00ac4528135169a20e4027846d11321f7c0ae88af098603f41c7830d0e8a1c9c12589e0801b013444b818100020b0442c802300fe007445482c3102e0e7c01588a5026a2d3441c846d11321f7c018800d0e3a00ce0ae804a8063013c51388f70e3a1c8406680c302de1bd40dc81cd13c100ae03f801d1152008c1a9804d112e060400082c110b20b0c40b804f016e0e7c236827908a203cc20c8bbb019220e4015866905460c74656852d058a0574457402b830200041cf804d112e0b0c03f8391004610bc22882ff102e007445482c110b2013c079846d06a610645dd80c91072044c06180cd0b1e22643ef88c3001a077c38e88af12da0da2011c07f009a225c0c08001058221641618817009e02dc1cf846d04f2007445487df114604740198487074a229427c80f30046009c086810f017e05c40bd88391a6e03545d38311118601ec19d40278382163c37286e70dd607943c386c301ea115c0da862d083e103c1a88556804706040268897000202dc1618817073e121c45280f3023a13e403f82c110b2013c23680610046043c372897303ca1f0c5138c1d11860acc08b82bb115e0ad42fe8292804701840c08001073e121c452811d009a225c161881702e212b45e24001803a060403f8391004616cc42c828f102e000445180f7062d000601185b310b20074454802703820002013c07f003a22a41478817004616cc42c804f0085000601185b310b2007445481b9038e00ac147881701920074454807f08fe008c2d98859009e0e440fe88990cb6194c65388a5004e043400080ed0c0a119c1de84170d7d009e013828f102e008c2d9885900fe007445485890dca1b9c4b9899b017900ae026889700c20a3400e88a9004e01fc01185b310b20a3c40b804f0b12060444c87df1072044c0ae833b115e196c18881ed075605e44b9897507660e3c018895f01a61c140788605041a02641e3402780fe008c2d98859051e205c027801d115214bc2c48181072222643ef8027114a196c07b88a3169a010c41c81b9038e057445784c307320ecc4b98975080600c44c686050761009e1478027102d008e011828f102d008e0c0804d112e01fc01580950046229204ac64d012900ae0838181009a225c00e88a90a5e01fc2c4839111321f7c01388a501ee0b044518859169a013c41c804303820184146815d115e130c1cc83b312ea0ff455e898c804f013444b807f0047329c175401d809a225c160804d112e0fc442c809701c216940c0807f072222640cb88a50c9a121c451802303fa00ac01f88c3004e14b431e86430c8a03a400680ed08d613d414c801d0e061f0c5fc82dd157222ba00ec58d009e283400e81b301ff2b4403040e98b4a28e40f6807f0b1a013c04b846d01c2060444c87df0e421c8c36186f50dee1bb45068143131a2e4c0d9826d160617f42ff8ad10c46333c03083fd161a09d41d184ab069d00fe0f6858d009e0c744cd84090e4206cc3618ad103620182015c859004607b403f858d012e013c23685a503020d340158669063a266c390871f0d861bd43e48143074609b41fe8ab50c4500ae1a68023012e065c4528487114601fc42c804f08da038402688970b4a06041c888c3004e14ec2ae825d1a7e0f6445782fb0986048a013c07f10b2008c2c68097032e229424388a3009a225c07085a50a8e06041c8889913120cd403081190b9a2dd44578661098619ec3db87c112e61c2c00e800c8047025c0cb88a5090e228c03f8859009e013444b846d01c216940c0839111321f7c111839513120dfc22e8061033222bc26182f50cc2230c0d481cf12e60034078802b0f821ef43df86c70e8e1d843bf8a1302c620e4011834d073a10e407f80e90806052c1f583210791008e02688970446193407085a5030201fc1c8803f053e17a4586812f0ce619240a880270046051419c819502b20bec1a440e98986058c4b98661009e2e8c1ce84390212100c1ff862d0a2a0fac190868b1636086c1d8402b812e065c4528487030201fc1c88199115e198445180e10986013444b85a50446262403081070cf61734185835b06e2046441c81dd0056) (ReplayFast.packedGroup 6 0x17040b4408f818a002c00e8001049e010c0bb84170c7e0fe40eb875d02ca19843cf4049808a04d43268043003a000406280410016033c12781770092200c486829b009e11fc1cf81fd03da308407680ef08ce105c31f81d702ca1984184884f0226071c188836d159a070c38e896d0daa07d41ea83b88093011409a804300020314020800b02ee30ec01b839e808b010c00080c50082002c067824f04e60abc022886f0416218a022c043003a000406280410016033c1278273055e1064239832d008a30ec0e288e3046a280c14d80f30b06099c387871701722c74024830912e61bb40f583dd0646023a022c043003a000406280410016033c1278273055e1064239838b121a0a6c65380f30032013c61080b704f22eac08681e709761b1c12881b90a5a099c33086d8808308c4062824f04aa0074106817701ee08fc000811d00860104437886310d61984297829b08f20e040798633082e011412483091069011611c8446808308c4062824f04aa0074106817701ee08fc000811d0086010448689090cc20a6c0798233061201140758205082e06ac0f94041846203141278255003a08340bb80f7047e0d84000804304560714184820502460db200ec0c5048a091c127804302ee000400e80410b6202343d8821701920dd40b24041803a00041238043046207f4130822900822434484803704ae002a020c22904c20074127824700022abc021817704620a6c0f681e30e061c144b989650f0e0104082827306ce076c02a404180020a6c0fe80430462095c02080cf056108a6130801d049e091c0008aaf008605dc118886f10c621ac07b800b019e08a2130c01d049e091c0008aaf065a0914021823108a208fc130886f10c61a34136c15b060a20d2130c231049e00741228451047e091c000832d008609844868305006e056c1024261994e010a00ec261026a091400082550016097402180cf04f202dc123824f02ee0e2c1d28273055e099c176830501d60154150801c84cf244c105895084c305dc1cf425d82ee0eb2050c075014109560bb811d073d093e16080c4848f05dc11885a5012a013400d82c10196085c0468241048a08fa120c5a502ee2fe211fc21f10e9032e13c80c9019502360bb8231047d010e11880a5106600041838231048e209c0bb811d073e013400d82c1008620b407288210b4a0254414838110261634000829b014a20cc1b080d30c3a17f45ec83090622090419d40438a8e08c400080a510660c1c1188247104e013400d8001014a20cc0bb8233061204ac408808d01ee010a123c231009a006c00082c1014a20cc0bb842f048e0d84119830901d6204406b8113038e0084001807504b2019c125ca3703020202123c231014a20cc122c307000109060898810847f00f41c441f983f21b6211ccaf706f20efc13082d718160b520d2c84b0fa620fc0d2410182360bf433f8c97020108de11b84e916cd08de11b866b171908de351868105ce19fa11ac6a30216075c08c866d01d20e4a119c2f1000108c616180c483bb01e40ee422d8b4a034c0e980a90abd022e3eb886b1026022c43a422b927a329c416420b88f210641f24037819e0cbc01b81c5041508a65e58336844b19844a1422196d21d745c7421f862620ca102c843075e204208cc66b0409018608c806081eb03d403040e981d20182070c0e100c102ae055806081830304030402180420182040c08100c1056e116815a843b08b4643410b8216018208bc11700c1000e001806080b7016c030421b84fa0182106c25500c108261448060803f007c030420786820182102cc6300c1080e11b806083ef0e34030402f805e018208fc11f00c1077e11a806083bb129403041d9841201820ebc9dd00c107561be8060833f067c030415582aa0182056c0ad00c1074e3b28060835b06b403041ab835601820e7ccd700c107364c48060838f2f1403041c197420182099c13300c106e66578060836b2bd403041b195ae01820d4ca9900c1020e041806080df01bc030406780ce0182032c06500c1065e11c806083030884030417d8bca0182034c06900c105ee10f806082f30a14030417184820182036c06d00c105be2fc806082d308fc0304163848a01820aec96300c105462ef8060829717c403041438bde018209ec1d500c104e61458060824b01245bc412386220282035c0e300d62a5a08dc66d197104661c289d0822b0bb4461410f8f1e1d9c0688b2882130874030410592862efc49e40fd902203cc42540f582660cea078c5ed06bd024e07880610cde206455684cf0d3e024a078c66f099e19ac074c5f90d3e0a341158cae81c3318c16440a582ce029407085dd049a133c026842510610386150824d146d036606c814c81a717ac03040cd8cee0c640388211060a17740af40ab835604f40ca8159041204e410e812d027602ac05487f5089a18fc08140cb82360c52064c15707ed029605286808187041c16540c1835632840ec82890f5502f613d8346813319ac65b409793221a5203fc365126d01ee150824d13dd00863398113058e04bc0a4802100ce099a03cc1d300c1009e4a881070722120407b894309f2009a01ac913092e250c083887511fe203407986a301ca0d5c4a8821703da07042c5852f0b6200d413d800105f2012e205824f0e39009e2c7804f11fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c007800700020b04002829b10221f4c42787ed109603f400b820510860e2c05b8279073e013c2c7840b03ce07a413182510bfa14b431e802b10aa075c0668114805713e433080910f8e0a4a00bc0010006001c35185b1092e0d5c29781ed0662085c2c5804a801f304407b4003800e000435180050462002c00780031022005c4278c3b182e00dc421831b1095005e00780030462204401880050002002c35185a5030a21540d2830716560d8406981cd0c3a18f432282230a76039c0b582da800700c40028001000e002c351803f019e00cc1088073140629bc00b8003060e00ac0434017846200040058005007e11f406780070d4600c4019807314061c5c36280f90dda2c64387897305360b0400b8307000a0004003800b007e033c3518031006601cc5018a6f04220b04042401786c206ac06b820301ea0c4403a83dd0382005c0f04073836606f40e0836100ea080c19d40338016001401f847d0002033c0188007053617340198073055e106460b801914de275c66a82b1069a12ec0d981bd00e206844a840738b9a00cc01586a300e6179c043c9431656244a039c5cd006600fc00082c10d4601cc042c165128501ce2e68033005600fc000800700161a8c2f685dd0202046c01b8d1906360e4a015c00b000200fc06780310462001400386a3072230ec03981bd14061c5436181e3073e0bfc0158185020101ce0038001007e00c4085800319f900ce0058005007e11f400080cf000e0a6c2618307000601cc330804f187633841108b9b0066200c0db81c30e3a1b9c3578b19031901ce002800b098600fc23e8001019e001c14d80030cc23384110867b173607140db81c30f6e1f043de871d0dce200c0a9876116320f74190835c807f00c4000800b000e1a8c0028231008620cc33084c3060e000c416803f104216c403985cd02a2052c33d8a370f6e1ef409787c30f1207643ac81c706360c44202407386c2080c31281c7082201d201fc2310002010c4198307000620b401f8361000a002c26186610062001c351847b06a605b438e87c700e617341018077038e06fc05b407786c2080c30e8ab7038d000e1b080310d4608c42d280d30406189430e81c7000601d419283db08220e6a01fc0310d460004118804310660c1c1b080d7058206cc56a81d3035a169406980ff0c6e3014034806d0cba0ea41bb4031846200044618031007e0c9c021c6a30462024c0c1403f8002230c176836104661a8c002800700160a6c018804305820c746518077117e05942d28b2b01a618940e6891305f6088c1ec803e80ef001c00086a3030a04640dc811b020203a404380111a32002461d83750e5500c611880050002001c005800f0536204418e8ca3109601dc1768375030a08d461d884e801f0004184800b000a08c4000800f008a11f44068031128600641e84031801608c40028001001e011409b8bdf08fa001c16086a302ca2cac4898305006101161848832801f003c00086a3060a045a007cbcd0001001e16086a3001e16940038bf910e9001e00083090582003c2d2800700021a8c41a804504660c1c075836101a6073430e8203044614ec07381c6808b0004183804480df193424389ac808b0b0441a800f0b4a000435180d3008a012617888c2808b0d8405581c700ea019c051815d03be047c26c8b62801f001c00082c10462204c3518005001e002c07b886b008a21d4184830701aa2e9c41a801d86c20072022c2c1001e08dc0054041821603aa007c001058221bc1188813000a001c431848105361a8c067800f10ea010438b87150e321b144b78a61193e12ec314862d03722abc34285cd03f1010e14a819506560cea020c2c110de003c43a823110260004067829b05622abc0f7810b1799003e160800710c60d4c11888130002033c002848105361a8c1838661061233341b08ba3046620d43b385cd01d61c6410182b1038e06cc0e08074800f001c00785b105821f5c118881300021a8c0028b2b01ca2964435800b08e6033c045801914b9001e1c88001058208c440986a3065a001c2178c3d182218d44358041060e09b401a4041858208c440980010d4600141b081d710ea0c2406a8ba7106a007618880eb01560cea003c2c1000208c4351800500163044409847d019e0a6c3eb886b0116006453783d1000e0ac2007c5b100020b0414d87d70462204c351800508da125c245800b10d6033c045801914de0f441588bf9000f2abc0f7400582ee093c00285b1007a001c12e8004800f02343d8865c800b007406283610002093c0bb8231000a169412080d303ba032c04a823f0c4a09fc003800f019218dc31d863504660c2411680eb040a04b4109400f803a03141278177000a1694065836101a6187431281cd0c6e14ec54e89ad01ce021414080f4800f00142d2801d018a0d840bb80d30c4a09fc0008231049e032c04a8241047e08cc18480eb014220d2002c01d0002093c06280490536218c4378045026a1934020817704620e7c0fe852f011e119c23080b1000e02ec4ca826b05a600140078c5b01721924021806e81db0c74461406f86c201bc0ce827f030e0cac16a811705a206c4279406f86c2015c03781090b922d8c07886748087093c062801d0002010c0bb81370226071c0a281ef00ce059403a8233118502e61b081af0476) (ReplayFast.packedGroup 6 0x260098143001219b434f868100d60202009c0090cda0372008c0611185002602082690d3e004c00480290132004420385ed1a0e03ac17481fb0cfe18f431a82508053004c004804104d21a7c04c8011080e17b430d805f0cbe19bc01440138d3e01cc04c8cdb002501ce337866b002602ac023c8c305da0032014c5fd00060104027800106fe0bdc04140098006010434f8269009e00040398029008e026400484070bda186c2fe805f0c7a18d432f866f04a20dfc041c9371282230c27c83cb063a025a02fc69f19b5011e34f8047080e0264004404784d21a7c02f80090bda03ac02386248053010434f826905060dbc00484070bda186c07582e9010607ec01440838c7a19140b0407380021eaa001c69f0005010605380e9011e01cc00683bf00021a7c0cc804f129e24dc4398291008203ac07682fb01a2299c182809d0ece058c38c83428083013c000893708f60d4c02082bf074101060a181c90b9a01045014073811e03a434f819901060034000804f0d3e02fc0768073126e11ec4a780ef016901ce34f80bf01da000403940ed81021a1205fc14301da02fc000893707420344065808101c202f408a40ed8b9a013c000894f126e0d4c23d836b150503a607680e881df1c6454140ed8bba19ac06e40eb84ee1d52074c08f001a000449b80010d3e06644a7800113de0d4c027869f0bda01c453480d10ece1d8c38c896f01d206e41b08a7b07ce18940b1858703661e9a074c69f0bda0c14038c0c10d09006e038801a80ab0a8402a40e780ce00ba072c0350066113a071c17b00b602f4170402f829200ba070c147005d037e11e802e81b7096401740d9858e00ba06bc189005d019e033802e80d301a401740d581c600ba066c195005d032e0c8802e819313b401740c781b600ba036c06d005d0316275802e818313bc01740bd825e00ba05dc141005d02e609d802e816f04b401740b5838a043a00cc473003100ae03c802a806f30ec01b40ad80022c82055c3c101d1016e154805a814f00041b240a1800234ba028c0011889002e0058050812b18e4138828717a9024633e8d3f049a0ab2047c00112210236000880881170004418407d8002255a032c07d0436019409e8162802f0534017400f820e003c00b4087805e003417880870156230a044c3090019021e184802f05e203044614085860e0032041c0011222163c4a7408189b600ba03bc4d9005d001e000830706120bc401780c3000d01ce068893680df0bc44ab40218002013c4ab8307009a237c184802f00420122020c36b0e2e1c54362896f00821562027c167009e0a8458f406b860a0032027c0010222059c04c804e80c30bbc006404f800231141af89ee807f00fc456404b800221ca022c07505b1010e05383ac808318b42a4843c807f0c1c4ab403b857e21ca01cc193005d00d606f802e806709240174031822600ba002c117000900be000885280572e240bd82a9086a040c09c8168804f034c1ad401d845e02f200bc0011a61003e18382f1000f000441888c3032206ac003818f001e1eac0348145025e00bc004815103bd003e155812d02aa0514033806d00ea020c4f740078356063c54a80ac800b050c33f804d0cd6000446f80e914e5000e05a8001818a00ac0018027000213b40dc4001803a00cc0038001005604dc1968003085e00c401c81c504620014351800f128611dc07980170716244c10f858f009e02dc13c83a50b06102c0af80bf03ce098c12882e90c86056406c4033805608c40218832803b00ac01383610462001435182c10002000c018800f026e00cc00e82f101d604ac0d580ab01ae082417187ad067e01a4035824a80670014015802706c208c435182c10002000c018800f05e203ac05580d7038e0b8c03a833f00ce02040c082cf1a3213ac08f401d8056009c00286a3000603545d3801c804f0004183802b000610bc196815b04621a8c018800f000e0b040028833004e00d2018c6a3000601bc160823101ca0e2c01582530b4a000414d8007000a00cc4148821106613e4330803b03da022407d803106cd00ce351800300de0b0411880e5071600ac12985a5000e000401989091286089401d803f0082078c38187c3006101060de80d300e500fe351800300de00cc000802b04a622fa01dc27904460d2c076837280671a8c001806f058208c4072838b0056094c2d280070066087c111834b0652230c10e81dc806703cc351800300de0b0411880e5071616940158007000200143308ba701d60d2c198871f0f9200c618380d300ed00ae001800705821a8c002823100560394037838b00622044102884b062a069c1a240318d46000c015806f058208c40728007000200cc1828061006100ce01586a3000601bc160823101ca0e2c2d2800104460ca418281dc80630c2410f402b800600043518231005600c461e8635007600cc022403b800e000c351803106ae07b4000829b187a18d41c88231001e0014063803f0ff623b449e81c50a5e162c5418309002e1c1c3878715128625d436181d71606083c092803a807f03cc0c5871b066100c600182310d46003c0038001000a00c4416893d121a031c1848477009e0c1450f804112a100c60008003000e1a8c0028231006201140498033860a0382018c0c715061c5c376818b0dde2422015c0030462)) (q (ReplayFast.packedGroup 5 0x9944a1404382ae037c04180430d0219b4180405f80e221d202ac047009a018c00d895700731a7c06f81b480670804165401b811201cc04c8047009a018c0068011006630ec10080370596055c13c807d003619bc1088043054205f40484033809a018c023803300720b0443a809d0542006a01cc047009a018c4ab81d50d3e0152019c04d00c600cc160821110e900ce026806312ae1a7c69f402980be21d200ec02d00520234019801d0071023602380290462022404640298052080400082ca811b255c34f808c80b719c402d408d83b606d202fc2c112ad014e06380d08083025c0d486730ce201b44f74029809600040148110807300e40204029857e00a4000800d00a60c2404f4053801a02341178047011e014c13b83090066029c01882f1118607dc03a80e7014602d2029c00d106208bc0fe805f12820c24029405f80e61624297829b0cc2011c23c80f30702319431981f10612029c1888cf1052e1c8438787850dee07442b885ff0135014e211829d045e00cc018805f014a0b7c16a809501610056025804d00c60b040068051106224dc40488fb017e01cc1d0805306a60052029c0bf126e130c0398051106211f414d814f101223ec178866106120e845d18ccd0b9e17543ae87670e32054c05681bb0a9a1cdc0574015898601cc23e829b029e198400a81bb0aa2153c0948b9b0f6e1f043de871d0dce1dec3e3822702a61d8402981cb0d5e05fc1dd83d30165005623e84c30cc201cc12d81750b9e152c38e87c7002a0c840594015898601cc23e829b029e19841ac80150376154409487b70f3e089c0b9401588fa130c330824302ea1b9c3bd87c7002a068a05fc0c1009501c608c80bf0cda02740388b628183013403182c101a90206060808081ab03544ab40d982120b6206ac047009a018c002c69f0009027e11780310066027a057c3cd07de1bcc09380ae80a301344e34047801a0c140234003800624da005c00b126d011e0068047060e01f2023c04d00c6011c34f866f00a102e605c82d881a303543d5401990ea20cc406803700320342040c0810d55034618d8942815b00341d08a0280a319fc056808100a103160648680813b05bc04e40bf8cfe0e9c34040b5817a27ba055c0e716be005a053c17900620cea052c25f070502760be8b6281230c040484099814a20ca020c033042a00d402040978552038a017c0bd01ce00bc03a819705b1006606780191755020e06f868480e700044a7406b818a01b400b40618462255a02fc033053a00c419980168083039409080168043013c0008957008200840064041801a0c1c0504029809e01f2009c0d913dd) (ReplayFast.packedGroup 4 0xc002895680070c240168003008e006406481b88007000c01480470016000c0068001009601241b0804100a6005406b80cd0022015c03a80a1021202f416c401586c2005c00a8151030205c403380bb0089005600b806b00ee27ba001c0010005004606b80cd026601d402b8109017205c2001c0030402030a001c0030116002c11880150076003402380cb006a01ac1188201010e0bc403b8361118627bc050818100b605a40e7806903c1002e008800a8007006400188310d2e024c0624003802208c400140198cee0044023893719062b9408c808080230004008401580c220ca008c01101a900160238004802300b4017842f002a0042009c00f0019004600e800b002208c40094011808e013403180130336004400d802112ae0064017c201000e0032010c69f01be020c01781d4803700341848047009a018c4ab869f0036046403d401b809a018c34f8b208023230c006806f008e0134031801100710066028801380020134031822f0066004a00bc01701c201b403480b7017a27bc02d87aa802700740268063003600c4023887302f2029c00c88c300ea0084033817100ca060405580db0025006600682f10132011c0268063001a033c00d803100e601540ab82c100be30ec54180370e1e07940218913003200f418d84bb05be))) (q (q (ReplayFast.packedGroup 3 0x76117827b06c2006c312400980120444006801d001e255a00ec2cb12ae0034183800d12ae198401089370986007c2e6867b0f7a0afc3b08831074211f4666834d0075005e00b801c804b00bc012816280430004010800980120442010c02d12ae02140068957004e00f401b80390036008405482f10612230c06380110029000e0158002804f009c00140238046000a00fc01f000500f603c80028077081c00140398446000a01bc13f000500d60cf800280670734001403197f2000a017c0ff000500a62d380028043157c001401d8ace000a00dc0d3000500662d48002802f0d8c001400b8b5e000e000802d001a) (ReplayFast.packedGroup 2 0x1c4ab80490019001e01f82cb001605e40118009008200d44f78673017a001c19280d8800f001c00581ff00ba086409880590f550026011800b0296005a003c0010012013c4ab801d001a001c088401d822200344ab8009003a0c1c00f401d801209dc183801c8043006c012401f84ee008401c822f0065)) (q (ReplayFast.packedGroup 1 0x1fc001808912ad000e4ab800d126e0c1c024801b0022000c02980148013008c00c8020800f001c34f80290061001e03e80890002001c0098956800f) (ReplayFast.packedGroup 0 0xb4000800512ae00341838957001a003c001842f0596001c14880088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h30 h56 h58 h60 h63 h64 h90 h92 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,Z2026,Z2819⟩,⟨⟨(R u71 Z327 71),Z4005,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1212 120),Z2241,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,(R u30 Z1515 30),Z2415,Z3505⟩,⟨Z777,Z1773,Z2644,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3948,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1058,(R u57 Z2080 57),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z366 71),(R Z4024 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1245 57),Z2268,(R u120 Z3307 120)⟩,⟨⟨(R u92 Z591 92),Z4120,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u63 (R u27 Z1571 27) 63),Z2479,Z3577⟩,⟨Z811,Z1843,Z2682,Z3823⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R Z1126 u94 94),Z2145,(R u121 Z2941 121)⟩,⟨⟨Z443,Z4058,Z443,Z443⟩,(R u92 Z1438 92),Z2340,Z3333⟩,⟨⟨Z687,(R Z4144 u60 60),Z687,Z687⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3651⟩,⟨Z877,(R u101 Z1892 101),(R u101 Z2732 101),Z3879⟩⟩,⟨⟨⟨Z188,Z3986,Z188,Z188⟩,(R u71 Z1169 71),Z2217,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z481,Z4077,Z481,Z481⟩,(R Z1498 u94 94),Z2368,Z3427⟩,⟨(R u71 Z739 71),Z1749,(R Z2589 u122 122),Z3710⟩,⟨(R Z914 u90 90),(R u101 Z1937 101),Z2784,(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3933 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z992 u28 28),(R u120 Z2051 120),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z332 71),Z4009,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1221 120),Z2255,(R u63 Z3226 63)⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,(R u30 Z1519 30),Z2435,Z3514⟩,⟨Z787,Z1799,Z2650,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1074 u69 69),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z370 71),(R Z4028 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1279 121),Z2274,(R Z3313 u127 127)⟩,⟨⟨(R Z624 u5 5),(R Z4127 u60 60),(R Z624 u5 5),(R Z624 u5 5)⟩,(R (R Z1604 u91 91) u127 127),Z2486,Z3603⟩,⟨(R u65 Z843 65),Z1855,(R u120 Z2686 120),Z3835⟩⟩,⟨⟨⟨Z158,Z3971,Z158,Z158⟩,(R u7 Z1135 7),(R Z2166 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z453,Z4063,Z453,Z453⟩,(R u92 (R (R Z1442 u90 90) u91 91) 92),Z2345,Z3351⟩,⟨⟨(R Z702 u94 94),(R Z4150 u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u101 (R u65 Z1703 65) 101),Z2544,Z3656⟩,⟨Z882,(R u101 Z1899 101),(R u101 Z2746 101),Z3883⟩⟩,⟨⟨⟨Z290,Z3990,Z290,Z290⟩,(R u71 Z1175 71),Z2221,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z490 u90 90),Z4085,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u30 Z1503 30),Z2372,Z3434⟩,⟨(R u71 Z746 71),Z1753,Z2594,Z3716⟩,⟨(R u27 Z919 27),(R u101 Z1941 101),(R u120 Z2791 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z998 92),(R u120 Z2056 120),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z340 7),(R Z4014 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 Z1226 120),Z2260,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z572 u28 28),(R Z4111 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1553,Z2450,Z3564⟩,⟨Z796,Z1818,(R u120 Z2674 120),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1091 30),Z2122,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z415 65),Z4050,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2310 101),Z3321⟩,⟨⟨Z637,Z4133,Z637,Z637⟩,(R u30 Z1620 30),(R u57 Z2493 57),Z3616⟩,⟨Z859,Z1867,(R u120 Z2690 120),Z3861⟩⟩,⟨⟨⟨Z163,Z3975,Z163,Z163⟩,(R u7 Z1146 7),Z2170,(R u92 Z3085 92)⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,Z1488,Z2356,Z3385⟩,⟨⟨(R u7 Z713 7),Z4156,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1724,Z2560,Z3663⟩,⟨Z891,(R u37 Z1906 37),Z2760,Z3896⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3994,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,Z2225,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z499 27),Z4089,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u30 Z1507 30),Z2376,Z3445⟩,⟨Z758,Z1757,(R Z2615 u59 59),Z3722⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1973 7) 37),(R u120 Z2795 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R u57 Z2067 57),(R u120 Z2905 120)⟩,⟨⟨(R u7 Z344 7),(R Z4020 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1235,Z2264,Z3302⟩,⟨⟨(R u92 Z584 92),Z4116,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u27 Z1564 27),(R Z2461 u64 64),Z3570⟩,⟨Z800,Z1831,(R u120 Z2678 120),Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3962 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1112,(R Z2138 u58 58),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z424 65),Z4054,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2325,Z3325⟩,⟨⟨Z679,Z4138,Z679,Z679⟩,(R u92 Z1649 92),(R u121 Z2516 121),Z3641⟩,⟨Z868,(R u37 Z1873 37),Z2700,Z3874⟩⟩,⟨⟨⟨Z183,(R Z3981 u90 90),Z183,Z183⟩,(R u71 Z1161 71),(R Z2194 u59 59),(R u92 Z3097 92)⟩,⟨⟨Z470,Z4072,Z470,Z470⟩,(R Z1494 u94 94),Z2362,Z3401⟩,⟨(R u7 Z723 7),Z1729,(R Z2566 u58 58),Z3689⟩,⟨Z906,(R u101 Z1932 101),Z2773,Z3900⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u56 56),Z2232,(R u30 Z3178 30)⟩,⟨⟨Z515,Z4094,Z515,Z515⟩,(R u30 Z1511 30),(R u63 Z2388 63),Z3469⟩,⟨Z770,Z1761,(R Z2620 u59 59),Z3758⟩,⟨Z956,(R u101 (R u71 Z1999 71) 101),Z2799,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,Z973,Z2029,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z328 71),Z4006,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 Z1217 120),Z2250,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z540 u91 91),Z4103,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u30 Z1516 30),(R Z2432 u127 127),Z3508⟩,⟨Z778,Z1787,Z2645,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3949,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1064,(R u121 Z2093 121),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z367 71),(R Z4025 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2269,(R u120 Z3308 120)⟩,⟨⟨Z594,Z4121,Z594,Z594⟩,(R u63 (R u27 Z1572 27) 63),Z2482,Z3578⟩,⟨(R u1 Z814 1),Z1844,Z2683,Z3825⟩⟩,⟨⟨⟨Z155,Z3968,Z155,Z155⟩,(R Z1127 u94 94),Z2154,(R u121 Z2942 121)⟩,⟨⟨Z444,Z4059,Z444,Z444⟩,(R u92 Z1439 92),Z2341,Z3335⟩,⟨⟨Z696,Z4145,Z696,Z696⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121),Z3652⟩,⟨Z878,(R u101 Z1895 101),(R u101 Z2736 101),Z3880⟩⟩,⟨⟨⟨Z189,Z3987,Z189,Z189⟩,(R u71 Z1171 71),Z2218,(R u57 Z3110 57)⟩,⟨⟨Z484,Z4079,Z484,Z484⟩,Z1499,Z2369,Z3430⟩,⟨(R u71 Z740 71),Z1750,(R Z2591 u122 122),Z3712⟩,⟨(R Z915 u90 90),(R u101 Z1938 101),Z2786,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3934 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z994 u28 28),(R u120 Z2053 120),(R u120 Z2836 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4010,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1222,Z2257,(R u63 Z3231 63)⟩,⟨⟨(R Z569 u28 28),Z4107,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u30 Z1520 30),Z2437,Z3515⟩,⟨Z788,Z1813,Z2651,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨Z386,(R Z4029 u90 90),Z386,Z386⟩,(R u121 Z1280 121),Z2276,Z3317⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,(R (R Z1605 u91 91) u127 127),Z2487,Z3613⟩,⟨(R u65 Z847 65),Z1857,Z2687,Z3840⟩⟩,⟨⟨⟨Z159,Z3972,Z159,Z159⟩,(R u7 Z1137 7),(R Z2167 u122 122),(R u121 Z3027 121)⟩,⟨⟨Z454,Z4065,Z454,Z454⟩,(R u92 (R (R Z1444 u90 90) u91 91) 92),Z2346,Z3359⟩,⟨⟨(R Z703 u94 94),Z4151,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u101 (R u65 Z1704 65) 101),Z2547,Z3658⟩,⟨Z884,(R u101 Z1901 101),Z2748,Z3884⟩⟩,⟨⟨⟨Z291,Z3991,Z291,Z291⟩,Z1177,Z2222,(R u121 Z3136 121)⟩,⟨⟨(R Z492 u90 90),Z4086,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u30 Z1504 30),Z2373,Z3436⟩,⟨(R u71 Z748 71),Z1754,Z2600,Z3718⟩,⟨(R u27 Z922 27),Z1957,(R u120 Z2792 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 Z1004 92),(R u120 Z2057 120),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z341 7),Z4015,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 Z1227 120),Z2261,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u92 Z575 92),Z4112,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u63 Z1557 63),(R Z2456 u64 64),Z3566⟩,⟨Z797,Z1819,Z2675,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u30 Z1094 30),Z2126,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z418 65),Z4051,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u27 Z1353 27),(R u101 Z2311 101),Z3322⟩,⟨⟨(R Z647 u69 69),Z4134,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2497 57),Z3619⟩,⟨Z864,Z1868,(R u120 Z2691 120),Z3866⟩⟩,⟨⟨⟨Z164,(R Z3977 u60 60),Z164,Z164⟩,(R u7 Z1148 7),Z2185,(R u92 Z3087 92)⟩,⟨⟨Z460,Z4069,Z460,Z460⟩,Z1489,Z2358,Z3386⟩,⟨⟨(R u7 Z716 7),(R Z4159 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1726,(R Z2562 u58 58),Z3665⟩,⟨Z897,(R u37 Z1907 37),Z2762,Z3897⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3996 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1193,Z2227,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z503 27),Z4090,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u30 Z1508 30),Z2380,Z3446⟩,⟨Z765,Z1758,(R Z2616 u59 59),Z3724⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1974 7) 37),Z2796,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3945,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1030,(R u57 Z2070 57),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z362 71),(R Z4021 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u27 Z1239 27) 57),Z2265,Z3303⟩,⟨⟨(R u92 Z586 92),Z4117,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u27 Z1565 27),Z2463,Z3572⟩,⟨Z803,Z1839,(R u120 Z2679 120),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1121,(R Z2140 u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z427 65),Z4055,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2329,Z3327⟩,⟨⟨Z680,Z4140,Z680,Z680⟩,(R Z1656 u94 94),(R u121 Z2519 121),Z3644⟩,⟨Z873,(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37),Z3875⟩⟩,⟨⟨⟨Z185,Z3983,Z185,Z185⟩,(R u71 Z1163 71),(R Z2195 u59 59),(R u92 Z3098 92)⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,(R Z1495 u94 94),Z2365,Z3417⟩,⟨Z728,Z1732,(R Z2567 u58 58),Z3696⟩,⟨Z909,(R u101 Z1933 101),(R u120 Z2780 120),Z3901⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1206 u56 56),Z2234,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z520,(R Z4097 u60 60),Z520,Z520⟩,(R u30 Z1512 30),(R u63 Z2392 63),Z3488⟩,⟨Z771,Z1762,Z2641,Z3759⟩,⟨(R Z964 u91 91),(R u101 (R u71 Z2000 71) 101),Z2804,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,Z976,(R Z2034 u56 56),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z330 71),Z4007,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1219,Z2251,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z545 u91 91),Z4104,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u30 Z1517 30),(R Z2433 u127 127),Z3509⟩,⟨Z779,Z1788,Z2646,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3950,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1067,(R u121 Z2096 121),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z368 71),(R Z4026 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 (R u27 Z1250 27) 57),Z2270,Z3309⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,Z1581,Z2484,Z3579⟩,⟨(R u1 Z827 1),Z1852,(R u120 Z2684 120),Z3830⟩⟩,⟨⟨⟨Z156,Z3969,Z156,Z156⟩,(R Z1128 u94 94),Z2161,(R u121 Z2943 121)⟩,⟨⟨Z450,Z4060,Z450,Z450⟩,(R u92 Z1440 92),Z2342,Z3337⟩,⟨⟨(R Z699 u94 94),Z4147,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),Z2537,Z3653⟩,⟨Z879,(R u101 Z1896 101),(R u101 Z2742 101),Z3881⟩⟩,⟨⟨⟨Z285,Z3988,Z285,Z285⟩,(R u71 Z1172 71),Z2219,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z487 u90 90),Z4080,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u30 Z1501 30),Z2370,Z3432⟩,⟨(R u71 Z742 71),Z1751,(R Z2592 u122 122),Z3713⟩,⟨(R Z916 u90 90),(R u101 Z1939 101),Z2788,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z995 u28 28),(R u120 Z2054 120),(R u120 Z2839 120)⟩,⟨⟨Z334,Z4011,Z334,Z334⟩,(R u120 Z1223 120),Z2258,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z570 u28 28),Z4108,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u30 Z1521 30),Z2439,Z3550⟩,⟨Z794,Z1814,Z2657,Z3782⟩⟩,⟨⟨⟨Z87,Z3954,Z87,Z87⟩,Z1076,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z387,(R (R Z4031 u60 60) u90 90),Z387,Z387⟩,(R (R Z1282 u90 90) u91 91),(R u37 Z2278 37),Z3318⟩,⟨⟨Z631,Z4129,Z631,Z631⟩,Z1606,Z2488,Z3614⟩,⟨(R u65 Z849 65),Z1865,Z2688,Z3841⟩⟩,⟨⟨⟨Z160,Z3973,Z160,Z160⟩,(R u7 Z1139 7),(R Z2168 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,Z1447,Z2348,Z3382⟩,⟨⟨(R Z704 u94 94),Z4153,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1712,Z2548,Z3660⟩,⟨Z885,(R u101 (R Z1904 u69 69) 101),Z2753,Z3885⟩⟩,⟨⟨⟨Z293,Z3992,Z293,Z293⟩,Z1182,Z2223,(R u121 Z3137 121)⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,(R u30 Z1505 30),Z2374,Z3437⟩,⟨(R u71 Z749 71),Z1755,Z2606,Z3719⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1962 7) 37),(R u120 Z2793 120),Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1010 92),Z2059,(R u120 Z2894 120)⟩,⟨⟨(R u7 Z342 7),(R Z4018 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1228 120),Z2262,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u92 Z578 92),Z4114,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u63 (R u27 Z1560 27) 63),(R Z2458 u64 64),Z3568⟩,⟨Z798,Z1822,Z2676,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1103,Z2132,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z421 65),Z4052,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u27 Z1358 27),(R u101 Z2316 101),Z3323⟩,⟨⟨(R Z651 u69 69),Z4135,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1637 92),(R u57 Z2499 57),Z3620⟩,⟨Z865,Z1869,(R u120 Z2692 120),Z3868⟩⟩,⟨⟨⟨Z181,Z3978,Z181,Z181⟩,(R u7 Z1149 7),(R Z2191 u59 59),(R u92 Z3088 92)⟩,⟨⟨Z461,Z4070,Z461,Z461⟩,Z1490,Z2359,Z3388⟩,⟨⟨(R u7 Z720 7),Z4160,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1727,(R Z2563 u58 58),Z3666⟩,⟨Z902,(R u37 Z1910 37),Z2770,Z3898⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3997,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1194,Z2228,(R Z3155 u127 127)⟩,⟨⟨(R u27 Z509 27),Z4091,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u30 Z1509 30),Z2382,Z3463⟩,⟨Z768,Z1759,(R Z2618 u59 59),Z3746⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),Z2797,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,(R u57 Z2074 57),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z364 71),(R Z4022 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1242 57),Z2266,(R u120 Z3304 120)⟩,⟨⟨(R u92 Z588 92),Z4118,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u63 (R u27 Z1566 27) 63),Z2466,Z3574⟩,⟨Z804,Z1840,(R u120 Z2680 120),Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3965,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1123 u94 94),(R Z2141 u58 58),(R u121 Z2939 121)⟩,⟨⟨Z436,Z4056,Z436,Z436⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2330,Z3328⟩,⟨⟨Z682,Z4141,Z682,Z682⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3645⟩,⟨Z875,(R u101 Z1889 101),Z2722,Z3876⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,(R u71 Z1165 71),Z2198,(R Z3099 u122 122)⟩,⟨⟨Z477,Z4074,Z477,Z477⟩,(R Z1496 u94 94),Z2366,Z3424⟩,⟨(R u71 Z733 71),Z1735,Z2573,Z3707⟩,⟨(R Z911 u90 90),(R u101 Z1934 101),(R u120 Z2781 120),Z3902⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,Z2236,(R Z3205 u122 122)⟩,⟨⟨Z523,(R Z4098 u60 60),Z523,Z523⟩,(R u30 Z1513 30),(R u63 Z2394 63),Z3495⟩,⟨Z774,Z1763,Z2642,Z3760⟩,⟨(R Z967 u91 91),Z2011,Z2806,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z991 u28 28),(R u120 Z2049 120),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z331 71),Z4008,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1220,Z2252,(R u63 Z3225 63)⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,(R u30 Z1518 30),(R Z2434 u127 127),Z3512⟩,⟨Z782,Z1791,Z2647,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1072 u69 69),(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z369 71),(R Z4027 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2271,(R u120 Z3310 120)⟩,⟨⟨(R Z623 u5 5),(R Z4126 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1582,Z2485,Z3601⟩,⟨(R u65 Z840 65),Z1853,(R u120 Z2685 120),Z3833⟩⟩,⟨⟨⟨Z157,Z3970,Z157,Z157⟩,Z1129,(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z452,(R Z4062 u60 60),Z452,Z452⟩,(R u92 (R (R Z1441 u90 90) u91 91) 92),Z2343,Z3339⟩,⟨⟨(R Z701 u94 94),Z4148,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3654⟩,⟨Z880,(R u101 Z1898 101),(R u101 Z2745 101),Z3882⟩⟩,⟨⟨⟨Z287,Z3989,Z287,Z287⟩,(R u71 Z1174 71),Z2220,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z489 u90 90),Z4081,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u30 Z1502 30),Z2371,Z3433⟩,⟨(R u71 Z745 71),Z1752,(R Z2593 u122 122),Z3715⟩,⟨Z917,(R u101 Z1940 101),(R u120 Z2790 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z996 u28 28),Z2055,(R Z2858 u127 127)⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u120 Z1224 120),Z2259,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z571 u28 28),Z4109,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u30 Z1524 30),Z2444,Z3563⟩,⟨Z795,Z1817,Z2663,Z3783⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R u30 Z1087 30),Z2117,(R u57 Z2927 57)⟩,⟨⟨Z410,(R Z4032 u90 90),Z410,Z410⟩,(R u30 Z1293 30),(R u101 Z2304 101),Z3319⟩,⟨⟨Z635,Z4132,Z635,Z635⟩,(R u30 Z1608 30),(R u57 Z2490 57),Z3615⟩,⟨(R u65 Z856 65),Z1866,Z2689,Z3854⟩⟩,⟨⟨⟨Z161,Z3974,Z161,Z161⟩,(R u7 Z1143 7),(R Z2169 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z456,Z4067,Z456,Z456⟩,Z1487,Z2353,Z3384⟩,⟨⟨(R u7 Z710 7),(R Z4155 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1723,Z2551,Z3661⟩,⟨Z887,Z1905,Z2758,Z3886⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3993,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1183,Z2224,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z496 27),Z4088,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u30 Z1506 30),Z2375,Z3439⟩,⟨(R u71 Z751 71),Z1756,Z2613,Z3721⟩,⟨(R u27 Z928 27),(R u37 (R u7 Z1971 7) 37),(R u120 Z2794 120),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3942 u90 90),Z35,Z35⟩,(R u92 Z1013 92),Z2064,(R u120 Z2896 120)⟩,⟨⟨(R u7 Z343 7),(R Z4019 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1229,Z2263,(R u120 Z3301 120)⟩,⟨⟨(R u92 Z580 92),Z4115,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u63 Z1562 63),(R Z2460 u64 64),Z3569⟩,⟨Z799,Z1825,Z2677,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1109,Z2135,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z422 65),Z4053,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2317 101),Z3324⟩,⟨⟨Z652,(R Z4137 u60 60),Z652,Z652⟩,(R u92 Z1638 92),(R u57 Z2503 57),Z3632⟩,⟨Z866,Z1870,Z2693,Z3873⟩⟩,⟨⟨⟨Z182,Z3980,Z182,Z182⟩,(R u71 Z1158 71),(R Z2193 u59 59),(R u92 Z3096 92)⟩,⟨⟨Z467,Z4071,Z467,Z467⟩,Z1493,Z2361,Z3390⟩,⟨⟨(R u7 Z722 7),(R Z4165 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1728,(R Z2565 u58 58),Z3670⟩,⟨Z903,(R u37 Z1913 37),Z2771,Z3899⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3999 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1199,Z2230,Z3158⟩,⟨⟨(R u27 Z512 27),Z4092,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u30 Z1510 30),(R u63 Z2385 63),Z3467⟩,⟨Z769,Z1760,(R Z2619 u59 59),Z3756⟩,⟨Z947,(R u101 (R u71 Z1997 71) 101),Z2798,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,(R u57 Z2076 57),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z365 71),(R Z4023 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1244 57),Z2267,(R u120 Z3305 120)⟩,⟨⟨(R u92 Z589 92),Z4119,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u63 Z1569 63),Z2475,Z3575⟩,⟨Z809,Z1842,Z2681,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3966,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1124 u94 94),(R Z2143 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z440,Z4057,Z440,Z440⟩,(R u92 Z1437 92),Z2335,Z3331⟩,⟨⟨Z683,Z4142,Z683,Z683⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3647⟩,⟨Z876,(R u101 Z1891 101),(R u101 Z2729 101),Z3878⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,(R u71 Z1167 71),Z2201,Z3105⟩,⟨⟨Z479,(R Z4076 u60 60),Z479,Z479⟩,(R Z1497 u94 94),Z2367,Z3425⟩,⟨(R u71 Z736 71),Z1737,(R Z2588 u122 122),Z3708⟩,⟨(R Z912 u90 90),(R u101 Z1936 101),(R u120 Z2783 120),(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,Z2238,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z526,Z4099,Z526,Z526⟩,(R u30 Z1514 30),Z2409,Z3500⟩,⟨Z776,Z1765,Z2643,Z3762⟩,⟨(R Z969 u91 91),Z2022,(R u63 Z2817 63),Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
