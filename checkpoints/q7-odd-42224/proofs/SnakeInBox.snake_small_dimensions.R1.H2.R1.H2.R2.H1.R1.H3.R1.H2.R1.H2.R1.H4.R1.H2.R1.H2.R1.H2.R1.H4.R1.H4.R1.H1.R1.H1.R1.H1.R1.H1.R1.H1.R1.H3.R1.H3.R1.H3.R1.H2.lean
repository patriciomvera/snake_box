import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2295253 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136350717116456) (lf 286739) (lf 286739)) (lf 1335331) (lf 954875284410613892) (lf 7315742765)) (node (node (lf 774704907479523460) (lf 136352864600136) (lf 774704907479523460) (lf 774704907479523460)) (lf 7181017131) (lf 1712335) (lf 69826438225983)) (node (lf 10537312389) (lf 62126769446929) (lf 136904298930391) (lf 3309873)) (node (lf 88521223348365) (lf 1581245) (lf 53332622934048) (lf 13422362631))) (node (node (node (lf 2483134469) (lf 105565330604086) (lf 2483134469) (lf 2483134469)) (lf 24741763391493) (lf 43985364631560) (lf 62129856897071)) (node (node (lf 927837191354318982) (lf 117661971955796) (lf 927837191354318982) (lf 927837191354318982)) (lf 59927477723173) (lf 132505178579145) (lf 3187075)) (node (lf 118207768879251) (lf 8855301943827497287824) (lf 9150593986187708924056) (lf 3195211)) (node (lf 6375596055) (lf 69823350956079) (lf 843875) (lf 1032199))) (node (node (node (lf 581639) (lf 12885549120) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 745539) (lf 62129722499121)) (node (node (lf 14027071633) (lf 136354877866086) (lf 14027071633) (lf 14027071633)) (lf 3154468903) (lf 46734814781461) (lf 3162383)) (node (lf 17593863946248) (lf 34088551759894) (lf 123709890928845) (lf 3277149)) (node (lf 35736342749213) (lf 35738289143856) (lf 60480052543558) (lf 131951596797976))) (node (node (node (lf 110511187370117) (lf 14362894422) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 14027432133) (lf 811091)) (node (lf 46730922074131) (lf 1450033) (lf 51682885648454) (lf 3326235)) (node (lf 6107127827) (lf 2039961) (lf 69825498701855) (lf 3219847)) (node (lf 87046200935750735069642768) (lf 46734412161093) (lf 128108608430249) (lf 131951865233436)))) (node (node (node (node (lf 1335429) (lf 11543273516) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 98531217785703672605851654) (lf 7315497005)) (node (node (lf 385041) (lf 14362001487) (lf 385041) (lf 385041)) (lf 11678343330) (lf 1712209) (lf 69826371108926)) (node (lf 7822122132367603810436) (lf 132503030849709) (lf 123709622493385) (lf 3244349)) (node (lf 8117414157133615939724) (lf 12684992669) (lf 123710025179297) (lf 14227767303))) (node (node (node (lf 11074084997) (lf 12214460470) (lf 11074084997) (lf 11074084997)) (lf 10773096719422698307588) (lf 114912455614601) (lf 69826438324271)) (node (node (lf 2214731785) (lf 136353669906516) (lf 2214731785) (lf 2214731785)) (lf 3984712917445207425036) (lf 132505178546321) (lf 3252619)) (node (lf 118209782210711) (lf 417827) (lf 6376087579) (lf 3342667)) (node (lf 10805829783) (lf 8523341879) (lf 6913024035) (lf 94568200896536))) (node (node (node (lf 1630343) (lf 123158187999296) (lf 1630343) (lf 1630343)) (lf 88858040197222780681601030) (lf 1695949) (lf 62129655382064)) (node (node (lf 3422724115) (lf 16644030584) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 46734747664404) (lf 3293455)) (node (lf 10805780631) (lf 1581239) (lf 15101304989) (lf 3293535)) (node (lf 53330676293663) (lf 35738154827808) (lf 131407277777095) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 22542538801160) (lf 14832738501) (lf 2039929)) (node (lf 46730922074117) (lf 35737416622121) (lf 122610110881943) (lf 3309861)) (node (lf 10470252690) (lf 4228210715) (lf 105784551419033653416149022) (lf 10470088732)) (node (lf 123708011454623) (lf 4899512325) (lf 136904835670185) (lf 100066832859176)))) (node (node (node (node (lf 1335443) (lf 13892943916) (lf 1335443) (lf 1335443)) (lf 11208532131) (lf 8486430125394151096454) (lf 132507057627309)) (node (node (lf 1302673) (lf 15435874383) (lf 1302673) (lf 1302673)) (lf 59926672416811) (lf 62128917192777) (lf 17249018049)) (node (lf 47830433718291) (lf 132503030833321) (lf 119311307448473) (lf 3195205)) (node (lf 2214846491) (lf 1564735) (lf 141302345441441) (lf 15033171975))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 7969930299079227113608) (lf 110621361574202983892762670)) (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (lf 103915728511117) (lf 5704933395) (lf 3326211)) (node (lf 7896026205551422750854) (lf 1351829) (lf 53332555816989) (lf 3342673)) (node (lf 12819095707) (lf 69823216672799) (lf 7248560196) (lf 13087473688))) (node (node (node (lf 40134925950981) (lf 12885934144) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 5436448837) (lf 141303419314353)) (node (lf 5570224147) (lf 12819243183) (lf 119311307415701) (lf 3211543)) (node (lf 10805780617) (lf 12953510057) (lf 14832738461) (lf 3309933)) (node (lf 35736342732817) (lf 1597507) (lf 1071984270166769830) (lf 13087506460))) (node (node (node (lf 42334217674757) (lf 16644595832) (lf 42334217674757) (lf 42334217674757)) (lf 15637749927) (lf 14832738445) (lf 140754200363224)) (node (lf 117108257235091) (lf 26941055115281) (lf 118761685827734) (lf 3326247)) (node (lf 33537319477269) (lf 34088216248346) (lf 122609909481630) (lf 11543830572)) (node (lf 123705863938193) (lf 5704818693) (lf 7315742763) (lf 109962437656616)))) (node (node (node (node (lf 1089541) (lf 126455380754476) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 40136939708425) (lf 62129856929895)) (node (node (lf 1433735) (lf 16643981391) (lf 1433735) (lf 1433735)) (lf 26941055082509) (lf 101553310987325458780586000) (lf 141303956250849)) (node (lf 47832446984211) (lf 132503030800529) (lf 9150593986187843240136) (lf 3227975)) (node (lf 2080595991) (lf 8523358271) (lf 9445746397716005191840) (lf 16107044871))) (node (node (node (lf 1105927) (lf 12214845494) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 8560262142083443753096) (lf 1974385)) (node (node (lf 14026940557) (lf 131956428636256) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 3326217)) (node (lf 18143619768329) (lf 34638307581975) (lf 53332555702301) (lf 3342675)) (node (lf 14966841503) (lf 1581121) (lf 7248314404) (lf 116558433779736))) (node (node (node (lf 40134926082057) (lf 1695939) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 7315497029) (lf 8892402629997261095088)) (node (lf 10403111059) (lf 16040452267) (lf 118761551593620) (lf 3162395)) (node (lf 1269787) (lf 1581209) (lf 69825498701915) (lf 3309935)) (node (lf 53328528744465) (lf 811075) (lf 136905372803303) (lf 116558702215196))) (node (node (node (lf 112710479126669) (lf 116561655005256) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 663631) (lf 1941725)) (node (lf 10537345173) (lf 62125695672337) (lf 119311441764553) (lf 3309867)) (node (lf 3394471143134332141588) (lf 4094009373) (lf 53332689952801) (lf 12886007872)) (node (lf 7084274890716363292816) (lf 117111478853765) (lf 495455339820105770) (lf 117659019165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275321384) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2617548835) (lf 1630279) (lf 7584194637)) (node (node (lf 918828891648401540) (lf 13422805064) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 1695943) (lf 8523726942)) (node (lf 117108525670533) (lf 91880723694654925561987088) (lf 123709622509721) (lf 3326257)) (node (lf 103914654638229) (lf 106115557073053) (lf 53332622835744) (lf 13422878792))) (node (node (node (lf 2483200005) (lf 12214362166) (lf 2483200005) (lf 2483200005)) (lf 3020234789) (lf 43985364615176) (lf 69826572574767)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 59926403915789) (lf 132506252353741) (lf 3195139)) (node (lf 118209782161559) (lf 450611) (lf 6376104027) (lf 3244363)) (node (lf 6375858207) (lf 69823350956063) (lf 876643) (lf 1106046))) (node (node (node (lf 1122439) (lf 13893107776) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 876611) (lf 62129789829200)) (node (node (lf 1204243) (lf 15436071014) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 51132995510293) (lf 3211535)) (node (lf 17593863929864) (lf 279253416822489110) (lf 15101305045) (lf 3211615)) (node (lf 53328528793629) (lf 35738289143840) (lf 60480052543526) (lf 136349643374616))) (node (node (node (lf 110512261177481) (lf 15033172035) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663433) (lf 14832771277) (lf 811059)) (node (lf 46731190509587) (lf 26941189365801) (lf 51682885648406) (lf 3178785)) (node (lf 10404368998033204142098) (lf 12953395353) (lf 69825364451415) (lf 10200743943)) (node (lf 87046201075363972919820304) (lf 5167980613) (lf 136905372803273) (lf 136349911810076)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 3422871587) (lf 98531217821735768159698950) (lf 13429734148749316948012)) (node (node (lf 385055) (lf 14362992726) (lf 385055) (lf 385055)) (lf 1417261) (lf 53331750395977) (lf 69826371108926)) (node (lf 1237015) (lf 132503030849705) (lf 136904298930389) (lf 3277117)) (node (lf 8117414155484147122316) (lf 1548461) (lf 141302345490641) (lf 14228185172))) (node (node (node (lf 13221568645) (lf 13893025846) (lf 13221568645) (lf 13221568645)) (lf 11342749859) (lf 128107668906183) (lf 69826438291503)) (node (node (lf 3288473609) (lf 14228111444) (lf 3288473609) (lf 3288473609)) (lf 3984766962290204688396) (lf 8265082710607389065360) (lf 3260675)) (node (lf 6715326495144419672198) (lf 417811) (lf 423388948615282714) (lf 3178833)) (node (lf 12819112095) (lf 8523341871) (lf 7315677253) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 1679555) (lf 141303419363561)) (node (lf 5570207763) (lf 7449600047) (lf 414377900465750036) (lf 3326223)) (node (lf 14563877015) (lf 1499305) (lf 14832804045) (lf 3318163)) (node (lf 18143888220177) (lf 17248559281) (lf 131407277777063) (lf 100066027552796))) (node (node (node (lf 15944059559941) (lf 16107044931) (lf 15944059559941) (lf 15944059559941)) (lf 26391030841352) (lf 15906480325) (lf 17249018089)) (node (lf 46731190509573) (lf 62125695688745) (lf 122060287959238) (lf 3211559)) (node (lf 10604470418) (lf 34088887402538) (lf 105785658223678075989245982) (lf 11274616839)) (node (lf 88521223381137) (lf 5704884293) (lf 1117020816129196200) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 116559775957036) (lf 1597587) (lf 1597587)) (lf 11476967587) (lf 8486466157489704943750) (lf 15906480301)) (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 33538124898341) (lf 53331750363153) (lf 17248952545)) (node (lf 30238650343447) (lf 132504104607917) (lf 136903762026649) (lf 3227973)) (node (lf 2214846487) (lf 4362592311) (lf 141302345375905) (lf 15033491552))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 11342749829) (lf 8560226109437932765320) (lf 132507192058031)) (node (node (lf 5436219409) (lf 136353804124246) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486564) (lf 6107619411) (lf 3350935)) (node (lf 1253401) (lf 12617810068) (lf 51133398294557) (lf 3227987)) (node (lf 14966579355) (lf 105565935550638) (lf 7248560164) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 13422362691) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427555) (lf 6241787981) (lf 141303419117745)) (node (lf 5570256915) (lf 16040468655) (lf 120960776315076) (lf 3227927)) (node (lf 14563942553) (lf 12953510041) (lf 1008927826794610844) (lf 3211631)) (node (lf 53328528777233) (lf 565315) (lf 127558852591782) (lf 109961632350236))) (node (node (node (lf 42334217805837) (lf 1032259) (lf 42334217805837) (lf 42334217805837)) (lf 15637749925) (lf 15906480269) (lf 2105581)) (node (lf 10537312403) (lf 62125695672361) (lf 999917878962077846) (lf 3162411)) (node (lf 51129505521685) (lf 1548349) (lf 1843297) (lf 12214255623)) (node (lf 123708011454621) (lf 97926090784102505085681668) (lf 7449960547) (lf 11274936360)))) (node (node (node (node (lf 1409359877) (lf 131952938975276) (lf 1409359877) (lf 1409359877)) (lf 24741763391523) (lf 44535120437257) (lf 69826572574827)) (node (node (lf 1433759) (lf 16644694136) (lf 1433759) (lf 1433759)) (lf 59926672416805) (lf 101553901283135817486237712) (lf 141303419248833)) (node (lf 47832447049751) (lf 132504104607889) (lf 9150593986187843240088) (lf 3260743)) (node (lf 4228112411) (lf 35738356211759) (lf 9445746397716005126304) (lf 16107233392))) (node (node (node (lf 73735) (lf 12885450816) (lf 73735) (lf 73735)) (lf 30239321546787) (lf 630851) (lf 62129856946257)) (node (node (lf 10805715081) (lf 136354475212896) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 1744981) (lf 3178765)) (node (lf 18143619751945) (lf 34088551858214) (lf 51132995575837) (lf 3178845)) (node (lf 8191210140627843104918) (lf 35738356260897) (lf 1892455) (lf 117657945423896))) (node (node (node (lf 79790579942186610048679940) (lf 14227767363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486322024707295297670) (lf 5167947789) (lf 9445818464107209818288)) (node (lf 84672462880915) (lf 16040452263) (lf 120960574849172) (lf 3195163)) (node (lf 2080612379) (lf 2040001) (lf 53332690034719) (lf 3342703)) (node (lf 53330676293657) (lf 1614019) (lf 132506789404873) (lf 117658213859356))) (node (node (node (lf 95118293049477) (lf 117661166649416) (lf 95118293049477) (lf 95118293049477)) (lf 3154485291) (lf 647239) (lf 1941693)) (node (lf 117108525703317) (lf 35737416572945) (lf 136903762043093) (lf 3326251)) (node (lf 3394471143134332141580) (lf 35738221912093) (lf 53332555735073) (lf 1597447)) (node (lf 8265006124671624773784) (lf 117111747289221) (lf 1941613) (lf 123156577386536))))) (node (node (node (node (node (lf 1106053) (lf 100067101294636) (lf 1106053) (lf 1106053)) (lf 2885984291) (lf 56630687899719) (lf 7584194605)) (node (node (lf 139271) (lf 14227767375) (lf 139271) (lf 139271)) (lf 96218878664867) (lf 1827023) (lf 8523726910)) (node (lf 14295474325) (lf 91882494582086001678942224) (lf 136903762043081) (lf 3178813)) (node (lf 121506572181645) (lf 12953559213) (lf 53332488618016) (lf 1695751))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 2751766533) (lf 128106595147973) (lf 69826438324327)) (node (node (lf 2214731789) (lf 126458065109076) (lf 2214731789) (lf 2214731789)) (lf 2213825486369090469900) (lf 123709085556881) (lf 3219847)) (node (lf 100615985488019) (lf 3691405347) (lf 6241869907) (lf 3260747)) (node (lf 3468267126628559306774) (lf 4228309039) (lf 811043) (lf 85772107743256))) (node (node (node (lf 1237127) (lf 116561118134336) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 876635) (lf 62129789829168)) (node (node (lf 1543675923) (lf 136355548954736) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 50583239802948) (lf 3244303)) (node (lf 88520954929301) (lf 12282290327) (lf 123709890928797) (lf 3244383)) (node (lf 35736342749209) (lf 292768064666468384) (lf 56631426072614) (lf 10201579544))) (node (node (node (lf 110512261243017) (lf 15033983072) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 15906513101) (lf 679987)) (node (lf 15944596496389) (lf 35737416622125) (lf 47834259308566) (lf 3277089)) (node (lf 87421711769747) (lf 1116998272919339160) (lf 69825364451359) (lf 10201653272)) (node (lf 123705863954589) (lf 5704851525) (lf 136905372803241) (lf 10470015004)))) (node (node (node (node (lf 1204359) (lf 109962706092076) (lf 1204359) (lf 1204359)) (lf 6644097059) (lf 127008023060679) (lf 16175177933)) (node (node (lf 9961593105864873607174) (lf 15033172047) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055131685) (lf 62128917192781) (lf 17249018097)) (node (lf 17044108140563) (lf 132504104607919) (lf 123709622493337) (lf 3350935)) (node (lf 8117414157133615890572) (lf 1548445) (lf 141302345490593) (lf 14362001415))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 11611185315) (lf 128107132035209) (lf 110620845065368920025317422)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 3984766962290204639244) (lf 5839167571) (lf 3285391)) (node (lf 7895918115861830975622) (lf 1548453) (lf 1810525) (lf 3211601)) (node (lf 14966595743) (lf 8523341855) (lf 6644342821) (lf 105563317338136))) (node (node (node (lf 22541666164741) (lf 131954281152576) (lf 22541666164741) (lf 22541666164741)) (lf 88859811120685952352403462) (lf 13826097346) (lf 141303419363537)) (node (lf 1812127763) (lf 4058562945784431853606) (lf 50583239688212) (lf 3178773)) (node (lf 10805780629) (lf 1499289) (lf 121510330736797) (lf 3342687)) (node (lf 35736342732825) (lf 17248559265) (lf 130857454854342) (lf 105563585773596))) (node (node (node (lf 24740957921293) (lf 16107724912) (lf 24740957921293) (lf 24740957921293)) (lf 26391030824968) (lf 13758931085) (lf 17249018073)) (node (lf 10182728842672787832836) (lf 62126769446959) (lf 999917878962077846) (lf 3227943)) (node (lf 1286173) (lf 34088887402522) (lf 123710025162911) (lf 11275395112)) (node (lf 106113677893785) (lf 46734412128261) (lf 1117024664621220008) (lf 11274838056)))) (node (node (node (node (lf 1597603) (lf 117659287601196) (lf 1597603) (lf 1597603)) (lf 11476983971) (lf 1646665) (lf 131957301805228)) (node (node (lf 1695889) (lf 16107044943) (lf 1695889) (lf 1695889)) (lf 59927477723179) (lf 62127843385361) (lf 17248952513)) (node (lf 47830836387863) (lf 132503030833297) (lf 136904298930377) (lf 3293509)) (node (lf 4228128799) (lf 4362592303) (lf 9445746397716005191888) (lf 15435874311))) (node (node (node (lf 13221666949) (lf 131953610063926) (lf 13221666949) (lf 13221666949)) (lf 11611185285) (lf 8560262138234951729288) (lf 131957436039342)) (node (node (lf 2951695242168969035784) (lf 14362329174) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8707709976289488486540) (lf 5839151123) (lf 3178761)) (node (lf 18143619768341) (lf 1499191) (lf 53332555767885) (lf 3277139)) (node (lf 12819095703) (lf 105565935550622) (lf 6577225764) (lf 10201194520))) (node (node (node (lf 40133852274697) (lf 13423370312) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 7315529805) (lf 9445818464107210014928)) (node (lf 3025491222364862709779) (lf 11745452199) (lf 990910679573102740) (lf 3277079)) (node (lf 14563877001) (lf 12282306713) (lf 1826911) (lf 3244399)) (node (lf 53330676293661) (lf 581699) (lf 1071984270166769830) (lf 10469629980))) (node (node (node (lf 9887797112474236461060) (lf 1597566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15637815465) (lf 8707854109071898083468) (lf 2105565)) (node (lf 117108525670547) (lf 35737416605713) (lf 122060220711062) (lf 3195179)) (node (lf 51131384602653) (lf 4362575917) (lf 53332690051153) (lf 12214919222)) (node (lf 123705863905425) (lf 117111747322053) (lf 7449960491) (lf 13892911144)))) (node (node (node (node (lf 2483101701) (lf 136350985551916) (lf 2483101701) (lf 2483101701)) (lf 2751766563) (lf 43985364631620) (lf 62129856929839)) (node (node (lf 1695903) (lf 1032271) (lf 1695903) (lf 1695903)) (lf 59927477755949) (lf 101553901350691461298487312) (lf 1157561459784024256)) (node (lf 84023517438318590189256710) (lf 7084346957107568115856) (lf 9150562459341049888920) (lf 3342663)) (node (lf 6375596059) (lf 35738356211743) (lf 9445746397715736690848) (lf 16643981319))) (node (node (node (lf 188423) (lf 13087801408) (lf 188423) (lf 188423)) (lf 56627600613411) (lf 745549) (lf 62129856946225)) (node (node (lf 11879456905) (lf 15033417824) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 51132995625029) (lf 3195149)) (node (lf 17593863946260) (lf 34088551858198) (lf 12839366271999406604316) (lf 3195229)) (node (lf 1318945) (lf 35738356162593) (lf 61029808365639) (lf 123155503644696))) (node (node (node (lf 79791760533807327459983364) (lf 14228676692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1384489) (lf 7315628109) (lf 9445818464106941382832)) (node (lf 1220629) (lf 16040583343) (lf 1761367) (lf 3244315)) (node (lf 1946378259) (lf 1384601) (lf 69825498701911) (lf 3252619)) (node (lf 53330676293649) (lf 1630403) (lf 132506789404841) (lf 123155772080156))) (node (node (node (lf 112710479093893) (lf 123158724870216) (lf 112710479093893) (lf 112710479093893)) (lf 58827026571307) (lf 778319) (lf 1810621)) (node (lf 10268876933) (lf 62126769446953) (lf 119311441764505) (lf 3178801)) (node (lf 3394471143134332092428) (lf 1423172670715166748) (lf 53332622934096) (lf 1105987)) (node (lf 8265006124671624741008) (lf 918844288368394372) (lf 7584194667) (lf 126455112319016))))) (node (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (lf 3422855203) (lf 98530627489893313900199942) (lf 62129722466349)) (node (node (lf 253969) (lf 14228774996) (lf 253969) (lf 253969)) (lf 11678351531) (lf 1958095) (lf 8523595838)) (node (lf 14295408773) (lf 91882494649641645491191824) (lf 119311441666201) (lf 3195197)) (node (lf 8117414157133615939732) (lf 12953559197) (lf 141302345490653) (lf 1695879))) (node (node (node (lf 4630814725) (lf 109963377180726) (lf 4630814725) (lf 4630814725)) (lf 3020201989) (lf 119311039013063) (lf 61030076833839)) (node (node (lf 5435957261) (lf 131955623329876) (lf 5435957261) (lf 5435957261)) (lf 3984766962290204688420) (lf 132506252353737) (lf 3227907)) (node (lf 118209782145171) (lf 3691405331) (lf 6376087635) (lf 3293515)) (node (lf 10805829787) (lf 4228309023) (lf 7181492323) (lf 92369177608216))) (node (node (node (lf 1368199) (lf 117660629778496) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 12175328519692063703106) (lf 62129789599792)) (node (node (lf 1812111379) (lf 16107159664) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 50583239802900) (lf 3260687)) (node (lf 10268893333) (lf 104465886920854) (lf 15101305037) (lf 3277151)) (node (lf 53328528793625) (lf 35738289045536) (lf 60480052314150) (lf 92369446043676))) (node (node (node (lf 6198790635083801870468) (lf 15435874371) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26391030841380) (lf 14027432077) (lf 6577340466)) (node (lf 46731190542357) (lf 62125695688749) (lf 51682885550102) (lf 3227941)) (node (lf 10604478619) (lf 4228358187) (lf 69825364418591) (lf 10469212167)) (node (lf 123705863954585) (lf 46734143692805) (lf 132506789159081) (lf 94569274638376)))) (node (node (node (node (lf 1335431) (lf 11543371820) (lf 1335431) (lf 1335431)) (lf 3615787041520735256611) (lf 7896134315035445444742) (lf 16175177901)) (node (node (lf 1187975) (lf 15034081376) (lf 1187975) (lf 1187975)) (lf 33538393350187) (lf 53331750395921) (lf 17249018081)) (node (lf 30238247673875) (lf 106114751766697) (lf 136903762026697) (lf 3178821)) (node (lf 1302559) (lf 12684992669) (lf 141302345474265) (lf 14362402902))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (lf 11611218085) (lf 8560262142083443769540) (lf 110621361578709332567638062)) (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 97318390243469) (lf 6107603027) (lf 3293443)) (node (lf 7896026205551489900678) (lf 1548437) (lf 53332555817045) (lf 3244369)) (node (lf 10671579287) (lf 69823216672815) (lf 7315431461) (lf 10201096216))) (node (node (node (lf 40133852209157) (lf 136352327729216) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 1679437) (lf 141303419347177)) (node (lf 3422740499) (lf 11879702699) (lf 121510599237781) (lf 3277077)) (node (lf 14563877013) (lf 2039991) (lf 14832803997) (lf 3178861)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 130857454854310) (lf 10469531676))) (node (node (node (lf 24740957888517) (lf 16643981379) (lf 24740957888517) (lf 24740957888517)) (lf 11879653543) (lf 15906611405) (lf 16712016089)) (node (lf 10268876947) (lf 35737416605737) (lf 122060287959190) (lf 3309863)) (node (lf 51131384569883) (lf 32988704620570) (lf 123160269275294) (lf 11543085063)) (node (lf 123705863938201) (lf 5167947781) (lf 7449976939) (lf 13087604776)))) (node (node (node (node (lf 873787397950718084) (lf 123156845821996) (lf 873787397950718084) (lf 873787397950718084)) (lf 93469629776035) (lf 44535120453701) (lf 1957999)) (node (node (lf 1302663) (lf 16107823216) (lf 1302663) (lf 1302663)) (lf 33538393350181) (lf 62128917192721) (lf 17248821441)) (node (lf 47832447000599) (lf 132504104607913) (lf 123709622395033) (lf 3211591)) (node (lf 6375612447) (lf 4362592287) (lf 8302034753247350751392) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 136351656640566) (lf 13221798021) (lf 13221798021)) (lf 774711505958748292) (lf 8560262142083443769480) (lf 131407076245678)) (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (lf 8707709974640019669132) (lf 6107586579) (lf 3227913)) (node (lf 13745439023113) (lf 34638307680295) (lf 53332555767837) (lf 3293523)) (node (lf 14966579351) (lf 105565935485086) (lf 59380205125668) (lf 13892780056))) (node (node (node (lf 40134926016521) (lf 1695811) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 6241755205) (lf 9445818464107210014896)) (node (lf 10134659219) (lf 12819226795) (lf 120960776315028) (lf 3326231)) (node (lf 7969714099905612644488) (lf 1581225) (lf 53332690034775) (lf 3285391)) (node (lf 35736342700049) (lf 680003) (lf 130857387475110) (lf 13892812828))) (node (node (node (lf 95118293082253) (lf 13893173320) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 1695823) (lf 2105533)) (node (lf 14295408787) (lf 62126769446957) (lf 123709622509781) (lf 3244331)) (node (lf 2213753419977885646860) (lf 4362575901) (lf 53332690051105) (lf 12885426183)) (node (lf 123708011454609) (lf 112713432342661) (lf 7181459499) (lf 116559507521576)))) (node (node (node (node (lf 4630585349) (lf 11543756844) (lf 4630585349) (lf 4630585349)) (lf 3020202019) (lf 40136872591368) (lf 69826572574823)) (node (node (lf 1695919) (lf 1695870) (lf 1695919) (lf 1695919)) (lf 33538124849165) (lf 123709085556937) (lf 3162371)) (node (lf 84023517546408279781031942) (lf 8855234388183685070992) (lf 9150593986187843141784) (lf 3162443)) (node (lf 4228112407) (lf 69823350956087) (lf 9445746396616225063072) (lf 16644104312))) (node (node (node (lf 319495) (lf 109964048269376) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 876621) (lf 62129856716849)) (node (node (lf 11879587985) (lf 131956831289446) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 51132995624981) (lf 3326221)) (node (lf 13745371906056) (lf 30239925518358) (lf 12839352759550854397980) (lf 3244381)) (node (lf 18144022470681) (lf 292768064666468384) (lf 61029808136231) (lf 126454038577176))) (node (node (node (lf 79791760605864921497911300) (lf 14362001475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663461) (lf 3984911095072614285324) (lf 9445818463007429755056)) (node (lf 15944596496403) (lf 8781505959783715651750) (lf 52232641372183) (lf 3277083)) (node (lf 6107144219) (lf 2039977) (lf 53332690001951) (lf 3187075)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 136904835915977) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 131954818023496) (lf 112711552966797) (lf 112711552966797)) (lf 3020251171) (lf 909391) (lf 140753327849660)) (node (lf 14295441557) (lf 62125695639569) (lf 123709622509769) (lf 3260721)) (node (lf 86322065875085) (lf 12953559197) (lf 436900847076114464) (lf 1597575)) (node (lf 8265006124671490523280) (lf 954873085387358340) (lf 62129722712109) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p2295253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19463288875113e113422788730f422274199821904e6200c2f686390c1a16d42dc86610b461314296867f139a1a4c42888bd0a5e111c38f87210d421a943a786c30c160bbc1ba826d1332099a328c33101ba21d444f844d089e21cc3d0889d1266132426686610cca12bc25884bd0ca20e2c40f8227043e1c9630088e48ca3037426486610cca133425e85fb0a5a24f445a8651097621d444f844d089e21cc44e867f06ba0d5c1a5827510a220e41c9833d021627f4463869d0c0a15cc40f872505660ddc13c836a93fb227c3d188750bba1a4c208852109e1194606e8875113e113440185ed0c1a27f449984cd044614b440f838b0cfe194434982b9117a01fc4ffc9310fc927f606e8219126527de33589f693f70bf44fcc05904d927de1ad885110ea227c226836106be1f14401805913e627d407387e511b60e3433f49f580b227d41c687e5039a050a4fac67f0a5a27724f9c60d0c26231c40f82f713e3088c13649ef8b4216c24f6c3e50b7127ae11c826693d3076c09e49b181b226c24f3c393078127961f28933926616d24f1c2fd079127861f2893c93bf14dc4eec3e50999276e46d83870cfd27661c983c293af076c4e949d5839e274e02c814293a30f9420e4991913e0f9420e84031321273e03f818c939b1a540ff49cb88e606324e4c3170cbd271e28b895a938b184c33f498790ea227c4c3844c87ef0fdc0168474937f21d444f88db02da03743d188730f4222741978331020a040407c80f30cfe22ac3e28017040201e4428834906ae1a5434b88391006231c45e8323038e076419d833d047208fc09c89b7042e023413c86c106d61a84382837d05e60886110826c80f321d444f88db0cfe11340de81db038a075c45e8693118e26fc03c84c907ca220c24f847500fe207c4e1c2f713830dd41e04079917a05b4227889f0f4621cc3d0889d095a12c445a872507ca0fc44418003093e13fc35184750b2e1a9403c856d0d86028415d808c8e4b12bc33084cd0b6214f42fe87410d5b111c3568724937f0f7c23684c9031219940ac836d06e20dd413c82b7103d26f61e183c706ea0b844ddc81f137301fc15c49b78646043c08980030d461a94361808d136b08fc1d2833a935f21d444f844d02860164441813d021604cc4d78851069220e408b88b5136e14b42a3854b117a26d445549b790ea227c226867f0d2e22f44d988ab0a6e26d626385810cc2155427a8403081a230c12185c493670fd427c84d2935f19a412e83b906ee0d944d483c305c20bbc1c8881f068e0acc1a2c2d5042a0a220a3c0d7136219d443a889f089a0cc419781470f8a042c06e87a306960d241a2880310a226bc00b8101136526be06e87c5042e09e44d789b38fca073409e49af81ba04f40de81db031222f403f8693103e231c17789ae936306bc0b549af80d201fc40f82230c0a0aa24d6c059027d26ae0e6837307920bbc1c5881e93530f241e081cd07261f141a68838934f0bbc1e0839107260d1c41c49a5892210824d1c8e90cfd2686121833a933f00f401f833e933b090c133499b848609a24ccc3c9078202a416381950119265e058826704da0b1c04686c10d421b8c39581e100b212624cac1ad017e02824c9c60d0ca926462e685d305b618d24c7c39f078126363eb87d108990c2e18580a0931701841fc8434931309442e7498791d60fd4269430d86360c3405049858d421c7c22344bd8cce12f42d849838b4216ca4c0c7610d4525fe24b864883ff19fc306844c83f707ec04881fe92fb02ac05483c692f717bc2f985b092f306cc2b74977895a138a4bac41f015a10724b9c8a70d26228a4b8c3a90679258e28b896292df187c321496d881a13d24b5c5490f4925a6390844692cf04144aa45f78bee0dc24b2c3a910a1258e0f7815692c31574343495f8bc619c24aec38d0665256e24f859e92b3129c28b859e92af03ec4aac54f09ad254e1c58951845a0cca4a7c38b129b183c33f493b862224ea38dc7570e35252e1c983be929310342784947871620324a2c5a10b69250e00b83db07ba10d2168c2d1035602824a0c68f109124fe475867e927b12b4264493b8c1e197a49cc40d0ba524de36886db8ec21b6a49ac0f701b524ce33084c8861f24cc1878311109924ce4038317103524c629b84cc925f1b4437ac7610de9217642e8016925b1e2c44380a092570e0433f492986b2249e1ae87ea924b0d841ae880092470d5c3d34921872623d248fc2ef101924761d486869237023422386c30ec21c8248cc54509ad245e235867e922b142c489c54309ad2446237844c921f150c28684d6921b07541e1490b8a6e07542c0490985fa0f1a483c1af01b204aa482c55d0b01240e1778901839a0f2247fc5550d0523f60ed83c681e303c426b46b5811a017c360875f0d6923ee082833291f3170c331833e8d971c74359c08d0d661b2a12dc21504b523de0ed83c284270ae415a8213051123d617783be91e7001c008823691e3000c04686a30ec21b0a477c00311db1aa435348eb8a961132474c5470899239e06e833291cb000c22386a70eba1c8a471c6c10ebe1bf2470c2430b86237e331833a91bb045c27248db8aa2113246cc2470c42170a46bc11b0abe0e7446ac4e30cca0cf2469c48d11a314e42c248cf8a62155c2c048cd86ea0e4c465c2f70781) (q (ReplayFast.packedGroup 6 0x21444d38375103e01fc0c589b1043200444018391072620e44f58346934f058442889a7138f06f41e449a786620cb41c68875113e236c008880302c22144226818d030e01fc03e89b1103e269c1088236937f0c8c19d432d865a26f64c487e4937723241b087c5069e26de41c89a9872627da4c4c01110060584428837700a221d444f844d089e1e8444e8989118e18341b388bd0a6e07541fb82fb05d20f0c2c283970936268e046872b0ebe1b024c4c37705fa26a249dc32307260a1e08b833c8023280414382e106ba1f140b0885100221f941b4c377120100460b0885107260a1c1708011043221d444f844d0f460e34199826f01e6040400b83c7042e26fc3098078850f004410c816110a221d444f844d0f460da41a5883906460e4c14387e5071a0ccc0798101002e085c13c836b06ea207c474c61313710a1e028888302c22144008821906ba0da41a58839050e0e4c3e2825d0f4222740e680e7027a050c089804b003a09dc2f385e1118e230c1e3824706021ad21b4c16110a208e41438a00859f0bdc1e4428786460e4c19d4079859e0a1a008c16110a221d444f844d00f2231c3068011103e0dd4474835d06ce1f1445e81db06d20f0a474c0511106179c0b088510022207c1ba8875113e1134250860d071a19dc33e87e50cbe0b841fb88bd0d4a252c50046a5837a07344e387c487ef07541e44369872628021b3c6931345004602888830bce21d444f844d0942183425d838b045e24ec188835d066619d44dc82b30cb20fdc16c810900220a2203cc16110a221d444f844d00f217ec302881f071608bc1ae83330f8a0d2c41c839313ee1f940bcc9bf137901e60b0885100a2220c43a889f089a260c2d988c30b4a17840bc881f0716184c117835d06661f1406e834b10720e4c03c417986ea0bdc1e086450726185c4c4883882c305841ab880282c30e0443a889f089a113c43987a1113a0da419980dd06920d6441c87c502f205841118225103e184c1b3821d0fca19040e788bd0d2e268a320c143027a014c4db43678c2626e41e589da82f30e041b483590f8a0d2441c833301ba21d444f844d10e61e8444e82e106ce22f40bc87e511b627d44e68673118e0bcc4dd4179839e24c40a183f104ca05e21b3c89f10ea23a434b836686d30e0443a889f089a113c43987a1113a0864352834906b20cc441c87c50c8227d43f28a0707e205e445e88e906cf27cc4d1417981ce0c8c0e78537028604f42638263015626dc330833b041e0d9c1b481788c830d643e2838110ea227c22686750d2a1a5c1e688c7117a0bcc40f8641139e1f92320c1cf01ce14dc2c284c70c8219842d949f5913e21d446d89db13e707fc30988c705e6207a4c8c09304251a9610c8875113e1134227816184da099c43987a1113a0d241ac88390f8a0c8c11f823b00a601344db833d074e023436186a50d461c8400180e1096203540b086670b46111a392c46508c619fa391c4ad098d1c7e1a488388d9b0d643e246a985de0f22350c0e713a919461918393134101463288051119221d444f844d01ba0d7c401836106b61f14428805901ce27cc3f288db071a19fc199868d0432231c17e826c8ca30144464865106be200a328c9e500a223241f28875113e1134111881f0c260d841ad87c510a201644fa868d0d1e231c45e864d8922108a25ec4910b090146392880307ca21cc3d08051107212f449984c9127a087411284b100060d241a686a310a21f143528059135a1b440a181c5023d12f602888390e4a200c32883e5097a08641a689450f8a230c02c8269083e08e420185d2897b0374199834d071a1f1407387e480a31c9440183e510ea227c22683350646193425e8051118e1a8440f86a7844618142dc46a18716184c350405187ca1c9419a83230c9a12f44018875113e113430680510446207c1c586a1866619fc06e852d099912f6401866910ea227c226844f10e61e8444e86770666037449984c9099a08741128661095e12c425e80030d4e1aa439184470bfa231c34a869306ca22f407c89fe8c9b0f9420a84bb10ea227c226844f10e61e8444e8219140e25142dc87e5118617ec46d838d0cfe193402888c70c0a207c11a807f07fe11d2028c3e50b7217ec43a889f113a1e84439844d089e281c3f288db071a19fc49985b50cc213144a288c30b460c8c19a8725100619a432886950d2621441b288bd072604cc297833b067a111c11c80c50e3e174c35084030d9a107c02880ec8c9b19441f284891322107432684030b991c961f28875113e113422788730f4222743928219045e207c50385b90fca17ec30288db071a231c1ae867f06ae0d2c34987c510a220e445e8375072623da500c34b10711c961f28875113e113422788730f4222741ab834b06ba214441c87c506460e4c19d8a0106660e341c587e5103e039c3924a0190ea227c22680dd065e24cc26484cd0406198425e85fb00f327dc3f28079137927de1bb89988e4b281c26484cd044e087c3308665095e12c439284bc8ca30f9420a89f714021942503c9330b6a03ac07186610b46169400184c50d4e14cc3548a058e46111a500c38b103e0e343f2838110a20dcc5004a0386960d742ee88390f8a230c0e685a1128a252c14d85b0940326a4177880306960d7441c87c513fb0e4c4ccc1cd0785) (ReplayFast.packedGroup 6 0x24424d7c03d135d1c8623f8720936f0f644db49cd86f6273235ac03b0d6905862a08160932b14144a4498b8a22262a4b8c32312e1093601f824c849300fc124424b807e092a25cc3d7097118be23f862e893711e424d462d88fe18b2318c47f0c6115ae23e856a8ad311f42b443f387a60fca02fc03b00bd017601d805c80b700ec02d440b8082102a204c0410811101e0208406893311e424c449d88f2127208fc03d023d047601e811c895712144ca40678086019a16ac481095504b6022812c82630114098412b808a04aa097c045025d096e16a825a84b3011c12c456f890a15ba1fec3db07f90ffe1ed83fe8c6b121c31a4571890a15c2209c3dd0825103e1ee840e8c6f121c31b441187ba10424bcc48512f1241e0228906944b12142408a249463187c517c5a10b8528b627a888a945710342e64a29895a27d2363c6c70119289e08e89818006260436846a38d46000a512c597111d288e1f2841e91db042c27843158c86192430d82ff12350b4605f82d086130c5418480a0876b058c00188ed0db90ece1da809b07651c86223862d0e421d843a946ff8dfe1d5c3724a218aaa13aa50fc46f08e20ad2231c46308de196a50ec5670ac6246a50dc4c10989285e50b808c9433185c2eb4a178d821d7c37144f3881a13ca363c7570d8d137e26f85c49417086415c491194162442200c3db080128560258436942712b426244c18cc213042da4a11890e120c2ea49119222197a507c6170d0928362348463085d23fe30b88fe94170f6c1ee842e9413042c0dd4a07890e120432e4a03895a1392500c10b0aaa13ba4ffc4b30aae13820f5c07703d6063234fc75f0d3e000a389c75d0e251ade3ae86b693eb045c27149f389ae22aa394c729088d27be00888aa93b713e44aa49cf89f2135a4ddc493084126de2d385a911c926be089810f11e126ae1f289ee930f042c49fc55509e923ae11e85c491c710142e248db860619de471808c86cf073c2c241ff802222ac08280ff0fca1f140ff88c900a21a4442883770d1e22f40e7834f13b220e20ffc011115603fc3e281050fca014433b867301ba0cc41b3888303fe200c4d789d5039a051e0a388bc86cf004445580510cee19cc4c38509117a073c4d7880303ff0d5c1a589b710a1051e34b885080a3227c43a8011115623ac226805106e624fc309846b103e136c1bc814680a3004445581ff117a21d444f844d1376231c306836711b61f141c088510716207c1c687e509460144475832f09b60f7c4e789ab1005273e501834b0cbe20e4170894a937707fc45e88db0f8a014444f8875002222ac475844d137624fc309846b103e134c26d850901ba220c167885106ae274c40149bb80a20e041c58851059e207a48ac32f12291b0e361808c934f0d6c428464185de27c20ffc8db0f8a014444f8875002222ac475844d0f46269c26d80dd020a03dc08387e5002e08044dd893f03fe184c463881f06f227344288357100621cc3d0889d02860134320871e939b0bdc1fb49bb90ea0044455889f11d6269c19784da934f014400888ab10ea227c22683df08d6118449f837307020e341c588510fca207c1fb86a905c20bdc40188c71406197a4cbc405131316842e048db80a2227c43a8011115623ac22680ff09b611ac49f837307020e2c428881f0d520d7440146a5802222ac18fc511130d05e626d83df083d01460288803002222ac43a889f089a05e4235893f07020e341ae88510fca07343e2417980a2200c44f8875002222ac47584db065a1f1408283570fca0734428405184ba06f444f8875002222ac475844d00a21f1418f88bd065a11ac49f86a50fca07540bc46a590ea227c00888ab089a23ac196846b071a24fa196c4d3029e136a18fc50d02c10146028838d0fca07340bcc38110a105862cf846109a5014644f8875002222ac475844d127e1c940ff861308d6134c26d8051028f04143f24051837a227c0e681cf10a222f427b859b0ae2024404d81b9063e0f3a008c875113e11340b088510022200c0a388c900a20d3c41c8393065a1f9446d81790cfe07fc30988c7103e0bf44e0467d836605aa0bcc051065a1f940b08851028e23241a78839072619cc0bc432d82c221440a389ba80a3051c4648011100605844288051110621d444f844d06e60e3433b867d07161f9440f86a5117a075419649218bbe19c2352c6a5065b0d3c4908838828f0044401816110a201444418875113e11340a3832d06e60e3433e838b0fca207c17783f7117a1a941e4432d93120cb419981470022200c0b0885110ea227c226844f0f4222743f288db01f219fc0ff87c50bf6184c463881f05fa088c1ba83c903b607141e089970c91051e008880302c219a41968875113e11343d186730cee0ccc4d389890fca03cc07c8101002e0d940a3817907220d1c11c821504ce26f4111881e937b01fc15b4179865a0ccc0b0885110ea227c0bc844c934f0cb433b86730022200c0b0885110ea227c22682e105de207c4dc89bc865b0044401816110a201444418875113e113419688db071a0cc44d382e105fa0bbc463881f0c1a128403f818b04260ad44d882d505b20b5c32c83470bb620e432888c2934f0cc4196838d10ea227c46d816110a211344d38375103e01fc0c681bd078e0cb443a889f11b60e34198844d02c2))) (q (q (ReplayFast.packedGroup 6 0x212c0858995107e01642488a69016a09b4151864894f729fc53d869112c929ee145838b14fe1a4453d884494ff0e2c1ad8a7d8cfe184c4218855002a1e1a53dc69112821a3441d884110a2213453d89a514fe0c8c3e68287134225c4423884b0216265441f89d301ba061c0ac836c94d301645348a3c934b0c8c53c88410eee071c0ec86b30e3a0a1c4d08971108e102c425810b027226544d2883e94f70c8c348885114f22504420883b0eee29ec53e837d14ff039c0a1804d00a628f253ec32310761ddc38489710676043c11d88ef009a29a253dc1cf038e07641be87070d8529e611f833a8827104c19a83b906c929de08080f30ef929d6280883c94e318144f64a658bbe289628286708faf1a141b882c50bea02343ac862c8827104c3eb8a25071e1edc52b866d0f8a0e4c4b8810b0f8a1a3c3de86870aaa157427787ba94af21545324a25871e295c5124a5f821625c252bc9ef07260c8c346868f12e20cec52b8a5f03b60f1c17d82fd04c6225443589f514d303a40a14a5f86460e4c19d823f12e2044c085899f13420a1c431888d115a22dc45c899505fa21f41e3805903ae28f443883e7083d296e246891a94af228c52e88a6944b19fc02886130c1e296c42a8a571449296e1c984850902225c2cd82fd11fa223a516c10b1459295e1c98013002a0f741918971050e268419d810b0ebe1d7411c850109ea175c2b7809b0c6928961c98a57144a297444b4a5787260c8c1438a568faf104c19a87d70f6e1e941c58a5b06ee29a442a47d78fae1a3434783931352297a536c9f70fb1217600186f905051f5e209833510ba26a43eb485d94b60e2c42ac67f0c26002a209c41310aa0e34080818d005e0cca42ac39314da0e4c42e89f70f91104e42a84130892025404e8083071a06340c480f302d5104e1c9841314db27043d4441388260e341c98a710d1e1a345364a7194e219fa539c013002a1cf2538c39306460a1c4d0833b0472270440a88190a0229b43b8c5d90c1a174c009801507b9104e538841310ba1dc2538c85d0f5124de0668163126e0472209c4130d1e1a341c98a6c94df17ec3244a6d9382205c52e881a88270e3433f80510ce2104c536495b8432239a209c5e30bbe1854235846512b611cc0c6818901e626c40b5897909de02442098067086129b6191839f050e25c40858a6d102a270617789c094db19fc27884ef082220f430a846508e6167c4bc818894d719fc3098a40947b0ea41918a3d12e1296e1dc836514b61e941c5837714ca29a634687c50f82299e17e898e94cb19fc3098a63802a2986009877e94b70e4c4d4838b14b61a3c3468a5f8fba1f8452ec1db1211296e33f8613002a004c3ab4a599402160252bc38b0cfe01443098971002a004c085875f07ba13c252ac0591349294e33f86130f2700543c94a5186b61faa527c35b0f5929361bc8a4b85de0f02524ca190d09291e1408720947b0cec4fac23f147921d625689f490cb27f443285150a0a21d452349f58aba27d243ac4ad10ea27d42ae801090cb2194523850110ea0d6c07389d5107d291e1ad8846948b0c8c1b5836d0d0e09fc29483b494870d6c4104a41802a004c3be49418d2225023f7c1cf027a1fbc0a14a3f84f623c23f7c053009a0c8c19d87ef147b08ec4d74a3b8446260a51cc223133928de08584ef146b15543434a3387ce13324fec35b0f99219608b886492d321c4210487586b62122438c47b0d96102a436c9030f9521a617b864890cb25c4008486186ee0dd43e4485590aa1f243e3885d85de0dd44f3485586ee21544d487a690b309fc1b5485593fa1ea417789e6907b1a34412c5d90ce1202e1ad88448fdf0c8c13d836a835f1fcc3f688f0826306bc06c81308fa3218c446879111e11ec623684da8f4711bc23584da8f3f168c333479b8b4a199a3c9c0130ec11e2e1ed84da8f0f004c3b440178f36005a3c1c79310151dfe3b287b08efb1e7c3f7477b8eea1f423b4c7790ef51d863c5885c8ebf1e3c3b0475d8f2e1d7a3abc7690eb91d2e3d187568e931db43a5473d8ee21d22386c7830e7911363c3844c807300e438643dd80920f721e8c77d07a1096e023825a8827120c209440f8906103a208c48308211ce63c38738881711ec205440988f61022203c47b080d102e1ea840a88130f54204440787aa101a226c77f0899005600a844c8017002c22640138026113200bc86d002d202e43280168f631ec400b47ef90e2005a3e8c825002d1dee41e80168ec3218400b475f90d2005a3aec7d1002d1d5e43a80168e971fbc00b47499016005a39ec855002d1ce642c80168e1b1dec00b43dd87ba005a1e8c3d1002d112e225801687b70f6c00b46b18e1a1ac2381c70d0e051bee38686fa8de31c3437846e18e1a1b8236bc70d0dad1afe38686be8d731c3435c44b98e9612e2223c74b088d02363a5808c80071d2c00147158e961c5239bc74b0e911aae3ab86aa8e4f1d7439346ed8eba1bb2373c75d0dcd1b4e3ae86d28e331d7438c47358ec225a2351c7610d451cce3b0873c8e231d8438847078ec21c1a35ec7610d791b063af86c08de71d7c37946d98ebe1b6225cc73709711c9e39984b88d931ce425c46c58e6a12e2223c727088d0236364808c8d831b0404646af8d8a0232001c6af00051aae35580028d631ac40014911940e) (ReplayFast.packedGroup 6 0x1cd258bc27f04120c1c1334b1595ea0ea44d087d68b170d2441a41e3959a2c4c57a84c70cce14d42bb87350be61a0a0d9cb13160e2adc57a8ae50d862c540d9813d13a6050c025804d147a078c218c32906561a8a0f1cb0b0d8618e4589866906921a740f18b170d45078e41f810b096204442648667108e0f7c2d084ff10961034218858b09d906ce5838af5156e2b9436086e30d862c4c0f1852b03652c7e0ba84c68a5712bc0af853315fe14aa58ec3a9050e2c6e3438b1995fe15a258bcb13036616942578666962b2b945898b0715ea2c42589c3d707a61322588cab715d32ba4361439585d20e541e04b0f90a22c3634a88c69617208434b88309613058c3eb4b0795f226f409e4b0585f6075c1e34b03838a068409e4b018e6a1d1c2b4872308ae24f257fc4af0a46131a4f4c39907722bd42b981db155a27a434e83c70c720ba436386d5023e0cac25880cd0cce16843eb4aef95de2ba2542c1d915092bf6257852f0ab214aa102c329043608141be836e95f712b425889819302047a1dac529076926f60d089bc95f306540cb868695ef285c0f143b5819a0ed257ac47f08fa1a0a579c3d707b2199a576caed0d852a1602982ff15092bc62b089bc95df03840748aed8d462bae194821d0b4a13043334ae9959a06ca573c5ff0c0e1cd2546c6490c8a12345464ae587562b863118684836706cc56fc66506520cac26483f10d4506ce5288ad3036624ca528c21d044a1a8c25886670b5a13224d4cad30b7206ce1f5873480e301c43fb8801069e29443f4839313521e9c0d989f70f8e0e3433f8ad90c261f9c1ba89d88367076c0e687fb0f8e0e3433f8ad90e4a11cc2cf859b031214040d9857095b31fd456c49a98f4e1a44347868d0fd61fec40187ff03b626a43e389d906ea19b43f3886d01ba2b7a436c38d0fea06344a9807f00f621b256fc7a715be25c43fc810b15c21fc424883e509e2100c20e4ae38c2e173a570c949158e1ff250cc6850472286256fc11713d12b763018a0495b70f942644ad980160054436c0130e910da6146836a80e301c4436836895af187c3414ad58b0618fc3444ad38bfa2b462d185b2959f042c09e4acd895e14bc2634acb8c8e15e43444ac38c3617f432249bd875a1a1a1b4c3690f8601444de8381071a213c540cabf0fc526f61b48051106e1fbc40e89bd14ef0e644e04369906e0da44dec349109d0da641b87c306d2231446483991502183c4de89f70fc526f61c5889b113201fc0c68189066229dc07989b102d626f40d88215068d0da61b48a81958620721b4c2fd0f862a041b487e2950318e41dc838b113619cc44c807f031a062419880f302d62a04564c09b01220c82563c39915152b160258142958727041cc88c895830d3c416479380161e4a55fc39913ed2af611c810b068d29a64218a6895732ae430786131577225c42a8013002a005a55cc38f0c1e1f8255bc03d007604fa55ac4e10d06100c552c6170b99296652c813c953f0e841d186ae90db01c454f8aa510d92a4624d89850e55290e24e86b10e6121b65218a91069e20d4559837307160e344368804956719fc558c60d15452a9654f8071154a290e1a78a42954b2a441a78aa4955f0e643434aad87322582555c2230b652aa61f28422954f076c0e687dc954b0bf45528373071a24043e54aa58cfe01441cc8aa30c2627044024aa39056005400580130ef52a7e038868d153e0d3c41a4a9f8d2201c454f834f10412a860738537098d2a7e548834f05fa1a3c418883903b60e641e34a9d87be16d254dc2db0c692a661c3818c952f14bc54ac5350e512a4e1cc83c095230d3c3d54a8f8926122c5434a8d8c361cd2545c61f0d092306357871908111dc612184138b421712038c4130ee201c41d488c880e3213c46088c900e223141c08a6b913619fc306889894830e144a6407191521f0c03888bb11360e0433f889908ca28d42cd4899801629023f7c89b14d501c644c886f15161fbc3f1838700e217ec33f4a8b913620741c28a6b90aa29aa544c08d0d8e1be436f828302c60dc2460c8a90f86213c34b88bb11921a54462889910de0e0446087ef0fc618140384a878ab2158448d47ef86f2039c3f7407185e60c8c53c88990f3a21bc4b886870d0a156430d807101ba03a409a8137031a28f40348a85892e02d2038c0711507014c0ec814280e325c40898a3d0d661ca4246853500e20fb422f48c1909e232434b88bb064620743398a830fc61a84460888095070e0444d83cb15020cc411a818d00fe2902540c89b066626e400a8a7691830a1c4d089710d0e22cc460810b14ff15544b64a4f828604f402989ae8ee3104c3b88a4e94f709fc2d4820e94eb013413440d58962043c06a42ad85e201b41564a73910e0e14529c85514a529be408881b0c1a26960058a72932b0bfc13649418962131a3b8c7710752269a3b8c35b14f61dc442489410646265442682871342211c53a884a932b201c1798287108e14042cf860509121922432ca6f0cfd1dc64288941100e21144d288430646265442689a10676212c11c883d10ca0e3433f860d00161dc24cac84110760c8c1798994934b210c0e787cd071a19fc02889a5109a1834534c0150026002c3b4494186461a444a0868d108a20ec4208807109a214417989a5132b0a1c4d08971108e)) (q (ReplayFast.packedGroup 6 0x86422d834915e6272c4b88a3d026e26524e5caa313961f2a25fcaa30c26201222dca7d097e014c13641e395ea2c1c55b8ae503c61acc3a686c316262c4422d839107322bfc1c0838b0db62cdc403852b15ce2bda57fc67f0bf62bdc17083cf14f9116e5898af50d0e1a1457f85690c3612b422d4a7d94fa2cda57bcab70d661cc43618b130c92191458a84990c36274c39a852b15ed2c465728b0715ea078c5898b10967729f44034b3983b60f2259bc2f305fa201a59ac3b1075e1b0a574c5610d0d2a3610e85b294c701fc4dc8331031926c614582368c3b014c0efc1d70285021603880850c3a1f140ef89b094c31edc53141df8f5a1a5c3de8af10ec61ebc1a487ab06460ea44b8833b04761a1c4b080c50ab204740ef86d101d61a8a4d8c7c50f5a1a5c3de86950f822b345788ae50f6a1d8c3d781df126214dc4d882ff15d126c65788ae50f6a1d8c3d78a5108b2194c34386850c3618ec54386e383a616120efc7ad0d2e1ef434a87c115e22b943da87630f5e19a43d286530d0e1a1454589610c3626c452882ff0c7e1b0454386e30a6a077c2c249b18f761efc2aa83810d2e29841f68187136213d4277840d0a4129862fd86950f821edc53086050f5129861c083cb166129463248a8d092e1b0a329c3a906921eaa30ec7c5073218743e086930f7a1a1c53b87a9121a1e941c7865301ba063403d807f0f6e254c53046538d261ef448687a5071e183c32982e114a124361bb890c94a31edc59883ed14a20632598c22d13720052329c60f07161a4c3de87b7078e07542bb87a5099a0f7c59887b707da0cc400a807f1372194c23a461d8f8a0e641dc87b70f6a1d8c3d786690c720bf434e8573158e1a145728a770782186c3d4837306ee1e9430e80dd166306344a98a51866600bc03f8a608c3b0e641e08377078e2be43438aff14a21bf42fb856912fa12c43a2826d04d61b4c3768203049a04744b845f795fe131c54a89e8803b099c00e826a87db03cc080877e83671a8c47786c30c3a2812042c0710366037407380e101d2021400886db0bee08141998b3114ee0fb2598cb310d261f8444b881b031a254c03f82351667004c00b4b31911e1f7440b818d12a601fc11a80130f052c2e136813b078d17de06e85f700a60bfc57746db961229dc59245f795ca2bd406e84310bee2cc417984be8bef1a5c1a48863147a2c2a25fc7cd10762cc41998777031a28f410c802f04ce12fc35186eb0d8609341d68a8a897f0a2c1008236886303741cc82fd0666242410c813b04d9021607480e101ce03740088af10db62c94042843100a607645778089164a037417880b30b0616142ac84bf0a6a2cc434a83490fc221ac41a818706460ea44d081590d0a17dc3904b31964a1e1e3e688430666201c0c6802f12a601fc3c34aef84da2bb610c8332886303a457a8aef0eee10c457683ab165f0afc3424aed90761ddc07480e115d92c9e02c826895df1a541a4886b147a20d2218c0e7164a2bd407480e101ba1f3441d8333030e28f410c882104ce08e44d88347072206c41db868505762c9a042caf50ae619a431c869d06922bcc577808500a6076417f849704da09ac2c186470b0a080c2ac861b08612bbe1a48af315ca2bd45788a3d0ee62bbc3614af395e60c8c4114b2d8a5e160236dcaf515e20384073866907720e640ed8aad0d0e2c1448483c70ab20ba459486c30db6058c57a8b290d5e1c6436386d5011a1d64361868501d203841b28335023e050402c8263080e2cb435183d9088617143164b2d95ea0ca43eb8b2b8b521712593caeb164d2ca601e803b02812c9e361808d0d461d641e98443128a18b2592c381071a1f32591c55b0b0106ce03881b300212c76463869311792c5e23c847f0c8d2c56229845109992c261c5838d0f9117de2fb866696031ca4358879b86521e6a56fc47908fa160a36ec04d004e09b222dca950e6906ce3348af5156e2c1c58981b307720e643438685160a27dc57f845b0dba1bf4315862914a215a43a186db0e6a2a5433284b116112a5626384570991294658984ad127a131c22b89e98d5a1d0429e46fd95fe1b04363873b0e8e15a4256893d098e115c29e46dd87322c145898b07156e2bd40ed89e90286013451e445b95ea19a431c8ae50c361a7436186c70ae62c020d9c1b31506116c0f1c053028602c40578a8301122c4c5838ab704d6191c136861f0406078c33283230656132412680270db31a8c37541e384062c4c52886eb0e862c7412641b38366078c22dc20507db2124349884c840b1a5c34a88b883c72c4c5838ab715ea2b340f189d3027a050c0268a3d040a0eac3428961058a18a41f683710cca0ca419584c708631ac454a43ed959a2c4c066811f0da21b6c39a81630a6a24c41b7c4510b0908165898af50d8610c457a86af0e321b1c36a8acd040a047c256855d09c2199c34185bd081108163618b130962132433383eb0b461cd20f1cacd16262c1c55b8af5039e078c1d586870d0a15dc31582c50c520afc26684c70cca12c43eb836b02c61b7436f86d90d5a1c141f6845b08b20df4477821b0551078e5898b07156e2bd43618adf160e2bd455b86c70daa1b0c36d86c10e0a1bf40e78acd1626078c33084ad0962058c58a811f027e0134351820516262c5c1b7837d12660fac2d98b218c02) (ReplayFast.packedGroup 6 0x2b762fe8adc97470f8c20e4ba1821613b25cfc4d909ae152c1fe4a5b892e296a5cec117050e19942714b9b8cbe195416986369733178c5124b778cca2bda108c5d304222dda5cbc6050c892e562878920972712443244b9181ce277a5c7c1ad0ae12e3646c89ae971713ec27584f1036e15ba5c4c39d170f07241e14b85867e0cec355819f0daa047218cc4a108e90c2e18c830a97071a6433885d90bc610425c0c4070e322812365c5c30b820904365840696ff06a40954b7d89a6135c01a83fc81cb0134072814296cf18045b344b3896612d44724115822a0444478499d84460bcc4ce4b7b864a0c9c3514b798aba1a0a5bbc5d30b9a0b6c12c4b758a0219c2370c5b10cc213122f8c699094e14542cf40cd86da03341b5836d0be2058c370872896e7039c0e689d296e30e24079833292030bf44804b6f8be6199a5b6c3a912c12dae19183a913412d0e4468b4296d321f420688ac96cf168c5554193832606842c04191872e06441e146f58dea1d4c3164b6586620ae25b1c10101e61d825b0c32b16bf12c43334b5d85920afc133419183220db25adc2bf0e412d662d185b0936b0c8c4da49958646044c4ca4b57940a16944774b558ece1f3c48d4b538e6a2cd4570891a96a30ba41d083c0969f176c12a85ce969b0fc41128932968f0c8c5a34b4b864626825a4c3a90d092d1e1d48370860f1c041834b458c521a125a1c79110c6246a5a0c2fb03ae0f2259fc61b0d092cf60cc836c951b1f7407981010f05294e4b8881e948b0f5c1e984c4933f267c3b9496988f211fc32142a58b4a2a3214acab71626246a038c071010a0a543d382a50ffe25a43f5886d870221b24b4c803157e1f1c1c6886d8cfe183456c42a58f4e0a5415287eb10062b943f6876b0fe60e0433f85fb15b2113c39286130fce21b434386850aaa186c2cd87fb0ab22a1c57882f914a121b61d482cf86921fa2152c2a50cfe014456c83990c26270c3f342a586e60e2c1c687e70f8e073416742958fee1e9c3fa82950d2a1a4c3f587fb1006076c1cc8abf078e0f0c3e382e106e60dd43f3886d0c1e03cc0808b310e910a563d387ed0ed61fcc3ff82a50fd61a5c40187fb15ca2bc44b480dd01ce038407487c7164a21b40c383490fce05643f48afd06460ea45228371052a0a3c52849698fd6294c4b481d900aa050a4b4c49115e22b943b58b3d06921fa41d48971022e2a2c09c8968967b2b943b587f309221fb425e85830a6a2a1c30d83490d0a0ea43f44a7f92da1ff2529c7f106921fa41d48971022e2a2c343810b0ff229fc3fe42a58ffe1e9c3b58b3d01ba039c07080e90f8e0e34436818d06661f9c034821905ee0dd452983c9054a075c13d827f035d2cf61dc87ff0ed61fcc334880315ca0e645838abf0d3a1a1c2b986fd166725f40ef4b218c321702110c04d04412c460b1836c95ff086c11d826695ef0cec4fa833c9573075c3574a63880e1712530c04d044a09b252bc26d040609aa529c397038a0f1a4d4c24d04d5268e10c826c932b0e9c19e479395a626a430187348dbb0384086813c875b180c2fe85af0e521ac425880e109910c8632286490592268c24c4085810a1ee419087b9075a0dcc1c0838b071a211440989030fb10eb633f83ad114e1b6e3068136875b1ee402886dd108a19fc2fd8885110e1e245298813026e0bcc227872504461b6c451859b0aaa2b9413689f90b721a1c026805307e60eb452b46dd910e294c36e4321864222ac1c0838b108a1b7653b8812864322ac36e81370642229c4b98695108a0e640ed8a77157e0f1c40987d905c2298a190c137089e22ac19088130f2629dc4554321826e113c1908793908a1a5c45186db95ca221442d87890f261b6c56982ff150e1a1c1d481e28db7221442d826d009a014c36d479384321e4c19980dd15050c8631c83b907320c843ec81cd12110c8609b888700fe06340c480f3020205ac3b0809b01220c8459846dd8bf622ac44287891396204c53b8223108a26542dc86970d2a228c4538af105e619244fc86dd091a125c1f98a578e261aba4e5c613026d1e4e442885b044a1b6e51e81e3869220b209bc8870f25021604281370f8a078c1c0838b0f5a194e53b87a883c71f1433f87b714ae1ea453b87ad0552113c30687c105e6088c56181e285531edc0058a6083c71edc52b87a9132a19fc2fd87b50ec61ebc31c82f30c2a192413686530e4a02b43438555150e166c3de4137810a078c00882a901ce1b6c07480e715ea19fc2fd80dd15720ccc537821914ee16e41e986bf0692272c4b88a3d026e2b9e178826c8d7f29a4306884c85530aa41b9838107161b6c55f880714fa14ac5898ab7160e2bd41118933132a0fac1f886c316421afa53ec0530396050a4cac3ab05c61a1416482668d7f088c57a89830b660ab435f42a996262adc5838af50cfe17ec154852b08b629bc11183791266260c2d982ad07d60fc435fc6630cc2168c39a8b010d8605741d587d688b7183c3098430855319fc2fd8ab9055229ba218c897002a002c59942a996262adc5838af5044624cc4c185b307d60fc433085a50b46131c15485f70d061a1c1d483ab0c5a1d543ad86ed0d660934178826685532adc2978a830e6a1ca436186bf05c609ec03a82a883c700440f180e701c203a406e8af515ca1b6c33f84310666)))) (q (q (ReplayFast.packedGroup 6 0x225c349865b05c2227c240848508920e641e383c1037a0ddc2cd8549131902561378477012a20ac503888f0906121444f89611116312c4b8409d8726243204ac89f111e02541cc834d11ee1eda04ac38b111e0ee40918483013e027404a848508922ab41bb839911162634602864f06662f8c1a6834b0f6e07f447e807105c20614109447784de20441ba826f1022223c4f581db0f6e31243fa822308ed3126447826f13d6076c622c35d0f6d27ae1e187858732227a23bc26f112e2044099847713d60bbc17282f50fea177444f8893128a260c22c86010f0a215e1cc83c28f0b1e1442b8a87077a1a1a4f5c9eb06ba1fd24f5c25d04ce17ac11c89ea88ef1e1423b84150bb6179c44987f5128a0bbc133826d0792090400f80a90392017435b86ae987f07743594c2384860d02137c123112e12042438843187e1fd418b826e846308c46114b778d462cd45bb4c3f8e7230d6415889f110e30b611c8243112627ae24184870bad221e1918c2c8e730d24421464f845a08d439c426f8d2a196a091c26f0246210c22d8811044617ec241848705de260c44982670472175a091c89713d6193c13785fb10ae11dc2408485089229bc1118c35113e28ec44985db10ee27b44438123187e2f9c2a1898d111616542cd850d037a1edc02c89f10282039415282e305e20452091c22310ee27b444388570f0a120c243888f16ce2aac2dc866107c6175c11c826704d20b8c178805908322a1c3db84e10246222a61ac2231056227c6228c3510ee176c6244c3593da30d44434c458446120c2428487111e260c44985db155616e443b86630cc2175c622823911160cfc625c10b09e930d62a18c34988b15744b084e309c20ce420c8268986b120424285950b3613dc28681bd111630d43db49eb84de225c62286950bf61204243865d05c20c4c408822313d631264c1889293d7204411189ea988b09bc22d88430bf6204411182ef1306224c4f5c9eb1421281e1cf889e84df116c1374271818a0cfa137c7f50ce6311444b827104de281a622cc451021311e39a82e505ea1b0a622c897188a224c1ab834b105617ec421837506460e4c1b583c1051a260a4a5c1cd129531162ee8a1098870c9c087833e9883154400a4c3f8d2e07cc2a4859a987b1454280840e9877067c09e46118612184415a4c39837a0f1a46ec4ad11b92b2e56583c6986f1fec17e88b8986b045c5a94c338c260052618c22d17c530be1fa854d09a526ee02b89ba8107061c0c580b7010530b61d4833a9857152c5514c2981d22d324a0c0e11281309e17f82eb150d309631d86230b0a15f40ec8a8696cb1564341863b0af91a9e1f286a682ff05fc5b244c987ca1322559c69518322aca611c07b0571308634382cb0d05307e0ec8c1d80a6050260dc08d0eb130662a88aa297fb183c15c4bf7818a05025c0c6c70daa047a4afc8a717ee257a5a9c0590281285e50b81e0962f13ac5d681b7173e001c0954ae384722b8a190c03f064117de58985f695f70f545c043d787ae2bea06ac0e101a92c061e98b0092d32bd45a9431592d20c52190cb1706411bf623e86fc8bef11f42fb41b388fe06ca5dcc3d317f92a3e23e8a8e976311fc5d84a5b88f2296a5c1c47d177123c601f88f096ef0f5c5bb4115807a045250ec47d14392cc61c48b30950f11f45434b8188fa2e0234fc3d30d3d12ce1eb84b295f700f457d4b558faa2d52042c25d010906be3b581ae937318444dc40bb8bc602ea5b1c049170521b634a886c94f70ca453d40d5864e0352438c04110e129be22d8a6e948304145b143ed81f20fb24d2c6951481226e40889a49133226c44c44118092104260bc89f0016305a590c4af09621ac438e8729080e2c8205ec2430179305e44f801500261d2a60ac4f5085613ba5c0c55d0ab22e02173c60505ce1912609c07f042530462a88ad8981f152c56c4a7394e6204a207c049081d30361c38c0b8aa219fa604c24f0b9d301e1fe84da980b049c27a4c03892607742c24c018926160a471c5a111c52ffe249842297fb0f8c1f488e488cb25e427a40c18cae197423280c105a923fe2068a2b11fe13aa1d0c3a117f718ac3424bf983aa1e925fbc68d114d1a46348868d10992fd61d48a8a97e7135c26980f707b52fc659a8ae90d850d0e19183a906852fbe17b87a896231b1c36f8b1097db0e041cc884e97d7173c21585d6880313dc489402b805610025f4c66d0cfd2f9e27b854316f917562f0840d0ba92f961bc836c97c70e2447d44c989922f8633085b097bf198c2d94bdd8a6215642c04bdb892215f25abc5a316ad2f6630f85c28247048c27e84f097af17ec296867e97ab14c42ac857c8d3f1a7c5e9c70f07e52f4629684da979f1bb435749b9862226e25e6c0ab015a19225e5c0ad0152160a5e4c5170a1201c25e3c0e70e4523c611f823b11e12f160db812a817b045c20284e50cca0cfa05dc5150d32129c21784370056019c05d80bd122217c25e1c66509c92f0609f8bbf81c203a43514bbd81be23ba48cc10512312eee1e083c917120e6c0ee891a9773157c2ab891a976f143c4af4bb587420e8c48d4bb387be136a5d8c6230c36246a5d7c49112dd262630f8988932f187c4cb4bad89e213ac0db80d702552eae31f86848d771b0435d8074975303fc26b4ba7895a13825d2c39f0d0d) (q (ReplayFast.packedGroup 6 0x308c4708325064e0684315811d0da21b5464986a280fb0d8403e4c918026002c386407d869a324403e88210fd63264652cb6d108d32661a6882102a6053c283883f075205b44228b25107616ec64c88070666086450d852d031a01fc5344c9987ca088c3538b67143616d429a852f11be3264342407d869a01f43f4839f12c23292653ca8f0839329603e87f90a0e1fc41a6838d0fd232440a785bb0fe61fb43fb839f15da32861f285b9143616d422e852f0b46169446f8a050d0a0b24376824a80fb2ab403e49d1846a0cca497c33b067a046447848898c2e08e42e8485f8aba2e9203ec39900f91e3630b8bea80fb32441a6838d1942053c099807d0a32228420a833310be1e344448219046e0bec17482ef102a2e9411a822d0ac21d7c35786c301861b4c08e833d0cc62dec407c3f10b6908de1e3826704da07240ee823f0d5e1adc02e801b169901f6650814b02a6053c099850702da0ccc03e8789110a21e411b880f051608b45d287610ab21584061846501b6100c0ac89bb0646221c4da83710d0a08ec2fa8a88901f221442d8789043216ec40982ef13e22d9c5d283c704ce015c2ac85610af208fc48d8871174508de199802f031a154409b407d866601f411b828b045a2e942b0880f0e1a030c06d81590646221c4b889b506e21a1411d811d0bea24bc141480f8ac208642dd8a1b0aee15d41e382fb05d221c44e84237843208dc100880f05de0f1c133826d0392077401f823f174a11f42bb86c3194a006c00f8932994b29143518b7b09620cf406284c6901f1dbc4078809101a325c5d24ca387ca2032650c14f105e20b42838827071a20a44118773193f1a1c5768c978ac215641f285b51436168c29a85770d0a1cd41e38b5d05f61b0a648c34d1922157464b884b174a20ca64cc23f0e41325e1a68c9f155a32461a6814b1922212c45788330a0e0e7c208893e99230d346488c95107e141c4234c958266325c283882f192a1fe264bc8270fe232561cf8c9499230d340a78c9f069a04cc64887f707ca16841c68c9899230e3464b839f1921327e4108c9d96d61faa64dc3e51289326657685b4992f324464ac2431342308c47088df0b8a0c9c343803d08fe18ac1ea8561023a1b4436a8b7b19271b1c17d801c992320b41f28c8f95da2512232c46501b521de43b8050991b184c5344c8b81fe27ac26b4c89833e138a643c37b0d513216244858499070fac640c9850e9e182a596c559165931fe0b280da98fb0f0c1e080af05ca285a63dc6a30dd6092263cc685074218945434c77852216ca63ac38f0d1a183c33f8c738aa22f3a638c309057124fe49f868698df0f041e182fb142d31b61dd8580815302a450b4c6b807a01042734c69846a1e0a633c55d12ed30060e98c00974f100c49f4b878382074435743a387462e1a460c55d174d11ee23d88c098cb258442f4c63955a1f6a630cb3d0901317e29b89df1436038c0758c5d843a23ba62dc6af153e0ba41e34c59955a205262bc54f01f6063403e832d08da0ff203ec00b0aa201f40c64a1b87ca286c4ee4c5583921602629c2510bba174a628cb510e412cf61cc890c92f3049c06d89791809033659e80cc9023049c40880da805300a401b843280b7107c4ba805a989f152c1544449807e112218dc31b0cbd31362b784f4989719fc624c6130551311661987e292af13f44ab4c4187360bb41e04c3584aa174a619c551113130be2a58bce816f061c0c581a9016e07f2616c4f9185d2f8e2a58c1682c313dc0b04bdb8016004c00a875e979f004c00580150f052f262268bc5802600541ed4b3180260054005875c963f00543864b1790e2107a516c60d09421952508c8a30a921f62503c19f028127ce1ef842293d7152c53449bf83b6050244fcb1709e1225e3a6856a91272f14275488f8b0a148c2b5488b8cda21de00881ff0cea27ca04ac0951881184604a861090ab0254619430b812a0c2a421c0951661002e04a800a80270254009482b812a215200ac09500290b4604a82d086130254184430d812a0c32050c095014120464bc84ee806b134c01a84d6825304a41a346e98a861ba426947f5879a02123dbc54711311e16201841e8dd30fd444c44879152153c3f144818a9e152c4c640958902210c374882b07260c8c19e810b012a121c445828718891ba61a580948dc7125c3714485806e0ff2241c6b10e391206374882b0906121419184810f0a1edc1438a2d06791e161b180948dd30d4404a400380061ba41144095812a1fd239cc40509c1193e080807b03151796478833e890f120c24284f4812b025461a44818752227a23bc2431461025639c8785012911265e7824c84df05c458f409584de20ac23b809505fa09742408485089224240de83c113820ddc408898d0a92165c5e48877069a1edc04289fb04322f8a23bc34d012a0bf444787b70f0a23f2137c89f073e30b44df41858aba2f6a091c1bd00e1027e17e8a92812b025404f83610f6d027e04a88970d1a025409188970902121c32a85e50bb2178c3fa889310ee027c44580bd069e20aa04fc0950cde120c24284ea812b025409188970902121c32c86550d2a1a4c447889f10860b8404f844907322a4c1ba83771022263418887f511fa1edc07c8953069a20ac12c832314222684449409584de02542408123090e) (ReplayFast.packedGroup 6 0x1ea21f0c7630f5e28046238acd098e13342568685151632043dd86170f7e11641f08acb0f661e9c2f08a2a988f280452487630f5e130456984c507d61a1c2ac8a87176232625f7c37307162fbc1e04acb94920bf41338acb07821924164861b188e296a163c2c70b8532be5d8868280bf13342c28143015a2c5420d849b00be1ae635c873099530f9441f4c0b8d7e302c5344c818d0a32043434c958a6a325264fc629140932661768aca8cef19dc1824c9587d61332645c535091a161256ac3c71742158456a4c818ac22ec2636c5590d0d115e22b8ca8988f1564636868697772e246238bba98af320442888bd069a20e46458c9518ae1f940ea89d8992b214462b83770fc9315e07f854f18ae135a645c9ef19030d740304c65835a15ba434c605092221a262ac203049503161cf87d510be280452480c498a31c0434240c58676031419e40ed8cca0c9426384c507e203b2524c56118a91c061e38585057e1c02510c5350d12210454b872112162882500c1dd078e02cc2c240c5908203142638a011299031642080c5023a280636a86c705921a1246ac55114d1210623f847d0d11052e1f28c9480fb07541bd83c280c301840a580ff00fa30bc26b411b873e2a2a030c14b069a20c43fd8849114601f450088ad00c203e442087dc80c3052c03e834d10621fec42488ad11aa205c1c584ad02662234431879109be22dc1cf8cad047208fc11d8a491082052c40b895310921fec1a68831073e1e44446807d0fba0c8c4b88ba50cce042c08d81190ac6168c54482fb12fa0f1c13681bd0432055c5b880610f0529262078a4891ab0e7c3c8886305de088c5b38a4d078e3264655826d0fba06f411f804b12fa03e40ab8a1d11a92806500884891c31fec53b884889bf0e7c26f88e08297052c628807d191531862358614891f296c31687210eb6123c3594c3f84be30fa628c14b00fa03fc63084d6975711546404ba197621a1258bc301078d28be0de83c494432b541e3494d895a12c408e46cf871e25321f3ca5b0b09052e03e834d029620843f586cf07520f9a47cc2430b8e23e42018ba087cf05b41a688210d0e15542ae884718a2212c4ef83e68d9f052c1a687eb104201f41d486ce927f090c51746cf908a0d344108777107604cc34385550ac215744238c511096277c41f86cf07ca15d420e842300ae26d44384701816602345d58701060908de4ad89dc82972cf40a58a2118c5052e0a58a21127e28840a5839f046e258445042379442052c1c680f902662e94199855d0ac211f41cf87d518ca086464b823705f60ba41778b170d8e205436a8953046a0474061875e832315644a283eb0d0a2a2c63c86250322320e0ee82f5078d31462d082431846042c27684030b89203e112880e946f28dc4b84c3f8cc60c941938bdf0d0a16d42f78bb8962f0cf41a0866317be08fc34285b50bde11645434a21829601f450049df881a13cc08589de94032e94500897094331b4408e49df94320d020a5caad069a1f2c1cc834d105e20b43f4807d0296277c419840d14421a1a4efc38d01f20d3441488230d0e15644e08ac70d0a189457681919306320c4a2414b871a03e41a6882d1052208c3b98c9f104d01f61a6807d029613f40c888310ff621243ee88ad073e137c07f89df0ac62124431839f185e136c3428bcf07be0ddc4f3844f05fa25ec62849df974a20c20c8c14b09fa0d340c88ca5104124fe42f87f883230d340a584fd00fa064462f8ca083231f2c42f87da82970d840a588490ff60d34418807d0fba228c0c88507115a21065d2856710920e7c28c8a4d102e22344318791071621045a68323125d21061cf851901ba03ac07188f11959146617d81d1078d064628c813310920d3441887911146218c44684dd10fa23841f2832306ee221c4da819113ce0bec1318b16829701f40a587eb069a20841d483e70a0e24fa1f3c34d108a1f3429b8821107e0f9c343857907ca286c26284230cca098419d43e7908a20fc1f38537107621042c085850ac2124c1f289df098a038c61f43e781d60f9c4984c3f8cca23c419d414b80fa0d340a587c718be1fa20a5c3610295242e0e48c3e829f088c50d414b80fa242c42f807d12160e7c1a6814f0a3222843ed84150a6e07540a5890911620f1c2c285db05c20bbc24488150c1e283c32c414f829e242c62fc39f12191f5601e803f0681053e485839f029e1e361b98a4b1611053e283890b029e1f4c3ec87cf0faa1d9c1cf878d0665242e1a68773104620a441687cb03aa14dc48585610aba20bc28388271806317c62d407d80fa315e2888153071a315a018c03107f93286556882e992b251465048d58216235249fc961108d120e24184088f1b2e9410c8c968d9f0f9450d89dd098a087411284b101db1aac36780ec82973254457407d86c204cc03e834d1062052c3c6893e995b2bb464c478d869a141c3c688ac99570fac5098ca988ba16e264cc39f19321a1a3c6c78d10612b8e4438ae30d0932661cf833b11be099c5ef85b505f60ba434285ef07d628723c6c7fb0f1a2122649c0b1142d1e361cf84df116e221c34282390f19137e12186871846237c26f493f8a321fec424816d073e24fc201887d1092228c1cf8791111a0f9420f8975136a25c44438ba50342098c50b83c691c30e7c12189a10d0e))) (q (q (ReplayFast.packedGroup 6 0x1e0c61480c3084e22b425685670f361f42213c9791022148421584270cb102de05b8029051f0dcc0ed8856816f00a405b819187321b7a0b1c3750785030641a8ab1032102de1cc81630052315c147852d0a6e030433b80b701ba2a0c1af85f28cef076c58b40c18052058c147852f0a6a14b433b86d306be03020fdc8411595030662b807103f603cc0808c5703f6076c1e382e11652030422d867f10861a3400b40c18d0a185c34388091036316463c868d10322e642ec80c08da7315c0148163051e14b429b85350a5e19dc05bc34f06be0aec05b80708cef0d7c0ed8677078d02de5b681fb06663194537867f0d1a19b440d88b109d6254c11a84ef07ba036405b467785fa1dac3f68c80851f280414745f38f8e1f9c3ff868d0c1e304433f428f83b62ca414742bb94de0642147c1db0b0a0aec1e386870ac211f41a7828f1596076c55f83c70d0e158423e82e90d661cc453781910cee1a1c2f9843b13ba126a33bc04d02850a3e0ed828e85770d7c0ed834f078e0b8455f86870ac211f41478a6f03221b4c33b87c70fce2b6415d8c128da703a43438a450be711f451e428f878e1a1c23e82fd0fad06463e5883518321a3433f41638732064401481db07862ca41e38163051e17cc1bd82f70fc10a3e59685370a6a1f3c33a87e082c700a40ed8b2d078e210459483c30322058c1bd829d05ca0bd417787cf051e32c45688535150e2882147c63914360a3a0b1c6390052076c1e38b2918ae06440fd85f30a5a14dc29a87cf0d0e1a142ba82bf00e2058c56a897d1551064601481910da51c0661987ee8da71a740ed83c316522cb4369852d0a6a19fc1ba85fb14de29fc33a46d383b60f0c1ba85f383b616042ae8585149229145008b2d078e2104342863f0e020afc62d87190da61d3c02c8a8f0be623023a7c8410d8629143a7843f08a2123c20388ea84ef037456282768dbf0dd447b419183221b7c29a802903b62ca412e83c310820f1c4838ad519060a7417286870ac21a1456f8a7f150d2b7e2f985b709860fc435a814295ab076c1e382e110822ca412e86390d0e1a142b08617057e19dc4be814301ba18e41998a6f045e09cc406889b09421962483c02903b60f1c1e181910dbe14bc29a8b2904ba18e44838c83053a0b943438ad514ff0f6453f4ad58d0a1584420891b0be60f942d84a7f87a616da483c1db078e210459486870d0a15842ba82bf0cee25f456a8142851f28040ed83c711ee16042ae858514922cb44208941148a1d3c21f8451162a131407486650cc21a1415f87010d5e123c35a828f0da623bc0a0820f048a047a36fc02903b62ca40c8825d03b6210447b83750fad064601481db0dbe1fcc3b587ed07860f1c48387f10d0e15542b0855d0ff22b7c4be81410216064453f4adf8ed61fcc31c837515972cbc33b49078052076c36f83c30c72315c20a85210d0e15542b0855d0ff20dd41e3876b0fe61a1415f84ef0cee042c4be81408faf2924628474f89361cb43958735168a1b0236fc02903b62ca40b683c705de0ba417d8acb0a6a2fe464b81db165218e434281db15be158404687590d821d3c48381638d0a076c56f85610d8e1b7c35786d30d8615745968a8718f217cc5b081630fae0c8c194811f177e04f264bcadf0c72160c24d872b15e21b025fcc02915961a1c2ba8bf898bf0f944bd4bf980b2275c56ac4c308452b2e0ed83c705f60ba456f8b290c7229242c286c10e56286c24d893988a211542dc48eb899a13145df866111d5241e221862d0c16260a460cb6102860504134811f01d227d233ac3c706022b52232c9310286007c02f43e18cea0212014cc5707c21f0401484651595052e1c6814a88cb0e6446087bd02961e941a78c5f0f55052e34682a90aa203b6306867e8053315c1f087c10f7a00a407683990f4e1d8c3d787b508ca14dc3d283ed19621efc1a585dd049e1eac42f814b0f7624e43d9446581ba1d8c3d787b5098e199425686870d0a1eec50d81910c2e1ecc3df85d50472094419d87aa81db0e6462b87a70f7a1d8c3d787b5042203b429685370f4a32c43df8465066608ac119877e88cb315c3d387bd0f5e1ed41a587ab10be052c3dd87b3081a119448380b684230dcc1c68bf9078503b63d387630f5e0ccc115822f04661ea43bf807d01860d2c3d580ed018900a61cc802901ba097462b87bd07c21f043b187af0f6a084429b87a507da27943d98cb10f7e25842ed87bb081a30d41b2421181ba2b343b187af0f6a133426386610d0a32c41f585b316ba00be2f787208053315c1f087c10732097462b87bd0ec61ebc3da88c1066632cc29685370f4a325c3d98cb10f7e25842ed87bb081a084401780290316063425481a703f9325e64b86869967315c12e87bd11820ccc3b187af0f6a286c3d98cb10f7e25842ed87bb081a32cc108c211186a25e43bf4cb3805212841544cb183221a1a460c37307160f0417787a887c3315c1f0835f0f4e315c1cc88c10a5a0bf464cc25d188f30e40384bef82361efa460cbef01ba0f8462b87bd13ba1ecc1a789610f7614143d5811b0f7e23045d64bef87c2315c3de8acb17de0ccc1a787ab02361efc12e8a1b0f66177c10888c18806103446087ba95970d7c3d343e18c72315c3de87630f5e1a741cc8bef07c214b429a852f0cfe0aa464086131906) (ReplayFast.packedGroup 6 0x2aee23c8baa95730f645ab417f865e05fa215c69308551c061c7870092970ddc4a5447b808211ea327c3890c9d2aa62a18c2e951b30f45b1403188da00c2265c661099529fe1a587a6943f00ec01f876b05fa09aa47ac6450c8e115424c45f38d0e2c0c2f9470d96f60cf235cc1d7162d17ce34286870c461bf22bbc2a104d904ee17e83c703ae07140e680030ae61a1434386230dfa04ec062821d177d07ee2f9868682a32af40a040a9807602a204fc35f013d048e2d88b590b4a237c39a86eb049503160e281fa813f027c001868f02460dcc1ba80c50fcd048e001809f0732054425d834f0fd227dc09987c713b215240914151813e0d843d340c592f22b6204fc0030d1e031428a892102a204cc05d8399013e0dcc1bb8375138a152433f8a6f151620644bc882b10aa004c3ae409f8732000c347851512420d3c04f88bf169620d20a8c003018a145425d857701762d8c0a845778006031428a868f06c219c42ef834f10210efe02e86b90931031606280030d1e0efc2bb83990e1a1a3c47a8a1f0fa6152433f860d1441287e3478a39143e295e1a78826947320344bc8a218026002c58f4a1f85de252a47ac38d07161f4c40681cd11e915de2bb80028be329bc33f457780b218e43478b730be2287c2a48576943f1a3c50089b90f91280602c86408be301643208b08877f000c34783bf0be21c361b9837706ea1f4c406854912f220ac33f885500261c324e3c80d10aa32422f8c87f05fa0d3c4c78826877f031400183bf00061a3c2f88373138e0ddc1ba87e1103615244bc8aba938f0e7c09980030d1e12ec17e8377138a152462349c586e621844dcc98d12f3151c4e245f180b2000c3478a6716e61f842a4838d0aef19fc3208a6e877f1a3c1a78835077e0dcc1bb83750f9620142a4867f0c262a8a1dfc2fd026612ec5b987cb0a92271c03840c586c2000c34785f102961e944d487a906f60bbc1cc87b307720f941a787ab044625e43df883d0bb230f428083bf037a03142fd85b8818b031415485cd094618cc2bb865f01220c724d4c38b0c1e031433f497985de28e2475c54910a70e3c33f48118f822fbc3d545f186c2000c34787c1073219d41b9837706ea1e943d485491895054625385150bc610bc21b8151005628342f840bb8a2a2d8c05d47d7832e285a3dbc1c515711df652b89a88e7b198c57b467585fa0f020d7c36b0412092a014c219005216cc2dc80c30b4a0fc40d745f787a60f642d845f396a20f0c0cb8c6e824b049463f45778ae2166a215c7b714d5109e5f084ca87db0bdc5cb436981120782147c235045a1df2119c8530f0221ec3e9880d095a1a141d086870c4a08cc50e853b07d61312119c37b03a20bd41e2421187aa0f642e040c58a8e0aa205bc2230c0a260a014c029045e08ac119873c80531f9c11a822d0e91000e05b80030772315c2fb87bc800702dc06287fb077212ec001839900520d2c418837506460da44f34003816e03143fd83b90976315c3de88630f22205c1178211073210ac1a58abf106225c444389950d0a1a1c08782030592000c2f9802303ae1bf2108c0b7018a0d7c3fd40c5816e0ee462b87bd073203141c5881705de0dcc1c68aa7077d07ee0eb86c2818b0e644e083b918ae02dc06287bd0732097425d842b157e08643ee833306ca2a342138095188d03163eb82230fae086419980b7102e0ee425d839918ae1ef412e80c502da31d45468c3711d503164fb87dc816f031414780b715da1f5a05bc7d70732031410881db165203740fd8b13016d07ee0ed88f7052e0f1a05bc1db165a0f1c0a1897d016e14d433a86870ac207ea108c0c5051e1f5c1cc80c50432204419940c587321f5c10c83b918ae084419983b918ae0e641f687d70f4e08444bc87a50f5e1d8c10c80dd159a0d2c3d580c50a6a1a1c2bb83c30cea0dd43e087a913720aa2062c4c70cca03124bcc3b918ae1d8c0ea853700fa02da1f6c3b918ae1f5c10c839904220ccc4bc87a507da037457889c10d0e1a143d48a010aee0f1c1708855108528061008acd0f6a1ebc3b18a01099a131c01384b10d4623bc36183eb193d25e606e87b50f5e1d8c49881d50a6e14640138ae9098e316c2588c5c920f2afc3e3481181ba076c408814291d70f1c0de8095010923863d984030841204613288fc8faf0ee425d80288c5300f45c0447d824e13ba05bc68708fa1f5a014c029016e10ac314839906be2042460c7370ddd20463fd81cd1022205c1bd88f4902307340b6838b078e0b8461b868d0c1e19fc3a7c5530cef287c238846305b30b64109462988560e641af80b70856315c33b87fb05de18a236fc09500e119de3ee881718ea30dc314c3c7037a1f746398070885702dc014842b0bef0e3455f87dc885700a455f80b700521e44215867710620e7c36f81d7038a1d3c34286870dfa0b24314833b0cca17da3a7c0e901c204d419e8341064a1a1416487d08dbf20c4369c39f02c519de1a588e0885702dc0148c570f22205c2158831073e26544b888870d0a1a1c1648365045e17cc0eb81350df917ce3c8833301ba050c4be86fc88570e6405b834b0ff61f740148c57084e0f1c0de8c73010904ee1368b5d02761bf2213c6850c2e1a1c1a587fb0f220b8461b82fb05d2109c06e8b030df9109e40b860f06961fec1998953046a)) (q (ReplayFast.packedGroup 6 0xaec1ba889e851f245c25d80c111020184400805911c2241c45d81db02660ee4354881d12321f8c24381050e02136c1998673006208641478365031a09b409281fd05c2264248ccabf00c11aa61ba86a8922f030448380031151241e03080c111c210ac462802911520aec27b891915012166194885891c303041c687e317da27dc03048cb873e2e7215dc399057603044598061069620dc444c323050d1a6611788fa857701840608699117604cc28f82bb09762cf43f18487020a135a34cc0c10576220403088010a861a643498059129e190440e46998732030415d880100c2231417e89c1078e222440e42bb818220044408061115200a400188c508560e2c500881c81830d7c15d80610732030404f87f709f6259c4fb87c6865f027c3fb42bb865e0aec060869909f620f44654699865e0aec1cc8061129a0164346809f11461904409894f026e154448687d8865f030415d8501107a1a34197834f013e2294328882c85770184060839905761a6427d896711c222e448687e091c313ec4b382fd154e0f1a34cc91500520bf447e88a285770304280868f069e0aec197c40117ce150c269832f122d0aee04f868f105a229c533837306ea2494409414b90f200a443f40c18732018447080c10fe221ec15d887f029621f45b68a5682971a342a1814b129e247a15dc2fd02962ab443e414b869e287c413894b0fa50306470814b0576270c34c868d0c7205b42a7838d0cfe0d3c30680c1179e217c5ed469980b22a9c1a7890711d61a62483c68d120e253c2a58bda8577052c15d89c38ff22ab43fd42bb8296238402c89c302da0e341a7895d043209b417782fd186e0aec5b688b092bb04144ae49c3954e0f1c17e8c37167a1f82483c6411029052e4708a1f069e241c4e1814b154a07345364aa58fb61f2c05e87de94db1a3c1e189f71389287e28589189387270c4fb87e093871a3c17e83c7039a27141e048e191c225ae04f88a111462db4560494d813e21e2492c979026d245604f88a691c31a3c470809f14da0e342a486db0cfd23ae1bb83c291c315cc099809f0fee229c17e88e114223262470c2fd12962b02465c4111715227e03088f7078622ec0e687e309ee2462444c1bd039a1f8c1c48545020a20a60c688118062136a24ec6c10e5612723ebc10701ee1e0a3b6c1170ed91ed6081818c8083010401d84208edb2f0c1434749806a2fca34cc7cb10be1f722f9c0310319052e285814a8aef13ec44f44cf85da1eda1c7c3e9083d0abe08b868511120d02128c03707b506ee30788ea82971a644124061877206ec0a588a90f8603fc1ae80611226315a0a5c3610f720d8415787bd069e1eac1cf82510f82052c48687a484a30d8412882af0f7a0e3c62784d6871f0d841a7863910221eac1cf866f09f6143c3dd840f0aba2a94344425186c20abc3de835f0f4e0d3c082832f0f4a0e3c3e0868d099e313c12844cf899e2fa423cc60d05510e3e0ea87ab073e2422157c3610a161a3c2a1891504a319fc154846b09a501862868060841b041c07b877e83d7010401f85c48377027c3e18029118a000c215838b103a29dc492413b8646221c1b58685059217d40d7862d0de21d6a077c251068d00a6077802903d60e640dd80dd02760d2c57986b90006083417682af01ba210419980e9043225c4260879b135d0abe17b834b100a08bc199420d81ba0e6409d834b078e0f040de813506ea25c440287cb045e2dc44a98549031a01ec3bd413b86e6232c584402983d603bc001813b026612ec3f9876b0f8e0e342a4839915ca01c435c81bb0d0a1a1c0de80dd01c203a430d83c706660bdc31e82190b7200a426083eb0aca2c020f5cabf01dd06ee0778ab701de1ae400185730be5056608b8970827703bc12e813309760e6448481bd1082287c042852d148a04ea077c0ef06ba06ea077c399000615cc56a8adf01de11e40dd81ef13860e3c2a483b907661fa419189c30fce1db444386850472185c07c818d030e254c0f5807b02b21d241b88b7102ca09e415741bb95aa1eac191839901de000c2b98adf0f4e221c4b88ae5158e08e44de87bf041a0c040dd83c6871f0dcc1c783c105da1f5a23cc7a505bf0d743e3420d8f6a1d8c04686c70dde1b54545894d0496083433341bb8f6a1d8c23c80a90c8e185c2e785d70bc22382077cadf15aa000c2b9839909760ee417e83b310522b843ea884107820f1c0de8af9142e02a42bb80a304da09ac10c823905be0dcc077816981f20cca077c3730f9225c4343810b0aaa0ccc07780fd0eae05a4007821703760a1405042df92d60212157c2af05be0282414c2fd15be2b54001857307321f2c3b988290f561a1c0fd8ae5078e065c1b980a901f22bba2bbc479015215dc3244adf86ee2c6c1cc83c318822b7c58d83990faa21045c386ed158e06be19181af110d2b7e58d80030ae60e6417e8ae10faa21041e08519078e05c40ba81c115bd2c6e56a83990f560ddc1e082fd162f0d743f4419d833a1a1a56fc6b30e9a1c8c58d442787d6180c21347d790821dbc3eb868695ab0d34001839909762b543d2854906962b7a3ebc3c3078202bc3eb4adf8f4e01c417e8c3895ab0ddc1cc867514fd2b462568b20958b186c612448f88fe123a55ec399117929e61d78a7888f311e46494a398d2628e24d4c6931351) (ReplayFast.packedGroup 6 0x7164db85c30bea083a031c0630865070610e86a2802f005c00841bb8bd228920c3c0e70a6e1c8a0b9c5510c2601fc0c682b50316069c05f81fc817702ec1994171895e131a0a5c22304cd04ee10d823d14f5046e0ca8c3a80eb04044e8402185560a9c010807481b301643e940af86961f2a038cab90b69005e0388399002e1f541a58772802f005c038813b07320f04014800304ba0f0c05781c50ae6052c08d82e51082031439980d902e210ec220853d148905c642c8bbe82372104584811b0ede2b2a08dc693023626e20a5c0af0f321a1415f80d9026a0d2c4b888348277005c0e6885681b31bf43434071802e000c25d813307322afc1e181bd00e215242a3898c802f0ddc0018029002e1f8434989c4802f0dcc0018029097604cc2a48171112a0e641ba886b0f321a14343881b0aaa04ec06e895302960ccc10c822f046a01c43ff801715d62c2c5ae80d9177e0bec22d86c30cfe159c2c884ef1161052e4a9864f0316005c03f8012827700a4001817106ea206c1cc86870d0a1e642b9814b16060d2c09d883482e315241b986930cfe0dd4537414b8006152425d813300e206f409e8b290ae600a4145814b0c3a0e644de8687078e0ba437e411b8a92046a09dc88705922ccc37e4131800a01ec11a8c7082371a4c36740a980b61ee40b8805b030e204c0b9837302761f6408d85490f7207bc44283990ae603e44a9818d02622b8403d82fd0ec20f1c57c8b710152268a0c3c05b02761ee41cc811b0ae6110c1a6882c82e7016c09d8789110a0e6408d857303f504ee02d87b9027605c61ae87f68277016c1cc811b149a204c1c5813105fa0ddc1e041318ae625cc492405b860a00a41cc811b090e04c402d813b06ea0d740a5c14b0ffd04ee02d8399060a04c408d8573027600a40f0414b8d261f9c0dd87c68277016c0a58399023615cc3ea88410631016e1bb814b07320c140988029030e07040a58399060a04c4243811b0ae605cc02d8171005204ea0b8c69302da0f041e182e1037a05c428b84a70bce09ba0b8c5bb0516104434382330aaa140c52f84ec80b700a41f281710faa210402d41738d2615cc0b987f10a2e129c0e8426f922225620e8c3c3037a0aea0b9c76b0fe600a40b941c187320c1409880290ffe0d74243417387ca05c402dc3c302e6016a0c3c8410faa0f041e181d103822b2a0a5c399060a04c458b848682631a1457986870aaa185c08d857304de121c21584430dd20dcc42087d509be00a41b4832f117e052c28c87e10a2e03e426e81ef0a92165c6568187047204c44b18429085a17421b4c9b510821f5426f802907ca0da44bd862d0eaa1d6c38c840b12ea25c44de86b28887210411182ef04ce0f1c136823f15f202a2215c029106a1f2c34985490d9e29dc402426f8236121c4208a4d0dca1f5426f86850c2e1f542b28a4d005215cc343855508860cbc435826f0a310cbe349832f0a2e129c2ce81bd078e0b842154519917e052c458851713bd09be34387d50a32210401484ad0ace09bc1e382e9011a1b0c3ac862d0b46203c5bd866688871f5428c884100522d441e181c10d8e023436187470eb218b422184450b4615a440786528dcb00a441a88050d260e2c4bc8aa286d30f94342897b0d0e21043ea84df06d2284c655845d08a616c4211826111bd0da642080290ac6159c3568b5b0e421b941b483c689bf137c1ea87708dd31f5442081fa8acb146401483e502e20ba442086850d0e25ec316875b0d6606842b2833d187e0d02329cb7b125d121e014811b0f561f0424386930ca61e942a4838d08f311e433f4653823600a43e089a906ee1ea4191813b06d616841e0828d18ed121e01487c1023626a432942bb946a167202dc1c103a20f9415d82e5170e21c435b841d00b612740758b1482eb29dc3e4417387ca27840b98a1282e30f041e3817102ea1332215ca6f0cb50cbe4a38a38860b0d34182811a863331f457c83c2860b00a43e089a90f5229dc53f42bb93560a6c64d41e18d0a0f041e182bf015e2be418286ff03c1064600680050efd046e1dc8c5700061ee2060c33b067a091c12289ae80c3046c25d809f01820ee448c87e3090e0aec030881d0e021a74339889907ea01fc18c4061813e0aec45d819100c10aee04f811b01821424374411b813e22a401488c502360dcc15d411b813e22a401488c50732046c3f1838d057710ac001411b9332018205dc22f06c9027e1af80c10176027c287834f02361fec3f4839f12ce24343e3411b80c202ec04f80c1057623841a78b8b081a046c201839914ba20d43b888be8237046c45c42bb8182027c28780bb00c20d3c19782bb107a0e6444f8ca110be2974458489f80c2030404f850f069e02ec19782bb073220f461b83c712ce2a9a197c7fb0ff21fa42ae88ca8577027c06082bb0182027c287896700c20d3c05d8aa7065e0e6444f8a5d116222fc08b8c22913f242441a432f957a30dc1e3411b916e046c418409f869e02ec060889f0a0a0184197809f114620b44af839f14b923863468b98913f25ac05dc0c1017614542a186a9806a134c1fa8bc88177030428a868f1242027c030813301762454452811b15810fb630f83ec85771a345db428f85ee2a4a060c0c1051e238448b8061057620741178abf11f61f8a15dc0c1051e245c1a58837073e))))) (q (q (q (ReplayFast.packedGroup 6 0x70c65741618c1a303207ec4fd09ad01a607e833280b701a442584e302c2016c0b4863900d2212c45b850f10660e4c19188670f2a230c62b8ba50f7e15642b081db06761a1416485ef0e42123c0e8c45d0b0905a62fd88bf02d22294034884b116e143c41986690726181440c890d0fbe1a7421d416980d2212c00188c280b701a402d884a82c301a44258169116e016e0b088a5002e016c461416180d2212c28788330a860e4c19181d10afe03fc3ef87bf050e22bc27b816083a301a4425850f10660e4c1918401115e243c14387be82d301a4425850f10660e4c4868069109615cc0b488a5000600420b4c7df00d2212c2a78169043215fc220406983a201a434a88be80d307441ac85c7116e143c41983570ffa01a43df88c3052222444338795132a0ea44b88887123a1a14087823b0ab217bc31d85d90b0a14b422e87f511ca261425d80e50e7614fa034c50f10660d5c3fe83590f7e171c45b88c305222244433879500d226541d4891d0d0a156430d85d9091e1612034c52d0a1e20cc1ab87fd06b21efc2e388b711860a4444888670f2a178c03481cf11a614c44ca891d0aea0c52034c50f10660d5c3fe81d106b21efc2e388b711860a441e688910f2a1f7c3fa8323132a0ea44b88887123a110c342810f04761564034861b150a2a222f1c2f30442192424b8a3c8bb3221c11d8971021e0ea419181cf03b228f454482f304410a461d78ae083a30e042e388b70a1e20cc1ab87fd06b21efc448886700a22cc41d481d10cfe30342a587df114a073c2ec8819136a0a420e8c89110ce17ec309860d103222fc1798649092e07422e3c3810d2e178c3ef81f30a92171c33f8b3108e606340c480f30cf9178e1ab87fd07021a5c2f188190a1e20cc1ac87bf1122219c30a88bf00a20ab6302837904460ea415681d08c3b26d435788ef01ab057406a461587021a5c2f188190a1e20cc1ab87fd06b21efc44882230c2a2294073893307d626544da8a7d0a562d9c14a46158d2e0e042a180ed1661072e0e58c1c8bd3044c0df813c8bcb0af443841d185e608840e845d98bb222dc34b85e392f22cc22ecc0e7039e14dc28788331122219c0a184cd098e161400f8665015a2bdc1ab87fc8b8f1a5c2cd872516611676614826d04ce014c11d8b768523039c111893307e229f409e8a4f13ea1694192820f054a0a4457f43678a6e0d9a287c3491096167445b88c30a1e001c2e38017114a03dc00b88a51226142455f87df0a8a136c1fe803108d60e3433f85910319143e425850f114a005c2e3450f9096143c07f87bf0afe1f7c55f88c28a1f143c2e3c34d0f7d143e42588c3157e1f7c287834b103229dc3fe459d9096230c2ce8b3d0fbd167642585731186000c452859d01ee0d2c3fe8c570f7e076c43387950a9e136c1ef83990d0a1a1c59883c7160a0afc4bd844f150d16761a587fd1096230c2b98003114a16743ef81050a1e29dc40c459d9186212c2b98c57157e1efa287c3890a1e0cca2bfc10501f2229400b87be82d30e342bf81690f7d15fe1c6884b002e23ec452450f846a08b43ae431984761bd4141407b80f61ed20b0c40101fe1efc06e83190f2e143c349851508222f9c0b084f1037a2b3a287c40101fe1efc3cb87490632143c5f3846b11862afc42586971255143e28783f5157e212c34b83810cfe0cbc30a457781f62a62271c0611185133e54f83c3099e0f02241c4e309c20444241456583b2014c2c280b304d9146605e884e833f0bac17f86c682430484278414586da0dac0ad815d147d047619f833b033e047206bc14501ae2dfa28ac3f907ea2f12287c50910ed14164a288188a033234403444d889a0054005801307b6134a277c24d07e61c5437744ed8a9e19fc26d87a300160ff2130c26118a9137e31082410b8d10a617f826a88130ea451b40bd8d2221341b0834f0f5a208427680bd108a137c423815910a102f61b087ad06be1fac1a784ed107e02f42808848817b0d3c1af87eb06c21eb4276883f104221345468409109610a412180bd0cde211c19188ed067d1026426834f06c21eb4276883f0bb22dd442389e101ce146211fc117095a1394514833f050e08ec121823f034611ec204805317821c5a276c84d0bc613bc282850f0a2a211c42284ed1091126e396849b0afd14f619189950bc9144e61485128a030d8428087ac8a27286c4f280e104651406348853c89db13b4410442989de1a441a7882106c21eb4289883f017a211c28088490852211429ec6a10a331f345928c0a8a2f03a451945138d2216ec4268a690d7e12845cd44fb94d215443e644ef8d2219c2276ca290aba214226fc57709f62094208448785fe0bac48d447f8e261cba22dc34b0f55110e1bf81050319110626d83df0b7104c61c4813100f6193c0d3818c8877153c429442d871608b442a82b88857018445580170f8910a628984fb0f5a02f442342c587560dac162868486d32c3c028432f90aa19fa18cc4f709a5046625683190ac628144728719023210242724319895a25dc27081190905052e179814a860b11742d842fb84461faa166c09305110aee0c681a702d504b60d4812c832b065450342a788fe306c3174077842601dc050426f86961f1a119c5350a5e130c038421b901a184c4e341fb89ea305420841e184f60b320e8c73d1555) (q (ReplayFast.packedGroup 6 0x31cc0d980031092006410288b9055a053c40b805d02e5053e1c0860f06261d3a02ec39b0ff622f45b588bd07361fec3ee81b30a5a006445c82ad1146000c424814f082a0174456872301ce0d643de414f829e21f202ec4dd0ff61f7429688a30f22218c446887d00ba141c11187bd01ce131c4998a7d0bd225040b88b670b3a0fac1718b428367000c424801907021d245e7405d8ba202642a9401980ba31cc1cd87fb00320bcc16b87bd055a228c00188490fba05cc073879110c6223453e85e915fe088430e401987361fec16b87bd055a228c02e852d000621241c088170032030c1a2834916e20ccc41887dd01ba131c330866502e217a453e879110c622341e58c29084e08741d68af70fa206cc47282c30bf10d1600c80c307361fec16b87bd055a228c02e852d000621243c88863111a08641a287dd02e60f2e073893307d60fc453e85e902e22b4c478848704cd0d16639805c8033205c16b805d055a000c424838100321e0c4a880950211006640b800310920e0403a801907361fec16b87bd055a228c0018849069220c4431888d0fba039c53e8a3d11790b5e0018359109101765e788bd055a228c1cd87fb089e0b5c2fd8613102e0bcc32482230f22218c4f6826704da16e41528bcd07e20c8424c8af90e5e1adc47786dd00b90b5e1cd87fb055a000c42483810cfe0d643fa42ad800621241c08bcf15521d241cd87fb05ae1d2c1e5867306b21ef445e834910622dac1d488fb0fba0ccc3eb86390cd2218c44682ad102e10b4159805b08da0d1414285ed09a618d42ef474b800621241c08bcf15521d241cd87fb05ae23ec3ee83330fae0d2441883590f7a22f4431888d065e0ab440b47499172081407642d78736000c4248aa9179e22f4334863905ae0cc41a484db10620fd439ec3a90bda016a16bc39b0ff6000c42488bd16d605ce1a4883080070e6c3fd800310fa1d2c3de801700b2228c0b980dd020a2a9c0a141738e961ef400b88a307361fec001887d00b21cf440b838b077219a4199874906ca086411a8b9f0a3e049c49a826904720d1c0d8801302ce0edc16b81728e970ee462b40038772315c1cd80030e7a1fec3de874b15521d7600284da8e97205c1c581050fae1f743a58aa9065d1d2e1bb8abf12022c723a4c73d102e0e2c4a88c69066501a611a806882431034090473d87361fec53b88bc87370d741ab88490f7a005c451839b102e0e2c117874918622dc403a878287371cf41ab88490696233441842ed85da0e6c1e3473d8f7a0d2c418873d115a22e41ab8849117a045c1cf876d0d0a0d042018617047216fc20880488e7b1ef41ab88490e961cf43ee475b89f2172a3abcb1d00a11d2e1ab88490f7a005c451874b0fae0d2c41886690a9e0e344ed84db117a0f7c018839f031a06f41e183c7071a21243de8017114623ec05d8219102e0a742dc474b86ae21243de8017114608ac4ae87498f7a1f741ab88490e7b2afc45e46a995521aa236cc14700a106d644389710496043c36c412b825606d40d483ce8e03042c2e54553941a154a001c8a3000622f207ec0ff01f91456201840d11ba22c2002c0050a290946002825080ef001403b46ff800a1e2a308c0050c211bf60028bf28617001418543db800a0f6a37ac0051285112e002844a85a300141684309800a0c22186c005061912ae00284aa81430014050414586f20512374c22313d91b962038b2a8d2300f44c0467190421f2c55988348cdf158457c85808ca713e4275464f8e96113600283b90c6e1dfc62b844b089a02a231bc74b000a005c3b086370f162afc2404637802e290455f8756889b15cc2868aa90899018e2f384a900c518ce44984f08c5b0ea419183dd110e25c44d082870472042c047875f09ea16ee30b85550d150b762dd82dc8a0b16ec28241fb8b7607ea02dcae300b50abe157805a81df03bc02d46219812016a30acc5300b517ae61a805a89e713cc02d45e592da016a2f0c8ff00b517562ea805a8bbf2fac02d45dd8b762e6a2edca2b00b5175e5ca805a8ba72ad402d45d196d2016a2e7cb4f00b51736532805a8b97252402d425384a6016a12bc25700b5093e127805a84ab095402d440d881a016a2e4c63300b5171e2e5805a8a1f172402d44118bba016a12dc5e100b506462dd85ea82af177c02d40998bb6016a04bc5bb04b5023e2eb805a8093174402d40478b9e016a022c5d300b5010e2e6805a801f16ec31b400d8b761042002c5c7008e026404b808f0086003c0028045001a143c496819100921d9428680ff02ae06f40f78757072623aa024c0470322012449d878e832301243c785c7008e003c3bc83590322045c34b897100a1143e2f2878f0093143c02480468bcb12ec0078005001a17943b484430a1d17962f283590ec91796023811712e2143a2e3c0970bca171a055c267015609a22f2c00f000a00343c18047001e00140068b6d0e95012648e85550092011427a45c78b8e1e3a2f1c0591335176602c89f91336179413445c78092011462640279306009c2d8457f94b607642c244e38226071c09e404789c61dd404c8097008e01142a1c3b7068d143e0078005001a1d2a271c3490ee9110e00b80a88883086454e4289802a0a22200c1b90ae10b7616e86368387125c0c2c2ff0c9105a62488bd5030a157429c85831802) (ReplayFast.packedGroup 6 0x11c41f3881307720bbc1ba8b3903d222aa0f1c3e71026205c3dc86d303c6211417787df03c6211440c88aa83c71b4c4558b6b03c51b4e40b87b90fee0d2c41688ab07ce204c4188357108a076c369483191562064412c3571089206623883b90e77071439d481786ba1fdc4558133015221141a98b6b105907de36d81f68fc7089c1f485b48e2b267417982230c0a05cc324864504da2d745b385b90922123400f863107e61c543ac450b85e6088c30281730522192413685b90922123424b801f07e61c443a4447188e2142c3f188a690170d5c3fb4737864606bc1b686ef0a521cdc2b447f582ba057c3c947e386ae1fdc1f3881302e7181411182f304da16e43248bcd003e106c0b9450b914e0f9c409884500a20a3e1ba828e88e311c4099850b108a02a4455450b86b211c645387b911560f9c40987e3108a1e2442d81e315ca2bc43028323075224745b6897115160cec2ac810f0dbe0bcc17c869b011a1b14377879b04950f9e3c4885b08e217ec1c5867f0a5a014409b85510a8e1f6428588a70bfa1fd43dc81cf15e22b945b283e68a170e2c23885fb00a219fc09b85510fb219dc189850b10891ff62078042876f17241db42d9915222ac030880a856b0b6415a44718716272c028867f026e151c2a887d908e214b43c4885b0fea1ee43fe88a70cee0c4c55f88448feb0d343fa882c8ffb073c5788ae50b0a2f7452d86df15a60b8450547f5813a0d6442247f38b0a2f743cb473b8db619fc285838d0fb1142e1cc89f7015110de29f86b30e7507de186813683d321140548399108a11fc0f4887900b21904409894f157e15ca0f4c47f094e026434281290c2e264a0e2c547025100ae253809909fe10340e2859d0b1e10dc506802a838b142c0fb81e9038905ae00888ab118e0974099838d0a9e04140288b0d08fe0ccc33984db182e11b40c5818d034e07f40b58093017e084c47947b186c210aa041c0830f62062a04fc3650fd619a404f47bf8fe61f2c08287be8fe71fd43dfc7f305161efc2dc83df1856136a3fac9cd10421fd411187fb86ae1fa23fac28b0f7e16e406e89cd1042073c41184bb15a6234c41c835717ba1fa435989d301ca2f4a3f9c2230fd20d5c41087e385ee1f7e0ed837507911f761f987130cb91f5e07f89508fa31c441f947bf8c0a20123dec8ef0ca51ede1a68820899f024c007865a84430884267461d84421872224c221089104661108118833f08840cf47b584422b7229ec2210a79051611081448f2f088454845138442144a3cac22113d1000611080008467088411947938442239224ec221093901c6110807081830884060479184422ed2091c2210245031611080c48f1f08843db478b84422eea314c2210c511e0e1108ab88ef3088448547758442285a3b6c22115a11d9611088da8ec308845dc474f84422a5a3a5c22116211d261108bf08e6b088447846bb84421aea066c221019912ce11084b2822b088408a472984422e32365c2210d950eb611083ac8dbf088452846c784422bda361c221153d1b061108b348d6f088448d46b584421e4a14ac2210529111e11084468d6708844c246ad84421ab2357c2210e691aa611087288d3b0884359469b84421b1a34bc2210d850236110808c8d270884360468f844227d232ec2211409194e11086ae8c97088451e45e184422a222efc221135d174611086b4894b221c4b88b6d0476289a216c091094a16542c785030ae10f862b685948713128c2c7430d87360c32144c3590f5508b61a48836825b0bcc4fc40338066002c2a584da825329a400980150016113204ac0f90b3e177c04a80f302021da407c84bb0dbe1fac07981010ed208b407c8389097606041448639017a0d9442a842d056e0b441848215025204b2144cc8d03020ae42e882b6825b0e2410a82850512210c2a8832f07c204b416883468ba32b2405f85d0812b03e42ef87ad0b3e0e2407981010ed20d7c12e822d0402037404a832f06962084191899510a22d2448e83a9110e0b2414385e1061e23a453445e18c722a2c2cb824b11822c622efc0f90976005c05487c48ba30a14050459f8f52005c40344ab895616422cec40d09fe10ba2a0c4a30a8216422cdc40d0ca50c362a3867e838b028418685c90cb9000600081c4835f0ea40d74599807e31ea2bbc1ed0aed048628381208ae72aa450845218ae6148228dc5730a3507f62b981fc8a3f15cc28f45978ae61a7216ac57305a915be2b9856e8007165c00145958b36000a2c9c599000516462ca80028b1f167c00141f583ea000a0fbc1f7000507960f2800283cf079c00141e983d2000a2c4c589000513de27b80028b1b164400145038a06000a27fc4ff0005129625280028b0f164c00144a7894e000a2b6c56d0005154e2c680028a93161c00144a38946000a2a0c5410005151e2a38002893f127c00145458a8a000a0f7c1ef000507c60f880028a1b1524001450b8d36000a284c58f0005121e286800288ff1a4c001441f8a16000a0f9c1f300050f2e347800287371a5c00143458a12000a16bc0030a121aa2161c40d00890ab602c842084432bd444e405b8752016a102c6810b0106ce20f8403011e192c022417388a20fcc23f8498829f185c047405d84b6178200cc2cb0c5d000e00180191092018445e401980060d6c45d40038366))) (q (q (ReplayFast.packedGroup 6 0x1782035c3f510ca210440988670f9214dc0e780e703662014404876f103e226c19183a9089e1a1c06a833b06d61a14162817d0bea082442e806b150d22de651893090cf219c2828807108206cc40283810cfe207c1d488b916da29bc545880d102a22dc48e88eb881a261a420c8130a0a201c1c088eb0bf6210440688ed93da086447384c8908306cc4028813082a23b445b810b022e210440a48ed8a0a201c44283570fcd23ae2828807061a226a442c1b3100a20243b78c29127e02ac08b8a2918461a0440f48658a0a23ac40343f58a0a201c1fa880d110a22ec432852d0a9e1f2446f88eb86b21ea246fc1cf097921961fa8864914b0f7c45248bb8a0a201c1c08505100e206c34a8a6f10fa19fa442c3f5101a2aa445643f59176221426983f51135221655484150a0a201c0d9880510121dbc46f881506b21ea444287c906ae23963f3886311c3073c07280ab848624fc3b88c43080e1c5c39d86a316f60b2c10e833f01561b9246fc1b3102e201245dc1b3100a0d1427c88ba91b714141ab8806919714141ac88068caf18e418785e70cad22fe27b84d69147044c0ce85610349167e1f98025003e050a282c1b3100a141404e87c90b3e22fc3d488cb11462052465c1050a9e276c432c8ad101914164328853102622b428248c385ae2042442c105110923061cd867e917f153c01148bd95ae155447c48bb902e205245cc81307ca06cc40288090ede265445b8117103e247444388a5169122de0d98a53100922be0e38b22890b136c3d18485066522b60d9880500461ea4404876f132a228c40a881f110e2d2448e840909ee22b445283df09b6037408287c906ae27543f348a5859225ec5478423083a015445248ad80461ea40d988051146205420a840909ee221c5a482c9123a0ea44ca88090ede201c4fb87c91612041426d83df006225ec0c6818b151e069c0fe841d014622962df8870914706cc402811714a5227e2d88b590b4218c244ec67f18c2134a011c0ff01fa20540d980231009205e5b6881e8047207c5b688168037006c011826884e30c9c138489983660c8c40247658c8a1d943214895864e2d7a0d9c3490365224e34a881a90c713e4431445588b2115421147fd868a13dc2f687fc8ecb02cc3b248918b42187c4c485b1082e190a43bc5c10b8a0b24124459f90ee204a282c2d7101906ce449880d0b3e204c403881f11360e641a5854b0fce0d343d4805913ee1f245848891020a08643d184db13f609a433f83df103608e428281b28c530ba431448938b3e204c4498331110b0014442425584aa02641614893900e167c409834d0f52224455f881e91231f2458488fa911b15542ae8aa9068a11fc2538590910b136c43ec54b1135212612d88488b3f0d342cf48778886207a433c551113521962a3889a90c710342e584eb103b06dc2b74145828a0d6c40e425f84be19122e9c4ad0aba174a0a2c81f00c2201a037c0d1022e1c9a036c06f00da0c8c0a2485f86ae200226ac4f709e107d60fa884e84a302743f040f1890e03c412884d490ab110c3f241f580c22322019c0370065051642c814483cf07d40f380a090a7005c25d80a90021060e0c181f89097229c00b80a9118d212612782c2908313fc2e5478d8ae21652200c345094e163a16fc4a3080216520bac17502b21e920bac2df06b21f341cf8b6d10821e34424884b02e9135655484d4909704cc4a8823501521134078c487155203c2424c39f0f1a0cca420c13301fe02a208cc3f1023120f61f289ed17ae284a419c7190cb9029e49480a6892b12542c048198a7e16023f9c0ff014f248c3d640a5814a029c2c14495816215f20efc7cd10c21f343f9849506e6077c40c894f08fe26342498399106225f44f984da906303dc083844a903314b46018aa883bf1f5c4a887a501ba01540ef44958f9a1f84180849500c21fcc1b98669103207742cb84bd0a5a219240cc7cd0fc20e6425d85730d721e9407f8817890e135a3f9c7cd08861f623efc41f10ed177e41c888300b221cc17582ff044a177c10e82688dcb045c08986530bbe1c64372473b96f61c3419d810f04761a8a265c0eb07e2132c4074225844a29d2352c5df17821a5a214c053085117ce31c847110060e3400888ab0a9e0414352816b0f8a21dc26d81530be51a9623888030c7205ac35287c488e30d2c23888b506ba1f141ab8851127620e2238c011115611c427b887688e320e4028801111560d5c428835d0f8a0d7c0ed84710b2e0e4c04e83c3078e1f941ba82e1020a153c4ed881f09b600c41178bfc88e30dcc4ec43e78c1218041f3446387ca16c426485b916b219842d2802301c6131435885330a761aa21f3c21f0f2507de2b08559150e180c36f41e9880a17020f1c1f1014104de0f184710c720f9c409885b03d21ee402880a9026e1b6c422844f181a0d743ec87f706a60de441683a906460db434289b516ce057c39041e988e207a4455873b03ee118a39dc47111560e04231c73b108907a60f487f706ae21140ed83e710260dd442b88aa83d311c41f388130f12216c0f48845070207dc3ef82e105c60bc436d867f115604dc22784630c2e2d9c54386828fbf11c40f48845070207dc1f38813044618e442d86db0cfe22ac2968137089e30343ec89f916ce15940e787f28da71e5c2c241e983c6) (ReplayFast.packedGroup 6 0xf942d081eb040a180443485a103d605ec1e983e507c608142fa862504060fa44c1821f014a1af4399853f1806008415181c905361602151cc0303d60f4c35186250d3a194c3a686ed0ad616042be83bd053b105c43b8b7b0e1a03445b740a583d61bac3a1829d0ad61a5c05282f503ba0a862498bcb01690a760e48b8910ee105c2c1829b83460f0a102c6af0d5a0a6c3a9874105ea18bc29f8a490d6d080e47185a1080a170416489ff02f60f8c1f283d303d621a41028b6710d216840f5817b07a60f941f184050b8227fc47182c9040a18044c1821f07d2080c14b829d0abe0a8439986a30a7e12d46018b6f064e0a8a150c2c90dd61a5c1248c0303ba14fc1e3873f066e0aac477429d880a1ce427384b50d46166446b833919061a5a102c6af0d5a1aa43a987410ef218bc29f820512c10a5e14e82971305080e47185a1080a170416489ff02f60fa41f183e507a607ac15082f505e2080c4c186010d5a1aa45c187410ef22062178c4050b820b244ff81eb0546235c3c586970d462dec155c4b516dd0a8e20285c1059207ac43b85990dde12d404681a189ca068439c42a191c6168420285c1059227fc0bd83e907c60f941e981eb10d20a6c30085f513060aac10f82a10b3212d45b780cf09c90a8646b83c903ba1aea14dc6af0d5a1aa43a987410ef218bc29f83c503c7300c3c8417b8b4207ac2da85b10446089c10f829b05421804304817b03c607540ed82a30d5e1a8c25b82cb058e10144ff42cb8a5e1312163c2bb06960d743d5898f0f890aee3fc87a70f8e255c3fb42a383ba07240f5869704220f02139c4c5096212bc3c9421185960b1a0f1c5a10b6216d40c4c2a105360f220bdc5a107aa0f4c2da841d04460a6c15087ed02f615ec1e2839908e105ee2d083d30b6a08640bd8a450f9e257442d417b980618042d081eb10d207541bd85850b0205ec1ea83d30422104c2da82c905360f140d18681054d05ee30486010b4207ac08184170b6a089c151817b02fa14a406383e6820716840f584130b820b24543862f054e1d4c2ad86ae81eb13dc20440b386f22f9442c87f4815b07940f1406b8a161c5201bc38d016600dc0118273107e02b41cd81f309da040c07a806b163d02b64418781015a1a5443f818906ae142c3f842738166071e2a781050eb906ce17c897e833f2db43dd4189869220d43df82888157153c055414590c63292059c8450166229c091c695026d02ce01b8023026e211430280b31476202a059c8ab073618143c483570fee0bcc111850b02960a94322864904da16e4311848d003e13ba043c61f080e1c74043896f0c8a02cc34e83b11515021e2ff860715f61a0a01bc023006e211441287f7026e1a541cd88a70107124409a4037871a00dc041841501f6153c4088576810700dc043802301060d5c09188030f8a0d2438a87be8247153c1a48105024504d617986050c91048e09187630f56142c3d341238f7e2db4066860509222ebc32186490c460be443880c197661072041c41501820da41ab808281831a54056c10509d9020e2a787c10ffe0d240828059044620d45b680cd13f2178c59382bd05e221c40bc40378a9e041426d8105015a23ec01b854f14d2020c23688f3057502b61ef834b104223ec10c8273128a016c42840ab820a136a044c58d0319021e2a78415020a135c4618485031a163433f406b8a9e19fc39287a308e6165407a867d0311008e043880d004601ac2868089115a204a044c02300d61414403839b10ca12ec433406b810e20340a288650266008c0b6806b0a0a201c0d988050cd20df4384871907ea148443380890d2a205440f881b09220d5c3f382ad0246102a011c7c9010e008c40988cb0f52039c45b884080471f2401187a9010e20344568087101a14b455488df1175008e43e8022810f021c40a8505100e06cc40283590f52022440f8b6d05ad02260d98805102e2102043c08909fe13e440985070f5202ac43381b3100a1414403881f019a1a5440d806b02da0df4385870910121dbc05680e101d223bc0438899067a0cec09a8203165a322c56986ac810f021c40f40ad959a32543568ac30c3617f40cf8685075e1d92055c1b3100a022428387a909f2204c27f84dd082a20243b787c90a6e039c0e7881f019a04f40a18aa1126216042c2810b003e19942aa80ad0bca02ac2e883af0181022604488db0fcd02260e3881301121f2446587a901ce10544428841039e1c0409e4209881a023a044c1c701121414403835910ce1ea20e3c1c7185a226a0e3c7c909ba1054282880703662014404876f06b20b5c3d488db11c9022640f8505100e022444941238c3e22f2044c123011206cc02d88048113022412d812383662fd44024089836620143f38b6b123a25c42aa810b09e5021e0d983a9100901ae1fa88130a0a201c0d9880510121dbc432884100d61a5440f881b041214d42978089010e03345d88caf0aea190a066c1c70762228a043c1d9092e021c2c1408987ea21944208813041214dc29785350366201440f880906460ea40668970810f125c0ec8087011214bc29a8bcd12de190c18a81430d02130c091420987ea204c0d9880510ca21040358505100e1a5440d881f10121dbc4a0832307522b944ca888706da0dac5a4891d151614a42fa8209091e0d9c06ac58503b2)) (q (ReplayFast.packedGroup 6 0x187c4c488d90206101c043871d0e321c0c3da86430c8a125c18140578922066c24889bb05fe015c324406d80da067c3e0406d8d2a01b43dc8c4f053101b6053802302c21e941bc82090f560c8c3e283a90552113c08c87630f5e14dc5f281dd00da21640ad815f02ba09ec14087930d6e03ac0e9817c82c30aa40cf87c10d2a05820cfc0a7004608243d587c507520aa422781190ec61ebc3028ae515e231b45d082f90dbd029e15483b9057e1f040cf80a6857f184c1c28695062619dc4d2419f833e0afc3d9419f82321f1410487ab033e1f1410487ab029f0ea45b5840d110e1a1411c814e857f1f1431c825d04121eac20a835b0bda0aae5b5805a854f04943d642a38716008a14fc6b50d2d0a3e1798b9684130a8c1a487ac833721c434e8ba30d5104663e2808981121eb41a487ab054e02243d68381053e1f0408c87b915520b5c154867f090a184c01181730fe5046615380890f5a0e0408c87bb03360a3c33f85fb110e2d244f689830472185c10487b28337022414782a70f5a0e0433f82a90c26066c0534119811212b408c82ab01ba24f42d682bb8646199a08cc4ad053e1f0415380890f5a0e043b187af15a632ac41e828f0cfe17ec3cd8983023216e2155c7ad07022bb2153c39b0f8a02243d642a3824a1f1214fc47f0f8a02243d6828f05330e0423c428f8a8e0aa2098c0990bb504960548089024a0e64098828f0f4a153c082896107861eec0de89db10510a3e1cc890d011104c6044838d05321e92092c37506e60224030866901520ee401183770f4a153c0828c31024a165c624843a824b183c09882a90efe02ec03f8125031a184416681fc8113018433480a915520aa41cc86850c2e0224306867b0c2619cc3e08023113a2a2c466845b0ff9022605483990d0a185c343855505522aa4044802306ea0a7c14787c0853f11fc251865b0b2a0b84517408981520aa4554838b0cfe02243d28377053e11fc3e0408995520e2c33f810500fe02244aa429f87321a1430d8ae515161ebc3b186870552113c1e083c30cea0c0457c87a7143a0d2c39b87aa853b088c4a2429b929e008a14cc1d50f890a4e306812883ab07541b98856851b0d145548c0684fb192415f8642834b189c13e85f8833b2b5c30f8491092e12342ae85610d96169c5438afb09bd015e20588710e2e015c22a86ae832715841d88193033a2be40d24249961a2db41cd4247802a002c00983dc84170d843d642058a8e14344c642038abe32220f1c6030bfa124402c84230b5e27e431e8c270d05077619183a906d5072661084950d2d047e08f86910daa16a411e871b14c5068e2d4823d17b1068640e84f08337088c011417b8626008a0bbc3850045034e3cd88ee81a30d643d240cf819e089c4a240cf928a10144ba88e3080a16842e082c9043e006406786050b61033e20285a103d617042d8841d12f6182425981a109390326094805080430e7c23840198042006403e40b58b4207ac32986ed0d3a1d3435b86011306087c12488e30b8618942b54019819e0b94010837b03aa321c0bd83e907c60f4c43485a1016a03441d18b890346066c2c184170826170406489830c021abc3a980188193087c14c82490b3205dc37580c901962dbc35740b58b4202940f180b481a316840f5817b07a60fa406782e505ea194c37686970042075464380d105461a743a6837b07c61adc3008983043e0a6412488ef05e20e7c2b58583082e17045b780cb01a605da068c5a103d6033c17a82e50d3a1d3401081d5190e05ec20988e30b86105c14e85830d0215aa067c02106f60fda05ac4170b81008601082e5016a088c1208266816b05ec1ef83e50406008417285a104220f1c0ed808b07d20f4c0f582bb01a20d5405a824706820cec0678b7b143103463dc80ab0f4902d61ae87aa804305ec1f183e507a616840f580210b82170c20b84190c82034437582050b0a029429f87410d5a18044c1821f0492072414b829f078e02d414d8696839308141e48b8905ea1a5a068c17b0b4200842e084190c82105c2e1820307d20f8c1f283d303d60aac37786ed0de20344333820b0d46033c14686a9014a07240ee8652814b02942c2428d8b420a32068c5a1054e12e435780d1051b18042fc898305260a344df82c6855716840f5817b07a60f941f182030042170420b84190c82170c1f482a30cce0a9c35786010bf2260c149828d16720b1a153c5270a4a15f2151c20b16f60922081c5590d0500860bd83e307a616840f588690042088c5b382ef04ce27c42df80570836040c2c181c914ee0a9a010c8690b4207ac0108445053a07240ee82a705431564557429d82f621a40f183c7052e0f0a0f1c1e3088a16840f5829d0dda0a841538681073e16042c18525082e199c209820b10ed0a862d0855b053616042c18525082e199c1058412853b1d54361862e83c7300c24980a58a46160a010c86902f60f4c1f183e50b4207ac0108297014a1abc3568753040a1d0431783c70a7e078a052c17b07ca080c1f18021052e0fa42d081eb0c0218944c1821f053e02943758743040a0f1c14d86970ad60a8214dc1a3073a160c20b8876840b07240ee8696814b18941e981eb0e661a8c29f8c03014a0eec0e487790ca61d34376856b053a15f2052c581078e068c34e8896804321a40bd83d307c6) (ReplayFast.packedGroup 6 0x88c53887d306921f2c0ba814f0fb50bc61788262804b14bc01242f18fca0bc43e7876707520c8c0ba87db033a29e419e891d137a31b459f810b0aaa015c2f287d285e30bc442987cc85e306743f28b6b04c70d243e540018b42203c3cd8aeb054a0ca411e821d095e24cc22c8a7b0002090630584470ea106761ab87c6832b187c518819d02060904323896f05fe098c2fe86031516065435b42bd8cd21f9403089fc831f124c59389f9057a05720b0c2a905360a8c296805106d204dc429838702c20e743d681c511aa04a441d87770f9a0cfc178818f0996038c1a684a510410e760b082bf86b201b20b0c38706d204dc429805105360e7415f80150016004c0b0439d8a5a071446a883b0f9a1a8407381cf185220fc5838a83027a1c8c4a085810c96042c08f88470aaa17921c3c2a905460da409b885300a20a6c1c387eb025209ec19f4387857e0d521b4c0510536152c094835900da05f41aac35715b105f62a580150016004c09481618c5a0d24551410d821a17cc3f281cd039e1b62086c8730c7205f41aa8161021a10f42f982a30fca14e42c28abb08a216e410c81ff066505861aa801111560a8c5f185a303fe0ccc22084da821b21cc31c817d06aa0da422387510d5a1d1c23888030f42182c2f987e501ca0a943c980df02222a0c4e9813d0f2e04340b0436986d220e41aa817d08e2200c31c85f3054600443f288ab0a62014458788af0b02233c2aa88b5070e037406f82cd0666086411a85650c9e11f427c888300b227e43148140870f274c52c84f911050da6197847102660cd4028869506c90d562f987e508e2200c072835506d217cc3f2817d0c72180430481ff110611c440180e5002222ac11188730f420e1c45a811103c20e744a285b500e219842d285570905044608880df02790e762cf87dd0e2214c42ab849a870f13e426c8863070b0f7c4a2436988e2200c2f987e51476088c5b38aab0b720a9433080e506aa220c00888ab02fa21cc3d08863116a120c2ab87dd089e305a1aac4711006088c0f0887300b22c9c0a086410d1e1c7c428432f8cd218e41ad80bd00c21a3402842338ce20e1c3e5403589a600d41fe84a30a822e3c2c7414d829a163a065c0cb0d89076606987fe837700541c240e38962038c263409586b60da4119820b073a0d5409b81d9012a1f3429b836101ba01445c88723107e211c0dd85cd069e027c5b5832e86ab0e741b0835b0cda076406e83690cd210ac4288355041602543e68537039e0e9452c8846865f208441680170f5507661ad81d9046719a41ce87b083b30a8c197835f0fd60e9c1a782350ed20e741b4820b0186208442880bd108a08643bb883b15a603a411983eb03b20a9419283bb077a1ad42978b64877b1ddc41d86c10d8d0eee11d842883b31a8c3c98c6d165a0764360423395a616e449985b50c0608cc2d2827281d30fc40748932874f0a8c199439d873a0d6c15183a7167619ac1a78821134e0d841af82ab013d0e9e1ad839d13d50e960e78904873b19a4030838b911601421c2c013001618dc3bf438381fe083209fc117027d0da6334836106d201843ef842a86d30d6c1e5836790a20a8c0e28b3a86ab10ac422434188d611bc26940a589760842011c0a5004501ee03d8022857f0afc011428b8516227201bc28b006d0cfe33b8022856b0ad4011433b8fae008a034c06900450ce64748022866f0a2c479432f92a2008a193c32f004502ee05d802280ef01dc011431d8d9e008a118c231004501d603a802282ff05fc011431596e2008a189c84300450c461458b36861320ac0114307934a008a181c7ef00450c06145886085e30c240114079851601e2166c95300450a16142802285630ac4011408185160202163c28b0639084e1098022856f0adc011407f80fe008a160c61300450ace159802285730ae401142a98c1e008a11ac235004509ee1888022845f08bc01142518706008a108c08f0f820d64425884c82d7007441a408f81a61ffc453808f002e21340088b6b0b15023e06987ff114e21ac3cc816b106a30a400883230c96221c1d4897100a608e439d828702161c5c458840b144621fc28a85e50b76023a0f0c05315cd05ae00b83491099058e5ae82e3048208440f040d386ae034a09cc323074a0cec160836a81a7213406981390696094441a4139909a212c0cf87c1118e21340698abf0fc1034e1ab834b106a0d743e0884d01a6076c1c683930272058c0114139909a0d743e080170d32229a069c35d0f82005c45381050a8a22fc49d88b0818f0484206806504b621244c586f4804b12bc2ac86830c462bf43378acd059612543298025018e034a052c0ff0716254c0788332803b0c8c4d0829906b209ec12188870f8a0c8c19f8117014a1f9415489a1074e0cd44cf89b5127e05ac214869b0e8e00740b0813904d6177c20a82250dc900761218429055218fc248801c85530f541ec85c480f701ec0828c3116e21bfa00ec01d0dc9029613d832313420e9c19a899f04860cfc44389b50ca224fc3e28873039e03941b481cf0486186421488d30dca1adc24880a484f7090c19189a1110e09ec14cc39312c909ee1cd805083a7079c1c4419f890e066e5548ba882fb11fc0284161911e160a0aec08d060d056e0738a7d098e2a542998294814f1a7439840878b42)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc00881c50cfe0e342ee858903f606a40a641758946183400881c508fe0e242c881ad029b0c2c26781f88293211c2818389029213c2090c5a1147603a40008b6102f504262d08c9b044e199c44a84af07ce118a01cc5a30c0216ca015c47f005600e412e810912550436073852a82130434286854715520054005801307020d644d881090665043623f8160820b03ac059403980560e041868354805718341aa801106b20224306800b002a004c0828349156200e41e882a90bf611fc1118bdf021a1b6c4f6823f144200ac5ed410d802a002c55486fd068a13dc1468a2117b6037402c813e820b183415485fb14760d5207dc695106a092445840f185de0c444264029904220b4014883481db200419781d881b3041400140cf86c2027e1a7835b013e0042062c0cf01a203143fb80d901e2066c07640f181a2036406287f7090e03b63d38abf0021036600881d501a30e3400140cf87021faa062c38110a61faa060c2c115b102be22386f881572cec2a38a68813b07bc001407b84a60112032caa90192135c19684610299014607d80028043094400140178a0e0192008c011002e214445586cd021a231c2388803015e220c02c801710a201441cd864d07be00840558002804327540e780dd17a212f200bc0af110611c440180210f8a043400b88c7115627ec10c822305460ccc026c0dd020a274c0e68002804300440268471069a20e440183b90cd21e8445580ff0532008446382fd00d60f1c4f382a3067606f41bb80510006165c2a780f100f5008631c85f3004202743ab40af815e03040018011038e22aa060c851069221441ac87c5021a231c238880310e61e8441c80c11156039c61489b5132a29f4295861d0d2e087435a40c1907221441ac87c508e2200c43982d7039e007443188b501ca045c08881cb0a7902d60f98002815f27bc026831f0f8a04341dc866900a2165c16b404d8716232200cc3b91251000e3f280d10fb200843f080030f9e1d9c057801906920d643e387cb0f4a11dc0ba82910fb6013406688630fa6295424881e3030a21c2057c0210fc20344001876700321f1c2858262809b000c0bb80d1073615cc4c682c10cfd008600183b9164a000c34a80d10fb2263424080ec80330d5c001c7e5015e1a1c00187e5018218ac00c804d037a1f3401083ed0fc211fc06885730fb210043e987cf0aaa065c2c9859509ee121c24487db0f4a05d406784050ac6075c1f182ad0169030600c804d037a1f343f2802100060fb43f0847f01a215cc3ec84010fa602bc2d0868903d215543ed84f70b2502be0ce87cc809b1f3402683c90f9a0c04010404d8f9a1f940108003052e215a00cc7cd0fca008400185a101a21f3c3b38019009a1e940ed80c1018a16cc013821f015e0a5c17282f507461a5c2e886a317ee050a057c76701a21f3400180210fca01343d280c10f8e076c1e3839f015d03163e6804d0f4a076c01080030032034430480c50b3e06244a240c58042180430487cd0fca1f3c38782a10d6503060ed80190b42088c55582ef053a23f40f086090b3e1c4c361404d8f9a00843f2835d14ee1f1a010c7cd00061f9401082a90099008601080d116121f942b987cd000619fc23f804d958e1f82010c7cd01a21f64001802101ba03fc3d281db028601343e584e3131a07fc1c983a1089e2d24636862512fa2d52026c0d10fb209bc24087cd0042037406887d901fe1e944eb87d3131a07fc4d98c6280432c2406887d900060ccc10c894507be120426d40038f9a000c010804d0f8e0d2c20887cb0fca0e7c5078620809b0bc401080030f9a01343e380c10f4a0b340b080dd08fe1f944eb8399018a1f4a060c0d10fb22c2419d404d869610443e5805b0fc9008601087c704de0132010c003004203443ec816108fe2c243e687e5073203143e98aad15e21a1c34281210f9e1d9c06087cb069a0ccc3d2821909022c9c45284da818309740018021057a0cd41b280d10fb2058423f87e516da1f6c058c4fd081101360108b0901a21f643e68121057a0d7405d40218f9a008410687c680430d2c3e5835d0f4a03443ec812101a21f6424084d70fca00840ba87db09ee0c0447b40038f9a1f840018375119a013413787ca80071f3415e87e101a21f6400187c706ba0d2c3d287cb07260c8c49d899516121ae419e87db02161d6c3e980b10242120419381ff0b2e03d2058c0b10922076c17684bd10e214b406040b18ae622fa001c7e10f9a0bf406887d90f9e1d9c0ce83c7037a07dc0ef8649091202c43f2868715f215542bc808d0d2e1dd42b986ef14c21cec001877d068a03620fbcae50fc9077e2fe86030f9a0bf41e3804d0f9e1d9c3f286850d0e2be431d80c50fa6077c0fb8a1d0eea21c415640c58d0e155406887d90b361f6c4b082d6809b0bf4068876713c6279c1e083950f960e641cb834d0f4a2ce45a080c50f1e023434987110dda1d64395877d00b2013447a8631087e17bc1f9889e85e31f34106c301149606761cc87e4824303fc07b81070c6e0832032c25b00ca212409086f482f718243c940d18976034442a8b2481a3214c3e682f10fc21f940bd83290f961f3c4b88887033a03441118995021e0784614873482f71a54183817b05520cfc4c6432990a60d243e642f190a61f3417883570f8e1f944c6830d0582) (ReplayFast.packedGroup 6 0x78441d877715e2144c41f80ab109a02642e988470bb6185c08181090d0902ae578860505e62b9401286de80931604475813c808f02b4032883f0092011c5698c29026620ec3bb82a30156051c090808514d2154c2c6844f021a01fc23a83df084a24cc27580e115d613044238071029a148c0ba410d95ca039c0868a7d160e0a7a090c147026614242a48121108e10342754049893e29a2023c065015a20fc0238135051e052c30281e11272126430b8b5d04720a9439780490dda062c126404780ca2b4c0568133054602ac0a3804701ce24cc1ef859d108e12b45728b0702b5011e15180ab028e08140428a6900b606440c6807f1042028412b804705a60ad20a2c2d7015903c608285b0817b0d045be409f86c2027c0a280f10796025404180bc828b03c41e5801102ae02b441f8197069e051441040f186c200440ab80ad017a03c441f85d7069e208423b809e81e3082c1af87eb00b2025419780f113e1057e0d1815e833b14b459d419b80fe0ae20abc34f06be065c04a80bd0fd60bec30289ed107e055c0cd8197012a02f402282390295066e05e820b012a18144f6883f1042065c0c54199820203cc3b4419780220d3c410835f1939062e201840d11ba211a0b6c4fb1675059e0b681668007062c001419183ca000a0c6c1f1000504060808002831307b4001418586fe000a079c0f3000503e607c800280ff01fc00141838a9a000a0c0c551000505960b2800282ff19fc2348013001600541ed417b8cde07220bacc6b0905057e330876c829b29141394149883e1ff2013c5a1004d02ee04a80ba82730ebc597412f8faa1c32082c3d30fb903be2d381a481af12bc16540c9865e29aa063ca730159027e1af809e812302540484075888601d2056c075108902a641887a2811f02b4001408d97ea004203ac075002101de0cc893680eb02a403080c706ea0ddc00183b906e619a409b83990f1201d43fb834b045e20b418a8077011e165c54589951276221c5578ae50d721a74046874d0dde15a412585270f3501de1dc834b076608bc13d82a905660ae41188ba5089a1554166828512e205fc0c08a0900ed031e1cc80c711ee02a2063c0a9001e01841dc813712e60e643c480750fee2a2c1e181d715ca08841a586ed035e00a203ac399026e031c12e8133073219a41dc813706ee000c03a863905fa165c2868c4680eb0ddc001837506e60e6409b878912e62abc342896115e231b458288fd05c20ba434e82110552216c3c4813300ea0c4c0dd844d089e0ce40618a8704321b242f78bdf16dd031e1e088f705fa25ca062c4f90132166c20685cb0aaa042c2c181410912285205fc03b007e09a2057c511018d026e162874a81230d640fa4089831a000a040c4a9063501e6007884c80cb003c108403786d60db4141815f015d00b61718448805709fc1408792801f004423f802b001e0a4c08284bb1552032433f84a306e602241708091037a02fc03280c501ae03bc016831d079200da016c0bf0cfe07e404d81a7005a136c06d83fb07b60a6c03c82c70456093c10b402d89a211d4158802d010103be2c884d7035a060a062c01100560a4c0cf810480cb0224048801100560a4c0828aa908fe19fc00780ef018a054c03240ef85a20c2c0d480ee818b02fc0b0838d058e026c0fc409181120044015829308fe041455480c90946003c2c7859509ee15542b8809b0122031432a8411058e0a6a062c0110c2e1a0a044c00f08fe00440158293020a0324251865f08222aa432d85c90272022428785c70cfe0dcc16b8161071a0314001814d037a05d40bd80d709aa052206bc1a901ae22fc097417b86e60d1c085890316a620fa0bac1ab076d053623f801100560a4c0828aa90cfe0e34001800f0192128c32f8411018a058432d85c9027202242e383730b1e165427b82df0ae206dc1a38149920605344234139890e074a082c0110056003c23f8129038a128c09b844302720464082865b0c2e17240f385950aaa0d3441082990d150416008802b0252071423f8137088604e408c867f071a000c0b084a3089e003c1ae87eb05f605242e4865501321ddc41d883f07ca0d3441086e905320c8c4998601020905260f3842d058d04e623f867f071a000c015816106e6128c00780e7029220fc1f2817b0822197c09c830b07c205d20bdc2fb126504e61f2802b0006039c00881330eee20ec23f8161001e02fc0fc809b058e0d2c12e88211266089c10f81390369052623f802b02c2128c00780990caa197c2e4814909fe05d41638091017e1e320bac02b108e0d2c0a6c821022e0a64191833c8293128c255838882431434001852d178e0222007c00f05ae11fc0b0800f094e00440158639026e110c41d87770d7e07142ee867f0bce2c9406282fb024204641a6882105322d2a090c9830c020434090410987561ada01ac777107616844a285b1044e0f9a007c02b002204a4306847f065e042409b84a30bba06440e2867f071a09d432d800f0126026c01a80fd09ee05d201ac02b08fe00d424381f90f190426197847f00560044094860d094617740c881c50cfe003425d8443107e0e3408484dd06ba0cbc28e81748213183423f8011038a19fc592838d02c21ddc41d84a3108e05240ba814d0b2a15b4274830b0cb6003c16e82db068e20841918108829b)) (q (ReplayFast.packedGroup 6 0x28e1ef84150bce13e421c869f0912234202dc5a10eee20ec008837306460ea44b881dd0cce216408782810e4e1b1401a865d07de1aaa026c2bf0036004400b80ad054e1edc008803996da02c44234033923a0c8c0ee8b490ab20b14523402d86460ea40ee80b31691006e00d80030a6e29140a9801c8037006c03683590037004425d80751076000c00d802d02a61faa016c0030036097400ec0e7039e14dc232401b802212ec03a883b0eee0a9c1ae82fb0fd605f45b3834d10422db400d401586962082001c003002a0072015c0590bb205e200ec1850d2a04dc06c84810cfe1d742424015800600440028003030a03f40088017002a0d241198aed002216840f5817d01d200e44a283d302b9005600885a101fa07ac0be8003002e03745898acd002a087c1138349046603340a5401581ba2b34589810101e61a542d0898301d200e42fd818102ae2504263801506921e4c332802b031a1dea001c01d01fa004400b80d1000619c4026805b015a0364240834b06661fac19b81e101461d74019883f0ed22bc40498b27040200b2051cbb3191d016e008801701a2007407e80030ce2013402d834b0fd605f4081801080b701343bb883b00221684074834b0fd6078409d8af102c62d843de404d86960bea001c1330cd20cd41b28011019a2db442380d10eee20ec099805b015a0364240805f09b620fc1ef8031000602240d381bd03fa028c1d4891d1692221c63682c90099016e0b3841100b600420cdc91d11d625c20b3c0d102ce2bb4008817d0b421ddc41d803901d205761d48b61110e31b40ae4167802205f42d080cd0eee20ec06e8199159a08040b3822702970c8c1d48b6112e200ac0a54167807203a444a879281fb03f4036835901fb004400b883b054e1ddc068835d069a1fac17d867116da211c01c80fd015a05f400dc01b075226d45a48c6d0e41006e64d87710036101c566883281fb120407e401d803a0044030851901db0d6c462401d8022018428c80ed003a0d240b3401d803a001a076c0610a320d5c07640c981920cbc62240b38bea02ca0cbc6250bf105f629a860902f9064635b86970fa22d62067c357019d061e5c98880819f033c40040af81ce14dc0e78187015e04f44758846831b091410741838ba21a920bfc3e50922035c326841d00aa102c43887190f6a09f20bec3eb0dc1054e11180e712660fac29b86a1039e29f456680390da504a6334813306c9028602c80a1028101a658480ff09ae144426d806902a604a41fe4167906e0cbc41a416186b620da048c09501221f0a05dcb0901b202ea0aec2450f2505562a38a20813f027c42741518582066a09cc69502c1047e08f85e482631cd4135813902b904ae35b8793021e307a094c18300fe0222092c1b102cd044e00b80108037090c138801b0226101c2e286630b522e12089c7170e3a2dec36b811c815f073c2c040a180b2043c089811704d217641c7873480e7122c039409980b21932049c05913e1020627b80bc8047008c33f407d90c61fe2011c54b0251005e00b8399004601d403e80d901a2120424284810cfe135c461858d011101f603a80d901a212041dc807d054e135c26d8153001101f60ed813300ea0364068848100c219a41dc88f7078e0dd417084db0062022400181a703fa024c10987a305520ff42cb8308809b25ec34e86a9151e329c2c288710b7a0c12011c399002e01d4011807d009a243455484d7090e020203ec90d06ee003c33a887e804701f448680750046020655f812480fb0dec03e83c1001e0bdc0ec404d81fe0134092406780b205445934017802e01d41cc890d0902018e06c875c80bf120406c89ce808712043ae401785ae01d2009c33309b208641c2400b89f203141c284d8801300c40444007802200161c0805f01321a540048005000e002c00984a10c1a28b4040867f03221724234843300ce0d4c12c804480170024002805f01321a5400984a10c1a002c32a40098012017c34a8099002a1284306808102fe064432a800b085e10cc0aa80668017185c02f8099001e1034021400580be1a5404c800f000a005c00584a10c1a195430b804386922de402d882e802f017c34a809900161284306865503221724161834904b1001602f869501320f741ed844b000a04c416185c9069209640318317002e028409584f5037206b41e74005800a017c04c800f065e2f6c5b68aa306a6185428d842f086a12a403340058d2a017c002854b0132003c123801300160054022804305b60d24615825916da0c5c3af875b015e04aa002c0990cfe001430684d3048e010c27c861717b62234341405f80be003c0be860d1442004c00580150cf21bfc06e80d90706073c4e9835482fb1a5402f8381001e19fc296854b09020d6403681cf02fa2b64642819080e7182429c807307c6117a02fc695001e058409b805f14420f940c685fb0b72088c1aa418d8702055c11b8a1a80bf017c0c641918822272202fc695026e003c34a860d0302055c31c835900da1a8407381cf0a2e017a0c6c6950c1a0604007813702ae0cbc1ac806d0a42039c0e7872314b221ea05cc0b905a906060c281810cfd055e2968537030a19fa0a5c371076a1a1a0a3c83b0eee01e4084c22303c230a43028a7105e6052c09a82a512721264190872f15f21b7447741038072) (ReplayFast.packedGroup 6 0x6f40868ae5160e192c0a1813d043a09941eb8ac302b5006e008801d003e0074008801700f218e400d866904ba00ac27b8345108e20fc2f68997068a13dc207801b04ba052454d804480570074008801700060a8c55486690036097426b80dd0662041c07f80f70ed20a9c1b282d7003a004400b8aa909a601e431c801b04ba000c41f80bd006600c44d68215050a084c0858ac90a8500760158003012a05dc1cd801c8077004430f898304be28c2019c00309a602f401882b68057000c0bb802b07362aa42f8402b86920b5c31c8669003609742f68011000605dc1cd8aa90cfe0aac25f401b8022006c01580170fd500ae00d800302ee0e6c55480c10cfd007e030809e80370d740088017003500765548302803704640088357069600ea002c1d90022003c334801b015a1fdc0028363003e0034290802b11422db400e402b834213aa00fc0ad0d2a000c154801100ea195c30b8b49003b0d44416401b83b2004403a8003003604e43f5401b83b20d7400d80030271006e001830f00220a9c151822f003a054453440158182060456c400f802201d40194003800600540078223025a006c04183590231006e00a80030022003c1118a71025a005c3bb82a70a161eda007c01b002a1054001800f0c7219a43028381003e0e6c01583570bda23b43fb8aa915b219fc145808101520524207807b0c69007e00f801b002a000c0088605092200ac2fb81b300b60d5c02e82cf0f4e01045b680cd10e20134027842080bb18142d2821f0b65007e1ac801b8022005c3f5834b0022005c3f5801b06ba046400f80ad007700ec410405b800601cc008404d8d2e194c35186ed0496310a01dc15901ea211a015c00300221814448401f8022000c00a80170c0a1ddc41d89ed08c6132410c80d111cd006e1ae834b00220a9c00b80030c0a00545d784910c86186c13e81b30eee20ec4108b6d019a21c420e83e3150e247200ac0030022181400d801504460bcc00f811902e6099c2fb803f0211007e1ac80150036004400b8003003e04640a38172803f004400b801b002a1ddc41d801f0f6d005600a803b00560b3a01dc01500360e6c01d813705ae0d5c3f8403b802a006c008802b0fe21fb43b583590232013402e81590ff100ae1ab80158022005c0158014806b0d2c3f5402b8022005c41f801b028a000c008802b0036046400b87eb107e1ddc41d8605009a096c0c58035108e28a408b82af0ace1a0450183af0c8a0be423d403580b60042015c011002e249a00dc06b00e20d2400d802b000602dc4138773104620bc01a88631059006e00182f3003600ec01f826a80e301ac0158003002202dc00b883b0eee20fc423803510c602b2035c06b00e20d5c167407180d6004400b8015802a1faa035c01116da005c00180710fe21fb43b5806b0ff101c61ab807080e7188c173407180222db400b800310761ddc41f884700d7021c0cd401f80060bcc11180110c0a01ac084813504da16e449c801e80bb066c008405b89fe0172026c0030022181430f85a11306009c46c86450c8616c410f82f908a2126439481830e5a0ec4097401f979a007c1df402b8006004405b82230c0a1574341862312c200ac2d94035800602ac008401b8446000c00d806a805706cc33084e1040611ea00dc0030c0a00442fb8025036605f456986b512d2022c3a4400f803600d400788810022018404f80030c7200ac026839b15520e0433f828b0102121424388b301ba1f0c02c813f045901360078003005618141798186806b22a401a8003001e1a9c440403580220184019c0cf013d003e007801b802201841ad809e801f0044030809f045a00cc008800f05ae2db400d40338022000c030809f0056187c49f822c801f0044030809f001e0e04015825d069220dc01983a906460d643e18287116613fc2068bad0c660cdc1994033933a000a015c01100c2217c04f401b90c622ca007c01100c2027c45480cf06b21f0c007834902c1003e008800f10ea22ca007c011000602dc0cd40038006004400b8079003619a400781d901a60844554838107360a2c218867f05ae13dc243806d0bf61e8c054887f0bda22c42078a3b01ba01642f5813f1069003e001800e8037000c008801700f2003c07640038006084425d81d90446004400b884d00361f040f0802b039e00d42c5801103b21f044358b6d014200b6458886310fd00ae0ec821101b212041a4883516da0334458805f005621fa00dc0030022005c1ac884c8007006c0018011009a00b401981230096001401ac223039e00442d081eb17ba03944a283d30069012e607886c806700b4001804d039e004400b801b015a20ec3bb82fb0fd603940f08b6717ba00cc4108035009620fc049807300ce0b8c5ad8391150e1a22025c011039e2f740728777015a10540628847074a044429c810500e100d65b38a3b128a182432e8105164e275411e8bbc806700443bb883b039e2db4050884711c2031441f402d86ae004400b80150022005c41d801b015a000c02681cf16da211c01680c5107e01cc1bc8032805b00440e78bdd16da211c3bb883b015a168402d8035001620fc3f1807306f200b2005caed001500d600881cf17ba2db44238777107602b406e80f7020e04f40a18769021e012c1008035003e1a8c051883f0ec2015430080ef0e91))) (q (q (ReplayFast.packedGroup 6 0x144044881100a2010a00cc01b09221084326840b07c620ca007c00106b21ee2000c01b002212ec03a8019000a009441d80010a6e038c02d800f066a0d3415386a1039e039c1d2883f0b0204f40158846801f006c0008537002212ec03a80250eee20ec00c800510422db4423800f0d42073c073883f11c20122007c011097601d4012801b1042006400280010a6e064c02d80e30eee20ec252400189760064012801100ea1ddc41d801b000a003c19a803318522bc401a85a100022d8435180290d22307c34b83ab17f500a600884bb00ea009441d801b003200140198777006a000461485a116c21a8c358855d16f200a40bd40358022006c25d8019000a009403a883b00662bc401a8037107e0f9402c80d714462ffc211840b10e2122c38c83ab0cba25ec3424037802212ec03a8025006a211c0018b090036006400780370422103412a81990ed2049c06d8c0502ca15ba01ac011004a12ec03a80191076006c0028033185212b42ae8c670f3630840ba811507ca01645ff4033801e00440128046801f004425d8075004a003c00d8019000a0974410812916da211c5a483a912e22dac4da819b18da01dc41f8c5f006500ae2aa85610216047a014c6250e9d009600c80030272029200cc0110976009400c802900ea00d2014c3490033009400c8011001e006c31c8669097601d4001802b10761ddc014859716da00fc5c8883f010e02ba01fc2a302d900ae57983570022006c578802500321fa45b6808d0ff205fc0cd87f0804b004425d8075005620ec3bb802480570d24007801904ba04a400c800302ee00ac55b895b017d00ae57980258022006c00c8195004a30a45728af1007e010435a802b043a0eb425880e10656070c3cf8c9505290106375869700a60bfc3be403f8022006c5788025003230a44438971021e08ec00d873511de1ed40e14019803208241a680188057070435a40198022006403682a6803300ac00884bb00ea249c00c802b857e004400d804100b614dc3718a4501c618e425d80750eee00a4012802a807b00f401f83430ee500ae5b6802b03260a443de4041808200440228047869a0a9a022c04104120d4c020c011097601d402080450fd60d741534045808200640364041802212ec03a804105122082020c01b00222b9425d807500062db41918887169224741d489710476186c2ac8077168e0db4141837d0de61c12015c02b043a1ad4368402b84760c9408e400f80060254007401d94de0604218400f801e004425d80750692027a007c02b003a006c25d800f106e1a84440801101ce14dc391814f116500ae25d801100ea027c1a48003002212ec03a809f02ee00ac4628695019100ae41b801d0266000c00884bb00ea027c0bb879d10de003c015852d010a0f34181402b8022006c1d48ae9064629e45b58003110e25c45a48b3f18da08ec087848f01a9007600180908037007400d802b015a000c1cd8205018d00ce0018011110e2d2418c8b4680570074015809d0066004400d8075040a000c58480f90f0d00ae0198011003601d4015801d000608140428367011e161c2808003003a2c24019802b0022006c03a82a7006e0814534807f08ea0f7c1ff841500820ccc10c8945008d01060cc8331050a0ada01bc23502020cca019c359003a02d4015801d00360814042402b8022006c03a804500f20044022801b00ea1fac008801d00060d741538639045e2c2400d8075069600a41d4888716922224545802b0472185c42385d5107e239c4ee402b8022006c03a883b003a0ea4443891d169222244ca8a8b15ca2cfc11c85230c2e211c2b487950baa1d141f5845708a620fc37682610845007600e801b00560e6c09b402b80360194019811901ce013c5898c29003a000c0bb802b01c605c42138037069212fc1868aa28057007400181770a5a010429d85330022017420a80330232039c0278b1314fa2adc614802a80bb00cc08c80e7009e2c4c53e8ab718520074001805d07ca01644f289dd09922b6c2118455043a01842588a4280bb055402e406180660464073804f16262adc614801d000614b4299805d13ca118c10e83ac80bb05dc10d88c0809f0074022c003008a151c1aa404582ee23041ab80c0808317ec4604037802229f455b804d0bd225a42fe82a480570a940158bb10c86191424c82eb014d00ce1ac801d8022006c03a801d124e007400d80ad002201d40198639069a00a400880450522000c3bb883b0082016c01b86e101c60fac477804d0dee1114141804e80b703ac5a640378a7614cc008804505221ddc41d804d006e168c44a40378a7600da027c7f5168d013600887930d462cfc56182ff0d81010600880450522180c2fe80370996038c0204045802208ec44340418eee20ec0a687930b5612bc15d4037800620ec00885330d521bec1d48323110e08ec01b828302de0dc2019c01b00c9007600d8011054e01d403c8639003a1fac1a58029003602b407380110bd201d441d8ae50a5605641d48887123a2a2c2b487450e861bb462a86b48063000c00885a10c3e23643b2401d80220a9c00d80ad00ea01e4001836701ce30a400e852d098e13342138ca90eee20ec20a815f02410076008801b00ea007403c402b81ce06fc08d86dd167e1e4a00ec011054e02b40738a7d185201d43bb883b010a) (ReplayFast.packedGroup 5 0x20fc1f181970b42006c00281cf00222f745b680010006197435686e7004a08a410386668017000c117801b000a073c2f382770015005e008801b10422db442382a70cd200140018863107e005c31c88df0b2e067200bc01b0006213418782a908220ae400b84670171005e00182a90022196430b8b48802b004400485ef1691002600d8005039e00445ee800304822aec0e8400780da004400d8009000600140e78b29000e065409c816a800f006c0088005039e2f745948007002e0164010883502d2078c24880150031008600280110036275406f81cf17ba2ca4072802111a6078c152804c8043004400d80cd16da00140e780590282042c4ea80df1652039400188b1026230045d389ba802f006c0088005039e2f7459480e50002005c41a882711a6218c417855d16f204442c1861b0f061e4c31d8105043a16da00bc01b002200140e78bdd165203940008b6d019a005c14888d3003a17f40e18190803b1adc1dd812a802f00b400d40158c36190a004c9230036004400281cf16521fec066800906ae012c00a40098022006c3fd8b6d000a073c5ee800703b2234c00b84910011005e00d835700fa1fc200acbf503b1002600a86431762186c0044015803600445b685fd003201544b440058022001400f8001000a02b400d8003002219a400a8b090902005c59d87770b2e18e406c834b069a136c199875d0fd60a9c1ef8219107e0164578818f084500560008005015a000c240806901750016002800f86922bca002c349000900265e68018800b00040028009105a0004008801b16da228400780cd0f12048c1088195052224741d4819b0ab22cfc02b8878801300440078005003600f45788009054a120400183b9002a2b9401d81c30d2e1c1c1be801d0892036426d8225059a0f7c35180990186209c1fc86fe803b004400d8af1123a0ea419189710ab2043c04d4015800612041838011001e001401083b90ce2007407d891d12e2017c06c84db0aaa042c43f83df09ea01643c24009800612041838011001e0014004803d0bfa180c008801b0002078c00a891d1692156421b8ac4802b120403188268013004400d8005000600841dc8671086224745b58b49136a113c2ac802e800b000440580150022003c00d8005005200245728af10c0617f45b2857f0d6d005601980098902004400d8005000600841dc802915ca2bc43b2861f01b20d5c26d87e9002a24741e6802b001100ce008801b000a000422e85fd086e31b400883a90ff5001600d8003000a076424083068057006c00885550aba166c3fc402986ae1daa012c06f019604f2007c00f00da120400180210312)) (q (ReplayFast.packedGroup 4 0x6002800105b20044002801f0006025442f883716d600140018095106e004400d800716da22ca003c01b000a000c04a883710c6001400180950022007c09c885f04ba1cf2002c113000a003c41d4005800e001400083590159001e002834d000a006c008800700722082003c359000b00040038005069202b2002c0070cd2006c001801100160a8c00286390b2e14040114005803600441538005039e000c1a587eb17ba03941518669109a0054004841513aa016400680dd02820ccc009810b0432147c27a8067037215ba004c5a1003600140e7883f002e0064004853906de16c200cc0010006090407840178036004431289eb16f2211c4d98a68802b000c008801b06961fac15182a7000a073c00a89d500b203740a082cd0666042c10c823500ce1da40928934802b004400d8005039e20fc0628847074a14b45bc861714d21d742e7883080170d24003c01b002200140008007015a1e243dc882d039e048c45380cd11a62f7400587f701ca0a4400e861b0bfa190c0e184910321002e00083570159001e3348007001609741b2400b8022006c00382a71042033400182a30eee19a43f5822f002e002c31c80310b2e17ec011400b8b42000c3f5822f0022006c4108b6d108e0a8c426830f002a0aa44c180270b620acc13c80970016) (ReplayFast.packedGroup 0 0x200440028349003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295253 : (runProg 6 (evenMask 217) (s2295253,get4 s2295253 0) p2295253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h29 h44 h50 h52 h58 h59 h64 h90 h92 h125 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2295253 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3996,(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,(R Z1763 u114 114),(R u50 Z2760 50)⟩,⟨⟨(R Z294 u69 69),Z4111,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u29 Z1032 29),(R u101 (R u71 Z1988 71) 101),Z3231⟩,⟨(R u90 Z483 90),Z1202,Z2255,Z3550⟩,⟨Z689,(R u126 (R u90 Z1539 90) 126),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3915⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4035,(R u1 Z41 1),(R u1 Z41 1)⟩,Z876,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2813⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4132,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1094,Z2049,Z3318⟩,⟨Z523,Z1233,Z2275,Z3663⟩,⟨(R u7 Z723 7),Z1562,(R u57 (R u50 Z2490 50) 57),(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4068,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,(R u37 Z1882 37),Z2875⟩,⟨⟨(R u71 Z369 71),Z4159,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1141 7),Z2126,Z3382⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2366,Z3746⟩,⟨Z761,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3956⟩⟩,⟨⟨⟨Z182,Z4088,Z182,Z182⟩,Z973,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨Z444,Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3449⟩,⟨(R u29 Z618 29),(R u92 (R u90 Z1436 90) 92),Z2392,Z3868⟩,⟨Z780,Z1723,Z2683,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),Z1788,(R u50 Z2772 50)⟩,⟨⟨(R u7 Z305 7),Z4116,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2011,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z488,Z1212,Z2260,Z3601⟩,⟨Z702,(R u90 Z1543 90),Z2468,Z3921⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z885 u26 26),Z1851,Z2821⟩,⟨⟨(R u7 Z339 7),Z4137,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1099 u150 150),Z2056,Z3322⟩,⟨Z538,(R u57 (R u29 Z1253 29) 57),(R u37 Z2291 37),Z3670⟩,⟨(R u71 Z736 71),(R u29 Z1566 29),(R u57 Z2503 57),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z938,(R u101 Z1889 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z395 1),(R Z4166 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1148 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3388⟩,⟨(R u92 Z578 92),(R u92 (R u90 Z1421 90) 92),(R u126 Z2371 126),Z3755⟩,⟨Z768,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2626,Z3961⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z3052⟩,⟨Z455,Z1187,Z2203,Z3495⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u29 Z1461 29),Z2404,Z3898⟩,⟨Z794,(R u50 Z1728 50),Z2693,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z840 65),Z1814,Z2795⟩,⟨⟨(R u71 Z320 71),Z4122,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1080,Z2028,(R u126 Z3303 126)⟩,⟨Z497,Z1221,Z2264,Z3633⟩,⟨(R u7 Z707 7),Z1553,Z2480,Z3925⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,Z1866,Z2832⟩,⟨⟨(R u7 Z343 7),Z4143,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1116,(R u57 Z2074 57),Z3327⟩,⟨Z545,(R u92 (R u90 Z1328 90) 92),Z2333,Z3696⟩,⟨(R u71 Z745 71),Z1572,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨Z157,(R Z4078 u127 127),Z157,Z157⟩,Z952,(R u37 Z1906 37),Z2903⟩,⟨(R u1 Z402 1),(R u71 Z1163 71),Z2158,Z3424⟩,⟨(R u92 Z589 92),(R u92 Z1425 92),(R u126 Z2375 126),Z3816⟩,⟨Z772,Z1659,(R Z2643 u113 113),Z3967⟩⟩,⟨⟨⟨Z266,Z4098,Z266,Z266⟩,(R u92 Z1005 92),(R u101 Z1940 101),(R (R Z3099 u122 122) u123 123)⟩,⟨Z470,Z1194,(R (R Z2220 u105 105) u123 123),Z3506⟩,⟨Z664,(R (R (R u29 Z1473 29) u61 61) u157 157),(R (R Z2434 u109 109) u127 127),Z3902⟩,⟨Z799,(R u50 Z1732 50),(R u37 Z2710 37),Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,Z864,Z1822,Z2807⟩,⟨⟨(R u71 Z328 71),Z4126,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1088,Z2033,Z3307⟩,⟨Z509,Z1227,Z2270,Z3645⟩,⟨(R u7 Z716 7),(R u29 Z1557 29),Z2484,Z3931⟩⟩,⟨⟨⟨Z88,(R Z4049 u127 127),Z88,Z88⟩,Z917,Z1870,Z2859⟩,⟨⟨(R u71 Z364 71),Z4149,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1128,Z2086,Z3359⟩,⟨Z551,Z1358,Z2344,Z3706⟩,⟨(R u71 Z751 71),Z1606,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,Z964,(R u37 Z1911 37),Z2908⟩,⟨(R u65 Z424 65),(R u71 Z1171 71),(R (R Z2167 u105 105) u122 122),Z3441⟩,⟨Z599,(R u92 (R u90 Z1432 90) 92),Z2385,Z3824⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),Z2678,Z3971⟩⟩,⟨⟨⟨Z288,Z4105,Z288,Z288⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R u126 (R u125 Z3192 125) 126)⟩,⟨(R u90 Z478 90),Z1198,Z2251,Z3524⟩,⟨(R Z675 u142 142),(R u29 Z1508 29),Z2444,Z3910⟩,⟨Z805,Z1753,(R (R Z2722 u61 61) u181 181),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3998 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z814 1),Z1765,(R u50 Z2765 50)⟩,⟨⟨(R Z296 u69 69),(R Z4113 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z484,Z1203,Z2256,Z3551⟩,⟨Z690,Z1540,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z877 50),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2815⟩,⟨⟨Z334,Z4133,Z334,Z334⟩,Z1095,Z2051,Z3319⟩,⟨Z529,(R u57 (R u29 Z1248 29) 57),(R u37 Z2278 37),Z3665⟩,⟨(R u7 Z725 7),Z1563,(R u57 (R u50 Z2493 50) 57),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4069,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,(R u37 Z1883 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z387,(R Z4161 u127 127),Z387,Z387⟩,(R u7 Z1143 7),Z2135,Z3384⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1367 u59 59) u155 155),(R u126 Z2367 126),Z3752⟩,⟨Z762,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3957⟩⟩,⟨⟨⟨Z186,Z4089,Z186,Z186⟩,Z976,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨Z447,Z1183,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3469⟩,⟨(R Z621 u5 5),(R u92 Z1437 92),Z2394,Z3895⟩,⟨Z782,(R u50 Z1724 50),Z2690,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z825 1),Z1791,(R Z2777 u62 62)⟩,⟨⟨(R u7 Z314 7),Z4117,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1076,Z2022,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z493,Z1215,Z2261,Z3602⟩,⟨Z703,(R u126 (R u90 Z1544 90) 126),Z2469,Z3922⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z892 90),Z1852,Z2824⟩,⟨⟨(R u7 Z340 7),(R Z4139 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1100 u150 150),Z2059,Z3323⟩,⟨Z540,(R u57 (R u29 Z1254 29) 57),(R (R Z2299 u61 61) u173 173),Z3689⟩,⟨(R u71 Z739 71),(R u29 Z1568 29),(R u50 Z2547 50),Z3943⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,Z940,(R u101 Z1890 101),Z2890⟩,⟨(R u1 Z396 1),(R u7 Z1149 7),(R (R Z2142 u58 58) u170 170),Z3390⟩,⟨(R u92 Z582 92),(R u92 (R u90 Z1422 90) 92),(R u126 Z2372 126),Z3756⟩,⟨Z769,(R u92 Z1650 92),Z2627,Z3963⟩⟩,⟨⟨⟨Z258,Z4095,Z258,Z258⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u92 Z3096 92)⟩,⟨Z458,Z1189,(R (R Z2217 u105 105) u123 123),Z3500⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R u29 Z1469 29) u61 61) u157 157),Z2408,Z3899⟩,⟨Z795,(R u50 Z1729 50),(R Z2697 u114 114),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z843 65),Z1817,(R u126 Z2799 126)⟩,⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1081,Z2029,(R u126 Z3304 126)⟩,⟨Z499,Z1223,Z2265,Z3635⟩,⟨(R u7 Z710 7),(R u29 Z1554 29),Z2481,Z3926⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u90 Z904 90),Z1867,Z2839⟩,⟨⟨(R u7 Z344 7),Z4144,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1124,(R u57 Z2076 57),Z3328⟩,⟨Z546,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2336,Z3701⟩,⟨(R u71 Z746 71),(R (R Z1601 u93 93) u127 127),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨Z158,Z4079,Z158,Z158⟩,Z956,(R u37 Z1907 37),Z2905⟩,⟨(R u1 Z405 1),(R u71 Z1165 71),(R (R Z2164 u105 105) u122 122),Z3425⟩,⟨(R u92 Z591 92),(R u92 Z1426 92),(R Z2377 u109 109),Z3820⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u113 113) u123 123),Z3968⟩⟩,⟨⟨⟨Z267,(R Z4101 u127 127),Z267,Z267⟩,(R u92 Z1011 92),(R u101 Z1941 101),(R u126 (R u125 Z3186 125) 126)⟩,⟨(R u90 Z472 90),Z1195,(R Z2221 u123 123),Z3517⟩,⟨Z665,Z1500,Z2435,Z3905⟩,⟨Z800,Z1734,(R u37 Z2712 37),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4013,(R u1 Z37 1),(R u1 Z37 1)⟩,Z865,Z1831,Z2808⟩,⟨⟨(R u71 Z330 71),Z4127,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1089,Z2034,Z3310⟩,⟨Z512,Z1228,Z2272,Z3647⟩,⟨(R u7 Z719 7),Z1558,Z2485,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4065,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z919,(R u37 Z1874 37),Z2862⟩,⟨⟨(R u71 Z365 71),Z4150,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1129,Z2117,Z3372⟩,⟨Z557,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2347,Z3742⟩,⟨Z754,Z1609,Z2594,Z3952⟩⟩,⟨⟨⟨Z162,Z4085,Z162,Z162⟩,Z969,(R u37 Z1912 37),Z2909⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1174 71),(R (R Z2168 u105 105) u122 122),Z3443⟩,⟨(R u29 Z602 29),(R u92 (R u90 Z1433 90) 92),Z2386,Z3825⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2679,Z3972⟩⟩,⟨⟨⟨Z290,Z4106,Z290,Z290⟩,(R u29 Z1025 29),(R u37 (R u7 Z1971 7) 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨Z479,Z1199,Z2252,Z3525⟩,⟨(R Z676 u142 142),Z1514,Z2450,Z3912⟩,⟨Z807,Z1756,Z2753,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z817 1),Z1773,(R u50 Z2766 50)⟩,⟨⟨(R u7 Z303 7),Z4114,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u90 Z485 90),Z1205,Z2257,Z3598⟩,⟨Z696,(R u126 Z1541 126),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u50 Z880 50),Z1847,Z2817⟩,⟨⟨(R u7 Z336 7),Z4135,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1097 u150 150),Z2052,Z3320⟩,⟨Z531,(R u57 Z1250 57),(R u37 Z2281 37),Z3666⟩,⟨(R Z728 u143 143),(R u29 Z1564 29),(R u57 (R u50 Z2497 50) 57),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4070,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R u37 Z1885 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),Z4162,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1145 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3385⟩,⟨Z573,(R u92 Z1375 92),Z2368,Z3753⟩,⟨Z764,(R (R Z1630 u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3959 u127 127)⟩⟩,⟨⟨⟨Z187,Z4090,Z187,Z187⟩,Z982,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨Z451,Z1184,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3472⟩,⟨Z626,(R u92 Z1445 92),Z2398,Z3896⟩,⟨Z788,(R u50 Z1726 50),Z2691,(R Z3979 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z827 1),Z1799,(R u126 Z2793 126)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4118,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1077,Z2025,(R u126 Z3301 126)⟩,⟨Z494,Z1217,Z2262,Z3613⟩,⟨Z704,(R u126 (R u90 Z1545 90) 126),Z2471,Z3923⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z895 90),Z1863,Z2829⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1102 u150 150),(R u57 Z2067 57),Z3324⟩,⟨Z541,(R u92 (R u90 Z1325 90) 92),Z2329,Z3690⟩,⟨(R u71 Z740 71),(R u29 Z1569 29),(R u50 Z2551 50),Z3945⟩⟩,⟨⟨⟨Z155,Z4075,Z155,Z155⟩,Z943,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2893⟩,⟨(R u1 Z398 1),(R Z1151 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3412⟩,⟨(R u92 Z584 92),(R u92 (R u90 Z1423 90) 92),Z2373,Z3757⟩,⟨Z770,(R u92 Z1651 92),(R (R Z2641 u113 113) u123 123),Z3965⟩⟩,⟨⟨⟨Z261,Z4096,Z261,Z261⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u92 Z3097 92)⟩,⟨(R Z461 u26 26),Z1191,(R Z2218 u105 105),Z3501⟩,⟨Z652,(R (R (R u29 Z1470 29) u61 61) u157 157),Z2415,Z3900⟩,⟨Z796,Z1730,(R Z2699 u114 114),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4009,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z849 65),Z1818,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u71 Z322 71),Z4124,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1085,Z2030,(R u126 Z3305 126)⟩,⟨Z500,Z1224,Z2266,Z3639⟩,⟨(R u7 Z713 7),(R u29 Z1555 29),Z2482,Z3929⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u90 Z907 90),Z1868,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R Z360 u136 136),(R Z4146 u127 127),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1126,(R u57 Z2080 57),Z3351⟩,⟨Z547,Z1341,Z2340,Z3703⟩,⟨(R u71 Z748 71),(R (R Z1602 u93 93) u127 127),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨Z159,Z4080,Z159,Z159⟩,Z958,(R u37 Z1908 37),Z2906⟩,⟨(R Z410 u137 137),(R u71 Z1167 71),(R Z2165 u105 105),Z3427⟩,⟨(R u92 Z592 92),(R u92 Z1428 92),Z2382,Z3821⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3969⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4102 u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 Z1014 92),Z1957,(R u126 (R u125 Z3187 125) 126)⟩,⟨Z473,Z1196,(R (R Z2222 u105 105) u123 123),Z3519⟩,⟨Z668,(R u29 Z1502 29),Z2437,Z3906⟩,⟨Z802,Z1749,(R u37 Z2716 37),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z868 50),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2810⟩,⟨⟨(R u71 Z331 71),(R Z4130 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1091,Z2035,(R Z3315 u127 127)⟩,⟨Z515,Z1229,Z2273,Z3651⟩,⟨(R u7 Z720 7),Z1559,Z2486,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4066,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z921,(R u37 Z1875 37),Z2863⟩,⟨⟨(R u71 Z366 71),(R Z4152 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),Z2122,Z3373⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2353 u62 62),Z3743⟩,⟨Z758,Z1614,Z2606,Z3953⟩⟩,⟨⟨⟨Z163,Z4086,Z163,Z163⟩,Z970,(R u37 Z1913 37),Z2910⟩,⟨Z440,(R u71 Z1175 71),Z2170,Z3445⟩,⟨(R u29 Z605 29),(R u92 (R u90 Z1434 90) 92),Z2388,Z3854⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),Z2680,Z3973⟩⟩,⟨⟨⟨Z291,Z4107,Z291,Z291⟩,Z1027,(R u37 (R u7 Z1973 7) 37),(R u126 (R u125 Z3194 125) 126)⟩,⟨(R u90 Z480 90),Z1200,Z2253,Z3545⟩,⟨(R Z678 u142 142),(R (R Z1526 u26 26) u62 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3913⟩,⟨Z809,(R Z1761 u114 114),(R u50 Z2754 50),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z819 1),Z1787,Z2769⟩,⟨⟨(R u7 Z304 7),Z4115,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u90 Z486 90),Z1206,Z2258,Z3599⟩,⟨Z701,(R u126 Z1542 126),Z2464,Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 Z883 50),Z1849,Z2819⟩,⟨⟨(R u7 Z338 7),Z4136,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1098 u150 150),Z2054,Z3321⟩,⟨Z535,(R u57 Z1251 57),(R u37 Z2287 37),Z3668⟩,⟨(R u71 Z733 71),(R u29 Z1565 29),(R u57 Z2499 57),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),(R Z4164 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1146 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3386⟩,⟨(R u92 Z575 92),(R (R Z1393 u89 89) u123 123),(R u126 Z2369 126),Z3754⟩,⟨Z765,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3960⟩⟩,⟨⟨⟨Z188,Z4093,Z188,Z188⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z453,Z1186,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R u29 Z1449 29),Z2401,Z3897⟩,⟨Z791,Z1727,Z2692,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z833 u145 145),Z1813,(R u126 Z2794 126)⟩,⟨⟨(R u71 Z319 71),Z4119,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1078,Z2026,(R u126 Z3302 126)⟩,⟨Z496,Z1219,Z2263,Z3632⟩,⟨Z705,(R u126 Z1546 126),Z2473,Z3924⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z901 90),Z1865,Z2830⟩,⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1114,(R u57 Z2070 57),Z3325⟩,⟨Z544,(R u92 (R u90 Z1326 90) 92),Z2330,Z3691⟩,⟨(R u71 Z742 71),Z1571,(R u50 Z2560 50),Z3946⟩⟩,⟨⟨⟨Z156,Z4076,Z156,Z156⟩,Z947,Z1905,Z2896⟩,⟨(R u1 Z401 1),(R u71 Z1158 71),Z2156,Z3417⟩,⟨(R u92 Z588 92),(R u92 (R u90 Z1424 90) 92),(R u126 Z2374 126),Z3810⟩,⟨Z771,Z1656,(R (R Z2642 u113 113) u123 123),Z3966⟩⟩,⟨⟨⟨Z264,Z4097,Z264,Z264⟩,(R u92 Z1001 92),(R u101 Z1939 101),(R u92 Z3098 92)⟩,⟨(R u90 Z469 90),Z1193,(R (R Z2219 u105 105) u123 123),Z3505⟩,⟨Z662,(R (R (R u29 Z1472 29) u61 61) u157 157),(R (R Z2432 u109 109) u127 127),Z3901⟩,⟨Z797,(R u50 Z1731 50),(R u37 Z2703 37),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z859 u89 89) u113 113),Z1819,Z2806⟩,⟨⟨(R u71 Z327 71),Z4125,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1087,Z2031,(R u126 Z3306 126)⟩,⟨Z503,Z1226,Z2267,Z3644⟩,⟨(R u7 Z714 7),(R u29 Z1556 29),Z2483,Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4047,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z913 u114 114),Z1869,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u71 Z362 71),Z4148,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1127,(R u57 Z2083 57),Z3353⟩,⟨Z548,Z1352,Z2342,Z3704⟩,⟨(R u71 Z749 71),(R (R Z1603 u93 93) u127 127),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3950⟩⟩,⟨⟨⟨Z160,Z4082,Z160,Z160⟩,Z961,(R u37 Z1910 37),Z2907⟩,⟨(R u65 Z415 65),(R u71 Z1169 71),(R (R Z2166 u105 105) u122 122),Z3430⟩,⟨Z594,(R u92 (R u90 Z1431 90) 92),Z2383,Z3823⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),(R (R Z2646 u113 113) u123 123),Z3970⟩⟩,⟨⟨⟨Z287,Z4104,Z287,Z287⟩,Z1019,Z1958,(R u126 (R u125 Z3188 125) 126)⟩,⟨(R u90 Z476 90),Z1197,Z2250,Z3521⟩,⟨(R Z673 u142 142),(R u29 Z1503 29),Z2439,Z3909⟩,⟨Z804,Z1751,(R u37 Z2719 37),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4016 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z871 50),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2811⟩,⟨⟨(R u71 Z332 71),(R Z4131 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1093,Z2048,Z3317⟩,⟨Z519,Z1231,Z2274,Z3661⟩,⟨(R u7 Z722 7),Z1560,Z2487,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4067,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,(R u37 Z1876 37),Z2869⟩,⟨⟨(R u71 Z368 71),Z4158,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),Z2124,Z3380⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2354 u62 62),Z3745⟩,⟨Z759,(R (R Z1627 u28 28) u160 160),Z2613,Z3955⟩⟩,⟨⟨⟨Z164,Z4087,Z164,Z164⟩,Z971,(R Z1931 u166 166),Z2911⟩,⟨Z441,Z1177,Z2188,Z3446⟩,⟨(R u29 Z609 29),(R u92 (R u90 Z1435 90) 92),Z2389,Z3866⟩,⟨Z779,Z1712,Z2681,Z3975⟩⟩,⟨⟨⟨Z293,Z4110,Z293,Z293⟩,(R u29 Z1028 29),(R u37 (R u7 Z1974 7) 37),(R u126 (R Z3210 u122 122) 126)⟩,⟨(R u90 Z482 90),Z1201,Z2254,Z3548⟩,⟨Z683,(R u90 Z1538 90),(R (R Z2457 u44 44) u176 176),Z3914⟩,⟨Z810,(R Z1762 u114 114),Z2757,Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295253 ok2295253)
