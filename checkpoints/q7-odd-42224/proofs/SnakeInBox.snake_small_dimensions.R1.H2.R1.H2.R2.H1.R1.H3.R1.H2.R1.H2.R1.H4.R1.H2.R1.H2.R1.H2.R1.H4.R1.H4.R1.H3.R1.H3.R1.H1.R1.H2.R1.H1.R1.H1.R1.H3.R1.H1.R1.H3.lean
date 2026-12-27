import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551351017536) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 8855446076609906966728) (lf 7986798679)) (node (node (lf 1695903) (lf 139654889193596) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 139103322218653) (lf 3227927)) (node (lf 6715326495144419672198) (lf 35738222026781) (lf 7047274597) (lf 14228185172)) (node (lf 87046200935750735069642768) (lf 8412670172895966150788) (lf 69826572574823) (lf 12886310976))) (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 52232641372183) (lf 68726725247036)) (node (lf 14027071633) (lf 132503030833321) (lf 140202833862871) (lf 3309867)) (node (lf 10404369013426501148690) (lf 34638576148527) (lf 128108608659657) (lf 109961363914776)) (node (lf 123708011454609) (lf 936859236700815496) (lf 131407411994799) (lf 13423247432))) (node (node (node (lf 40134926016521) (lf 16107044943) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577771) (lf 5704851481) (lf 141304359002353)) (node (lf 117108525670547) (lf 101167217803412) (lf 1153045214564942032) (lf 3244363)) (node (lf 990879889489084564) (lf 1144019320927797406) (lf 7449960547) (lf 105563585773596)) (node (lf 1315106069256880132) (lf 1053962173398220994) (lf 141303419363505) (lf 13893025846))) (node (node (node (lf 112711552966797) (lf 138552827412566) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 68725987057749) (lf 3227907)) (node (lf 1237015) (lf 106115288719541) (lf 486445941139210276) (lf 3285391)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 13429788193594314408012) (lf 105564391079976)) (node (lf 8412526037914533249156) (lf 909391) (lf 811059) (lf 15033172026)))) (node (node (node (node (lf 1204357) (lf 14228676692) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 5839167571) (lf 8389615723)) (node (lf 2214731785) (lf 62126769446929) (lf 9298154428528259072156) (lf 3244315)) (node (lf 88520954929301) (lf 1423172670715281436) (lf 62129454243881) (lf 15436144742)) (node (lf 106113677910169) (lf 127008023060679) (lf 69826438324271) (lf 14228488276))) (node (node (node (lf 13221601413) (lf 138551887888456) (lf 13221601413) (lf 13221601413)) (lf 128105521160357) (lf 14430027926) (lf 69827243663455)) (node (lf 1812127763) (lf 106114751733905) (lf 122610245099679) (lf 3178813)) (node (lf 119857371898002) (lf 69823216705567) (lf 128108608430249) (lf 117657945423896)) (node (lf 6644080675) (lf 647245) (lf 9372026984762365821102) (lf 14362771542))) (node (node (node (lf 92919001325701) (lf 17046683727) (lf 92919001325701) (lf 92919001325701)) (lf 130303739076749) (lf 598041) (lf 141304358904001)) (node (lf 117108525703317) (lf 531458844581576726) (lf 1153045214564843680) (lf 3211601)) (node (lf 1302559) (lf 35738289143840) (lf 15906726059) (lf 116558702215196)) (node (lf 99517413499043) (lf 14027432133) (lf 9445818464107210014896) (lf 125356540198966))) (node (node (node (lf 385041) (lf 131956428636256) (lf 385041) (lf 385041)) (lf 12819243183) (lf 68725718556749) (lf 3326211)) (node (lf 30238650327059) (lf 106115288719513) (lf 4353927054535982596134) (lf 3187075)) (node (lf 14966579351) (lf 1613893) (lf 139104127639725) (lf 13892911144)) (node (lf 30239724216359) (lf 1958095) (lf 2072757) (lf 16912449594)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 468396903785332744) (lf 51132995625029) (lf 8523833435)) (node (lf 5436088337) (lf 97318524526761) (lf 69825498701911) (lf 3227941)) (node (lf 720660063086346376) (lf 35738356244527) (lf 7584161893) (lf 85772107743256)) (node (lf 106113677893785) (lf 1646665) (lf 110621361574202983892762670) (lf 15436447846))) (node (node (node (lf 7231862348606289805445) (lf 14362001487) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 712789) (lf 572024230268092478)) (node (lf 10403094675) (lf 8855234388183685070992) (lf 6510338141) (lf 3350935)) (node (lf 51131384602653) (lf 106115691372703) (lf 132506789159081) (lf 131951596797976)) (node (lf 11208532131) (lf 1695949) (lf 508967238281003056) (lf 16107602032))) (node (node (node (lf 110512261177481) (lf 125358553464916) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693907596) (lf 6376087579) (lf 141304224555201)) (node (lf 99516339626117) (lf 105015777091751) (lf 6778806307) (lf 3211615)) (node (lf 6375612447) (lf 106115691389089) (lf 62129722712165) (lf 126454307012636)) (node (lf 99517145063557) (lf 15906480325) (lf 9445818463007429755056) (lf 139650191573046))) (node (node (node (lf 1216014783430770704) (lf 131956697071716) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16040452267) (lf 123709890978005) (lf 3162383)) (node (lf 100615582834835) (lf 101716973658265) (lf 130857454854342) (lf 11275395112)) (node (lf 35736342749213) (lf 11953868503918762827780) (lf 132507057627309) (lf 125355600674856)) (node (lf 10847144907794660253730) (lf 62128917192721) (lf 138553767657652) (lf 12885549120)))) (node (node (node (node (lf 873787397950718084) (lf 13422420040) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 121510330671253) (lf 68727664902236)) (node (lf 14026940557) (lf 132503030849705) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 828750302635262088) (lf 35738356211743) (lf 7584161833) (lf 100065759117336)) (node (lf 123708011454621) (lf 128106595147913) (lf 140203907735783) (lf 12215287862))) (node (node (node (lf 1630343) (lf 15301640271) (lf 1630343) (lf 1630343)) (lf 1342130966160039970) (lf 712729) (lf 140754603065534)) (node (lf 86321931657363) (lf 3959840803) (lf 123710025212065) (lf 3227975)) (node (lf 86322065875085) (lf 140200551833775) (lf 1925227) (lf 11544002588)) (node (lf 1351717) (lf 1794255) (lf 141303419363565) (lf 105565330604086))) (node (node (node (lf 95117487743109) (lf 139652204838996) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 1810525) (lf 1157564759124213952)) (node (lf 7822122132367603810436) (lf 104465954168982) (lf 59930162520101) (lf 3178861)) (node (lf 6375858207) (lf 869299194036617376) (lf 62129722662989) (lf 11544100904)) (node (lf 125906229502117) (lf 1695823) (lf 1007715) (lf 647226))) (node (node (node (lf 1695889) (lf 138553901154406) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 123709890928845) (lf 3293455)) (node (lf 118209782161559) (lf 34638710399019) (lf 1071984270166769830) (lf 1105978)) (node (lf 35736342732817) (lf 117111478853765) (lf 9298226494919463764140) (lf 139649252048936)) (node (lf 100617059377319) (lf 132506252353737) (lf 974903) (lf 123158187999296))))) (node (node (node (node (node (lf 286739) (lf 139650862661696) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 8265082710607389065360) (lf 7986798647)) (node (lf 927837191354318982) (lf 35737416572945) (lf 121510330736797) (lf 3277079)) (node (lf 7896026205551489900678) (lf 68723839311931) (lf 57731273498697) (lf 14362402902)) (node (lf 88521357631641) (lf 1630279) (lf 62129856897071) (lf 1597612))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 14899929286) (lf 16980484317)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 123710025162911) (lf 3326251)) (node (lf 87421711769747) (lf 34638576148511) (lf 128108608659625) (lf 10201194520)) (node (lf 1335331) (lf 1044945627757707400) (lf 140203773485231) (lf 1474639))) (node (node (node (lf 40134926082057) (lf 16107823216) (lf 40134926082057) (lf 40134926082057)) (lf 95119232770189) (lf 696345) (lf 141304359002337)) (node (lf 117110136283283) (lf 1499191) (lf 1013431976714698912) (lf 3260747)) (node (lf 990879889489084556) (lf 1581121) (lf 7449960491) (lf 13087506460)) (node (lf 95119098552483) (lf 5436448837) (lf 141303419347177) (lf 116560447045686))) (node (node (node (lf 918820095555379332) (lf 139652339056726) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 53332555767837) (lf 3252619)) (node (lf 30238247673875) (lf 101717107974313) (lf 1062977070777794724) (lf 3309935)) (node (lf 12819095707) (lf 1153027619828400288) (lf 139104396091627) (lf 13087604776)) (node (lf 8412526040113757855876) (lf 1712335) (lf 549504032302579762) (lf 15301640250)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 6107603027) (lf 8389615707)) (node (lf 3288473609) (lf 11215908654132681310224) (lf 9298167940976408625308) (lf 3326235)) (node (lf 88520954929289) (lf 1423205656064114716) (lf 7047274569) (lf 16107233392)) (node (lf 123705863954585) (lf 7896134315035445444742) (lf 69826438291503) (lf 14362706006))) (node (node (node (lf 11074183301) (lf 139651399532616) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 122060220711062) (lf 572024230805094494)) (node (lf 5570224147) (lf 132504104607913) (lf 9371954918371161129118) (lf 3244349)) (node (lf 1286173) (lf 69823216672815) (lf 132506789388489) (lf 123155503644696)) (node (lf 2886000675) (lf 745551) (lf 1974385) (lf 15033860192))) (node (node (node (lf 110511187370117) (lf 17047347326) (lf 110511187370117) (lf 110511187370117)) (lf 792728653582860428) (lf 1794139) (lf 141304358772929)) (node (lf 99516071190661) (lf 531454995955236886) (lf 1153045214430625952) (lf 3342673)) (node (lf 2214846491) (lf 35738289045536) (lf 16040943787) (lf 117658213859356)) (node (lf 99517413531813) (lf 14832771277) (lf 8892402629997261095088) (lf 126456051843126))) (node (node (node (lf 647185) (lf 138553498501216) (lf 647185) (lf 647185)) (lf 16040468655) (lf 68725718556701) (lf 3350935)) (node (lf 47832446984211) (lf 101717107875993) (lf 4353900032388126785574) (lf 3219847)) (node (lf 14966841503) (lf 55531042054213) (lf 132507057823917) (lf 116559507521576)) (node (lf 56628003282983) (lf 1712209) (lf 1876181) (lf 17046683706)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 468400752277372936) (lf 6241820741) (lf 8523833403)) (node (lf 5436219409) (lf 106114751783085) (lf 69825498701855) (lf 3326245)) (node (lf 828750302635278484) (lf 35738356244511) (lf 62129454227497) (lf 92369177608216)) (node (lf 123705863938201) (lf 44535120453641) (lf 132507192090855) (lf 16107536496))) (node (node (node (lf 1122439) (lf 14362992726) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 5839167513) (lf 572022031244836926)) (node (lf 10403111059) (lf 3959873587) (lf 53332690051105) (lf 3178821)) (node (lf 3394471143134332141580) (lf 140200686117047) (lf 1080992019110461640) (lf 138548666662936)) (node (lf 11476967587) (lf 1679555) (lf 508967238012370992) (lf 16912908412))) (node (node (node (lf 110512261243017) (lf 126458065109076) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693858444) (lf 14967087323) (lf 141303419248833)) (node (lf 117108525670533) (lf 105015642742935) (lf 7181492323) (lf 3277151)) (node (lf 2080595991) (lf 141300197744825) (lf 68727060930667) (lf 131951865233436)) (node (lf 125906229469349) (lf 13758931085) (lf 1007735) (lf 12885426234))) (node (node (node (lf 1187975) (lf 138553766936676) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 139103322218715) (lf 3211535)) (node (lf 118207768879251) (lf 106115288604825) (lf 130857454854310) (lf 1409159)) (node (lf 35736342749209) (lf 11953940561512800755716) (lf 130307497500845) (lf 126455112319016)) (node (lf 10847144912193109418018) (lf 101553310987325458780586000) (lf 1040503) (lf 13893107776)))) (node (node (node (node (lf 2483101701) (lf 13893173320) (lf 2483101701) (lf 2483101701)) (lf 128104447402149) (lf 120960574849172) (lf 68727664902204)) (node (lf 10805715081) (lf 132504104607919) (lf 105785658223678075989245982) (lf 3326247)) (node (lf 1269787) (lf 69823350956087) (lf 62129453998121) (lf 10201022488)) (node (lf 106113677861009) (lf 128107132035269) (lf 132507192058031) (lf 1474618))) (node (node (node (lf 1122313) (lf 15302516836) (lf 1122313) (lf 1122313)) (lf 96218878664867) (lf 794709) (lf 140754602934462)) (node (lf 99516071190675) (lf 3959840787) (lf 123710025113761) (lf 3342663)) (node (lf 121506572230805) (lf 140200551833759) (lf 7449976939) (lf 12080873500)) (node (lf 55528088969251) (lf 1925327) (lf 132507192107217) (lf 13087719478))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 68725987057755) (lf 1157563658807279808)) (node (lf 7822230220957885309074) (lf 101167352037526) (lf 486445941139456068) (lf 3309933)) (node (lf 10805829787) (lf 1153027620231119024) (lf 68727060930637) (lf 12080971816)) (node (lf 125905692565637) (lf 663631) (lf 1007699) (lf 1695802))) (node (node (node (lf 1302663) (lf 139653412798566) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 123709890928797) (lf 3326223)) (node (lf 100615985488019) (lf 4501284810151336230954) (lf 130857387475110) (lf 12886007872)) (node (lf 53330676293661) (lf 125907571875973) (lf 1957999) (lf 1474732)) (node (lf 127005338443943) (lf 123709085524113) (lf 8523800679) (lf 125357211287616))))) (node (node (node (node (node (lf 141839281831940) (lf 13423370312) (lf 141839281831940) (lf 141839281831940)) (lf 6715398561535624495238) (lf 8855378520966094717072) (lf 7986667575)) (node (lf 1187857) (lf 62126769446953) (lf 9298167940976811344076) (lf 3326231)) (node (lf 7896026205551422750854) (lf 68723570860061) (lf 57731273498665) (lf 15033491552)) (node (lf 106113677910173) (lf 56630687899719) (lf 69826572574767) (lf 13423181896))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (lf 128104984289445) (lf 122060220711062) (lf 140754468831452)) (node (lf 1204243) (lf 132504104607917) (lf 140202833862815) (lf 3178801)) (node (lf 120407060603027) (lf 69823216705591) (lf 132506789404873) (lf 13892780056)) (node (lf 2617548835) (lf 1044949476249747592) (lf 140203773452463) (lf 1695924))) (node (node (node (lf 9740205143287027277828) (lf 16912449615) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 97318390243469) (lf 794697) (lf 141304359002305)) (node (lf 86321931657349) (lf 279253416822489110) (lf 1153045214564941984) (lf 3293515)) (node (lf 990878240020267148) (lf 35738356260913) (lf 4501501009324950700074) (lf 109961632350236)) (node (lf 99517145063587) (lf 6241755205) (lf 132507057856689) (lf 117659958689846))) (node (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 68725987057741) (lf 3285391)) (node (lf 30238650343447) (lf 101717107974297) (lf 1892455) (lf 3342703)) (node (lf 14966579355) (lf 1614019) (lf 132507057873069) (lf 109962437656616)) (node (lf 1368103) (lf 1695943) (lf 2072805) (lf 15435874362)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 5704933395) (lf 8389615675)) (node (lf 5435957257) (lf 11216124826914795094032) (lf 1826911) (lf 3178785)) (node (lf 88520954912905) (lf 1564735) (lf 7047274537) (lf 16912539772)) (node (lf 123708011454623) (lf 8486430125394151096454) (lf 110620845065368920025317422) (lf 15033794656))) (node (node (node (lf 13221666949) (lf 14227767375) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 6510272597) (lf 572024230805094462)) (node (lf 3025491222364862709779) (lf 132503030800529) (lf 9371950412022486253726) (lf 3277117)) (node (lf 51129505521691) (lf 69823216672799) (lf 132506789388457) (lf 125354526933016)) (node (lf 6644097059) (lf 876623) (lf 62129856946225) (lf 15302295652))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907620) (lf 6376104027) (lf 141304224686305)) (node (lf 117108257235077) (lf 531458844581478422) (lf 6913040483) (lf 3277149)) (node (lf 2214846487) (lf 35738154827808) (lf 130857723322538) (lf 123155772080156)) (node (lf 95119098552453) (lf 14027432077) (lf 9445818464107209818288) (lf 131953610063926))) (node (node (node (lf 647199) (lf 139653010145376) (lf 647199) (lf 647199)) (lf 11745452199) (lf 68725718491165) (lf 3227913)) (node (lf 47832447049751) (lf 106115288703145) (lf 4353927054535982366758) (lf 10201653272)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 139104396091597) (lf 117659019165736)) (node (lf 56628540153895) (lf 62128917192781) (lf 1876149) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 468400752277356552) (lf 51132995510293) (lf 2072701)) (node (lf 9731940489) (lf 132503030849709) (lf 69825364451415) (lf 3211559)) (node (lf 828746454143238280) (lf 69823350956091) (lf 7047258185) (lf 11543969816)) (node (lf 106113677893777) (lf 4899528713) (lf 140203907735787) (lf 16912842876))) (node (node (node (lf 1237127) (lf 15033172047) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 794711) (lf 140203773386943)) (node (lf 84672462880915) (lf 3691405347) (lf 436900847076114464) (lf 3227973)) (node (lf 3394471143134332092428) (lf 140200686117039) (lf 1049465172316979368) (lf 139648178307096)) (node (lf 11476983971) (lf 1794253) (lf 508966138500743216) (lf 17047126142))) (node (node (node (lf 7379382255801213173892) (lf 131955623329876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 14832853147) (lf 1157564759124345056)) (node (lf 117110136348821) (lf 855785096552431766) (lf 6913024035) (lf 3318163)) (node (lf 4228112407) (lf 141300197744817) (lf 68726792478821) (lf 138548935098396)) (node (lf 125905424130181) (lf 15906611405) (lf 974947) (lf 1597498))) (node (node (node (lf 1302673) (lf 139653278580836) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 123709890977949) (lf 3244303)) (node (lf 100615985504407) (lf 833265998702641304) (lf 1071984270166769830) (lf 1474695)) (node (lf 53330676293663) (lf 117111747322053) (lf 139104127393965) (lf 131952670539816)) (node (lf 100616656707747) (lf 132506252353741) (lf 974951) (lf 116561118134336)))) (node (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (lf 101716705222823) (lf 1761367) (lf 68727664771132)) (node (lf 14026940553) (lf 106114751766697) (lf 123710025195735) (lf 3195179)) (node (lf 32437673615379) (lf 69823350956079) (lf 7047028777) (lf 105563317338136)) (node (lf 123705863905425) (lf 114912455598217) (lf 140203907735727) (lf 12886376512))) (node (node (node (lf 22541666164741) (lf 15435874383) (lf 22541666164741) (lf 22541666164741)) (lf 129204227498147) (lf 6510256153) (lf 1153061708313116862)) (node (lf 117108257235091) (lf 101716973625493) (lf 141302345474257) (lf 3162443)) (node (lf 88521223348365) (lf 864796144030826654) (lf 7315742819) (lf 100066027552796)) (node (lf 55528088969221) (lf 1925315) (lf 132507192107185) (lf 109963377180726))) (node (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 68725718605909) (lf 3187075)) (node (lf 7822230218758660702340) (lf 855785096552431766) (lf 486445941139456036) (lf 3211631)) (node (lf 10805829783) (lf 1153027620231119008) (lf 68726792429645) (lf 100066832859176)) (node (lf 8412526040113757855906) (lf 647239) (lf 1007667) (lf 14227767354))) (node (node (node (lf 1433735) (lf 138554572243056) (lf 1433735) (lf 1433735)) (lf 35737416622121) (lf 139103322218701) (lf 3227925)) (node (lf 118209782145171) (lf 4501284810151336230938) (lf 1908841) (lf 13422878792)) (node (lf 35736342700049) (lf 7822338331541218279556) (lf 62129856929895) (lf 12215222326)) (node (lf 127005875314855) (lf 132505178546321) (lf 8523800663) (lf 126456722931776))))) (node (node (node (node (node (lf 1106053) (lf 1695939) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 8855446076609906966672) (lf 8523849851)) (node (lf 3288473613) (lf 62125695639569) (lf 9298167940976811344028) (lf 3195163)) (node (lf 1253401) (lf 68723839311901) (lf 7584161895) (lf 15301927012)) (node (lf 123705863954589) (lf 1468220762757857351) (lf 69826438324327) (lf 1695916))) (node (node (node (lf 11074117765) (lf 131954818023496) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 14899929238) (lf 2089087)) (node (lf 1812111379) (lf 132503030833297) (lf 140202699612375) (lf 3260721)) (node (lf 119857371906203) (lf 69823216705583) (lf 132506789404841) (lf 116558433779736)) (node (lf 2885984291) (lf 1044949476249731208) (lf 9372026984762366017742) (lf 14228553812))) (node (node (node (lf 92918464454789) (lf 16913129596) (lf 92918464454789) (lf 92918464454789)) (lf 130304007577765) (lf 794649) (lf 141304358904033)) (node (lf 99516339658901) (lf 531458844581576742) (lf 9445746397716005126304) (lf 3342667)) (node (lf 990879889489035404) (lf 35738289143856) (lf 16040960235) (lf 13892812828)) (node (lf 125905424130211) (lf 7315628109) (lf 9445818464107210014928) (lf 123157516910646))) (node (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 68725987057693) (lf 3293443)) (node (lf 47832447000599) (lf 106115288719529) (lf 4353927054535982596166) (lf 3252619)) (node (lf 12819095703) (lf 1630403) (lf 130307900350637) (lf 11274936360)) (node (lf 30239321546787) (lf 1827023) (lf 2072789) (lf 16107044922)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 468400752277372964) (lf 1744981) (lf 8523833451)) (node (lf 3288604689) (lf 11216124835161333678096) (lf 69825498701915) (lf 3277089)) (node (lf 6789122479188201341064) (lf 35738356244535) (lf 57731273269289) (lf 17046757502)) (node (lf 88521223381137) (lf 8486466157489704943750) (lf 110621361578709332567638062) (lf 15302230116))) (node (node (node (lf 13221798021) (lf 14228774996) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 5839167561) (lf 572024230804963390)) (node (lf 10134659219) (lf 132504104607889) (lf 1843297) (lf 3326269)) (node (lf 33537319477269) (lf 106115691372719) (lf 128108474212521) (lf 126454038577176)) (node (lf 3615787041520735256611) (lf 1486246157188972620) (lf 508967238281003088) (lf 15436513382))) (node (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 8707655931444491223180) (lf 6241869851) (lf 141304224686273)) (node (lf 117110136316053) (lf 4353710854812276670486) (lf 7181475939) (lf 3162463)) (node (lf 4228128799) (lf 106115691389105) (lf 1941613) (lf 125354795368476)) (node (lf 125905692598437) (lf 14832738501) (lf 9445818464106941382832) (lf 138550679928886))) (node (node (node (lf 647215) (lf 126459138850916) (lf 647215) (lf 647215)) (lf 12819226795) (lf 105180088500219139439820828) (lf 3326217)) (node (lf 10256777031044749778962) (lf 106115288703129) (lf 131407143297191) (lf 10470088732)) (node (lf 1318945) (lf 55531042021381) (lf 139104396091565) (lf 123156577386536)) (node (lf 10846928735012546469922) (lf 62127843385361) (lf 1745077) (lf 109964048269376)))) (node (node (node (node (lf 1597603) (lf 17047249022) (lf 1597603) (lf 1597603)) (lf 97318121824421) (lf 414377900465750036) (lf 68727731888189)) (node (lf 10805715085) (lf 106114751783081) (lf 69825364418591) (lf 3227943)) (node (lf 828750302635278472) (lf 35738356211759) (lf 7047258153) (lf 12080840728)) (node (lf 123705863938193) (lf 110514274869385) (lf 132507192090799) (lf 17047060606))) (node (node (node (lf 1368199) (lf 15034081376) (lf 1368199) (lf 1368199)) (lf 1342104577880973346) (lf 712777) (lf 140754603065566)) (node (lf 10182981046451145187332) (lf 3691405331) (lf 123710025212113) (lf 3211591)) (node (lf 88521223397525) (lf 140200686117023) (lf 1080992018976014504) (lf 92369446043676)) (node (lf 93469629776035) (lf 1925325) (lf 132507192107241) (lf 12214288438))) (node (node (node (lf 7379454313395251101828) (lf 138552693194836) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 14967070875) (lf 1157564759124345024)) (node (lf 117110136283269) (lf 104465954168998) (lf 1876069) (lf 3342687)) (node (lf 6375596055) (lf 141300197744801) (lf 68727060930661) (lf 139648446742556)) (node (lf 99517413499013) (lf 14832738445) (lf 974899) (lf 13422362682))) (node (node (node (lf 1433745) (lf 131956831289446) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 121510733455517) (lf 3260687)) (node (lf 118208171548823) (lf 34638710399027) (lf 127558852591782) (lf 12214919222)) (node (lf 35736342732825) (lf 125908377215173) (lf 9298240007368016167116) (lf 138549740404776)) (node (lf 127004935774371) (lf 132505178579089) (lf 974935) (lf 117660629778496)))) (node (node (node (node (lf 10000343173) (lf 117661166649416) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 47834326425623) (lf 563017030879117372)) (node (lf 11879587985) (lf 97318390276241) (lf 140202833862875) (lf 3260715)) (node (lf 10404368998033204142098) (lf 69823350956063) (lf 132506789404901) (lf 13087473688)) (node (lf 123708011454617) (lf 1044949476249747652) (lf 140203773485287) (lf 1597620))) (node (node (node (lf 22541666230281) (lf 15436734566) (lf 22541666230281) (lf 22541666230281)) (lf 128654538793122) (lf 696393) (lf 140203706269886)) (node (lf 99516339626131) (lf 12148056213) (lf 123709890896033) (lf 3195211)) (node (lf 720662262378037388) (lf 1144019871287591070) (lf 7315742763) (lf 10469457948)) (node (lf 1315073083908046852) (lf 1925339) (lf 132507192074417) (lf 12214460470))) (node (node (node (lf 95118293049477) (lf 131955757547606) (lf 95118293049477) (lf 95118293049477)) (lf 7449468971) (lf 68725718605853) (lf 3195139)) (node (lf 7822230220957885309060) (lf 104465886920854) (lf 468429893160960036) (lf 3260783)) (node (lf 12819112095) (lf 1153027620231053472) (lf 13429734148749317144652) (lf 11274764328)) (node (lf 8412490009117514285188) (lf 778319) (lf 811091) (lf 14362001466))) (node (node (node (lf 1433759) (lf 139654083887216) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 123709890863261) (lf 3211543)) (node (lf 118209782210711) (lf 4501284809600976371738) (lf 62129454243941) (lf 1695879)) (node (lf 53330676293649) (lf 8412634141899923931268) (lf 69826572574827) (lf 1409082)) (node (lf 100617059360931) (lf 132506252353681) (lf 8523800631) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81601b8204910b274444244ab87ce12aa1bfc36506fd169e1f485a68b530fa42d444ad87ce12b21c7c367071d0e2e1b3838a871b0d9c1c6410d8066043250ac3e707c62852511c3330c920d82510c581143f13342744a1d8c96286e25084c4943311ac4d346778cee01c2206c40d0bc5197e32f8004942f011c1154a15898620da509c5810c59284628b851910e1283e2d785b50afe0a1c4624a0d847a0932505c4610c3119ae0f883af0cd61a6a504c60d140d23c604f88f0940f118430e4a058bc21372501c2a7052a020a500c54b047d22be02788ae8d1308f40db4661823e001433086888d7f0ebc2c686bf0dd61b724ffc3f909851a9e35386e10d1d27f6246842293f710c4221872893f303fc16c49f78b3a17324fac0f908491be63ed86f893e7255408949f180a604624f7c6070c3127b62ab861893d70f2c1ea85cc93d315ac27149e78812103407749e5892e125446249e38c9216642e4468d8d1a01c2410c43f087620820d7c1e7035d1a3633886e90d1927862bd85c893bf01dc03a834093bb25ec3ef49db8b3e18e233bc6e10ced276621084ea93af153c12944f98af613e24b6c5f312d9275621d89d388861caa4e8c43b0862216a457c3fd115d26f62b885cc936726cc4de438186ca0e024e7c5250b32173a4e6c12b0911272e2ca85650b9927261c48422938f073c27149c581f2109a4e1c1e50459243616c82d701ea24324e0c0f1021d26fe0fc82d6937b173c2e883d50a8e0f024ddc191033e121a4dcc30d0af618b24dbc453084525862f9896091d30d741b1816711d126d6198832f0105209618688aa8a3b209428e850b0ee526ce1b28367073d2096412876493630aa447449af86720cec04149ad81f2045a4d5c04d014526a61f483e30b9d122e01d8210890f122c1da8486934f181c30e46f98df2020a4d2c0e11347123421349a183f6166c279499f80a208c24cec6070c5d266e1b886b58dce1ad24ccc7f5132f17bc3ce466d8dce19b24cac60d0fa523ce17388f2821b026c00f810d00a9264e306899188ce18724c7c2ed05811b1e36383ae931b1ed422182df8bde2162110c2d904420b7a4c5c5e90f6923be16d82d904e623ba4c4c4610fd61834181861c930f21644c2c5ef0f69260e2f48880930318343f5497f871213c24bec0e501c622824b5c36b12d525ee0738605059125e61c284ea91230a8c149808285170a2c44880708ce719cc0384977899a139a0b2c165025125d60f682b3061e17e4163497385660c3c163497183fa0b5a4b7c30d05b103f607e82da8d7b0c0435e496d8bf21f42360c6c1075d1af60bb83488ac30ebc2b086bc92d7133426d496981f210a24b3c03b04292556059895492cb03e416c49638322051a4b0c5f510f5257e07c82eb05b12576085822a8d9b07d416b46c38d9a19961d786650d85256e0f284ea92b30184129432183d20c84163495784da06d411f495582c204a24a9c5d909b9254607c82da929f0e2429084f69157180c45541e38bfa181c48b41dd83ba002c0f1494d83360aa417983609297155c30d494981ee109a4a3c0f5010525160b78348928715ec279494186360d1a14cc2990105012e0258379074524fe157829b010524f604f826b0105197632e86bd075d24ee07c89029273133426e4937871e14a41c548898c0e186a319c5ff0636160428488888a8314ec2a084da8c6318cc2e98630926b184c17d49338bae177431749318322064c3fc4919853a2462497c5ff064a0b22496c3030ebd24ae1c4842a92531ccc493c3030e3524962f4871692471afc1d7492183961c5248fc5e910012476181873e92370c944014919838608aa335c66b0d8d245e248862e922b17bc3b549138bde1c9a488c335066e020a487c231036208ca486c1f90105242e15081cf046508be0e3822e9213072c1508232920f0cec16c490583fa08ba481c38908512406306861c91ff07d416d48fd866618e247dc4cd0a02137a47cc01911ef0d941b383a291eb0d8c1ac83330ca923ce0fc88ec91e309a4477c15f010523b619782d491d70a5c0fc823091d30a5c04148e7874a0e8c1e4838091cb0c1c31048e3871213da470c67f0d0f1bac34348df853a072c176822a91bb02f408a469d8dd61a7246dc2f105e61e72404c809003123661fc83a491af1c04417808291ab0fe426547d58faa1be400c48d38c861fe234fc6e10d3d23463d6852b0f61233e17782f10ec123362f485ef10ad074e29782f103a608ba465c2ab0b9d2326192862e918f160c2be88c580e20ebc33986eb0d7d230e29184f2918316042d848bf891a18aa45ec1ed09d122ee21c881e917311ac30e48b7818e0502412c50d104922d60cd83629167180c27485e1059522c622c86188cf701c4335867a915f016c0514209836a0822456c2a506bd22ae0f682c69153180c44448a784a609440d9823e8db317a43d045618cba1b642b048a582f60d22451c2ed06b5077e004801303bd228600280710cbe1bac3394663800a19863318660913f01d403b833c913b00141d786610dce1b0244dc60d0c3522661798362912f183444ac3030c3503b607682c8912701c414688918ce21ba4352488f8c1a1f5a446c59d0c71222e29381fd04610ef61de8018911307b427485e1058d221e21a84470e5122164268435109d220e288850110ed) (ReplayFast.packedGroup 6 0x1ca208ec60d1532186422e86c70d4617cc52982390cf21b4434d8461023a10c450786730932024c046899d0c56084c192858103e52ad65358aae823b0aec194811d05fd0be630685530c321184395864b0e6a17cc17c8aae953b1c5c38e83030e461834188861b0c3a11841e3845d0e562ad439886470e6a17cc18a8a9d06920d1c29d8a590506231255ac71d06061834559c61b1563155c557c5ed0e591b0e3618aad88861e9a554c3030f391b0e53286c3088621545548653088e213a555c9b506b12aa6416860d0fea0c0c1888a5f153e186c30e867b078e2aa4363845b089a213c32388590be60c544ce4aa98fea0c0c306861b0aaa2a52553c3250c591b6e19282fe8abf157c1d786da954b17b43c74aa38bda21d2550c5ed0ff52a7e141817d06992a762f983150c591b0e532865d08861b0a54dc05b05c226d454d49c988922072380c57f0c591b0e3c487f50c1a111c427864b10b217cc2248439103a2134361862f146a12344e488528d871c04417830d064a1f0c170835913f22242237c6c308dd0be6267857f0a8a0be43164a9b858209141ac4a9988d2156c30c4a9782aa054c17f4a6b89a229aa32ec65d060618344a58a958bda214232ec303050a183432e834d02fa0c4430d861d0ab6154c22e86b311892a4e41c88c495230c341a44a8f8eee29262f4875a8d4b0b841b18a4906b90a3e352828e902b0b1c40a82c8951b0acc164403d807a06f410a4a8b90e62a262f687b2950f08540d28212950b07cc1094a8383720852532ca6515031ccc221885694ff0c8c1644a7d86660b5a53dc33305b129e62f6887294ef211c00b800d002a1c1a532ca6514e529d6223881d11aa213a3a1c82f0e8529ce46687a69437275450d89fa8adb15b400cc56f0aea210c00b800d002a0062538c6250ade1dea537c4330f5129b62fc8798865b0cb4195867294d706ec26e4a69817e03443ea4a678bd21e6a532c4431249229618088a492b307244ac80168037083c00d8212926f1914328886c91a7234c40146b387b60f842d9465d862605cc49b43738d8e197433486b305721e7c1b94a6390ca07643c64a6184f6083a52fc17314bb0c4c1a4431184fa0c441a34a5b8da2126252bc45114ad290e3098157148529660a781510c5d295e054866094ab0f841ef862a94a7184c19385850c5929363b48a4c94a3075c1604a4f862a18ba526c00d002e005436f4a4b862a28d2524c331127d291e2c085fb0c55037605880dc8aa3154426784dc948b15fc2a885b094870ca43174743801a1d0a520c3150d7928fe1b1835d06622242512c7f3144922ee00688ba947b0c7418f86669477184c18a8916944f1e945134a398f82005c00680150df9081e1398206946f184c48b4a358c26284a519c36b09bd28c61f584c6922f17f448b4a138bf6284a517c60303da141426684ea924700344914a2d87d616d2515c56f0c49124e2478493118928a601e82108adb1e1c3c9856d12c300344b04a27802e005400686f2944b005c00a800d0df5274634586d69367038449749a9800a1a8411c4961802a005c36a48e18152047c47080ee926f0a141a54923802e00543ea48bb802e00543744743802e1d0a40ac1e91029205e3698498902b079c4be48138bfe0b1a408c8650a2e1dba082c16101660412407c2810aa62312406c607133a0d241a3861d02a2113424c808f0cf61b5a405c29d05e60d62403c807106d202637f84390ddd201e21a8832900b201445d8720900b10dc22487288fdb013c1fe80a28f7717cc4b082010dc11e7e26885e28f071dc42ab87748ec7188430d845f08da18243604743802a1bc2385c251049615942b58017001a078200cc70b00311c7e38287ec8e0f1c343dd46ff8dda1c7a37ec6f70f3d1bee37d87828de71bd43b146f18e022022377c7030e851bae38486ea8dd31bbc37446e78e0e1b9a370c70f0dc11b7e37886de8dab1bcc36a46cf8dfa1b3a358c3e5126d0d9e01c8366841300dc104438f87ca0e3a1c5c3e507150e361f2838c87831bfc358438787ba0e1a00bc0170781003600683c0802b00541e04019902600623f6c80d00311eee40a80188e3f1c7c00c479f8f7600623c1c7ed00311d8e3cf80188e87202c00c46eb90220062374c74300311b9e40780188dc3205c00c46df8ec6006236ac78300311b3e40280188d63201c00c436786ce00621d9c3b300310d961b280188cd31ac433446af8d621aba351c6b10d451a6e358869a8d271ac4349468b8d621a2a342c6b10d0919be358866e875f1b541d740718daa01c2002c6d500091b1637086de8d2f1b9c34b46918dce1a42340c6e70d0119f6373867c8d731b9c35c46798dd6248a32fc6eb0cbd19c637486708ceb1ba436743af8d8a0eba038c67900e119c633880708ccf19d403840058cce0012334c669000923a601a88e8921b0bac48648f7935226ca35fc3e10d7d239e47b88e6938f148c4e349398a0224e249bc367126d24be159892e921714b448548eb85ce23aa0e9c05303a5163e1f0858e8b1b0f842c6459187c2164224dc3df093512661ef849887e70f6c1f949a18a4e268249ec3e912790df61b2837c80af00cc02b405580660152202c3e30809100e1f18402880f0f8c203440187c61002082c0350209040601a8100820700d4081420984da0822103c037040d)) (q (ReplayFast.packedGroup 6 0x1f342f487cf0bda1f245c48199058217a43e78b830bda1f243e68b8d028e1df4122805b04860d625c6c7d10c0e155c4584b898fa2181c2ab840f018e282c4f787c708b2066408e42498476092a121c6f70f82051c0a082c100c2017c0b182430392092404186fd04ee04942a68a3897072e0c5c481990ca62e143e1879906c60bbc5c5c4430e312e263e38b8508761f0a5c3c36306ba0abc4884b858bde1e625c1c2a50ef92e062f4879896ff11644f74b7d8bde1f0a5bdc55d08ca18825bcc607166a222430e855d08b623125bbcb6d05ae06dc137833e96eb0ba416c468d8d1a06025b9c1c903ae1c1a5b8c9331155259e13d8966928707944a14b6f8ae2159453b4b1f8a2216ca57bc2f3009a043a359c28915ed0fb635983ec95f7149c58f4af387c22bca4f2c3df13c9124e1ef849281a70f7c0694abb90922312477cb6711dd075629181d493270c144c9496b86762bea1f8c60b07e1238e14f88e28a07140c4b5488d8c9222323ddc7bb12d925fe292897e926f035455d40198ad20062469c93711a52b3e3278a2a92c31e1c4b049238fb6248a358c0390d610e3e01c838e871b00e41c64a33899a140c5194a178a9e18821e4c3c90809238e0e68a16892314a447140d38922123c56740c181a6030437945c1861a28da1c5c039071513d60fe84f50b8208b24bcc503099a25e25b6c2db02ce0b5a5b5c6070c552da61b1835b066a2c625b3c035006e0b6a5b2c1f906720b5a5b1c29f008e2d860e682328c3f183430f4b5f8b02155c27f85b096bb06ac0f74b5b8bf60c742c5862c96b3181c5094b578aae2222446c33511192d562ab84cd09fe13725a9c55713dd2d462fd8a20969f155c5054b4d87d20f9c31b4b4b80a608ca5a4c05104652d1e2c984fa968b080416d4b438226007c08b4b4180460e0259fc009002607820eac1d5038e0d9c27b48bb8e8e22ea59ec285068d2cee3f583050ead2ce61378273036d28362b28a0c966f1924199835a966b18242aa861a966707f416d4b3189d22cbe0f2822a965b03c416d4b2b836a08aa507c4cf141d2ca617982a9052e26d404182dd81ea0b72593c0f111b92c562ab8620939f19244e7859907fa2c5257fc45f15fd2c962d283350c712416175890496470bac07a8116964304640ae8114963f0bac0fe8231023204540ae8298963b094c1258565047d2c660ca8b1892ff164c4bf4b1b85560bb41164b19830a020a58bc5ef0fb92c5632489110c712c4e176879a87af050409f83d700c92c462f68ad2961f022c586c08d0b692c2e199835d06b62bec49e4afd95fa186a584c5990c6e05ac31c490781ea241a583c2a10b91203e144855b101d22860f481e711412c1616584eb01c20e0c2144b038aae136a580c45b15ff182c30e417f850605fc1a64afd8bb2136a57dc15d05b12b960ca8185136a2b9257ccae909b52bd618e831f1189154e2a98af495ef0a0440788c515eb182430d4af38b0a15fc4624af18a9208fa577c42705b609cc0b5833e95db13fc2fd858112ed288627f8a2095d7155c3f14ae98bb21862573c36909b52b96448835a820310a42118169015e0402571ca130bb2139a570c38509d92b7e070842481bf0e1427340db81b6002406f4add832a2b6e154836295b31edc30687ce95af0c6456ac17506912b4e181879a8d6f197c35b838685330ab414c4ad18c261fa2567c3870d721b021d3c3f9074d2b362ee862c928f0ba44da82d705b2080c4a34acb85ca0b6a4dec2b5056e197a1fbc2a707ee26f2564c1ed04252b1e18d85ff0c5d2b162fe84910c55231e15283628d1709d4102453f85f60bf429f811f0d161b1a1f8c45d0c390fbe3a880d107dd0fb62da85b107e20fb44634ac385660c944554ac18fc62afe2f6879a823b04743d38a7588861c5a08ec11d0a2e2a5408e851708862aba408c5ed10212996186863c943b15ec3154a1b906a23121f7c751017e1baa17cca9f07dd047608e82f88cbb165c2e6411d823a197438b46ed86ba0d8c15189108cbb2ab408eca650c1a047432e86ed0e4e1c9450e843f13aa27ec50d84cb098a1c8439a848d09460fec0418a750e320b844da82d704ce0d8253ac5f311912876393860d0e3a0c0c30e84610e56286c2628735091a17cc527414b8626052c1a4465d823a2994221865d143a29d255ec69d0dba163250ec60d0892111c21c881d109e213426584c5143a0fec24684a310b2235c2f9862b133a15ec2c0832510a61f0c1c4820309f51976221811d14ca1fd432e8a7590aa112453a4abb81a202fc378479f85721e7a55cc2bb08192ade131825d041d2ad630683051171052e0a582fc9567097435f4ab1899e136a190c2b3064129fe15980e514fd2aae2f6874e953b165431b4a0f8d82134433146c38bda2a4a334c461134d08de2678a450afe09fc11b854487df09f44628173063e0d2213ec27d063a0d1a08ec11d05f30be43ee4329840213ca17cc4430e35047653286c30e4e1c5c54e811d0e62194c4ea411d8c1a2acc55882f90c1a1864230872b0c961cd455a811c82930acc36d411d8e46183454c861908ba1b1c2f98a530cf2118439587150e4a1bb408e866907de05241948a43112218bc497843f091a1c6439084c305c20fec55543ef8e46283c3398093011a0fbc2d8801b042a1c842c081e5037a1cbc3968431129e) (q (ReplayFast.packedGroup 6 0xba4503820311d920ce0fe8832940f066c0c480829407149c58344a7894e18da4e7c0150dfd2726089811901ee01340414281862e0a041a348af85d62722153c2a7031e22ba4e4cb670c7e1152117c1f5045d26d65b3863f05ae0b6410180f5010526be02789ae9363013c04149af831e04624acc2eb1665251e29d8ab29283110c4e4493f9296217a358c4fb0d6213ca322c645109524462f388009087149c421490d801a005400b86ee91fb2e0c3e648f1802a005c1b248ef8bd62132474c379083522de00b86ce912317ac43a484b961623f2423c035006e0b52421c59909e5006600c89b0907f00645c7470b80321c2a41dc01916d120de00c8b8690670064594482f8032273a40dc01915c9201e00c8afa8fe7006458c46ed80321bb23edc019128d0a6600c82988f8300644ac47a580322a6a352c0190d491e1e00c8a3e801b00640064015803200523b4c0191121005e00c80168e8f00644da4725803223c231fc019135d170e00c89108af300644744455803224321f4c01914050f9e00c88ee87c7006449f40838032020a1ecc16b02ce109a1ddc13f028e115409443b98aae137217cc51309b902061bb841a80f30c3c1a3401980321e92031c08d0b6500660318bb907b2183400c8ab50e8e01e430c85570b861e9203cc079109602043f983e307ce116423088370c962e9203cc2f90f4a006441d85570b56189c30a80790caa12bc1dc8b7f14290ee604087f3003216ac313861500f219540cf872508862eaa03cc7a51772006403c88370b86181c5a740798f4a02043f983b900f20bb40cc83bb06c50ee65dc874708d60ee44d343bb853a1e1a1dcc3050fb502063ed8303010101e603c876881031e9404085c28763015411540818fb618344a5801880f302043f9807907720eec1d88baf00320fa4040c7a500f2006404083b907760ec43ed860d0c7e0c1445d82f91076155c30c84590bde20bc5058579106d0516068805f028918fe3ed80790c1a1e9400c861b0aae170e2f6883a87d31fcc14283e707d20d1c18687db062a18fc4254579833222dc08e453d8ab611b4310408187760ee41d8808112450f661dd83b90762248a040c807003201e41dc8081024e04a44aa87a507b21fcc1428303068e0c3418787c105ca0b621ecc19101720f06177811285f317b43d241e383220d62013c1b5040900660f18847004e0be41f483e30032210c2e386530fe6172c323884b04f60ee41dd83b1176214f41a342f98f0e210c013801907c60fa42e585c703c6211c152865905f20a943f9827b140d0be61f383e9174d078e2f487a481bf0c3c4524027804e01e63d280638bd2211a013c7a503c6210c1dc83bb076220cc41b80df004e1f045d783d9146e212c303831b128218bc3168889134e0d2429d825d078e113452c808f1189009e41981e307720eec1d88baf108620dc06f801900f20ec401387690a620b8c40d85c30f0e072c16082f9087e20bc06780d70186015403183c1045606d412742f9839601e406380bf01a201541e08b2b0499037e2f985790c8e212a013cba907720eec1d8861b0c3a17bc417846b08ba22ec3c38843106e2ea430e8459146e212c1e3820b07b201e41f3883f01be0be43928193018e0b944ff81470582009c0e4805713820f0241fc27d07b20ee41dd83b1101a14f618a892281bf13f429e853b0aaa20ec295851f1036037c41f4a378032210c1f183e707d2191c2e6863d04f62e52419c1e3175220ca503c3b907760ec45d78346931f07b416248339762281c5d545c385421e1a012c1cd004a094a1f2c1cb131d078e3f9801910860f8c1f483e503c620da1f2c5c30fe6210c1dc83bb07620f94491441f8bc6107c27543e58f820f94425864916990f961f283e7064a24bc51b8ba08b871fcc2e188078e4a0f941f384391065170e00c884307c60fa42e181e38ca6078a2e1c3e507ce201a0f1cbb50b9900664218bb30f0e078c421854f077200622bcc5f31759078e1dc83bb0ada210c5ce85c3108e0eec1d88579175a2e74421854f0b862e7c3e083e507ce181c30c8459176e20dc3ed8325125e078c5d0c0e117412ede1f183e709812e7e1dc83bb07622ea45db8b9f0c3220bc3d2846b05c2231c0cc88ba976f2ea45dd8836973b153c4218b9d176e1924329864f1096211c41b86071777282c5dccb9f105d2ede1f183e90b9e2ed61528786973b153c42183b90f0e006600c8b6f173a1fca5d9c56b0f0d201e4fa880697630ee41dd83b1175f0c0c4914ba987720eec1d88ba8975b2d344254bab8bde20ba419c42310652ea63068922974f0c3431f4ba58332131a5d1c2b701c60b2a5d0c42b10652e7e2f787a490270acc4094b9d912e1f6a5cdca110ee92e6606382c08baf117444e42cd8a2606f41b78b88858b0b342eb82c48bfb17f43d445d58bc217541634aed95da291c5cbc38313f926964d2862e972b0c341a34b938f620a143ad4b918ede0a144344b8f8ace2e3a385c2510ae21c2a5c7c573002d2e363d88a130f5d14265c68b8f10de14244384b8f8a0a144c43b4b8d8ee21dd427f87729713155c2704813864a204a5bec6ad0611090e5be843b0f8e06645c482430eba110c21f87190f7a031c4f84b8988761f1c37b87c10332192c376877c848717a43e78b830f9a17b43e485570fa2181c50587c71706) (ReplayFast.packedGroup 6 0x203e07882d8887b10f43d58baf087a189c1a1898f018a1cac58588350c0e18b43f0830314be269c30d8347069211744078bdd811e2f6e12e8892931f10f43d58baf0686189c062843d0e562f6c303862d0fc20c0c4d38a5f04fa2a7c4c7861a9287204c4a1862c97b710f45854bd797ae1d521bec02906f910f6313834308792f662b585d097af03443834bd58aaa18625a6c55d0c31286e18a87e8887b031450d843d0e662d3438d427184e2229a50dc5e914352f4e309860f0c220c2c35786c694371eac21e8a1a97a314ec35f4a1b818a24924eac3150e351b2e13084e88cdf19bc365498f878e14ec22e8a1a93131844247862e930b0f144c74905888e275439340c5818a2614062886d100624144c48880920b03144c5422f8176032c37040c5845e2eec11789050ff20314427886b14321d343d582f1018e2f2c3c64ae38b022b8a0d6c1ad0bc52f3e3a48bcd8f4e2f243c44bcb83960b025e4c2f1174b072c5cc49778a0225da5b4c5e90f5129762f4877a87bf0f841ef8630818b03141178bba90b72da416040c5845e213c3fc876f018a1f1c18d8835020e2414435899d174a216c24b8a1914b92e9618d899d091a041c41a84e310ce0b144104905845e28ea271c31b0a1a2414271422f974a265c1174bc782f62f161838348978317bc3ad4ba5978208bc0628ba517092f0e2f787b2974b17bc3d98ad30c0e0c6c4d38ba5158d2f062f3822e965316045944af38c6218bc3088af294a3032c5284adf81ee10922b6c5630ad919a60f6850d09da22cc1c18ade845f19a41174acd83da287a12cc25904ba221656682c68cd319a444244df837a137a334c66908760c6c3ee89a58c262694497404580360112162c389125603841624bbf82de0a0c1a5426384c60b1a57dc43b0f4d0b1616282c903ca1774316857b09f519a60628afb0f9e19a45dec3030f6d158649c88fb06da15825ddc5ef0f552ec6141817906952e9e55a87d2970f17a43ce4afb818a2e0252ec7e106060c845cf437f80520dfa51dc5e90f5527663038a9915e5263e1e384e08d1713dc27881b10d150246048868c920b07b42868b71131e17544ec44e3863607b44558b71131e22a415a82b702ae162c077867f0d06138c32f48a1858e0b2407588a089bf0dbc26f48e786061f7246ec3030fc520fe3ca83030efd19a63e186690f9d138e33b828300350e8e18d83150f6d0dee17580f912d2268c47f88dc818b0dec2f780c50f690dee0628859018a10ec436417582ea2972117c43b0fe9031627180c505d608bc019804d0bde0dec51d81fd08aa2db45c3808286f70314117805315f508be27185ef107d074e17589050746239c17581d3045e0dec01b8364907f031417584e3120a20fc4424b2989d21764523483f85d603e44d1896911fe20fa57dc38d12d22212482c0bb01e20452271c7ab09c61e7246ec8dd019a0d9a0eac1fd0a460754482495b8706256a577c5e50f590dde02983770a5e0e8a51fc0330229118e03d807d067e211a062c0c50ff2118c2f7884f0bd221ac51f8a190e9928fe17280c70f1a0b040eb81c90e3e03c451f811288c71eac062c0c508c610ec5d34a3b85ca03e44d18429168a229605d883f81960d9a231c79d018b20fc06284e305ca02ec06380cb019e17a423188a51109118e3a8885308c621e2452c0f908522d141b3483f89c60b944d185ef1109138e59480f90f36184c18a883e818b03143fc84e30fc21eac06380cf0e9a213c55a8bae89c71dbc271885b0fc2184c18a87ab114a2ec45ad862f0c5a17a41a38495092e161c4358283134e11b450d48a5820e20d43d583150c2617a4435830316b618bc24b8b9e89c7268c17287aa818b0314254c43b1331031606284e30952033c4528b2891a30c043cd48a581f22bbc16c44a9818a138c4d185ef086a1ea21cbc3770a560e7a062ca3b018a10ec3ee88570f4e0c5418180c715f5031651d84e3018a17a459441838bd21e9a062c0f9085217a4272838d070603e445280c501720d9c16c82db0f361d6c13981e50362292c286833f0ef613ac0c184cd022e23443d68397095128ee2718885134703e404dc1150226026c1f344e389c610ec17287a70f360c5451d87a901f2109c2f3848d133a1eca41fc9a30c5d138e172879c8953138c41f84a9084d163e36e858e9773070c1158291053e020a5dbc5d914252ed6180873a9753001c0248ba9052207345d9c1f904552ec61838baf8bd221aa5d6c0c501721c7a5d5c0bb01961bba5d4c049018a063c08781830105063e026818f021d118e1838463134d2cae05c8b2a8c53176431484e8949f184c5274ba78bde1fd2103c20715952e96259834897430fa41294b9f868e0d24141868c973b08ec0db4a3d84fa28f2044c0890d1926c601989b0971f0c543cd4b8784ee1ac25c1c0bb01961bea5bfc5ef109d2da60eb871e96cf0c1c4c84a19860e286257dc34902f62bec3a44989931221625a6c30314112cae06286f296531ea451d879a947b2c641a68349050628f258cc17102f2199a585c3150fc12b5618f8ad4960f0c1c4d34afb8cd21d52452c79b114a1cea572cad30f652a6e03a815f021e008402b48a5862a229251fc18f07cd28de17181fd038a2dda2fec5fd0f6925364a688ae8c8b0ccc17488470c89273e0068017139d28562f587f491db)))) (q (q (ReplayFast.packedGroup 6 0x2e640eb81c9150f203c3ea4a6794ce2a1630986070fd1299e2f9850d012229541d38873147a133426f87e9062a2ae431686630b0e1e7c0dd840b0ac1292e3998935124e1c8c2f9809113aa203249ac5f3124e181c1d38723087a12bc4ea8a30918318b42c6854312690246221809091430b8c4b8488585c62cca098c5f3026102462f98090882f26c41d040918b5623040988417012217a43cd8613102624bc317862d171a0794070848d0af6109c35840918b5604c40488a488d2f17a439d44d98bca06ae2f487ac812306ac21e84af0b5623040988285082e14642c283df0696053404880890b6a085454385e90f360acc309892f15de136457585e30cfe279a0a6c14d14b2177416441ab8b5604c456684170b56230409883490502299c44284170b5623041ef8b190d2e292c15986130356204a442c5ab026223041428acd068d105e20b85ab170204c22c2c58503d22212248c3df09221f9220bc8a1082e16ac46081310bd21e6c30982eb0b5618b45c6857b03fa2544358469581e21ba2248c68d0c2618ba20bc5ab118204c454d834b0bd21d6c28c85ab026210f4248879b0c262a6c16184af11820f7c20b8a5314b2024404485b5042a2a1c542869515de2bae0de84d91572197a248caeb0b5623042d581310bd21e6c3098b8d03fa10fc3d0843109221ea2575c5ab02622b3446083470b562a6c0984acd8bd2234254dc5ab0bd22e4a346c349068e023c34648a18b56249409846698c0619a20e9c05303a5141630185048c0b181445042c58bfe0b120e9c5ef03a524b6183892c81230f6c04848a585ca22922fdc5fb165124860b38a9a89eb149c27a462985e224822e9c5d30c5114162828acc92f300445dc48378c9220da407c2e5101d1806300897895c7066c57b4ad1818e2caa482c4af12092b061778b9886ff15bc5b7426d87a60dfa013c26d004d105e5db841694f301341154a69862a299a50dc5190425230618a8a67026106b60bc834c8263110c097c1310f6604bc098887d0e660bc40d682890eaa1a0606382c103961e52144c3010fd107c6568862c835b23043e7873305e2286c422843d095e0d1c1a4828105121e540e58b990eaa05c458c86770d021a5c36981ad0b02141c509863115c6177430882c9084212620d6c20b0fd2184c49788130566279c0d681f09443032c05d870691831ccc284c2f1114a1b5a098c131108204bc105850911822036303862d087a12bc510834704ba2032510c607133a18b41a38349092e2f72098c44302611426097830d062a28641d1879b0e7e1dfc17181cb05821b345344131825e142450c8131125a176e30385db0c5924b61818ae5107e2f2439f45db97da186a098c5090c0e1c8c38d830302611426097831506362864284455980a62f9a284c5090ab22b9438d873f107e0b8c5d245598c0e252c56045098e3212263cc82f117c9105e2c084e90c6216cc0f5815101210f0e2578a308263269c54c845d068e0d2452c86b2825f110c496877710fa1ecc28488790c4e0d0c32b8a1b14f2146414283470f66211424485db0c2204bc098855917a504c62ec85b509b60f0c5e9412f8a320a14522834b068e10f4257812f02622ec40b8841708620db433c8a5b15e5122628c828506961ccc422843d095e18b43178a590b0a123424487550112031c10a81b905820b943e78a21157f10fc4144a21858a1b5e2188860891312340b78845095e103c0958bb1086219ec36b8499098a132422583cb091124b62848607125a1dd446089a704fa2224234845d14422f443164a3197d218ba496ca310eb617b43038783125a186a518c28514622afc5888346957f0c5455f4a31850a142459e83030c0e2a641428a1114aa189c1a18657087a2d34317834b091a05bc57589ef0b6a11645184b4d86060a143f18a45063a0c6c142855713de29ac2da845d0d8e1a6c0f98213011a2faa59ec6070c360d1c2ab83150fc5288618a87e6927f0c543af45098a1224fc2f687b0927f292c55f450988861422460c3030fcd18ce2348b4c8a1324fc28487770c6621f2284c4e50a12288446087751082138c3e648c18c0e16045ab88c1068a18b2460c557118128863b8883909c61f2249fc93f10e621f439987b305ca28840f2843112a2218249fcb3d127d2d7e0638112967b0c0c3f38607167a0c0c5af87e2967b0d14509493f8c0e24fc59e87b10e620b944d180c7074e1d4a59ecb570ee21eb43968b3d05ca03e44b7493f8c0e10c449f4bf1824a27ca49fc93f10b919ae2b98567144d134626d8ab109a219ac2ea48b7802a003445b4bef8aea28e2346c1510d192a165438a8497af1d5405f8bd688a3114435f4bed8b5a0d1a0d5c2fb035607c25f5c285148a2bd2021c043042518ce31987ce97d309f41a48151173d048e2988299169207e411640fb81f6048c05a4b498a620a645a4808291b3014c46c811501f20e3a5f3c193018e04625f2c6070efa072c5cc83a70e792f8e026811880d301a40c04be18c0e18b25efc607074e1d445d28790975f080c19f48a581f2268c4b488ff11492c2e21e85e909ca0e3c414805311b2284c43e498f8e8a2e943c248d98a6223624adc0f913ea256c56549218e9e2e943c743a7860e22e2016c299124208b200fc01f005a0e9a36fc6df039607140e886d48dbf1d640eb81c90dbd) (q (ReplayFast.packedGroup 6 0xc5418d87b70efe0bac423890b009a115200fc005003e1794494401f803e00b62f28004803f1c8c21e84af0e66299c4ea8a86800b0014016876b003e1d245e6872680d317cc0c0402d800a1e9c2f480050be610f400f882d149612bc42b860711ce28c200fc0050e4e292c00f818310a2215c3d383070f1201a442a876b05e2035c07487c3114a00b206bc2f10a622422016c30700d22154303882d0c36269c2a7855d0aaa117c01686c680d317cc2ed402d8d3617cc316857b109a1dac0e587c3103a0e2c0348853005a1f72034c4f5140500b65ad80d70c020ae40f7401f800a21444168a4b0f4e23345d88607060e186c59a834904fa2bfc2ae817111890016002801f0e9e0244438843d005a1934146402d800a10f400f8a4b10e62374016401f800a28640d58872800b024421e814d000a074c2f4864d09f100160a68acd00d2292c00f8005012203a20f8c7af07121ea20a6c0691496007c002833f087a05340f882590eee1d543ca8bc915c909660f88303125a1d7a0f8c02d0eee05e63aa87b305e21a02016c4af0c0e17cc1ef899d0c5a00b41a3414d8122286414480e987be17cc1a3834902f205c412c889280d3292c00f8005067e2e043e784890eb900162f9843d095e145c0348615000a03a40a681f10c5a18c42ee85d90c22184c16482c709be079c18581570d561aa4331867501d612620f8c5f3087a02440348005095e03a41ef84e3029a18540f885dd081107c62f9862f091a15ec21e8069012210fc15d81d281d302443e6873d0c9a1204515877c800b10f403485f30a2e0f7c2578bb11702138c002862d0c6217742ec861105920b1c26f815703d219dc3698605093100160f885f30a2e2ec41ef80910bba176430782c9058e137c0f481e70b1a1b94371867b01d200120f8c57b0be610fc048862f091a0aec21881f08577193436c83f9099213040b78473069609ec15d41f190ee256c162885e80d317cc09785090ab201a40f885f3025e01a421f882907be138c257814d01220e9c31789330813183c30982c7061607a435686c50b190e9e43c848d074d01a625785f3029a0f7c2718303087e1f5c4ce848d09220b143ef84af0be6145c0a683df09c60c0c21f87d7133a1234303862d0c66102424b80690aaa133c2c4861909be178c22c89bd13fe2efc3394491895e17cc248406987be024424a84970cca2acc35f868f00d20d2a271c5f309c505361ef85f304fa0d240a68b9e8ab314241ef84af0f9e2ef4543450994320a242f98a1907be1f3c27188791762024413e8349087e05c441480710dc60e9c246862f0c62183c2c643a7858a1b5a19fc33f0e2e17a439985f30e460244493880c867f24942f98723087a12bc3998607074e249c518428d890228ac3c7401f803e292c21e828d0c9a0cfc2f484f98e761204538433f812217a423188d1067d118e21f87a0867f0fe43268347069209ec0b788d5099211cc24686310af60aee2b685cc851b024400f81d38bd21ec200fc33f1536292c00f402d84ba1a3200fc5f3025e10f4257828d05ca00b400f81d30fd21d543bb88790c2622942ac81fd0a4e18b41c584f883a70b94313834303a60aec2b084630a121b7c0c98aee851b0f7c3d98ae5150d06063168347069209740478a59051a1a9c0c0433f95362bac2f9812f0c4e0d0c172802d003e286443c8777110a228407a89a1067d2bae50c87b29537299c3998723149610f4257871b06062a1e30385f3012228c44064a69801e001c37f4a4b94d2292a51ec3150fd20c34172802d003e28f40e9443d8be6189c1a180c5087a1c9a016c2e5003e00b2484c0531211299e50c873294972e3c1d183150fba0c5418689d505ca007c01687e5147b22843af4a3785ca25924c7c4690abd25ee2c3862c92b720740488826928f0acc4bd49439112269c1e3844d128d24d629d84d309cd23a62ff894291b307945a848c196e61e5241fc26d0835201e2ae8af48ecf03344744707850606b234ac02f06c9035e17d860116b62d72061c0d701861bfa29fc3c70a7d15861a1862705760b02284c737110a201c0248a370d290aee06380bb01961cdc51b86e883a72f7c3b9402d805a189c1a181d310f20aec3aa80c70f2a2e640e481d711b21c1a15dc8450be602442f688730a2e1fa418a861306020c445d88349147a05c403886e31182178415c82bb09be198a0e9c5f3005a286421e84af0c0e17cc3138343092215843b38509173207240eb883f03a6236640780f101f62ebc56541d38c0e29540e987d4907f0c3418a8a868a13181c52a85090e7d1d9e52a883f15d61dfa2b0c0c70176032c39c86e9040207245bb44918fca0c541818311092100b62f9812f0c4e0d0c397873308c624d4389852703fa2db40164509862a074e1818a30803f292c2b0801f0a121dda00fca4b0ac217cc21e812f150a256c27281d3114a0e3c00f81d3087e263a0e9c5f301221d9c3af83150606203200fc8d90a62007c0e9495b874e1ddc3f483150be6229421f8b0a8ac3299c54285f30a1a2a6c2f6843d0122295457987550fd221cc0638315099a0b04316862f0372161c246856112b612544304af386061cfc3bf80c703262e640eb81c90faa2bbe078811295370c1c1444a678bda2a1453385f3087a12bc54d4aeb862a28c254dca5514620c3418a873f0efe) (ReplayFast.packedGroup 6 0x1c20fbc1f700e10806100807087130e2403845858b3601c22b6c5a500e114d62cf80708a67164c03845298b4201c20fec1fd00e1149e29380708a47148c03845258a5201c2290c4e50a69147e290807089f71494038420989ca082227bc4fb00e113ce279807089e313dc038438f89e201c21c6c4e50b4d022e2cc807080fb13941c7407b89ca14ca039c4e5071900e64458070806f147c038403586be0d7414e82f48067083c0458210802324e400e84da801f264c3744007807200440038035001e00cc38f843508521c0a019c0390022001c01a800f006610a440440338d661c34003800f002200cc01a85850dea033c08881930dd215b417786fb060e05bc01b807d00f601cc1a4830f0df1161601b85f900fa01ec03980390022001c01a800f0b091ace01b85f900fa01ec03980390022001c01a800f0bce1616378843108761c0c3828425091a1284387814f0df100de37a86f700fa01ec0398037002200d45658a69088617bc46b401f8886007a2bcc017047d14fe058816489c70c1444d408981120d32247c05301f226b44798a068833106408c4409809a22ba1efc05305e608ca0adc649129904e60fa84e280e301c43d7412d860e056a038c0710ffa04e43e587e5025a1022195c60b08b6186217ec32b0b09053e30988c8826f11642a789ee80e301c4177853e80e30bf422185ef0812214c038880d0ea101c6204880700e217bc429872f07be06440638ac106c6211c43381370ee6088c56e8579021d04de038872f03220d8c13d8ac103720f7c28b821500762f9a038c7e50e5e0f7c204814f10ce194c43b85570c9621ec09b835506ae04e43e5888913de0c1422c87510f22031c0388140829f04dc1ab85ef10a610241ef8709029e21ec41b87e50c1a20c20a7c14f0ea2102430385ef10a6118430e83050fc9053e2f484af0c4e19542d584090bde214c09b81390f961cbc1ef830d158206e40a786070bf2145c505855d0aaa2674316848f0d650fbe2358b52826f04dc1f7872f0322067c3a888670812264c3f241378bde0f7c42985e910f220341ae83590bd221e4429886f10ce194c325887b026e1dcc14e8790826f21dc2ab888310a61d4413d883d13de1164234845d059a29ac522889d014a047409b8ac090df201c423c831054a1e42418cb4f10ed1bae1b1835d06620062359cab70d7d1a7605d89c08b1b17bc00241398bd204e429fc72f07df110c17e413985ca0fbc3a880c70272081c09b82c0889f02ec16043ef8d6621e217ec5ef10a5081e172801301e2081c16c4137826e1e420a5c2eb03ea29e4457412d907a02a63068303061e0acc2fc82c905fa052c1a4861b0c3a02a4227812d0a7d053e3b9813997921e4209bc1d703921baa038c627058604dc0388772826f04ac1f281cb07de04e409b824b06b208ec2c640718bda21bc19285ff05660b0c08d86070c4e20f440981e900e20bfc316872f0a860644063836306b2053c2c6c163068101c619285ff0566181c28b881303ce24bc53f82ff0c5a038c2a1823913521a8434e803d00e21b74143858c829f0c941f2877304aa183415985f91026053c17f862d06a7079c55e8238829f0f943b985190c0e095441e82b3064a204c49782ff0c5a07940f38a43046a15ec2bf827904720d4c35082c10bda01c40dc886f050e08542ab8b0c81130d1c1078215029e098404446b3901a1acc429480d956a1f92403c60d0fc91ace2f787ae8cef0b944d1437b80a60dea0b2c45702c90f4e01483d307010c6613f82870ced0a060798428835b0ccc51b40ef85960b1c0aa80ee82b70a0429e81ad0632056a0d6c55315fe14f446286b303590de61bc837511e11b963d983050e7507760ee81b10d611b8e02086d9850e084a369c32513491b163098aa68d5318e4287c26f0a99010e28780428d4f0a1c13f88c48c1318245ea43fd87fa173a347c31506061a3630385f3133a18b41a388890b5a250a340c5eb0e5919d62f787168ce7186c30e83c7126a157a0adcaff068e0d240b886b2828b14445c4412f88c2244a02fc12f00be05140ad81468c231bec0e487808c0307d44bc45db8a5a2f622c4c607060e1c1c57f88070c3515b601a8a3e84af183417d814b068e095c44940c5833a281c06244eb8bee0e1428584ea8ac30b8416b4559878a136a284c5ef0ef513e6073886089eb155c42844e3838e08b2248c2e31795122606880bf0dc1117e453805b01051156183891c85330a64150800f000e004436a42f995d21372023c5d905f100c602381cd0061102643c85e90f5d0f7e43785ed0f5d0f0e26c8a8a874f020c31f85a50c710e8e0af833c86fb18343cd433f87e2176426684d30c3a263c30d430b928a0472162c98b11010aee3e7830f0fd10ae63aa847f10d50a365b4886084b320c446241ab87e22cd4462846903031574310414d94aa181c422412385c6048a097c00700be075c5d040e9860e1eca034c75b0ef614b42b581cf0542094c4f4802d87a60df200fc02d000a2a2450c8069025e053400f406981d210f4257893f00d104be303812f0c0e17cc1e1843c829b0c541d18a3d0f3504be2f98a5481d317cc048820b01d204bc42283470692023c3f486130c5a29645ed412f81d204ba034c60701222864034412f8c0e28641058091087a12bc03440e98be604bc002801f061a))) (q (ReplayFast.packedGroup 6 0x137e251808313620fec1d2414d875a0eac1d4806f00da01ac26f87f9105a10ec0a6864707b505360a687f10ff21e3442288490bae0c0c3ec414d8ff220b421d843f10321acc3c6864b02991ace2fa83ad00d601bc03683a9075617dc12c83890bf21efc3fc882d0f5627d439144df95260f862f687a287b721043c6884507c20f6c26f437987f212741c486b306f20e7a3d5c3ad07560ea4037806d00d617cc2fb87ab10910f7628084cd0bea0f7241ac3f508f21302410c3ff0b85137e2ab84de8ff317bc3d1414d829a21223f2c38908451f8626280a109811f2e2508a9c8f8f0fe42e847ab894209623cfc2e1106d1c8e22187228f1b17a43d14773894218da3b1c08307c616142e742578606095a2ffc5570ec50bf62ff82fc8edf0bcc451474d85e61f2a395c2e911051b8e18088528a37146c37146c585e62292154c19b0551196e2ff86c4829f17fc0a7448f85d2123a003c2e7000d195630a892c840f192410340c580ee0312257c4af0ca919662578658890b12bc24244c9895e196a201c4af0805101e2578406880312bc20044ab895e12aa243c4af090d022626480888987130c04444c7898e0222262c4c50111130626080888997132c044419d833a02220d0c1a10111061e0c380888317062c044418d831a022224ec49d011111d623a808888e711cc044447188e202220cfc19f011112f625e8088897f12fc04443ff87fe022225dc4bb01110fee1fd808887f30fe404444b98972022225bc4b70111128e2518088894b1294044449f893e0222250c4a101110fd61fa808888f311e4044447f88fe022223ec47d0111191e323808888f711ec0444193832602220cbc1970111120624080888ca7194c044464d8c9a0222321c6430111192e32580888333066404446518ca2022238fc285163d175e00f882c89bf14442d7443d871213c21eec3dd07c2139a19fc3250fc902265dd8088808f155c0238618854f0c0c03c408981121f82084c2ef14a102263d588c30ede0424434851910d61834427878d106a02243fc8a99156a1d3442d82ef14a22e640dc81c914c6154438f8557059a029453585d70c310226461810910d6213c5c8830309be1f1c0448ab50e990226221872b05ca230c06380888213213c3c6884b0e9a216c083833f02121fe421e886d0f561f8426f87c705ca1dcc153882089bf21ac41a80a882130cfc42d884b0f561d340c8878d054a0d0c461886b018e0bbc0eb82c1021229441ac886d03921f1c4b6830d13be181c3f082b30fca0b2427d80e100ae222a19fc85b109e230c3b7878d0f560cfc1a182a505de075c084886d10f61f1a19fc8c30ede14342fa85ab10d620d43fc87e10c1a0c0c30e833f07e211a455c85ed10ca2cd426f889d03761e7c20888fa90b7274c427484b909e21ac55a87e083af0a941778649114104263fc878d10d618540eb88f5033620f43a3835b101e195453d8561021207fc42d41d78ff21e344358b37109621b430388d5058207240eb871f101e03c41ab811291ab21ac06380cf0e9a213c23587e1060a1872464c29f0522020a451c83d03f2257447947cb8f9600e2124c29d114504061c48100827b1fcc09e82489187230c395878d11922f243d548d18a622d2a127c957049d23263f0886b0e9a2ad45dd884e91871eac2218b7e8ffb07dc3fe47638a22186c2ec84db09ba188429e8763003a11ac4cd48a583362f8a450c83106b6066c2e148118166044a044c12b0ede20d416081b91022022244dc2e515c61d1c16c488b92622eb40874885911a020a158c08b0c7109ae13582b090d728ec4354883909606260c483e290f72b0c3f0428187120a0243cc30100f121de04586368a6714cc2a6486f8a4e193c15585630a661722433c83d022d0dee1bd807312d1214e18981710691212e423835b065e20f23e5c7cb009a1d1a0adc33302b5211e174835d06c60abc3a3481b90361e1a1aac2f306aa0b7400c46eb85d61f2a194c0f50105099e073892e82bb080419489b905ad027e1ae826702ba027c04142a9855226aa003c0070dd5123e003848e818b001c0624379800e0de234ac0070d29117e003845e874f001c1d34123800e048a421c00716911e460038790907b001c503483b800e2722387c0070e1d20de003884a8033001c00c4833800e20ea418c007106d1bd600386f49037001c40d47f3800e1fca376c0070dd9169600385a48f4b001c3d246a5800e1a923c3c0070f0d1da6003876886cb001c1b2482f800e23e21dec00707790ece00383b28e8f001c3a34725800e1c9231fc0070c7d170e00385c287d3001c1f4480d800e24f21f1c00707c5020e003808289eb13d442a48098f7223f439e48078bd21bca272c4430de217bc37942078b3a0cd431e41dd89ca081a038c1dd00e11ff64218070874f0e9c03847e591d201c23edc8a100e11f2e4b8807083ab0754038468b8d1601c23d7cb4500e11e4641980708ee726d40384751918601c2397ca0300e11c3e47680708e1b276c038470992b201c2358c6b100e11c1649580708e0713945c646fb927601c237ccb4700e11bde59280708deb20bc03846b392fe01c22d3cb0900e116963ed80708b43278c0384329865201c22cfc9a100e11476272851c8b37271c0384599929e01c22c9c90300e1080e101807083f707ec03844ef89de) (q (ReplayFast.packedGroup 6 0x7d41d8405f836a1f74181815f0c1a079c2a7820b04e2187422c83c707da1d242f688510aaa0eb449b805f0de207744a0872687db079c3ee83030c1a18741e3831107d906d63ee83030c1a079c0da876b062218741e3844b0e920fb6371870703ae0fb2225c7dd02be06d43b581e70606183430e83c704e2150422c854f0bda21442aa83ad126e017c37881dd08b21f7418183110e4e047452f8a9f02de1e341a4834d08b60c5413d8197030e21642e6859d01050eb63ee83110392176c393811d14be2a7c0b7878d069a112c13d83ac8bb70b945cc45418606183430e831107f205fc22d817507db1e3459a8a94836b057c0f3854f03960b8c2f684f5054214c4091824d0b9208b403f81b514010a9e1ff87dd05c60a9c52086bd10b20c345b282d9010625ac0b484c4854f1c9c1ff88af01ee2162123c50b05421c9c2fa85db0b9a2144002857b099a2164457804d1661057e3e181e702be09c20ebc30515fd057e3ee815f01521fd20afc15f061a075a0afc2a5048e1f7412488690ed6057c561885883af0a940eb82470fba0acc0f3854f012e231c17688ab0ed5075e12387dd0566079c0ec81cb09ea1dac0548ac30fea21640eb882502bf24140af42478fba091c186832510b2079c2f682b109e9091e3ee85f901521fd40f3824704e317b427a42478fba18340f3854f054a091c27d89410e4e0bbc43288c6848f17242d0857b0c5a21620f3c7dd0bd2215c306824703cd057e152835f0d6a0a9a04bc253049a025c0af42478bd2215c3ee860d011e186c1828749048e1dac0e582ed04920a7456e824d02be0d8a123c7dd0bd2215c306861b060a1d2430c8459048e09c40cc8191088e1c9a138c36304df0bbc08e424785261fcc08e8ac1048a0906063896282bf057c137413d84e20942047c8cd0bda21143fa813d011e1c9c17786ed107a0cd4149835a811f1f74306808f0e920c1430d408f820e04f442287f50fba04343e185f914fe023c3768833030a1da2047c08f10aa1f74306861908b221143fa810d0f8604f4428851105da1dac08e87f303320cac23286f70a0a0fb42be86a6827b21440478855108a1fd43ee88590a820c143a4810d0f86091c393881313de079422c8661027a0bb43b5811d088e066209ec2c1126e06dc09e824106c51986288865b0afe053c22681b9130a111c237424785de2b040c8824706c515065ab885881570ed41df8576811f02ac3e1884908961f74306808f10b21e7c0f3c8950fe9023e3ee808f060a2222047c7dd0e9204343fa8303062a023a086c2e1103502ae424844b0b5621443ee860d021a1dac2fc851701521fd441c885915862224409830503d2079c3a4892f0cb61864521845901561afc2328985033206e4560811c81570acc26785430a82178c26e86db003a02ac33048398fba02a43fa860d03ae20e44c987490c32116408e888d0fe520e6424849f109606841ff884e821b043442c884705421f7430689930c361d2441c82ed1065211e42487dd093e211c05487f510a6212a086c2a103961f74409888903ca20e458d88df05da0f94298810d06c5220e2f9899c90f70fa42e6486d831a0684041408f8c0e1fd4444861d078e181c2f98349068e023c3168a590a7609743c643a587f20e92435c3ff011121a6177835a90cb067c0c889930e91216e0cc835e90a70684427c84f0e92194c263847310ae11642a787dd0c3f0c1430f484f833211d4263484b8b86194c15282a706bd21262b885650e850a9e1528653031a020c2ce8207093e12ec4e585cd0ae21d0a12bc2a70692023c12b426f84de020a423c6470b760ffc31e85c30fea211644b87dc8f8f14c43e34841894218ea41cc8e70fe916661e38598906f10e4426482d966a16221eec47d07b9166629d855e89bf17b43d3442581f216641c484250406137a3ddc5f70f761ed4431819d05ca03e41f347bb8bee1ed43dd8862903303e4174819f022e013c3a389648783033c1e047bb92da0b944a880f913462d0c05d87ba8ec7194c0d0818d0ec50de61c4842309f60de240acab50fd51ad60d082af06bd0dc61b886b50d81201e11e8569049905464ce8347069211340a882830f191fe6323827b07d20d1c2528a648fe315a45f745ff88f211c451c406b80d617fa096c06b025902a603580a8863301ac18c46a780d61a9a339c06b0ce5095e03582568b1301ac2c447d980d622720d5c06b0355134603584d08f8301ac44947bf80d6283a302c06b0c090a2e035828a8f5701ac5bc47a380d62052196c06b06590dce03583728abf01ac2af446f80d611ba3c6c06b11890ebe03583ae8ccb01ac332467980d619e2363c06b0d8d19ee035867a8ce301ac33846c180d61b02333c06b0ccd1cae035897c8e470fd426546c383421d1a1f0c6510c490f7600a8017001a201a1edc72b108d04f63f9829302790eb60e48a0d0f810eae221871c8753225c38d425988861c520a6c18d010503de2f6800480df014c0cf811706c203dc00c406d87f60684044406b8f460eb41d583a900de01b403586c307ba0f8441c83db07c205343fc882d075a0eac1d4806f00da01ac218843b087e096440c838909f60fe439183a516820f3c1e884c10996171c2e884a310191c8e27d87f9105a0eb41d583a900de01b40358431087609641c486b387f20e7a2ebc4a10845) (ReplayFast.packedGroup 6 0x7f40e2c10b05d62cb420488af16da238c30086ee82c716ac0b1813902160bac03d80530f52241c3008bab092100c602c803082c7042c17588af009a1e2c14f823302b7072c3d441398bda1ea2085c0070fee218c08387a901f717b42c6407185d625440fc80fa80d30a445d9406782960ab4457402f80922d82015c2eb09fa141c2858501104e208c015890b0f0900ae01581cf0f0900ae024802b0d9e17b4105806901e202f405a8221009a0bac0178163045a07e4041402f85d60a6410f8b6c80570bac0fa813916da0a62003c1d5000e088c175821902160ca2003c2eb00ce2544017843b00ce0bac10d801904620754038819f0056071c003807b02b61e7c2c78653095a114c3a383ff0995001e01581c5033e001a0e2c06705d6086c00c82310a6207540e281c7038613f403881b90ca21e3c26683b90f6100ae0ea82eb033e0464015827901e201c403e80670436006401781b90d2a07343738a330d9e0e841fd8354839b075401580f10da906ce1ff807a80cf075417581f9042e20f42d48066836307440c7c1cd0ef5019e0fc883d005e17f4033800703aa07d456882bf06660c3403887b50f36184c50987b1015e193c3728a090f65019e0ea81f9107a0892017c02f0362019c0d986f1031e1e9a112c2170e1106ce01788eb03aa00ac16d406783aa01c41bd8067036607343c584370f0906c60ea82eb0362243c00c821b86620b720d9c0670e9a01c41bd88eb107a0bac5918019121e1b3c07ec4370ddd019e038837b00fa1d34475883d05d6012c591882f0032243a017c07103aa0bac112821b01fa123c298807d005e0b54593806707420dd40d9838d073610d4377439b8bde075403881c307360c343d887970bea1604386439b83361c221c6c747080e1b341d9437580e2123c03e83a105d60fec3a382d684f30bac35841b385d629f2033c2eb164e14bc298848f03aa086c11283690d2a0e6c1ba81b303860e3403383330d99019e247807103aa06e4033819b107a1d1c13c857b11f621d442e87e30c262b12033c2eb13e2032403382a906a90e3603882eb033e1dbc59184190192132c26180670c9612b415483bf0e8e020c1c6827885ab0bac03881d501fa123c298852f005e086c426885510a20f2c0ea81b900e20bac5aa88570f12070c3ee86f10c8a03c442c85c105a90f2e175807103aa03f42478531005e067c14b80f10fe500be03e802f005607343c487670ede1b141d083cb080d03f60ea821b0dd61e4407e8815005617f407c87d4902b07543f9c6f103861e2207ec2eb01fa1f5621b884c8dab073c36a47918f221d34038807312d21bac0ea84370dde070c3c5479f833e163c329886b0e8d1e46375807103aa07340398969086e1e2a3b7c19f02311d3607880bd0bf91bae0ea821b05d62cb437586cf03861e12375c1d5039a1e12358c8f310cd17f617588f3107a043a10cc1d505d60864026874705a90a5e029811683ab075400382970edd16a61698358865301341aa41d583aa07e441e82eb0652045c026821f06ab1d1c1ac432983aa07e441e82eb01ea0b4c00c835885b720f417586c50652044a0eac2eb06aa08ac026874703a9003e00787d483ab1dbc1ac407185d607f43c8807103aa08aa038c07103ab01342d240718f221d340fe82eb0b4a01dc03887db031e07140e88951066616a2038c1d503fa0bac3758951061a0ccc16d81c30bfa01c216dc1fd05d62544375833305b603c418685a500ee1e443a685a9039a1ac42fec57b0bfa1e5c386c62d0c261dfa358c1fd0d610ee61dc87b28b530ef42d486b08e130bac1ac46f7833a062c04146d981521f9a35ec6370c7618fc13b83a28d6b06741fd8088887b07dc21e46af87f2132a338c73b0bde10c43a446638d8e1abc184466186361a322e3c3f90b8d176e18d87d283c70bbc0f14297852e20f22d3c8cf0e3a0bb4389428f8ce20a3a1bbc7a70e2e1d6c3d083770f59163e329819f06c115061418ac8815f0b9c15580af0ca60d6a057c653015d055e303899d0c5a0b242bf8157056b199440b42438f32090c39e41af8cc61efc0dd82b5035d112e0de8a28807f00fc36c43e785be0f9c201c4430e690fb632988c687cf260c2f7885905e20f3441580530876091c40a8756848f031c12340c5935a03e406283e6879b17bc21f8858876319e42c743ad8c1a252a1d3cab50ead063e05d80f1113503ee07880b9031e03ec04141d58e1203c40ea42a7804a1e9a138c1970105091e0c98118840f127c43b41e7831a128c044414d87f212840368207029a02220dac531055623da012c0250f11057e19b85c3003203660d08362815f1d1c0d0800681430bb41ad835d031a0062012c8cd03ce1f740af8025021a0b843a485ed0f0e13d4152835b0e8e264c0d040258bda1fd406c802502be18540f3854f0fba13d4057808b0b4e0ac41f483a710f60ce404c83f707fe028422f8251077e08f42428937028d03663a481e704e200940af87dd0c1a079c2a780af011618dc5b3849f094a21ec1ff83f50e8618fc38640af8d1e216202fc1cb05c607f429382a1045900960f3854f00be1dac0e5815f0bda13d415082530922009417181b5103a1f74181860d0c3a116405781071792091c3a48099079a100c15340af85c61c9c1d6874901b21af4057896e875b0b8c0e5893700b6))))) (q (q (q (ReplayFast.packedGroup 6 0x111c21c87a908861e9c22487a101821ecc303837912961ec2060c7b30c0e05443ce84430f4e10e43d484490f42111c083879b0dca1dec23d8225033217ac3d887ad15da164c1c48423094612744aa81430282016c03080c10202020c51382010a5213da0a8cae50f660b543da85f3088e110c3d384490f4205dc2f587ad0c0e054401088890a9e15542ae85570f6218741fc82a10a6211bc2e5844d14390afe28082d282a3110c3d385eb0f5a1ecc16a87b50c0e17cc3ad88890aaa157413e861d171e05420bbc2d50f6a1ecc22187a701d205dc2f587ad057e1d6c4168bc485ab110c3d384390f5211243d084470942108c0f882d50e7605dc16d42dd8bd61eb216dc7a105aa1cec07484a10f6617ac3d6806b06921ec418686470c750b562fa84a108460e0c3d9847b0bd61eb428084cd09ce15ec16a879b15ca1834054894b0f321ec431f86470c790b560cb83fb09850b4e1bc85110f610afe3d986070be611243d08439088e03a40bb806b0f620fe4298861b069a0d242a785550aba09ec18f85cb15fe15ec33c8a5b0c550a964f48020853f1e1c01041bf854a00820d3c1a7037d0a761f4870a85170a2c2d8427181821cea134c2690c7109ae177819f0ca20d72132c3e50041098621f8744846719441b1821b853a00820f7c2650d95071e13081ee836b061c13840658c260cfa010c06504361e04284878914ba1e5421d802080df14642c081ed053d008603780210e720c143bf414d8942210403685c280df1dec284878904361e0421f843b0f0a110c21887150f160bbc0cf81b50f2e192c0a684a100da170c037836104d618f20dac21b0f0214243c4843b08861c540cf84310f1610fc3c281c70efa08cc3c9865307f2079c265808907c6127447b81b50efe13ec5618758846717a43ca82330bd222243ca418d831a20341ad42ad8aae144457e42638c8e1f2a10dc21b0efd091e18b8262808b011450d4221819e0bc44f8421b94ba1e540e380a90ef9077e221800480431dec10d81df03321dec2218715018e2b04177802113e206e42f6824703c61d64508896683bf06643bd8653044a1e242218715018e0bbc1ae80218ef60bbc2f68ac1004201963c2843f04421e22010c191023200840898167135e014c1eb81df12aa0eec1da8064853f17ec14cc48d0cd10a4630486190aba1b1a145c4db156213342c8422184420a2c3cb84370f16071c3be85f90da61dfa145c43f0f1210dc3c584490e2a11141c881c70efa1284211807305161e4c148864b0f0204b439c847b0326032420d84c3079202640a3429189421dcc2b685350dee131423c847112c10a2e2508647153a022c41a84a712c1088e2d882230b5d09e624684c284e717e428688bc84b30fe4044424f856e1032119c557154908c61998561013e29ea10fc65306ba08c41ad41d18c0e0c343a3862f0c5a021424a849713b1071e10f81d1088610ec0e3409f813e0d6a118c18d07c5015603a805482c707f42928162844b194c0cc847b0d5d088e049828a8443179c3ca421f8a121e220e8c77b03a2086e2f7878883d7162c0f5831d16b6174c31842198a4a10f210bc315069107463bd843b03a1083632382b081ef110c20780f683a309641728781086210fc3c58785039b25944a880678216019a0e3c431087e1c543c588190f0906ce10685b0831f194c4368360831714e43ec416385ce0cc43a38019133d056e29881cc82730a844684115893e11cc26340c585be10ec08587bb087e20ac062807080cf0b4c13980831362019a062c2e5146e254406282731361026e172809a8217041c07d82e5120e0b7c17280f505b20b94483816b01ea109c038c43110c500c6175815b042e00c43bd8071009a0bac03a86011192067407881390de607f45b180590316028a018c217020e00c400281d080630bac01880cd017a1bcc08a816301ea042a0c5c3fb0365058e08a8031019a02f4379815b05d6045c0c5810a822b00a402981c680d31a6c363403182b60bac034804d0062020c07a818b022500c6034804905d607e43bd803103f2070c5ce406985d6045459080f102c6063c175815b164204640ce808300d21dea10bc1c503ab10c401441d1915e1ed20e6c0530749071e21b87a0838b17ac3d3416382161bca0adc435005104e607a80f105d6013447186010de5042e300877a80bb140450f40398bce1eca018cb2d0de500a602e810b005205bc01c80311521042e02e802901f20bac08b8053009a25440fc81fd010605ac03989f480e30134033c19d022d01764af8028807300a4003879d05d603e447f80071706268a018c2eb01f223fc003803100722e0c2488780807300c4003879c80630bac07c88ff00620c041818039176a1dec0388ba90de500e62f4879517ae1242018c79b0bd219543f44029805207d40e2878a805300c409c810b05d61e2c0148b2d115e013414f805d02b600e202ec009164e0e0201cc3b707a2017412740298f1600c408582eb08121a541b280290456238c464863f05b900a63c5810b081200a442f81fd00620da409c885d051a13fc2668b02805300c401483690272217417582a10072234401584cd13ae136a018c16310be1e2c085806705d61ea45e485e9115e1d2c430804d00621bbc07880bb021e1f7c4c9819c8063032c01840678386019a0b1c78b02c6) (q (ReplayFast.packedGroup 6 0x132c20d8111073a0274011805680df204c4c3403f808617e415988ab06460c340f682cb10260c84000850d00de1cd4046885903461d5c59d81d70186154c01f853d1575068e0d1887f057e22420d1c1990ca60206456802080df07b415982cb01c222ac191830d10260c844ba857b0102030c0d180e700de084a0d1c71d00df01bc01040c38c1a0c140eb861b0c3a14ec23683b0810318342bd81ed0afa0084139871d0e4e192c037863d060a075c29e84a112961874353878d0e521cb422c801b0a361c5c07587d90e42068c061808084e7008407080e7007e084c037830503ae14f43c642138fee128421340438bf20acc455830d03da0b2c4098975000215ec55a804304260084201806f0e3a1e7415f8aa084272ad41868021042602343ab887f03321462109c57b00de084c3ff406f8c9618f425084a50ed2216c38880e70e95010e15988ab061a25d4000857b008601bc1398155833e192c0aa42738bf200042bd82b312ea22ac18683230c1a010c037810703da0b2c10987ff0afa2a6413f82730bc509fe20589e70d0a1b1a139c4cd1541084e2bd83e5040310c43fb406f8f3a067c325863d094a0116010876906bd010e55a82b311560c340f688130a1a02343ab82990f6900060f685f90086123c031806f09fa011410082cb000203844ba8813011a234c0cf82ef1102044c06780c7074e2162100c5e104e50006000848d008a17e413985d90c561faa000c669000101162478045000101be2478001008a01ba0aac2ef07bd01be03781550402176c27e42018fd6055603782b311560236187891a80df010c03182ef091e067c0f6850d09fa0c341b0827b042600ec08b80e11165018e031879d00de123c00084fd061a023442087b4811b00042fc82730cd2176445f406f891e0004329864b0f6201bc3da4063891e000427e831b0f6a011625086688003112c18f81ed0a1a17e4276808d00020e5427e81ed0a1a17e4459815500c613b40218107091e011413f867b0d7609ec0cf830d070e10842fd835f06b2192c17787b4808b018c2d885b30ab60e4c1f9866f0089018e14380628003010c28681ed020e0c7c27e85f91166055413984d50bc214141088213050e0c6413f86670d061a4410080ef00020702100c5f90a1a07b4276821309fa22cc13d808d04e617641868505091e010c210862b08620f1c3d6887505de0802046c50d03da010c083831f09fa17e427688b302aa023428287f70ff610c450a408d862e0a142d98213011a0e4c2698044863f136418f83b90a0a0ca43fd43b9863e13641dc86d90ffd13fe05487d687730ee418f852f091e17ac21880250fea191c27e831b10b10ee618f84d9072f0d543ce431f8a5e01f424781ed0a1a17e4283831f0a5213fc1fc8397077114a6247852f0a0e14e418f45078a0e14a428287ac8a73142c021452f89b2217c3d485290fee02a43ef43e987d20082294c50d0086123c454830d05de087a28cc6531159144e1fc852b0ba1136603e848f03da14342fc84d910c221f4570882907f2141443983970862215a285c19f0a130bbc1f6c3ed0041141e282887089ff1ea457087a089b3141426c448f8bf214340f684ed070622cc0708429086a141421d848e89fb143445444d38cda199a247c8ef10b9112e28283c2878f17b40e2434593261f8a14ccac103c606e453040438896010c2f680c081cb2b0c3f4404388960a64223850510e6010c438864d03da09cc24788130fc5010e13981ed0a1a17e427684d50bc207b428685f917460b2c07380430bf207b42f082cb01ca039c13f828706890a6622581ed0a1a17e414c8ba304e622cc276803f09aa039c072804304fe0d1633386b908920e1a14cc44b078e07b428685f90a0a2e8c13988a9116613b426a80e700860d1422387fb0bf214340f682731166039c42e85d910e2194c24782990c55123e0f685f90bc2133443a85d505960c34073884110b90f1e0f6850d0bf22e8c1398505116613b42ec84d509a61eb407380e50706187430d885d0086123c1e384d30bb2157c22d844d0bae18ac43a448f878e1a9c1f884798bde2142021c04300361ada225c7170a0a2aba050c64b0141057e07d871c8143057c050443d8e8e0d6a20cc569004110361fc84fb0ec51026326862484af0acc187830304ad101e567802085b315c4010409f813e0b621fbc3f700410f9632384a10c790f7e3768020863b181c5ad831d0d190f5e2ba802081f703ec38b43d1889a11ba1e5c56b00410f2621187a8877710fc3d343b988621e9a1dac5f512ed0ece1fc8176874b28ac010439b8bce1e9a1c6c56f00410e0643d802086f700c43cc43758f362b4c159830f04ad0d56054879a839f14bc0e783de865302a43f1431f8bd610c442a41d983b2008216ec0a90fd5089623a822485b7005c006801506cd0b56221872c85a71ca4221884c857f07b4289844b007e155c535872b04fe160c2d842b98c062c1213cc1cf00410896112847d0571089653b8481117508060cf864b06c1079e0b7827882ef1bdc044414d8f5a14543d040c188861e9c2f384490f4210e43d4844702a21e7406087b50203192c0a640c188861e9c16e80c10f66181c2f981510f3a110c3d384390f5211243d08447057e04042668b570f62194c1fc81e707c622242a785cd0af6139c5cb862a8203) (ReplayFast.packedGroup 6 0x121c1f6407187ce1de416187eb0c1a0acc086898d037e1cd40848ac103c60724225830d0bde22ac42c828100e104364f6887e818b17bc42c84430e6a03143e885e905ba2202007caa311020b84086887f037e263439a83b907b6194c11e819106ae20f42b0880f03fe003a086c881081e16ac2ab810d0006138c3f5410d9102043425787eb0332183430c8459023a0904063830e841b2c4c3af41d186860bcc467875a83530c144804003800606a20abc3c7043a0e4a0aac8890c0e18b4441844d0b3104c62f98a52805f2c040bf878c8043086c010402382020d62001c73b0d2e1d5401785ab0006055409885f30e821cfc01181570e7a0b8421f87450476067c2d2810110320d640e8874a82af1a5c3aa802f02aa181c106874f0aae186422e873f00462a642f9867105660c940ab41558eae1cfc0aa87410e761a5c3aa802f0c1a0c0c4a58aaa82ab1cec39f802302aa08ea106c5ed0e75008e34b8755005e183439d8023141503de292805304320a04417402f8e7608c43a080f70eae083439b84430e220bc400187530a4e1ff4125802f0396113c374423180061d4c10687370a4e1a5c3aa82ab04621d5c04586490b42173c2a7873f056218342e18a0b07fd08c6118873d0e7e1a5c3aa80030c0e1d4c10687370a4e0cfa118c20d0e6e1d4c21d80ae841b1cec55582630e761d4c21d820d08b208c40cf823a8463103c13783ec841b1d4c131843b0ca61cec00181bf041a087c1af82ef081a0dca106c0030ea6098c21d8517037e0dac2a7820d0eae17cc1188653061a18b42bd85c909f60982106c1bf0ca6022c10688210b9908c634b82310ea90dae34b87550006186457c860706d61d5c37a874486e71c44220874484c71a5c3aa874108aa1d4c39d85ed0006103c0ef8757011610ec32383c108621d2c253826306e627ac45d43738c8e0f94250830d128a1312001c0030d2e1d5217bc24b0f8d0736172869c8007000c3a084430e2210ec218843f0e961d1439f873b017602a439e40bb85ca0732001c00301761cec170873d05da139439b40bb8e7e1cec05d86970eaa000c30385f50bda1d3c28084cd1572140c26d861b0c3218cc1b7841108ba178c1b982f712f502ee39d86970eaa02ec0118752817702ec11dc4430e2102ee2a7873b021206fc27680bb0dd20724126823b107a10ec1f644ed8e760424001826505821cdc0e486e903ba1cf4272cac30e7d08c6306873e8047155c55540038eae10ec39d86970eaa008c17682e10e6e1cf4001873e8047192c39d802304621cf2011c73b0046028439b402380461cfa26cc2e9053e20f4197829306b5135613b86f689a700fc3cd448985b22932128c1b904a508f6511864f0ca612444408359065e1d1c3f589930eae1ed42f7885908c2186402d854f054609441db83bf047a1214244814689232a144c08880891f084c3ba41cf802e073a22fc23d0a99112e37e8367007e13ec345442197161f0a16ac2d510a1107e0df835a839f005400681ce881716fc2db824c839f139437f4021839e008214ec29d004100be0178020880b19ac0104139827200821efc7f1004104f609e8020878f201c010410d821a0082047c08f0041017e02f802087831fe40104097812e00821dcca510041042608480208763232401043a790360082124c24900410e6e3978020806b00d401043958c0200821c9c68900410e262488020870f117c01040d781ae00821bfc37f00410c8e4718020863f2d8c0104319963a008218bc8c700410c3e3d280208597202c01042c58ed2008202cc059004108ee11d8020848b09140104295852a0082149c293004108f611e8020857f159c01042a3914e0082128c251004101860308020854315cc010424d849a0082129c25300410a662b280208387070c01041c9839200820edc1db0041092e150802082030a8c010406790aa092c39885e910fa10ec21f8431104e217c03387cd05321ffc177819f020221fc3f38ab5125e1d4c0708b5e8533092c39888550bd210ec21f88270862217c03387cd0db221f2033c2e5146e20644a880670ffd09fe202808884e72464010426b8b3600820e5c1cb0041084e3f387b104261d4c0e9887d0bde2ad442a424b8886215202dc05b0041084e3d882130e62110c2f7885484271ec4107cbc9004107b6115822d00a601ea0ebc24b0041012e140838900a6149410c804b105d07063dc80290ec1068e2c0800081df183c380408d81821c5a01fc023007e0234077850d087610d40d181a98e9217bc39d41a383da0acc455830d05321ea43d381ed056617ac15c84cd0f5903be4ba84a900450236011843b00460234061c5e9073502364c9806f919a1eca01fc023007e14340f682b3110e241415c84cd0d0100fe2238023856622ac18681ed102625d4000857b000600fc16285f905660b2c40980230c7a128403784a1056617e4165892501ce0a32037c4f90e6500fe00182b311560c340f68813007e0234440826b0f69010e48f879c807f25d40f688130566000c455830d000215ec31c802391a6192c4004003856617e40f682cb10260c844ba80010a1a1834021803f020e01bc011830503ae030c4a5861b0aa614f42d686790d8e083c00d867f0d26070400181a9083e03ba011c2b30596038410589990c960a9c0cf802307821cea011c47b0192))) (q (ReplayFast.packedGroup 6 0x94c59f812887cf17a43d3843b00c50f9627d83fc85ff184c17f8a570c5d050e02d814287bb1234070870487b713ec2e3426d84da051a1ecc0c500e2106a1e8c27b165d0e36214816982d20e321e6c57b06750f2619a800f09ee0abc1c5405180a20fec1e3c05b014504fe26287e1030e020a095c2990701049e095812681b704ac06d4003827e000a0a1c1430005061e0c38002832f065c00143c18902000a1d6c47f00050e9e23a8002830b0614001405b80b6000a09dc13b000503460688002832b065400141918322000a05cc0b9000502fe05f8002818f031c00143a58906000a092c12500050e5631384ae8727189c32c43418c4e0d021c6c62709550e1e31384ac801f18dc00743738c76003a1a3c639001d0cee31e800e8673129400743378c96003a19ac535001d0cce2d1800e864f0cdc0074323866a003a18fc339001d0c7619d800e861715b400742eb8666003a107c59d001d07d62ca800e8117022c00741df8c6a003a0e1c649001d0046266801082af070c0ab41d38a3e1092015c02b0a39023e2a7808e812f1c9404b41b584262e6a0d8c1df0009007e00f8004830700143fa417388b211ec22a862082971ddc09cc0a90ebd03fe03181d2808301042a040df836a000a065c49f001d027e07f84a3084d01ee321800e80eb184c2f98ab7064e18b202cc2e1013e1582027c5f3149d012603a83b100b206c4129402f8876001626f800503060c2c42b400580921dac4288005001e0a9c320864710ae1f7444b83030aba15541888175005d012642881730e4e0c74027822f000a003c19180490f862f340018005001e1f7415380df0c8d012612584cd05d600a40a586f1009206c4115813903ca13ac40e404f82e61c9c18e8323000a003c1a185ab041e1f0c175814b0de21e9c15385e901961324457804f00f60c7a0a5c2eb038607d40a58b6d07610c8e3d382f1068d0c760b98727000a003c18e83230f850d1e0e5844e841f1e9c1078003025a2332191c7dd015229ca18ec2eb03fa22bc5968075009a0c8c1ca86f082a7054c470417394e605cc185c4f5108905ce1538005001e111c3234005800a29ca0aac4b307a100163ee83150c260c0c30e8459000a041c185800506860a9c31386150cae16ac3ee8303062a0d2418e817d02e61f041a3400586860a9c3ee86130606187431386150cae16ac18a85f3000a135c0aa430f8c8e003a157c4a1001d028613280a1019e10ec42840a185e61eb405085ef001e21441e18607055e099406388b900050abe3d6862904830c143f141e38556194c11841dd8f5a0ba40ee800f066617a448388731326000c16281e283bb1eb42f487ad0bde214431382e9000e21cc4c98003077206445cc80c7061e0e9c0e48241095e1b9c15781dd0b4906b62f985f70bf21eb4007885d035a1f22157c2af032a103c03a80770c2a1eb410f82e110621244505854f070e0edc1df848483c307840eb8af104a50676042899d01de27920a3c1470005013e027819d023105060a0800286d71274044421f85c2194c35286c3043d0d5e013854c867f17a4439406180c2000a112c22500050b7e3038ac4856311dc001429b88b211ec583800284df17e436942639282041c11e41158bde045211ec5ef011908ee3d983ad0f350456221883680c7193403184730749018e2f28063022a003c32685e7054e077c5c3406380c608ea0b5c1e50915018e32685630bd2179c08a85e50c4a08f415881bf04c60d7c137829b05be24941ed834102d60ecc1c5833f00c61e6219fc5630a66009c37c406380c614844f042df8c9a29bc153429b837e17a42f3829b155a249214dc5630c9a1894131835f04de045414d42dd89462522158c23d14910a6e1ed83d9068108f62f385e90f4e0aac32685630c4a098c1b185e910de08f40398431053617342e8854b0452102a14dc4b7079109be2cb850e84c721b425f865c847b0aac3e3423b87ba101a118c19f113104561c6864d0c4a09bc326823104c621b408a85e9047608f2137c23107fe170c326863b094a2212134c473144d098e14d89f6847b11f451342318c9a0e342f3823108fa0fd4391823d0dee2494130c443054d08c61c68409047609840e78015002e00341b283670462129425b864d071a08f420b88b70bce1d0c250842f121908f62ce82690b9908c611e864d047609842f38743001a005c00a8367039e18dc211859d04620ecc21788b6847b193411e42618c9a127c239823d898a1f8435e415b802e003400a81cf149a0d9c0ad423b8c9a165431b85630b2a19342528381094a158c32683ff0d52020a118c47308fa2432117c0670f6108960958224844727bc400421d876206c40eb421989c61d7a06ac0d50005047e15984990da21a1c33c811f0a861b6a103c443122907fe103800e83df0ebc35041938326000a086c1ef02b2088a064c45908ce106c062c0c90005003e00787b480e311ec001400f8bda003c1e6882a801f21d406288030bd222042f7885903fe003c0e48ac1000611ac3f582ef0219003e00787d100e217bc0ff810905de08bc3708219000606445f88140843322042f781ff05de216423587eb021b264c306819f07da04320ffc40310b106660cc8002801f0f9c3bc800f05bd01c622c8881072201c400181ff10fe2cec03541ff931a1cd417785ef1376) (q (ReplayFast.packedGroup 6 0x264c1208317033600143fd83c30e5a0bbc0c880c7058204240e486e70fc6015c0ee87c880af1f8c3b882c3086a2b0c42e828101e62484087834100ee015a120c3c30e5a18a40cd86070482264218bc3c30e5a00143fd8317071e0bbc1ac834503210c5e00281bf0ff5066e00287fb07861cb40e182ef0336109c20f419b85de066c18b442188160ffc20dc4c700ba1732206c35f09761732205c57b0002022a1d2c3a500c2051a194c32910a1101e0b187da80ab0d0429280548807109c1ac4185853e06140ca82c508790f0e2f7844310a10a4e1ad835d052621b2091c1a115b5027e04f812285af0c7c16b420385ca2cb40e68203136100162f7800485ab07d40954005800a0f0c16a832988d606a43f142d585aa0ca417283b90806101c0e486e701e2026a194c3290785101e1608403818e035416a432986521f221eac05b01050ede2f38182870f17cc186899d06ff1234262437784ce1e6a1b5c36b01190a4624b849513ca19ec2ae855905210dae48b85f5086e10c43d087a70e060fe403187b30c5e12341b5879d0536130c0b78bc503250dae0cf865301110d9621b843106ed0b6e19c8372840b109c10242d18bee17e401487ce857b0ce456f426d818e0b0212cc2af06e5088e44b855701521f32011c2eb05d216940cd8022840b022c0e1834683ff0edc242417385d60d1a09bc2eb066e0d8207ec70f05d202e40878147012a169202cc2eb00b1036641f8146811f023c06c87b281cb09b41ec40d98bce06c2047c5ef0361005e00680890b9a114c1c381de802b00342e484bd0b950036006805d06fd0036006854f08b2018c238844b002a194c1114015801a153c22c89ef002a0034238844b08a6018c4008017033e096202ec1370019005e006854f08b227bc238806303fd0056238800d0a9e1164031801513de215a00ac00d0a9e1164031844313de1cca006c063061e03f4006820f002e114c23883a7076600542058a80802b0c3c006820f01fa005c22983b308e201741fc879d002a0dac15387a908661c5a00bc00d00ba151c1ea8a26801b0c3c0bb830f05a20f5400682991219003614c800c802b21b419180e4801b018c07e830f07aa00342e28015144e0364072835e802b0f5453b854f144a289c0b98431011d003600b8015001a0d9416d86b281fb0a6407e83d5040a22dc229841a840b03f402e87a081fb03f41878263086e10fc393884d0306067c15780890b760ffc213833a83ff20a421f885682ef0abc00740fd88e20f5414c82db001a005c00a88b701fa0abc21140e58ca612e4206886c81b3087c22c854f00ba109410280d902ee018c217832313de03943e740d98ca6018c0ff8327084e0f8c06c4205869e0d441028327084e0c8c102805d0ca617bc1ea806305320af4168c453001d0af64e68017002a016c18c8129057a000a102c5ef07f2194c2a78459080e0dac4f7837e83ff27bc3bb417782ee194c012842100c607fc2a7845913de2afa0ffc4210806149c329805d07aa0b4410f820503fe112616d84f685a3108420185270b8a05dc329805d07aa018c1df83c9139a0d1c10282d108511086329805d07f213ec210440388060bbc329805d0a9e116403181bf0b9e12fc1ff835f084e27bc39984491051113e4a0843f0e41100e329805d080610860df85ce8807194c25f831682ef0a640bb438f85de163a0bbc21f07aa11c416d805d0a9e11640318403071e13dc293820480bb0f542a7845900c615ec2a3805d02ee0b84176842108e217fc52680010806022a210c5b9004a108402e817705de0b841a1857b089e110c2d380010e31108602e817705da0b842dd85470b7216dc2bd83d500c629dc220847101161d8c1b5840682ef01742bd806308420b9417885ef02ee2004220808b08970f2c0d8417780ba108417882e50a8e15ec1ea844f02ee0e9c51c8001149905de21085b90b760f542a78063139a114c2258889041e05da227c54f08b211d2225c305060e1f4a210c5470b720f5403181cf08e20e9c0128a810756102e2a7845911c909d6221815e80bb017410f85ef08160f2c13a85bb0b7a151c2dc85b707aa00940d8820f0dee10fc044845311ee22da205c05d04ea151c2dc83d5144a114c238840b004909d6031854707aa153c22c81cf08e20e9c13a88010c3e1f4a13ac8e5150101761e585bd0a8e16e42db83d50a9e116403185ab08961154105844f03ca09d421781cf08e2009421082d50bf20174540844308bf095c38d405d8af620044f7805d0115115622583cb0a8e16e42bd83d50a9e11640318455085e073c238802508420b5422f87611002000423ac9ef0115117e2bd844303621c4c282808a88ab15ec031858508aa083a225c5bd0b6e15ec2a7845900c6112c13a8585041e113c22ac9ef0881112e37b844a889f072c116444b8a1616ec2a385b907aa018c0448453147229dc51280a9124511063bb80010f9d10be43683ec885306641b14427864e0c8c04144258a620fe432988ca871f0c3c0ff838e88370c3c007440d841e0cea205c431138a1fda204c2eb06e5101e329802508b2018c2a789ef0dad100e4f78a76871f0b6c1c742058116070c10281bf13d5081604581c3004e0d1c007832308a6081400b82990a990ff622f83bc82d3164c0b487e487cf179c1f343fb85e606441b143f58006) (ReplayFast.packedGroup 6 0xc3c109843f0fde001428885570f3a072c030846b0416233c21887f703820ee430c82dd01ee17742ec83b103da079415c405d830600ec03587ff087e1fbc1fc82f700ba0a6416c8215144901ae0c18061000a10fc0c3806a8177031c46782c080c3060c01d843f0f3a060c3f783ab0416064c06388cf13e100ee030811900c22a3c0308761007602ec0adcbc1030502ee00280bb061e03a424740bb82b61d743ad843f0eca02ec218876c82b711ac183812d087e123c3b283f902de08041f486210a9e065c2e682af019607d4107807d149a1bdc20b83cf0d5d018603085ef02b600e403041cf839e1ec20adc0610bde056a0c0c46d0301056e0ad803b000a1e6c3718307166a2bfc383879b062206a4236878c80c3056c01d8183088601840a5830708d6110c30e82078c1a1c6a0ddc44301d2052a030c0610306056c01d81bb00f60c3c002820700ce03a4142821d01761f3c43c87e8843b00140748abe840f019c07486d6837701840c1815b007606ec10385e9045e1b5c0bb82af0af6083c045844113ea0ecc039421581961302103c285042a0abc1038b9506e508562f486d6840f17a414442038bd220a20ddc0050306056c01d830708d6145c074822f03760fe40b782010bea1334310854f07d20e042bd820f0dee139c4d8808307060e841e987ec8403022c50b83da83770c1c235843f111e1872074c30703750186002815b0076018403d87b300f603a41878183045e06ee21f806a80c300140ad803b03760abc10087b301fe05dc1b982770dee0182100c2af000a060c183846b087e1e84310806b0a9e065c11741cf80c61eca0ddc183035710c43d4419787f205bc1d9820f0701056e3ce815b123d062e0fa817682b71e742f7815a830f0c143e9416f80fe08720adc183174e00ea087c07b055e05dc26284d506e500ee087803b02331c4c103875a821f00ec002810f023208f40c1414b924a1cca08cc40f088624945408119023a05bc0c381970106095438d830306920d3418982830355046622181190e620c3c1d383ad039e07d40bb89fa8233103c2218925150204462ab83a8821f00ec3ce83ab0bde060a023c3290c4100ee0238a8f008e064c085818300760c3c08783f909960224112833905a9043e0318abe821717bc01c403b800a011c02185170326103c1178285007601ec1e086250a9e10641eb85e9144e032c51684c6807700143d980c7157e00ec0dc82c105ca1f3c2fc87e905760acc01f82c901c2164c36b4061855e02240bb83eb0af61c7a01dc0c70a2e064c14282150076046408882e501c21f3c2fc87e905762a32023c047030617bc04d80610f61026e0388193061e1abc0724061808e060c2f78200808f026c0c98005008e018408787830215043e18783f90112132c19c80cb075a00340ad81f50701042e30a81930eb6031c08581b905820b940a5875c8217031c49c81390eba0b9408582c104061b7a078c8b1028d0186023843f0ec9011e04d8193008e0c3c03083f909960224006833907d20e0410789b1078e020a030c463018e0c3c0c98061087e1ef43eb810b0c1a0c0c087861d063e11640784061887e13fa023c005081e026c30a8193045e155c19f8345018e011c0dc82c105ca01843db8ad9112901860c980c7008e06ec0de83910aae0a1428b85f9112e16d41f5836d08b2117423481470282130c03080cb02ca248c052818a86db0a142ab85b50b622be4304861906da177430582470cf21b2436e83f30b222c3c2a040478aae0a1428b804708b2225c2da83eb09860abc21887de868b103c1178201800a155c100809a867f00142ab843f112e1f5a127c5570403225c3cd40f187aa051a04dc76103261e7406385ef030603c43ff830f04020fe404d84cb01121ee4006833908160e02100c43f0fdd04162628111055e0412078c79d0bde060c0028557087e03c44ca861a81e3145c2ab879d018e026c3dc8a6b059a17e4194845d08d2185c07884cd0a0a093c2be87d881e31fbc10082af0fc9026e172809b07720b04078861086532be430c860906da182c3068662840b070c1f28204862f0b9c18b821b026d0c5e17582e7137e21b214ac05d09810a06174858e848303d4162423f852a0fa410ec3390765084615789f483bb0d8c0e4c35d035b0c9c162419b84360b9c1ac40b380e203141ec80e50232044c0a0839d0166059426141638fda1482087c34706e607d410783390106186c1f4805b0a9e0a8a072c071018a0392084c35f01e70ce416240cf861a28d40b1400b801608fc10e4005800a1eb2050c4c5091a053c065409584360fea03bc0cb08110016002833e80af0f8c45a4005800a10ec23c4005812a0f0c3968005019e0ca2002c0770076015c1e1872d000a1fec050877114220bbc16081b9012a067c43881ad042a09ec1b18359066e0c342f7860717c221442d6846b0c3101de1e1872d000a01dc3fd4095800a1fec1e1872d033e0bbc0638119000a1fec1e1872d033e0bbc0798359061a0d8c19b805701421dc450880c7058206e443881ad007602543e481a317c208442bd81e509e613dc1cc8536812b067c3a380950006051c1d389f281e7015c1e1872d000a1fec05087711422031c13d80f3007600143fd82ef15060b02079c0c700ef0bbc3b74017802e132a02bc0050ff60f0c396850b0fc6)))) (q (q (ReplayFast.packedGroup 6 0xa4a02ec3370033086c07b4017802e0174014842703420054193801905d60cdc03083ff098e00342e88123001a0c3410582ed041a08a43068305049a08d417d82b30f31018600b8029084e005419b806080db082c106860d0231018610980050246082c176820d060a08ea00bc05d0052109c0d08015064e006419182eb066e016c00b806107fe062c263800d054501860148337002a0c9c213805d0246068400c8005042614442ab806107d616bc2bd800e80c3016c26380a3075a089c12981d70a9215da00bc12305da006411881a1061a005c02d8019000a084c2ab871700c2186422c8143028e02c409483bf01560a8a030c5dd0c1a277456c405d8052109c19b8015024600a41578427034200541938019000a082c19b805d041a1834182894b0426005e1ff801680bb00a400a82ed084e068402c80710be1016602d81430a7e051a01ec18d06b9005600a803d00520cdc02c8373066e01b42134059855e10e4430403d802a00a419b803d00b2123c0df805d00f60cec107806080f700a419b8427034221aa02ec02900b2123c0df833700ba0d7c0658339066e21b425d820f070204ac244405d81960ce419b842703be0ffc1fb812b14990166014800500ba155c288833700f6016202ec0050052155c19b82eb0ebe183430d830500ba098202cc21901ed00f600a809b00b200a419b8409007901660148337002a026c01e805901d221b43d8820f010903a619b82eb0211021619b8172807b00a419b803d06e60cdc19c80cb058a0d7c43684bb010a1f34107838102560b6451c408581e60abc08a403d800a00a419b8327084e00f43e6806d07fe032c0ef83f7025628e201ec4270342021419382c5061a145c19b83430bf203a4210803d0fcd03a62fc830d0a2e041401ec2b314fe0c84147803d0f45026e002851700520cdc2ab809b05d6016403d80e901ed01ee19b807a813700142ab801500520cdc04d812d08860a9c2f780ec825b001428b8029066e01ec07b409b8136005208cc3051295026e0148427000a155c08383370136138c082806d80da098a082c2af08721f7a04dc0050aae145c014842703420cdc1a1805d054e047422c804680d70ba40cf806a802b0054014833701361c6402c871681ef06641af409b805203dc19b809b05260ba43cc409b85d61e6200ac015029600a407b87b280f30d7c16d82c4802b00a40028015013603dc38d83050c1a1c4c19b894b0e62102c0df807910da0c8c19d840d01960a6416c89ce80f306fc19b835f064e01e421340f7866e067c17781dc81371d6c0028015005203b404d80f3866e1ec4205834681370cdc1938427058a068404d40ed8aae03a6271879a81371ec420583ff07ee04ac20d80838196289a013cab50f3500561618029066e0d0c002819900ba005401385a7039210a2013c337004a06641a1808305260d7c17781bf0e36019c306802681070cdc012819906860c9c21382c508520bbc38d860d004e019c205807987fe0fdc095841b0196273a013c5170aae252c08e84590651005601482c300ba0014013875b00520b0c02e8199066e001403c80010af600541af80f306750056014805d03320cdc1938427058a016c1b182f5010608bc0b18014804f009c3ad408383320cdc21383230105009e0cc833700f2009c1af81bf0f61009e0cc82c3066e0c9c2138323058a016c1b182f501060e9c1d6822f053a102c1ff802702561122041c05b028e050c05c8165027d01e628b8199066e155c03c835f00f709ec16285b106720f3203cc5570a2e0cdc1a1830d084e0c8c04287a7008e01e422c82af027d01e62fc82cd0f361ea415980ed0c0901ae09b82c506721022030c86d06bd017601481990bde0cdc02e82f5006a06b41b1405d80e200a40cc8337018a03941ec84cb02820e74082403b825202ac129403185d20612014c0290bce00c4083823d005100c6014867500ba00ec030803106f501862f7802880631ecc02e80310076082c09683748063017401d8655005200ec002809b00c100a601d802900ba060c221892500d617a4018406b807600a4002818308862494035807b055e05dc1b982770af6107408c86b5010603dc15e82f107060ed40f8406b8052060c2188b68805301740c1803b000a065c01481c100f2084c53a81cb05c605bc0358843089d01e6014805d0306110c002803b032e07042d58a7503960b8c0b7806b0762020c0dd80df00b60e2412981d7017e02ac2a489cf075a04a40a14029800a00ec02e8197030603a420e80290f9e0b440bc87b303960bc421f882900a61fa4180807881d3065c0c181d5061e03a410941d5883a00a4157818304160754109824b03da10fc3de82570fad07b61fc82950f8d07560748182832f060c2218197061e084c0ea81110295075636b80e981d2061c12741978306065c21882d28383060c221814b0e32082c22f8443029616ac111871a832f060c0ea81970dad01e603c83d112e5065e0cb843f038203a410980d70862207a0e0c197060e11ac58a8213049610fc31087a10a9e1f1a0cbc18706aa1e620c3c1cb05e209b20b7c31d13f10466031807b055e043c0bb837308fa09dc1d1889f04fd03de157817706e609dc1d1833d02ce0a5a02ec0430f3a17bc02e406b83f20b5a030c3d904260da4156405d83060eac0c1803b00ba) (q (ReplayFast.packedGroup 6 0x92c2078379132e17bc00080050a0213342f986070f322b1c18d8be10af6161c2e5854f0c32136c008844d078a0dc202fc48f014e14c41fc80010136092c04c82c3013e017c2f787a900d202aa02fc48f0132026c053809f058614c41fc824b0fee01a402f879c80d300042f98607000a1334280807d073e0da447d84db0a9e15542ae85cb0af62f84274862b034a125403481c6813f02a40e5809e81530fe400080630f3a0a6c051c79b0146079c02740a78136026405385ef0f361e64054879c814f026c04c848f00c6029c02f800101561e72053c0a7000217cc0398423091a26742f780010f360c543ce40ab8d1e1e6a053c00102be17bc0028501099a00042f986070f521e6c051879d060605f45ad8a4f166a0a42051c79d0f362b9410b409b891e078c24785ef0e2e02bc2f787990002026c1bb87a881370004137879a8133123c0318bc2811710ec0c180010116181c08387a70106119c30e8093860a1f72045c48f08760f9c42b4089936e0e34211408783ee09ca03fc7b90cee1fda01ec2f3007901ee0cf8220807b064401e40578ca60bb41558428808f053c1ee892e801f05a43f282b108ae0502000c001088e003c023800500f60004043846700ae06a438d405788ce0bbc02b807f0115015e0e1805680ff10ec03f8b16810f000403d8047001e001404385170112155c049812f0aae081c30c409385de031c13681910372254c078805b048a100a044c0470002003c044808b8bde019a044c43b038617bc01240878002011c007843b0107020c389872701aa0992041c187122901fe1828b1480c306a43cd4047818201ec0078001000a011c38b804d00c2064422c846100fe1e9c02d80c5084e05041ac82c502c2044a030c061010e1ec2030c1c3037e0182023c717000201ec026804680bb02f406686f2808f001403d80470a2e000400782e914da06443cc805d0f62155c1958083037a021c22c846108ca1e9c062814102361e6c30682b3064202241b480c8811329ac26d8ab10bbe1efc33c86c10d8e1b7433e86a3051602dc11c86a7152e02b2043c55706fa1862041c5170aae0be40a2846106d203243d3405d801e064403d8001038606fc1af84270f36016c306807f0c3201742a7825080ff11642308147018a1e9a02ec00f032206fc0e1835f000a01ec02385170002082c17c843b0a9e1e9c062800f084e0c8c1a7807f00b60efc1514047808e1e6c03d8993000101364c9879a80530d841868427009a08ac0148116808f003c000804700ba021c0e1871703221d6c3d382cb018a00f421383a50802016c154405d8e2e07440074047800a01ec00783430002118402e8083010e070c2478557008d020e0e8871680bb003c00285010a2a017404187a0810f021c030821b0e25021e0308191039101ee000807b0bd217bc21d885680f700e403d4085866a13ca041c08b037e081203fc00f064e109c162805b07e901ee57d800080db038407385930f5101861ad8363032a109a02bc05706b606241ae4057864e015c213402981c200a201ec0c513e100a60f282ce802b17bc3cd400f802a179c0074015807a00545e1800e802b0054014800100da018203bc37506f5018601786750416018403b80798bde0dea03bc30702f60d345e3825b08ce264c56b8b010f82024c04384b5026a04cc21a80a70242274424d406d802a00040148005022201842338307162901860c3804986aa0dea01ec447000100a601e83b7081e00a45c3803d801e17bc3ad800f178600f42f7800e807b0054000800515ca1e6c0bf8b3516f62c0418881750f1900a60178000802f0b940dc88c1039a05ac596401589520002007c0010876060a000c0010052003c19b803d068d003e0008029066e109c0d0810106c5000600a802900020cdc00782af04b2109c00b87e0808b050c06e8146802f0cdc0078259084e0c9c18682af0bce0bcc17382ed04160f04239847d041a036c0938623009229b45c082b305920384513842b016a055c1b3400f866e0bcc17382ed001e00d443680170c4a0f5c20c808306e5005e19b804506760ccc030400f866e179c179892505ce0bb41058327084e0d44081800f041a036c00b87e105e60cdc2f382ed084e0d4400780db05ce0c9c0818473024e018420c8049016a055c1de4017884e0c9c18683370196077c09380170c4a0f5c20c83df128e243200bc623016a01241fe8060801f0f0402c87e0800300a400082e100520cdc00a82eb02e601dc2048017008a21b4312833307ae289a000c0150002003a022c337067212e40224001800200a40cf801680c311f4134401780520cdc03c4001802a0004007c5e905e9000601482ef002a018c19b834f06a2109c186879b002e1ad429b8799000205dc08780890132188c211813d00e613bc1e44001801e15ec1c58a6d05660b1c0f2875b000213c200bc2af002d017600285110369005e2f381ab054d005602e8029002a005c19b82490f65017602e8029002a0cdc091842680bb005c014801505da1eca00bc01500520c5c00b801500520cdc02e8213055601840c7836100fe083c19d84bb066e0aac2e6833b01960924095806c80c3005402e8213002e00a417682ab066e0184436820f06761034065829900db0b64513406180520bb417983370069017600b801500520cdc002805d00da) (ReplayFast.packedGroup 6 0xdbc20a8411099e1efc05683af0d8e290c35086990cf608e40198039127207ca038c0010c0e06e413682e50f720c8432d81490a8607bc11c4063808600940068001002206c43ce80c7000a005c2aa85570c0e17cc00e86330fa610c403f83211586000432d814f08a2013e00088130cb60d4c0a440438002003413a4017801a000400881b10085003600880250332013c0068067002e00040d880630f6206fc32980311012196c0a7857b091a106c1fc846280cf0bbc1f6806680c71e6c28487e6801b013c00b8001003a00940cc85f300220474117800d037e194c07b830d17c215ec2e683f9089d013e00b8001000a007401281990022155c4f78459023a001400e8001002e155c4f7845900a600940cc804f00ba118c030c81903550176063814700b61692027c001002206c4012801d000a145c00b86070c66155c2f9894b14d627bc22e804f00a60b34030879900ba24bc07587a9008e118a030c001004a001400b855713de0bbc13681b908260512027cb7d0002001434f82370cc900e6497832514860bfa00bc01d00e200040128199002e19441e080310bd21e643cd837f029d005e00280010a2e1ecc3f482ef018e09b400b87cf125e0384089401d803a000400881b100721e7200ec039003a013c24780af0eb5013e00e80390eb6000401281990072066c3cd80cf08c5007601281990072007424781bf0ca60d8c0e8808c803b00e43ad804f000a01842ab8511000227bc234845d0c0e252c0128199007200440d887170f32007421f82f306121e844d98296809f00140308557000227bc234845d007200142ab85110002181c4a58025002206c43cc801d009e0c22030c001007200440d8806100e1013e2f980628073000401c8025002206c43b0818704e900e60128039091e142c02b809a8077086c13281cb033602fc3a3833100b600ec0a14039807200142ab80250332000400881b113de116402788cf018e02ec0a088110dbd013e0008011036200e4027843f08861c4c390805f080d013e0008011036200e430385f3000a252c01285110aae27bc22e8469003a0c2402782ed0b4e1d74031c26714fe24bc0a7865b01c6047a027c04f0485007600280010d561ab43488665099e1544558857f0a8a00740d3404f800210fc22187130e361c8410d81cb00be204c29289c28073018c0384025809e00443d38001009e004403d88570c0e00e400280250ca62154049894a80f700e4008804f00d31944153404f80720014008800100d2026404b807b08d6013c03381bf0ca6087c4f7854f08861c6422783f90b9a17442bd850509f5013e027807a812f01a403d846b013200e4000800513de153c2ab848f0ca6025c04dc4430e25025e0e5821b05da092404b83628133009c03dc06900e3110c0a5406980720044034850b00ce013c01c80690bd20044285806700e210fc101807b0dad02065ba824106b101ee00088190f9e068c02387e880e3000403480110072142c033800507de018e2f482ef033e0004031877704ca072c1658a21167210fc414829702ce0d02034c02700d101b62bd838080d301a401c80010f66194407f84d90f32068c21f87a10862194426c879900021ea4023879a80d3009c01c8001002206c40304063833e001c17487770ca20a7a030c19f0eb61ecc46d823280bb000400287d90cbe03bc52282870659013e00083ef000900e6000801103621e7400080110362247c000801103622e9c0c1401180d200e40088071009e17bc3d8805d0002018430a806307f2028a027c0390bde017404f800500ba018420780390002057c59a804f0f35018601c89968023017400880390002001403085ef0f3a22240c0855504fa1c1c57f800500021e342c48171178901a6000805d0c0e001401c809f12950186183899680bb027401cc0390216017400880050a2e000401c823d033e01c406280b302160ba42f786070282046c1ec836900c61d9c2ab8b890f321e6c5358ab1037206f417e8813029226a40f28235014a06dc3794039821600e42f787b100d2116403040698ca608f40cf8001070e020201cc039000901760008071033217bc3d881bf0ca60e1c1af4053800a145c0008581127206cc5a84011978200440008005013201a402980a70002026c029c19f05e627c4029807b0002001402e808711b209ca034c00100d20044002806d014f155c444809f8bde2aa43cd406d8002026c034c3430022042c03685ef05ce01a2036c10b0132004400083430bde1c5c3cd8799125e017c036409d8002026e04789108133004411e800500c600e62f780390aae0004444807d860a1e6a03bc303002901a600280010aae181c3ce89ef12961e6c22c83050332066c18687471426016c02c81fd028e09c4261809d04e5017e00280010be614442ab8607099a16045ac810d148d013e00080050606225c18a804f1482269c2ae8155069100465e0801100be123c04c809b00d2035c03b406981ae1e7202fc05f0022026403485ef013e01f405380010c0e0dec3d4831b06d501f604f807d014f0004330837a813f0c1c031407d800217cc0398423091a267418d879880d3026c4cb40638326039202fc0110bde0b0c04d837b132d004604c80010136123c031815f014e017c00880690bde05440af406980021fdc3dc82670fa5004629883f90722))) (q (ReplayFast.packedGroup 6 0x2e00780090016023400c800503061e740178463007a06aa00cc08d0016008c00c80050f4e1ecc235807d134d00660468019006e002a00cc08d00161ecc00c80270f620ba40c8801b0f52181c00287a70be62a643cd8131006a0d64186819d0e8d006e07c87af1686006c08940278ca600c200cc5f3004e00143d387b3011a002c3038a0b0a9e00b43d98607000a1e9c0c882e9006610b40ae87a901f206fc00c8359009e1d1c19786f300b602e405a812501fa07fc151403785d606441748359006b04042d24027811a002c00287a700c20234013800a805b0e540184027800a1e9c37d842d0f51002e007800a803b012c177826c801700240054019800a00cc0df80130039002e00580050f4e009c3d94015804e1e9a005c01500161e643d98019072d006e05c86f28033010c0cc8337003213140cc833706720164162842701ed00661d383ad007e289c19a8357006d005602387a1000a0eea006c65307f206fc00985d080170144021800d066e0254006801900860cdc01c80df000a086c0268035005a0c9c21380150036016c0eb800b0af20e9c022401f95ca007a006c03b001a1e6200cc01900a31e743cc83550f65006602180470072037c19b821b0032014421340478f321e6c00287a70862011c3d44039861600e2021c00900a500b6002804d043600b40214053800a2bea00ec01d005b00b4129403983f600e201bc3c9006e0212008c0110425000e001836480030714000404f83b60002026c27900010086010800080970764000404384d60002020c513000100fe2028000807b074c000403b8a46000201cc751000100de28f8000806700dc0004025800619ca00ec2a50001006e15f8000802f14ac000401585420002009c3cb000100462968000801f1794000400d80ca1e6a004c5ed000100162f580008007135c000c01100061e9c2f480110006215c000800d0022264c3ee40038bce003400085ef009a1eca000c0110006060c2f38003002600440c18017000201dc0024001802e000c00482c30022060c00780170002003422380fa800b0034000800504fa05fc56a87aa801f01e400a40098022000c0c185e7003600140078501099a00040018013001a00440c1800902be27bc57380c88037001400785010006004c0068011030615542ae801b09522e1400081eb001a001418d8a2f16e2124c02080d280370004001800902be004c0028557091e153c00683930be6005400b818704961e6418d8be10af6172429884450f41005e00180111331003e00080030026003400881830952003c4f785ef0f320c6c2588882801f0034001800f09520004009868f0f6e00142ae85550aae00042f9800d0a2e0c6c5f0898915661afc360824703d2097c15b801b035d003e0078001000600240af80010006004c303800d0be600140088183002a061c3ce8799063610d43d4804b029a27bc22d846501922b1c1b484b317c2134412e834a801f000c0098001001a0e4c0028557001e123a00ac0110006056a009c001011e2002007c00f088a0032007c0030a9e003c3b081390eb9003e00085f30022000c0c1800d073615ec16f8b6b091a17bc3d487e50f41000e0018009888e0032001c01500220074007800d000200c40c882e9000e005c06283950bde06fc1ac832f0e8e0cc402d814700060ac409480090026078200bc00f032200c41748001002200e4006400f801e005600885e70065003e0088015001e020c38b400f802a1c64007803f0e35005600780250022003400a8083086a03140c8800d00021d6c3d4803d00e6022406c4015801e00940078017007e0052012c0110e4e1f0c012803f0fb9003e00880c3001e00ec33a800d000200c40c882e9000e03142f78395037e0d6419787470662016c0a380030562255409487af167e0c6201dc00f002200340008727006206441748039872a06fc1ac874700b61fb4222881c801f003c2f3800f002200ce3d380110c2a2332007c011001e020c38b800f0022020c0068435004a03140c8800d00021d6c0e887a9012a0e542cf883a804b004400680010ed6022c04a85ab0729003e008800f003b19d4393400f802201bc0c88025000a0d0c008800d000200743e188090f8a03142ab800f13de116406c401d83220034000801d018a11142f787a1001e1ea200ec005001a000430381910a2e17cc00887a7054e0bbc1ca826d0b5606fc0dc83590fba0c3403a865b003a24ba012c435001900764c48153009e150c0a440178f320bbc121401188760036008800d0fba007400280170a2e0094008800d03060664000803310ae1e9c177850b00ce09b427a81b913de014c2a88459130a017423787c3089a053a019c01d004a00440068183033219441e083e100620f5c20c87c301421d0a00ec017004a004400681830332000400e8857023a116415389ef0ca613d200ec18303320f0408e4017802200343b58025179e004400687a7002200343b5801d002e215c0c1821b004a066400081b100ae099417681cb10aa02fc068835900be27bc37881f708b2021c59c822d0076015200ec00d0022005c42b818309ea194c1534017802200340348182801b000400b80250086064c006801d002206c403189ef08b21e74063814102361f4c00280010be6145c4f7879d08ba29ac303863300e201d427084dd140a) (q (ReplayFast.packedGroup 4 0xbc117800d0016008c1878013047e0102005c023001601cc008802b039e1e843d483850002002c2fa8ad30f360fc4306802480230844011400d800a007a003c05300061e641aa81ce80071e74004805300060234003833700d5001e029808d0006006400587990bea086c026879b05660bcc0cf83370051000e0298003011a001c00581cf0b02082c2fa800d00e6003c41484410fd2184c21b862b051a12344fa4007811a000c02980070c0e00343d0879b002a0c1421b8010802b002c105801514260c3400d40078016181c2fa87b1037e005c14080130ca60c3419887470c5a0ffc0364003800e0074083800b001a01cc001401d801a001c20e88048023002c30385810bea2f845238aff0aa614f40ac82b4800f1ea4003800b001e1ecc303800d00e627f452340078eb6023400380108037064417480808023004417982130556002c009804d049a08241164015802a002a006c00f001200343d940158eb6068c3cc400d8012001400a8023003a1ecc005804300460084286800d0036206401883370c0e002c018833705d206643d887a90b020dac1868a4706b2123413d82c50b6603d41f5811302da04ec261401b8036008a010c0210eb5008e004808c802f082c00c400d802e003200dc0210031000600480008033002c3cc84d30eb5) (ReplayFast.packedGroup 1 0x24007800b00061ea42188000800700040028023000600bc0038091055e271400c400b80461ecc0248002800f003c00280070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h3 h22 h26 h28 h33 h44 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4077,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,Z2058,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z331 71),Z4167,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1191,Z2371,Z3425⟩,⟨Z540,Z1503,(R u60 Z2649 60),Z3922⟩,⟨Z780,Z1763,Z2811,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1004,Z2188,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z369 71),Z1221,Z2414,Z3524⟩,⟨(R Z625 u5 5),Z1564,Z2676,Z3948⟩,⟨Z804,(R Z1866 u108 108),Z2845,(R Z4022 u26 26)⟩⟩,⟨⟨⟨Z160,Z4124,Z160,Z160⟩,Z1106,(R u44 Z2238 44),Z3292⟩,⟨Z473,(R (R Z1335 u89 89) u94 94),(R Z2482 u108 108),Z3665⟩,⟨(R Z701 u94 94),(R Z1605 u93 93),(R u37 Z2712 37),Z3965⟩,⟨(R (R Z889 u22 22) u26 26),(R u101 (R Z1904 u69 69) 101),Z2894,Z4040⟩⟩,⟨⟨⟨Z293,Z4145,Z293,Z293⟩,(R u7 Z1146 7),Z2341,Z3321⟩,⟨Z493,Z1421,(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨(R u71 Z742 71),Z1657,(R Z2777 u22 22),Z3984⟩,⟨Z914,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57),(R Z4058 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4086,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨(R u7 Z339 7),Z1202,Z2380,Z3445⟩,⟨Z573,(R (R Z1521 u22 22) u26 26),Z2654,Z3930⟩,⟨Z790,Z1799,Z2821,(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1011,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3225⟩,⟨(R u1 Z398 1),Z1225,Z2421,Z3598⟩,⟨(R (R Z651 u69 69) u93 93),Z1569,Z2683,Z3952⟩,⟨(R u1 Z821 1),(R u37 Z1873 37),Z2856,(R Z4026 u26 26)⟩⟩,⟨⟨⟨Z181,Z4130,Z181,Z181⟩,Z1121,(R u60 (R u44 Z2243 44) 60),Z3299⟩,⟨Z479,(R (R Z1364 u28 28) u155 155),(R Z2486 u108 108),Z3690⟩,⟨Z705,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u101 Z2736 101),Z3971⟩,⟨Z895,(R u101 Z1932 101),Z2907,Z4044⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4149,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),Z2346,Z3327⟩,⟨Z505,Z1426,(R Z2616 u179 179),Z3866⟩,⟨(R u71 Z749 71),Z1712,Z2788,Z3989⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),(R u122 (R u121 Z2979 121) 122),(R Z4063 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z994 u28 28) u148 148),Z2122,(R u57 Z3117 57)⟩,⟨(R u7 Z343 7),Z1209,Z2388,Z3491⟩,⟨(R Z594 u108 108),Z1555,(R u60 Z2658 60),Z3939⟩,⟨Z796,Z1818,Z2832,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,Z1021,(R u60 (R u44 Z2226 44) 60),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z418 65),Z1231,(R u44 Z2436 44),Z3613⟩,⟨Z668,Z1585,Z2692,Z3956⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),(R (R Z2881 u64 64) u184 184),(R Z4030 u26 26)⟩⟩,⟨⟨⟨Z186,Z4134,Z186,Z186⟩,(R Z1126 u94 94),(R u37 Z2291 37),Z3306⟩,⟨Z483,Z1372,(R u57 Z2497 57),Z3752⟩,⟨(R u7 Z714 7),Z1638,Z2754,Z3975⟩,⟨Z904,(R u101 Z1937 101),Z2911,Z4049⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4154,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1171 71),Z2356,Z3382⟩,⟨Z522,Z1434,(R (R Z2641 u113 113) u123 123),Z3900⟩,⟨Z761,(R Z1734 u33 33),Z2795,Z3993⟩,⟨(R Z940 u3 3),Z2031,(R (R u122 Z2998 122) u124 124),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4103,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,Z2161,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z364 71),Z1215,Z2404,Z3505⟩,⟨(R Z598 u108 108),Z1559,(R u60 Z2665 60),Z3943⟩,⟨Z800,Z1854,Z2837,(R Z4017 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1046 u5 5) u22 22),(R u60 (R u44 Z2233 44) 60),(R (R Z3259 u123 123) u125 125)⟩,⟨Z467,(R u57 Z1253 57),Z2465,Z3645⟩,⟨Z683,Z1597,Z2700,(R Z3961 u22 22)⟩,⟨Z864,(R u101 Z1895 101),Z2887,Z4035⟩⟩,⟨⟨⟨Z285,Z4139,Z285,Z285⟩,(R u7 Z1135 7),Z2329,(R Z3313 u124 124)⟩,⟨Z488,(R (R Z1390 u89 89) u123 123),Z2548,Z3810⟩,⟨(R u7 Z725 7),(R Z1653 u94 94),Z2765,(R Z3980 u22 22)⟩,⟨Z908,Z1958,(R u57 Z2923 57),(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4160,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1177,Z2366,Z3388⟩,⟨Z529,Z1449,(R Z2645 u123 123),(R Z3908 u93 93)⟩,⟨Z772,Z1753,Z2804,Z3998⟩,⟨Z948,Z2054,(R u60 (R u57 Z3003 57) 60),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4078,(R u1 Z15 1),(R u1 Z15 1)⟩,Z961,Z2059,(R u57 Z3014 57)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1199,Z2373,Z3427⟩,⟨Z544,Z1504,Z2650,Z3924⟩,⟨Z785,Z1765,Z2813,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4108,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1008,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u122 Z3201 122)⟩,⟨Z386,Z1222,Z2415,Z3525⟩,⟨Z626,Z1565,Z2677,Z3949⟩,⟨Z811,(R Z1868 u108 108),Z2847,(R Z4023 u26 26)⟩⟩,⟨⟨⟨Z161,Z4125,Z161,Z161⟩,Z1108,(R u60 (R u44 Z2239 44) 60),Z3293⟩,⟨Z476,Z1341,(R Z2483 u108 108),Z3666⟩,⟨(R Z702 u94 94),Z1606,(R u37 Z2716 37),Z3967⟩,⟨Z891,(R u37 Z1906 37),Z2896,Z4041⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4146,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1148 7),Z2342,Z3322⟩,⟨Z496,Z1422,(R Z2590 u113 113),Z3824⟩,⟨(R u71 Z745 71),(R Z1658 u94 94),Z2781,Z3986⟩,⟨Z916,(R u101 (R u71 Z1988 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨(R u7 Z340 7),(R Z1203 u22 22),Z2381,Z3449⟩,⟨Z577,(R (R Z1525 u22 22) u26 26),(R u60 Z2655 60),Z3932⟩,⟨Z791,Z1813,Z2824,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4113,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,(R (R Z2222 u105 105) u123 123),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z402 1),Z1226,Z2432,Z3601⟩,⟨Z652,Z1571,Z2685,Z3953⟩,⟨(R u1 Z823 1),(R u37 Z1879 37),Z2859,(R Z4027 u26 26)⟩⟩,⟨⟨⟨Z182,Z4131,Z182,Z182⟩,(R Z1123 u94 94),Z2276,Z3300⟩,⟨Z480,(R (R Z1365 u28 28) u155 155),(R Z2487 u108 108),Z3696⟩,⟨(R u7 Z707 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 Z2742 101),Z3972⟩,⟨Z901,(R u101 Z1933 101),Z2908,Z4045⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4151,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1165 71),Z2348,Z3328⟩,⟨Z509,Z1428,(R Z2618 u179 179),Z3868⟩,⟨(R u71 Z751 71),Z1726,Z2792,Z3990⟩,⟨Z924,Z2011,(R u122 (R u121 Z2980 121) 122),(R Z4064 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z995 u28 28) u148 148),(R u44 Z2128 44),(R u57 Z3118 57)⟩,⟨(R u7 Z344 7),Z1210,Z2392,Z3496⟩,⟨(R Z595 u108 108),Z1556,Z2660,Z3940⟩,⟨Z797,Z1825,Z2833,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4117,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,(R u44 Z2227 44),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u57 Z1248 57),Z2439,Z3632⟩,⟨(R Z676 u142 142),Z1586,(R Z2694 u124 124),Z3958⟩,⟨(R u65 Z843 65),(R u101 Z1890 101),(R (R Z2884 u64 64) u184 184),(R Z4032 u26 26)⟩⟩,⟨⟨⟨Z187,Z4135,Z187,Z187⟩,(R Z1128 u94 94),(R u101 Z2304 101),Z3310⟩,⟨Z484,Z1384,(R u57 Z2499 57),Z3754⟩,⟨(R u7 Z716 7),Z1639,Z2755,Z3976⟩,⟨Z905,(R u101 Z1938 101),(R u57 Z2919 57),(R Z4050 u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4156,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),Z2358,Z3384⟩,⟨Z523,Z1437,(R (R Z2642 u113 113) u123 123),(R Z3902 u22 22)⟩,⟨Z764,(R Z1735 u33 33),Z2798,Z3994⟩,⟨(R Z943 u3 3),Z2033,(R u60 (R u57 Z3000 57) 60),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1000,(R (R Z2165 u105 105) u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z365 71),Z1217,Z2408,Z3506⟩,⟨Z599,Z1560,Z2666,(R Z3944 u93 93)⟩,⟨Z801,Z1856,Z2839,(R (R Z4018 u26 26) u93 93)⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,Z1050,(R u60 (R u44 Z2235 44) 60),(R (R Z3260 u123 123) u125 125)⟩,⟨Z469,(R u57 Z1254 57),Z2470,Z3651⟩,⟨Z685,Z1598,(R u37 Z2703 37),(R Z3962 u26 26)⟩,⟨Z868,(R u101 Z1896 101),Z2888,Z4037⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,(R u7 Z1137 7),Z2332,(R Z3316 u124 124)⟩,⟨Z489,(R (R Z1391 u89 89) u123 123),(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨(R u71 Z733 71),(R Z1654 u94 94),Z2767,(R Z3981 u26 26)⟩,⟨Z909,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57),(R Z4055 u93 93)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4161,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,Z2368,Z3390⟩,⟨Z531,(R Z1469 u157 157),(R (R Z2646 u113 113) u123 123),Z3910⟩,⟨Z774,Z1754,Z2806,(R (R Z3999 u22 22) u26 26)⟩,⟨Z950,Z2055,(R u57 Z3010 57),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4080,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z964,Z2060,(R u57 Z3015 57)⟩,⟨Z334,Z1200,Z2376,Z3430⟩,⟨Z545,Z1510,Z2651,Z3926⟩,⟨Z787,Z1773,Z2815,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4109,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1009,(R (R Z2218 u105 105) u108 108),(R (R Z3208 u94 94) u125 125)⟩,⟨Z387,Z1223,Z2418,Z3545⟩,⟨Z632,Z1566,Z2679,Z3950⟩,⟨(R u1 Z814 1),(R Z1869 u108 108),Z2850,(R Z4024 u26 26)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4128,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1114,(R u60 (R u44 Z2240 44) 60),Z3294⟩,⟨Z477,(R (R Z1362 u28 28) u155 155),(R Z2484 u108 108),Z3668⟩,⟨(R Z703 u94 94),Z1608,(R Z2722 u181 181),Z3968⟩,⟨Z892,(R u37 Z1910 37),Z2898,Z4042⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4147,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1149 7),Z2343,Z3324⟩,⟨Z499,Z1423,Z2594,Z3825⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1692 65) 101),Z2783,Z3987⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),(R u122 (R u121 Z2977 121) 122),(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨(R u7 Z341 7),(R Z1205 u22 22),Z2382,Z3469⟩,⟨Z583,Z1553,(R u60 Z2656 60),Z3936⟩,⟨Z794,Z1814,Z2829,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1018,(R u44 Z2224 44),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z410 u137 137),Z1227,Z2434,Z3602⟩,⟨Z656,Z1572,Z2686,Z3954⟩,⟨(R u1 Z827 1),(R u37 Z1880 37),Z2863,(R Z4028 u26 26)⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,(R Z1124 u94 94),(R u37 Z2278 37),Z3304⟩,⟨Z481,(R (R Z1366 u28 28) u155 155),(R u57 Z2490 57),Z3746⟩,⟨(R u7 Z710 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2748 u113 113) u125 125),Z3973⟩,⟨Z902,(R u101 Z1935 101),Z2909,Z4046⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4152,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1167 71),Z2349,Z3353⟩,⟨Z512,Z1431,(R Z2619 u179 179),Z3896⟩,⟨Z754,Z1729,Z2793,Z3991⟩,⟨Z926,Z2025,(R u122 (R u121 Z2981 121) 122),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z996 u28 28) u148 148),Z2135,Z3158⟩,⟨(R u71 Z361 71),Z1212,Z2394,Z3500⟩,⟨(R Z596 u108 108),Z1557,(R u60 Z2661 60),(R Z3941 u22 22)⟩,⟨Z798,(R u44 Z1827 44),Z2834,(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u60 (R u44 Z2229 44) 60),Z3257⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1250 57),(R (R Z2459 u64 64) u176 176),Z3635⟩,⟨(R Z678 u142 142),Z1588,(R Z2697 u124 124),Z3959⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),(R (R Z2885 u64 64) u184 184),(R Z4033 u26 26)⟩⟩,⟨⟨⟨Z189,Z4136,Z189,Z189⟩,Z1129,(R u101 Z2311 101),(R Z3311 u124 124)⟩,⟨Z485,(R Z1388 u89 89),(R u57 Z2503 57),Z3756⟩,⟨(R u7 Z722 7),Z1641,Z2758,Z3978⟩,⟨Z906,(R u101 Z1939 101),(R u57 Z2920 57),(R Z4052 u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4157,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),Z2359,Z3385⟩,⟨Z525,(R Z1444 u124 124),(R Z2643 u113 113),(R Z3904 u26 26)⟩,⟨Z768,Z1749,Z2799,Z3995⟩,⟨Z945,Z2051,(R u60 (R u57 Z3001 57) 60),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4105,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),Z1219,Z2409,Z3519⟩,⟨Z611,Z1562,(R u60 Z2667 60),Z3945⟩,⟨Z802,Z1857,Z2841,(R Z4019 u26 26)⟩⟩,⟨⟨⟨Z155,Z4122,Z155,Z155⟩,Z1056,(R u44 Z2236 44),(R Z3262 u123 123)⟩,⟨Z470,Z1328,Z2475,Z3661⟩,⟨Z689,(R Z1600 u93 93),(R u37 Z2706 37),Z3963⟩,⟨Z880,(R u101 Z1899 101),Z2889,Z4038⟩⟩,⟨⟨⟨Z289,Z4141,Z289,Z289⟩,(R u7 Z1139 7),Z2335,Z3318⟩,⟨Z490,(R Z1392 u123 123),(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨(R u71 Z736 71),(R Z1655 u94 94),Z2770,Z3982⟩,⟨Z912,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57),(R Z4056 u93 93)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4163,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1187,Z2369,Z3415⟩,⟨Z535,(R Z1470 u157 157),Z2647,Z3916⟩,⟨Z775,Z1760,Z2807,(R Z4000 u22 22)⟩,⟨Z952,Z2056,(R u57 Z3011 57),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,Z2061,(R u57 Z3106 57)⟩,⟨(R u7 Z337 7),Z1201,Z2378,Z3443⟩,⟨Z546,Z1516,(R u60 Z2652 60),Z3928⟩,⟨Z788,(R (R Z1787 u3 3) u33 33),Z2817,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4110,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1010,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3211⟩,⟨(R u1 Z392 1),Z1224,Z2420,Z3548⟩,⟨(R (R Z649 u69 69) u93 93),Z1568,Z2680,Z3951⟩,⟨(R u1 Z817 1),(R Z1870 u108 108),Z2853,(R Z4025 u26 26)⟩⟩,⟨⟨⟨Z179,Z4129,Z179,Z179⟩,Z1115,(R u60 (R u44 Z2242 44) 60),Z3298⟩,⟨Z478,(R (R Z1363 u28 28) u155 155),Z2485,Z3670⟩,⟨(R Z704 u94 94),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 Z2729 101),Z3970⟩,⟨Z894,(R u37 Z1913 37),Z2906,Z4043⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1161 71),Z2345,Z3325⟩,⟨Z503,Z1425,(R Z2615 u179 179),Z3854⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1698 65) 101),Z2786,Z3988⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),(R u122 (R u121 Z2978 121) 122),(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z992 u28 28) u148 148),Z2117,(R u57 Z3116 57)⟩,⟨(R u7 Z342 7),(R Z1206 u22 22),Z2385,Z3472⟩,⟨Z593,Z1554,Z2657,Z3938⟩,⟨Z795,Z1817,Z2830,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,(R u44 Z2225 44),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z415 65),Z1228,Z2435,Z3604⟩,⟨Z664,Z1584,Z2689,Z3955⟩,⟨(R Z833 u145 145),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z2880 u64 64) u184 184),(R Z4029 u26 26)⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,Z1125,(R u37 Z2285 37),Z3305⟩,⟨Z482,(R Z1367 u155 155),(R u57 Z2493 57),Z3750⟩,⟨(R u7 Z713 7),Z1637,Z2753,Z3974⟩,⟨Z903,(R u101 Z1936 101),Z2910,Z4048⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4153,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1169 71),Z2351,Z3359⟩,⟨(R Z515 u3 3),Z1432,Z2639,Z3898⟩,⟨Z758,Z1732,Z2794,Z3992⟩,⟨(R Z938 u3 3),Z2030,(R u122 (R u121 Z2982 121) 122),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4102,(R u65 Z33 65),(R u65 Z33 65)⟩,Z997,(R (R Z2142 u58 58) u170 170),Z3168⟩,⟨(R u71 Z362 71),Z1213,Z2401,Z3501⟩,⟨(R Z597 u108 108),Z1558,(R u60 Z2662 60),(R Z3942 u26 26)⟩,⟨Z799,Z1848,Z2836,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1044 u5 5) u22 22),(R u60 (R u44 Z2231 44) 60),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z466 u26 26),(R u57 Z1251 57),Z2463,Z3644⟩,⟨Z679,Z1589,(R Z2699 u124 124),Z3960⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1892 101),Z2886,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z190,Z4138,Z190,Z190⟩,(R u7 Z1132 7),(R u101 Z2317 101),(R Z3312 u124 124)⟩,⟨Z486,(R (R Z1389 u89 89) u123 123),Z2541,Z3757⟩,⟨(R u7 Z723 7),Z1642,Z2764,Z3979⟩,⟨Z907,(R u101 Z1940 101),(R u57 Z2922 57),(R Z4053 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4158,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2362,Z3386⟩,⟨Z526,Z1448,(R (R Z2644 u113 113) u123 123),Z3906⟩,⟨Z770,Z1752,Z2800,Z3997⟩,⟨Z947,Z2053,(R u60 (R u57 Z3002 57) 60),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1002,Z2185,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z368 71),Z1220,Z2411,Z3522⟩,⟨(R Z621 u5 5),Z1563,Z2674,Z3947⟩,⟨Z803,(R Z1865 u108 108),Z2843,(R Z4021 u26 26)⟩⟩,⟨⟨⟨Z158,Z4123,Z158,Z158⟩,(R (R Z1075 u69 69) u93 93),(R u60 (R u44 Z2237 44) 60),(R (R Z3263 u123 123) u125 125)⟩,⟨Z472,(R u122 Z1334 122),Z2476,Z3663⟩,⟨(R Z699 u94 94),(R Z1603 u93 93),(R u37 Z2710 37),(R Z3964 u93 93)⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1901 101),Z2892,Z4039⟩⟩,⟨⟨⟨Z290,Z4143,Z290,Z290⟩,(R u7 Z1145 7),Z2339,Z3319⟩,⟨Z492,(R (R Z1393 u89 89) u123 123),(R (R Z2565 u58 58) u178 178),Z3822⟩,⟨(R u71 Z739 71),(R Z1656 u94 94),(R Z2776 u22 22),(R Z3983 u93 93)⟩,⟨Z913,(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57),(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4164,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1189,Z2370,Z3424⟩,⟨Z538,(R Z1473 u157 157),Z2648,Z3920⟩,⟨Z778,Z1761,Z2808,(R (R Z4001 u22 22) u93 93)⟩,⟨Z954,Z2057,(R u57 Z3012 57),Z4075⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
