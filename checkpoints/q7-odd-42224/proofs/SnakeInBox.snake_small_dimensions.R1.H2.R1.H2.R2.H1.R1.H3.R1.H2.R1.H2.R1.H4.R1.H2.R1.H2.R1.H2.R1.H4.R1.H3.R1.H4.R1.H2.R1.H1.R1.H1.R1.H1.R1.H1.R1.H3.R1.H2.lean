import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1724043 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 29139809902597) (lf 16912449603) (lf 29139809902597) (lf 29139809902597)) (lf 1859779) (lf 59930430971941)) (node (node (lf 385055) (lf 3309933) (lf 385055) (lf 385055)) (lf 3288703013) (lf 1925339) (lf 68726792429613)) (node (node (lf 117108525670533) (lf 17046757502) (lf 117108525670533) (lf 117108525670533)) (lf 3959840803) (lf 990910679573217428) (lf 1728691)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (lf 8389091357) (lf 123709890928797) (lf 3449251))) (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 15301640271) (lf 125906229502117) (lf 125906229502117)) (lf 125907571875973) (lf 108203214755541699262988326)) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (lf 1062946280693858444) (lf 15906611405) (lf 139104127590605)) (node (node (lf 10671546515) (lf 126454038577176) (lf 10671546515) (lf 10671546515)) (lf 99517749035156) (lf 48933972287513) (lf 16980599003)) (node (node (lf 53328528793625) (lf 139650057355316) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 69825498701855) (lf 3227927))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 126459138850916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729796874309) (lf 15638257893)) (node (node (lf 3422740499) (lf 10200743943) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 53331750363153) (lf 17114718383)) (node (node (lf 7969714099905612644488) (lf 125354795368476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499289) (lf 14564270233) (lf 70927023726655)) (node (node (lf 123705863938201) (lf 13087752250) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 70925010214945) (lf 3457315))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (lf 10920940892388331913224) (lf 647245) (lf 7449960491)) (node (node (lf 46731190542357) (lf 1105987) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 14295916691) (lf 1007735)) (node (node (lf 88521223397525) (lf 125355600674856) (lf 88521223397525) (lf 88521223397525)) (lf 138001260044443) (lf 53332555767885) (lf 140203706269886)) (node (node (lf 11208532131) (lf 123158187999296) (lf 11208532131) (lf 11208532131)) (lf 4362592289) (lf 6913040483) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 13422420040) (lf 55528894275589) (lf 55528894275589)) (lf 55531042054213) (lf 13134550210374361710628)) (node (node (lf 1187975) (lf 3244399) (lf 1187975) (lf 1187975)) (lf 97318390292621) (lf 6241787981) (lf 15906726117)) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 14967054547) (lf 7986798647)) (node (node (lf 86441664369572614550798358) (lf 102266661453876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362444829) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 16913129596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377182341) (lf 1071984270166999238)) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449485359) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 94568469331996) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 1777877) (lf 17114816699)) (node (node (lf 53328528777241) (lf 13087719478) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956079) (lf 17114603743) (lf 3408153))) (node (node (node (lf 1368199) (lf 3539285) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (lf 99135164195684672269221896) (lf 15638257833)) (node (node (lf 12013707411) (lf 11274616839) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 15101206733) (lf 9372022478413690945710)) (node (node (lf 10404369013426366930962) (lf 94569274638376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1482905) (lf 14967087323) (lf 69826438225983)) (node (node (lf 123708011454617) (lf 116560715481146) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309487) (lf 106390194929471083827036192) (lf 3309863))) (node (node (node (lf 24740957921293) (lf 3457381) (lf 24740957921293) (lf 24740957921293)) (lf 10994736874783114616866) (lf 745551) (lf 16846266603)) (node (node (lf 46731190509573) (lf 1695751) (lf 46731190509573) (lf 46731190509573)) (lf 11879686289) (lf 1744981) (lf 1007715)) (node (node (lf 121506572230805) (lf 98967589650476) (lf 121506572230805) (lf 121506572230805)) (lf 1126004372998013082) (lf 68725987057693) (lf 70927023611969)) (node (node (lf 11476983971) (lf 139650862661696) (lf 11476983971) (lf 11476983971)) (lf 12953575601) (lf 6913024035) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021381) (lf 1062977070778040516)) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (lf 130303739125901) (lf 7315497029) (lf 130307900350637)) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 122060287918278) (lf 8523849851)) (node (node (lf 14966595743) (lf 109963242962996) (lf 14966595743) (lf 14966595743)) (lf 8389042221) (lf 9298167940976811344076) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 125358553464916) (lf 30239724216359) (lf 30239724216359)) (lf 8412670172895966150788) (lf 1071983720075411622)) (node (node (lf 11879456905) (lf 3539325) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 909391) (lf 69826438324271)) (node (node (lf 10330573015638421454868) (lf 105563585773596) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437512784544503480342) (lf 1777865) (lf 2072701)) (node (node (lf 53328528744465) (lf 116560447045686) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705591) (lf 140202699612319) (lf 3522841))) (node (node (node (lf 40134925950981) (lf 3244383) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663433) (lf 128106595147973) (lf 15638241449)) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (lf 26941055115281) (lf 14027399313) (lf 16040927409)) (node (node (lf 120407060603027) (lf 105564391079976) (lf 120407060603027) (lf 120407060603027)) (lf 864791196094234776) (lf 16846151899) (lf 115457138711704186097745982)) (node (node (lf 8265006124671624741008) (lf 138550948364346) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866527) (lf 123709890961617) (lf 3457321))) (node (node (node (lf 95118293049477) (lf 3408231) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 86321931657363) (lf 14228185172) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 48933972254741) (lf 811059)) (node (node (lf 121506572181645) (lf 11543273516) (lf 121506572181645) (lf 121506572181645)) (lf 4362559533) (lf 123709890978005) (lf 3195139)) (node (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 15772475619) (lf 3506487)))) (node (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 95119098552453) (lf 14227767375) (lf 95119098552453) (lf 95119098552453)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062946280693907620) (lf 15906513101) (lf 15906676909)) (node (node (lf 10256632915856606773254) (lf 13892780056) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1387137825643986964) (lf 122059885166742) (lf 8523833435)) (node (node (lf 12819095703) (lf 123157382692916) (lf 12819095703) (lf 12819095703)) (lf 11658900736126495326236) (lf 9298154428528259072156) (lf 3457297))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 125359358771296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15503794375) (lf 57731273269289)) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 1958095) (lf 17114718443)) (node (node (lf 10268893333) (lf 10469629980) (lf 10268893333) (lf 10268893333)) (lf 855784546461073558) (lf 14564368585) (lf 16980590812)) (node (node (lf 106113677910173) (lf 138550679928886) (lf 106113677910173) (lf 106113677910173)) (lf 96111964126363120197550110) (lf 53332690051153) (lf 3326235))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 46730922074131) (lf 12482723847) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 6107603027) (lf 1071986469257216176)) (node (node (lf 981886983952621714) (lf 11274936360) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 2885984291) (lf 109964048269376) (lf 2885984291) (lf 2885984291)) (lf 9371810785588483047582) (lf 1013431976714698912) (lf 3309867))) (node (node (node (lf 918828891648401540) (lf 3539303) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064430763) (lf 1925325) (lf 1941613)) (node (node (lf 86321931657349) (lf 15301927012) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 12544182333624451366932) (lf 2056403)) (node (node (lf 990878240020267148) (lf 13892943916) (lf 990878240020267148) (lf 990878240020267148)) (lf 3959857181) (lf 121510733455517) (lf 3293443)) (node (node (lf 55528894275619) (lf 15301640259) (lf 55528894275619) (lf 55528894275619)) (lf 811075) (lf 1876069) (lf 3522875))))) (node (node (node (node (node (lf 548883) (lf 3277119) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 16913031292) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 59930162274341)) (node (node (lf 647199) (lf 3342701) (lf 647199) (lf 647199)) (lf 7315267629) (lf 1053962173398220994) (lf 68726792233005)) (node (node (lf 117110136348821) (lf 85772107743256) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 972894631594852500) (lf 137454121795762)) (node (node (lf 2080595991) (lf 138550008840236) (lf 2080595991) (lf 2080595991)) (lf 4362510381) (lf 139103322218701) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 15302516836) (lf 125905692565637) (lf 125905692565637)) (lf 125908377247941) (lf 108203214782563847118569510)) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 14832738445) (lf 139104127590573)) (node (node (lf 12282159251) (lf 138548666662936) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 53332287234073) (lf 16980598971)) (node (node (lf 53330676293663) (lf 102266795671606) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211759) (lf 12913288357382577569822) (lf 3277079))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 138553766936676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120437257) (lf 1908967)) (node (node (lf 82814444134824463330082835) (lf 10201653272) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 12396576851988690042896) (lf 140203773485287)) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (lf 12953493673) (lf 1794139) (lf 69827243663455)) (node (node (lf 106113677893777) (lf 109963645616186) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117047) (lf 106390194929471084095537232) (lf 3522851))) (node (node (node (lf 6198790635083801870468) (lf 3375461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879653543) (lf 630851) (lf 109412288176133265261609002)) (node (node (lf 29138736029701) (lf 1597575) (lf 29138736029701) (lf 29138736029701)) (lf 11879686313) (lf 1794259) (lf 974947)) (node (node (lf 88521223397517) (lf 126455112319016) (lf 88521223397517) (lf 88521223397517)) (lf 855786745484361882) (lf 68725987057749) (lf 1148555359906676926)) (node (node (lf 11476967587) (lf 125357211287616) (lf 11476967587) (lf 11476967587)) (lf 8657575999) (lf 7181475939) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 13893173320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734143692805) (lf 13134568224772871192612)) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 130304007577771) (lf 7315529805) (lf 16980484331)) (node (node (lf 7822230220957885309074) (lf 100065759117336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12550856883) (lf 14564352199) (lf 1908953)) (node (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (lf 8389140525) (lf 121510330736797) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 17046683727) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8412670172896167502018) (lf 1071984270166999206)) (node (node (lf 10805715085) (lf 3441021) (lf 10805715085) (lf 10805715085)) (lf 4228243499) (lf 663631) (lf 1957999)) (node (node (lf 18143619768341) (lf 98966515908636) (lf 18143619768341) (lf 18143619768341)) (lf 11437512784544503578662) (lf 15101272265) (lf 16846250171)) (node (node (lf 35736342732817) (lf 109963377180726) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956063) (lf 15101321375) (lf 3424537))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (lf 99135754527523827993837576) (lf 1908965)) (node (node (lf 14161191059) (lf 11275395112) (lf 14161191059) (lf 14161191059)) (lf 26941189365801) (lf 123709085556881) (lf 16040960233)) (node (node (lf 87421711769747) (lf 98967321215016) (lf 87421711769747) (lf 87421711769747)) (lf 1581225) (lf 14832853203) (lf 115457138711704186634747998)) (node (node (lf 123708011454609) (lf 123157785346106) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309471) (lf 106390194929469984315408416) (lf 3375401))) (node (node (node (lf 95117487743109) (lf 3506533) (lf 95117487743109) (lf 95117487743109)) (lf 10994736881380318609451) (lf 876623) (lf 15906726059)) (node (node (lf 46732801187861) (lf 1105999) (lf 46732801187861) (lf 46732801187861)) (lf 12953460905) (lf 51132995625029) (lf 1007699)) (node (node (lf 88521223348365) (lf 100067101294636) (lf 88521223348365) (lf 88521223348365)) (lf 1126002723126591642) (lf 68725718556749) (lf 70926889394241)) (node (node (lf 12013887651) (lf 13422362691) (lf 12013887651) (lf 12013887651)) (lf 12953575585) (lf 15504023779) (lf 3408183)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 126457259802696) (lf 125905692565667) (lf 125905692565667)) (lf 97926090784102505085681668) (lf 1062977070778040484)) (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (lf 130304007577741) (lf 7315496973) (lf 139104127639725)) (node (node (lf 30238247673875) (lf 13087473688) (lf 30238247673875) (lf 30238247673875)) (lf 6863008549520194945170) (lf 122060287918230) (lf 8389615723)) (node (node (lf 10671579287) (lf 12080242740) (lf 10671579287) (lf 10671579287)) (lf 8389042205) (lf 8265136760400524181660) (lf 3260687))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 56628540153895) (lf 126458065109076) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 1908841)) (node (node (lf 14026940553) (lf 3359103) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 1712335) (lf 69826438291503)) (node (node (lf 10330573011789929414664) (lf 10469531676) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12282388631) (lf 1777817) (lf 14020102025499227553884)) (node (node (lf 53330676293657) (lf 123157516910646) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 17114587295) (lf 3195163))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128487) (lf 119310502125705) (lf 1908937)) (node (node (lf 7748434236364146507923) (lf 12080701492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 15101206673) (lf 15906709681)) (node (node (lf 120409073885339) (lf 11274838056) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 14967070875) (lf 115457138711701987074490430)) (node (node (lf 8265006124671490523280) (lf 139650460008506) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551833775) (lf 123709622460577) (lf 3506473))) (node (node (node (lf 112711552835717) (lf 3424615) (lf 112711552835717) (lf 112711552835717)) (lf 129205167038635) (lf 1695949) (lf 15772442795)) (node (node (lf 99516339626131) (lf 15033171975) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 51132995510293) (lf 679987)) (node (node (lf 720662262378037388) (lf 13087637548) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362559517) (lf 139103322218715) (lf 3227907)) (node (node (lf 24741763391523) (lf 14228676692) (lf 24741763391523) (lf 24741763391523)) (lf 565315) (lf 15504007331) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3227975) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 14228774996) (lf 125905692598437) (lf 125905692598437)) (lf 112713432342661) (lf 1892455)) (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 14832738501) (lf 16980484301)) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (lf 12148170917) (lf 1777753) (lf 8523833403)) (node (node (lf 14966579351) (lf 125356405981236) (lf 14966579351) (lf 14966579351)) (lf 11658900732827557789724) (lf 9298167940976408625308) (lf 3358995))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 126458870415456) (lf 127004935774371) (lf 127004935774371)) (lf 8486430125394151096454) (lf 57731139051561)) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 1712209) (lf 16040943791)) (node (node (lf 10805780631) (lf 13892812828) (lf 10805780631) (lf 10805780631)) (lf 1499317) (lf 14564368537) (lf 139105000063196)) (node (node (lf 123705863954589) (lf 139650191573046) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 53332690051105) (lf 3359007))) (node (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929636) (lf 8560262138234951729288) (lf 7449976939)) (node (node (lf 46731190509587) (lf 12483354682) (lf 46731190509587) (lf 46731190509587)) (lf 11879702701) (lf 5704933395) (lf 130857723101360)) (node (node (lf 1286173) (lf 13892911144) (lf 1286173) (lf 1286173)) (lf 138001528610987) (lf 1810525) (lf 140204511707358)) (node (node (lf 6644080675) (lf 12885549120) (lf 6644080675) (lf 6644080675)) (lf 9371806279240076607646) (lf 1013431976446263456) (lf 3309873))) (node (node (node (lf 139271) (lf 3211625) (lf 139271) (lf 139271)) (lf 1053944578930204834) (lf 1794255) (lf 68726792478821)) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 12544200349672429617172) (lf 2056371)) (node (node (lf 990879889489035404) (lf 116559775957036) (lf 990879889489035404) (lf 990879889489035404)) (lf 8389091381) (lf 139103053766813) (lf 3326211)) (node (node (lf 29140078370853) (lf 15302418532) (lf 29140078370853) (lf 29140078370853)) (lf 1614019) (lf 59930162520101) (lf 3195197))))) (node (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 55528088969221) (lf 17046683715) (lf 55528088969221) (lf 55528088969221)) (lf 46734412161093) (lf 13134568226422340206660)) (node (node (lf 647215) (lf 3162479) (lf 647215) (lf 647215)) (lf 7315234853) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 117110136283269) (lf 92369177608216) (lf 117110136283269) (lf 117110136283269)) (lf 12550840499) (lf 990909030104334484) (lf 8523800679)) (node (node (lf 6375596059) (lf 139649520484396) (lf 6375596059) (lf 6375596059)) (lf 4362510365) (lf 123709890863261) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 3457353) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125906229436549) (lf 15436734566) (lf 125906229436549) (lf 125906229436549)) (lf 117111747289221) (lf 131407277777095)) (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 15906480269) (lf 130307497500845)) (node (node (lf 12282224791) (lf 139648178307096) (lf 12282224791) (lf 12282224791)) (lf 30239992635415) (lf 15101272277) (lf 17114816747)) (node (node (lf 18143888220177) (lf 105565330604086) (lf 18143888220177) (lf 18143888220177)) (lf 35738356211743) (lf 15101321435) (lf 3326231))) (node (node (node (lf 1122439) (lf 3473749) (lf 1122439) (lf 1122439)) (node (lf 8486322021408760414342) (lf 139653278580836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 48933166948361) (lf 15638257833)) (node (node (lf 10134659219) (lf 10469212167) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 12396644407632502292496) (lf 140203773485231)) (node (node (lf 10404224882845128286226) (lf 138548935098396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1581237) (lf 6376087635) (lf 69827243663423)) (node (node (lf 123705863938193) (lf 12482895930) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117039) (lf 106389051217826615441096736) (lf 3178789))) (node (node (node (lf 7379454317793297612932) (lf 3391845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560081976655523119240) (lf 745549) (lf 16040960235)) (node (node (lf 46730922074117) (lf 13422362631) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 1728659) (lf 974931)) (node (node (lf 121506840682651) (lf 138549740404776) (lf 121506840682651) (lf 121506840682651)) (lf 1126004372998078634) (lf 53332555767837) (lf 70927023841377)) (node (node (lf 12013838499) (lf 126456722931776) (lf 12013838499) (lf 12013838499)) (lf 8657575969) (lf 6778806307) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 55530236715013) (lf 13134568226422339960868)) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (lf 95119232770189) (lf 5436448781) (lf 15906726061)) (node (node (lf 7822230218758660702340) (lf 102264782405656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282388627) (lf 14967054535) (lf 1900760)) (node (node (lf 10805829783) (lf 12080144436) (lf 10805829783) (lf 10805829783)) (lf 8389140509) (lf 139103053717661) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 17047347326) (lf 1368103) (lf 1368103)) (lf 7822338331541218279556) (lf 1044962122311188646)) (node (node (lf 14026940557) (lf 3473789) (lf 14026940557) (lf 14026940557)) (lf 7449468971) (lf 647239) (lf 69826438324327)) (node (node (lf 13745439023113) (lf 100066027552796) (lf 13745439023113) (lf 13745439023113)) (lf 11437512784544503578646) (lf 1843417) (lf 16846119099)) (node (node (lf 53330676293661) (lf 12214460470) (lf 53330676293661) (lf 53330676293661)) (lf 34638576148527) (lf 140202833862815) (lf 3473689))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 99135754527527676485877768) (lf 15638241449)) (node (node (lf 10403111059) (lf 11543085063) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 14027432081) (lf 16040960177)) (node (node (lf 102815008792731) (lf 100066832859176) (lf 102815008792731) (lf 102815008792731)) (lf 1581209) (lf 16846135515) (lf 115457138711704186634747966)) (node (node (lf 7084274890716363292816) (lf 125356808634426) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866551) (lf 123710025212121) (lf 3408169))) (node (node (node (lf 95118293082253) (lf 3539301) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 876611) (lf 16040943843)) (node (node (lf 46732801122309) (lf 1695879) (lf 46732801122309) (lf 46732801122309)) (lf 11879653521) (lf 51132995624981) (lf 1007667)) (node (node (lf 121506840682645) (lf 102266124582956) (lf 121506840682645) (lf 121506840682645)) (lf 9224227823600260169882) (lf 68725718556701) (lf 3162371)) (node (node (lf 15235113123) (lf 13423370312) (lf 15235113123) (lf 15235113123)) (lf 12953460897) (lf 15772459235) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 138551887888456) (lf 125906229436579) (lf 125906229436579)) (lf 97926681079912863791333380) (lf 1044961022799544484)) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 130303739076749) (lf 14027432133) (lf 16980484325)) (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 118761350283414) (lf 8389615707)) (node (node (lf 12819095707) (lf 13893009460) (lf 12819095707) (lf 12819095707)) (lf 8388976669) (lf 9298167940976811344028) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 138552693194836) (lf 56628540203047) (lf 56628540203047)) (lf 12027628456416746422278) (lf 57731273498697)) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 1695943) (lf 13503516619794991923246)) (node (node (lf 10330573015638421454856) (lf 13087506460) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12819292327) (lf 123709622493385) (lf 139105000063196)) (node (node (lf 53330676293649) (lf 125356540198966) (lf 53330676293649) (lf 53330676293649)) (lf 69823216672815) (lf 9371954918371161129118) (lf 3244315))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (lf 26940786647049) (lf 119311039013061) (lf 1908905)) (node (node (lf 1220629) (lf 12214255623) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 8265082710607389065360) (lf 130857723298000)) (node (node (lf 120409073868947) (lf 13087604776) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124557991190806554) (lf 14698569883) (lf 115457101795695841518534718)) (node (node (lf 1335331) (lf 12885450816) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 1013431976714764496) (lf 3522857))) (node (node (node (lf 112711552966797) (lf 3457383) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 1679555) (lf 16846250155)) (node (node (lf 117108525670547) (lf 15033491552) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 12544200349672429731908) (lf 13651140118577370775602)) (node (node (lf 990879889489084564) (lf 109962706092076) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389140539) (lf 123709890977949) (lf 3252619)) (node (node (lf 29139809902627) (lf 15033172035) (lf 29139809902627) (lf 29139809902627)) (lf 581699) (lf 15772442787) (lf 3359035)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 15033172047) (lf 99517145063557) (lf 99517145063557)) (lf 125908377215173) (lf 108203214782563847118798918)) (node (node (lf 2214731785) (lf 3252619) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907596) (lf 15906480325) (lf 16980484269)) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (lf 12148170901) (lf 53332287332425) (lf 17114833147)) (node (node (lf 14966841503) (lf 126455917625396) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 1826911) (lf 3277077))) (node (node (node (lf 73735) (lf 3342673) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 138553498501216) (lf 127005338427555) (lf 127005338427555)) (lf 1646665) (lf 1621353597059760200)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 53331750395977) (lf 17114718439)) (node (node (lf 14563877013) (lf 116558702215196) (lf 14563877013) (lf 14563877013)) (lf 1581239) (lf 15101272265) (lf 16980476124)) (node (node (lf 88521223381137) (lf 105565599039546) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405487) (lf 53332689952801) (lf 3440927))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (lf 10920940888539839889416) (lf 8560262142083443769480) (lf 7315742763)) (node (node (lf 46732801122323) (lf 12885426183) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 1745107) (lf 130857454665904)) (node (node (lf 2214830101) (lf 116559507521576) (lf 2214830101) (lf 2214830101)) (lf 138001528610971) (lf 53332555817045) (lf 140204511707326)) (node (node (lf 6644129827) (lf 13893107776) (lf 6644129827) (lf 6644129827)) (lf 1581121) (lf 1013430876934635680) (lf 3375413))) (node (node (node (lf 385041) (lf 3359083) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 1925327) (lf 68726792478765)) (node (node (lf 117108525703317) (lf 16912449543) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 121510599237829) (lf 1859795)) (node (node (lf 1302559) (lf 123156845821996) (lf 1302559) (lf 1302559)) (lf 3959791645) (lf 123709890928845) (lf 3350935)) (node (node (lf 24741763391493) (lf 15435874371) (lf 24741763391493) (lf 24741763391493)) (lf 1630403) (lf 55531981545509) (lf 3244349))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375425) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 17047249022) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 13134568226422340206628)) (node (node (lf 9961593105864873607174) (lf 3211631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292645) (lf 5436448837) (lf 13429788191944845393964)) (node (node (lf 6641530511650192507012) (lf 94568200896536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170915) (lf 990910679573102740) (lf 8523800631)) (node (node (lf 6375596055) (lf 100067638165556) (lf 6375596055) (lf 6375596055)) (lf 8389140533) (lf 139103322218653) (lf 3522821))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 16912449615) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840311429) (lf 131407143297191)) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (lf 4228259887) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 6715326495144419672198) (lf 92369446043676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 14564368585) (lf 17114816731)) (node (node (lf 35736342732825) (lf 12214362166) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956087) (lf 140202833862875) (lf 3375385))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 138553901154406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99135754527527676485877828) (lf 15638257865)) (node (node (lf 10403094675) (lf 10470088732) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14027432137) (lf 140203773452463)) (node (node (lf 10404368998033204142098) (lf 139648446742556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482921) (lf 104576584825608357357961242) (lf 69826975096895)) (node (node (lf 123708011454621) (lf 13893058618) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117023) (lf 106390194929471084095537184) (lf 3211559))) (node (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (lf 58826892337187) (lf 876621) (lf 15906726115)) (node (node (lf 46732801155093) (lf 13422878792) (lf 46732801155093) (lf 46732801155093)) (lf 12953460909) (lf 14698569875) (lf 974899)) (node (node (lf 86322065875085) (lf 139649252048936) (lf 86322065875085) (lf 86322065875085)) (lf 1126004372998078618) (lf 68725987057741) (lf 70927023841345)) (node (node (lf 15235063971) (lf 138551351017536) (lf 15235063971) (lf 15235063971)) (lf 11806492703664705503264) (lf 7181492323) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 123158724870216) (lf 99517145063587) (lf 99517145063587)) (lf 55531042086981) (lf 130307497681093)) (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (lf 130303739125925) (lf 6241755205) (lf 139104127639781)) (node (node (lf 7822230220957885309060) (lf 105563317338136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550824099) (lf 14564253847) (lf 2056315)) (node (node (lf 12819112095) (lf 13087703092) (lf 12819112095) (lf 12819112095)) (lf 3557138461) (lf 139103053652125) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546787) (lf 123159530176596) (lf 30239321546787) (lf 30239321546787)) (lf 8412634141899923931268) (lf 1071984270166769830)) (node (node (lf 10805715081) (lf 3506557) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 778319) (lf 61030076833839)) (node (node (lf 10330320810210796666888) (lf 102265050841116) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437512780695877238806) (lf 15101272217) (lf 9372081034554964132026)) (node (node (lf 35736342700049) (lf 13893025846) (lf 35736342700049) (lf 35736342700049)) (lf 34638576148511) (lf 17114587355) (lf 3490073))) (node (node (node (lf 22541666164741) (lf 3277149) (lf 22541666164741) (lf 22541666164741)) (lf 57727112241189) (lf 99135754527527676485861384) (lf 15638241481)) (node (node (lf 12013723795) (lf 11543830572) (lf 12013723795) (lf 12013723795)) (lf 35737416605737) (lf 15101206729) (lf 16040927441)) (node (node (lf 102814874558611) (lf 102265856147496) (lf 102814874558611) (lf 102814874558611)) (lf 1384601) (lf 14832853147) (lf 115457138711704186634616894)) (node (node (lf 8265006124671624773784) (lf 126456320278586) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551866543) (lf 123710025212113) (lf 3424553))) (node (node (node (lf 112711552868493) (lf 3359079) (lf 112711552868493) (lf 112711552868493)) (lf 102815948431523) (lf 876635) (lf 16846282987)) (node (node (lf 83417800140907063963435012) (lf 14227767303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460881) (lf 46734814781461) (lf 811091)) (node (node (lf 121506840682637) (lf 105564659515436) (lf 121506840682637) (lf 121506840682637)) (lf 4362559541) (lf 105181121517887267174711324) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 1695811) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115624206496) (lf 15369789603) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 139651399532616) (lf 99517413531813) (lf 99517413531813)) (lf 117111747322053) (lf 1062975421309026468)) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 792728653582860428) (lf 14832771277) (lf 15906676941)) (node (node (lf 10256524826167014998022) (lf 10201194520) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187621) (lf 122060287819926) (lf 8523833451)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (lf 11658630516849915559964) (lf 9298167940976811278492) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12027736546106338197510) (lf 57731273498665)) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (lf 12819243183) (lf 1827023) (lf 16040943847)) (node (node (lf 10330573015638421438472) (lf 109961632350236) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12819292311) (lf 15101272277) (lf 16980590828)) (node (node (lf 88521357631641) (lf 126456051843126) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672799) (lf 1843297) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128457) (lf 8560262142083443769540) (lf 15638012073)) (node (node (lf 29138736029715) (lf 12214919222) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 1728595) (lf 130857723297968)) (node (node (lf 981871590655615122) (lf 109962437656616) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 16846119067) (lf 140204578824415)) (node (node (lf 2617548835) (lf 13087801408) (lf 2617548835) (lf 2617548835)) (lf 7084410014100092207262) (lf 1013431976714764448) (lf 3195179))) (node (node (node (lf 918820095555379332) (lf 3506535) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053937981860438178) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 117110136283283) (lf 15301640199) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 12544200349672429731860) (lf 2056419)) (node (node (lf 990879889489084556) (lf 11543371820) (lf 990879889489084556) (lf 990879889489084556)) (lf 3959857197) (lf 139103053766869) (lf 3260675)) (node (node (lf 55528088969251) (lf 15033983072) (lf 55528088969251) (lf 55528088969251)) (lf 680003) (lf 8634112179769926238370) (lf 3391803)))) (node (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 15034081376) (lf 99517413499013) (lf 99517413499013)) (lf 117111478853765) (lf 108203214782563847118798886)) (node (node (lf 3288473609) (lf 3449251) (lf 3288473609) (lf 3288473609)) (lf 1062944631225090188) (lf 13758931085) (lf 15906480301)) (node (node (lf 12282175639) (lf 125354526933016) (lf 12282175639) (lf 12282175639)) (lf 12148056213) (lf 53332287332377) (lf 16980599019)) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 69825498701915) (lf 3211543))) (node (node (node (lf 188423) (lf 3375445) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 139653010145376) (lf 127005875298467) (lf 127005875298467)) (lf 40136939708425) (lf 15638257893)) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 53331750395921) (lf 16040911023)) (node (node (lf 10805780617) (lf 123155772080156) (lf 10805780617) (lf 10805780617)) (lf 1499305) (lf 15101272217) (lf 2089087)) (node (node (lf 106113677893785) (lf 12482797626) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 53332555735073) (lf 3522847))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331929608) (lf 8560262142083443753096) (lf 7449960547)) (node (node (lf 29139004497941) (lf 12886007872) (lf 29139004497941) (lf 29139004497941)) (lf 12953460911) (lf 14698586323) (lf 129757943038128)) (node (node (lf 6241361941) (lf 123156577386536) (lf 6241361941) (lf 6241361941)) (lf 102816351084699) (lf 68725718605909) (lf 140204511576254)) (node (node (lf 87650737709102135901454371) (lf 116561118134336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592305) (lf 1859683) (lf 3391797))) (node (node (node (lf 647185) (lf 3244397) (lf 647185) (lf 647185)) (lf 1417261) (lf 1794243) (lf 68726792429645)) (node (node (lf 99516339626117) (lf 16912539772) (lf 99516339626117) (lf 99516339626117)) (lf 3691405331) (lf 990910679573217476) (lf 1859763)) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (lf 8389091373) (lf 139103322218709) (lf 3416479)) (node (node (lf 55528357437477) (lf 15436636262) (lf 55528357437477) (lf 55528357437477)) (lf 1728707) (lf 59930430971973) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p1724043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b43644bc98ce209da5e3c20d04de0a5a5e2c26f03dd2f0e455873297831c443b2874e8edb22843b68006902f227440b4bbf854a0caa5dec6bd0c512eee34d87349773145428b84e30b692ede524870913752ed6296851297670e1c4f44833906611c25d8c30506412a4e28f80e70ac62a4a5d7c6990c312a4e09b87df95261f7a5d6c6530a7a1c325d5c5e10c6e2d5c5c786069753156c39c4ba785ea0cba5d2c4c10899114e28984530a312e8e42c85ca8bcf179c2f48a5c9743158c27b4b9f8dd613da5cec11502261dd25cdc203171b0bd418c484188122e323efc7df10822e6618c8ae78de613da3e8cae70fa12dae2988512915b0b9416c809890d31ccc45688688f63148c5b547ab913e1eaa3c4c7890f611e3e3c78086972f14a43864b95818e0562578c6f90bba125427f4a678e3a28b438f8a07149e28dc5338af096ff01d414f4a4f8e3a293c5bf47838f061f425c9c499092e1cf220cc4190c9e18423e7c89f0f9d2e2e1108320963318fc3094ac781c22daa527c71d149e29145038a2d1632192c5634b6585f60e7c1198b59158a097a563c6a10dee2b1c3084a6f84c20f9c53787ce905f20bc2384a638fa222443d64a4f8e3a2e2c4f48b65140e28b458c871f06920d1c49289670d36298c0708a4f128d298e02b8521145a281c531873d147e156c0d98b79026e2e465498840971f21943e64b8d8bc218125c5c34516c92e260268260970f147c0d98130970b15945bc4b838a661c325c0c6090dde13e25bfca1716fb194c5bdc5310e192de628e8b7896cb1c7438f872313a6281c5168b1916ca26825bcc40909f5293e527873c96d706a45b54b77880613ea5bac64b16e714b43864b718a7a2dbe327870c96db14845b5c057026d2da60f8831896cf039c27c4b65945a281c1bc8377128e26145278b638d4e1cf25b0c07505410eb611883ad0655149e37c84170a4e13fa5afc2bb03d209f23d7c85f0f5d2d7653787aa96b709cc14f4a638e7a1cdc38f8a6283a7191c0e94b598e1208cc1954b578c6e08cc12d4b55846618e412e4b5395e21cdc24d8b1890071e4c445880296a302d404c46278c4e09925a7c6b70be218a25a6c5a509c6144216ec2dd01312d2e34485ed0c212d2637b875c968f1c7457a482b85de0b7c04c476f8ede20ac2384b1791461dc2578c73d0e721a2c34d8b1683a710e457886fd0c59073e0e7808b03a5027604f809d07cd1d4e0cb85530b691d463a986e10ea12d1637386ed0e9d210e44f884296871c1c1d8832c96832cec04c8b3f829a0f2c1b34b3b84da2cea32ec65d0c152cf6416847096770f241b24b3986e2274259bca3d071625f23bfc77f108213e259ac9a306ee25aa599c3cf07a20262598c69513c52cbe2d4875e965b1be42894b2b84de0daa594c0fd164f163426e8500964b1c8c3948a4a95db0ef45764b2383162c1e1b3836b031e2c1a590c2d701312c7e329870c963b1c7439c4b1b8dfa140258cc71f162f1c842414b1587060dbc4b64b1390de2292588c3c5078e0262587ca9109f12c361c3892296170e0c1c3898296130c44187801a960f0af404c4b058bd61842581c21106412c0633c86d895ff17ac30a4afd8cf2156c39a4afb85c61a7436f4af9893a126c39a4af78e3a1cd257ac6bd0eb92bce394836c95e310e428a48ad912222b21e1c3c30eb92bbe1fd83fd08b5129618c8a6d0c1101de14b8299094a01da576c3bf01312bae434889110892ba615b818f01312b9e3c187e295cb12cc25a845c90cb22a44324ae387821d7a570c69d0e6d2b7e22e845b092a10c256ec43908b92b6e10d82648f67228c3d94ad98b962a96552884095af0b8c175896e95ab1a8c39b4ad394b220223ebc8a30fad27ce4f9801a95a323c450d809890cf227c4334acf9382236c00d4acd85d61b72565c6410e192b264378854958f126c39e4ac594e61f2a561c5ef0c292b060cb8156957f04c43f4c7e9116a1e9a55ec08708e21e3c451882c9577284c55cc6430e192ade2018502956b16042804ab38a6e2ac6325870c955f127439e4aa78a6e2a9a556c7231557163439c4aa98e3a1cda553c57f0a01217642f885c954b22a442b4a9d89ba1452459ca9d116521ce44f88728fe71e243f9486f916a22ca0c9c86f0c3d03360c980cd024d2a8e45c87ed913e1fb2550c4df0e052a7e119861e953b22d44034a9b8d320ba415080ad0dbd2a6626e85290a211f9e3c487e6952f13742884a958fbe2a4e45487a895231e143f2489391261bd2547c1f10c252a36081832095171c2430f86f1065d2a2603682a08f2f20743bec0870efa1e5a543c5690b8d2a1603680ba95070d2c4ab4a818c96211a53fc6990442184a423c6990c251e163c2884694fb0a8414e81e304f9229e45488a694f71c242f081ff0466181c30f8a7990c629de45a886e94eb201c539c8b50fd129c60f385f694df227c4054775800e021c3b888a30f1d1dce00387750ee529b63f18a6b912221a2534c4e30a3120463c4881094cf15dc2c4848294cb22a44204a638ae6160c2414a61811602341eb4a5f81aa0c8252ec00708e21dcc44e882e8fc315fc39a47818f021f8252dc7e90659296645487de94af0d6414e4a558e4a1c9c24141bb838a06ec04c4a53938627344e4840909e92946119861f0de20caa527c57b0b1e120a526c41d09fd) (ReplayFast.packedGroup 6 0x2ae45194c518e721cf438f87210d4e1f1600c87c49897312c4b48bd3068a25ba627c3451349312e5e98c4a988b08c46224c4d8faa22fa625cc4906fa24ac1a28930989326f4623c345131121462968a3c8b4704545a98773098221442e585c90aba168a622c22f16a5310e09987e91685310620584fa97471eac5d141f3845e07cc12e4797895a1e5c21b4bd397a624a41b8892e987f19042f58c238c2a184c604c49d08592f4e1b9838912d92cf6088822d03a52bce0ff826095df1c1c1954a078d8618a2501c95912a61dd24ffc06d052d27ee37c850093ef27d450e88f30ee927ce26985dc93db09bc542801893af0c446118016935329643f5498f8e5a15624b9c5ed0e05255618583cd15e524d6188830f08fd244e0a9872d17a523c617b82f90ee52276396889d06cd23b60a683cb06c5238e18583cd0e520d9216cc2d905ca231e5768099029a0d8a44fc54f0e5a227c45ac30f06d522a637c850291470bd419648a185ea0caa44fc72d08fe2274188836a913b055423f47c5802e2252105c76d0ee61f14417867f0415226e14e82970d1a1a6400c800f045522664ee8273001e27741378273002e21f244bc09115dd006e47a801a912323fc448488b9186222a442c8d7110921f646f887c90eb234c43a489591e227ca42fc8fb10bd214e4638852909b23e4426484b9202212a41dc8cb107520c64678830900b239c402448391da120a1fec04b07f90fc647083f0887712d421d4437895a10da21ac4ad086910de1fa8436886b0fd421a448391c6120a00cc0190905003e0078482802f005c241401b93ee006a448ca030035222e489801a910b26a400d487d93ae006a43ac98f0035217e4ff801a90a724d400d484d93f6006a425ca07003520ee4aa801a906325cc00d480593da006a23fc47f00350ff61fe801a87e30fc400d43ff87fe006a23ac47500350fee1fd801a8803100400d477b900a1dea3dcc8050f711e9640287a48f1720143c5447190a611c2043c853010d001e42980068eef222c3bb4827911620ea3d0c89d0f41206e44e881a904b228c59e477191461dc23fdc8a30ff51e1e45087869027228444241df9026077a0c4c8130311009640980248fab204c3ea47bb913e1eea411c89f10451e6e454879a8f3322a43cc47f791521fda3e1c85f104d1e5644887948153224405447c1912221d23dfc8911049198e45a86628a8f22d42a3478d916a1e32061c8b501851bd644c86f48f7b226c37a47bb912e1bd23cdc8950de9198e43e86628a8f212c2a34799909a151a238c83108e1077e3e181de8f2b1f040ef41898f7e06223c8c7bd03111e363dd818881871e6c06140a98f3202a2043c795010d1e1e3c680868ef31e4404340258f0e0092003c779000d1dde3bb80068ef71dec0034b0988fe2c225cecc3f18110f565ea83d496a700fc5ce4b4186162d02416c4b11059179e1fc85e6958f14745634b2387f62d4a577c09516452b7e5778ade94f718dc53d4af18afa2bc261fc2e717e92f4e1dd8bd283a714c40e94b5b8d262d6a59dc30b16752c0e1838b0296870bec5a14239808208e211bc041046d130e25584c2882b0fcc20a46b589621ad22d1c4af0b45104e1f9841280b300f402c4437808610da21ac0430869131625584c4823300fc08c4117807e045a5e5c4b9179510b61fd842c80c7011403144d589661352093c047024d090e02482428483012412042478092091a2dac4b70b6910ae1fd842a885f0fec2174a71880229c22fbc4010bed1b2625c86c8848b0124122443b87fa10ea032c04500c92f2615f8bc88ea712dc3a940cd808e033261ec5e10c3d30ee2d485d6962f1e8c3c9c793010d200e0038b170f3d0ee640183b88ee31dc40034c398812112a61bc23304b930d6088851495d31aac30f47f990261fe23fac8b50fe902d605a8ae8912722d44494c3385d20b6c04c4c3184de0d92542c72b06c901860308a84905b11c435a882d1146221a617c359052d30b62ce8510985715342a4875e98531284251829c984f011c024833894ab271c52a4c258616308e395827306c9308635c875c983f2414101891e983b125c25086da9837026c55e4c19816200e260bc403175d305639586650eb930266048bf498270e4c1bd892e98230f043b04c0f8e9a1ccc35586790db530362048c0b97ce13d2604c72907820b7c415814d06c60d9c1878bc90eb9301e35e86d687b7023404583da94b722d452d4b498872145a401c803010d1e4e445879286d31af45a48bbc86c70da437d8362980b0b9c0e18a849807080c4bf4c01894216425ffc2f516b12c262a78bfd02e601c45844bfd8a9a153c1b34a8589a22a125fdc06d02e52fe634f86da97c31c443a743d587aa2f82218c3fb08612fde1ce83ee97eb0f041f74193916a064a5f9c6b90d1a1b6a5f8cb1101320b641f7452b8b5214ac596875e97df044419747d186321f4412d4bed96ae2fae3e8831897d30b2436d4be78dde13bc3044be58236144a5f1c6ab0db92f8636e86df094219942414bdf873a2f76355874c97b7152c2a4851097b3126c24b845697af081c0fd896087ab0fec1fe845687a70f4c1ea809897ab12e425986dc97a70c2c1b3459b890216422cac59b08ee16525e8c1110a252f3e2f58bbc94ab236c04c49c18e52270452a4bcd822216742894bcb8bd6)) (q (ReplayFast.packedGroup 6 0x31ca656c52d133132ae2f086370c0d1dbe261876f10693296070856519522b1a627cca50676313a642c69d190932a63d48a6516f1329639e87390e3e1c8465289c7194f1a6c3694ca58d3a0dc46424ca38e7a1ce4345869b0e42326a627cc4f130d31c64ca8c70994307fc3034c9f8812113a64ec1b3034e24fa64dc9af0032003c00b88849933299427d4c97824a16d42884c958a3e03842b284f6963317ac58c4c8781ba03b452e4aff88121822366c55d0ac220ca2ebc4c1097a31ea033c0670d9a28d44f3892313a22bfc2eb8a4b192a321c51e4c95924628d44e885b7192a07c40fd82031306290c17386990c961b5c30986df0c321c3435c86c10bde125422a827d09aa02b414d4c958a3e039c17d83190fba1f943f18a730f5e1e143c18a6b192e32545be8a1499231c2411986371921325647f8a290646015c5aa8133148e0c9c64a825d0c76290a64bc8ff14520c8c5ac8a47017e285402b8c95191e290a64ac6430d7a2b2c2f5862b0c5208b428682590ec21d6c1648b11078a1c9439386dd099a00641204c93846632462f0862099170aa45a94c5b8a622dba2ebc0e705f6289c50087070e360ec42eb8a3d0a3e316c5ac8b430656291c088822d0c86074c50a8c8b109221b445f874d0d5618ac2f58a430406323e31d84091701322e17d87890fce31dc18c820118c9316e38d87eb0fda296445c837706321d344c182030d560b9c5218c498d322cf632586d68baf0ec438d870705f614b42eb859d0e9e22fc3f987e716b20c6452382031596290a57fc9e7068a267a366c06715fe26f44e4890d101a31244b682f501ce07ec18c87dd0fc629cc3c18b3d18d21c1c36646d3801e316a366c39d0e7a1ce41f786f70592322c197822d0466273c36986cd0c55323628d85210e1a191c4e14c8b864e096412d80570c662dec4e14b3d901a25b40fd82f501ce0c643f287c30f5e1f744378a7318d22d644e78707065a0cac59e8111045a270c02b852116da1ce437b86f90e1e1d3c3a6859d0d5614645da862b0866272c31985bd089926a64d4831884d3021c3c987d90f6e09a4641c14706a931ee2cf85a1157931de02981b1026d2bfe0338aff18ee31ec64140c389b6044c0614c83990631e2644cab91475321e2968c3a9907320c628837712f5314650d8c6d18a1320e38d870705f6039c6378c830fba1f94539886f0f5e1e145ac8b4311421d3c3a68111045a1aac1bb898103a62ae432189750a5a18ac5b6897d0bd616ec5bc897e990b25e434d8c6a9907039c1bb831912f2080c39e873912fe1c7c39086a118d7003c6354c81802e213263fc37712dd31f626d84f698f70ec463cca670e7131de62e834518e7265439e87390d161a6c3908c718032005c007887498d3293c39c4c618a62276262ec9dd0e7a1ce438f87210d36312e00c8017001e21f25f9c4390c8e31a257fc90f068a242457f8377120d2bfe48c8c6080cf019c446836f13a122361b78b15101b271c62e45a38a5a2ae2033cc4b13a2267c03383711305019e0338373128902fe3238b7a80cf31dc51a839f05f6248c5138a0111fa31cc28d80bf16b2291c298852d142a28f402b81b300ce292c2d186430d7a0a4c0bd80d501e62db444887ad0be61efc53f8bbd148610cc31d844a852701b403a84d50dba0a4c36a45a388061024521864104422bfa033c1b300ae0e7c17d8707168631c419583e7046208bc405880d0f5604dc06a80e502f62d4c03380a9898202a205fc0bf10a10ab637b875a83b31c6c3a68355055a1984043888d0d6902fe53988070fe2056c1cf8923146a06cc1f382c905a60b3405f8a4b0b6e21743d7851b1452289c50088fd0a62285402b8b6d026a035406c80e502ea05ec2d1806d00ea075426a889117e6054400b40bf8fda22e43f887af0fde1e0c3f587f70a360bec5138a0111fa1c1c38d874f0e9a16842cf80870f2614c444687b7142a02fc02b8b6d06aa04d4072866116a61ad40ec8b5498e709fc1cf82fb18e62d6455c8a4698e70e7c49187ef0fe229cc3c187af10ba201c6398a4b0e1a31e461d8a3c98f318cc5138a0111fa06cc28f83e7059a190c329864b148e2854521823300ae2db409a825d01b203940fb85a298e71fb445c839f0e0e1c6c639874f147a16742eb4c718a42015c17d839f0e0e0cac1188b43022a2d64169825318ca1e5c0728c7098e71fb445c8707073e1c6c3a7859d0e9a29cc40387f10f5e1fac3fb815b05f6248c51388fd064606cc28f85a10b3e0f9c16982cd010e1e4c3ec87b7017e0d54330826903aa31cc4484c4b98de312a62ecc6d18b931de0388c7581fe05ea630cc6d18c131ce07984e502ea033428940bf828e02fc089813098e304dc20587ad0f7e112a61cc63b187131be34e873c98db1ce439e871f0e421a9c0074c4b98962f4c6378c6d131131be1b8896918db03fc0bd802f06421bec39c4c4b989631b4239808f012a11ec4ca807902f605dc079815898db31b439c873d0e3e1c8434d8c5a98db1ce439e871f0e420dc434d8c6b802e00644184c698c521bf42884b3d86562cf41964a5f83e2297a633c86f0e9931961d8870705f62d0c622832a98c714c44c84c618e721cf438f87210d4e317e00c80171115317639c873d0e3e1c843538c5b8032005c5674c598032005c4294c5786e624f262acb5918a7) (ReplayFast.packedGroup 6 0x163c6d1410b8216002c0874c47988e330a65bc71f0e6d311e6238cb701aa037c073892f13922c9e2948b26996f200465b8ca71396200432189cf0c6626fc4e28bf7173636625fbc2f50a4608cc38480571b7e1f743f287e314e61ebc3c18b5918ee2d5412f81f504020a9c5a94801938e0d144c48801139e1c341a6834b121a253c2988529138627246468d9c90032dec4008b97139120064e1834d121a0d2c4a78057067a268c1198ca71396148c384834513120bd46dc83dd0e6223644df80e71b7e044c6e087af158e04dc0cf88010fba1f8c539878316b22fdc12f480181ce0c640fd839983ea080440083989b83039c4e387e5173636726dfc32f0fd204ca6dccdb9139a36f64e38d9a9b7336e44e7834b129e18ec6ddc0bf138536e631b8db78696253a6dac57b0da536ce3208b729b631a6c39e4daf8afe1ce2646c63b081232326d6c96d1b4b0b3c6b24d9795d613d2653cd971b4a271c39c87210e3e329a6cbcda5138e160c2b98d969b57137427f4c8d991a1bc607386f09b5319544a74da78c86273a6d2c9c70e6e1cf4390871f0b061b4a6d1c71f0da5357e5398a771abd368639087389b3f1cdc39e871f1b1936766cd89cc9b1b271c2bb8d8c9b371a5439b8b230dee184253acb5914ea0f9a6ccc64b1399365e34586d29b2b18ec02b8a6384c2298c09a4d938f7e216a6c8c5eb0c59363e5338cb49b1b16243694d8b870e0dd44c44d8986760dbc4cf4d87937a0cec44042c385820b0c3ae4d858dca136c3108771103210d26c1c4c7094d3606204863b16f22bac3064d79857635e26bfc209063135f66bd889118630c3c6184d7b8622053c1b34d7983d209da16ec2ed05b935d638686430ca610ea660c2f5074e0cb2587c52d0b52144428b86f909ca2cbc19f8199024d1bc61018cc10de21bbc58783189ae710d440d882e993f35cc07086330c861954329864b148e259450a8a430a42015c20485e11aea26e438482331982267c64f81a7068a279a64fc5e10f4e1ea43d68a7710ca1e0c3df861f0c0a097c64f86ab0cf22fa26bac4090a42038419d899f1983080c6604d739ae6192c5218d75147935de3d7885d02622f342e34d75994a194c50a4d738caa25926b8c4cf08bd35be1198b590c4635b63e087ee9ad713fc28089fb806a10ba454c8a9093627ea6b4c66f0cd21b6a6b3c2fd05fe1dc26b2c1ff17552fe617484cd17f1358e2d48a969ac31bf428146c58d8a1d726afc7090466187c3558cfb065535763d588589a9f0b9c1f74bcf979e1af46a74d5b80ae18e4384823316aa07cc197825f03fa0b445a94d598d0232826abc62d0c520b0c1204d5589f2354e5c881329aa308845d74c098d7a30246a7c50d0ec13536204863b0c0a1bbc27a4d4b8bde29fa6a4c4cf0a7a17720d3c0e1034e2db2604c6410bd618b431486c7048200340f08b191812185269cc94301fe34e26a3c92d01fe22126a2c0f3064134f628f85631a7a1cca6a1c7bf1089350632f88929a7f147c5d04d3d9156210c27d4d3b873a1d8269cc94301e6217a69bc5eb14fd0b961728a8882ff05fc0c385c69a6b0c7c1504d3381fe03cc44a43038606136c3cd4d3185620aa412d4c83855220b25fbc2c917ed19863308c82875b0bec1d643af85f604541d74d2f8d721c943ad4d2d905e17943b94d2b918a24cc55e4d29864e097a5c0c86514ca10441028b8091030dd41bd898a8d0b1a14238c4711101349e26c84f49a4b1ac43a64d238342045409a4d21927e03cc07f801a83bb224c0ee83549a3f0fdc1f984f49a3b25dc46689711579346e271870299a7334c39e4d19865631141964d178bde100264fc4bb099e285402b8c9e9a2b01c401c4d1384c2075c12f43af875e0cb2688c0d909f1343e5148019001e005c4484d0d8b3a1d3a685c7210f8b286c3e24c5f8e421c7c48c800f18bd342638f87211895320634a8c809a0f1a6c6254d0580a6069409b4c8194461a6c00c800f1901340e34a899a9a031a544bf4cff8e3e1c846384cfd85920fba67dc39d0eb91e4667c8b530f1e16840d0879099f30edc1da878e99ef03cc07f8ace98bf246438f872118bd33d60f8825a99e7096c00f825e99e303cc07f888a99df335417d89a699db15742e342c7807e00f409a4245848a0b1a675c4c30b9533a6244848709f5339e41c8607102e1052672c4c310ba1722671c3ff08021c0a400c0071001338625584af0b91123e27b848f09f1337e5ac81d899bb0fdc1f984f899b70b4c0d783e68a8f13642ae859f0a8d200e26d8803023133663c3878f102a1dc426d84f709f2123c20a4cd7896212bc3a54cd587ee0fe444943b38e3616841d9406780ce259439e873919a71c7c390869b111b256c4464cd18d5618aa667cb430fd22e1a665c6790e6922360078019002e20ea033c067111a26e44e88ccb199b0cec4cf4ccb867a33261b789e6998f039c1018cb8998b12ec2e44cbd89b2157427b43b387661d3a627c9c906de265a3e2c00f0f8922360338c4f111a32f2661c33d13453306304886d10d61f9c3c283190de62d9a65ecc6f197a0ddc59a8cbf867a26f265ec96f19770cf44b54c4b93ba312a65cc521191d32de32989c298b3003c62c4c0383f6300a65ac6950e69325e64b851499671f043f14b778c3229945bb4cb18b420462657c3a907561de2627c067189e))) (q (q (ReplayFast.packedGroup 6 0x12442094dbb85520a9430f4db78c7e2c1269bc63f1a6d331e2c78bba97ef070c5fb4cbf8d6e17c43154c8d85c62d825fbc1b9013101e60ba8173094601e2573c6bd0eb606743ae49cd94e62994573832c835f13742948500821f06bc4a7810f13a22fdc4e689bc961f14b4587870d0c92195c21d4bf7835e36da4e6c3471b15270e32a870c8eeb08c4117877491b7066c09341af91b6273c6dd88db139e190c5cb8dd7087a06bc4de83451312236c4e7810f13a2272464689cd0bd626fc1c8896c937f0b9c34c86110c261b7c11184950859236e5be8cbf134608cc384861b035e26f46eb88db138610ec02b89bf0e1a0d143258989139a0bd41018b550f961f345398a6510ca0cbc66381111b9526fe65f89a317ee262417a89be97ef06bc1a289bc937f32fc4d18dd7138618e429689cb0a52272428d81af137a043c4e889bf138a373407389cd17ee192c18c8391182607c44b682e70d322a6c5b084d50dbd372e54e89c8835f043c4e881af0ed6272c2968dca9bc3190c6624dcb821e27440d7876713a61dac4e58dd7025232fc46d870d0ca6190c21d8be98b52144428b86f909ca049c0cc875e835f06bc4e18be916f537060d98da78a3e158c2e343d59ace1e3a058c53d099e115c22e802b00c602bc0588d490bb615241ea4cc58d7a0da45de862f0be611061608240835f06bc1ef8be9172e1102564c74f1592171a529c4dd0a522a6454e8dbd0336140446cc5490b6911060d782cf12da0b4c1668be91bae32fc4d1810f13a227242908441139e2dcc4e581b31b160e3449788d914a629fc6a582210dfe33dc19048d980ae1fac3d487cd16b204dc6d38b548883375c4e4852100ae32fc4d188d90c3611044e6863b08122dcc4e581b314a61ea44108135089604543cb4a53821e27444e48563139a18ec6eb8521087a23644df89c514ca21945bc8a531a9a039406c84d917ce19fc604c67b03ee2972220c10f13a217ac53f8d8a835f375c02b843d17d232fc4d18249021e27444df89c5035e18e431d89cf139a2dcc4e58523036637044e485631812363440388091016203c5398a650f56217409a81370b96039422084c109ea311437986e50655302665f89a3073a0e9c4e98c090e1927063a68aa3066106be5f4870d0a52092465f89a3198a0e9c4e98be91bae1c3428d839d00ae10f408789d111b623644df89c5139206bc41488611382273460489cf087608cc12f87d30f5e2dcc4e581b30ac604d42e381110b3a146437c875e938332fc4d183a713a62fa46eb870d0a360e7402b89c10812273c225843306d133166eb805717d232fc4d1810f13a226fc4e28dc1139214845b989cb0366158c6c688091016203c53287ab0f9e208c42e8cc5026a097c2e584c1188937065f48b969b4f03541798dc09a27097c5628330998b375c072840b0266112c27c8dcb022210cc193c4d70a2906be1d283a30f121f54662825f1a2606bc193878f1a5304cc66dc0d901ca1dc25f4cbe91b4d33163c487d51a5204d25f4c6331bae32fc4d188d9137e271438482330ca6192c4e189cd00ae27045f488110fe61f5466d832b0662097412f82fd05fe045410282cd0ee92fa631986531386192c4e689c10bc2375c02b861b11b610ec65f89a304661c2408789d1137e2714414886110da21e445f8d590c3e25b43558cc513a62f84359859d153227242908409108218242278679040a07dc25d8de117d2097a6f0c7cb0f9e29cc405833119b62d4a662c6531386375c662875b0df21c2c2884cc5938e16bc662868d0d3e1b4a4e0c5e11bae015c65f89a304661c2408789d1138e23644df89c5073a0e9c4e98ddf10c221b443c8d590c3e25b4355875d0ec2270434f8cc58b3a271c46d85a90b66272c61985230366331436d4ddf874a0e8c3f987d504ba097c10281f705a62d4c3c78ddd9ace0cba6edc5a91bb314b428b4dd7921a0d2408789d1069a362c4de4dd58c962e0a6e9c70904662d5421f86209ba3190c5cb4dcf8a722c7a5d1cba3026d32fe08789d11b8632fa6e5c51b021e274427d85631b95373620486f09b9714b44e54dc98d561d526e3c2a11b8b0a5c335827c950f06a45434d439a86113a561c64b1585370e19d8d8a9b8307c41904abf957e228a6dec5150a22066c062812697bb21bc5ee4dad8a6210ea6cecd9d0c212a9655284f499871c5c6614d9f94ee207a661c71915791fee3c787fb073520360888516821f043c1a3880c99571bbc305410f821e0cec4064ca794ee18725c9c64b0c22125415cc6df0daa0ae43644b1581be1ec2459c6df0daa0ae45e54801840632aa087c94f1b3e27344d188b30c86273c32989c3100226f408786790d3a36b2087cb15121a329c4e58cc3021e2724652892e9167268c58a890d100226f465389cb138e36f438787210e3e299c36987690e0e0e9c34d8b930daa1b7c35582c90e9a22cc6c64dbd900226f44e387370e721a2c34d869d0da615ec5e94db98d7a36d62d7875a9b531bcc3728d189b4714cc55c4c878aba15846434da18c5a07846ab4ae995d21d726cfc64b1b79367601b842c962b0d24406c989100226f41c28b15125e043c34989c7101a1a9c6da4d99901a25b26c6c1b307cd330e4e38d9f0d161a6c6c68da10da52006400834d1219311e37c8736900320046238da8821f271c39e87370af6) (ReplayFast.packedGroup 6 0x26c4293858b071a24b26b4c7930f4604626b0ca45074e26d2550c30b09ba2a7454c8c97008e1d4c3968aa10a920db40f68e32993f1a7c5b04bc580da0a7258dc20103ea1dca579c62f0c521bdc2f983c30d8e0902574c6970d12343a220c6bd187e2f3c2f5800d088218aa45dc211043e2242454cc9f128921fe1ce839f0ebe1ca408748738bc21c1c11986370c4221e443987f31172216e5a28b588d9f0c3c2f9820d1789173e2808e151c25171631d8af28aa304d43f48330820f289c47e8a0115d2044438686330ca6192c3218655142a10ec5218a4712ca1784083899f068a0d2419d89e7124626e402b87090466047c51a84090a4204bc414886d10f2113c30488410c3e122c0ff820503ee196c343887f0ee60bfc06c8dbe825f08cc38480571bbe395208fc4dd152e36f40cd8e130016049a083c70d0c96290c3218a470bc219544b28653087628543198ae90222080c1f289b9023e248c6e68a3509ba2a5c19e8107066e279c367812f14d6182420184ff0b9e152424b8c971a1e1c943ae412f8976167426e885b025e0354280855b0b9e28f429181b30b89041e386865512ca190c523864b1486194c50a863315d204441f289b9067a0d0408343e58406178417a870904660cbc3f587ef10ca1e0c3e08dd30c11041e4f3870d0caa25943258a4304060c543218a470ca610ec50a863315d2044449183511b9a015c0928123066e0ccc51a84dd152e041c1f2812f06de035408788a91bc90f962a882030bc21e0c535826110021824164867908061b6c6b484ff0eae343c2be85b4820f290c4918dcd146a2a5c26e805704060c5452385e10e060f94097878314d609844008609059219e420186db0a0613fc33685490bee343c006858b020d0f9654b84dd01aa037c6b08b1b128a126c2a485811a1e325c336875c825f22ec3f187ad0b3a015c6fb812f063228f41f083e50b522d145254b898c6e1784101878314d62004304867908061b7c22f82c9171132ce31b8cb299831c1c6604ae9963e2ba272bc6c10dad32ce2f0870904662e6c659862095d328547298a9d0a2a28d438084d70df21c34319864b0c8619545218a4715d2259272ac2330e12015c72b4ae9881217845138a011caa267c1a283490676279c49189b900ae1484384823315d2297c72bc7f30faa2d641988b5504be0bf410282d3059a2d4a52fc84910da13e452f860895d308cc38485e1144e23f4500839d074e377c525887915d1395620485e104063734304892310c621b41a6834114e61f544f389b905ea2d641ef8b569ca72ae421d4e51845a3342727c69f0d1a343a726c15302f1392e139868d0d6e19da4c7c153131d392653385770e6936161fb8d8497271a5c5c94d7387ea35ca401c3f71005030e06c80c282ab00440aa4aa789ba2a9a369c7290e4a1c9c3694e47896a12e43174cdd906a130a66cccdd19b136163778d849ba718e46e943d5807a0f52203c3f3080d175e25785d68eeb01043ba4da987ee36a2528c70914a135be3848d6e98f712bc63d4d73895e35ca719c6fd1c652b662908ad8979f18fc5e74803807e200a695c9391a55370e12480669407232450149ed861e27b26e0c76b1b81323634f8c8c8163194c0584d75809635d2061c2ff018505563968154908318d44204b2396462b92624c2e71891361e6e18d869a8b0c246a245478e32151a20cc697083136261ba8d888f2f010c3cb48978116225a6dbc6951b6d34ce0818d3299e303ec6784d018d3a3402503c5f1140d31ae4bc8c6a8da7271c3694de58e5637926d6c04b1b5910ee025843a9c0705ec0ba8071029e212a121ca2d001e380a0f4c1e904850f56029804f07a926a617a80e713520cba722c7f30f79390e5708a4a9c831f5412d4ab781aa2ada71fc27306d538f634987369c772d740984e398ae215f400c4e03945a006400b884a913b202c1f3402980d6002c01b8029050e0a3c1b380bb094e05940ab415582aa0c4400a800b09022274701836a9c6f102427c4d738b3e35ca71ac07514f938ce27f8501006a03142004e31844621d26a1cd4309e938be2c7873c9ad711dc2a48d6a95b306a42b28ad91c5b03845c24e2b94e21c0a714c4c1036a172a713cbcb0c2138960a781789c4713042274e218dd62b22203c407081a297270fc6d70dba126405b84d49bf31b7c6fc86dc8c3b29e430e4e1d928203fc7044e1b8e520f343ae4e19977a1af470bc50d0eb538562c58579001d384e2818501093610ba708c66d0e05383e2018a6516cd38361bd837f12d1382e38283a90d661d32704c84d01e62502703c72318b1381628084ff01ee0fea133c2670cc5380e15e82769c030f146ffc6c10eb937f63838cf90f1e16843a74dfb897212dc3ad4df98cca1b22591c473096612d421884568c2f1a5459187370dee185a6fbc1b31bcd37d62d38df38e4e1d7a218c02b08613736290863b1b9937c60058015045537be07580df123537b61c9838513cd31661828366927724ec62c4deb954a170a6f4c4dd0a4a15fc6b54b5183162d426f3c0570a4604da6f2c7230e5a343a0f7c2bd058207ba68dc7271a3514be241801700320ffc1fe85a90a32144429781268627006400b800f09060c4c6714de3973e1cca6ebc20305f2035c18c4dcb89f21bbc3024d2d8bc634b2363c6c7078a1d72209c6090c0e)) (q (ReplayFast.packedGroup 6 0xd8a595c8b504de07bc2fac69f05390d7645a826f03de0d7434f829e86bb004c05a82c9073a22d424289ed1d1e0034595826f03de3a240f882110bea1c3c394835d02ee05cc2ad858501aa3a5474b898b13c627944d282f517d93a5e12487310ed63a5c1c3899d130e265c4cd89a10cf61c142f0863704662d5c3e587cd14ee21bc53286210e9e2de46b94e83829a30ca45ac013001a2cac13781ef003222d40a68ea31d053a965628b569d47004c0068b2b0d1a00622e6ca4104062672198c5cd0eb50ca619886e706512f760f7826f17ba0a7a750cc290b2108ee009800d165609bc16c823b03de0a5c108889a9d3f039c2b1851f0e6622c445587e710862e625eec26f03de0a74137801305b208341088643186623b43868bc78a660d424f6c1ef04de004c0068b2b178e27b414f829d03e207840f38211041a0b2416c8c330bea0534476870f0e46379459283631372267c4b289e7073a02d474c870702ee05cc523858501aa190c51e8b9b0c561da45ee87dc9d3b12840bb4e99874e3a6274dcdcd13b13a665ab8ac517fd2f1e7468e4e93db004c0068b2b04de07bc7448a430e461a742fa8211053d1b3e1c389a483df004c0068b2b00ea07bc4f6423b84761b3a590c013178e0b845904e8984263a2414f4e979d2e0e1c4cd898712962eac4ce4e9792ca26e45218bab148d17d6187826f06ca0dac0ca81ef002600345958c330be93a3e1878e8b04de004c0068b2b1d1e27b41b18075029a30cc5e3889a9d1f004c0f78e8f016a3a5c0ca8c329d233a441f34e9784de004c0068b2b02ee22d42c580189d131a447444e9593323a4e1c389e09d2306cc58689089d1f07bc1878e8b04de004c0068b2b0beb3a3c44d41ef84de004c0068b2b061e01d4036801915da2ccc2fa88b50e5606545a083d903de0b1414a86769d1f09bc009800d16560c3c1068bc713fe01d400c85f5116a07bc0ca80989d1b1a9c349801891370a7434f889a9d1708445464e898d4a0062743c68d05393a1627f81690a053a0e619829c9d031c7473fc73709421ce273ec3b115dd39ee00480131009166e23c859a9cf315dc2c48c9a9657054c396893516552fc60bb806d17e1293629c8a4c9cef039c27b4b8181ca2e0273ac0d918f931a61de83629893161c634416d98920fac0b64c05824e14520b6cc05068a261c0b68b349947192c30c86df0e1a125422a84d482db30144d18345130e05b4637837b1371301662488d7135e2fdc0dc882b19463012739c101035d39c636e84990dad39be21d85189cdb1ca47004ca384da0d8c0a981631cda0a72624cca31892353a69ac1671a6931266248ca305ce05b446b89af15da01b40bb8a5702a639b634f868d193531260b68ca318de26e462489a29ccf0e746a74ca382da399c65189b89ccf30147334e6b869a043270ac69b193530164b58e15180a26e2734c56309f530161c88c049ccf25ac1bf89a29cc701c4150416d82da30123a5c74f05661d2a5e2c1b100a604d25b5c3bd04ea0d920b6cbc51cce2dac731816d1cd60fbc7308e6911ae26bc576806d02e6295c2a784a1193539ae1738e609ccf2dac4d8834b129a399c329864b135626d46e6834d1215399e23c873109022dcc2c84e659b9a26d272ec34d01612f167318b6b178a3972610c72518412f1646b89af06f60e444d1896b05ce353c3468273178a2bb2731cb6b11ae26bc5fb81650386398c7348aed04ea0d8a731cb6b11ae26bc5fb81b91056071c4d98e63037e242c0b2819f0ab639744d8851f01ce399433c8de30f52215c2e584bb1cce1b7416282bf06c639a61bd89a29ccf039c329865513562db44a64de394ca229c6f14e65838e235c4d78bf7037220ac0b2816f0386399473386db0dae194c26a4e67858a0afc14e83631669399646b89af17ee06e44158b6b092e1b6c15f8c291cc1398e3b289bb078a1b047008c2b0e4a307464d4e61872225aa6bbca65173105b61a2816c96d72dac4dc416d82da261a45ac72b116905b60b6896b16d635da72fc6890c252dae2bd858f16d632dc64d4e5d8b1615e464d4d77872226e25b5c4a11aed05b65b589a302da1a744dc8c4986f630161a2898682db2dac60282e702da05c414e82a103c622140798d4f057a0d2c13e822b0ce231225b5cc0505ce05b40b888d7135e2e745b5829d054209bc44280f301960c44136826f1a9e0d6c1a5822b18922f2c3814b6b9376035446b86790d3a128434c868d137226d464d8711113e15242bc854b0aea09bc4d889b3110a1d9407880c5121634f42048b6b13553016173816d02e2235c4d7800d01fe03e40808033004e261c48589b105420a5c34c868d136a353c15e834b04fa25345768dcd180a26aa72dc26d052d39663968e3382a60d9a542c66b1509377e3908dde9c2b1c8c39b87230d361a2c64d8ddf8af61ce26e9c7390e6e331c6bbc57b0d16326a5f2c68b0e6d2dfe2728be48a4f0e9c1d089a30e4626e4395872d1936149c6e981b302521da438786f90a620e341c58387125a25ac4c38ddf01aa03fc0798d77110a22bc13782110e6619e45bf4ddf874e0e844d1872b0e5a326c03a853107ba1be437d85b71762087c1088885029e3894069812102e6126c24b81d1015e117e329845e8a4f156c2b185271361374e1d383a113461c8c4dc872b0e5a326c291851f1356) (ReplayFast.packedGroup 6 0x1c1437381df10aa218442b885910de1f9c3c4886510461d4418c82c70d6a039c06b8889110e223c40b881b0f661f5c3be8437029211f43c6822d04a2094c088846f097a1132237c705082611bc244cd010e6d11be52381d31429077e2e384890b91000e16982cd059e06cc3b487070e0a1b9437186e7070e0e141b783df021e077c18c87dd0fca1f8c43787af0f0a217453582c71bee04c409b8ce10222095c001846f0ade2d9c73b855b0cb216742d08779102e105430386790f32291c50a853116911e66391873a8cb31b8c2e487510986196c673456f8cb216840bf85c90ade130c413884e8cb333843c98787109e20d42b78cea8007338432c85a118f61de400186e18f42046232cc5c90ea2130c35a88131069077e08787050dc61b9c06a80e701ae12d42ad85db0cb223a43cc85c710aa218443787890ea20b1c37086b504a2222444387730fae077a3ccc59f0b4231ec69588fd0b1a23ba370c7050dca1b84163813518f6171c42a885710de1d4464186b50f32221c0c187b3028923a649989f1164e28022edc5db10d328d44a2858b0af2343a2edc723097215a6570897a897316342bb8589127512d625a84b78e461ce225ac1af146912ce3918d010e7512a66708789058e1c1c3bc87930f0e021c3c787a1109e20d43ec8119026a015c128847d0986172c2e4859f0add11f637186e708c6119c3b881df84d6077a209c6e308250bae2048b6682bf1dec40e415d84c60a5a04bc0ff00e205e204ac15f02ba171a047c4b30972023c23e8a2305d6277404a8919069e0d241a0895b132a26bc2548203144a1b6c16480971d3228b204ac08f096612e436a8653141619544ad870b025211f451184b5012a12dc54c85110a2e286c2728dcd11d2049a175c47d1446023c25a84b3096e12e41a5834d068a1b544ad8919132a194c5058dcd05d512a632184a8812f025c04a84b709721d846fd872907ad11f604784b30972192c36a447b84422ec2239c28d02e50d0e119832885230864731427985f639f20e4c1110a31023e23d847d011e288c640869905222ba2047c279039219e423e84730bf20d0c4bc86a9011e15a419d899506ee043c2ed83bb070627722edc30b0e460d922b4c6430ca6282c51289790bb615a41a282cf13b9176e4bc899513de20022b4c9af1aca25e2047c97903fe092433c8097011e12cc25c86dd05920bc419e89af09522eac51244a9896a025c25c86291c8e17cc120434384f2092425a847b012e12e434e8e4f0686289432186291c8e17cc74e8240868719e41a1441f840609721a1c5f9049212a44ca83431416194c1a4841f0a622c8a20fc4b5011e12cc29c845715ca107c03143438686176c4ee87670e2212d425b82eb096612dc420856910ce287c45587330ab614b42ea45db89523a522b4c56310d22102254c3430e2212d423d847d096612dc23984b91002219c455838713ba0b9c36e8393127612a450f87650e66158c17544a9896612dc0e3870b0bb50d0e2398a2d1bf61b4c1a1837b13290d0e5168dfb0e5212dc25c8761012e025419d834507ad0bae54c8a1a84f3256c13c82e317d909e613c895a85170bd41d38aee84f325e413c8a2908fa11cc354828b05d509e60e48279138e0d0c1b889dc868712cc25c84a884f315a44ca83430e4615a44ca830504f20d922b4c4b309720e0c4ee84a98caa2b3213cc097012a27b419f873f07b1072623d809708fa072434e8c85190209e46bc86790ad2256c0ff8c111c8e28946d2886d0faa12a45ea82c9067a2d5c4d744a9812e023c25984b9095136964ad8097011e20044ca8bd5068a0bc2608c95b0e4619e423e8643144a194c505873913de20044208ea3132a286c4ee833b1b4a39e24f7c1ff10da1f544f789dd067a26bc5aa8057069a24624f7c7d503fe0b3c5ab89af070623a619d89948ad3195425984b9159a27741a383831329072651481c9052325e414882ea89530bc436e42eb92f20e2c4ee429187223a52145c64d05d62f520e4c28b17aa28a434c8a23051e3a0c74b86791d3a26bc0e489dd0caa256c1488a1b0c6627bc47484a90ca6282c420886d070e04bc4ca834912310a464ee83871d120c144ca41c98cf20a2c34c8e9d135e0a4432a8c11145a1c4438486331446178425a84b712b608cc3298a0b1d46218c4338a7314ee22ac30f8a991436072439987410eca0ca450f81111bb107262b481c91232373474a4ea390023a52608c4b70972304274ece9d067a277274ec33b070e265274bca251d2e11f423986a90516190c5ea4e9788fa1a6431f8d791c8d3a2623d847d08e60e1c1c68995151a24ea2b4c55b08f611f425984b708e60fbc2ec8359143e05dc2b441c988f611f423981c9037e287c2b4c56912753a0e51489c71d0627747448e95868a2652744c37b14513a0e1ba89c697db12cc25c86550db92f762c7857b00312c862c3873893db12e425b875b145922d626e8a348beb0d74009800d0132053403c435d83de22d434f8bdc841b28c4073891e83df004c13781ef116a08344768b2a841b22d4009826f03de083416c85f4841b22d4009826f03de2fb474180b506ba0834590829f029a3a721aec1ef04de27b445a835d12a21a7c14f8211070e252a741c26f0be92fb645a801304de07bc1b1814d165730cc2fa435d84de004c595835d1d06)))) (q (q (q (ReplayFast.packedGroup 6 0x3540198035146e28fc69f88490fce2e6c52286410c2901ae347833d02d201ac265cb0b13ce0e444b74169821e361c664406b811e1a3c19e89c7000621441858729079a238c1ae8c2706ce35ec5a08153029a338c0358919099605a424d84a1092e00a460c8a888997023c347833d138e0d74001830b10a20f34613872906ce054c48c8d7b19c62d04035814d16761b943738e730a0e279c4ef80e70d3e27bc18c87e50f0a34fc26589e093df023c0f88c331511141e0478e7300d60c2c61383871c9e141c265c1bb099605ec01a84a68a0f0e1c51a89650a0e15bc4f6c531020d141e32589dc884b0404212850693bb088c213c4270c31271e6f68945070e24c2428cbb314951a3e0478003062a214453387391cfe1cdc2ad89dd138e043c59a837706f21c244c0894912522aac2bd80bf12f60c4c4ba868f180619624e3c9dd000604a418a885106a2299c39b8e7f0e7227b41e0808f182a30ac00c89c693db000c53387390ab6259c4c289bb03f60e3c384894714922ab405f8a370cb2285a4eec00314ce2b824e3c017001e120c1ff8401011e1d7c6158c9b001e1c2442f83fd1aae16cc3858c0492f3023c5fe8017001e120c67148518e62000c19e897907060e141b78851021e2c944d7c7391cfe1cdc590857312761a4c494497993d21c7474087390e6e25e462586930cd625bc471899586ee043a4bccc2b0af60f344adc93111d30de408748518e62000c1c1836f021e2c9442889850e7239fc39b83cd11c630ac3358c6a90a3023c001873106de043c59283851676256c1e683cb1202251c51f809900da214451b851f0e72039c00189470dca1b9c2ad88e90af639dc121884916b61f9c5b44851928e1634428495b86de043c1858731164a309c618873107060e141b7810f164a0d944288bfd11d224645e4875d130924660478c2513ae003c67148e99d02163c4a348518e622c9439c484f81ce2e1a409c4ff006a14023ccc4ff0a022be44fd40038e0e204c3cc800313711e6638388130f31000e3838813000625341a589a5104f0dbc08787230706205e39b869d12d5204e19f8813000625941c3833d12a1204e19f8003067a25441b7894f0e460e0c3ecc7370d3a25223ccc38707261e364d2816d82da24b23a3c51f0a42283a32cc6e701ce173437285211ced12962f8872b1c9511f629484dd0dc61b9c0d784ff01aa100c252400388fa000c38387051ba226dc19e89e48adf176c52144b589c6263a23ec08f00061c1423e89e513be190c55c852d0a6227844ec8dcd13c612d46cd89e6896b039c37286e71a7e21241c887e712de0c6434c81f1163111f63838705096a1c14383847d067a15ba2edc2030dca1b9c0738dcd0632285450787e50f0a34fa2e6ca91063115be4dc80bf1362190c4d58dcd136a17ac4df8e6088fb11f425ac33d136d11f604780bf067a26ac4d886431b363992001c387000508fe6e68b751481000e001823f082f2144083423f882e000c382823f14762dcc23e864b148111f6382823f08fa000c51d8b730c6614b437186e704060c643f18a6b0c12100c6d58a331b9a12d223ec0d501ce11f211fc003047e2ae429685290a6228bc5078dcd1b6e28e211fc0030dca1b9c2018ab90a3614b42948531145e283c073823f16cd12ce5c78608882f000c20b88510a36156c00187050dca1b9c2968a3b0a5214c45178a0f01ce39dc11fcdcd10920e0c51c87e712fa17ac11f4417882e041c2c38705096512d655c8bad142512ce55c83851285105e0018705191108fe32083190d462a3a001c7050006146c28f8c53070e000c28f85230a3616dc38387050e7e105c1c284a909ba08fa254c4810aee21a211fc23f0966163452384a9142912ce11f8943126e12a621c8c96882f1c14001851b0a460e1c26e8abb0e0a293427f85010806105c06a836f021e379455c83150dc61b9c2e68a4714820c643f18a6b1996182a237c1af01ea040444283fd1541035e68086991305000e00181f1040607ec06b846e88fb06bc519446f8e0a0dbc08783870966291c4c18a430d322c62209c4b3148e260c5218643175d035e00181b30ed21b942ad83850826039c73b8849108620443c48859026e171c12a80d688270e1c00181fb04061c141b7810f0bb61cac244825680071c1400180d501ce037c1b7810f070e0e0c25a85db0e56095c2b4858d1ba2250a12bc72b148e260c129c5f11c9508fe4dc89b10b1a24b206bc74707cd000e0d980d700061da437383190fca1e043d7885d10160b1c6fb8c7719c20f9c1d483ab0e8e1e1c0ef8cdd0b91035e373804f01c604dc54a831880070b4c16682cf03661da438286e3000612141c3838506de0f7c0878de504a616742d0823f097a122c243841301ce035c12b860b10da21ac42e84a8882712146f287050dca1b8c37383190fca1f8c3c28a6b091e182c12bc489148e28d450a8439153108fe3b481b3059e0b341698003070e0e141b783df04a61684242810f1bca118438387050dca1b9c23e83190fca1f8c3d7878510ba29ac1638df7026204dc24785cb0ef2044412b855b102e1e8420984b5023212cc23780bd148e28d44dc8945047e0404448447d821e118438380d501ce035c25a855b0b9621843c482c70ef2021c3c787a10fb2046423e846584a204d2129c485021e3794233846508c2) (ReplayFast.packedGroup 6 0x2f725fbc15317b92fc61e6830b06712a5e0ba8179031a02ac0e849fb8afa14944fd800f002e0ff454b4bed86f225125eec017001e006400d4bd583e209725e7c019044d2ee600782268853130c2e144238852108c241801700320fea5cec0170032003c42f46a18b121a8457b44258b1610925cac71d1b5d2da6088813496831ca45a04b5b803220125a8c79708952d06185870296770dbc4a74b358d16341a599c04700961452595c3d30ebe1d742d98b278d8202624f6c9ed12ca2c8e50a8b119486373451a4b0794ce2aaa57cc7370e721b2c3458c850a921d6a577ca1515c225d2534c5af14d12bb632b8b7a95cb1af45e784410c560f14566c1e104812aee6e68c6095431af43154a95948e1c244dc42eb8a420baa547ca410e1226d2526c9e1067a26ca516ca2d12ae18d44b14a2d8c7618dc50941e789fa186430881e70dfe17b4514c0170906003c6714a25866e2a72511c4df0f31287e1b486bd066a18ba08fc4dd023e145246dc8db0a21211e10d85eb108d286e3258b96811f023c5ee45f5811e17d21aec08f06b907be04781ee9417023c59545cf811e173a503c08f1d19226e047889a93f7023c71c49ef811e3a3a4ebc08f16a1185e04786168a5f023c2974313811e0c4a48cc08f17ed231e0478d9a85bb023c16e400f811e003a00bc08f002d22d60478c6c915b023c4eb482b811e22b216cc08f05b11d4e04788c68033023c00c40b5811e02d21e9c08f07a51b9e0478b328d9f023c58846c7811e2e72347c08f186519660478bb88c4f023c415456f811e2c1a0ddc08f168105760478aec8133023c04c406b811e06ea001c06b067e0d2c001842702ba132c2138e810e7211f44d2896f0e120e3c4f289310c9215ec3868c4b0d86385c503447d8e723a041c1838512d624a4384857b130231ac32486c3140e385c3864427862a1c7439482e082bb01ac1a5831515c20574170c10f06de22044f3415d80d60d2c19f800315c207ac38482530c92271c0948b730e1a2dec28d8529084e0e1c4f089d913be158c32c81f1191a023c324834b067e11f4005800900e205741708c4a88fb023c1ae887d0622053c1b58db91131109e50a8a35084e11f410c8c8c82bf057c21b447d811e1b9c37280e706ba224418884e50e0617ac52182eb10921f9c18c81f11919109e04788ff06ba04a4213889100e208640ae8d0f05c316bc271875f0eb60f44599812705c201743138518884f0c440a7836b04e636e46874253948e0e1c4f2423b8d4a109a0aec6c30be209cc0ae862a83d71b3c4dc41e5934a1c244f2400380d60d2c00189e910a20e0c1c2836f130a251c08787230e7239fc39b81698af61a4c121406b800604a418a868f00d60d440b481e503d60dec1c8810f12d61ca41e087090eba1af44c041eb800607944dc89830e120ddc523810f0e520f0457a41e5930a0e44525416982520c5403583510d1e000c0b4810f06f60de44dc8965149625143848a47017e28540f286f70e4a07ac3868b730a5228d44df856e83d718cc3208a430406373451a886908f9079604789b90e12291c094831506a2000c52588ff0d8e2fdc11d83e9078e2c4403681e508ee11e453e84a102f62e5448c41e5811e01b447f86c717ee02fc50a8965062a0794129800b02b200cc6e3415982e605ec2a7815883cb023c2f981e5052e07ac1388d1b0031079610981e514861c0c6e688b484a701b4120825304fa19cc33586c305ca18ac320822a84a70a5c14e8699045508ee0018a4b14361d743af85af04a505a60478129062a01ac1a8800302d21ca4592872b0e5a24044dd839304861c244a38a49047601d405f875307d60fa41ad8aed0a0e27ea3a9c08f0e52000c396872b048601d4480831513de0d843a949ef811e2404505836282d3023c094831500d60d44347800302d227bc1e083eb07d2292c48089bb07262bb4384894700da292411d80bf13f6141c1ac817702e6128401982e493f711d4032814f0176125c0bb49ef82d204a418a806b06a21a3c4fd875d14360e4c4f7892d0e121af44a149ef82520c541a8875d186235ec4f7800911ae1c2435e885e93df023c4f7826d17ee2e724f7c08f00ea27ba50dc08f0ebe1b9c4dc896511fe1c2459785b3148e28f445686c7017e0fbc04c8a1517ee02ac4a280df0f621ea452c8319173607c452186a5054127ee047816902520c5403583510d1e000c52589010726251c4fd8a0b84da2fdc6a749fb811e01d448089ef88ee0c543a9c2d91135176e3a985128a0f01d414b8c29006605ea0b4c08f02520c5403583510d1e000c0b483c1077e0ef41f583e912ce292c48089bb07260264384894700da292411d80bf0482285c283824302a6138c0bb855b0af215d451b85db0cb229140f885eb13fe0d5c381450792ce0c542f88273052e0a7433286910c562914115870b1b9a00dc0198a3702e61374742416982d21d7c2d785069233023c5fb8bf08a0f023c3ae8c3113ae094c1c989190a0e002446b84830e121b0c42f4919925a24ec38486c31285141e04789d70ebe30c4283800f00e209cc60a82d90539141e04788850e12217c36385b317ee22b45fa42539372343c38486c3148d05a60478c3100061b944b38a4b120226ec1c98709128e29246bd884b00e2094c121815306c60d9c13686ff17ee05dc0b985790aea)) (q (ReplayFast.packedGroup 6 0x8cc5ff843b0fd61fbc28887c109ae18dc2f086e90f353b76570897e9dab209c1d387690a663b5408782fb0e361d3c45f87f316b20dbc1a48edb9572267276ac7231daa3b661a48ed7998e1ce439b857b0d1631c276ac3831da71c8c39c87370af63b463458c849d9f0c440a78e3f002d3b360a9800e9d970dbc08748278682209a764c72304e60a3c60c873a904f209c0f58eb0904f209c758c349130d3a9e15e818e987b0dbc75a810e8fb708cc61e42d5846609e206dc0a7010f021c3ed82d480a318ec06d84090fd62084028844a94f3178431b823316b20d0c17f8111022e145c3cf84331ace188453c8bd088b72b7c01b845a97a308147534aeb85e61c045e8832c8b77087c19045b98b7616e41f382d304a22baa278c63717fe17843f58a5910ca2e6c27886088c3f0e9c119863717fe17843f587ef0fe229cc3f68a6510ca1f0442e88071172200430486210c3e1c6432d840f1ae5345602f8d148edf02842e5447188e21a1a08dc0f102351c663a787510dd61c5c38c86b30ede068c7584c038aee300a763c1f116ad3b1632588c683570b4c0d583e69d3b20fc421885910de29cc3a7885b168a1d442e187170e320cac25e8e9c8ad306b41b983e7021e0b3c2b44ec395c238e2760c03f00820ca275fc21f11093af6018842e9d7715ec59a4eb98c823aaa75bcae113013ad63918ae082370c4408d8c48888f112c22382510b7e0f9a0bfce2902fe1e5c225844704a212f41f38cc30b7a1d3a759c71710591e761888c48831f063c1ec40ef881229946058b7909ea07dc10284db0eee1e740774cff8b1e33fa758c1b50efa330c36685c3090e13d2757ce8912f933ce0f88608830f29dc53983a704662d6442d834314a20bf417f81870d66045c3cf87a319e61dc2756c7391cfe1cdc2bd868b11193aa631d8c870fd622dc4508ea90ea13aae2f58d570c5a00340f08c3e9d1f028c7474ea98d5608b4317405180a209446b3832a9d4f1044304447d80e205ec0b980390a9e11f2751c97f081225d274ec231105937ee0a78d7b0df2034a42dca7310de216a4d1c3a70742268a67acdfb064133ce3c982d319e531262728c4894eb08cc1f38a7510160bcc3e78cf50641384e70980370a053a66329845c9a2b10841118d149d2f003c2164e958d561d426acc5e10c6e3562747c0a70b9112e625c893c99db167c6764d9f9b3e112a3bfc87108121dfa746c37306de24aa514c0f901e2006a0dbc1b71451343626b86eb1a1a14623a1c7690e9a382c3568c7a8dd31ba43a1861e9b2f17842048d970c113a26570869d0e3e1c8439e858f17b93a1639187370e7239fc345857b17b93a0e34c8e7d8d1e0a82673c68b19cd39e6391873685772b8449441e9857607a22b4c7230ad139ce2c782428edf0f9c0ef85c905a61dba732c011029e2fec04c4e638d3631c2730c37312b6262271cce391c9725a4723c389125538e61c18385125137ee10a822510f92e1607c887481d31a6451c40db8aca29945c28c0b01b603a40fb87729bdf1de465782cd07cd321e204886514ca080c6434ded9616267c1c589689bb3252c1c38964959f2b3c43a4c878c12302c64785e30bca321a605c40910ca29946058b789b8f068c2e34cdd9b160b844cf4b3b9676252a2edc0f101f22242186c30d09ca048c2ed80d28cb315e42c58c708323196428b8197032205ca07bc0f7020a338a624c14f01a52b96572875e970700d430a41bd801e006466e41418e4a1c9c00c405b81f2016c0de814095d71e5c2264ae58b66026232bc4cd05de1b7a312c7291af511f624d8590800711f41a680030c4a0cf45c14625869a190c001862512462b941a58c1f120a247c05f870d16e62454294891d1236158c5758cca8c4b000c19e890b15ca0d2c60f8905123e195c39f871d017e24546e386251236332c436886b0fce1e1439c8b9b0ab637bc680890318922472312c70b00061c7419e811f155618944818d2b078223a26e3c71d00061c345b98529123a246c665886b0f0a1ce42ad8d0095cb195c32085eb15960cf41a58c5b0a522b926dcca4b0e0e26e232bc0030cad2bae5758d009b6b292c3828a468caf0d3419e86569b5f1d6c28686289b4b1c9c6da40b98172135268ac0f91a292e0e4858709124111f65c1800308fa0d3c4874cdd802e222a514c1bd013111f65c18a2919ba000c213838708fa0d3c491447d95c211f25c1ca29170628a46d18d789b37003c00b801910992c26584898e8a5f003c2974d8792fa1a4c5ee4b8399ba35e429981e5084e0e1c1c18a9515f21c32323c647170535e618a83509a571c743ae406185d206f40304d078daa02e436b4cdd94523372680c6e50812147427a4cdd99ba2ede5db87050e0e26da675c9e90e0e2692673c57b0485337632180031706195e49287071215192632486570875332e371863b15fd33262118b04945328a40018341161932261c2838302d31ce473f8737128e05a44c24a2980060d04487838507060dbc4818907121a0d74391830b0e7239fc39b857b0d2628a2586cb0d121d27ee28587028d8715c44fd46318d8617c431842e1862a0b824adc95b070a0dbc4974c838022002442f4c6d946a0dec4e44c338022002400988ff070e21f2613c9df070e28d2567c36f159d30662bd858f193530466de8502980b1c944b94c038b12) (ReplayFast.packedGroup 6 0xf9c05385ca8dd303b46bf4569896212bc3a842d785ae396a02fc05f0ad20d244cc456980be27842b4861f870e28f22b4c05f13c20e0c4be8e89083b0e1449f419b956228e20c8c17302ea01d4146889f0b21061e3ea8186827706bc281841d08762a6428a819b11b103f655c89e480bf017c07e89510682269429984dd0692262c38686330ca6190c32589d9087627944f18c3507c903f62b4861f01fa04ec1c6819082370dd408740fd868214cc02f85690c3e3ac41a4899f01fa06bc2bc858b18e2156c3b4838b12d21c4407e84dd0a062ccc1d38d8b023627bc395827307f601c401b829f0cf2199c3998703114a0bcc145461f8ad2187c4e3464793de1c0437c84df09c20ffc1b2842504e6003a30fc05f01fa06bc2bc858b0a6615a458582e101fa13742818b33023627bc1fd8071001e00dc139868d053d08f61b2823d06d515a61a4805f0a662ca42b485b9925616e473045db94e6216c5e683428b731c8c76145698a66017c5948c3d1c7111c635a882d111e12fc3be428b94e621bc1968bcd17c102e636a80b90dad08d61c58b388347260c1ba896c82ff0b3c53a40ef891611c2030c57b071e24c202fc05f13be01841a089a50692262c4a8853305ea23744ea89db15721c344f286330c96194c4f189d90876080c2f083e50812321c088860910e2145453587db09ae1d1437a40958a3a158c3b28be1116e22f453280ef10ba02545bc406180be277c4a883410a662ae44f289a511ba27544ed83490e1a262c319864b0ca62ffc4f189d9190e1faa02fc05f00c20e1408e406180be01844b283870239018602f89270a6601842ce8ab90e1a194c21d85110df23ab2030c05f00c204761a4894a80c3017c29980611572258a030c05f06822534299806081bb037463e406192ba0e9c030861b062a23244a989590ed21c34325865312c2255c21d84090346047428e817f107e13d20d1c4d70dd614543a78111117e1fcc451417f8a3a06d40d183a70ed229cc437828b0e9e08d43758cc3097a37aa030c70d062a1da4325865312c2255c204851d00c204762ad84b71675018656485c70dd62a9202fc53300be0474030817e83570e3451a417f870a0e3409d406182fe01843b483a70ad2201c5398bff18a5014628e81ad07ce06ac16687790f1e1e5c028445b86e6043a0bfc3850aca116c0948ab90692267411985a10b3a0e9c468898d0e1a18cc3258653133605fc53c8d6d0dd1116e1d3876908b615a4403885b18a513c6204851d1d3a388427a445b870a15941d381ad0ed22ae41a4870d133a194c42d899110aa14742e3411d80be0d0408e423d832a055a08ec3851d61017e02f811d03230d24495411d870e0dbc1c18945021e3ad4494405f98aa017c51a838700c30d244cb405f98aa209c02f8533023a08f409d8341069216745bf8191025223444c688d3133a37b44cd8643022e01844c841178ac61c441d387690a3a116c3f588571c52045c39988ab1086219c6a641178b42167c257867b0cfe31ec41982310f4a0cac19482ff022d0646325834911a626746f6869916320644582423d8b4216741d38769025204ec3888563069223444c6817f087a08f44cd863714f21fac3f788a70f821ccc649867b0cfe35ca11ec375021e0d245bf8ded06ba345443a417f931a234430d859d074e1da44c8843b0a3a145c288811109ae0d0c3f587f10fda299442e88b909ea38a42028742823b0e0c1c3898311fe23f4500859d0a660d045bf817f148e190c1098a4309e22854030c43900c22d24288811d0dfa02646ab823d0c5913c62d084af074e1da428e84090c76321c40487eb1042215c45b8cc1114208c42dc42138bf217ac06b86130c220646111821307f505fe2ce8b7f074e0e0c4c1861b17ce290c76588ff06ba224403882231a2a3a0c21d811d0a2d017e4138c5500be0e9c3b48533025205fc0c8813b0ac62f8445f88b70fe63b041a4898d133a266c22d86471321116e28e863b01dd06461d3876902761c442b18be1116e229c1a4838b0e6626744b48cdd0cf20d7408d8e31163105fe1d38769046605fc223810f0692046c4cf899b17c20e2c43988bf12d210cc3f9835d068621d408880f900e20642223c71b04f22a8c3a7417f874e1da430d813b17c20dd41c588bf021e1fcc1a4811b068625a4088835d10ea03e40388d150876064209dc349133d017e3b48387074e0e0c4c18a2711fa28041b7810f06ba176c299811b112201c475b8a4309e2291c321817f142a10e402f819108b604ec23e417f89e20e9c3b4851d081218ec7548c87086620243f5882110ae22dc66088a10462111c0bf44f184060e9c3b48bff0c6e13c43f58c870c3d3ade4c186991d6e088c58c8a469d6f192c2fc861b17fe1fb445c8be10e9e23fc4c180d70e36043c08d835d112201c41118d150c263a0c21d86fd023a1452643c51d190d315641383a70ed214cc75b8ed9021e1c6c62a88bf0e9e0d244cb8b1f0e1a2ae43258a331dbe28c262ac2fb074e1fcc62a4ed99d6e3b5639187391cfe1cdc2bd868b0f893ade75b8ed5021e0dc41a48cff92d22b84639ccff18e53b5675b87231db13ade76a88271d9614cc39183a707063b1476e8be715723ada5f3c20305ea08cc5ff86370bc21fac3f78a5910ca1f045cd86e917ce1e6a2dcc5b902fd3b7e17a859d0c36))) (q (q (ReplayFast.packedGroup 6 0x172c09b80a119d2110c26180590f1620f211bc58f0af6312a030c0610e461c8438f895b166a38bc62540618e722b8439b896f00c22cd20efcdcd03af2df44ec4001954a309c55280010c3d020632586990c261bdc00f404d871a24fa00fc1bb05d22a22000caa5161a0e1c61983150706271c265801f074e0f7c4dc8001067e3762000c39d06de043c1c383a713723094185800103e2080c52180d70c96184c37b8d7d06ce08ec7664001870e0e9c4dc836f021e147c0738001013631dc02981bb0f521eb437b8de514b2299440a87830d3e01d418c855b04c21bcc3198b67080618446c18b2280030e1c1d383a907560e740d9836f021e289c47e8a010a3e039c65787a1009a0c645698000809b23f450080e70de62d244788a4301ae0074027864b1afa04dc37b87a91c1e1842000c77d0366147c07383190fba1f943d7878510ba213c6fb8137009e000429d85610d9a330c2f184190231007e55289c70ed22c340d9836f021e132c1ae8383070e289c47e8a011866147c073831500be02046ec865505c6077c0f88317191a0cfc0f58abf0ea2044c20a8e9103ae021c151879f05520a9445087eb0fe21fb453287af10ba22e409b87a50e9a013400f855b0d9a1bac132877b16ce091c0fc84030c36104a0ebc0e70a3e06cc1c3865505c607c420a8abf0222044c51388fd14021da404e81370f4e1eac539885906563a3c11681d70b3a099435882090ee21dec3e382368d63290c06b8baf0c2600ac21686fd08a51056403880b14e61eac1958137045a013413241df870e289c47e81df067e26e20efc76901ce1db45c6408187060e1c51388fd140206cc28f876901ce0c5420a81df01020b3474888071012202c539886f14ca1eac4278df7026e285402786530d6207c418b81f5040634644018a43182e2d9a358ca65197a296440a83190ac21bb4478874d04271ac441741df862a039c3b4851f082a06cc1b7810f070e084c0be85a10d1e1d444dc81df03e2080c52180d70c962a2430986f70375077e3b480e70e32077a3a8c115157d1c66403880910de29645a2831883bf0e1c51388fd140206cc28f876901ce1c642fc87df06321f743f2886f0f5e1e1442e874f0ea237dc0ef47df8366147c3b480e70dda2d1456488bf116e22f42b0878914ca217458b4719870e289c47e8a010366147c3b480e714862c443ef83190fba1f94437878510ba1d3c3a881df997a1c640ef8eb28fbf147c3768b49168a2b2441c88bd0ac23392109c31501ce1da428f841506de043c1ae8387144e23f45008779042607c41018b1b1486035c05e864b175e184c4488035005600c437b86ff08fa225c7414213862a039c3b4851f082a0e1c5138a010366084c17a8b8d0fba1f9453987af1a32193e0278136882b0b4c63b8b5d1d21084e1c38a2711fa28040d9851f0ed2039c3bc82131012202c4078a5914ca20543d5885d06321584427813716921052109c38711fa289c3be8779137228040d9851f0ed2039c18a8e9105921f7c1098a4316920c643ee87e510de1ebc42e884f0a761584366864f1986178c20cc4db1125084e3b4836f021e0e1c07385f90c961a6456e8a47042617ac5828d7b0e1e379420c8495142a1b646fb86ab18ce1e9a56ec38711fa289c3bc87a10366147c0738add06321f943d78785109e37dc09b804f00033364000811895bb23f450081b30ed21bb4478801d009e35f409b8de50f4e1214437874316891f7e1c388fd144e1de40d9836f021e280428f80e707960f2404c87df148e095c3218b3b14862c4450a84d116920c643f287af026e01342988adc9693039c37988f1009e104409b8b9116cd2cee32183c907960264036830b0d32084c2f58b0514ae0a741ad870309ce032c687849b02f11f7e1c388fd144e1de43b4836f021e280428f80e70c361f7c52186370de2103c2088cc311e20c643ee886f0e861d3a3efc06d0a3e0e1c073864b0d32295c14e82730d921b6426880b7142a05dc6fb855b0fbd2c3602f8b0c8edb039c0d9851f157e045417a876c96171ce473f8b0a96733abc49f4b2990921f9c5c64b17970e105409b4b0b97fa164a552c36f021e1c8c548c38507062a4415d423780fa06cc28f8769013a04dc3d387ab046e216436681b495230e0c1b78ed3021d29e62c7857b037927be66387390e6e15ec4f74a758bda184a4f7c68b03791cee2c786a70e75205652c8d768f4b06cc3b48e770dd21bac06d42378e2e29cc437832b0e9a1ab411b479f8e2e0e9c358874d117e20443f98bbf07cd1db61d387dd0fca1e0453987af10160cac09b83e7054a0274128808681b7036c3a6464f8c9e1d3408c82a9162d193e38b86cd0f4a046220ac6f305ee0be45b380210ee21db43cf8815082a110c65885c887ef0fdc1f989f116ce244229dc51f01ce06cc3b486e91bde1e8429d88491cea2e6408c87e50f5e213a29dc7e70f12375c08c884e80bf017c4f7805f0a762142210c64f0c32184c2108d168a77017c29d89ef869226824b6c0d511b307c45d8453b8682017c46c834f0a7626ec4b38ab90e1a373c5588a49087618cc50b8a4507ca044454e48d980be28dc5278c8913d123267528b5891470d7443e482791561bd64338843195613d202fc34f00bd1ba62d08dc681b70f9c2e582a901b503b607684110dd22a4427d41b5836a) (ReplayFast.packedGroup 6 0x1e3c3db8147032911ce5708970832b206c17d85a1095e1c6c3b481950eea1dcc3f587ef0fda1fdc3e088b903b21d0c2f484bd086a188431b8488858f147c38d8ac90b42167c25788071012202c4078a730fea21bc53287ab10ba1d3416382f701c2039406c834700830cec02087210e3e347c642818f18ca249c717888c831f24b460c873c80831c6c40b82fb04f20ac43c78195000a11b413440258366147c3b4818f00820e6c2398025014e027c5d1448d9aba04da239c72315c223321cdc7690b421ba4564885714ca2e7a012c18f00821c8c1a9833b0366147c3b48347004a2154430885714e621bc3c48a65026e347c27d8b9f00421d341548472804b0d1c0d9851f0ed233842e587d90a3e1cc4166877d0f261e3c41e87ff07363b1476e8ca50986118c6748487091a20fc424802514e6065217bc51f0b9633b44038809101621bc53287ab0871010639181b30a3e0cec1a388170a7600f417b82d30fb100f601f803d0082154229dc1b30ed216843748115159221543768a5a85ef0d1c39183530ed20bdc42a886f0ad214ec3ec42f7860a03541a3832101c21c8c1a981b30a3e1da467085c70b3a14ec4a489271606087c39d82f71d9e20ea29dc0e10e6213be16687fa831f1c8c0d9851f0ed20f9c40388091016203c4088a7310de299443287ab0f9e21741638ced0dd2172c0c78e29097e028409b81350676347c40b83470fb212d606c80e50ad2098412c8233045e0c9466d877310f620bc31e87170bc61d343de865b09de182a0c7c51f0b9633b41638569060a1c8c21c80d501c203940c7833b0642347c7038365068e03340f184b509e2124c096878e89e30c144a48927043e312441d44738ad211ca21cc51f058e15a409b84fb19d20fcc21c418f8a3e15a4182872301aa0384072833b06420d1c68f818f08e71e3c0cac81709261f620c7c0d50e460a8c1ec818f032a0dac25a812d129211cc493412d846209640968328896b25ac764892c8927359c68c44918e721c8c6cc447f8efa20f40438057098510e62218414885318ec6054419890e122c37a4415898620dc41a88250f0e1c5c69243b9859e171218bc33f130d0abe00082af1296266402887691d8a0aac32a899b12562df44c88ad909762bec72542f9857e1b2217bc57b09690abe028800113320abc4958ec513363294159cb7d13210abe00082ab98e63b5a0d6c0571321014602f8001121201441a3890480a306b448e823b1206159402880d50aca3b1448f8b7d122a360433c825a83d71c8c08741ad923a14740bfcb7d122901460f5891d06763b14485891f0476240c0bf89210c862dec48e81ad0ed223044888917122a18ec60584f110121684028417f8476240c0d68ec5123e0cec48581eb0ed218dc0bf82a7920e1a7412dce7908b508ee4f7820b98be08262c78db083d70e741d383a11216243418587231c0e1cdc39c8e7f0a9e2a140de400180be000448789db13aa23744f088df13be039c11d89e7138e132c170839104b607c418b81eb073a082c4f1820303f208244a88ad7191a016433c82990542226403881818e5a054c49a836680b3158c38887650a3e34f43998de30bfa103c45288ab0f52215c449884300b2060426c84db03621dc43bd878f10660acc155866284170d7432586990c261bdc37f85ed06ce35ec0a9887d13ba312a0f5c51f13ce158c18b81f1138e0b84265835d0722039c46e89d513b607ac4a88ad7191a0a9c4f181f904120abc33c867b05320a8444c80710a8621f405e820a855f158c38887650a3e23744ea89db1a7a1ccc6f185fd081e102445288ab0f52215c45b89d91126210c02c874d0e9e14c426b84d909b606c40d0859d0a221dec3b8843910661e3c35789e4854f323432a835d11be1a645d7861305320a8454482f70dfa1bfc136889900e202640cc819d06b2263c1fd817101a507ae0f882e10996271c46f820313c6192c34c8b19175e184c4f284030dee13ec00f883f03d629cc5ff425b80be2784487851f13ce1d942b189c705c2132c1c8837b0e22039c46e89d513b63a7c40a86790fd6215c45b825b12a22b5c153839d03020bdc4f1867b0cfe0ee417c83b5055d0ee6073851f0ac6205442b81b10ede2a4a17ccabd07722ca465e42f78caa086c3098c8d0dee1bfc2f68e3318950a9e32a86790e221d9446e89d50e9a1d3c355865b0b3a1b6425d85cb03620a9c4f1867f18f60ac445082af867e2692153c65506ba237c10d8613191a0a641508a890dfa1bfc2f68c4b04da01c404c898f08fe04840b88c4884b7017c48780e713c2147c4f38563102a22dc42b87cd0f521c443b28e9f06f623744ea89db18ee0bdc0c082f913c6373433d867f082a0a9c157874b04b2096c2cf804f0bfe20bc27d88f10b9910563be8c7b107a10a217cc90f01ce147c40a87cd082a0be20c0c7650b4206046d34415854e0abc12c805718b6276217cc90f01ce147c40a87a918ee092446e89db062a0ee4191835085ef039c28f8563102a1ea463b88b70e221d9474f839111ba27544ed874d0e9e1aac32d859d0b3e168417b8dcd0cfe276463d85310d662fcc4f242f78cb6039c40a87cd0d0a124424984fb10921f9c18c82f705f2009447887710ef221ec1548d310d660ac431e805704b10096027802488271c7c11b423b8002018202cc51f09f6)) (q (ReplayFast.packedGroup 6 0x49449585310e162644714848d13361a6445986df0c261a3c14388ec861b043c495835d130e0c2c0d9851f13262634468876908422f14186814513351086088811906721e8c116879300a60962186c1b30a3e234c5c3813501aa015c186899110ea088c21041258bfe264c4c688d111a6267c3b48ded071a24ac1ae812510ea1a3c03885e91336123404d81bb01321cb4136889a8bd3088c74140db933e158c388805f121206cc28f899311a21da41c589690bd209242fe85cb0976195417186df0ad219e42a380da8bfb267c388876910aa218442b886f1022229c3a68e910e661aac16486790caa1b5a151c33f130e09244cf89090a3e158c1c6892b071625a432a82e30c1a14c415189908bd333744a583510bd224244cf85630e220dd428f876903662b242d0838d13262634468885510c2215c4378811114e1d3474887330d560aa416482d30cf2051436b864b133517a6484899f0ac61c4428f876903662b241c58969071a24ac1ae85a10b3a234c2e584bb0bd2201c404856910de229c347874d0e66049435586790e161b522f4c9090a3e06cc4cf85630ed2172c25d838b12d2264c4c688d11d2206d42f482c9059a21d424685ff13361c2c34c86de8547267c38889090a3e1da42b181b3159216841c5899311a2172c71484bb0bfa3a4406d8087117e22dc15182a50fe62994453832b0e661bcc33c84f50db2100c2048e27133518364b482e304920d744cf87110ed224240d98ac90b4216744c988d111a6183442a886110ae29cc43788110f12229c575874d1d221ccc1548679010e027c09b813501aa0444624829110e9183617182490e221da456485a10b3a172c25d85fd1d2206d406d8087117e22dc15287f3114e0ca439981110cf2144c272829107fd06b60d681348bff139409185128bfb1c44403880910de229c3a687330d562c02092c30b167e049459645e99212267c1c5896903661da42b1838d125601c428f8993131a234474881b505920b34246899b0d32088c15040a18a3e158c05045cd81e6171607f88908ad31c44403880910de229c607454796261cca050cced0b96123433f867b014220bc3708134828b158c388851f0f1e1ecc246885510ae29944538e750e66051433f867b0a8e2af2246c77d107a158c3888ced0b960abc55e84c30cf612262048419904e1cca157c67f08322f0a06dc7690dd2036a002c005055e12241c4897c89132b84391837313950fc661484a3183a0afc53e42af800a24fc59c8e8506e2272a0e9ce3b07cd01460478db10031001602882af000a074c1d3838907370cec0c741d38712074c1b8810e831f0fc4390871f1c2a063a17bc80f10ba06cc28f876907360bda0e9c7230366147c3b4833b068e074c244846d059e0c041f3880b101e1eac42e8131022a2ea417b44898e460fc20e9c34706761c8c1f8846d1752074a231c5691a32124c3768dfc83a706cc3b4851f059e0f9c407885d19da202c3e787ab10122194403886f102200f42318053178a09642e58e29022208b411984bf096a27ac0e989fc88db3ab449344638a3e14ec0d9803d01ca1da416783e7100e20244058a7310de29943e78569025a1e3c68f849287e3374c4964005855e00141d383a1021e1c8c19d8816860306cc63b82d30f5622720eec7f50aba15842b280e501b213b419d8cef0d9a20bc3b987b90602051c0ee425180421c6c0d9876907ce0b2419d8463007a0fc445f87890fe604dc128827887e331bc3b4874d0d561d3c4b8874313022df43218e1e858f13ac30541d9926603cc07f83f0813b249c4a4835d01e603fc41d400580be000402882af000a01ee2ad80418e720096390871f190a1cf2002c1b30a3e1da4012810f0e362b242cf8005008201ec04e848d036901ee405880f0f5621743b7813680831da428f81b300f6038419d83470042014c16983e7100e2024405880f102221bc53288650f561f3c42e81350b9638a425f84631a3e12d2010c92712922b8434e873d0e421c7c2c7888c800b06cc28f8005007a0cec46a4005804a043c3b481b3058e0dcc1f3851f0e362b242d084af000a010442a886110ae29cc437878914ca1d3409b813109f60aa401083f30ef21e840ec808718ca118e40b87210e3e32140c741d9864639d408c4041868e147c0d987690b960094002810f058e0f9c38d8ac90b4212bc19d8041129a021c15482a50e9a2a8c13c40418ed206cc163837307ce147c38d8ac90b42167c2578731059a1df43c9883d11061edc24487210e3e32140c782fb199e044c0a38ec50082147c3b481b30e362b240ec846308da27e426186871b0112262d084af0ed206cc1f382cd0f261edc1b9859f0a3e205c17d8ccf0226051c0ca8041809e04dc3d38a730fea21bc66f4005821e1da40d983730a3e1c6c56485a10b3e12bc07280d9068e001442a885714e61fd44378a6500821d32002c51f03661da42e5833b01b2039408782c707ce0b241b9871b1592168425781950e421c7c6428ec5031e00140438927129222341518e34800b0bec06c80e50a3e1da40d9871b159216842cf84af059a1e4c3db814703b200142368d1f04d21fe442441d985f61684257871b0ed231943f587ed0fee219445c81d90e861214243848b1b3618dc30641958fb211cc3b481b307ce205c1b985a10b3e12bc1668def0f26) (q (ReplayFast.packedGroup 6 0x1dcc40e87a30f9232bc08c8bc51c5212fc05087a7086a34b411c824f194d045e34c864b0c322d841508031806210b206dc1f7040a147c0d985630ed204d403987ab01b2202c42c8773036a37ba050c51f0ac607dc0398cdb0f1e2f1402987a90f5a229c3c187330c02097a039c51f0ac601ca04ac067012a147c0d985630e2207c43b48347067602841c6838b15920dd4257859f021e0c1419080d5013a01f409b87a70f521eac4378a651bc621643a68d1f09f6172c32d8603090e1a12050c1f1074e268c182838b071a0c844b5892d01e60d746a340958e620f7439f805f09d20d1c19d890512160e9c04a407d8a3e1da4180825505ee3632039cb870f5229946f1860309f5019e39f83dd09d2000400280db00e60d1c19d8067074e26e201fc03f1ad101ce39f83dd09d2000400280db022e1cfc1ee84e900fa000400280db00be147c1d0810f060a0e9c1ce83470676253403988610f120e2c1c6896b125a0d740508bc518ee044406a83211bf63afa050c3a7071625ac1c683a7125a235c4d689a711aa06cc1d0810f07560ea43b4873f028a02846b04073874e0cec28f81b30742043c1ce85630ed213a46e085cb0b3a12ec0a3809b1c5226ac298852700e60e2c4b5407391ae0c1462c8c3106ca033413682730a26145c04c80d10aaa05341fe8c9b0b2a01cc34f841b094d051e1d3838b12d60e8408783a711ae26b44d388d50a3e06cc18283ab07520e743b4873f091a35843258d4b171629fc6a886f7006a338c0638c5880fb1cfc1ee84e90002001406d807d022f0d1c08b409f928225fc1ae8e0880fb1cfc1ee84e90002001406d871106ea043c182851f0ac61da40d98ac90b420e2c1c6834700fa051c04e892712920c841ae821f09e220ec08880bd03b221544308a7310de20443c4832d06521d341f38135170e0bf4158809f01ca280a0ecc73f07ba13a4000800501b60d1c28f85630ed21c440d98ac9028e0dd4087838b12920e34493835d060a0274190821f107613c4090805f0676033454b804702222e2c4b0895300fa00f42d084af0b9612ec347812504da026404d848d03b215a41f341d9854a0aa44e041478a3e06cc39f83dd09d2001400080db068e01f401e8563028e215c0b58a651a3d051e3b4851f0ac606cc2e584bb0e7e0f742748001000a036c3888375021e0c141c5838d028e0fcc1fc89711266347c1ae883f1092211442181d910de204453588ab17161d346c6873313f21aac16486790c1218cc36c41478ed2147c2b181b30b9612ec39f83dd09d2001400080db068e01f401e871115921684257838b08420b2416982cd028e1e1c246847f106a130c130864b0c8629045aa8c4d0e85098638886dd0dbe1aac33c85470e99051e2b187110ed2122c24387331a7a22940728a7310de118a03ec51f03661da43888563159216842578375071a0cec4a688d5134e01f442a886110ae21bc40888a70e9a363439986ab05920b4c1668679028a1b5c32589b480fb0e34496838b12d6235c4d388d506ea043c03e89b50143192c277407d8a3e06cc3b487110ac62b242d084af06ea0e3403e8d8d036a0b340a2407d8ed2147c2b187110366172c1578ac90b42167c25788071012202c186886f114e10a43d580d90e66105403e80a080cf000400280db022e017c1348565128a156c3b4833b1372147c0d98a0111fa25940b58ced16fa041c3858261059e0b4c4c185cd021e051c033426192ca285402b85610ed226e428f81b3140223f40b58ced144e0f9c40582130f9e208c18084c116aa09842798449148e18ec2198eab148509a64b281b3140223f419d89b902d6147c3b485cb0976289c5be81070842285438582c9059e09a436f89830d32290c652843882d706cc28f876910aa2184539886f10221e246c684b508c5051e3b4830306e625144c1856105f61c6c51388fd140206cc28f860d0426363416482cd028e290c06b82210bfe05ac1504303875e2a8c1d9414790ca1fdc3c98abd0f6e178c181879b028e13ac32e83548427147c403880b04261eac25a426986e6251417d871b0a3e1da40d98ced144e23f450085cb0a76108416782d3059a260c3068269148608846a58d510bfe351401a889084d3219453287f70f0e20d428f8e750852130c233848b090e09a42f2860a8c1b1fac3d484b518c917fe5c586ff14fd118e3b482d3059a118a2e6c35d0b9a0d741828bb1043e22440a78a97189113be1ae847b14fe03fc0798400896b0394327421390de29cc68c84630dda0bfc17e874d0ee6084a21cc51f0a76108416782d309dd108628f853b03661da42e58ced07ce201c404880b102229cc43788650f561f3c18680e5025a118c0298e29178a12fc25a430d90161eac4048a65100e21bc0d9851f0ed20c0421c41178002001406d805f120a045c1d381ad8676242a08bc0050002036c04ac05f0002248c19d890b071a240c460891107160dd4483810f06ba33c423d891f02fe045c31d8094824b227c75040db80be036c1d38987067e24244a5812507420e9c1d483ab073a267c2b187110a3e1da443088570f121f5453288a71cea1ccc6f6838d07be19e40878987061606cc28f899311a20c34210853103590496484899f1b82167428f81b30742043c1d3898707520eac4cf85630ed2172c25d8993131a23444698ded071a) (ReplayFast.packedGroup 6 0x5d40cac07500da15bc396816a82e315d42c2816b9d9e1cac00b4147925a35146a38bb0828b160c39a413189ae30b206dc0f117090306356882e80f7178431b8ca0800f001c10b820f043a20c2003c949043e084441d4005800e00144af873f07ba13a400083471331013624e8038800b001c002804d03fe28e41c58ec51479019e539886f04f239443a6404d800e25f40268a3d1d121a7412d893e809b001c39f83dd09d200044cc800503e201340ad80671a422ec408d4067800e01344be835d0235001639f83dd09d2001c0028a3d02360f7439f800709d2001451e838b0e7e0f742748001000e2664182805f123a019c0028a3d009a056c3b388f512fa0d74690833b064226cc10f801b029e06440cf8125018204b42ad807b01b504b60a78a971c4a034c03a86f909ce3b3a060c00707ba1cfc02f891d009a13a40008999060a056c1ae8d2106760c8410f801b029e030206dc0db03a504960888c4881b704c403e89cd0f4d01ee274800711ea1cfc1ee800500be247451e804d12fa00044cc815b06ba34841828321043e006c0a78191033e0cec03d80c18a4231240908a0f152e074404680af016e0f645fe8081093622b203dc3dd0e7e017c003891d01ca019c2748005147a01344be835d00022664182815b1a420c8410f801b017a11ec51c833b13661c443b389f511e6030403d83e7100e20244058a7310de229c3e78be10e9a1ccc0968b570cf619fc35a882d1112221c2a287731ace17943dd407b92fa0d7400d814f017a26cc1a98a3d07ba017c48e89f511e623d450e82c9059a0b4c06d88a70e6619ec03d817d07b2023415e81d1024a05d203dc8f3143a1e3c03d87d704d5036e3f5807d092604543c740c187ba1cfc02f8007123a039403384e9000a28f4026835d00022664182815b1a420c8410f801b029e11ec51c833b13661c443b389f511e623d450e8dfb1af60d8c0888a970e5a0a34136859102e6126c24b818d0132026c05780c107ce201c404880b14e621bc45387cf09260d0c3a68733025a221c33d86b4818301f453288650102283c31d8c0c810314c422f407d8fd61ea4232832880f727d44798a1d0f1e1dd44fb84931ace17943ca87ee80cf1cfc1ee84e90002001c4cc83a700470cec4d9400780461cfc1ee84e90002001c4cf806700e70aac495406787ba056c2dc40519d8a266a01ecae112d1008e0118347000e259403381f1007a043c1b9805106421bec236405180460d1c01e810f06e6249c003896501e603fc41d892708da1c7c3908050807b0d1c011800712ca1c8c23683890fb1008e040851f03660cec039806703e21da4060807d021e1c6c1b9802306420bcc0c7803d060601ec403880b101e29cc3fa886f0f5621745a183ad04f22d6466b874d096a33b4089822f049a04dc67780db0b9613b46a081dc81b71ddc23887b70cc101ee040851f036601cc1a3833b018201f4087837300ce07c401183210df6063c01e87691b1a0dc412a824b05a611cc13c84470aa205ac3f881130f5e12d403d81950b95008e040807d021e0dcc060851f03660cec1a38073000e019c3b483dd0e7e017c27480d5031e008c2ad85611b86036c403880b14e61eac13c824d026d036e3b4830106e2094203ec0c1010201cc03381f1060a1c8c19080d501b62ea4011c51f036600f403e8023026e0fcc08ccc990f51036e04087690a3e01cc03381f1060a0c8406a830101821c8c19d80db05ee15940c740db8ed2363414088168183020428f81b3067601cc003806703e21da447e8a01144e26e40b580c1021e1c6c17d830301b6035406c80e50642046427681451b1a201c43781dd1126197c3a6414585f61c6c16682d30f1e183466d81db0f35046637f8769021e0c0c17d871b0366171c2ce8119100e29cc437827915d62d643a6822d0e1633445234119944e280447e81b303e21da411a81b51bde260c3b981f71502290a06dc1b30ed2147c0b58ced0602008c2b082131b1a095412581370fd209e2060c0070ed20204039833b137206cc28f8a0111fa05ac6768a2700ce07c41ee873f00be0c1419080d50602008c2ad85650ac2251410985cd1b1a0a044c140238ed2147c18081b300fa0bdc09b8d8d0f4e1ea4539886f14ca118c01184fa81030f7439f805f000e248c040823b120502860b8857b011e281c138829e8103116c1ee873f00be0d1c48280071246019c3918ae11d8a020204ac5c5128901ce003807300cd020648f81ff120d01ce1d383a10e7e043c1a3833b137225343918ec5102e07fc6b04007812a1cfc1ee84e9000201cc4a5856300be001c6c587310bfa0a8a039c0950e620f7439f805f09d2000448480071bda362c1c6892b1326263446988d100ce07c41248351064601cc040899a80e7158c38887690366147c56485a1040a07dc039877b0eee1dcc41e87a30232036c02980571bde202440788a710ba1ccc2e5867f0985001e04a873f07ba13a400083a7130e017c484873100ce07c419f894b1bda0e34495800713360e9c4c383a11312234c04040079326263446881f7040a1da438880730ee632bc3bb87a307560e9c28f800710c204643c48bc480e7147c2b180d909b639d4039883f1086030445588930bf61cca003cdc10e921da42b1851f0366172c67681f7040a0e9c1d483ab07be1c443bd8777000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c2968057157228cc5aa87cb14e6216c1a1859d101911965d8845786ba34ca153c5ed1cbd0936114842f093a0a6a11dc03707f506b63558e708273093411d82a7035a04e41ee80030e7e017c0f5824e849b08ec15381ad070e04e639f83dd08ae017c126899f07ba1cfc22b805f0a6608e455381391539115e3838456849b0d3c12641ad854e06b4001800507ba1cfc02f838703d628d20d6c23b035a265a153c23b054d117626e8aa716e619246de42a792120a9c23289230006001448d845d0b1a0e14481445d8006001422e891a88cb0e1c48442a79212000c0028529123508ee18a81ad047509862f08e4516b108ee1a4891b06920984491823b12060e2415344638d36317a22ec7390e7a1be462f849d09fd09861a4845d07ba0e2c1c689071206040c1308375121a0c145d8821f111604b42c5857902d5117629b8ab10a6e0d241a3845d016213747098bb108bf0dd4486445d8692040c22dc38d120506b60028707035a242422bc341130d06b60028707069206b2223c67f0c0911060a78359021a00cc4ff44398ce607b42fb4431801e0064671418586422e0c611412382461e720c1c86f14e606140c18b450659105620a8aca805311dc01444218a3a302a20dc6351b2d105e38e8af887531c241d4441598b61102208c63b1ca904be31d812e8053022c014440f8c76321a1fcc52908dd0fd62588470824b0c4409243f38dca3432077c4ab01dd0f9e1fc8d2c87cb0d7470143b380062afa1d7c0090bd10eae5568ed4875318dc3ed43a1862237ea1aac20317550c363b38106860f18e41f24303800626a217bc63f108d0bce1a58e5c8563000c45040db81f6036a157c3dd19b90aa62bf8c0281af17e406b42a589d212a2151c69d1c9d09c634a8ae884c30c1c74542398a5a35d2114c49f1d7904fe6b3832c823b199c2fb4025869e0d1c4844005800a0094027c65516e500960028b75004a0014027811d03d6252a08ec11d02520094002804f09d20424087813f06e6249a09fc58719a62c8208ec025000a013c48281eb02390096002802516e20014012853d09d204fc0584025800a013c0f5800516ea08e40948005009e13a401289910212043c1b8873115de25d438f872104d6069e00b800f16b50096002804f004a266c0d3810f05563a320d3c4090c761484391825b125603840d387a914ca219427d8afd1b95009609484e90212043c1b9837104c2161c0128b2082131c8c182825b15c21ce439b8e7f0ae61a2c00b800f003208a4084832084c32f4c13582710e72098439b42718e3e1c8449d426b8b062d8a128c25b1c8e094211cc005009e07ac00282390a7e2ac402780050a7e2ae41358349133909ae135827106922642146c2cf1aca19e439b4271800a18e4146840904d209c434e8ae10e7a1c7c3908583069231c2146c349133509c61a4896884d70d047584239800a2dd4002804f04d6241c48a891f0c76102411c890b04d2168c490426b8d3a2b8439e858318bd09a62f082cf03fe12cc5ab41eb86de07ac1c28383135d09863498573127509464b483530e4639e42488e7f0d26094212dc587096d09462b98c70809f0014027824f8b6e105a10bc479172504fe6ba84cf0a7a194c22b845d027e10c45ec8d48809f0e1c002804f12960e2c1ba838d021e093c2d28216849f249c10e8217000e15d4273898e842f249c4a4821d013a096c003404f84a2013a0c3c7eb0fe221943d7860912da04ca027c1870252001402780b18a7a35d4058404f800a2dd402741d392ea08842778d451cf504c646b892d09de25aa08bca7f1a961bfc69c8b8a8183088408b404f830e04a41ee824f06a2001410b838d16e618cc027838b06ea06d4087404f800a14b421d8b4d0ece0e34094871107160dd4087830503a609840988a0913d6239449b897506ba09a421a881910360304027826b09ca201407f821f176109ae1198dbd0bb62ec43e58bd4809f08cc2f0804f00a6359c24987eb0fde21943cd87c10c1207dc6c240c18bc21c44208840f1ace2d643f587ef0f361f0426c80c10fb509a64398c930b3a21e428b87f302220d0a098c5e10ece148402b840904d20fd42568e55117e297c0988be084c3098449642699b3e324a130c96b06ba051c10f831f110a096e0b882559c4a01d40b541d3860a250c0e98980842f10ec1ce83a713460e2c4b5852d169a0e34496835d028e087c18f82171109093e21d8005071a0cec495838b12d2362c2968b4d11a60d74127833707920f2c28a806b0d1e026427283ff09a601b405d802711360d640b9424f91a6309463884c90b0a01d42ea85dd0b5601ac1368a0a830f061c325824e830f061c128c643049f2dcc0024187800a061c484824d871625a4469838d1b1624ac1ae81c101b6083c2ba858502e231c443a827300e2226c0b9814d0d1d061e0028bad047200141c58375071a043c0da8a2d06920c143b389211182244448b890b122a241c48185e108120d74678832103e21824431818710d908e619d8341121102564a280f30129087604e8bb0836b0c144a0897f06ba38745d8821f036a213210bc171115a01d4712421380d605da107c35d02f605d4038814f10e907be0a7817102e907763968d7a83b7015c12f41d99bca38cc68741b5802206d20e9c1ef190634e45d8821f10be06d60a781711c4a) (ReplayFast.packedGroup 6 0x141b987070735063e39187370d161ce45708251031e0012128c3ab12f60e2425c418f8e461c1c19d88170712063a084c0bd0a5a04242178005081a02f41288c4e885f000c3828eda84d7264450680030009042605e8b730c6614b455c813902521cfc236840d067600141358a0d021228cc4d8897b00ae043c1678b64881b13746f4857f155e13fa128c1eb04a10fe61b883f8880f1cfc000899687f333fc495426b84d62b8438f8d0a879710ec52943c99ca6047a18bc3170006001419f89b0854b1464066855884471a0c33e883282771cac4b941038f0e20d426240bd817a040c09d86510e7e0cfc6dc8005172e28d209dc103054a02f409c81290e7e0f7409d810f1b1236e40028a3514a610ec11a83511a6e260a09dc1290e7e0f7409d8db9000a28d426e8a53087619042f58351060a0f2209dc30b027619042f58223146a13741e4c7030e561cb41388cc8844700140018ccc82771cfc6da8005146a14a409d4103817a04e40818223079204a439f833f14a60d1c21d82f71bd90f261118103017a04e41e4811b02521cfc1ee83cb09ba294c21d86410bd60d4418287030e561cb42118503063e18521e5c73f0616137409d86410bd60cec381872b0e5a108c58285030c2a1a5c34c8033179d04ee26e8b33061610ec09d8a9d1532325c06285490e5a36ac40987030bde0fea1e4c52902050c3610d8a8080cf1c1c033422382062acc05e41038e7e0f7415281030247000c00041038206119c0028707067e0d1c4c34103854a02f409c811b0246265c325838b071a25ec49e8d4b0205048e00287050e0e048c4c389b7071a19041c581308247001438286e5071a192c1e485630a3e06cc19d830d132237646f6892b0bd61a641ae8a81160a088c201887509ea048c42480d50f122db21e4c33b13310c961c5897a861b0cec4ce42a596ea02f212bc35d020734cc23d40bd827202f40818315061a0a944b282af02520cfc1c2852909ba05f421d861b128a23fc27483dd0706132c12b835d10d20e9a152c103061a285409c8315017a04a41ee824900ae093c51e81b30ed20dbc1c2810f0a520d444a28a43142a18ec101824911fe0c54192839d07960f24537809905920b3c4c1835d00da0a941d384e109be2244151810114ae05e2152c4e9054a21a4139889a874f11c4280432587ba251447f84e9099630941ae864710d20c92186c38702050a2e34f86de849703d4080801a8207040c4cf824b049b0d1c4b2424b827204a405e8103133e0cec0be843313720e9c39f8db90a520c3426e8a1511fa28045138a430c76093c51e824d1016216445c8d8d05920b3c4c1824b0ab606bc6d58813063e08a4217869f0541092e16982cd0a4606cc31d8057074e14ec2e385cb0b3a12f42eb85131986178c088874d0aa201f432d824b10ca181a126c52300ae1eac4118df7156e112a081c24d133602f426e8529027204a419d817d08760dd41c5838d021e25fc4a084a50206173a126c0bd027204a41ba838d021e093429484dd16660a2c4a58ded12560d7419f817d0876129432c832588e2173a145c38d07160d1c04e8e13043909361ba810f071a0e2c05e813902520f7412483f906a213742948305081a09340818464849b04a40be84330a521374599892d126e327449f88c5126624a449c80570c76148c14582c9080e156c0d78dab10260c9418f826f0499101e02b863b0a460a2c16982cd0e0e0e9c38887670a762b243c7859d0a26044409a87a70f5a29cc3df840709250c964098e0485171c1c1d387671b1a201c405828b0f561f3c09a832504bd0fe61ba810f071a02f439f852909ba2ccc19d8ded12560d7423983f907960cdc2898d6b0b690fe6294835d09ba2ccc239832307f2309432c447f8b92364c22644738b022ad4238c4ff102603d41fd44659c262a32206c129047205f6294811e824314a426e8a991ad6325a05ec3dd017a000c0028c26817b02f40908997000a1c1c18b4121868e02f60be8139017a1b8c3728121132e23444c689931336267c4c8894b13321d9c02b8521081218ec2b181b31a02350c4248845108612f43c48a6b10b237dc25a8ccb0c0a33b406c8c0882431c1c090833b13610486383812107e70cec4dc41218e0e1b9409c833b136a25344d589b30a4210242b1838b194a13d41ba896b125a21140878a6b06ba332c0f88146817b04e40be8005132e283451a8a3112ba28bc1c5897b067626c41c6893d07e602f40f8837508ca272205eca2f00ae28d41c5897b074e0e3449e81b30a4618ec4f88a1902520f741ba89c9060a0d746998bb1043e225400880bd025a053c3ce855b03220444090853b03a2298c2a8813501360b343d687970eea1efc203c40d08950fce1d381b3000a2834291863b0e221d9c02b89f1143223bc30d812f046610ec4148879117e15441d48bc11c16044408986ad0b3e0fcc2eb8261089e0bf4203446f871a24f20bec73f02fa119c002870708da0c5a233c347132d05f639f846f08ce04e40948005132e23bc50c89f1141a28d4518895d0472015c19d87670e22081431d89b1074e14b455c8a33025e08cc45f8be11c16167428b85110222135c2728d1304c2049c1698d6702fa1e3a233c73f08ce11be382846d0b462672236c33b0b462eda233c139000a265c5068a3512ba08e43b3833b1362)) (q (ReplayFast.packedGroup 6 0x39fc39b866507c3120c21743a387c60e8c1f9839d017a293c3af83e10eb90fce1ce839f07e510c626c84f6885f005c21843f3867602f45278d2b0ebe1ae42d78e8119350f8e1d1839f009a0fcc4cf43a38746013410e839d06761d7c3ae899f07c316bc35c83e287470e7402683a3043a13a408783e10ebe1d742d786b908ba0c141d280d501c2118473f842e88c30c143ae86b90d821d7c08389450a1218943818365064207b445d827688bb267c1f1ce8118e10e963ae86b90d7a1aac3af85af060a0e941a381b307c63a04217c739003225e21f1cb7d020e285454a8a4712ca14246f382330c721c0c3d385df03250f864dc875f0eba2c7473f85af0d7230642c943a5947a1d7c3ae8e7f0b5e1ae45ee43a3965e087638e872913a1013605e821d009a26841ee8bb2843b0134398821d05bb1ca4157421d870e0872145c4cd05d20a2a10ec04d11a608741ce875f0eba2cac2d786b918e20dd4266804d073a08744698731021e0c2c1c68ded11c60d9c495835d0d3e007c0a7802910e90876026821d073e0f8210ec04d073a043c39482dd07c20e8c1d283e3070e08743898715131a23444c988d30ebe1d7435c86c10b5e16cc6388099090a306a10ec7311bda0e1c1c6892b0e5230c46bd887513320f843988ded070e0e3449580710ac6234c3af875d0b3a1aac35c86c10d7a37044ce885510ae29dc45385af0b661ccc6388099075e19e4266899b043a0ea46ec43e1870e261a16ec39d085e043a10ec2dd0caa1b7a042c5a90ec2087435e804701090876264858504390f7e2968be8874318dc6ac81ff1c8221b210ec7610bb21b0403540858b521be42958e6e810704a4296823917d101fe3af875d0b5a2c9a026c11b073a013403f838d127101fe05e8a2b0e5223ac235846908c20214041807f060a35ec1c58d1d1862046467140c38aa62b02026c305073a02f41ee812907be0f841c6838b009a16dc28f80c30e521cac3968985128e090c1ae80750232212c079814f1a8a0e845c5812d02e607c45228497093606340e880af02af0444394821d1b2a020450b411981fe16ea061c38b071a0c141ce80bd06ce0d940618985128e30c41398e591af6053442584650485030e1c680c302320cec496411981860e341c58929060a0e741b38119018e2e2c068836504e62ec43818a710d7a33ea08cc305073a0d9c08c81570aa621fa08cc19710fd030e1c6839d018604646188d7b08ba0cec75f44658d3e09aa08cc305073a0d9c1b280c304e630c46bd8e59009a0e2c1c680bd043a04645c58bb103e2087c42683fd0ac6147c2748ce3008a21fc2ce8dc108c6215c2148804823302f410e8563060a03fc671804509061d7407f83fd01aa13a408c809f08c620146548df688c714c40a1c65315bd046607f80d50a3e08843528d350da22df45d78805080604646fb40c38716030c19d896a81870c141ce8367029a050c1b2804d07160e341f080bd07460e942318471119a004c0ea81ed0132026c3c78971119a336c28f8305043a1c0c26b8ba1107e21240618789096a1dc2231c30506ca0afc3ae404d87160e34182839d017a0134394872b0e5a11cc4808a3f130a251c121806b06ba09b41b18161029e0c8410f8474809b0e2c1c68305073a02f41b2804d120228fc4c28947186209cc1368e591af6212c121806b090d01361c6804d073a1192026c39d08c604a4398830506ce058c0b0814d1af639641b283dd091a30c4139826d165e23d400d8bdd03a2275c10f80af009a2a22246cb370b521d8c15f8bc9002601aa231c39d07160e3405e8462844b03fc112832080470c8c01144738e521cac3968a3f130a251c121835d0b0a01d41f28177018e03fc4254463860a0d942318a3f130a251c61882731cb235ec12184871095118e2398462890f161403a8c7488e730c41828b2f127e23d46908d7b0b76338a011c473165e008a239c33b137511c65e4875c88db050c0614465965e24fa231cb2f12f908761a3821c88bb0cec0a3c14706ba24b20dac1b51471087649389670c4a001e003821c885f1ca459743e787ce1822206c721002d101e12883e70c12302430243f98e5638fa0cac305002203cc712819503dd0e8607983a084d70024038821f1cf908d61c6826a812b068c6a585ff012a0dd467b892e834708d40d140319bb237b4326869904360b8c1508baf093e00c21e5cd9d0c25045e08b89808737232c493894b129e13bc4a443178e3e366a135c385133d09462af8d26841f118c39e418f80220024445413981b6083a07bc5ef01ed02f65be80bc821326041ae816b10bd02f605e813902521cfc084818f0a52094419f8e5314a50946294833f08b9063e08483dd031e0c5c3838005009e101a0c7c3470213042476280bc821302f409c81290e7e0f74084818f04a2252c001826b000109460848139025209444ae8529157210ec19d811e84a30014383833b1299063e296818f1296000c002840d12b9063e296840d067625744a687070009042609c81290e7e0f74084818f04a209ae2948ab906a210ec0904251831e042405e813904a2043c1b9836f07f10946135872315c21ce439b868b04a20014001899b13320aac652892a831f042409c81290e7e063c2948ab906760f2a0c7c0bd031e043c1cd837112f631bc570854d0e3e1f142c78c568737) (ReplayFast.packedGroup 6 0x293c39c857b0e6e020c08783711da1020e00382ab000e02f45278461051901765708bd2807b24ac1c4803c80730c4400f403189c616bc28940238ca22b6a00fc35d029e13941fc842e800f001c1578ded046a1ca400f88ff128a008c18583cd184a35f422e81d880470f7409489b9049e28f40d98351133e039c11a89451bda0abc02684e904920b8c32a870d0a360ecc0888aed0062008c35e84a51b4a39c4687402385c60d7447f843b00461c041888519112216bc151829080470d7439480950dce0a2c0118481090d008e171835d054605ac1488ce2803f001c1578729046a37b41c388d312560d74011830b079a238c0dd8c251cb235ec6388875099a1a7c014801e8047001c1c383dd0252008c4cc85630ed60d4432a870d1bda0b8c157872915da00e435e8e19094a369473886ff07c100e66f682e3130e0abc11a892b06ba1ca4094843b00720c4443a821900e20a4464682970d1a0d5c007875f0a920a9201cc4e9049200c44cd8991133a18d42048ded05c62664157823512560d74469872907ba04a404a86e7013601b4145842b010e027406a80390106338a01cc05d043200e204ecca9170d021e4cd899d0bc21c24124851f1bda0abc11a892b06ba09fc02681290222045404384fb09ea035426b879d0e0621d408e8290810f264c468883f109229dc4088e911b76021a04ac7290ebe0d942848273085d008e1c388d307ba04a40f040078676008c003834712ca025404e810f06e603044a2409d947a147c1828729137223f44b28a01144e2df42358a15148e28b402b84090bc204bc134882910da21e452f844f10820ea426c865b01dd001e19d8129068e0dd408783050e520e2c1c68023012a17e427483dd16fa11ac3a38a2d000e027404f89b311ae051c4d5892d0366158c0f8821f0422015c2148ce30f5203cc5b4879c813f1d1c182838d013e24fc08b8936813f1d1c182838d0bf2013427483dd02520d7408c809f022e20140798082822f1dac2b181b3009a015c180840901aa0c840f8842914de1ea43e6882105a60b346918b5516a1027e1ae8747141e28ec690801b00ae10242f08233024a061c194409d8e8e0e2c2fc804d166e25ac4b889751d4625dc4c0876b060210442f080d510da33cc1904007860a249c4a48007013a0d74041c12d09ca166c2174023849e16dc05e8375021e1ca404183cd004502561a381b5013e025408b8a4306ea043c19d872908d62a3a08bc347022e0cec54a846b1a6e1ca40d14117871a0e2c1ba833b021e192c09887290e1211ac08b409f8a36147c0cd4095836a027c5218b7d067626e43258a3d036623fc1a38a15012a0dcc0708389043a043c1d289830dce088454d409592ca015c19d89b90c9623fc0268945012a13bc3948305130611ac11282cf148e18e4119855104be04443e987af026e0354190879d042a338a04fc1b5068e13a41ee8129071a0e2c1ba810f0e520c140e988f9128225fc08c835d109a027c6a2812d029e35ec2cd836b03221b9c1478287016e1b6c35e8a710737139438141d386ea043c5be838d0716192c1d1876b067604c418a837507361ca423581d287470e8c49f41d3860a0e2c1c681d3127e24dc494830101aa2e2a0e9c38b0746074c0d98305044a0e2c02680570602035419085ff042a260441882330f3a04442a843018ac606cc026830116da1e9c3d487ab14e6299442c8d3f09f633842058da8836b093c2db838d07160dd40878b750369124e4f9807e866b02643738dfe855b0ab455c82930d7a143419a8760891b190c55c82930d7a11ac1318da51b5e39c437f85f107c1121e2fb8d1a80ff0f4c03f4485828a16a46978b2f07a214bc2b98738828b1a6c0a244758af6361a230c3cd08c111ce51c8a0f1b9a257a152c4e30b5e0a92238c68b17b90fce3458c80851b374c1f98b1d0e6e0d1c2bd868b111a003c640801700323214146885f07fa3782178c5b10ebd0ab63218a1e85272ae432186bd0c5e18ac28682ac83c32c3c1a8419595ce0f5a060cb7d13a2092451e851f03660f740608ab90c861af46f08da50a1a11ac3b086f70e4a29843158b5f1a1e0b04738824105e2078414982a3053d030650a805713720bec5008a2711fa01342748a47152a08cc31c837116b215445b289830fde1fc408a811305920b4c16680c10f061ebc3c78a4316aa12d40fb877082e3053c0b8819488d72ae432186bd1c2e33121d1c97d11ea13ba12dcb591ada3242026c0bd073a0e8c0268a4b149e096c23589a107060dbc39c8e7f0e6e26144e98c310d260c2c4bc416986e20dcc0b4446b8676096e05e83a313760e7c4e9804d1496293c1ce84e904b611ac64489a088d70c147038b0b02a639fc235873684b702f41d189bb073e274c0268a4b149e0e7412d894708e20e144d04471860a1ce473f87370ae611ae542824288c30c2c1f143a3817a0e742308a4f07460e0c1b787390e6e043c6158c151909118602683a308c20dbc10e44698b522ed2230c04d08c20f741d182e1061626e44e3839d099635f427483dd138e132c03888ff062a2df443f8a150b5e16cc15183af0d1e0a445888dd888c3013447f83a3073a0f744e382e1099639641b28d7d04e6343c22ec367029a0d9413680991cb20a8c34784cd00522d82217c5f70e050fce34d858f15ed0f8e3ae87391856))) (q (q (ReplayFast.packedGroup 6 0x31dc099825f17a2322a00fc5f9087a016406a8315020202ac21d811f069e05f4086810b019201841708105084e007a08fc04f023e294c09140ab809e02ac6e881228157035408086bd015636940ca850d1571065635e86551a5e1d6c62586f71ce2098c0ca40ab8d7a195446f8b4f01560bb473881039b4a312a080c9a512a2028c4f286431b4607e407789de81fb0c5408f8350809f03545ba89e3009e0d241a7853f131625441a089a501fa028e5cd87e314d61e0c31d82030bc232cc5aa843f0c11013e0278239121e04044ef852116ea278c20485b701aa23744ed852d06762dcc1a38ab9134a07946de8633063a25444f284d70466015c2f084f91aaa297c41f8845022a1e243ea8a770f7e29ac5b6825f089e18140518dbb0916040a027c10113be243c5ba89e3131637340274101820203d619d898b00b2018417089c7020a03d4451410580c2132a080cb75047210f40be405980b227840808b7513c50406080898b020a277c013803500b2278412389d90692243c290840901aa077c4f380ff126215b427d88490f1220fc53b8239003a276c4ea833b134a0d1c4a8852d07be36f402b8d05157227a426b813313ca106c1d481f70d662d4a080c027006a01644f0824713b2077c016803311be132c17089c701f2040448789df1b9a25441618c8d05ae1a34007815303a5091e29e8264809f013c4a841df83be091a132c6531ae1077e02c89e106760d2411c852d169a36f459a8c4680b300d4019805913ce077c132810501fe277c169893084cb01644f3824780c2262a0efc9e31662192c30c40598e6201644ef81050202271c4c5405980b225bc0ef80ff072a24c20efc0590e62132c4c5405989d21cc401a802d004e00cc06a82cd13160b8c4f181df05ee243c08580590caa194c74d895080b3243c4f1827f0ac607e456b826500b22de457689d883f3243c4a88abb0e19048e09189e880b308b413f8ad70492269417a80030e62007400688dd13b6275441f884914e61f9c1588319073a0b840fc8291191a0b5c14b8679048e226402c872d15ea27a217bc0f9138d077e019803505c6278c166898b067e25441a081df121d0b8e3258bae859b00d407f8931059a278c169c349121e0d1c4a88ca503ad0b363258d50858709fc56b8290857b237c62588990e561a3414e82e903750aee18282250646047c15d818599ea21f418f85ef03090aee18280f302aa1e740a78a970b22300424d84a30c2205cc37b8086830f061c1b5411f8692047a151c8d913790a6e675805e851b087c43e427b8e2619ec399424f89a21b72126c6810911087613982d90539086648c826d18d1084e1358071012e062c0bd41ed867e25420f4c30b079a0d9a0f3c95503d22fc20f0c30b06a107661ce83cd17fe26920e9c575042507460018a670e3a00020e6c0d310f906d64de8c7f0d46256c56a84130e79068e05e8a37000e249209dc4cb01ee262c182813b09c233d20cdc217189506563228aa083231cf439c8721140d061e37b85ed04f609dc15e836682e314a46d5416f98ba279a092c68b196d047e02f800313150476124804c812b1ca46bd814f0129046e4f1896f03fe254207bc1a313ce25bc1bf89bc818300540f680c306d902ce29285a909ba144c06085d5031a047204ec4cd0d2e1b7a026c09d009a1c74570404d809a259408d80b3009a049404e852909ba2d0407b811e82d30c2c1ae8c25074e162c4bc411f879a1ca44658b2b055a1c343af875d05d216bc35c86cb111a17dc538806f04de0a6a07bca1b024902ce02683dd02520d440268125013a0c1439488cb0a52137438180b3163e14a4094811f08d610ea059c30501ee11ea011c2e30caa086c186869905ee17bc36f8ca3016602341238022809b013409241578d2229d20a3cc2b1c9904c60668127031a05ca092c00707ba2574613800708cd03062928c3a813b0274060833b1c71047605b81cc81830304003895d022f04a4077cdcf0a522ac41e440c1813a001c060838901dd027e38686a10e3a1cfc34a809f1c92079a077c04d12f50306003804d127902be2948a2e81571af41b48bbd0c5e1b9c37b82c303290276003809d0e3a02ac4bd89490b1a1cd4057873101ad02ae003809d0e3a02ac39f8383160e265a057c52909ba2bb43cc40ab8e7216341a3895c813f1c7465a409d9bda02741a38948813b0e2c1264095879e09dc1b540818a4a358a026c655172d001e05e8007009a26841c1898507ba21445278ae0809b02f4003804d13a60dd45258a4f02d1013600380bd009a251c1c48985071a2c94721407d81fe03cc425404d817a001c0268a4f198e1ce46738736809b001c05e815b060a240402684e907ba04a4525838b068e26144b3835d0232212c0798d45029e05c4096833b08f607c41fc8a3f0322156c4dd8a45036605bc04386f90e5a034c121818d0936125c0e880af0222147c4c2890114160d6c0408157142e10a403e4087829e35ec753836a81070e241c1892a80bb15842ae84f307cd00f60bc80ab02e9001e05e8007149e020c02e803d070a0e0c15d405d810602f40038a4f00b900f604180bd000e293c01e80bd000e293c18283e3010613a41e683cf060a1ce474084850b2612042a78d1b06d607b457082768107001c05e8a4f0e721cdc2bd808307063b42041c007017a) (ReplayFast.packedGroup 6 0x16dc3868129087a015c07a8a6500c62794124851b003e1bdc37d8351017203f40348723028e279c49882d3072a278c69b896e80d327a402b812913b627544de80f70aca2b1c0d48ca5012e1e9c3d689e314e634dc632896f05a201a405440fd89d20924386851b0d7a378455084330a1a30e43b089e30582105410a8240817311e435b8669017103de49886f90df616dc069872f0aae153407b8321152e084408c81cc81eb16dc03189e504921c3400f87eb0f521f3441088b701ea269409d89e919d603f44c5853113b2015c5638931027a1bdc37d870f028e26f413c83b1045a32fc31580d30d56279c0a5c7650e99051e124851b06423684219850f18721e7467a89e2827b24c44d2806313ca1c3400f813d0d561adc06989e70e221d943a6839d076226f41828e5906420d9c6bd8365189605340f18bc908ca21f209ec53113b226942748249027a3ae431789e3045a18ec13c82a304b904f628d84330a1630e44f185eb0e0618ac182822d04f226f209dc06313ca03d43e684e904921c3435e8de10a6214344ec80570eb604b6386853113b2018c4f286bd04921bdc39287271542312c1168e7105920ad4566841513c618ec12f40f58b6e13a419d898b055a048a069c931046e317204bc0e51881025626382b880f318e40ed4063827a262c00f80951606018c57080d3012e04b4190821f10fa139409e898b003e02540318ae101a6025c096832103e21c34346861b00f2278c2f0863706762694381866d1a0e1b5436b82c916ae1f344328609080603d428289df08123182096c68d13ce007c581870d060a0c244de887d06360e04498821304d601c4045829f0ce21b5407ac5d109aa14e42cd409781a6186c09e898b00f202540318ae113ce007c581833b06921c346d685f7189603d43818305061226f443e8381126201c409880970a92146204bc01f01ea186c6d680970aa6146207acb030e02139c146832081a704f44c5809500c62b844f3801f1606186c03c89e30676269423c869f0bee034c4de8381126201d409684970dbe1b5415c82c905b603d413e8879053e1f54763412d803e2c0c109887d02f20c24068870281a7007c58183051762087c1cd887c80c704f44c5801f012a2c0c30d807913c60cec4d28349121e1c346d686fb0df20c8410f887d0276018c396872b0e52312c34f82b90992131c24a849713c22764282812d13be3294498406393ce07c431b861b137a0e044988063028e312c2a680d2828f0bec39286690cde27a436b83b105922322069c6f90df6312c393815101a605e40ba8a97052a174c15c40638492237c23b847905161a7c03a872f00c6051c0bc814b0d1e02643608e70828f156c2c584970b0a126c4ef86d513c2116407a89d9084221c209dc71d0d3a3174684871f092e0ae204ac61b027a262c03c89e3067626944b78095027626f407b837d18ba34242c78930827708cc391872d0e56279c6258681074229ec16481ac812b186c09e898b00f2007c04383050642025439b8c5d166a1a2c2a58e2a812b1c3409e898b0c3601e4124811b12de278c31b833b134a08cc1a4890f13ce356443687d504ba015c630408792de26f407b837d0e6e317475d893080f30cec386801f1d8a17fc4f3896f01ee0e54182893119ea089400a814f00f20234045803d010e0f646bd83630e5609da043c0f702aa00544f3896f072a24c404a872908f21ae409d83310b2101e60aa814f003e237c03c80870e5215ba043c0870dee1cac0cd413d84921c3446f8315028e07c40fd820312de278c09e86f700c20b844e38a9b03762f1a0a3c249062a1c3428d801f11be018417089c7020a279c29685290a6627844ef8123121e039c2b1842703c2205406487eb1af20a2c03681d9028e0af209ec1f103f62a044b7411f8e8a224a081c3491316007c46f806105c2271c082835d038207bc43e807102f605cc2c28575029a312c44c868f1d0d03d635586bd07522792064c6e7066a1d7c0cb836681571af4252810280b3000c2f086370c3a2002027c06105c1007e00f89d90ca61c34630801f803e278c50d801f13c6013c09e8ab0809f02ac027801f13c601644a88347004604144c54059819227a4027801f13c602ac1248d791316243c4f089df0a3a192c21e8059063e0c740c28c3f1d8a03cc06580c50876279c4988765158e14643d5859d10b22a1a064c04f003e278c05582491af2262c48789e113be1474325843d00b2035418f831d030a10541538c231d8a0324079843b0dee24c42ca82a5158e312c3d4869716ed02ae027801f13c6016419f833b13160d04091810d055a031406381e7137a06d41bd89e6803f02ac00f833b0682243c4ef898b1b9a07b2055c0f5003f007c4c583490bf210f408080ab13bd04060be85291ca502ae08089e9003e262c1a389510692243c4d2804f13c2016406a8ca5126203cc43e80ab16f2156c2b1816e8157075420480570c76148c4ed89d5107e212442280ab10de1e243df89e51bce31dc691844f0896190c2f985c10b7a10cc3cb8629076a3a52080c01f13160d24487834712a2015c31d804f13c2148c4d2805901aa276c4ea80ef13be1024652893101e621f40ea80c916f2211405587bf13ca112c3218433198903262ad8563163a279a055c2330bc220fc424884514ee1e243ea8a6b0752)) (q (ReplayFast.packedGroup 6 0x2e602580470a522a72059c8d701260244044804900260024023801114aa0c2c5f8890106720eec05e887c80c705e403140b18e521d743af80b117920d941b18311018502c600a830f01860d9a042c2db1cad01fe16286c880c7018c4b1892101ea0542035c17b0216040a031c249124203dc51d8063146601ac0588a1280d703dc51d8123047e2672031c063049203dc51d833d01622dd40804063924203dc51d89e5000e02f45198a4900c615f42b880b91739018e4f280bd149203dc51d88fb0492048c1a880fd016607141e98df500d6018c5ce808500fd02ce07b8a3b124227940038a33017a02cc52440fd924227940038a3301ee28ec05e824902460d4429b8a4911f6124c07b8a3b15e203f2085c10b0236031c0a68167021a20ac0198c2f07dd046e0b0821881ef048c4ce80f7139e046c1bc8942823704f45238209025a046c39c413d8246267407b837b139d03de091899d01ee05bc4b1814513ca04f40a38a13030206146a78981069a24846e68a33155a0e445234185828a27941a6814513ca0eec0b78963028e284c21d80f70bf2048c4ce89211b9a05f45194181828a279409e816f12c6051c509843b0246267407b85f9037e24846e68a33067a05f20a3c14513ca04f40b788fb030205740c282df028e1cac5b586bb04ea0c2c1878244828f05144f288fb027a06040ae818505be0fbc3298147032a1b7c36b84c7057e2e740a98362832b291c09e80f70bf205144f288fb032a1aa45ce815304310656091899d0d3e0e444c04185828a279447d813d02f206040ae812312321d4c6a7818504ee005400685f51b9e04320c2c14513ca04f447d816f02f206040ae89191a9e26043638a490ea62484091899d01ee258c101866b1cf2373c5238a330eca1c443408e9e830323ec04682ef0386134436386531bf105e60a2834d13c904f64a18123133a0e4c1c7813d148d051e3918147096d046e39b857b023505be0a2815186962792084c6cf15c903de5208123133a03dc523869502a239e44a18379139d03de0a289e50246267447d839307220dec4a18981139e0d74084816f00da01c403a815d10be03dc6bd416f91f6279434c82e7043a0a7417c8b3c82ab246410c826d02c60a72084c98106ba0b9c5fa83c10c4a04240dc83af10bd054634a8e2f025a1cda0a3c57b0b1e046c39b414587ba048c4ce825306de0e0c4e7813d9d6a2602084c98111f601c4036807502121b9c0c04123824604ee1a4833b01dd048e519834513ca001c09141318d6a223c2cf85a107ea20b42b385cb03621df2096c7210e3e2e72091c3491241046e3458b9c820b20ac04c806d1b8a0b92081c21902ed03f63938725173903de396872b173903d605e804d149100fe3cb8233007d034e00184e30a222d342d7805e8153190c35e8af280d31c94708875c80cf16a45978dab0e4a1b0a031c7250d89016e46f88d3070e23fa011c02318262fb2011c99f070224aa00fc57f0a6a299c3f081450d16007c2418019001e005c1fd83ff09fd007e29a857f099e16942ea40018002262c1a4833b16fa016c00f810113bd007e02d89e30002262c1a4890f0046254419d8b7d13b2015c4d2801f13c202a4033811b0c8601844f2401f80b6278c000898b0676008c4a88349121e2df44ec852100ae269400f82390b4627940f2806304661c2c5f489e900c207c446c811b00d226f449882fb076203846df871b04c2044419340618bc2102431d84b316a9016e000898b004625445be89d90c961c3403189e50a52277c6d9806713c1013e35e8e1a8003008c4a8801f11be0184082804f138e016c069870b00c627942528001189601d414581bb0e5203d40bc8361029a282a07ac5850b16048a000c00311be1cb40a981bb03d200f44f485790aea0002069c341121e0d7400f88df0e1a192c32989e313b237344ef80d30df2137c27081bb10fa01b421282bc81a7173c2818479090208a415e405b809e01844e3810506ba0c54011895111be26941a881030536109c299870d1562190c32989e313ca27641838111087600e428a887d0e02016c06440238046075a055c055036204d2011c3471316018432a870d068e262c296833f0156278c01184ca81570d3c32a870d0a5a278429489df13ce158c1a3898b121e039c091833f134a17e45bc8849108a1f9c535837b171a0e444de8105138e109c0f88ad7191a02ac1ae89e50072210443e86790521027e325809e817316a469740a98b6e075c05480b90676262a05cc4e9024637344f1864b00c60ab44f240a983ae04a4054806701fa262a054c1d7134a10f4094801f11ba276c325864313c6279421d8dcd194a262c498808703e21c2c034408780ae147c5aa805d0f9901a65818d45064221f4380807102621452033c349121e0cec07a806313ca2694124870d0a36007c46e89db00ae01a44f1805d03e2236408d89bd16060c8437f86fb1aae11ac570843313d2279c61c871b07621d94033881e80bb18ec5c0886514ca0172034c4e90b6e1c341a4843d121e015c19d80f500c627944d2801f1a6e021c05c806910521e243ea8ac7025a24c406982bb01ed021e69b8349121e007c054808681fb09246bc40a989d210f44328a650492146c46e89db060a02a44f188d90c762e0402ec429191e036402e40a99d7217ac4fd4069934a) (ReplayFast.packedGroup 6 0x4220ccc7270331016e11b815504121a7c3468bf6807b00f402d8174846f08dc11ec03b133102c6736823d016109161228502848f07840a2818f0c260ad456642458936165a11fc7cd10ca356211ec15d012508ee05f847283c3042c0a281e0833b06741a7891c846f00141c8897c845305843ae4225927e012c036835d038605ec0818d211452092c22041d181fa048c144814d020500ee0e8803b145e001c1a289e083df14a40c0419d817a047451f4005800a26640ce81d1869224720cec1d113c202f451e8a67000e067451741d1800a0d144cc4125824a0aa20d2c1610eb5067651e8a3f163a1cdc73f857708e1066604c82f1009104de09b8133034a2d4a0c6c35d049502e63ae875b0dae341c0ce80b3056e02e41eb4127824e06640c683ee8037012c1b34005803628bc51e800303de0f7400281d1147e089420e897d0e762c7423a8736844b0e0c0f7421d8a6606020f7c9e1069a28f400d8a2f123a07bc10cc34b13c107be5be8ec508e5006e51e8219055212dc087801b03dd0646274821c8037064445a873d0e72006c353840c843b02bc0c042198e3e38f44be8aab071e24fa0f7c37712f905a60f78168842f27841a2834b149a26645cd895e80ab01545d240538466178417a800301ce0c0c5c68cb30fa204543ee87e3086a29dc3c1881d1b76107c029877c801b003400a83451cd5085612e828104bd01ae00a826f06ba08f2004c00900d5046e004811a82130024084415580120552082c0090209040e00481028427002410e40c980120322104c009043106de00481b683f3002411d4169801205a20f7c0090c8d07a60048e8283ab002458441658012282a0aec0091231050e004893482470024415411780120fea07ec00905b102d600480b4817300241e940b380121b9a04cc0090d9d024e00486c68123002434740898012189a02dc0090add012e004815c8093002404c4047828a042c30a40298012125c2508071029a059441585070542295c136836106be00a404c404580120ffc20080bd10960114023888516822b3a023c009000e225409483ff07fa0c8c018404580120ffc003889502520ff419d803080770cec08b40318a52004e46d851480231b041e287608013048c05c804b008a004c004801103d2222c01888050a822dbc0a140318112024c0488ad10022002400981e911160d241a680130022002443a800301fa017c41d805b0096011c29980310e1a145424186f90166012c02481d50466004c004801101fa006c47088eb0076192c35c884d0eba103c1ce87eb056107a6009801100120224049809115a2001c43e883b009601141a2887503d221346e68463100907a6008800900260224049809115a2001c43e834510ea20ec05983230096316c0eb864b002600240088c5b100a015c044809301222b4407380fd0036147c0f488c7112107a600980090022316c40280890126024456880fd003602cc2b181ed03e207ec0f4883083db2d5440a87cc83d3002402d8c5b085a0b8a07ec12301660c8c04980910112012c0098009002220ec07e834d11160bcc4028b75109a05f456883451b9a21d207ec0130022002443e80bd01fa212a03fc61b00fd079e30d82f880c7186c21c404f809e018a0f2cdb300c502a6054806283c32a8403140398c3600e20efc29300c5076e156806283b3123403141d79d72018a0eac63100c5074e50f8062839b129403141c5987e018a0e0c61b057106fe30d8dac8377331403141b5960a018a0d6cb4700c506a66db806283372b9c03141958c36085a0c7cc0700c5061658c806283032ae403140bf817e018a0bccacb00c505c635f806282df1adc03141678c56018a0b0c6bd00c5054630d8a70828f186c2fb41458bd6018a09ec61b0d9104b630d843a821718fc03140878c86018a02dc08709321274025804500b6239c329845880b70224049809100b6042c568405b80b6021c00388df02461a5c46588f91b9a0d14469405b91860d340098009002221f405e805b1095042e043849d094205c204ac3c10e521d72043c0870246232c04a810b11cd048e009800900220d2c091887d017a240204ac6330096012431c863b11f6364447c4087812602440448087027a2b440a2809511ce240405e88df069a02cc191804b025a192c386852514a505160448093012204f46e88ad0827b021c48080bd11be0d2c465801300960124022813d11f6190c31685eb157223e428d834d068a063c4698dcd0de2239c20184c708b104f60438901017a237c23c80930c361b2404a88e7028a234c09e80e7069a230a09ec34b119602cc11980a3027a2cf447c4145810e240405e834511bd025623c86530129021e02d834d0026002400880fd0036016c08588e70246232c059804b0646378403182330112063c0778895010e23e41a288d305ea039c09e8ca303e22fac07a413d81660bd416482e7119e07ec3e84087816623ac01d801300120044652808710a607c40ff883105ce2d82085c4c70a62042a096c43d01660c8c025817c80b7004c008800910fa02cc19180930122022402d818f000e03bc568405b86923a0402d4123802600240088249069621f4026834f1185042e02580451d3103f602580471bb503de2af843081eb015c61b40b381660cf446b40b380260024008887d01660d4c46b833b159d)))) (q (q (q (ReplayFast.packedGroup 6 0xd3448d828d04aa28dc5588a311736037c49e805904f60e741d883ef1a9e2724164897b06aa0e4433c8e79146909ee1018bff04321fbc506865302f22e22098c13106a60a34636808704f625ec1738ae10d3a31bc38f87210dbe125c3e2427b82620ddc1464131851a27240988a350e462b841d5897b071e24f2098c1311462316c0988a31028a0a3404389bf072225ea098c9c9051a0e441c9897b127a0b9c09881cd9a9e0554104815303f104c64e4828d067a26c40798255146e1d941c8897b039a0d3448d834b12ba0e4c49e87110302146c0438003062a23bc4f8839d00960fac036828b00121f142ad854f02e603545cd87dd0fca1e04539886f10ba22ac1588bc10e9a09ec1188130843308645ff429184660bec07a8ac50655095612a828d868a265a12ac28d0e3a2b844bd80b104a90a3651a8c6d072600ac49e428980be1c32143c05f156109561bb89c883f31a7c34687c483c7034c3af403d86ba0c14699803d04aa046444a403d8e5a054c01e416f828a05bc1538b4b0d121cac33b81cd043a078c0fc42818aa6071a13ec10b036904de0dd82ef07dd007e00f813680a7007c0294131803e04c202ec01f00b909de00f84068447007c1114275803e2972135c01f07a904be00f812e84cb007c3ba4263803e36a2130c01f1ab5096e00f879084a7007c68c4247803e3362122c01f19f108f600f8abc8477007c3be4239803e1e3a11bc01f1889089e00f85e6844b007c5a9421d80160054113417b82ba05ea10ccac501e903fe00c8bb8801300246a780fb80da012a050c00101f602840f540f380be0602050c0ff01e603ec003888b042202f4492821912461c7405087388433001c1ae845e83d7241c003896e803f007c0f58992842f020439e41eb868a0d2419d89db122e001c0778a1883cb299c39b41838e3a060a0edc1710db904c63b2813080a718dc02941d98216091a01fc4ad007d060e0ed81d881eb18e407a40af8e0e060a04fc09f015d02c61e080b080ab148c02a40ab8a4602aa011c3530045074e2db8590839f16dc26a41cb8b6e073a0e3c5b70b6907162db8594800b177400241bb839600120d9c5a5000906be2ba8004833b15cc00241918a4a00120c6c4d3000905e62678004824316ac00240fd8b4e0012069c5a90009024e2c280048103160c00240698b020012033c5870009017e296800480b3071c00240358a6a0012015c0931cda057200fc01f010e017c48b802b13b6001c5cb8a18805701644ac805f122e007c19e89ad05ea019c50480691432039c6e68a21028a042c0f28005010220a43f3878906321ec46f381f103f624e40cf81850c2a07144bb803500561a8c23e4081803e0164033895900be245c504806914323734510810b0a42015c25684ab0892100c0bc81a912ee0e445134069803e07ba033c01f017d017e00f821c80b30d3c48b82490696276c05e804d1455007e02c834d13b60e1c00f4059803e245c02c800500ce276c02f876b000e06cc0268a19024212bc25684ab0a4618e402b847e80cf01640028917096212b42558003069625645be8a090a4618e406940598a5a245c25884ad0006016419e89ad16e60d2c31989590466188c43c87d504720bcc5588a091442080c07a4059922e0c544ed8007017a2864515870d023a0d4426e808108d204b4228833700cd007e513801f0a3601640968a0900d2245c2918521000a286426e8b95154e28ac6de80bd067a276a034c069144e0d340f589da80d30164504812d003e146c25884ad0006001428e8a190682137428a834f135a1c34088895905ea08cc31986231ada0cba02cc01f0a362c7a00fca27003e2864034895901fa245c003805881fb289c00f8a1900d20d3c4ac406996fa12c425684ab0006282431c8069069a245c069c057089a207c53b862304660cf44d64069941218e409684b1095a276c00389170a660d0406989ad05ea35bc1cf810f07063b4473c401f944e007c5158a6701fa13742948dcf025a282428a8a99022216bc04f8a210f320c1c2c489ad06660cdc03483e08243373c50440fd945625641a78917009a01661a589da803f289c00f873f00be14a419e89ad0696256402c8ab11441016617a84b1095a016412d8679076239e4087401f895e12c4001857f003e02f44ed84b7067a27144d6871b07621d5445f87f317fe03f200fca2b003e04b404040fd86962562057cab11b1e192c2c4857709fa2d2c121405f800202f4001805f03460e144a38851017a2c1a02dc1d303750016002819100b500ee0a28702800b001450d805a800b06744af8a3916fa283c096803b133200144d983070222016c27480af1539001602d818d16fa13a40028731024209844e580fd079a1ca43af80af09ba06bc2d78244824304b4090805a831b08f402d8237000a0e4c1bd893f031a272a07ec3cd0e52016c11b852902d103a614380fc80b7016c01d8999069a3a4c002405b945e067411b891d000e278402d803b010e08ec4cc405b846e0864517891d000e2784173893f033a257c00287310076266419e80e704a626cc13089cb00b62fd41f7839d044a2ffc2cd87eb00fe296436b821701d1098601d899906f6001210cc2190479094e0ce86530c9611ca11dc23b02f30b9c34c814502f206d436f8455137d08661c98004833b067410c424b9c02) (ReplayFast.packedGroup 6 0x2ce05e89a10e6204a46c5838d1bda0f3c05983d112560d7403681b701b605cc1ac8153004a0246048889a82cb0a2c01d4163963e26420abcd67048905361198709065e0d0c17e83b5076e09141358d28827f1d94388851d0ac607fc126411b89ea136c26c82748173066c0b086d7011202e2057c1a1076e045405785a10311040e0cb828081f7206c21b40f98dde136c223827681db091412940698466064a01ac05900d200d201dc0f90206001c01d80ed129100ee08180f9027e25a4073800301f6046c4c185630a3e04a40f58971067a25ac17a8b7d12ea015c01d8e75012e05340f8881515261fac3e6819f03620684129826502a30e7467e8258829b03e409f8969020603ec08d898316fa25d46e6897f0c96147c073803b1cd2100c5a586190c2a2b0c34b86f70dfe31ac7068393021e24a40a98186807703e407d811b1306040c09f8969025207ac19e896b16fa25d402b82f501ce000c28f8971107e212453987e70f1200ec18c837b18ee04cc0fa810f04a6089405883b5130904fe07c812902060d140f5410392f6046c07c812916fa14a4386897503022ac432a812d02022524081833b1bda25ba092c52909ba0cf4608411b824a25a407c811b12de02f409481eb12f60e145838928824b0cec07c811b025207ac077897a8237046c1a28968823732ec1a58ec512920c8c4bf80f902522df44ba8dcd020225ea07dc05f0e1a03ec02f834b12922ac40438653025a25d407d8103887a25fc07c8129067a0d140be89691b9a25ea07dc0f9025225bc0f580bd12f62614294870d010e194c05ac12d016903e648380f901f6261429984170e1903ee48380bd069a25ba07cc907069a25bc1a48dec81e315dc3908a2281db0d2c4b740e997960f2a071c405047903562f0863515fd02d60c884dd0169032e05e8a4e806b00d40bc800481770dec491409b9a061cda016c175005a05da03eca4b14ce10f42fc8529024a13743cc406583fe35645c780f4807708040718b8c8053359c09f832b022608bc3b8402786ba009c23c848102d6212c038868d0425009e01481d10076046c01382430e5a054c081806d00e2006e0a1801a804f0d7403a8177029e053442580330a0e009c150826d093202ec024403b80520f94104818b02ba058c0a9826d02ca090a014c029041200ec25082430a96152403281d501f605ca032c03b0942090c0d780290412055c51b855b06ba035403e80f91342249428f8699122626ec17a8003140a2914076834b1a9e259c1ce804b0406026c40a87eb04a500ee01d82e500960b9c0a8403b805208240ab8a370ab60d740f880e902ce012c1df83bb00da26ec14e817306ae0d6c06a807d0066268442580f1019603145c687e50f0a00ec1218093092e071c05d8453142e01945bc821b148900ee2ad81af0a92144c28c8531037e285c5bc803b148900a60a980290485059e074815507dd00a61ae814f0052212a0abc58b0af2090a0a8c35d16c20a8414c807104e6212c0ee82428217042c0a28166827b000c5d3413182621a2c0f2413198f215ec739412f873a2ffa07cc0f901e2212a07ec1250e6903463938bdb0549031e069805f0a2101ee30884950da900f603d8a35018e277c01e832480f73b1403d40c7862a0a32061c1b9077e0fba03dc34901be277c05e803d12f60d1c4ae891b018628c45be8a0d00ae0ee43e688651ab228d4533807b0e6d030e06f89df017a28dc01e897b03060e2c51a40b581a6144201ec315007a28dc05e80b4807b0c5405a803d1392030c55483751469030e061869d1469030e01e89c901be0dd44ef403d862a00f405ac28d13bd00f601e80d080d7192c54d403d860a00f41908457127a0d144ef872915c206aa01ec2211462084410f8895007a1ca43af83cd136202cc3ad86ab068a277c1a3895d060a23bc4f881a51a5e0d240a383a912361c0c43c812f09ce28343e28653051500f6182806b07f200f40988729018603f462c87c517f202ca01ec345018e054405a803d0692072a05ac34500d6031c09e80c302a21ca462c80b50e62152460e81d282a301ac1a289df060a04f4394836b18b209bc059846f1a662fea09ec0d113bd031e51a80c70a923142035c06b026303441a289de81a302f451b40c7946a1c8c06340c38eb21ca4182836700d71ca42a9830500d6065c06180b30eb20d640fc80910db602b414e40c7946a1cdc73f86930f89030e39483050ebe0d941b382730262030c08c86251129030e3af80c3018e0344190870302a208a2098c25708f6031c061407b8cf21a7403d897a823f08cc02b80f500f207cc0fe82cb05a2089206fc255146e0a341a6833d0696246c4d8895d05ea04c411980df0fba1f8c539878317fe0ed408f897b05ce2df450680570c7203d420f81f11462192c34c82a70dae079c14c411f93e209845be8a0c81bf047c298811f0e16037c098834b12ba0a3412a8a0d039a07c40fd820312f628c41738157137e2ebc34c88b30dae125409e808d039d073606f8131051a0cf44d8834b12ba0d3448d8255146e03d410c87d3073a0ec43d789c9162a24f41d58a35072225ec17381cc823f04c4146833d13620bd41a5895d069a246c0018255146e2ac451885e104062c7c506812d01ea086418387cb022229dc28a83a909ae047a06fc05f02620d2c4ae833d1362)) (q (ReplayFast.packedGroup 6 0x2f44c5833d00ce261c32585f9087a26344df819500760f2c33c8d03133e1c443b285630e6622944588a730faa047c02a402f956214a44cb82b31296015c00689a1017a262c19e851b00ce261c325843d131a23440a281d7137e10cc285803b1d8a267c3b285631c1a1c44087816f015629cc02a8115006e22c445588af0f12208c421885d158e025c495802f0806112427a825100f613041118263076a08ea017c00d134202f44c5814500ce192c159843d008e09f434b8c7102a61cb43818143006600bc0b983ed038605740e781da80f7158c04b8a730e221d9402b8d3d089213d409584c1097a1bbc2e38263076a1d2463d8267044900de00689a1156214a4159843d1d8a267c388899700ce158c3b280bd1316192c0a289bf007604a43998679072a06140da83cb1256087401b807b0936127c086817102f502ae02b87cb107e229404b87330cf219f43418283050a06d412c8403045e046a033ccad1561015600689a1017a262c07e806705661484087800d1342263446880ab0f52015402e81ff00763ad404dc99f0ac600c202ac8d1131a00344d082b300ce02ac3d588590f5a1efc3c187a9114e1e9c53b8057049214842748323087a266c325809b0982015431c81d70866112420181b5035219e44cf87110eca158c399405584920c8c21e80550866075c1a18233151601e43a487411d1d026e4cd88d1131a00344d082b300ce02ac3d48a650f4e21bc0878521016a026c20580971cd2156c25b899e813723444c6800d1342043c03382b301561e9c437899b016a1ea453287ab0a42034405984db1742267c391809a81a31c1c196832904c600a417f82fd0462096c64a8cbd0ee61ed40a440b58e0e039406c80b3065a0ca41a186ed045a099408585a11b9102ce38383b7048a09946ee40ab80ae148438380ab0266348c07280d904ca0ca40ab832e80cf043c1598521001a268405e898b00be1c341a586331296015c033892b01c204cc3d480a51562266a052c86514ca0acc290898d11a210245c08cb91c6e07fc07c80b3133d019e159800d134202f44c5834b1296017c033899f1562266c032808b8566015c290800d13422634468803100e61ea409a8181014a0532033c067096d00c631d8521081229944328b81006101ce02b863b0a4210246a1844f104229944328b8101f1019602b863b0a4210244c688d10ab615ac2b6892b00b2001425d844f104229944328b8101f2344413b405b80ae18ec2908409131a234440f8051089e156c2b684bb1256016400240518c761484204883f10c6025c018c0f909e9009619e80d109ba2a74018817d024a033c6028422801b016c55880251212047402d8ab1004a01444cd81631212252c02b8181001a262c1a88073007601944c58007132e1cc4440810f011608d4495408b879a05a2032c73105b9003602d8163087a06040968ab1004a01444cd80b51212015c19e898700ca00ec173810101a2265c6528061125607c400687250115014602d8ab1004a24244e18051129503f61a5894a818f14a44cb405b80b6262c2948533132e001c484405b86960cf44a58cad00b6266c063816103b2369434b868918e1031e1a5894b069a242419e8987195a014429489970ac6016c4cd8c5b13221c2c28d81bf01fa041434b8689018e1b4c74b810f0b5e2b8a082c40304661c244c88057132e04144c482fb00d2092c37b86f90c260f2c0f8807b01ea1d5c3e5851914e62fba034c7090c720bbc68386df0d5612ec6a1844f0dde01a440f41058e520f0404a8e6d0ebe1ae408485af0cae3a5a07ecb4b01fa043c39483c11cda1d7c08485af05de027463840fd8c720bec06386110c32177c37b81f101ea357c3e540c78d32383202dcc630e160924063816100b614346d28d2f0ec231c41f48e70818f0d34484805700a20cf44c38065007614a4173899700c232940f8892b001a1c94393808b993e31c2006c02b1c020574084808b00da041400a800d02b102d66568909016a252c026834b131502d60b18181121202d4003898b067a261c03280c701e30b9c01d40c7867a058c21e812d018e034c27281270a2d02d60b1843d132e02d40c04073847e0ee2028c99f0e3a01442fc807302d6265c2948dcf01fa03c43458e6282d7267c02880730e3a001c4c58ae1067a00ec4c381ff195a058c0c0805700c101ce03982b2827304e46ea899a827317e4299802480e7267c38e88d10a4604744a580570272265c003898b15c200ec0ff805d104230e421980a901aa21ac3c28e2d00e504761a5811d131504e6094899f0e3a10f42fc81ef025a05ac09c8589177505ae21e81678a5203c209ccc710d721d742948a25020102ce01d810f09221c8c0ce80811c7a31c2012c341004a261c4cd81630302059c4d0870d1386252c1a6898b01660abc119899f01b600ec2f086350e521d743af86ab0d961b0435c86d10b3a0ea443c887110ee1f54432885d1862078c3b5816b046a24ac0db813882d7156c6158c7109460a840f8825d0c12110c22285c2816726843868d2b14ce1b2c39b4025933602cc4cf816713421c3409480251296261c0b581ff082d05ae0b1839d069a262c0948025129606040b58b57059e105a0b5c43d025a1f2c3e68a7310ca0d0c06a8111153a265a0b3c0bd02cd02ce0598167869a262a06dc2cf0741) (ReplayFast.packedGroup 6 0xac087408d86f6043a012c5290049019e00c811e80cb335441f8d1e80730d1400080bd0072299c07d4039827600f4003803901420d24481838d124501164d289b1000e242a01cc345069200e409d803700ce011201bc0371461011608c80e2807304ec01e80010692032c0038375021e116c091810d0bf20c143948bb1020a0324022808d01a2053c032836b016e02d436f8039010d032e00383491246032c07d412382760d240d1411f802e003c022c04511150476558891e806f00dc4f141198dfe040a04bc71f023100ee04b803a80e701cc01d406580ca00ea00dc01b00750246048803a804f009c01d406b80d600ea004c009007502c613f80b0823705a401d40ff84fe03fa08cce3d00750216042803a822b055401d410d960600ea085ceb5007500e601c803a820b046401d4103950200ea07ec27f1bd903ee570803a81f307a401d40e586ba00ea071cb8b007503864df803a81bb353c01d40d985ca00ea06bcc29007501de03b803a80db01b401d40d185d200ea063c273007502d6147803a80e301c401d407580ea00ea037c06f007502ce14c803a81570a8401d40a78d1a00ea052c69f0075026e136803a812f048c1f7408b8d36085a040cdcf020101ee105890300f600ec391837d121901ee3918c5f0e3e01ce35382e707e231ba034c069041e1ce2034c0690d16020462f873680d3067404081bc80cf088401d40658c4a0f447324061963a2f9453c405d8d3200ea02dc385003d01562c48af680a3373c50b404d80022e5c0d1402d948a02f44f1401b8e5a01640d7815302ee00b4036801a807f1ca45714037800e247a017c529146a14cc491800713ce1c2c50088fd06a6146c19e83451372007c58880e7005e067c6f387a70f5229645c681fb007600c44a2803708da0822017c529146a14cc491800713ce1c2c1a2801f01ce2c4419e89b900ae0924298851b007e00bc0fd855b0aca2e344a287e50fc61ebc3e1878316da03d42df81d7086614342858449131e100c13881b4807f007c4918b11146a001c4f3833d13720d4c01d8031128a00fc2ad8008807f00ec17a80e70006015c00389e7140223f401980370fba1f9453987af0f0a31dc04b8e6704a500de073800707322e32019c0e701ba044c6a9403181ce2c542b287a914ca205427d81f10806035c30c402f800e279c5008057067a0d144dc801f00060bd407381fb063220543f287eb0f521f343c2813318ee025c11b815104a500a60268904803f2634468800d134202f44c582b3005e266c00f81810696146c19e894b069a261c48480570052017c652892b006604540898031006e1024383863b0fd6208413c83ad1872388c01f4031801a268405e898b003e0d2c4a58029056600bc4cd834d1212060402f8ca51256015c28d898d11a20aac4cf8563027e00c41cb88210ffa03ec61c4033801a268405e898b003e0d2c4a58029056600bc4cd834d1212060402f8ca512560cf44c3851b131a234401980550fd600de155809a8067015c5a18c430fd61fbc07280d900ba1efc0fb815f187100a600f80c70301007e01782b3087a00344d080bd131604e400f8997067a040200fc0330caa252c017899b005207fc00f4029856600bc4cd8139121200cc32a894b00ae00344d080bd13160cf40308986803f00cc32a894b005e266c0fb8205005204e448480e1005e266c1598521006619544a58057087a04b400689a1017a262c4c6833d0e16261c01b8133003e044435985150752135c3bf4037806e04e448480330caa252c159802f133618d400689a10f4e1ea453982d5014900a600689a1017a262c01d82e7005e266c01b82b3006619544a581391212015c31a8705131a23444958059067a0aac1f78987133e1c2c1ce823300b601945398a7700e600c40458a5100521f3408a86b304be029c11c4037856600cc32a894b0272242402b802f1336178431a800d13421c1421e80bd13162634468833d0e16261c0808997194a018449581f7040a0aac4cf856300a201cc5398a770982022c54f86b3044900ce00689a1017a262c0198289025200344d080bd13160cf44c3802f1336178415986350e0a10f44c688d102020d2c4cb894b194a015c495806103fe00ec17382ab133e158c028807314ee12ec5f18a9e805f00344d080bd13160d2c00689a1017a262c0178033869a2422017c94b1562019c00689a1017a262c19e89870e0e192c159843d131a14a44cb802f025a00dc023810f0066177c37b86fd0dfe01a402a81110a321674081807b0f9621bc4638367133e0e745e0407b8c72015c5aa811f03e201e65d7803a80d3192c5a5800d134202f44c5833d130e08cc159863900ae2ac428d80670e0e263446887ef0fe21e0c3df87c10f5e2d5403c8a9f1a4607c41648dbb0d561ab45d786dd1ce200ec25d8c7105a2113c2a180e2808f08cc31c80570e0e0ec416a82910fde07c43c18baf042a00ea01bc94b001a268405e898b067a261c0178233056618e455880570a36019c383864b080600dc38d83b105aa0a443f787ed03e21e0c3df88b900f2113c16484bb0dba185c355814b133d00de201802f156214a44cb82b31296015c28d8067001a268405e898b067a261c325843d021e00cc2f6860f038239e424a899f039e158c03440338566252c0178639156214a44cb800d1342))) (q (q (ReplayFast.packedGroup 6 0x3c401581bb031a04dc1ed800502160d6c06b8598805703c40248077013619d4446808b0e5d006e01f8035005a00e400f801b02b6016406e8173004201b44f6804b005501460788063028e199c059404f806a037c0168039003e000c01f801b09ae1be417580fb107e27b43888892809b017c00d802d0072007c01a804501be039c19e8003007e001c0268a4511ee26d450882f500ae14840c0812d046636fc08881130a2a135c37c80fb13da1c441c9894100b203741ce821917fe08043f58a650f3603dc2478226809b017c00d802d0072007c01a804501be0cf46e689ab00860602022c035067a00340804035805a00e400f800d000e000405e81a3006a29146e78a17070e01f2016c00d000e0a1c022804d000200b405e81a300fa0142026cb7d01e60d1400f833d050e006c006812d009a013c50889ab008605f406f404f809a0d1400f833d050e006c006804f136a04046e680de809f0134079803f050e0d1400f8bd7003603d43e68a59068a007c17a812d067a006c006817d01be039c18c404d81e600fc1438345003e2f5c19e801b001a25844a689570202037c07380a4808b03cc143803f000e0e4400f833b068a000401680bd1376259c11980da807f003400386550696013201ec10101bd00d600680071436068a00dc00d0036246c294811d0bf2003400d891b000e249405e8001068a007c19e806912460e4c48180350201006e003800d124a02f40008345003e0d2c034892309d200f407880110726043c48180c300b2037400d80090096024c03681bd018e024201ec00d00d2248c0038925017a00041a28391003d00de16387bc8057004408740299bbe0fcc39b8e2f062d009608580fb012e1c8403981a680230dec1bf8039003d00361a6800100222a94006401990a2007a008c001000e02f4428800d8692007a003c00700220d2400640118022000400c871d152100660038011000200942998106800f00440008007003200fc012c387071600e4006401981de006408780110002001c6c44019800e0044000872901de0f34027830b18421d7c50d833b01fa009400c84dd168100961e687290a52046a003cb7d0022000439f802b021e001c012809f02ce0044000802b021e001c012802900aa1a6c033402980220004015810f000e009435c8e1b01dd001e38e83ab000e0182012c05300223b1401b800116fa009431a802b021e042c0418347007a0cec014840904d2011202ac73f1c920154033402b802200040158371007100ae008802a80a71c740088001010e02e40d2868b0d3616bc033403f9246001c51a402b801a0dbc0004025922a001c50640198182051a008c345001a0064394810f0e3a00445be837b1429006600c82ef0495006600c80110696014a00ccb7d0032058409682490d723804008833d069a0d144d58915001a08cc01281090056037c325803f0fba29cc09e811114d202740d3403f81ce2e340f881fb00d500663ae8099078e022401f801115061d7404c83c70112006401fc653049d006604a875d078e022408780110032192c76286d7142a0dfc02e40198eba0f1c04483c3002226ac124802a80230214051808d00de192c00886970dbe133424a86110dee092a008c0a3011a01bc325834b062a028435c80110dee1c9c0a080a9001e005c08b805d0c21004605086b901460234037864b06960c5400883e1001e005c00c86ff022e184430a80ff00b90046360843d011a028c037864b033200fc36f80b7031a02b419e834b002204b41a68ec5004a0a9453481c50a9e049c0628172807f0234051806f00ba16bc01f899481430cf41a5808d014601bc00880a10c960d3418a80950dae1a2402e81fb014e02a42d7831281531bdc3938141001e005c07f81170c29029e3b0875b073a1c9c0de82191935004655880a902c20784071850d0eb600440a0824081430d2c051808d00de3b14050896481470d2c19e834d01de037c051894d1b9a242a051c34b0bf200ac046c0f101622652015c34d011a05fc0468345001a01bc19180ef01be00ac0b08087031e038c04a8da5037a043c1bb80a6805710f4482802b0146248c075871d13de240a046c345001a01bc19180ef01be039c0558dcd016a02344f6871d01f6081c05240b582c2021c0c780e31b4a2234053868b07222592055c32301de037c07380531736010c3ee80a902c2077c539822d03020ac42868d3a80a72df44ab404381ce32cc021820300a502366e680a08057241448a80a301d6240c015808c814b03545368b8c80df01bc042c345001901be1a5896101920d340378a430e3a06b407d8bd7067a02145be8a10810b26d405a82f5123e2fac07a406f81a2032461080cb1b3601bc32984c70dbe0e44052406f869625840648c21069a247c042810501be032c6cd80e304660bd41068003142204b402b85211b7e044428b851501a61be42b1870d1c021d7408481ed07221b2c03781f10155041619e80ee810b14a40648c2101a2032c0428d9a81a30cf44da408581c606fc068834d041a146c1c8870b014a0d2c4b080e304660bd41a6891f0006021436f8049098e284412585b300ae1be40e48dbe81c705840438e7081a30324610870b0196366c1c88164819716bc6f940c98782043c1a2800d06f6290c38e837701f502d619180ef041902861c9837b124e) (ReplayFast.packedGroup 5 0x7c00880e7001e001419e800b002605b46e6801703f62e343f1878301ea06040178ec50051005e0058345003e0044007810b00122c4200ac0df000a004428f8345003e039c0078007067a002c009816d0036000c2b18391004e002400a87110eca015c6e68e9f00ca378c01988f703ea08043f587a90ee231dc0764015800a037c2b180110a3e0d1400f80e7001e001c19e800b002605b400d8003004e002438887651d3e01943998de3040607d410088a5116222ac3f587a911ee02bc4218c7704a60ed41234011801e0d1400f80df001600140068007124a004449187110ac61d941c88009123e005448a8653002e19e439988ab10ce200405f401781e2045436f80dd09a2012a00ac00d068a007c00889230722002448f801501e2001400389250eca037c2b18711001e0cf4005801302da000c28e840908521fac45b84190cf2045400b80dd025e021a00bc0f1022a1b5c5ef80dc801303c40078345001a001c325805d022a1b7c36b80dd0012012c1de849709a203a200ac00f068a007c006801112460e4407880c30696001c0f88c1f020603e4325805d00f222cc03880750e1a1154216400f801a0d1400f810f0042003c05d8011801a01ec4f7400f821e00840038011001e04c4525400f868a007c087837701e20044003833d000a002c06f801302da008400a834b001e27b43258c5b00ba1b7c0708a15039e051424a8046801f002c1a2801f1d8a025c0208ddf005201cc0478017001e37345be8804804300341a2801f0016037c009890300460ddc5be8ec5004a37344a0401b87ba0bd43c64013868a007c1c980df001a00141a2801f0026006c0ad88a90a3e002c1a589ed18b628541c7803080370e4c491401380260d1400f838f0215004e1a288e9003d002e1a5800b0c96004c463896480270d1400f83930696001c005864b16fa0d1400f8927002600441c8810f01e2017407086d7022a05142f6807f01b9004e50d800b96fa0cf4006803d068a007c1a58961001a24140028b7d12ae148c19e894d05ea000c073800b12ca004c3f287e30fce1e145358b791c6e156c37586ef00822f5c39e8679006d005617781c307b60fba009c34b12c2002c4b2800d120a0d1400f80e7067a253417a831917ae008408588e880170d2c5be8957081200344828345003e039c0028523067a253417a800712ce0e443888765072639a40788d3d0022249c4248679021e1f9c08a831901ba07c406c804a800b2df4143802d0072007c01f8035067a01344a682f512ae2584003896700be01140068181025a178402785150a2236f400980cf019a04840d9800b002a37c402887030036)) (q (ReplayFast.packedGroup 3 0x1c0098003001e0d1400f864b1d8a25141c88c5b01e2017407086d70dee1bfc0a285ed00fe079c1b24003801e0d1400f80151cf2000c0048391002e008a001c00d068a007c06f80050022147c073833d0016004c0b6800f002a00845c687e50f0a0fdc3d78c770fba29cc00d8003069600741c88345003e004400780151cf20d2c4f6401d81e20394061811500760e74025825301b20074115402183e207ec06c80f1009604541f740158cf2005400b80210d2a008e62d8a14804319e400a8011068a007c1a589ed0cf2005400b8011067a0d1400f800b01be004c0b6869b0d1600a46ef8043017e069a00bc0df068a) (q (ReplayFast.packedGroup 1 0x1c05e8131017a292c1c580390031000e006833d0006020450d800380160d1400f833d001a037c009816d0006240c00289411b9a010c05f8936800b) (ReplayFast.packedGroup 0 0x70006000405e8005128e016c003800302460002002c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724043 : (runProg 6 (evenMask 217) (s1724043,get4 s1724043 0) p1724043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h43 h58 h92 h107 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724043 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z4099,Z878,Z878⟩,(R u101 (R u65 Z1704 65) 101),Z2554⟩,⟨⟨(R u7 Z314 7),Z3816,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u30 Z1087 30),(R u101 Z1901 101),Z2771⟩,⟨⟨Z484,Z3938,Z484,Z484⟩,(R u57 Z1253 57),(R Z2166 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z713 7),Z4012,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1510 30),Z2368,Z3333⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,Z4120,Z908,Z908⟩,Z1754,Z2618⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1128 u94 94),(R u101 Z1939 101),Z2796⟩,⟨⟨(R u107 Z532 107),Z3955,(R u107 Z532 107),(R u107 Z532 107)⟩,(R (R Z1339 u94 94) u122 122),Z2238,(R u121 Z3137 121)⟩,⟨⟨Z765,Z4033,Z765,Z765⟩,Z1557,Z2392,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z964,Z4153,Z964,Z964⟩,Z1830,(R u124 Z2675 124)⟩,⟨⟨(R u1 Z401 1),Z3895,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1172 71),Z2029,(R u120 Z2841 120)⟩,⟨⟨Z594,Z3974,Z594,Z594⟩,(R u124 (R u92 Z1430 92) 124),(R u124 Z2269 124),Z3220⟩,⟨⟨Z797,Z4052,Z797,Z797⟩,Z1583,Z2455,Z3483⟩⟩,⟨⟨⟨Z185,Z3764,Z185,Z185⟩,(R Z996 u28 28),(R u37 Z1873 37),(R u37 Z2716 37)⟩,⟨⟨Z453,Z3913,Z453,Z453⟩,Z1220,(R u121 Z2100 121),(R u57 Z2919 57)⟩,⟨⟨Z679,Z3993,Z679,Z679⟩,Z1493,Z2340,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u65 Z840 65),Z4072,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u30 Z1609 30),(R u57 Z2490 57),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,Z4103,Z884,Z884⟩,Z1726,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z319 71),Z3821,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1105,(R u37 Z1907 37),(R u120 Z2780 120)⟩,⟨⟨Z488,Z3942,Z488,Z488⟩,(R u121 Z1271 121),(R u107 Z2197 107),(R u57 Z3014 57)⟩,⟨⟨Z728,Z4018,Z728,Z728⟩,(R u30 Z1514 30),Z2372,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z913,Z4129,Z913,Z913⟩,Z1758,(R Z2641 u123 123)⟩,⟨⟨Z360,Z3875,Z360,Z360⟩,(R u7 Z1139 7),Z1958,Z2804⟩,⟨⟨Z546,Z3961,Z546,Z546⟩,(R Z1362 u28 28),(R u124 (R u107 Z2252 107) 124),(R u121 Z3144 121)⟩,⟨⟨Z771,Z4037,Z771,Z771⟩,Z1562,(R u107 Z2414 107),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3715,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,Z4161,Z970,Z970⟩,Z1840,(R u124 Z2682 124)⟩,⟨⟨(R u65 Z421 65),Z3899,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1182,(R u120 Z2051 120),Z2858⟩,⟨⟨(R Z624 u5 5),Z3980,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u124 (R u92 Z1436 92) 124),(R u101 Z2304 101),Z3231⟩,⟨⟨Z803,Z4056,Z803,Z803⟩,Z1590,Z2460,Z3505⟩⟩,⟨⟨⟨Z261,Z3780,Z261,Z261⟩,(R Z1046 u5 5),(R u37 Z1879 37),(R u101 Z2734 101)⟩,⟨⟨Z458,Z3918,Z458,Z458⟩,(R u120 Z1224 120),Z2117,(R u57 Z2923 57)⟩,⟨⟨Z685,Z3999,Z685,Z685⟩,(R Z1497 u94 94),Z2345,Z3274⟩,⟨⟨(R u65 Z849 65),Z4078,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u92 Z1637 92),(R u57 Z2503 57),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z4108,Z895,Z895⟩,Z1732,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1112,(R u37 Z1911 37),Z2786⟩,⟨⟨Z493,Z3946,Z493,Z493⟩,(R u121 Z1280 121),(R (R u107 Z2217 107) u123 123),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z740 71),Z4022,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1518 30),Z2376,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,Z4134,Z922,Z922⟩,Z1763,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z366 71),Z3879,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),Z2821⟩,⟨⟨(R Z569 u28 28),Z3965,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1366 u28 28),(R u124 (R u107 Z2257 107) 124),Z3158⟩,⟨⟨Z776,Z4041,Z776,Z776⟩,Z1566,Z2424,Z3439⟩⟩,⟨⟨⟨Z157,Z3753,Z157,Z157⟩,Z976,Z1847,(R u124 Z2688 124)⟩,⟨⟨(R u65 Z431 65),Z3903,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1194,(R u120 Z2056 120),(R u120 Z2892 120)⟩,⟨⟨Z632,Z3984,Z632,Z632⟩,(R u92 Z1441 92),(R u101 Z2316 101),Z3235⟩,⟨⟨Z809,Z4063,Z809,Z809⟩,Z1595,Z2472,Z3512⟩⟩,⟨⟨⟨Z290,Z3786,Z290,Z290⟩,Z1056,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨Z467,Z3922,Z467,Z467⟩,Z1229,Z2132,(R u57 Z2927 57)⟩,⟨⟨Z696,Z4003,Z696,Z696⟩,(R u30 Z1502 30),Z2356,Z3319⟩,⟨⟨Z864,Z4085,Z864,Z864⟩,Z1659,(R u121 Z2525 121),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z4114,Z902,Z902⟩,Z1750,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3839,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1124 u94 94),(R u101 Z1934 101),(R u120 Z2792 120)⟩,⟨⟨(R Z519 u43 43),Z3950,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1312 u28 28) u58 58),(R (R u107 Z2222 107) u123 123),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z748 71),Z4027,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1524 30),Z2380,Z3395⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨Z943,Z4147,Z943,Z943⟩,(R u107 Z1799 107),Z2657⟩,⟨⟨(R u71 Z370 71),Z3883,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2834 120)⟩,⟨⟨(R u92 Z575 92),Z3969,(R u92 Z575 92),(R u92 Z575 92)⟩,(R Z1393 u123 123),(R u124 Z2263 124),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z787,Z4048,Z787,Z787⟩,Z1574,Z2437,Z3449⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,(R Z991 u28 28),Z1867,Z2700⟩,⟨⟨Z444,Z3907,Z444,Z444⟩,Z1210,(R u57 Z2070 57),(R u120 Z2908 120)⟩,⟨⟨(R Z651 u69 69),Z3988,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2325,Z3257⟩,⟨⟨(R u1 Z817 1),Z4067,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1604,(R Z2485 u128 128),Z3524⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3792,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1073 u69 69),(R u101 Z1892 101),Z2753⟩,⟨⟨Z477,Z3928,Z477,Z477⟩,(R u57 Z1245 57),(R Z2141 u58 58),(R u121 Z2940 121)⟩,⟨⟨(R Z703 u94 94),Z4007,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1506 30),Z2362,Z3325⟩,⟨⟨Z873,Z4091,Z873,Z873⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3610,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,Z4100,Z879,Z879⟩,Z1712,Z2560⟩,⟨⟨(R u7 Z315 7),Z3817,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u30 Z1091 30),(R u101 (R Z1904 u69 69) 101),Z2773⟩,⟨⟨Z485,Z3939,Z485,Z485⟩,(R u57 Z1254 57),(R Z2167 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z716 7),Z4015,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1511 30),Z2369,Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z4121,Z909,Z909⟩,Z1755,Z2619⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,(R u101 Z1940 101),Z2797⟩,⟨⟨(R u107 Z535 107),Z3958,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1341,Z2241,(R u121 Z3138 121)⟩,⟨⟨Z768,Z4034,Z768,Z768⟩,Z1558,(R Z2408 u43 43),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z966,Z4156,Z966,Z966⟩,Z1831,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z410,Z3896,Z410,Z410⟩,(R u71 Z1174 71),(R Z2034 u56 56),Z2843⟩,⟨⟨Z599,Z3975,Z599,Z599⟩,(R u92 Z1431 92),Z2276,Z3225⟩,⟨⟨Z798,Z4053,Z798,Z798⟩,Z1586,Z2456,Z3486⟩⟩,⟨⟨⟨Z188,Z3775,Z188,Z188⟩,(R u92 Z1001 92),(R u37 Z1874 37),Z2722⟩,⟨⟨Z454,Z3914,Z454,Z454⟩,(R u120 Z1221 120),(R u121 (R u107 Z2102 107) 121),(R u57 Z2920 57)⟩,⟨⟨Z680,Z3994,Z680,Z680⟩,(R Z1494 u94 94),Z2341,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z843 65),Z4073,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u30 Z1610 30),(R u57 Z2493 57),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,Z4104,Z887,Z887⟩,Z1727,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1106,(R u37 Z1908 37),(R u120 Z2781 120)⟩,⟨⟨Z489,Z3943,Z489,Z489⟩,(R u121 Z1274 121),(R u107 Z2198 107),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u71 Z733 71),Z4019,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1515 30),Z2373,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z914,Z4130,Z914,Z914⟩,Z1759,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3876,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1143 7),(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨Z547,Z3962,Z547,Z547⟩,(R Z1363 u28 28),(R u107 Z2254 107),(R u121 Z3149 121)⟩,⟨⟨Z772,Z4038,Z772,Z772⟩,Z1563,(R u107 Z2415 107),Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,Z4167,Z971,Z971⟩,Z1842,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u65 Z422 65),Z3900,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1183,Z2052,(R u120 Z2886 120)⟩,⟨⟨Z626,Z3981,Z626,Z626⟩,(R u124 (R u92 Z1438 92) 124),(R u101 Z2307 101),Z3232⟩,⟨⟨Z804,Z4058,Z804,Z804⟩,Z1591,Z2461,Z3508⟩⟩,⟨⟨⟨Z285,Z3782,Z285,Z285⟩,(R Z1047 u5 5),(R u37 Z1880 37),(R u101 Z2736 101)⟩,⟨⟨Z459,Z3919,Z459,Z459⟩,(R u120 Z1226 120),Z2122,(R u57 Z2924 57)⟩,⟨⟨Z689,Z4000,Z689,Z689⟩,(R Z1498 u94 94),Z2346,Z3280⟩,⟨⟨(R u65 Z854 65),Z4079,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u92 Z1638 92),(R u121 Z2516 121),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4109,Z897,Z897⟩,Z1734,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z328 71),Z3833,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1118,(R u37 Z1915 37),Z2788⟩,⟨⟨Z496,Z3947,Z496,Z496⟩,Z1282,(R (R u107 Z2219 107) u123 123),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z742 71),Z4023,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1519 30),Z2377,Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4135,Z926,Z926⟩,Z1765,Z2647⟩,⟨⟨(R u71 Z367 71),Z3880,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨(R Z570 u28 28),Z3966,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1370 92),(R u124 (R u107 Z2259 107) 124),(R Z3179 u58 58)⟩,⟨⟨Z777,Z4043,Z777,Z777⟩,Z1569,(R u107 Z2427 107),Z3443⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,Z977,Z1853,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨Z436,Z3904,Z436,Z436⟩,Z1199,(R u120 Z2057 120),(R u120 Z2898 120)⟩,⟨⟨Z635,Z3985,Z635,Z635⟩,Z1447,(R u101 Z2317 101),Z3236⟩,⟨⟨Z810,Z4064,Z810,Z810⟩,Z1597,Z2479,Z3514⟩⟩,⟨⟨⟨Z292,Z3787,Z292,Z292⟩,Z1058,(R u101 Z1889 101),(R u101 Z2745 101)⟩,⟨⟨Z472,Z3925,Z472,Z472⟩,Z1235,Z2135,(R u57 Z2928 57)⟩,⟨⟨(R Z699 u94 94),Z4004,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1503 30),Z2358,Z3321⟩,⟨⟨Z865,Z4086,Z865,Z865⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z4115,Z903,Z903⟩,Z1751,Z2594⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,Z1125,(R u101 Z1936 101),(R u120 Z2793 120)⟩,⟨⟨(R u107 Z523 107),Z3951,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u92 Z1316 92),Z2223,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z749 71),Z4028,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1525 30),Z2381,Z3401⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨Z947,Z4148,Z947,Z947⟩,Z1814,Z2663⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,(R u71 Z1167 71),Z2011,(R u120 Z2836 120)⟩,⟨⟨(R u92 Z578 92),Z3970,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u124 (R u92 Z1424 92) 124),(R u124 Z2265 124),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z788,Z4049,Z788,Z788⟩,Z1580,Z2439,Z3460⟩⟩,⟨⟨⟨Z178,Z3761,Z178,Z178⟩,(R Z992 u28 28),Z1868,(R u37 Z2703 37)⟩,⟨⟨Z447,Z3908,Z447,Z447⟩,(R u120 Z1212 120),(R u57 Z2074 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z652,Z3989,Z652,Z652⟩,Z1488,Z2329,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u1 Z821 1),Z4068,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1605,(R Z2486 u128 128),Z3550⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3794,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1074 u69 69),(R u101 Z1895 101),Z2758⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,(R u57 Z1248 57),(R Z2143 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R Z704 u94 94),Z4008,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1507 30),Z2365,Z3327⟩,⟨⟨Z875,Z4092,Z875,Z875⟩,(R u101 (R u65 Z1692 65) 101),Z2548,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z4101,Z880,Z880⟩,Z1723,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z316 7),Z3818,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 Z1094 30),Z1905,(R Z2776 u56 56)⟩,⟨⟨Z486,Z3940,Z486,Z486⟩,(R u121 Z1268 121),(R Z2168 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z720 7),Z4016,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 Z1512 30),Z2370,Z3337⟩⟩,⟨⟨⟨Z61,Z3656,Z61,Z61⟩,⟨Z910,Z4123,Z910,Z910⟩,Z1756,Z2626⟩,⟨⟨(R u7 Z343 7),Z3873,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1135 7),(R u101 Z1941 101),Z2798⟩,⟨⟨(R u107 Z538 107),Z3959,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1355,(R u107 Z2250 107),(R u121 Z3142 121)⟩,⟨⟨Z769,Z4035,Z769,Z769⟩,Z1559,(R u107 Z2409 107),Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3712,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z967,Z4157,Z967,Z967⟩,Z1833,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z415 65),Z3897,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),(R Z2035 u56 56),Z2847⟩,⟨⟨(R Z620 u5 5),Z3978,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u124 (R u92 Z1433 92) 124),(R u37 Z2287 37),Z3226⟩,⟨⟨Z799,Z4054,Z799,Z799⟩,Z1588,Z2457,Z3488⟩⟩,⟨⟨⟨Z191,Z3776,Z191,Z191⟩,Z1019,(R u37 Z1875 37),(R u101 Z2729 101)⟩,⟨⟨Z455,Z3915,Z455,Z455⟩,Z1222,(R u121 (R u107 Z2106 107) 121),(R u57 Z2921 57)⟩,⟨⟨Z682,Z3997,Z682,Z682⟩,(R Z1495 u94 94),Z2342,Z3267⟩,⟨⟨(R u65 Z845 65),Z4074,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u30 Z1622 30),(R u57 Z2497 57),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z891,Z4105,Z891,Z891⟩,Z1728,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1108,(R u37 Z1909 37),(R u120 Z2783 120)⟩,⟨⟨Z490,Z3944,Z490,Z490⟩,(R u121 Z1277 121),(R u107 Z2201 107),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4020,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1516 30),Z2374,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z4131,Z917,Z917⟩,Z1760,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z364 71),Z3877,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1971 7) 37),Z2817⟩,⟨⟨Z548,Z3963,Z548,Z548⟩,(R Z1364 u28 28),(R u124 (R u107 Z2255 107) 124),(R u121 Z3150 121)⟩,⟨⟨Z774,Z4039,Z774,Z774⟩,Z1564,Z2418,Z3436⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,Z973,Z1843,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z424 65),Z3901,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1187,(R u120 Z2053 120),(R u120 Z2889 120)⟩,⟨⟨Z628,Z3982,Z628,Z628⟩,(R u124 (R u92 Z1439 92) 124),(R u101 Z2310 101),Z3233⟩,⟨⟨Z805,Z4059,Z805,Z805⟩,Z1592,Z2462,Z3509⟩⟩,⟨⟨⟨Z287,Z3783,Z287,Z287⟩,Z1051,(R u37 Z1883 37),(R u101 Z2738 101)⟩,⟨⟨Z460,Z3920,Z460,Z460⟩,(R u120 Z1227 120),Z2124,(R u57 Z2925 57)⟩,⟨⟨Z691,Z4001,Z691,Z691⟩,Z1499,Z2348,Z3317⟩,⟨⟨(R u65 Z856 65),Z4080,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u92 Z1649 92),(R u121 Z2519 121),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z4112,Z899,Z899⟩,Z1735,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1121,(R u101 Z1932 101),(R u120 Z2790 120)⟩,⟨⟨Z499,Z3948,Z499,Z499⟩,Z1288,(R (R u107 Z2220 107) u123 123),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z745 71),Z4024,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1520 30),Z2378,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z4138,Z935,Z935⟩,(R Z1787 u43 43),Z2650⟩,⟨⟨(R u71 Z368 71),Z3881,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),(R Z2829 u56 56)⟩,⟨⟨(R Z571 u28 28),Z3967,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1372 92),Z2260,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z778,Z4044,Z778,Z778⟩,Z1571,Z2432,Z3445⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,Z982,Z1855,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z440,Z3905,Z440,Z440⟩,(R Z1205 u56 56),Z2059,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z644,Z3986,Z644,Z644⟩,Z1473,(R u101 Z2320 101),Z3237⟩,⟨⟨Z811,Z4065,Z811,Z811⟩,Z1598,(R Z2482 u128 128),Z3515⟩⟩,⟨⟨⟨Z293,Z3789,Z293,Z293⟩,Z1064,(R u101 Z1890 101),(R u101 Z2746 101)⟩,⟨⟨Z473,Z3926,Z473,Z473⟩,(R u57 Z1239 57),(R Z2138 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z701 u94 94),Z4005,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1504 30),Z2359,Z3322⟩,⟨⟨Z866,Z4089,Z866,Z866⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121),Z3589⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z904,Z4118,Z904,Z904⟩,Z1752,Z2615⟩,⟨⟨(R u7 Z339 7),Z3854,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1126 u94 94),(R u101 Z1937 101),(R u120 Z2794 120)⟩,⟨⟨(R u107 Z526 107),Z3953,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u92 Z1317 92),Z2234,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z751 71),Z4029,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1553,Z2382,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3696,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,Z4151,Z956,Z956⟩,Z1818,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,(R u71 Z1169 71),Z2022,(R u120 Z2837 120)⟩,⟨⟨(R u92 Z588 92),Z3971,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u124 (R u92 Z1427 92) 124),(R u124 Z2266 124),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z795,Z4050,Z795,Z795⟩,Z1581,Z2444,Z3463⟩⟩,⟨⟨⟨Z179,Z3762,Z179,Z179⟩,(R Z994 u28 28),Z1869,(R u37 Z2710 37)⟩,⟨⟨Z450,Z3909,Z450,Z450⟩,(R u120 Z1215 120),(R u121 (R u107 Z2093 107) 121),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u30 Z664 30),Z3990,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1489,Z2330,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u1 Z830 1),Z4069,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1606,(R Z2487 u128 128),Z3563⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3801,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1075 u69 69),(R u101 Z1896 101),Z2762⟩,⟨⟨Z479,Z3935,Z479,Z479⟩,(R u57 Z1250 57),Z2154,(R u121 Z2942 121)⟩,⟨⟨Z705,Z4010,Z705,Z705⟩,(R u30 Z1508 30),Z2366,Z3328⟩,⟨⟨Z876,Z4093,Z876,Z876⟩,(R u101 (R u65 Z1698 65) 101),Z2551,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3614,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4102,Z882,Z882⟩,Z1724,(R Z2563 u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3820,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1103,(R u37 Z1906 37),(R Z2777 u56 56)⟩,⟨⟨Z487,Z3941,Z487,Z487⟩,(R u121 Z1270 121),(R Z2169 u122 122),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z723 7),Z4017,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1513 30),Z2371,Z3338⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z911,Z4128,Z911,Z911⟩,Z1757,Z2639⟩,⟨⟨(R u7 Z344 7),Z3874,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1137 7),Z1957,Z2799⟩,⟨⟨Z540,Z3960,Z540,Z540⟩,Z1358,(R u107 Z2251 107),(R u121 Z3143 121)⟩,⟨⟨Z770,Z4036,Z770,Z770⟩,Z1560,Z2411,Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z4160,Z969,Z969⟩,Z1839,(R u124 Z2681 124)⟩,⟨⟨(R u65 Z418 65),Z3898,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,(R u120 Z2049 120),Z2850⟩,⟨⟨(R Z621 u5 5),Z3979,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 (R u92 Z1435 92) 124),Z2299,Z3230⟩,⟨⟨Z800,Z4055,Z800,Z800⟩,Z1589,Z2458,Z3500⟩⟩,⟨⟨⟨Z247,Z3778,Z247,Z247⟩,Z1030,(R u37 Z1876 37),(R u101 Z2732 101)⟩,⟨⟨Z456,Z3916,Z456,Z456⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u57 Z2922 57)⟩,⟨⟨Z683,Z3998,Z683,Z683⟩,(R Z1496 u94 94),Z2343,Z3268⟩,⟨⟨(R u65 Z847 65),Z4077,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1631 u28 28),(R u57 Z2499 57),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z4107,Z892,Z892⟩,Z1729,Z2573⟩,⟨⟨(R u71 Z322 71),Z3825,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1109,(R u37 Z1910 37),Z2784⟩,⟨⟨Z492,Z3945,Z492,Z492⟩,(R u121 Z1279 121),(R u107 Z2205 107),Z3105⟩,⟨⟨(R u71 Z739 71),Z4021,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1517 30),Z2375,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z919,Z4133,Z919,Z919⟩,Z1761,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z365 71),Z3878,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1973 7) 37),Z2819⟩,⟨⟨(R Z567 u28 28),Z3964,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1365 u28 28),(R u107 Z2256 107),Z3155⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1565,(R u107 Z2420 107),Z3437⟩⟩,⟨⟨⟨Z155,Z3746,Z155,Z155⟩,Z974,Z1844,(R u124 Z2687 124)⟩,⟨⟨(R u65 Z427 65),Z3902,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1193,(R u120 Z2054 120),(R u120 Z2891 120)⟩,⟨⟨Z631,Z3983,Z631,Z631⟩,(R u124 (R u92 Z1440 92) 124),(R u101 Z2311 101),Z3234⟩,⟨⟨Z807,Z4060,Z807,Z807⟩,Z1594,Z2463,Z3510⟩⟩,⟨⟨⟨Z289,Z3784,Z289,Z289⟩,Z1054,(R u37 Z1885 37),(R u101 Z2740 101)⟩,⟨⟨Z461,Z3921,Z461,Z461⟩,(R u120 Z1228 120),Z2126,(R u57 Z2926 57)⟩,⟨⟨Z693,Z4002,Z693,Z693⟩,(R u30 Z1501 30),Z2354,Z3318⟩,⟨⟨Z859,Z4082,Z859,Z859⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z2523 121),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z4113,Z901,Z901⟩,Z1749,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1123 u94 94),(R u101 Z1933 101),(R u120 Z2791 120)⟩,⟨⟨(R Z515 u43 43),Z3949,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u30 Z1293 30),(R (R u107 Z2221 107) u123 123),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z746 71),Z4025,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1521 30),Z2379,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,Z4139,Z940,Z940⟩,(R Z1791 u43 43),Z2651⟩,⟨⟨(R u71 Z369 71),Z3882,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1999 71) 101),(R u120 Z2833 120)⟩,⟨⟨(R Z572 u28 28),Z3968,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1373 92),(R u124 Z2261 124),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z785,Z4045,Z785,Z785⟩,Z1572,Z2435,Z3446⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,Z989,Z1865,(R u124 Z2693 124)⟩,⟨⟨Z443,Z3906,Z443,Z443⟩,Z1209,Z2064,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z647 u69 69),Z3987,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1484,(R u101 Z2322 101),Z3251⟩,⟨⟨(R u1 Z814 1),Z4066,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1600,(R Z2484 u128 128),Z3519⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3791,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1072 u69 69),(R u101 Z1891 101),Z2748⟩,⟨⟨Z476,Z3927,Z476,Z476⟩,(R u57 Z1244 57),(R Z2140 u58 58),(R u121 Z2939 121)⟩,⟨⟨(R Z702 u94 94),Z4006,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1505 30),Z2361,Z3323⟩,⟨⟨Z868,Z4090,Z868,Z868⟩,(R u37 (R u1 Z1677 1) 37),Z2537,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,Z4119,Z907,Z907⟩,Z1753,Z2616⟩,⟨⟨(R u7 Z340 7),Z3861,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1127 u94 94),(R u101 Z1938 101),(R u120 Z2795 120)⟩,⟨⟨(R u107 Z529 107),Z3954,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u92 Z1328 92),Z2236,(R u121 Z3136 121)⟩,⟨⟨Z758,Z4032,Z758,Z758⟩,Z1554,Z2385,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3707,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4152,Z958,Z958⟩,Z1822,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),Z2026,(R u120 Z2839 120)⟩,⟨⟨(R u92 Z589 92),Z3973,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u124 (R u92 Z1429 92) 124),(R u124 Z2268 124),Z3211⟩,⟨⟨Z796,Z4051,Z796,Z796⟩,Z1582,Z2450,Z3467⟩⟩,⟨⟨⟨Z182,Z3763,Z182,Z182⟩,(R Z995 u28 28),Z1870,(R u37 Z2712 37)⟩,⟨⟨Z452,Z3910,Z452,Z452⟩,(R u120 Z1217 120),(R u121 Z2096 121),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u30 Z671 30),Z3992,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1490,Z2335,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z833,Z4070,Z833,Z833⟩,(R u30 Z1608 30),Z2488,Z3564⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3813,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,(R u101 Z1898 101),Z2770⟩,⟨⟨Z483,Z3936,Z483,Z483⟩,(R u57 Z1251 57),(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z710 7),Z4011,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1509 30),Z2367,Z3331⟩,⟨⟨Z877,Z4094,Z877,Z877⟩,(R u101 (R u65 Z1703 65) 101),Z2553,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724043 ok1724043)
