import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2480234 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126454038577176) (lf 286739) (lf 286739)) (lf 15369281669) (lf 15906513101) (lf 16175177963)) (node (node (lf 5436088337) (lf 117660629778496) (lf 5436088337) (lf 5436088337)) (lf 7449468971) (lf 712729) (lf 1007715)) (node (lf 100615985488019) (lf 101167217803412) (lf 69825498701855) (lf 572024230805094462)) (node (lf 1318945) (lf 141300197695665) (lf 4353927054535982596134) (lf 3227941))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 10403094675) (lf 125358553464916) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 16846135515) (lf 1126035161941164210)) (node (lf 101715094462601) (lf 101717107974313) (lf 6510338141) (lf 141304359002305)) (node (lf 88521223381137) (lf 117111747322053) (lf 7584161895) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 1474612) (lf 110510650499205) (lf 110510650499205)) (lf 92919941079177) (lf 14295916691) (lf 131407411994799)) (node (node (lf 83418980732527781374738436) (lf 131956697071716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16174686377) (lf 68725987057693) (lf 16577781943)) (node (lf 33537319477269) (lf 1423172670715232284) (lf 7181475939) (lf 3227907)) (node (lf 11208532131) (lf 179227241136199) (lf 128108608659657) (lf 3227987))) (node (node (node (lf 13758603405) (lf 126456051843126) (lf 13758603405) (lf 13758603405)) (lf 15772016811) (lf 990909030104334484) (lf 132507192107185)) (node (lf 117110136283269) (lf 12148170915) (lf 139103322218653) (lf 68727732019261)) (node (lf 6375612447) (lf 140200686117023) (lf 59930430971941) (lf 3326223)) (node (lf 10773348921001831055364) (lf 936859236700815496) (lf 15906726059) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 25841275035683) (lf 15906611405) (lf 139104396091621)) (node (node (lf 11879456905) (lf 138551351017536) (lf 11879456905) (lf 11879456905)) (lf 11879702699) (lf 696345) (lf 679987)) (node (lf 963857191877664914) (lf 531458844581576726) (lf 12913288357382577635358) (lf 141304358985951)) (node (lf 35736342732825) (lf 1153027620231119024) (lf 131407143297191) (lf 3326247))) (node (node (node (lf 11074183301) (lf 1376296) (lf 11074183301) (lf 11074183301)) (lf 127005875298467) (lf 132505178546321) (lf 69826572574767)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (lf 62125695639569) (lf 14698569883) (lf 974935)) (node (lf 828750302635278484) (lf 101717107875993) (lf 141302345490653) (lf 141304224686305)) (node (lf 123705863938193) (lf 117111478853765) (lf 57731273269289) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 117659824472116) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 1744981) (lf 1144046262788341934)) (node (node (lf 99516339626131) (lf 138553901154406) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 105180088500219139439820828) (lf 8523849851)) (node (lf 2213753419977885646860) (lf 35738356211759) (lf 13060772241828668530722) (lf 3293443)) (node (lf 12013854883) (lf 15436792007) (lf 128108608430249) (lf 3211615))) (node (node (node (lf 385055) (lf 1572928) (lf 385055) (lf 385055)) (lf 15906250917) (lf 6376054807) (lf 141303419347153)) (node (lf 30238247673875) (lf 1482805) (lf 139103053652125) (lf 68727664771132)) (node (lf 6375858207) (lf 1144019320927797406) (lf 468429893160960036) (lf 3227927)) (node (lf 125905424130211) (lf 1044949476249731208) (lf 9224444023324234498218) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 1712209) (lf 16980517101)) (node (node (lf 14027202705) (lf 123158724870216) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 1794139) (lf 2023635)) (node (lf 2214797335) (lf 105015642742935) (lf 140202833862871) (lf 9445881521099734106334)) (node (lf 53330676293649) (lf 1153027619828400288) (lf 9076843046387410583718) (lf 3260721))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 1035927981531652258) (lf 1080978823225868432) (lf 13503584177088541573166)) (node (node (lf 29139004465171) (lf 131955757547606) (lf 29139004465171) (lf 29139004465171)) (lf 11879702697) (lf 68725987057755) (lf 8523800631)) (node (lf 1270064574955216914) (lf 106115288604825) (lf 1153045214564942032) (lf 1157564759124345056)) (node (lf 123708011454617) (lf 125907840311429) (lf 7047258185) (lf 3195211))) (node (node (node (lf 756688309946753156) (lf 139650057355316) (lf 756688309946753156) (lf 756688309946753156)) (lf 6789194545579406164104) (lf 414377900465750036) (lf 62129722499121)) (node (node (lf 99516339658901) (lf 139654889193596) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497287824) (lf 139103053766869) (lf 8523833435)) (node (lf 121506572230805) (lf 69823350956063) (lf 15772475619) (lf 3211529)) (node (lf 29139809902627) (lf 4899528713) (lf 132506789159081) (lf 3342687))) (node (node (node (lf 1433759) (lf 1835104) (lf 1433759) (lf 1433759)) (lf 1062946280492531852) (lf 999917328870719638) (lf 9445818464107210014896)) (node (lf 47832446984211) (lf 32988906012708) (lf 9298167940976811278492) (lf 1153060609606910172)) (node (lf 14966595743) (lf 35738289143840) (lf 1062977070778040516) (lf 3326235)) (node (lf 12148088997) (lf 1925339) (lf 68726792478821) (lf 100065759117336)))) (node (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 10847144912193109418018) (lf 62128917192721) (lf 15906676941)) (node (node (lf 1812111379) (lf 138551887888456) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 6376087579) (lf 2056371)) (node (lf 88520954929301) (lf 9076626847213796245654) (lf 140202699612319) (lf 9445881518900173848766)) (node (lf 123705863954589) (lf 55530236715013) (lf 62129454243941) (lf 3277117))) (node (node (node (lf 9740061028098951421956) (lf 131952670539816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 468400752277372964) (lf 6107603027) (lf 140203907735783)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 68725987057749) (lf 17114783975)) (node (lf 86871888846994) (lf 35738221977629) (lf 1153045214564843680) (lf 1157563658807279808)) (node (lf 1335331) (lf 1026937276964839556) (lf 7584161833) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 116560447045686) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 121510330671253) (lf 508966138500743216)) (node (lf 117110136316053) (lf 3557187603) (lf 139103322218709) (lf 17114816747)) (node (lf 990879889489084556) (lf 106115691372719) (lf 59930430972003) (lf 3211535)) (node (lf 55528894308389) (lf 128106595147913) (lf 7449960547) (lf 3162479))) (node (node (node (lf 2214731785) (lf 2064508) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 5839167561) (lf 9445818463007429755056)) (node (lf 118207768879251) (lf 101167217918116) (lf 53332690034775) (lf 140754468831452)) (node (lf 12819095703) (lf 106115691389089) (lf 1062977070777794724) (lf 3277089)) (node (lf 125906229469349) (lf 7315497029) (lf 68726792429645) (lf 116558433779736))))) (node (node (node (node (node (lf 141839281831940) (lf 131951596797976) (lf 141839281831940) (lf 141839281831940)) (lf 125906229436549) (lf 14832738501) (lf 139104127639781)) (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 794709) (lf 1007667)) (node (lf 118209782145171) (lf 1499191) (lf 69825364451415) (lf 572024230804963390)) (node (lf 35736342749213) (lf 141300197695649) (lf 4353900032388126785574) (lf 3211559))) (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 132505178579089) (lf 69826572574827)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 14967070931) (lf 2023543)) (node (lf 101715631349909) (lf 101717107974297) (lf 53332690051105) (lf 141304358904033)) (node (lf 106113677893785) (lf 125907840344261) (lf 62129454243881) (lf 3227973))) (node (node (node (lf 92919001325701) (lf 105565196386356) (lf 92919001325701) (lf 92919001325701)) (lf 101716705222823) (lf 14698602707) (lf 140203773452463)) (node (node (lf 86321931657363) (lf 138553766936676) (lf 86321931657363) (lf 86321931657363)) (lf 12953460881) (lf 68725718556749) (lf 16577650871)) (node (lf 51129505521685) (lf 1423205656265465884) (lf 6778806307) (lf 3252619)) (node (lf 11476967587) (lf 127008023060679) (lf 128108608659625) (lf 3277139))) (node (node (node (lf 918820095555379332) (lf 131953610063926) (lf 918820095555379332) (lf 918820095555379332)) (lf 15771984035) (lf 120960574849172) (lf 141303419363561)) (node (lf 6641530511650192507012) (lf 12148170899) (lf 139103053717709) (lf 68726792364093)) (node (lf 4228112411) (lf 140200551833775) (lf 59930162274341) (lf 3178773)) (node (lf 10773348927598900822020) (lf 8560226109437932765320) (lf 16040943843) (lf 3342703)))) (node (node (node (node (lf 10872832132) (lf 98966515908636) (lf 10872832132) (lf 10872832132)) (lf 30239321546787) (lf 14832738445) (lf 132507057823949)) (node (node (lf 14026940553) (lf 139650862661696) (lf 14026940553) (lf 14026940553)) (lf 11879702695) (lf 794697) (lf 549504032302579762)) (node (lf 963870386419859607) (lf 531454995955236886) (lf 123710025195735) (lf 141304358887615)) (node (lf 35736342732817) (lf 1153027620231119008) (lf 9076870068535266394310) (lf 3260715))) (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 132506252353681) (lf 69826438324271)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 16846119067) (lf 974903)) (node (lf 828746454143238280) (lf 106115288703145) (lf 123710025212065) (lf 141304224686273)) (node (lf 123708011454621) (lf 125907571875973) (lf 7584161893) (lf 3293511))) (node (node (node (lf 110511187435657) (lf 125356405981236) (lf 110511187435657) (lf 110511187435657)) (lf 101716168319113) (lf 46734814781461) (lf 1144045712696983726)) (node (node (lf 117108525670547) (lf 139653412798566) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 123709890978005) (lf 8389615723)) (node (lf 3394471143134332141588) (lf 35738356211743) (lf 15504023779) (lf 3326211)) (node (lf 15235080355) (lf 1646665) (lf 132506789388489) (lf 3244383))) (node (node (node (lf 148437157003280) (lf 1638472) (lf 148437157003280) (lf 148437157003280)) (lf 15906152589) (lf 52232641470487) (lf 141303419314353)) (node (lf 30238650343447) (lf 33538661834773) (lf 9298167940976811344076) (lf 68726725247036)) (node (lf 10805829787) (lf 1581121) (lf 486445941139210276) (lf 3277079)) (node (lf 12148056227) (lf 181426532859980) (lf 1941613) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 62128917192781) (lf 16175177933)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 6376104027) (lf 2023603)) (node (lf 1677910025) (lf 7010591510958326464662) (lf 123710025162911) (lf 9445881521099734106302)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 9076870068535266164902) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 1080987069898653840) (lf 13503584176538450182190)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 12953460911) (lf 68725718605909) (lf 7986798679)) (node (lf 87421711769747) (lf 864792845495992488) (lf 1013431976714698912) (lf 1157564759124345024)) (node (lf 123708011454609) (lf 125908377182341) (lf 7047258153) (lf 3244363))) (node (node (node (lf 900803498022609028) (lf 1490998) (lf 900803498022609028) (lf 900803498022609028)) (lf 8560118009301034123428) (lf 121510330785989) (lf 508967238281003088)) (node (lf 117108525703317) (lf 1466419) (lf 121510733455517) (lf 17114833147)) (node (lf 121506572181645) (lf 69823216672799) (lf 15504007331) (lf 3227913)) (node (lf 55528088969251) (lf 3837283095438648967176) (lf 1080992019110232232) (lf 3228003))) (node (node (node (lf 11678236816) (lf 1867876) (lf 11678236816) (lf 11678236816)) (lf 129754184630412) (lf 1108007568553951382) (lf 8892402629997261095088)) (node (lf 47832447049751) (lf 32988906012692) (lf 9298154428528259072156) (lf 140754468946156)) (node (lf 10671579287) (lf 35738289045536) (lf 1062977070778040484) (lf 3178785)) (node (lf 11342749829) (lf 15705260236) (lf 68727060930661) (lf 1245208)))) (node (node (node (node (lf 2508919334607006007301) (lf 125354795368476) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 96218610196643) (lf 12396644407632368042000) (lf 16980484301)) (node (node (lf 5570207763) (lf 139651399532616) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 4501428942933745877018) (lf 1859795)) (node (lf 101715094462613) (lf 9076653869361651826838) (lf 1144037465621479582) (lf 9408965512754617893054)) (node (lf 106113677910169) (lf 55531042086981) (lf 7047274597) (lf 3309885))) (node (node (node (lf 9740205143287027277828) (lf 138549740404776) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468396903785332744) (lf 12470404365078758055954) (lf 132507192058031)) (node (node (lf 29139004465157) (lf 138553498501216) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607919) (lf 53332555767837) (lf 17114783959)) (node (lf 119857371898002) (lf 68723839311925) (lf 1153045214430625952) (lf 3162371)) (node (lf 2617548835) (lf 1630279) (lf 62129453998121) (lf 3211601))) (node (node (node (lf 9731940485) (lf 117659958689846) (lf 9731940485) (lf 9731940485)) (lf 8560118009301034107016) (lf 120960574963908) (lf 132507192107241)) (node (lf 99516339626117) (lf 3691405347) (lf 123709890928797) (lf 17114816731)) (node (lf 990879889489035404) (lf 106115691372703) (lf 59930162520133) (lf 3244303)) (node (lf 55528088969221) (lf 114912455598217) (lf 4501501009324950700074) (lf 3211631))) (node (node (node (lf 3288473609) (lf 2080894) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 712789) (lf 1007735)) (node (lf 100615985504407) (lf 101167217918100) (lf 69825498701915) (lf 2089087)) (node (lf 14966579351) (lf 141300197744825) (lf 1892455) (lf 3326241)) (node (lf 125905424130181) (lf 7315628109) (lf 13429734148749317144652) (lf 117657945423896))))) (node (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 8412526037914533249156) (lf 15906480325) (lf 15906726117)) (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 6510256153) (lf 811091)) (node (lf 118209782210711) (lf 279253416822489110) (lf 69825364418591) (lf 572024230268092478)) (node (lf 35736342749209) (lf 141300197630113) (lf 4353927054535982366758) (lf 3227943))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 12013723795) (lf 131955623329876) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 16846151899) (lf 1040503)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 436900847076114464) (lf 141304358904001)) (node (lf 123705863938201) (lf 112713432342661) (lf 7047274569) (lf 3342661))) (node (node (node (lf 110511187370117) (lf 109963242962996) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824393) (lf 14430134419) (lf 1080995317913796782)) (node (node (lf 99516071190675) (lf 139653278580836) (lf 99516071190675) (lf 99516071190675)) (lf 16174817457) (lf 68725718556701) (lf 974953)) (node (lf 51131384602653) (lf 1423205656064065564) (lf 7181492323) (lf 3260675)) (node (lf 12013838499) (lf 14362935495) (lf 132506789404873) (lf 3277149))) (node (node (node (lf 253969) (lf 138550679928886) (lf 253969) (lf 253969)) (lf 129204361715875) (lf 1761367) (lf 132507192074449)) (node (lf 7822230220957683957892) (lf 12282388643) (lf 121510330736797) (lf 68727664902236)) (node (lf 4228112407) (lf 140200551833759) (lf 486445941139456068) (lf 3326229)) (node (lf 11342749859) (lf 1044945627757707400) (lf 16846282987) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 15906480269) (lf 16175177957)) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 794649) (lf 2056439)) (node (lf 963870386419851410) (lf 531458844581478422) (lf 140202833862875) (lf 140204578693311)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 9076870068535266394278) (lf 3178801))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 819750800968704162) (lf 1080987069898653896) (lf 69826438291503)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 11215908654132681310224) (lf 9224371956933029675162) (lf 8523800679)) (node (lf 828750302635278472) (lf 106115288703129) (lf 123710025113761) (lf 141304224555201)) (node (lf 106113677861009) (lf 125908377247941) (lf 62129454227529) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 131953475846196) (lf 110512261177481) (lf 110512261177481)) (lf 128104984289417) (lf 6241820693) (lf 1974385)) (node (node (lf 117110136283283) (lf 138554572243056) (lf 117110136283283) (lf 117110136283283)) (lf 132503030800529) (lf 139103322218715) (lf 8389615707)) (node (lf 3394471143134332141580) (lf 69823350956087) (lf 15772459235) (lf 3350935)) (node (lf 8338730055520019054755) (lf 40136939708425) (lf 132506789388457) (lf 3277151))) (node (node (node (lf 1302673) (lf 1736788) (lf 1302673) (lf 1302673)) (lf 96768433094796) (lf 52232641372183) (lf 132506789224625)) (node (lf 47832447000599) (lf 29140480991253) (lf 8265136760400524181660) (lf 141304224768237)) (node (lf 10805829783) (lf 35738356260913) (lf 130307766132933) (lf 3326231)) (node (lf 15369281699) (lf 1794253) (lf 62129722712165) (lf 92369177608216)))) (node (node (node (node (lf 2483200005) (lf 116558702215196) (lf 2483200005) (lf 2483200005)) (lf 10846928735012546469922) (lf 62128917192777) (lf 139104127590605)) (node (node (lf 1204243) (lf 126457259802696) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 6241869907) (lf 2056419)) (node (lf 2214797333) (lf 9076653869361651925158) (lf 140202833862815) (lf 9445881521099733975230)) (node (lf 88521357631641) (lf 55530505183301) (lf 9076870067985174806694) (lf 3195197))) (node (node (node (lf 40134926016521) (lf 125355600674856) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 1728595) (lf 132507192090855)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 16174686383) (lf 51133398294557) (lf 7986798647)) (node (lf 120407194837147) (lf 833265998702641304) (lf 1153045214564941984) (lf 1157564759124213952)) (node (lf 7084274890716363292816) (lf 954875284611965060) (lf 57731139051561) (lf 3260747))) (node (node (node (lf 900812294115631236) (lf 105565330604086) (lf 900812294115631236) (lf 900812294115631236)) (lf 8560081976655523119240) (lf 121510330785941) (lf 508967238281003056)) (node (lf 99516071190661) (lf 3691421747) (lf 139103053766813) (lf 16980599019)) (node (lf 720662262378037388) (lf 11732696719620923834398) (lf 15772442787) (lf 3326217)) (node (lf 55528894275619) (lf 110514274869385) (lf 1925227) (lf 3342691))) (node (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (lf 129753781928076) (lf 1108003719927611542) (lf 9445818464107209818288)) (node (lf 10256777031044749778962) (lf 29140413874196) (lf 9298167940976408625308) (lf 140754468946140)) (node (lf 12819095707) (lf 35738154827808) (lf 1044961022799544484) (lf 3211553)) (node (lf 15369314469) (lf 7315529805) (lf 62129722662989) (lf 105563317338136)))) (node (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 100616656707747) (lf 123709085556937) (lf 9298240007368016167116)) (node (node (lf 5570224147) (lf 117661971955796) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 14967087323) (lf 1859763)) (node (lf 88520954929289) (lf 9076653868811560468630) (lf 1144036915530088606) (lf 141304359002353)) (node (lf 123705863954585) (lf 55531042021381) (lf 57731273498697) (lf 3277119))) (node (node (node (lf 9740205152083120300036) (lf 139649252048936) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 468400752277372936) (lf 14430150867) (lf 140203907735727)) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 12953460905) (lf 68725987057741) (lf 17114783927)) (node (lf 1286173) (lf 68723839311901) (lf 1859683) (lf 3187075)) (node (lf 2885984291) (lf 56630687899719) (lf 7047028777) (lf 3244369))) (node (node (node (lf 10537279629) (lf 123157516910646) (lf 10537279629) (lf 10537279629)) (lf 163830319898658) (lf 120960574963860) (lf 141303419363565)) (node (lf 117108525670533) (lf 3691405331) (lf 139103322218701) (lf 2072701)) (node (lf 2214846487) (lf 140200686117047) (lf 59930162520101) (lf 3260687)) (node (lf 55528894275589) (lf 128107132035209) (lf 16040960235) (lf 3244399))) (node (node (node (lf 5435957257) (lf 109964048269376) (lf 5435957257) (lf 5435957257)) (lf 4228259887) (lf 794711) (lf 974947)) (node (lf 118208171548823) (lf 828761849185206420) (lf 69825498701911) (lf 69827243663455)) (node (lf 14966841503) (lf 141300197744817) (lf 61029808365607) (lf 3178789)) (node (lf 12148056197) (lf 14027432133) (lf 132507057873125) (lf 123155503644696))))) (node (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 13758931085) (lf 16980484331)) (node (node (lf 10805715081) (lf 126456722931776) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 696393) (lf 811059)) (node (lf 819742003801809042) (lf 531458844581576742) (lf 12913153249393756520478) (lf 572022031244836926)) (node (lf 53330676293663) (lf 869299194036617376) (lf 131407277777063) (lf 3309863))) (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (lf 100617059360931) (lf 123709085524113) (lf 62129856897071)) (node (node (lf 12013756563) (lf 138552693194836) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 14967070875) (lf 974951)) (node (lf 720660063086346376) (lf 106115288719513) (lf 123710025212113) (lf 141304358772929)) (node (lf 106113677893777) (lf 125908377215173) (lf 7047274537) (lf 3211591))) (node (node (node (lf 110512261111941) (lf 116560312827956) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335497) (lf 14698569875) (lf 1144046262788374702)) (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 16174686353) (lf 68725718491165) (lf 2056315)) (node (lf 51131384569877) (lf 1564735) (lf 6913024035) (lf 3285391)) (node (lf 11476983971) (lf 15436677319) (lf 132506789404841) (lf 3162463))) (node (node (node (lf 385041) (lf 139650191573046) (lf 385041) (lf 385041)) (lf 128654538793122) (lf 6376054855) (lf 132507192074417)) (node (lf 1237015) (lf 12282388627) (lf 139103053717661) (lf 68727664902204)) (node (lf 6375596055) (lf 1144019871287591070) (lf 486445941139456036) (lf 3211543)) (node (lf 99517145063587) (lf 1044949476249747592) (lf 16040943787) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 1277980) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 8707854109071898083468) (lf 139104396091597)) (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 598041) (lf 2023651)) (node (lf 1253401) (lf 101717107859607) (lf 123710025195679) (lf 140203773386943)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 8781695141208057757862) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583082487970) (lf 1008921229187940496) (lf 13503521126143666995246)) (node (node (lf 29138736029715) (lf 126458199326806) (lf 29138736029715) (lf 29138736029715)) (lf 11216124826914795094032) (lf 1810525) (lf 8523800663)) (node (lf 828750302635262088) (lf 101716973658265) (lf 141302345474257) (lf 141303419248833)) (node (lf 123705863905425) (lf 117111747289221) (lf 62129454227497) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 138550545711156) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160329) (lf 51132995510293) (lf 62129856946225)) (node (node (lf 86321931657349) (lf 139654083887216) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607889) (lf 123709890977949) (lf 8523833451)) (node (lf 3394471143134332092428) (lf 69823350956079) (lf 15369789603) (lf 3178761)) (node (lf 1351717) (lf 44535120453641) (lf 128108474212521) (lf 3318163))) (node (node (node (lf 1433745) (lf 1753174) (lf 1433745) (lf 1433745)) (lf 129754184630436) (lf 1108007568553951430) (lf 9445818464107210014928)) (node (lf 30238650327059) (lf 33538661720085) (lf 9298167940976811344028) (lf 141304224653533)) (node (lf 12819112095) (lf 35738289143856) (lf 130307497435301) (lf 3244315)) (node (lf 125906229436579) (lf 1925325) (lf 68727060930667) (lf 98966247473176)))) (node (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 10847144907794660253730) (lf 62127843385361) (lf 16980484325)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 6241869851) (lf 2056403)) (node (lf 144128933447761928) (lf 9076653869361651925142) (lf 140202699612375) (lf 9445881521099197104318)) (node (lf 106113677910173) (lf 55531042054213) (lf 1908841) (lf 3244349))) (node (node (node (lf 40134926082057) (lf 126455112319016) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 5839167571) (lf 140203907735787)) (node (node (lf 29138736029701) (lf 125359358771296) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 68725718605853) (lf 7986667575)) (node (lf 120407060603027) (lf 864792845495894168) (lf 9445746397716005126304) (lf 1157564758318907584)) (node (lf 8265006124671624773776) (lf 1026932878649892996) (lf 7584161865) (lf 3293515))) (node (node (node (lf 1155085) (lf 109963377180726) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 117112149942421) (lf 508967238012370992)) (node (lf 117108257235077) (lf 3557187619) (lf 123709890928845) (lf 16980599003)) (node (lf 990879889489084564) (lf 11732696719070564040734) (lf 1876069) (lf 3162383)) (node (lf 29139809902597) (lf 114912455614601) (lf 7449976939) (lf 3309933))) (node (node (node (lf 3288473613) (lf 1966192) (lf 3288473613) (lf 3288473613)) (lf 129754184581260) (lf 1108007568553853078) (lf 9445818464106941382832)) (node (lf 100615582834835) (lf 32988905898004) (lf 1826911) (lf 139105000063196)) (node (lf 14966579355) (lf 106115691389105) (lf 1062975421309026468) (lf 3244321)) (node (lf 99517145063557) (lf 6241755205) (lf 68727060930637) (lf 109961363914776)))) (node (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 114912724066449) (lf 1957999)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 14832853203) (lf 1728691)) (node (lf 101715631349911) (lf 106115288719541) (lf 1843297) (lf 141304359002337)) (node (lf 123708011454623) (lf 11953868503918762827780) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 100067638165556) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277356552) (lf 14698586323) (lf 140203773485287)) (node (node (lf 46732801122309) (lf 126459138850916) (lf 46732801122309) (lf 46732801122309)) (lf 11879653521) (lf 53332555702301) (lf 16577781975)) (node (lf 33537051025429) (lf 68723570810909) (lf 6913040483) (lf 3195139)) (node (lf 3615787041520735256611) (lf 179226167279687) (lf 132506789404901) (lf 3342673))) (node (node (node (lf 10537246853) (lf 125356540198966) (lf 10537246853) (lf 10537246853)) (lf 11745452195) (lf 117112082825364) (lf 132507192107217)) (node (lf 117110136348821) (lf 12282405043) (lf 123709890863261) (lf 68727732019293)) (node (lf 4228128799) (lf 140200686117039) (lf 55531981545509) (lf 3293455)) (node (lf 10773132748219717271556) (lf 1044949476249747652) (lf 15906726115) (lf 3285391))) (node (node (node (lf 3288604689) (lf 116561118134336) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 712777) (lf 974899)) (node (lf 118209782161559) (lf 99517749035156) (lf 53332690001951) (lf 572024230805094494)) (node (lf 8191210140627843104918) (lf 141300197744801) (lf 4353927054535982596166) (lf 3195173)) (node (lf 15369412773) (lf 14832771277) (lf 139104396091627) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p2480234 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a51dc1fb04ad28e60b88a37811a01ca3b1c00301821cec3f38762946b08040f6800a945b0eb422d4a1b887e1182489c54b074e17042ba481983f60ecc2ba44698bfe18d433742439032165c5168243102e0f0c35f8469103e10941ef83e70d8a244c1f989a58c6a15442c5491387420e8c40a881b091216cc3f5804f10111b16285844308dd11a635f83c30b2e16ac2dc881b1012152c2c8821f044611a440a84890fd6013c1f383e5084e0eac039800b0a2611142374469887a24f41d3845b0a4e0f7a121ca2d0b2e120423d87eb102a090c40f85ab0b72206c404854b074e26940fd8574848711ec40a84810fd628b436288190b2e109451a881b0b66202402783e907420ea451b82430aa2154c489800b018e1172121c47b102a206421284810fd6013c1f483a107520f9c51c83f30486286c4118469101a1b0419489490b1a096418c863b059a288607d807294371ae431c8a210e4614343884469903212043f5842508f6205402783e907520e8451b8a39122628ec4088a1b069a11a251dc72f036214ea50dc81914361b244f7882092f706041b844698e0611a418482d508ba03644054243840e089410f82230b12203400580c7048619dc391872f1436208c408834d12f60c32121c2cd048601cc0ce812e947318d430082c10ce528de348869b088210fc00583f3043e18d42c64a358a960e9c2b8860b0bfa244c1f98a33887e116a516c8190b2e20742d0859b103e206c2128a2d102e0f2423d83df074e2052516c8190b42207c212859b1036169c4048597145a205424487eb009e0fa41d183ab14661a6c221844507e6002c2fe81e90ae528ce2cb8819084a013c1f483ab074628cc347854f0a9a002c1f980f90a1611ca519c597145d28c615c8072945f18340fa8572945b10f41d3845b122628ae2fe8a298a9a15c2513c0d708bd289602283a907c9288e34a87128f5f24143d749c38da6270a510c69711d2135c3d7c3a108b50aee16782bb00e51cf639e87af07d5287e29f8566943b0f242e483c494371ca439188210d92208a50cc6c90dcd27be37c86f50bfe183c4f748e18d620d3431285a311c1285e03d807906e517662eb85d90ac91c1e0bb84a70a351c16383867b0e09285633f86830e05284e31e82b90ced28460d181a5110527fe15e89fe937306c44dc4a0f8e522422506c6830dd1282e289807294130e9c2b84a078a9e15ca502c7b107d5280e38f8a018a221aec38a494985ca25224ffc1e504a127f606984e713f710f422e49f9834a049a3a6c74d0f7127de481885293eb1a6c22e49f3883a14ea4f8c6d513df1b5c1f944998932125c29249a58b9e26924f6c4e1034a26124ddc71f137527ae1af836100e527a612c81c104b5279e10e831893cb088403949e3858207d412d49e1834a04b24efc1e904ad27762a5857093b70ce417b49d983d60bfa4ebc1ff13ab185c2b949d383d60be24e8c2c10c2219e24e7c34d0e0127360f882c104b5272e03d83749393101420186f0938f089412b49c58da61bc24e1c6390e2527061e186bf08e926961d389a503d226fe00580c70882117a4dec5890e3526ee369896693731cb41c849b7874e15d24dac21d05ca0c624d9c35d0d7a1c4a4d8c53f0b3615a24d7c221134f269c1ac89ad8d260c6a4d5c21d05ca0c4a146c28d135305bc03949a786b20c4a4d2c3a7132e15d24d1c2b700e526860f4800a933f079c17c499d85c20be24cdc43f08b9266637986f90daa24124cbc69b0a9e260c22f4995867a1baa4c9c6bb08e526460668980931f0b8c4c6c0c505f5262e30b86f29313031c09549878d321bda4c2c4250a75260e063800a93031104055497f910a06c445b478b8fbe1e2a4bec1b1025925ee234870292f320b444985cd112d25de196832f105525d62e7832f03f2095a4b9c6270c4225c603583eb0eb225be3f487b092db0fc4278496b862a0c640bc810892d3136c22e49678de6259637a89638c0e24124b0c4e70de9257e26c845c92bb10f423a495b85c6033417d495988821a824abc54b0b8616324aac2e312a70b84005495182e6028c083494f8c4a19524a6c18906e9252e27b86fe92930b9c0054947887a11ca4a2c4e70ded250e10885809283137c26783f2927f1204447493d887a11ba49dc5eb0dcd24e6063844108b924de26286e8926b10141da4933835e01ca44ac5a7112924c614e86670cc208e40e78572925f037c17f492d8d6a1604343830a92571eb43b0c06b0e9a1d82494c19b035a01ca493c05d012524960e3823092470b141c64921833e06cc039491f84220c1a48ec60d03fe15ca48dc6b511c124660ec82f0922f10dc345491584ee09cc0e182669227132c488c4d707e5243e06882fa921b06341b8490b800601ac39f87e90eb11d0e00187430e81242630886f2920f0b54179490589a2138c1f9490385aa0bd2480c4cd11ff13741f948fd873623ee00183eb0e821f943d948f989b21bc247bc3f109e523d621582cd0ced23ce198839091e302f417948ef80d60abc476c7570fce1e32475c1f105f123a636c86db07e5239e0d4819900e523960d5838c91c7079c0fb800a91c308442c08687060d237e46f847d0916223a46fc8ab08fe224246ec47d091a1fea46dc89d08fa227a46cc47d0916223c44e88d7874e116a46ac85b08fa2172469c1e70015) (q (ReplayFast.packedGroup 6 0x2bce1ff84090ce92bae43d872510ed2ac605c8ad8951b076446041cb8c1a15e20e4c1cb03921a824a0c0bd15b1048609088f7890e21aa279c4f306112396282850312e11dee1f5874d0ef522462a785768a5f14bc0354867815a049a320c487090622420dfc20b037d14be3ab87e70ee513be30681f50af104864348b290242090e24487f282a72a6c43741218dba11242778121161a2bac53d41218c821b7422484ef02420af416182b310a611ec121847b10ee20a4437887b0b7201cc07e851308e20eec1e183d910e9048654681530241090e575886e82431b7422484ef0c8212bc1c3838d06621c9c2978529024220345558866824311ec36e844911ee0b5447289410d920b5428f84af0dd21b9419f85f304862bcc40b812110352506580882291cb2c0440f412191ca11c4073812106160f9c10885c1103923961dd83c3103a0f6610886250b09054e36e844909de2a341c388e50a521c9c3208853128211ec19884af10ee0f6443d80ad02a62ac21ecc2d510f620a443786c90dca17ac2f988730a9a2c9c090847107b20f542b84b2793f2039c1858207042221d4523847788f621ba238c4710d2211da546c6dd08920ba402d8a8d0dba112447b89eb095e2c6c43d8aab867e2b8a546c2e90dba112402d885308f619042578a8d10ed1dfe3f4877e951b0b541a3886f13d621ec36486e50be621cc5558b27151a291a555c3310b9e2aaa59ac6bf078611da599c3d70b1d13ce073812880b713bc213804b012613cc02e805b093a14e41bd897d025e027c0724b318e7a1e823cec6ab10a50d5615082a906aa1e74035475d8fbe1d72597ca4710e92cb6236858295631b2448186e5039e2ac2566c63914462b32595c1cf120529ee3528a7a8ffb120c24487fc8c831904594c48310e12c9e429882910ea2c8e16a891e963b120c23d88aa961b1aa4355885a924f10a44934ad185aa0c1a320c449161a2b4432084af05d20cd459181ab164a2c7456c4b25867e203a591c2c50e5e0e42590c6130ce9190616284250e5e1b7408784ef0c8214e427b838d163f0d1c56b887a89e7024c205805d09e52b463978425058a174433c8601084a17445684b1d817a02e43f54ad18cf217ac2578ad116352c461a3838c961b2c3416a872f084a0b145888b1d05e60cfc58d4b1d8e5e10941628b11017a2c6e4a0880e9633171431c8676961b1cbc5868aeb08f6216a58bc1d9143d2c5619f82f0962704f42794b118c6e180433a4b0f817a241a586c52b036624844f5863d0e2d2c2e16a891896130f0c2374b0783b20bd2582c55b0d15112e342844b0ad12c0e07c847296030cfc4784aed81fe11ca526c4af15c5282e18b831501f62792320c6a30d4a1aa435588cb100e22d443385c509de2bb41e180ff0c820c9c5268477009608ac5054aff8cee19e457ec40915f717741f944ef834606c42774aed8d7e0f0c57c84eb093e12742374aa5844a291c3ff48cb8d4a232a320c6bf07861b1457c83e7154a0fcc29384270c822bb423b4af988060ffc1ef494b8c3e252a57bc35b06b201ca575c7270d76144429c83ff084e23a45754af5868e247a579c9411011225644a85bd0b4a20da44ac89510592bc64f585150e2d268e16489a286cb0d8c1b2807295df03fc0964aed81fa01ca575c9eb0e291c6602480928e2f1c64346871691ef0fbc47b4ae9882a1962573ca0d05e113d62e5857089df13d41f684ee9477011c51d4ae58cfe0bca571c6c90dd12b86073847295bf152c5664add85960e3a56dc04d04b12b6650682f295af1b243814ad580ba06840ad4ad38fce1cec00147a38fca1e8a568c33f0dd52b3e02782588ea71f943a94acd8d7218e42c54acb8c1e1bc24d7c325135d2b2623a84770886146a563c4c10dd12b16195830095870cec44547b98f720faa560c1d90b5e08fa55fc20706392af62f586f695770b541854ab98d22116a55bc95505f52ad626884ac93530c6418b829713512ace22f869f05fd2ac62f58276955f0bf434f845e955b1a3418a4aab809e068c09789e91553033c061800a954f013c1f24a9f80622a7a552c3c30d8a162c2a883f2954707644814aa1872e29da54fc20704792a760ec88c492d708744b54a9b81da1adc18448ed85860acc03942ad855a23b40354a998eb201aa54bc53f0afd2a5606c82fa952702b41794a91816a0bd2547c6970a760ff422d417782ee04ea546c207060d2a2e1128314951306341ba4a8783fe0bfa542c4070aed2a0e0ff82f8950316fc2b94a7f82060c6253ec69905f129ee355886694f31ecc1f54a778a7e159253ac0ff08e916b61cb85ad0ad529ce103823894e300c411f4a578146295a537c0ff062d29b61a3831494d71b4c43d48cb8d4e232a534c0ff06520c5a533c5c30ae5299605c82f494c70a741c34a61823a094252fc61b0df11ebe4f886d50d2e1eba3e2c3ad0aed1ed63e2874787d61d1c3da4a5d840e160a52dc06104ed296614881c704cd295e0b9813a94ab1a542a689010de1294e1d5857494a320640fd8a4f84ae15cc2ba840500420ed2499c19d1265293607f8319149704a4096801d1291292607f8318948f152c35f83c30b82164248fc6b5123d29162cf82110471290e10885a9047529064f786f3080627c250dc4d1143528fe05c82f686af01ac1ab879d8eba1f7c3ce4a3d8be6) (ReplayFast.packedGroup 6 0x6340a54833916e16cc41940a382e6028c0864b258d2e117258fc2a30bde25c2123c2070616039c093824702512c763648ad706e20dbc37481610926141c03f87610fa1219e16a87c705e6039c4334ab5857e0ac40394aa7857a0cc41c34a8f891a1fc250fc48d1179282e42b848f0fe1201e403848f113524fe505893f0fed282e23f848f0ff52816246848b0fed27de23884730d7e0f1a4ecc54d0d411fa6025842901251f9e16b82d90e851f96204840508c11d6e27d84fd0f721d1c3ad874b0a861a2a3efc6eb0dce12dc26386cb14f11f6634b845e8f9f1a7c23047c785aa0c222c7c58f0d1e164a0f0cad30e861df453c85f903c11f0e30083f28f3f1b5c4ec474b8f3e1d2a3c4c79f0f111dc63cf87708edb1e7c3b647658f3e1d923aac79f0ea90fae3e783ea80d71f3c03540038f9e000a3d5c7cf0f551d163ef874488771f9421d47858fca1e123c0c7e50f011da63f287688f531f943d447c18fd22812054c7e901511e563f487948eaf1f9c3ab47b78fce1f623afc7e70f8d10ee3e0843a8eb71f0c21d43eb8f6e0faa035c75f00d51d5e3ab806a8e931d6c03540038e92000a3a2c74500051d2e3a5800286ab0a9c1aa49eb8652282a46cc48311b1278e26b8a8e93b310fc55a49d38b36287a4bac2e113b125be2e689e29283013c4ba492585c2274a46dc29112491d7658e88da8037006c3ae4927884e01ca48bc35d0e4a0e3a3eac6250fa714fc2c047b38e4e1ec628885348ebb2c944a0880e8eb3131457147418d7e0f0c2c5473f87862a9a334c75d00d5006e00d82428a931a9443d444d85b20b5c0eb874286f703b418542ad8a0e0fac4b787c881531cfc00140578caa194c04182ac807f00fc128401b90d2016c36e801b064e0e441c3834706ba0d641ad8af700ba2b540ac80c3019e04ec1f683f1095612a448a800b1292015c397861d0a9e02a4465887b10ee21d436482938c4a1c02054c6c10d41015e434801b064e0e1c57b805d06b2016c0ac835b15aa030c09d83f1122a17ac1ae83910dba1cc4334860d124e1c64149401b90d2016c00d838d070e0cc459487270e5e214c226847b090e20a443b886b10de16e43a0837b120627dc056815b02ae018402f805704de28d405180a9024e27040188875042208ea1bdc1cf03b209dc52d826f10e6017c02b81570186046c005825f04c601cc3d883f280af0dec02b8072889b29ec42985eb08f621dc43d8549089a2c9a2a4c2d50bd620a443785b912062c9c0ec84b3098621cc3ac8b4b0a1614cc2088659054215223d8c50f02fd1d661a9830902ce2b5a3a0c05d15aa2cf413b45ad8b6616e446045498ca6196431182a912e10dee09a813307e6002c51a826b84c609ba02bc26104be0fcc09b800a803721a402d8b2916b627ac135801b00ae2d7402f806114f60d1c087844910a621ec414887705aa1b241838309123e2c7c38082070416039c43a84f702ce187c311837b120602fc05989f70006155c3a5873f0f3e1fa43ea87670a92245c07a437b839e0764439854b0a6a0dec2d6897d0b822ccc29945ad8a960ed42bb40578e5e261447b401b8a3e09ac5ad89eb14f60d1c36e85eb10a621ec41482d50d9216b45af887700ae16e459384b309860c1c184891f163e1c04106820b02ce188c1f587b30f621f943f487410fa61d643e4806b0a0e0aa421b80f10cb21a2c001807d0a9202fc1ce81d7003516b62f5872f0c1a2614149c82910e621ac0ec85b3072e15aa135cb5b13d60cc41c8848310e21cbc13585ad015a055c0ba8369052609bc0e781f513ef21ec43b88730be616ac593844f0ad516b65ad89eb06620e4424188710e5e09ac36e8b5f00be018453d83470b5a01cc0be817502ae030c5b28b670016081c4ff45ad852609bc14bc1cf13ed09ae36e8b5f00c229ec1a385eb04d62d8c056815702ea0da414b825304a2013c43d887710d61b243808a190c4a0bbc43a85ad0b8621ca5b1ca7b068e2d8c039817d16ca09441038b6795a2214a5b2c04f086214ca5b1c23314f60d1c13c885310f621dc16a8903060e1b243808b270376188c31284b309862d8610b874d87d61d343c44b5f82b2056c5ae817501420da409d829307da0fc41368a350c392d760ac827302ea0a4c1b44b5b80de01b402e8ad506d20564061813b094e120c43887270a690a36046828c96b3153c0e64b578d0e159a39dc00303c21cec3f3877c937b26f418e4b558ace2d4e34382f496a30cfc4a0c4c512812d3e16382b500e5249e0258926969b098c0e64b4b8c3218141f94b4987d618bc3d887e90fb52d1e2128532967b02b459547918f221f7c3bc405b895e016c59e4b4588f612243fd4b438d86041418b44a18942127438a4b418812102c1394b3f867e1ba259ecb251282203a59dc33f15b1190634c8314824303dc072405b8242190402d886882a303fc238405b967606ac02d82b305862cf41c5852900e6090c07d817f02a204a259ec35b00e5016e0d5805b070e2cee193824280b7090c57b84490dba0ba402d88f69673013c09749e1809e03fc4f04b278d921b92320c12110d22c9c32082c30566193436e807315ee065c3fe832716721cc41c54b398d7a03ec18b8949019e04a259bc0b905e52c9e434864114230b1443b4641824221a42418b1d0ffa190407f8a11064e0e1c096804b15ed))) (q (q (ReplayFast.packedGroup 6 0xaba678c5bf13b933be274860f0ded33b631a85510e8133ae31a85510b19338626a8ce094b70b0452d4ce9869a214a4e7c6c9139d339e00d8840945f152c5174ce580f601f432c4ce392c62fc2670c4e907e5337e246887095bf16fc56f4cc199821b9a66ec3c31841336e28887230e21336631c86b90e2205f43894135826a12b2578c6750e2e10ac28a80728ccf0b3c15d866715e1335e16a82f0963f0b04338478d86920d2c3ab878d163e12c425e8ca1055d2c7e3ab878d0dd21bac3668b1f055d33562c7887499a70b5454d4b1f8bee2c7a668c20d0416242a65ec2f3197a1ba2667c51108de11c434b8445020e05e438a4c7d85a631f2666c4b312e1332e1088cc9869a1ac4568423585aa08d41b74cc78962331636686e891d31ba437383fb096229e211ac307046a0bc23ecc7d911d1330e1b7837518720d240c8897089ff0a940c8837489f313fc27c897099831a042b24cbf816a0bda65ec0ad197712bc22e4cb985ee0bc405b87e6996f2a643a480a90fce02bc1794cb596ae0bc258bc5f3162d31ee57b8c7a9967321c2b24cb18be229e2657c39710d532b61cb8c2a995707642b54ca98b5e076411c4ca7839e0bda652c0ad05ed328e1a7835112e132362d18c8c993f17bc64f4ca185462c7c4b88c9f8d961b9a648c80f1922118c22e8c9d8752326e220800a993318a43118970889b0bdc22682f2992f175447d4c95803a00a412b4c9384ee09b42f082669923032c06e800a8e171c2c14d8366991f1f9c5c24c8d8c4e195a3eac5990fa9322e2f98872991312bc3744c878d021b92642c1fd0015320e06c8aae99030e4c2b24c7f85ca1b04114831c98fb073c17f4a238d7218e43918a230b2931ee4768388940721ec5358a0298f311d4237817b013e041a63bcb730dfd31d614986810afd31ce06a800a959311c423a8ac90d3e05f45a14c71877a161262ccc590ae131963678c6498df07644394c6d840e089442986b1069a28541834c6b869e0a8c1b94c6987321f9a633c43d08b53196368897098c7039c2384c618aa21a8262fc0d708be00840954c5d89a2117262dc3a9144d2e0e0ec8b8298b300b41da4c57831a149262ac3bd0afd16ee20a85bb0cad311636b84d10de926664cc85ff0c1e241462283f2989b13542748c4c98a70b241c84c2b817230aa628c47910d5313e37988ff8df21b5c36a88fe989b1b541f94c4b81ae260a624c0cd188f038400549639332258c5af4c458dae1bd24b5c2e1064225aa621c34d0525310630486f314821a542b84c3f89ba1be261ec54b0b2130ee34f845c98730d2c61bc18706e130d618583070e8a05943b580f498670cec4204c3181521e9c1df4c2f83ba0bd2518c6b1185d0b361668a30985f0b541a68308985707645a98c2a985b0efc3d48a78985707642b44c2982da041a60fc32701fe307c4be49278a6a14ec28a8926984f132c28685348fb31f642018b24984b1a0c3804c23864e2bdc18a831704562882610c6c301fe257260fc3270362012c57b838e983b0b6c16e80a896430b1c2118b2098370e9c60a857498331aec60bc5111279305634d845e9827084411e4c118d922fb61a686b10e052ec619d833d1082203c5f281fd03d6002c5d88bec981f1abc27e86fe981b0b141c84c0b853208b2604c4b30dd1301e0ff8300980b032417f494d854e25324b9c6590caa10642098972980717f41f94c01888e0b8c3504bff868e248a5fec28504fe08e25fdc27f16912fe62a0856497ef29e42a1874297eb0b1400d4bf389722b8a3c5c72710e109763c587470a822e4431182a104ba176a5f8c48910d92fbe14f834f06dd2fb617182fa97d729e43d489710a0a0efa5f4c72310e12f9e3608553045216325f2c2f906020b8c1708bae8faf074405445fb8bf60fac3eb4be392aa0bfa5f0c2a5031f063c1ba4bdf891e22323dac6230e0113263da84c897bb130c2fb86e497b70c7c16f8a829773150c5dc4bd98a9617042b94bd786ba28025eac34706e12f4e22186a097a30c7c5cac391172a0e2a5e7c18f0e912f3611f81bb04792f2e2df854b12392f2610c823c973317b45cc8bc78bea1f025e2c24310d92f0e30486f0978318541f94bbf8d5620fa5deca6b0de92ea65d4800a96ab07645aa4bbb87460fca5dcc1d30acd2ede16f831f05f12ed63ca83449767296c1f940118472004411e4bb181922ebe06d800a975b09fc3804bab806e08ea5d4c2e305fd2e9e16f831f05f52e9617f830105be0cda45cc8b9119e1ca445e48b98e3e1c7445c4ba3957a19623cdc0030f352e864628b9f8c2e1bda5cec7c90a0d2e6e0af81610e052e662f6856b07361f025cbc1fd06012e561ad82ba9727189435686fe8bdb17b42a085669723188c2f6865489eb0e8c27a4b8f874617042b84b8d80e201b41684b8b8daa180c37b4b89868e187c3894b8787220e2c1ad88ec970b0d3c1a88748970714fc2cf85669703185430183f296ff17743224b7d851e19125bdc3970ad12de630f865496ef104429b42938d5a0a4a5bac6b50422167c29f858296e713ec280897096e300dc2dd823e96df186c5b6c60707e52dae3b887d096d30b8c06482fa96cf11cc22183f296cb13dc1dd847096c71a6c2374b5f8dea1be45aec6d50dae2d6e30d83f2967b17ac2b349358aea24d42b94b338d7218fc2c5414b8982) (ReplayFast.packedGroup 6 0xe4c1cf845f0f4210d439e86d10d1515660ec85b311e20bdc17885670ad202f405880bb05ae17d424bcad30f420e7a18dc4c10241045e01c8869022e1cbc396872710ee21e443d85f304f30cfc50c4117807221a40ec85b3022e12bc090887909b221b405e847b120621bc4298c1f01fe0c9c14e8a7112f9048619f8ae6822f00e443481b103b216cc4c2887716be21e419f85f311e2159a01ec86d09b22d7a01cc03d10da045c43a859b017a00e419c82f705e607640ea81dd05a60b54414831b10a60d1c23d848910de1fcc3618a68822f00f443680bd0672045c41481d905ed045e01e886d048609e402785c9007a21b405e8339027a0ba417982d305aa15644298329044a1b0418c8c95024100f613c8339092e073c0ec81d503ba20a401e88750b92045c3f9804f0f1e0bb442982d505e602b405887430e8a21c40c682ed10a630e41b88375068e0d341a4829d10f61d2412a86b900ea0aac111824700e621dc0b886390fb21c6a3a2c49703aa077419c81cf03b220a401e887504f2172408b87f3009e0bb4429878f139625ec43342ed8652271a0a4c3c3182d045e05a833905e6125c0ec8829007a21d419c818906e20dd414e8347016a09e42e481cf05a60b5442982250d820c7412a80e70062045a01ec49703b220a40ee81d5039e09e41e5803906721a9c2cd874510e20c6c4e587f3016a0624179837505b21f9c17680a90ede1d440a4803d196e059408b431b86720c6c1b749cb809e30644298329187e09441588ab51266272a61fc329044208744998c4b025d3066027833905aa0d2c1a6834905e621ec05680b10e861d240c58375053a0aac43b84250ba21c8c12a8a131266091a3a2c6a7092e076441481dd03aa073c13c8339031a0dc41ba834704fa0a7424687f3009e11f443789ab10a60b5461c82f301621d0c3a287490ed60aac07a88770616174410382549357013c19480ff025626244d58a0381ae002a4e5c32901f604b23c7c6a90d5621bc66e88528c1f04bc0b6812a8ab30b542ac88530652089412c828d025d125e13c83cb00720ce417882f705a60b5416b82d9016a02ec4298ad30fe61e8424b85970b66166c2d5882910ea21dc1948225009e1b0418c825901f60b3224bc4490ad2159c1fc839e84f300e419c886b0b6209e4243848b10da0f0643882f105ee02b42b48393078111a6652845c8783118c25784d9141a21e213cc86b0b6200e40ec81d503ba09e42bd83c7090e21b41e083390d4e0dd41b781830312062c3f9846910a6308443783bd0afe160c14382150f0a1d22234c33905aa11a417980b10e8511a61ba836f0306062c1a487488783121c43681dd03aa16c401c847f0916123c43788710fe6308460c885310f60d3418d414980ca062c03b8149029e125c098431b8d4e0ce41b8818303160bb43a487430fce33fa176c27f04f6160213cc1d9105207740ea81cf10d60ce443a8469053a09e405880b505da000c3a280a90fe61e1c3b5831b06e2060c0c6818b10e22a641e082a304f621dc56885c710a608941948252863721d4414827d042e0c6c35c86c119d221ea18dc3470fe621ac14e81cf0636214c355834b061611fc07a431b844a0ca418d831504a203dc172855f8086002a13cc33905e61f9c13c8479891e1fca13cc2d510a61b0411282d3067215641948347063209441b880fb0092060c0c5807304f21d22234c1d9105211a443c847906720dbc1ba82f3068e06242ac87f288f307640ee81d5067202c43a183750fbe050c2f88cc503c111a619c85b1151221c40ec882903ba075401c83750312062c3f9836f068e11a4437847910da13642ac82f3015a02c459284630e860e4c5c2856510f617ac38f86f08ab30b4c16a8853044a1b04194831488d30d1c19c8469090e21b426c845d015a280c64782f288d310f41e9c48710d90f0635186a90d561a94437885310f6089419480ff0a220c6434f899280730ce4343853f0a861e3c234886b0b6223c417982f1016202d405d855f01521e9c3a883c10072062c4e543c187a611fc1e044698a7e21d419c84690b9223c441444698ab221e429f88750d0e0ce4307887708d221c40c688f110520ce41b8837505e60bc41a3829d016a073c3f9804f04b60ca4429834d10f6270e38e86b9138523c6343891888d3183c43b842508d1183e3c7853f10ea1504343853d067216ac67e82f305e21f7405a81cf03b215743f988290ca61964027861f04fe0a7415587410e9218cc12a886f0a0a31b2234c55910f214fc43a872911e2183c23483f28c1f156443c87290c1e30fa478c55910f21ca436b84cd0c221bc23c7c4110ab221e429f88750d0e14f419c82f305e202b405e80b5039e076443687f310521e3c43585c9009e0fa41f383a107520f0c43788f108ba136423e887091e31a7c220843f00160fcc10f8b4c8f1f156443c83390d0e0bcc05e886d0f1e02b420a887109b2117421e855b88fe21ba2acc68106721b9c2ac855b1a011e3e2a18687067223c44368d03031a0bcc1ba80b10176020c3a1837105e21e3c13e8cf291e31a1c19c88f09a0721dc43887291331340634382f10aba33024e8c72913a133de0ea81dd0fce33da67fc0b105e533f6343854305e602c405d874299f70bc4343856899f307543a14cf785e602c40544cf58da61c7437a4cf383b2)) (q (ReplayFast.packedGroup 6 0x7bc1018c9a9b1703541804d89838e08b26c3c2df06460bf26b9c2df1ae5361634085809b07083c11e4a6f8d8629ba6c0c4e10df135fe1a6890d867224326bec03b1af71d4c3a44d798fce0bc26bbcb630b2935d606c8d7386460bea6b8c1910ec135be1088304999f1aec6674d6d83b208ea6b5c6c3127935a604b830a9acf0b74074830a9acb138437a430d81a20c02182c30d0cfe0c12168c26d039a0a2c1684d6380b621fa08dc6c1045231fc08d8314811302240284d618d0e19f41834d5f851e191a6aec0a90f76106a6adc33b10a92a3641c8a8d1099356619d8a18906f213415388248f8b07b430c87c48b33166441b88bf0b46230241bc59f0b5e231a2ccc8351072166441b4d578be615aa4c3c98705fd355633d86e692db0fbc4b64d5381761f9a61fc6170dae1bda5b8c79906810e662dc803716e208ec61f856b17720a841cc80a91aa31e0c10c4bbd89c22ef26a7c3b30f9d35360f782fe958b07c45624d4b8e060a1c37f4d4980d61f822fec5fd0ae5351e0f5800a9a8b12bc593417582ea04ea6a1c5ff0de52c0e2228b0283c307640f04cb9867632e26a0c68305e134fe2fc8d3d897a1baa69dc6c90d0a286437485f9096225c269cc1d703a21d0a69bc327062d14be29781929a6b18642bb4d3383d63212698ca15123d34be16a86b504220c2a696c6130f8534ae34d8570994330542b84c8d89a21bc24afc43d12bd30261558ca08f1b0db43c6494b8d7e252a578c72315e12c5e19c8a88808f07ec0234a518b462c5a517c5bf145d199e335866692d700244b54a3b94762942566c2a11919296e3098a5a95431ae456642bf8d9a30220a5c33d029509ae302826a807f0afc01f459d8b3a2a8265bc5cf196d340635e8d0099b71aec66d4a758d8629d2540c54b150130161718c04971f152c5c744f58c1613d2538c6c314e133b62e28cec99e318246784d298e5627ba599c551166509ae0f6826a97430cec5d088d096f714fc2ce8b7a9a4f1a3c49a4d2581aa348e0fb82fc9a43183c0864d1f810e015268ec3a708bd346e30386f29a3317ac3754d1780da0124086812c9a2b0e640ee85689a270ff421844018d1e15ca023c5cf0756011c20085789a2308943608c3c807f07cc01f4c2d89fa13ec6164a3b8b9e28ea514c3a70b9e28a2687c0cb001530f62e18c3c96872bdc5a18072958f2b1c02982569a1b154c10f858c9a171a144744395872a0e6447d4d0980420942683c2e70211341622088e30d3e0bf2640cc8108bd340e22f845d08060eda680c22106c60c5267ec253003e0962385c1f304b50f8e220809f08c1011e02383ab07c505e6112858d062a0c640bc870a99e718942f985990ca9252e1e18741129611ba671c625181d3316356834f0c5a1c0265bc047086707ec12d4401880210ca658c6c9052532b6005899f85c2267a647c5f3143131de22e8c6d819a002a61fc53f0b32159a611c6ad0fa9307e1738af700e6040418b4c19809e096a520c60914821bcc34a8576982f143436d8714967f1b242608b3e97ef0b94114831896a701540964b3d825200740964ae785ca002a2dac5b519592b4e002800904092b1e129808904ad2a1619f8339111129fe3648ac694e30b9c53f49a183f62682534c33b135b0a9c1b74313935a0c4a2c9c6bf0b920f0c2c949cb8db61aec5e9440d881a2a124cec1ef1339271e171832d131925f622380a109591d6e1d48ab28d0b1b2c2f886e6807b1a142b24013807a21c400987d88073089443a4013807221a4009803d10e20cc43ad803d10e21e3c01e89c710da00e443484bb10f2258c4be86ef00260cc415e8871009e272c0f981e50016262407c813e939709bc128825b0b92236a4e3c03d165125f625d8879138e25f422d49c78d2e10fc4dccb6f0ded25f61c984bb10f200e443489630e5621dc2d5801306620af42ab843508ba073c06b80c712fa002c37b85eb0c3615941db804f0a7e09444d5c21f10e925f634b86d70daa1bb41f98277080e116a47cc54117ed219e2b480ad0726118a3ecc48d0fe51e8607b89888f1f122c435475b8916120c23e886b10da21bc02780ff0eb51dbe2f986ea8eb726ac0968745835a2bda38dccd710a515664ff800a807b00f443c84bb867e0f0624d81d503ba0f0417980b10e861f7c2fc85f114f212de25b8cc487830cfc3418a0d0fce0f0224dc33f05ee0bc405880bb0d060b5c506874307831b9c25b84c7196100f601c88690e5a0f043f9848900790f0601c886900260cc415e89b88027004c3f98cdf00261fcc05a882903b200e443482f7067e21e43968ce2802720a40ec85b3002621ac243886d093621e419f831b11e20f0224dc01310d6121c436803910d2258c396848b10e1051e59e88f8822f1b046114013822e21c40ec85b3063621e400984af097621b421a8697028e2af42b3414783b21a1c478814705e910d622d845d072602b45a985688027076408b8871063621e4241886d0026258a175c3f9092d004e2d981d9022e21c4241886d0026159c2b5868707260bd4056845f087a04fe23e886e802716cc0ec811710e20c6c43c803910d21cac43b85f5079615642f6872110f61a94436813f05ea1a0c34382d705b215a424b8013047e0aa4150864f18ed04fe05680b1027e02ec17584350d021a142a1875b0e86126c53c44358ad2) (ReplayFast.packedGroup 6 0x224a083c9270ae9007e414801f06d61a8c66f8147020e208c39385b50d4e1aac02d839906ba2c3443088590a22132c48886d90c7e1c421ccc36b00b61c9c3518c170732280436c89ca87331aa41cc889c8b6b007c66f88230e4e16d41ae835f161a144449085348b6b043c00f8cdf028e041c4118bc50e4e1a8c60b83990a22280438b86d90f660fca1ccc6ab0d521a9c39386a3182e2c3445788ad10ce07641f98b07015a02d40578817035616d41e2888f0732271445886970c722a8451187e50cce08ac57847b38d2e144439389e30f66190c49048678db2239a411c10719be1a9433f88c503b2270c43384db1522208a4e1c6a5020e23146db88a8873317cc1cc48678b66076433f82f50cfa219a083c549020e1b6c36c814719be007c1b589c300b6272e488886c938715245e981070db61b640878bc5124e319a083c01f19be152408389b388922fc2083c6ab021e1a8c4d9835d161a216421e810693671c9c5008bd28f6711bc298841d078d041e28889930e4e28041ae836106be041c49080a50f66309c4ec89108b6b135c4f9414799be007c35189b313861c9c35386a90d56051c43288c911660d742888a01182e1c5c34b86d90c860fcc49089e31612376a0a3c6ab0e4e1b4c0a38511137628041ae836106be217c42c85b5124201cc42b84270a71051e354867f115a07642d9814714ca22720a3c6d30e4e19f40a349c3803e337c4d986a50cfe234446286a903b222d44e18a651151270e26c843d1b7526ce66d8c890e4e1aac3548bd70e4e1aac35386a31aca270c4d9851114021c441ae836110c2152c31f83f3099a110c4e584ad014e04e24d9c7270d521a9c3518b0d115e0d744d98c17148d270e26e89c297af21945eb88b299b71a94468872d14d6262a644c6d310f12f4e354886e948f18fc1f949c58d522c3445887250c7226ca4e1c6151389239e31f89b2910f0e9c2a585c119e228244588b81087a134446b481d89ce2e7a0a4cdbd001502e62a786a081130eb430c8578808318e466d401f90521aa43538cdf01721a8c244848f003e221c440887f029221f200fc48f09121aa466f80b9103a0cec00f888d199e223a00fc0b919be207419d84890d561aa4353810f0cf61a8c00f85110082270c3918425191101063518db11b6601044518089117d010628883c3166a24f423786c510b2228422281050b82291c599822b04520fcc03980410015007e19d86a90d4e2274457801f117a36c4456481d891e122440e888d1376226240ec4890d521a9c08786a311ce36cc5e9871f1b9220744dd88a29b9322746e488169b8318243794db9923222826dacb2107e5333e21e8dca99133224298401f8d461a9c35489c30e460ba433f801f1883246445649c3916222940a488c691cf239c35486a70d46270c5e9c8a71192052445949c38d4e1a8c36989c30a222f4a4e1c6a90d4e227458688af116213644e18425130a0d8c58c8a390a612f4e3888bd3114618e44524bd38da6136437a4adf878a22bc56f88b0803f227400f88b091cf1c7c39188cc903b1c7c3698a010a22147c1e1893d199e0d8c40a8dd711cd02266df881c803f0e9c21285cb07d20f7c00f83c9087a14446df845f1326007404f80e2803f244c58c801f01112e8619d82f295872cdc4364a9d8752118a50fc461124f0eb41f948cf867621e245ec67b0b82152c49d8a0891730754485483d8b7a16e444b40b98d4a19fc445883d143e147c5d08a9d1152249c05c8bd30d4a232c45e88b9119e16fc6204a9d8d4a287c35488b5087a2a744688ac31b952a7635286a9116a10f44658a7b0d4613644af8dbd015a29ac4a486a11b72152c54e4ba18d4a222c33f8dc1115202e45d08bd395860bca5d0c6a50d5222d446583c30a3e29ec3518a6b117a233c6da8bd3072623142d98c2a917b1a9453580b90cfe36cc58382f3117a2e826e0c6a30d4a1aa445a88cb07861b1433d8ddd11a22b0c6f088cf1b8228f44118dbf118937861e18ced1b6a377e1d083f29bbb1aa445a843d09b2377250fc6a5143d2f4e6768cf10a9613d41d583f312922f4a6eec8d7118a07646dd4ddb9076377444c49279bb6226a473c8e7124d377646185b5114d376e41e88c50b6a22a26ecca6b12c1375e44f84e1102922f645e84e11045375648488989b9b02b41c98dcc9ba7152c0fa8574845b07041164dd18cf628f26e7c6d31315373625784629b9719ec33f8cbc9b931b4c4b044538d36114c2bb4dc78bd615ca6e2c2a706e935562f58d549b87139c37b8dbd08b6186c1db4dc18d4a222c6d988ce9b7f136c6adc43d11ad25664a4895896db152c3068a08883f356c43243a589aa2db2020c041074a107c1f44a85950a208419d881095872b0c4684ac78b862b1a6dec45b00561172563c54b134228ec56344a5894a1a826ddc67f08ba0e0e05682f486ff0e0c1bf8316960f19fc5834db98cfe0bd26dbc1d90cfe29922d7c5af0acd36d62e2842507bd36ce19c894c9b6319ec19d8a3c9b5f0e9c2314dad8c2e22b20c7c2ab031d36ae03e86569b5306446d3c2ab06e9369615e801a9b4706ec4854d3d8bee34f26d0c5f70dd5367e2fb84c70dd532fe19f8cbe9b3b0cf44a64d9b865a2a526ccc0d91ae5354e6a982f69b2f03446b94d9581660bca6c9c05f019e056a6c8cbb90431363e69c8a789b1b)))) (q (q (ReplayFast.packedGroup 6 0x287439c800b03e6033c021828d04a122ae44f837506e20a945c2489f8306062c3a448879a721ec2441c2d919fd1eae3d5878690bb0d4461b4833909e202c40ec4c10faf0cf457147b19aa60bc2351c4030d451e7637a86f70c221cda39cc6c117ed1c8e412833b10751c366198867109d1aa65f988788d4733c430483b5005a2a0233fcd4b16921bfa33ec0cf0015152617e81f71a050e6636a8c6086cb154c45a4319931204ac06b894913ce002a00fc6a710ea1aac00f88528083024442f401f803e15243518bd301fe0e640208329044a29c418c82e5001600fc1b244a181fe317c00544698d3a08943918948808301044144399803e2f4c02080ff143a20a2048c54b0b862752020c79d003e1aa4020854906ba0c9c43786a301fe34dc4d380ff149500ae0158574808321a4048801f0d5619fc23488670e1a19f42a483990a2208cc17480ff13261a5c21e8041117e076454684a111411c3635186ab0a92007c23480910732219c38688650e72215c667848710b11ce61e187390d8a2d2a39cc51107861704362846f16662eec695470d8d4615241cc851101fe264c238869f0d2e01044de8347135a21da1ccc6a90cfe22cc19d8c410d5219ec33f8399113a0cec2a486a71196073c0eb81d10e1a2b7c17980b30e86245a386cd5517b10e6619d86a90cfe310419d8b0d0a921a8c2a588bd078a232c0e783990db21b6c39c43998a961c3439c843f14260e6239cc9271a6a0fca386c54b1396181411485770766256400544698122007c2a486a30da61c7c23485110e2218fc321893312021ec2234c09108d21aa4386873911591c362a4871f1b9d11a62a4871f0da61a8c5e985110e2218fc38f833916362d7a048c67f012211a444281d90e1a219c178470d812211a444281d90cfe0bc4234801f0fae21fc234870c8faf1aa444089fd122111a659484688e73076445f4469812211a4433867f18de0bc2234cbd30122007c355867f0e7211a433ec91910bd11a62a486d304661a8c07f87d7106622dc44f81d9087a19f423984690726145c271845f07e6035c2a883988faf1f5c245867f1232224a3ebc67f078630846dc473997a6007c47389fd10d91c36241888289431aac353867f054e16e46e282f3030202b40938031135a1f5c5e6823d05063542048cb29003e152435586a90d4602444408855094221fa048c73910da007c40e86ab0d461524250843d0122372c43240918d561a8c2a484a110ba1b4c4fe880d0e12218c31c871d0c120242384c2a7162d128621e8a130a9603fc23989490d421b64384870d094231fc4c1481d919e27f447347398a921aa4353889d115e1ce456f8887117a22ca39cc6a30d52152445788ab0c9a0a9c40e88b30e7222f44478dcb14d21a5c5c485ba903b0a9c35488ab0a921b4c544881c915f22bc19d83391166207640e8816944718142bb401f803e1fca4d3c327125208ac4d346678652089433389490631287619482250625284e1d98a268943117c22e84a1124d28061d989f3840215da4f1c0211a05277e2e38b1e8123152c2df8cf10e8219bc33889c9012210ba4eac1f513a9245e37484b3122d22e645c889293870d24151836e874b0e9440449bb8c8623d24b4c0910ce1248630b8576922f19ec64f8bdd14f1232e19d88bf8cfe0bc23bdc77b032522d6114859080b308744ef402f83f6016401741b780de06da3ebc67f05e60bc400a80b30fad19f633e85688f67012c0394727854e16ea333c0430652089418983190cce3254146c28d02491c8e2e18a3a8c83010c59e812b051a00a412845b58bae2fea00fc6a3003e337c2da86a70d56152439386410f662184288835d064a1c5438b86990db222d2320c6ab0d46007c2da854919be043c39187270a22190442947238e4e1a8c3918b0c916b34045a1864512420b2448b4723844a0d74192864106260c5428a8d068c8308941ae83250c821c522dac67f138616d435389690b6a1a9c355886119be232c3d98511003e1a8c21e893d08e60f1c08288b50e46174421282cd0a62132c57f48b58b6a337c46586a71376232445a88bf1386374446348b58b6a1a9c355886119be232c3d985111386007c08782e90cfe1a8c45a8969966e228a45ac43d127a11cc1e38103074e36fc2e788d708be135c26580e307e6153440c45b5938619fc2da88b50d562cdc42c48b58b6a29ec4e18cdf0d5626ec4328ccf161916d64e188b50b6a007c1128cdf0d4625a42888a01138b12245ef49698d52278a4afca3d116123d62ca8a1d0b1916d645a895f1386007c1128cdf0b6a10f46e58cdf0cfe0bcc21e80ad016a25a441045b58d5219ec45985b5115a23d41e28a3d1162171c31c858e91eb1aa42da88ad11ea18e46e888b091eb172435485b5115a1a8c2c686951ba222c4391842519b223d45098072916b257c4e186a50cfe23444e286a50d52333c45a495f938619fc4af89f3158528062e483c316c616424f1c67f13c527ce4dd8cde93c72cdc44e49cb8c7e15442ca495f8d4a270c33f89c50d4a1aa445a8cdf12be02b457249c5966e22a24e1c86719be1a9443d871f177a244643488e78672203a457c6d310cf233c434482381ce2d92301c6030aed1ece35386a9115d199e1128cfd129116d635188bd078a30f21ccc9490d41051e0a388c10b62225a0a3c5b70b56) (q (ReplayFast.packedGroup 6 0x36421e810f0a020d3443a83051a06036421e845d09a607f402f892f0d261c1c4c9851a860b27041e183049307036421e8a1303fe2a1c6028952922f213c61988d291ab20a40178933021e214c1a6850111aa260c0c689fd087a0dcc14e82a7122e036422e845f09a2138c43a8b6f10ee2414676864111be09da4c1c853069a10f450989fd122e03644aa8a8692bf134449348d593fa203a11ac02f046a260c4af88d5162e11f44594983805e24cc4c18827069a1aa44868808930724cc4c1834d1396243440749cb8d5224ca4c1c02f11561aa440648e589ce2392280c34d0ece140211ac02f05d224cc4c18235104e1c8c41d88d38d920d345718a4b17d908d621e89cb046a2c5c17488c303b21c3466b4235869a234c0698a850469234e1a6845f074e234c599c48b1131272e20f8865139620340698a4d08b9260e499802f13fa260c4138d7f1011260e499802f13fa2ccc1748982966722ac40640478c4a011a596cc9918ca1c02594c7050e061b4464c4b1f81aa2e5a58dc0fd08e12c5e1a688d2916b082c45a4b098bfe2d6a570c2110b4e16144968adf8776318a3e9c2110fa52b2613d827f1553309418346938d262aa23aec1db0eb92aa6169869f15c20c22536c0110075289e1e18b35060b039c1824a1f83020a941b94a15850a0c1a182c6bf060a0c241038683142a1c0427b861f1aed275e017885293430a940c58372931b17042a589d69313061c6b84983869a245a4afc827106220ec27e8c1091cb260c5c586970dae287a46fc027076d234e19d823490670d341838c7d1065221e1fd856a90670d341838a15069a0c1c6b082390d062d5c2b482a5053e1c042eb839b11c9205e2c8858b0382302a40ac0810a5d1d9e10885a71a6235bc6b08b2c8cfb0d34108891f1a6235bc48d82db05ba059c31680f50ece1dac33e80a88f3b0c1c18480f119a11d761ce85688ea30e7401d45018b4e0d34108891f1ade246c16e8a150c5a140407a87670ed6307433ec669054a0042320cd03005a117a166c01503761d8a08dc2d705b21d8a022c751007500be43d811b008a00bc16f8329131a010c1948cac82df036417e8d2511a5011e2c086811725011608d8329005e011416f8046808b031407b812a805f21c4434811b0c8200bc022816f08fa29b440b416f805e01141e4811b065211f43ae88df11662124069804f144e1b2419d8ac90c1e22b40b7895e808b046c19486c301fe01143ce82cd136a0f1c027867d1066120c40a467d9312280a017c67d005d0bb62e189a105d919f608d8641827e0894360832901fe29c450e89b50c82002a166c329008a030c33e416f809e05ba017c47d005d05be2e882cd144a05ba017c887005d296e0278a27874e173c1f248878d8621ba017c02f027d05be4f4800a805f046c1948a5b01fe289c027812d02de081c01789b515521e741dd8adf110d05be0b7831294b7046c513804f06522b2433e86a9147321bc4d4c47b10d90166009880e805f046c0178a2714720f2452d804f0652173c02c83e707ca0eac005894901ee04b404789a89473013c19480ff136a28e45548aff89062282554c0ff087a26242504a398652013c07f812d02de0ca402780ff025a0c5c189869f129208842398a39196d289e08d8329078e1e7446f402f8236289c01788728cfb0ca407f8045136a19f2017c329009e2b242e7805900162aa406783c90c1e00ba564c0f7018604aa554caa90089289e08d8329078e1e745138a5b88fa22b2513c11b06521aa430b8a5b0e6e289a52dc1f50b9a25bc52d81cb00860ed2513c98b189a1be2451ca9f02591e7607f8ac88237046c43846a981a61e7208dc8690d52046c06280d50646289a443c4831145046e35488871266034c06b80c71292002c08d8917922e203a08dc347023621d2354c8291ae61aa409e818d12020dd442e8bef054a210444187488d53203c09f8aff0e1a1aa4436843d19762b8c43c4aff93fa24ca544c8f10ad1221e54488709107220c4434a89951221a2022c6c301fe2b24584812b008a0f1a544c93315fe02b406c80d3101e24044148a8910812c361d385cb07bd205e4598a7f102d0116022894896131b0c07f8087825604a404389a8960f139c59286f695ff2bfc07f813e95ff120c2bd886d027e1b0c4ae843d078e11cc22e845f093a0f5428d8171024d1e762738b250f392a260c6837105ee0bcc16c8a89054a34e45c24af1973e21ca572c2a50e912b7e29f859b0b052b0e414859f10e52a865a5857286cf2d2c2bb41b78fb618c20b7c16f036e0d9a536c8490672205a158c00b008629b415881f304420942023c8e305f100be1d5802f008e0b3465b4a9181521e0c10a4a8d865222f253dc3291ae6267c45f4a6d8086033c5348125032a01ca534c049034204924f2c9e506251bf634086fd0b01292e2918370948f0c8c16f8a3b85f6031406a8a27924a002a4f3c60d169e09da4e5c33b14fd26f61b78371054a14ba40ac815167e229a4c9c19502a9260e37b86f50c121cda455c3391106221c5f788aa80f301e429749598c2e2242499c48310d9245e0c683711203244442048cb83de080c0054759867a1d6245fc0c518e522f616f890e916f004c43948b5812e1d8a457c329044a1b0402785c905da09640e7829d05e20dbc1698a6c851b0ca411280ff14e2) (ReplayFast.packedGroup 6 0xd34242851f170a12d42d085ab0eed12d633487cd0f0a1fb405e82f30f62260c34482d708f6114410a84b50eee141c0234a8d8caa195c1fa841a95071fcc523884094630aac4a7c18b06e91ec63d88b8905e51ffe5188371120e2d9466b41f7890a147c31287010e0a0dbc1b8868302c20aac15181f705e5086610c88788fab0a4c382821f0d061b44184846d0a0d16b62d08625086e0d441a784850a3e1bfc4a780bf016602f42d682ab170a1f9c3a185470d1516b62d683748e9b1b2438084850a3e1d341b7827f16391d363648ad70e020dbc1b885051681086643b87d506761ffc244834d0faa08644298351069e0d1c19d8d590be61d343f9887510e60ca42348a8a8e9b2b8c25986c917ba30243a6494f85e61a1c233857e8fab122410c87d50eb21fcc41c87ff8d921ffc380483986d61c34400c8d5101d1ffe5d686e68fab08641a687590faa1ffc1b5870d0fe62a3440747ff8d9228f4420880f10e60c840fc8be48fab1fc4186c83f065e0c323bbc48710022d1455287f68433086443c420980f2064c10487430eed0db628f813284330db443b821906761b245718bdd09660dbc1b88b9b1811086610c88288e9b1b24242851f0c4a16841ba8b430b5b205432b421986a20d3c19d8219143217bc2fb8ab117c2333210cc2a706a20d3c1a6833b0d92121428f85b9143217bc2fb837516862b8c03c84b3102a195c312821886db21e41b68876826704cc381436d891220a4364836d0df60dac39984850a3e0a9c2d685b916861d34380870306e618a427b8181173601e43ff823f039e17ac43a878997b223da3a6c51f069a1d3442087d510a51d361a8834f069a1b245ee8b43054e0dd45718c9f096601e410cc23d179a1d3410c45ad86da1b245ee82a70b5a1bec1b58733090a1e24381837309ee060464587ff964e19642578b768f130a9c4398b91069e0d3415385f3164e2ee432c84b30f721e2410c823d00fa2e5a1b6c48906da1ffc41d88cd100a213c470894f10c91ffe1b686c90ffe20e442688030cfa218c5a18bba8fff1b243ff8a831886209a541c8e110a51ffe3ff88250fda253e16f832315051ffe31286c9090a147c2d182a7052633145a1865706a220541ba88410fab2ec419187f286db12241b6459989862b921b6c7d506da20ec5b488cc86db15ec2cc87ff06da20e433e886286db1b243128c8f129e0db4380494f8be6253a3ffc8350cfa217a3eac7ff11862334402884f05be0c8c3ea820708f622cc524c6c314911ffe3ff88770d922d84679887296c30db414947ff8d922ef45b087ff0dce1d642f98d9710351ffe51e87fe977b213440187591777365c40f4b61947a212a52ac61714aa275256fc21f15be0c2252fc56517f2150c5b08d608a930dbc1b882ab05461522507c6dd1baa27c426e8a5e91ff184447f8a0e8a5f05842974185830a2f3a5d7cbcd17912cd641080c916692eb6327836e972f0a9c5c88ca2806f00dc11e4b8980321f9a5b4c8e110c92d960ae83b682672fbc1b881611379040622782f68157040409980aa807b00f4228430d8d9207c41868b4310192d8e033819296af1b243804b43867a24da545c6c115152d0603f827f11dd281e0f78a06890b12144384b35975e20821dac0270769121637d836b09092cce17c82fb16d200a46a34b178c1a19e2081c445020611ca579c5f10dc92b962fc86e488172d042058af3052a2452559c2df06420bea54bc2df064223aa542c6d516b5292e0f882fe890b12144864a3b975a23ba509c2830b0105e62a5846902f1275e3aa87be86871e5c1a149cb8f460e7a351cbc30d4633c24c9c54d0ae525ee27489618c361bda487c2d91b29243601787f289f71b4427d8702910f0fdc44347fd891a1ff43fc43b7802a1f1c04b83b692170a7c4b848e581aa080c18048d39b16002a354c3a70d52244a3f2c3a715661aa66c6845e8c07035c4cb402f805e21ea1dbc36f06e20edc568457d86ea220c572446b8d920d342be87c708d62b5a2bec2d5069a1a2c664857d0e0115260c18982843f189463a41e583ca087c12a43b784f601fc6d1402f805e21c2062c2e3018a0bf211ac54d0c0507de05e852e827f10fc62e402f90d224cc11a82cd005e04fc0fb884f107e234c619884e83ef00bc09f885310ce242a0b7c0d902de11042a4413f827e24cc06c8235065e00bc3548853069a07dc027897b025d07de09f8933046a00bc354885303ee0edc407454985fa07e42a446a9859a1aa448043b7831a0d341b842cd81b20cbc4878a3a83ef139c069832f11ca0b3418082fb03ee1cda09fc13f10810b3627380d312c21be434b86d70daa1f941f941f783ee1a643e78cef076d04fe09f89d71266112408782cc92170b541a682f3199228c442e837106de335c04b819104f606ec00a890a827f24cc48889fd027d0b361a682d505e63324518890d19ae025c166498395321d2467b87b092db166c54b4917817e30ba46ac0d1065e2354487c30103ee255246ac32f121d23260f2800a8ecf07d42004707865e23ac0f88d8b12a919f61a685a70ece19f211ac23510e11a4e05680d3150a241a11ac23510d114060c68305867a0dc211ac13f105223544998235005e10f408788530a020c1409e881d109e232406c86bf08ba117c4b6840307e6127423783c316650c1648b880f1306))) (q (q (ReplayFast.packedGroup 6 0x121428f808102020abc43c413384fe14ba080c10110f10206242851f0102213c3868132855f1a9401e86c9067601fe380836f06e209fc03f8b9b055e1e440c941018b660cec0808ae292b31fcc4ac875911852566009895901030c8c04049598eb2213a430c33b02671b24352803d02661d32112c86d19d200f41128347090a2184439887710821ca40098179101d23d639489ec915f076447888bd0ace0e5c2f58d811025218623d8860844b0894242c6a50df60dac01784850ff1089643988af0e1a22bc47a87f310da33a4352821910f221044ac85970b3616cc43a8829044a0ca41608ace92b3004c4078ae3020211ec414886f06522782080c1d9020222f249ac04f139923d647b886c91c31f045ce867e917b076454448af99d221b43f980f3864603ca430c7f310de0b7c1918a6e902b175c2fd47d583e20cda3e8c4c30bf51efe0c483048f57241437a479d8d36154c2c94789911a00f444b45b594322b8c1fd84930b691dee30585708eeb175c3b5c5450afd1d461038c2289ab135422e46298882340a301c6130cf117f64ad8d328beb0a4423145939b7a31da26acdbd1a1d12d62fc8ca288cf0a8c0c244518ba2274221cc54d0bf90fd61d385cf136e180c60d436581ae2a72146c3b305190b46152894e851b035c231423f8a9616fc540857106ca07de016800a82f318446c04175887e249c23180d700161f141f94161809e010c68140f381e621e20a2c0d504060bf2079c75905be2ccc40740818fe601e445e880e80f301e4364887880f32d0c43c403d891200f2034c02b126901163528218807b1a94326821902ea05e4326821905a2121428f803d101e05d404084e1047e07dc5cf804500ce01a41518c6b0c52064c43987010caa1dd45c88144808b121432682d10102086428f803d008a08fc16a87c7051a203c0ba84e103ee2e7c664820710ea21cc03c82ab02c2059c07987030e0a21bc340861f0c9e164c657856480f3121432682d10102086428f803d047e05d40fb880f09c20dcc55e8078851b189410f870508da13dc3ce886e83ef332410387c701ce1b1c14987030e0213dc30f81f710e908fe01e880f0fe605d446a884083ef1a5434b868d08e623d20bac0451051058603587610cd21e1c3e8876b02c2085c000847b01e905163688bc680f3050440a8658808b00f4242851f0c9a0b4410c8449054e020447085b902ea0dcc0a0881500f2196411f85eb039e2f140a28841008a21d43c48872838f24444054145901e13840688986828305745cd8683061101060a088fe807b00f40a08041108105063f98707105100f6040864d0432121428f82d1054e23840ba836f13420dcc47f8141028a060c44f88750ea61e1401e8873131a23da040c08110a505d6314820d1551010619c80bd010219341688219038e241c41388610a92010201ec7610f7e1f4454c85b908f600f40ba8b29007a141c21c86d1090e114420d839d0cb2307458241758b7200f46328b2d052610e42438baf0ea2114201ec39b0bea00f20b0c6250fa902063f9817504660c0c3268219090a0b441b5816103ee2444270817901020aac151828d0526119c3638af082f3165c2d085ab10ea12d443940818c9a0b441b9816103ee12141b589110fe605d40bc851f01020a3643a828d08ed07de0b087f302ea071c43a88af11ed058650781748103189414986570caa1c1436786d107ea02040b0877a838f193416881f682eb05e43f984850c9a0b4410c836b15061eac4888829034a13842dc804510e62e2c26a8b9f07e61a640e3806102b60564061817482f31fcc4ac864d05a20ca43268219120212141b58a0f017a0bcc3418013052621cc43a85c302f22952507ca971081256632687f312020b443d5c7ab06dd240652388fe8f570a9c414452f86e20dbc03f852e88cf189429f8293043e308c38286cf0da2119c177856716f617d45f544678d060bd40ea8467090e08543d583be876f0bbc1db45498672152235ac6b515c105e636081788ccf1b04333459f8d6a167a39fc5c90e7d23fe1b58900907307b44ac457d867215f23cec6ad15bd1ade35b879c8d631ac451341798b8605e23e9c33d10711bf63948a0e8d5f1ca447f40478d5a011a10fc6ad043d11ae357846a82df0cbc0b744a1887a1282333c5c30ccd19ee33d86fc8b3f167c3e943a588120e9250bc01f157502ae17380aa920304f448048df8b86374a3fec5bf16d9135626a8c3e8f8b153c3e247c7803e1f1a3d8c01f15a1040e36181028eef147c3fe470d86d61c321b2c6c106c90a4620388de84130a446c44045854e0dcc242851f03b232a45608a170eee0bd448b80b304122e6c34086d10ad22e641cb80448eef1a0c34382d917361d7410444b58a962752168c34d10a612d410c82d10fe6203c24281a509c21ddc194834714de11da168c4b5043212143f9880f09c20694168877785ca0b9c6c9800a85a3365c42088290b720a9c1a381c7173e21cc56082d100fa2e8a168cd9710820a9c654834f069a2e143c28abd0eed071e1b586950d1a1b5436b83f300c205640ad8a570186033c18e813b001601b40e081c705a11dde5c18d908b5b0b6417944b5869a214c1a38a83067202f425a88ab10520ca417982d30d062a2c53788750b5a21ba344c5b9047912d619c8a3111561fb419c8351069e) (ReplayFast.packedGroup 6 0x17ac593406986020be434e80689017311c1804809938e24943ffcd3311a51f361c8838b06b6268a22bc43f08ae1f323f1c18d1b891f5605a833f120d01e64d980788fa7286c230869713711f465a588908f9b1a6c1b3479b886e32e2233cb8506e2119c1b745ad815e16b20bcc90f02f11b1624a868a880f152c5334319809e0ca436180ff063100be00f844308de1b1428b802e82ef129c0bb43b9804e101c1dc4475888a03e423a4795967a2d4a3bccd0308be00143bc430786160c1c0b280f48f27270c6cf879306961d623c9cc9f096e367c4b88c09129d1e4608c809f18511e261d38ca70aed1dee313820f0b0916a6154823c806f16a401b4779804218c2327c6cb15e510a621486768b6b1b243528ad70e020dbc50c864f0b691dd635f843d0d420b842c9476b993a118a3afc6e70dd20fec3ba85fa8ebb1cac52046218c421daa3acc4b706de0dc40c18c088e9b16ac6ab46fd8be61ac2368c3a70d3610fc69584f518051ade5ae86f48d63350437346af8b9a2c5a33ec6d7027519a62fe8bb6896b1b2419e82d1096e12d437346319a4204aa315c2231375180e16f83211a45176646589128baf1104642459d936221ca0e2c1c1038a0c522c7c2df063e0c52297cd490c6104461b881110f8d141630586788a0710fc1f944df8c0a264a242c9270ef511460f48252889729e436688e8886f077467c41358a3204d2211ca9710510f76420885310de0c3454d43d789be21c21e1c3c310e90ed62f98b78872f321c2b3436d8d0216ba1a2c59d11310c3616a885285f711ec42442c7857e1a0429f85450dd21f4437342af939218544ee422585fe1f5417d42199042137c45d420b88460b1c3014179857e23ea0b3c61307e505061908300826717e437540f389863682077c2e1149502f619e80f280ff101c1da4079807a21dc001807900fe1212040cc590ae501e643c875900f203bc04086a504321fcc0018ae30966130c50c8c5119d217ac35286c9007a155c43785fb0bae1bfc27b810302a228d454083c680f301e44144081890a1a9410c8081017903be36486a506da121205ec6a515c612bc56b837109ee06045a340818fe6000c35282190b961b2401e855715c612cc2618a1908f633a443785fb01fe1b0c2f585d50bae1bfc27b847316ce0e8c695407990f202043648759046600f4242851f00f10206352821900061fcc1a3834d10a60ca4306896f0102010c4a44081865217340fa896f080201244f5407f8c121ca462740798d4a01fa020c32f0ba224d2001c86d10e600f4242807910ee1ca40bc880f044a02040018041017a08940408003007a03ba03cc0bd044a020400187f3090a01e409981411076208446a870c828304cc3e98828826704cc41d86a510421ffc46a884e8267147c36486a515ae1c04099836e81e70ce442740ef8d4a0dbc1b8818b03062b2447740bd844a020400187f3007a121443180bd101a03bc47a848710ad03be4328827007a1a941b5874d083e0c3205ec759086e2192001c6a5090a147c2d981410dba03bc28180bd00061c0438286830d021b3c3688309060e1d7410580f3068a07645518569016623f2079c1670f2e1e4c3a1875f01e2141a001c6a5090a00f42d9814101de147c28180f3017a1b7400186830d021b3c3688307041a2d24317839b0fb615a43ca81d90689000e35285b3090a0504077850301e600f415782d503b23324551891717fa082c059844b00061a2c3f085410c5d0abe35285b30e0613dc30f84850a3e03bc3f981410a0603cc36e803d072e0abc4638789109a114440f80d108ca069427085331066055c10380a313f20f5c1ee858e872f1a942d980bd0a5e03cc01e83970bb21412297c20d053e2ff41838011068a074c16e879a8a0b18bc5da87da8a0700f4431880d0e5205e2077c48502821a942d9851f134210dc07980ef0e021c1434186810da20c24183875d02ce083433487cd0d6e141a077c5030d4a16cc4d0803d0d061a043678309060e1d74106820b0c5e1f8c3f0876101de000a281c61f0d4a121c01e870309ee0abc23d8450855f1ca437e84250a7214c40c084cd06e60a741574451918e1e2435888b0886f00f4357886282831a9410c807910a621e435280f3090e21ac56b84f710ea1ac4437851f0d4a16cc079848710d62b5c27b86c90e02166421b8505028217c42a0862b0dca1d7434584af183a2d1c50f8a98828300f428185050e8e2fec5a4877916c60dca079c6a50cf902f63528bef06e205044de4081807a1214040845111821ca43c886a5090a02040798451007a08942978809109602f419c82f306de0dc4341818b030628ea404c485010203cc228852f14f620d2297c03d11821ca4297879182f2206a297c8ab148e212a228c0f30102089424281010f2222bc297848712b2109447a8451101114be35280bd0672202c179836f06e2243c24381dd0d06062c0c1852f0e0209fc45c48af86d607644058487115e256447a891092b31ca40bc8812915f16cc394852f115d202e05e89da8f231ca43c88a4702f2202a430c48710891e463c889010a5d1e4624386fc8a5f1094394836f06e20a740c089850a72133427b87050c3e0abe5848674820300f443b40f38102121401e86af1005020611284850a3e256404088c310c202043f980f3109502064ac87f3044a)) (q (ReplayFast.packedGroup 6 0x29ac53e869513e218542b9857708061be425583fd081a1b4c36388690d4a26cc3f98323024633a4381827709ee19ac39b8532895721b40f7c6d70daa1a5449381ef170215da0f7c9f109c61b5436b892716661a5c23081ef095628ea0f7c1ef18d928ee4f884e30daa1b5c493869708c202b40e7884105ee28ec4884b338dae1b5434b802907e6138c23040e3827a038a51dc0cb146912ae36a86d7124e28ec255848b0daa1b5c26c872d07e6185437c44ab90d612ac36a86d7178112ae2e085cb089212aa51dc6950c2e15c2255ca6b0dae1b543638a3b09560fca51dc6f90e5a21b46ad887719c621ba255c4e310d9066e0cd8a3a894b109c1f044a389461292254c4a909561a823e4c4ab0275188628487cb0f921ea43e083bf0c412cb621381b30a712ca60fc80c4963b144c03987b3084e0f9a1efc4250a160f0c4e08ddf07bd2c660d88128962f108426b8530941317042a58a0896170f0c237408f8a6a023c2984b098daa350a582c4dd0df11d16266852b0e8a1472579c4250cf12bc635286fe87cb0f9c1f283fd07e52bb626c86f495cb01cc15d863b0ced29860d8853a8eb30cf43ac47df8be61f7a486c36b17e921c61b58da4890b0fb4242477b866229820cdc327033519a62d1877a85930c7c33441ad835a0b223e6c3250f9913be2e684ee8e631cac486451f8a3e1cc239ac51f0e6913c628f84f089db147c27644eb8a3e13aa39bc51f0e6d10be28f842e885b147c216451b8a3e146a29cc53910e114ce29988708a6f14dc43845358a6a21c2298c53110e114ee29d8870835f06bc43841b3836621c20ccc19910e106760ce8870833f067c438450b8a1621c2267c4cf10e1133626688708997132c43841b1836221c2215c42b10e114b62968870884f109c4384425884a21c2295c52b10e1149e29388708a27144c43845158a2a21c2287c50f10e1143628688708a23144443845298a5221c2210c42110e1135e26b887089bb1374438441d883a21c226dc4db10e106960d28870835306a443844e189c221c2397c72f10e1136626c88708e531ca4438471f8e3e21c20d5c1ab10e11cb6396887095c321c426c87af0de9243638e872912192b7e30a899295a31afc1e185908cfb07d4203408d8cfa01cc0468158921b21c4246801f12192b3e2a6878888a311442fd4acb83b232fa1e6c3cd1361290e1d38996879b290c1e68b748937076424d436d8be60db43724ac98be607643584ac78676243c66b82bf01e6327c6c7444d889a34e405f8d7895830cb458f4a619252088453089ae957b17ac50c4abb8d7e0f0c63c415d85aa007c66b82f302ba0c22558c4c302f12aa62e88c1883c316ac2f989b306761bf437381dd03aa1a042b285ad03c20fdc24b49cb8b9626da3efc5ab0dce1a042b285670dd6367c3ef8019098a272a552c5cf14a52a7e145822c929717244a54a9d8d3234da52dc3a707ea296c0f481fb0792002c21e80c708bd2a2e2a7800a9513152c3504a83867e13143754a8181f61e5253dc5d9019a1aa23a2c17d0715066e3a2819b057520d60fe883494cf0f0c23a414586460b7c0a24a578c721c4252ac9290259292e3958aca948b154c36082e50d410c6618c83c718411d1651d8745071128ee1938b94946f039c3e3437d86620df44d183b781f60c4a0aec15d076d271e1c5828b02da28da03dc21105aa007c1858b2302ca29146b6827d00f635f238cc9c700150b261648718945f10f435f86a0944f130437548f5929203fc1938b3c90eb26ac66a41e18d0a16b450686e90dd60bc447a86cd03aa07822bdc57b16f918ae3158874880f101c43a47758eea21d22ecc5d910e9288e2bd8b7e855f0abc43a479d8f3a21d24d2c9a510e908fe11f8874943f343443a4a1d951621d24fccd1110e9024604888748d531aa443a41e583ca21d2351c6a310e90bb61768874902f205c43a49ed99ba21d239cc73910e90e661cc887492af255c43a446988d221d24efc9df10e9278650e8874934f269c43a48df91be21d239fc73f10e9199e33388748ffb1ff443a49dd958e21d24a5c94b10e9276e5e5887493a328bc43a47418e8221d24e4c9dd10e927066768874937b33ac43a49bb950221d24d0ccf110e9045e08b887493272e3c43a499197b221d24c6cbe710e922562bd8894930b2c6443a4913922621d24b7c9c110e908ae11588748447088c43a45898b1221d2114c22910e918ee31d88748b0f161c43a46438c8621d231fc63f10e918d631a88748aa7154c43a46b98d7221d235fc6bf10e9171e2e388748b87170c43a45c98b9221d2360c6c110e917062e088748b8b171443a48db8af6236a117c57b045d19162bd8644846315ec11845958b2a21d22c6c58d10e916462c888748b17162c43a46398c7221d2324c57b0c9115462a888748a97152c43a43c98af60f22325c57b0c950f1e2bd83c68b7f16fc43a45d38af6174a4acc2cb0b9a19e24a7c38d07160af419a4417882e195a0aec15d06e124d61968c0691fb07fc2a68a2291eb02dc61743dd87ba1fca46ac33f1615234e0508176918f0c9c1c3829d11da03ec0928a9f062523063618aec917704fc4dc48b9809e0cc412d4451886e29e2219c0430865087610e8450915f27c4379483581aa0bfa419c33d0f2520862e58a08903f0b8c4c8480d8d9a12c437242f9895e) (ReplayFast.packedGroup 6 0x25a4217412b8252347c095482385be1a6c348843d088210fc46585730aee249c1d383b300160f142e98229136a2d621ecc6970daa1b5c6ef846083d307a41ec470581be1f3c0f8892e852705dc0ac421f8b42189435582930d06087c18488230e090c4e3558312821b110421e810c94670ea4070845e942b1cb457046c58d9228642f885f905e22b8c40a855d0d8a29e24f2c5f30b5633024b9c5a112e527861a48a148d1329b434449838672152451889c30696260a4e3c9b3000509062708240936b179c2ca4125946e049224ac68b092a1ba24a8c95113ed26162b28bf90a7e18ca4adc731149d250e35d895c92231b2c3668a78801f003c00a823a91cf0b746b448c9853a08f2409c6ab0b4e250a3e6c5bd17551e0e0918a888e171cbc1c5870b07111dae4e383888e17067c15d42b180721724158468f85ca02e233dc33f1b3e0cfc25b8883193e29e2316cbe91309160e143827f06dd085629f859b091e120400f833b136207740ea85ad01521e9c3c183bf0afe160c142821485d70bc467d8cb505ae0b645b382ea8b4729ac576459389b21dac2c945538c5a083c1a78cc50cf61c12211c5c90aa50f662a7895a8633109453d83c916190c4e2d183d886231344519417382e612b2016c02d1a110ac6192835b15ee268c56d4245895212b20a8c5d102a1090638f86f483030b04554417d878a1652043c32305be021a0a8c04f165d02ae122815110de060412080ab17a90546122886f01fe0ca40968b3d009e01244a48a49044200e4039817d078e0542122c86f0d8603fc1948a6f0d3e09144a48473167a144c0d789e4848b21bc07f89e106520c4c1038a6f0d3e091429f86a70b36160c1dd8a74848b1e3c43780ff13c20c641948a6f0d3a25240fd8afe8483047443440ab86521b0c07f89b50482091408e884306521b0c07f89b5023a02ac48842458466108c19486c301fe26d442088e7015702ac1584241917e2aca055c2e70652292422282210155087619c833b10262264273873113dd010e021870a83e70ca4160821c823b09140f982490652090408e831083e7091434780f703e50ede1ad83b68d1f0ca4347477b8a3a14ca0f9c8c903e60912347c9af14a9090612283290482012457b831286fb21342e6884a80571a3c0154245848a1f345b6877a862301245ca424586fa08844948329062204b40248245172b2bdc1c3431186fa0884494832901f60c444d1838686fb0ca41be825100922bdc5ca402b8056349a501ca03114d2e563bd838691f3118c689806d011604bc093893913f60c9c08648e98dd216c425e86e70be223e440a88e89723173c60d44d5993613525c7c1af033a01ca1fac1f507e92e2e4d9844914d6048c0014b89835e109c29c45538aa626ac5684b85884a14ea5c1c4d912712dfe26c872d164a1bd25bec34d0b692dee212866e96f3048c5cf41a38346203a4ddc60d13752dde19687f296db0adc4944aa592ee1fd419587ec83f707ec5524b698c121bda5a3c72f03620e3a541c34d02b929a61528c12937b0c9416589bd0e5e0e224dec72f168d23e635885f105e233ec634844a85b718344ef40b783ae02dc48141bf8e8623e40e982db037d259e19f8cd68b5329ac4b34033806616a24dbc425034a14ea24bc7310e6d0e5619f86e70d061a0436586cd05e615943758a8301620fdc1ca84968b131624339495b8b9e26da471c32b1017256c4cf88e310150a2e145823087d31cbc60642b98ba210941f442578b8e00e44de41b78f8206da0a2c1f9065e001c0218433028a095c15c8230815703dc0618a69015601ca5b3c019002e0bda594c32f1651199e26c86f0830b10dc0c28da70e910bb633380f705d916962d28c54933b06a403948e5865a26744c788e500152d962b883fd0cdd2d8e286898696c3067c289853896bb14d41ff853896a713743784b4795ee06cc3e64b4583fe26421f6c3ed07e21872582cb050f7d03b610885a701da24b25a0c6a515ad2cce5a786749663067c0d98072949f048c5e14111869a04424a0c54b03f2170c4a08a4e965f10941f34b1d885614e2585c06f085d2bce2e88af2902b007c21b855d05b21a2c04d82f287f70fec40a4b05867a1a1425a4ae5899a2a0626e83f2845703fc59783c308e208ac58e4a7d80da2a024f1c0d9065a190409789e3155d29c639781b3033e2b92083c439020d296621f84cb11ad295e1d38d5b14560e8a1efc43d0d7e0f0c23785c507bd29060918dc0947706cc167838c930f1ae452b47e78d7e10f4585479d897a1dd6598839e8ebb03644ba44ab8f3a1dd21d1c4d703df132c1f94123874621a41d1812314d61b5436b83f303de12ac398886d00f224442748b5e8247048c42043a38c2e27c40f7886d09060e8a1a1c7e706851c0e210853a8c2b27e401c8a71078910362db882c88072bdc69b43a38e5a2c121c2c1b315ed048e0ff8122838f1cb437c4123824607bc36986d50d2a1d744f88615081a15dc2b983a308061be4346869504ee09d415e88ed05860e141c08d5f14b2174c5e28595078a03f43ca4123824621a2046c6d512221be413b82750e622e34144826700120232091c1ef024629ac36b86d50d2a12ac304857310da01e447f8a41038e19ac5d944ab820221b2091c12313e21a5430a85770806261a091c1ef14fa048c1968bc48247))))) (q (q (q (ReplayFast.packedGroup 6 0x1f92073c031000200cc08782110b4e1aac073858501ea195c1e7868913ae2a32073c59f001e00c400082a700fa011c44488850c2e048c559847b10fd011e01980010362003c2cf8031054e01f414e8051068e08442d3838d070e1cb43c5832d11a2213c1898d2f08da011a03ec8b3115a22046d681230e5a1bca01dc2110b4e1aac638400f806208442d386ab0b0a01f407383d100a208442d386ab125a059407a85850066043c000823905421d5c3a787610f5a08dc14e81b1068e00ec1df800f08da240c023838d070e1e2c1968850847303d432a86570bee0f3c20d89d70d1103d61548daa81cf21bc35585a7042200c42c2823d05420144496816505521d2414e823b039e01f440986810a7a0d1c2cf8001006631c4078846d1a721bfc23d82390152039c07a889a8473212c46280f5865a292a054c0a911ca211a054c3a714b20d9a03ec5a7042200cc087803100a21aac2c2892d02ca02a440985470d0200044408c7101e211b437f807d06aa08f203ec3550caa195c00885f700fa3572054c349054e195c11e807d079e35ec344403196ca21dc43780310d56169c10880f4806300c44378001063226a2018c84101520f2401888b1000200cc08782110d562c8c40983470a8e078c19d888103621cbc49141e385aa0bc448381d71679050e21285cb0cf100c6018887703c6050a010c0550042305450041438066000435585a7042231c40a1887d036221dc11c82a597fe2c8a0a1c5a7042201441a58a6d028508e63978be910fa11ac44d41e3800208442128b0d142e2c8c409859f02ca0d1c3408143110a1cbc0f1414385aa00cc087833b17420d243748ab1028615f20f1c001006622144bf8922806321dc409853f006103b65a580ec82271a6c62d8a4281db15dc50081ed137d00c6089803101da2282089c0010422169c355872f17d234bc40985850d0211b437f888b022622a2018c6ab0b4e084463880010c1a03b444684250b960f9c018867881db1aac2d38b23068e204c16a821118e200040198b01022603b40d8892282270cec16340ed80b620444db887c81530f2400082110b4e1aac05488b3119a31c444c84250b3e230c586847b114d02de19683e8815321dc10886ab015202dc66580ed10de169c07acc7110d503b643780010b4e03b410885e30b3e2212076c00100661ca453084d9135102de054859f00021ca401982110b4e1aac52080b681cf21246388844816f1bec394810f115a212c6388893084a02dc001897f110a14ec29c832d0e8902de212872909b203645c28531027e067428e40a980021ca4535890880f70764007807a8003204c34086ab00021ad427b86ff0422169c496858501ce0eec241886d12ba025e35d887a800308442d3892d08fa204c34386ab0066043c2458585077e1eb43b68307012e025402881650a7a167c0008483115a220444e888f074e02dc4248903039e272c05488b0816f0cb406c88cb155d01462d3891a8003169c48d82110b4e1aac2c282110b4e24b4245847d077e1eb43b6834b0066043c07a800106921d842d38a6900fa0a944c4848b08fa08442d380110472073c2418033021e204c2cf853d0a8a014405b852509ee1ad445688b1113a272c44740b7877e1e9c3bf84af016e1f0425f84bd01da044c0918b6910ed044e45988991ab6229a05bc4af092212c405b40ed914222b446189fd103502de0f188771a5a21cc4ad88991042229a054c5a70466014413e82a90ec21eb41df83cb082a174c6e3865280a316ec32b83bf08321eb43aa8688806300c44644037865a2022019c7f301da12343f9803316ca08442d382330d56359c49688130b0a246c07380eb0a7a1a042a383bb006e09f42478113077e08ec3d387ad039e02a43b0800d016e01d442080511256201c1d38d35149d201e49f843d13ee250c27b86ff100d293e1d38a5911fa0fca495c489138a229421285cb07cd00ce24785a7042200cc3558d67102616144968547006e0efc07582a1125524c626b83f28bc71ca430485cb084a293c33c866f15ca178c4984037806e00446184b658b3e21ca558cab105aa08442d38d2f05e6025c409800f0a8e0b1c3b14ab185aa08442d38d2f05e6025c409800f193e1a042a3876315621ba259ec8e71869033617180cd150d2cbe1708d4c93e3186c39582c5081634a235bca01146a326c17386a088d3249462442b1856211a226ec4dd0df21adc26ec4dd15ca27c468d4a538b7e1dae3058b64862f1dac18b498797d214444c34203840617045294aff8d9233141a785b495c30cec3734adb89b22acc4b085eb0c0e0fcc2b2839306212ace26c86f69533196413f865292db1a9c4b649e3884a29223b3c5cd0ecd22e62e781f5117126860d8843d13c5257e26782188d472684527895f0d4529862128a6095131cbc53886790a6e143c15d4a75887e235a537c7fb136622724c5c123131508c64f4823084330fcc26e821894db1a9c6c2446988d2287252ac5b715d1292e0d8878b071d29265c78538946f212c2d8884493bb117c22e8393095e32ca351c1230d45185630a803913b9284e2718a4a837b06f40ef474b8982315a0dcc7b903721d2a4dac72d057a0e423f5c8310fda30844174705900a1fe43f787eb09ce1c120c8c18703222a624cec287142525a609184e1173d24be0cc899c885f) (q (ReplayFast.packedGroup 6 0x204c43b860b020221cc2d581350dae1bb41f980610d2e139c583843508b6032c0e783fd04ee023455a8199052614ca09ac0d310f60ba44678003178a0ce4407881310ee0dac30588730b5604042738b5f092e007c4bd83f3087e04fc06580dd001610d46e18adb03b214f4340853f105229144a58ce907b9034e4678339101e000c5e287f3091a212a001c8cf0672203c09a81a100ba01b4087810119c22b540ac80c301a61f244998b9f0006090443d4135821e233c19c880f06d60404670813510f6182c0018b5f01a6125c4058b5b160d04d64678339101e0404670833b191233d45cf887710e616ac120893313fa034c4a2897b0bd60fcc21f8a1b026a0e4c0398cab0aca20a429e853f0d7218aa080c6d50c0e251443689330e52138408086f907bf1c7c43d43679a7e331c4044317863e0b7c18b858e842b0fbc24241e19a7a327c6638c390a8d046e46d8270822b0bdc08d82f0818b0cbc0f880c482232fa443d40af9366007c1b3848f10d602bc2f98877022217c42fc833b0b5a1e6c17b82f105d628343ee891114f204542cd821509260dd437f829d0c5a21ea057c367091e02bc0f0887686cf0cec1fc40af815e120457086c70d9221ec4c3886e842b160c31740af86761b9c34182f3015e1e6c1b341118c9a0764240848f10d60cec00f85f90be215742b185ad022220c43bf83df0f36114410a891105aa1252088c33b003e15842d6855d0be217e42f5848f10d6109432681d503ba076424082c10ba213743398be90c3e21ec3648aff02221c0457186ff06a22a44249858111c1212e37d871f1bb1206e165872f0f29205634c8aac8ef71c7c3bd48138e62258a337c72f147508161028c92885f10bc337423b8d3e08ea408c45d187608ea405c43f099611720adc15b101d20264858cc282af055c407470b8a1614e21c2c31f0e5e2f441c2870a900f0cb449247ff8c0a2802287c4a3020510ee39789c90c7618d4598892709962a2421580730a1e14d211eca9f087608b2104c2090bd108de66383fb1ab1021e0438d8701ee08dc11e845e8fc30184407421d843a21123b6c76d101d1f5e3648c0e8fa31ca444c44d389a6203a3e7cb810ccd1ed625784db0fae203a3d6c50b12a212b2088c33b02211ea626b8a2c8f4f123c4354791875627ca2c2c8d70eaa1a6c220858484c31204247848d136621b4439886b10de29646ad84d909b6135c43c880f07e60cf40c4854d0c0a208451488771b8a20a20b6c2610bd1042e0b6879113f6042a3d2c86d138e21a2394c72908a91e7639484e113dd1e560d888f28eff26cc417476d827a257a3b2c8431ac622223b0c01f177d037e06f880e8eb703dc0954757887a34723aac3a714b203c2316c4250c590f965b1887a805f013c2e889c10d7e0f0c01783e4834b0694407474f809200cc68b4057933a05a402b474587261cfe25784c108c61c66069880e89ab135440746e194d600c2367ca01137d1b161d5873e8d770e8c4cd83f288471afc21146b589b6203a094cb8f025e04a40248a208c17262c24b8968844f089c12f8b5888d316cc45e421b8d56086a19bc969101d0436112833708d1015602a806d021906ae0d5880e8bc7004c414832b108109ee1b5833112ee2092096c12d0caa09ec13e87b08baf1cb433345bb868e32c22c2ca01001502e617080b88afb326c22f42858d2e0a122aac81505d5151e6d489708a8b019c01a8bae80d71b243528aff15c60d44651806b09261f8431786fe8a2310f44b74505857a22e2211c42314ce002a1c0c3810f29113648782bf01e6327c2268a7888171cac6948239058a184420588ae84331b7437a86f3099a181c10c44dd85822bca25fc29f1b0511b63978a6086a70d4c02b446b85ea32ac6e686e488ab1844379899910da2e2c36a86d710d227c41f9443b961619ca21cc0e114021a745434419884214121ffc4250b960e9c5868a5914ae28ac1f983c90c16264a1fcc5ad0f360fde6858d3f12210f9e30681cb0ae23284014899687a302ac42d43bf887629e212cc8051366229a118c23104b10d9e2cd853f0aca1bac37383f71221098e2aa82630bd10c662e68438862721a41968ac1156d0bbe0ff892081ab0b7c4aa80d50fe10b1e4ba898f0ffd0aa63e7823b08c10a1621f84551371099607081fd0eb508f60fe81eb193508ee4ba85d705fd08e636a8d1a846f07ac0fb421b8002247c4f0834b0a5d084e39684dc806300c437986f90daa2b920f1c321101507462aa8b4c839b14e429a83ff086106de2aa821b04ca07320a4c43d12720522096c285050e1ec204dc4830916123404d81dd0b3614fc1778685025a1bac2b2880d0f3904b600f84830916123404d82ef0d0a07740ea82d508fa17cc2fc87630d8a112c47387a9102a084c1df86cd036e25b204dc2d5003e166c29f89031362274c175801707f21b841cf868b0f4a026c060c765018101ee108807b154503c60f687d081cf1afc53383c30b92108c512800a80fb189400040518d9e1ed2023c32d163e1d7438c400f85aa078c0e882f08003000400786ab10261ad434084f70a221bfc43d403b8a2221ea019c12d013e04ba018c6f5099a2dba007c001001e167c01885a70422039c11e82a700fa00ec15082a904760144019892d02ca03c43a48d3908f6011c421887f10fa221407ac75d117e) (ReplayFast.packedGroup 6 0x13642c98c3b03ce0bfa142c6a50e5221dc2d587af09b22a5c4088ab301b20a142f587f308b60e4c2b2853d0d0e1a0429f894b10de214c6748a9a821b21e42ce81a10f5e2acc2f584d910e614ac1b5881104ca3124142895508b604341c98a45158629da2cec8790fb214ae0d080d912ea099411d85930016117c171839305fe073c23e859d048221ba28ec0df0d6a2042204cd3305f90fa6002862885f30d1429c8675093a14742c7425985f209621c2c33d00f10d1612c85eb095e2c9c394887884b31ca408883d307d2180c204849d0996133c4f18345070a09621a2c11107d20f4c204849d09961ca41a284250eca122429c440995fa0fa6088840907d21a8c33743e987a6044432f849d0996133c31689a90bd612bc29583e9110114ae394899511651226598835f0a550f4e435848907a519be01d80970c71198601d8097127914ae397852b0e6a2cc21f4c4af0bd6198439483e906be2c9c43c466186f21cbc21284090c021dea32fc4090f851976402865b891e226231fc9c5090e1fda244c601081207ba1a2c5dd074621b431f83450e4a0cb418f836b0c3e19842448aa500021fc231fc3450e4a0cac18f865f0bba197432d861f08121ca41f9863f09961694538870b0cdd1e2e24388988e4b0d142ee861f08121ca43c58323065e07bc39288890c7e169430681a08e4b1774204879b0f16197432f84090bd61ca4589849d0c7628643018a488cc317ac25786608c770cf443443858bd612bc4ca43458c760e1431d82df0f162a54392860d0f161ca42ee865d081217ac43681a10c0616943ce88c31a5a12744f183448f3b12bc375833d0f37133c1f947258c761e2c2ee840907e6127424f84cb0e4a21b23c5c7290bba10242f584af07e6132c2678869132a096231dc5dd081218ec1f984cb1789198659385a48c77198432d861f0bd612bc394878b053218ec301879b164e18fa3c5cb8f0f151e6e0f882528f17197c2ee865d08121dee29c849d07e518fe41d800110c90fa659883e884630a6c31f823100921d6a3b3c1ab0721190606c8d050c82320a3adc36106be01ca3a1c1110e6f1a8c1f283f28e67044439947358c0618b2399c50f0c71066e397819a8e4b11ec46088808e43143c1ae86368cdf21b425787290bd61c821b4c06f00da0da43374721964e1ae623d88b28d4715740bdc54707e505ce0bd81728c130b1433845118a221ae43f342af8e52048c35186090b7e0abc31a842e8e3f0cc40d183908e3b055413b8ad3027517163958b0889d313a437c44298b8a10a238bc0970076251a0acc05d02b11c562e28b7a8e270a440ad47118e321ad422e470f8b7e2084217458784c6161c0e846fb89b22c945b78ab28ddb1c644fd40dd8196037400546db89a6266a36cc7190d6a118a369c5e104ed1af63ba85648d7305ec28d46b38c3e18b2357c5510c2a18e42ca803b0789013602684270d13017404941998a6a023c0cc8072835306a426785368ce7149c276c601166504f609e84ec89e304f427841b5827a06d2072c13d01c9018e09e8062827304f409c415582aa203a0acc159101d06660cc880e835306a440744e189c2203a1ebc3d7101d133e267880e832b06544074197832e203a02ec05d101d017e02f880e819f033c40740dd81ba203a06dc0db101d069e0d3880e89cf139c40740c38186203a065c0cb101d0326064880e81a3034440744e589ca203a274c4e9101d04de09b880e8c971bec39b451f8df6147a324c6fb0e690da637d83688c8f1bec399451b8df6146a321c6fb0c9118fe37d864a8c7b1bec323451d8df6147231cc71110f518de38a887a8c5f1c4c43d462d8e2e21ea28ac51510f518ae3c5887a8c2b18fc43d45198a3221ea1b0c36110f50d7e1af887a86c70d8c43d45178a2e21ea305c64310f50d761ae887a8c0718f443d45ad8c6e21ea2d2c63910f5163e387887a8b0b1c9443d45838e3a21ea2c0c72110f5158e35c887a8abb1b6c43d45478db221ea287c6bd10f511ae0ec846a8a1b16e434444dd8ef614ea26dc2e70a1d125e19e8a26820300140804495820a1852242c6b30b4905d6220817488cf048c3e74129865204a221ac54b14a50ff60f68aa0828b17340a2422b8b8208aa1fcc32f12810f7600189ac844f07b411342b1864a0ac2101c54b040507ce2e681f2876f000c564436785821aba19dcc9b18ed0ce62a687fe852718343b34261864e0eda070c0e10c05095e360825684831afc53341a1938e21b203cc07910d9063e2a58a7b02f9061654086f0827f1ca443b41358006335a082c0ab13f211941e24101818e1d6a007c01f001d00d601a8a6881a724bc40740af8d0a30e41b340678a1a21ea032c065136621b4247848d00ce21aa046c6c3020a144c239406590e602bc032808d10f1019643980af10f222dc43980af01a621ec40789b310da043c00180590f3a1ebc43b814710d60194178868705ae0b640c78d150e86119a069c80f136621b41b5887909ce125c5af408d936621b408786d300b1019e0018a591696161426d84d7101e0fcc05a8ace80b31fcc0338059091a1c7c4b240678fe6016430888770bd6000c43d808d0b5632d4032c0030b5a10dc233806700ca0612046c7f300b2185c4394059928a0164130406189c62582001c0d306d6233c19c880f00062f142738b5f092e))) (q (q (ReplayFast.packedGroup 6 0x8821dcc86d13661fcc43683b908f602aa1dcc8790772121c207817110ee0104297440f87720cf426284870ede21dc228859b081e14be23d888e88a31dbc43b82c1090e114437588450bd62bca1dcc801044221dc297859b0772180430987368a5f2004110884108a3000c4878685057e14bc2fc847b10b6114409a452f921e32d437586e7086e130c4884221908217cc2d58003121e32d451e80f3086e24420cec50f0441050626c8b830339038607081410a1e25ac63643958e0e021a1b1c33f0be616ac37e81d503ba0e52110c22106c50f0636c8877072627921dcc5a513bd0a7e06889770601021e043882883a70cf41e041b5867a241c0998135016210dc25b868514f1021e04381b507be21e20dac0870772168c43c408790d2021c0e98531036a044443b41b590d20ee4043887303a60cf4298829f0fe6062443b850f06e20d1c0da85ad05061e9a0dac0870772074c317862d0d46145426b8703164206d214fc33d02660b4425b86850fe606241ba829f0a5e214a298cd9d0fe50a0e2128283162e07bc298428380ce24c404240878772021c14180d91022136443c428390e621a404383b903a60a0c43b87290837004c427428384320a9c42780bd0a92220c65483750506227a043c3b910d2074c43987b30836044443b80d9010e1eea20dc7b70f76214c06c833d05a212dc34288770d9e106c14f81330a5f14bc4b84133898e04ca20dc33d0b661a1425b82d106ea0dbc0c18349083625c434b85f913b91eee41988528f6f0364043c50f010d1ece0e9879d90e61b3600988408937126c41f452f83060d2c182441b85a20dd41b78183068e0d24317852f0002158a1dcc86d13661fcc436886903a60ee41ef811110ee21cc0b8887887730ee420d457f827e21e220dc6e110f10ee6439886d10d2074c19e84c50b6605c443b88f7084a106c20786a70a7e1bac2f58b4f1666187c3018b8f0afe1ecc03983bb07c20ee43f4440f8b4a346438a4171867a13143b74085970a10940b881b500ce021435585ad07e6377c309840e82e700ec38b843d162e1abc1f9855d099605cc29a808f03691abe2a385ad0cdd1aae2768db48ce716b428a86728d131a5c337465981b2204220dc0710f39074e20d882b03a61fb403288250a3a1dfa2c9c3c50b25106e0e98869048621b428e88730486045642085b30006076403288f1022908665358218876f180c2768167166508661ef8aec83a7074c43c8a6b07be08620edc5630a8e1aba0e9c8690dba21cc0e9886d0db214741c9832310ee27940ed872286471ad40d28111170a18a20edc1d310da14741db41d3905206940e9811111ee109429d8539068a14545a78b330c061ecc344807283a721cc43481a510ee23dc3db80d10f86073c180832310a6069406887c303a6076c1e585f3054e16cc35586590822106c25784b30986056c0ab85330fc2019c0bb83f3012a325a20dc2a70be6196432a8cb30c9e1b941cd86830d9a27843e087bb0fb6106c3198ce514d11f0e2f982a70b660db42578659082214cc01d84768f6f21dc1dbc87310d20edc42040a38a6a049c01d80a2862b187c337410986ba18ac192811d0a1e067c5988221135e0c5440a82e70e4200ec084425984b214c23d7c327168d0ad615a8b4f0f3b14544f1457b8d32151c2bd8a1c846f1b2400187d7046e1ba23cdc3910efb0e2c3bdc36111d91d9615e8325070d18a635a87190c5100c653583df0061067629a819d0271177e2ef85dd0e811c7e15e871e8e6b1b5c646472580ce1c82163c32d01a20b1a17cc2f90a751c4e2c785368e171b3c215853704b219d237cc50b07e51b561c6852d0ce91b3e30f80010b49191627287e102b50dee355837a8bff2e1c0cb81a718f517161c4838b05662cc2234c1b318a510065c78b1d00e50d8e1b1831484e7160c22a425790d2068408680650fe621cc0018ae3095e004c38c8463072611a400188291506095c429402584e609bc0128062856f06ac49140a9908e0e9c0898a59015207b45a586ce849b06c43978538849318ac0d880490eb60e3c16589a3056e093412485150c5a288c322840109e3151c31b43ef87e20fbc27885c50bfd1b161ae850f0c5d17fe1f883ef09e217fc09e86c50a9a2084369c48b10891b161f883ef09e217fc36a86dd108604342c186f28d6f15340f686b68867158c3ad86a30865197e28a8b1a8beb00ec31b45438da609b2209c69f136621b425582e105c6002c51987a683bf1a6437b8ba50bd6181c11988770aca15ac5fc83f30a86077c248877d0f6e1cf42098a99130a194a2c9c5630c2a151c1048594888b162c33783c4886716942c2862e862f0d74315838e819f017c067815a8517143c1ae8316800f001c64a828b086507ee22281fa88471b1421141fb83f6002a175c5f502b504360868878822b045468a82ea821b04342c946298e261b622c9c84110e606842c98629102621da314c36b0c9a192c00984e70b3b1bd437c8c451509164e03287f3034221cc00984d90a561a5c388452b8e3222ea255c065108111e60018a82821b043443c81a10f4e1fcc06c88110f1e1362142c0d908f1079e3d387f2821b21e408681e70342123416687f283cf0684142872910ee1ebc26c81e701b231243f9899f064212ac295885f069a087a255c1a1095614ae24088ac83cf) (ReplayFast.packedGroup 6 0xbfc0e789b10ac60e62125c0d90c0e1eac37788108417024c057886d10d229ac04288730416092c43b86110b061cd4378801309c60fbc1f9424b810a0a9c0c688ff06e9082e53581990353139c295419980b21fba049c09302fb123404240939052024c43c41098d3610f40be40938fe606640498d990145024e3f9819910d2028c042887302120cf4049885282130364042823b0212255462d878e82131d7406c823b10e616cc17f8835039e002c0d4886b08be1b6c1c983a107e615a42a3810883530f2c1f4419990d2028c042887308922104060c5b30006076435885f10bf2246417b8cfb198e0b6450680170f72130406041538976210a084c53d0a7e158c35040af89060212051c9330109024e27f80ae810b0214049862b0dc1024e042862b0146024c1ae832502120c5c16589a30a2a18b42bd87208127054c0498085014618ac050c4690eb5024e04280a3014221941958093033222dc4274159812e17d2049c0a1010a028c195884f116e02141bb83790eb60d1c05080a30656213c16a8331100a18ac02e815908562a6c04988b3049e00ec357820b03520fca0acc08506ee0de43ad83470142028c195884f05aa0cc4402862b153622cc01d8159084e196a050c0a102a7028c042862b10e606640a985c4833318ac0b9c2bd07b5028605080850eb6028c315887308d2054e11985e2814305cc042875b0366028c1b089a306be0d74315805d0142054c21586af0a6e0d1448a4153810a18ac051835d06c21d6c1af8173014206cc43988770b5617cc0a9415980ba14dc04983d7049609dc13685e10c39054e0cc8539095e104437286530d8e0c52050c9a30f2a06cc1a380a108560be2050c05d134621cc43b85f30fe6054c37284af02b2056c050813b07e20fb448a41538d06054c4294129836604a20b9c0850eb618ac0518469010a028c43982330bc6021405180670eb606cc1b089a300ba05c429383d70126092c1b1417180ba0564469815a82cf1574265843f101625f409c84ac82530cc43a740a390f220a40518085025205c450880850c56059c39085470aba0d74316828b10e60f6c009884d07e6180c2108b310a7105c6042862b014604a40b3828b108221cc04280a30252059c315835d0a2a23b456583da82cf0214315817102ce18b40b98b31050505ce30f86030c16000443141678c56145403388ed071a2cc42968167076e218a0b3c62b0a2a23b41c6852d0a2a23b4033803b0c56120445886cf0daa13b40b34171810a18ac1b0875b02e2218c12c842b00ce163c35541718eb606cc1b088ed0c5605c43858876825321cc2d980850c5617cc094835d051605cc36683da82e718ac0b9412990e6028c04283b510a617cc2d9862b02e218b430f86550b3e0a743058128876b028c042875b0c5605c412c43638a860fca12ccb2d0f4d05c601d848110dd028e0518085033e05c443c422f81f6098411782e51a6d067e31588270fda0506287835d064e06c40a0417181460214315887302e21fc41ae828b0fde0ed41ed83631006103c0cf8b3104b2122430186c50c5a1a5c2ae85470a5a116c1f984051665103e43980850c560a2c3f7835d076a0f6c1b1892310050f6e0d5838c876b16cc315829d11da0b1428a8803076a18b21e0c8630b5a0e8a1cac1170a2a1a643904171810a18ac0b885c5064e214a0b8c35d10a5028e042887302e21fcc1ca80a28773158c2a386150c5d0e563f9832d0835028e41d808503620c0c31580a3114e0e541c688ed0a2a18b430f80010c2a1db429a43958c561d6c1ca8b890f150e5601d86b882e302140b887f3065b18ac0d8832d0f350c8e26b8702835f06c43158361035e1d6a0b8c79d02e1096631581b116621fe4401860308f618b401d87fa835f10ac0d7803b05f105c604281710c5609645bb85c484b318ac1b088ed16ee1d9a0b8c0850606028c4398829035618ac0b88259050728441c6425983560c0c31583610eb60d7c4768391066a074c26783d710ee1b3c21584ed07e5074e02e815b02b2030c0bb819882e316cc0d5862b0be605c41c68173853a23b432a85150d6505c60d5836b06c223b4673886c82830c5c476851501f62a74390410b80761c5c085853482532cc41c640a3810a06ac28e862b01460cd44a7877b0721028e35a8085035618ac38c86290db214ec0ab83db0145038619385fe810b05c410c8084810f29ac1ef86670c36181c0a0408582e221a4043812900ca0214070884f03c62192070c08510d204a44398171010e074c08784ab04b221dc0888173021e07c4070885284b30cf424787de83a721a4094841300ca043c0b88087036b21040ceca970441021643c8869025221cc0b88087021e1e9c1e5819d067a1f7c43b82c102220964141867301090676181841300ca043c110884082531fcc0438395036a21040b8887303a6219400983290e321ad40948c3b0339074e434800302e221cc112887703a60c8a112c9e5147a1dbc1c98683095e2a4c23141b590f221044348873000606d40b8887306460f020a0c3f300ce05043cf422181be08920b8c03102e22f120aec00302b905c6439808710d221e4110886d077204440b88876877300ec43683b910ee0b0412c88f6835f06bc58e4259884a096457943b982e221b2110c86d13660ee408888770fe621e40b8c1711002)) (q (ReplayFast.packedGroup 6 0x2862028c00d03be00fe0d883311672013c0068873189605f43a889fe8073003401c804110e600fc2f9805101d72864074c63b013714744204051808221cc01f85f3001a00e46ac8868807f082c01cc09b00a20b24420804110e617cc1b5800d14322c9c19f84af007e00e2028c1ad008221cc04d85f3001a0af41b5802d08922864593833f0fe6214c257803f00a2187c64885c910ea079450f83d515710146439800d0be616ac096835305aa21cc2f985ab001a1a9450c833f164e0c2456b805119a603a407584930a0e13243e58437110d026e0168a1510f100b6020864d10e6079c0a3816f041617cc10380d9065e190404d8d05025e183c6818c81171e2ad4016853f0445081e4208873041617cc00682e91ab2081a105c00d03bf0434434416f8082079c43981dd02de015c2f9800d143206ce19f8840835322dc35a8879033b1cb45af405780ae21e2045c84f00af1cb426c859c807f21cc00686a50b5617cc364853f0c4a32c402b8b92807306ac192876500722bdc02e803f02e2056c29980cb011615620c0c26502621cbc1628b8506762cc40d981eb04be09b4137861300c501064148877001a21cc16081a90d4a06740c085d1009e054415c83bb07260e841d481df03ca002c063804104ae1aea020c19d030221dc020884083bf14fc2cd89b1039e297412a41818302067443b82c10afe077c06c81f1065e190404d8d0508ba0a444e68251068a09c446d85c683bf21040ef8872840f21cc42181df897607760d286288303067443b82c1065207742e8804f03021e8412782b883bb0674055847f10d5067600681a90fe615fc0ee81df10d2104c0ce886919d21efa0eec1a903b9077e0ea884083bb283c0eac7f3036b019443441a990ee206c0d481ad91c621020d4c57f10ee1fcc0d489bd10a506a600686a50e5e1f5435a817303560d1c56b84f70a69028e11c823b0dae028a0bec9ab13fd05be195811d02de268406c869f0ef101de198807682cb1d042ef8ad1053218f203bc1a300ed04c639781ab0d6a2e12057c72f06560b2c3b3409b81b234140b040858a2202143f3409581be13941d782a8810b134c2538156802f025c2ae85170c6d00360be8085002e00343f98483158225546cd886c81070dac55280830fda1fe406f8ac48107200404185fd105d005e042848d002d024e04982c3012a23b200bc131001a021443980af013621040ec831b0fe607642d981a302ca120c2f9836d0e9a17b44068567095e12f434382f5015a005c0ad877500ba29543ad8a6282cb2bac0d4409b8fe621cc366809a829b084448f830b02ca0d544b9409b908221cc09880af0b6602140ec809b090617cc3a6836d14a217b42b3880d097a1a1c3e08a7905ea1f6c3d18017073e295420a82a10c66194a04dc00d15d621cc0578085026216cc006832710a6076418682f50346026c2b58397002e12e40a68a111621026e43980af03b20bd4056800d046617ac141800d0eb60d7c1bb809b00ba0fc448a407b83b216cc03d40af8f3a003404280af03aa06d42c287f310da20a40d18aa70e3201dc3ad8645085a01740d641d58fe600341988828836b06a404982bd0fd904c609888788353024c0d1877c83332b141958925166904c604281311265053e2b185510c2a16320a6c7b1116a1f1a03dc3cd00f504c600685810b5103562d981d9185628fc532839d0685028e5b784e907e5026e00683610eb623b402e871c813320bc08e8858812b1d6c0cb838a81270e241c881a70eb5020e1b5829e80ef1c6459c40598fe2019441f401f849621f2006c01f0416024c042887300b2003403b86cd152e2a3a03bc10f0d9a07c419788eb01aa0c0202cc869010a003404988730fb2260c49982cd10810036434809300ee007c43480850c9a29ac36e809310e6028c22484e700c216ac041819900b207c40ce80df0e0a0b8c1708393001600340ef408394d606a203bc065136621b4209810f0369007e042848d10f221a4049808510e6089449980830fe616c443b801f012a09f411984970be217e419e8cc70f721dc419e8cc7031a13042808c3906ea1e3403b814f029a02640984095867a130424b8a0d0ac20bc200fc877100221042d8859b0b2e0b04001801f0ac204d41788a0d10a60ca412c886a803f000c00f86e70d060bc40e78216803f000c00f8449058204d40e781dd03aa241c3b185630b4a287c04a88e7040e157c12a408392661fcc43b848b0466026c25d808304fb21040f880d90082361c42b4083867a06341ba850104fa130461c8cc711de020c03b8525029e053423e809902622dac284409b86c6112440088410006026c36f855507ed026e40088410006283417881cf0136085e429886b0652060204dc80110821124119801f0006283417881d503ba2b641fb876302ba1e1447383490136085a1b1c7f308920d8c24b82f886c7000c35886eb0dce077425e84b10d021b2c35e43158e8a1592112c869010a024c43987f3044a0be4260833d0edd0be64008840844b000c11289328517134c1f942738dc61b7c47440ef81de2ea212cc04f0ba22aa43d0873f049f27a40fb424b805e2202049c093105108ee37983a50de9082e1398876812705f404980af10da082c3f9808514d6018443980d90eba08ec12586f709a2122c1f9886b04ca117c005839305c6) (ReplayFast.packedGroup 6 0xa2a017ca7b00090066002872f0b7e1834162843b0ce1004e3158092801b00142a585bf042a158c2d2858508661a8c2c6858b0c7201bc1678429045a0f1428b81068013155c002c00900260034002881d0219002600c800910d9009608e832713da03fc080873909410026041800901b20c4a00fc047109d004659f887880131e74002c005001a002436e81de801300140068077001200bc6ac801e8013001403b8011003221b4439802f003e01943f980250b360022012c00d00060094571400990e6158436088730026006403280c1000617e42f885f3001a16d41a3806b05e22b8c03a82d313d60022017c00500ee004400c886d003e00d405187f30e3200bc6b98c3281071f64009407b83c620a2017c00d10e6004c5f784ff10ba34ea008c019000a21b4009800d00221b74273810d16be192c398861110861bdc32c86990441004601788730022166c29f800500ee004c006801910da028c59383150fe500d605187f305f220a2017c8730022166c00280770be217e4017886910a600342a9801310e60d345ba8d3116e600d4616402f800a01dc43980110b360034017802515c6000c434402f801a001405187f300ee21cc2f988770bd6004c32486a51052007c40082c1107e0d345ab861f0ce21744369401f800a21a2008c00d000a01dc009801910da21a40088b271ab212bc05187f30cb220fc1a6852116810046002801f10d201dc42988730bf217c42f9800d0d4a004c2d9834d16ae13ec5fd8b4914f22784106828105ba00440df401f803e001405187f3005e01dc4348d59001900be006800500ee1b2400986a510e6006443688291002210c41f834d08fa21240738a37164e12c425e873f17da0e4c2918b5714be09fc1b9401f800a01dc00688730bd617cc43b80a30fe601ec00f802510ce2b8a00fc07710e617cc43b85eb0b62158400f882b026a209a00fc077001a004c32489df0c3e1f5c00f813510ae00bc42d407b800a01dc00680130c921a9441489df1002187c42189cf107d01de006810d111100160518004804b004c25e84b1001a1b2400c88730be209cc371855514f1002600984bd0962003436486a510e617cc2f882730cfe20b4009800d09ee13f43f38830800b02dc3f980770026003407081a3064e047401287190a3e2e9c162838706b22bdc1ad805d02b60554269813b000a002410240778fe601dc00c80b280ef1fcc0428025001a1ab400c801303461c6403d808310a611f4045807705aa20ec1988aa7068e13ca045c7190346209413d8849087a05840974077801a1b2443981a30e321ab429f82d50d16022c17580771051022e4398013001a11f40d18019095e2c9c32785f910522a9c1a3830909f602741df407b804a021438c836b011621cc03d8852816702cc43640b7804a1fcc059c4e703461c640ad80b305221f4a059c71909ce0f6429540af89a61182042c7f3015e00940d1871900260034245886b010a21ba057c47d0025028e246801281170c4c42040259266004a00cc4830027004c436800d00320092016c1fd01b60bfa00cc0190146022c0d5802d121a21da016c08b035600640168841016e21da00cc00d00260684045801910e616cc05186c90b3217cc51e8bb9164e12cc05980af16e102ce2d98cab089e2d52057c00d04ba21ca051c57f001a004c0d0808b003221cc05181d9015e1fcc2d985ed10f21cb427081c701c217ac30d8607061a2ee4655891705ea0e6c05988fb09220fca057c0d510e5028e016808b022a00dc427402d80262f1200cc00d0026068443480a3011606ac016801910ee24344204019905221cc05185f30b56003459384c309661b2451e808b0356004c0d088710031028e04580af10761cb405140af811606ac1218331136a21e2016c02d011603ac43b80af105103ae006801303420ba407586c910e628f404585ab0be62c9c25984c300330d04439800d0f2e1e643c087470a8217b45fc86230bb600640de40eb811603ac08ac4e1033903ae04581991075022e009886d0116090a04dc21310f1022e3ce80370059015e5a8884080a3187c599404183620474193883b0e5a2e1a016c00d004b1e94009c0130a3a21cc016801300a2112408a4013801a009401688730026015c02084af0f6a054c00982e9004a00340748ae28083003443980410cb2054c50c81330be22fbc16884b710e600344b884b503060c1202bc02d004a00343f98873160a01460098868808321cc19e865902a5009610580138026009435a81dd08da21dc0128051008e01044204051804a004c38c8b7f10f1004e0288057004a011c439801303362132028c051005a21cc01280470936235401280471081014643980250026014202bc00d10e6009445b80510be6351401288b710822b04403833a80a3011c045402580a2015c04d81e701d600341648877058a1cbc0c0842506d2132c26b83450cea00942f383f281d721cc02886cd0135015e02b8051005a079c07588730be6003459384af10820c7c1328925067503ae3f988730be6003459384af10822044429800d00fa1204437843d1575014643981a90082004c0f3813110ed010601688730b66003436481d90be616bc343846a807f1f4444b4039818e03dc58c402d905201040068873005a00e401f80510be603ac43980510be61b74006803f10ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2222004c02f000e0084004886701820c3405840c181822154132808b026602ec50c88ab0bd60c6c41340bb84ca1c6438886b510161a7c34b8c9b02ea03e411f858680130084364802f000e02ec20f8855167e1ba466385b5095e12f41a886ed10b600243eb8da9193102ee010800710d2000c5be4021804221e2057c7190d6a093c04e402190a6032c017800705aa008405780b1839e07b41008c9b162a1c42057c25705aa1b24132809d067e022c0998907015a02ec058880b15c612dc65e81ef098e326c2ea81b8812b02bc43b4021800e00bc08481cf12ce068c23e886f040207b464d81f50e32025422f800b028e0082084c2570f1d03e60cc822d03dd032e017800704ca092c07782dd04860c540f6801900162cfc23e81a310de008606386bf01f22c0c36d81270a3601b4010402f90f2001c01781e6815f20f4206408f90c61f54401408b957a04b2041c0cb08c101ee06e846280eb032c17f827b045a07bc15e82650352134c09b8157032e069c029807304460952017c0e705d6095c2f581cf03da080464d8b27095e11841868382803f326c07383f300160b2459f80cb015d001e00f8841000e01d4017807b03fe020c06c8d86810707fc44c8285174901d66cc807480f70c8417c407580ea1fcc16f808b0d8209940ff8083091a021403d819d0a8e0b840d6407b83de0fcc0ad812c80eb0b7c6ba80db00ea08a40f587f3005e191c16f86c104ca077411381d1091a18f41f9818f0212132c251808d011e01ca03ac7f301b600bc364826500ea01ec18a863b127501ee0ff82df18da0bf43f9807b0d9218ec3738ae3096e17ac25784c7001627ec1e282710baa071c4a6886884e307fc132812d02a60b7c36083f30952207c18785950c7a0a54037828f00c609c2003c01f037e2102002c007000909261248004855f0abc002438b951600120fdc1fb00090e262118004815302a400243378d6e001211bc33700090026004823686fb1c3c0024215842a00121bcc7a900090dde233800486730ce4002437387fe00121b6c6d100090d9e3c88004831f063c0024105820a00121b1c95900090c6618c800486b310e400240cd819a00121aac3f500090d4e1f38004869b106400243498eae00121a1c755000902e605c800485df0bbc0024227844e0012010c02100090806100800483eb07d4002434194ea001219dc5050009044e089800486532a1c00240f581ea0012192c617000907fe0ff800481230244002431f93160012149c29300090c6e33e80048287050c002431594020012189c43500090226044800481db03b4002430b87fa00120f6c1ed00090c2647e8004860b2de400243019a3a001217fc8df00090be624a80048407080c00242f58d1e00120f9c1f3000907a60f4800485db1e0c00242eb94120012170c82300090b764dd80048247048c00242db8ed600120a2c14500090b3e16d800485932964002422b8456001215cc00907f50ac6004873a85532e4400242a191ae001214fc00906f900ae015800485332d14002429185da0012146c3f900090a0e52d800485032084002427f9396001213ecadf000909ee2e1800484e7255c002426b880e0012132c54b000901a6034800484bf115c002425d9322001212cc5c10009095e4898004849f36bc002424b8ffa0012122c5bf000903c6078800484872744002423f9696001211ec0090ebd08ee1b3800484731e24002423591220012116c4df000908962778004810302040024221851a00120bac1750009085e5038004841b1f94002420b93ce0012103c2350009081641c800483fb114c00241f993aa00120f7c927000907966ad800483c728a400241df84d600120eec7c50009076651a8004839713d400241c7801217ea0dfcbdb000906f60e58004835b276400241a9903200120d0c00912f106763028004833315d400241818ada00120bec5cb000905be1d5800482c30ec4002415b8c3200120a9c3ad0009051e2b7800482670ecc00241318ae20012097c573000904b62bb8004822b15e4002410d8a9e0012083c54d0009040646c800481ef247400240ef8c1a0012075c5cd0009039e1d3800481bf173c00240d594fa23b205bc1d10c7a1652059c0050d82152c2df82150ffa18341e28a01047e25244d280c701ee260425483f280d718ac2ae8724808f001415883250929007e002854b008e02cc4278805016e035441d8899003e036c06f80d900d5037e44488cd054e16f457485eb000a03640ff8a0117c5036e4ed800481ab001406c86a88167210402380b30fe602dc429800513b6035428e8869106621da06ac829006a18ec43487e310ed03065be8868816f00140ff80d90a96170c40c832f1652254c17e40b39082011c00287f301b224d2051c0050ac6152c2df860d0b4a26ec10a823d0b1902760d887190d6a055c49c817711f214ca04ac0050a9628242e087fd02c9022e00285630a9616fc2d282150d46162c51786a1078a11042ec40858aba019c265843f0489020e00281ff0ac6152c2e188190112137c1f9855d087e300405c800a80ef00142b1854b0b7e08544d2874280eb037c0878075000a152c2e1881903f203ba03ac00503fe037c5d24047808e2102035c005150e255419c84391a9e18640f74047800a29ec3d34035800a037c54380cd165e002c19c8d4f012a) (ReplayFast.packedGroup 6 0x29401280550026029c02c887903560dac003890d00360b0c4768bc508ee02ce28980fd07020732053c013108a001c24388468027001c00980a5814a001c02688428027009402a8259012a004c05340958e5e109416280ef0cf1009602a80250166025405d40d381a609942d2811105b61a8a069c56304ca16940888444817721e400380d310ee2104436886710d221ac07982bf0176214a069c5a502220b3a05dc9c3016f327c2db815d0f820d2c3ed8c0912e218cc20b401585aa04d4487890701e60afc64f801514f205e43b481bb08f60c1a059c09500f3001c434804d8e1a01e2012c025108201341c480a7800e28e2026c867061a001c4368b370fe501162b1826500760f0c0fd846e804b0154022802501a618ac15e8173009a1d6a022c00700aa025402280a590d2028e0018078808b001c436827b108626cc3f9804503ea03bc027842502a20b042c48254812b01540d5884100b221c443c408d893e04f2041ca73029d01a6197828d018a26ac005820300d100e62d282450b0a03bc30440258ac6182c01240138072004a036c00710da036c022886880cb07c41354059800e21b202ac0071265011e02d886c8073099412c8164805f06f400fc07f04ed00660038bc480271afc13282590786205c12e40098442117431880550255001e0038093064a0bac0098009003203ac043826500ee02440498877108220a438488688033001c192812315660024132800700ee0c941758841001a192c18f400d8e620aba004c007064a048c2eb82eb0f1d001e0068019001200bc00f8039000e21dc0a388788073004c36c8711026625240ab401f90f2007c004800d005e21dc00c800710ce21a401c8c9f1a7a331c414886b07ba37143e08727050e0642017c56304ca1694122821501de0b744c6858b0d460c5419b802f0015007e006800900260c9c1ae801f0c5606c41c78013064e006402380d4803f21e40068009000e0d74023801f003202540098877105219ec0d18719118d011e009832705d6095c0f6820104d2326c1c383010232269a012c22304e500860ed8259029d003643c800700120994006802510ce0194023805910ee0c3438d82f3039e02b440580f90042051c35a4059848a0162032c01304ca0d5413d81a903ea090c04480f9017610fc2ae80670996059c256806d02d610c42994025800e0024006802510ee21a40938852804b090c12580a2801b004c006802500ca02bc414867b10ed01ae03384cb0a6901963c780478026096412b813703da080421f800b018e0c02012c56300260994198827b035207d415e80f904b6094c21f855d0092088c4d586a10eb601cc494800b014e029428c817e8033004c1aa8104801321e40098009000e006413286c9004a219c023887700ca04144348d590bd617dc2f7831512921ed40ab845d0e2232f405684b705ae0b6417b882903ae23ea032c2eb10d217ac6ac404780261b0412280b301de0b7407f843d011a07b42398b4f029214a42938678804b006400480070c92009443b88691ab2000c2fb85ef1b52331c65185b48073001c12b8869039e07b41008003193632941804025802602cc077824b0271006643c80390bd6002400980250166001c00c8279015d00e60048013004a02cc17583c504ca0c5400383271292006401c80b68033147c59f80e08027004c0858018803f09942c285a501de0c4c1be40198fe6001c0328869003e004c1ae8047091a01ac00c862b077208fc0f780f1000e1b0413282eb062a04b40e78083107622641f9800b0f9a135c17383e3157d020e0f780f1062a326c43b882907e6002c26b867b0105055e21f8c9b03ba08a40f681d107e5007e009801f0217048c08581dd05ca08a40f681d10a062912085c265064a0c543608c9b00160b9c176401f803e1fca017c6c104ca0bac098810b0789007e43c8007005e007a0a3c67b1051007e3d382eb04ae0d0c0ad819d003d02de0ec86c104ca002c1138229016d00be003802f140904e63608265048a085416e842f026207b431a81f70217136c0f7410983b204b200fc201003d00be43c8257040207b4175819d02b6007a009c02f0026042410c40eb8b060aba065c48b10f9023e2c0831e80ef0c9418a807705dd004e0098878801b16142d282cf001900be047802e8127139c182408f864a048c0848ab280ef0c9409180cd0dee002c22c897480271b74009407581d621da02cc265042a044403b87430d5e0f12009c075039e032c003800905d207d419a8093011e218c02c882710aa19ec009408f85d20cd416a808f026a06d43fa409384ca091410a8111026e1a8c1f2408f8c562c54049407581960024003808f05d2016442a82dd00ea218c085867b104d02d64198868811f001c00480cb03aa0b741748075067e023c0858907016a19ec3f6410b8c56158c132827b01f2157421f80850996019c31b84ad06c2029c09c40758c56095c2b182650d6a024c0858335078a09ec0d480750b2226ac00540cb8196214a093c00313860782065c00705aa032c0e7890305e202b419f8127140904de0fa8265047e04c40f785470c2a08240a74127840207b464d80e705d611840ad819d0515042646e8a05087a2aec1a440cb84ae2812060c12d016306741f9402184ca118c22e81ef030210f42c94009800e0084004886508f2)) (q (ReplayFast.packedGroup 6 0x1344271801307e61a8410380291291003646e800d0022039c00281e5069202b400b80ad01ce00744828297040d007603d8006802f241442688631656081a006c0e7000a05f40064011800a037c091830500c207e42688012801b048c3958611142604c439a8012800b21e400e8037003a005c02780110c9a0034002811d00410016008864d001a008400380590362003406f833100090046003801100f1013e02c80e7059200ce08980ec802f0074006801700be015a002c04f1672001401940578c9a0cec010c057004101ee412807d107d017e08980e70892016400680a906860cfc0458ae3040212bc64d82a0802f001c02c800d00be005c03cc3c910ee0164006846d084a05f457c824d093a2c4a00bc05910ee11b4212872f002d017e1b9884d067e293402f401d803a2f1200bcb61068a01e2008c0590c5600ec596875b002e05642a383f3002221da03cc2bb0285007602c801d00db020c106401d800e01b41e480590592039c0068079003a12bc26b8841067e2b6409080ad039e3054060401d80b218ac16480e7001a0a8455c824f0d361a5c22080e3003a00a425283e1025a1d6c20e8afb0c5d01e6003806d079201640068079095e2aac42040798592039c150824f0882038c00e83e1083a0ce41f9406d80b20dcc16480e7001a10f41bc807900f601b2041c343189101ee18483f280db0d2405681e5095e01b459d80070d92079425780e7109a0fcc03e8b271726041c41f85eb09ee040c084406d83ca12bc555806c80f310f41bc82c90c5600ec04b8b2d07e61d6c278406d87e620940ce81e280b3016443c405f81ce0a841b2834101e2326a016c0e7005901663ec80370fb2003449981130366039c26086eb0bd604b40e78121108100b60be835280430094423400d80b20b1c43c8007001a016403685a703560dac010802d064e21b4420801b053a23b413080fb114500b6429800d00be0164036836b00f200b4420805b014d01e6003807d10ed01b619d882880b3003402c405f82fa025202ccbc500ab039c35a834300f5012e19386c301fe2bbc02588f5080500360068483005900e61c382b3045e23b2010c1a3004100b60d1886d0043039c38c81130602191436d844103b2030200cc0650d3a0434016800a802b03bc0be821700410036241800c80231a540e5400d90da00d400688790022039c078843f09a60794080401181ba039c1a48011095e139426980150a1e004c1f9819d0a8e0cdc0964015800e1b2459385eb07e621bc08384fd05022e4c43b400d800e1a9c00680e710820054086885303da03c411a82d504fe12442f58877105201f40a640158fe60374003834910a620a4186886f04220dea009c10707e50046230869b087e326c18a833902b60fca006c1e903ea037415440078026005402c80130032004403c808300720154018800d000e017a01cc325000e21b401c812310862094499813f007a0f7c03686f1120213344d683f3068e0ee2041c325000e00e4360826504b209f412e8367039e07b44a4800b05da090422383f30106023404880a300610246436847b11010236003808d0609020e003886d108620944998729027e20dc01e85b9010501e6008800710da120c11b40598022015410940118026004400aca47003100460098007003221b4008801516a221e200ac00710da24cc03c8860802301640098019000e004443680911266005443b886910f200e4001844d10510246003886d109e210c499801510ee00e40038933002a20dc412810f060602444228c330b720dbc6e28c9f057e03cc0af873d07d61dcc3c3854503250246003893300f308ac17d4059802201e201cc105009e0a42008c01900260164008887910820c9c08e800700720094241862b03620c5c161839511d9004602c80190026004443c88410d920cfc08e8007033624dc01240118022210202cc0190026210443c81a306d6016402d80cf064e0dac360801b05660b0c08b8c1f15cd01a631f886c8043002c0b782010229004e02a801300d202441ef8123064a008437884cd030901b6091861b16a501a602a8069002500ce01980e480d31ca4003821300bf21b443b803d10d101160ff80d100bd004e43c8055002601b400c832d008a005443b80b510a5011602a801300da011400c832d01a200540ff805f80ca0ca44aa81a500be033c0aa84cf07ae04ec1f98b8d0a85019617180c906510116009800704f607c4034800700aa004c036886d00ca09ec13281f10332101423d8a6f0162001c43685630aba110c05c80450c7d01b643c806d014a001c1c28868814b004c0368059006e13140038b270bd60a6431f406d802601b400382c71789004e420801310f202940038b5110b1029619f8b0f00b100be077802e804b20bc33d88a4802b091405d80d280270154012801310820294003886d002a1e2c00380d510ee21b406d800710da20ac413882d0e46270c07982bf016d005643c8007017621dc436801501b7036c20f844c81b7001c4368ac710d1005600380bb10ee21b43b0877f1056209c3918014814b004c01280a48043099430a8547033a0082053c1ab0c56029a06ac24501a502ee2d2811101de1c52052c055035618ac05280a78a6a06ac315851502e223b43ad83da814b099426783d7047e1a8c1f98615004308240104013800e) (ReplayFast.packedGroup 6 0x122c435800d06920d54418400f801a004443b802b005a003a015c00d01ae00ca008c01110ee003c180817d06d9003e0068007004e122c23e83c70056223c422821d1842214c108800e806b0004006800710560a0c43e401190ee03bc0088033800e003443b802d078e03bc23e848b0342223c4168029052611d4005402b8002032a013c10f001900460998c15062900365e280070fb20044006806d00470f1c330804a803f001c340899d06ad006e2d685470e65004600d87f3000a06240088877001a007c5f8801710f1007e00386c919620cf41ba834f06a21b9c15585ef0bee12dc4b8401b978a1fcc24680550f4d004e00c80f680232f143f987d906e61e9a006c7f3095600164348001801a06fc00d8041001a00dc003801f0002001403e8a0a8003214c0088007003e000430f8013001a07fc43b872f06d203bc162867504ee10840318027004604b434e8328803f003401b8829001a0cac5628925001a31245e24011801a00640ff8005006a21dc07782c50021006e01b800c8023007c096400d8026003402180110c560502008c0070026010c0d8800d0c5600141e380110036193401585d30066198401d809708de2d7434d869708860fcc04085dd0cdd00ce002808f006500ae009800d008618ac19880a1066206c431582bd071d006e003862b000a0f1c01f803900360094432872910c5009600380010c3e11fc012803b012e1a24237402591661ca4458401b90ee1ca441d4011800e004c021800d000a2104008864d0092174c0038049004a0d1c00d8828804b0124012802b104d009632681b10c560b54023833f161e0094178806b039e08b404483f2808f001c2d0864d036218ac002836b07b6027414e88ed0a2a18b430f86570822011c29b4049800e0cc41248233036218ac00283c7009221c415e833f071e0d1c3ad8051009e0262028c907015a0492008c84100220d8447681af10ed00460038011067e00140d8862b078e014402b885710c60b140298059007611fc42d405990c6180c02c885b08f621641e0853480b3197c200405381de18b433a80670a2a014a02bc0070002187c31680670076145411f8057112e11fc45840579666014e215842100e61a8c1f9810702d9014601c81b1021e18ac43b819f01de2c3c417806b06460fcc2d685470672098c316800b0ce624e2008c039036218ac1b5885300a21d6c1af81d300b61ad44528011105d014631582b710ed00e60d8862b00ea0cc443b803915b9013e330812880870034020c013000a001c1e3893f0cc201a201cc2cb0c5600143ad842b06c619dc1e98712801b004c04d8007008600341198013000a010432685d3000e010403e884119620d1c015c67b000e19340d885a70466001405788530072231c06181d90055010600386c90b4e1a9c002804f10820cfc50c8b51096e2b8c2638041112e220c15c823d0f962d5c37f83bd02d2141a020c00714321b2435382c5038e17540208ae3095e0c34179886d015a05d422e404180821eba027c0070d921a9c4208877000e1cbc162804f07b60c3457a8852809f1cbc162804107b5010e00281e6808303bc397834706b62bdc380842b00a1006e5918852801b004c00d80410362084c0068879000a016423f882c801b21dc4148007058a03bc39780750476003408e833103ea010c1a6842b04a6018c08d4041800a006c232893e8037004c420804f00ae21bc109887900360cfc00386c90c4a1a9c5ab8b93096e327c6cf80528037001c10981b10036010441d8865154e0d1c10f401b8c9a02bc0d8800506d60164417801b058602cc4764059800e16ec553405790de015c00982131082016443c86c9067e1ba4262886c80b3015c0098213009e210443c8007000a0f1c19f80070d9210f43128af10dd213dc257847113f636f404f80e280af001c0098213009e1894326884100b220ec3648af109ee2f140d58005087a1ad402b83790a660b0c21840598426001415e80570cba0af40d5836b003621b202bc007078e10f435a83791b7a13540ef83f30a1624f46b5868d0f59014e0b482ac809f001c00988770e5e03bc16280570362013c418807503ea0474198867100a60e3a027c1b110ee1cbc4148007058a03bc00283c700ea0a4c0fa811d066219c40218475009e0e3c1298231001610f42f281c880af001c43b82c500261cbc00283c70f4e24fc3fb87ed090e01d414981f50ff20d3449e83190df1014e18c8230801b1cbc11d842b00ea1c7c0b98af7001900e600381a3064e00e2024c007057a07d419881a3154e1d6c024805d04a2236c1364011800e1614152400d801a0042027c007000a0cc443b8075059607d411280ef04a601fc08d4011800a004443b404b8ab621aa019c899005f11fc4594029821a07b4097401185960042010c48b1059004e002878e802307d443b8075005d003600382cb000a03bc11281f504ee04cc137805d11b6014c12a4005800a084c0068011004228e4002831f064a012c07f86c306fe1a741b38948802300340028029011e004419d8483002500a6002801d0019008608980e7000a0c941028367137d007607383110065003600282130eee00340028017864a01dc066835907150036002808f001a1dda009c007105e01f442c401190ee102c002400d800a003446e80e7024610f40f283490d86))) (q (q (ReplayFast.packedGroup 5 0x21ac0178001001a0024420869310a50046000800d004e001c0048719000a02f406380d7015a1a9c007844910ee0dcc1e38011002e225441d882d05e61a4c3418827096e1fac00dc3bd0479005e006887700121c6400280bd018e02b42248017140607cc4838864802f003403a80090e32001405e80c701ae0e2c05682f30d061b9c17b85eb039e04ba008c825053e002c07780288013001c006800f10160044119801702461ca45c184d906ee093c11089fb08c6117461d89f500120f7c2e9800b02a607bc3488b6f025e070c0e085e90c860a6c0378071038a0c74218811f09b9005e00380110b4e0014353800f002e0a9c00d86b5017a28c41ba836f02be008444187bd0e92189c5668669097e0f3c5464021800e001415386a7001e1ad405e836f0b4e0dd40af8a31095e213c3c987b5003e1ba200dc011002e1934119801c802f001c008800f1016001443b8373078e008435a84d7017a210400d803f11560fcc0888025002e219200dc0071082003c35a8877068a12bc008880b000a1ed408882d10242283437481cf0d9607f410d845f03de19cc00d885280430034007887706e60044119880b127208845928463187627d400581ef00120034300800f044e0c2c1318b8f0cc6199429d400980020ccc0044011801e202c37d8011105100760068007001e202c00e4011801a001c141801110d600b40108865005f11fc0554021801a001c0078005050621ac1e387b50cc20082016c007001a0a0c43589fb004311fc1e84011801a001c14183c7000a003c4208003002222645418661005d00460028011108204d400181cf001e00843c986b48043001c00682d5001e202c35389390442118c61d800b03de06dc5c7824703a100460038027001e112443b8373078e00444168021104e11fc3f54021800e0014007887706e620b441283c708f2198423f88308023003c43b880b00ea004200ec24f044211744fa85d30616326a00bc67300350026006893913f60022008c00d06a607d418c81ee801f003c00b8034801f00b4007802100220014019848b0e12007442240338e12213a00ec01d0019008601a80331082000c01b8021001a0c94073811304720d9c10280ad0af900de003800d05061e3a01ac01110f100ce2458034805b004404988788023003400880f50f1d00ae06c8829000e003443b80c5028a0cbc4a9840880230034003800f0d4e168400880ad0e321304002818d067a0dc424583750dd60aac15186510bee17bc0a5874b0932058c53f84f90c4100460078011000a21040018007004e37140c38da9198e34f464f82a7089625c43a98627041e1c9c286401188fa) (ReplayFast.packedGroup 4 0x2ac1198879000e003c0138841000a000c00b86a7061a0bcc05f871b121e03cc15f8c9f056229e40dd8769060e214a00bc00910ee005c43b8011000a006c00ec01d001a044407782b50285007647b800e80370024026401792661ca2008c483001f21b4004c007001a002400b80110c9a036400780f503fe00742e9822d0745005e166800c80230034003800f0012036440580110466005c3948b8309b22dbc699824f13ea174c0974017801a001c00b800f001203d40114017801a00140048d9919d221e4003800100121a9c007851d05d203a45ab8a1915c612dc15c4011801a00ac004c00d000e1a9c0028009015a1c6400885a7002e0a9c420800305e6241c1ba86870306062c1ee899d11560d5a00bc00d000e003c43b8373078e001400480ad0e32035c06380110e5202f442088ab0cc2005c2d3838b0d4e0bcc169868305ee073c12f8379001600840128865096e006a012c00f06f2143c042817b05e9006e003801b10b5008642b86a30a1e1a8200bc001001a210400788770e521a4c0044011905200340038283001202b400780110e5221dc0028841000621ac17986870e32021c1868625090a02aa008c879001a001c0048719000a02f4056801110820bdc0e782f30d06193406380d707162b64373825f095e17ac150812f0ba6)) (q (ReplayFast.packedGroup 3 0x240088728801321e443b800500020024008801c8007000c0158023124a00bc005400180060034326803700220002006c00303fe00d400c806512ea21dc0778015002604b4016800b04ea082c13b8161051200cc335866d04ce00e40aa845507e205dc01485388007000c0028011002e009c0184003800a005c4208003001a003c43c400d803620a2000c00d0002011201cc0cf001900de400800c801300241c2403581a20032019c1950019003e226800e805f2c7c006402d801201fa015c0c5001900a600484ea804f00f400740259686003a003c6a7000d008e197800c80431684003401b803611ec007401b801a) (ReplayFast.packedGroup 1 0x24000831f000a009c00883de800300240018001000a21e40138021000e0cf40128a311b3e20a43ac88331b8a057c00f400990ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480234 : (runProg 6 (evenMask 217) (s2480234,get4 s2480234 0) p2480234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h3 h22 h28 h29 h44 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480234 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u86 Z909 86),(R u101 Z1934 101),(R u86 Z2783 86)⟩,⟨⟨(R u7 Z343 7),Z4071,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1145 7),(R u60 (R u44 Z2233 44) 60),(R u57 Z2923 57)⟩,⟨Z531,(R (R Z1340 u94 94) u122 122),Z2392,(R (R Z3233 u64 64) u191 191)⟩,⟨Z758,Z1650,(R Z2616 u179 179),Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,Z2051,Z2807⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1189,(R u101 Z2310 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z580,Z1422,(R u44 Z2436 44),Z3294⟩,⟨Z795,Z1749,(R u60 Z2652 60),Z3632⟩⟩,⟨⟨⟨Z180,(R (R Z4018 u29 29) u93 93),Z180,Z180⟩,Z999,(R u121 Z2100 121),Z2845⟩,⟨⟨Z462,Z4154,Z462,Z462⟩,(R u86 Z1221 86),Z2345,(R u121 Z3040 121)⟩,⟨Z664,(R (R Z1521 u22 22) u29 29),(R u57 Z2493 57),Z3321⟩,⟨(R u65 Z840 65),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2676,Z3701⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4045,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u86 Z1053 86),(R Z2168 u122 122),Z2889⟩,⟨Z486,(R u121 Z1270 121),Z2371,Z3167⟩,⟨(R u7 Z714 7),Z1589,Z2554,Z3390⟩,⟨(R Z887 u22 22),(R Z1866 u108 108),(R u101 Z2736 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z918,(R u101 Z1939 101),Z2790⟩,⟨⟨(R u71 Z366 71),Z4077,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1158 71),(R u60 (R u44 Z2239 44) 60),(R u57 Z2928 57)⟩,⟨(R Z541 u67 67),(R (R Z1364 u28 28) u155 155),(R Z2408 u39 39),Z3240⟩,⟨Z770,(R Z1654 u94 94),Z2639,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3983 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,Z958,Z2056,Z2815⟩,⟨⟨(R u65 Z431 65),Z4139,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1201,(R u101 Z2320 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z595 u108 108),Z1428,Z2464,Z3304⟩,⟨Z799,Z1753,Z2657,Z3645⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,Z1008,Z2117,(R Z2857 u103 103)⟩,⟨⟨Z472,Z4160,Z472,Z472⟩,Z1225,Z2351,(R u57 Z3106 57)⟩,⟨(R Z673 u142 142),Z1558,(R Z2511 u33 33),Z3325⟩,⟨(R u65 Z851 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2683,Z3752⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4050 u29 29) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u86 Z1115 86),(R u44 Z2177 44),Z2899⟩,⟨Z496,Z1288,Z2375,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z725 7),(R Z1605 u93 93),(R (R Z2565 u58 58) u178 178),Z3425⟩,⟨Z894,(R Z1870 u108 108),Z2748,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z2011,(R u86 Z2794 86)⟩,⟨⟨(R u71 Z370 71),Z4107,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),Z2276,(R u121 Z2937 121)⟩,⟨(R u44 Z553 44),Z1384,Z2414,Z3258⟩,⟨Z778,(R Z1658 u94 94),Z2644,Z3548⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,(R Z969 u67 67),(R Z2060 u103 103),(R Z2830 u39 39)⟩,⟨⟨Z446,Z4143,Z446,Z446⟩,(R u86 Z1209 86),Z2332,(R u57 Z3012 57)⟩,⟨(R (R Z625 u5 5) u29 29),Z1437,(R Z2482 u108 108),(R Z3311 u124 124)⟩,⟨Z803,Z1757,(R u60 Z2661 60),Z3663⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4033,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1017,(R (R Z2142 u58 58) u170 170),Z2875⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,Z1233,Z2361,(R u57 Z3117 57)⟩,⟨Z685,Z1563,(R u121 Z2525 121),Z3352⟩,⟨Z866,(R u44 Z1827 44),Z2692,Z3757⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4058 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u86 Z1125 86),(R Z2218 u108 108),Z2907⟩,⟨Z509,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2379,(R Z3205 u122 122)⟩,⟨(R u71 Z740 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3449⟩,⟨(R u86 Z901 86),(R u101 Z1901 101),Z2758,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z943 u3 3),Z2031,(R u86 Z2798 86)⟩,⟨⟨(R u1 Z392 1),Z4112,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1174 71),(R u37 Z2291 37),(R u121 Z2941 121)⟩,⟨Z573,Z1391,Z2424,Z3262⟩,⟨Z788,Z1728,Z2648,Z3602⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3995,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2070 57),Z2837⟩,⟨⟨Z456,Z4149,Z456,Z456⟩,Z1215,Z2341,(R u121 Z3036 121)⟩,⟨(R (R Z646 u69 69) u93 93),Z1512,(R Z2486 u108 108),(R Z3316 u124 124)⟩,⟨Z811,(R Z1763 u97 97),(R u60 Z2665 60),Z3670⟩⟩,⟨⟨⟨Z284,Z4041,Z284,Z284⟩,Z1021,Z2161,(R (R Z2885 u64 64) u184 184)⟩,⟨Z482,(R u57 Z1245 57),Z2367,(R u121 Z3142 121)⟩,⟨(R Z702 u94 94),Z1584,Z2542,Z3384⟩,⟨Z879,Z1854,(R u37 Z2712 37),Z3818⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4063 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,(R u44 Z2225 44),Z2911⟩,⟨Z523,(R (R Z1336 u94 94) u122 122),Z2383,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z748 71),Z1638,(R Z2593 u122 122),Z3472⟩,⟨Z905,(R u37 Z1911 37),Z2770,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3956,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z910,(R u101 Z1936 101),Z2784⟩,⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2235 44) 60),(R u57 Z2925 57)⟩,⟨Z535,Z1341,Z2394,(R (R Z3234 u64 64) u191 191)⟩,⟨Z761,Z1651,(R Z2618 u179 179),Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,Z950,Z2053,Z2808⟩,⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1191,(R u101 Z2313 101),Z2999⟩,⟨Z584,Z1423,Z2439,Z3298⟩,⟨Z796,Z1750,Z2654,Z3635⟩⟩,⟨⟨⟨Z181,Z4019,Z181,Z181⟩,Z1001,(R u121 Z2102 121),Z2850⟩,⟨⟨Z467,Z4156,Z467,Z467⟩,(R u86 Z1222 86),Z2346,(R u121 Z3041 121)⟩,⟨Z665,(R (R Z1524 u22 22) u29 29),(R u57 Z2497 57),Z3322⟩,⟨(R u65 Z843 65),Z1799,Z2677,Z3703⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4046,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u86 Z1056 86),(R (R Z2169 u108 108) u122 122),Z2890⟩,⟨Z487,(R u121 Z1271 121),Z2372,Z3178⟩,⟨(R u7 Z719 7),Z1597,Z2560,Z3412⟩,⟨(R Z889 u22 22),Z1867,(R u101 Z2738 101),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3962,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z919,(R u101 Z1940 101),Z2791⟩,⟨⟨(R u71 Z367 71),Z4078,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1161 71),(R u60 (R u44 Z2240 44) 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z544 u67 67),(R (R Z1365 u28 28) u155 155),Z2409,Z3246⟩,⟨Z772,(R Z1655 u94 94),Z2641,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,Z2057,Z2821⟩,⟨⟨Z436,Z4140,Z436,Z436⟩,Z1202,(R u101 Z2322 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z596 u108 108),Z1431,Z2465,Z3305⟩,⟨Z800,Z1754,(R u60 Z2658 60),Z3649⟩⟩,⟨⟨⟨Z185,Z4028,Z185,Z185⟩,Z1010,Z2126,(R Z2858 u103 103)⟩,⟨⟨Z473,Z4161,Z473,Z473⟩,Z1226,Z2356,(R u57 Z3110 57)⟩,⟨(R Z675 u142 142),Z1559,(R u121 Z2516 121),Z3327⟩,⟨(R u65 Z853 65),Z1818,Z2685,Z3753⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4053 u29 29) u93 93),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u86 Z1121 86),Z2183,Z2903⟩,⟨Z499,Z1294,Z2376,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z733 71),Z1606,(R (R Z2567 u58 58) u178 178),Z3427⟩,⟨(R u86 Z895 86),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2753,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,Z2025,(R u86 Z2795 86)⟩,⟨⟨Z386,Z4108,Z386,Z386⟩,(R u71 Z1169 71),(R u37 Z2278 37),(R u121 Z2938 121)⟩,⟨(R u44 Z555 44),Z1388,Z2415,Z3259⟩,⟨Z780,Z1712,Z2645,Z3598⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,Z970,(R Z2061 u103 103),(R Z2832 u39 39)⟩,⟨⟨Z450,Z4145,Z450,Z450⟩,(R u86 Z1210 86),Z2335,(R u57 Z3013 57)⟩,⟨Z626,(R Z1442 u124 124),(R Z2483 u108 108),(R Z3312 u124 124)⟩,⟨Z804,Z1758,(R u60 Z2662 60),Z3665⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4034 u29 29) u93 93),(R Z189 u67 67),(R Z189 u67 67)⟩,Z1018,Z2148,(R (R Z2880 u64 64) u184 184)⟩,⟨Z479,Z1235,Z2362,(R u121 Z3132 121)⟩,⟨Z696,Z1572,(R u121 Z2529 121),Z3353⟩,⟨Z868,(R Z1841 u164 164),(R Z2698 u124 124),Z3769⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z4059 u29 29) u93 93),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R u86 Z1126 86) u94 94),(R Z2219 u108 108),Z2908⟩,⟨Z512,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2380,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z742 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3469⟩,⟨(R u86 Z902 86),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2764,(R (R Z3944 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3974,(R Z61 u130 130),(R Z61 u130 130)⟩,Z944,(R Z2033 u39 39),(R u86 Z2799 86)⟩,⟨⟨(R u1 Z396 1),Z4113,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1175 71),(R Z2299 u173 173),(R u121 Z2942 121)⟩,⟨Z575,Z1392,(R Z2432 u103 103),Z3263⟩,⟨Z790,Z1729,(R u60 Z2649 60),Z3603⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3997,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z994 u28 28) u148 148),(R Z2086 u33 33),Z2839⟩,⟨⟨Z457,Z4151,Z457,Z457⟩,Z1217,Z2342,(R u121 Z3037 121)⟩,⟨(R (R Z651 u69 69) u93 93),Z1513,(R Z2487 u108 108),Z3317⟩,⟨(R u1 Z814 1),Z1765,Z2666,Z3690⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4042,(R u86 Z285 86),(R u86 Z285 86)⟩,Z1022,(R (R Z2164 u108 108) u122 122),Z2886⟩,⟨Z483,(R u57 Z1250 57),Z2368,(R u121 Z3143 121)⟩,⟨(R Z704 u94 94),Z1585,Z2547,Z3385⟩,⟨Z880,Z1857,(R Z2722 u181 181),Z3820⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4064 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R u60 (R u44 Z2226 44) 60),(R u57 Z2919 57)⟩,⟨Z525,(R (R Z1337 u94 94) u122 122),Z2385,Z3211⟩,⟨(R u71 Z749 71),Z1639,Z2594,Z3475⟩,⟨Z906,(R u37 Z1913 37),(R Z2776 u22 22),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,Z914,(R u101 Z1937 101),(R u86 Z2786 86)⟩,⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),(R u44 Z2236 44),(R u57 Z2926 57)⟩,⟨Z538,(R (R Z1362 u28 28) u155 155),Z2401,(R (R Z3235 u64 64) u191 191)⟩,⟨Z764,Z1652,(R Z2619 u179 179),Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,Z952,Z2054,Z2811⟩,⟨⟨(R u65 Z427 65),Z4136,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1199,(R u101 Z2316 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z593,Z1425,(R (R Z2459 u64 64) u176 176),Z3299⟩,⟨Z797,Z1751,(R u60 Z2655 60),Z3641⟩⟩,⟨⟨⟨Z182,Z4022,Z182,Z182⟩,Z1002,(R u121 Z2106 121),(R Z2855 u103 103)⟩,⟨⟨Z469,Z4157,Z469,Z469⟩,(R u86 Z1223 86),Z2348,(R u60 (R u44 Z3060 44) 60)⟩,⟨Z668,(R (R Z1525 u22 22) u29 29),(R u57 Z2499 57),Z3323⟩,⟨(R u65 Z845 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2679,Z3746⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4048,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1062,Z2170,Z2891⟩,⟨Z491,(R u121 Z1276 121),Z2373,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z722 7),Z1598,(R (R Z2562 u58 58) u178 178),Z3420⟩,⟨(R u86 Z891 86),(R Z1868 u108 108),(R u101 Z2740 101),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3963,Z35,Z35⟩,Z922,(R u101 Z1941 101),(R u86 Z2792 86)⟩,⟨⟨(R u71 Z368 71),Z4105,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R u60 (R u44 Z2242 44) 60),(R u121 Z2935 121)⟩,⟨(R Z545 u67 67),(R (R Z1366 u28 28) u155 155),Z2411,Z3253⟩,⟨Z774,(R Z1656 u94 94),Z2642,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z964 u67 67),(R Z2058 u103 103),Z2824⟩,⟨⟨Z440,Z4141,Z440,Z440⟩,(R Z1203 u22 22),Z2325,(R u57 Z3010 57)⟩,⟨(R Z597 u108 108),Z1432,Z2470,Z3306⟩,⟨Z801,Z1755,Z2659,Z3651⟩⟩,⟨⟨⟨Z186,Z4030,Z186,Z186⟩,Z1015,(R u44 Z2130 44),Z2859⟩,⟨⟨Z476,Z4163,Z476,Z476⟩,Z1227,Z2358,(R u57 Z3111 57)⟩,⟨(R Z676 u142 142),Z1560,(R u121 Z2519 121),Z3328⟩,⟨Z859,Z1822,Z2686,Z3754⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4056 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u86 Z1123 86) u94 94),Z2188,Z2904⟩,⟨Z503,Z1296,Z2377,Z3186⟩,⟨(R u71 Z736 71),Z1608,Z2579,Z3430⟩,⟨(R u86 Z897 86),(R u101 Z1891 101),Z2754,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z938 u3 3),Z2028,Z2796⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,(R u71 Z1171 71),(R u37 Z2281 37),(R u121 Z2939 121)⟩,⟨(R u44 Z559 44),Z1389,Z2418,Z3260⟩,⟨Z785,Z1724,Z2646,Z3599⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,Z971,Z2064,Z2833⟩,⟨⟨Z452,Z4146,Z452,Z452⟩,(R u86 Z1212 86),Z2336,(R u57 Z3014 57)⟩,⟨Z629,(R Z1444 u124 124),(R Z2484 u108 108),(R Z3313 u124 124)⟩,⟨Z805,(R Z1760 u97 97),Z2663,Z3666⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4035,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1019,Z2150,(R (R Z2881 u64 64) u184 184)⟩,⟨Z480,(R u57 Z1239 57),Z2365,(R u121 Z3136 121)⟩,⟨(R Z699 u94 94),(R Z1577 u29 29),(R u121 Z2532 121),Z3359⟩,⟨Z873,Z1848,Z2700,Z3774⟩⟩,⟨⟨⟨Z334,(R (R Z4060 u29 29) u93 93),Z334,Z334⟩,(R (R u86 Z1127 86) u94 94),(R Z2220 u108 108),Z2909⟩,⟨(R Z515 u3 3),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2381,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u71 Z745 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3470⟩,⟨(R u86 Z903 86),(R u37 Z1908 37),Z2765,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,Z2048,Z2800⟩,⟨⟨(R u1 Z402 1),Z4132,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1182,(R u101 Z2304 101),(R u121 Z2943 121)⟩,⟨Z577,Z1393,(R Z2434 u103 103),Z3292⟩,⟨Z791,Z1732,Z2650,Z3610⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3998,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2093 121),Z2841⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,(R u86 Z1219 86),Z2343,(R u121 Z3038 121)⟩,⟨Z652,Z1516,Z2488,Z3318⟩,⟨(R u1 Z817 1),Z1773,(R u60 Z2667 60),Z3691⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4043,(R u86 Z287 86),(R u86 Z287 86)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R (R Z2166 u108 108) u122 122),Z2887⟩,⟨Z484,(R u57 Z1251 57),Z2369,Z3158⟩,⟨(R u7 Z710 7),Z1586,Z2548,Z3386⟩,⟨Z884,Z1863,(R u101 Z2729 101),Z3821⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4067,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1137 7),(R u60 (R u44 Z2229 44) 60),(R u57 Z2920 57)⟩,⟨Z526,(R Z1338 u122 122),Z2388,Z3225⟩,⟨(R u71 Z751 71),Z1641,Z2607,Z3488⟩,⟨(R u86 Z907 86),(R u101 Z1932 101),Z2780,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u101 Z1938 101),(R u86 Z2788 86)⟩,⟨⟨(R u71 Z365 71),Z4074,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R u60 (R u44 Z2237 44) 60),(R u57 Z2927 57)⟩,⟨(R Z540 u67 67),(R (R Z1363 u28 28) u155 155),(R Z2404 u39 39),(R (R Z3236 u64 64) u191 191)⟩,⟨Z768,(R Z1653 u94 94),Z2627,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,Z2055,Z2813⟩,⟨⟨(R u65 Z430 65),Z4138,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1200,(R u101 Z2317 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z594 u108 108),Z1426,Z2463,Z3300⟩,⟨Z798,Z1752,(R u60 Z2656 60),Z3644⟩⟩,⟨⟨⟨Z183,Z4025,Z183,Z183⟩,Z1004,(R u121 Z2109 121),(R Z2856 u103 103)⟩,⟨⟨Z470,Z4158,Z470,Z470⟩,(R u86 Z1224 86),Z2349,Z3105⟩,⟨Z671,Z1553,(R u57 Z2503 57),Z3324⟩,⟨(R u65 Z849 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2680,Z3750⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4049,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1075 u69 69) u93 93),(R u44 Z2175 44),Z2892⟩,⟨Z493,(R u121 Z1277 121),Z2374,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),(R Z1603 u93 93),(R (R Z2563 u58 58) u178 178),Z3424⟩,⟨Z892,(R Z1869 u108 108),(R u101 Z2742 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3964 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,Z1957,Z2793⟩,⟨⟨(R u71 Z369 71),Z4106,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R u60 (R u44 Z2243 44) 60),(R u121 Z2936 121)⟩,⟨Z546,Z1375,Z2412,Z3257⟩,⟨Z775,Z1657,Z2643,Z3547⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,(R Z966 u67 67),(R Z2059 u103 103),(R Z2829 u39 39)⟩,⟨⟨Z443,Z4142,Z443,Z443⟩,(R Z1205 u22 22),Z2329,(R u57 Z3011 57)⟩,⟨(R Z598 u108 108),Z1434,Z2475,Z3310⟩,⟨Z802,Z1756,Z2660,Z3661⟩⟩,⟨⟨⟨Z187,Z4032,Z187,Z187⟩,Z1016,Z2135,Z2863⟩,⟨⟨Z477,Z4164,Z477,Z477⟩,Z1228,Z2359,(R u57 Z3116 57)⟩,⟨(R Z678 u142 142),Z1562,(R u121 Z2523 121),Z3351⟩,⟨Z864,Z1825,Z2689,Z3756⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4057 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u86 Z1124 86) u94 94),(R Z2217 u108 108),Z2906⟩,⟨Z505,Z1305,Z2378,Z3198⟩,⟨(R u71 Z739 71),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3445⟩,⟨Z899,(R u101 Z1892 101),Z2755,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z940 u3 3),Z2030,(R u86 Z2797 86)⟩,⟨⟨(R u1 Z389 1),Z4110,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),(R u37 Z2285 37),(R u121 Z2940 121)⟩,⟨(R (R Z567 u28 28) u140 140),Z1390,Z2420,Z3261⟩,⟨Z787,Z1726,Z2647,Z3601⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,Z982,(R u57 Z2067 57),Z2834⟩,⟨⟨Z454,Z4147,Z454,Z454⟩,Z1213,Z2339,(R u57 Z3015 57)⟩,⟨Z632,(R Z1445 u124 124),Z2485,(R Z3315 u124 124)⟩,⟨Z808,(R Z1761 u97 97),(R u60 Z2664 60),Z3668⟩⟩,⟨⟨⟨Z247,Z4038,Z247,Z247⟩,Z1020,Z2152,(R (R Z2884 u64 64) u184 184)⟩,⟨Z481,(R u57 Z1244 57),Z2366,(R u121 Z3137 121)⟩,⟨(R Z701 u94 94),(R Z1579 u29 29),Z2541,Z3382⟩,⟨Z878,Z1851,(R u37 Z2703 37),Z3816⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4061 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u86 Z1128 86) u94 94),(R Z2221 u108 108),Z2910⟩,⟨Z522,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z746 71),Z1637,(R Z2592 u122 122),Z3471⟩,⟨Z904,(R u37 Z1910 37),Z2767,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,Z2050,Z2806⟩,⟨⟨(R u65 Z415 65),Z4133,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1187,(R u101 Z2307 101),(R u121 Z2944 121)⟩,⟨Z578,Z1421,Z2435,Z3293⟩,⟨Z794,(R Z1734 u33 33),Z2651,Z3613⟩⟩,⟨⟨⟨Z179,Z4017,Z179,Z179⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2096 121),Z2843⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,(R u86 Z1220 86),Z2344,(R u121 Z3039 121)⟩,⟨Z658,Z1519,(R u57 Z2490 57),Z3319⟩,⟨(R Z833 u145 145),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2674,Z3696⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4044,(R u86 Z290 86),(R u86 Z290 86)⟩,(R u86 Z1050 86),(R (R Z2167 u108 108) u122 122),Z2888⟩,⟨Z485,(R u121 Z1265 121),Z2370,Z3166⟩,⟨(R u7 Z713 7),Z1588,Z2551,Z3388⟩,⟨(R Z885 u22 22),(R Z1865 u108 108),(R u101 Z2732 101),Z3823⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4070,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),(R u60 (R u44 Z2231 44) 60),(R u57 Z2922 57)⟩,⟨Z529,(R (R Z1339 u94 94) u122 122),Z2389,(R (R Z3232 u64 64) u191 191)⟩,⟨Z754,Z1642,(R Z2615 u179 179),Z3489⟩,⟨(R u86 Z908 86),(R u101 Z1933 101),Z2781,Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480234 ok2480234)
