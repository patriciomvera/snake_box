import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2470949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565599039546) (lf 57349) (lf 57349)) (lf 129205167038635) (lf 14765670548) (lf 1153060608667254972)) (node (node (lf 14027202705) (lf 16913129596) (lf 14027202705) (lf 14027202705)) (lf 3691405331) (lf 140202833862815) (lf 3375413)) (node (lf 102814874558611) (lf 106115557138589) (lf 57731273498697) (lf 3539321)) (node (lf 1335331) (lf 13758931077) (lf 132507192107185) (lf 125354526933016))) (node (node (node (lf 10000343173) (lf 12885549120) (lf 10000343173) (lf 10000343173)) (lf 6936768500368374268044) (lf 712777) (lf 141304359002337)) (node (node (lf 29138736029715) (lf 138553766936676) (lf 29138736029715) (lf 29138736029715)) (lf 169328347742228) (lf 1013431976714698912) (lf 3408193)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 16040943843) (lf 10201653272)) (node (lf 55528894341157) (lf 1794253) (lf 2056439) (lf 125354795368476))) (node (node (node (lf 9739988966106397196292) (lf 15033172035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745452199) (lf 14967070875) (lf 3252619)) (node (lf 1237015) (lf 1499289) (lf 59930162520101) (lf 3244381)) (node (lf 12819112095) (lf 105015911309471) (lf 130307900350637) (lf 589831)) (node (lf 15369281669) (lf 15906480325) (lf 16577650871) (lf 16107536428))) (node (node (node (lf 1433745) (lf 15301640264) (lf 1433745) (lf 1433745)) (lf 11879686289) (lf 16980386013) (lf 3178773)) (node (lf 1253401) (lf 9224227824150620029098) (lf 1892455) (lf 3342701)) (node (lf 53330676293657) (lf 12953559201) (lf 69826438291503) (lf 16912539772)) (node (lf 8486322024707295297670) (lf 123709085556881) (lf 16846119099) (lf 138550545711156)))) (node (node (node (node (lf 1335429) (lf 12482895930) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 1761367) (lf 1720444884831944766)) (node (node (lf 1812111379) (lf 125358687682646) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 9371954918371161129118) (lf 3506485)) (node (lf 120409073868947) (lf 139101174472861) (lf 15638257893) (lf 3391869)) (node (lf 2886000675) (lf 56630687899719) (lf 141303419314385) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 8707709974640019669132) (lf 794649) (lf 141304358772929)) (node (node (lf 29139004465157) (lf 139653412798566) (lf 29139004465157) (lf 29139004465157)) (lf 1396149973036711974) (lf 1153045214430625952) (lf 3178821)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 9224444023324234498218) (lf 12080021511)) (node (lf 10773348923200854310916) (lf 1794243) (lf 2056419) (lf 139648446742556))) (node (node (node (lf 684626317392527492) (lf 15435874371) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040583343) (lf 68725718605853) (lf 3326211)) (node (lf 47832447049751) (lf 1581209) (lf 13134568226422340206660) (lf 3318163)) (node (lf 14966579355) (lf 140200551833775) (lf 132507057823917) (lf 1695879)) (node (lf 1368103) (lf 15906480269) (lf 8389615723) (lf 102266661453876))) (node (node (node (lf 1695919) (lf 17046683720) (lf 1695919) (lf 1695919)) (lf 132503030833297) (lf 14832738461) (lf 3277079)) (node (lf 88520954929301) (lf 9224227823600260169882) (lf 13208364209916567371814) (lf 3342703)) (node (lf 123705863954589) (lf 581699) (lf 140203907735787) (lf 94568200896536)) (node (lf 1368201) (lf 1080978823360118928) (lf 1711436586065690716) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (lf 26941055131685) (lf 122609976533143) (lf 140203773386943)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 12550824099) (lf 6510338081) (lf 3424567)) (node (lf 18143888236565) (lf 139100905906333) (lf 7449976939) (lf 3506557)) (node (lf 12013854883) (lf 1035941177349128326) (lf 8892402629997261095088) (lf 102265050841116))) (node (node (node (lf 73735) (lf 139650862661696) (lf 73735) (lf 73735)) (lf 4228259887) (lf 6241869907) (lf 141303419248833)) (node (lf 12147925139) (lf 12282388631) (lf 7181492323) (lf 3490121)) (node (lf 2214846487) (lf 69823216705583) (lf 68726792429645) (lf 12482723847)) (node (lf 99517413499043) (lf 6241755205) (lf 1859763) (lf 105564659515436))) (node (node (node (lf 95118293049477) (lf 16912449603) (lf 95118293049477) (lf 95118293049477)) (lf 1369121227842879504) (lf 12839366271999406604316) (lf 3482023)) (node (lf 118207768879251) (lf 11585104749883086422042) (lf 13134568226422339960868) (lf 3539297)) (node (lf 1318945) (lf 9371806279240076607646) (lf 139104127590605) (lf 15033491552)) (node (lf 10847144907794593103878) (lf 778319) (lf 17114833147) (lf 12080185396))) (node (node (node (lf 3288473609) (lf 15034081376) (lf 3288473609) (lf 3288473609)) (lf 132504104607889) (lf 1826911) (lf 3178789)) (node (lf 10268876937) (lf 139101174472891) (lf 9076870068535266394310) (lf 3424627)) (node (lf 106113677893785) (lf 1630403) (lf 140203907735727) (lf 105563317338136)) (node (lf 1400875) (lf 1728659) (lf 208915598770268) (lf 13893025846)))) (node (node (node (node (lf 1089541) (lf 139650460008506) (lf 1089541) (lf 1089541)) (lf 130304007577771) (lf 1108003719927611542) (lf 9445881521099197104318)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 141302345490653) (lf 3440955)) (node (lf 10478164982626875768844) (lf 9298023808193998979228) (lf 16040960235) (lf 3408255)) (node (lf 1351717) (lf 876635) (lf 1007715) (lf 10469572636))) (node (node (node (lf 1122439) (lf 1597519) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 14832853203) (lf 3162371)) (node (lf 10537312389) (lf 1499317) (lf 15772475619) (lf 3260747)) (node (lf 6375596055) (lf 140200686117047) (lf 132507057873125) (lf 548871)) (node (lf 11611185285) (lf 14832771277) (lf 17114783959) (lf 117659287601196))) (node (node (node (lf 918828891648401540) (lf 647240) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460911) (lf 16980353243) (lf 3211535)) (node (lf 118209782210711) (lf 105015911276699) (lf 1062977070778040484) (lf 3539301)) (node (lf 35736342732825) (lf 175926223028256) (lf 8855504637150434525356) (lf 15436144742)) (node (lf 15503646887) (lf 1827023) (lf 17114816747) (lf 123157382692916))) (node (node (node (lf 10805715085) (lf 15436734566) (lf 10805715085) (lf 10805715085)) (lf 3557187619) (lf 140202833862875) (lf 3309863)) (node (lf 50031738707987) (lf 103916399599773) (lf 9076870068535266164902) (lf 3424633)) (node (lf 123705863905425) (lf 55530505183301) (lf 8855513644349823500462) (lf 10201194520)) (node (lf 10994736874783114616866) (lf 14832787653) (lf 1153060609606910172) (lf 126456051843126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482797626) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 14094467220) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 17046683727) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 140202699612375) (lf 3391797)) (node (lf 120409073885339) (lf 139101174472885) (lf 7047274569) (lf 3187075)) (node (lf 2617548835) (lf 15369543813) (lf 132507057856721) (lf 126454038577176))) (node (node (node (lf 10000375941) (lf 13893107776) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488486564) (lf 5839069209) (lf 141304359002305)) (node (node (lf 29139004465171) (lf 139653278580836) (lf 29139004465171) (lf 29139004465171)) (lf 12685058213) (lf 1153045214564941984) (lf 3440961)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 16846282987) (lf 10469212167)) (node (lf 55528357404677) (lf 1925325) (lf 2023651) (lf 126454307012636))) (node (node (node (lf 9731907717) (lf 15033983072) (lf 9731907717) (lf 9731907717)) (lf 12819226795) (lf 9224371956933029675162) (lf 3260675)) (node (lf 30238247673875) (lf 1581237) (lf 55531981545509) (lf 3277149)) (node (lf 14966595743) (lf 140200551866551) (lf 139104127639725) (lf 1105992)) (node (lf 125906229502117) (lf 13758931085) (lf 3080296) (lf 138550008840236))) (node (node (node (lf 1695889) (lf 15435874376) (lf 1695889) (lf 1695889)) (lf 16174686381) (lf 15101304989) (lf 3227925)) (node (lf 1677910037) (lf 9224227824150620029082) (lf 61029942616103) (lf 3211631)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 13503516619794991923246) (lf 17046683655)) (node (lf 11879637157) (lf 132505178579089) (lf 9372081034554964132026) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 13893058618) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 6376054807) (lf 1720444884026638398)) (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 12550856883) (lf 9371950412022486253726) (lf 3522869)) (node (lf 981871590655615122) (lf 103915996946589) (lf 16175145191) (lf 3416479)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 141303419314353) (lf 94568469331996))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 598041) (lf 141304224686305)) (node (node (lf 10182728842672787832836) (lf 16913399932) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1396149973036711958) (lf 1859683) (lf 3227973)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 1941613) (lf 12080701492)) (node (lf 11611185315) (lf 1925315) (lf 2056403) (lf 98967589650476))) (node (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 68725987057741) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 1531963) (lf 13134568226422340206628) (lf 3342687)) (node (lf 12819095703) (lf 140200551833759) (lf 139104396091597) (lf 14362001415)) (node (lf 56628540137507) (lf 8707854109071898083468) (lf 8389615707) (lf 105565196386356))) (node (node (node (lf 927837191354318982) (lf 14362001487) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460881) (lf 16980353181) (lf 3326235)) (node (lf 10268893321) (lf 106115557187765) (lf 13208337187768711561254) (lf 3482023)) (node (lf 123705863954585) (lf 680003) (lf 132507192090799) (lf 98966247473176)) (node (lf 1908903) (lf 12470404365078690807826) (lf 208915598884972) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (lf 59926672416811) (lf 1108007568553951430) (lf 9445881521099734106334)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 6510321697) (lf 3522871)) (node (lf 51129505521691) (lf 7084401006900703232156) (lf 7315742819) (lf 3539325)) (node (lf 12013887651) (lf 4899528773) (lf 9445818464107209818288) (lf 105563585773596))) (node (node (node (lf 188423) (lf 589891) (lf 188423) (lf 188423)) (lf 7449485359) (lf 8255152219) (lf 1157564759124345024)) (node (lf 10537345173) (lf 105015642841239) (lf 15504023779) (lf 3162443)) (node (lf 4228128799) (lf 106115691405487) (lf 68726792429613) (lf 12483354682)) (node (lf 125905692565667) (lf 7315497029) (lf 1728691) (lf 13087637548))) (node (node (node (lf 112711552835717) (lf 16913031292) (lf 112711552835717) (lf 112711552835717)) (lf 11879702701) (lf 12839492372788972978204) (lf 3547567)) (node (lf 118208171548823) (lf 105016045559979) (lf 130307497681093) (lf 3391845)) (node (lf 35736342749213) (lf 1581121) (lf 139104127590573) (lf 15301640199)) (node (lf 11745419427) (lf 909391) (lf 16980599019) (lf 12080242740))) (node (node (node (lf 3288604689) (lf 15301640271) (lf 3288604689) (lf 3288604689)) (lf 1466419) (lf 105784551419033653416149022) (lf 3309861)) (node (lf 720660063086346376) (lf 103916399665325) (lf 9076870068535266394278) (lf 3252619)) (node (lf 123705863938201) (lf 1728707) (lf 140203773485287) (lf 10201096216)) (node (lf 32438747504683) (lf 14698602707) (lf 141304224768221) (lf 117659958689846)))) (node (node (node (node (lf 2483200005) (lf 12885450816) (lf 2483200005) (lf 2483200005)) (lf 130303739125925) (lf 1108007568553853078) (lf 9445881518900173848766)) (node (node (lf 12013756563) (lf 139653010145376) (lf 12013756563) (lf 12013756563)) (lf 169328347856932) (lf 141302345474257) (lf 3522875)) (node (lf 86322065875085) (lf 1564735) (lf 15906726115) (lf 3441023)) (node (lf 29140078338083) (lf 12175328519692063703106) (lf 1007667) (lf 13892812828))) (node (node (node (lf 1237127) (lf 1695939) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 16846135515) (lf 3187075)) (node (lf 12147990677) (lf 12282405017) (lf 15504007331) (lf 3342667)) (node (lf 6375858207) (lf 140200686117039) (lf 139104396091627) (lf 1597447)) (node (lf 15369347237) (lf 15906513101) (lf 17114783927) (lf 123156845821996))) (node (node (node (lf 139271) (lf 1695816) (lf 139271) (lf 139271)) (lf 16174686383) (lf 14832853149) (lf 3244303)) (node (lf 6715326495144419672198) (lf 105015911211163) (lf 1044961022799544484) (lf 3359079)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 9298240007368015970476) (lf 1966087)) (node (lf 127005338427555) (lf 1958095) (lf 17114816731) (lf 125356405981236))) (node (node (node (lf 14026940557) (lf 1966159) (lf 14026940557) (lf 14026940557)) (lf 3557187603) (lf 123710025195679) (lf 3309867)) (node (lf 10404368998033204142098) (lf 139100906021037) (lf 9076870067985174806694) (lf 3449251)) (node (lf 123708011454609) (lf 55530236715013) (lf 9372022478413690945710) (lf 13892780056)) (node (lf 96218878664867) (lf 14832787605) (lf 1153060609606910140) (lf 16107618358))))) (node (node (node (node (node (lf 1106053) (lf 13087752250) (lf 1106053) (lf 1106053)) (lf 129205167022243) (lf 120960373522580) (lf 1720444884832075870)) (node (node (lf 1204243) (lf 17047347326) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 140202699579551) (lf 3424565)) (node (lf 102815008776339) (lf 106115557073053) (lf 7047258185) (lf 3219847)) (node (lf 2885984291) (lf 1026932878448541828) (lf 141303419347153) (lf 16107372568))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 712729) (lf 141304358904033)) (node (node (lf 29139004497941) (lf 16108011622) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 9445746397716005126304) (lf 3522881)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 16040943787) (lf 10470088732)) (node (lf 55528894275589) (lf 1794255) (lf 2023635) (lf 16107405340))) (node (node (node (lf 10268778629) (lf 15301640259) (lf 10268778629) (lf 10268778629)) (lf 16040452267) (lf 1810525) (lf 3285391)) (node (lf 30238650343447) (lf 12953493657) (lf 59930430971941) (lf 3211615)) (node (lf 10671579287) (lf 140200551866543) (lf 139104396091621) (lf 1695751)) (node (lf 125905692565637) (lf 15906611405) (lf 2056315) (lf 139649520484396))) (node (node (node (lf 1302663) (lf 1966152) (lf 1302663) (lf 1302663)) (lf 106114751766673) (lf 139103322218701) (lf 3211543)) (node (lf 2214797335) (lf 9224227824150619963546) (lf 61029808365607) (lf 3244399)) (node (lf 87046200935750735069642768) (lf 1597507) (lf 13503584176538449985582) (lf 17046757502)) (node (lf 1368229) (lf 132506252353681) (lf 2072701) (lf 102266795671606)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 52232641470487) (lf 141304358985967)) (node (node (lf 5570207763) (lf 16107880534) (lf 5570207763) (lf 5570207763)) (lf 12282388643) (lf 1843297) (lf 3359031)) (node (lf 981886983952621714) (lf 139100905971885) (lf 16175145189) (lf 3441021)) (node (lf 11476967587) (lf 98531217821735768159698950) (lf 9445818464107210014928) (lf 98966515908636))) (node (node (node (lf 7231862348606289805445) (lf 16107700288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719403) (lf 1794139) (lf 141304224686273)) (node (node (lf 10268876947) (lf 17047617662) (lf 10268876947) (lf 10268876947)) (lf 1396146124410372118) (lf 6913040483) (lf 3211591)) (node (lf 1302559) (lf 69823350956063) (lf 68726792478821) (lf 12214255623)) (node (lf 12148056227) (lf 1925339) (lf 2056371) (lf 100067101294636))) (node (node (node (lf 95118293082253) (lf 1966147) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 68725987057693) (lf 3416479)) (node (lf 87421443301523) (lf 11585104751532957909034) (lf 13134550210374361710628) (lf 3490145)) (node (lf 14966579351) (lf 7084410014100092207262) (lf 139104396091565) (lf 14362402902)) (node (lf 56628540203047) (lf 1695823) (lf 8389615675) (lf 12080144436))) (node (node (node (lf 1187857) (lf 14362992726) (lf 1187857) (lf 1187857)) (lf 16174817457) (lf 139103053652125) (lf 3522845)) (node (lf 88520954912905) (lf 106115557187757) (lf 128108608413863) (lf 3359091)) (node (lf 123708011454623) (lf 811075) (lf 140203907735783) (lf 100065759117336)) (node (lf 1908913) (lf 1761491) (lf 208915598884956) (lf 12214403126)))) (node (node (node (node (lf 1597603) (lf 16107651130) (lf 1597603) (lf 1597603)) (lf 59926403964965) (lf 999917328870719638) (lf 9445881521099734106302)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 12986944728738600452128) (lf 3359035)) (node (lf 51129505521685) (lf 9298023808194401697948) (lf 7315742763) (lf 3359103)) (node (lf 15235113123) (lf 5436416069) (lf 9445818464106941382832) (lf 10469531676))) (node (node (node (lf 319495) (lf 1597512) (lf 319495) (lf 319495)) (lf 3154468903) (lf 6241869851) (lf 1157564759124213952)) (node (lf 10268876933) (lf 9076653868811560468630) (lf 15772459235) (lf 3195211)) (node (lf 6375612447) (lf 106115691405471) (lf 68726792233005) (lf 12885426183)) (node (lf 125906229436579) (lf 7315628109) (lf 1126035161941164210) (lf 11543314476))) (node (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 15101305051) (lf 3211529)) (node (lf 118209782161559) (lf 103916399648939) (lf 130307497435301) (lf 3424613)) (node (lf 35736342749209) (lf 35738356162593) (lf 130307497500845) (lf 15301927012)) (node (lf 15503515811) (lf 1712335) (lf 16980599003) (lf 13893009460))) (node (node (node (lf 5436219409) (lf 15302516836) (lf 5436219409) (lf 5436219409)) (lf 3691421747) (lf 105785658223678075989245982) (lf 3211559)) (node (lf 1269787) (lf 103916399665309) (lf 8781695141208057757862) (lf 3375481)) (node (lf 123705863938193) (lf 1859779) (lf 140203773485231) (lf 13087473688)) (node (lf 32438613270563) (lf 14430134419) (lf 139105067180253) (lf 123157516910646)))) (node (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (lf 130304812884139) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 169328347856916) (lf 123709890896033) (lf 3350935)) (node (lf 121506572230805) (lf 35738356244535) (lf 16846266603) (lf 3539327)) (node (lf 55528894275619) (lf 1695949) (lf 811059) (lf 117658213859356))) (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 14832853147) (lf 3195139)) (node (lf 12147925125) (lf 1581239) (lf 15772442787) (lf 3162451)) (node (lf 10805829787) (lf 140200686117023) (lf 132507057873069) (lf 1105987)) (node (lf 12148056197) (lf 14027432077) (lf 16577781975) (lf 125355869110316))) (node (node (node (lf 9961593105864873607174) (lf 14362001480) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 139103053766813) (lf 3293455)) (node (lf 7896026205551489900678) (lf 102816351084699) (lf 1062975421309026468) (lf 3178861)) (node (lf 53330676293661) (lf 175926222913568) (lf 9298226494919463764140) (lf 1966215)) (node (lf 127005875298467) (lf 1712209) (lf 17114816699) (lf 126455917625396))) (node (node (node (lf 11879587985) (lf 1966287) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 140202833862871) (lf 3178801)) (node (lf 10404369013426501148690) (lf 139100906021021) (lf 1908841) (lf 3473785)) (node (lf 7084274890716363292816) (lf 11953832472922519257092) (lf 141303419363565) (lf 117657945423896)) (node (lf 102816082665643) (lf 14161584277) (lf 1153060609606779068) (lf 138550679928886))))) (node (node (node (node (node (lf 1204357) (lf 12482838586) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 14765555860) (lf 1720444884832075838)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 8265145767599913156766) (lf 3473717)) (node (lf 120409073901723) (lf 139101174472877) (lf 132506789404901) (lf 3375485)) (node (lf 6644080675) (lf 1630279) (lf 141303419347121) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 794697) (lf 141304358904001)) (node (node (lf 29138736029701) (lf 138553901154406) (lf 29138736029701) (lf 29138736029701)) (lf 1499191) (lf 1153045214564843680) (lf 3547567)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 16846250155) (lf 11543830572)) (node (lf 10773132750418740527108) (lf 1925327) (lf 2023603) (lf 138548935098396))) (node (node (node (lf 10268844169) (lf 15302418532) (lf 10268844169) (lf 10268844169)) (lf 12819226791) (lf 68725987057755) (lf 3293443)) (node (lf 47832447000599) (lf 1482905) (lf 59930162274341) (lf 3244383)) (node (lf 12819095707) (lf 140200551866527) (lf 132507057823949) (lf 1105999)) (node (lf 125906229436549) (lf 14832738445) (lf 8523849851) (lf 100067638165556))) (node (node (node (lf 1695903) (lf 16912449608) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 16980353229) (lf 3227927)) (node (lf 2214797333) (lf 9224218816401005428890) (lf 13208364209916567371846) (lf 3285391)) (node (lf 88521357631641) (lf 565315) (lf 132507192090855) (lf 85772107743256)) (node (lf 1450151) (lf 1008921229322190992) (lf 68727732019293) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 122609976631495) (lf 141304358756543)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 6510338141) (lf 3408183)) (node (lf 1286173) (lf 139100905971869) (lf 1925227) (lf 3473789)) (node (lf 11476983971) (lf 963883583311200390) (lf 9445818464107210014896) (lf 100066027552796))) (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 6376104027) (lf 141304224555201)) (node (node (lf 10537312403) (lf 139654889193596) (lf 10537312403) (lf 10537312403)) (lf 1396149973036613654) (lf 6778806307) (lf 3227975)) (node (lf 2214846491) (lf 69823216705591) (lf 68726792478765) (lf 12214919222)) (node (lf 15369281699) (lf 1053962173398220994) (lf 1859795) (lf 102266124582956))) (node (node (node (lf 112710479126669) (lf 1966275) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 68725718491165) (lf 3449251)) (node (lf 100615582834835) (lf 11585104751532957909018) (lf 13134568224772871192612) (lf 3514795)) (node (lf 14966841503) (lf 9371810785588483047582) (lf 132507057627309) (lf 15033171975)) (node (lf 10846928735012479320070) (lf 647239) (lf 8523833403) (lf 13087703092))) (node (node (node (lf 3288473613) (lf 15033172047) (lf 3288473613) (lf 3288473613)) (lf 16174686353) (lf 9298167940976811278492) (lf 3178785)) (node (lf 10805780629) (lf 106115557187741) (lf 131407143526599) (lf 3391859)) (node (lf 88521223381137) (lf 1614019) (lf 132507192058031) (lf 102264782405656)) (node (lf 1044931881714614408) (lf 1794259) (lf 1711436586065690716) (lf 12214460470)))) (node (node (node (node (lf 873787397950718084) (lf 138550948364346) (lf 873787397950718084) (lf 873787397950718084)) (lf 59926672416805) (lf 1108007568553951382) (lf 9445881521099733975230)) (node (node (lf 10403111059) (lf 16107962464) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 123710025212113) (lf 3391803)) (node (lf 10478164982626875817996) (lf 9298010295745849426076) (lf 7449960491) (lf 3383707)) (node (lf 8338730055520019054755) (lf 99135754491495030974873608) (lf 9445818463007429755056) (lf 13087506460))) (node (node (node (lf 581639) (lf 1695811) (lf 581639) (lf 581639)) (lf 7449468971) (lf 14967087323) (lf 1157564758318907584)) (node (lf 12147957909) (lf 12953510069) (lf 15369789603) (lf 3244363)) (node (lf 2080595991) (lf 140200686117051) (lf 13429720636300764741676) (lf 12886007872)) (node (lf 12148121765) (lf 14027432133) (lf 17114783975) (lf 13892943916))) (node (node (node (lf 918820095555379332) (lf 17047249022) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030849709) (lf 139103322218715) (lf 3162383)) (node (lf 118209782145171) (lf 138001394393259) (lf 1062977070778040516) (lf 3457381)) (node (lf 53330676293663) (lf 175926223028272) (lf 139104127393965) (lf 15435874311)) (node (lf 15503581351) (lf 1695943) (lf 16980598971) (lf 117659824472116))) (node (node (node (lf 9731940489) (lf 15435874383) (lf 9731940489) (lf 9731940489)) (lf 3959857203) (lf 123710025195735) (lf 3227943)) (node (lf 32437673615379) (lf 139100906021045) (lf 9076843046387410583718) (lf 3408249)) (node (lf 123708011454621) (lf 1613893) (lf 140203773452463) (lf 10201137176)) (node (lf 58827831877675) (lf 14698569875) (lf 141304224522429) (lf 125356540198966)))) (node (node (node (node (lf 4630814725) (lf 12885491776) (lf 4630814725) (lf 4630814725)) (lf 130303739076749) (lf 794711) (lf 141304359002353)) (node (node (lf 1220629) (lf 16107995236) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 1153045214564942032) (lf 3375425)) (node (lf 103914654638229) (lf 35738356244527) (lf 15906726059) (lf 10200743943)) (node (lf 29140078338053) (lf 1679555) (lf 1666398938913718322) (lf 123155772080156))) (node (node (node (lf 1630343) (lf 14362894422) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 14967070931) (lf 3227907)) (node (lf 6641530511650192507012) (lf 12953510041) (lf 1876069) (lf 3178845)) (node (lf 10805829783) (lf 105015911309487) (lf 139104127639781) (lf 1597575)) (node (lf 15369412773) (lf 14832738501) (lf 16577781943) (lf 126455380754476))) (node (node (node (lf 1302673) (lf 15033172040) (lf 1302673) (lf 1302673)) (lf 12953460909) (lf 15101305037) (lf 3326223)) (node (lf 7896026205551422750854) (lf 7010609527555859234970) (lf 1062977070777794724) (lf 3244397)) (node (lf 35736342700049) (lf 12953575601) (lf 1957999) (lf 16912449543)) (node (lf 127005875364007) (lf 132506252353741) (lf 16846250171) (lf 16107601972))) (node (node (node (lf 14027071633) (lf 16912449615) (lf 14027071633) (lf 14027071633)) (lf 3691405347) (lf 123710025162911) (lf 3326257)) (node (lf 102815008792731) (lf 106115557138605) (lf 7047274597) (lf 3506553)) (node (lf 8265006124671624773776) (lf 15369609413) (lf 132507192107217) (lf 123155503644696)) (node (lf 102815948431523) (lf 14765670596) (lf 1139548160517701820) (lf 139650191573046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22c644f84ff1149 0x22ce20f842710b9 0x22cc443842110bd 0xeae1d580169167) (w 0x218a45ac18d0412 0x89a45bc4ff03b2 0x19f245cc2f905b6 0x17412886570e06)) (q (w 0x22f6131858e9177 0x1c2c34148bf89fa 0x1bda461c6f71183 0x170c462c7090e16) (w 0x1922464c5eb118f 0x1652324c0030c96 0x17aa465c3e504de 0x193c34248cd8b9a))) (q (q (w 0x233e23085f88c9f 0xe6c31f86f30d6d 0x1841a648d18006 0x11941d748d380be) (w 0xd0c18948d588ae 0x30415548d78672 0x116423383ae91b3 0x237632986a491b7)) (q (w 0x1b5a46fc2750539 0x238e34388e18dd6 0x18fe00186410c7d 0x17431e87050cb1) (w 0x1bec35146418006 0x239e1ac88e58df2 0x1a7c346c7170d19 0x1b6a475c2a911d3)))) (q (q (q (w 0x1c2c38446db8e2e 0xd64476c6a10e13 0x115422f83ae91df 0x89c0c6820c91e3) (w 0x9dc14e48f38456 0x23de327870c91eb 0x136247cc54909b1 0x1c0247dc5490386)) (q (w 0x63c0f048fd8ca6 0x24060d0829a91ff 0x1a0c32686f70b85 0x174325865e8d07) (w 0x197e22285e88c97 0x2172481c4450be1 0xa92482c777084a 0x1bb42cf49078176))) (q (q (w 0x24260bc806a8ddb 0x242e05683f10801 0x104a486c52b0bd5 0x194c345490f87da) (w 0x8ac03d85968d17 0x1a42488c54904d2 0x11ac2ff46918df6 0x24561f684169227)) (q (w 0x245e0a2809701b5 0x2466259850909e5 0x219237cc6fb0df1 0x1bec38d491b8a1a) (w 0x247e38b8714923b 0x1062349c6530d25 0x1b3c366492187da 0xca447583568d9b))))) (q (q (q (q (w 0x248e476835c91d7 0x17f2492c4610801 0x118c200492788d6 0x24ae47482aa9253) (w 0xe6c32c87050d69 0xcbc304492d80ba 0x24c60a4810a925f 0x2182499c26d0b29)) (q (w 0x138c303491b9236 0x24de136858e926b 0x20164028733002d 0x27236ac6fb0da9) (w 0x2b400b493987e2 0x24f627e85c29277 0x24fe25684ff0999 0x25063e881bf10c1))) (q (q (w 0x1f2a4a1c4ff0b85 0x110a4a2c2c70592 0x2304350447b88f6 0x1ec413687c0928f) (w 0x97c131882c9293 0x23f42e149499292 0x16e420b46a58d4a 0x193437b894291fb)) (q (w 0x24ec201464d8da6 0x100249dc5af096e 0x1c2c369494b87de 0x96612c806a8da7) (w 0x1aa329c6530cd9 0x1aa336c23f0282 0xf2402b4335866a 0xaa24a6c2210446)))) (q (q (q (w 0x238c266494f84ea 0xce42dd861492a3 0x74e0e981ee8673 0x17b2375c6eb0e1d) (w 0x1a941ae470f8b9a 0x1936326893e92a7 0x24fe2e385330bd5 0x1bf2472c8e506b9)) (q (w 0x194636b85c30ca2 0x17e237ec56d0c29 0x22ac45685d10aa6 0x255e2e885f892ab) (w 0x25661e083bf0bf1 0x13624adc1f10a51 0x251c150495d8a8a 0x25862a984d892bf))) (q (q (w 0x1aa4b1c4b309ad 0x7fc11149658486 0xcec19e806a92cf 0x25ae48f870692d3) (w 0x174c4b6c5d5075d 0x25c62d7840092df 0x25924b9c25300d5 0x259617182e70282)) (q (w 0xccc19a413d827a 0x25d61f68400866b 0xb9a4bbc0b308d6 0x16e430b497983fe) (w 0x1514416497b88fa 0xd141a3806a92fb 0x260619f82e092ff 0xe6a038c07106b9)))))) (q (q (q (q (q (w 0x12dc26c49838d6a 0x261e2d485fe930b 0xb8a4c0c1fd1301 0x260403580ff0682) (w 0x26262cd85ec8683 0xa6a4c5c32f0555 0x166c30448e391c6 0x263e2e782cc931b)) (q (w 0x26460a484410911 0x17f429d854b12d9 0x1bec386496d8c02 0x26562e385ea9327) (w 0xa6a4cbc4ad0995 0x1acc1cd499984ee 0xf94253463b8c76 0x9c412e806a9337))) (q (q (w 0x1bf62e886fc933b 0x267e2b681d909e5 0x1e624d0c0b50805 0x12d426b49a3884e) (w 0x96c03549a58a72 0x26a63468706934f 0x1c5638a87170d01 0x26524d5c1af09b1)) (q (w 0xca41ab49ad91ee 0x11dc1f98412935f 0x159c25c84f09363 0x15a429d858c9367) (w 0xebc23b849e936b 0x165c2b3854711e2 0x34c20b49b78b2a 0x96c4dcc06b08fe)))) (q (q (q (w 0xfb42de89b704de 0x1084215879d0ece 0x13f43cd87970e4a 0x1e843d289a30f3e) (w 0x1e6428187a30a0a 0x5ac251425b8b86 0xebc478806b08ee 0x26e2478c5670ade)) (q (w 0x16f447884f303ae 0x10ac3ce876707da 0x96c1ef83e50842 0x13f43cd87970e4a) (w 0x12cc3d289a30f3e 0x140c3d185050f42 0x136a12dc5c30f32 0x105a478c1c10706))) (q (q (w 0x2b406884010932 0x15f427949b787da 0x5c0d781d509b2 0x1d9c2de88f1136e) (w 0x96c210842b0f3a 0x1e943d087a30966 0x1e7c3cc85050a06 0x1c942e184fd1346)) (q (w 0xfbc202425b8f2e 0x26e61bf83fe936f 0x2ac31c87030cc1 0x10f408546618006) (w 0x26da4dec0931377 0x230c14d49b788b2 0x25ba4dfc25b1187 0x25b64b685fb077e))))) (q (q (q (q (w 0x17aa475c27511d5 0x270e26589c18b32 0x25ae304896b0bd9 0x271601980350559) (w 0x26aa484c16b1211 0x8a24e3c4b30a12 0x17e24e4c2fb0402 0x23562d484b511aa)) (q (w 0x1ae24e5c0550455 0x1916361839b0c8a 0x1ae644d862b1159 0x1362361c37f09b9) (w 0x142426c49cd8a1a 0x27460ac8358939f 0x136235bc6b70735 0x70c15249d38a0e))) (q (q (w 0x275e31688ac93ab 0x4324ecc0d10139 0xedc1ff49db8292 0x135a4eec5ab0952) (w 0x141445688a30a96 0x22144b785a909fa 0xffa4efc5d110ae 0xdfc45149e18b56)) (q (w 0x22144b7850513be 0x10024efc5d110ae 0x2dc20049e38166 0x279e2d5840093cb) (w 0x109c44d80ef13b9 0x25bc43488db13ce 0x17442e98857110a 0x25be25684e691b7)))) (q (q (q (w 0x21a232cc65900b9 0x10ac3c449dd8856 0x174446d89e990d2 0x27ae341829c91b7) (w 0x206413b89ed813e 0x174443489df0bae 0x27724efc5d10fc6 0x277c05b87890ba2)) (q (w 0x1b5e37586d693bf 0x956132825500d5 0x1902132c0c70555 0xa6a061c0c50186) (w 0x1b5c26540c584ea 0x1bae052829c8daf 0xab24f7c46b0801 0x14ac2f849f184ea))) (q (q (w 0xa1417982a493e7 0x27de474835893eb 0x17b235dc6bb0735 0x27ee2e689f9889a) (w 0x27f62d0854b0bf1 0x27fe2db84bb0b69 0x28062db856d09e1 0x1aaa501c31b0551)) (q (w 0x18e400146ab8de6 0x171c3044a058e06 0xa7e13b829e940f 0x882504c1ff032d) (w 0x822505c1ab03fe 0x17042da4a0d8a4a 0x12cc25a857a941f 0x1a1448e86049423))))))) (q (q (q (q (q (q (w 0x11c420b491d88e2 0x264c2f64a138182 0x12cc5004a158d0a 0x75c2bb84f2942f) (w 0xf6c1ea85949433 0x27ce38689f29437 0x186630d85a10c31 0x1aa30dc84f075d)) (q (w 0x9621a4c3490696 0x16ac309425984d6 0x163424b861884d7 0x2876177878e8697) (w 0x10de21c84370825 0x105a21cc5c71429 0xc6c1704a1581a2 0x236618d88d8943f))) (q (q (w 0x28862b4853d0b25 0xbb4511c33706c5 0x289e2a78592944b 0x10f621d843d05c5) (w 0x17a24c9c9930e1d 0x16b416f4a298a56 0xb960fe82df85ca 0x106a515c5c70bd9)) (q (w 0x129a20ac4150b4a 0x185220dc3d907aa 0x17c1a84a2d8ae6 0x6ec26f435180c2) (w 0x1c0c3374a2f8a92 0x163a337c05d0cae 0x1852518c6270ada 0xb8c2d38291141a)))) (q (q (q (w 0x189c4ce80ff05be 0x177419b82ef04ba 0x28d628685969467 0x288a0c8c1910b69) (w 0x137a511c2ef1466 0xf142c94a338a92 0x15a430a43b98772 0x1a164c98684946f)) (q (w 0x264e2ef820105c1 0x16ac2944a398516 0x23dc1504a3b8b5e 0xf1c1134a3d8bda) (w 0x1c143714a3f878a 0x1ad61cd85630d6a 0xb82520c26100d5 0x7fc1704a438bbe))) (q (q (w 0x9a412b806a948b 0x1bb638b86ec948f 0x1acc38186dd0a6d 0x1c0c338439b8736) (w 0x18e600181a90c72 0x13ca359c59d0995 0x12dc0cb46dd8b52 0x25ce13089729493)) (q (w 0x1a52336c07d0cd9 0x1a9c34d46958e2e 0x1a9e29582228d37 0x187231ec63d0005) (w 0x289238bc5bb0bba 0x11f42514a4b8c4e 0x293e2818806949b 0x264248bc03b122d))))) (q (q (q (q (w 0x4744de499187b2 0x26f62e889de823b 0xe424efc2451419 0xf6c2bd439186e2) (w 0xe3e1b8838e8af7 0x122a243c3d9090d 0xdbc1c2448b87b2 0x12261ec8488870b)) (q (w 0x15e20f0c03d03c1 0x90447f457987b6 0x37601d80dc91ff 0x37a06dc03b01b5) (w 0xf541f340df8076 0xfa61ea83e887cf 0x1c5a024c0390091 0xf6c50847178686))) (q (q (w 0x32e01980ca941b 0xe321c5c0370715 0xc4020438d806e 0x1061b3837c8063) (w 0x11d21bec3d108e5 0xf4c2b1447387a2 0x158e1e9856488eb 0x7421f5c36b07d5)) (q (w 0xd40e741d1806a 0x159628288b6839f 0x260245bc27d1315 0x13fc4cb49818516) (w 0x26d630f89b49317 0x28624e4c5431391 0x99c5254a118b6e 0x23561ba88d49433)))) (q (q (q (w 0x4f249dc3751275 0xdbc4b6413d80ce 0x1ad61e986b492db 0x30a1a0c28b0681) (w 0x286451140c38066 0x190e32180029433 0x172001c6470005 0x195c02e46478cb6)) (q (w 0x17632e805c8caf 0x167a1f5c6bd07d5 0x1bc42cf465b8dde 0x197636786b08b3f) (w 0x196a34bc70b0d2d 0x1bec2cf465b8e16 0x195e38186568b3f 0x18f21f5c70307d5))) (q (q (w 0x1c144c1463d8e0a 0x1abe37986ae8d63 0x199a331c6f30cc5 0x1bcc33b46678de6) (w 0x190e37386428cef 0x172001c6c90005 0x1a74335405d8d92 0x19fe34e867e8cd7)) (q (w 0x5a1bac375002d 0xe7c00b436f86de 0xdce1b98016873f 0x5a1b2c365002d) (w 0xea400b437186e2 0x1a7639d80168753 0x5a35ec839002d 0x20d400b46c99076)))))) (q (q (q (q (q (w 0x1b9e3d980168d9f 0x5a377c857002d 0x1e5c00b46f1908e 0x1bee42580168de7) (w 0x5a381c83f002d 0x207400b47058f9e 0x1cee3f580168e17 0x5a3bac775002d)) (q (w 0x210c00b479790a6 0x5e42780168f67 0xeba009c013075d 0x541d7400b8016) (w 0xebe39f83ae802b 0xe321c5c3690715 0xf3c1c5436986d2 0xda61e783688717))) (q (q (w 0xe421c6c7490d91 0xf5c1c7439187ae 0x1b2601e88fe871f 0xdc21b2c73d06c9) (w 0xbc34e4371807e 0x1af63a386bc8d3b 0x1b3a1d7c749075d 0x1c9c37346cf8e86)) (q (w 0x1bbe3b286ee8dcf 0x1bca378c7550de1 0x1d6437d46f38e4a 0x1c0e3a687028df7) (w 0x1c2a382c72b0e09 0x1cbc39d470b8e6e 0x1c9e39087748e4b 0x1eca39bc7610f2d)))) (q (q (q (w 0x1d7400b473b8ea2 0x196032813c802f 0x286209ec2f90681 0x4c38543418c4e) (w 0x1adc29881a88e7f 0x6a6502863f0ce2 0x1aa3aec02500ad 0x1d860fe81ff071a)) (q (w 0x16cc148836f0809 0x1dd608483a88ecb 0x13d627a85a309f1 0x101227cc2750555) (w 0x16ac20147978b66 0x1f3e14882e68f67 0x112422785c90d6d 0xb7a3f5c5f10bd6))) (q (q (w 0x207619a806b01fe 0xfc406681050139 0xa4c49c409d8526 0x41c22a847a819b) (w 0x20a082c3ef0bc2 0x1774170447b8086 0xb8a41ac28b0686 0x101241cc5e10eea)) (q (w 0x18fa41dc3c50782 0x276241fc27904f6 0xa441d44843815a 0x12d42da48478526) (w 0x105c2de83909097 0x109c3bb484f882a 0x217a42bc42910a7 0x23fe42b877f0856))))) (q (q (q (q (w 0x2414210842b0ef9 0x1fb4215876c920b 0x260e20f886c9273 0x1a3a4ecc5e10885) (w 0x9d427c829d1182 0x1cec21487269433 0x292e214876c9447 0x109c4384a518fea)) (q (w 0x260c4384a5390b6 0xa4c4c980129307 0x99c31883629327 0x7fc521801494ab) (w 0x3640a484169487 0x128206cc5c10216 0x14a20a4c4a90c1e 0x1b2a52bc5730972))) (q (q (w 0x10bc1be80730c96 0xd641ab85ed026a 0x247c46e8709140e 0x171c37a87010dee) (w 0x296e0f480f294b3 0x29761f286250951 0x2104437874f0c81 0x3c607881ee94bf)) (q (w 0x298617c804d0441 0x37e0a2809701bd 0x298e00a80130de5 0x201600a80131009) (w 0x18042e985d50aae 0x4c3934a658bfa 0x543734a67802a 0x155c0054a698026)))) (q (q (q (w 0x17f430085d30baa 0xc33d81f894d7 0x19ee5358a6483f3 0x1b2a532c5af082d) (w 0x202c33d4a6d8cd6 0x29ac00a873e8cf7 0x18042ab85431046 0x1c2a39fc5fd0baa)) (q (w 0x29ae00a80130016 0x54009800b0e09 0x14ec2a585d514df 0x29c63ea86010bfa) (w 0x29a2539c0130de1 0x1f042a58a698016 0x15343004a758f6e 0x19ea53cc30714ef))) (q (q (w 0x2c402467b860e 0x29ee25684ea900b 0x5400580130e49 0x1f545374a7d8fe2) (w 0xcac196864694df 0x2a064a3835894ff 0x2a02531c00b14c5 0x29aa540c8f50646)) (q (w 0xc8c4e84a6b9046 0x174c29f85fe9507 0x2a1e1918608950b 0x1372544c55f09e5) (w 0xdb43764987930e 0xf443024a8b86d6 0x4d430443d187a6 0x154c2ff4a8d8266)))))))) (q (q (q (q (q (q (q (w 0x188e31189d6951f 0x188c418861f1059 0x18bc31688968c47 0xdcc1ba85b493af) (w 0x2a4e2a9889e9523 0x2a56186830f0f15 0x2a5e310861f112d 0xc3c3c946b98d72)) (q (w 0x5741ac4a998606 0x2a7613b82ce9537 0x1dec2e985d514cd 0x1cfe39f87b094cf) (w 0x1ec62e985d514dd 0x2a7e3d285450f41 0x2a863e085450f79 0x29ca549c54d1525))) (q (q (w 0x21d42a580150016 0x21f430d4a73913e 0x2a8e2a285510c37 0x2a962a685570c35) (w 0x2a9e535854b1059 0x17e2539caa314e5 0x2c5334aa98a8a 0x299e2ea85d30ef6)) (q (w 0x1822555c16106b1 0x1cda556c4a308e2 0x220400a800b0026 0x2ac60aa8358955f) (w 0x191a559c4b709b9 0xbfc3c54ab582be 0x191422842ff8602 0x224c31288a28c8b)))) (q (q (q (w 0xcbc3034ab7913e 0x12ec0ee84f29573 0x176430941dd8b7e 0x8cc35a4abb8ad2) (w 0xd6409782ce957b 0x1c242f6412f8642 0xfdc14485b4957f 0x1e3418287aa87ef)) (q (w 0x3ec33586ba9583 0x3ee16682cf0a2a 0x1822561c4b711f5 0x1852562c5c70652) (w 0xc043c845758aea 0x248e49185f08603 0x243a563c5af0805 0x2b2e2dc8ac988fa))) (q (q (w 0x289a566c0b713e9 0x18f2134c26907c6 0xdba13fc27f0502 0x24821f1c28d051e) (w 0x279a513c5c101aa 0x12a23d9c7b3077e 0xe12567c45f07be 0x2b4e2008ad18052)) (q (w 0x118c4f14ad587fe 0x2b5e09f80da93c7 0x2b6623881510945 0x2b6e13a83290555) (w 0x8224d3c26f134d 0x4041714add831e 0xa445224adf8526 0x2b761208adc948b))))) (q (q (q (q (w 0x2b86193815706b1 0x1ff22cfc59f0e19 0x2572571c7e50b9a 0x16cc200495d8a1a) (w 0x304238884e95cb 0x13de25984f695cf 0x2ba60d981c50755 0x17ec4b685a909ad)) (q (w 0x17542fe4aeb8a8a 0x122e0a1848a95db 0x2bbe2ea84590bf9 0x1252578c38909cd) (w 0x11642004af382ba 0x2bde25c85b495eb 0x111457cc3ed07fd 0x27961f689e495f7))) (q (q (w 0x104c0a6809101b5 0xca44774afd8832 0x14b435b4aff932a 0x1ace359829a9603) (w 0xa8414d80a7107d 0x2c0e2228400814f 0x16642644b05813e 0xc940b1892c960f)) (q (w 0x2c261ab835d15c2 0x17ac1da84470d6d 0x172c2f64b0b8bda 0x1eba587c447161b) (w 0x2cc20347af8342 0x2c4e36984c89623 0x17b258ac0bb1251 0x36a582c29d160a)))) (q (q (q (w 0x112c4964b17829a 0x24b429a82509633 0x17b42f885c90b96 0x17aa58dc6570cfa) (w 0x94458ec5c90a5e 0x2c6c223844b0d76 0xc9c32586570cfa 0x60c14d4657864a)) (q (w 0x184c0a786148cfb 0x184a58dc56d0b6e 0x17aa58fc47d0c4a 0x141c50b4b07960e) (w 0x2c8619487e4942f 0x13ca4e5c2631395 0x258a591c5670972 0x6841284b258a0e))) (q (q (w 0x2ca60ce863e964f 0x2cae14d859d0999 0x2c1a596c0a30539 0x1b4c384829b0982) (w 0x170c38086f70d16 0x27b42004b078b3a 0xfb4583881708c2 0x109c1ca880d101e)) (q (w 0x201c2ce85050842 0x2c1e2828806872b 0x1bf2597c3130bf9 0xda237ec61f0b6e) (w 0x1c21b4c3970842 0x19541b4803102b6 0x2a4261863d0d5a 0xa7414d80a3014a)))))) (q (q (q (q (q (w 0x1bfc46e868b0cba 0x201c28285c30e02 0x167425684af072a 0x1f92018c7311006) (w 0xda613a80718582 0x206429586210bf1 0x18fc1bb8a7f0992 0x27c05189e7080e)) (q (w 0xd5c2308369053a 0x1bdc46e868b0da6 0x56c3b785c30e02 0x200c404895302b2) (w 0x6940ce80310e62 0xe562828427101e 0x4542968b0d0351 0x2374384835d0fd6))) (q (q (w 0x18fc2e187010dee 0x1cc440188090146 0xe5e0d081a5033a 0xa740ac83690edd) (w 0x12be46e868b06ba 0x12bc261c7010b85 0x14141ca8817072e 0xda4215876e872b)) (q (w 0x170c380868b053a 0xab421080ca86d3 0x1a3416087e5064e 0x201c28285c30dea) (w 0x2c8440c43978ede 0x8c40e88396895f 0x8bc4a78070872f 0xd640a9815b0cb2)))) (q (q (q (w 0x1dbc33c8669072e 0xa6400186430c7a 0x23741b480a3014a 0x170c37a87010d1a) (w 0x1cc44018809072a 0x6940ce88070a0a 0x8cc11784e880e3 0x18fc41f8b2c86d3)) (q (w 0x54c0ad83690c8e 0x1b6c46e868b06b2 0xca42e186f50e02 0x289c56587e51032) (w 0x10ac406880f0ede 0x200c4048421084e 0x67428280310e62 0x28c31f4395834a))) (q (q (w 0x190e33b8646872f 0x289c56584af06ad 0x1c04406876f11ba 0x203c2e184210856) (w 0x13841c88395084e 0x201c282873300e2 0x11844c4881680e3 0xa821cac407088a)) (q (w 0xffc04f837712a2 0xddc1ca44af8802 0x1bdc3698709099a 0xa6c150809f0b86) (w 0x1c4213880f0d06 0xc601888070a0a 0x1852038c5bd121d 0x26521cac5770676))))) (q (q (q (q (w 0x1aa40204655918a 0xb24400465d940a 0x1ebc15046698062 0x1dbc05284610cf6) (w 0x18bc380868b0cd2 0x17aa018c0311002 0x684299829b0b36 0x11242278b008c5f)) (q (w 0x262431f86698bd6 0x28c054859b04f2 0x19a233dc2a10536 0x19a62cd8989107e) (w 0x1adc354c4491619 0x18fc3f585310a5a 0x694334829d0146 0xc440b867b033a))) (q (q (w 0x1c0437b868b0e12 0xc639888031012 0xc60188b070b85 0x24fa1cac5b70729) (w 0x109c40346698dae 0x101a018c031101e 0x14b42f5473386ee 0xc2c48347af8b92)) (q (w 0xebc14a8a908617 0x203600a80130016 0xf6c2dc826b0839 0x65a135c3d707b2) (w 0x2aba123c243048e 0x24ca40bc5d70bc2 0x1e6c53148c58c5a 0x24ce2e389f88f37)))) (q (q (q (w 0xdc24fcc23f1481 0x11c44b54a05851a 0x13b6276839092d7 0x1902520c2d70455) (w 0xd541668185045a 0x90c1044a6382c6 0xffc058836e9603 0x19fc35d4b078802)) (q (w 0xcac2b08606961b 0x2c860cd863e8ac3 0x2e4596c5af0809 0xefc1c24b3191e2) (w 0x2a599c4030802 0x2cc425a846908b6 0xdca598c8f10706 0x121a0d6c1ad037a))) (q (q (w 0x2cd630a8613029e 0xde61bc837b11a1 0x4a259bc7af1615 0x107259cc2f90202) (w 0x29ea20ec3f501ae 0x7542794a7b8a02 0x2441ba4b3b8976 0x2cf61ff84010052)) (q (w 0x13da1c7c03f071d 0x119c00544f78a12 0x13744c384b508b2 0x16fc27b49878706) (w 0x168c26c4b3f83b2 0x20e458082e69683 0xa4c0088007075a 0x63410448398212))))))) (q (q (q (q (q (q (w 0x132a199c33305ce 0x278a280c4ad0a02 0x4c37749e38b4a 0x52580c885002a) (w 0x17c25a1c45508be 0x27dc4a74b4591ee 0x2d1e10082e693ef 0x2c06442800b1601)) (q (w 0x49402881010ddd 0xe425a4c2f90256 0xf0c3ae4391807e 0x205e2ef88168ebb) (w 0x272276c03d09d9 0x202c402409d815a 0x29a63db8a68900b 0x295a53cc62d14f1))) (q (q (w 0x2a4c5504a578bb2 0x2a8629f8aa29527 0x2b02551c5431549 0x151459242ff85fe) (w 0x10762e0841c954b 0x29d2032c05f00c9 0xfd44214a759546 0x274e25989d29087)) (q (w 0x20e2560c5b9163d 0xa4c3b248398bc2 0x1bae13b86ea8ecb 0x290a4e5c54f1395) (w 0xbbc40e4a438522 0x19761b3865c903b 0xde258fc5af1679 0xf6c27a437986ce)))) (q (q (q (w 0xfb44924b2587ae 0x20e60068838924b 0x236c59ec4590bf1 0x2d3656384d69697) (w 0x27625a7c5af09ad 0x159c2944b518206 0x4a25a9c2010a7a 0x14f45574b558206)) (q (w 0x7245444b578a9e 0x2ccc00380da9513 0xfb44878afd029a 0x12ec0d58a0896b3) (w 0x19bc0b24b5b8522 0x151c29c8aae82cb 0x14c422585f08cdf 0x28561fa8a1496bb))) (q (q (w 0x17f25afc53b0bf5 0x152c29d8a7d08ba 0x8825b0c5d70c5a 0x23dc2f74b6383fa) (w 0x136214fc5cd053e 0x177c3e745ef8a72 0x14cc0d0829e8f9f 0x2d960598a50853f)) (q (w 0x2b7c17082050e49 0x1fd40b88a4a96cf 0x109c3f6417182ee 0x2da631887f51497) (w 0x118c528c2c914a1 0x28de2ec8a3696d7 0x2db6304823d0c09 0x18625b7c0510455))))) (q (q (q (q (w 0x14ec3004b718ad2 0x2dd6136836296e7 0x4ac02c8025080d 0xf0c2034b7796d6) (w 0x2dde5b5812b16ee 0xa825bcc63116c9 0x26b629981a1135a 0x26b45bdc2c30f8d)) (q (w 0x1cbc1a087ff013e 0x2d843004b7d8fe2 0x13725b0cb6b0c5a 0xf2410484b7031a) (w 0x8c02c83a30786 0x97407f881d024e 0x2da41b1425d933a 0x1ff45be87f704ba))) (q (q (w 0x1cbc3f8833516c2 0x9765bb87ad16d6 0x20765bb8b7916e9 0xf241de893d0b2d) (w 0x3d4093802300b2 0x230434a86f7059e 0x2dac13b88f50d02 0xc6c5bb8b79013e)) (q (w 0x25a43ff85cf06be 0x1f943f8872f103a 0x29f2011cb7b04ba 0x18045b9854b15da) (w 0x1fe212ecb6b0c5a 0x165c2b684fd132e 0xde43f643bd8b26 0x13441d8892d01ee)))) (q (q (q (w 0x157428c859509fa 0x14cc14f8435077a 0x1fbc39687e9097e 0x110a07bc7fd0f5a) (w 0x15a42c9429f87de 0x184414f43bd8a72 0x176c2f5852b0b26 0x3da14fc3bd14fa)) (q (w 0x1ec14f87f70342 0x7d407a8127009e 0xb3416781f703e6 0x193c34a88e10e1a) (w 0x9dc47a86810d0e 0xd8c3f28ae30636 0x1cbc3f886270682 0x8c138806d16d6))) (q (q (w 0x9743fe87ad013e 0x193c386893e81ef 0x63c28681ee83e7 0x211c392833305ce) (w 0x14e453e88390bc2 0x1ec4d687f7146a 0x13c025811b00ee 0x1ff43d6809f0e5e)) (q (w 0xd8c1a887ff04ba 0x1f1c07b802304e2 0x6bc0f481968097 0x843fb8725096e) (w 0x27c1388083135a 0xf9452840218f8e 0x24c16d82d90042 0xd8c1a8804b024e)))))) (q (q (q (q (q (w 0x1eb4011827116d6 0x1ff43e380f70ffe 0x861618b7904ba 0x40c53e85df16cd) (w 0x13e10a85ea8097 0x1a2c38482d10536 0x1bd438086f70d2a 0x18c4254407784ee)) (q (w 0x84095807b14a2 0x262a010c02316d6 0x2434113402391c2 0x49c07a82d103e2) (w 0x1c34340869504ce 0x2ab45b240838c9e 0xd8c18d89690ffe 0x247c041804d16f2))) (q (q (w 0x1fc404f88f50d02 0x9dc57182670e5e 0x29e43fe82c30f8e 0x20e3f28b6b0042) (w 0xa6c2f581990d4d 0x1a54121864f0e0e 0x51c167806b0d32 0x3d607a82770636)) (q (w 0x1fc407a8a5514a1 0x1f1c57182670e5e 0x1f9453c87fd0586 0x494010812b009a) (w 0x29f2041cb6b0106 0x22e4081854f0a7a 0x1fc419a804d024e 0x841338b6b0e5e)))) (q (q (q (w 0x282c39240f58106 0x3de09580b9015e 0x46c39281ff05bd 0x12a08dc051015e) (w 0x14408d81250eca 0x3d439780f700aa 0x2dac01082670106 0xeec2c7402182e2)) (q (w 0x843fd404b8b2a 0x178442389788043 0x20fa041c2f90206 0x262414e40f58152) (w 0xaa207bc8c10e12 0x1e402c411b865e 0x17f202cc1250252 0x520b8c5fb078a))) (q (q (w 0x51c03541e98aaa 0x5425e87cf048e 0x6ac5058a6100aa 0x2404182f90522) (w 0x14a20fac1ff001e 0xd3c1238249043e 0x1f3c2ef8147027a 0x5419a897f097a)) (q (w 0xbe41488055009a 0x7fc00780090106 0x7de13a8264827b 0x520f4c54103d1) (w 0xbe409387cf08d2 0x7fc00780090106 0x6cc2aa86c2824f 0x87e2eb8926842b))))) (q (q (q (q (w 0x7d6007866d03e9 0x49c0a389f91415 0x4f417c800f03ea 0x3c4b98a0a824f) (w 0x290c16f805501fe 0x2404182f9024e 0x230a041c1ff001e 0x2d6a093c5c304ea)) (q (w 0x284c304413d83aa 0x90e2ce82a883eb 0x193c470870d1385 0x251c46f42478d0e) (w 0xd5c476893e84bb 0x6bc0d5855884e3 0x170c32a8884853f 0x2c9427d84fd0b6e))) (q (q (w 0x2322168c3d707b6 0xb4416cc87909fe 0x21d440585cd0a56 0x142c59242d18a92) (w 0xb42199c87905b7 0x834105818f032a 0x63e4408069074e 0x28042d784131305)) (q (w 0xf5c1ec85b70c4a 0x8364ca8884832b 0xf6c1ea8595032a 0x141442d41958a16) (w 0x1c3437c82d18b86 0x12fc2ae8219032a 0x21f429583a7073a 0x2c920cac88110f2)))) (q (q (q (w 0xe9c2a4850715ba 0x8640ca88748433 0x170a0cac87d10f2 0x2f41c642198caa) (w 0x101a1a0c2a50162 0x11142cd829d013e 0x13242f885eb06ee 0x1bdc34586d30e12)) (q (w 0xd021a8c5c30e02 0xd443ea4341850a 0x7fc29584ff0682 0x220410e821b031e) (w 0x86e2a48875095a 0x21f210ec63114a5 0x286a10dc1950436 0xd0610e850d04da))) (q (q (w 0xd464d788ed1329 0x18941c6c5b91305 0xf641ed86190c3a 0xf26281885a877b) (w 0x13ee37c84d18b86 0xef418d83570d46 0xd461a888850bba 0x18944388ae11631)) (q (w 0x17ac58e88850b96 0x237438489950be2 0x165426887010dee 0xd44125824d049e) (w 0x1d141e683d507b6 0x1c321a8c50d106e 0x1c5c442899509f6 0xd0441183510fe2))))))))) (q (q (q (q (q (q (q (q (w 0x65410d87b70aba 0xe741ed8881031e 0x14ac43e83a707b2 0x19c05d810a831f) (w 0x10944364195874a 0xb8c1a7861f04d6 0xb1c3bd80db032a 0x1f5417b82a50572)) (q (w 0x1bdc369898b0342 0x1a403384ff0b86 0x231400885d70a56 0x262a0cac3d507b6) (w 0x9ae0d0821b8ca2 0xef6163842b0ef5 0x13f442d826b0faa 0x634199852b032a))) (q (q (w 0x82c1048add0326 0x63c5518a7514e6 0x21f41d28069074e 0x64e32884ca831f) (w 0x187c1a741958342 0xa9408e82b90bfa 0x64a08ec06900ce 0xb84173811d0332)) (q (w 0x13fc0ca87d5050a 0x86a08ec5d7095a 0x8c343419389fe 0x6560d081928047) (w 0x82629582f70faa 0x6543ea82c30239 0x132a08ec52b0412 0x9dc0d0820991c6)))) (q (q (q (w 0xb0c3ea421b895a 0x231427e880b0436 0x21e429583d507b6 0x1a2c4cc421b85b6) (w 0x13fc26586d904d7 0x262a199c4ad0342 0x1b4c16683570422 0x1c0437b869511ba)) (q (w 0x22142e785c30dea 0x9f418e834d0c32 0x19c1ec83db054e 0x13fc405882300d2) (w 0xae419987d48423 0x202c16d88790a56 0x13ee3158a528667 0x86c19987f10422))) (q (q (w 0xe941d38a73023a 0xb6c43c818f0a56 0xd443f8411d90fa 0x22142e688050e2e) (w 0x1bdc38489950bd6 0xf641ce83db09a2 0x21e429583a5074e 0x22041a0882305b6)) (q (w 0x1edc1d3839d0aba 0x86e18d83568423 0x1edc43e811d0421 0x9d419482a8823b) (w 0x7ac0f38a1a8423 0x7641e4887883cf 0x21f2199c5c30fe2 0x216a1a0c11d03ce))))) (q (q (q (q (w 0x93c4964351877a 0x21f427d8340877b 0x1a3410883328793 0x189444289950e0e) (w 0x195a199c1c914a6 0x1fc4584894f049e 0x201443887170896 0x22142e685cb0c4a)) (q (w 0x26542f58b1d0be2 0x1bdc34688dd0e12 0x220419986f50e02 0x208c1a887d50792) (w 0x4740e48341043a 0xf641ce83db0f6e 0x1d141e683a5074e 0x476295887d106e))) (q (q (w 0x1fc4199c0870559 0x6740d287170c92 0xa6c14e88050d76 0x166c2e685cb0896) (w 0x21c42f585f10f5e 0xf641ce83db0c4a 0x1d141e683a5074e 0x1a2c37a868d106e)) (q (w 0x83437b87090e02 0xe945518b570a56 0x21f408e854910ea 0x83637b87090392) (w 0xb7c2ee82b9069d 0xa14034806705ce 0x6dc185406985e6 0xb0c034430b850a)))) (q (q (q (w 0xc2c4a680070216 0xe94033806305e6 0x23344054069836e 0x1c24131852b00d2) (w 0x8444d4899480d3 0x18c43128823110a 0x21e2185c1c914a6 0xc2c3f881d91286)) (q (w 0x2a8c5ab852b041a 0x4742a48875074a 0xb4443a420d90fa 0x8343ea80690dee) (w 0xe945518b57031e 0x1a643e811d0a92 0x243a106c93d0b29 0xc2e43682d18b82))) (q (q (w 0xd06264839314f5 0x1a643e806903cd 0x171c40287171109 0xf641ce83db0b9a) (w 0xb620f3c3a5074e 0x21d429581e705b6 0x1e5c50f42d98a92 0x18fc04f808709f2)) (q (w 0x20dc3a2819d11be 0xd3e222801f06ee 0xa140e58a0305c1 0x19c41a787d5034e) (w 0x7c1d8863b0d6e 0x1c2440284c90be2 0x1724346868b0da6 0x166c2e285cd0b96)))))) (q (q (q (q (q (w 0x232437a87010dee 0xe9c1ce85c30326 0x14ac41b83cd074a 0x21e427f84ad041e) (w 0x1fc42a4887505b6 0x1734464434f85b2 0x1ada1a8c2f31016 0xec43cd8393872e)) (q (w 0x237c26485f105f2 0x1a2c3698709100a 0x6942e685cb0b92 0x232438086f7033a) (w 0xd443ea85c30326 0xf341d283a7073a 0x13fc25688370e8a 0x21e416c87f1069e))) (q (q (w 0x63c295806905b6 0x21d41d28aa316ae 0x1a643e811d0a92 0xf5c1ec84250615) (w 0xf5c1ec8070823b 0x46e13e811a80e3 0x164a0c7c1b916dd 0xf6c411826d043a)) (q (w 0x876034887d07aa 0x294a16cc50d10e9 0x92c10d42db891a 0xf6c31285930c32) (w 0x1a443e83d507b2 0xd740a884a48437 0xf541ec824b0b16 0x216c57888788617)))) (q (q (q (w 0x144429688750a0e 0x24b21a7c4fd0a26 0xed42178a8d00e6 0x28ac1ac85110466) (w 0x26bc3048607132a 0x86c44285c70652 0xd4641b8745079a 0xd421cbc1c313e9)) (q (w 0x1bdc48f88dd0e12 0x1fc42e186f50e02 0x13f416d88710572 0x28ac44242db843a) (w 0x1bdc46e87090436 0x6a21e4c5c30e02 0x253c27c8183010e 0x6c41b8745079a))) (q (q (w 0xc6c1c6861c89a3 0x221414d87f109a2 0x17142e585c903ce 0x17c42f68a2b1312) (w 0x1a34345870901ee 0x170c37a87010dee 0x13f41e483d907b6 0xd3c1f586ec83cf)) (q (w 0x114432286bf0a26 0x20dc1e680a50142 0x23421c6c3b50db6 0x19141cd80a3033a) (w 0x1dec513886d069e 0xf5c1e68299071a 0x1b6c43e88370e8a 0xcb41be438d876a))))) (q (q (q (q (w 0x14441a786070c0a 0x20fc36383c98d6e 0x1d141e6838d0536 0x247c36d887d106e) (w 0x13321c6c3b50b8e 0x20fc36f85370e66 0x20dc3a2829b0b3a 0x192437043eb813e)) (q (w 0x13043b08537010a 0x8ac32d8051030e 0xfac0cc82990446 0x281c191880505f2) (w 0x10c4354842f0f36 0xe9c1ce838d0732 0x1d141d2806700c6 0x13f403488370e92))) (q (q (w 0xc2c369848d041e 0xd443f8887d088a 0x26541da85c7123e 0xe36384821b110a) (w 0x171c41b83cd0791 0x107443643c98d8e 0x14442d83890ec2 0x73c111822b09d6)) (q (w 0x2db430282f908ea 0xe64354842f0f36 0xc37286790792 0x9e413d883f0332) (w 0xa7415088050b3a 0xf641ce838d11ea 0xe940338063074e 0x20dc3a4874507ae)))) (q (q (q (w 0x1b6c24684fd00d2 0x1fc443e84450616 0xed42e3891f06a2 0x1c2410d8885132a) (w 0xf5c1ec82d080c7 0x5cc08e877a80cf 0xe74354879b0942 0xe941d383d507b2)) (q (w 0x69416c411d888a 0x19141a7886c85a3 0x29c3bd8a270152 0x4741e482d10542) (w 0x1fc44ca83b500c6 0x1c2410d8351110a 0x1b6c48f88dd0d16 0x170c37a87010dee))) (q (q (w 0x83c0f38a53091a 0x20dc3a283d7079a 0xb6c3ea84fd10fa 0x18bc16c4063843a) (w 0x1c0437b868b0e12 0x1f5403187b70b86 0x18e27e887d05b6 0x27d208ec31d1535)) (q (w 0x54420d41e7836e 0x170c38088dd06ba 0x18ac2c9824b09fa 0xf5403483db10fa) (w 0x874031888114a6 0x26bc28186a480c7 0x19c03887f110f2 0x92c42d842110da))))))) (q (q (q (q (q (q (w 0x221431888230b22 0x1a443e858d0c4a 0x18c52983db07aa 0x19e0df895c80c7) (w 0x17c2034c0f50541 0x60c3204071889e 0xc33981a681eb 0x69e18e83568007)) (q (w 0xd6210dc2fb0bfd 0x119c3cd421d8646 0x2aba168c46b08b2 0xb663d3846908b6) (w 0x2a4c3e185491155 0x12e42ef8b5285b7 0xd3e21c829a8617 0xffc200895915a1))) (q (q (w 0xffc014840086a3 0xe7639984ce871b 0x4c00583af1521 0x101a1d2c063087a) (w 0xf2605c83a78702 0xf362ee829113fd 0xcd2035c06300d5 0x18c4b2433580c6)) (q (w 0xf5e031890887ab 0x25b21ecc06311a9 0x18c4ce43db80c6 0x106e0318a4687d7) (w 0x25fa21cc06312d1 0x18c1a4443d80c6 0x5603180148693 0x264a12ac06304a9)))) (q (q (q (w 0x18c009445180c6 0x2e031800a8027 0x2baa268c063134d 0x18c59844fb80c6) (w 0x14de031880c8a27 0x20a2acc063130d 0x18c5a1408380c6 0x7a603181e88b17)) (q (w 0x279a031c06304b1 0x65a12cc9bd0be6 0x12cc47c45278a4e 0x14ac26c46118376) (w 0x2c5c209463b8b5e 0x16bc1fc84dc8c83 0x19461c186f287f3 0x19561f68b590831))) (q (q (w 0x29aa336c445080d 0xc6c4bd467188ce 0x1a962b684f28ce7 0x1a9e25981bb09b5) (w 0x106235fc57100d5 0x1222361c03b007e 0x187c5544489825a 0x20b429d8aa68d8f)) (q (w 0x1b7e14585b48db3 0x1b7a370c0150d9d 0x24405f46df8bba 0x91e123829a8e2f) (w 0x137a1e4c4690791 0x16d23a2c37f0aaa 0x15444ab4749896e 0x2c37d476188ce))))) (q (q (q (q (w 0xce23b2c013002a 0xdba19cc6270ada 0xdfc1d78013002a 0xdbc26d477b8706) (w 0x2c00a873a8f6f 0x5438147cf8026 0x243a3eac00b0026 0x162c005801306e2)) (q (w 0xa3c502458b88be 0x1076241841c8fdf 0xb623f8c77b09b5 0x1fbc27b42d985a2) (w 0xa2c15a480583b2 0x1414432480b8686 0x119c3e7480d913e 0x208e30f85fc903b))) (q (q (w 0x12cc47888050b69 0x176442548058a12 0x216e29f84dc906f 0x2b02010c0210f1d) (w 0x11542c546dd8dba 0x15b428586dc8b17 0x174431086128dbb 0x21c62888abc90db)) (q (w 0x1dea43ac15714c5 0x2042c748799096 0x2c42440c58d10fb 0xbec2fd488588d6) (w 0x230e22d877a9173 0x1bc2462c20114ad 0x1bc60058013002a 0x1c9a46ac16f00d5)))) (q (q (q (w 0x6ec4b048e38026 0x24260eb806a91f3 0x184a040c08107cd 0x22f2493c5db0906) (w 0x71426e48bd8a16 0x177456f41c58706 0x176c241861c927b 0x1b5e36b85ea929b)) (q (w 0x28b24b0c48500d5 0xe0c4d049658bb2 0x17642ed801492d3 0x2c00a88e292db) (w 0x21d6044887491c7 0x22924b0c9610c2d 0x174c57b49738c4a 0x77c19f82b492f3))) (q (q (w 0x251c4cc433f8b7e 0x2db435a860492ff 0x261e2eb85fa9307 0xa6a000c0010155) (w 0xbec547406980d2 0x54c0ad86468157 0x265e01888109327 0x29ba4cec15b0c95)) (q (w 0xe243cc49a78a96 0x17f42a286369353 0x59c09049ad8bfe 0x22e62eb88b88243) (w 0x1e2a0b3c16711a9 0xd5a46ac7a50a9a 0x2374167821d10ea 0x173c37a87010d2a)))))) (q (q (q (q (q (w 0x21d600d82770646 0x26f631e8675039d 0xd5c039824d02c9 0x1b8c2b149c386b2) (w 0x25fe4bf821c93f3 0xd6240bc81707a9 0x175c2da44918922 0xece1d9865c93ff)) (q (w 0x2662090c0ff0241 0x1c0434588f510ea 0x19c622c867090eb 0x8262cd85990411) (w 0x27ba501c41f1119 0x68415049ef8166 0x6c0c18660940b 0x286e21388689427))) (q (q (w 0xac2014a1f9136 0xc8c3f24a2d9666 0x154c45c4a358652 0x291e2e286069487) (w 0x1012528c0250709 0x16ac2ea8a538ef6 0x28aa4d6c9ad150a 0x116440e4a5591de)) (q (w 0x295e11d82a8903b 0x259a530c25d06b1 0x2d1c00949678362 0x42a531c2930202) (w 0xc4453b4147828e 0x2a3e22c877a94f7 0x2952040c0810b1d 0x281a52ac15d089a)))) (q (q (q (w 0x1a3448f82ab15ce 0x12ec14889fe9527 0xb840a382e693ff 0x21442e38a8a828f) (w 0xf24100800a9517 0xfbc1f8837305c2 0x20c17c85b30b56 0x2ab65738608954f)) (q (w 0x1a3448f81f509f1 0x199e33380ca83eb 0xe3a55ec53b0f9d 0x1c92560c4f50b7a) (w 0x94c5b14ad1835e 0x2b7e0dd8b4095bb 0x213a568c1c115a1 0x13fc4b749919322))) (q (q (w 0x32c096817e92df 0x18f40f7866500fa 0x60c04f84fd01e6 0x30404381990036) (w 0x2b6c06288df0b86 0x72434688c10df2 0x27dc34f86a10d46 0x384087815d1536)) (q (w 0x1244503412d8652 0x1c1c389891f11ba 0x12461608a4a82ff 0x2b6c46f80871425) (w 0x1c04346868b0422 0x1e5412d89bf0dea 0x32a4dfc2750e46 0xe4332884f0912))))) (q (q (q (q (w 0x1024070812d0c7a 0x1a3456d80c107da 0x20cc1948a9b0d3e 0x28c054840108b2) (w 0x31446f8183013e 0x27dc35080351182 0x109c4df815d1536 0xfb4248832901c2)) (q (w 0x2be201cc8b312ee 0x109c3e840cb95a6 0xe61638039025b 0x28aa244c42710cd) (w 0x219c0bf86659606 0x3844df80b3084e 0x2954244417f8652 0x292c1f6832902fe))) (q (q (w 0x22cc09682c10072 0x26444214039858e 0x5fe1f6829301a2 0xe4421c427103d) (w 0x88c13080568073 0x150c17d82011392 0x264625b89aa80af 0x24024dfc3ef15e9)) (q (w 0x12d442d41f383e6 0x18dc2a58abc90b7 0xbf410f89bf0bfe 0x87e2eb80b308d6) (w 0x54c03980a914bd 0xa740438183045e 0x13e4108835706b2 0x1c0434688dd0d16)))) (q (q (q (w 0xca42e181270dea 0x5fc45949c984ea 0x151447889c70e76 0x225444988970966) (w 0x272427e85030a0a 0x1fd43a8821f0f3e 0xe442f88270582 0x87e4bb88b282ff)) (q (w 0x17cc4c7856712b5 0x26fc4d686950026 0x31427d80ad0d02 0x664189837f0e76) (w 0x25743088aa5138e 0x225c25988f10a8a 0x140c28288951126 0x87c3cf89c909fa))) (q (q (w 0xca442f817f101e 0x1fd44138275052e 0x1f620bfc0390582 0xe40bf821f858e) (w 0x247c49a821082ff 0x181a27dc3290d1a 0x247c376821109ca 0x139613a83290d1a)) (q (w 0x15842e1840d14b1 0x13ec27284f9140e 0x171c194868d123e 0x17ce281885e89f7) (w 0x13ec37a89358b86 0x2a4a27dc74f10de 0x102c443495b87da 0x247c27c8a0712b6)))))))) (q (q (q (q (q (q (q (w 0x9d419487510d1a 0x224c30887ba8817 0x13f42628217112e 0x3144d785c3132a) (w 0x1a0434f86f50e0e 0x102e27d88950816 0x139427c840d140d 0x171c194868d123e)) (q (w 0xb0420587f4881b 0xe40bf8899104e 0x1c64384866482ff 0x13962998afe8817) (w 0xe601c817f043d 0x253c039822f01e9 0x287a07ac35706b2 0x254406240398072))) (q (q (w 0x13e404380f482ff 0x177c52940f58036 0x2d1227dc5ab0bc2 0x170a332c9010a66) (w 0x20fc14d4751898a 0x256e2ab85fe92a3 0x12d426c497788da 0x150c1008222935b)) (q (w 0xef658e83bc9393 0x1802509c23909d1 0x9142bd4a1f8a96 0xd9c267884494a7) (w 0x9144794abd86da 0xee651f83c70772 0xad42df85c11115 0xfd406b8416856b)))) (q (q (q (w 0x23ce2a48596878f 0x23ee4ea85b111f5 0x26124eac2b90ff9 0x2a243034a3f836a) (w 0x46e346891f0236 0x2a263b782f30ed1 0x25762a283d912b9 0xd6e0ad824f06b5)) (q (w 0x14342a283d909ad 0x18ac4ae4ad38c56 0x2b8e23285f892bb 0x3d24aec1bf12b9) (w 0x177c0094ae78262 0xdb42644a6394c6 0x6240e84aeb86ce 0x404028801695db))) (q (q (w 0x2ad2080c1250256 0x4d40b24ab582aa 0x174c2ea879a826b 0x4c00586e095e3) (w 0x1ac433a81d08dc3 0x2bde2a688b895eb 0xf662a983d911f1 0x1daa080c0830201)) (q (w 0x2b9c06245539512 0x1a2c56d835911be 0x1bd4380868d11ba 0x2b9e13d829c9513) (w 0x2942581c4b311f1 0x15143374a518786 0x2c462a68b568cdf 0x259216dc4bf05b5))))) (q (q (q (q (w 0x16ec40549658b6e 0x96612c88da9017 0x2532493c5b9124d 0xa2c19f494d8b72) (w 0x2076230881c867f 0x2c7a1e3c5c1078d 0x12dc10a4b178076 0x1a9e28486a6842b)) (q (w 0x184236fc5bb0dbd 0x174441146118a0e 0x298e17c8a629047 0x27224b3c2f312cd) (w 0xc444bb49c985f6 0x1b762dc86dc92ef 0x201258cc0831691 0xe8c02b48058b7e))) (q (q (w 0x40617c810080af 0xef203bc5cd00ed 0x1cc09a43bd849a 0x2c0a09ac35906ae) (w 0xb1c3e34b038a12 0x2a342cd82aa963f 0x545484b258262 0xd42754a918016)) (q (w 0x13fc4304037806e 0x2c43934b318a06 0x116c5314b33817a 0xf041ff4b4388d2) (w 0x2bc05c8726968b 0x101c1f7877a968f 0x66431d4b498802 0x1c1c0628b05132a)))) (q (q (q (w 0x18ee13a85c70d02 0x48a5a9c0b5002d 0x1dec1ff4b5794a2 0x16ac2ef85e116b3) (w 0xdcc10a801496b7 0xfbc3bd8407016a 0x2d8e33082a096c3 0x101a015c02b06dd)) (q (w 0x2aa25b2c383016a 0x175c0554b678c56 0x86e2eb821a8157 0x29441c283c10449) (w 0x17be25a85ee96d3 0x2952334c5330cd1 0x2bc1b74a558652 0x24a45b5c3ff071a))) (q (q (w 0x2f43794b6d88c6 0x2dce1c68b0696df 0x22da5bbc08316d9 0x247c34685cf155a) (w 0x2944af8358916f 0x2a9c5bb495f82b2 0x1aa413d81a8954f 0x1c2414e89950f5e)) (q (w 0x6740d281a11182 0x191c34580a6955b 0x2dde49f824f0e26 0x29825b5cb6b0801) (w 0x2a02530c159014a 0x139a5bcc159014a 0x1dea258c5110962 0x151c26b4b7b8bc2)))))) (q (q (q (q (q (w 0x241e17a890696fb 0x1a2c1ae80a71569 0x6843898b7711ba 0x2dfe195832d127e) (w 0x2ac2334c1a10cd1 0x1c4c1268b7711ba 0x9c649f81a104e2 0x1282558c5df1095)) (q (w 0x14bc35d4b7787ca 0xed43224b818a6a 0x2e0e4ca8a2b163a 0x21c2483c285120d) (w 0x265451583b5085e 0xca4549863a90e3 0xa4c1b8463b84ea 0x29de1868a769527))) (q (q (w 0x16ac2e985d516b1 0x16bc25d8b7296b3 0x2e1e4c482aa970b 0x133a138cb7f04e1) (w 0x27fc5b64b7f8b3a 0x7340e580c296db 0x2322061c2a90556 0x2e262e385330a0a)) (q (w 0x2e2e00680050e4d 0xa6a5c6c4c51329 0x2e3e31f883f0336 0x14341ec831307b5) (w 0x18ac2a2895d15a6 0x2ce402a8a6287b3 0x154026881687b7 0x181a40bc129024a)))) (q (q (q (w 0x15142fd495d8476 0xf442e3887e94c7 0x94439c8b0c95a7 0x6dc1524b0d9176) (w 0x24c622089309673 0x185c30a84810d7d 0x4c54846bf8c4a 0x11b44ab4a91875e)) (q (w 0x1414433446d8a96 0x2e4e0d184ca9723 0x2e56407831d0fe9 0x1e6a53dc61f14f5) (w 0x15444b14b978a96 0x23bc2f5495992b2 0x5060a0834c91df 0x2a84539853b113d))) (q (q (w 0x1f3c29d88969733 0x9d413b87e49737 0x2b8e2a58ae2973b 0xb602181b90059) (w 0x10e1f98483082d 0x2a8c53a853b0f81 0xe140800294eb 0x1e609480790249)) (q (w 0x28fa5cfc1e909b9 0x69459441ed83da 0xd6447484f89653 0x14060d0850091d3) (w 0x2e8614e80a1171d 0x312363c5d10d8d 0x20fc5d04ba38342 0x1adc2e58b0a9743))))) (q (q (q (q (w 0x2e9603f817c9617 0x2e9e38788f711e9 0x2a6a5bec77b16f9 0x27ee18e89fb11da) (w 0x1225d4c0a511bd 0x1362024c4df0706 0x11cc24a4bab92e2 0x2ebe18e88e8975b)) (q (w 0x6ec28983750f6d 0x26b62a089ac8f6f 0x230e20188c30801 0x1aa5aac45b16a9) (w 0xb43cb812b00ca 0x2b74002838108d2 0xb617c81b900a2 0x1962d985af1411))) (q (q (w 0x16c414788f10751 0x17f422c8aa2851f 0x19ca504c2fb1172 0x151c2cb46738bba) (w 0xf9448486dc9547 0x293424f813f0722 0x1b0c5648abb0b16 0x11f41f688fd0b72)) (q (w 0x148427785788dbb 0x25ec30985b5068a 0x11f42dc85dd050a 0x127c09f8ba489df) (w 0x11f41f688fd149a 0x52c124806a8af3 0x17644bd861311a6 0x2c5427785790b16)))) (q (q (q (w 0x23f42dc86c31592 0x23a2277c47d07da 0x1fec40a87df0ce6 0x11f41f688fd0182) (w 0x1e922bcc35309de 0x5440ac8a4d08c6 0x1fec5d787de8b17 0x23f4060858b0af2)) (q (w 0xd4c277847d07da 0x2412277c6dd01c2 0x10943ce457981c2 0xc9412683568b17) (w 0x9f418e82648ce7 0x13be277857884cb 0x1b0e5d0819f014d 0x13bc484c0e111fd))) (q (q (w 0xd64071825c89df 0x39c50c425d91d2 0x219212ec25d01ca 0x242431288e98856) (w 0xfb458a44ef89de 0xe2428184ea92f7 0x286609c84f88713 0xd5c11682131175)) (q (w 0x1a5446e82cd025e 0x170c46486f50e02 0x176c22142138b9a 0x129c222896a949b) (w 0x267a4b5c3e50952 0x23ca4cfc5bb0a16 0x11841ff48f38a1a 0xe841d6855c9593))))))) (q (q (q (q (q (q (w 0x2e862eb85fc962b 0x20925d2c42b103d 0x2e943b84baf884a 0x1a962db86a4974b) (w 0x141440f4bb18a16 0x181a5dac5c31767 0x8de19882cd046e 0x1dc2198cbb51051)) (q (w 0x8141704bb58852 0x1b545bf829a840b 0x24fc389870d0d16 0x2cb426e46d58a66) (w 0x19e0338784965b 0xd72436c47910d9 0x9dc4804b7f82ba 0xb4c35f857a976f))) (q (q (w 0x1494122831505ae 0x2d043ae82250456 0x1434519858f07ca 0x6ec131854911e6) (w 0xc56483876685af 0xe6a292c2f1130d 0x17ac2f683b50962 0x2c8c2b38ac08963)) (q (w 0x117c47184fd0f0a 0x14143bb46bf88aa 0x237c402876c91e7 0x1c4c3b7868b0bbe) (w 0x1e1c2e385ed174e 0x118422f83fb11c6 0x241e04f844508aa 0x16d41f6838f167d)))) (q (q (q (w 0x1dbc13985bf16b6 0x237c47a829d0eda 0xc8c3b749878966 0x11c42e28b5b0c12) (w 0x24142de884f0b6a 0x2fc04a83f10122 0x1bdc2e184fd11e2 0x261c34088c1123e)) (q (w 0x43c14b8721120e 0x241e47f84b3013e 0x11844c3cb591551 0x1e0431d87870c56) (w 0xfb43bb85050f0a 0x13f43b688ff0e42 0x1c1c5c6829a8c77 0x18ec4824ac18d02))) (q (q (w 0x19c3c0463b8b86 0x1c842308b8511e6 0x15f459d406791fe 0x11dc0a88b730946) (w 0x151c4718aff08aa 0x6fc4e985ef0a56 0x24142de83ed0f0a 0x1e1c27e88ff0e42)) (q (w 0x2cfe479878095ff 0x18ec3b5806715fe 0x2dca033c76d0b86 0x16f41f685b5050e) (w 0x2ccc544876a8c77 0x1dcc38f892513fe 0x22dc3b785bd0ef2 0x23fc03386f507da))))) (q (q (q (q (w 0x1c843b68329120a 0xabc11d8a5895ff 0x181c238884f0182 0x2bfc3c385c7140e) (w 0x1ddc482842107da 0x19c37a868d123e 0x1de438f876d0652 0x19e47f848d0e42)) (q (w 0x281c303887106ad 0x1bdc48f88dd0e12 0x21c62e386f50e02 0x241252cc2b900cd) (w 0x2d6c2da8aff87da 0x18bc5c6c7810966 0x16fc3908aa70ed2 0x1c24380868b0ed6))) (q (q (w 0x1dbc145831b0dee 0x1e1c52c88710646 0x19c3b984e111fe 0x6741c98aac954f) (w 0x1c2433d87af034a 0x2a9c3b386a9171a 0x28ac3b783b50516 0x21c434587090646)) (q (w 0x170c46487010dee 0x13843bc87730e3e 0x1dac2e380670b7e 0x1002553c78714b2) (w 0x241e4838aad95fe 0x14b429880690d6d 0x16741ce4069898a 0xe76150829b013e)))) (q (q (q (w 0x29643b58907167d 0x82c0cb4907954e 0x15bc0d78b5b0c22 0x1e143c088050ace) (w 0x1ddc482850507da 0x2d1c14684bb1676 0x2a9c0ec84fd0b7e 0x82e483876700ce)) (q (w 0x14141f688050f01 0x279c402c777120a 0x82e0338aa70416 0x1be42e181d90d7d) (w 0x82c22285ed0e1a 0x19c47f87870b8e 0x14145ac87808417 0x11840338777100a))) (q (q (w 0x263235fc8ff0416 0xad4238829d0636 0x1c9c3b58091078e 0x27c1f68721160e) (w 0x4415c80be856b 0x1bd448f84e1056a 0x1afc2e187010d16 0x24943bb842103b2)) (q (w 0xe340338af907c6 0x23fc230890507da 0x1dba15ac7210416 0x25ec5b6876b11ea) (w 0xfb4492809f056a 0x19c2df8721120a 0x170c380868b0416 0x1da2033c8ff0d7e)))))) (q (q (q (q (q (w 0x177c2da420b8106 0x1afe1918870856b 0x2402402c5df16f5 0x17bc46148f791ee) (w 0x237c062809f0332 0xbd617a87929187 0x2ae2049c09305c5 0xcbc45b49078b9e)) (q (w 0x8242ce86d6916f 0x16945484209848e 0xdbc1b983fe848f 0xebc00a800b0026) (w 0xb7a36bc551075f 0x17642ba497b9262 0x3a40488ad68aeb 0x2a9e28688f894b3))) (q (q (w 0x145c0c2808903f1 0x6c4c782cf0c0e 0x19c3c141f9846e 0x205c028884680cf) (w 0x106228bc1030252 0x276a1fac3f501a2 0x120c01c48178882 0xfce1f984131362)) (q (w 0x6a437b80a301ed 0x13140d2819d0b86 0x14cc2f685c90d52 0x12cc4e749b18be2) (w 0x130421886ec939f 0x1ebc2f583b50c8a 0x1bd42e682770e1e 0x2b9a4edc6f70e12)))) (q (q (q (w 0xfb449440a18142 0x7c00180c29253 0x1bdc34686d30992 0x12b40c985c30dea) (w 0xca4544400389fe 0x29e59480a69513 0x196a55cc42b10c5 0x109c4314ad78862)) (q (w 0x171c23088a695cf 0xdca57fc8a90072 0x2cfe2d783f1173e 0x2a0f4c1e91565) (w 0x1b5a5b6c5390a8e 0xffc559885b07de 0x17842ef87648daf 0x23d404f840090b7))) (q (q (w 0x1d94389843b0d16 0x16ac295851d0bd6 0x242c3c14ab38b8a 0x1c3438784450856) (w 0x6bc14d802b0c9e 0x2acc26b84d90332 0x218c28685a90eb2 0x2df2559c8a504ee)) (q (w 0xe841d188a50a1a 0x2292559c5a91566 0x22925bdc5a916fa 0x177c42d8b7b0a1a) (w 0x2ace55988130bc2 0x1c242f6844513c1 0x27862e285c30dee 0x2cac0cc8a4116d1))))) (q (q (q (q (w 0x27841bb83c30702 0x1b4c45287bf04c6 0x1bdc29585330d16 0x13f42e188c90e02) (w 0x2786559889d0b8a 0x16445b4860d14a5 0x2cac13181990b2e 0x14cc34586d30f7e)) (q (w 0x170c46487010dee 0xedc1c088630a0a 0x22742e283770782 0x170a306c3a31566) (w 0x18341ff4a418a0a 0x229c2d589e1114a 0x18ac452460d8bae 0x1b7631286dc93c3))) (q (q (w 0x4bc06280f50539 0x1a3434a88dd0d16 0x294e13e86f50e02 0x8bc039864315d9) (w 0xd6415482cd025e 0x2374349869b034e 0xef2321c31d04fa 0x124c45d81650d52)) (q (w 0x8bc03980e50262 0x17b41da81a706b2 0xaa415585cd0bd6 0x2bd2072c31d04fa) (w 0x10d411a81890a2a 0x1a7c34a82cf059a 0xc7413e82a901ca 0x1c4c2f585ed076a)))) (q (q (q (w 0x19120b2c5cd0c86 0x10d428a84930226 0x1a7c16782cd06b2 0x594347868d0d2e) (w 0x1c4c2f685eb076a 0x173418e827d0c86 0x173432187008313 0x21243ab8188846b)) (q (w 0x14144314aed90ee 0x21dc424839b15eb 0x1bec0d9898496f7 0x2dea4c2cb651216) (w 0x1efc4c2889d0f5e 0x11141da852b077a 0x1d5c35485ed0bd6 0x171c27e88771092))) (q (q (w 0x10844314b7b82a6 0x1ba423a839906fa 0x181c119864b0d96 0x2dec383891f140e) (w 0x56c2e388770eae 0xe4246835502a6 0x26121ccc60306a6 0xb043c146cb8a92)) (q (w 0xff459f46e99572 0x2ae43c143fd87de 0x2ae62dc8614930b 0x2cfe2ea85d30ec9) (w 0x17a2497c5cf125d 0x255a5bdc5cb088e 0x10ac3c14b8d8c3e 0x22523c1c863058e)))))))))) (q (q (q (w 0x27cc26b4b9f93c2 0x2d4150893b0c9e 0x6641a749f3813e 0x1bd456085c29773) (w 0x16e421c89609583 0x2eee59486b692c3 0x244a02cc10300b1 0x173c0fc4bbd8622)) (q (w 0x2efe07b86f683f3 0x2a025e0c2490af5 0x279c567809f02a2 0x18ac2a685f9167e) (w 0x2b9c44a8461114a 0x2b3e3df87830fba 0x18842e8854d119d 0x22a43df8ae7112a))) (q (q (w 0x1292310c8a5159e 0x21b42b8857f07ae 0x1822436c45708f2 0x173c191897f15b2) (w 0x1a0448f886d1152 0x227422b8bb70342 0x14ec2a2854b0eca 0x261457388950eb2)) (w 0x1e0c3ee88130c42 0x233c44a486d914a 0xacf95ce 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10182728842672787832839),(1,9866284677848356572777258909820419691067195129862),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(16,869298094389772316),(17,1391671665398423588),(21,887299847174111366),(22,75565427733252792946688133),(24,837725059920863261),(27,1612345848116297735),(28,139653010686105),(32,1459208065542299652),(33,1148553159608295574),(36,71335183677927807362662537),(37,9445818464106941358256),(39,14020088513045910085669),(43,76473228902608187870642308),(44,4462672392202728108214302656331908),(46,14942214005766452543494),(49,106114751643782),(50,7785368267354646282403),(51,684616969194315800),(52,419248647445072971032371354928947279405062),(53,95668115996806),(56,1711436585125912605),(59,13909408013969573388314),(60,8117414155484147122321),(64,633898146676459638312316575948),(65,102815948365981),(73,75564874335441879278198931),(78,102815008759955),(80,169328347652115),(83,983017482207241834319828893702),(85,1139536614571597997),(97,51509674117993261889263145027350167556),(98,169328482099236),(101,1026941675749654732),(102,842257802781163667),(108,65894390214805522660679826),(109,819742003801809042),(110,963870386419859607),(111,117659959255191),(114,63144820938417278664254574895078760454),(120,8560081975006121369749),(122,3568541194861193425228125765881074310231269382),(123,1878069770264682516),(125,28683330126454147512456834814838538996538088325138),(128,72543666586538431497871508),(130,123709756498079),(141,68626385329632782282582868442585980983),(142,11806353092076055748637),(144,56826413320329801267052684),(147,57178296066084),(150,12080390196),(151,96725650673923516201844767),(154,53171067177950769392573696896862978054),(158,127006143783075),(160,7084410014100092207265),(163,619035913036677177452637946002),(164,9408852908468268949664),(178,6287856492972325566014228819009542),(179,783714856385847430),(184,1153060609606656188),(191,31435797993673398440861732),(196,309515840307734590580920344582),(199,8707709976289488380037),(200,9224480046622017118371),(201,59380540940324),(202,486445391383273517),(211,1441187618846335024),(212,1393944955634238029669111417706056277599240196),(214,950359038251647110),(226,1062975421308838021),(231,1324087980348203042),(232,1324114368627269666),(233,8560081979953923776648),(238,1071984270166646947),(240,1035927981531652258),(243,102816485318804),(244,8449590678241492107427),(246,1062975418288971939),(249,4686036000204541804589),(250,8377244297794979301006968348926005),(251,11437373172956055117849),(252,520003631430057976609522833652068470923270),(258,75566534551416262752616611),(260,4612172464368526991396),(261,6899816456628497383448),(262,13873104597441314422960),(264,11437553318590417379366),(265,2535558715561082000561052422635526),(266,125907840114851),(268,69827377856616),(269,1139540462862295213),(270,1441221704109482016),(271,123155570753588),(282,933444572316526791981420437510),(283,115464000900499602628034607),(289,1396170314471628838),(291,9224425999028509573298),(298,869292046472691846),(300,16980598910),(301,25234210844),(302,292768064330965017),(306,11437373174605591011353),(308,9445818464105129156753),(309,238048227270692),(312,21104029984373460365543212132409221126),(319,14499438109751106387972),(327,70126147132823186829492358),(335,8855504637148823593123),(346,9076856554436439793842),(360,139103926198300),(363,348491019297538447553920987591056299360390),(364,128657692524572),(365,130307496837164),(367,855787295844155546),(370,7010609527555657932954),(378,7084401007450525270044),(383,869298635421351964),(384,7121294495048188510236),(389,1085496718316232877),(394,6899897525270080618520),(408,206723488415808),(409,11437229051169768382483),(410,869299743993495686),(412,9408965510005368823991),(415,1040434330542137494),(416,7261984084060103718817456974274598),(420,1148522920622030982),(421,5192928280801425517408258914754750),(423,4686035995256739479588),(424,9445872513899271258322),(429,11806208975237772714001),(434,89070240825411),(436,13208337187768711389231),(439,887298196832829572),(440,109412279795844),(441,950348591616016516),(442,1022406185653944452),(444,2150185509078721673959301611405318),(446,12913153249393756520478),(450,125358017388676),(452,13208332681419566948390),(453,179226167279687),(454,14765670533),(455,1753287),(456,1884359),(457,144294678971646624732074203901694396383236),(458,9445881521098727104687),(459,1031427131153162388),(460,38218408401960242836184522277007925277),(461,269902968788186869195566759980),(462,107605762130902700060483620),(463,923326993851793540),(466,41543364920463858403387307941611061410),(467,120960037585029),(468,986377388634980484),(469,1058434982672908420),(471,128657626185932),(473,32945885226412326380421124),(476,42540184510210216843025164645447368877),(478,517249968732870609721648218416342255255558),(483,122060220588179),(484,13758603397),(486,1148544912666878115),(488,210015244730447),(490,619026846056096037842839535750),(491,1013405584475758726),(492,76473450452716845916438684),(493,66498963701488990584733843),(497,887309743919513732),(499,123159329734800),(500,131955422757008),(501,1085473624947933318),(505,9076784490794282647705),(506,1108003719121936531),(507,9224480046622621212819),(508,1062975420973605028),(510,69218788478149531171602564),(517,1724994115936968829),(518,1022576860456646808565098930229),(522,122060220711062),(525,1085464828586475654),(526,9408825884121054503059),(539,1108007019066613958),(540,1148524020670529670),(542,1148522920890466438),(552,65893984296366659362726035),(566,9445881522748665733277),(569,12913288357382577635358),(570,1648378493627318318),(573,7674638256168252833925),(579,1008928926708973726),(580,16912449633),(581,1144036915530088609),(584,10268450870),(599,66498668179745455781355556),(600,4237628892841911326405083743123093334044196908),(609,3539048),(616,132503030710406),(626,38388006913682203868504096),(630,15637995687),(631,140199946887193),(634,1071984270166769830),(635,1108012517295702182),(636,1396149973036736534),(637,1130529415316856980),(640,107598382906348209667743789),(649,127558718038149),(651,4462672387366987873208996813914236),(658,1153060608667033787),(659,75868766168444007664091299),(667,619044377214654560521313239220),(681,6973553838894898053144),(684,9335115476715791745157),(688,14093884496543895527471),(689,1648386740300103726),(690,100616521982053),(698,9445881518899972260015),(700,1753113),(701,1144045712696983726),(709,117658213384217),(719,1715938534814793778),(759,1085496718383685796),(761,123152349585504),(774,75868581673996517620105269),(776,132506655170733),(780,1153061708313116862),(781,131957100593356),(784,9335088385290783907884),(785,141304223744064),(791,14020912673430744506413),(796,247607956756579826726766428164),(797,75566387139610853726658694),(798,14499438098204019703812),(799,14647012050793696116740),(800,609131486839735705318500524178),(801,1072092950022124671798241320966),(802,262472305979671133941301526556),(803,14610172612439680614406),(804,15089733908562725355524),(805,15089787958356128956422),(806,56631627382820),(807,3449141),(808,8449496083956478656540),(809,3547421),(810,9076825023190928900248),(811,517249968874847473924858459855352206852102),(812,14462598659850004201478),(813,1878068121400131634),(814,22972247214591635689095172),(815,1711489362825265260),(816,163418362088262686699541282820),(817,3252501),(818,4612140932570844381229),(819,14647102120587623063570),(820,38388006927212796845662253),(821,3350811),(822,13154549853),(823,1085497817693896828),(824,1139539363417817152),(825,1441187618577834029),(827,3252519),(829,63144577091456966753701091441725644806),(830,1387137825644011555),(831,3350833),(833,2531432),(834,169882935853115),(837,3547445),(838,3383607),(840,3449143),(841,3547447),(842,3383611),(843,3416379),(845,3547451),(846,89070240825351),(850,9408924972660920434854),(851,127008962543789),(852,208915598630941),(853,3252549),(855,3252551),(856,14499618272979467206722),(857,107605761626497342771732516),(858,33551602663466231138893870),(859,14610298737421724516418),(860,141304223744096),(861,15053020595190753755202),(862,89070240825423),(863,113945944534679554886213691),(865,119997251088368066158075910),(867,1148557009375502556),(868,126456052408487),(869,596757225119624660172462563430),(870,3514721),(871,89070240825416),(873,3416421),(874,38388006913683853001728036),(875,9335083946571134697635),(876,1139541012483932224),(877,3383655),(878,140203907621079),(879,1148542163887808695),(880,128657491853384),(883,774708206148550700),(884,15436537958),(885,1387141124380139545),(886,1860053722890649650),(887,1144003375592931454),(888,1053967671761666148),(889,729668911339962396),(892,3449209),(893,1035916984536039526),(894,1148557009375518910),(897,963859390498111574),(898,810737003167514676),(900,3416445),(901,864780198695960640),(903,208915598639163),(906,3137845),(907,6641530511650326749316),(914,819744202422255670),(915,729666712316706840),(921,14765162565),(923,1134996176338190460),(925,1008895386771816544),(927,77380587498735047969079340),(930,1044961021390069924),(932,9224480048271284650147),(936,206715501715493),(942,108312365498509),(944,1153061709319807181),(946,1053968771273293926),(954,8080516166485946712196),(957,128658230165701),(961,15436521574),(971,120959433859220),(973,1053962173263609884),(983,208915598762085),(984,1139548708125704244),(985,16846004372),(987,70126146925646057621831814),(999,1053965472738410592),(1002,1053962173935091798),(1013,119697676230353639839383581),(1015,109413689352324),(1016,8634121187518869880996),(1026,138004078829755),(1029,1148520721598955670),(1030,16107995241),(1035,122608030015634),(1038,139103926198368),(1041,1148557009375428796),(1050,1148521271623344298),(1051,9408947492308190380210),(1052,986391685037916307),(1053,130306222432404),(1055,14647012061241271173124),(1057,12885696576),(1059,986391134744920196),(1061,9224480051571094864050),(1063,999917328870326406),(1065,10201341976),(1067,1245281),(1069,1130529963998928998),(1078,633901773749070889876758249537),(1080,113945944534679554886213694),(1082,7646782886665987351421507783270406),(1084,75566940555442764048277682),(1086,77380144857966264442298513),(1088,9445818464107210014865),(1090,139101375537305),(1112,131956832239721),(1113,1835222),(1114,52594619603403980974112900),(1115,124829523920991754945781815),(1116,1153060608666984621),(1117,23575861470594266571079686),(1118,9445818464107210006701),(1119,9445818464107209531497),(1120,3416373),(1121,762643910540746720720793821237),(1122,9408902456312050704557),(1123,3121256),(1124,68727664902248),(1125,9445818464106941522065),(1126,208915598770235),(1127,1153060609606910177),(1128,2150158270771006118228631549427716),(1129,864796144299327633),(1130,1139541008321970204),(1131,77076068507949713904205980),(1132,1396220897979195442),(1133,140754468954238),(1134,3547457),(1135,169328482099220),(1136,3481957),(1137,1053962173263577112),(1138,207262304305184),(1139,207262304419872),(1140,1966105),(1141,4685765758938132119590),(1142,3121473),(1143,4612235516959917588512),(1144,127558718603397),(1145,83569930969112),(1146,169328750534676),(1147,1715926986922541101),(1148,1139538264443338925),(1149,72846340952459289916973204),(1150,1148539965200285846),(1151,1835160),(1152,1387164214124494893),(1153,208922041360492),(1154,1753240),(1155,1720444884026351671),(1156,1835033),(1157,14765203603),(1158,208923115102330),(1159,135254830145734),(1160,633898146455067160037731631249),(1161,1139548160517439645),(1162,135254830145686),(1163,100065961246871),(1164,1108016365720871078),(1165,15637184584),(1166,1391734888927805550),(1167,3383679),(1168,135254360244374),(1169,4612172457769041264672),(1170,139103322169492),(1171,1153061708313092311),(1172,123709487816852),(1173,1445689568937787414),(1174,2150158270771006118235229424582662),(1175,1720444882952609847),(1176,122606016749714),(1177,1711437685778554909),(1178,206723219251296),(1179,9445818464107210014913),(1180,12215058486),(1181,8449631210636796018820),(1182,9408695264887715373203),(1183,1711437685778587693),(1184,90716420767796),(1185,25233776741),(1186,10268180532),(1187,2629941),(1188,11878793260),(1189,14765744276),(1190,1148548761561784510),(1191,1396149973036736550),(1192,119997251088368065553940484),(1193,57178967113760),(1194,77380107923936920323735676),(1195,1153061709319864540),(1196,77380587633865029909782733),(1197,9335178522163913654445),(1198,14093884496541143916583),(1199,2398355981898612973593),(1200,633902378359455550247449788550),(1201,1062977070912282820),(1202,1153061708111863998),(1203,8707705475438841536675),(1204,125908175495301),(1205,5192893613641744146341249187528766),(1206,140204578537635),(1207,1612349146651205702),(1208,15235514516),(1209,1157565307403640934),(1210,14765711508),(1211,1139548158436941981),(1212,9335160516013486391474),(1213,67404625053043131812118674),(1214,1139541013222129728),(1215,4685765761137155276832),(1216,9224218816401341014189),(1217,7748194942241065255946335701008450),(1218,15436284006),(1219,1153060609002873052),(1220,208915598639155),(1221,1603340847884836900),(1222,1720444882952634419),(1223,11585127269531094761514),(1224,129757943210147),(1225,119686534126683053747314694),(1226,208915733127276),(1227,1026922973514604573),(1228,169328750534692),(1229,9445818456959444320401),(1230,1012658528587207463445446500358),(1231,1148550411634622647),(1232,115461875507333),(1233,10469777436),(1234,1085496718383685828),(1235,76473450488750592482508852),(1236,702618172557680668),(1237,1062977070778040483),(1238,1058473471150235812),(1239,1441221704109449264),(1240,63140865351075656529221122984006361094),(1241,9076883580983483097286),(1242,9408979020804519690448),(1243,139102919360660),(1244,125908847050957),(1245,995382389537726610),(1246,163424407381511107640194809860),(1247,16980336788),(1248,208915598770275),(1249,53171067135856878937199985573459329030),(1250,170427993702407),(1251,129757876101283),(1252,9335110950025614958756),(1253,8892253984817319018653),(1254,1085497267938148516),(1255,129757876101284),(1256,1441187619047448601),(1257,1085497268072390820),(1258,138550612820022),(1259,141304224292960),(1260,8191345281055680061594),(1261,62642404852657522002701813265184628764),(1262,17046683673),(1263,131403183644834),(1264,1157564207892013158),(1265,135804786811033),(1266,120960708944025),(1267,16846127252),(1268,17046896766),(1269,57178161823764),(1270,81920596025394),(1271,139102315061401),(1272,1396146124611698710),(1273,38552257034880538856940101036228911140),(1274,842272647731773588),(1275,2398355982999265525792),(1276,1765480330611736622),(1277,4612122903329330618397),(1278,9445872512250876231885),(1279,9335160513813053661347),(1280,9408924972660920434886),(1281,16107880545),(1282,1387164214124453908),(1283,1720444885033271358),(1284,1153060609606508717),(1285,6936818041613744103564),(1286,1144045712361414830),(1287,9224389968582155886770),(1288,1148545463832297647),(1289,108202919607636519910105135),(1290,1108007568553484435),(1291,1148550411634647238),(1292,11437409201753074081823),(1293,17046683745),(1294,7121294495598011400220),(1295,9445872508950931939516),(1296,77380661380310575825158317),(1297,1008895387174584452),(1298,77380661164111403284799648),(1299,118210789040281),(1300,1711498158918287452),(1301,208915733127260),(1302,125358419779732),(1303,1085495068914647213),(1304,77077913394053208803385520),(1305,8892375604548789969060),(1306,837769594772398143),(1307,9445881518900375281854),(1308,8670825501939333521581),(1309,1071986469458567338),(1310,4612235508163019046932),(1311,1062977070777671843),(1312,25233760329),(1313,1153060608197222573),(1314,9224227824150619988131),(1315,1720513054888542270),(1316,8449410519962276364451),(1317,12214607926),(1318,9408839397670125191322),(1319,102261628657722),(1320,15302434957),(1321,62642343948474401817282578744437284870),(1322,4686035998006323896349),(1323,11437481259347111985199),(1324,100066363891861),(1325,752189108969980052),(1326,9408924968811890999441),(1327,554626153516774707917492453380),(1328,2398355982999265452057),(1329,9445872513900143747260),(1330,1108010317802823830),(1331,1139548708125474840),(1332,1053962173263740972),(1333,1053962173263904832),(1334,2875675),(1335,1053962173263806516),(1336,77380587593326033307598900),(1337,1139541013557887076),(1338,139104127500332),(1339,9445872508950931742893),(1340,1139543211641413805),(1341,9408979020803512574109),(1342,1053962173263822902),(1343,119688341966159519812812806),(1344,4685765761137155244052),(1345,11806488200064876650521),(1346,1139539913710731452),(1347,14093884496543291547707),(1348,933445175893938840562152415238),(1349,1860125193092489266),(1350,1720444884831445023),(1351,1139539363954925765),(1352,9224480051020600803506),(1353,896319142197739652),(1354,1139514621720625180),(1355,141304359002208),(1356,1139514621720789020),(1357,1441205211435089949),(1358,11585104751532957933594),(1359,1139541008322428956),(1360,139104127590618),(1361,77380144830940816776732848),(1362,1139543212379906244),(1363,1139543212245663917),(1364,9445872513900143747292),(1365,1441205211435089945),(1366,14765195412),(1367,1135035763589218428),(1368,9076856556085707235506),(1369,9261301478818960949301),(1370,119686534126683053747281926),(1371,1157550457016320096),(1372,9445881521099197046974),(1373,9445881518900375281886),(1374,1603406818917769252),(1375,229256563998812),(1376,15200689142615601750066),(1377,8892375604547783336099),(1378,14093884498192558989367),(1379,15235317908),(1380,139103322128580),(1381,140202833797318),(1382,842272647731773593),(1383,9445872513899808211046),(1384,1031424381300129846),(1385,210023633379407),(1386,125359091237068),(1387,15385134050510616879154),(1389,11437553318590417379350),(1390,6936818041063988297868),(1391,1112518865903722669),(1392,1441205211435032607),(1393,9445872513900143714509),(1394,14765416596),(1395,15435874401),(1396,8671001134076987064454),(1397,1603340847951945795),(1398,8486065279939270631479),(1399,140754468692156),(1400,1139548708125507612),(1401,106389051217826614904102941),(1402,126450884460645),(1403,1153060609002528941),(1404,14765711556),(1405,14430011485),(1406,74356870952116174965637269),(1407,76775276043203940021395558),(1408,1144042962843959422),(1409,139103724937389),(1410,114859317003563826093137970),(1411,8117513247870625562756),(1412,435579043897361967706576557386363226685446),(1413,980563363679048020811141709890),(1414,2150158270771006041674036698923024),(1415,208915598680155),(1416,1085497816955330684),(1417,15385071003414905503812),(1418,1135037413527871660),(1419,124809335029911),(1420,628940037776913478527738871934),(1421,9445881521099398504607),(1422,208915598762029),(1423,100065826226228),(1424,982944340424173133789904551940),(1425,9076883580983483097254),(1426,115463853326514027334213663),(1427,91882088771732427979923472),(1428,119989614136321549866778630),(1429,107605761608481292780216356),(1430,8707894648065009942676),(1431,5192923331760687189049746025447580),(1432,15301681255),(1433,815240603197677592),(1434,633902378359595186578265948374),(1435,980563363679120080605477978178),(1436,846776247694762132),(1437,1108016365787996323),(1438,1153060609606910171),(1439,1139548709870731366),(1440,1112518865903722660),(1441,995398333597196435),(1442,130306893562061),(1443,729669461498568728),(1444,128658230182036),(1445,1153060608667246718),(1446,1062977070777794708),(1447,1062977070777917636),(1448,8191345281055680061597),(1449,1080952981279645842),(1450,8080520683829603762316),(1451,68916889172723393220526228),(1452,139105067114716),(1453,138004079018171),(1454,1711436584656314445),(1455,9445872513900143796412),(1456,579425157506248653244644606086),(1457,51176616607985627868176104138421092356),(1458,125908846583941),(1459,9335178533710396661980),(1460,68916040527927558104449156),(1461,990907377615347846),(1462,1085497817693896837),(1463,6678451023594399088668),(1464,9445881516151193452734),(1465,990907378890457222),(1466,9445818439365111021728),(1467,8892344075504718184593),(1468,4685765761137155219481),(1469,1711436585126076507),(1470,72846414752968926645928141),(1471,1441205211434975261),(1472,123315045777652445849600045),(1473,7707630123940087290875945656098844),(1474,1040456323257770118),(1475,114859390407716006636478486),(1476,572025878931382317),(1477,89070643503128),(1478,1148557009375559900),(1479,983017480915911197966488092676),(1480,138546787459173),(1481,107598382910851810972770309),(1482,8264979114614571147327),(1483,76473450488750592482312220),(1484,139104127500388),(1485,9335119977568653639776),(1486,102266795630643),(1487,1157564207891005536),(1488,1153060607593251003),(1489,1387164214258737197),(1490,12886147136),(1491,563000534916046868),(1492,1387138925356883993),(1493,8707908163813304991892),(1494,58493130969887786238063657035741003806),(1495,117660629598233),(1496,1148550411634622630),(1497,105560163524672),(1498,105563317608512),(1499,1387164214527172653),(1500,6087997570202479271986),(1501,17614319690372888063741562890643193862),(1502,1139548160517316765),(1503,1697925785169862676),(1504,1144045712696983743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470949,get4 s2470949 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470949 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3c59f846516b1 0x2902567cae7112a 0x22745db88c10dee 0x1f744098621159e) (w 0x21b643688630f06 0x2cba520cae7173d 0x21b42d0846113c6 0x204c310820f1482)) (q (w 0x261457388950f06 0xfbc1a8462186a6 0x2d9c29d876510db 0x175c467846115c6) (w 0x22943108ae7112a 0x1886573889513c2 0x2272467c1791335 0x1e0c3ac8af505ae))) (q (q (w 0x18841a98ae7112a 0x22a443885c305af 0x21243ac831b087a 0x26144678621114e) (w 0xb7a467cae7112a 0x11540fe84511376 0x129c24f83d702d6 0x26c1c686fa9337)) (q (w 0x7f417082df0b66 0x22543ac83d7093a 0x26e522898515ce 0x17b43b28b7115fd) (w 0x26c251844508aa 0xb5c2e186f70e12 0xd4c3ac88cf1336 0x22544528621114e)))) (q (q (q (w 0x26e42d898515ce 0x1d94228820112f5 0x1104172806a919f 0x22543ac88cf020a) (w 0x21c4454410595ce 0x170c082831b087a 0x21243ac83e505ae 0x22544528621114e)) (q (w 0x83216bc09b15ce 0x1ac454824910e2 0x229c4248759087a 0x25aa106c31b0c42) (w 0x1d9451088a915fe 0x8340bc84a908aa 0x1d6418d814f0836 0x22541a98621114e))) (q (q (w 0x12a2106c98515ce 0x233c082845502f2 0x229404d82d7041a 0x26e4c28ae7112a) (w 0x10fc171838d108d 0x216c3ac88cf0882 0x26c57388950932 0xd641cc8356820b)) (q (w 0x170c38e88dd041b 0x183c4548871140e 0x212423881050636 0x188445387a3130a) (w 0x8344c241058136 0x229c42488710b86 0x1a41cd420d8c42 0x28ac4ca8511089e))))) (q (q (q (q (w 0x230438486070d52 0x83434f86a1123e 0x22a42e388710b86 0x1f7443b88490eae) (w 0x1a631088a70f06 0x83c573889512e6 0x25cc44a42d78636 0x2ddc03542e595ce)) (q (w 0xf5c3b2810708aa 0xa2c4c08a3905c6 0x18cc03483290ff2 0x41416b82e51152) (w 0x22543ac885b0136 0x18841a9898515ce 0x1bea034c20f0f46 0x26e4c28b651216))) (q (q (w 0x3ca082c0b5074d 0x25c1eb806b008e 0xa4c17082e303fa 0x41437d80ad013a) (w 0x1d6422f860d148a 0x2b9c44a87830fba 0xf840a44047930a 0x22fa04bc43d02f2)) (q (w 0x21c42e188a50a9e 0xb5c04b88a91782 0xe8c023831b08be 0x2254424875900d2) (w 0x1884453898515ce 0x264404d40478f46 0x265444e84450a56 0x13f4384893f1456)))) (q (q (q (w 0x21c410685c30d42 0x1a631088a71092 0x26140bc8a5d1149 0x163a04bcae7112a) (w 0x9bc2b4850d0a72 0x199444e88a50c4a 0x18844538ae7112a 0x11543b287830fba)) (q (w 0x9d404b844508be 0x22a41a1843d0ff2 0x22543ac831b00d2 0x1a63c187dd15ce) (w 0x15a428685390695 0x2ee445440978c4a 0x229428680970bde 0x111413a8665113a))) (q (q (w 0x225422f84550eca 0x229c3c187dd15ce 0x1ba43fc40978c42 0x136204bc069012e) (w 0x128c25085890b0a 0x634101893107ae 0xa4425b82e105c6 0x1d64559809b1216)) (q (w 0x2b9c44a8621114e 0x1e0c3ee8069130a 0x11c3df8097114a 0x2bd409340698f46) (w 0x1fe4034889d0342 0x1efc3c187dd0dd2 0x24c41714047808e 0x24c2034c0110522)))))) (q (q (q (q (q (w 0x277c17082df0526 0x177430a861700d2 0x67422788d080d3 0x31405480a31362) (w 0x25e3d786a911be 0x1bdc04dcaf50b85 0x21243ab80971182 0x229c3c187dd10ee)) (q (w 0x1be404d41058c42 0x21e204dc1050e1a 0x2d0426c84550b62 0x2acc51986cb07f2) (w 0x22740dd850d0a92 0x261457388950136 0x1e0c3ee8621114e 0x1e8c45286e90ff2))) (q (q (w 0x18843c180470632 0x1084445404786a6 0x261405988631252 0x11e0238ae7112a) (w 0x1fe204dc1a10da9 0x18844538aed0582 0x11e4c280471026 0x11c41582c91309)) (q (w 0x10941608720808f 0x41e2e081058e9a 0x5263a684210e85 0x2482083c1070e5d) (w 0x41c082803b007e 0x16f427b403b8e5e 0x10843ac87550e9a 0xf43a185030a0a)))) (q (q (q (w 0x109c3a1403d807e 0x2b2c0a441058e76 0xf42e18a890dde 0x3439582c90e16) (w 0x1d1c017800f000a 0xb1c01d803f0e7a 0x2e2c2158742805f 0x27aa017c00f005e)) (q (w 0xbc082403b84ea 0x160078005001a 0x360c9801f0991 0x1632007c13106b1) (w 0x684011402f8a72 0x11a011c2751202 0x13841c8403d8a0e 0x416270857a807f))) (q (q (w 0x11a083c4b3008d 0x15b402341498972 0x80e27088b0831b 0x11a106c4f1008d) (w 0x13d4023426f89e6 0x78627081e085af 0x11a172c4e10d91 0x1424023434b8b7e)) (q (w 0xe6628580468723 0x11a1d3c5bd008d 0x76402343d78b6e 0xf8625d804683b3) (w 0x11a1fcc567008d 0x15dc023443f8ae6 0x12e62b780468967 0x11a0eac1d5008d))))) (q (q (q (q (w 0x77c02341d783ae 0x76e0ed804683bf 0x11a25dc9c7008d 0x284402344e19402) (w 0x7760ee804689e3 0x11a279ca31008d 0x2c6c02344f5942e 0x141e552804689ef)) (q (w 0x11a284c6fd008d 0x2c8c023450b93a6 0xe561ca80468acf 0x11a09ec13d008d) (w 0xf34023430b8616 0x15b63538046879b 0x11a19cc339008d 0x2594023456f92c6))) (q (q (w 0x15de30880468ae7 0x11a2bdc8bd008d 0x24640234585918a 0x16de4bc80468b13) (w 0x11a19fc33f008d 0x2c0c02345bd93fe 0x183659d80468b7f 0x11a307c9b3008d)) (q (w 0x46c0234611970a 0x18864ac80468237 0x11a319c6a5008d 0x267c02346a59762) (w 0x18ee31d80468d4f 0x288a023c9cf008d 0x141b783731592 0x190632084188d93)))) (q (q (q (w 0xeba364c0e10d91 0x1b5624686cb903a 0x1b3a374c2f71741 0x1b5401c46fb8856) (w 0xe7c1d483ab0c06 0x1437d872706a6 0x8601087e68753 0x1c3c03b84351701)) (q (w 0x1bdc38485cd0bd6 0x1b560ea82d68757 0x1fac0cf80a3171d 0x1a2c38480c511be) (w 0x219237ec7010dee 0x1cae44687218842 0x18a397c42710c9 0x1445a4063800a))) (q (q (w 0x1ae002806a8e7b 0xcd23a1c0051275 0x141ea4335800a 0xfae00283ea87ab) (w 0x10e220dc0050835 0x1421e4439800a 0xd260028348887b 0xe7a3a3c005109d)) (q (w 0x141b9439f800a 0xdd6002837486e7 0x9521b7c00506dd 0x144234255800a) (w 0x1d5600287748e9b 0x2ba2268c00509a1 0x141f14757800a 0x1d660028b0687c7))))))) (q (q (q (q (q (q (w 0x2dca0d6c0050359 0x145b04765800a 0x184600286108eeb 0xa3a3c1c00516d5) (w 0x143db428f800a 0xae002802a8f47 0x59a3dbc005116d 0x1431d4167800a)) (q (w 0x145e00285168c77 0x27ca1fec00507f9 0x144b047bf800a 0x1f764748784800b) (w 0x1fe623384590c35 0x204e1488293002d 0x1a2c27c80e311bd 0x265438387130d1a))) (q (q (w 0xfb41d385b49057 0x21261e28b44908f 0x440ff8083028d 0x3e00780f4828f) (w 0x10f411f83490699 0x184c2c78881029e 0x8fe0c683990c2a 0x213e190815306b1)) (q (w 0xe7634586d30739 0x22ca42dc03911fd 0x216c54b818d124e 0x218e1a9854b1736) (w 0xe454b85d1047d 0x218c45988ff074e 0x218e44c889706a6 0x6644f580e712fd)))) (q (q (q (w 0x9dc44989cb09fe 0x203c3bf8aa70f9e 0xe42d485d50ba6 0xc445de821b1136) (w 0x15341a9846b14f6 0xe45bc877e81cf 0x234a43bc3531136 0x1862440cab9144e)) (q (w 0x2cd424385bb069a 0x2204215877e869b 0xf9c030805f069a 0x28842b4885f007e) (w 0x2e345a5881d08ce 0x21dc3018a970ba2 0x98c2a68353101e 0x11421a6c0e70f3e))) (q (q (w 0x6ac4af873b0636 0x27243bf81990372 0x207423384590072 0x282417d821b0c3e) (w 0x39c3cf834d0bae 0x39e1a9854d04c6 0x20744da85690101 0x151428686c70ec2)) (q (w 0x22ca040c6b91136 0x268439d434d9572 0x12f41bb88b307ea 0x14a451d817f0b46) (w 0xd3446b82d30fea 0x14ec2b485fb007e 0x12b454b85d7052e 0x13fc07387bb0342))))) (q (q (q (q (w 0xe430180811126 0xfbc257417f86a6 0x20745c6854b1736 0x12b40d084ff02fe) (w 0xe430180811126 0x39c3dd835311fe 0x2d7c40e4081821e 0x21dc4118a970ba2)) (q (w 0x43c040880f0626 0x2060738353052e 0x12b40d084ff095d 0x11b45cd889307de) (w 0x11ac54b8b8d0d8e 0x1eec040879f10b6 0x226444b886301ce 0xfc513408186a6))) (q (q (w 0xd2c14685b481cf 0xfe42c7417f87c2 0xe64316826d0a76 0xd36164882685a7) (w 0x174c0a483f90a51 0x23fc040834c88a3 0x11b6282885e8103 0x87a363c39905ad)) (q (w 0x184a040c8ff0102 0x41c2da4761831a 0x173402782cc903b 0x230414d87090d2e) (w 0x2043dd82750d1e 0x208e4ba88b2809f 0x218e1eb818d0c29 0x9d414e809f1045)))) (q (q (q (w 0x11a42034823888a 0x16243bc7cf0ef6 0x144c43b83a108b6 0x1e7c177850d0bde) (w 0xb2404f877f014a 0x224c14e889700b3 0x230414d81991202 0x203c13a87bb0d1e)) (q (w 0x208c2f8404f809e 0xa6c3848357042e 0x209c13a868f1182 0x1a7c3dd8081009e) (w 0xed435a404f8d1a 0x2c745158995085e 0x85e2e38a070c0e 0x144e01e81070c65))) (q (q (w 0x1a1c470846d0995 0x12ac29981a11202 0x20428986a51126 0x257410b44cb84ea) (w 0x1ad62e3870d0e36 0x38c3bf82c90071 0x226c35a864f053a 0x20442088970996)) (q (w 0x24d2071c1c904ea 0x170a265c8c10dee 0x14cc01146b58a06 0x15c402587ce8047) (w 0x15d62b889270aea 0x253c07184cb0189 0x1eec13a804f0556 0x16ac24284168997)))))) (q (q (q (q (q (w 0x15d42dc800500d6 0x1631385b90872 0x226c415852b0091 0x30c443806d000a) (w 0x7bc164877f03ee 0x21bc420826d0a1a 0x8c44981c90182 0x9d4155894f01c6)) (q (w 0x1be449a40058102 0x17cc4f540498d46 0x1241ac813101ea 0x67c44b8005104e) (w 0x253c07184cb0332 0x21043a7804f0556 0x1613a87bb10de 0xd72024c4b706e9))) (q (q (w 0xc9c19283bd133a 0x189c35d8645104e 0x226c26788630762 0x19942e285990b96) (w 0x1d3c58e85eb03e6 0x1a1c470886f1082 0x8c327870d0d46 0x14cc0d082751202)) (q (w 0x225c44980810636 0x162011c7bb000a 0x9d4062829d0332 0x209c197880f0046) (w 0x13e44b80050652 0x12ec015890b11fd 0x14ac22280470ade 0x193c38685eb0bda)))) (q (q (q (w 0x143404085c7009e 0x11ba027c8970046 0x100c52d83bf02ce 0x242c05680d1129a) (w 0x1cec1f888ff1166 0xf5c278860d11e2 0x13c44d818d0a26 0xc6c04085e5020e)) (q (w 0x225c011850d000a 0x13e4f68974800b 0x16642f85030075 0x1e7c2e585350725) (w 0x2c742f8819f0336 0x1c2406288c3160a 0x170c38086f70d16 0x20443788410e9e))) (q (q (w 0x13c222805904ea 0x217c459850307da 0x8c28687bb04ea 0x158a002c005112e) (w 0x13fc1044023847a 0x1fd2027c5330342 0x1647f80050582 0x16627f84ad0cd1)) (q (w 0x1647f8005043d 0x104c30c803f0319 0xf840ea86a48187 0x1c044ed826a81a3) (w 0x3d628285c301c7 0x6220fbc46d1125 0x170c16087f50be6 0x203c43788410e9e))))) (q (q (q (q (w 0x87e484877f0102 0x1f643fa8b9514a5 0x1d3c10f82c70582 0x24243bf886f1082) (w 0x87e040880f0b9a 0x1982135c46d024d 0x1c241568097010e 0x6c0ce868d0d16)) (q (w 0x27ac37a87010dee 0x21043a785c3024e 0x7dc13a808110de 0x224c16087f50392) (w 0x11ea0fbc9090efe 0x2b742c1806b02ce 0x1440c781ef0242 0xbe449e873b008a))) (q (q (w 0x1c2404b879f0106 0x1c0437b809f0d16 0x7dc23685c313d6 0x87c43788410e9e) (w 0xd4c01c800504c6 0xb043fa82750102 0x206484877f1126 0x1a3446e800f0555)) (q (w 0x49c4f586f50e02 0x11b4007c2750b86 0x21043a780810636 0x224c16087f510de) (w 0x9aa040c9090efe 0xb043fa80810332 0x206484877f1126 0x10641fa806506e5)))) (q (q (q (w 0x114075803f1166 0x98c10f851303de 0xd4c484877f0072 0x6ec28685491682) (w 0x297a01cc0050102 0x28c054806d0302 0x943cf875d0e76 0x14111822505f2)) (q (w 0x7fc1c1873a804b 0xc9419388df004a 0x1d3c16087f5001e 0x98c10f886f1082) (w 0x28cc2a489090efe 0x170c380868b0a1a 0x9600280810376 0x89403082f90eb9))) (q (q (w 0xb0417281e10446 0x87c01280110aee 0x28cc484877f04c6 0x2042a4850d0376) (w 0x15da012c039000a 0x20401280050be6 0x1f640db8acc804b 0x24243bf8005004a)) (q (w 0x492002c897043e 0xd32012c07907aa 0x163a002c8ff000a 0x15242868223048a) (w 0x94c03540398376 0x1114514406584c2 0x16c41c1879709ba 0x4400480be80f3)))))))) (q (q (q (q (q (q (q (w 0x25e21487668103 0x46a075cbbb0735 0x150c2c2411b865e 0xf3c1e984e68243) (w 0x59e2158858824b 0x21620c7c6b510b1 0x1bd436d81250a06 0x1be40c74125831e)) (q (w 0x4942cc83d10e36 0x1084565886a824b 0x494441803f10b2 0x142138858824b) (w 0x45414e4125824a 0x21cc28289ea822b 0x16f440483d904ee 0x242c1c6809f0752))) (q (q (w 0x144f78461124a 0xfb409283a7084e 0x242c35e418f9042 0x141443989690976) (w 0x17ac2e184450a56 0x1c6c38486f91456 0x21fc56985c70e32 0xb241f68125031e)) (q (w 0x10ac210877910d6 0x13dc035418f90f6 0x138416b85a903ae 0x189446586dd071e) (w 0xe640c78883031a 0x109c002812510f6 0x63e0dd8046824b 0x78630f862b10b5)))) (q (q (q (w 0x120bbc1770009 0x18ac00241f78c52 0x8962308004843f 0x12122c6310009) (w 0x5cc002417582ea 0x94e231800482e7 0x12130c6250009 0x117c002426b88ca)) (q (w 0xb961ef8004855b 0x121a6c4990009 0x11e4002439388fa 0xf3e2408004877f) (w 0x121e8c47f0009 0xf9400243d3892e 0xf6624e800487ab 0x121efc49b0009))) (q (q (w 0x115c00243e588aa 0x115e23b800488ab 0x120b6c16d0009 0x5a4002416b82d6) (w 0x5ee0bd800482d3 0x120bcc1790009 0x127c002445f8952 0x118e251800488c3)) (q (w 0x12232c4a50009 0x129c002446d8942 0x11de2468486800b 0x18da1f3c48d07cd) (w 0x12342374479891a 0x11ee246863488df 0x28ba0f0c62d03c1 0xe845be447d8a1a))))) (q (q (q (q (w 0x120601a89bc88ff 0x8da099c1331649 0x12e42ca42378b9e 0x121e03583eb090b) (w 0x184a246c2250bf9 0x169430944978726 0x11842a2857f06a2 0x59c3bc4499844a)) (q (w 0x16e41c98aba82cf 0x118c03f84608937 0xb94156846080ff 0x32e1f680ca893b) (w 0x17ba0b3c2c702cd 0x59c3e9449f837e 0x104a092c859024a 0x2b0a0b3c5b90726))) (q (q (w 0x2bc1cf44a18a1a 0x14340d787a50c36 0x29cc26e84d7004e 0xb4420285a9097e) (w 0x174c2ea877b0b56 0x101405680168947 0x174c2ea877b0b56 0x174c3fc8b58894b)) (q (w 0x43c25144a78a1a 0x4c20284a5017e 0x15142fa829f037e 0x135c26d88f10aa2) (w 0x1dec2d585a9094e 0xea214fc5d30baa 0x29ac00980150016 0x6d4058839e8753)))) (q (q (q (w 0x1296172845e8947 0x6a2253c1250fd5 0x49432341a9824a 0x132e09286b68953) (w 0x196202ec12500b9 0x49432544e1824a 0x144e09286ba89e3 0x19122a1c1250d61)) (q (w 0x4941cd4551824a 0x15be092892c8737 0x3ea2bac12514fd 0x49432b40fb824a) (w 0x16160928b088b07 0xde22f9c1250cf5 0x49459b4379824a 0x189609289928beb))) (q (q (w 0x270a314c12510e9 0x49445d462b824a 0xef609283bc8c63 0x2ad209ac1250269) (w 0x4945c14635824a 0x19160928b0c8c6f 0x2e02323c12511a1 0x494138464b824a)) (q (w 0x84e092821284e3 0x392258c1250961 0x49437e40e5824a 0xeae09283aa8caf) (w 0xa11ac1250469 0x4940b24003824a 0x190e092864282cb 0x3d2071c12501c5)))))) (q (q (q (q (q (w 0x49400740f5824a 0x6260928188801f 0x2c2a075c12501d5 0x4142c94125824a) (w 0x18fc254406180c2 0x1846308863a820b 0x18ee02086ab0995 0x16e441b46598896)) (q (w 0x19ee1eb87608cd3 0x16d2017c3f9005d 0x2c02352c2830696 0x1fc2358c2ad07ca) (w 0x5b424346b58bde 0x1ac2243c24502f6 0xbe01e845f005e 0x1dec03581db0acd))) (q (q (w 0x2be422b83d10dde 0xf41d384631216 0xbc1ea83ed12d2 0x115413583a8805f) (w 0x178408180248d6f 0xed4288839a804b 0x1bb4046829c8d77 0x23659484c104f6)) (q (w 0x133a35ec44d069d 0x193c470870d1382 0x165236ec0c50d0e 0xe4c30b46fd89a2) (w 0x1cc109473b8b72 0x1c0446e81a706b2 0x84e13e85c3063a 0x1d3e181829f14c5)))) (q (q (q (w 0x9723b0ca970919 0x5ec03547798652 0x106c2c9417b82da 0x124c08985508eff) (w 0xd641da84350a2a 0x1a7c2f682cd059e 0x1a3c34687130d2e 0x173418e81650c86)) (q (w 0x13fc1cd411384fa 0x17b42e18515076a 0x1c2437c82cd0d52 0x1a7c35086a30d2a) (w 0xe6e18e827d0b9a 0x68e0d1837b0999 0x17c2249c4270725 0xf4400244cd918e))) (q (q (w 0x14ac10c416d82da 0x190e1df867a8a2b 0x3a33dc17500d5 0x6c31f4697863a) (w 0x28411681850c6a 0xd5c1ac899911ea 0x1a5446e868b059a 0x61613b86f50e02)) (q (w 0xd423cfc2250bf1 0x1084448822507da 0x7c00e82a086a3 0x7e2a189f8803b) (w 0x1eee1cc81d90acd 0x2bea3e7c2c713d1 0x14cc2f847d386ee 0x2ac23c82248fb3))))) (q (q (q (q (w 0x286c11247eb9486 0xa7c45681e11552 0x1fd628288688fe3 0x1fd42e148098412) (w 0x17cc38686f90feb 0x1fd2407c8550ec6 0x1fd640788c10dee 0x203e0d085331011)) (q (w 0x27ac26480a306f1 0x16642e485cb0da6 0x170c46486f70b36 0x20240ce88690a0a) (w 0x9ec05189ea9013 0x1bdc38486a901d6 0x14b4075c4c50b86 0x1c242f948218a62))) (q (q (w 0x208e38086f70d16 0x14b429880eb0fe9 0x3ae40788550ec6 0x28c1d883790cb9) (w 0x1c244f584c90be2 0x16642e485cb0da6 0x170c46486f70b36 0x1d8c075880886f3)) (q (w 0x19763e787e281d7 0x19062d982890c81 0x8223fac10704dd 0x91449b48098342) (w 0x20262998808901f 0x209e3f581e11485 0x96a415c1e115ed 0x138c007483791ca)))) (q (q (q (w 0xca4108860710e2 0x1bd448f868d0b8e 0x216608384d89083 0x2002049c0950125) (w 0xbac17a43018602 0x82c5a342eb8602 0x21c2105c76f0ece 0x4d449742f58652)) (q (w 0x2e8c504878a8603 0x175c3d281e10f42 0x1c8c315878a90b7 0x784521885a8f17) (w 0x8dc180485b8f4a 0x3243c5885b0f22 0x107c3c9832915b6 0x1a5434682750e46))) (q (q (w 0x1a2c46e86f5123e 0x384164825b0e02 0xb2442087928193 0x1e5412d80c90f4e) (w 0x89448540c98e46 0x324163878c8603 0x1e2e10f87a48193 0x1d9a42dc24516e9)) (q (w 0x118a064c0c9084a 0x10843e8485f88e2 0x2e645d18a7490d7 0x189631f862490df) (w 0x80a439c0ad16a5 0x186c21f852111f2 0x96413584550c26 0x18c2290c8ad09fa))))))) (q (q (q (q (q (q (w 0xd64036822f0262 0x10f427c894f06ae 0x20542e2873b0636 0x148445580e50bda) (w 0x1a343e0884d0eb6 0x193c38686a30d02 0x16e446086f70b86 0x1c8444688ad0726)) (q (w 0x140c4324521888a 0x14ac406818f10eb 0x148435c88ab0be2 0x193c38687c1088a) (w 0x148646086f70b86 0x100243bc0c113e1 0x10ac3c283ed10e6 0x1f0443a813d10ca))) (q (q (w 0x39440a8721111a 0x170c340868d109a 0x1c3435188c10dee 0x255243dc75b0c9e) (w 0x203443d88ab0d72 0x1bdc2e187c10a42 0x2d0453245219182 0x13f444681bb11f2)) (q (w 0x138c1d387f490f7 0x1fd60e484fd0abe 0x11c445582db10f5 0x1fd4303860b0b8e) (w 0x2b6c10880c1101a 0x1a343e085210652 0x1c844468681123e 0x1cbc46086f70b86)))) (q (q (q (w 0x175c50487c08a43 0x1fe44ba8a028c17 0x1ae45bf824b1392 0x3c04f81990652) (w 0x237413a88df0536 0x182c3e085c30e02 0x21344068697102a 0x1b22305c5210eb6)) (q (w 0x2cc057820b0172 0x2ef4235886f0a2e 0x20c2eb82fb0bca 0x1f0430587a5015f) (w 0x203434b88150a42 0x19228bc75b109a 0x80411082df01fe 0x1440168b550c36))) (q (q (w 0x20c17c893d002e 0x20841bc402d8bba 0xc6c01687a505bf 0x27c0cc819d034a) (w 0x237c14d800f115a 0x205428b88ab1082 0x227c40685c30d2e 0x1f0413a884d0eb6)) (q (w 0x2d941b943798a42 0x18fc0c084011216 0x129e2f884a7088a 0x22342dc8493121d) (w 0x1b6c0c381830712 0x140c01f85c30dea 0x21943e0852b031e 0x2234021877a830f))))) (q (q (q (q (w 0x10844d683d70ada 0x170c06084fd0a06 0x1c3434686f913e2 0x1f040c384a70e0e) (w 0x14845d4878510ca 0x12fc31c81830332 0x10e3ad884d06f2 0xbec2ac80570ff1)) (q (w 0x10c45582db0156 0x1e940cc83790f82 0x171c08a8abe8087 0x84445589f70d1e) (w 0x60c45687eb0652 0x1e9405186390086 0x9d41a9884d0eb6 0xde425f85210f82))) (q (q (w 0x92021c01b013e 0x1e8c30d82931686 0xbe404189ad0e8a 0xc6c01688ac804b) (w 0x13f42e1800f1082 0xde4426875b004a 0xb2c08780af1156 0x27c02187c10a42)) (q (w 0x62416d40258332 0x1f04426875b031e 0x205434b887506f2 0x96426875b004a) (w 0xa72016c5210189 0x148413a802d004a 0x93c12684a8804b 0x10f41248140805b)))) (q (q (q (w 0x47c0be40438692 0x2be107831280af 0x184c03f804308c5 0xdca021c5b90e76) (w 0x67416f411587e2 0x1c0434585f3034a 0x40440a41418b86 0x3d412981730166)) (q (w 0x1bdc38481410f4a 0x203440485c30f82 0x2194426875b113e 0x5e40b5806a8203) (w 0x25d4210888c82f3 0x140c0c4418790ca 0x926426875b0426 0x1c2429a86a90c8d))) (q (q (w 0x195c0cf819b0146 0x170c09389eb0dee 0x211c39542cb84ea 0x13f428188f11026) (w 0x92440a85df0596 0x1e94426875b004a 0x1fea165c4b50a1e 0x186c16582db8582)) (q (w 0x2194156825307ca 0x204c42342cb8202 0x2054446850316b6 0x9d4124842113d6) (w 0x27c25b82c10ff6 0x2d944858187002e 0x1f7408088650596 0x4061f68166802f)))))) (q (q (q (q (q (w 0x170a00bc72f002d 0x9416d4167901a 0x27bc48240258fba 0x8941f78b5108ae) (w 0x92639780171156 0x59c380839d0ded 0x2e6455081678342 0xbf4489852b0492)) (q (w 0x175c012872f044a 0x59a124c0171156 0x943978225097e 0x59e29580171156) (w 0xe24150819f0901 0x1b6c48f868b0ac2 0x166c2ce827904f6 0x170c4f586f50e02))) (q (q (w 0x170428188ad111a 0x2134153834b0dbe 0x140c42342cb804a 0x9d421089eb111a) (w 0x204c2da82cb0ff6 0xffc1c6809f09a6 0x2e641f789bf10ca 0x1cbc1128167113e)) (q (w 0x59e00b88ab0bae 0x289c439803f02fd 0x8941f684010bae 0x1fec390888d0fba) (w 0x1cbc00b88ab102a 0x25d44c8887282ff 0x22343c284fd101a 0xca43908a61001e)))) (q (q (q (w 0x59c3cf86b902fe 0x20542eb82490f4a 0x1cbc112884d0eb6 0x80a0b3c0171156) (w 0x19e407881d1035e 0x724117805d0496 0xaa4427835706b6 0x1a04327868d0d46)) (q (w 0x21cc47a87a50302 0x1a5c27e809f0166 0x9418e875b109a 0x8940c3816704ee) (w 0x17600b88ab0e5e 0xc7402e825d0f09 0xa7c43c405d82ce 0x105c4f5880d08ae))) (q (q (w 0x3541c6809f0fde 0x2be42e08975144e 0x5c455822507da 0x1743fd816704ee) (w 0x1cac39788e90f0a 0x17621087d4802f 0x1cda014c02907c5 0x14343ed4167816a)) (q (w 0x1084381417f8fbe 0x80e3418900830f 0x9262e783231539 0x874124811111e9) (w 0x1a2c46e86f50d2a 0x8dc09a41118e02 0x247c46e86290c12 0x173c37a87010d2a))))) (q (q (q (q (w 0x170a09ac2770646 0xddc326423791ce 0x2a543d34249880e 0xb6e4db8b148597) (w 0x110a16fc1490a51 0x149c2da4145828a 0x1c5c20042fd897a 0x94c2314313871a)) (q (w 0x1754436434982e6 0xfc40d6437988b2 0x52415a41ad945a 0xe761308862856b) (w 0x1ed2249c34b0569 0xb043b444a98856 0x741d944a98952 0x2cac359827904f6))) (q (q (w 0x9e433e43b38536 0x73a240c0a10902 0xe2c27384eb0476 0x28431e86ad0cea) (w 0x6940ce86db0d16 0x170c32686f50e02 0x12b427f842b084a 0x8f411983568477)) (q (w 0xe762ee839c8467 0xd5a119c2330ac5 0x12b427483690472 0x27c2228b2c884b) (w 0x266447a870f0332 0x1bdc38487010d16 0xa343a444bd8a56 0x139e1cc859489a7)))) (q (q (q (w 0x132a199c2810665 0x29a2275c5c90b96 0x2aec0c6849d124e 0x1f042dc839304c2) (w 0xe4c2dc890f007e 0x145e21087b9084e 0x170c37b87091455 0x164428183f88a43)) (q (w 0x1f043de84d10a72 0x34c29084fd0a0a 0xd341ef87c30e8e 0x1da42138445044a) (w 0x10843dc83ed0856 0x18342be84ba8a4f 0x41c478890b0dce 0x140c3e087bd074e))) (q (q (w 0x10843dc84fd0a0a 0x1eaa2acc42b0ed2 0x1eb404f80b70076 0x10ac3b484010952) (w 0x12a621087b907da 0x149c3e245598ab2 0xab41f28a690a2e 0x163a293c4270ab2)) (q (w 0x1ad429c855983c6 0xe9c08383f90ace 0x141428187c10f7a 0x145c3e2852109fa) (w 0xab41f287c314d2 0x1ee42138445044a 0x3c228bc5270842 0x75425d85278b02))))))))) (q (q (q (q (q (q (q (q (w 0x242c37381af0c1a 0x1ef41d3896912ea 0x13f428285030f82 0x1ee41f6842b0ed2) (w 0x12a22b1c5170842 0x1872254c5630a2e 0x7844c34517831a 0x18540a784768ac7)) (q (w 0x182e48b87468b03 0x115c3a3891713b1 0xf42ad461b87de 0x18a608384db09ba) (w 0x18f625b82910b69 0x1872254c4a90f69 0x17443cf463f887e 0x1e003810c8caf))) (q (q (w 0xe6c21a83b501f5 0x17ac2f68137011e 0x1a542e68165059e 0x1a3415586a10e12) (w 0x23e18e827d0d3e 0x295a07dc355001d 0x98424d410d864a 0xfb41d381f4826f)) (q (w 0x130456b84ca82cb 0x1c2414d8a2b011a 0x1bdc29685310d16 0x171c2e182190e02) (w 0xeb453a42cf9582 0x177c14882048737 0x46e2e7811a840b 0x134a1d6c1e11059)))) (q (q (q (w 0x7843cf44358b82 0x205c5ab88848937 0x11ac1a481730602 0x21f41f343498166) (w 0xa7c213879e8983 0x17de4be85f7103e 0xa7c2fb83ad0bf1 0x5a433d43ad92fa)) (q (w 0x17de0cf829a82d3 0x142411f835f09e5 0xd7e30f83d70ba2 0xe6411f80630b1d) (w 0x18e27b83d7031a 0x8fe2b485811575 0x284a0e7c239039d 0x58c2704239847a))) (q (q (w 0x2c7c3b6415782ae 0x68e28281a282c7 0x8f63f482c10ee5 0x15d4279c1a112a1) (w 0xe4c15c87890ed6 0xb043be85c1121e 0x30a27bc2a7047a 0x1e242dc839304c2)) (q (w 0x1df43c2832907da 0x1972061c31b0eda 0x58a284cba30652 0x8f43ff857509e6) (w 0xb1c3eb44f38a12 0x13cc08087f31746 0x10ac01f84f70186 0x68c4a98237049e))))) (q (q (q (q (w 0x1b6c34586d3006e 0x170c37a87010dee 0x108421384ad0a0a 0x17541d488da8187) (w 0x28120d1c79f0ba6 0x1bac4cb44f3814a 0x14261f687b689ef 0xc1c3c68bb70951)) (q (w 0x90413743079532 0x248a103c9df040e 0x12a2120c44d02ba 0x113457945819172) (w 0xbb617684a88cbb 0x12a233ac53b134d 0xa4c382426784ce 0xfb42ee83cd108e))) (q (q (w 0x19e651984a8879b 0x1f4233dc7d30991 0xcbc4c7467d8856 0x14143e8432f84fa) (w 0x5e400246838fb6 0x18342bf857d0972 0xfb44b487050976 0x109c28185050fb6)) (q (w 0x13f43eb8a150fa2 0x1633e876b0b86 0x15f61d385030fa1 0x170c2be80050fbd) (w 0x2b438240058fae 0x281c35a840b035e 0x1f8c08389690652 0x14141c984570fb6)))) (q (q (q (w 0xfb43e884270a06 0x1dac00284710fbe 0x1f2c2e184fd0cfa 0x199c01640058fae) (w 0xabc15481310502 0x5fc3ef86330392 0x12fc394835706b2 0x25a41e64281820e)) (q (w 0xe9c27a8517081e 0xc6c3ef81070bba 0x237437a868d0502 0xbd43f187d70e02) (w 0x1439482350f92 0xa0607087cd0f96 0x17ac2f885990cf5 0x1b4c3eb85330a0a))) (q (q (w 0xabe00286f70e12 0x1f8c14084ef0ed5 0x1f2c15387cd05ea 0x1f4415787db000a) (w 0x14d421783bc8503 0x26bc5158359151a 0xca42e38219140e 0x1c0446e86f5123e)) (q (w 0x2e1a157c6f70e12 0x10c060831b088a 0x1f7c13084150c2e 0x1c2437a868d0726) (w 0x1f5c2dc803f0dee 0x1415787e30bba 0xa0428182130f92 0x1ca43e587cd0fa2)))))) (q (q (q (q (q (w 0xef2002c7d1084e 0x10e1ac835d064e 0x1aa432580710a25 0x93c58e862b09e2) (w 0x21ac002407186ae 0x6ee0dd84a8800b 0xdc2140c6851331 0xabe00a800b0026)) (q (w 0x2fa0d9c1b30951 0xe3c16b4095812a 0xef62b383f9074e 0x261a1e6c2750d79) (w 0x118a205c507151e 0x247413a834f088a 0x2b7a207c5c7018a 0x3a423644158a1a))) (q (q (w 0x145e065897505ca 0x29222bec2c10f8d 0x12a20f5c1ff03d6 0x1d342da462b9222) (w 0x15262a484a88c67 0x14ac3cf821f0f09 0x19c27f82188c97 0x9e43458b628ccf)) (q (w 0xb3c380882304f6 0xdec15c876b0b86 0x1ddc38f8773098e 0x3dc105866c86f7) (w 0x1bdc13b82991042 0x1dac2e182cf0c9a 0x14cc38f87730572 0x19c27f866706f6)))) (q (q (q (w 0x8ac17c87668cdb 0x9dc0cc88210ede 0x1c7c3b982cf0c9a 0x14cc254852b09fe) (w 0x1a1615c876a8cf7 0xdec3368a510cf6 0x98c03384ff097e 0x1e1433385330952)) (q (w 0x259c5998b3886f7 0x1dbc2a9876b050a 0x1db42e182131082 0x14cc254826306f6) (w 0x1dcc27f86670a56 0xdee3c280670e3e 0x25c4482803f086d 0x137c5a08b330ef6))) (q (q (w 0x1dda21bca3f09b2 0x14ac46486678a06 0x14340df849f086e 0x1dac333800e886f) (w 0x1c7c3b98329086e 0xdec3c085c700ce 0x111451e44378f0a 0x100c57c8199013e)) (q (w 0x143448284df169e 0x1c9c0d785ee893f 0x248422b80d711c6 0xfc21385c1121e) (w 0xe0c1bf8777120a 0xc6c1d244df8a1a 0x2043b78a9b051e 0x10ec5d387670632))))) (q (q (q (q (w 0x151c47183e508b6 0x11f41a9876b093e 0x27c2e0850d134a 0x1c4c46e83ed0806) (w 0x241457c84450bda 0x1e1421b876d09be 0x171c1bd878100ce 0x10dc3b682b90f0e)) (q (w 0x29dc25440818f0e 0xb940658904851f 0x54411b437b88be 0x1e0419184ff06f6) (w 0x87c37489870ede 0x214c040878500ce 0xe944298224874b 0x192c0ca43a58102))) (q (q (w 0x1dbc2eb882b0952 0x170c38088dd043a 0x1e041bd84ff02a2 0x78442982250ac6) (w 0x1e1404083a50ed6 0x87c554406780ce 0x44608881348103 0x171c2b0832b10e1)) (q (w 0xea209ac6f5123e 0x12a2195c53b0a96 0x9a425441c38386 0xe960d083b284d3) (w 0x1c0434584ff084e 0x10de4a186f70da6 0x1a54348870701c9 0x8b431840e58d32)))) (q (q (q (w 0x394166812f045b 0x23c1ac81a700e6 0x23e13e831d0b9a 0x151429d837911c5) (w 0x1e243c2861f0a96 0x87c32b40e580ce 0x10e40728770834f 0x87c1ea857f0c32)) (q (w 0x152c29d88e3077e 0x39410f846081cb 0x152c29d88e3077e 0x1232072c225034e) (w 0x894300854b14ce 0xd841bd41a7843e 0x1dc41128987034e 0x87c072878900ce))) (q (q (w 0x69e42980e58f0a 0x1dc2166c30d0951 0x72416b430d80ce 0xd864d4879c85af) (w 0x12920f4c1e90951 0x31c3ce437b82f2 0xe4c20b40c78ece 0x1daa21dc3ed0b72)) (q (w 0x27c01d449f8cfa 0x151e16087e689bf 0x12a22b0c36f0805 0x1a2c1d942218442) (w 0x15fe37b86d30e02 0x170c37a868d138a 0x25ba325c27509fe 0x7341c585cb003e))))))) (q (q (q (q (q (q (w 0x49419986af011a 0x14c44198661059e 0x1c0434586db083e 0x9d437a868d138a) (w 0x192c3d781a5033a 0x1bdc38484270852 0x196200fc4ff0b86 0x17c42648b7b15d6)) (q (w 0x1b4c25687af003e 0x13fc2e186f70e12 0x7e213864b034a 0x12a2092c13b1431) (w 0x5c416413b83fa 0xe4c23141cd8fbe 0xe2e0ac823683fb 0x12a2325c2ad0625))) (q (q (w 0x2e3c275465792ce 0xb2441646598a6a 0x5e4748785002e 0x1e1400b82c70fbd) (w 0x16e424b401791d2 0xc661078318892f 0x12a217cc2f90951 0x6dc2544305860a)) (q (w 0x98e13184a8836f 0x12a20d8c1b10951 0x6e425441ab8356 0xbce17984a88373) (w 0x12a217dc2fb0951 0x153c254454d8a9a 0x14f629e84a88a9f 0x12a218bc20f062d)))) (q (q (q (w 0x88c254422b8456 0x155e2ab84a88447 0x12a22aac5550951 0x154254405380a6) (w 0x89e11384a880ab 0x1cf2114c2290951 0x97c2544667841e 0xc4618884a884bf)) (q (w 0x12a20ffc1ff0951 0x83c2ae405180a2 0x15062a084a88abb 0x12a22adc20f0ab5) (w 0x95c25442018402 0x7ee0fd84a884af 0x12a2026c04d0951 0x106c254466d93ea))) (q (q (w 0x19ee51284a88837 0x12a233eca0b0951 0x954254469194f2 0x1a6656684a884ab) (w 0x20e2350c7570951 0x85425446ad841e 0x1abe52284a8842b 0x12a2359cb190951)) (q (w 0xe5c25446bd9622 0x20e04184a8872f 0x12a22bbc5770951 0x25dc25446c98e8a) (w 0x1c0e47d84a88dcf 0x12a22dfc5bf0951 0x2ac254421b8436 0x1c5e3ba84a88157))))) (q (q (q (q (w 0x12a2390cb690951 0x26b4254447d88fa 0x1cbe50484a88e57 0x1a239ecb390951) (w 0x15ec2544069841e 0xc2e18584a88af7 0x12a209ec13d0951 0x15b425443fd87fa)) (q (w 0x63e0c784a88adb 0x12a201cc0390951 0x2ef4254406580ca 0x51e0a384a88e8b) (w 0x12a2250c4a10951 0x2bdc25441218242 0x1d5e41584a88e9b 0x12a23adc8270951))) (q (q (w 0x71425443db87b6 0x1da64ad84a8838b 0x12a23bac77f0951 0xee425441e783ce) (w 0x18a610786288773 0x81a16dc20f05b5 0x10542544207841e 0x7ae0f584a8841f)) (q (w 0xf0c17981ff0451 0x1d941d785e30782 0x1c9a114c5ab07fe 0xf06009800b0df6) (w 0x1e721e1c50d0bdd 0x12a63cc84158842 0x13a21e0c0150781 0x198411984250902)))) (q (q (q (w 0x22c41f81410dca 0xa6c1b3801d04f2 0x13c093864d0542 0xdc380868b11ba) (w 0x1ebc25686f50db6 0x13fc2e186f70e12 0x8c0e784e8803b 0xda40398b268047)) (q (w 0x23742568357046e 0x13e27f85c30e02 0x1fca015c02b09ad 0x9c3a1408b8582) (w 0x152433c84d7169a 0x3340848878804f 0x1642066c8050526 0x2d742754109941a))) (q (q (w 0x122c22f41418bea 0xe141d082e5093a 0x820e7c3ff071a 0xd4c13a8b9d143a) (w 0x8ce2af82d68043 0x230438480a70281 0x18c447b8582814f 0xb5e193832504ea)) (q (w 0x29e46080a1014d 0x2a8a1b4c34b0f75 0x75c2c4442585ca 0x4e423941d78972) (w 0x12060cc83c28273 0xee20d9c1b303d1 0xa3c16183a904c6 0x17ec2e985d511b6)))))) (q (q (q (q (q (w 0x1e420f4c54d059a 0x1d5c3d2428f8d2e 0x7842a68062859b 0x1ea4064879c8773) (w 0x1dd2245c3d7074e 0xf3c2a784d785ca 0x15cc30c85db0f36 0x13a6130818d10c6)) (q (w 0x1a212ac3cf04a9 0x19ea275c33703ee 0x7dc0bd861704aa 0x1e4212ac3370bba) (w 0x1e622c4c78f011e 0x2cca2fac7670856 0x2dc05880bd0df6 0x4f60f3813d0c9b))) (q (q (w 0x1e3a33cc22512e9 0xb44200467b8916 0x13bc49f87a88df7 0x4543d086fb0f4e) (w 0x7940de81bf0ace 0x96c37b8709054a 0xb1c3b383990c9a 0x6f615c878f0916)) (q (w 0x7963ce8aab0cf1 0x8d418e82650f4e 0x1c8c0de82850f22 0x1c0446e86f50d1a) (w 0xb1c3b3864d04b6 0x7920dec2b90f1e 0xbdc3c8831d04ca 0x1c0446e86f50d1a)))) (q (q (q (w 0xbd43d441e584b6 0x6f40f287a709de 0xb1c15c87670f1e 0x6f6326825b0f2a) (w 0x1e920b0c1610ecd 0x16220dec793037a 0x1c8c3d382b9027a 0x7960de87930f2a)) (q (w 0xd7c2d8811b0f51 0x4f41cc873d0f22 0x2a54326825b0dea 0x1e940de81e50a9a) (w 0x86a08dc78f0916 0x15342f2830b05b2 0x46e15c811a837b 0x1e742af8a47108d))) (q (q (w 0x122c19480c90c1a 0xe64068878f0f52 0x46c1f082870572 0x96c37a891f0f4a) (w 0x16f43c8411b8f26 0x1e742af83ed120e 0x2104064860d0f4e 0x247c3ca87230916)) (q (w 0x1ea41cc825b0dea 0xc8c0c240d181a2 0x10bc30241858b9e 0x8d616085f483cb) (w 0x46c3c680d10f1e 0x61408840d18f26 0x34606887a48223 0xb421afc5490a15))))) (q (q (q (q (w 0x2ae3ad80ab0242 0x17143c883d70c65 0x8642f588cd0f52 0x14ac3d3879b022a) (w 0x16fc39588f10d92 0x1c240838391031e 0x486068825b0dee 0x19dc59481d10665)) (q (w 0xd2e1a5867a831f 0x28ac23a81e50351 0x247c2e38135132a 0x4d637b87090dea) (w 0x4d43d483430739 0x6f43d387af014e 0x6940ce86f70e12 0x1a2c0508b290dca))) (q (q (w 0xb043b3825b0e02 0x4d63ca87230f4a 0xee43d380a701c5 0x6143d486a70b52) (w 0xb043b381350f22 0x1c8c3d2835f0f42 0x1e3412d86f70f2a 0x29e0cc87930236)) (q (w 0x1e94274818f0281 0x1e8418d8325033a 0xbd4090800f0f52 0x1bd434687950e46) (w 0x237c0cc86f70e12 0x1e4c12d87010d16 0xa3a071c11b0f1a 0x1e943ca87230eae)))) (q (q (q (w 0x1e3407187a70243 0x29c3c787930236 0x1e9c0de87a4814f 0x29c282879881c7) (w 0x4d61af87a4814f 0x29e0cc80a70f42 0x14ac2da81c50229 0x27c2f5844509f6)) (q (w 0xa84139859b1312 0x41c05587a70536 0xd2c06886f70e12 0x1a2c05389990f22) (w 0x46c3c6825b0e02 0xf2c0a082e48157 0x641c08053107e 0x1c8c1f781150f36))) (q (q (w 0x14ac4c484450f2a 0xc2c200859b0bd6 0x262404f87a5088a 0x1bdc384829b0542) (w 0x29c4cc879101a2 0x1e3412d87010d16 0x38c05587a10236 0x1a2c05389990f22)) (q (w 0x46c3c6825b0e02 0x142c1f8802a80a7 0x13ec3d285b5007a 0x1e84222852b020e) (w 0x1c2431789890bd6 0x26643c8834b0dee 0x27c14d859b04e6 0x96c380868b0542)))))))) (q (q (q (q (q (q (w 0xe0c28387a48057 0x9cc1a5881d022a 0xac3d385d70536 0x1c0434589990f22) (w 0xb6a053c78d04b6 0x14ec267879b06ee 0x2ae3d0852b0a96 0x16dc33080190229)) (q (w 0x17e43cf82d10852 0x29c3d281e10156 0x27c01587a70bae 0x9cc2ce827904f6) (w 0x266414d82a10f22 0x1c0434587950e46 0xd2c12d86f70da6 0x1ab43c840198f1a))) (q (q (w 0x1ad43d383190756 0x11c12d87a5153e 0x1bcc04286490332 0x1e84083839111e2) (w 0x1e54391819f0342 0x14c06880190336 0x1e7a00cc11b0f1a 0x8942b1402b952e)) (q (w 0x14d411c856e80a7 0x17b42f885990b96 0x1b0c03840a7963a 0x1d9a055c24d005a) (w 0x2ac0aa80d18582 0x1c8c07d83550f1e 0x1c0434588dd0f2a 0x1e9c12d86f70e12)))) (q (q (q (w 0x2ae3c987a500a6 0x1ea413085bb00d1 0xcb4034c7910f1e 0x38e18d8321064e) (w 0x1e3c07dc4df1295 0x814160847f002a 0x2d9448586f3096e 0xeac22287670f22)) (q (w 0xb427880a70d86 0x38c126824f0a1a 0x1c8c1ac88370636 0x1bd436d80190f2a) (w 0x1c24380868b11ba 0x1e9c3c9825b0dee 0xa5c3d280530632 0x1e3c07d86b4814f))) (q (q (w 0x1bcc25b82c1035e 0x38e2868b651216 0x1e6c07dc4810535 0x111415683e51312) (w 0x1c04345876701c6 0x1e9c12d86f70e12 0x1a2071c7a500a6 0x18d42ba8673063e)) (q (w 0xc6c07186c302be 0x1c8c05380ab06ae 0x1c0434588dd0f2a 0x14c18c879304b6) (w 0x1e62034c2970f4a 0x268c00c80690a06 0x25d4269864c80d3 0x1e92053c3ed0b82))))) (q (q (q (q (w 0x20614f82250102 0x1e442548b5b014d 0x11142178a070646 0x1e343ca8a2b0c6e) (w 0x1e4c04087a700d2 0x1bdc38486f5123e 0x10140e384a2814f 0x1e6c295844509ba)) (q (w 0x17642f585ed0ef6 0x16a42d585c50bb6 0x38e01f81008157 0x1e3a08dc7a90952) (w 0x18dc053842f158a 0x247c384811b1456 0x1e5412d86f50dee 0x1e4c04087a70032))) (q (q (w 0xb1c3b340818852 0x1a6034878d0102 0x23c28682cb0e05 0x1e443ca87230f4a) (w 0x1e4c15c878f072e 0x72c43b408180d2 0x2143c88639019a 0x16bc25b83750d2e)) (q (w 0x13641c185030036 0x1e6410780c511be 0x1e942a4850d08fa 0x12fc00c87950e46) (w 0x1e3403481bb0f26 0x1a2c37a868d0102 0x2412053c25b0e02 0x33606680d7019e)))) (q (q (q (w 0x60c1c4841d0f39 0x44400d87a90c72 0x3343c888f51332 0x16bc25b8375010a) (w 0x13643bd83830956 0x11f43cc803f041e 0x1e942a4850d0786 0x12fc00c87950e46)) (q (w 0x1e3403481bb0f26 0x1a2c37a86db0102 0x29c3c7825b0e02 0x8544b685b48103) (w 0x70c326828307fa 0x1c5c05f40a78b76 0xff435083f107f6 0x23d43c886df07e2))) (q (q (w 0x1e3412d87010d16 0x29e04f81c5014e 0xfc49083890f39 0x24440581c90f32) (w 0x3dc16c40918b76 0x1bcc1c680cd888a 0x1a2c47a87910122 0x1bd438086f70db6)) (q (w 0x12dc326878d04b6 0x29c25585af096a 0x20404f80690032 0x24841b084b08123) (w 0xfc58b842d0a06 0x1e9423e877b0f32 0x1e4410d87a70b8e 0x44436d8709019a)))))) (q (q (q (q (q (w 0x1e3412d86f50dee 0x168c25a84b70c9a 0x12fc00c87950e46 0x20404f80690f26) (w 0x27343d240a78f52 0x1c0434582a10332 0x29c040809f04b6 0x33e0e181ea819b)) (q (w 0x181c503842f0d75 0x1e9206bc9950b8e 0x3343c6864d0942 0x24604080690122) (w 0xa1c06787b70f21 0x70c32683ed09b2 0x334064878d0f3a 0x20403487a9014e))) (q (q (w 0x2443c7825b0dea 0x25b42dc85b4814f 0xff414384b7042a 0x2dc05e864d018e) (w 0x2f447a878c817b 0x9f418e82ab0376 0x1a34040809f00d2 0x96c380868b0dea)) (q (w 0x29c3c980910f1e 0x2f604f88de814f 0x96c380868b0102 0x195a048c0910f1e) (w 0x2443c6864d03da 0x20403480a70f22 0x2042a487a48103 0x131c11d406980d2)))) (q (q (q (w 0x166c39180819192 0x1c0434582a113d6 0x13fc01d879504b6 0x34400c80690f42) (w 0x6427f803b0f1e 0x1e9a048c0690f42 0x23d43c88091059a 0x96c380868b013e)) (q (w 0x1e8427f8120814f 0x1e9c3c9801900d2 0x39c0b08358819b 0xb6451b823f0636) (w 0x236c5c6802b0b76 0x1e4408887a91696 0x1c8c2a6875703c2 0x1c0446e80190f2a))) (q (q (w 0x1e3c3d3879304b6 0x3363c687a5019a 0x10c432d82990491 0x12b42e585ed088a) (w 0x1c2403487a10032 0x33e048825b0dee 0x98418d873b0951 0x1ea400e85c5009e)) (q (w 0x144c51585ed0cfe 0x1e5429887a50aa2 0x1ebc37a86db0032 0x1e4c12d86f70e12) (w 0x33406780690f42 0x154200ec78d014e 0x7426485f10762 0x12b427f8795019e))))) (q (q (q (q (w 0x1ebc05386d30032 0x96c37b8709019a 0x7603487a10f1a 0x12b427f87330991) (w 0x96c37b86d30032 0xeca067c0690f42 0x179c21380d1811a 0x6427f8445019e)) (q (w 0x1b4c380868b0dea 0x1a43d087090282 0x1c8c3ca825b0dee 0x13c00f8022819f) (w 0x28ac4c4829b033a 0x150c33f86e3019e 0x2c3c5ae86770a26 0x2443d7801d0282))) (q (q (w 0x1a2c38480a7019a 0x1bd438086f70db6 0x1e4c3ca878d04b6 0x1e8400c84ad09fe) (w 0x84c3c7401d80d2 0x1c8c34c82bb0f22 0x1a43d084ff0f26 0x72011c01d0032)) (q (w 0x1802027c097058e 0x7454a82250f16 0x1e3a048c8d5009e 0x1e7406480978572) (w 0x171c2f4844515f2 0x13fc36984c906ee 0x96c37b8709095a 0x1e9c03487a10032)))) (q (q (w 0xa053c01d0122 0x1e3c18d843d00da 0x1ea42ee88350d5e 0x19340c081ff014e) (w 0x1e44011866d0ece 0x1c8c0c988cd0332 0x1a43d080190f2a 0x96c37b8709052e)) (w 0xe00e80910f4e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10182728842672787832839),(1,7084396486803568558108),(2,7084360440960562659373),(3,981886983952621701),(5,128657491853445),(6,107598382910852910686158853),(7,31434506572966152534138886),(9,128657491853459),(10,128657491853475),(11,240),(12,105563586084892),(14,864790094970978332),(15,309516143387879327719340867605),(16,869294787197820956),(18,131945757843500),(19,8892375604548789805100),(20,108314177724565),(21,1148557009979539552),(22,14610114067294798987270),(23,348491351604534915182358469637847099687008),(24,837725059920863261),(27,1612345848116297735),(28,77380144817407475758522412),(29,57178296066068),(30,132506789388390),(31,1630311),(32,1459208065542299652),(33,517282369375181913734801562681486497546246),(35,129757741351014),(36,125909316288644),(37,9445818464106941358256),(38,86321394720812),(39,864776896872022044),(40,86321126219820),(41,139104396025952),(42,112710479093804),(43,58035412935928474223419536),(44,4686036001307274682413),(46,1053962173935091785),(48,5192925804921273150651017595068519),(49,9445881521099398545510),(50,11879563308),(51,83571407069208),(52,125906967560220),(53,11678236816),(56,4237577169921611907014013183625775077092687878),(59,13909408013969573388314),(60,940903647464734996543281537146),(63,1153043565162668128),(64,170161456297030596654427757911332475838470),(65,102815277228076),(69,117658012532790),(70,68629448161616872110954949991909859334),(71,37781367125941306433830918),(72,1139516269310345244),(73,9224227824150619791507),(74,6641634096640846635140),(75,99516271738908),(77,4686036000205548462125),(78,102815008759955),(80,169328347652115),(85,940911508139186390366357004316),(87,7084401006900703100973),(94,169334790348853),(97,3800484182883068911648),(98,169328482099236),(99,7895909108656132816919),(100,702631366697082908),(101,125359091278028),(104,4605644311052137225684103372483434435972603910),(107,7748821341412801900150771467927596),(108,65894390214805522660679826),(109,819742003801809042),(110,963870386419859607),(111,117659959255191),(113,140202161791072),(114,139098422247448),(117,9371513511723756068893),(120,8560081975006121369749),(122,309515538740393999324317917212),(123,1878069770264682516),(125,11364279846123264712754),(128,140202162569312),(130,163421989087109479419942584324),(131,15369789542),(132,5152328797761643518937548941820078),(134,11437481260996379426863),(137,309517956813362631720034557958),(138,14161297540),(141,702630818015346716),(142,11806353092076055748637),(146,1396168114978594847),(147,57178296066084),(150,12080390196),(151,96725650673923516201844767),(153,14094708658021261910047),(154,8449347461866615832604),(155,1148550411902967904),(156,12913288357382577635351),(157,102816082649132),(158,102816484737068),(160,14611532742962621194306),(162,75566055071195379098968215),(163,75565907353110007013204012),(164,15772442726),(171,14462684238689358585862),(177,100059182432280),(178,1022603456898550883340836593717),(179,9297888680411887976572),(180,95668317429856),(181,88521357598816),(182,9445701354021337686112),(184,1153060609606656188),(185,88521223381088),(186,88521223315552),(187,106113677893728),(188,95668317397088),(189,106114550341728),(191,128105185050676),(195,963859390498111561),(196,37782695296021511952326662),(198,140203907735654),(200,9224480046622017118371),(202,486445391383273517),(209,9445872506201079021664),(211,16979787800),(213,11074297900),(214,125356473622676),(216,99516876611628),(217,1031444174589943852),(219,12148056108),(220,11074052140),(221,15369281580),(225,125906229436460),(226,1062975421308510252),(230,16107700404),(231,633902075796017814904631869536),(232,1324114368627269666),(233,8560081979953923776648),(234,11208515686),(235,1108018014853652582),(236,12282290278),(237,96218475946086),(238,1071984266945257574),(239,100617059360870),(240,17249050865),(243,102816485113900),(244,9445872508948650041388),(249,4686036000204541804589),(250,8377244297794979301006968348926005),(251,141304358510688),(252,520003631430057976609522833652068470923270),(253,96218744381484),(254,9445881504604978675808),(255,102815814148140),(256,129205167022124),(257,468429890140913709),(259,609136625364710828609026965549),(260,4612172464368526991396),(261,5608481266640972120088),(262,9076870068534930620518),(263,1112521614951227436),(264,11437553318590417379366),(265,4612154428526722211846),(267,7748821341412801909143127047127085),(268,69827377856616),(270,1441221704109482016),(271,141304224686176),(272,6936768498718703976492),(273,8707709976289287110700),(274,16980353120),(275,8707709976289286914092),(276,5152356036976053367297404705210412),(277,8707709976288884260908),(278,1807979101248653754374),(281,1044943972651024423),(282,12282200092),(283,57178967228448),(286,4496736280),(288,4612172460517820334109),(289,1396170314471628838),(290,141303418986592),(291,9224425999028509573298),(297,14832345184),(298,77078097667814419084345388),(299,132503030849580),(300,16980598910),(301,25234210844),(302,292768064330965017),(303,12953460780),(304,141304358903904),(305,16174686252),(306,11437373174605591011353),(307,132504104607788),(308,9445818464105128927276),(309,139103053652064),(311,9076870068534930358374),(312,2576175535201395697160257873846278),(319,14499438109751106387972),(320,563000534916046884),(335,16980599013),(342,14832738400),(343,128657491853511),(346,9076856545638803193958),(359,314474552747727214167479173126),(360,139103926198300),(361,1139543212648046694),(363,170157966931473175581349521817321548677126),(364,128657692524572),(367,9224444023324234039398),(370,132505178579040),(373,851279839670779932),(374,106115557187628),(377,103916399665196),(378,113945944534679554886213687),(380,103916399468588),(381,139100906020908),(382,74357608821868127157780643),(383,869298635421351964),(384,139098489774176),(386,106115556941868),(387,6247608613922237261277643745484828),(389,1085496715362746412),(390,105563317854232),(392,139100905775148),(393,8117513247320467243159),(394,6899897525270080618520),(395,9298010295745849294893),(405,9335137999113988604031),(407,1414200105942573098),(408,206723488415808),(409,1396146123604926483),(410,106115691405456),(412,9408965510002818605158),(415,842273747377504358),(416,7261984084060103718817456974274598),(420,77380587534760544373514336),(421,135800155848732),(422,141302211256416),(423,4686035995256739479588),(424,633902076238838756257603256393),(429,11806208975237772714001),(432,963856089077047324),(434,89070240825411),(436,132506923229286),(439,108312768168068),(440,109412279795844),(441,116009349562500),(444,140754468765915),(445,77380144776884424826626144),(446,12913153249393756520478),(450,125358017388676),(453,468410099535421465),(454,14765670533),(455,1753287),(456,15638241382),(457,140202699579488),(458,9445881521096176820326),(460,16175145062),(461,139104127639596),(462,9408924949568222445664),(463,112710814679172),(466,881506399096678752654555717638),(467,16577650790),(468,9335106463470297022591),(469,123324343008709994086834221),(470,1139536612692566080),(471,128657626185932),(473,881506399096678752654555643910),(478,1085496718383169638),(479,140202699612256),(480,128657491853464),(481,132506923606180),(483,122060220588179),(484,13758603397),(486,38388006895662307666591773),(487,140202699120736),(488,122609976205408),(489,122610379268192),(490,132505178087520),(491,17114783846),(492,121510061940832),(493,66498963701480193887723564),(495,141302076940384),(496,15235047526),(497,108314177724548),(498,14832853088),(499,114912656490593),(500,131955422757008),(501,132504104607902),(505,9076784490794282647705),(506,1108003719121936531),(507,9224480046622621212819),(508,132507192090726),(517,9445872508951871660134),(518,1022576860456646808565098930229),(519,5192693037735405904450106994106404),(522,117658213752860),(525,132503030710316),(530,77380144830940816575168608),(538,9224403479381037998243),(539,3800484196076403138566),(540,140200686117008),(541,140202162176096),(543,140203773485158),(552,9335137998565373460582),(554,139103053766752),(555,122610245099616),(559,1153042464845856864),(560,1153043565163184224),(561,1153043565162791008),(562,9445732885816805687392),(566,999920077515260000),(567,9298154428527721807969),(569,12913288357382577635358),(571,1004422578033639521),(572,1157564758318645345),(573,1157564759123951713),(574,132506520682540),(575,8892384613399527178445),(578,77380144830929269756911718),(579,72846340857886445178503264),(580,16912449633),(582,1153060609606516832),(584,10268450870),(585,8670915573381856641126),(587,9445881521099197046880),(588,633902378470293667069172629600),(589,1139548160853377120),(590,1153054010657841248),(591,12080840756),(594,9445818454209524400224),(595,517267249974780945074441979129290299588612),(596,14362574876),(599,66498668179745455781355556),(601,140203772993638),(604,132507191599206),(605,129757741342822),(606,113949707990238812447399989),(608,633898146676459638311309901921),(609,3539048),(613,1783483732595408962),(614,68726725345372),(616,16174686366),(619,633898146676459623464479490092),(623,81920596041781),(624,1765436344710070278),(626,38388006913682203868504096),(627,9445818464105330507878),(629,631423776094740231889437327405),(630,15637995687),(633,11363649242107526488089),(634,1148550411500175462),(635,11364221272378262659097),(636,1396149973036736534),(640,107598382906348209667743789),(644,1860104852127309879),(645,1085497267937640550),(649,1837526928123854914),(650,130300651741288),(651,596756015898616605217167433824),(656,69827377823836),(658,1153060608667033787),(659,596759340998076883916916203669),(667,619044377214654560521313239220),(670,132507057872940),(672,130307900350508),(673,1769972933713297474),(675,105563384447030),(676,132507057823788),(678,139104396091436),(679,132507057627180),(680,32040076413534073833144348),(681,6973553838894898053144),(682,130307497500716),(683,139104127393836),(684,77380144857966264441954469),(685,9298240007368015970349),(686,9298226494919463764013),(688,945844992122962052),(689,139104396026076),(690,100616521982053),(691,9076883580983482564710),(694,125907235553324),(697,1153061708111528038),(699,132506519912492),(700,1753113),(701,9445818464107208949804),(702,98966314598452),(703,113945095876349279642877958),(704,1153060608666984492),(705,63140865341164277717481730080164151302),(706,53171270007002193249724695823788670982),(709,117658213384217),(719,1715938534814793778),(759,1085496718383685796),(761,7708078258234492957876059268947974),(762,10470227996),(763,1387137825644060677),(773,8191322758107861573784),(774,1108016365787439206),(775,9076883580983482826854),(776,1126020867551567974),(780,1153061708313116862),(781,66499000721085625829359712),(784,77380587633865029775368294),(785,141304223744064),(786,1338799979950018800216235059494916),(788,623992510409806742201983352877),(789,633898146455067160037127495724),(791,14020912673430744506413),(792,1807988108997664309254),(795,940872817863780186873699606556),(797,32039854976034099578814468),(798,9224480048271284723875),(799,77078245480484180512456806),(800,74356870898064183277281432),(801,77380661420846271743967328),(802,262470491963567748312358699024),(803,262470491963644302907209203716),(804,15089733908562725355524),(805,63476169505571957623677024),(806,12148031637),(807,3449141),(808,8449496083956478656540),(809,3547421),(810,9076825023190928900248),(811,8707705475438841454636),(812,51177813443485912893596544747530403844),(814,106390084249006641032732701),(815,1711489362825265260),(816,163418362088262686699541282820),(817,3252501),(818,4612140932570844381229),(819,6420237143906712584237),(820,9408897949412814897330),(821,3350811),(822,842272647127662636),(823,1085497817693896828),(824,1139539363417817152),(825,1441187618577834029),(826,9335137999113988505652),(827,3252519),(830,6936818041613072826412),(831,3350833),(833,125356406022196),(834,100615514914840),(837,3547445),(838,3383607),(840,1139543211641413676),(841,3547447),(842,3383611),(843,31434506572964503266697222),(845,3547451),(846,89070240825351),(850,9224389965831564861542),(852,208915598630941),(853,3252549),(855,9224227824150619906092),(856,1144042963044647008),(857,628940037776854930082711453740),(858,8892375604550803603620),(859,9335106465118758625376),(860,141304223744096),(862,1085497816954929196),(863,113945944534679554886213691),(867,1085498365368909926),(868,1044961021389996076),(869,1139539363216588896),(870,3514721),(871,89070240825416),(873,3416421),(874,1071984267951890534),(875,9335083946571134697635),(876,1139541012483932224),(877,3383655),(878,37782916814578032423903268),(880,128657491853384),(883,1139548158436810796),(884,1153060607593242805),(885,1387141124380139545),(886,1860053722890649650),(887,1144003375592931454),(888,1053967671761666148),(889,729668911339962396),(892,3449209),(894,9445818464106941382814),(898,810737003167514676),(900,3416445),(901,864780198695960640),(903,208915598639163),(906,3137845),(912,68916040527925908434092076),(914,819744202422255670),(917,1058473471150161964),(919,1153060609606508588),(923,1134996176338190460),(925,9445881521097653338208),(927,77380587498735047969079340),(930,1139548160517185580),(931,122060220809366),(932,9224480048271284650147),(934,1153060609002528812),(935,9445872508951535820981),(936,206715501715493),(938,986391133604241540),(939,139104395681836),(940,990907378890457220),(942,108312365498509),(944,1148557009979146336),(946,120960373399714),(948,9335178522163913654316),(956,571992890495377433),(957,128658230165701),(961,120960373244061),(971,120959433859220),(973,1053962173263609884),(975,1153060609606910048),(983,208915598762085),(984,1139548708125704244),(985,16846004372),(987,15237978994261218517047),(989,1108018015256371302),(991,4706086063828190778430120910037028),(999,17047134334),(1002,1053962173935091798),(1004,1711436584656273453),(1016,139654957146238),(1026,138004078829755),(1028,563007134804385837),(1030,16107995241),(1031,8892402629997260972128),(1041,933444572279579254039859404806),(1051,702597279219187740),(1053,130306222432404),(1056,933445177627932783490850267142),(1057,12885696576),(1059,1126024166086426726),(1060,15906521293),(1061,9224480051571094864050),(1065,10201341976),(1067,1245281),(1068,1062977070777532518),(1069,8892199942722308800608),(1071,1153042461624107103),(1077,12080308276),(1084,75566940555442764048277682),(1120,3416373),(1124,68727664902248),(1126,208915598770235),(1129,864796144299327633),(1132,1396220897979195442),(1133,140754468954238),(1134,3547457),(1135,169328482099220),(1136,3481957),(1137,1053962173263577112),(1141,4685765758938132119590),(1142,3121473),(1143,4612235516959917588512),(1144,127558718603397),(1145,83569930969112),(1146,169328750534676),(1150,1148539965200285846),(1152,1387164214124494893),(1153,208922041360492),(1154,1753240),(1157,14765203603),(1158,208923115102330),(1159,135254830145734),(1162,135254830145686),(1163,100065961246871),(1165,15637184584),(1167,3383679),(1168,135254360244374),(1173,1445689568937787414),(1177,1711437685778554909),(1180,12215058486),(1183,1711437685778587693),(1184,90716420767796),(1185,25233776741),(1186,10268180532),(1187,2629941),(1188,11878793260),(1189,14765744276),(1191,1396149973036736550),(1193,57178967113760),(1195,1153061709319864540),(1199,2398355981898612973593),(1204,125908175495301),(1207,1612349146651205702),(1210,14765711508),(1215,4685765761137155276832),(1217,7748194942241065255946335701008450),(1219,1153060609002873052),(1220,208915598639155),(1221,1603340847884836900),(1222,1720444882952634419),(1223,11585127269531094761514),(1226,208915733127276),(1228,169328750534692),(1233,10469777436),(1234,1085496718383685828),(1237,1062977070778040483),(1239,1441221704109449264),(1243,139102919360660),(1244,125908847050957),(1250,170427993702407),(1256,1441187619047448601),(1258,138550612820022),(1259,141304224292960),(1262,17046683673),(1266,120960708944025),(1267,16846127252),(1268,17046896766),(1269,57178161823764),(1272,1396146124611698710),(1277,4612122903329330618397),(1278,9445872512250876231885),(1283,1720444885033271358),(1287,9224389968582155886770),(1290,1108007568553484435),(1293,17046683745),(1295,9445872508950931939516),(1301,208915733127260),(1306,837769594772398143),(1307,9445881518900375281854),(1311,1062977070777671843),(1317,12214607926),(1318,9408839397670125191322),(1319,102261628657722),(1320,15302434957),(1322,4686035998006323896349),(1324,100066363891861),(1333,1053962173263904832),(1334,2875675),(1335,1053962173263806516),(1336,77380587593326033307598900),(1337,1139541013557887076),(1338,139104127500332),(1342,1053962173263822902),(1344,4685765761137155244052),(1345,11806488200064876650521),(1346,1139539913710731452),(1347,14093884496543291547707),(1349,1860125193092489266),(1352,9224480051020600803506),(1353,896319142197739652),(1357,1441205211435089949),(1365,1441205211435089945),(1366,14765195412),(1367,1135035763589218428),(1368,9076856556085707235506),(1371,1157550457016320096),(1374,1603406818917769252),(1376,15200689142615601750066),(1379,15235317908),(1384,1031424381300129846),(1386,125359091237068),(1392,1441205211435032607),(1394,14765416596),(1399,140754468692156),(1400,1139548708125507612),(1404,14765711556),(1406,74356870952116174965637269),(1408,1144042962843959422),(1410,114859317003563826093137970),(1415,208915598680155),(1417,15385071003414905503812),(1422,208915598762029),(1424,982944340424173133789904551940),(1428,119989614136321549866778630),(1432,15301681255),(1438,1153060609606910171),(1444,128658230182036),(1453,138004079018171),(1458,125908846583941),(1462,1085497817693896837),(1463,6678451023594399088668),(1468,4685765761137155219481),(1471,1441205211434975261),(1476,572025878931382317),(1478,1148557009375559900),(1480,138546787459173),(1481,107598382910851810972770309),(1483,76473450488750592482312220),(1484,139104127500388),(1486,102266795630643),(1489,1387164214258737197),(1490,12886147136),(1491,563000534916046868),(1493,8707908163813304991892),(1494,58493130969887786238063657035741003806),(1495,117660629598233),(1497,105560163524672),(1498,105563317608512),(1503,1697925785169862676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470949 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c33686570c99 0x1c8c1098791036e 0x7400c84ff0f26 0x1e8400187a50a56) (w 0x25c04887a700d2 0x7f42544003803a 0x4042c5402384c2 0x25bc0bc83870ece)) (q (w 0xb942c9855f0ae2 0xc6c1258a370f36 0x8c0a88359106e 0x2a1c3d482610b76) (w 0x11142a8842f085a 0x14c43c785ed0f4a 0x233410985cd0a56 0xc17987af0f22))) (q (q (w 0x1c2402780910f4e 0x1bdc36d891f11ba 0x7412d86f50e02 0x13fc3c987950e46) (w 0xe03487a10032 0x764ab853b172d 0x14ac2998b8d0f4d 0x8e00180690f42)) (q (w 0x1e9a00ec61f0039 0x13fc011801d1192 0x111400c80690f42 0x763d28433085a) (w 0x114a011c0230f49 0x18ec35586c1163a 0x1052020c3b10082 0x341bb804115f2)))) (q (q (q (w 0x1bdc36987090992 0x12b427f879504b6 0xc03487a10032 0x111400e8023088a) (w 0x1e3c1328766801b 0x101c15c8791016e 0x13243c6837705ee 0x38c011879d032a)) (q (w 0x1e9c11285d10ec2 0x1a3436987090fb2 0x1e4c12d86f50dee 0x1e8400c84ad09fe) (w 0x268c006800300d2 0x1ba41d2878c801b 0xc8c10f87910186 0x13fc39182370f4a))) (q (q (w 0x1b4c380868b0032 0x24fc3d389a3044a 0xc12d86f70e12 0x1a43d0800d0f52) (w 0xca404b401d8f26 0x8e3c9800d0f52 0x6543d2852b0935 0x1e442eb80230f1a)) (q (w 0x24fc3d380190646 0xc12d86f70e12 0x1a43d0800d0f52 0x217a00cc9a30f26) (w 0x1e9c3d2821f044a 0x96c37b8709127e 0x54403487a10006 0x343d489a3003a))))) (q (q (q (q (w 0xbdc480878c803b 0x17142e7848d0f22 0x247c00e8609131a 0x64380868b0dea) (w 0x1e9c4d187a5043e 0x96c37b8709127e 0x1e8400687a90006 0x2c45b7400380d2)) (q (w 0x661438748801b 0xf415a847f0f35 0x1e6a00ec34b020e 0x1bcc0e285550a82) (w 0x16bc1f783f10366 0x1ec31381088047 0x14343ae862b09b2 0x10612f822b08fa))) (q (q (w 0x233429580630f49 0xd4c3c682eb0156 0x7dc12d86f70e12 0x156a027c9a30006) (w 0xe742b984db06fe 0xc5c19b8391008e 0xa5c00181f7020e 0x1c04345829b0332)) (q (w 0xa6c0cc813504b6 0x1c04345878f04ea 0x13c4d185e504b6 0x18c19c87a480c7) (w 0x1dec25e40638006 0x176c2ec85eb0f22 0x13c03185c50bba 0x13e12d86f70e12)))) (q (q (q (w 0x23340cc852b008d 0x1c24380868b1332 0x952031c25b0dee 0x7dc27585dd072a) (w 0x18e031879080d3 0x18441c784f50f49 0x1c242f680ab088a 0x1e442e6825b0dee)) (q (w 0x13c03480630f1a 0x13e4d180030696 0x1e92034c2c30005 0x1e3403185e1003a) (w 0x762d685ab00d2 0x1e74295865f15f1 0x1bcc06481c50706 0x16d414582930f1e))) (q (q (w 0x96c37b87090c7a 0x1ea42e381070696 0x51c328406d809e 0x16cc1f783f10046) (w 0x203a011c01d00da 0x1e94302803d0abe 0x18dc295806d885e 0x18c0118a2b132a)) (q (w 0x247c00187950f1a 0x96c37b87090dea 0x13c3d485c71346 0x1bcc0e380788047) (w 0x1c241438289001a 0x1e3a006c25b0dee 0x211c3ce80c9056e 0xc00e8023001a)))))) (q (q (q (q (q (w 0x13c3d485c7020e 0x1e94151850a801b 0x1ea400689950a56 0x96c37b8709009e) (w 0xbb40368636803b 0x14ac00e878d00c6 0x171c0068a2b132a 0xc3ca804f0f52)) (q (w 0x1bdc38486f5123e 0x82006c9a304b6 0xb5458285b50b82 0x157c3ce852907da) (w 0x1dec3028421096a 0x18dc402842d085e 0x247c0018795062e 0x1794380868b0dea))) (q (q (w 0x28ac2e3878d1346 0x1bdc38489950a56 0x105200ec79904b6 0x1e4447a809f12ea) (w 0xc3cc801d05da 0x11143c687010d16 0x96c37b87091456 0x7457c84a8803b)) (q (w 0x1bdc3848a2b088a 0x344d1811b04b6 0x12a44f285f4801b 0xbac2e685ed088a) (w 0x1c240018353001a 0x1922006c25b0dee 0x67c0cd855101f2 0x266438783ab00ee)))) (q (q (q (w 0x1bdc38487010d16 0x2841648766803b 0x96c380868b0006 0xcdc50387a88047) (w 0x1bd448f80030636 0x364171404f84b6 0x2d6c04982730042 0x1e741f68975160a)) (q (w 0x10bc02787990842 0x11142f38551085a 0x1c24380868b0006 0x743c8800d0dee) (w 0x14d429780690f1a 0x1c8c3ca825b1346 0x26242fb8658803b 0x1e34011801d0bda))) (q (q (w 0x1a2c3ca872300d2 0x96c37b87090e02 0x19842118798803b 0x1cec0cf819b0f3a) (w 0x8c14e829b066e 0x1e342cd85c50f52 0x91403485eb132a 0x1a2c00187950e46)) (q (w 0x23343c889a30e02 0x96c37b8709003a 0xe4020401d8f4a 0x91413385490376) (w 0x268c006801d0f4a 0x275c3cf400d8006 0x1e4413b80fa803b 0x18b43a785250f1a))))) (q (q (q (q (w 0x96c380868b0006 0x1e9400687a70a7e 0xb442b187a48047 0x3600687a70046) (w 0x6344b780e306c1 0x1bd436d86190abe 0x189c00687a104b6 0xe4c2c540238006)) (q (w 0xc16487670046 0xb2421d80c68047 0x1e4413e82ab0182 0x1e3c011831b066e) (w 0x1bd43468003046a 0x8e3cc842704b6 0x266446684c5059d 0x7c4197403984ee))) (q (q (w 0xbfc15b82230f1e 0x17ac49f852b04ce 0x173c37a86950006 0x8c3d480390f1a) (w 0x1bdc384800d0f42 0x1e5412d87010d16 0x1e3449f81b70e46 0x1e8401187a90072)) (q (w 0x1a2c37b8709001a 0x1c8c3ca825b0e02 0x2bc416c8a1e8083 0xc3d3862d0ba6) (w 0x17f429d82d8809f 0x1e9c316804f0bf6 0x1e9c183804f8006 0x1a2c00183530082)))) (q (q (q (w 0x343d0825b0e02 0xbb449f87a68083 0x1bdc384800305e2 0x1ea400687a104b6) (w 0x3602087910046 0x1c24380868b1609 0x171c12d80418dee 0x1a43c68275009e)) (q (w 0x3243ce83ed001a 0x1e3a006c0230f52 0x1e94001800d057a 0x363a681e88007) (w 0x1ffa011c1770005 0x94c001404f8582 0x13e02789e880c7 0x1ae446d835110d1))) (q (q (w 0x1562034ca1b0fe2 0x159c29c83c307f2 0x224401783a70d62 0x141428184211146) (w 0xbe50d85c309fa 0x1ac4036c94b1601 0x1de28684250786 0xc40c82530d65)) (q (w 0x14140758ba30d2e 0x237c04f88550ec6 0x1e63e787e3009e 0xf0c35884a500d9) (w 0x66404f80791146 0x1c04345829b11be 0x9d41648831005e 0x1a44578a1b009e))))))) (q (q (q (q (q (q (w 0xbe43487cf0fc6 0x1da036c1af03a5 0x2460b584d101de 0x242c25c83d90b29) (w 0x70409386ef0a06 0x143403680910332 0x5e40b584d110d2 0x5cc00180eb1146)) (q (w 0x1a4457802f009e 0x1b650d87cf0fc6 0x100c25c84d50b1d 0x6bc09381150a06) (w 0x11407680770332 0x228c286886900da 0x5e400184d101d6 0x13c017817302d6))) (q (q (w 0x1f8c03488af1436 0x20c2017c0170f9e 0x5c345824500f2 0x21a428285c30e02) (w 0x286c075800302e6 0x1f3c3f18069115e 0xf0c5a4406d805e 0x5c03688a304a6)) (q (w 0x9d414d81991436 0x1c0434588df013e 0x1de3e787e3009e 0xf0c29586b11755) (w 0x1dc00180a3094e 0x237c0cc801b013e 0x1bdc34587090536 0x9d442a87630e02)))) (q (q (q (w 0x1a44578a1b009e 0x5c28687cf0fc6 0x199a03bc06d1146 0x14e41fc8529142a) (w 0x1ac41a688050d6a 0x25d420181d707ca 0x206447883ed074e 0x62408385771122)) (q (w 0x1d8c43485030842 0x1b4451850d10aa 0x22bc02780770b86 0x5c122883100d2) (w 0x3c2027ca1b005e 0x6bc0ea84bb0b0e 0x2b405a85030dde 0x228c286804f10d2))) (q (q (w 0x5c03b85c300da 0xa017c9e9005e 0xe6c1e0404f860a 0xc08a878280d3) (w 0x1de059800280db 0xddc222844d080e 0x246022837080f3 0xba049c1730005)) (q (w 0x54c03840978c86 0x1a7c339835913a2 0x1c6347868d0e12 0x1f82050c0bb0005) (w 0x882053c7c7000a 0xaa032c0650372 0x1262055c5d10a76 0x1b82058c5d1043e))))) (q (q (q (q (w 0xe4c1df87d50842 0xac2a580ab0162 0x152c36540ab8ba2 0x12b40d084ae8163) (w 0x10ac482886107da 0x165c1cc82c901ca 0x1a4410f898704da 0x1b2c13580b105ca)) (q (w 0x306164849e8167 0x89430040b38166 0x2c410f80b30606 0x14ec2e9801c8163) (w 0x1414370401d8162 0x29ca059c6f10163 0xeba058c54b0162 0xb4c058859705ca))) (q (q (w 0x894136801d09fa 0x8944c38b31043e 0x68a00ec01d043e 0x2c610f83a30a76) (w 0x50c268806102f9 0x1adc10f84a508c2 0xb942a580ab005e 0x2ac10f81ce80c3)) (q (w 0x31c4f28060818f 0x16ac35b8601061e 0xea42a5821f0f3e 0x74055802f0162) (w 0x47c074831280c3 0x73c4ba8921094a 0x18043cf85ab00c2 0xea435b854b13fa)))) (q (q (q (w 0x7410f803f0162 0x261a030c0ab005e 0x18610f8061044a 0x1b54058c3a7071d) (w 0xe642cb40c78c1a 0x29644ba80dc8193 0x18406440cd827e 0x7419581a305ca)) (q (w 0x18610f80ab005e 0x87c11284a50345 0x2ac017801d0656 0x95c05b80ae8193) (w 0x14c1a4817913ce 0x1e7c2eb82250c02 0xbc00e832b043e 0x14e06480610156))) (q (q (w 0x11844f3814300ad 0x184064807d00a6 0x68c3cf860105ca 0x87c00e832b044a) (w 0xde200ec0ab005e 0x87c00e8455130e 0x13f427f848480a7 0x1f4406187da80af)) (q (w 0x1f6210888880c3 0x25d2055c42b100d 0x2be04f80a500c6 0x30e2ec843f092d) (w 0x10e40bd84b30c31 0x3260fb807f08c6 0x33e1f282ad0dc1 0x40401f80c30192)))))) (q (q (q (q (q (w 0x10a40fb85790726 0x26406d40c38856 0x127a04cc14b0566 0x1a2c37580c98586) (w 0x177c403870f0e26 0x366215886701c2 0xa7206dc149108d 0x1edc49c40dd815e)) (q (w 0x127c14286a5100e 0x36c13980dd81ba 0x28ac38387130d16 0xfb421480e101b2) (w 0xbc21588670292 0x89422280d98186 0xf9437082530006 0x36e01f842b0852))) (q (q (w 0x237c071c2bd0fd9 0x384308849f014a 0x39e21587130d16 0x12fc02386eb1281) (w 0x177c28e80cb100e 0x10ac389868b01ce 0x28fc27682fc81cf 0x3a61c68759036a)) (q (w 0x1a04238891f1305 0x127c18986eb0e8e 0x1474065880701d2 0xfb441985ad0bbe) (w 0x143c08785c7074e 0xfc515844f0892 0x211a074c0e10856 0xfb44ba838d012a)))) (q (q (q (w 0x39c07480958c22 0x36c01f80e10292 0x3ae08780c3005e 0x43c07086110625) (w 0x115c1d383ed082e 0x77c13740ed8852 0x16a406580cd007a 0xfa40bd84b901da)) (q (w 0x105c03f846108c6 0x38407586e108ae 0xe9c1f6842b0852 0x1fb2075c0db007e) (w 0x1a0427e850903ba 0x1b8447a89eb0a46 0x118c24f845704ee 0xc0bb87830176))) (q (q (w 0xa7c403886701d6 0x279c065809f16b6 0x10ac21480e101b6 0x36e061802f07da) (w 0x322075c48710c9 0x170c380868b11be 0x24e4075809f09fa 0x3842f285e3067e)) (q (w 0x1ecc1d183a10186 0xab422f817b0856 0x7443240eb8852 0x1044075801d90ce) (w 0xab41ff83b708c2 0x10ac21480db0742 0xab44dc40db87da 0xbc07380e881d7))))) (q (q (q (q (w 0x36c4eb88670186 0x2192073c42b0852 0x10ac21480db048a 0x23d43db868081d3) (w 0x243c1a689e681db 0xfb421480e915fa 0xa074c0e10b42 0x1dec222825301b2)) (q (w 0x279c2018457053e 0x36c57e890f0caa 0xfb421480e101d2 0x1c1c38740d98b42) (w 0x111443388070f6e 0x279c201829f100a 0x36401f8afd0caa 0xfb421580e11272))) (q (q (w 0x366061802f0b42 0x207c06dc2b7093d 0x23743458a830dd6 0x177c403870f0e26) (w 0xf9412986e10006 0x10a44f387b3088a 0x1eec40640e98eee 0x212c077c5c31662)) (q (w 0xc8c27f838a81e3 0x195c11488070c22 0x21841d1841b0362 0xbc2f283d101d6) (w 0xc1f687650726 0x3e615689750176 0x3e427282b90fd9 0x25d405d800302b2)))) (q (q (q (w 0xfb40758861055a 0x2b0207cc393005e 0x171c5438277123e 0xc6c0cc895e81f7) (w 0x3a420382e90e42 0x20c00180bf0216 0x44004828d03fe 0x127c13882ad0742)) (q (w 0x3ac430883301c2 0xe7a004c7410852 0xc04f83c907b6 0x1a2c38485f30542) (w 0x461d0871d0e32 0x164427e857f0b85 0x171c00886050abe 0xe62008c2710a9e))) (q (q (w 0x2652040c4fd0102 0x1c6c38486f90ea2 0x16442af86050e32 0xb9400480110102) (w 0x106c2a787ed100e 0x9c43bc80fb10ca 0xab44198741052e 0x11c41f680eb10c2)) (q (w 0xe4c01785c707a2 0x2621480e1120a 0x127c42480f910c9 0x24141f683a10012) (w 0xe8400e842901c2 0xec07140098852 0x5ec0018057014a 0x5b422f83eb02ee)))))))) (q (q (q (q (q (q (q (w 0x218443282e5048a 0x3241f680eb055a 0x460708429120a 0xfb4004864b0e8d) (w 0x24142148011103e 0xae4066405781c2 0x15c1ff83b708da 0x243a38429055a)) (q (w 0x24141f68011103e 0x2ec4ba405781c2 0x65c0cc897e8103 0x20c0ed81fb100e) (w 0x243c1b8803f07c2 0xf2c2e083e3078e 0x1de402a854f0fda 0x27740a8816904e2))) (q (q (w 0xb9424e846d04c2 0xf24040849f10ca 0xab4419874100ae 0xfb421480eb10c2) (w 0x207c00480e1120a 0x10a41d0801d0022 0x10a402988648013 0x201c5bc881e8023)) (q (w 0x1b8443c849301ce 0xe4c22b803f005e 0xc4c00183c71242 0x1e0c01486cf093e) (w 0x25d41c683ff0eca 0x241f684290196 0x7607089050b82 0x2414214813710c9)))) (q (q (q (w 0x12fc065402981c2 0x15607089050012 0x1c34466852b1355 0x23d44f5864f09fa) (w 0x2bc402880704ee 0x218425b843507fe 0x24141f6842900aa 0x44433801d01c2)) (q (w 0x7415c849e803b 0x97424f401d81c2 0x176431f86110636 0xfc48b8a4d0dc2) (w 0xe4c08088fd103e 0xfb421480c30b72 0x7449c8009120a 0x36404a405581c2))) (q (q (w 0xbc3bc881f120a 0x38400e893900aa 0x2bc07640578292 0x212c430409587da) (w 0x1e0c041829103e6 0x9d41f683a700ae 0x201c30d86e101b2 0xbc3bc881f012a)) (q (w 0x44433893900aa 0x10a400e80e1120a 0x2cc416740578012 0x20e419874110c2) (w 0x157c2b5817b081d 0xf0c40782450332 0xec27e88650a72 0x1b8402b8083015e))))) (q (q (q (q (w 0x207c04a88070c36 0x241421482750ef2 0x38400e89390012 0x444338055005e) (w 0x115c305844280af 0x20c1e186e08107 0x7421480d910ca 0x32c1f68765036a)) (q (w 0x24140048057093e 0x13f451f408381c2 0x56447782370a56 0xc041881f0652) (w 0x127c04080cb0eca 0x15401785c700ae 0x24141f6801d1272 0x44433800901c2))) (q (q (w 0x28ac47689d0803b 0x26431f40558652 0x23f42ec8669007e 0xfb42dc83930202) (w 0x201c1458ab080af 0x1fb446e85c11506 0xbc51580550e26 0x15e1f680e100ae)) (q (w 0x1fb437c85c101dd 0x15c51580550e1a 0xf9437082530006 0x219c00e84450012) (w 0x10a407089050022 0x154014802e80ab 0x7400483e50dc2 0x1a2c06e40298852)))) (q (q (q (w 0xfb451587070e26 0x7422280e1120a 0x207c061802f0852 0x16c400888670052) (w 0x195202ac5ad04e6 0x15401f84190562 0x156070890507da 0x36c0528bbf0b85)) (q (w 0x241401f8b310caa 0x94c001844501c2 0xa440f8429003a 0x32202bc01110ce) (w 0xad4389868b09ee 0x24141f680571456 0x1114008886701c2 0xc00483e50dc2))) (q (q (w 0xbc214801d04a6 0x154014881f0186 0xe9c598852080ab 0x1114070890500aa) (w 0x207c061802f003a 0x15600888670052 0x1540df83c310c9 0x10a400e83e50dc2)) (q (w 0x170407840558012 0x237c14e87ed04e6 0x1c4c37b85df0d16 0x2e9c51580f7100e) (w 0xbc02a849f014a 0xc014881f0186 0x11141f282530dc2 0x240088867003a)))))) (q (q (q (q (q (w 0x384214890507da 0x4616087768013 0x2400ec2c90eed 0x15622d80028053) (w 0x219a02bc4451455 0x1174001408180a6 0x25629c86e08107 0x22aa04cc90d0a15)) (q (w 0x158a057cb990cde 0x4ac00140bb88b2 0x30e06f80f2817f 0x32e1f783e50801) (w 0xba066c4c10b19 0x1bb456040d98726 0x167c2f540db8b8e 0x26215800881bb))) (q (q (w 0xb7a06fc261005d 0x14c00b40e18402 0x90c5c9827e81c7 0x60c08240e78552) (w 0x21c00d8131045e 0x31427c894f00e6 0x1a4c4d7835911be 0x21e19488dd0d16)) (q (w 0x253c08684e3042d 0x171c194860704ea 0x123c038855081d3 0x35c288842f01d2) (w 0x17b43038a07076a 0x21c389871d132a 0x5a038c5c70652 0xbe400140d78732)))) (q (q (q (w 0xc94051862481d3 0xb200dc01b0336 0x8bc0ab402d9642 0x1cb2075c9c50552) (w 0xce019803513e2 0x191a01ac3a308fd 0x92076c0a90146 0x1b9c03440ef8a9a)) (q (w 0x119c3b440698e8a 0x3ce3ab802481e3 0x69a012c1e10049 0xae1cd802b0852) (w 0xbc0338b790155 0x3cc03480030056 0x9601285f88057 0xac1e0855708ce))) (q (q (w 0x116407780248057 0xefc01740258056 0x1a6071882e8057 0x83a055c53b08a1) (w 0x12fc05740ef8a92 0x3ce1488146815f 0x181a070c5df01c1 0x169c32040f98b8e)) (q (w 0x4061b3863a81f7 0xba082c5dd005d 0x176401741098b72 0x4362ed802e8217) (w 0xba088c3d7005d 0x189c017411b8c3e 0x4860c6802e823f 0xba095c569005d))))) (q (q (q (q (w 0x120c01741318ae2 0x4de19d802e826b 0xba09fc33d005d 0xd140174143868e) (w 0x52621f802e828f 0xba0a5c1f7005d 0x18640174155879e 0x57e30a802e82af)) (q (w 0xba0b0c617005d 0x187401741698c26 0x5ae301847a805f 0xa0b6c60308f1) (w 0x40c00140ff81fe 0x5ce23480028207 0xa0bbc3090005 0xbbc0014179861e))) (q (q (w 0x606235800282f7 0xa0b7c16f0005 0x14400140b98172 0x136026800280a3) (w 0xa0bac1750005 0x4a400141838622 0xe09180028253 0x11ba091c10f02f9)) (q (w 0x1c2401c410f821e 0xe638086f70d16 0x57a0bec4211049 0x40c17341318262) (w 0x40e07481ff01e6 0x1dc0c2c063080d 0x63602a894a8313 0x2fa0c7c07712e9)))) (q (q (q (w 0x1943aa4193809a 0x1104232807b0cfa 0x36448a406585ce 0x484363407b8212) (w 0x67e15385468337 0x7320d1c42700a5 0x6c61a981a980a6 0x3320d9c1a30fa1)) (q (w 0x151401e862107f2 0x6d6029829f0816 0x720dec42710c1 0x7602981a30852) (w 0x11643d886750bf5 0x6420d1ca7108ce 0x5340a2419187c2 0x536157820c828b))) (q (q (w 0x4442d4810d0216 0x43408586f0838f 0x25c088814c8397 0x1bf20a6c0df038e) (w 0x5a40af83d3029e 0x1aa0a7c3990222 0x158209bc13f026e 0x2c00a801306e6)) (q (w 0x1e1a09fc3e5016e 0x74e02981cf8012 0x53a0ebc283141d 0x2cc42e141db81be) (w 0x240c38686f903b6 0x76e28c851d0a56 0x77606c8109121d 0x7740efc421111d))))))) (q (q (q (q (q (q (w 0x219c0a7803f03cb 0x146428e80df03b6 0x53e02983c50aba 0x76e01f81dd00f9) (w 0x4c37081dd030d 0x14f4157800b002a 0x53e1f283c5029e 0x61e06c810902d1)) (q (w 0x1b8202ec1dd00b9 0xabc02e41e987ca 0x53c29c81e907ca 0x424209405d878a) (w 0x2520a7c2af01b2 0x29ba04acb310a06 0x29f434e8365010e 0x540098a6b027e))) (q (q (w 0x1c4c29c8b6d0582 0xf141f285c70bd2 0x14ac2228009061a 0xb1c002413f80ba) (w 0x21143fb8005810e 0xc3428288290ea6 0x143f641e98012 0x7a440f88330e82)) (q (w 0x4fc059853d06d2 0x2540048713061a 0x17a438686f90b86 0x17429584450b8e) (w 0x1e02002c3c507ca 0x2401485050592 0x100c0cc87be8167 0x238c53783730c52)))) (q (q (q (w 0x2db43bd80150026 0xb0c05985490a72 0x2427e8053000a 0x1c3437c85c3012a) (w 0x14ac22285c70bd2 0x161e283e500ba 0xe6436380b10acd 0x193407d81968027)) (q (w 0xfb420181d7016e 0x1084280888f0fc2 0x262c264819906ee 0x1b4c009803f095a) (w 0x219c28285c30dee 0x12b41a0401380a6 0x1bdc36986f50db6 0x138200ac5050b86))) (q (q (w 0xd641ad824d0266 0x25619480e706ae 0x2543fe801506d1 0x237436980130392) (w 0x1c0437b868d123e 0x1d7c41785c30dea 0x14c433850510a2 0x10ac16487868027)) (q (w 0x14ac43380630026 0x2bc45086bd00ba 0x147c28d85190a3a 0xf141f28005155e) (w 0xf7c2c8400580a6 0x219a009c0050b1e 0xca4007401583be 0x25619489d480bb))))) (q (q (q (q (w 0x77a057cb911141 0x56403180a112ea 0x1c0446e87871556 0x2bc11b88670b86) (w 0x2fa04ac095058e 0x1abc32640af94a2 0x240b140b183ce 0x2ce19482970572)) (q (w 0xbdc14281ad0549 0x3ee54d80e281cf 0x39c05b800900cd 0xe6c1d44067812a) (w 0x175c078858115de 0xfb43db87ec816f 0xc34403885d0582 0xd4c0048427083e))) (q (q (w 0x19c07180fb0d3e 0x1002033c0b3012a 0xcac0b640b38142 0x2cc2d583ef0bfa) (w 0x2ce0bc818106a6 0x29440598093017d 0x279c203830d0bfe 0x6040bc80a10012)) (q (w 0x19e04a835300ce 0xea204ac2fb016d 0x180457785d308ce 0x247c0fc40b38bf6) (w 0x1a7c41987410d2a 0x25fc213832304ee 0x574018821d1502 0xd4c2a680b30306)))) (q (q (q (w 0xde419540b783c2 0x1dc4f385f901cf 0x784004830d0302 0xc2078c353039a) (w 0x684078815d12fe 0xd4c0d881cd016e 0x39e0f080e6816f 0xe9c05582d50569)) (q (w 0x1d0442e843707da 0x119c22c83a9084e 0x107c07380b30bf2 0xd4c0f080950bae) (w 0x6c41a981cd016e 0x62204ac1b1037a 0xd4c0e640ab815e 0x25603380950366))) (q (q (w 0x24044c780730459 0x1a6c10e8357025e 0x173c19188dd0d16 0xb043fe407384ee) (w 0x21445c8805d015f 0x1f8400487870ebe 0x19e03380951142 0xb8204ac4290f0d)) (q (w 0x47c0af40b38276 0x4840af40b78242 0xa4c148870481cf 0x2c02a812881e3) (w 0x88441d853d05ba 0x16cc0dc82630456 0x48205cc0510172 0x55c1c3855f12de)))))) (q (q (q (q (q (w 0x47e06f80d903ba 0x2c608282f30161 0x48409b81c7016d 0xc2c40040b78222) (w 0x1c0434580390c5e 0x206c39a86f70e12 0x7841cc80cc8253 0x4a441780530a76)) (q (w 0x4a61fc83a31052 0x200c04383690fc9 0x1afc398407380e6 0x24fc07080730e72) (w 0x2654295870107f2 0x1fda039c6f70e12 0x1d4c422807106d2 0x4a070c0670b86))) (q (q (w 0x1fb456a88eb0496 0x183c0e485650b4a 0xfe41d1838f077a 0x102420f850509fa) (w 0x2b02097c0e10b86 0x1fb413a832903ea 0x21742b283a707da 0x384282812f077a)) (q (w 0x19c2e185c709fa 0x4a609480e18662 0x21141b480870fed 0x4a403380730ea6) (w 0x1aa039c0e10e02 0x13403540e184d2 0x3a407f82e28253 0x3608d800c81ff)))) (q (q (q (w 0x2ce08281470165 0x3fe082814301fd 0x57c378814301c1 0x484088830b012e) (w 0x2c2070c0df020a 0x1e02097c31b0652 0x4de16381338012 0x2da09dc49d0395)) (q (w 0x4842ca804b07aa 0x36409d8186816f 0xa14059413b9112 0x566029889e827f) (w 0x40a0b1c5d51679 0x6c09341038522 0x6e4a9800f0076 0xc9c05180a90059))) (q (q (w 0xb6007803b024e 0x2aa054c1bd02b1 0x172055c06300ee 0x114061415980e2) (w 0x29441c280d90006 0x227c55b84a508c6 0x1dc04980630312 0x52c05b4045837a)) (q (w 0x30e0bd885a816f 0x2de1368399016d 0x20a2022c0450265 0x2284422875302b2) (w 0xb2409b87db0152 0x4cc02287f70297 0x241608780808b 0x1ea022c04502f7))))) (q (q (q (q (w 0x140c07040d581aa 0x1f6c18d8147001e 0x22840478811026e 0x38642287530152) (w 0x5860b080d900f9 0x3840b0810900f9 0x23c408810510c2 0x1d4c05488a1113e)) (q (w 0x108409d407d908a 0x6a054c89f0242 0x2cc4054401b805a 0x11403e801b10c2) (w 0x211409b87db0ea6 0x76c430401b956e 0x6c414889f016e 0x1fdc0a5817b0fee))) (q (q (w 0x4c200dc17b0266 0x160a016c105028e 0x1c345bf8a9b049e 0x6f400d40458d46) (w 0x1f608680968037 0x3fc0598129017d 0x38608281028153 0xac07480070005)) (q (w 0x2ac528838502aa 0x24c06f84a508c6 0xe0c4807700c6 0x1e1a003c1790bf9) (w 0x4ac0c340e581ca 0x1fc09141038216 0x4341f2814508c6 0xfb424e81030782)))) (q (q (q (w 0x135a03fc0d900f6 0x105c35e814f01a6 0x4240c385ab021a 0xdea069c10301b2) (w 0xc2c0168a6f055a 0xb60828111012e 0x48e22785310999 0x42e086810b0781)) (q (w 0x2ca435487af0995 0x49c37b80a30e12 0x28e2e1803b0246 0x191c076827b13d5) (w 0x6740d286a90f5e 0x48c37b88230e12 0x4842bd40ed8b86 0x4a606f80168247))) (q (q (w 0x2e94098c003002d 0x4cc5d980ec8267 0x6c39a881b0f96 0x37c03f8bae826f) (w 0x4dc1638771105a 0x80a099c0690266 0x1414099894504ea 0x67c3f3801b103e)) (q (w 0x2cc0354133974a 0x1382059c0e901fe 0x48427340ff82a6 0x2fe0ba80be826f) (w 0x101c5728a510166 0x4ee07480630416 0xe64307804b1521 0x12e04b81110242))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c42e85050145 0x108441940a3907a 0x1a34019814581da 0xa9c27f85c30dea) (w 0x71c2d8804a828f 0xe6409b83bb041a 0x51c08881230242 0x5c131838f0146)) (q (w 0xfc03e82ae8097 0x3640ee8103093a 0x6c09880170096 0x77421087d680fb) (w 0x1f243e8802d007e 0x1f343948017011e 0xb6094813300fa 0x48203ec0e90155))) (q (q (w 0x540ee80d3007e 0xb6016801701be 0x10c2a1815b01fd 0x1b742e583b10aa2) (w 0x1ebc2f885eb157a 0x23840d085330ce6 0x193c38686a30d0e 0x2e8c340868d0066)) (q (w 0x47a051c2a70036 0x28c00a807b11b2 0x5c340868d0db6 0xb40538ba304ea) (w 0x5609982a70036 0x1bd436d80370289 0xb627f84ad0b86 0x71c0ec809714f9)))) (q (q (q (w 0x4dc0cd83bb0a7a 0xb409181210732 0x37c131808b071e 0x1fb428280ec805b) (w 0xb406a823d0e5a 0x2bc00d80170006 0xe16380150afa 0x1414016c2c10fd9)) (q (w 0x15f400180af1012 0xe00d82c7002a 0x4cc047813b0edd 0xc38f87730f0e) (w 0x5403f804a802b 0x1e1c00d801701be 0xf9403240158006 0x1ac0a881ff01e6))) (q (q (w 0x13fc0a182370c9a 0x41414281e7027e 0x154c09e80b1025e 0x23c13180df0ede) (w 0x6c00a876b002e 0xc3c3871f0ee6 0x28455640158266 0x1fc482404b80c6)) (q (w 0x29c00b80df0096 0x4cc15380150146 0x2fa00ac0030f0e 0xa2c07480b3009a) (w 0x12e031876f0416 0x1dcc02580f50eed 0x12c47980ec8097 0x12e342871f0ee6))))) (q (q (q (q (w 0x12c032c8f31011 0xc3c380150eda 0x543b686850036 0xe07180090006) (w 0x56011804f06c5 0x2412025c0310f91 0x2dc035c03f03ba 0xe00b80030592)) (q (w 0x2ca00ac25f0029 0x29d203dc0a902de 0x60c2fd85fd0106 0x96012876a80ff) (w 0x1b62045c11101cd 0x2ca04bc5fb15de 0x89c294804d0b62 0x28e21480028143))) (q (q (w 0x1ea054c8430005 0x2c6074807715ca 0x1f4205bc4710cb9 0x84c3b640bf858e) (w 0x1c7c18a82b90ede 0x3561aa80ea81a7 0x3a403d80b901e1 0x17c203dc0770f92)) (q (w 0xa2c39240b9889a 0x8ac02680510166 0x2ca028c0e101d2 0x804050404d809a) (w 0x5cc02a8a6f0256 0x1f2403d810501d2 0x98c394857d0426 0x17240808b128143)))) (q (q (q (w 0x1bdc22584470b32 0x170c26688c9034a 0x113426640b38412 0x2fe05980be81b3) (w 0x1dac0db80d901a5 0x742059c0b3017e 0x19dc1998325003e 0x3dc0a08661001e)) (q (w 0x1a2c14d819d034a 0x1bd434689c50e02 0x170c37b87091312 0x14ac16380a11066) (w 0xa4c026400f8166 0x201c07480510456 0x262414d8199001e 0x1c0434582630e1e))) (q (q (w 0x2842e186f70e12 0x3e059852b058e 0xecc150827b0001 0x1d0404640018536) (w 0x20cc0a086630002 0x1b4c384800f0bce 0x1bd438086f70d16 0x14ac16380a10b86)) (q (w 0x16c12840018166 0x20cc28980ed0cfe 0x170c37b8709161e 0x23741ae8a9b0462) (w 0x11ca007c15d0986 0x107c04480fd14da 0x1bc24a8119022e 0x1b34587864500ea)))))) (q (q (q (q (q (w 0x2b8437b86ff0e12 0x194c22685c313f6 0x23741ae8a9b0462 0x1fb200fc15d0986) (w 0x7c026c57d0576 0x14c42968001001e 0x1ddc00b84270166 0x2440f74001884e)) (q (w 0x21419981c90336 0x3e08881210c1a 0x67400788330cc1 0x237c0628199034a) (w 0x1c4c346868b0066 0x1b72007c2a70e0e 0x2c4403401f80f2 0x23342f88051888a))) (q (q (w 0x16e2488263001e 0x161436280d51759 0x44c02880798a86 0xcc570841f1066) (w 0x193c34686cd0d46 0x31458786810d12 0x14b41538275001e 0x14ac2c883dd0a62)) (q (w 0x1244131812100b6 0x13fc27e805b098a 0xc2c537400f8a0a 0x1ec3e4817300aa) (w 0x1ca42be87cd011e 0x13fc00b82c7001e 0xbc03a80b6801f 0xcc54d831b05ae)))) (q (q (q (w 0x20cc34688dd0d9a 0x2e438387130e22 0x5c09081110482 0x27ec0188105054e) (w 0x2c3c41980788063 0x1c3420f803315c2 0x193c34686cd0d46 0x3141ee86810d12)) (q (w 0x14b429884c50b22 0xa9c13a80310a56 0x13fc090850509fa 0xc6248844d002e) (w 0x27c01787b3038d 0x1bc32e811908e2 0x574226811100ea 0x1ca409e8730805f))) (q (q (w 0x8c4017863080a3 0x2a6c570802f8636 0x1c4446e86530d9a 0x15612080b90e26) (w 0x46408b808901f9 0x2b841ae858300de 0x113446e86531536 0x16e58789fb02ba)) (q (w 0x4e457083271255 0x16c368865d08e6 0x144c2a1866b0d8a 0x113420f8b0f1312) (w 0x2b84017835c80b7 0x237432986cd1536 0x20cc02d87130e22 0x14b4298859107ba))))) (q (q (q (q (w 0x27ec02880550a56 0x57400b812104c6 0x98c0078031009a 0x141427f84fd002e) (w 0x6c00085050eee 0xc24480a90006 0x42423b40018146 0x17c469815f02ae)) (q (w 0x19c4095859307ce 0x1cbc0b185f908ce 0x15344a48259054e 0x2ed42a38623002e) (w 0x1012007c0010006 0xbe4db8797048e 0x5c08d825900fd 0x10a424880248063))) (q (q (w 0x1c0402588dd023a 0x48c01889430e5e 0x5c006854d0236 0x6c0008259001e) (w 0xb0405340018006 0x9d400f8664801b 0x3e24885330342 0x3c0d08b91024d)) (q (w 0x3400780af001a 0xc00082c7001f 0x1943b5401f8036 0x7c42b40258852) (w 0x252c005401f8006 0x152c29d802f070a 0x1dc12c811b0bf2 0x2e00b801f0302)))) (q (q (q (w 0x107c0b481350ef9 0x240ca81110242 0x152c29d83c1093e 0x96408d85f90a56) (w 0x7c00080170302 0xbe001800b0036 0x17ec041853b0781 0x96408d800702e2)) (q (w 0x7c017801702f2 0x251c06240078016 0x22c18d80fa8017 0x49c32784ff0d46) (w 0x68408d8259018a 0x574030401f8922 0xbe00180070002 0x22c18d8683046d))) (q (q (w 0x40ae801f005e 0x964001801b000e 0x69a003c0170236 0x1e003801f8012) (w 0x1c0078025039d 0xb1c00080030036 0x1e42b80028003 0xa1c1b740018002)) (q (w 0xc0008842801f 0x5a000c0070592 0x9d45254003803a 0x19c42140078582) (w 0xbe16480258002 0xbc02982c9105d 0xbe00b800100ce 0x4018c4290619))))))) (q (q (q (q (q (q (w 0x13600480e48097 0x12c028c01d0129 0xbc0e9802f002e 0x314248402f802e) (w 0x24fc0d087130d16 0x10a43bb80010036 0x61202ac02f084e 0x26c1508377013e)) (q (w 0x24fc389868b0342 0xbc02a801b0002 0x18b40bb81a2805f 0x19c3e587df0fc2) (w 0x86202ac02f0002 0x6c29980010d06 0x219a017c055005e 0x7600d8505003a))) (q (q (w 0x240413a82bf1495 0x742e187010d16 0x7600b80250036 0x5c00e80510061) (w 0x44525401d8002 0x1a2c06284270852 0x68400089330e26 0x4b4017801d0036)) (q (w 0x19c16480688023 0x101a00ec0110002 0x14141bb809f019e 0x684104809b0542) (w 0x24fc389868b0a66 0x400d805900e6 0x7400b82c9004b 0x44026401d8022)))) (q (q (q (w 0xaf43b64031803a 0x1a2c062802509e6 0xc449f8713002e 0x6c00081a1003a) (w 0x170a00ec011005e 0x24fc38686f90d06 0x6c00080530fc2 0x46008801d0fbe)) (q (w 0x400882c70619 0x1e1a008c011058a 0x2e240048011034e 0x443bb80010036) (w 0xb240e940118012 0x5c000806700d2 0x82c0c98334803b 0x5402780230ede))) (q (q (w 0x170c076803900c6 0x1dcc00080110036 0x243bb85050e3e 0x7400b82450036) (w 0xc3200ac2c90192 0x400a80258012 0xb3a018c2c1005f 0x400d87cb04ea)) (q (w 0x7416387351036 0x141401887e7005e 0x5600d8015103e 0x1d1a01cc0930155) (w 0x1f2026c3ed0a2e 0x1fa43e380ed0126 0x11c45038329146a 0x1c2401b8057009a))))) (q (q (q (q (w 0x1bd437b86db123e 0x4425684ff0b86 0x170a026c0010036 0x1a0c2be87cd05ea) (w 0x3a45ce404f8002 0x141407682cf0072 0x6c3f687e90e5a 0x2b0201cc0010022)) (q (w 0xe4194827502ca 0x171c00d804d009e 0x21ac3eb404d8002 0x103441e884080a3) (w 0x1b6c01b80510072 0x12b427f85c30dea 0x3e201bc0010036 0x1a3448f82110466))) (q (q (w 0xe419482751582 0xe3c01b8399009e 0xb1c000801b009a 0xbc00b801d002a) (w 0x20443240158062 0xb244298014803b 0xc62148014805f 0x344265402f805e)) (q (w 0x171c00d852d084e 0x5422584470002 0x4033882e806f 0x13616386828073) (w 0xca437a891f01f1 0x157c3e587c70b86 0x442bd82c7009a 0xe4000801502d6)))) (q (q (q (w 0x1c5407c404d805e 0x207c3f68329018a 0x5ac008857b0abe 0x131401c8001002a) (w 0x6c00b852b0a0a 0xcc01b8a2a809f 0x1a3434586d30e12 0x170c37a87010dee)) (q (w 0xc34026804f006f 0x429580170062 0x4b2026c02f0072 0x1242027c015058e) (w 0x1c4c3468033010e 0x5400089950e0e 0x13c01c80151086 0x40178031061a))) (q (q (w 0xc32026c04d00a3 0x40178031009e 0x13427f8001006e 0x14401780390036) (w 0x1cfc0f0816c8063 0x17940c1818100ce 0x5400880010062 0xb041864011805e)) (q (w 0x12c00a40318012 0xc40004037805e 0xda008c011005e 0x1c06d4031858e) (w 0x19c01b80310f9a 0x441b5836d1036 0x54000801b005e 0x462138028800f)))))) (q (q (q (q (q (w 0x6e01788430029 0x19c0038a550029 0xb0400a8a4b0002 0x41a98429061a) (w 0x12fc000c01b002a 0x562bb8000800f 0x40838b5b108d 0xbe0e483bc8037)) (q (w 0xdfc09081490ab5 0x6fc02384db041a 0x408881070722 0x484307814c8063) (w 0x444083803d006a 0x641b740378002 0xf0408683ef07ee 0x23c42b686c90e56))) (q (q (w 0x70c08881070722 0xf42f740198002 0x42c42340398002 0xc426d838f06fe) (w 0x40838391037e 0x42bb81cc8063 0x1dac16480a7007b 0x136161804b8012)) (q (w 0x3a00cc30d0031 0x6fc01884db0512 0x4083839111e2 0x134163830d0032) (w 0x127a007c0090096 0x200cc00f0582 0x143400040318a8a 0x1362a480008097)))) (q (q (q (w 0x2027c4b70001 0xe0c000405189b2 0x15e26a800080ab 0x202cc37f0001) (w 0x6bc000405b8382 0x18626d800080bf 0x2032c0071235 0x1374000406791e2)) (q (w 0x1be542800080d3 0x2039c77b0001 0x2b44000407592d2 0x1ee5b2800080f3) (w 0x203ec5ef0001 0x142c000407f8dae 0x20e25d80008103 0x2042c1070001))) (q (q (w 0x26940004047808e 0x22642c8000810f 0x2045c00702fd 0xa7c000408d8d6a) (w 0x2461d68000811f 0x2049c5630001 0x3bc0004095838a 0x2860dd80008137)) (q (w 0x2013c0270001 0x1c03840a38786 0x29e05d800080e3 0x201ac0350001) (w 0x1c0ac40998132 0x1260248000800f 0x62000c1b50001 0x1452007c00f0572))))) (q (q (q (q (w 0x66030806909fa 0x252a00ac015002d 0x1c4c3458939017a 0x264040808d000a) (w 0x5c2e380850732 0x30a030c00f0022 0x109c18d876f0046 0xa41f681650f6e)) (q (w 0x1a0400489051272 0x5c2e380210536 0x494204837c8043 0x150c4c189050d8a) (w 0x1a3448f870d163a 0x1a04327844f0892 0x9d406283cd069e 0x66401089390b8e))) (q (q (w 0x73c00a800f00c2 0x8601280158592 0x732014ca551085 0x1dc0c680730072) (w 0xa5c04280190052 0x170c03888248033 0x1a3437b818f0066 0xd3c34088c1088a)) (q (w 0x640cc83cd018a 0x3c00a8275083e 0x73200cca4b0042 0x237c04f80cb011a) (w 0x14ac4ca87130d16 0xa5c06b80850112 0x14ac041870a8053 0x242c0198995000e)))) (q (q (q (w 0x1114346870d00f6 0x3141a786810c9e 0xa613a80290332 0x1fcc3f282730035) (w 0x27c21088f5053a 0x23438980cb0d16 0xe640408099000a 0xa5c04287ed039a)) (q (w 0x242a00dc0290b8e 0x62c0f187250026 0x21c1de83f900aa 0x2141cc803514fa) (w 0x4e14b80cb039a 0x6c00980ad00f1 0x3c00a80190052 0x149c06340138042))) (q (q (w 0x32c485816703aa 0x214044808d000a 0x8440178aae8033 0x1a04056868d0196) (w 0x66402f80c50e6e 0xd424480670032 0x20bc02e84fd039a 0x8400987fd0ebe)) (q (w 0x3c14b8085002a 0x534081838e8027 0xd409080df006e 0x5606b8017010a) (w 0x5200cc04b002d 0x6e009801590ae 0x243b940298bca 0xc18640298052)))))))) (q (q (q (q (q (w 0x8407180210852 0x5c08d80008007 0x2142001c0030036 0xe0018029003e) (w 0xc00482bd0619 0x6640234003802a 0x374340852b018a 0xb1c3e682751516)) (q (w 0x171c1b6836b0006 0x4e00987e910a2 0x4c00ac2c10005 0x6e16480028027) (w 0x118a00fca93108d 0xf2010c02b07ca 0xa600782970036 0x19c306801f071d))) (q (q (w 0x4841cc8085041a 0xa5c0e681050222 0x15c294401f801e 0x100c09a808d0a6e) (w 0x81c14a80ad142a 0xe3c1f688470322 0xd4106826f038e 0xc04281210732)) (q (w 0xa5c00f81cd0222 0xa4009801b001e 0x784000400f802a 0xb1c007801b039a) (w 0x6ac02840018006 0x17c0464003809e 0x1b422b804f001f 0xfb4031838d08c6)))) (q (q (q (w 0x5c01182450032 0x9d402040138022 0x140c2e389390b86 0xfb400080090eee) (w 0x140c052803a8013 0x2443387870ffa 0xaf4000801100a6 0x241400b80c10026)) (q (w 0x1ac00040098592 0xb2400880090027 0x223c029888c8013 0x2616180088023) (w 0x23c04881e1012d 0x2401240158012 0x7e0ee817c8037 0x4e42b801b0025))) (q (q (w 0x6e02a8ac70129 0x100c024800f06dd 0xfb403a83f5031a 0x4009803f0212) (w 0x240068012801f 0x26c1fa836e801b 0x19442e80270006 0xfc026841f084e)) (q (w 0x8e0008013002e 0x6e00b804d0036 0x43a012c009103d 0x424007805907e6) (w 0xfb44ba80070806 0x20cc3a0885d1496 0x179400c82c1007e 0x4c0048427083e))))) (q (q (q (q (w 0x109c012800d0002 0x3e00d80170bca 0x1244022864f11bd 0x9400688330e82) (w 0x2d404f85e50046 0x3c009842700ee 0x5e0168012801f 0x3c00dc2c70025)) (q (w 0x219c0c08092801f 0x2400781cd084e 0x3c00a882e8047 0x122200ac009039a) (w 0x2c54d400f801e 0x1f40cc84910652 0x33421386e10256 0x29c23380130032))) (q (q (w 0xc4096809303c2 0x8c0e68015001e 0x1ca005c01b0012 0x4c01380a10146) (w 0x2340398ac6801f 0x5600580cb0146 0x9413a834f003d 0x11140cc882f007e)) (q (w 0x16c02f870b1216 0x400980090016 0x7e00480130a8e 0x240e680190029) (w 0x243e5801f002b 0x67c26f87e6803f 0x140c3e5801f0047 0x4c0048001004a)))) (q (q (q (w 0x1cc048806e803f 0x1c2c02f807f0196 0x2c112830100f6 0x7c01180130012) (w 0x243e580250a06 0x134200fc0010026 0x4ac527858f013a 0xd3c2e1828101be)) (q (w 0x8e00080130016 0x108402e81dd0021 0x8c428801d0a06 0x230434686f70066) (w 0xa9c13a80c50d02 0x2c0e6803f003e 0x4600480010032 0x1a2c38489890535))) (q (w 0x2bc2e187010dee 0x1cc00880170a06 0x100c222800506de 0x16c00681150802) (w 0x54007819900be 0x2c0e680cb0032 0x6a400480010026 0x2c0090016)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102),(1,129757942669356),(2,1474708),(3,38388006756056216910602246),(4,193),(5,97),(6,138550545121325),(9,152),(11,589878),(12,233),(13,181),(14,8322285640),(15,1474624),(16,1153041911868538976),(31,1630311),(33,517282369375181913734801562681486497546246),(36,15234908292),(38,16175177772),(40,129757943185572),(46,38387231992805121109434374),(47,1351843),(59,10268876828),(69,15637839924),(70,1085495068713500836),(111,141303418437728),(212,139101107290208),(230,16107700404),(242,9298050795153388208201),(807,3449141),(837,3547445),(871,89070240825416),(898,810737003167514676),(1124,68727664902248),(1135,169328482099220),(1269,57178161823764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470949 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x22c382804d0005 0x113c0214003801a 0x10b401085f102a2 0x1a8c386852b009a) (w 0x193c06f8051011a 0x1b3c46f800700be 0x27c00b88330e82 0x1dc05680b50092)) (q (w 0x6400581cd000a 0x1e0098009003e 0xa84295819900a1 0x1c042cd868b1192) (w 0x1c28185c313d6 0x2b405a8049013e 0x4c0008019000a 0x1ff402e81e4800f))) (q (q (w 0x214400e82c10a06 0xfc00f80070ebe 0xc00980010016 0x1405680b5039a) (w 0x2c0d480090026 0x1b0012 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4050,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1058,(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z370 71),Z4129,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1251 57),Z2418,Z3563⟩,⟨Z631,Z1538,Z2650,Z3864⟩,⟨Z811,(R u106 Z1756 106),Z2889,Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4068,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1123,(R u60 (R u44 Z2231 44) 60),Z3293⟩,⟨⟨Z443,Z4156,Z443,Z443⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2483 u108 108),Z3615⟩,⟨Z699,Z1556,(R u101 Z2738 101),Z3896⟩,⟨Z882,(R u101 Z1891 101),(R u121 Z2935 121),Z3974⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4089,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1167 71),(R u101 Z2317 101),Z3322⟩,⟨Z493,(R u92 (R u84 Z1428 84) 92),Z2548,Z3745⟩,⟨(R u71 Z739 71),Z1591,Z2786,(R Z3915 u100 100)⟩,⟨(R u84 Z906 84),(R u101 Z1937 101),(R u121 Z3041 121),(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4108 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1220 84),(R u106 Z2367 106),Z3412⟩,⟨Z546,Z1495,Z2594,Z3817⟩,⟨Z777,(R u92 Z1644 92),Z2824,Z3936⟩,⟨Z969,Z2052,(R u121 Z3150 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),Z2170,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4141,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1271 121),Z2432,Z3569⟩,⟨Z644,Z1542,(R u84 Z2677 84),Z3874⟩,⟨(R u1 Z823 1),Z1773,Z2902,Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4073,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1127,(R u60 (R u44 Z2242 44) 60),Z3300⟩,⟨⟨Z457,Z4161,Z457,Z457⟩,(R (R Z1363 u28 28) u59 59),(R Z2487 u108 108),Z3632⟩,⟨Z703,Z1560,Z2748,Z3903⟩,⟨(R Z887 u20 20),(R u101 Z1898 101),(R u121 Z2939 121),Z3979⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4093,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1175 71),Z2339,Z3327⟩,⟨Z512,(R u92 (R u84 Z1437 84) 92),(R Z2562 u58 58),Z3756⟩,⟨(R u71 Z746 71),Z1597,Z2792,Z3920⟩,⟨Z917,(R u101 Z1941 101),(R u57 Z3110 57),Z4018⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4113 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1224,(R u106 Z2373 106),Z3427⟩,⟨Z573,Z1499,(R Z2616 u59 59),Z3825⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),Z2834,Z3941⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z2060 u100 100),(R (R Z3179 u58 58) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1077,Z2214,Z3257⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1279 121),(R u44 Z2442 44),Z3575⟩,⟨Z653,Z1546,(R u37 Z2703 37),Z3878⟩,⟨(R u65 Z851 65),(R Z1814 u100 100),Z2908,Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4078,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1137 7),(R u37 Z2281 37),Z3310⟩,⟨(R u106 Z476 106),(R u92 Z1370 92),(R u57 Z2499 57),Z3658⟩,⟨(R u7 Z710 7),Z1568,Z2770,Z3907⟩,⟨Z895,(R u37 Z1910 37),(R u121 Z2943 121),Z4002⟩⟩,⟨⟨⟨Z290,Z4099,Z290,Z290⟩,(R (R Z1205 u20 20) u56 56),(R Z2351 u42 42),Z3335⟩,⟨Z523,(R Z1472 u30 30),(R Z2567 u58 58),Z3764⟩,⟨Z758,Z1605,Z2796,Z3926⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1973 7) 37),(R u121 Z3132 121),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1228,Z2382,Z3488⟩,⟨(R u92 Z586 92),Z1530,Z2641,Z3837⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),Z2841,Z3945⟩,⟨Z1023,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4064,Z35,Z35⟩,Z1106,(R Z2220 u108 108),Z3261⟩,⟨⟨(R u65 Z427 65),Z4151,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1296,Z2464,Z3593⟩,⟨(R Z678 u30 30),Z1552,(R u101 Z2729 101),Z3882⟩,⟨Z864,(R u37 Z1885 37),(R u57 Z2923 57),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4083,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1146 7),(R u101 Z2307 101),Z3317⟩,⟨(R u106 Z484 106),(R u92 (R u84 Z1422 84) 92),(R u121 Z2525 121),Z3666⟩,⟨(R u7 Z723 7),Z1586,Z2780,Z3911⟩,⟨(R u84 Z902 84),(R u101 Z1933 101),(R u121 Z3037 121),Z4009⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4103 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1213 84),(R u106 Z2361 106),Z3384⟩,⟨Z538,Z1485,(R Z2589 u122 122),Z3783⟩,⟨Z770,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2802,Z3930⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z3142 121),Z4027⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1244 57),Z2411,Z3505⟩,⟨Z618,Z1534,Z2645,Z3860⟩,⟨Z802,Z1724,Z2855,Z3949⟩,⟨(R Z1046 u5 5),(R u106 Z2148 106),(R Z3205 u122 122),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1060,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3211⟩,⟨⟨Z386,Z4130,Z386,Z386⟩,(R u121 Z1265 121),Z2420,Z3564⟩,⟨Z635,Z1539,(R u60 Z2655 60),Z3866⟩,⟨(R u1 Z814 1),(R u106 Z1758 106),Z2897,Z3955⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4069,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1124,(R u44 Z2232 44),Z3294⟩,⟨⟨Z446,Z4157,Z446,Z446⟩,(R u92 Z1325 92),(R Z2484 u108 108),Z3616⟩,⟨Z700,Z1557,(R u101 Z2740 101),Z3897⟩,⟨Z883,(R u101 Z1892 101),(R u121 Z2936 121),Z3975⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4090,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1169 71),Z2325,Z3323⟩,⟨Z496,(R u92 (R u84 Z1431 84) 92),Z2551,Z3746⟩,⟨(R u71 Z740 71),Z1592,Z2788,(R Z3916 u100 100)⟩,⟨Z908,(R u101 Z1938 101),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4015⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4109 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1221 84),(R u106 Z2368 106),Z3415⟩,⟨(R u44 Z550 44),Z1496,Z2601,Z3820⟩,⟨Z778,Z1656,(R Z2829 u56 56),Z3937⟩,⟨(R u84 Z997 84),Z2053,Z3155,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1073 u69 69),(R u44 Z2177 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z395 1),Z4142,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1274 121),Z2434,Z3570⟩,⟨(R Z647 u69 69),Z1543,(R u84 Z2680 84),Z3875⟩,⟨(R u65 Z840 65),Z1787,Z2903,Z3961⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u60 (R u44 Z2243 44) 60),Z3304⟩,⟨⟨(R Z462 u42 42),(R Z4163 u56 56),(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R Z1364 u28 28) u59 59),Z2488,Z3635⟩,⟨Z704,Z1562,Z2753,Z3904⟩,⟨(R u84 Z891 84),(R u101 Z1899 101),(R u121 Z2940 121),Z3999⟩⟩,⟨⟨⟨Z284,Z4094,Z284,Z284⟩,Z1182,Z2343,Z3328⟩,⟨Z515,Z1447,(R Z2563 u58 58),Z3757⟩,⟨(R u71 Z748 71),Z1598,Z2793,Z3923⟩,⟨Z932,Z1957,(R u57 Z3111 57),Z4019⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4116,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1225 84),(R u106 Z2374 106),Z3449⟩,⟨(R u92 Z580 92),Z1527,(R Z2618 u59 59),Z3830⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),Z2836,Z3942⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z2086 u42 42),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1080,(R Z2217 u108 108),Z3258⟩,⟨⟨(R u65 Z418 65),Z4147,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1280 121),(R u44 Z2448 44),Z3579⟩,⟨Z656,Z1547,(R u37 Z2706 37),Z3879⟩,⟨(R u65 Z854 65),(R u44 Z1820 44),Z2909,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4079 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1139 7),(R u37 Z2284 37),(R Z3312 u124 124)⟩,⟨(R u106 Z479 106),Z1379,(R u121 Z2516 121),Z3661⟩,⟨(R u7 Z713 7),Z1581,Z2771,Z3908⟩,⟨Z897,(R u37 Z1911 37),(R u121 Z2944 121),Z4004⟩⟩,⟨⟨⟨Z292,Z4100,Z292,Z292⟩,(R u84 Z1209 84),(R Z2354 u42 42),Z3339⟩,⟨Z526,Z1475,Z2573,Z3776⟩,⟨Z761,Z1606,Z2797,Z3927⟩,⟨(R u84 Z944 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z3136 121),Z4023⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4120,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1235,Z2404,Z3495⟩,⟨(R Z594 u108 108),Z1531,Z2642,Z3854⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),Z2843,Z3946⟩,⟨Z1025,(R u121 Z2102 121),Z3187,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4065,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1109,(R Z2221 u108 108),Z3262⟩,⟨⟨(R u65 Z430 65),Z4152,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2475,Z3596⟩,⟨Z683,Z1553,(R u101 Z2732 101),Z3883⟩,⟨Z869,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4084,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),(R u101 Z2310 101),Z3318⟩,⟨(R u106 Z485 106),(R u92 Z1423 92),(R u121 Z2529 121),Z3670⟩,⟨(R u7 Z725 7),Z1588,Z2781,Z3912⟩,⟨(R u84 Z903 84),(R u101 Z1934 101),(R u121 Z3038 121),Z4010⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4104 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u84 Z1215 84),(R u106 Z2362 106),Z3385⟩,⟨Z540,Z1487,(R Z2591 u122 122),Z3784⟩,⟨Z772,(R (R Z1630 u30 30) u64 64),Z2803,(R Z3931 u56 56)⟩,⟨Z956,(R u101 (R u71 Z2000 71) 101),(R u121 Z3143 121),Z4028⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z4124 u56 56),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1245 57),Z2412,Z3524⟩,⟨(R Z621 u5 5),Z1535,Z2646,Z3861⟩,⟨Z804,Z1728,Z2858,Z3950⟩,⟨Z1050,(R u106 Z2150 106),(R Z3206 u122 122),(R Z4046 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1067,(R (R u106 Z2168 106) u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z387,Z4131,Z387,Z387⟩,(R u121 Z1268 121),Z2427,Z3566⟩,⟨Z637,Z1540,(R u60 Z2661 60),Z3868⟩,⟨(R u1 Z817 1),(R Z1761 u100 100),Z2899,(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1125,(R u60 (R u44 Z2233 44) 60),Z3298⟩,⟨⟨Z452,(R Z4158 u56 56),Z452,Z452⟩,(R Z1339 u122 122),Z2485,Z3619⟩,⟨Z701,Z1558,(R u101 Z2742 101),Z3898⟩,⟨Z884,(R u101 Z1895 101),(R u121 Z2937 121),(R Z3976 u56 56)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4091,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1171 71),Z2329,Z3324⟩,⟨Z499,(R u92 Z1432 92),Z2554,Z3752⟩,⟨(R u71 Z742 71),Z1594,Z2790,Z3918⟩,⟨Z909,(R u101 Z1939 101),Z3105,Z4016⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z4110 u56 56) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1222,Z2369,Z3424⟩,⟨(R u44 Z553 44),Z1497,Z2607,Z3821⟩,⟨Z780,Z1659,(R Z2830 u56 56),Z3938⟩,⟨(R u92 (R u84 Z998 84) 92),Z2057,Z3158,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),Z2183,Z3239⟩,⟨⟨(R u1 Z396 1),(R Z4143 u56 56),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1276 121),Z2435,Z3572⟩,⟨(R Z651 u69 69),Z1544,(R u84 Z2686 84),Z3876⟩,⟨(R u65 Z843 65),Z1791,Z2906,Z3962⟩⟩,⟨⟨⟨Z87,(R Z4075 u56 56),Z87,Z87⟩,(R u7 Z1132 7),Z2276,Z3305⟩,⟨⟨(R u106 Z470 106),(R Z4164 u56 56),(R u106 Z470 106),(R u106 Z470 106)⟩,(R (R Z1365 u28 28) u59 59),(R u57 Z2490 57),Z3644⟩,⟨Z705,Z1563,Z2758,Z3905⟩,⟨(R u84 Z892 84),(R u101 Z1901 101),(R u121 Z2941 121),Z4000⟩⟩,⟨⟨⟨Z287,(R Z4095 u56 56),Z287,Z287⟩,Z1184,Z2345,Z3331⟩,⟨Z520,(R Z1469 u30 30),(R Z2565 u58 58),Z3762⟩,⟨(R u71 Z749 71),Z1600,Z2794,Z3924⟩,⟨Z935,Z1958,(R u57 Z3112 57),Z4020⟩⟩,⟨⟨⟨Z334,Z4117,Z334,Z334⟩,(R u84 Z1226 84),Z2375,Z3458⟩,⟨Z583,Z1528,Z2630,Z3833⟩,⟨Z794,(R u37 (R u1 Z1678 1) 37),Z2837,Z3943⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4061 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1083,(R Z2218 u108 108),Z3259⟩,⟨⟨(R u65 Z421 65),Z4148,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1282,(R Z2459 u64 64),Z3589⟩,⟨Z665,Z1549,(R u37 Z2710 37),Z3880⟩,⟨(R u65 Z856 65),(R u44 Z1829 44),Z2910,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4080 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1141 7),(R u37 Z2285 37),(R Z3313 u124 124)⟩,⟨(R u106 Z481 106),Z1393,(R u121 Z2519 121),Z3663⟩,⟨(R u7 Z714 7),Z1582,Z2773,Z3909⟩,⟨Z899,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),(R Z4005 u100 100)⟩⟩,⟨⟨⟨Z293,Z4101,Z293,Z293⟩,Z1210,(R u106 Z2356 106),Z3352⟩,⟨Z529,Z1478,Z2586,Z3778⟩,⟨Z764,Z1614,Z2798,Z3928⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1988 71) 101),(R u121 Z3137 121),Z4024⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4121,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1239 57),Z2408,Z3500⟩,⟨Z599,Z1532,Z2643,Z3858⟩,⟨Z799,(R u101 (R u65 Z1704 65) 101),Z2847,Z3947⟩,⟨Z1028,(R u121 Z2106 121),Z3192,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1111,Z2222,Z3263⟩,⟨⟨Z436,Z4153,Z436,Z436⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2476,Z3613⟩,⟨Z685,Z1554,(R u101 Z2734 101),Z3886⟩,⟨Z873,(R u101 Z1889 101),(R u57 Z2927 57),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1149 7),(R u101 Z2311 101),Z3319⟩,⟨(R u106 Z486 106),(R u92 (R u84 Z1425 84) 92),(R u121 Z2532 121),Z3697⟩,⟨(R u71 Z733 71),Z1589,Z2783,Z3913⟩,⟨(R u84 Z904 84),(R u101 Z1935 101),(R u121 Z3039 121),Z4011⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4106 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1217,Z2365,Z3388⟩,⟨Z544,Z1490,(R Z2592 u122 122),Z3810⟩,⟨Z774,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2804,(R Z3932 u56 56)⟩,⟨Z958,Z2011,(R u121 Z3144 121),Z4029⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4125 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),Z2414,Z3545⟩,⟨(R Z625 u5 5),Z1536,Z2647,Z3862⟩,⟨Z805,(R Z1734 u42 42),Z2887,Z3952⟩,⟨Z1051,(R u106 Z2152 106),(R Z3207 u122 122),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4053 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1070 u69 69),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1270 121),Z2430,Z3568⟩,⟨Z641,Z1541,Z2674,Z3873⟩,⟨(R u1 Z821 1),Z1765,Z2900,Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1126,(R u60 (R u44 Z2240 44) 60),Z3299⟩,⟨⟨Z454,Z4160,Z454,Z454⟩,Z1341,(R Z2486 u108 108),Z3620⟩,⟨Z702,Z1559,(R u101 Z2746 101),Z3902⟩,⟨(R Z885 u20 20),(R u101 Z1896 101),(R u121 Z2938 121),Z3978⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4092,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1172 71),Z2332,Z3325⟩,⟨Z503,(R u92 (R u84 Z1434 84) 92),Z2560,Z3753⟩,⟨(R u71 Z745 71),Z1595,Z2791,Z3919⟩,⟨Z910,(R u101 Z1940 101),(R u57 Z3106 57),Z4017⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4112 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1223,(R u106 Z2372 106),Z3425⟩,⟨(R u44 Z559 44),Z1498,(R Z2615 u59 59),Z3823⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),Z2833,Z3939⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z2059 u100 100),Z3166,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2207,Z3247⟩,⟨⟨(R u1 Z398 1),Z4145,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1277 121),(R u44 Z2436 44),Z3574⟩,⟨Z652,Z1545,Z2700,Z3877⟩,⟨(R u65 Z849 65),(R Z1813 u100 100),Z2907,Z3963⟩⟩,⟨⟨⟨Z88,Z4077,Z88,Z88⟩,(R u7 Z1135 7),(R u37 Z2278 37),Z3306⟩,⟨⟨(R u106 Z473 106),Z4167,(R u106 Z473 106),(R u106 Z473 106)⟩,(R (R Z1366 u28 28) u59 59),(R u57 Z2497 57),Z3645⟩,⟨(R u7 Z707 7),Z1566,Z2762,Z3906⟩,⟨(R u84 Z894 84),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z4001⟩⟩,⟨⟨⟨Z288,(R Z4096 u56 56),Z288,Z288⟩,Z1196,Z2349,Z3333⟩,⟨Z522,(R Z1470 u30 30),(R Z2566 u58 58),Z3763⟩,⟨(R u71 Z751 71),Z1604,Z2795,Z3925⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57),Z4021⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4118,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1227 84),Z2379,Z3469⟩,⟨(R u92 Z584 92),Z1529,Z2632,Z3835⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),Z2839,Z3944⟩,⟨(R u84 Z1019 84),(R u121 (R u106 Z2096 106) 121),(R (R Z3183 u30 30) u58 58),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4063,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1089,(R Z2219 u108 108),Z3260⟩,⟨⟨(R u65 Z424 65),(R Z4149 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1288,Z2463,Z3591⟩,⟨(R Z676 u30 30),Z1551,(R u37 Z2716 37),Z3881⟩,⟨Z859,Z1841,Z2911,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4082,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1145 7),(R u101 Z2304 101),(R Z3315 u124 124)⟩,⟨(R u106 Z482 106),(R u92 Z1421 92),(R u121 Z2523 121),Z3665⟩,⟨(R u7 Z716 7),Z1583,(R Z2776 u56 56),Z3910⟩,⟨(R u84 Z901 84),(R u101 Z1932 101),(R u121 Z3036 121),Z4007⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4102,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1212,Z2358,Z3382⟩,⟨Z535,Z1482,(R Z2588 u122 122),Z3780⟩,⟨Z768,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2799,Z3929⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1997 71) 101),(R u121 Z3138 121),Z4026⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4122,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1242 57),Z2409,Z3501⟩,⟨Z611,Z1533,Z2644,Z3859⟩,⟨Z800,Z1712,Z2850,(R Z3948 u100 100)⟩,⟨Z1032,(R u121 Z2109 121),Z3200,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4067 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1121,(R u60 (R u44 Z2229 44) 60),Z3292⟩,⟨⟨Z440,(R Z4154 u56 56),Z440,Z440⟩,(R (R Z1313 u30 30) u58 58),(R Z2482 u108 108),Z3614⟩,⟨Z690,Z1555,(R u101 Z2736 101),Z3895⟩,⟨Z881,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4088,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1163 71),(R u101 Z2313 101),Z3321⟩,⟨Z487,(R u92 Z1426 92),Z2541,Z3742⟩,⟨(R u71 Z736 71),Z1590,Z2784,Z3914⟩,⟨(R u84 Z905 84),(R u101 Z1936 101),(R u121 Z3040 121),Z4012⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4107 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1219 84),(R u106 Z2366 106),Z3390⟩,⟨Z545,Z1494,(R Z2593 u122 122),Z3813⟩,⟨Z775,(R u92 Z1637 92),Z2806,Z3935⟩,⟨Z961,Z2051,(R u121 Z3149 121),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4128,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1250 57),Z2415,Z3551⟩,⟨Z628,Z1537,(R u60 Z2649 60),Z3863⟩,⟨Z808,(R u106 Z1755 106),Z2888,Z3953⟩,⟨Z1054,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3209 u122 122),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
