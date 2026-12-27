import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2487118 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (lf 29140078338083) (lf 100344827939109294114897932) (lf 132507057873125)) (node (node (lf 14026940553) (lf 3506557) (lf 14026940553) (lf 14026940553)) (lf 1053944579064430763) (lf 9076798001593970114710) (lf 974947)) (node (lf 100615985504407) (lf 3691421747) (lf 69825364418591) (lf 140754468946140)) (node (lf 6375612447) (lf 12953510063) (lf 1062975421309026468) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (lf 15369347237) (lf 1513262256791060496) (lf 8855504637150434525356)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1062946280693907596) (lf 14832853147) (lf 2056371)) (node (lf 88520954929301) (lf 12550824099) (lf 6510338141) (lf 140204578824415)) (node (lf 18144022470681) (lf 1581121) (lf 9076870068535266394310) (lf 3178789))) (node (node (node (lf 1187977) (lf 3539301) (lf 1187977) (lf 1187977)) (lf 12282355879) (lf 12470404365078758055954) (lf 140203907735783)) (node (lf 46732801122309) (lf 1433767) (lf 53332555702301) (lf 16577781943)) (node (lf 102815008792731) (lf 1499191) (lf 1153045214564941984) (lf 1157564759124345056)) (node (lf 123705863954585) (lf 14295867589) (lf 16175145189) (lf 3473717))) (node (node (node (lf 918820095555379332) (lf 3441009) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747504683) (lf 121510330671253) (lf 13577312605488510992464)) (node (lf 117110136348821) (lf 132503030849709) (lf 139103322218701) (lf 17114816747)) (node (lf 10477894764999764770828) (lf 35737953558581) (lf 1053968771944571042) (lf 3514795)) (node (lf 2617548835) (lf 1044949476048404616) (lf 9224444023324234498218) (lf 3473729)))) (node (node (node (node (lf 1335443) (lf 3195219) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 14832738501) (lf 130307900350637)) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926672416811) (lf 6510256153) (lf 1007699)) (node (lf 118209782145171) (lf 3959873587) (lf 140202833862875) (lf 14093884496544902529118)) (node (lf 10551960966121102983190) (lf 17114341535) (lf 61029808365607) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 46730922074131) (lf 1490998) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 9224371956933029675162) (lf 1126035161941164210)) (node (lf 720660063086346376) (lf 31339638464533) (lf 6510321745) (lf 17114718431)) (node (lf 35736342732825) (lf 175926222913568) (lf 9076870068535266164902) (lf 3260711))) (node (node (node (lf 24740957921293) (lf 3457383) (lf 24740957921293) (lf 24740957921293)) (lf 127005875364007) (lf 14698602707) (lf 140203773452463)) (node (lf 117108257235091) (lf 35737416622125) (lf 68725718556701) (lf 8389615723)) (node (lf 120409073885339) (lf 11437512781245968695334) (lf 6913040483) (lf 3162371)) (node (lf 123705863938201) (lf 14295801989) (lf 7449976939) (lf 3408183))) (node (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 58827831894059) (lf 990909030104334484) (lf 132507192107241)) (node (lf 7822230218758660702340) (lf 12953460909) (lf 121510330736797) (lf 16846119099)) (node (lf 10478164982626875768844) (lf 1531963) (lf 59930162274341) (lf 3178765)) (node (lf 2886000675) (lf 876621) (lf 68726792478821) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 11611185315) (lf 14832738445) (lf 132507057823917)) (node (node (lf 1812127763) (lf 1245208) (lf 1812127763) (lf 1812127763)) (lf 11068532859376786292748) (lf 6241869851) (lf 679987)) (node (lf 963870386419851410) (lf 3959840787) (lf 140202833862815) (lf 1720444884563640414)) (node (lf 14966595743) (lf 17114292399) (lf 108202919607636519910162470) (lf 3326235))) (node (node (node (lf 145137145552900) (lf 3490145) (lf 145137145552900) (lf 145137145552900)) (lf 8412526040113556504708) (lf 16174948497) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 1736788) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 53332555816989) (lf 8523800631)) (node (lf 87971199090824) (lf 1387137825643986964) (lf 123710025212113) (lf 141304359002305)) (node (lf 35736342700049) (lf 17248559265) (lf 197919610052710) (lf 3326251))) (node (node (node (lf 9887797112474236461060) (lf 3539307) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879620745) (lf 1744981) (lf 1144045712696983726)) (node (lf 86321931657349) (lf 62126769446957) (lf 139103322218715) (lf 8523833435)) (node (lf 981871590655615122) (lf 11437512780695877238806) (lf 6913024035) (lf 3252619)) (node (lf 106113677861009) (lf 1026937276964839556) (lf 7449960491) (lf 3359035))) (node (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (lf 10994736881380318601250) (lf 6376054807) (lf 141303419347177)) (node (lf 30238650343447) (lf 132504104607917) (lf 8265136760400524181660) (lf 208915598884972)) (node (lf 720662262378037388) (lf 1414197357163397146) (lf 13134568224772871192612) (lf 3244303)) (node (lf 12013838499) (lf 1925325) (lf 62129722662957) (lf 3260743)))) (node (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 12013707411) (lf 105564659515436) (lf 12013707411) (lf 12013707411)) (lf 130303739076749) (lf 8255135771) (lf 2023635)) (node (lf 1677910025) (lf 12148170899) (lf 1144037465621479582) (lf 17249067255)) (node (lf 1302679) (lf 864793395251757214) (lf 131407143526567) (lf 3490077))) (node (node (node (lf 10268778629) (lf 3375461) (lf 10268778629) (lf 10268778629)) (lf 1324114368627269666) (lf 5839167571) (lf 13503584177088541573166)) (node (node (lf 46732801155093) (lf 1884262) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 53332555767885) (lf 17114783975)) (node (lf 50031738724379) (lf 12148162708) (lf 141302345474209) (lf 141304224686305)) (node (lf 88521357631641) (lf 46734412128261) (lf 16175145191) (lf 3211569))) (node (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (lf 127554490237064) (lf 6241820741) (lf 62129856913489)) (node (lf 117108257235077) (lf 11216124835161333678124) (lf 139103053766813) (lf 17114833147)) (node (lf 18143888236565) (lf 12282290327) (lf 15369789603) (lf 3326211)) (node (lf 7084274890716363292816) (lf 15436792007) (lf 16846266603) (lf 3350935))) (node (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (lf 129204227498147) (lf 999917328870719638) (lf 9445818464107209818288)) (node (lf 10256777031044749778962) (lf 16174686353) (lf 69825498701915) (lf 141304224768237)) (node (lf 990878240020267148) (lf 12953542839) (lf 130307497435301) (lf 3490065)) (node (lf 15235080355) (lf 7315497029) (lf 68726792429645) (lf 3244363))))) (node (node (node (node (node (lf 141839281831940) (lf 3178833) (lf 141839281831940) (lf 141839281831940)) (lf 55528357404707) (lf 14027432133) (lf 139104396091627)) (node (node (lf 11879587985) (lf 3539325) (lf 11879587985) (lf 11879587985)) (lf 1053944579064422562) (lf 6510272597) (lf 974931)) (node (lf 118208171548823) (lf 3959857203) (lf 12913153249393756520478) (lf 139105000063196)) (node (lf 2080595991) (lf 12953510047) (lf 1062977070777794724) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 12148056197) (lf 15101206733) (lf 9298240007368015970476)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 1062944631225090188) (lf 14967070931) (lf 1859795)) (node (lf 84122774184073) (lf 12550824083) (lf 53332690051153) (lf 17114816751)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 9076870068535266394278) (lf 3195173))) (node (node (node (lf 1253513) (lf 3359079) (lf 1253513) (lf 1253513)) (lf 15503581351) (lf 14430150867) (lf 132507192058031)) (node (lf 83418980732527781374738436) (lf 16040452263) (lf 68725987057693) (lf 16577650871)) (node (lf 120407194837147) (lf 30239992635415) (lf 9445746397716005126304) (lf 1157564759124213952)) (node (lf 123708011454623) (lf 15369609413) (lf 1908965) (lf 3506485))) (node (node (node (lf 918828892453707908) (lf 3457393) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438613270563) (lf 120960574963908) (lf 13577312605488510992432)) (node (lf 117110136283269) (lf 12953460911) (lf 123709890863261) (lf 17114816731)) (node (lf 10478164982626875818004) (lf 31339772813337) (lf 1876069) (lf 3547567)) (node (lf 2885984291) (lf 127556637982856) (lf 1941613) (lf 3506497)))) (node (node (node (node (lf 10872832132) (lf 3227987) (lf 10872832132) (lf 10872832132)) (lf 55528357404677) (lf 15906480325) (lf 139104127639725)) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 59926403964965) (lf 189121772027928) (lf 1007667)) (node (lf 118209782210711) (lf 3691405347) (lf 123710025195679) (lf 1720444884832141422)) (node (lf 10805829787) (lf 12550856879) (lf 61029808136231) (lf 3195163))) (node (node (node (lf 7231862348606289805445) (lf 3293535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 132505178579089) (lf 69826572574827)) (node (node (lf 29139004465171) (lf 1523770) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 1810525) (lf 2023543)) (node (lf 87971199107220) (lf 1387139475112869924) (lf 6510321697) (lf 9445881521099734106334)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 9076870067985174806694) (lf 3309863))) (node (node (node (lf 42333143965709) (lf 3539303) (lf 42333143965709) (lf 42333143965709)) (lf 1035927981531652258) (lf 14430134419) (lf 1080995317913796782)) (node (lf 99516339626131) (lf 62125695688749) (lf 68725718491165) (lf 8389615707)) (node (lf 102815008776339) (lf 11437512781245968695318) (lf 7181475939) (lf 3187075)) (node (lf 106113677893777) (lf 15369543813) (lf 7315742819) (lf 3424567))) (node (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (lf 58827831861283) (lf 120960574849172) (lf 141303419363565)) (node (lf 7822230220957683957892) (lf 11879686289) (lf 139103053717661) (lf 2072701)) (node (lf 121506840682651) (lf 1414162721943142426) (lf 13134568226422340206660) (lf 3244301)) (node (lf 6644097059) (lf 876635) (lf 68726792478765) (lf 3227973)))) (node (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (lf 12148056227) (lf 15906480269) (lf 139104396091597)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (lf 11068532859376786243596) (lf 8255168603) (lf 13651140118577370775602)) (node (lf 1253401) (lf 12282405043) (lf 140202699612375) (lf 14093884496544902529118)) (node (lf 10671579287) (lf 17114292383) (lf 108203214755541699262988326) (lf 3375389))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 132506252353681) (lf 69826438324327)) (node (node (lf 46731190542357) (lf 1753174) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 68725718605909) (lf 7986798679)) (node (lf 1269787) (lf 1387139475112755220) (lf 141302345490593) (lf 141304358904033)) (node (lf 53330676293657) (lf 140750441808032) (lf 132506789404901) (lf 3391789))) (node (node (node (lf 9887797121270329483268) (lf 3309933) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96768164659336) (lf 6241820755) (lf 1974385)) (node (lf 99516339658901) (lf 62125695672337) (lf 123709890977949) (lf 8523833403)) (node (lf 981886983952629915) (lf 12282388647) (lf 13060772241828668530722) (lf 3260675)) (node (lf 123705863905425) (lf 1630279) (lf 109412288176133265261609002) (lf 3391803))) (node (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (lf 102816082665643) (lf 52232641372183) (lf 9445818464107210014928)) (node (lf 47832447000599) (lf 132503030833297) (lf 9298167940976811278492) (lf 208915598884956)) (node (lf 8117288054694580748428) (lf 11585104749883086422042) (lf 13134568226422339960868) (lf 3260687)) (node (lf 15235063971) (lf 1925339) (lf 68727060930637) (lf 3342663)))) (node (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (lf 125906229436579) (lf 53331750395921) (lf 139104127590573)) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (lf 792728653582860428) (lf 14967087323) (lf 2023603)) (node (lf 2214797333) (lf 12550856883) (lf 1144037465621446814) (lf 141304358887647)) (node (lf 14966579351) (lf 1144019870952046750) (lf 127008828350631) (lf 3522845))) (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (lf 11745419427) (lf 6107603027) (lf 132507192090855)) (node (node (lf 29139004465157) (lf 1966192) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 68725987057749) (lf 17114783959)) (node (lf 10404368998033204142098) (lf 99517749035156) (lf 141302345375905) (lf 141304224686273)) (node (lf 106113677910173) (lf 55531042021381) (lf 16175145191) (lf 3375413))) (node (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (lf 127555161342088) (lf 6241820693) (lf 62129856913457)) (node (lf 117110136316053) (lf 11216124826914795126800) (lf 123709890928845) (lf 16980599019)) (node (lf 18143888236557) (lf 16577388695) (lf 15772475619) (lf 3350935)) (node (lf 8265006124671624773776) (lf 13356277897) (lf 15906726059) (lf 3375425))) (node (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (lf 129205167038635) (lf 1108007568553951382) (lf 9445818464106941382832)) (node (lf 87421443301523) (lf 132504104607889) (lf 69825498701911) (lf 141304224653533)) (node (lf 990879889489035404) (lf 12953542831) (lf 1062977070778040516) (lf 3178773)) (node (lf 15235113123) (lf 5167947789) (lf 68726792429613) (lf 3260747))))) (node (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 14832771277) (lf 132507057873069)) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (lf 1417261) (lf 5839167513) (lf 974899)) (node (lf 118209782161559) (lf 3557187619) (lf 12913288357932669026334) (lf 140754468831452)) (node (lf 6375596059) (lf 17114341559) (lf 1892455) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (lf 15369412773) (lf 16174948557) (lf 9298226494919463764140)) (node (node (lf 15944596496403) (lf 1474612) (lf 15944596496403) (lf 15944596496403)) (lf 1062946280693858444) (lf 16846151899) (lf 1859763)) (node (lf 88520954912905) (lf 6863008549520194945170) (lf 6510338129) (lf 17114816735)) (node (lf 35736342749209) (lf 175926222979120) (lf 8781695141208057757862) (lf 3211559))) (node (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (lf 15503646887) (lf 14698586323) (lf 140203907735727)) (node (lf 86321931657363) (lf 1958063) (lf 68725718556749) (lf 2056315)) (node (lf 102814874558611) (lf 65424633159703) (lf 1153045214564843680) (lf 1157564758318907584)) (node (lf 88521223381137) (lf 13758931077) (lf 1974505) (lf 3522869))) (node (node (node (lf 148437157003280) (lf 3482023) (lf 148437157003280) (lf 148437157003280)) (lf 58827831877675) (lf 120960574963860) (lf 13577312605488510795824)) (node (lf 6641530511650192507012) (lf 16174686383) (lf 139103322218653) (lf 17114816699)) (node (lf 10478164982626875817996) (lf 35737953558553) (lf 59930430971973) (lf 3383707)) (node (lf 3422855203) (lf 127557309087880) (lf 62129722712165) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 13758931085) (lf 139104396091621)) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 26941055082509) (lf 1794139) (lf 811091)) (node (lf 819742003801809042) (lf 3691405331) (lf 140202833862871) (lf 1720444884832141406)) (node (lf 10805829783) (lf 12550856863) (lf 108203214782563847118798918) (lf 3244315))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 16175079633) (lf 69826572574823)) (node (node (lf 46732801122323) (lf 131954281152576) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 53332555817045) (lf 8523800679)) (node (lf 84122707067016) (lf 1387139475112869908) (lf 6510223393) (lf 141304359002353)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 1908841) (lf 3195179))) (node (node (node (lf 24740957888517) (lf 3228009) (lf 24740957888517) (lf 24740957888517)) (lf 11208532105) (lf 14698569875) (lf 1144046262788374702)) (node (lf 117108525670547) (lf 62126769446959) (lf 105180088500219139439820828) (lf 8389615675)) (node (lf 120409073901723) (lf 93696104703966975552176150) (lf 6778806307) (lf 3195139)) (node (lf 123705863938193) (lf 125908377247941) (lf 7315742763) (lf 3473719))) (node (node (node (lf 11678236816) (lf 3539315) (lf 11678236816) (lf 11678236816)) (lf 10994520702001000833058) (lf 1761367) (lf 132507192107217)) (node (lf 1237015) (lf 16174686381) (lf 139103053652125) (lf 68727732019293)) (node (lf 121506572230805) (lf 1414197357163462698) (lf 13134568226422340206628) (lf 3162383)) (node (lf 11208532131) (lf 181426532859980) (lf 68727060930661) (lf 3211591)))) (node (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (lf 15369281699) (lf 8707854109071898083468) (lf 139104396091565)) (node (node (lf 10134659219) (lf 1277980) (lf 10134659219) (lf 10134659219)) (lf 130304007577771) (lf 6376087579) (lf 2056439)) (node (lf 1677910037) (lf 12550840499) (lf 140202699579551) (lf 141304358985967)) (node (lf 1302683) (lf 17114259631) (lf 108203214782563297027211302) (lf 3391773))) (node (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (lf 56628540137507) (lf 1080987069898653840) (lf 69826438291503)) (node (node (lf 29138736029701) (lf 1835104) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 51133398294557) (lf 7986798647)) (node (lf 32437673631771) (lf 99517816152213) (lf 141302345474257) (lf 141304358904001)) (node (lf 53330676293649) (lf 1613893) (lf 15638257893) (lf 3457325))) (node (node (node (lf 86321394720901) (lf 3211631) (lf 86321394720901) (lf 86321394720901)) (lf 127555161342116) (lf 51132995624981) (lf 62129856946257)) (node (lf 117108525703317) (lf 62126769446929) (lf 139103053766869) (lf 8255266875)) (node (lf 981886983952621714) (lf 12282388631) (lf 15504023779) (lf 3285391)) (node (lf 123708011454617) (lf 21878194247) (lf 16040960235) (lf 3440955))) (node (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129204361732267) (lf 103367511432038389123694614) (lf 9445818464107210014896)) (node (lf 47832446984211) (lf 12953460881) (lf 9298154428528259072156) (lf 1711436586065690716)) (node (lf 990879889489084564) (lf 12550758555) (lf 130307497681093) (lf 3293455)) (node (lf 11476983971) (lf 15705260236) (lf 68727060930605) (lf 3162443)))) (node (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (lf 12148121765) (lf 62127843418129) (lf 130307497500845)) (node (node (lf 10403111059) (lf 131952938975276) (lf 10403111059) (lf 10403111059)) (lf 1062946280693907620) (lf 14832853203) (lf 2056419)) (node (lf 3825475609) (lf 12282388643) (lf 1144036915530088606) (lf 17249067247)) (node (lf 1826975) (lf 1144019870683611294) (lf 135805726941351) (lf 3359007))) (node (node (node (lf 10268844169) (lf 3424613) (lf 10268844169) (lf 10268844169)) (lf 12282290339) (lf 5704933395) (lf 140203907735787)) (node (node (lf 46731190509573) (lf 2064508) (lf 46731190509573) (lf 46731190509573)) (lf 1433771) (lf 53332555767837) (lf 17114783927)) (node (lf 10404369013426501148690) (lf 99517749035156) (lf 1153045214564942032) (lf 141304224555201)) (node (lf 123705863954589) (lf 1459212463857246212) (lf 1908967) (lf 3391797))) (node (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (lf 127555161325704) (lf 12544200348022960848916) (lf 62129856716849)) (node (lf 99516339626117) (lf 11879702701) (lf 139103322218709) (lf 16980599003)) (node (lf 51129505521691) (lf 135801968320663) (lf 15504007331) (lf 3416479)) (node (lf 8265006124671624741008) (lf 127557309087940) (lf 16040943787) (lf 3408193))) (node (node (node (lf 10805715081) (lf 3441021) (lf 10805715081) (lf 10805715081)) (lf 837765199746654370) (lf 1108003719927611542) (lf 9445818463007429755056)) (node (lf 100615582834835) (lf 8855301943827497320592) (lf 69825498701855) (lf 1153060609606910172)) (node (lf 2214846491) (lf 12953542815) (lf 1062977070778040484) (lf 3211543)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 68726792233005) (lf 3293515))))) (node (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (lf 29140078338053) (lf 15906513101) (lf 139104127639781)) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (lf 26941055131685) (lf 6510272537) (lf 1007715)) (node (lf 100615985488019) (lf 3557187603) (lf 123710025195735) (lf 2089087)) (node (lf 6375596055) (lf 17114341551) (lf 61029942616103) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3244383) (lf 13221666949) (lf 13221666949)) (lf 15369281669) (lf 14027432081) (lf 1957999)) (node (node (lf 29138736029715) (lf 102266795671606) (lf 29138736029715) (lf 29138736029715)) (lf 3288719403) (lf 14967070875) (lf 1728691)) (node (lf 720660063086346376) (lf 1482805) (lf 6510338081) (lf 17114783983)) (node (lf 53330676293663) (lf 175926222979104) (lf 9076843046387410583718) (lf 3227943))) (node (node (node (lf 15944059559941) (lf 3424615) (lf 15944059559941) (lf 15944059559941)) (lf 127005875298467) (lf 14295916691) (lf 140203773485287)) (node (lf 99516071190675) (lf 1450033) (lf 51132995575837) (lf 8523849851)) (node (lf 120407060603027) (lf 11437233557518980268054) (lf 1153045214430625952) (lf 1157563658807279808)) (node (lf 106113677893785) (lf 15369674949) (lf 1925227) (lf 3359031))) (node (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 32438747488291) (lf 117112082825364) (lf 13577312604388730732592)) (node (lf 7822122132367603810436) (lf 132504104607919) (lf 139103053717709) (lf 16846250171)) (node (lf 10478164980977407000588) (lf 35737953542169) (lf 59930430971941) (lf 3211529)) (node (lf 6644080675) (lf 127557309071496) (lf 68727060930667) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 2483101701) (lf 2483101701)) (lf 10773348923200854310916) (lf 15906611405) (lf 132507057823949)) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 11068532859376786292772) (lf 6241869907) (lf 811059)) (node (lf 963870386419859607) (lf 3959840803) (lf 123710025162911) (lf 1720444884832075870)) (node (lf 1319071) (lf 17114292407) (lf 108203214782563847118798886) (lf 3277083))) (node (node (node (lf 145136608681988) (lf 3342687) (lf 145136608681988) (lf 145136608681988)) (lf 125906229436549) (lf 15101206673) (lf 62129856897071)) (node (node (lf 15944596496389) (lf 1572928) (lf 15944596496389) (lf 15944596496389)) (lf 7449468971) (lf 68725987057755) (lf 8523800663)) (node (lf 87971199107208) (lf 11363446580124630417428) (lf 12986944728738600452128) (lf 141304359002337)) (node (lf 53330676293661) (lf 17248559281) (lf 62129454243941) (lf 3309867))) (node (node (node (lf 42334217805837) (lf 3359083) (lf 42334217805837) (lf 42334217805837)) (lf 15637733541) (lf 981902380739747986) (lf 1144046262788341934)) (node (lf 117110136283283) (lf 35737416605713) (lf 123709890978005) (lf 8523833451)) (node (lf 120409073868947) (lf 11437512781245968597014) (lf 7181492323) (lf 3227907)) (node (lf 123708011454621) (lf 125908377182341) (lf 7449960547) (lf 3522871))) (node (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 5839151175) (lf 132507192107185)) (node (lf 30238247673875) (lf 106114751766673) (lf 9298167940976811344076) (lf 1711436586065690716)) (node (lf 121506840682637) (lf 1414197357163462682) (lf 13134550210374361710628) (lf 3211535)) (node (lf 11476967587) (lf 1794253) (lf 62129722662989) (lf 3227975)))) (node (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (lf 99517413499043) (lf 1712209) (lf 132507057627309)) (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (lf 130303739125901) (lf 6107586587) (lf 2023651)) (node (lf 2214797335) (lf 12148170915) (lf 1008928926708973726) (lf 17249067259)) (node (lf 14966579355) (lf 17114259615) (lf 128108608643271) (lf 3440925))) (node (node (node (lf 10268778629) (lf 3342691) (lf 10268778629) (lf 10268778629)) (lf 56628540203047) (lf 1728595) (lf 13503521126143666995246)) (node (node (lf 46730922074117) (lf 1867876) (lf 46730922074117) (lf 46730922074117)) (lf 1450159) (lf 68725718605853) (lf 7986667575)) (node (lf 32437539397651) (lf 12148162724) (lf 123709890896033) (lf 141304358772929)) (node (lf 87046200935750735069642768) (lf 55531042086981) (lf 15638257893) (lf 3178801))) (node (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (lf 1044931881714614408) (lf 46734814781461) (lf 62129856946225)) (node (lf 99516071190661) (lf 11215908654132681342992) (lf 121510733455517) (lf 8255135803)) (node (lf 1286173) (lf 100617327796375) (lf 15772459235) (lf 3293443)) (node (lf 123708011454609) (lf 15503909063) (lf 15906726115) (lf 3522875))) (node (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (lf 102815948431523) (lf 1108007568553951430) (lf 8892402629997261095088)) (node (lf 47832447049751) (lf 16174817457) (lf 1826911) (lf 208915598770268)) (node (lf 990879889489084556) (lf 1126002723126591642) (lf 125909316706469) (lf 3326223)) (node (lf 12013854883) (lf 5436448837) (lf 62129722466349) (lf 3195211)))) (node (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (lf 11611185285) (lf 62128917192721) (lf 139104127393965)) (node (node (lf 12013723795) (lf 1409068) (lf 12013723795) (lf 12013723795)) (lf 8707655931444491223180) (lf 16846135515) (lf 2056403)) (node (lf 84626873552489231146975240) (lf 12282388627) (lf 1843297) (lf 17249067231)) (node (lf 1318945) (lf 1144016572148727966) (lf 131407143297191) (lf 3178785))) (node (node (node (lf 10268844169) (lf 3457381) (lf 10268844169) (lf 10268844169)) (lf 15503515811) (lf 6107619411) (lf 132507192090799)) (node (node (lf 46732801187861) (lf 2080894) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 68725987057741) (lf 16577781975)) (node (lf 87421711769747) (lf 12148048020) (lf 1013431976714698912) (lf 141303419248833)) (node (lf 106113677910169) (lf 1459221259950268420) (lf 16175145189) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 117112149942421) (lf 62129722499121)) (node (lf 117108525670533) (lf 106114751783085) (lf 123709890928797) (lf 16980598971)) (node (lf 15944730714125) (lf 1107986125593821334) (lf 15772442787) (lf 3449251)) (node (lf 1335331) (lf 114362498449544) (lf 15772442795) (lf 3440961))) (node (node (node (lf 11879456905) (lf 3473789) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 1108007568553853078) (lf 1007735)) (node (lf 118207768879251) (lf 1466419) (lf 69825364451415) (lf 140754468946156)) (node (lf 2214846487) (lf 17114341563) (lf 1044961022799544484) (lf 3227927)) (node (lf 1351717) (lf 7315496973) (lf 110016382146554406048989228) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p2487118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1632476c8ed06612a1e34f8464950b089419b422b84560cf2541c5b30af92a06084835e94ff1b6445f47f98ff20fb253ec1a9074d29ee16883ac94f306cc1d34a778b6e15f253ac03d025d208e17b867c8ff7208c3aac3ed0eaa1fea539c05f054929c615d81f505051e1e419878694df1a742ab88e10df929b61e5857e94d709ec1514a3d8aaa16dc51e492183822482534c10506bd299e2aa86bf07ae16d42d34a6585a217d453049db93b61bc2531c5b704a9298636686f114bf23f41d24a5d8ada296e34386f092871a2c342894294b3286c37f840913c1295e0d989510de1295605c8332903b221c40e4a53812e12840a8477b844e0962061c00301861d24439877a94a30f342314a4f8aaa0f1c526c5b50afd292e1e683f49493089c1e7857e948f141c2248476948b04040364a43833e0e9a520c1ff0655249e49387d0947f11142314a3d842a15f2442c885110e1eea51dc2e500d928e63008a378aae15ea51ac0d908cd28ce01c83c907c528c62e2867c85f70f0423142e785f60b9c03647f581060ae4036474b8e961fd41f64a2f8c5a13ec3874a2d86060caa515c34b069203d411b8a29846a23c2513c2d5083e199a512c5bd07b1288e36386f094430c0c1988a1f920e1bc250ec87110f9286e38287010c06184c4ef4a1987ae253c35185a68e2308cc12288b90a921ab42c7470f8e2219fc3874a178da60db250ac6850d161c32509c6870d1615bc508c8ed065526ae322881985ca19ea348c4bb0d21205616182b904b51a463af83310d161a44379845d10fa1d8643888148ebf1efc3e1875f0ec221f440c89aa941f0ba44fa4a0d8d620d2a505c68b0de528261c5838d00d9281e160825a940b0f1c2bd4a03887612cc22e4a018c5a19824ffc3d7090127f62ac857c93f71fdc1f649f986120dba3ccc7610f3127de1c8839300d927d6108825293e709dc1bb49f181aa27be27589ed888611923adc75b0ffd267e1bd899e93d713ec38649e986ee27360c789cc93cf0b7403649e58d4611924f1c0cb0671278636d89df8dba0fd24eec0d5024d276e38689d9928221da4ebc387071201b24eac25b03da09724e9c0d5112927460e4812e939f0c8c190800a939b0af403649cb842a09624e4c5550af5271e30d857c842f085c19b479590f61e524e2c9790665270e2f18676938318342be49bf85da185433e49bd8a7a151c0c881d893770bb412e49b98816102437e49b7848a09624dac6d90df91ef6199875d8eba1ef23f8c8570fe1253e1eb86bf08f91d763ae894e93671b1c4d8c5fb0de126be064844708cd26b636686f29357117434486f28f2f2054438879693330a4c4cc86f09353219443f49a7878e15fa11dc21105ba08ec12b49a5847a0c741af49a3847a094a4d0c8ed0add267e1be806c902f20fc4328816933b0adc4cdc18f00d91e6e3b1879a933321fc3dac8650f69265e121806c932b25942bf499385c601b242fc85f107721ec41d499184ba096c0f68230931f097c1bb498d84260cda4c5c44508c926261f283e308060f424c3c4c302d12596351855912ca119a4c2c50d13071aec23d498189921bd24bfc549117122b63be88750f151ece43d87b2913b0c6406383389133226417482ed1159226644c82f7113925f6174821d04a525ee30d86fe92f3234c3ee4977819204b24bac22104a525ce43a87ac8a17142c2544971862a0cda4b7c5c5117525b621683e492d706fc03649698af61a8c2314967885a151a4b2c0c90015258e22380a092c30f1c2e183e2907b21c441e495f8b0e1c2a0eac1d51169257617b867a8b13162438547a990ae1ea24a1c9430749065e0cb815092b718bc314895980ca0fb43b788750fed255e26f846492ab13ac380495389ba11924a8c8fd075920c64198830929f1f741d6494d888611f24a5c87910bd25264a0885c928f0c640678338928b033c00549438e1624b64968884908f21c442347cf8ec61f3a4a0c887110924fe19b8339019e233a49ec6df0d5124ee22386a8927315542db85a2926f0c6418b800a926b064c04e810c926713dc3844931888611ea497c88b0f9721c43e5492d910e1f6a3e2c7630f8924ae22184768f071ef443d87829253178c37848678d261bcc4338927910e21da492c0c9088e1192491c4c90de524860e9806c923f219c349491d81c20cf248dc059054924663f9877780ca1d6c3bb491780b2022248ac2090655244e0fa824a92230bdc12a490f86da1bc414483a4921b1844115857c92170be401e825a92130c0c37a832d120f236c43e49058ec22062481c303065923fe0d988fe920323f41d348ff874e1bcc47ec7dd10f321ec43c48fb844a0cea47cc4330a85210e443884291ef1f6c47ac8870f8d23ce0f9856091e3000c032874d10ea1dba3b5c16902c6014c09b876b0ea3000c3a7c7510e9d23be2b688ed8f8223ae432883e91d30c0419647e58ec61f92473c4d511cb139c1fa48e381da0d2a409c87b1025238626884e107e9237e03380690731237600183ed0e9e21bc3fc48db8ebe1efa46cc6cd0de1235e21982f90cf52356001875b0eb1234e43d87bc91a30bb433a42db80ca0b6c3dbc76d10e61eda0dec1cd037a01b2467c2130446002a466c5bb048a096a465c2370c5e163a464c3c708c5231e44f88bb118b0b441d248c38426002a460c3611149) (q (ReplayFast.packedGroup 6 0x2e0605c890296ff06043864b7d8da62dee27e870c96f31b4c318870a96ef152c2b983b710192dd6400888a96e708a419f47a98da61ac418483a70fb623d43e88941141a0d2450b836f16a61c3438580ef01e20ac40f48495027608e43d4878e96e302e45b04b6f8bde1fe25b6c62d0d5a1c222a5c5e50a9615b256bc3c315ad2dae1e185b50af52da635788b296cf25243314b6592f20caa5b1c3b307060b7a5b0cb5d12051d763ae890296bf240c0d98b5d92f20e9a5abcb5708f92d6e2ea864a912706cc0d4889296b3217c3314b578216146423b4b558da627aa5a9c6d3169d12e61898336895b12b425c87fe96a31b4c1d2892d169d27ae35789ea969f1ab4316870a969b1854382437380ca1dcc3d7878f04de04ec1b94b4b89f213f44ac4b498042002a065c0dd0196002a38dc0b90659168623c847d0e3616825a3c5d100ca216431b45a18d4616824f1c31913c52d160768a0c968710644ac4b4188f611241fa4b3f8ba2000e00187af04dd2cf613288dc915b04ec45680f896770f5c2d08b398d4611da59bc9410e152c7e38087050db61b74589c61f07e92b2624a874e84c309844784ab58d620d22535c6b90c8e16820c9c4c3035e058a04ec193013a0442510c059053527ee16685e712b1221e323855b0bc121ee0768b1290eb0c6c13b8211047a07f434b835f02020e2c036803d05d6094a07dc0c901fa03ec093838b10e700f4036487186022134196886f91a61f22436c6e90951053e374814f0a0e12a2435c5570d5121a601f84310111219618283070ea110362858b1f05421034234450b881e102c2344035806a02220a6c4450dd20534267850a90c713e427d87ff0eaa1dd446a88578a9a1d620a5c32312c503ee191844701f6052c05048518dee1bc425b84cb0d921fe2419c4a10dd220cc427c32106ed2136180834a90930c041a448338dd2002c419832306ed16962d286970b5120ce0a7800a8f432ad43a887a10ff217e4107482d8d9a28823ecc6dd14d51e463ec879087db20b41f64065905a0192001c82d000520ae416882a8ea7215c3a9444190de1102407c86f10991e9e43787a68eff21bc3bf47ef90de1fba3b8c8750ee1203643a89fa8e9b21d43a6476d90e61db2400c87110011ff643d87fc8fa721ec3e944019066100203ac83300e9202e43288629013219442445d3910e174a0c4c88703111a4e4368692900321ac34947fd90d21a4a2e9c84f0ba51e7642885d28883202c2204779901e11023bac80d08811dc640484408803200420043ed8ffa0fb20c4c79d031101d63bc807480cb1dd4032476d8eda01923abc77100c9000e3ab80028ea71d4c0014a2b8d6628aa50cc6bf14312b061b083a291971ad44654a9d8b8a2b02535c4451539294e3058a6a941b0c245064217862e085a489c2bb12250afe15f8ac882db05b45294b35885e01b2599c62d0a92163a598c50d0a812cbe35f83d70b412cb61eb8a9296571e043b9c77300c911fe264847e8e9b1d340014b29910a240a593c03504a52c963e9887b11111f9e01e8a0e8faf1f9c3eb47d1910e1f424cec08313392c8e17589e6964315640fe491f8d3a168a3a4c003041e1d2443987a0922f143441bc42d0a791d66443891e85c30bcc170806c8aa7000c2a987590fb220da42ac03f122d1d3e09d80030e9e1e323fbc3ed0c6e1fdc43a88548f6310b429f47ad88f61a8c2d1475b87da1d6c3d8478b806e04ba000c8750f161eb409d800104dd2c7e207841105412c763798b1b920e0cca50ec21f04a51efe50e87be963310142078678962f07e40fb86a8962b00f409345018a0213fc4ac479f8f3e0192589c0a302511e7e3b688730f3d2c4630882210b0511fe05f8ad488f311e434c847e961f1b1c37947a390ea1e8a586c6bf07ae11fa3b9c8570ee52c2e17881cb122d287650e89ac922f10c448b4b0980b205c2583c6170cf12c161e883e6960716e4320867a89eb055c27a4b018082022257fc63d15fb181433c4afb87ae11da57cc0ff08f52bde2f1858295eb0ed4051845c95a31b1c5684af38cf619f42078af18baa0fd2577c02501d52bb6021812e95d7102420283dc95d3189c4994ae781462b96021813093270ecc0cc899295c70e0c1c0806c95c30bd44c94adf872a0e5c0364add807a022256dc42d0a1a1512567cacf0ae12b6601e813095af16fc2bd477b80761dea56acad106592b4e076847a95a31efc50e86f2959f0ed41f34acd80860972565c0ed09ee11ea564c5dd04fd2b1e108827705352b1613b81fc958705140ba4ac185f22afe020825a957b0d6412d4abb86060cc255cc6c70e192ade02c81c502f52ad6439874900051fae43787ea9567010c12d4ab18d7215743544aaf8c261bf2556c47d08fe112428c4aab8d9a2aa626186f28fff1ffc1f64783865a1e0c08f4aa7862a0cf2552c30106992a8e18187b695431a642314a9f89d6119254ec4d509512a6e26f846a93370d7c160899a95331a9c19e4a9786761a9c2334a958f8e15b2549c04307c515462a7855111b92a461b28309074623dc3db4a8f86020caa546c0f101de23c2545c301065d26a61b38332907f252c33347b781e61adc1a542df85de0b7c03642d785ae1edc03247c7935220fa3c4c5ed0de11e1643887848ec71d8c3c4476f8ede01923b2c7c70eca1f6c1d34a898a92) (ReplayFast.packedGroup 6 0xe6a67fcc97189d33f60cc835e99f7113c35448ed8be208244768cc68407080c46e4cf984120cc267bc4d3095133d633f86f09533111c4678a9899d729241e78ceb0aae33ce2748cf189ae0fd2614c46708ca0ed42558c290ad52f062f68bc1199133be12a801b04b533b610f825c99d7292406f86a308d133a6175891a99cf00ec1e583e099cb09141af4ce380b205da670c2010ea1337e2fa8a2299bb096c66dc04115c533661eb8b2f15d211da31ac6ad0c6a1c2a66bc03b086b089c12e4407880e10d25cdc33f0672084c1118b9a929716bc4a5498d862e263266ac0dd19a9252e2f6894a99ab088c19f4cd390fa20f42b84cd188160f42632c5ed18ca3322667c3d707c5333644488790ddd25164a28464999721f44d94cc98bda331a5bdc6b116f61dba22bc6ef10fa20f42b8845710cd331e2a485af0ad933162f686c719892cce3568b32998b1bbc660c6ad1981330e2ea8650998318b443b88430b1d32fe18483508b1f15242d7858e997b04ec5114cbb808209725a1cb430cba174a65cc6bd0d8622fc27d88b284d31fe413487568e1321fc4058877128216bc3168a010a4a1c2265bc31d048e0d7a65ac6c70d5a18b459bca23166e21da659c4bb0de532c600e83d0995f147429f407f84aa01fc12c4cad8d8e2aa2655c367074d2a0618f8a809953089c653c21500153296058832c99471a243844ca186ca0e9264fc6070c320fd264ec6130c060fd22d4c6bf0b7a0f5c2d44c9b8dd20fd264cc2bd058207f25cbc6e30d762e5a226c44d012e12a264bc6c90bd21bc264ac68d0ad5324e3fc87750d9e1d62648c2f515c5323e07e897698a7028c19844b7896e314a646c68b0de1322e080812e991304c40c6812c990f091412d8131025a063451d4c8585560aa42c74c83840a0834432874d01560cb2640c2050ea106ee0e581ba98ff18ec63ec55b165d31ee31d855b0b4529ce1768a72837706ec0364c79885a19ea63bc50d0e661caa63ac6410d7206743954c738b8a19ea638c5c515e531be02083e098db244c14d4c6b8d9217ac3784c6983660eb2633c5ed144531963e38a2298c72ae4630c92d14f127ee16a85f313f5317e0cd810c989b0cb462686f2979b2f342c94c5d8a1a11dc23c844b033204322d0c3d70b4102de0708956815302a405b874c98b712cc4ac4c5981c22a644ab4b67969e18b45b34c5781aa11aa62ac4af18a71b2c3794c518be61bda627c6f30de20ff425787f8989b028c625c4ab08c931264d4832b016a2192623c4df0a8131163b787570e9a2194053832c9887072c571483f907e1bda620c08507bd30f605181308bcf179c61e4c3f859a27ec4ac8c3d8d921bc261dc3c70b0530e6318862b12b130de00c802504b130d600e802904b10a0e10f805d054a0a6c2ed828298670b141cd4c318fba21e437b4c2f88862322616c47b06be0b040ce839a951316bc356862d15112cce2d78b329857234c4d44c298f8e1bda613c901144530961ef8c23876a15aa610c4bb0ded204634987590f8a204443b833108ba15a437a4c1f8e061a742be4c1d88fa11dc0cd8c1b812a04325fecbfd14f1306620483d0982f2d3c343858c955b11e40ce8aac982b087419b40518eda1da40284c13826202540884c0b8d9e302a608c2cd07552dbe2f28b6e981f110c2314c0d8c5a2d3c38786cf1695302e3688958981303b423c4c0781b2119c00e812c980b13542324c038da21c2251ac3c914692d0e20f8b42980319f433982b90ca12ffe0d780bf075a2ff64bc832c97f717c43314bf98dba13543804bf7963e225a5facae303962fce17a83b297e31b6c37f4bef817221c25f6c6dd0e01296630686ff14b21a742bd4beb8812160a5f1c219045a002a54bc33b152e0c6418b8be297d315542d34be794fe2e325f2c6db0d5115e623485790e0527062e089c097c70f3c0054be1900221f25efc1a7074d2f760cf813097b70b442fa83a911fa1bc220ac425082907d615d81f497b308341974bd78d620d8405f887083eb07d413f4a3b85f228ea5eac21d12e12f4e1ea87ef0ff1246648c83d497a306340864bcf885a0f9a5e6c8090f992cd62a085470a222cd25e5c4cf0a1215025e4c68b0e152f1e189835e978b0c7418f800a960f0c2c186874c88570bcc2158b0697870f1c2bf86a308cd25464a886f69297288c4a58662978323ac43f86f0977f1bc44a58660977b1bc4483832a97770bc41d94bb98ab224325dbc36f012204ee1b6836f0b9a04ec3c8c7910ffd2ed6084844b129d068609a81a102c5256e3338663083e10644ad4bb386122d5449787b691ff12ec47f4bb1889a0c643544baf89ee2ae25d6c02500152ea65d483a686230c4421e87fc97571b344914ba982fa0dba5d3c30901e20d2a5d2c63d0dc21caa5d1c05d02f52e1e360855d048e168a429c337067e0c6418b8b868b9317244ac45ff8bfe0fb44294ba183620eb23fdc62b0e1513363fd84cc973f060c1b74b9d898a17cc3774b9b8632002a401c80308412e662aa8a76972f112435449ff8d7e27fa314c6290b192e5648d8ae2972706c43ab4b918ab216025bbc5d104dd152e2a58b770bde20325c7c627165d2e3630686fc971710a42a14b8990ca1fe25c3c0dd0015215e0d783a68fd30c4c19c43bf8ffe1d2c46a87e9061e215c1df4b85834a0e9a5c1c61b0e05))) (q (q (ReplayFast.packedGroup 6 0x16e41eb892b15d6126c1fa44a588ca118c01383c1178a002c1fa855d094a1aa24a9c8bd08a2339c45488b311722d5c26e895308c52b46568832a9a73156c3738d389baf134c6eac4491a6d374e58f84e109a20fd46e8c6db1a4d373e43e8a2297cb0f1421183dc92a7254c0138bb507ae0f040058a4707ea0c742ae8be49b9b009c1ef4d098796002a5abc8b9116622a467388b107ae34244958b57094a126c354846308ca009c5e24b658d0a2d941d64dcb917222cc53388b69b930f1c2354dc79162225427588bc9b8b22f444f88bb0dbe18543814dc386360d7a684c55d0d460f5c4a7892b16ae126c6844dc1891222c26dfc0bf120536f60da8dbb85aa0eb26dcc0a7016a23526dbc5490b5e15aa6dac0f317dd36ce379836f074a36c624889fa9b5f12bc4fd4dad83c223c206ec0dd1b5701740bc4da98be6132c37b4da78bea1bc26b1cd6306651fa606987e89b4b111c0054da381fa0d7a6d0c4e50e09367e10e8aa69b3b2ce42d54d9b843a24726a8c21f1aa1366610f801f0549365e10e833e956b0c2455a4c5d8d7631726cac7c51459364e1b08301156936462e082251221363e40682c9059e1dba6c6c3a511fa288a6c5c32d014611aa6c4c2d116b1361e1808bfc9b0b0c041b08a119a0e08245084b598be2341c2d78b589b070c041b0832a9adb0d846b64d8199fa0e2c0364d7f874a23f44d94d619ac2331a6bcc97911d1326e069833e869f0d3c342834694bb1f0446d88eb10fa2972401c8890e150a6614c8ac704ee0a6440183211af205041bb899d1936103c0bb4d7d8d1e1a041a44acb91ea250469e8acb0e1935ee05c8890900709dc14c821105451d2e3a58802958b08fc5624d7996462b1a6bbc8b7117617b445e49558dbe25526bac4df0a7d326636389ea93e718246ba484f86021eda14cc277000e27cc190805f00b20fd44cf89f70abe213c373819514120e7464c82c5053217826bac61d07e935ce1e084e908c535c61e480df08cd3236646832c9adf02c40d487bc9adb0c046b5cb65074935a637f840f0e01359e45f88b50e6622ea6b2c8d310f2282c1964d63817621924f9c1490dd2273c4f94d618c5a2d626afc4e51abb29fc38049df93be1c0269ac5bf1a69356e15e829a9ab3081c4324ccb91b6332a6abc14902ed35561818cf89aa70b041294d5180ba0a926a7c3150671213e373884e9a9b18042be4d4b8d9a2aec48386f49a93180c37f4d47862e0ce257cc44b15f135162fc84bf0ded350e0d98caa8f3f33f40fe82bd073506de3cf81b6958b0c842ae82111589350667984649a7f1f3c4204d3d8d62213269dc6170c0a0fd269cc27b0c0a18ec2f04d37829221b269ac6a30af534ce53f84d50df934763998d1c8f530d943d447098d5a1c225f7c36317dd34c61b38b8092a7110c4a94c3f85aa30fa66cc6bf19b12ff61b38bfc990f16ec6434d2f86c221c2203c227080d34263518d088b431ae42d04283800e0a0a5b8c36716e12d5e3618b5694e7185c5394a1d85d6287266bc5c319ad32fe3588cbe98ef1aec63b4a838aaa2a0a5b5c55516d52b5e3078ad6829f112c0a74a818d862a0263fc5b918fd2c4e3058b12910f1b844434b4d8e762d32535c55b14d5326e3738c9a8b97051400545538b96154a314c43b087a23543f987ff07aa18a2696c0d704460cea695c27b06ed34a61e384669a4f182c37f4d258eca2122691cc2308c5348648386f68223019c01e8111025d2d0e26784db07e9003e007856e8a0b20bc282465f8cbe2d0a66ac9e3131a33540054d1d8866151429e808315e5339e45884431165314e1bd837703de09fa593c2e9113d0d5e68288a506ce22bc1ab891986f222aa1abc3570a45101e2e183cb19ce101c2c143579a3a1b4c4528d0506ae22dc1b388af0d86246445c8b2716da08f444787c50fae314c2e18ae31a3f0bd465d4c53860607fc113800b063e0424225836f0266314c0504d1d914a34141ab88b706ce22bc27b84fb197222cc48c8b27047a34741138d170015347668288a506ce22bc5718d05114a0d9c4578357116e0bd40208d1b8b860972593c8b906062c9c18e82150ab207f45a9825f1a33223c688c7d7142d2c9e540800b044e2b8c17a8b2699bb037c0054bd38412227a50ec21f164d0d5e1b388af06ae246445c862d0b5e2f4c41c8d07113e148c3618a1d0e22211c445870e97a725043874523890e22ca1abc4fb09fa32e44598bd306ae287444f852319b722e448ccc9119b9148e31685af1a0e217c41c883d083e210c4308a891a2224621abc4fb116632e427b85630466091411e88b90d5a18b42d7858f108a210c41d887910ba341c330889f0a461bdc45e8d170016336c305861f07ea158436e844908f60d5c3544d178212112c23d4bd389fa13e42f885ef0bca227c5e987ff05d2337445c8a89108e222c3568ae306f201bc4558b790eed336e174821f054a015c5714a1d85d22a0466d800b0076287266dccdb141d345667782550422002a5e9c4fb09f22f4a3bdc5c30ef5337612285bd19b9344e2e1857a9a2317c416586629a1f0f1c51bc5c3146d2fa62db8be89a1b181c37f4d0b908e222c5a9485f8be2341c42f8a009a13118c2328027012a002a683c2090be2331a682c8a506c622a2681c007003230dc013825d0afe0ad42aa824a93b327645a94d01832a) (ReplayFast.packedGroup 6 0x22ba174c4a5051622fc1748cee894b129414582e9117e1acc286851f0cfe1a1456a88b717ce22f463c88b10e36236c43e8d411176359c2e2842d0a7a12ac37a85e30bf619f4674c2ed113d31e663c8be715aa0ba445c86b51152129414588bf0d661434355844308f633a408587330c8a1714216806d1a3a133c29e4c7997ce22f456a88b705d222e435a88a9094a0a2c45f851f0d0a31e4458871b11b621f46a088bb1ace17146f94c7997ce2b5417488b90d6a22a4252828b117e1acc28686ab088611ec0858ce90e6628ec2e28c7899d322f445b84a50d021a1445d8d770b5e3504441887d0f8a20f4196856b014602c41da8a9b11292f9e56a88b705d222e435a88a9115e129414588bf0d661434341867f0d0a1cbc6f588b1071e0e5456f80b90e3622ac03787bb0f86236c3e88799120a1f7c1b7836d085e151429e819f037a12ac27084d10746225422e83f5054e068409c83b70b8e256256ac2e9094a0a2c45f86b30a1a147c3428be7117a2b5445880b90e361f0c46d890510fa33a445d8d670b821a0c33f842d0a7a12ac22e86f5076a178c2c18bcf04a219f2674c68505d222bc5f388bd15aa22c438d88db10fa1f7c3dd87d111721ad4454867f08fe33d437988950bc617d4259889f1bf608844558ce9141137ee33f8685175233d44fd83a49be7235c56f4be785d222e435a88a9094a0a2c45f86b30a1a1a0c34286ab0e5e37ac6f98df911620e5405c871b0f8624145f386070aae26d4255845d076a344a5f3c64b07ea13445f342e985d2129445486b711660a2c45f811318b937e636c872f0e55108e32085bb0845247e2d58a250b450ba66fc8e1505d222c425286ab0e432f9438ac4851165108e48f8c7685d322f412284a505161a1435585bd05d20cb446d887d1bf61a7437086e30b460fd438a872109b6108a6fdc6ab1c3637ec6a088b685d316f412282e89c3716f428f88bb1ace19042168c7511ae26ac03642e9814602c417488950d46111454d85a30782386632383f4967316f41eb8b390b4d385625286ab17ca37e44598e151c2f12144584e159bd6129266ec0cd19b9384e323855b0b5538463978700894b1294703cdc11169380e26c84ed07e937fe48a85fb143d312e3038580894b37e462584a519df22e45fac6b51bfd1ace45986b311712d5e1228cef178912967038df91c0612945fa88a902261aac70885bb0c82110c1eb8c1d16ad384645e8d7719ea220c3e288e9014602c444a844307ae16f46b9846514d633c2701c6ab02262fd47014e0f8a260fd2706c5e30bea15f4705c221113d380e22183d7078e30742334bf58d562fd2252c1130d5612947014e098c16227a703cc4b1bf222cc702c6b71bff0e144544bf5848a110c5da83d70b7a11dc2d38a6b0a2615740058bf507e9312e45788b51bfe148c0d9867f0d0a2b5445b8e05014602d40538c4b11b60cac1028751120233fa625c4430cfe21f462586f29c0b06cc3428b5c9c030cb40518b57965e2d5c4f24d8b88861a143558ad507ae16f423b88b714d6144c6a083f511060f0457587c51b1537fe6ff88af117222d435988b3117a06cc3428dd916bb2d741964dff917a37e408986ab1bfe3804701c44307ae16f4472c477183a29ac28988e508c9380645e8df90d56129622183d70b7a2ed423b8a6b0a2623942524dff8a4622d25b2c20905a22d926fec17502f2063403c81dc9bf716f42aa8a4f149232a45e2893a9bf30a2c45f4d73888635ca6fbc44b0d5131761eb8c5c9be713846f94df5895626b26f9c619136937c62ac86a8879b0f3430e85829bdf18f41fa4ded8e0235a426a83f48847108c29e4deb8e5e37a252eca5d065537a636c84dd0e01379e32085b90ce537961e4846a9bc71b9418d86a895ab114433f8685078e378c45c86b319ce232423384ab01462b526f1c67f0d0a16d42aa8a4f140a07fc2f18bbc971b1cb45c64ddb8d56110c1e388c91bb6119c27384d511720fd464f86b50aae21ac4548581063a0c7c5d64ddb8b6a15545028c9f088a13544644d418cfe1e22621c1bd16692d8e6218b62828f144c22481470951333e1688c6898f719042d14c5f98be11da554c67f155124a643e892891df23bc1954bf580760f14667415582e205ec250815492a7287400544cd8bf21332145c6b111521ab445c86af11661aac5f2828a85d3028c058895711290a2e45a848912a622f445a8de311560a2c45786af11661ac445486ad1172091438383270d5622c46738ddb11061f146f280a301622254174889f17ea0d5c45d85bb18f635025fac685065624540ff8a4f116d0ba61228a8105d234545fa85bb0e813796193890315760d5c0ff88bb0b7624426edc6af19ce22c445986b111521ab445c8245150222f45878a230956232445b8d77136616ec17b8d15113d0a2e33f868506ce06cc6ed83a7016a029c3ed87dd0fa2234c43c836d06de0cac5878a2303c6173414584910f41378e35786b11152254c45e88b50cfe1a141bc88af06ce122453c88b119ce1f744698879189937862dd8d7692a71ac445486ad11721abc45986ab12a62f9612285bd176a0f5c52385a70ab615741fa8be50015254e4a98ddf891222d24a9c6eb0d621ab435787070d56254c4584ddd88c6009c2324ddb86ce2d7a6ecc0a3016227bc44a40818102021c12d4b5798fe)) (q (ReplayFast.packedGroup 6 0x14346fc86470c9224844708b3080a337cc13388a90d6a22e40a388bb0c8222bc02888bd0d021adc1b0828b11221a141fd88b70f460d5444187c5122a221c44f43558cfe1bcc1aa8e1c910f16ec46847a38d5637cc13388a90d6e22cc34086b51172190410788af06c219fc34285e30de2220c3e289150ad334ec44f43fb8d5637cc13388a90d6e22cc34086b51172190410788af0516224433f8e1f0de6220c3e28d8303fe2a0c1a3c60f0c020fd2107c6e30a261caa0a3c8af00a222f413388a906c20fec35b88b30d6a22e46f98685028e22dc6a0820d040a220c3f287c51b7a1acc5ef832d0ede1d340568d8b1161051e4578051117a099c454836107f607fc35b88b30d6a22e414588910cfe155470f86f311061f94107814714ed083e3298361118d051e4578051117a099c45483610cfe0a2c44886b71166387c37988830fca1acc5ef8dbd0ede1e8c1fd86850f8a0cb400a887711ea158c6f986ab050a27cc289844908f603b410781e1068d01466f986d90d02099c45486b711661ad445c86ab00a222ec320872b0a2632744da83d718fe16e457583f480a31a0413388a90d6e22cc35a88b9115e0d846f986ab028e22dc028889f0ad2221c4588bd316ba26d4495ce031129221e36c844311ce118c1eb89b91c1e24aa2b4c6d90c8e182c44385690e5609d40ce8398828f22bc340826711521adc45986b511720d8414588911be61a144e388b116ca227c1688bff112a1b641eb8a670b6a29ac11f8b2d1c0626e41e583f5028e002a5b2cdf30db21a044bd49c784ce22a46f986d90d6e376c459468184ce22a435a88b90b7a37cc34088b50e5e22f43838d67138e099c45486b711661ad445c88af06c20a2c44886ab07ae010c6c58b2d148e29ac4c48ab1878a0fd242ac0ff02591a0634082671152271c45b88af06c219fc34288bd10aa37fc44f485584ce22a435a88b90a3e1d1c2dd8df30c8222f435b88b3115e0d8414588910cfe1a141768ab108fe22542d088550b52265e08189969563099c45486b51172147c3a385bb1be6190445e86b7116622bc1b0828b112219fc34286ab1162339c56a86f311061f1470046819be6099c45486b51172271c45b88af0e5a22ec028889f0b7a2ac2028c3610d021a1410485f116ca0b4419581a7036a06bc3e088db0f6a23ac3ef82930ae21acc0284ab1956237cc36c826711521ad445c86b7116622bc1b08bd316ba22543818e030c8e31f25aec685035e02fc5ae4bd38d56187c30583f50a26112457d4ab19be61cb445d826711521ad445c86b71166271c45b88af06c20a2c448867f0d0a1aac4588ce713e222540d78b65113e2ac45e988ab074e1f6c3ee87d111a60db4196825f0146221c473846497a71b642b48b3591ce1c0a558c61f0c160fd42898afa938f37cc13388a90d6a22e414588910d6e1e5c45948178442271a3cbc5b707ae010c53385a107c608fc07f8d088f270f0c2bf4725825604c408188728d670b341d2462f838a01b21fdc67f0d0a0cac1fd88db0fbe21f45ef86f11b5e1bca2b4c27b110d0fee3428d6a86ab19fc65942679be60a2c355889106aa0414677828b11220d540828adf007a04bc0e98267116909ae34f872508f5049e0e2812704d30344062800a84cf0a2c4488355020a010c097819f025a028c11e86b311720e3c455806f0106071444a826703fe09742d685c30b8a22dc45d820d041208141fd800b019222c425e826b0bde09a21fdc20504120834051828b11221a0c06c88b1097a09ac2f785690ed61e5c22e426b897a09ac1db82698ed61e4c3e8867f0d0a0dbc1b68137027204d43a8826884d71a0c340856b102e1172133c28b11220414021812f038a2254041808500de067c09680a3047a08cc34186810cfe1a1419887bb0f861f043e888430f322414475862f0016022c06488b106de0db425e8139026a11740b483fb002609a43a8826704d62562317c0a300860364012802719ae22c412e83df116e12f42d685c507a6058c45d8591027204d4317854b0edd1ace0828ab086ab0a2c448867f0d0a1aac359824517a60d5445a8b35117a388408080fd15be00f40e989f51c46227c45d85f50de2220c3e28c3d06612cd61aa88b5051622443598e2115be00f412280fd03a601a419381310e5e16f459a8c3709ca137407543558d560a2c44886b317a638841aa80fd117a2b7c122803d13ea227c340867f0b7a2a744db8081117632a41f385f5116e0ed466986f097a70914712835f178a2b7c3bd8a1d17a622da712c1ff048a03f456f803d13ea01fc44f85b7041222da711ca3b119938863598ab1848a1aac1af8bc50b7a2d5a1aac6ab05162244359824519de2b7c07e88b30b7a010c12d808101060f9c098835508bf120c45843558db20d541e4845f1562002a028c3fb002601424faca1d05d627d40054c5789d6315a42ac1c510a9387e23684bb1c3b22c46738ad49c37160430e860907ea133c51f4e15848e169a4e5c23d139501561138055005537ee03481da806700cc098403f807e07140984df39be622fc35888a89be70a2c35588bf11221ab435788b91166091468ec10519df0d7c63ccbe717892d5e01b824506be2d5c61b899d024d2f9e01b878b025a2674012825295ab12ac26184a593a61192174c879161d0a2e193828b05d20d9c68288bf070a) (ReplayFast.packedGroup 6 0x22c436383f901fa0404021896108de18bc6bb88bb0e12288a1fcc48311620fe45a48cb30d3222244558ad510f226b204dc8b90d8e1b0c082809b112a010c0d78cad025e21dc44189410fca2ae45a7870b075213dc45d8627058e11ec2e2867b0d4e38821fcc0d5025a04ac4688037178a266a02ac8af07f201540ed8245114a22cc44a84fb035e010c2de89b704b607fc163899d075204c43ed87dd014625044698a1506610fe602a86c103b60914375815719de22cc08084831162371c06a851b13ca30cc48f41db848a1b0468e409b9bf60314541405580aa1a6436183d901360fe445288b91166117c02181db01fa04041ae846f117618b451a800b1a82362444f446f808611ba0edc04312ee301c097800b19a6063c43a81db113e237c45d85258c5a3622237c5c5147628cc29243f980aa1b0c1ec88b71166117c1adc04312c1026e02a86c30d3211bc44b88a5117222cc45885490872026c021835b07f1225e02a86c307b2010c712862f916e170c1f189cb1a1111be06a8a9e87f30e34097838b0c5d0156452805500860fe470283d9117222cc2a48897020228bc45586d306062d54444888d0ffa20242378a891176171455e4a2f87161b7c03688df0e8a22ec51788391a0e2ab644f8b190c1637b246fc5c51c1d225e021879f934a04b44bb857381b2002a292c9d500150fe62b98105008604bc3cf823300aa158c55683d31bf622e444a854919a6010c08289a511be22c425e812f033e028c18d86df13362674037808507f209741f3802507a23344204870287f316b42e285931176212c4228843108e18b43f2881310ba222c385870f07521a243678525059a11745a583f914011e7e6e18cd28ae7010c02a85631c4a2a0c70280d509d6315c5b2803f191204c42328a8713ca0f241e0806d033e1a9c222800b04820e2c1fa879f133a0af416281ff132217842d685c50bc6315c1da80d50ae620e442089410fca225c1d482d11175026e45586d306062dd45aa405580aa026c1ec88b71c4f010c2e189cb07ca0f8c1e5800b178a03f40978e21810a266a04dcdfb013622da46fc105088625dc46f409b808604140978cd3133a026c66b89771c01026e2e18043020a04bc18d86df133626740428cd704ba0f9c075857701361aa202ac055116d2a0e0828dfb134a2a0a02ac0431c4a170c4e5800b1c4203441ec8c8900a9389607e80c5025938861348dfa91df1a2c34388ee9c3f09ec2ab85e0945f25045174e1d874e1f6c3ee894111a628541954ddb81aa376a70acd651111383e21883e4955b04145564b6581aa13ac6ed8a8716c9381622f88b296bb0c4c0828df316ba2d5a61ec141187937ee0828df31bf604b2616c6c3020a110c5e28c2c9c030c6c36181050886370c00581f9127937fe0ef826e9bf700e45e24df38d860414096812b00fa266a6edc4eb150e1c0a44bc9f109d6225c543889a9b170f240154d6b8cf622ea6b1ca95074d35061088b2304a534ee11e821110ea094c16e839a957b04040218a3b1579334e0c78dfb073532de1208252880f0e9c1d28071059206da02ac3cb00aa101c51d8cd6996703544688a08969313ec55c48d1807a2342434c0430b8a28ec43489d51692097263ec70b0c6a18cc5a548038a9e18cc3fe8802956f2adc0364c3d837205c25fac7030e0218343a24b6596ca1c02584c145161201b25e9c4d902e92f2e0ac836e92a7360407e8952976f1f441b74bad811a030a5cfc1a3035a1d5a5b4cd630655226e5b48700912f226c5aa889696d31c0c5b2c6150e892d763608cb696af031c59cc0d700152c6636f86fe952b25e45164a8381a2002a53bc857125a2d5228dc4eb12aa1b7c3a2838d0e06146c64e84451a6d29ae5cf8bb694cf263419c8bad066d27be2ae8e148037006c01483e093af03844f749c7819e038c005499796d222fa4b5c1450141237e0828c0700151dee122877b178923460e28128851709145ab8bc506bd099e2188b0280a30144145889104ce37cc1c3814707122b841d94797820a1a061aa85a183a22b8a133c05104ce22e43568bf5117d099e145889100a2099c34084510f2e010c2de87e711521adc45983d70b422cb44c4810300522b8412e47e7848a324412d4685890622ca340c05104ce1cc445e87350516224445887971aee1a0434281d1037e01b432482430b511a16028828b112222dc33f86850de2220c3e28ae5014603640648cf90016227c11f87e713ad1a0634088b2918f2a5437847a3806e04c23cbc7a3051622443cb82668f4722cc13386819c0a01421fdc40909dd0d56097803d15c5099e028828b112222fc35888a90d5e22cc0828ae3076229d20a3c1d112d50146340826711521adc45986b511720a2c4488df30d56014445a8355028e22ea1aac50d0c8231dc107869f0dca1b8423d88df07ea040c214806d0a7a0adc58c414786aa22dc3558df30516224413388a90d6a22e435b88b30d02014445a8147117a22bc28683611a82220c3f283a7033e151459c8b0d085e265a1aac6ab1be60a2c448826711521ad445c86b711661a0402888b5028e22f428688af06c219fc34283550c8e19244908545166210141fa84d31796225423f88b086ab1aac6f9828b1122099c45486b511721adc459868100a222d4286872b0d3e1b9423d88df020601b41608938828f)))) (q (q (ReplayFast.packedGroup 6 0x1c025eec6c70fb61f744a088791aca1c2c51184b3098a18cc2ff820d16e9246e264897685e72824179891a971331f450a4b7591a6359419684b317112da61b38d3111b61f7c4624b498e36356452a4b2b8c1609ec14e4ad589b2355a565c2a905b52a5e2ab857c94ef13b4521c61f0e0527c63608245127127ae0258e07112127a636884f90e1927765ef8d8f0749245648a85fb1a41200e00a884d011a200a4d0c0d912c9257e4d08d828097012c45f480386c20e941d3884900e20aa46d645898bf6309a1dcc3b9017a11722a8cb071455101e1b086c7060211fc40185890f761f6c43b8d8311d2101c5118b0f002a02b425984c50f4215440f086930f9e364a2c4c30111ea25043ac85891b2524be47a894112be364a203c3a7080e05fc5bf892f1a7922b61b08527874a0e9c35980710346149a40fc62d1086250460b478d842208fc12b43fb8da62d4c5a8888f05aa0b343f287c50fae0e9c1968ba907f5012e02588b48e870c64063833a88df155c62543fb817e06da174cccb122901562228c04809722bc1fd804b00aa11bc17488bc8a37089454b42e981b622cc54c8c9915aa0ba4444416b9532119202ac04b07f601540b588a508a2044c4548361117a22cc6848c99111e1f143e7851b1b0505ae45283fb088611b402a804b022622a41b088bd0d8e342444a80d50e8623d44568acb1a7a22ac021869b0d2a03b423289dd038a05ac4f447438d8e0d8418087bb10ee3132025cdfb00951a161198cbe88df110c6bc846f062e28d4005404b80962292285c50b07e9012e1fd8d8906c21a1445984fb0e8606bc53b88571a4a1f6c3ee88f512821e544698d3d13d61c3c07a80f70d9e1b441588e1d11d2078405d874d0ea21dbc3c687f9027a130402581648e871bac22888951b8e03545438b488d0b36241b083fb022627c444a81af10ae34943ee88d308da0d842288d8311d2078405580bb0e9a207c245451b9b2634f4474808d0a35149e3b7875719062da21fdc3fb1161116e09680ed197d10f65ee83a887f710f402a88af11520fec0ab84bd035e120c45988bd08b61b1c0218527195a227c43b8883043a25043f2879b067e1c2c1d480a316ae189c163816913aa1a1402285bd18d90fee4548113090622f444a88b30976010c293889f16fa0c041b08b7515a22c3c3a181ff07f6220a293c043161e21dc44189410fca2ae429383a7075223045958d79119d0fee06883fb0fca290a5bec895114a087464d4b7586c222f436384bb0de622ac45688768e871d0c3fa4b6586c22d9221ec8b1115e37ec21e4b2b858e0b444b7825c8d0b16a412c88b90b8a14ae5a788ba88b723045ba8894887b22943428d8911822dd444a846d1656227c21e845b0a562d2a595c8950602230402a8113183e28bc45b88ab115a1eec3ed8d8311d238841d283a717be0814056874d036a149c3b782a918ad22b6369830111ea1f444a08d3d06de2df43868091092a22b221ec8c1087a1eec3ed88e917be02b46d5443d9182044c47a89411a7a367445b82091b061f0c46d89050fbe0e941d38bdf16560b3c1648527015a10f4386845d076e302a6cec8f51b2608cc4608d3d01da250402181130ac6170c6e58d9d046a360c47481ff040e028c05682570e9a04a43be81b901f228ec27e88bb0c5a1c3a595c3a517be0b3c1648b2b01f138860608bd89c1f24dc19d4dfb931a2d5c5cd4de181a6278c558c8cf067d28be021829911a2002c10f805d14a6380c517814901a22ac40154c1f8442307a5bac1af16e9307e30d8c1f1c061b6c2ab897b13821d1260fcc1f0e0a17043a24dab86c21eec3ed88e91b060e940608201059e0b244784d9d86c21eec46d88f50fbe34f46c98bdf074a08cc11b82c7059e1d5c12b877f044e085407c808b00152d663168b589b1301544544d79818e03fc021812c9a3b0c8c354415182a20dda49ec55d064224f25a4c465088a2d243804d09835e130c4bb4a83929e0f5c5414cd38796160a3d6c7c911122134424870b01da08cc31387ac996710e421e80f882a306540a84b7381ae2dca62bc6d3156a24bc38648d18dbe0314191814506ee09ec13988d102e205d402f84d907e9302619181451a560fd2603c0d31a9d2fa602e8a5297a70f4c6044b75916222945b2c0bf169735e41d34b498e0632743a24abd8d362af259cc98900520f8a586c21b045e002a54fc94111ea2a7a55ec2ff0d4e2b4c1a54a9f87ae2c34541c0ed0d7e0d3c1a582330d16285438584f70c4e3672517c0d11b551d0e062874293cb02fc474497792022c3a3a1c32301fe1d0a4b5c3230e8523460c7839c918705245e94897862a24f23fac29900150fee02e817b02e200ac25083fa8e87112c4b5470980ba24da28dc01503c2030a02ac055117d0fe6189804307b611ba02ac04300aa0c4c1ed83f908df036c19d8d2d11850fe61fc86c308dd0fe602a83db07f211be70288b487f304146fd89a516710f6e06381db81fa04b204dca3b05f204044cd8c8a80ab22d445780550e8622f4363809b0d8209140ed8cef1166040424189eb1162222443c8a23161e32b4255889501aa11ac4f2891f07f228941ed825b0fea04c21fccbe91bc2169a04dc8bd0d8e22e404d83d9116613ec1fc8895035e32b42618877110225044188b6d0a5e010c45d84170b8a0f921fcc8bd0906) (q (ReplayFast.packedGroup 6 0x2954182820d0d1312146e54305860a1a223d4c1b11b750dce08e897711fa297c452889f043a38a445584b911520c243d481a50362316c47a87d106e62ad40f48a1698b71f6c43b8c5a86e70c2436388f50fa22504506836f142e2ae43858b7901de0dca714c11d14be22944bb8e2591fa388e44f8c4b1b2d381e5ea889e92ef047462b851f12ee381a710c877110625043f2870b0cb60e9252fc2d114be337a703c8910ba62df466f889e92ef1b1c08e84c9124625dc43b8883035a068c47a89410fca2d3c38583a50c620b4445c88a51122227c3ab877f0f4e33344548e071156283455a8309196608e40f588669c0f08745628b57067d2c160218b049bab05ec6e8c05d001529a63618a689b9b1b1c5a7888511d136b62eb8560935326cc10488830f8a26a2136c6c704da2d3c6d5c8851701367647488db0fbe21f462d426d81721b1c3168b4f111e22243f288791aca0e9413683a68e9715ac3318661076e0b543a54bd391ea207c5e9834a99070694641481b86021c6a344c865188a2e4c6dd44c7817e149c40d888f169e1a2c34486cf0da20cb446d87df074a0e9c16a82cd034625641db84c708b9149e3f287c50a4d2cde31685ed0d8e2cda6c7c1b105b534ee2f18a22973b06040db4b93834a2e4a58ec36d03d208e22e9c6c710ee220c4a087e50e162ae41d283a70c62060416a81b68a9f0514677817484db2e7425982cd034a27ec16a876f12e60b4461f880d10ee220c2a785d30f8a09b4182871a802f02e42598b1d017212cc379888310fa1f143b0871b1406005c4324c5b8d8e2e741d286b3074e1bcc2f382d5034a316a677c4d309c6302660486e707e92dd643c85e716e923f60d4891a87f723f449143bf86060fea08ecc57023a0efc5f8c73917e12d9e4dc83d0877f04041b288a918ae22ec3908367114a0d944548c1f113e0c4c54288b70b5e2d9a1afc31306be0254533411d82020d944548367114a34040808cef11760d944548367114a0c4c08e86c10b76091467e8a3b04aa233c5408714823b040445b836511520d9c4528313023a0efc65dc21d06750efe08e8c5719de22ec21685c5117a0efc44f413f8b8a28ec1f0824104a9041e083813f01410f862e28a3b197601b21dfc6c7020222e44d98877128218d443e883d0bf615241b288a906ce2294189833b03fe233c2b883b707760efc3618714877f022c4a088b90d8e1c2c386863309ee345c1da86c711660f6421c84ff0a020f841df806f049a3604455411d82020d944548367114a0c4c60a810119de22ec2e288bd0d8e0d944548367114a315c44f89b310ee220c4a087e5023a121414488b30d861c341d484f7058e345c467800b047a0952677c10119de0d944548367114a34061898a8499df040445e83651152315c45b8c6d0e4322e4360872097f70cec5fd8252997f32741fa84e10df9048e12285bb0d8230dc5e2835f19fa048c7114c95808625b4096810507b1026e04d899082a712840a94bf19436138426883f5193a2fc25fdc037126d2cee17288cf04a92c160e480d30261274635f8b3a9383325422e4101820222446fd88c11151205639c89c08e231714021825904ba0ad451d89210d2b040c097452b85a22fea080c89118ae1c1c228852b0d8209142de804319de26dc12d80fd020232a451d82b7102a19346ab806d07e230dc2178b04856f010c12285bd04b62e1c0058c37056e355a29dc24504b60b1c36385ed144621dc44189410fca1c2c1d48627033e2e1c0988c37001514ae680889118ae229445c80430a5622f438886950d8622cc1ec843912da22ec29d8cbf0da622ac292889f10ea274265fc04312da22ec5a78cbf111114ee02188b70c5e170c07e83e5025e14ec29b8700997f20ec021896d1176229438383a10a92341c3fe889f060622ac1c68d3b13a30e2c65f47118086315c45c88a51a5a041407e810111660f64317843912da22ec38886d311560e2c65f823d1a82149444f47118b5e18b42a48b4f1112223441d87fd1012341c17f83030e22227c45589f51b0114ae02188b90d8e36244e88d2d112a1b0c49183d910ee25b44a0852a9b13010c45c810501fa0f64317896d18da22ea696ccef025e09044904ccd999a0c4c45c86c1048a0d7c67e80fd1a5a247c162806d119e35662de807e818f22e406386c10626355c19d82491b462c32063c0c7161a12e26abc921025604c408088729a5b1574696800a9a0337ec4484ccd86261b0c0828df3134a2d5a10bc21716ae0ce24b6c5c512d932d618988bb0086171421683db07ca233c1ec825d01371b0c04d4c6d8bda32d24e0c60d14de27025b3c2d10be22d9c6b086d303fe31b2665c4b30de532fe4908043191604c4097806d012a10bc6e6800a929718b44a54c9b991601b2144c019004e2f3a08bc3a5074e0a243e4811714190a2636387d310f2285c14486f0990706c43b743738ba212541b949fd843627f263ec3091155104660f8d99054a0a74208806104e6019c1ce4c6d92e222aa625c89f1896225262bc707074211444f54c4d8d8e19ec33e86270bc63334385459f8b3e19da4e1c6c70fb61f744a088790e161bbc31389c298970a64065482b8a0620ac3d542c186260cec467810908962a0405082c11a012fde38086df17ed307e1898c14982f2c7c6e88e02981713646ea4c058dbe) (ReplayFast.packedGroup 6 0x5ec0a2837501d2009451043ab82b602cc007870708a20e8416088a500a227ac1d587db0fba2504469832d11d21a2c4548b4f0e410eae1608a7d02b50b06007815b029f0d9c45241198d823392023c5df03f61582007c011001e16142d4846d058222a43588c570a3e056c1b2804711560c243698a7d0fb623d43e88941174e0dbc5bc870d027220ac2a5404782b606a40ab800f0b520b0445486b118ae0d941b981130e0e011c1d587db11ea25042de8a9f150613dc3518b8f0e1d011e1d082c705a2227c10e8dd3154e205c10e8b2b154e2b1436f86bf0e06187c1fa814f0a0e1124254800b112e24d400c84810b36165c12b400f801e004666a8894801f0b0445c88a902b60d9400788ab16a624b453e400f82b602cc0d48157058222e431685a908da22a4358836506e61c1c1d086df008e223c444888d0fca1d8c3e7883b10121ea41d58c11058e0b4444f821d154e003c07887770fe60f5454488b71706186c208400f8696047c1a7868f06160c34016823304ae25d42d688b70b1a0f543f6874d0022003a023c15b0352055c31685a908da0b0445486b118ae147c1b283730e0e2d3c387868b0d0e1b3c368874b06960d2407880ef023208d411b8503104e20944148751101a1dcc023841d05aa1ea403a87e28e971b7c28f83a10f921f3447a883b10161f6c1d582c705a2227c10e8dd3154e1d2c40bc6fb08211d2e3818b830bc622dc2d7874a8b531c540ad435f8d6223d44a08bc90f6d0b0638383a105821aac35685a88583056c18988d1112a06a460f889f05a21c1c1d0811d102e0eac45987db0d86250449c824506be353c1604939862622e4316870f09ee345c53348d193c6299a40bc48502b50dce329837300a2229432983730d6222a432983730d5a1aac38383a10b530c4c4cb88b9048a2a0467e88cf102e0e6c16285a8902f09146ac8d6e87d304244b5415b82b605740ad86b1115222440ad86ad0e0e265c5ae88b882bb0144452415b87d2056c40b87db0fba1f444a088d3112222546f0815d1149205e0ad83e918ae147c08e86568d27250447a83a5074e0b54344c7e9036d195e32b84c682b70fa40ad865306e6315c08e8707074222a44488895039213942638693113e23143ee88d306021b7c6c1832d0412028c45b88c30d111fa60bf8b7f0eff1a2c1a5469391a20a6432dc2691ba917de47a87d112822e7c3d38b530a970c243698b1d15690fa62a587dd11a6056c08e88a913ca131a148c94111ea06140c18a15069509c61f485f7009e09c4148454b823a131c46283a5074e068c16682d5017e056c62b851f0ca60dcc08e88a9113e0c045eb88e9173e1dbc3bb87bb0f821f143bf87a7105e23d44a088eb1966364c2a5865b0e1e1c2c36884710a05152e4a0826d117208e42db81e103d622dc2a586d10d2519761db85ef138109b647a862d04da2d3a263c891080337ec452415b9122056c20084c70fb61f743e8894111a619740aec11d14c622ac3698303120628b4386836d06de03040f1815c8cbb22543f488a48b6f16dc40b44c7823a131c200815b18ae147c32bc3a505aa0b341dfc3a7077e22aa263c15b112204741d282d116fa227a200c89102b6194c1b98c57023a22543f484e5114a2adc44f89f101460e2c6ab43bf836e2e7436983030e1a2c945d4415d830a2b220adc8910ca60474263815b0fb61f744a088d311562d4c6668dbf1149056e32984c7023a0e9416883a7034601c462b851f1156227c3698c1f114a0c0c05f83bf065a22e43dd87c30d8209143e8894106de1c2c0ae813902b6189c32b865d187224e420083b7116d2e761d383a500e22e72314c4390c511eb635887ac9a4b0d84692428b8d820a2a6b7c31b1b012cb61b38d6e900716f459646838652200a314c6830c511eb635f87ac97a71ab45e94a9f8d622a7a408c051102135862d78d60925f01444974d2580a23492624c36718910a2e2db828a97cb1b045f24d03844e340a42fc5af10bd21c6028887084d71af413544238d76108a6dac6b71b6934be0288d2e97df01445f74107863e041a526c5551499237e02088de9b3b1af46f14d3d86c234f258ac1d116292136028884c909301444244d178d86345a107c6bb041d27be35c8e1292a71b044f748178aaa205a263c373112204742638c568c9f00f412944c78dbe1c1c6fd88a5017e27c444f838b12a622e432784c7116e2e0c30d84e109a2387c1fa495390ea0c6c12286c112a6370a4f8c8c505a21f6c3ee894111a60ccc19682090d16250c45b8b4f13e1316e36088b894c702b44bbc3070659207e00980528ef7042c0364689993e1c0a239c2d5035a0eb21b9c18111790c16583834a84db1c3c40f868b0da20d2c2398502830322ec1b9811d0ef602e40c08d9d1151060608e83730ef609b445c82450302288c2f686888303047413686c710ee220c4a087e515721c2c1d381810c620c123bdc11d06e61b1c62b851f0ef622a4180847f0ba6288c5878d7714c625dc45c4a63823a315c28f840708aa37323bdc891023a297c44f837318ae147c62d8a231aee08846dd88ab077e22e412286c10b6e1dec67e8a6300fe279a6ddcb0f09561b1c4918895156f21d4134838b071a2ada62dc6c710ee220c2e989410a4e2d3c38588b713e322e431389f092ef16dc2aa8e0c860b220c3f287c50e36))) (q (q (ReplayFast.packedGroup 6 0x40445b85c3139506b62e28a3b13a9040644880430136003c45280510e0e0e8402584dd124a03ec005823d02d6350444f81010a4a22e461982b682d7070464541019122026c00788a500a21c1c1d0804b09ba249407d800b047a2f147008875113e149445c8c5b127a0e2c67e8d6f088a24842178cae81f703646f240e9879e0402038c00f114a014438383a11122012c28f88bd0d8e03a445488c10602360c56887bb11b6234c47a89410fbe21f403888490e160e9c51181ad034612dc26582b10b9103a64488043117a1b1c00788a500a21c1c1d0804b013603a41e385c307ce10bc50488ab060605ac51186f30bc612ac4b440e99122010c00788a5117a014438383a10096026c45b80fb11560c0c0b58a23136635dc44f842d0b8a25b417680e907ce23340148c2d07b103ee4488043001e229402887070742012c04d838d0716248403680fb025e21a46c488bb0b7a14ea0b5c891008622f4363800f114a014438383a1009621dc44189410f8a1c2c1988627014604b407e82b71b11040606c846a818f00a4005409b801e229402887070742224402588b1000222ec04d80c7117a04040ff88148203031c45e809b1162000445d800f114a014438383a11122012c39c860d14de04040b587bb0f86250448285bf085a15ec33e8673076a0ae4313892112ce151425584e509ee225405f8ca308b9031e04d85631162000445d800f114a0144080870707422244025851f0d8e16fc06381ff01d222a4180847f00e2234c43c88e914c6288c379845501821ff420381e70aa501c602887dd0f9222241d283a7109201c4154868881d3010c4b689b70e220f62063c891001e229402887070742012c45880011176026c12385bf0a3e03a4454804312da272c00580fd0516031c69642478b7e00e41e58bce81d31b1c02881010602360c23f87bb11b623d44a087df10921c3438582b11739026e45880011176003c45280510e0e0e84448804b013622e42dd80e90e7210b412386730cf6327451d84d10382259a074c8b1000222ec04d88b90b7622dc00788a500a2040438383a11122012c45e8123115209240ff8209113e0bb407485e3008610b44b6859f04ad03a618086c700a204045118d8d184e21dc43e807111ea25044248d3d0fd20aa407441239172048c0218c8684931b1c00080510602360c56887bb11b612cc26288f512821f7c43e88490e160e9464b82a90fed091e39c863b0c8624844708546813722dc45880011176003c45280510e0e0e84448804b0b0a152412388bd0e72026c45480430b8a10b45e789bf076a227c1048d830f761f0447a88eb1a7a15c407685e30ce630041f8863f07a224841448128813722c400088bb001e22940288707074222440258247117a1ce42c280430b8a10b464a896d137e0a241ec8bc50135091e45b88b1000222ec00788a500a2040438383a11122012c36382471152010c2e2896d179e0f4c1da8249125e1eec43b8d830ace288a124c54900a2257c0ff8209113e0bb412b8233179a2122123c5851162000445d800f114a014438383a11122012c021896d07b21b0c0828d2c82d71ce451683331156028c05f8895039236844618c9c82bb028c02a415b918a05064bc8d8280670364019400f864e003c38383a10282224445888a901b61ac4025815b117a13740b5415b91220c9c00788b1028222a435880db0a361c1c1d0804b01b62a6423284ab0d8e22dc02181310de6067c49085390a6e21dc44189410fca1c2c1d48627058e056c45d8c4d0cf216b42dd88b90bc61524614415b8d8e2cdc5ed88b9113e090c10e8bfa82830c9c007889107f222c209dc3fd0275003e383800f0d5a1ac44528891132e22e45ae88a881d31dcc03287810f5632cc11c81eb1001031e36183d8801f003c45e8c57000202f65f888ba801f02f4455800f115222444528c57018e03a418486c7023a000448d8923034606b443b888311ea1f444a087e5156a285c38583a505522d1a063c00f115222444528c57018e03a65828894817b003c45488a506d222440a0858501d21b1c62b851f023a000448d84c91246068c0d68877110621f44a087e50f361d84385870d074a0aac3b980650ede20a43c788590c6e0fac2e785030872219c1868b07027a02f422e801302cd050644888b9018e03a66038894818f1b1c44880011176315c08e891b0992248c0d181ad10ee21f447a89410ec21c2c38686350c66031c4598d79119e1c42063c76f087215441dc8500801f224445280c7001e0c4c00088bb18ae1c1c1d086c10b7203a45e38cfd01fa0e6c1628b8716ae002c01c833b00522f3a074c24704922d5c6ab40c79122229400088bb18ae1c1c228838d071624840078585018e16e44398d5716ba2f3c06b83d107de102428e87b0801f22944488001196a315a000c00f00a203a40ad88ab1a622dc43698b6906061eec0d481a50fa2250450b836f16f21c2c3868495190618ac000400f801e2292074c00f02ba0b041d5800f06e6056c089870708a20e8462b88a5112a02e4074889f118a1f744f888d311d222a2074c4e50dbe0a6407483750016017413982eb05ba01b40de814102ed0dd6191814506ee0af413d81bd073a05dc2a7819d00be11341fa4273843e0174595829b054a09cc30f81bd15aa0fd2074c4e51412073402c82eb02ee) (ReplayFast.packedGroup 6 0x123437888830fca12141d541098002003c08482a71156340445280b9002e047215cc9fd161a334c00542a7801e042447e8895000222ec68088a5002e227c110861105e5005e00780b9002e1f7446988791aca2d2463584b3098a1fe200bc00f0d8e12140288cab074a0eac0d281b10592005c3ab421b8b7e156410d8ad702020fd2054c8b10152377c00740a9916e22c400088bb117a1b1c00780a9114a0d9c05c89a90b8a0a9c45982b9115221c447480f10f76236c03889410fbe22e431a83a51b1e32aa15cc2a71166003c05c89a906ce000445d86c717ca22e447e889505b632ac1d282b9034a06c44558b2906e90b6e00780b906ce014400087dd17ba30aa15cc89f001e0d9c3638cab074a067c0d281b105720dd42558e14854f1214007411d96e204ec4818303034a06c41d287bb05b61f441538a16815322c400088bb085a22dc45e800f0ae611b408e88a906ca23f444a80a9113e0c1c10e88ab14e60c4445c86bf07ae31fc52383f486230c2400088bb113e0bb42e2800f06ca23f435886c70a920eec3ed87dd138623d43e88879062212cc2628ba719790eee184800f06ca1b1c1d283a7170a06c41ba82db111e0a9c3eb836c81531ac4007836500021b1c2c489b31afe0b240d281b1190621dc441887d0eee25043f2876110b61c2c1d583eb096610ec31b854910ce0c2c58380a9077504764588001117610b4007859711721ab408e88fd00210eee1dd8a028b2f0f5c5da85b912a60f741f2800b078a32c22b9c715001d15866318a7909ee1f6c3ee847b11ea21e40768a0b0695154e18086c70bda1e246138877110638840d288f50fca1f1452e868311d11546243800e8a9f02c4474454b88c614ee1e083f48a571a8c2ae823a8a3718b42954501877222aa27dc42d11be26f2266c3030d8e01442f6878910ee38843e8894114ba285c385820516ed1256007836507fa22a408488b088ab2d3c45c441d84123872208c209152a2312204ccdd06e5101e189893e87fb0d9449f831311510f3e070839b02ea051446743bf8bb60dda1dccc6116a908ae16882091659060645e800f11fa060444a85c11772243406586a504550eae36388ff074e0e940d281b105921dcc3bb882906d2140c4ed439d81c224745d1893687370c5448e4375969e18d416d4373853205ec2a78dd086d317f42f587fe861b1b9c43541418d620d940d986c7060232ac0a08c2718c62ff43ed820d0bf217a4053886285631b1c3e488f50f961f4c43c87db11160dbc64b8a23161e29f455c84950999046616d82ab054e34643854109800222ec007870706ce047445286ad132e0c4c45c8119048a16ec158810916750c1e454800f06ca389445e426d86ce26cc1048d7f11060b2413687e5034a32aa160c8db0bda373a15cc29905da0e341c5806d0866016401a85cb02ed09261248246856f31245c942b1823209142dd81090ef6233c03f428b99de0dd2144c60f0af504ee09d8367035202c45b0413b86060d9c02886c70fb61f743e8894111a621e41b78ab91206288c4d68185092a029c09d414186ce050453c427386ce06a40588b4a81d303a4232426d93660b3c44187570f8a3122124c205041a08241b381a901620e9c3ee88d310f20cb45118c97096e0c1c3d0409b86ce014404d424786ce06a405889c5074d08ee6ee894483d7137c4ab80e99bba0334005409b89f6318a038c6c700a21eec4698941175e1eb2007c0e9117601c40ff8891001e229402887070742012c04d81eb078e16fc123899483d7003c45280e9117601c40ff8891116e082444f80430b8a26ea080c5571a9903ee064857281d301c40ff8891001e229402887070742012c04d80e909ba249407d800b008606b445b82090202227c45488c103d622ac12488b90b7a1e3411d82c712420e943ed87dd11ea234c506887b11d1092600788a50e0e224404d80e900e201441d0804b03fe06b445b81010412227c45488c103d622ac28f8b5316a2223c16a82cd0fca149c1df41eb80a20e8402584dd01f624940058ac5145e05ac45c88950bc62c4c2a485af0a4e11144208d2281d3194c03881ff1122003c45280510e0e0e84025809b0a3e22f402181ad116e35dc6368a23117203a42de89b7115106b61e385c3134e26845e1416b8dbe1c0a074c8830f8a1f9402888c1115a174a038c891001e229402887070742012c04d807109ba249407d8043001603a445d873912ce07040d640e9801e22940b588a91182014438383a11122012c28f8249001e22940b588a9118203a445b815b113e224404d80510e0e0e84025807109ba249407d800b03d62b142d788b881d3003c452816b11520c0446088910136014438383a1009601c426e892501d2002c10a8815117609b444f85b70c3609cc45c8ddb11562d4c44a86d3111e1f943e287d7074e2f2c19942738dbe2e0a136c071001e2294028870707422244025809b09ba2494074800b042a205445d816b11520b446b64249915628b46b187bb11b625043ef8b790bee195a0f5c0710dbe003c452816b1152230404d80510e0e0e84448804b09ba147c6c187bb0f82236c47a894111d61f7c42483a50d660e9c34982d503462e7c3bb87a7105e1c0c13685e3047207ac2b6416b9122026c00788a500a21c1c1d0804b00e2137449280fb0086002c0b581ad1176)) (q (ReplayFast.packedGroup 6 0x26e04b88a9001e000422880a9116a121c67384650146026c6c388a48137005c000800f012e22a41b280a9116a121c4598c0f0782278438185e308a20ed44eb889510ae1f6c3ee88f5128220ec11c88b90a9215ac04d86d3016e2ad204dc00108a2025c454800f06ca1ac405488b5090e22cc1d08707002e026c44f89d7112a215c3ed88f5128208e445c85490fba20ec3ca8ce70476077c60783c113c21c0c3808745193a12342f1846501460ed40d985710ad6082c08480ef01e223543a987510f1e04f40b1816109820a343ff8c930c66250a084c6b106960d3c34580b78b0e0422054c0971152003c1b280170002114438383a101522fc438188bb016e22941808273112a07ac44f860b0c3e04641fa88ab00aa1b4c051832d10e21eec07988f5128208e422a41eb8412056a05bc017000202a45f888bb0e06025c454800f06ca11440f5889f0c16187c1fa8445016e08ec44a81a9074e1f6c47a8941048e22cc11c850711722d3c2d7868b17a5091e47a80f306be283431688ab045b2b1445c41eb802e00045f888bb012e22a4007836508a20b4465087db0fc223d44a0880b045a22e4295823908da03cc1af81eb069e189c44a8233123e1a6405b42398d6222cc6738a82845b16bc28d41eb801e06a404b88a905a232843ee87b30fb6250447a836501e62a441af87b7069e18ac318862d0616285411c84ff0f4a25cc138880c829f09cc44a411d88de239a04bc00f002e000404b811d029e07ac10dc4d511ce327c68741eb8742003c00b8001012e04ec45a8707185e2fd445986df0a0104ee1e384dd019706044648445193e344a04bc0170002114437587070742025c44a8dc7019604ec44f8c1711361d1437c89e10782017c20a413b819622d400781b3002e1bac0008451012e371c44a88b70e0e0e8409d88a5029e08246b188ab0dbe25543818745193a111469b84f7083904ee04b8895019622d400b86eb000211446e3800f0e0e0e8424a813b11560ee40a6c9d7116504ee070895502d61d1402a8c9c8197005c375800108a2025c6e38895001e02a408e88a500a20d9c381813b113e032c53b860b11560fd4369830300aa028c48187bb0fa225041b7870d026613dc3ec413b802e000405486eb08a2025c6e388b7112a047445287030bc62fc445d800f06ce1c1c16882090a4a104445c8c5b11560e3409d819f029a1114221851d141210bc6ba414d927a07aa09dc3ad0f7a1f7405188d310762a6c19583b50d1e15c204bc8b70002005c375800f0352025c08e88a5029e02c45b088ab0276194c0a6889f1b8a239c1c6824705c207fc595414d916e0474452800f0412091a09dc0170dbe00040078707074222ec3a2822b1559026e04d889a812f005c05e8017000202a426e800f0352055c45b8113023a22941b380b104562d8444f88ab063605ac1c58dd30c16187c1fa844500aa05346ee80e500da113404b842f0a660ddc14b82951601047620380008153137404dc69f05f62782038c0f311650006458800f1bbe22c400088bb17e2005e00788bd002e114403888b501520f1c04d88a906ca1ac42438a791166339c3ee8c2f10f212ac2b086f70d2e178c689409b917a02a40078071116a06cc00b811d114a053c04d8cab1a1204ec44a88ab063611444598ce70d8630bc6b9830d19e105062ac8cdc823b005c08b80a9801e01c445a81b3002e114445e88b7015222940a78051028209b4454889f013632ac6848c631166339c09d889509ee32e445582991a2e11ec1c5800b06b228743bd40a9917a003c03888b50366005c22880a911520d942c48d09090e227c44a8ce71ae224dc6cd407180e2086c4524071802e01c40c083c7001e047444f8e1b045a08640ff800b048e111c0f58894823b003c1b3801700e206041e388bd08a21b1c52f811d117621dc44185bf12821f943e2857f021232ac1d281ff05560ada10dc071022e005a0c0c6a30aae2d0c464411d802e01c41e388bd161e337c51184ab1176178c69a88c8822f0f1c2e182250afe2f0c2ac89c680e3147c00b8451117a003c38383a1116e01c4452805106ce09b444f811711520c041398553112a0464455813b056232ac1d28b851b2606c4565411989be0a6466e8a9b150e0f24145800a822f003c45b88bd00e22294136889f06ce014400b86c70492225406588ab02760c0c65583a5170a06c408c800f06ce04ec1d28cab04da0b3464189730999032e26f8299071633740de837280e322f445b801708a21b1c00780710196227c10e8c59112a06a461383a70bc635dc3ed842d0b8a0bb44a086770c4e0426383870b0e1e1aac35686af132e13dc45c8ce715f5032e03888bd002e003c4d98877128202a445486b10b12297c55c819f035222ec27b8895085a35d2054c407002d01c600b83fd001d005e45e80a91162000445d85bf0ac61b1c007810911520d9435880cb114a02e400b8db511d222cc3dd88db128221f4038870b161e288c45c8633096613142ff40cb917a22c4054800f021222a41b286b10196060444f40cb815222f4458800f021222a41b288fd0d8e032c4558309022e1f6c3ee88f50fa221e4506836f161e288c24884c514d5045e08488a9019622ac184800f06ca045a065c00f021222a41b288fd112a1ac400088bb0b7e1b1c18a8225067a032c4fe821b0bc6) (ReplayFast.packedGroup 6 0xc32187c1b318d21f744698879151e23a46358201040e029c3a888d5189e1b2c1b488dd097e2542185c053116206cc28f8113061e22ac36683a70fba21e418589b1116d0c2e18481b3074e1f6c47a87b711661aec36687d106de04cc0298ce70fba21e4458830b117617d437b84ab185d0c2e11280e10b820404675830b126e1aa42ac8555001622e44b186b511c50c3e07083a1062a0e6c4678225028a258c45b8dfd0bf60e9c2558c30861b2a3c100830e856f22a445a88bd113e0adc455830900a6080c53288bb061a0d2c3db834f0d6a22cc119842311710c3636687c911ea1f4c43c87db121d0ade02988a9116a080c44f88b109be0adc0cf8707079e2294186820f1acd0c461888215134d0c4600589cf12750c360cf8053116222d426f83cf114a080c44f830d041e22ea187ca8f040e3112107c20f11890c360cf8053116222d426f896686171a7434f86e30a1615f215bc2b71156014c45888a9116a0c2410184df074e09c43ed88a511ea03843db82f399ce119215bc6e500a622c444f88a9117a22d410182b705a217d41d687dd0f660a2c13888a4856f014c45a88b109be1c1c45d8d67085a171414bc9ab18850a2e18a839b03fe233c1478145131d09c61d3820f91ee2132101c0ed01e622cc673898483cb083464041a180ba356c141417982f201e40ba419585320fd4604800b043e2fa20b0c4490a2611ea029c053048d03be3ed87dd11ea21e41a5868b0f11027e14583a680a7377c0ca809f02c203bc1b388a5062602cc0d4815700021144089851f0e5e1ccc6b388bd09921214459850d15be345c0378041085e233c19d80e7001a009c1f385ad0b8622dc6bb86f7110621f43f2879b0ec220f41d481690cba0b6c16882cd00a62f543b488ab03421db20b0cddf03520e9c3ee887901de1cbc45e8bab060d03be10d81611176079407741618e66377a04fc1950166055c2288113013e0d9c10d88a50d7a0c4c1ca84851bbe22cc2868adf17ca345c033842f008222e446785450a7a0f8419d808300f212ac45d80e704a609741c7800d19ae009c11983590b5a22ac45b83df04d615241e9872b0c4e192c2ee8b5b0b22171c14f884b108a227c3cd8813107617c415b865d198e04dc09c8202827b10c4518409f9bbe00040ca809f02c229fc35e813d090a22cc56f83d7085e1434523853d0e56138470c413d8002065404f813d02c229fc32986bd090a22cc1ca850d0e56192c2ea86fe82c306a445e820f0d9a0c1a03ec99d00fa096a09ec8bb0e2a027c35e850d174a2b7c21985450a7a267409e83f50892260c1ac8a9c827b0fbc638410d82d20ffc37a409f8e2a065404f80ef0d7614346fc800114fe043414b40ef835222a445e84c9074e083c3ed87dd0d1619fc36486cb0d9a23d43ca887906960adc0b080f101de1e4409e410d89a21c0204fc0011176027c53f87150d7614345d28cbf09a20bea04fc8bd032a06a404f88ab0d9a083a04fc8bb08a2044c24288b3085a09c462e82fb0b8a14341c989f7133a01f4579867d07ce12744c182f3021a027c5cb42f38aea33440038dac854f0134054420f87f60e9a0cac19506ce00444524195832a377a0a1cc05136a0a9c30183f5041e112428984a90c8a050c1cc424986020c0c45341e58e5e377a0cac001032a1cbc6af8894832b22f46ef8011032a0bcc45288951176121405c88b30a1a345c0f287dd11a621e452a8d3102c222ac5ba800d040e1fd444f41e5874e0e9446281a5059a227c1248b9311b63124531871b1a6207943a888ab001a1fd2179c8a505e61f744698d31060f0e3c45542fb8e66245a179c3a7033e1c54138c73315b506560088ddf032a2294454830717de236c07887df04e1065644a83a10e66229445482fb17de22cc07686bb0a1a11ec41b869f09c60bcc0ca4307914a206c4544271914a22a445d881b0d6609c217dc8a51b6a22a2179c50d0dca375c6f78c7685c3183c2df8672837b240437841958a1a31dc31e82c5073206f40ca82e107ea112467b42e189c62e2a16dc89f05a2359a15bc1a90166058a158c9b90c32272205ec0bd11690aae3968a1b0dfe136464e42a78c2613b44da42979ad22bc437f41f983f2002467d42958a26302a146c4bd02c50a2e6b287dc84e3236c124c87d02320d9c3ef887d049109b64f9889e8493179c0b08959187e2e82123c001117d08e651d8b00832f129c0cb41df898a077a0fac5dd03e9086e1b288a883bf17f437b41658dca22fa0b0c4c518a104663658cca82130c3c1318a1681971b9c1df40a18dce34aa04dc00f012f030400bc2070665003e3a8886504020caa000c001001e22dc00b821b0002003c45b83c7002e30bc4598551019622d2007c00f012e22a400b86eb0002114404d8dc709ba22d413988a506ca1c1c1d084e713c2239c050889f0c161bfc3a28a790fb61f4430588a905da087414e8b2b04be22ac05bc309142d0286000800f012e22a41b280170136137445a848708a2339c27588930dd6371c25588570fb61f7447a89410f2a20ec11c88b9016e05a40b280a30266119c1da83c9014202c445240a18a9224dc19e81ff119e028407681090add02de0008451012e22a400783650d62005c26e88b5090e1bac6e388570fb623d44a0823911720124026804f01521a2c5c440a986920d2c11b82351519))))) (q (q (q (ReplayFast.packedGroup 6 0x22c4176807102ae0e84089842d15fe2c0c5a183d909f5042e45e88a900a622c40078443021622940a088b7034222d411588bb1aee09440d983010d7609c46928d4301da08cc3ee847b11a61454520807f13ce0952128c1b3060216b42de8a5d1172083410282711a4a350c11b87e1151a202c513422b834222d40d98301001e0bb412888db065607fc1154251834222d40d9830c8457171412a82331a49068602988b1040614341388273033e311c44a41419152053c007822100a622c42e189a702822f0a08bc69d0dc61b844f98a4b0b01042e45e88a900a622c4089810b022e35dc0d081a904560c2c45a422b80a6080c09d41a1850a388c03888ab058e29820c0c5c30302269a0cbc21d10a62252085c21d1162110c35d82ed04a222d40388157013e22ac3728315154e1aa406789c703f60ddc49a819708f5027e17d8aaa80e3087414288951c4624740d08936801f027c459800f00e21cbc01740719166014c4588de9005f121c45a400f813e22cc03888950352227c02988b1005e1c1c45e810b080e22942438d6705b6003a085c8bd013e01c444a81a9113e014c458802f080e229408588bb05a2003e2fa83ad165a1f7410388d310f2003c428411d94960a22085cadf05f2237c13383d8813f01c444a889f00a622c4017809f02161cb445d82d1029a0472085c071005e027c02988b1112a227c08588bb05a20a9c08ec8a504562cb445b81ff02390a9e0a6802e82171b64155409f80a622c444a81a9113e22f404f82d10bea0eb43ee88d310f2101c45280b11919027e08588bd112a06a402988b10e0e359c261809e83b326b44838902821722f402988b1088622540d4889f0d7a0e8408982a705a217d41d687dd10f21bdc25584c3116a143429e847b0a82042c04281d8854f225445e80531176094445a84c3116206a404fc407114a02c404f428b880a2bca128c2b7116100be128807100a622c444f889505160b4418d88b5005e2294596822b090e07fc45b811d116500be18d88b50a4622a418d88b50666333c3ee883b00a622c408984430d760cec45b85f1068622e42d78549060a0a9c01743438d76110c1eb88e4805f333c3f0880b0be21f7c3c287dd0f2a1f6c47a82d10d6a16bc3338a27005d0a9e02988b1199e1f8440585f108861f743ca87db108623d416881a901da03c44a6894f07a622e435a85af0a92256c2c98a2709620a9a19dc0531162089408ecc2f078e0472199c5230b5a333c3f0880b0fbe1e143ee883b0f2a1f6c42188f505a206a402988b108861aec2e188b70be2199c51385bd11721ad42a48333005e0c160518c2308cd00be0d4811f0a5205a4026802f060a1d9a199c6b50b5a03b4078894d12b60f4c2588593022a0a9e1a182a702d10c6e0298deb11610c4610a8254861f16f445c428b80a622c445d80bd0b8a0a2c29142ab9a9237b2145c72d0db21aec38084d511ce327431e8ba50cea145451d425180e2014c44f88a9112a22f414588b7061e0944452820f05561eec45a88f504062132187c5fb0352014c16883ad12a21f742618879116a33d410180ee84a322f414588b7113e17ec038889504a20c2e26186f705f7220c3f2885684a322ec02988b10e0e0e8408988b51ace25bc12888b90c82235c21689ab137a01b45a186e118e909464b787071ace22d445d805311620e840898585085a0adc1ec84fb12da0f74267846115e600ec1288e0e856f1aec28682fb174a2d0a145c071112a22a408b88a505160aae05888e911b61f7c42b428b816223a43dd88f50602014402988b504060d2a08bc053022e22c209dc3a70fb61f7447a887919ea1dfc378407180e2227c15b80531162101c452813b116e0a2c45a8209071e22ac51688db0fbe333c45d86d905550a2e02988b109d61cbc1ca8c428277014c45884eb051622ec09d838f115622d402988b1080e22940d982d109d61d740518dc8856f01c415b830b116d0c363ef8caa8617227c45e814d114a08242fd838f11561b3450f8a2c856f01c444f88bd029a229402988b106160adc34e869f0d8a1b9437186e11156292c23480a319ba240c10a88db12521602185c053116222f40a688a50956137c27484d7116a0fd4185830d117622ac2e08101135a07fc6ca8882856f01c402988b1056e30bc291430d80a622c445e814d114a0c2c45d85c119d60c34291400f90ca003a186c4431b3a15640058cdd07d10c2e2fa82d1199e295c3ee868b0d96234c43c832d016a0c2a15bc89f117a1c1c15b8d670bea0c3c45586cd06190c3e35e88b500a622c42e18ceb03020c4215bc8b5113e22f41c788ab0d9a0adc45d85f5061b1bc444187e511890ade56f85c1039a235c39488f8829b014c0a1c407116101c615b889f115205344528143041e01c445b420f8412360a0a1c8a5061a22d402988b102ae1bac6e388a90db20e843dd88db11ea1f7c66788bb0e5a25540a188ab154622ca038c15700a61bac6e3828b1176083c0388053185e22c2145c6d91719053618688b50366014c45881570dd6371c45486d90e021cb438188bb0bc6333c16887dd0f660a2c4558a9102990c3602981570dd6371c36c8e10861731ac37886f70d1612fc3fc800f865a029c00742cf83c21d2215bc2b70366227c45488bd061622940288301061e0b3c164876506960e9c07887dd11a6) (q (ReplayFast.packedGroup 6 0x1afc45c43ab8b6a22e21d0c5b911710e762c2891284971614125439b8b5622e21ccc5a511710e2e2d188b886fb169c45c43758c8222e21b9c59d11710da62cc88b886bf1614479434f8ab622e21a6c55511710d0e2c283d88677161432843338b6622e218dc6010ce50c4605a8bd8861b16b41da856b0b7a25fa185c7c70f110c1e0f182f5133d0c163668da685ff0b1432840158da6005217dc21513450bbe0f287f885b70ecc177899e85ab10c403485c50cf6330c09e42cd806e10d215bc23d06210abe0ff8ad085571cb44da42a78b7e28120b6c6d30e19032e18a8d4f12e20df40b680cb18a50a5e071833e852b32441d94289847a193c56f428386de249c378427393e62e42081c1030251099e053897684c3010c2de825884a3010c36181050f3d077e63581df02321fe2025c051089211dc5238513009508ae2e18cd28407014418186d30eb107f622580ff08f907ee261818a83cf286c15586db11cd078e1d981d1133d0786369836f142e04d409b826083bb07441d941cd9932222443c8cac802b046c00a8a1706de1c2c2e881e3011e000a0dbc11b002a283455a8a170e1602340f08b3e8243048404a8bd0836306b42e18a49194d06a600788be834b2974477868f118d068e369870a83431b343ac419783fe082444c825c832b16fc52c419397c21bd20c5c5f50ded061e3f58804830b10c433d4181876a28fa0b9c28103f905861b781850e19053e16a82cd036d053625b83a5074e068c61f4141801e224208dc36d055e1c2a08bc6b918f504561f783f30c41042e1f783f30c4903be2bb86a881bb08942e0825c815f061c426409f8c122a5a017c58b0cc1003e007802f013e1cbc45a80af0a46229402988b11bb2229406e838f11561cbc5af88b481bb014c45884430e5e22d437580dd11562d7c05180b11b8e119206ec8a9029e1b6453b8295032902be017809f0e5e014c45886eb001e0e840898c1f115202bc0518d9f19761a9417f86a7126e037423288ab0e5e22d442b87db0fa223d436c80531162239c37d80ef04be0db433f8115069503be38e85e081bb22c444a8dc701de03740c581dd00d20bac14140af801e014c458809f183e22a436c821d005e1cbc45a81b3074e1f6c3ee88f50fa21e5405788ab06121edc4598ce70d76042c08b867f069603b40a0811b162632ec38184ab02d2011415282eb05ba01b428a8abc828322cc35d8160822f1b641b7836d0266097c08b8b130e060a8c255813b808a05a208dc0e3019e24dc00586a91626157c59a41178a261f62085c8b113ae2252057cc1f043a1b640898d9f07360c5407180cf090e002c45982770d760ddc0a8893502c1027e0078285117a027c0a688a5015e22d40d981a0815f22f4007802f013e0534452805311621c1c28f8d67015e067c0d481a5112a0504455811b04a102be45e800f039a027e45e802f00a622c400782850e0e22a408580af0d421b1437288ab02760e9c45287dd043a247443c8117112a22dc3c4809f1acd042e02988b10e0e067c0d481a50366225445a8d6709be080c0a088ab0d9a0c2407788a504a2213405a80a70f92234c3e988791b060dbc1b689ad03c612443a740ef843a0e72057c8a9117a00bc02988b1001e0a141d080af114a04ec65582711a4a09cc45587dd01da03cc1018233112a234c4598747053233746c182ed12d607fc12a800b0ce23542057c8a9117a014c45883a1043a0e9c3ed87dd11ea1f443ca887901de22d43a382ed015e148c35d8443021502be02988b1050a028c55388ab0d9a0c241b7836d011e097c0b9889509862aa405786f7069217340f482ad0005042e10e810b11561b34184836d04be05cc44a84c302d21bdc02285e3053d05ce48e87090535042e10e82851c4605cc099819281df014c45883a70fba21e43ed88f5043a22a4383851f0406359c08588b30d6e03bc0c088b6821722a4089846d0d76110c286847b126a05cc08588aa82e70c5455386a906ee07ec4e3410b869e08cc36683090f120d2c35a8dca805f014c458800f021600bc02988b1001e22f40a688a5032e22ec115819f035206940d881b3112a22d426f8141166222ac45986cd0606094405181e706de04cc0b9805915bd079e12880b506061b3402887d50fa2236c3ed8877145a0e9437882cd13f6311421f81e71001094618186cd120607643dd88db0fa21f7c43e836f074a36c4378422b801e00bc45e81cd829a07344524197917a003c017814d114a065c0d481cd850a068609d8306832f003c017814d114a014c4588285112a0e3c4558197116a06cc09d419789be0bb456f81cd086623e457f87290a1210ac1fa413b86061b341d387db0fba1f44469887906da0dbc4818a2d135a1bc40f185cd011e124405a87a0805f003c01780531162042e36c80719a4e37b2017c8a9001e042c459802f00e2229445e8301117603cc02988b1001e09c40cf81a9034a06cc44a88b50282213c45587c911ea1b343e988790fb636cc378407180a622c445e821d117622a445980f30d6e065c0d483a701de22dc09d83c70b862bda017c8a9021601c401788a48283137c14c8408805f0c0400782ed116600bc0ff8d830f7623d43db402f8b8a0c0407986b700a622c412a8233069a1f2446988e90162225401785c5085a137c14b4071821622cc017800f00a6) (ReplayFast.packedGroup 6 0x15242f686cd061615aa159c2dd196d0a060e98130840700dc6764101863a08f410a8b21056e0acc51d82ed071a04041404035804200d20d6c30311d904ae0ea813081ab0e040e380d507020d541ae88cf114a32a445b81ad0a921e5c45988b1087204ac13481ed0422161c44f88bb1a0e20e41c28379117e080c455438186aa0d7446788a5195222dc0d685490f2e22cc0ff889506f222ac1c088b1087202fc55d87bb040616861c288be87030d541ae88cf114a0c0c65488b7035a114409580a30d7e07b41088587113e23b445d412b870204aa1aec0fd0d010d561aa85a105290d5637c8241047a051c095835511660d74384859886bb22fc37c8233047a0904095814706aa06b41a1870d0b3e165c35f8269117a22ec44a84c9198a22dc0218e2706ba04ba386c6f9047a0904095814706aa22cc384c4830d7d0d5608283548257051c2158a4502551be61d786e58086094a368c59f11751b0624d85168d7f03ec45846b9914a22ac45e8d771059077e0e981c100d9035606a8ae4813721e404d81de8d5f074c21785448d5710bc2a346a5818a27dc1c88393038a2c22350c42d0a8d1a5e18a8a8488ab089c22a46938b2e1922347c59f0c911a2618c8df68d070144552447d8d4e0c6423e467f8b86269a339c5fb0ded19c64a3898d052f233c14b800a856b0ad412546558b3e2eea20bc4170caa3092333c5c5085a0f9a04dca6301350fee11980ed07f5195e28485328a1f070c287854485ab0be416a46518b8a26aa327c06f015110162a084050a89192e500894916a5192657181d70529191e09b813911b9190e1ba849480f30a9414e8079139919060e181d700d918fe283853c8c7710b41f246378866151223dc0ed126611ea31ac59f0a8918c636689088b7317142dc462b8082095a30dc67d0e3a19da30cca3b0cf5182e6c187c111b623ac43e8a5b0ae118262618ad08c070b6c0eb899e8bb710b41d083d707d2176c2a383e515d632c21f4c59f03ae070c1f445cf888a133c464447788860eb41eb84770742173a052c137014a058a1dfc7f110510c6e1df831a8a670ee429945bd875a110c2de43bd877a1fac3fc45ff9af622c22fbc9e10b8617dc34e83c30af517de36e8c9e8bd7000445740e582ae03922f3c42f07bd177621781d70a89176e1eb83dc8ba710b41ee45cf885a141c1eb841d0a760f72251c49b0946118a2e6c23f04b1172e11281008b9308941fe45c787560d3450245bd87ae11da2ddc6bb0a1a2e922dcc42d0cf916de1dd823f06f9100e1f283e308060fd2292c5250b6b137438043e980da0b9c1f4867a8b6707542a340a98d6a02a2141c6cd0505046e369811a82c31b4c0b0411d87de0472138c36104e107ae1b081ea85231ac414845ab86c2279211cc0670471161e2e28586899b074426641a38d62068a0b6c6b102d90b8621282e08b530d8c40d45a78b822c422c5c73b0b15147e28f874089e7147c27944f18a3e13c2277c51f09dd169628f87468a33147c28c45178a3e145a2a2c545116914fe29f88b48a87150c45a45418a8222d229ec53d1169151e2a388b483a7074c45a41d783ae22d20e0c1c11169070e0e188b48a0f141c45a44d389a622d2268c4d1116914e629c88b4899f133c45a45358a6a22d229bc537116910ce21988b4885f10bc45a442d885a22d2298c5311169143e28788b48a23144445a45098a1222d2286c50d116910a621488b489b7136c45a44e389c622d2270c4e11169168e39988b489bf137c45a41c9839222d2272c4e51169167e39f88b489bb137445a459d8e7222d22cdc72f1169166639b88b4839f073c45a45978e7a22d22c8c40f17d5162e3968246882b186420a45258d3e1b6c36e852486fb0eb41eb837c8b130884208458785ee2aca123c247115d161646c88aa8aef00040d4457585de17fa2b9c3c712c915be3388b948ac3088414e455d875a0f5c60e41b786061b3402889ad03b22b4443b88f50fa225040db417d8d9a298414181bd02fa053a2adc03d15bd15562e28acc853f29c414f4553865a0cac05581e48aa30c7c6d143f784f618241514213842608fc1d08910830f0fdc1de818708410e6e313839a84c308fc13044558b8629b20d0c309034110ae0e88ad886b70c3c21541ad861e010c22a40c9878e06b41ad8215044e0d0c00584430192119a19cc5590015036e44e80db06720cfc3538317018e119a2a5c3d703f914ce1ba872a8a570f4c2c6452591ce152a28dc6071a1d078608481e0830306042b5450b804e04c2280c24504c113fe1808ae719f113ee121806c89db009407244d985b6078c0df82de899b0bd456e4151801209dc14c8150898b110c1d686a8823f00b408f44c18b8a10c4637447d98be11f217fc58505fd0b562c282d4808f1614023426184c222e208bc11711710ac615888b8896f274445c44b18b0a36b2254ca4d1171129e3c688b8892b221c45c448d9bce22e2237c9ef1171119640188b888ab1f9c45c444d923e22e221fcd39117110d64ff88b88857336445c4423965e22e220ecc7f117110565b588b888232e6445c4409960622e21ffca3d11710ff652788b887f7286445c43eb929e22e2121c243117108fe11f88b887af0f5c45c43e98c8622e21ecc64911710f3e32388b8877f18ec45c43bb8aba22e2122c24511710ee635c88b8875b))) (q (q (ReplayFast.packedGroup 6 0x2d438588bb0c4e167c2198afc80cb22ac18188bf0d8e01444d688770fa225040b0836d16aa046c38585d11166019454087af1bfe002a053c379014e22dc07e88b311562b8c1c288bf020a22ec2e0810104aa0adc64c81cd1952222444a844710f237d407441018b3e0402082c9d9060904062e084330cf619f42ea82fe81fb2a041bc8ca9115609542e088bb0bea236443b8941016b0e145a988be814f22942288051112215242fd80b506f222ac18186cd01fa20e4420883d0fa21d643e2887d1aaa1bd4053848f0ef236e4131836c81fb229410485490ada16b402b40b5816a224206ec5990b3e22fc63288ba816b11b41a188a50412158c14286eb090e02d445d8c650b4102d62cf85c5085a16e433d83dd0216175429d4087828612e44678a811166006c041c4851121020634988bc80f7006c03d889080ff006c4488c9100f501f600d889119b601ee4578053005622c420388a480af0e0c5718ae1157d00de1a785e0806722dc45288ab0606014445f8653117a00cc51186b90a9a21dc05a80a70fa225043a8811b02c21d5a019c8b70ca622f46bb856d0f8e2362015c00106ce06a200dc0331176048c01580d5115e00cc0c788bb000222fc006846d068600dc02185c500ae090403d83970b8a28ec1f0806d0036264203dc0331176171402b82410056063c006846d068600dc06a88af000222fc1cb813f080e28ec036822308621304668861a80c70d0c01f405781aa22bc00088bf12162b7a01fc5c5024900de01b803f006e09040ef85c1020203544578001117e2b7c01e82f908660d64166861b0112049c3078062806f170408080d5115e000445f86bd0aa232a40058037061500fe2e08101115603544578001117e2b7c01e82f906b2037412e88a503fe049c44a812f025a021405186bf0c3612f42f1860d1a9622f200dc431003500ce06a88af000222fc1c7803f01aa22bc00088bf00662b7c18f8bc5004a0c7406380570d4e041423388b080af2f140128037050100ce015889f01aa22bc01f8001117e003456f8067007a00cc00480fd024e015c45b838d112a00241688001117e06bc1d487dd10f2120c0fd88b10d7e22f422389630db2054c2bc4057801200142b182ec806703544578001117e2b7c01e802b113e22ac01f88cf1952229445b80570016009409880d5115e000445f8adf007a00342368033048a0c3c03e4033838a22541a181ad017e00cc4584057913e32a445b85f101aa22bc4528001117e2b7c01e88ab03fe0b4402b8cc7035a210405187e50879015e06a88af000222fc11e889f195222dc2f888ab114a0c0c56f803d00ce07fc168830f04b601f403d8057117a1b3441682831332028c0af81551129015e0f980d5115e000445f86bd047a00342368adf1952229422686270e3a1c8c1e78729061e01f4040889f116e17c4455830303fe0b4402b8e030a8601fc573833080ff1f0446d880b0fbe199429683a880af37b45778ae4807f00ac02b850101aa22bc0418001117e2b7c006803f001603f4241838c807f00fc45b80d5115e000445f823d0b8601fa01fc00d08da0d0c44f80d5115e063c455808308a2000445f8adf007a158c01f88a503a60a2404383df076a0b7445e86d916ce120c2cd41d38e86002a0c7c0d5115e00040b9c38f117d00fe0d680a3017e00fc44a408381aa22bc00088bf178a2b7c01e8395113e1af4006846d1162063c12c82530aa20e3c5128083001622ac0b98ae50c5e0fe405181ad114905ce1dd846f02e5063e06a88af000222fc56f803d047a002c35f81da80af00dc06a88af000222fc006846d0a020d0c02b8adf03a6142c2f3405b8392225202bc0d5115e000445f8adf001a11b42808343006e117c019c3c9188200ca015c1fd031e016c0058037043e0acc0ef824f01f60f24644802b00ae01b2127c45f0019016e06a88af000222fc35e838f15be063c042800d08da1544122834305d600f41ef83e51c4e0a7c127805a831f07f406a88af000222fc0c780fd14ea2b7a0fec0d5115e000445f855b03f9063e0058037043e0acc64d800d006e063c019845e83fb002411e89f515bd045e1d08116831f0bac02b842f01110496021863a80ff085403f8ade8053130401483e0820b120c00640ef86d61a2c1b8400d91661b0c08289a5001a03bc0fe800a81df22cc361800d020a26940058af907a20d4c6f9812507b6112c534824504a2266c04281c500de028c119818f133a067c1c0835d00021b0c45288b1117e22541c7826b0e3e1ca425e88ab01de22dc1aa85ad0b5e35aa1aac549060601441e98593109621143e2879b102620ec19881ff04120814106813f0ed6197445d400d87a222cc1a98df3024a009c3618105133602141ef83d1133a22cc1a98df3024a009412e85ad01ae0034534824504a21b0c082899b038a01bc0518233031e067c1c0835d07a604fc66b8001116e229445888bf112a22ec2a48051071e12f42c988ab1096211418181ad06a90d4e459810506a631e21e8c8b3020a2bb21c0c8b30d8604141c08bc5071a266c576438d807a074c097438191661b0c082878b17ce074c1a9899a86ab1f143cd881310760cc432e835486bb03544574355840a1daa077c5c304ba03bc1f3430b84a60be456f42ed87b608c214fc005191e0f4202dc3f10816016c14f42dd8b5e) (ReplayFast.packedGroup 6 0xa062fb82808797125c1e5846483630f1c4d781b0892f0eb41e4449597be1d5a247c14705a911be26f889488d30c0c3668240853f0a7c35041cf839e22520c2c5c50309118618b8df08883079405343eb88860faa110cb2704410f2603e854b0015035e06b87a284cb167c13242c5858a077a17fc35704e70c041744269853209a456183c884330864139425b85fe1bfa053ccff1a8a029a07bc0f7069507f60fe825a8053019c09e84c10052334213cc55f04f217821f3c461004e3062178c6db07cd0a16178889e8443088444f42038406227a0d4c285035104561428114827f0a1409f40b5850a02d221fc6a5113d10f6521889e8867190c44f407980f2227a1fbc3f7113d103626c889e88172dcc44f415182a2227a204cb23113d101e2c4889e87f3129c44f422d845a227a065c28501950f9e693889e87c310fc44f43df892a227a16dc2db113d042e142810a87b732ec44f407180e2227a1e8cb13113d027e04f889e879b169c44f40a18142227a0fac28503e90f2632d889e878b2cac44f4217842e227a1ddc3cd113d0a6614c889e8757365c44f439b9b32227a1cbcc15113d0e565f1889e85bf0b7c44f438f969a227a1c6cb1f113d0e16206889e87072b1c44f438194a6227a1b8ca0f113d0dae4df889e86cf25f444f435d850a264202cc059113d09d613a889e84f709ec44f427984f2227a1acc2850c450d56142862486a70a14310405d80ba227a13bc277113d0bf614282fc84ff0a1413f42a38546227a150c2a1113d017e02f889e863f187444f431d8c3e227a14ec29d113d0a96152889e8617181444f43058c2e227a17fc615113d087e10f889e8423084444f42298452227a10ec21d113d0bee327899e85e317dc4bd42ed9a162cca175c443124a37740054003840a0834001429b8536227a16ec3ad0a960f5c187807d1466002a16bc6cf0ff50b56097809502610afe32a889e85771a8c51a857284e709cc44f42b7878a2d9a159c8f512822ad4385823307350abe1848758853f10b41d083e8852b08943c9422f845e0eac53642898e9a063a140cb83113d09f6308889e83c310b40f042218b860884566426b84ca126c2a2424f849e28b40db84af0489099621685b284b31344128c4e107e9093e1808608848b236c43e87bb0fa223d418086c7135a236450684bf14d509062fa8bbc847b111446442198432227a11cc5f51a422a3a118c7bf1459048e21685090cf60fd44ce840f024507f64ea824a83e710b42d1853c83c3077c2a241db8c06227a0e9c4bb0ddd06ee178889e835b1acc07e87da810b0f944c483e3010a142a0d4c2bf04fa0aec1c541a791b621f446c419389f2300a0c7c1a7036a1dba084c6d306de0424323407b842a01ea0bcc6db1a19058619381559a0a22420a9c30304ca1b541b64143802e22a209fc69d069e1bfc6b48620824f090c55941258b2e1492071c3c901c6119a091c5470e3e14fa083c5a30b750406187842281fb210c47a88cb046e35f2074c0431a3503762cb8704816b0d342bf85810666188a053c6c90d961fe2039c66300e61982049c5f70e0100565168015120502062cf85b880e701cc16b407f8b46102203ec30f0b6d01ee2ac867e80ef024c0798440806700cc1b78491092e064a019c7d50fa2200443b848f0de9006e31982651a221e7200bc07d00f600cc12080170036190403b81ff044a22dc04080dd052901de25c801680cb148c448401b802e006c20380579b82224201ac38500f5005e03d8385003601f403f807b0066015c4488017006a170402b88b1078e2b8c020843107cd00d645288bf116208f4120868f00de22f40328035112a02c40d58cad11061e6c4c3804515c60ec42188238806b06ec1c18ae3027e01042188035161608c2037c58b03cd005e00d807d00fe01ec0198233048208f402b806f117a22c444880170d2501be1bc88bb117e229444888ab00de225405880a711061f14481835700ed029e45f88bb010e22dc36388b10de20c142f1889f0442170c61d406f917e22ec04388b700de22c2043ccc118cd01be66e88a50606170c66b83c70016111c083846900da12ac26f8d1f06ae0aba02bc8a51122015c45e806f11760e1445f848900ef19241bc88ab0606041407e889e80df0e1444880650912167a02bc057070a162c032c2d515c5015e48c83851122229445f88bb00de1a4a019c07b00fe006c448808700ca22c402b803280df0d5c6d58b5280af1224349403386f22b8c037838500ae2a7402085ad0b8622ec1298d7703fe00ca032c08700f601fc03e801b1122019445e8ae30d262a7400bc8a506f222ac1c288bf0da62b8c45e88bb06ae02d444788890f8a1f5c41d8017113e0c0c1b7813300ee329444a407789d6072c671401786f222ac1818385117e1b4c571806f08a2341c1b788b70266005c44a8dc7039605dc0bc807705f6337200bc3030162005c0f04065810e229403d807f00fa006c053889f15c60e141bc88ab060603a403281d70d5603f61c288bf0d8e0de445586eb0b3e22ec05a888f11121f5c43c836d0de2097c2f185611aed019644f86eb00ca130c44a8b630396016428f817b019a337468a82110add019644f8a1d00de0192074c379070a227c5718a1d00de12ac03284ab070a22fc363837911562b8c02884db099e0fd44d688771282)) (q (ReplayFast.packedGroup 6 0x6561ee8cb107c900a615b835f0e761b74380849b093a14ac0ca8243005212041ccce05048d00a6014819900d90ade1af873b0dba1bfc295819507420e6433682b686bf1cec1af86db1a910d7e1fa84250c260d7a295c73b03cd1436180833086d7071c1d9435f8742208a0fac02b114907be26582ab126106161c98a3b072201b40b981650862061409e836b0a1a17541ba85e3193a18340f788b703ea18ac1258007106630120fac56303fe0d7c0fa8bb1119d07d62a48041086222a4452820f0f8223ac56741ef83ea09fc0f7862a82ef01640bb443589ee03b421a452981be369228cc117131512c62f686ef0b5e14a433042a390ee25045a7427784ee05440a48376808f011c25882a28337110c1f585bd0aba066c02a85188a2f145c2a640a1828a028201cc03901a204c223cc52b08f1156e020842f00b202222acc87711061f1400a455380be0a922a8c0d3173513c651d8c7282af055c27844f382ae13ca073c15701cd03ae0ab80ea80c3055c030417182e222520bbc177112905d60ba889489cb139444a44e389c62252269c4d3112906e60dc889480b3016444a416f82de225202ec05d11290346068889481bf037c44a41cb839622520e2c1c51129071e0e3889489d713ac44a40c5818a2252066c0cd1129034e069889480bf017c44a44e989d222520a4c149112905160a288948a3f1c1c28f439f8e0e0e7a28cc7070a310cee383833a8a9f1c1c326451d8e0e14722a6c72b117d144628888be8a8f166445f43cf879e22fa1c8c391117d0e4e1c988be87130e2445f4387870e22fa289c513117d145628a88be87b30f6445f437f86fe22fa2a2c719117d14ce32288be8a4f18f445f437586ea22fa292c71d117d143639388be8a171cd445f45098e2e22fa27dc72d117d13b639888be87730ee445f44e78dc622fa26fc6e1117d132e35d88be88f71af445f44178d1a18a21a2c659082d0be61a2847a80530be401440338d9600ca00dc6d5003511f61b085268007082400141f983ee07e223bc3630a9d0f261848348845311dc11440f78d6e03da1d7c69b08f90cce1d78d52806f1b9c01b426f843a09ba0c2c2f9030905461908150845f0d3411740e9844a03a2040c2f701010c6e199831a859f17042e54079933a01e209ec2f902790aee26883c884570c9c2854227844e08aa14ac21b115d09462e182948403094437e41b1857606c20bfc4ab099e18c405f88b0829f0c040158051040223143ed87dd11ea234c04d834b175a23a2048c3010056014436680910fb6053c1d38ba902fe1f543e5834a81231b34180805111ea1f44167834b012227e2248cd8311b621f43dd87d111ea0c0402886cd046227e446c834b092217cc53542cf86922994167414d829a16aa24ac6b309290436265810c89af142445f448d8056224221ec4e7087910fe458843380a62242214c59b117d102e05d80ab11b90fc62a4856d0ae216b41da85d28793165c5f6426b828e03ec392401592821f441818051002907c6131842d03aa09aa04cc1f108a21afc04c411d87e204721b6c043159a0cd657081bf0d290c1604b8a6319c20caa154c3490552063a0a6c8db029900de13d80368567168c45f407f8b9e0f1c2df8a3907ea0474351807e8557143445f414f8d9a1f6c43b83a7074a1bcc46c8daf029d0a7e17b859f0a8d0a6645288a91a0a23a2137cb27053509a610b88a4810b22cc03e83d7075a0c3c5ab804308ca322404283c909f630d210bc217081624da0bdc17b112908a62cf85da83e72ad443789e4834f069c48141c98a0e15120a0ccf31129048e2cf829e813307c466e8099066a13b208bc4d7112900661148b9b0032007c1b38b2714e20a6a083c6990d461b4c159407f89b62942007c6eb0ac60c9c2f588af006a22fc46088bb1aee003c08388ab03d601fa083c30111b205f4293888280ff22bc19388c10bd622fc01a88bb02821bac2b18d77060201fc44186f70956041c44a814d10a2236c2a94107839209a203fc32711820c043e28527065a22540518299039210fc134800b09a6138c02e83f5187a09ec26f406386da0dbc13781390eb500d619388af1182098c2f588bf03e60aac01a81070a1a0fd421485450a7a077c2078645133a19e201ac5eb117e018c01a88a880c70aac03181f300fe0fd421488af0bd622fc1318375060a1eec47a88490466045c34e85330742048c2464305841e0c14219407f8bd622fc1318525174a144451d807f00c60aaa292c5eb055622fc03183b883e717ac45f88af0a12149444880531162133c0f94525885a17ac45f82630a1219440f042ab8bd622fc0a088ae84c7194c2cf85eb1acd091e2ce824709a22fb2059c0b30162228a0c6c263167904860c6812113da043a123c5250556091a2a5c1df0e4914962ce8c9d0a49151e0ea83b28a4b0bdc2dc450b802e3412155c5470a161384155450b8a1614941fa4547993a149628484d103e5142e36c859d1a91140602988ae8137234c04d44f980a21ac445044df8812087c14d40e181c2225226cc4431a5108661e385cf04310ade1ee83e5056e32c203fc42d00fd123e32b88be883b010c2e2841d075a100e1eb804b08050fe60218ab307f2090c247800a850f0a1c27e865e807b00f416a811089832c9c1d944a78956130c4e9846a829b1f7c43e8da90299) (ReplayFast.packedGroup 6 0x694102820d08a208044e988b7115e00342f681a503fe0dcc02182ef09561bdc44187e51b7a0794045800b00ba362a177c9d30425080610088aa852701ac4528293058b0d840a142938bda01ac45288b1184221fc4058a2711061f143f281a5051f298c0f2c1e5092903de24580f708e228ac20f852e822b35a437f81150e01097627d88ba806f0f3c01b421383de084a12cc20d040a080618186cd11b221dc44187c5065a030c0478bb683df07141f441df9c2e22ca0e0c6ff1ad217541a9400d801a11ec2a3821a82fb1b2c36483bc82cf151c0ea817c824310bc2d9411186fe31f43db401d8222136c26783f509be0f3c00e4111855607bc090854081fb0aac2a385dd08f501ae10b8890805f00bc452400f86ca15da006c00f07460032007c143001e22bc1a08891052a15da017c0e107b5003e45b8017001d0036017800d115e22c40298891048e22ec2148a7f116e005c454806b003a0b1412c83cf1b0a131a035c00d115e22c40298017115200bc12388bb1166131c35b82d1116e17c41048361041e0c043dd87c111ea1ed407b828f05260c4c026804906920d2c15681e901ea23c2017c00d115e22c445b80531122091c45d842914fe085c00b88a500a20c4c05f88a9118216ac3dd8843005e0aac00e82c50c4e096443883cf01da15242d78478805f014c44880170626085c45288a90b561eec47a88c1048e22ec459806b0b561eec0288301087215243ac85af01fa23d407b88db0fbe11cc017877709261412017c5ab0f76014418084390a921d642d780fd11ea03dc05f88db0fbe1f0440588eb0f8624143cc881d08e61ddc3b68757100e1da401785e50bde256425a849902ce207c22e402f8b5e152421c80510ada15ac0f283b701ea108423a802f0d0501ae2148a7f07720c3c035854d03be0f3c0e082590a8101ae1dc8217114a22a41808051085229fc28884d703be0f441a4823307160d3c100400d915e22c421988b105de01ac236800d116e003e007840080d7005c45e806b1176359c21681e1007e13c41a1837480d722bc45b82d1001e22941ec84c90ce621dc441887d10861f9441e83a9008622cc45486b70ca617ec57282d507ce2d5c08888cf00d60bf4129825d046608fc2d68a250a92163c1a2883e8753067c1d443e78086304c57642ef916e0bbc4574355885a0d542dc42ef87ce10fa08ccd8314c6325c08c82ee87cf005c1f343e987260e4403643e7842e2294007c8bd001e22a21efc9d315c90f761ba83de87b3016c069c0d315c9077e1ec83cf03be01b412c86aa83c301ac0f042c5885229fc155801d058a15021d1ca7f085216d21ccc3cf0bc10e1e272870086e70594172421387260e44109817a86d30f9c1324355801214f2190c3d903bd078628881e082fb0ecc1c482de812300ac366830306c212440be80910be603044818d2f03b21eec25987d114d50c4e27284291ab90bd62eb85d508450b961908276859b0c742a942bf829205dc4cf42b789ca1c12065c6df180a032c58c41dd85ce077215ac2f7090109a6274805f02f5095620980608437075c5f9415785ea11ea08ac11502ad027604e817084270164036402185420a74010806083eb075431a419583ea0c4c10d857682ff001c61b82b5059905ce22584550015049e093814680ef03b41f5403585ba066a019caeb0329007615584cb0a990026131840f003a0fd42ea8035001210b41c984f0801322ac21685e30956091c45e801d068e22dc0e488af0d9a1bd444187e510ee23d401a840f07ea17542ec82630012005c2e2839909e222a433d854900d6144435a830907920b1c0d081e100660d2c11b83a3112202d403b8b92803b007401ac1c90bd50076269849f0936091c45e80090bc600d445482b7003a22940b9817f115500d626788b10936084c13e88b7070e00d413480b48427133c45884d30936098c12388bd0012178c10981c9114a02d40bf88ab07220782109c26307e6091c20783550392133c45880b50936007421681e10b7e20620f8c8e90285072612388bd0b3e00242f184ab01ce22940e4834700fe126c0f885ff0c6222ac2ee899e8393091c45e80e7114a167c00485e309560724267810b03e217fc31881db1155072620783f50baa1092073c425003b175420783f5099e22c400e80b50cde175412380e6803b103c2ea83f5099e22c424f82470cde007444880e78a62155200ec5d507ea19b43358485116600742998641039102d6280889080130b94334866f048e103c2ea83dd0a620954161801707ea127c26784d3003a0dd41258009000e0c5c05a835511f603a407340b5842e0a5432082be803b17541fa86690cde091c298825505860974336833b0bd60fa4109837306d20afc1aa80b51762007400543dd802e055414f83dc85cb005c172842507bb22a446088ae85cb098c123840f07ba14c42478555081e0f7424782e507ea126c0f04531844a0d5410e448f802e109414a43878b3e0e1c23d86410c6d12060e783b287bb180400b83dc88f70e241c3806c87bb1714212829507ba0f9a212c5c5085a167c4ae43e780862b941f38666852b0a5444843dd838214e429b861887330e841dc854d0a62067430c435f8566090c24783f4856f0acc23d854c8107020c459424389ce137c1fa402980520f5c121402980520eb4121c52b0731)))) (q (q (q (ReplayFast.packedGroup 6 0xbe025802f001a023e448806f8ce23702027c3b3039611ea025c8b7005e0014025806e809b22941048549117a224404585fb098606ac05887c30f82236c3cc88eb10fa05a46e085710dea0134027845102f9022e4528143002e0554547406f914a08240a188bd002e05542fd8a8f00db236c43e837f0b09012e017800d116e229402588bb02860c0400b815514210156452814302aa17fc545404b80de015a024c38903ba11ea01ec0d503a200f2017c8b7005e22ec0028113098e035445482091a0e0c0442087c50662028c215847a805f001402180d505ee004e2e28006800b22bc002800f801e2242002cdfb0009001e50381fc800b229401588910026001400688b7005e22f40038142805f229410481af02860d846c188db0fbe29ec01788b100de22ea017c8a5005e050c1b08301090622cc20e88bb05a22ffa017c143114a02fc25e820900a206bc1b08d851b0622ec12e87bb0f86236c47a87990fbe0a340b4804d009200bc4558ac1079204d409b82c9145100be2e281848027004445788a50056224445b8005114a004c53f800d005e13ec02584eb13a61bf44c58c9c809722bc0a18361041e1eec47a884d01da13ec53f85c508be22cc265804b0a66149c4958055155e2d0202ac4fb0a26145464e813d00d9012e27d8a7f0a9a067451d8675193a144c702404792563012017c143115e001445d88b703d62292009c005001a22dc45788bd0286005c2fd8007002602d44488295116206540d980e1005e22ac19e8d470446233c6d281450296008c2658393021d00be36681bc804705940a286a906ee0e442ef827e802722dc0068005115e22f40a18dfb000f2294460820f0602236c48a87df10fa12fc2578c9713b900160098005117613ec53f825b117500160a188af000a1234452821d00d6065419b4005915e003400281af002629fc45b8113042e22941b08301000e008c458807108fa20d4420802f0e0612ac42b87db0fba09c469288f511a608d46c1832d041a02ac46a882101ed00be45b85af0a92178c1e886fb0301008e0d78b64800f085c4528301115e0d840068005035e004c53f83b9000e22c4011870311ce0d3c1e78d2504660b742264023801a085c452830106c20f4442b87dd11a605741964007842e22942418bff11660b1c24b83d708ca087c011804b07a20a92002c8af000a00ac0298195005e22c2002c08b1122004c53f800509d61c0c4e9805507a100162a888b7002622bc0068a7f11622294002892b0e0624ac1b085af035a0c741fa80071156029c11a845f11661124289804709962b4a023cd2f04e203040568288800f0dcc0468212800b29fc70487031c120034047845f1166132c53f86ff008e023402183f306820014003800a808f382453f852504f1001e24188b301fe2be40948191038a05bc204806d04ea0a82002c0430aa2001400380d100ba087c1928047054a1aa4204844f0372040a047c373011e002c061c3230141023e02e821f0701022e009808b14fe13ac38183d111221114252408b915e01ac452843f11620ee4006808b001a0d3c1e7808e814f0d840288d25079206d43e488f511a61f6c1478d82811f120c08088b2811b0344062800a8117120c4598043061e100a009c8af0026003e0078142802722f4457800d116e022c0358143114a23041808051023222c4009808d0bd217e42b3832b0f76236c47a87df10fa315440680a6811b01ac45281431122023406184a7076a182a046c06b114a050c460808d0ded004e08c88b100d6229402881430602230444881a50bd217e400984ab098612bc37682ef101a22ac04787dd0f92029e1d282a9074d023e46987d31b0623a44fc808f0ae9004e08c88b1034a01ac452814311822244009808d90ee220c47a87e50f8a360c474820d040a0232009c8bb0b8a010c2fc85e90bc622c40a1830119d226b462a86f3014e22ac1f686870fde21640f281af002607fc102857504ae102c1198d650fba1f2442283a50d0603d412c40138656284c3e183bd0f3202ec009898683cb0bbc274811707ea149c33b843107d1069603588a5028623040d2820d040a030c37b8877110623d43f287c511d2023642b808c818701ac4528205041a050c46088910986030c43b888311ea1f1404688e88187130c4e984ab11b2084c455408d80d622940a188c101860234426411980d6229402881430602230444888bb19d204640f285e90bf215942b3832b0d221eec46d80c1015a23d443e8c55014e23744078349046a16c20f2c5ad097601440a183010dee21dc44188f50f8a360c0ff83490466010c12b411980d6229402881430602230444888bb19d2010c2e282010bd217e408c8877110623d43e28d8303fe079412b41198976050c08c8c550de6029c3dd88db07da1a1c3f788430fbe21641d2848304b3014445d88b307aa10742c68c850c71080625d80510602069437b81ff10ee095c47a81e584660d22045c891116e022c2d788af00d6229400682c500d622942f6820100d622942f6865303ca22c40a185a505ba0a4c455825909210a4e1dc816505de13a408b83f5079e0e4c28b41e5828617b461088830f8a298c3f28dbd03ca360a045c8af00d6229416288b7001a22bc03588a5011617b4100c4c30dee220c23e81428117224445788b7001a0a4c03588a50bda) (ReplayFast.packedGroup 6 0x1400088af005e22dc4528209060202fc19887bb0f8223d44758d07061e020c2cb810d02aa0754021830715ca2bb416a88ab01d603b43428c36821b001400088af0b2e0c3c02a8143022a224424288b3021a22ac10d899e822b0004457859703aa0c1c5768b45115504360f983fb1419041e00288b7114a0554139405580220152045c30f07ae15741be833f049a2ce202ac005000222bc08381cf005e015436388b70f12220c3e288a50412050c27f808a820f041c02a8005000222bc0a180890ce200bc00288b705fe2292085c0050d6221fc405887d107a21dc4a08843005e1b1c45b85f10c5a15242d78cc916da232c331866103260a1a026c3d7116e2294104808b061e013202ac005000222bc0858055024a22f202ac005000222bc45e810b0b2e0adc27288b1039e00bc32988b70022005c4528209021a224402a87c111d6341c187813f0e2a043e21182f506fa0b0c2a7410d915e04844c98aec8217004408384511b8e22942288005000222bc01788b70286005c180808902260d5c5088487001b22cc00689ec8113022444841078022020e6e08107061e020a083c8b7114a0824002802f0be2217c6638b5901cf107c20c88390596250460640bd8fda1fcc40687770d9e13f45b640839c0a01b61eb8891009b001400088af06da010c59c402f9176039c026802f1161013e2cf81cf00d90136026842d01ce167c0838113000a02f436388b70bf6013c26480830dea08a428788770d5a0b9c4a0835515d21092027c04d009e039a083c0e71122013414f40e78bd60012017c04d0b3e091c0178005085a109404080e702161754350853d0a76070c607851c817b013405e88bc82031b4c15740e187ae250447a816d141a041c21a408f9162121c179404d805e013404740b5876601c60e5899e809b22ec0028001115e00bc17b804d0ce222c2026c48311661714021855513aa233c5ab8854805f001403888b7114a050c00b8301005e0554174402f809a22940178071000a050c1808001115e22ec14f8005000222bc45b8cad11061f14055c0e119f1013645b88a5005e01c400286c702860c0405288b1002e22ec2fd86eb0412014400088af0a9202ac0268891011605542cf80b10f761f0c3e084250102210c4a087590f0e23ac31385d50012042c21b83f10a761a8455083d30686199c0cf859505f2047a055c29f116e2294002830100a232b443b888311ea1f14021858719f208cc051812d01da0d42052c5fb017e26044838cf880e322f40028001115e01bc45e88b71176091c452802f000a000445780bf0412050c28684830f7622cc47a80770b8a0bdc39d8005060e010c2c3836d11560d74119802508b501be45d852b116101b623786a0805f001400088af005e22ec027c263056900be452802f117a00140a18301000222bc00b88b70412014417489b302aa220c0e387c519f202d405180050d8e22dc2fd84bb08ae1524068402f800a000445788bb05ee091c39d836b03ce015a006c8b319ce1572002c02f000a01bc006402f800a00bc0354005914a01b4038802f000a003445b804f098602942f686f711061f1423b8142814b005c11580b1117622a414c850b0f761f0c46d879910fa121c05580b10356130c0b180510d9a02943188139021a178c2f483dd0eaa15240d084890ee9037e06f800a809f00bc002806d00e222dc055804f117617b418188d911061f142d0847b050601640e5813302e2028c14c404f8a1606ec027406d80da22944488101000a012400280ab000a00bc0068071116e22c40a18303164e130c2f686f710fa20f4441879b10ee23d40288043022a067c08780d5164e33240ff825304660e74424829b065204ea08ac0430286130c2f686f710ee23d4572812f01f603b41b8823306a1043e18781268207084407d4049809222ea080c891000a02ac038800d116e00bc0028049117617b4610887d107a1d8443b8843017e20b4102820d03fe0c0c36684c3164e2b342d6865d01ea152420b88108093142c024406d800a01b444880f7916202260e383de80db1144017800500e21bac00688a500da142c4488d77164e071c1bf847b0a8a142402188ab00b2022421380f7002e0924099828281ef01640e3817702e213bc046849d162e0dc200cc2f1043a0e5c4b88019126d03d61878acc818b0ee41a783cf071501c606288bd005e00142768a7f00e1031645e80c500ae0032062c02f000a13b426081d108f5029e593836a80ef1224448406d964e013a025c4ed117900be03b806d005e003402580a7002e224424488b11122121c4598ce70b7a01f4289855d08ce08ec1e084f2809701b4006804b011d01de036802f0772001400684ed14fe1c04014813f038215341c486c10d12004408a84c5062e0a5a036c8a500ee01b407a88b7001a22f400b814302aa031207ac8b7005e001400688bd0156130c2fd82091a96038605180d180860c3c5728c8915c2049a062c4c306022452036c077116e22941048005117a17ec025806d0115012e00281c7009602d61ef88b081570dfc4554077914a050c18080ab116e0824053889101620cc43dd88f5001a005c0aa84891162121c459830100a200bc03b834a815700142768157009d029e002802f009622c416e803d08f5012e017830f008600140068451090622cc1eb8b3906d9)) (q (ReplayFast.packedGroup 6 0x1840348067073d01160198027002e00440aa4033800a0004457801b03aa021c00d8217114a001400088af028600cc05f80451156013414f88ba809b00141808051116e17b4633828310ee220c3e889410f8a02dc08d82d70005011600d8217114a00cc05f8005000222bc593814306021b1c0ea88b705b61b443c48877110625043e28b4f066207fc07a4033803600143758001115e029c14f86d11aee00cc45588d910ee25045a9804300a900ce0ea8b27002e013c1bd899f011a152c02c809d1629009e00d8027042e22940028001115e00cc1bc88a90602075416d8b27010a22f44cf86c708fe016402784cd011a14d402f40339156006c0138217114a001400088af03aa021445e829f1aee0292013c14300fa1bac0168005000222bc02280ab0172167c6bb86d10d620d0444886c7009a077c377887712820a8c00d8005005a00044578b27009e073c18783d7004e017c29a8032809b006c0228005000222bc05c8b27009e02ac05088a5060201f4375859f1aee1b44358834111221b1c0e788b70956017c242845908a622cc02688391b6e006c002830f0aba1a8c225810f0736002a026c005116e25043ac8549004f0f5c1d68c1d0d46112c0268027001502860e783151896017c27184d307ea028455840b980fa1bac0028001115e02ac2cf8d77112222ac05e88a50172069a05ec0450021017e0bd817500be01740a2814907ea00bc00540ab800a00044578045039e006c260407d8036001400088af008a22f42cb84e5071901160a1807d008a022e00d808b1c0e2292045c891000a1b1c00088af011611dc45d88db10fa26042f1808080fb011400d8005000222bc45e859703b5011645588b700fa132405588a5017e240c31887bb0bd217e43e88045028502ae26480050da60004457801b043a050c59380790dea21dc47a87d1156a02dc119825f06ce09bc14e803b0082095203cc005000222bc00d88b70bc617b4368807880fb001400088af003601f4043c0851179011618180050da6006c0f980b7055a011203ec01b000a000445781c30c82075c16f88bd00fa134427082bd07a2008203ec005000222bc00d88bd01ba382418e859713bd006645288bd0b2e006203cc21d164e01e41d94073964e03d2031c01b000a22dc2a4862d119601ca022c1e900c500be373815080072aec09b8002805b00b4002802f0bd6010c00d8005116e0754572807d01f601141b88233010d00be00285eb005a006c00288b71122050c00b8671114a341403e85ed011611bc0e7802f115602962ac88d8805f2c9c017408b916e00141608476810b165c260407d917a165c26e838c805f013c017806d819a037a027c2e507061ba4373805f07e900be0bd817500ba0514005402d800a17ac45d802d03aa0da2016c8bb0b3e006c6748143002e224433888a51a0a0c04216804f0b8a02041aa80b1001215a409186a10a0e067c459834301e60f9401687828053015c0028029000222c403688af00362c9c3758005005e0c3c32982030a3e125c05381cd116501b601788b7000a1b1c2f682a303a500be021801b042e22940a18301097622bc5938005116e22ec2c385c50aaa07b45878203032e002c44182d50f8a00bc0e34055838e04c40468045847e0dc2014c8b10226120c014830f00da22ca014c483000a000400d8217114a01f405f84bd000a0004457807d00aa006c014808501aa006c5938005116e07fc3728233073a2ccc14e829b1096210c2f180450f362174500852d02d102160218005000222bc03e801b005218b402a8217114a014404185e302860214455808b0856267a045c40d164e0e6c07583b105a9021655d88850345020e45b8549000a18b46638d61107220f4421894110c22a24642819314020f5420c841f017901f645780d500362c9c00281c7014e010c098812f033222f4046821106e20b3419981f713c209dc1cf4055803600a445b85ad0b5e2c9c10183f8805322ec45e8017037617140148043000d013618783d700fa0d6c1f1844b0076002a017c0bf0661006e02684510036020c02a80050d8e00bc45b878910fa20f42f8862d0a9216bc5e0894b177e15ac10582d3030d020e0a1804d00360014363802f116e1e2408580558ce2006c0a18017000a1b1c01788b70f12220c3e28001115e229408383010155013602a801b11620014363802f116e1e2443b8941000222bc0a186b1009a020c4528085061e022c448848511661b1c55c870b09ee189c25b408b861e075402180d705aa002c46785cc810b0014363802f116e0a8c3c4408386020292026c1431162006c00286c7005e22dc3c488830f8a120c08588b30912013404288908037006c338801b117a001400088af024a229400b80050106022c08980cb890e066c459408b914a020c1878005000222bc448804301a203641ae8ae1037e06640974083800a00bc45b885f16b2039c683401b800a005c45e8001115e00bc32988b101060c9c6fd84c70912165c06588ab003604fc38a830f0b2e0014087808b0d3e1bfa00dc055028637ec00b8715000a22dc2a48309005e17c400d85af08da03b441c8cc70ad607fc10583b7066e04241d787d507a6211c54440ed916e1524002862d06121b4c35887d110862504080836f15121c4c21d813507aa0efc28140839162005c0a188bd00aa) (ReplayFast.packedGroup 6 0x2c9c2ad847a8073073c02182d50072002c01e8260808f0374023404b80be012c250817100b20fa2025c0a909dd011600688b1090612244598091112100be02a8b9b131a0c64030800a8057006401740258bea308200ec071057d00360028017003a003445e80450056012c0128bf900c5009606c830f013e040c1dc80a501422c640d48024808b003445e801d0772229406c80a5061e013400d809d0112011429d844517620462012c0d9014a34cc1cc83f480470c8c011401d825e007409780cb1121007606f80d7014e01141fa400d8dd6023c012800d025e07fc0b088a90056224454785470f76007447a811111650096454800d004a00ae448802b115d0096006830102c204bc1dc80a5011e07fc05580a3004a026419788db10fa045401e806d1b4a07ec18786a91176047412140ab83fe22440b083b9014a045454788db10fa04c424381fb116622ec1d0811d06ea142c05582430a261532098c11503fe0c040b083b9014a039c2238519015622ec234824111561b1468e40ab814a0424055412f800a22f40068161011e07fc4548a8f11b621f469d80de82330464005400182fe0002094c3390001049e0b9800081230f2c00040038006024208ec11d000101fe03f800082471a5c000411f89b2000208dc219000104662308000822b382c000410f847a0002086c51b0001042e110800082130d1c0004107872a0002081c28500010406203800081f70eec00040f584a20002079c26d000103c6140800081db34a400040e9845e0002049c0930001039e654800080f701ec00040e181d2000206fc5c7000103760bc800081b317dc00040d78b9e0002068c67f0001033618d800081930b3c00040bd80061d2205dc8c9000102e61fb8000816f115400040b581920002058ca39000102ae15380008153164400040a7882a0002052c34d000102861ff8000813f0ac4000409d88220002047c3fd0001022e6e48000811312a40004087844e0002042c2e10001020e04f800080fb0f3400040798572000203ac961000101ce617800080df36440004069946e0002031cc9f00010186681800080ab2a14000404d94920002022c607000100f610a8000806b0c7c00040338af60002018c57d000100be2c180008053155c000402784fa0002010c5c10001007e30680008037089400040198786000200ac3c70001004e2e18000801b22942e48000800b06c400040038ac6000600b8019005222a40008891000a17ac00a801b0006009c037862d0ce222945938301116e152427c800d0086004c45586d303460bb4447888904661f5c41d87fd0dca0dc405b843703fe03ec12f8cc708560e142f18020802700142f58671002a13e4009803d133d004e00d80050bd61b7c21e8307004e01bc593800d08da004c41c801f11ce135437d827b005e0084034826a803f110c00d80050bd6010c59388b705d605ac23189d50bc60c32009c8b70b5e001431680190bd6006c593884312822a24599819307aa08cc3f786e516de07fc0414001802a00142f58003004e01bc316867109f201344598013000222aa009c00d114a02c400281a3110a0a62000c8a506c6006400681ab116e006c00285eb004e01bc2d7862d164e000423680130f761f04421894110162a240c983d50fde2dbc03184fd01e20a440c440138886003445280b106c622dc00d80050bd6009c03785af060215241888a8b03fe0f14473816b08c6178c1da856b1a7e0bea001c671114a003445e88b70032001465688830f8a11dc448887712821f444408301098613e436380150a92219c00080270036004c455811b016e2d540d18b4f06de27a431981370ee21dd400187670f722dec3aa80bb02b2057c01882d9083601d2009c043000a17ac00d8b270032078c009851e802b22a400a8891000a17ac00d80d1020601ca00ac0190a4619c445280190226001400a819b11790056002800d003232b443b888312821f1423b8891002a22ac5aa82dd1165005600285eb003608b407d80d0801b00142f58017115200cc00a801f00360154022803500c2178c00280190ce20d5c452800d000a0c0c00c88b716a6192c447841f0f8a1f3c18880a8801b006c00a801f00aa00140198045003219c41ab8bb309d6044c013800c80cf03844594035800a00643388357116e16bc4548bb3006a22ca030c019002a00cc00d801f09d6009c38189e1164e0b34108806d011d015627588ab17ee05ac1e883b1057d011600c801b005222ec275838e802b005c45e88a90032001445b801b0066007c33888a506c6011403088bb002a06ec027806d00e206ec02a830b04f60a8402c899e80c3001431688b70bda006436382a30dde12c442e89410a422db2022c0330036007c33888a506c6006400288b7008a22ec03080159156093c0db84af048a00541338877088101861f0822d00da01c402ac05f04d2045c1fa4045808a007a026c4870031011645b85ed0066006c33888a506c600640028045115606dc46c84af10ee091400a404580362c9c00c8653000a147c05a403380320224014402d85ca023402f402788a2007e0148019805a22c40138005000222bc00d8033003e006445e869302c1007e0198027000a0004457801b0d8e050c00b8b2702aa01e41d5821d008a022c26488ab0dea21dc3e880b704be09bc14e8413003e))) (q (q (ReplayFast.packedGroup 6 0x359447487dd11b600dc43e83b518aa1bcc37b807d0d9217f44ee4023917600ac0118039006628ec0738042800f00b400340118022012a02bc1ef000d00960468006802b009400a40038006005202ac05b000d014e0a68014809f0c1400a404d81360052024cbff0029011604b801480871554003404194c6005201fcb65002900f66fd8006807712b400a40399912001a01bc75f0029003611b800c806b08d4006403381fe001a018c483002900be25d80148057010c0034029815a0052013c0c10029008e0968006801f003c07c402180ba02e41fa401d899600a40098069006200f406381270045006e289844910d9002600382b303c2006c51d80090b71006e003800d056610b401f853d05560d0a00ac8b10023003405a8006801f044c003c00f0003000445740058bd600060088dfb002203540068011000e075400a800500020162003c01101aa006c702800d0022010c009846d006a051c17180068037003405a8011800a00440384015824a0012008c057000a019408688e700e5001645e800d000a004400a81d50056036c00e816706fe009c45883430992006c45d85f5115622cc36684390dea21f43b08ae515ea008200ec0150056036c10b802f003900ae00a802b001a02d400a402b81aa003400281d5002200060098000804f00142a381d500220aac2a08405012213d2010c01315250076006800511761b4400d8027068500060218ae50002017a00dc00500220994216802115d607d424d84f4802b005445888910e2a006c00280fc8037006c00e802b005f00340918105115500ae10e84b9002600ba00ec01b000a007445d4027804210b428782e70cfa072431f8108803b0034064806f084a0b0c19d401b802a001400d80391121006e00a80110036224405980268037005400884c911610056338800d00360d0c00a8075008211ea00ac00d00360d0c00886c7002a12ac37988830f8a01ec03a803b1b4a03b4051801c802b02ec04586a3088e005200dc0050886047c07e801b00e612ac08f80a3004f2c3c44187c5003b224400b8298802b02dc0724005802a0074459800508bd007645e8015003a004400a80051162229405f801302160db40a181ff06020cc446d887d195a07ec024401d80860cd4070401580ca22f402b801d0029006e071801a803b110c071811f0037033c094801b01a1005600b8057023e028c039801502aa00442618013004e007403088bb0996039404a8931094613cc01580a9031622940ff8b1a803b047c05181550022007445240278026047c051807302aa004417b88a5003a132c28580270a260e2460d8930804f0a2c279401d995a220c3e281f08023007400881cf002e00d4576846d03320f9a008c011003a22f44488027114a050c01988bb0bea00dc45885a911b621f4511803981fa077a01bc46f011601ec0364033839e01fc131842d0102072408485430a0e077a013c8a5112200dc2ff800d004e22ec0e78143002e01341b180330c5a22ac59481a2806f0054237811b08d614a42314027804e020200ec01d01ee071c24180358086004c45982d501ce0db200ec077003900ce5938115009e0dec0068013049618ac4cf401d803a22c2015c115002600d4015401d8ce2005c45e8155003a004c00a88a5006600dc05888ba806f01ec0a1806d0066022c01484ab01a207fc11c403380f601b40a0808a803b004c08a80fb01060fd408b810e801b005c006401981b21bfc0428092801b003402288b1003201c445780531122011400c801d085203640448066803300cc45e8045003a015400c88af001a22c401b88bb115200e405280f48067007401983f5079e090c022805511760064457800d1162014c45488bd006e00e444883b9014a0c3c0748423018a07e444e800a806f00344588019115e014c448804500b6034c022800d1162006445780531122016c01988bd003a015445d88a9114a230400188ab02ca00dc1fa84e300d600b201bc01d003222bc45e88a9008a015445d800d1162229400188ab118200cc01b806b82b6081c0a74037803a03cc01b4039914a23040a64033803a139c00688b1003222bc02988bd008a015445d83b9115202941878039114a23040a6803280730fcc1f7806b17620d6403c4033808a00344588019115e014c448801d09ae016c269853f085e22f402a88bb1152229400183e91155006601c8045010e007400680a5061e024404784f50032103c01940918a8e135c357847a8073011401c8086811f00740228547024211ea043c01d008a03f400681df1121007602285eb003a01c62cb80d90576019e03186fe803b0074187802e803b007445e808f0d8e17ac45e804500ce0754038803880cf22a4452800d1162224403385f50de2241c2d4406781e6040200ec8bd1152229418086c70d6217ac00688b1008a021c085889102aa11fc269801d11562e0424280670f75021e1f983ef011e194c452800d116222f42f588a9008a17d41ac8a23010e220c3e285a91122075401c804300be04aa00ec8a9114a0c0400688b10216055423f801c811f17ac45d82f7008a1b4400688b1085a16e414f80090212224431f8714811310a41dc80d909a2135c2a083210a990216268806280e3003405280b700862b9402fc2d501d501662cb80d9070d01561ba82b3085a0214066835e809b) (ReplayFast.packedGroup 3 0x2e00280d90e06018c0a4801a8013000400188a5115200240d7803e80130454078892b0026020a003c0050006097406c88bb003e1bfa001c0011152230445288bd0022002402980031156001c02687dd1189001e002816500aa0dcc00384d309c60fd406181070042002a004c011000a002445d40119152008c00088bd002a229446080530021005600088a50602230402680150fba220c6de8bdf0d661f1402787568023001400988bd022a009c4558373004a015c0084027800200bc46088a5135a07641188877004e23d44248029006a02f2011c8bd117622a401580a3004600b601888b28057000401788c1114a)) (q (ReplayFast.packedGroup 2 0x42148018800300b40008007114a22a418088c100120b44024800308da0034455800b008d00360008007114a22a418088c10012014446287db0fba1f8c47a87d111a620c41e4834b0082011401a800d11aa1d340a9877d031e00ec00780af030614bc1b780ef08321b5c0c6400b800a002c49586fb0039) (ReplayFast.packedGroup 0 0xf400b80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487118 : (runProg 6 (evenMask 217) (s2487118,get4 s2487118 0) p2487118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h94 h95 h100 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2487118 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,Z869,Z1931,Z2780⟩,⟨⟨(R u71 Z367 71),Z3878,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1073 u69 69),Z2222,(R u57 Z2920 57)⟩,⟨Z525,(R u57 Z1239 57),Z2401,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u7 Z714 7),(R u95 Z1584 95),(R Z2592 u122 122),Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z903 84),(R (R Z2033 u36 36) u39 39),Z2802⟩,⟨⟨Z436,Z4017,Z436,Z436⟩,(R Z1126 u94 94),(R u101 Z2311 101),(R u121 Z2941 121)⟩,⟨Z573,(R u121 Z1279 121),(R u44 Z2436 44),Z3251⟩,⟨Z759,Z1606,Z2641,Z3488⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3783,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u84 Z948 84),(R Z2086 u33 33),Z2837⟩,⟨Z460,(R u95 (R u71 Z1172 71) 95),Z2344,(R u121 Z3040 121)⟩,⟨Z628,Z1341,(R Z2484 u108 108),(R Z3311 u124 124)⟩,⟨Z791,(R u100 Z1749 100),(R u84 Z2686 84),Z3568⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3828,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1025,Z2161,(R Z2880 u64 64)⟩,⟨Z485,Z1212,Z2369,(R u121 Z3142 121)⟩,⟨(R Z673 u30 30),Z1395,(R Z2537 u97 97),Z3337⟩,⟨(R u1 Z814 1),(R u100 Z1867 100),Z2748,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3699,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,(R u101 Z1936 101),Z2786⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,Z1080,(R u44 Z2236 44),(R u57 Z2924 57)⟩,⟨Z535,(R u57 Z1248 57),Z2411,(R Z3232 u64 64)⟩,⟨(R Z728 u31 31),(R u95 Z1589 95),Z2607,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,Z2051,Z2807⟩,⟨⟨Z444,(R (R Z4047 u60 60) u124 124),Z444,Z444⟩,(R u7 Z1135 7),Z2325,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z594 u108 108),Z1302,(R u44 Z2446 44),(R u95 Z3257 95)⟩,⟨Z770,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2645,Z3503⟩⟩,⟨⟨⟨Z261,Z3789,Z261,Z261⟩,Z961,(R u121 Z2102 121),Z2850⟩,⟨Z470,Z1184,Z2348,(R u57 Z3110 57)⟩,⟨Z635,(R Z1363 u31 31),(R u57 Z2490 57),Z3317⟩,⟨Z797,(R u100 Z1753 100),(R u37 Z2703 37),Z3574⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1038,(R Z2168 u122 122),Z2886⟩,⟨Z490,(R u84 Z1219 84),Z2373,(R u121 Z3150 121)⟩,⟨(R Z678 u30 30),Z1447,Z2560,Z3372⟩,⟨(R u1 Z823 1),(R u37 Z1876 37),Z2758,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z891 84),(R u101 Z1940 101),Z2792⟩,⟨⟨(R u1 Z398 1),(R (R Z3957 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1100 u30 30),(R u37 Z2285 37),(R u57 Z2928 57)⟩,⟨(R Z545 u67 67),(R u57 Z1254 57),Z2418,(R (R Z3236 u31 31) u64 64)⟩,⟨(R u71 Z740 71),(R u95 Z1594 95),Z2617,Z3449⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3762,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,Z915,(R u100 Z2056 100),Z2815⟩,⟨⟨Z452,(R (R Z4137 u60 60) u124 124),Z452,Z452⟩,(R u7 Z1148 7),Z2333,(R u57 Z3012 57)⟩,⟨(R (R Z598 u92 92) u108 108),(R (R Z1313 u30 30) u58 58),Z2463,Z3294⟩,⟨Z775,(R u95 Z1642 95),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3525⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3809,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1008 84),Z2117,(R Z2858 u103 103)⟩,⟨Z477,Z1197,Z2358,(R u57 Z3117 57)⟩,⟨(R Z647 u69 69),(R Z1367 u31 31),(R u57 Z2503 57),Z3322⟩,⟨Z801,(R Z1763 u97 97),(R u37 Z2716 37),Z3589⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3861,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1049 u5 5),(R u44 Z2177 44),Z2896⟩,⟨Z499,Z1223,Z2377,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R Z699 u94 94),(R (R Z1471 u30 30) u31 31),(R Z2566 u58 58),Z3385⟩,⟨(R u65 Z845 65),(R u101 Z1892 101),Z2766,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,Z2025,Z2796⟩,⟨⟨(R u65 Z421 65),Z4002,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1121,(R u37 Z2296 37),(R u121 Z2937 121)⟩,⟨(R u44 Z555 44),(R u121 Z1271 121),(R Z2432 u103 103),(R u95 Z3244 95)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1600 95),Z2633,Z3456⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3775,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z940 u3 3) u20 20),(R u57 Z2067 57),(R Z2830 u39 39)⟩,⟨⟨Z456,(R (R Z4159 u60 60) u124 124),Z456,Z456⟩,(R u71 Z1165 71),Z2340,(R u121 Z3036 121)⟩,⟨Z609,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2477,Z3304⟩,⟨Z785,Z1730,(R u100 Z2679 100),Z3546⟩⟩,⟨⟨⟨Z287,Z3824,Z287,Z287⟩,(R (R u84 Z1020 84) u92 92),(R u44 Z2128 44),Z2865⟩,⟨Z481,(R Z1204 u20 20),Z2365,(R u121 Z3132 121)⟩,⟨Z653,(R u95 Z1384 95),(R u121 Z2523 121),Z3327⟩,⟨Z805,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2734 101),Z3613⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3874,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1056,(R Z2218 u108 108),Z2909⟩,⟨(R Z515 u3 3),(R u84 Z1227 84),Z2385,Z3186⟩,⟨(R Z703 u94 94),(R u95 Z1580 95),Z2586,Z3397⟩,⟨(R u65 Z853 65),(R u37 Z1911 37),Z2770,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3689,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z871,(R u101 Z1932 101),Z2781⟩,⟨⟨(R u71 Z368 71),Z3879,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1075 u69 69),(R u44 Z2224 44),(R u57 Z2921 57)⟩,⟨Z526,(R u57 Z1242 57),(R Z2404 u39 39),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u7 Z716 7),(R u95 Z1585 95),(R Z2593 u122 122),Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z904 84),(R u100 Z2048 100),Z2803⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,(R Z1127 u94 94),(R u101 Z2313 101),(R u121 Z2942 121)⟩,⟨Z574,(R u121 Z1280 121),Z2437,(R u95 Z3252 95)⟩,⟨Z761,(R (R Z1627 u30 30) u31 31),Z2642,Z3489⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3784,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u84 Z950 84),(R u121 Z2093 121),Z2839⟩,⟨Z462,(R u71 Z1174 71),Z2345,(R u121 Z3041 121)⟩,⟨Z629,Z1355,Z2485,(R Z3313 u124 124)⟩,⟨Z794,(R u100 Z1750 100),(R u100 (R u84 Z2689 84) 100),Z3569⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3829,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1028,(R (R Z2164 u108 108) u122 122),(R Z2881 u64 64)⟩,⟨Z486,(R u84 Z1213 84),Z2370,(R u121 Z3143 121)⟩,⟨(R Z675 u30 30),Z1397,Z2541,Z3339⟩,⟨(R u1 Z817 1),(R (R u100 Z1868 100) u108 108),Z2753,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3701,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z883,(R u101 Z1937 101),Z2788⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,Z1083,(R (R u44 (R Z2247 u36 36) 44) u60 60),(R u57 Z2925 57)⟩,⟨Z538,(R u57 Z1250 57),Z2412,(R (R Z3233 u31 31) u64 64)⟩,⟨(R u71 Z733 71),(R u95 Z1590 95),Z2613,Z3443⟩⟩,⟨⟨⟨Z87,Z3755,Z87,Z87⟩,Z908,Z2053,Z2808⟩,⟨⟨Z446,(R (R Z4062 u60 60) u124 124),Z446,Z446⟩,(R u7 Z1139 7),Z2329,Z2999⟩,⟨(R (R Z595 u92 92) u108 108),(R (R Z1310 u30 30) u58 58),(R u44 Z2448 44),Z3258⟩,⟨Z771,(R (R Z1631 u31 31) u64 64),Z2646,Z3505⟩⟩,⟨⟨⟨Z262,Z3792,Z262,Z262⟩,(R Z969 u67 67),(R u121 Z2106 121),(R Z2855 u103 103)⟩,⟨Z472,Z1186,Z2349,(R u57 Z3111 57)⟩,⟨Z637,(R Z1364 u31 31),(R u57 Z2493 57),Z3318⟩,⟨Z798,(R u100 Z1754 100),(R u37 Z2706 37),Z3575⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3837,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1041,(R (R Z2169 u108 108) u122 122),Z2887⟩,⟨Z491,(R u84 Z1220 84),Z2374,Z3158⟩,⟨Z682,(R (R Z1468 u30 30) u31 31),(R Z2562 u58 58),Z3375⟩,⟨(R u1 Z827 1),(R u37 Z1885 37),Z2762,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z892 84),(R u101 Z1941 101),Z2793⟩,⟨⟨(R u1 Z402 1),Z3973,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1102 u30 30),(R u37 Z2290 37),(R (R u57 Z2929 57) u58 58)⟩,⟨Z546,(R u121 Z1265 121),Z2420,(R Z3237 u31 31)⟩,⟨(R u71 Z742 71),(R u95 Z1595 95),Z2618,Z3451⟩⟩,⟨⟨⟨Z178,Z3763,Z178,Z178⟩,Z917,Z2057,Z2817⟩,⟨⟨Z453,(R (R Z4144 u60 60) u124 124),Z453,Z453⟩,(R u71 Z1158 71),Z2335,(R u57 Z3013 57)⟩,⟨Z599,(R (R Z1314 u30 30) u58 58),Z2471,Z3298⟩,⟨Z777,(R (R Z1658 u92 92) u94 94),Z2674,Z3528⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3816,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u84 Z1017 84) u92 92),(R u44 Z2118 44),Z2859⟩,⟨Z478,Z1198,Z2359,(R u57 Z3118 57)⟩,⟨(R Z649 u69 69),(R u95 Z1378 95),(R Z2511 u33 33),Z3323⟩,⟨Z802,Z1765,Z2722,Z3591⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3866,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1051,Z2188,Z2906⟩,⟨Z503,Z1224,Z2379,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z700,(R Z1473 u31 31),(R Z2567 u58 58),Z3386⟩,⟨(R u65 Z847 65),(R u101 Z1901 101),Z2767,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,Z2026,Z2797⟩,⟨⟨(R u65 Z422 65),Z4009,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1123 u94 94),(R u101 Z2304 101),(R u121 Z2938 121)⟩,⟨(R u44 Z559 44),(R u121 Z1274 121),(R Z2433 u103 103),Z3245⟩,⟨(R u71 Z749 71),(R u95 Z1603 95),Z2636,Z3458⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3776,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u84 Z944 84),(R u57 Z2070 57),Z2833⟩,⟨⟨Z457,(R (R Z4162 u60 60) u124 124),Z457,Z457⟩,(R u71 Z1167 71),Z2341,(R u121 Z3037 121)⟩,⟨(R Z621 u5 5),(R (R Z1338 u92 92) u122 122),Z2481,Z3305⟩,⟨Z787,Z1732,(R u84 Z2680 84),Z3563⟩⟩,⟨⟨⟨Z289,Z3825,Z289,Z289⟩,(R (R u84 Z1021 84) u92 92),(R u44 Z2130 44),Z2866⟩,⟨Z482,(R Z1205 u20 20),Z2366,(R u121 Z3136 121)⟩,⟨Z654,(R u95 Z1386 95),(R u121 Z2525 121),Z3328⟩,⟨Z808,(R u100 Z1848 100),(R u101 Z2736 101),Z3614⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1058,(R Z2219 u108 108),Z2910⟩,⟨Z520,Z1228,Z2388,Z3198⟩,⟨(R Z704 u94 94),(R u95 Z1581 95),(R Z2588 u122 122),Z3412⟩,⟨(R u65 Z856 65),(R u37 Z1912 37),Z2771,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,(R u101 Z1933 101),Z2783⟩,⟨⟨(R u71 Z369 71),Z3880,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1076,(R u44 Z2227 44),(R u57 Z2922 57)⟩,⟨Z529,(R u57 Z1244 57),(R Z2406 u39 39),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z720 7),(R u95 Z1586 95),Z2594,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z905 84),(R u100 Z2049 100),Z2804⟩,⟨⟨Z441,(R (R Z4031 u60 60) u124 124),Z441,Z441⟩,(R Z1128 u94 94),(R u101 Z2316 101),(R u121 Z2943 121)⟩,⟨Z583,Z1282,(R u44 Z2440 44),(R u95 Z3253 95)⟩,⟨Z764,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2643,Z3500⟩⟩,⟨⟨⟨Z247,Z3786,Z247,Z247⟩,(R u84 Z952 84),(R u121 Z2096 121),Z2841⟩,⟨Z467,(R u95 (R u71 Z1175 71) 95),Z2346,Z3105⟩,⟨Z631,Z1361,(R Z2486 u108 108),(R Z3315 u124 124)⟩,⟨Z795,(R u100 Z1751 100),(R u100 (R u84 Z2692 84) 100),Z3570⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3830,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1032,(R (R Z2166 u108 108) u122 122),(R Z2883 u64 64)⟩,⟨Z487,(R u84 Z1215 84),Z2371,(R u121 Z3144 121)⟩,⟨(R Z676 u30 30),Z1400,Z2553,Z3341⟩,⟨(R u1 Z819 1),(R (R u100 Z1869 100) u108 108),Z2754,Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3703,Z35,Z35⟩,Z884,(R u101 Z1938 101),Z2790⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1088,Z2276,(R u57 Z2926 57)⟩,⟨(R Z540 u67 67),(R u57 Z1251 57),Z2414,(R (R Z3234 u31 31) u64 64)⟩,⟨(R u71 Z736 71),(R u95 Z1591 95),Z2615,Z3445⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z909,(R u100 Z2054 100),Z2811⟩,⟨⟨Z450,Z4075,Z450,Z450⟩,(R u7 Z1141 7),Z2330,(R u57 Z3010 57)⟩,⟨(R (R Z596 u92 92) u108 108),(R (R Z1311 u30 30) u58 58),(R u44 Z2453 44),Z3292⟩,⟨Z772,(R (R Z1632 u30 30) u64 64),Z2647,Z3519⟩⟩,⟨⟨⟨Z264,Z3795,Z264,Z264⟩,(R u84 Z999 84),(R u121 Z2109 121),(R Z2856 u103 103)⟩,⟨Z473,Z1191,Z2351,(R u57 Z3112 57)⟩,⟨Z641,Z1365,(R u57 Z2497 57),Z3319⟩,⟨Z799,Z1755,(R u37 Z2710 37),Z3577⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3841,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1044 u5 5),Z2170,Z2888⟩,⟨Z493,(R u84 Z1221 84),Z2375,Z3166⟩,⟨Z685,(R (R Z1469 u30 30) u31 31),(R Z2563 u58 58),Z3382⟩,⟨(R u65 Z840 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2764,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z894 84),Z1957,Z2794⟩,⟨⟨(R u65 Z415 65),(R (R Z3977 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1106,(R u37 Z2291 37),(R u121 Z2935 121)⟩,⟨(R u44 Z550 44),(R u121 Z1268 121),Z2427,Z3239⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1597 95),Z2620,Z3452⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3764,(R u84 Z179 84),(R u84 Z179 84)⟩,Z932,(R Z2061 u103 103),Z2824⟩,⟨⟨Z454,(R (R Z4150 u60 60) u124 124),Z454,Z454⟩,(R u71 Z1161 71),Z2336,(R u57 Z3014 57)⟩,⟨Z602,Z1322,Z2475,Z3299⟩,⟨Z778,Z1712,(R u100 Z2676 100),Z3531⟩⟩,⟨⟨⟨Z284,Z3820,Z284,Z284⟩,(R (R u84 Z1018 84) u92 92),Z2124,Z2862⟩,⟨Z479,Z1202,Z2361,(R u57 Z3123 57)⟩,⟨(R Z651 u69 69),(R u95 Z1379 95),(R u121 Z2516 121),Z3324⟩,⟨Z803,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u101 Z2729 101),Z3593⟩⟩,⟨⟨⟨Z360,Z3868,Z360,Z360⟩,Z1053,Z2196,Z2907⟩,⟨Z509,(R u84 Z1225 84),Z2380,(R (R Z3183 u30 30) u58 58)⟩,⟨(R Z701 u94 94),(R u95 Z1487 95),Z2573,Z3388⟩,⟨(R u65 Z849 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2768,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z901 84),Z2027,Z2798⟩,⟨⟨(R u65 Z424 65),Z4013,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1124 u94 94),(R u101 Z2307 101),(R u121 Z2939 121)⟩,⟨(R u44 Z565 44),(R u121 Z1276 121),(R Z2434 u103 103),(R u95 Z3246 95)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1604 95),Z2638,Z3460⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3778,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z945 84),(R u57 Z2074 57),Z2834⟩,⟨⟨Z458,(R (R Z4165 u60 60) u124 124),Z458,Z458⟩,(R u95 (R u71 Z1169 71) 95),Z2342,(R u121 Z3038 121)⟩,⟨(R Z625 u5 5),(R (R Z1339 u94 94) u122 122),(R Z2482 u108 108),Z3306⟩,⟨Z788,(R (R Z1734 u33 33) u36 36),(R u100 (R u84 Z2683 84) 100),Z3564⟩⟩,⟨⟨⟨Z290,Z3826,Z290,Z290⟩,(R (R u84 Z1022 84) u92 92),(R Z2142 u58 58),Z2869⟩,⟨Z483,(R u84 Z1209 84),Z2367,(R u121 Z3137 121)⟩,⟨Z656,Z1387,(R u121 Z2529 121),Z3331⟩,⟨Z809,(R (R u100 Z1865 100) u108 108),(R u101 Z2742 101),Z3615⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3876,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1070 u69 69),(R Z2220 u108 108),Z2911⟩,⟨Z522,Z1232,Z2392,(R Z3205 u122 122)⟩,⟨(R u7 Z707 7),(R u95 Z1582 95),(R Z2589 u122 122),Z3424⟩,⟨Z859,(R u37 Z1913 37),Z2773,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,Z881,(R u101 Z1934 101),Z2784⟩,⟨⟨(R u71 Z370 71),Z3881,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1077,(R u44 Z2230 44),(R u57 Z2923 57)⟩,⟨Z531,(R u57 Z1245 57),Z2409,Z3211⟩,⟨(R u7 Z723 7),(R u95 Z1588 95),Z2601,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z906 84),(R u100 Z2050 100),Z2806⟩,⟨⟨Z443,Z4034,Z443,Z443⟩,(R u7 Z1132 7),(R u101 Z2317 101),(R u121 Z2944 121)⟩,⟨(R Z593 u92 92),Z1288,(R u44 Z2442 44),(R u95 Z3255 95)⟩,⟨Z768,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2644,Z3501⟩⟩,⟨⟨⟨Z258,Z3787,Z258,Z258⟩,Z958,(R u121 Z2100 121),Z2843⟩,⟨Z469,Z1182,Z2347,(R u57 Z3106 57)⟩,⟨Z632,(R Z1362 u31 31),(R Z2487 u108 108),(R Z3316 u124 124)⟩,⟨Z796,(R u100 Z1752 100),Z2700,Z3572⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1034,(R (R Z2167 u108 108) u122 122),(R Z2885 u64 64)⟩,⟨Z488,Z1217,Z2372,(R u121 Z3149 121)⟩,⟨(R Z677 u30 30),Z1406,Z2554,Z3352⟩,⟨(R u1 Z821 1),(R (R u100 Z1870 100) u108 108),Z2755,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z887 u20 20),(R u101 Z1939 101),Z2791⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1098 u30 30),(R u37 Z2281 37),(R u57 Z2927 57)⟩,⟨(R Z544 u67 67),(R u57 Z1253 57),Z2415,(R (R Z3235 u31 31) u64 64)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1592 95),Z2616,Z3446⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3757,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,Z910,(R u100 Z2055 100),Z2813⟩,⟨⟨Z451,(R (R Z4076 u60 60) u124 124),Z451,Z451⟩,(R u7 Z1145 7),Z2332,(R u57 Z3011 57)⟩,⟨(R (R Z597 u92 92) u108 108),(R Z1312 u58 58),(R Z2459 u64 64),Z3293⟩,⟨Z774,(R u95 Z1641 95),Z2648,Z3524⟩⟩,⟨⟨⟨Z267,Z3801,Z267,Z267⟩,(R u84 Z1000 84),(R Z2112 u97 97),(R Z2857 u103 103)⟩,⟨Z476,Z1196,Z2356,(R u57 Z3116 57)⟩,⟨Z644,(R Z1366 u31 31),(R u57 Z2499 57),Z3321⟩,⟨Z800,Z1758,(R u37 Z2712 37),Z3579⟩⟩,⟨⟨⟨Z334,Z3854,Z334,Z334⟩,(R Z1046 u5 5),(R u44 Z2172 44),Z2889⟩,⟨Z496,Z1222,Z2376,(R (R Z3179 u58 58) u64 64)⟩,⟨Z693,(R (R Z1470 u30 30) u31 31),(R Z2565 u58 58),Z3384⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),Z2765,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,Z895,Z2011,Z2795⟩,⟨⟨(R u65 Z418 65),Z4001,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1112,(R u37 Z2294 37),(R u121 Z2936 121)⟩,⟨(R u44 Z553 44),(R u121 Z1270 121),(R Z2430 u103 103),(R u95 Z3241 95)⟩,⟨(R u71 Z746 71),(R u95 Z1598 95),Z2623,Z3454⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3774,(R u84 Z181 84),(R u84 Z181 84)⟩,Z935,Z2064,(R Z2829 u39 39)⟩,⟨⟨Z455,(R (R Z4155 u60 60) u124 124),Z455,Z455⟩,(R u95 (R u71 Z1163 71) 95),Z2339,(R u57 Z3015 57)⟩,⟨Z605,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2476,Z3300⟩,⟨Z780,Z1729,(R u84 Z2677 84),Z3545⟩⟩,⟨⟨⟨Z285,Z3823,Z285,Z285⟩,(R u84 Z1019 84),Z2126,Z2863⟩,⟨Z480,(R Z1203 u20 20),Z2362,(R u57 Z3124 57)⟩,⟨Z652,Z1381,(R u121 Z2519 121),Z3325⟩,⟨Z804,(R u100 Z1799 100),(R u101 Z2732 101),Z3596⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3873,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1054,(R Z2217 u108 108),Z2908⟩,⟨Z512,(R u84 Z1226 84),Z2382,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R Z702 u94 94),(R Z1498 u94 94),Z2577,Z3390⟩,⟨(R u65 Z851 65),(R u37 Z1906 37),Z2769,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z902 84),Z2031,Z2799⟩,⟨⟨(R u65 Z427 65),(R (R Z4014 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1125,(R u101 Z2310 101),(R u121 Z2940 121)⟩,⟨Z567,(R u121 Z1277 121),Z2435,(R u95 Z3247 95)⟩,⟨Z758,(R u95 Z1605 95),Z2639,Z3469⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3780,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u84 Z947 84),(R u57 Z2076 57),Z2836⟩,⟨⟨Z459,(R (R Z4166 u60 60) u124 124),Z459,Z459⟩,(R u71 Z1171 71),Z2343,(R u121 Z3039 121)⟩,⟨Z626,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2483 u108 108),Z3310⟩,⟨Z790,(R (R Z1735 u33 33) u36 36),(R u100 Z2685 100),Z3566⟩⟩,⟨⟨⟨Z293,Z3827,Z293,Z293⟩,Z1023,Z2152,Z2875⟩,⟨Z484,Z1210,Z2368,(R u121 Z3138 121)⟩,⟨Z657,(R Z1391 u92 92),(R u121 Z2532 121),Z3333⟩,⟨Z811,(R (R u100 Z1866 100) u108 108),(R u101 Z2745 101),Z3616⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3877,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R Z2221 u108 108),(R u57 Z2919 57)⟩,⟨Z523,Z1235,Z2394,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u7 Z710 7),(R u95 Z1583 95),(R Z2591 u122 122),Z3425⟩,⟨Z864,(R u37 Z1915 37),Z2776,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487118 ok2487118)
