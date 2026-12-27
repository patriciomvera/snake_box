import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1756603 : Store4 := (node (node (node (node (node (lf 286725) (lf 101717107974297) (lf 135805726941351) (lf 1474612)) (node (lf 1252030385236410391) (lf 55530236715013) (lf 140203773452463) (lf 1252030385236410391)) (node (lf 3422871587) (lf 1008921229187940496) (lf 572024230805094494) (lf 3422871587)) (node (lf 4228243499) (lf 69825364451415) (lf 3211569) (lf 4228243499))) (node (node (lf 9740205152083120300036) (lf 173727132655668) (lf 57731139051561) (lf 125355600674856)) (node (lf 17593863929864) (lf 40136939708425) (lf 811091) (lf 17593863929864)) (node (lf 15369314469) (lf 1761367) (lf 17249050849) (lf 15369314469)) (node (lf 35737416572945) (lf 123710025212065) (lf 3195205) (lf 35737416572945))) (node (node (lf 1187857) (lf 106115691372719) (lf 7315742763) (lf 125356540198966)) (node (lf 4228112407) (lf 8560262142083443753096) (lf 7986798679) (lf 4228112407)) (node (lf 100067236446375) (lf 123709622395033) (lf 3178761) (lf 100067236446375)) (node (lf 3691421747) (lf 7181492323) (lf 3178845) (lf 3691421747))) (node (node (lf 1728661) (lf 35738356162593) (lf 2072813) (lf 126458199326806)) (node (lf 53330676293649) (lf 14832738501) (lf 68727732019293) (lf 53330676293649)) (node (lf 8560118009301034123400) (lf 6510321741) (lf 3326231) (lf 8560118009301034123400)) (node (lf 1499191) (lf 486445941139210276) (lf 3309935) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 106115288703145) (lf 9076843046387410583718) (lf 1753174)) (node (lf 100615985504407) (lf 13691846853) (lf 1153052362330144944) (lf 100615985504407)) (node (lf 1351717) (lf 6107619411) (lf 572022031244836926) (lf 1351717)) (node (lf 4058562945784431853606) (lf 12913288357382577635358) (lf 3195187) (lf 4058562945784431853606))) (node (node (lf 110512261243017) (lf 35738356211743) (lf 128108608659625) (lf 105565196386356)) (node (lf 6789122479188201341064) (lf 57729796874249) (lf 2023651) (lf 6789122479188201341064)) (node (lf 30239321546787) (lf 531476438915366934) (lf 1157564759124213952) (lf 30239321546787)) (node (lf 1450159) (lf 141302345474257) (lf 3227975) (lf 1450159))) (node (node (lf 3288604689) (lf 140200686117023) (lf 15772442795) (lf 117660629778496)) (node (lf 12819112095) (lf 1794253) (lf 17114783959) (lf 12819112095)) (node (lf 22542605918217) (lf 123159866572952) (lf 3211535) (lf 22542605918217)) (node (lf 1482805) (lf 15504023779) (lf 3277151) (lf 1482805))) (node (node (lf 1220629) (lf 35738289045536) (lf 69826438324327) (lf 138553498501216)) (node (lf 106113677910169) (lf 8707854109071898083468) (lf 68727664902204) (lf 106113677910169)) (node (lf 163834346430498) (lf 139103322218715) (lf 3293473) (lf 163834346430498)) (node (lf 279253416822489110) (lf 1044961022799544484) (lf 3219847) (lf 279253416822489110)))) (node (node (node (lf 1122313) (lf 833265998702641304) (lf 7047274597) (lf 2064508)) (node (lf 1253401) (lf 179226167279687) (lf 1153051262549885104) (lf 1253401)) (node (lf 29139809902597) (lf 6241804357) (lf 1153061708313116862) (lf 29139809902597)) (node (lf 11745452199) (lf 140202833862815) (lf 3244349) (lf 11745452199))) (node (node (lf 13691388045) (lf 69823216672815) (lf 15638241481) (lf 125356405981236)) (node (lf 7969822190145161576584) (lf 468418346611146760) (lf 2023543) (lf 7969822190145161576584)) (node (lf 30239724199971) (lf 8191327264458147414166) (lf 3219847) (lf 30239724199971)) (node (lf 12953460905) (lf 9445746397716005191840) (lf 3195211) (lf 12953460905))) (node (node (lf 10805715085) (lf 17114325167) (lf 68726792429645) (lf 138551351017536)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 16577650871) (lf 8191210140627843104918)) (node (lf 216195324652584968) (lf 14832853203) (lf 3326223) (lf 216195324652584968)) (node (lf 32988906012708) (lf 1876069) (lf 3178861) (lf 32988906012708))) (node (node (lf 3556941829) (lf 1153027620231119024) (lf 1648378493627318318) (lf 138553901154406)) (node (lf 123705863905425) (lf 53331750363153) (lf 17181941996) (lf 123705863905425)) (node (lf 15906152589) (lf 138553297944780) (lf 3260709) (lf 15906152589)) (node (lf 531458844581478422) (lf 61029808365639) (lf 100065759117336) (lf 531458844581478422)))) (node (node (node (lf 40134926016521) (lf 1556634) (lf 7047274537) (lf 105564391079976)) (node (lf 18143619751945) (lf 14362935495) (lf 974899) (lf 18143619751945)) (node (lf 10773132748219717271556) (lf 6174687300) (lf 141304359002305) (lf 10773132748219717271556)) (node (lf 16040583343) (lf 53332622934096) (lf 3211583) (lf 16040583343))) (node (node (lf 148437157003280) (lf 12953575607) (lf 1049465172316979368) (lf 105565330604086)) (node (lf 1302559) (lf 7969930299079227113608) (lf 974903) (lf 1302559)) (node (lf 10847144912193109418018) (lf 9076798001593970114710) (lf 3285391) (lf 10847144912193109418018)) (node (lf 106114751733905) (lf 1859683) (lf 3342667) (lf 106114751733905))) (node (node (lf 14027202705) (lf 9371810785588483047582) (lf 16980484331) (lf 126457259802696)) (node (lf 53330676293663) (lf 7315628109) (lf 8389615707) (lf 53330676293663)) (node (lf 468400752277356552) (lf 999920078253867162) (lf 3162391) (lf 468400752277356552)) (node (lf 12349513892) (lf 486445941139456068) (lf 3309933) (lf 12349513892))) (node (node (lf 30238650343447) (lf 1153027619828400288) (lf 17114718439) (lf 30238650343447)) (node (lf 2617548835) (lf 15101206729) (lf 2089087) (lf 2617548835)) (node (lf 1433647) (lf 69825498701915) (lf 3260711) (lf 1433647)) (node (lf 1107986675685179542) (lf 4353900032388126785574) (lf 125354526933016) (lf 1107986675685179542))))) (node (node (node (node (lf 17314365444) (lf 106115288719529) (lf 9076870068535266394310) (lf 1490998)) (node (lf 1252047977422454807) (lf 6778626117) (lf 1144045712696983726) (lf 1252047977422454807)) (node (lf 6644097059) (lf 1728595) (lf 572024230805094462) (lf 6644097059)) (node (lf 4228243495) (lf 69825364418591) (lf 3260721) (lf 4228243495))) (node (node (lf 92919001391241) (lf 173731159187508) (lf 7047028777) (lf 138549740404776)) (node (lf 101715094462613) (lf 44535120453641) (lf 811059) (lf 101715094462613)) (node (lf 125906229469349) (lf 47834326425623) (lf 17249050817) (lf 125906229469349)) (node (lf 1369121227842846736) (lf 141302345490641) (lf 3227973) (lf 1369121227842846736))) (node (node (lf 2214731785) (lf 106115691372703) (lf 7449960547) (lf 138550679928886)) (node (lf 6375596055) (lf 745549) (lf 7986798647) (lf 6375596055)) (node (lf 126455515512999) (lf 123159866687688) (lf 3211529) (lf 126455515512999)) (node (lf 3557187619) (lf 6913024035) (lf 3277149) (lf 3557187619))) (node (node (lf 1269911) (lf 35738221944865) (lf 1941709) (lf 138552827412566)) (node (lf 10625612834976808763408) (lf 13758931085) (lf 68727732019261) (lf 10625612834976808763408)) (node (lf 8560118009301034107016) (lf 8389402717) (lf 3178785) (lf 8560118009301034107016)) (node (lf 34638307680279) (lf 125909316706469) (lf 3342703) (lf 34638307680279)))) (node (node (node (lf 2483200005) (lf 106115288703129) (lf 9076870068535266164902) (lf 1835104)) (node (lf 118209782161559) (lf 15302459589) (lf 1071986469257216176) (lf 118209782161559)) (node (lf 29139809902627) (lf 14698602707) (lf 1153061708850118878) (lf 29139809902627)) (node (lf 11879702695) (lf 140202833862875) (lf 3309875) (lf 11879702695))) (node (node (lf 92369178460297) (lf 69823350956087) (lf 15638257865) (lf 109963242962996)) (node (lf 7969714099905612644488) (lf 468418346611163204) (lf 2023635) (lf 7969714099905612644488)) (node (lf 56627600613411) (lf 531472590289027094) (lf 3162371) (lf 56627600613411)) (node (lf 106114751783081) (lf 141302345474209) (lf 3260743) (lf 106114751783081))) (node (node (lf 5436088337) (lf 12819292335) (lf 1071986469458690218) (lf 123158187999296)) (node (lf 12819095707) (lf 15705260236) (lf 17114783927) (lf 12819095707)) (node (lf 26940786663433) (lf 1794139) (lf 3244303) (lf 26940786663433)) (node (lf 33538661834773) (lf 15772459235) (lf 3318163) (lf 33538661834773))) (node (node (lf 29138736029701) (lf 35738154827808) (lf 69826438324271) (lf 126459138850916)) (node (lf 123705863954585) (lf 1712209) (lf 68727664771132) (lf 123705863954585)) (node (lf 1433771) (lf 139103322218701) (lf 3178789) (lf 1433771)) (node (lf 531458844581576742) (lf 1062975421309026468) (lf 1245208) (lf 531458844581576742)))) (node (node (node (lf 22541666164741) (lf 864792845495894168) (lf 57731273498697) (lf 2080894)) (node (lf 18143619768341) (lf 179227241021511) (lf 1007735) (lf 18143619768341)) (node (lf 55528894308389) (lf 6241804309) (lf 1148553160883421374) (lf 55528894308389)) (node (lf 16040452267) (lf 140202699612375) (lf 3277117) (lf 16040452267))) (node (node (lf 253969) (lf 69823216672799) (lf 15638241449) (lf 126455917625396)) (node (lf 7969822190145161560200) (lf 128106595147913) (lf 1040503) (lf 7969822190145161560200)) (node (lf 10846928735012546469922) (lf 9076798002144061571222) (lf 3227907) (lf 10846928735012546469922)) (node (lf 1450153) (lf 9445746397716005126304) (lf 3244363) (lf 1450153))) (node (node (lf 10805715081) (lf 17114325151) (lf 1639370194860933196) (lf 139650862661696)) (node (lf 1318945) (lf 7315529805) (lf 1144050110474928310) (lf 1318945)) (node (lf 468400752277372964) (lf 14832853147) (lf 3178773) (lf 468400752277372964)) (node (lf 32988906012692) (lf 59930162520133) (lf 3195245) (lf 32988906012692))) (node (node (lf 1243022086067363844) (lf 1153027620231119008) (lf 1648386740300103726) (lf 139654889193596)) (node (lf 123708011454617) (lf 1513254010118275088) (lf 17181941980) (lf 123708011454617)) (node (lf 129754184630436) (lf 138553499295948) (lf 3309861) (lf 129754184630436)) (node (lf 855785096552431766) (lf 61029808136231) (lf 105563317338136) (lf 855785096552431766)))) (node (node (node (lf 40134926082057) (lf 12752076954) (lf 57731273269289) (lf 109962437656616)) (node (lf 17593863946260) (lf 15436677319) (lf 1007715) (lf 17593863946260)) (node (lf 10773348921001831055364) (lf 6174687252) (lf 17249067233) (lf 10773348921001831055364)) (node (lf 8781505959783715651750) (lf 53332622934048) (lf 3277119) (lf 8781505959783715651750))) (node (node (lf 1302673) (lf 12953575599) (lf 1925227) (lf 109963377180726)) (node (lf 2214846487) (lf 8560226109437932765320) (lf 8523800679) (lf 2214846487)) (node (lf 100617059377319) (lf 123709622509769) (lf 3293443) (lf 100617059377319)) (node (lf 12953460905) (lf 6913040483) (lf 3178833) (lf 12953460905))) (node (node (lf 7674638256168252833928) (lf 1581121) (lf 16980484325) (lf 138551887888456)) (node (lf 35736342700049) (lf 14027432133) (lf 8523833451) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 1810525) (lf 3211543) (lf 6789194545579406164104)) (node (lf 12349513876) (lf 486445941139456036) (lf 3211631) (lf 12349513876))) (node (node (lf 47830836387863) (lf 1613893) (lf 16040911023) (lf 47830836387863)) (node (lf 2885984291) (lf 123709085524113) (lf 69827243663423) (lf 2885984291)) (node (lf 3288719399) (lf 69825498701911) (lf 3309863) (lf 3288719399)) (node (lf 1107989974220062870) (lf 4353927054535982366758) (lf 138548666662936) (lf 1107989974220062870))))) (node (node (node (node (lf 1409359877) (lf 106115288719513) (lf 9076870068535266394278) (lf 1572928)) (node (lf 1252047979033116695) (lf 6778560517) (lf 17248936173) (lf 1252047979033116695)) (node (lf 3422904355) (lf 712787) (lf 572024230804963390) (lf 3422904355)) (node (lf 7449468967) (lf 12913153249393756520478) (lf 3309873) (lf 7449468967))) (node (node (lf 110511187435657) (lf 1564735) (lf 15638257893) (lf 139649252048936)) (node (lf 119309428007061) (lf 57729259986953) (lf 679987) (lf 119309428007061)) (node (lf 15369412773) (lf 52232641372183) (lf 141304224555201) (lf 15369412773)) (node (lf 1369129474381430800) (lf 141302345474265) (lf 3342661) (lf 1369129474381430800))) (node (node (lf 3288473609) (lf 140200686117047) (lf 16040960235) (lf 139650191573046)) (node (lf 6375858207) (lf 876621) (lf 7986667575) (lf 6375858207)) (node (lf 126456052433063) (lf 123159866687640) (lf 3326217) (lf 126456052433063)) (node (lf 3691405347) (lf 7181459491) (lf 3211615) (lf 3691405347))) (node (node (lf 1728667) (lf 35738289143856) (lf 16980484325) (lf 139652339056726)) (node (lf 10625756950164884619280) (lf 15906611405) (lf 68726792364093) (lf 10625756950164884619280)) (node (lf 1400875) (lf 8389369933) (lf 3211553) (lf 1400875)) (node (lf 30239992635415) (lf 1062977070778040516) (lf 3252619) (lf 30239992635415)))) (node (node (node (lf 4630683653) (lf 101716973658265) (lf 9076870067985174806694) (lf 1867876)) (node (lf 14429905047) (lf 1630279) (lf 1153052362329948336) (lf 14429905047)) (node (lf 55528088969251) (lf 1761491) (lf 1153061708850118846) (lf 55528088969251)) (node (lf 12819243183) (lf 140202833862871) (lf 3178813) (lf 12819243183))) (node (node (lf 109961364504713) (lf 69823350956079) (lf 15638257833) (lf 117659824472116)) (node (lf 7969822190145161576596) (lf 468414498119122952) (lf 1859795) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 531476438915268630) (lf 3187075) (lf 30239724216359)) (node (lf 11879702697) (lf 141302345441441) (lf 3342663) (lf 11879702697))) (node (node (lf 5436219409) (lf 12819292319) (lf 1941613) (lf 125357211287616)) (node (lf 14966579355) (lf 1679437) (lf 16577781975) (lf 14966579355)) (node (lf 26940786647049) (lf 6376104027) (lf 3260687) (lf 26940786647049)) (node (lf 29140480991253) (lf 15772475619) (lf 3342687) (lf 29140480991253))) (node (node (lf 1677893637) (lf 106115691389089) (lf 69826438291503) (lf 138553766936676)) (node (lf 123708011454623) (lf 53331750395977) (lf 68726725247036) (lf 123708011454623)) (node (lf 1925291) (lf 123160135155916) (lf 3195173) (lf 1925291)) (node (lf 531458844581576726) (lf 1062977070777794724) (lf 92369177608216) (lf 531458844581576726)))) (node (node (node (lf 40134925950981) (lf 864792845361676440) (lf 57731273498665) (lf 98967321215016)) (node (lf 13745439023113) (lf 179227241136199) (lf 974947) (lf 13745439023113)) (node (lf 55528088969221) (lf 5570600981) (lf 17249067261) (lf 55528088969221)) (node (lf 12819226791) (lf 1144037465621479582) (lf 3309885) (lf 12819226791))) (node (node (lf 385041) (lf 11732696719620923834398) (lf 128108474212521) (lf 138550545711156)) (node (lf 1302683) (lf 128107668906121) (lf 974951) (lf 1302683)) (node (lf 10847144907794660253730) (lf 9076770979996205891734) (lf 3252619) (lf 10847144907794660253730)) (node (lf 1581233) (lf 9445746397715736690848) (lf 3260747) (lf 1581233))) (node (node (lf 11879587985) (lf 140200551833775) (lf 16980484331) (lf 117661166649416)) (node (lf 35736342749209) (lf 6241755205) (lf 8523849851) (lf 35736342749209)) (node (lf 468396903785332744) (lf 14967070931) (lf 3227925) (lf 468396903785332744)) (node (lf 29140413874196) (lf 55531981545509) (lf 3244397) (lf 29140413874196))) (node (node (lf 12147957909) (lf 1153027620231053472) (lf 16040943847) (lf 12147957909)) (node (lf 123708011454609) (lf 15101206733) (lf 16980476124) (lf 123708011454609)) (node (lf 129754184630412) (lf 1826911) (lf 3211559) (lf 129754184630412)) (node (lf 1107989974287311014) (lf 4353927054535982596166) (lf 117657945423896) (lf 1107989974287311014)))) (node (node (node (lf 9740061028098951421956) (lf 1392794) (lf 7047258185) (lf 117659019165736)) (node (lf 13745371906056) (lf 15436792007) (lf 1007699) (lf 13745371906056)) (node (lf 10773348927598900822020) (lf 5503483924) (lf 17249067201) (lf 10773348927598900822020)) (node (lf 1450033) (lf 53332622835744) (lf 3350935) (lf 1450033))) (node (node (lf 1433745) (lf 12953575583) (lf 7449976939) (lf 117659958689846)) (node (lf 4228128799) (lf 8560262138234951729288) (lf 8523800663) (lf 4228128799)) (node (lf 127005338443943) (lf 123709622509721) (lf 3326211) (lf 127005338443943)) (node (lf 11879653521) (lf 7181475939) (lf 3211601) (lf 11879653521))) (node (node (lf 1237141) (lf 35738356260913) (lf 1941733) (lf 139651399532616)) (node (lf 53328528744465) (lf 14832771277) (lf 8523833435) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 6510321755) (lf 3227927) (lf 8560118009301034123428)) (node (lf 12148048020) (lf 468429893160960036) (lf 3244399) (lf 12148048020))) (node (node (lf 47832447000599) (lf 6778593349) (lf 17114718383) (lf 47832447000599)) (node (lf 3422855203) (lf 14027399313) (lf 69827243532351) (lf 3422855203)) (node (lf 4228259887) (lf 53332690001951) (lf 3309867) (lf 4228259887)) (node (lf 106115288719541) (lf 4353927053985891008550) (lf 139648178307096) (lf 106115288719541))))) (node (node (node (node (lf 2483101701) (lf 101717107875993) (lf 8781695141208057757862) (lf 1638472)) (node (lf 12282175639) (lf 11953940561512800755716) (lf 1153052362330144976) (lf 12282175639)) (node (lf 3615787041520735256611) (lf 745555) (lf 572024230268092478) (lf 3615787041520735256611)) (node (lf 7449600047) (lf 12913288357932669026334) (lf 3326257) (lf 7449600047))) (node (node (lf 110512261177481) (lf 35738356211759) (lf 128108608659657) (lf 100067638165556)) (node (lf 101715631349897) (lf 44535120437257) (lf 549504032302579762) (lf 101715631349897)) (node (lf 1368103) (lf 531476438915366982) (lf 17248821441) (lf 1368103)) (node (lf 12953460911) (lf 123709890961569) (lf 3211591) (lf 12953460911))) (node (node (lf 5435957257) (lf 140200686117039) (lf 15906726059) (lf 109964048269376)) (node (lf 10805829783) (lf 181426532859980) (lf 17114783975) (lf 10805829783)) (node (lf 1384489) (lf 119311374549144) (lf 3162383) (lf 1384489)) (node (lf 1378131176279400482) (lf 13060772241828668530722) (lf 3244383) (lf 1378131176279400482))) (node (node (lf 115459056910484) (lf 35738289143840) (lf 1957999) (lf 125359358771296)) (node (lf 10625756967207516225552) (lf 14832738445) (lf 68727664902236) (lf 10625756967207516225552)) (node (lf 163834346455083) (lf 12839492374438441861196) (lf 3277089) (lf 163834346455083)) (node (lf 34638307581975) (lf 1062977070778040484) (lf 3187075) (lf 34638307581975)))) (node (node (node (lf 4630814725) (lf 106115288604825) (lf 1908841) (lf 1884262)) (node (lf 118209782210711) (lf 56630687899719) (lf 1153052362061512880) (lf 118209782210711)) (node (lf 55528894275619) (lf 1794259) (lf 1153061708849987774) (lf 55528894275619)) (node (lf 16040468655) (lf 123710025162911) (lf 3195197) (lf 16040468655))) (node (node (lf 13758505101) (lf 69823350956063) (lf 128108608430249) (lf 123157382692916)) (node (lf 7969822186296669536392) (lf 468418346611163144) (lf 16510632146) (lf 7969822186296669536392)) (node (lf 56628540153895) (lf 9076798002144061571270) (lf 3195139) (lf 56628540153895)) (node (lf 12953460911) (lf 8302034753247350751392) (lf 3162443) (lf 12953460911))) (node (node (lf 9731940489) (lf 17114325175) (lf 68726792478821) (lf 126456722931776)) (node (lf 14966841503) (lf 5436448837) (lf 16577781943) (lf 14966841503)) (node (lf 57727649128457) (lf 14967087323) (lf 3293455) (lf 57727649128457)) (node (lf 33538661720085) (lf 128658297356515) (lf 3195235) (lf 33538661720085))) (node (node (lf 3556974613) (lf 869299194036617376) (lf 1648386740300103782) (lf 139653278580836)) (node (lf 106113677861009) (lf 53331750395921) (lf 140754468831452) (lf 106113677861009)) (node (lf 11476967565) (lf 138553499295962) (lf 3227941) (lf 11476967565)) (node (lf 531454995955236886) (lf 1892455) (lf 98966247473176) (lf 531454995955236886)))) (node (node (node (lf 22541666230281) (lf 1556650) (lf 7047274569) (lf 100066832859176)) (node (lf 18143619768329) (lf 127008023060679) (lf 974931) (lf 18143619768329)) (node (lf 55528894275589) (lf 6241689621) (lf 141304359002337) (lf 55528894275589)) (node (lf 16040452263) (lf 1843297) (lf 3326269) (lf 16040452263))) (node (node (lf 385055) (lf 11732696719070564040734) (lf 15638012073) (lf 139650057355316)) (node (lf 1794203) (lf 8560262142083443769540) (lf 974935) (lf 1794203)) (node (lf 10847144912193109426215) (lf 9076798002144061472918) (lf 3260675) (lf 10847144912193109426215)) (node (lf 1450129) (lf 9445746396616225063072) (lf 3293515) (lf 1450129))) (node (node (lf 14027071633) (lf 140200551833759) (lf 1941739) (lf 125357748158536)) (node (lf 53328528793625) (lf 7315497029) (lf 8389615723) (lf 53328528793625)) (node (lf 468400752277372936) (lf 14967070875) (lf 3277077) (lf 468400752277372936)) (node (lf 32988905898004) (lf 59930162274341) (lf 3260781) (lf 32988905898004))) (node (node (lf 1237015) (lf 9445602264933327044768) (lf 17114718443) (lf 1237015)) (node (lf 864779649745617040) (lf 14027432081) (lf 140754468831452) (lf 864779649745617040)) (node (lf 129754184581260) (lf 53332690034775) (lf 3227943) (lf 129754184581260)) (node (lf 1107989974287310998) (lf 4353927054535982596134) (lf 123155503644696) (lf 1107989974287310998)))) (node (node (node (lf 9740205143287027277828) (lf 68723839311925) (lf 7047258153) (lf 123156577386536)) (node (lf 17593863946248) (lf 1646665) (lf 1007667) (lf 17593863946248)) (node (lf 12148088997) (lf 6174572564) (lf 141304358772929) (lf 12148088997)) (node (lf 35737416622121) (lf 53332488618016) (lf 3178821) (lf 35737416622121))) (node (node (lf 11678236816) (lf 17114341567) (lf 7315742819) (lf 123157516910646)) (node (lf 6375612447) (lf 8560262142083443769480) (lf 8523800631) (lf 6375612447)) (node (lf 127005875314855) (lf 119311441666201) (lf 3350935) (lf 127005875314855)) (node (lf 12953460881) (lf 6778806307) (lf 3342673) (lf 12953460881))) (node (node (lf 1269909) (lf 35738356260897) (lf 16980484301) (lf 125358687682646)) (node (lf 53330676293657) (lf 15906513101) (lf 2072701) (lf 53330676293657)) (node (lf 8560081976655523119240) (lf 8389369947) (lf 3277079) (lf 8560081976655523119240)) (node (lf 101167217803412) (lf 486444291670442020) (lf 3285391) (lf 101167217803412))) (node (node (lf 47832447049751) (lf 4899512325) (lf 140203773485287) (lf 47832447049751)) (node (lf 6644080675) (lf 15101206673) (lf 69826438225983) (lf 6644080675)) (node (lf 7449485359) (lf 69825498701855) (lf 3178801) (lf 7449485359)) (node (lf 101717107974313) (lf 131407143526567) (lf 1376296) (lf 101717107974313))))))
set_option maxRecDepth 524288 in
private def p1756603 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a422243538b06177c2b3434986920a6c2808375065d05c60b883530c091dae268808f03ed0d4e0da876b0472137c1ad835306e20b94173817702121e0c2f5476b89be1dac3cac205047209ba3c9c08b06610ea624483a909151e460b682168f1f11dc286478d89aa139a3c5c06f03a50b7616e82e509191e2603787628f0701bc3a2473f88ba0fb234ec52704ea0894361850305fe1cfa19bc06f0d0d05c61ad878302e20cdc30281c90bd6181c037874506360c7c084849d04f609f4273860d089a0fb40da878902e605ac34e47898a4e10cc10882788f07180c3028783066d1e1e3a2831b0222042c18386828f0b0e0c1c086b08cf719ec01c478389be1dac0da852704ea08fc11284b906b61b0c30982ff09aa140c2738467089a12323b9c77306311e061e4842507c91dfe107826f044a1b0c21981eb0046049c0b0477d8a3a11e424444ab895600e2322c4c90a25158e094810681c700e407184ab8a8e179c2b1433789be0b220b8c1710c090cc619884ab066d15b62f4856c8b37133414b8336846b08d42cd80388a9b177c2a6463d864a0fe20b8c4df02e20b22222c1090d090e9e25986448743070434d435386a608621a8c4b7097218f210dc1c103d505c626f8527074206d40b883a70ed6086c0128350874f06d429381c904220e9c36182708803118c24643a781ea09e210dc1b505f2149c26f876b06820ed41a7835100b60b9c1b8417189be149c0da82f9086e1244247845702e20be4293848f074e11141a9834f076a1a740cc819304350e9e1d383518d8609d20b8c2e5007a03d4013848300b605c41b8815f06a210041ff84ae8bab0c1439784a706360b5c1e9807108a60a1c3af85d48743149c0da83a10ef708fc13a4779885611e424743a1874203d434e824908fa14423bbc06f0635168e18a82d7094e0a1c21f85a30bca175422947758226075238dc4b903821dd438d8685063e0c6c1eb849d09cd1dd6276848107ae074238dc1cf0ee61c6c18c84e307a6129a3b9c4a1062a0f723b8c44d07d91dbe0b581448daf07dc0fa80890dad1db621983ec888b123c24882e5088a0b2a3b5c0f305911da603b83288d57133414b83c908060cdc23386aa84af09ec15b41ab837206aa12ac25504ae00fa3b3c08b016112062758405893a0c621b9c30506550dbe09e848108090b261b982c906dd1d9626a84ea8eb70f243ad43cb87920f2c24147638dda074a1bbc30906ee0c9a3b0c4d50a0914ae2f3852b00051d7e2f285a28ebb01f404e471b86c61d3427684e7039e1c6a3adc4c708f2100a223c4f309e20d4422346c184061b023acc335066e0c2c1ca47438e86074a3abc20903bd1d562dc82c68ea70bc415740c983f207dc0ca80c88ea301bc05042bd80520af23a7c3c107861a0a3a6c36306351d2e24e831a8e9301e4346474782261a12396c27d0e591d160ea8743894a0c6a3a0c07d098a07b239fc467091914c6298873d8a9200e239dc13f03e91ce6182831a8247048c39bc20903b11cd621283e68e6702340fc4645897219122d9c5b3058d1cc61ad87248e5f0c1418c472d87760f62395c0df01351ca61ee84a106391c9e13e86be8e4b09f418f472380360282390c08b040e07da38fc06f063916d603781d48a730b1c29c85b48e3b006c04e471b89360f6a38cc08b03f11c5e1e484cd052e109c204469b89861a6a38ac4bd09aa1b72389c06f03ad111e172844705951c4610581d88e1f00e411b859b8a9a177c2cd470d80aa00fa385c23f0a19115622a84868e130c2c19741ad835a00fa0d7c1bf035e00fa2d7c2fd007d14b629685af058d1c1e045829706691c161dd83da8e0717a4297470184320d5c28946ff89aa13a237ec045008609a237dc43d08860f6237cc0cd06ae0e5237bc30506510aae156804705551bd603786f383a61426252831c8a0f142424985068de3126424f85048ddf148434446ed893e13aa373c16b0dcd1bae14b83388dd316c416346e78496085a372c4cb03ed1b8e10686e1823e0762129c25104a516361c684c90a1d15662ac852d0b1a088a36fc363063d1b0e11d86c28dbb0dec28246db849e07da124c247049200fa36cc23903ed1b5e09d803e8dab087c2fd46d3836604840b146d187920f92367c44d06b613ba366c11f0366058a365c4790a191b262af85ab8bbe16aa363c297099a0cd2362c3bb08220f72361c23d007d1b0609d86c0831b0634064c0c9007d1b0612081f2835706ac01f46bf860a0c7235ec07503b51aee23284f08d73083410786288d6f0be415f46b5886218c2359c20b041a18622bcc5df0af11ac601c82c70a9217a42d846af80ee019a356c37b07351aae1ba85008d5304bc1fb46a782460762352c12503b91a8e01c80210a8e179c2a0455189860fdc25181ee8a7f00e429f85508d4306d413a469f8626129a34ec0ed01ea00fa34dc12f03d51a6613d831c8d2f117409283e68cf3130c33c469588ba0f9a349c11303a11a4606f82668d1f0bfc1d9468d800600e4297868b8bd2152229ac0030a6a14ca344c46109e11a1e0e081d28d0b07040ea468380060b1c29985e50b65094e129803e8d0300e40d185470bce15fa33fc177023e049421c467d84fa0c6233dc5490a9614c429a852f0aba000c09480808cf304bc1fb84a303d519de03f837d045219d619484a503d9) (q (ReplayFast.packedGroup 6 0x12fc41741ad837a06b2417c1c1045607b22d8c1130b6220ba418c5a90b6520be08983dc905b0be4160407b80f61a32415c1c50b1d10060db82f7080120a628d824f09961e3a413c12f02ad209626a8823845612fc2824821897a0dec2804197836a09e20a0c1970281207e1af84ea903b023418686c69037110c253481986c60c1425e837b0e9a0ca4049839a902f0f2434b48158176030c1cd4813830a05fc0a9481182fe1e5a407c4a107f11fae29587ea901b054c09381f4901716cc1df8534901306d4155480786c61d92402c1e702ad200e0cf822d04c920062d985a90d620e0c14847ff850a045439445d988a60b1c2ec47fd809202823fdc30706311fe623585028fef068406d826a8feb199c28d866e81af035c03c809e8dcb091437247d7877e1f5a34cc0690d311fce11282668fe30c2c25746eb899a1baa1e2c3c5094d1fbe0fe824384f2090c13947ed8afe069223fc1eb08fe07b23f5c56b02391fa606d853a8fcf056407c8156827304e40ab47e5899607f412281f489df116c277445f88be0b2a3f1c4b70ded1f8622d860c8fbf116416547dd844a14323edc23304621cf23ecc1130b8d1f5e08683da8fab030404d47c58a9e088a2e1c0170f890d9e2e183668fa7054c00381568fa3056404c82688f9f05fc28147cd803605523e5c35d07351f261e183f88f8f07f40ed47c581b602823e1c2d1059e0c7a3e0c01301411efe16b831e8b870c6c16a831c86cf14e42e183668b831eb42a3854d0b8217241c283050d7e0c6c16a83668f7b003c2bac58f0ae91eee3d683848f73148c28a86528f6b119427a47b38b8a0e123d8c1a101b609a23d7c0d50186026a3d6c307069a0c6a3d4c37b01091e9e182870301091e6e05e80bf0a09090e12181ae8f2b0dfc0424791845a08bc29d452d85e614b42dd478781be182a0cac19502851dfe09281d88edb01c4341471b84fa0f72382c35d06c21d5236ec4bd0db91ba629d85a905251b5e261812f082a0eec1fc46d3884209f439444f788c213da355c37906fe1ac234ec01701ba0282345c01302a919ee01c85e108e119de18683328bd310843d645e7851a0cc22f2c4ad065d11fe09681290e91100e263847f0805177e26a876104ce099427580bf069a0e1402481a78a7e1732044c239040a175c13781a7035e02242ea45d78362083c13745d583e607dc26781428ba71e4416545cf838614d22e5c5ff02261832205c1c103d9101e20384a90815167629585350ad616cc228811a87db13141f6453d8b3a14f22cbc59d0b2d161e2ce85868ac316742b045458b3a1512163c5cb058d00e62e580388007172c00145698b9615a229bc5df0a6d16de2ef85d68ae3177c2b845778bca15da2b7c5e50add15762f2855c8aab17942aa45a98bca16a22a5c5e90a950f1e2f483c68b4317a4374458f8bd21eba2c5c5e90ba516262f485a08a9f17a42c745478bce151a1e3c5cf078d0b1e2db82c6838f162c0e3454b8b12071a01cc54f0071151e2a380388a77152c01c40038a76000a29bc537000514f629e80028b73081c36b45a3898a19da1b7c4c706dd152620887048a6310cc3694527849e1ec21f5c3bb07ed0d263a584ea85570fac302823904de080c13a82ab0bfe1ecc30984b309aa17ac03785270c160d8c3a6818d0f4a0c7c18183050212044c22682d704f618241a4860c87d71edc301860505560faa297c4cd052e100a1f6c30500fa0ca21f5c5eb00de1a1408481c10f66184c3d483ed0bfe0fac3c6831f089a09ec1eb876d0c190fae26a81c106c6182c29383eb04e90aae30287950c0a0aac3da42bd852e0af2155c7b70c0607043d480910e3617fc1f680710cf609d415584098a4e182a155c07103821ea426a809106c61e943d387650c1a073c34e82ab081e1064211860f0c0e1024304837b0baa10f42804409867e1c5c3cd86aa855708c429882ab09fe0e6c1cc82d30096114c01c868b0ba50aae298860d0a02168c1bd83790c1e182421283c9099a1dfc09381290e2e10240018607051a14f4297859d0bd216e42a482c700720b5c155477f83de054c0aa8083008a157c2a6c54d007114c6306843d088210fc28085a3094e0dec30783150c1210941e484cd0efe049c09487170812000c303828d0a5e0ab400c85308eff07bc08380830e07000c381855a8d3b13543b0850303d607b434d837b087a04b404184710ac216742f1467b844a1b0c0f581ed008204b433d43ed89aa1a1408481130c1a117434e860b06c61e943a6831f094209ec16b83ed0f0e103c212843d0d52183a38dc1c1041e09e41378527044a1b0c305877f03d6008c1b1860d024e1c6c20781608f6f12e430147b58f6a18122d1c12f07f60fdc0aa84a106320a842d147b58c261ece28e877a8f63132c28945338386044429a43498f0e0fb4268843d086210941a443eb844a1d040f587610a66140a0cdc4a907d504f609e819a8f5f14bc00147ad84fa0ab23d5c12f02a91ea611981ed01861d823d3c363083e1c6a3d2c36309cd1e8e13e83e0831b0d8c3a2405580aa06323d0c36309d51e7e25183da8b8f0f6c2d8c4a303a914ce0c280f906be0d941c285c70b8a17942f485330aee16c400182c7022211a409a479d836e06a401f479b80ee049c0f7479986ea14123cbc2c708e216c42f485da8b070d0417c83ae888b) (ReplayFast.packedGroup 6 0x12c436c45d5865e17aa24cc4930bed109e2ea865d028e1264213465d8c4a23922f2c4610bc9189625c860311de0e9a2eac5d509320744084845d0e69175647283a708ba17921d3c4b3096e199419785fd074e12c440e86250baa0cfc32e88ed0da92076103813f0e65175625988f10cde044c2ea84b3096e19941d3881d0cb923c625984b70cca12c4476c3c908951b5636a866e91d3081c09f81f290a303bc074803e8dab044c2ea466b8c8219f431d449389261e8202cc48700b2122212ac2550b71193e012803e874712241d1848a8c7310f440845d5892a09f421083dc895b1b542f9432f896a183c25c8603065e093c476432f8972180c476832f095a0cbc09f84b1011a07ea2d8c4930932074447484e8895b12dc25a84ac8a33093c0fd44ad89620d44330813f049e086403181fa88970c34257432f865e23b411f832f089623b425b851f0b1a182222ac33b0769112e24b844b10a2182a225c8ed065e184424b851911e213ca213c5cb03a10fa61798398865f1264197861900de23cc19785d511da12dc30e84b90c2e188c28b88f6865f1754476809103920854225806f065e191c25c863909621c7403b86da865f12dc324833b09620e3425a864f052e0cbc256806f0cd6193421383e888971264225821f0f15112e2ea84b7096a23b4258851b08aa16c41c688fb0a1611e422548fb896a12dc2d8851b0d7623e433848f7849e16322d8c8f70b61115647685d50a3611542ea88ed071a12d425888f58a16117e23c860e88ab146c25b84b50962198c330842b08f20be422a850b11ea0e2c22f48f988f221da47bc2990eb6198247ac4790856121a2eac5d50c1523ce10f81d28bab125c2ea861900de23cc3a6865091e701bc479866b0c9923ce24b877706b61ed22eac8f301be12643c584b911da02440e48215117201bc12786e70ba923ce24b88df11e30d6c3bb48ef849e21f2476c4b30c2523a608488e891d7049c11281f287130e7c1a6838891d311341f3467d892e0d8c33e48b99172190a473c6f906652396308821f0c091dd6037872a8cd712643ba45b18caa16c432f444b8cd616c432c43cd879a112a471c14b013d0b461cd82d1073923862ae808491bf118427a43e9892e1264037871f03aa09ec1f448dd84fa1c7a390c4d10e41236e093807703e5236629e85ac91af06c41554119800615cc08c48d581f21a322e0c85d0b81234e1df810691a301dc19648cf8a4213c22f2c51509e110362f2840c919b08040ed48cb81c214fa464c12f03d1231e03481dc8eaf047c3ab432386460fe22eac09b00ee1752462c20509a21b6604586d8918707fc37048c180e2173a0f8c1e9012e055a0f4c1f1093207a245fc19d04c922f610f88069177128c24a81ea9173087c31c48b7843e1bfa45ac26901be099436a85ee85cb13c417284f28ea700643a947ff80da1ffa427c84f110a0f6c459c0690212077a458c23f042d0b7e24782df0911202e13e880a915f14140c38500915b165c11041bf84f209cc0df8248915715342af8084915319bc115864080d7087c03548a78036027a085c111021614d2255c4ab01c92296378869a88eb0704261812f03dd112e0b6845708ea112a451c20f004602a2436c01710d91c1e2688706912312f44484675898a19d2241c4c50905210626088408e0f0cfc3834141884e0502396c4d9103d104e209872c848f14741234877899221da39ac3c90e691cce268873291271344449478188b61e02450c52309ed100e1e68402913f0d044164865802e004c432471b8776104c38d489d82da087244dc2eb073d116622c84f085030a0408b83dc8b9b14fc2e6838691330d8c10f878886ab033c1aa83949083210419544a989520f9a44bc23903e9225609d824b03e9224e186808d06710bc617880e1073d22461bd86dd093a0c9a447c24f0a1912ee25d822d08da140a446c5bb05e5161e2c38754848f091c445c47d0a191f6e25f87db0e7a22261bf8504804f009c0b145b1884216c23f8c4c90fe1221e10586bc829305240f748858e96139a441c4d7089e13a2405c31d09420f62297c3bd10150bf628e877908f20bf4297488182fe05ec1fb487f827e133c10381f490fb145443dc4c70d951a4e251869290f3074425183dc902f043c29a4717884a205a297c4c70a3a0924286414187921c5c0a0852e8b5f1de443a85ae8eb710943ad4877871a146c285487588f2131c28580cf0a1921ce02380430739203e407832690e30a3c193486f838207422e2c5c5070d21b606e809e90d704b4094868c8293052404e43e982120fa2434c0df10cf0d8c1cd486590561cf2431c4a506552186227810d0d05217e04e885d80da163a402c805013d216e41581ee90b308ac25f821a90af0684070826a80d7075c0e8806b0b9d215642783d88b6309f42d8453383ae14cc0e94853860a2146037874c909f126c273484d80ee034c058475986621d64067876a90970a3c1fd43e585120f92422c4db108921261828326908f1bc40f5484589ba1ac23e2c7c50e79210e03b8330908312841fa448380fa1d042528328831f1244243818f090520fe0a680a0907b0a34196476d86ba0d843b645a5850e14f42d2483b81be09a22d8c06f0b6120e6114883781b2099a41ac1ef03d614dc060855f010520ce2c785a7052120be08b81d4837b))) (q (ReplayFast.packedGroup 6 0xb6e14283dc85831bc41cd81eb01b2038443542b3894e13ec1fb41f786f61b7444886f1093a1a6c312832883eb10641158163825e1a6c46486790de211b41bf80830ab6157c41580a58a9a06843e940a385660a6a02ac6130146015402bc2070d79015630582db0c0a0154051881d0c120dec051820703e9015602a84d10146081c02b80290c120dec0528709109a1f8a02bc5f10c11015605280a3028e081c30b802900aa18241bd860f0fc601dc05880c903ee034c02082250b0d01560518207011602940fc812700aa0d5414687b70c1d015605180a50c2e015414e860d0052081c21a82bf010e02c402b80c880ab081c05280530c1a10d41038029011602c439080c900aa015c0b182c107c6018425746178146081c052829b06aa1824103837b0eda01dc0fb82250cc9109e20b828f084d17c632e85f4884f23443cc435581161d62051c0a30c150d3e4398156814718142ff834f00ea028a1a7c5ff119a028e0518091069e12b4307832103c202bc1aa829f0c2d0d56300860f015e0a7c30f434f814602943078609095a02bc04587070b36065637c8355043102be30384230932109a056c69307b9028e305860507de028c05781e1015a17fa057c4d101160652056c0910be21822029c4d1011602bc056805301910af6026839c8403068413540a38c0a17fc100860104020af405183ef014a078404885f10c1213442b084ad09a201a4112824d00c20ccc1ba83950de20d3c0ea87b50b950af630282bd0402024419083ef095a17d4147863f0bfd17c62fa837b0fc61894117822d0be219f430e88730c75187620c837b02ae0fcc28084db0c3a1c1233ec22f034219f43c842bd857a18223e5c3790f950af626880a505791ede1dd841107f1029605286128aa70dec2a940a58c160db405286048f330c9c24e84a10a0a23ac1fc476d8c12197419645878b0e1822052c0a509591da631688bd0cc512b630088bd0c210b6e300816191ca12b2052c0a505b60cfc0a3816103c20244304860f06f60c143b4822f0e1203843c8855d01020ca2384c7090c111da6182837b0ed2036407083290a0e11b431d476986f60e742c3804d04d11c261bd84290735161e1bd85050a0e09a416884db09ba11b42c381a285b70584052820705b601a41a1808b09a207dc112829b0db210a418d46d9860612743cc83388dab140c25d84690d550b6e16d8342814b0db40524553900e0d8c36940a5814a182a255c26504ce068425540a5814a154a369c7610d93097c1cd467d8aba0202335c5a10ab60202052c0a50c0910be41083f1094d02963058613014a022c03b842e814b02943054647808612aa052c6130bfe02940b080910c8d1996448865d8c1e192e14786068c8f0d0c14f863f83c218242fa863f0c66187c30b463f86f61f8c0f08625085217c2312c37b0dba141c26d84dd08da18fc13482d10c4a067c14787968c7f0364070863b8a9a157c040462584d20b441ce81a10a5917c6117837b0fc60e6c04080e10aba1e42052c0a502c213440cac1f9032a07da16dc16105b502960528161067e0b6e14d82da884f180430384270c1915860fd8191842e050e0c88142885f18241bd87e282c305841b6c075119907d609f84cf03ea12743b481f883eb04fc26786dd044a07d20b0c36d103a081c09f8343005210bc0d9816086db0db4325865307de078404886250c8e0cfc324837b0bea1f8c14985a70b5a158404080bb018217c431d462586da192c30c8629053e108c213864d0686133c476461d8ac202021b6c36d0c1516c6038853486db0fbc0f0809106da0a7c19f861d0c6e18b41bd85f50fc60a4c2d385ad0ac218942d8863b87360b441ae85a08c4b136c36e822f010118761b6833f053e0fbc0f080910c3e184c30bc6170c3a182230fc8e50c2617fc304837b0bea1f8c14985a70b5a15842d8839b05a20d6c1ae85a10f6a136c30685cb1042107c1de843d07b518761bd85f50fc60a4c36480808c2f08bc41b45f586f621222f8c4db0db917561bd86dd11221cbc1cc84db09ba0a4c16788308b630364040436d86da154e30088e50c2612b6403861086db133c1b6860089330b843da4493821a14d21b7c53b0f22067c13442e18f020b841b7442986b6237a1b6c3430c0e17fc21184270c1a0f24257830b0f021ed4170836c884f044c13e83dd08061b4c1de83bf0ed9100e13e87730e490e9e06c839a872714ac2a9436f85121e02197c8af0f2e140216dc30d011a019c37c8892857b0c3404688e700cd07ce0f984b50c1d07ce1d381f3057a23e41a842bd874e07cc47c82da83e712e40f984b1074e0d4419785f1084e185c15e836f0c7e1894335864286df12e41d381f3065e17c42138617072610a41e4836f10a208fc2eb4393897207cc20183930c81100e25c81f30c4a18fc25883a706a20cbc2f884270c2e0af431d867d0c850e4e25c81f30c4a22e421386170c860f2421485b083e70b6c1d3832f072604fc2018245040607cc04585ea88070e4c16d84030116187447444038c4a0cbc2568625065e12642fd439385b61894213832f096217b4311861f0726186410286d88727087c24942db874e093c19784b70baa17d215ec33f052e00a421782bd08060afc16d82cb07261c2230ec24f074d175625b842710fe1872213c7b70baa12dc21382050c12) (q (ReplayFast.packedGroup 6 0xd0c281850508ce0dfc2a6859304460d8c3d2844d113612321a1c4d508060d842b842cf8bde18d406f84d506c6201c3d2844d10320e7c3b482eb059e06cc2488437086618ac1a1863083ef07dc1ea42cf8bde037c31a839f05d60f8c369844d09aa185410a82cf044a08ac31384d10ed60ee4207879d09210b3e1cf82d309ea140c45a86d50c7102be1b3874a809b182c21484fd015e137c0ea80df07360dec1cf822f04560b3c023804d013e09ac2ac8084859f037c1cd837b073e08b4117822b0f22153401c873d0aba164c2be808504461cac04f826b10ba1a0429b814b058a0b3c0b38319094a128408345378a7e16fc340801b05e5100e06f839f03ee13d4134826707be140c0bf87c487bf12742c38570815f10a405743c58b22164c2ae85350a7202140e283c4815f13f405783df028e13d406f839f03ee1f2c2a282cf08060c621efc4fd01be02bc0ea839f05da0bc40fb814709be099c2cd8268815f13f406f8537015e10a41ef459b8ae21f3c34043df8c3609a40ce87cb03ee0e7c27a82eb0a8a0b3c1698319093a128428183df08ce188422d8431091502be27e80df0a6e099c0ea842909be0e7c17681f7015e140c2b8c4db09ba088c2cb87548a8b0bcc2de85bb0b42151c26d87f88a6f075427e842901be09a40d0819f0d22137c0fb87c484af095c18c44fd80aa17aa0edc21303b50fa629f86ab0b7e0fa20eac1d50c09008618f839f0142011c3e182a705e600842a285be86df21cc04f42e185c213ba0eac1d500aa13f41b785f70cd201bc0e984d50f1212940e1835f06ca075c38f88b7001e0f5c2e7852b0b6615ac21e811b0a061fdc3c8436f8a6e01bc1b783610e8514de45e85fa89fb07544724403893a0f56057850283ab0754305436f81be1d44348878b0e261dd4135822b029a100c1ea41d580aa0dbc2f580df0ea21dd403787cb09fa0d6c1b087b50c1a075411581c110b21a1413486fd095a03e40bd874889fb1dd403b806f01be1d440fb87830eee0e7c1cd8739063e001c181849d008e0a9c1ba86090c0e1a8c37584bb0c1d0f5625281c30e3e00242c7852b0ab6167c14382a705420e742fa879483ab037c03787750ea2100c25681d5021e15c411787a70e3e14dc1ea887309fa129a2b8c06f03aa043c25680df0eea1d4437e8537093a22243d3453791ba1c7c01083d50a86129c26d85a0880712940e188dd0e3e0a142c785430ab6008401987a910e50dbe02a85eb01be1d4400b842901be07dc3c1810b06dd0fae26e83790a090f8616a83e087c713741bc86c90a090ee6112825d101905860058160826304c41b943a7803221aa0b0c26504ce086c024817b11a9015602a86128263169c14940558c1604c402a816106ab0d5435e860086ab08343004131826218121a1c41d080504c609886e300a904c60988600837b08ac1bd81bd108d07de1bf83a6815f09a41cf817f015d04c630e8859026218240dec22b06f607dc1f185a30bea141c070828f030a0d52098c3210c3a01540488343077210a41158859037a205404183eb0abe04c42a684f581c209a4026839e877301c41dc8684895b01c441744998d721af431443e384560dec1f185f50a0e1bc41f981ea88cb083435343eb8a7a14dc2c7855f010600dc01988150fb6136c38243b9822e18321a1c859037a07040a383d108ca0d0c07c83b903a620e40388083023615c42af43b9839e13d41ad8815063e020c0078702868721640de822b0382051c0ea807109ea0d6c40a80830ab6157c2c781310a9a038413480af073d015602a860a814b08ac20c846d01490b0620d828f101d07de1bd822b1046127c24e84db09ba07ac2d183270a0e0e740c283f303eb11c43cb85e305de14fa0cac12f08320fec2a8828d1085058e09783ea828314bc1ee405580aa1812057c04d0d0101560b180910c3a08ac2ff805502c212b430883630e2a1d8430481f506ea183c14b8607084617542f840558c3a0154304837b068501560b1861d0bfe02bc1158091064207d430784cd00aa183420f814106ea0a5c303827d0771050620f822b1046126c16d842905810156048861d0bfe0c840fa860f00aa0502057c22b012218041d081bd0c1e01dc057829f032a07dc3044343845614143788507093a136c26e81eb11be06141ad839907360c6416783430ea90b6e08a82da8283050424c440d82ae1f4c00f4297852e166c03b840c8c3f034c0d08268881b13340f481ed024e127c378850306ea119c20641958b360654363416382c6182a1dcc8df06b60c6418f830300d20ee20b1c60502c617fa1a1c0d91195058e02a834302c2024430186010c2208ac1b185530c120cfc303842302c6175430785f18e2e18321a1c61d045602441a18609067e1874048860708460294307833f0c3e02443038423039212642f8860c8c3f187411580910c3e0d0e1908343053e07da30fc61d0c120cfc30080af84560e84057860e8c3b0154301461791b20a4a2f8c4290bab100c392810d022a14dc2abc55700e5161e167831883ef07dc1f143e185b20f82236c12f0832229446488bb0c790ee625781dd077204241ee40a5845604bc34d88a5119219e40e280c308da020c2ad855f014a163a15ec049057910d62d9800b0aaa01ca1f1c5f50dba0a4c26d84dd0baa169c1b085a086ab208c28384db0cf5) (ReplayFast.packedGroup 6 0x196c1998670814b116c4674081821e0e5c25982ce806f0be421b848a806b183408786ef010202b401a85eb021e18440528037083a181c2ff821f052d00de052821f09aa12cc1cb8503026600dc30385ff052f18040148437041a1b32099c4d509660f8c10f83bb08d204cc2ff8607068210dc0148367113e0a3413d83f90d8a049c08481b302bd04ce13e84130e360a0427282f0814b18441cb8132806b043c2f586ef0c0618441cb84b3083e029401b860706821d841ba860f052e18241cb84b3083e029401b86070ec20dd426a850307c60c141c18035089e0ef423584e705b6129c1ad882b0b06187c39e40378966135428183e30ec209f437d82810966140c01a803685030d7c3fd403587020e0c29c88110f2e159c01a8268814b12cc0524037850200dc3cb40ad815a06b6377810e815b02040878397015a19b40d681cc815b02040878397039a02b430884b309aa087c167c50304ca099c0bf80490f36068c1a980e4815b184420f821f015a1d920e6c5290c0106b610f813389aa12cc1ef82ce81030204112810f0686148427b4113843e1802040c081021f12cc02640818c1a096c2fd810f0bf602042f5822b0c06184411283d50c02044c20f85fe822708941ea87650bfe02b608981ad01590206306825b0bf60204087c8e50c01020611586030bf617ac30884b3044a186c116822f0456135444186ff0eca0f8c1af8601021e0c1409981cd0b42169c2ad829301020caa0e6c30504fa1c9c038852f094e07341ee413389660c141dd84a703861d542a9853d00e20b6c099410f896613541cb810f050316843d9832e815b044c056410f8c360fbc087865509a21c840458560821f0eec38d82810226043c2ce461b8822107c20e865910fe186a2fdc22b0bef14a430145f586ca17622f8c3d71025120e1bd848285a30b44446839c8bc709343ce434d8dfe1d9416c834d0c71177e25d86808bab12ac25345cf80fa173a0eac1f303a901ae085806a8b9f218c3a0430986120ca22d1c22d045e168c13543d58682081c014872105a60f521fac28f06c213fc1fa43a7802a0e9a2dec7850c11168e32381588b3711441ec444988920f3a2c4c11f03b9073e1b9809f0036005c3744161839e05820cac4c30329161e20e87a282c7130c0b142558996095224bc5230d7502be26a80ae852f12fc14b446d897a11b2160c4c10581105624b86d882c710540b14579897a17d20dfc51d037d0d8626083608aef132c257457181de228a205c1f30815086e0f9821a810b13440424519899614622afc4cb0db50d0e1b583690ba5023e047803e86670d0c46d83328aa713fc21e866b0ded0b3e26a8503009a0e5c167826502fe177a167c4d50ec2140c132826707060b3a099c30503a6075c25181c307ee04cc3de831c8a971ebc3d686b08a0b01dc1b940af89b6137424e80ae87bf0f7c28243e386ca0f8a2a2c4d10e3114a61b685ea83ef03540fb44fd86d20b2a255c7f710061cf42a580fd0202055221ac0d50fd104e63f38138884f006c0ab4403801e173a1efc80304ce02fc25541ad862e075a013c437035a009c01f43d5853a0d9a144c2f5051100d601a80e487970bac15c43c585060c621b3c4370d6d0d8618288708687109c20b828f09fe2102199c427082e0a3c27f83fa85a7133c39d42cf809205fc34041f781b61cf20dec8e303d10136305825b09f2075430084f904b6075402682cf06860ccc1e281bd01be099c21481f6837b037c084826704d21f2c1e5806900da077c16981bd03ee0d8418985710a0a0dfc2cd86fd06ce027a0fbc1f707be0e7a1e5c0df04d2028437e83cb06c215c4282837f0b350f2e3a581f6878b01341a183330212077403480df107e20ea1a1c04d044a042410c805f03b90b4e32181ff0c450b3e12d84f903aa18041b184d50666037c16781f706c6135406f85050f1a140c41d84f5073e10f40cf82d30d550b3e19982cf009a04241158343077317fc1aec1ff0c050d0e0ee8069045e08b411585530d3a22ac395433389f2096c27e42f1886a0c7a167c04d055304240ec404d89f2096c02642a78dc217fa0c7c12508ba1a5c245817302d60f2a09bc06d0f81023622e8490810b0c340468332809b01540ea804d0a520b3c1a185eb0c220d8c26a80df045a08bc1158147100e1e94369855309fe02141b18544810b037c1cf82d305d61f2c226822d045e08ac2ec843b087e1104153804705e2028404f806d010a156c2af858910ba15e42d5828705220c642528107026e0fbc1fa840f031d0a9e06f822d045e08ac3c885470e7a15742bb85bb010a0bcc04f872b054e0aa4151885d06320fd42528137020d0d0e0a385eb01be0ee406f81470806099c1b0835d06861b74282826906fe166c02280a1013e01b41898367878a088a167c05503aa013429482cf06ce0f542f545598036108c0ac43d587aa17fa2a2c7cb073e1514228844f008e16cc470809e87ab0f54308454586c613543e583e30d6214de22784e687c7114427343d586c6135406f822b044a201c3d2825d10320e7c16983d5002e21b434e815102b201dc03481270832107c1f186a50c810f8e0fd84cf09a219821eac22d045e08ac3c8853f0aba16fc04288a705e50d9e02a81d5009a14a42f580df06ce188c1dcc4d506c607da1b3c83b033e06840ce869101be)))) (q (q (ReplayFast.packedGroup 6 0x212028c0510e5a01a404b848109d61bb427684d7058e16cc10b85850a6a059404281a307ae052c469409780d20c5c2ff814d029e0504042c6a50cbe19bc3fa858d0ccd01460348051010a0d941418480810b01a439681470346160402888830b4101ee28d858c80a31a944618640809b0134034802704b60244135870f03c21a040a381da809b013410085fe809b01a42c440378c26182c30788f90c11009e0d68611004e12cc01b826701aa099402484d50eca1bfc281835f06ca05fc21e86b0806f08bc1168051006e06b4013863500de1c4c3c586f30386003c042868d086a09ac0228750806f009c25986ff0eca0d941af84d500a208b4117804d072e00dc06d807b0d6210d42a6843f087a172428087bb060a1afc2538601010b100c389403780a200dc03dc06f0c010146028822b1186180a02dc11f06ba077a028c1ad00a21844013876506ca0d7c37f84d5039201ec0368099062617fc130822d086a07dc2c584b300b6114c21f8535094e040407e815080f712cc02681ad00a21844013876506ca0d7c37f84d500f608b411781c9072e1ac42a68039110610fc21e85c90a021eec18286bf094e17fc11684350ebe021438e809d00120a1a042c22d086a1d7c117822b012e12ac0e3842300020a1a028c02700a201ee3fb85fe80a3009c259804d035a09ac02886110dfe1d94189831706ca0d7c26a806d045a08bc1cb86810a9a151c2e485d100f6027c0a6814b029e0504229843f087a14041fb81cf070901ee03481c9012a016c352860c80b708bc11584b3083e14bc2ea4051835a184401bc0270eca0d9425986ff04d60284022822d045e01341cb80af0d021e4409b8723029a052c3af881f0d62220c21f84410d1a0a1c2848106804f12cc02686ef004d00ae18b84a707a6139a013c611004e115c23182cb016e115c23182cb089a1e341ad84b3043208943b08375061e0d62013c611026600ac2ff811f036605dc0b9816b02da009c05a80b7007e00bc16540278bfe06cc099811f02e605b40b5817709661354052860d009a096c01382f5005e00fc0ee806900ba0144112850308ce00dc2458607081e063a028c0b90bfe06cc26a84b3054e0ee411588230a060dd423380d10916034c21682690142183c02285de804f047c27c8031059600ec1878219044a09643b081ff06ea009c0ef83590c0e01a4398402b8966184426a80a50c1a0f8c0268091083e1ffc0158063016a02dc030879d04f609f430382f900a205dc0ba810902d605b401f82cb00820ba41ad84e7089e0f4c03d87610a060dd4233881305ba122c2de83ab074a10ac02d80a30661014617c879d0c2212cc12d805105ce00bc07b803f02d6085c112824b03321d84301848b06ea10ac1d7860f067611b4304405185f2184426a84b300620b2c1b885d30082014421d83cd044a183c3b084bb06ea16f419d83ae805712cc052860d083e1ffc26a83e3009a06a417a802b00c209ec13e82e90c0e0d6c273844f07ae0f4c03d87610a060dd4233881302421f440ce81a1075212342de842b074a0c34042860f0c06232403486ae80f712cc26a83e3083e1ffc030825d00f605640a98315002e129c3c881010a690186140852f07ba21841ec402b812204cc052860d035212cc02682f5083e1ffc0a384d507c60b8c017802b02de01a4030805d00f61d8428180ad06ea119c09c860f04fa181c21586eb091620b415d84870c121e741d6828d01a209342e7860280f7170c20f87ff045608bc116825f013601ec45541a9913a12cc052860d083e1ffc26a83e305960d2c10c82250ec2140c1ba830f0a5e04e41ac827d06b6139c22783d70b66204c29a81210f2e04ac3e883f9034220020c8c0450d01063e13e880b09ca0c7a03dc41f0e7201ec27287d682df08740b781dc82730a0437d852f0b66124c1ee41338966013437781130c2102b625984d50a061d8425d846902410296056811301490486259804d072e170c3d7854d0a9617241b287390f7502960528610815b02b4259804d09f204942ff843303661cfc0c782f9051102b60a384b3009a13e412d809108ba1c5c09286a50efe01a410980ad05f210c40c784a90e7e06dc0d4827b0d7e182404785e30ac102b625986a500d2029438b860f083207241e886110c0e135400d87230976097c13181f70a0615640ab87e70ada0fcc08e827f0559020601a8081014b029408740818c2204cc14b8121045604cc05684d5010217ac01a810f0eca0d7c1b286ff0272180c11284b309aa182404584d103f60b3c2128190859f0cf4042844d06ea0e3c28084670f3a0e8a09cc607084612cc182803507a2043c1cb85d9087e129c1fa81c3027206843c885b10a6504e6116822f045609ac2d18647022215d409c4133810217fa056c10f0bd602b4099429789aa12cc087839707bd04ce259876506b61d84133837501a6160a056c0ad024308ac2fb8600815b17ac087803509aa1d941ad835f06ca1bfc056822b06821354304860309660f4404584d10bb210f428083750ced02b604085ff060a12cc117822b0bd600d41e8810f0bb2154c21f8501094e0dd42c180d304d606843c888c10a65020630880ad09aa051c04040ad821e17ac11580ad006a180c11286ff089a081c21981210a6212a401185b8815b08942598643040e1c841ea82d30cc6) (q (ReplayFast.packedGroup 6 0x101c30741438792183a0a0c3ef053904e61f7829a82671094307412187de134a04bc35f012d045e05d8266808b054c022815482270d6c450410780361eaa06ec0dd06dd040e2a4800f07b102060018080817b083c05e827303721b0a080c41f0e8a1b3c2e340fd81121b9c42840f78472085a06fc0710de6003c0eb40db801216ca06ac33f0ecd02fe10780bc813301e404d8099017e19d2036c06d0e51009e1f1827d00c1005621184b7025e0a3c160802706ee0fec1be83c3078222ec0c387530d621cf4176858f002a0aba05ec27904e203bc36140b983de07ac0608082816b11e444740af80fa0c1419583ed03de1d04094812f025a03143748293002e217c2d340ad8836109a052c4fb094d01ae129806b0a1e033410c40a1825e23240b181ef030e2192047c1d50ca5021602f821880f7135c29b405b89aa12cc3b08503069a0992028c37b065900de01b83810d0500de1828617064d00ce194832700fe1ba2018c0f110a20152013c4b7051e105c1fc4009822e205a001c0510bca00cc12d88e50c22180400184cb049e086446180a50c1621a41ba852708f2018c2b040038c02000c0a3811f00121e1c30588c7011d000e30184b90066000c12d8091042617fc3bf87b10c1a107c3ff80ad038a009c06a826310d607c2013c7b104d2067c3a481bc8013180408f88c70066180c02d80d30006009c12d8601023e051c30184b9036600c40f481ed013a049c252801106360c740af84e50012103c21980af0c1900c628d83970c06024403e8609006e13241c6808500f6181c0188417089a1174405860c80b7180408f88c7000609a40a383970972009c050809b0dfa01e403e80370d0205fc0bd88bb03d6016c25285a7063a002441540af838a04643cf40ad80061ec423f408f86c60c7c0508009004101ee12882170326144a032c065095d00ce019805080d700fc129888a8067000c05a80330a2e1164035851709e501ae1b584fc8067184403d806b015e00cc317406b817a01ec035808f00de1e2c24f87130de613a408483d7089a1cd4306408f8a36000c04782f9117e1de2047c00304ce18ac28d809101a623e41a382990c5a1d6c318827d0e5e0d6c35f83b101260dd43f1406b80d61804037829f0f120d943c5849f03861c4c37984e9001e0f5c2d240858a360be41c6845480d70214048806b06420d1c28d80030f12099c1ad80d307620edc1c582f510520b2a035c1f3000601ac33086550f16099420b84a30386099c37a80d501b6220413f868c80d7000c13380d50006099c06d80d304ca0e3428d829b09961e241ad868f07660bd40358179011e0ce4185887708ee0b2a035c53b00d61a02042c51b000618ac31984b5082e099c13280d1110202b400d80b90c5a0e3404240d18e5a126c1dd83c109d617d427440858006099c06d80d5082e12d412d8091015a1cf40a3821501a21c7442e83c3025602141fb40d180ee157a05ec07b0c020cdc30140b981a60c14260828f06c20cac157837501260bac39c835b076502b6001826704ca035406d868080f701ec057860b014b132c0528147049e086403185610a36093c26586ca80f701ec056864300fa000c3f1874103d2099c13281c502f6035406d80df0b8207da056c07b0006009c13382650e5a035406d80df0c0601f41f681e9070e05ec0d3407b80f61844301844d000612e413382650e5a13b427480d501b60d9424f84d703d605ec358407b80f602b4001851b016b1e1c13340af80061a42056c2510006096c048826704ca034c0ce86090f0e00c6264838d0a1623e423b8145015a0b2c3f883cf0efe04941098177086600c4027815e815b0bd424883b3076a0b9c19d867e80f7000c304826700f61e1a001c0510bca000c30840a5918617fa04bc3070635014601386128067226430540038066087c037809703c2009c0e98763093e070c1b2871301321bcc274800f07ae163c001852b0b3215cc2cf8237050e060c0be80510235026605e87d4806700cc30040978066044c3018033066e180202dc3fd07ee0a94148404d896e2122019c0270c2608940198219009a097c04b86030996219c1ba852708f2017c031805b0ac1025e0268363072e00cc12f8091012e12c426484c70c120d1414e830500fa1cbc13d832b013e0e7c32e80110795025e1148227044a00cc10b816b009a0e5c26f82c904320d8c12f805f016a02dc2e986a5007e0b3401780410a7e16fc433839f06ea0bac289850f090a0bcc174829f051501360138613044a085c10c804d0c06182c265806300ca025a042c4670a4d01361128033042e086412f802703c2089c114860b02d601ec3048351060a01f405a803f008215342e487e3070e0a040268009013d01362a6853b0e7a172429a882b070e013426c84a68067009c30982250066085c10c808500c601943c386030996025e2af851903fe050c04b851b0a19025e1ff8576810b00cc06f80db01aa089401382270e5a02142e683ec810b1e1c03d860880a3108c213404d892a040c0f74033806605f4135403380661f540198027009a170c387804d028e00cc12d809103c209ac10981a10136028409b803903ce078c0a687490afa1dfc306888302ce234a026c03304d606440504033844a01340198229018203140368069004e09ac3f1809f10ce01441b284810506) (ReplayFast.packedGroup 6 0x4bc34d84ff00fe12841f883268057051c0e08001097200e430685cb083e1d1c0288305095a00ac30880bf00ca023c02d83e10789023e09483bf014a07aa02dc4b900b600da032c4db1035016e13e85870d9e1cba015c41f09aa0f8c015806080a30244025c0350c0900e6233800100721844025860511ca08ac02d404b8002119c2048001028604cc22e8487046e08741f2403987a21f8402a8133038e08dc24340018066184402584d510420d8c0008231046608ac1bd84b90f1a0e6c01c8399087a038c176807d06121ac2026c07b0f1a00e422883e880971354000823104660dec25c830506c6073c2bc842f009a00e43744033800208ac112837b01ba00cc025805100ca080c30a40658d661af2028c37b0002089411580dd0066012c0288203093101461bd8001044a08ac06e8033011e012e2f985ed0a4606ec13a80d302260e6a01cc04b073500ce0328001046208cc1bd8051084603fc2a38039006616ec2f0849d104211c416282f308520e6207fc051084612e4032800104560dec166887301fe208424e84dd09b60ca419381e7052605442d38109026a168207fc4b906f621cc16680510846107c2078001039e019423384fb024e05441828327094e0a4c07f8443078e169a09ac2ef07320d6c09a4127824e079c41e8144826b103c2308135083e2284326413582860f9a028c37b09720374032800100a20b3c0f387e280a30dec11882330456151c2bf8051060a0ca419381e7034a055c15180e30739014611982310a8e15fc2a0822b0dd201440f381a5081904862a387ec81bb01940008231046608ac1bd84b900fa073c194832d01ba07bc24e828d0dd2151c09388210afe119c0a2840f0242006c435871d00160562090c37b00fa12e4196828d0002073c0f7812700ca0ca424e882108ce0514118823301ba00e42f0857b094204d407c840f08e210f41ed813302de1882032c00106f612e4032807d039e0ca419681ef093a0fcc410406580020dec25c8065025e1064090807f039f12940f1832880ff01fc0f7412186f61284169832680ff0c8c1594065860a13e40f0832102420004115822506f612e43f1857903c6079c16982b3082201fc0e781f500ca119409185f280ff0b5403f8523011e1aec2fc42d580aa1aec32642d389360fc441041cf8bde1854047862880cb086410b81cf00c907d630c807f892e188200ec6e30bd50006241837b097219d436e85070de201fc24e84dd09b6119c0f58327024e061414683f3028a07d4207839905a6151c01c8033108a15042bd82d505620e9c00e800102690b4e1bd84b90dba137428384db0cea01fc37881eb030a127419383f303ea0e640938467051a051420782d910e60b4a025c04b07310b661bd86dd0a0e127426d8327052616a42ee847085a70ac416a8796859f0dec1a782cd86f60af2164c22b022d080e02a868883ef068441341db840604fc0fb418180fa01e429d87490b52076a0b3c82b03d604a42c7410580f60b2422882c70b661a0c2be82cd020a04a40b3818103d50b3629a852f021a07142b142c980f61f5c273849b07b20b6c1418682841f083c011840b043601dc0938571088a056a0cbc1150d15035620481968193035404580310191036e39684eb090213b437684d705ae036c0e842659072215c29d819f044e099215dc243091d06ae104827104e603b40d5423d844a08f436185030486119c15d42c1825e106403e855085771e7424642af81da03d401f42ad846e0afa0acc1a502b10a9e16c82a6838f07b40e342a7887a1762143c357050d0a6620480f501da0a62152c5ab0b910a760bc88f483f7087412e40e981d207ea0f2c4a303ca0fe2120c24105710a6e1218248853300fc0d7817b091d0a5e12380f304b9028626180a0837f12fc0df4033898a00ca147c25b1011081612d88d6820f106c08340e9840a03a2028c4bd00a100c601e803080ab148c02a4289872e0c02143c397072909fe1cb82c884f30ed4305426b8766182a12ec3b70c1503c6078860a81eb03d430540eb81d6182a076c0ed0c1509661b4860a81e703cc3054251867a182a125c33b0c15091e1a0860a84870bfc305424185f6182a11bc2f90c1508be1c8860a845b0e2c3054229871a182a10ec2f50c1508561b5860a8427146c30541ed8a42182a087c51f0c1502fe292860a80ab14542908054811f148c0dd80be80ab07cc02a808f03da043c2fe41ed8006023a06dc0db0bb106fe281850104621e1209bc2530a25009e09b802681df06d4105851d01dd069e08f8736810f081c0434117838207cc43781d3022e07b2043c0870abd03be0df827101de09220c7c247031e06bc0d341ff828612ba074c1ff01d206ba100c24f0e41016622f850d00b2094a0ffc1fb04e2090442841fb840a090a0fbc165112d05860b5803e822f045c0b0418b849e070a063c2730316031c38641f186c613b20edc2910f9107561bf879b0735073e1f78448816b02d430741c785c2183a051c3ef0145070e1f78560837b0f3430741b985fa183a0d4c7170c1d069e2d7860e834721ec30741998da2183a0c9c87d0c1d06463c0860e831f21d430741838efa183a09ec13d0c1d05ee23d860e827f04fc3074179898e183a0bac4cd0c1d05be216860e82db0fbc21c4165899e183a0afc42b0c1d053e1f7876e828b))) (q (ReplayFast.packedGroup 6 0x144411485eb00fa1822002c0490032001412884b900ce065424d837504521404309400580320124097841909720784023884b00aa00140198163044a195c32682471152084c2a880770432085c0b58051017a08bc02f864f015500160238019009200441238004802312e420c812f1096181a002c0470022050400c823708620adc13d812f08320c14033831d000a0c6414083650e9d0156023805502820064024812f083212e404983d10812023403c86b5048e08dc05f82b706b609ec397409380aa02340b18630808f01543168047009201d6092807503b9023620c8049003219e4112820b006d0156008805500320124048812f09720e8403382250786023410f864901e61024350408d83820744088883480ab023400c812f083212e4204821308ea019c1fd849b064a140402a8652811b0e8411280670032012402a860501e61a8202ac21f01a100460a08019009204bc20c84b900aa198c425865b048e08dc0b1866d08620afc04c80110ca2055c049808c81331024182884b0cb6091c11b80bf08620d6c12b40938032084c019822b0ce501e6316884b0c55015600c81ed0d11011e0b1865e8067106433c4019825e106425c855100ce0fec33c80c1078600cc1138019002a0c9402381a104c2151c16840478fa6055c29a88730a75006620c86790066019c1e184a3025e154406084b907f6058c0248091008e089c11580c1025e106425c8019014a097c3e9853504c9011e113822b025e011c13080b302a61f4c2b6811c808f04bc00cc07903ee011c00c8055054a0a4202ac389073900ce07580670946106433c812f0aa20304024845d0132042404984970d76015401986288133054c022817d0241024e049860500921c4430040938c2203ac22e80490c0a06d40b9816b10a20a3a019c4f1012204bc20c84b900ea077408487b9008a00cc1188079813214ea024c5eb058217ac07583d1025e106425c855100ce0fec33c83c3083204bc04a817d00f2012414885a70b5a163c29f8013000a1ff2024c17d00f204bc20c81070092024c09082610e4501260248723000a14ac2b5806f023903b62d385ad0b1e14fc002869c81d7058c3064095815a1f4c4194093812a024c002880502fa1d22073c5230d11021611c80850f8d038e11b815f0531038626580b481bb1004165407f897201fa06cc283080a0f8a046c19d011902f611b80bc81ab034c028826708fa1f72067c45f0576094a065c1790a3a063a064c07d10ba04c2063c175089502fe11b8296817b014413c40738e721cbc0068072809b12cc1b1809d06f222bc0264061884209f43ff8061063100b615a802c81670364070873c80b305e402c405386c60634084888500a61b7a058c37504d502a620f84b9025e058c36b82910b4e059c2c7882b030e04340f78045030102961318261022d027e11b848c806b000c01a409d80f6139c22887548133157405c408b89ae13642d940618942002e2cd8060800b00140058154810f0d941dd82db00c101fe18a800d07a6138c2538073038a0e4a033c4b908321aa202dc3650f7d00f621187cc806f1024139805b04e100961828247007a009401b869901650196063827080b703b40d740578426068a029c27b0ee100fe20482af04ed00a621b8028806f00fc32780f1048202c41468504806316842e240298052091c1564023840e1824011833f006204e409f87328063182402b803700ea01a404584d100ca0ce41ba822500a600c4033807f00b61bc40e9407f810218da033c2010c11019618686088047015c011860901a6014c01887f28047015c304808b040e02c401480230a8a04ec09f803f019e04e43c940578e421822029c0fd0c0900de103805304a2022c18680671126032c2af82868063015c01b84d1011603f4103862903e61c842af889503f209341128653027e00fc0118031019202a4058813900d2094420a874d063610a432840378116081c048803708ca00d42af8612806f180410f82070116157c30086110c26015401b405b810e184a028c0f101d600fa021c36301b500de0018036801f090c3614001805617ac03e80010c02102c1198231038201f425c83050e3e01bc1b98685013a026c00781490542010c3514001805617ac001802b0bd61814028861109aa072400084b900b613a43c682210b22164c2ca856900fe1834032808f834e17fa03fc60500fa1a9409180690bfe027404d8099002e039a032c07d0972107c3eb8065022a14d2032c3db07c212841de853907020ca202dc07d0c0a13542268409047a06d40d582750bfe034c04d809f00d2005c00d86a50c0e183411b8451089e123423381be80a300040288605017e0b9427884f304b21f7a028c02b000617aa015c02b0c02024402886050456016c10685ff08da06a401a405b81221dfc01a4051800200ac300820b009703cc06a4039915a1d52015c001005617fc01c804b0c0a2394164404b81e606c42eb8225041e1b0a01cc02b0bfe02440008055007203cc05e40398c0a015401bc6bb006900ae01c821b02520e8401586110122015401b88a109de012a01bc305000212e41ad821504b21ce418c82cb00e209ec21d81910c1a09f41418036807300ac3088001044a08ac30280f3017e1a82015c02b000212e426a850304561814079828e8057070425c802b0832) (q (ReplayFast.packedGroup 6 0x111c2f581ff00de18342e58100801700043018005035a184c1278192801300043018009010a1812004c0010c06000c294400180020f442f28613006a039c3024001800a18340a185e50c2600040638608800b00240088605000a1844001801d04061802004c0110c0a001430880030012180c2f582030059002600886050bfe0024002861100160e8434d849f001a067c0d085e504461a24309854f0fb607b2006c12f08321f4c0ab869b105615942ad85431192000c13486fd0176039400f80150105002e0088605000a184411585e50c25002600886050102184c00285e50c2100160088605000617ac25a800b000a087c04081f10c2613b42748365093e022c0e8810b0bfe002430184cb040e2254011825500a2004c01d8024801300140088605043e002c274849f03a213b41b2808b001215bc08581d300e2046c07c85ff0aba12d40f880030bd602e41908013028200a2002c00b0022181400185eb096a18040028363005a180c3d2849d09b2221418c8069001a1a943068411109e083408285fe800b004430280030bd6001430480170c0600ac30986010282006c10685ff006201d430640318832002c1dd841307b2040c3eb860704f60a0c01884d909ae1a0a018c0110c0a000c2f582470016139c1ad8213046e097405382b88037002c300877f0c1a0aa42a440178022181400181cc802700443028081001612d4303864b06c20dcc27684e90e5a030c1b284d70061001630080110c0a000c2fb80110c0a000c2f582510026001437185fe80270dd411488250c2500160028467083212d403c822504561914309400b8022181400185eb0026087c30086e30bfe01d4306800b005a180a005c41909ca12d41dd82db020a002c03f80968027004c00b80db0c01005e00980110c0a000c0e484eb0902136426b834905ae14e400685568027004c30180110c0a0204309824f09960d8c1ad80030bd6084c3c780d50a1e005c00d402d86da1802009c4e106be0d940088605000617ac00985ff06aa12d406f81c10d0e1d3c34f401386be020420c8005054e0d941af843d0b42176c04385f108e5004612d80e70c220044300801309aa00b410481fd041617fc30185eb083200140008469006600e4275872d054e0124046403984b6039c3088011002600b430081fd0c06082c2f582090bfe001423480330002135427282210b26165c2db803905860a04229827d011900e604e85390c1a016c03486a4806713543c684e906ca0d7c01c402d806600b40738611002613543d2804a806700b407386110026135400886010bd600f430180010f1a00cc25a84110776152420983d9020602341888119038a129a01ec239005a039c308801309aa1e9401b402d8022180401680338efe1832016c02d0bd61134073861100260044300825b096a10441dd844f08a206d4019875703be17fc08487ff0e36181c02a803d044a00dc13780d30f9500f626a850307d6119c204809e806717ac073861108220eec008860104b601a404b80330212047c03680550bfd00ce0ec8600805b004444386008027004c2f58613002203bc3004013807a184c00886010026180c12287e50dca14740324013802617fc07386110c2600cc0f08091007a0d8c00886010366047c3ab80690e720c6c442860906061134264817302ee053c0ad815d00ba028c027802d0669004e3098013006500f630980330022180410481fd041617fc30180130bd500ce08781b511621dec0b582ae803708b416540118022051c0738611040a034c01985eb0036001c157401b8022039c3088205006617ac03780d3013601dc0d9823b02d61b0430186850212006c0b9403381ce0064308401181ce18440088033007a17ac462808901e6182406983630d5900f6037803301ce18442ff803d051e034c04d807703861344373860910a60aba019c0e70c2200442ff803d0392180c00283a109fe0a3c06980190422219c01b40118bfe00f4073861104b6184c0208603000a11d41d084670066030411a80190bd60044037869c8083132c031403d844a08e41d086028037115c23182cb016e086200cc28f10a205ac11d8216802f08740fd826b048e09441ba86070c1202041b080e10c25004e01e86130a3a004c22f81790e15004e0da86130a3a096c00c80170026011200bc467025e051c14f801b015a05b406b817f0242123c16f80410511004e25c8419003206d4309851d008e0724233812f04b6004c34d81ef044a03040c382750a2208d40698375002d004e09784a3038a0fe400980d702ae05fc0768121052201f44364013825e128c1fc81c5094a004c0a687eb012a01f419488c9018a0282022c419025e12e44098155008a054c00981a50302216c2c0404783c2051c0488211008d00f6309845d013214740da80a5003210640978467091a122417584310c0e006c01e82b1021209ec0cd870a814b04cc0c1409980061812049c2390d41023620f80a9025e065a031c21900c6062a036c28500d901e634d88c900ee179c0f2406781e6022202fc05f11661b7a02fc3630ee61b7a02ac4b508321684341858102560fdc022815310260692024c06104fa021a010c07d015e0dcc0e282930192169c3ae80130b1d001e037818d06c61d440038020808f08fc1384033830a061c10d4017802e0af44024011821e) (ReplayFast.packedGroup 5 0x2184400280090bfe05bc0038605000617ac0058601001a02040218613042606cc0678056801700242ff80070c0a000c00e4007800a001c309817908be14743854007800e17ac00086110032003a003c0010c2200242ff81bb04b6002c003800f8c0200240474007800e034c155400b8002184400485ff0376001400582090c02081413682af02f605ac09e400b8002184400485ff037600140b7800b09661354233817b0a06089401f400b8812123c12186c3006d00260048601001e002c306400f883e00440048601000218440028015001e0d6c009801701a603cc07a80e30bd60924303861309aa009a00bc0010c2210240da82250fde180c25c877b0d86184c12180b10ec1004e0da8409000a004c30380e304e9004e204841f0002184400d803704ea082c06980270bd5003e00880150812002430080010c2200140da800f006e09d410580e30025003e0028011002a107c0da8017089a007c30984b300361024112850308ce003c246401f836a102422f80570536123200dc0010c22001426a8613047e015a00bc0010c220014273885509aa09f430981b90c0d005600486010022005c000861106c6096c00a861309aa12cc3b281d5115a013200bc0010c220d8c20f827d00c2017c10585ea802b00043088363000a03bc06580138bd6018430340118012180400080050c0a002c01a861302f2117c0de801104fe004c165801504a604dc10c8217019a058200ac463036e0bdc017848b05d2057c145401380121804302800b0c1a00043088005006a184c20f801106c601ec06c80030bd600b4301845f02f20d2c38085b3058e168411285a90afa178427a846f00260a5400a80b30d6209a41cf88150a5a07a40a585e8802b067c096818902a603ec0b440138b6615540018072802306f422f817904260a74035822d01b9002e00281a880130024207841f0846183400580110bd5002e30381f300021844002800300de18140b880530812038c11b825d0496182401080930c0500260028009028604cc00581090d29004622e800502660004308800d0022181404080430c26084c02c401180021844006845d000a096c0da80a50c26201c07982aa80170004308800b0b6a074400685ea8017001409984a5001617ac38f827b08ba0662005c0050382180c0b2849f0002184400687a100ce18140408613042602d2004c1470002184430685cb001217ac00681d103ae21e418b800a801b0064472400b8002184424f81cb09d5002603787130fb213943a24001800a0004301816500121804005860503b603dc2ff852301d2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1756603 : (runProg 6 (evenMask 217) (s1756603,get4 s1756603 0) p1756603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h28 h44 h58 h60 h64 h66 h78 h81 h86 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u67 := (R (R Z3898 u14 14) u78 78)
  have u33 := (R (R Z3966 u14 14) u78 78)
  have u97 := (R (R Z3967 u14 14) u78 78)
  have u39 := (R (R Z3969 u14 14) u78 78)
  have u103 := (R (R Z3970 u14 14) u78 78)
  have u42 := (R (R (R Z3971 u14 14) u78 78) u106 106)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z387 73)
  have u89 := (R u121 (R u93 (R u73 Z1280 73) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1756603 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1423,Z2638,(R (R Z3962 u14 14) u78 78)⟩,⟨(R (R Z514 u3 3) u9 9),Z1728,Z2850,(R (R Z514 u3 3) u9 9)⟩,⟨(R u1 Z825 1),(R Z2059 u103 103),(R (R Z3232 u64 64) u191 191),(R u1 Z825 1)⟩,⟨(R u7 Z1143 7),Z2394,Z3546,(R u7 Z1143 7)⟩⟩,⟨⟨(R Z164 u3 3),(R (R (R Z1521 u14 14) u22 22) u29 29),Z2663,Z3993⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1822,(R u57 Z2926 57),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u86 Z903 86),Z2170,(R u120 Z3304 120),(R u86 Z903 86)⟩,⟨Z1199,Z2465,Z3633,Z1199⟩⟩,⟨⟨Z334,Z1584,(R u37 Z2710 37),Z4044⟩,⟨(R u7 Z722 7),Z1870,(R u57 Z3013 57),(R u7 Z722 7)⟩,⟨(R (R Z964 u67 67) u81 81),Z2267,Z3351,(R (R Z964 u67 67) u81 81)⟩,⟨(R u57 Z1239 57),(R u57 Z2499 57),Z3742,(R u57 Z1239 57)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1614,(R u120 (R u86 Z2794 86) 120),Z4142⟩,⟨Z778,(R u101 Z1936 101),Z3166,Z778⟩,⟨Z1021,(R u42 Z2340 42),Z3430,Z1021⟩,⟨Z1341,(R (R Z2567 u58 58) u178 178),Z3824,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1431,Z2644,(R (R Z3972 u14 14) u78 78)⟩,⟨Z525,(R (R (R Z1760 u66 66) u97 97) u106 106),(R u120 Z2907 120),Z525⟩,⟨Z864,(R u57 Z2076 57),(R (R Z3236 u64 64) u191 191),Z864⟩,⟨(R Z1151 u151 151),(R Z2408 u39 39),Z3555,(R Z1151 u151 151)⟩⟩,⟨⟨Z187,Z1559,Z2677,Z4019⟩,⟨Z593,Z1837,(R u121 Z2936 121),Z593⟩,⟨Z919,(R (R Z2193 u44 44) u171 171),(R Z3313 u124 124),Z919⟩,⟨(R u120 (R u86 Z1212 86) 120),Z2475,Z3645,(R u120 (R u86 Z1212 86) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z1589,(R u101 Z2745 101),Z4071⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R u121 Z3037 121),(R u71 Z739 71)⟩,⟨Z973,(R (R Z2275 u106 106) u124 124),Z3384,Z973⟩,⟨Z1288,(R u121 Z2516 121),Z3754,Z1288⟩⟩,⟨⟨Z440,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2817,Z4151⟩,⟨Z790,Z1957,(R (R (R Z3180 u58 58) u64 64) u190 190),Z790⟩,⟨(R (R (R Z1048 u5 5) u22 22) u29 29),Z2358,Z3473,(R (R (R Z1048 u5 5) u22 22) u29 29)⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z2591 u122 122),Z3868,(R (R Z1362 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z141,(R Z1444 u124 124),(R u60 Z2649 60),(R (R Z3978 u14 14) u78 78)⟩,⟨Z546,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2911 120),Z546⟩,⟨Z878,(R u42 Z2122 42),(R Z3261 u125 125),Z878⟩,⟨(R u71 Z1167 71),Z2418,Z3601,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z1571,(R u120 Z2685 120),Z4028⟩,⟨Z597,(R (R Z1844 u44 44) u164 164),Z2999,Z597⟩,⟨Z928,Z2218,Z3320,Z928⟩,⟨(R u86 Z1219 86),Z2484,Z3663,(R u86 Z1219 86)⟩⟩,⟨⟨(R u71 Z362 71),(R u93 Z1594 93),Z2770,Z4077⟩,⟨Z754,(R u37 Z1907 37),(R u121 Z3041 121),Z754⟩,⟨(R (R Z991 u28 28) u148 148),(R u101 Z2307 101),Z3390,(R (R Z991 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2541,Z3810,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u42 Z460 42),(R Z1654 u94 94),(R (R Z2829 u39 39) u56 56),Z4160⟩,⟨Z802,Z2029,(R (R (R Z3206 u94 94) u122 122) u125 125),Z802⟩,⟨(R u86 Z1121 86),(R (R Z2380 u78 78) u106 106),Z3493,(R u86 Z1121 86)⟩,⟨(R (R Z1366 u28 28) u155 155),Z2606,Z3943,(R (R Z1366 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z160,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u60 Z2656 60),Z3984⟩,⟨Z557,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2922 57),Z557⟩,⟨(R Z885 u22 22),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3294,(R Z885 u22 22)⟩,⟨(R u71 Z1175 71),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608,(R u71 Z1175 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u93 Z1580 93),(R Z2697 u124 124),Z4035⟩,⟨Z705,Z1866,(R u60 (R u57 Z3003 57) 60),Z705⟩,⟨(R Z943 u3 3),Z2222,Z3324,(R Z943 u3 3)⟩,⟨Z1225,Z2488,Z3670,Z1225⟩⟩,⟨⟨(R u71 Z370 71),Z1604,(R u86 Z2788 86),Z4109⟩,⟨Z768,(R u37 Z1913 37),(R u57 Z3111 57),Z768⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2325 u125 125),Z3422,(R (R Z996 u28 28) u148 148)⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2562 u58 58) u178 178),Z3816,(R (R (R Z1336 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z499,(R Z1658 u94 94),(R u120 Z2837 120),Z499⟩,⟨(R u1 Z814 1),(R u120 Z2054 120),Z3211,(R u1 Z814 1)⟩,⟨Z1129,Z2385,Z3503,Z1129⟩,⟨(R Z1391 u89 89),(R Z2618 u179 179),Z3954,(R Z1391 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z1425,Z2641,(R (R Z3963 u14 14) u78 78)⟩,⟨(R (R Z515 u3 3) u9 9),(R u42 Z1729 42),(R Z2858 u103 103),(R (R Z515 u3 3) u9 9)⟩,⟨(R u1 Z827 1),Z2064,(R (R Z3233 u64 64) u191 191),(R u1 Z827 1)⟩,⟨(R u7 Z1146 7),Z2401,Z3548,(R u7 Z1146 7)⟩⟩,⟨⟨Z184,(R (R (R Z1525 u14 14) u22 22) u29 29),(R u60 Z2667 60),Z3997⟩,⟨Z575,Z1825,(R u57 Z2927 57),Z575⟩,⟨Z905,Z2185,(R u120 Z3305 120),Z905⟩,⟨(R (R Z1205 u22 22) u56 56),Z2469,Z3635,(R (R Z1205 u22 22) u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z1585,(R u37 Z2712 37),Z4048⟩,⟨(R u7 Z723 7),(R u37 Z1875 37),(R u57 Z3014 57),(R u7 Z723 7)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2270 u106 106) u124 124),Z3352,(R (R Z966 u67 67) u81 81)⟩,⟨(R u57 Z1244 57),(R u57 Z2503 57),Z3746,(R u57 Z1244 57)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1620,(R u120 (R u86 Z2795 86) 120),Z4145⟩,⟨(R Z779 u14 14),(R u101 Z1938 101),Z3167,(R Z779 u14 14)⟩,⟨Z1022,(R u42 Z2341 42),Z3469,Z1022⟩,⟨Z1353,Z2577,Z3825,Z1353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1432,Z2645,(R (R Z3973 u14 14) u78 78)⟩,⟨Z529,(R (R (R Z1762 u66 66) u97 97) u106 106),(R u120 Z2908 120),Z529⟩,⟨Z866,(R u121 Z2102 121),(R Z3258 u125 125),Z866⟩,⟨(R u71 Z1161 71),Z2411,Z3560,(R u71 Z1161 71)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1560,(R u120 Z2679 120),Z4022⟩,⟨Z594,(R (R Z1839 u44 44) u164 164),(R u121 Z2937 121),Z594⟩,⟨Z921,(R (R Z2194 u44 44) u171 171),Z3317,Z921⟩,⟨Z1213,Z2477,Z3647,Z1213⟩⟩,⟨⟨(R u7 Z343 7),(R u93 Z1590 93),(R Z2748 u125 125),Z4072⟩,⟨(R u71 Z745 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3038 121),(R u71 Z745 71)⟩,⟨Z976,Z2276,Z3385,Z976⟩,⟨Z1294,(R u121 Z2519 121),Z3756,Z1294⟩⟩,⟨⟨Z454,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2821,Z4153⟩,⟨Z791,Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190),Z791⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2369,Z3488,(R u93 (R u86 Z1051 86) 93)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z2592 u122 122),(R (R Z3939 u14 14) u78 78),(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z155,(R Z1445 u124 124),Z2650,(R (R Z3979 u14 14) u78 78)⟩,⟨Z547,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2919 57),Z547⟩,⟨Z879,(R u42 Z2124 42),(R Z3263 u125 125),Z879⟩,⟨(R u71 Z1171 71),Z2420,Z3602,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1572,(R u120 Z2686 120),Z4029⟩,⟨Z598,Z1854,(R u60 (R u57 Z3000 57) 60),Z598⟩,⟨(R Z938 u3 3),Z2219,Z3321,(R Z938 u3 3)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z2485,Z3665,(R u120 (R u86 Z1221 86) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R u93 Z1595 93),(R (R Z2776 u22 22) u56 56),Z4078⟩,⟨Z758,(R u37 Z1908 37),(R Z3050 u124 124),Z758⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z2311 101),Z3412,(R (R Z992 u28 28) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2547,Z3811,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z461 u9 9) u14 14),(R Z1655 u94 94),(R (R Z2830 u39 39) u56 56),Z4167⟩,⟨Z803,(R (R Z2034 u39 39) u56 56),(R (R (R Z3207 u94 94) u122 122) u125 125),Z803⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z2381 u78 78) u106 106),Z3495,(R (R u86 Z1124 86) u94 94)⟩,⟨(R Z1388 u89 89),Z2613,Z3945,(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2657,Z3987⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2923 57),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R Z887 u22 22),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u120 Z3298 120),(R Z887 u22 22)⟩,⟨Z1177,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610,Z1177⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1581 93),Z2700,Z4038⟩,⟨(R u7 Z710 7),Z1867,(R u57 Z3010 57),(R u7 Z710 7)⟩,⟨Z948,Z2254,Z3325,Z948⟩,⟨(R u120 Z1226 120),(R u57 Z2490 57),Z3689,(R u120 Z1226 120)⟩⟩,⟨⟨Z386,Z1606,(R u120 Z2790 120),Z4112⟩,⟨Z775,(R u101 Z1932 101),(R u57 Z3116 57),Z775⟩,⟨Z1017,Z2329,Z3424,Z1017⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2563 u58 58) u178 178),Z3820,(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z500,Z1712,(R u120 Z2839 120),Z500⟩,⟨(R u1 Z817 1),Z2055,Z3226,(R u1 Z817 1)⟩,⟨(R u7 Z1135 7),Z2388,Z3505,(R u7 Z1135 7)⟩,⟨(R Z1393 u89 89),(R Z2619 u179 179),Z3958,(R Z1393 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1426,Z2642,(R (R Z3965 u14 14) u78 78)⟩,⟨(R (R Z519 u3 3) u9 9),(R u42 Z1732 42),(R u120 Z2887 120),(R (R Z519 u3 3) u9 9)⟩,⟨(R u1 Z828 1),(R u57 (R u42 Z2067 42) 57),(R (R Z3234 u64 64) u191 191),(R u1 Z828 1)⟩,⟨(R u7 Z1148 7),(R Z2404 u39 39),Z3550,(R u7 Z1148 7)⟩⟩,⟨⟨Z185,Z1553,(R u120 Z2674 120),Z3998⟩,⟨Z588,Z1828,(R u57 Z2928 57),Z588⟩,⟨(R u86 Z908 86),Z2188,Z3306,(R u86 Z908 86)⟩,⟨(R (R Z1206 u22 22) u56 56),Z2473,Z3641,(R (R Z1206 u22 22) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),Z1586,(R u101 Z2729 101),Z4049⟩,⟨(R u7 Z725 7),(R u37 Z1876 37),(R u57 Z3015 57),(R u7 Z725 7)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2272 u106 106) u124 124),Z3359,(R (R Z969 u67 67) u81 81)⟩,⟨(R u57 Z1250 57),(R u57 Z2506 57),Z3752,(R u57 Z1250 57)⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u86 Z2797 86),Z4146⟩,⟨(R Z780 u14 14),(R u101 Z1939 101),Z3178,(R Z780 u14 14)⟩,⟨Z1023,(R u42 Z2346 42),Z3470,Z1023⟩,⟨Z1355,(R Z2588 u122 122),Z3854,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1434,Z2646,(R (R Z3974 u14 14) u78 78)⟩,⟨(R u73 Z535 73),Z1765,(R u120 Z2909 120),(R u73 Z535 73)⟩,⟨Z868,(R u121 (R u73 Z2106 73) 121),(R Z3259 u125 125),Z868⟩,⟨(R u71 Z1163 71),Z2414,Z3598,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1562,(R u120 Z2680 120),Z4026⟩,⟨Z595,(R (R Z1842 u44 44) u164 164),(R u121 Z2942 121),Z595⟩,⟨Z922,(R (R Z2195 u44 44) u171 171),Z3318,Z922⟩,⟨(R u120 Z1215 120),Z2480,Z3651,(R u120 Z1215 120)⟩⟩,⟨⟨(R u7 Z344 7),(R u93 Z1591 93),Z2753,Z4073⟩,⟨(R u71 Z746 71),Z1905,(R u121 Z3039 121),(R u71 Z746 71)⟩,⟨Z982,(R u37 Z2278 37),Z3386,Z982⟩,⟨Z1296,(R u121 Z2525 121),Z3757,Z1296⟩⟩,⟨⟨(R u42 Z455 42),Z1638,Z2824,Z4156⟩,⟨Z794,Z2022,(R (R (R Z3184 u58 58) u64 64) u190 190),Z794⟩,⟨(R u93 (R u86 Z1058 86) 93),(R (R Z2377 u78 78) u106 106),Z3489,(R u93 (R u86 Z1058 86) 93)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z2593 u122 122),Z3940,(R (R Z1364 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z157,(R Z1446 u124 124),Z2651,Z3981⟩,⟨Z548,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2920 57),Z548⟩,⟨Z880,(R u42 Z2126 42),(R u120 Z3292 120),Z880⟩,⟨(R u71 Z1172 71),(R Z2432 u103 103),Z3603,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1577 u29 29),Z2689,Z4032⟩,⟨(R u93 (R u73 Z637 73) 93),Z1864,(R u60 (R u57 Z3001 57) 60),(R u93 (R u73 Z637 73) 93)⟩,⟨(R Z940 u3 3),Z2220,Z3322,(R Z940 u3 3)⟩,⟨(R u120 (R u86 Z1223 86) 120),Z2486,Z3666,(R u120 (R u86 Z1223 86) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z1597,(R u120 Z2781 120),Z4106⟩,⟨Z764,(R u37 Z1910 37),(R u57 Z3106 57),Z764⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z2313 101),Z3415,(R (R Z994 u28 28) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2551,Z3813,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u73 Z469 73),(R Z1656 u94 94),(R u120 Z2833 120),(R u73 Z469 73)⟩,⟨Z804,(R u120 Z2051 120),(R (R (R Z3209 u94 94) u122 122) u125 125),Z804⟩,⟨(R (R u86 Z1126 86) u94 94),Z2382,Z3500,(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z1389 u89 89),(R Z2615 u179 179),Z3952,(R Z1389 u89 89)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u60 Z2661 60),Z3991⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2924 57),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R Z889 u22 22),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u120 Z3299 120),(R Z889 u22 22)⟩,⟨Z1182,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613,Z1182⟩⟩,⟨⟨(R u71 Z321 71),(R u93 Z1582 93),(R u37 Z2703 37),Z4042⟩,⟨(R u7 Z713 7),Z1868,(R u57 Z3011 57),(R u7 Z713 7)⟩,⟨Z950,Z2256,Z3327,Z950⟩,⟨(R u120 Z1227 120),(R u57 Z2493 57),Z3690,(R u120 Z1227 120)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1608,(R u120 (R u86 Z2792 86) 120),Z4113⟩,⟨Z776,(R u101 Z1933 101),(R u57 Z3117 57),Z776⟩,⟨Z1018,(R u42 Z2330 42),Z3425,Z1018⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2565 u58 58) u178 178),Z3821,(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z503,(R u42 Z1726 42),(R u120 Z2841 120),Z503⟩,⟨(R u1 Z819 1),(R u120 Z2056 120),Z3227,(R u1 Z819 1)⟩,⟨(R u7 Z1137 7),Z2389,Z3524,(R u7 Z1137 7)⟩,⟨Z1421,(R Z2620 u179 179),Z3959,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1428,Z2643,(R (R Z3968 u14 14) u78 78)⟩,⟨(R u73 Z522 73),(R Z1735 u33 33),(R u120 Z2906 120),(R u73 Z522 73)⟩,⟨(R Z833 u145 145),(R u57 (R u42 Z2070 42) 57),(R (R Z3235 u64 64) u191 191),(R Z833 u145 145)⟩,⟨(R u7 Z1149 7),(R Z2406 u39 39),Z3551,(R u7 Z1149 7)⟩⟩,⟨⟨Z186,Z1558,Z2676,Z4017⟩,⟨Z589,Z1831,(R (R (R u57 Z2929 57) u58 58) u185 185),Z589⟩,⟨Z917,(R (R Z2191 u44 44) u171 171),(R u120 Z3310 120),Z917⟩,⟨(R u86 Z1210 86),Z2474,Z3644,(R u86 Z1210 86)⟩⟩,⟨⟨(R u7 Z341 7),Z1588,(R u101 Z2736 101),Z4067⟩,⟨(R u71 Z736 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3036 121),(R u71 Z736 71)⟩,⟨Z970,(R (R Z2273 u106 106) u124 124),Z3382,Z970⟩,⟨(R (R Z1256 u9 9) u29 29),(R Z2511 u33 33),Z3753,(R (R Z1256 u9 9) u29 29)⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2806,Z4147⟩,⟨(R Z782 u14 14),(R u101 Z1940 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z782 u14 14)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z2353 u14 14),Z3472,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩,⟨Z1358,(R Z2589 u122 122),Z3866,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1437,Z2647,(R (R Z3975 u14 14) u78 78)⟩,⟨Z538,Z1773,(R u120 Z2910 120),Z538⟩,⟨Z873,(R u121 (R u73 Z2109 73) 121),(R Z3260 u125 125),Z873⟩,⟨(R u71 Z1165 71),Z2415,Z3599,(R u71 Z1165 71)⟩⟩,⟨⟨(R u86 Z289 86),Z1563,Z2683,Z4027⟩,⟨Z596,(R (R Z1843 u44 44) u164 164),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z596⟩,⟨Z926,Z2217,Z3319,Z926⟩,⟨(R u120 Z1217 120),Z2483,Z3661,(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 Z361 71),(R u93 Z1592 93),Z2758,Z4074⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),(R u121 Z3040 121),(R u71 Z751 71)⟩,⟨Z989,(R u101 Z2304 101),Z3388,Z989⟩,⟨Z1305,(R (R Z2537 u81 81) u97 97),Z3767,Z1305⟩⟩,⟨⟨(R u42 Z456 42),(R Z1653 u94 94),(R (R Z2827 u39 39) u56 56),Z4157⟩,⟨Z801,Z2026,(R (R Z3205 u122 122) u125 125),Z801⟩,⟨(R u86 Z1108 86),(R (R Z2378 u78 78) u106 106),Z3491,(R u86 Z1108 86)⟩,⟨(R (R Z1365 u28 28) u155 155),Z2594,Z3942,(R (R Z1365 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u60 Z2655 60),Z3982⟩,⟨Z551,Z1799,(R u57 Z2921 57),Z551⟩,⟨Z884,(R u42 Z2135 42),Z3293,Z884⟩,⟨(R u71 Z1174 71),Z2435,Z3604,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1579 u29 29),(R u120 Z2692 120),Z4033⟩,⟨(R u93 (R u73 Z644 73) 93),Z1865,(R u60 (R u57 Z3002 57) 60),(R u93 (R u73 Z644 73) 93)⟩,⟨(R Z942 u3 3),Z2221,Z3323,(R Z942 u3 3)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z2487,Z3668,(R u120 (R u86 Z1224 86) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z1598,(R u120 (R u86 Z2783 86) 120),Z4108⟩,⟨Z765,(R u37 Z1911 37),(R u57 Z3110 57),Z765⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z2317 101),Z3417,(R (R Z995 u28 28) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2560,Z3814,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z493,Z1657,(R u120 Z2834 120),Z493⟩,⟨(R Z805 u78 78),(R u120 Z2053 120),(R (R Z3210 u94 94) u122 122),(R Z805 u78 78)⟩,⟨(R (R u86 Z1128 86) u94 94),Z2383,Z3501,(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z1390 u89 89),(R Z2616 u179 179),Z3953,(R Z1390 u89 89)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z1513,(R u60 Z2662 60),Z3992⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1818,(R u57 Z2925 57),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u86 Z901 86),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3300,(R u86 Z901 86)⟩,⟨Z1187,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632,Z1187⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u93 Z1583 93),(R u37 Z2706 37),Z4043⟩,⟨(R u7 Z714 7),Z1869,(R u57 Z3012 57),(R u7 Z714 7)⟩,⟨Z952,Z2258,Z3328,Z952⟩,⟨(R u120 Z1228 120),(R u57 Z2497 57),Z3696,(R u120 Z1228 120)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1609,(R u120 Z2793 120),Z4141⟩,⟨Z777,(R u101 Z1934 101),Z3158,Z777⟩,⟨Z1019,(R u42 Z2335 42),Z3427,Z1019⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z2566 u58 58) u178 178),Z3823,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨Z512,(R u42 Z1727 42),Z2843,Z512⟩,⟨(R u1 Z821 1),(R u120 Z2057 120),Z3231,(R u1 Z821 1)⟩,⟨(R u7 Z1139 7),Z2392,Z3545,(R u7 Z1139 7)⟩,⟨Z1422,Z2633,(R (R Z3960 u14 14) u78 78),Z1422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1756603 ok1756603)
