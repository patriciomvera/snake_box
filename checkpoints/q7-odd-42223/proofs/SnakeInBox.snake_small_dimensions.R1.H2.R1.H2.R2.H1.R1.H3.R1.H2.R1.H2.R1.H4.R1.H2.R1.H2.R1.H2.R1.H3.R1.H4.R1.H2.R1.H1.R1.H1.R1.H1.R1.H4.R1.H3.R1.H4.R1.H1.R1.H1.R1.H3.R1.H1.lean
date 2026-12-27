import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2469771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564391079976) (lf 57349) (lf 57349)) (lf 1017906985415508131) (lf 1794253) (lf 1957999)) (node (node (lf 7379454313395251101828) (lf 15436636262) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 14765670596) (lf 16577650871)) (node (lf 30238247673875) (lf 3557187603) (lf 53332690001951) (lf 3211543)) (node (lf 990879889489084556) (lf 140750441873568) (lf 1044961022799544484) (lf 3219847))) (node (node (node (lf 1597587) (lf 1409103) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 14832771277) (lf 17248936169)) (node (node (lf 385031) (lf 125358687682646) (lf 385031) (lf 385031)) (lf 97318390292645) (lf 8191327264458147414166) (lf 893021)) (node (lf 100615985488019) (lf 531458844581478422) (lf 1843297) (lf 3244337)) (node (lf 10805829783) (lf 11953832472922519257092) (lf 131407143297191) (lf 1105987))) (node (node (node (lf 882795696314450053) (lf 15301640244) (lf 882795696314450053) (lf 882795696314450053)) (lf 88859811084653856798556166) (lf 1827023) (lf 974947)) (node (lf 5435957257) (lf 7449468971) (lf 6376104027) (lf 1153061708850118878)) (node (lf 88520954929289) (lf 16845725851) (lf 8302034753247350751392) (lf 3227973)) (node (lf 53330676293657) (lf 127008023060679) (lf 7047028777) (lf 85772107743256))) (node (node (node (lf 40134926016521) (lf 13893107776) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 1728595) (lf 2023543)) (node (lf 5570207763) (lf 11879702701) (lf 53332555816989) (lf 3178761)) (node (lf 120407060603027) (lf 69823216672815) (lf 15772442787) (lf 3342673)) (node (lf 123708011454621) (lf 128107668906181) (lf 7449960491) (lf 10469408796)))) (node (node (node (node (lf 155655) (lf 11274936360) (lf 155655) (lf 155655)) (lf 55528894275619) (lf 1794243) (lf 13503516619794991923246)) (node (node (lf 86321394720901) (lf 13893173320) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034107016) (lf 52232641470487) (lf 1007723)) (node (lf 47832447000599) (lf 3557187605) (lf 105785658223678075989245982) (lf 3195163)) (node (lf 120957017759884) (lf 1597507) (lf 61029942616135) (lf 11274616839))) (node (node (node (lf 1409359877) (lf 15302230116) (lf 1409359877) (lf 1409359877)) (lf 1026913085091496068) (lf 15906480325) (lf 17248919785)) (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (lf 130303739125901) (lf 9076798001593970114710) (lf 69827243663423)) (node (lf 7895918115861830975622) (lf 135252279746726) (lf 53332622934096) (lf 3195197)) (node (lf 14966579351) (lf 15369576645) (lf 9076843046387410583718) (lf 1695751))) (node (node (node (lf 319495) (lf 12214362166) (lf 319495) (lf 319495)) (lf 127004935774371) (lf 53331750395921) (lf 1007667)) (node (lf 2951695242168969035784) (lf 11879702695) (lf 14967087323) (lf 141304358772929)) (node (lf 119309428007049) (lf 16778608794) (lf 9445746396616225063072) (lf 3211591)) (node (lf 87046201075363972919820304) (lf 1646665) (lf 15638257865) (lf 100065759117336))) (node (node (node (lf 79791760605864921497911300) (lf 126456722931776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468400752277372936) (lf 12470404365078690807826) (lf 974903)) (node (lf 3025491222364862709779) (lf 106114751766697) (lf 15101305051) (lf 3178765)) (node (lf 14698111123) (lf 11732696719070564040734) (lf 55531981545509) (lf 3277149)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 1941613) (lf 13087506460)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 1679437) (lf 16040943791)) (node (node (lf 95118293049477) (lf 14362992726) (lf 95118293049477) (lf 95118293049477)) (lf 11745468587) (lf 531476438915366934) (lf 17114816747)) (node (lf 84023517438318590189256710) (lf 34638307680295) (lf 140202833862871) (lf 3260709)) (node (lf 6375612447) (lf 811075) (lf 61029808136231) (lf 425991))) (node (node (node (lf 4630683653) (lf 12885426228) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 8707854109071898083468) (lf 15638077617)) (node (node (lf 1302663) (lf 139653412798566) (lf 1302663) (lf 1302663)) (lf 1062946280693907596) (lf 123709622509721) (lf 572024230804963390)) (node (lf 18143619768341) (lf 106115288719529) (lf 123710025212113) (lf 3162431)) (node (lf 53328528793625) (lf 125907840311429) (lf 7047274597) (lf 14362402902))) (node (node (node (lf 1368199) (lf 117659958689846) (lf 1368199) (lf 1368199)) (lf 100617059360931) (lf 14027432137) (lf 549504032302579762)) (node (lf 10805715081) (lf 1071953480082866342) (lf 14967070931) (lf 3187075)) (node (lf 972878684850667656) (lf 532509) (lf 6778806307) (lf 3162443)) (node (lf 106113677910169) (lf 44535120437257) (lf 15638241449) (lf 10201194520))) (node (node (node (lf 110511187370117) (lf 1597519) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222823) (lf 14698602707) (lf 7986798679)) (node (lf 15944596496403) (lf 12953460909) (lf 15101304989) (lf 3244303)) (node (lf 2214830101) (lf 35738356162593) (lf 486445941139456036) (lf 3244397)) (node (lf 3422855203) (lf 647245) (lf 15906726117) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 12886310976) (lf 1597573) (lf 1597573)) (lf 95119098552483) (lf 6241755205) (lf 140203773485287)) (node (node (lf 918828891648401540) (lf 15435874383) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452195) (lf 122610110881943) (lf 2056411)) (node (lf 118207768879251) (lf 279253416822489110) (lf 140202699579551) (lf 3309863)) (node (lf 6375596055) (lf 1859779) (lf 4353927054535982366758) (lf 12885426183))) (node (node (node (lf 13221568645) (lf 647220) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 778319) (lf 1153052362329948336)) (node (lf 927837191354318982) (lf 3288719399) (lf 14564270233) (lf 9445881521099734106334)) (node (lf 17593863946260) (lf 105565532897448) (lf 123710025113761) (lf 3326271)) (node (lf 53328528777233) (lf 56630687899719) (lf 7047274537) (lf 15435874311))) (node (node (node (lf 40133852209157) (lf 12885450816) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 15101206729) (lf 2056419)) (node (lf 7674638256168252833928) (lf 1369121227842846736) (lf 16846119067) (lf 3260675)) (node (lf 1270064574955216914) (lf 35738356211743) (lf 15772459235) (lf 3293515)) (node (lf 106113677893785) (lf 468418346611146760) (lf 1925227) (lf 126454038577176))) (node (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 97318121808009) (lf 14832836805) (lf 17114783959)) (node (lf 29138736029701) (lf 11879653521) (lf 1826911) (lf 3178773)) (node (lf 88521223397517) (lf 141300197695649) (lf 128108474425509) (lf 3309935)) (node (lf 11476967587) (lf 745539) (lf 15906676909) (lf 139648446742556))))) (node (node (node (node (node (lf 155653) (lf 11274838056) (lf 155653) (lf 155653)) (lf 1351717) (lf 1925325) (lf 69826438324327)) (node (node (lf 7379454317793767399558) (lf 17046683715) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8560081976655523119240) (lf 14765719748) (lf 1144050110474928310)) (node (lf 47830433718291) (lf 3691405347) (lf 69825498701855) (lf 3227927)) (node (lf 120957017759898) (lf 140750441808032) (lf 1062975421309026468) (lf 10201653272))) (node (node (node (lf 1597603) (lf 1695916) (lf 1597603) (lf 1597603)) (lf 125905424130181) (lf 15906513101) (lf 16040927441)) (node (node (lf 647199) (lf 126458199326806) (lf 647199) (lf 647199)) (lf 130304007577771) (lf 9076798002144061571222) (lf 8188166236)) (node (lf 118209782145171) (lf 135802102669463) (lf 53332690051153) (lf 3309873)) (node (lf 14966595743) (lf 11953940561512599404548) (lf 9076870068535266394310) (lf 1597575))) (node (node (node (lf 1105927) (lf 15435874356) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 1958095) (lf 974899)) (node (lf 3288604689) (lf 4228243495) (lf 6241869907) (lf 1148555360443678942)) (node (lf 119307817394327) (lf 1392794) (lf 9445746397716005191840) (lf 3260741)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 15638257893) (lf 92369177608216))) (node (node (node (lf 40134926082057) (lf 117660629778496) (lf 40134926082057) (lf 40134926082057)) (lf 216195324652584968) (lf 6107619411) (lf 1040503)) (node (lf 1812127763) (lf 106114751783081) (lf 6510321741) (lf 3211529)) (node (lf 14698127515) (lf 69823216672799) (lf 1876069) (lf 3227987)) (node (lf 106113677861009) (lf 128107668906121) (lf 4501501009324950700074) (lf 100066027552796)))) (node (node (node (node (lf 286727) (lf 13892911144) (lf 286727) (lf 286727)) (lf 29139809902597) (lf 1925315) (lf 13503584176538449985582)) (node (node (lf 95117487743109) (lf 126457259802696) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 47834326425623) (lf 1007707)) (node (lf 47832446984211) (lf 3557072917) (lf 123710025195735) (lf 3178785)) (node (lf 1302559) (lf 565315) (lf 57731273252903) (lf 11275395112))) (node (node (node (lf 2483101701) (lf 15436447846) (lf 2483101701) (lf 2483101701)) (lf 1026915284114751620) (lf 13758931085) (lf 15906709681)) (node (node (lf 1302673) (lf 139653010145376) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 15101272279) (lf 69826438225983)) (node (lf 7896026205551489900678) (lf 135252279746710) (lf 53332622934048) (lf 3244349)) (node (lf 999887088878043286) (lf 13490495621) (lf 9076870068535266164902) (lf 1105999))) (node (node (node (lf 581639) (lf 13087719478) (lf 581639) (lf 581639)) (lf 100617059377319) (lf 53331750363153) (lf 811091)) (node (lf 10805715085) (lf 11745452199) (lf 14832853203) (lf 17248821441)) (node (lf 828750302635278472) (lf 16778608794) (lf 1859683) (lf 3227975)) (node (lf 88521357631641) (lf 44535120453701) (lf 15638257833) (lf 105563317338136))) (node (node (node (lf 84122371432581) (lf 139650862661696) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277356552) (lf 1761491) (lf 8523800679)) (node (lf 10403111059) (lf 97318390276241) (lf 123709890977949) (lf 3195149)) (node (lf 981871590655615122) (lf 1581121) (lf 59930430971941) (lf 3277151)) (node (lf 8264866511433774596240) (lf 8560262138234951729288) (lf 7315742821) (lf 109961632350236)))) (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 10773132748219717271556) (lf 5436448837) (lf 17114718439)) (node (node (lf 112711552835717) (lf 15034081376) (lf 112711552835717) (lf 112711552835717)) (lf 11611234467) (lf 531472590289027094) (lf 17114816731)) (node (lf 84023517546408279781031942) (lf 34638307680279) (lf 123710025162911) (lf 3326245)) (node (lf 2080595991) (lf 1614019) (lf 4353927054535982596166) (lf 1105972))) (node (node (node (lf 4630814725) (lf 548916) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 1695823) (lf 1153052362330144976)) (node (lf 1433759) (lf 1062944631225090188) (lf 119311441666201) (lf 572024230268092478)) (node (lf 13745439023113) (lf 106115288719513) (lf 141302345490653) (lf 3211583)) (node (lf 53330676293663) (lf 15369543813) (lf 57731273498697) (lf 15033491552))) (node (node (node (lf 1630343) (lf 125356540198966) (lf 1630343) (lf 1630343)) (lf 127005338427555) (lf 114912724066449) (lf 2056439)) (node (lf 14026940553) (lf 1450033) (lf 16846151899) (lf 3195139)) (node (lf 7969822190145161576584) (lf 434205) (lf 7181492323) (lf 3195211)) (node (lf 123705863954585) (lf 468418346611163204) (lf 128108474212521) (lf 13892780056))) (node (node (node (lf 110512261111941) (lf 1695939) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824393) (lf 14430134419) (lf 7986798647)) (node (lf 29138736029715) (lf 11879686289) (lf 123709890863261) (lf 3260687)) (node (lf 6241394717) (lf 4362477601) (lf 468429893160960036) (lf 3211631)) (node (lf 2886000675) (lf 630851) (lf 15906726061) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 1409091) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 139271) (lf 15436734566) (lf 139271) (lf 139271)) (lf 15772016811) (lf 119311441649815) (lf 8255283293)) (node (lf 100615985504407) (lf 531458844581576742) (lf 8265145767599913156766) (lf 3326247)) (node (lf 6375858207) (lf 1613893) (lf 4353927053985891008550) (lf 12886007872))) (node (node (node (lf 11074117765) (lf 1695796) (lf 11074117765) (lf 11074117765)) (lf 56628540137507) (lf 909391) (lf 1153052362061512880)) (node (lf 1187857) (lf 4228259887) (lf 123709622395033) (lf 1153061709118619886)) (node (lf 13745371906056) (lf 105565532897432) (lf 141302345474257) (lf 3350935)) (node (lf 53330676293661) (lf 98530627489893313900199942) (lf 57731273269289) (lf 15436144742))) (node (node (node (lf 40134925950981) (lf 13087801408) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 14027399313) (lf 2056403)) (node (lf 1204243) (lf 1369129474381430800) (lf 9224371956933029675162) (lf 3285391)) (node (lf 87421711769747) (lf 69823350956087) (lf 15369789603) (lf 3342667)) (node (lf 123705863938201) (lf 119310502125765) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 110512261243017) (lf 15301640259) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289445) (lf 120960776290500) (lf 17114783927)) (node (lf 10182728842672787832836) (lf 12953460881) (lf 53332690034775) (lf 3195157)) (node (lf 121506840682651) (lf 141300197630113) (lf 130307497435301) (lf 3342703)) (node (lf 15235063971) (lf 12175328519692063703106) (lf 15906480301) (lf 11544100904))))) (node (node (node (node (node (lf 286725) (lf 13087604776) (lf 286725) (lf 286725)) (lf 29139809902627) (lf 1794255) (lf 69826438324271)) (node (node (lf 1207006482650996740) (lf 17047249022) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8560118005452542083208) (lf 1761367) (lf 2056315)) (node (lf 30238650343447) (lf 3691405331) (lf 69825364451415) (lf 3277079)) (node (lf 990879889489084556) (lf 1153027619828400288) (lf 1062977070777794724) (lf 10469212167))) (node (node (node (lf 873787397950718084) (lf 14362706006) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 14027432077) (lf 17248936145)) (node (node (lf 647215) (lf 139652339056726) (lf 647215) (lf 647215)) (lf 95119232770189) (lf 9076770979996205891734) (lf 2089087)) (node (lf 118209782210711) (lf 135801968320663) (lf 53332690051105) (lf 3326257)) (node (lf 10671579287) (lf 13758963909) (lf 9076870068535266394278) (lf 13422362631))) (node (node (node (lf 73735) (lf 17046683700) (lf 73735) (lf 73735)) (lf 96218610196643) (lf 1712209) (lf 1007715)) (node (lf 5436088337) (lf 7449468967) (lf 6376087579) (lf 17249067233)) (node (lf 101715094462601) (lf 2048170) (lf 9445746397716005126304) (lf 3342661)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 128108608659657) (lf 11543969816))) (node (node (node (lf 79790579942186610048679940) (lf 123158187999296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 468400752277372964) (lf 5839151123) (lf 974951)) (node (lf 3422740499) (lf 11879702697) (lf 6510321693) (lf 3227913)) (node (lf 10671579283) (lf 11732417495893667069982) (lf 57731139264549) (lf 3277139)) (node (lf 123705863905425) (lf 8560262142083443769540) (lf 15906726059) (lf 105563585773596)))) (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 55528894308389) (lf 1925339) (lf 16040943847)) (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 163834346455083) (lf 52232641372183) (lf 8523833451)) (node (lf 47832447049751) (lf 29140413874196) (lf 140202833862875) (lf 3178789)) (node (lf 2214846487) (lf 581699) (lf 61029808365639) (lf 1409031))) (node (node (node (lf 4630585349) (lf 17047060606) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 15906611405) (lf 17248919761)) (node (node (lf 1433745) (lf 126459138850916) (lf 1433745) (lf 1433745)) (lf 1062946280693907620) (lf 14564384969) (lf 572024230805094494)) (node (lf 7896026205551422750854) (lf 1107986675685179542) (lf 53332622835744) (lf 3277117)) (node (lf 1318945) (lf 15369609413) (lf 9076870067985174806694) (lf 1695879))) (node (node (node (lf 1122439) (lf 12214460470) (lf 1122439) (lf 1122439)) (lf 127005338443943) (lf 12396576851988690042896) (lf 811059)) (node (lf 11879456909) (lf 16040452267) (lf 16846135515) (lf 141304291655872)) (node (lf 972865490711134344) (lf 4362510365) (lf 6913040483) (lf 3260743)) (node (lf 106113677910173) (lf 40136939708425) (lf 128108608430249) (lf 13087473688))) (node (node (node (lf 92918464454789) (lf 13423370312) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 1794259) (lf 8523800663)) (node (lf 14161240211) (lf 11879686313) (lf 14832853149) (lf 3162383)) (node (lf 1286173) (lf 4362592305) (lf 59930162274341) (lf 3318163)) (node (lf 8265006124671624741008) (lf 8560262142083443769480) (lf 7315693645) (lf 10469629980)))) (node (node (node (node (lf 1204357) (lf 1409076) (lf 1204357) (lf 1204357)) (lf 10773348921001831055364) (lf 6241787981) (lf 16040911023)) (node (node (lf 112711552966797) (lf 15301640271) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 531476438915268630) (lf 2089211)) (node (lf 87421443301523) (lf 30239992635415) (lf 140202833862815) (lf 3211559)) (node (lf 6375596059) (lf 1630403) (lf 4353927054535982596134) (lf 12214255623))) (node (node (node (lf 9463472261) (lf 1597492) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 663631) (lf 1153052362330144944)) (node (lf 1695903) (lf 1062946280693858444) (lf 15101272265) (lf 572022031244836926)) (node (lf 18143619768329) (lf 101717107875993) (lf 123710025179297) (lf 3244351)) (node (lf 53328528777241) (lf 8412634141899923931268) (lf 57731273498665) (lf 15301640199))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 15101206733) (lf 2023651)) (node (lf 14027071633) (lf 35737416622121) (lf 14967070875) (lf 3227907)) (node (lf 972878685320454280) (lf 173727132581916) (lf 6913024035) (lf 3244363)) (node (lf 123708011454623) (lf 468414498119122952) (lf 15638012073) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 14362001475) (lf 92919001391241) (lf 92919001391241)) (lf 101716168335497) (lf 14698569875) (lf 7986667575)) (node (lf 15944596496389) (lf 106114751733905) (lf 14832738461) (lf 3293455)) (node (lf 6241361941) (lf 35738289045536) (lf 486444291670442020) (lf 3244399)) (node (lf 3615787041520735256611) (lf 745551) (lf 130307900350637) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 1597612) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 7315628109) (lf 16040960233)) (node (node (lf 253969) (lf 17046683727) (lf 253969) (lf 253969)) (lf 15771984035) (lf 122609976533143) (lf 1007725)) (node (lf 118208171548823) (lf 531458844581576726) (lf 9371954918371161129118) (lf 3195179)) (node (lf 3468267126628559306774) (lf 55530505183301) (lf 128108608413863) (lf 548871))) (node (node (node (lf 13221601413) (lf 14362001460) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 1712335) (lf 1153051262549885104)) (node (lf 2214731785) (lf 7449485359) (lf 1008925627905540248) (lf 1153061709118619870)) (node (lf 17593863946248) (lf 101717040758936) (lf 123709622460577) (lf 3178821)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 7047258185) (lf 17046683655))) (node (node (node (lf 22541666230281) (lf 109964048269376) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 15101206673) (lf 1859795)) (node (lf 1543675923) (lf 97318524526761) (lf 1810525) (lf 3326211)) (node (lf 10671595675) (lf 69823350956079) (lf 15772475619) (lf 3178833)) (node (lf 106113677893777) (lf 110514274869385) (lf 7315742819) (lf 92369446043676))) (node (node (node (lf 6198790635083801870468) (lf 15302418532) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521160357) (lf 14765719762) (lf 16577781975)) (node (lf 10182836931262867980292) (lf 3691421747) (lf 69825498701915) (lf 3227925)) (node (lf 121506572230797) (lf 106115221553312) (lf 1062977070778040516) (lf 3252619)) (node (lf 11476983971) (lf 1695949) (lf 130307497500845) (lf 11274715176))))) (node (node (node (node (node (lf 548869) (lf 109962437656616) (lf 548869) (lf 548869)) (lf 55528088969251) (lf 1925327) (lf 69826438291503)) (node (node (lf 1207006483456303108) (lf 13422420040) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 8560118009301034123400) (lf 52232641470535) (lf 1040507)) (node (lf 47830836387863) (lf 3557187621) (lf 69825364418591) (lf 3326231)) (node (lf 120956816408716) (lf 1153027619828400288) (lf 1892455) (lf 10470088732))) (node (node (node (lf 1089541) (lf 15033794656) (lf 1089541) (lf 1089541)) (lf 774711505958748292) (lf 14832738501) (lf 16040730801)) (node (node (lf 9961593105864873607174) (lf 125359358771296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125925) (lf 9076798002144061472918) (lf 69827243663455)) (node (lf 6715326495144419672198) (lf 101167352037526) (lf 53332689952801) (lf 3178813)) (node (lf 14966579355) (lf 125907840344261) (lf 8781695141208057757862) (lf 13422878792))) (node (node (node (lf 188423) (lf 105565330604086) (lf 188423) (lf 188423)) (lf 100616656707747) (lf 53331750395977) (lf 1007699)) (node (lf 5436219409) (lf 7449600047) (lf 4501428942933745877018) (lf 17249067201)) (node (lf 119307280507017) (lf 2048154) (lf 9445746397715736690848) (lf 3162439)) (node (lf 87046200935750735069642768) (lf 8486466157489704943750) (lf 128108608659625) (lf 10200973336))) (node (node (node (lf 79791760533807327459983364) (lf 125357211287616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468396903785332744) (lf 6107586579) (lf 974935)) (node (lf 5570224147) (lf 12953460911) (lf 12839366271999406604316) (lf 3326217)) (node (lf 14698143899) (lf 11732696719620923834398) (lf 59930162520101) (lf 3342675)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 9224444023324234498218) (lf 10469531676)))) (node (node (node (node (lf 548883) (lf 123156577386536) (lf 548883) (lf 548883)) (lf 55528088969221) (lf 1053962173398220994) (lf 17114718443)) (node (node (lf 112711552868493) (lf 14362001487) (lf 112711552868493) (lf 112711552868493)) (lf 96218878664867) (lf 531476438915366982) (lf 8523833435)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 123710025195679) (lf 3227941)) (node (lf 4228128799) (lf 680003) (lf 61029808365607) (lf 1409159))) (node (node (node (lf 2483200005) (lf 12214255668) (lf 2483200005) (lf 2483200005)) (lf 25841275035683) (lf 14832738445) (lf 17248886961)) (node (node (lf 1695889) (lf 139653278580836) (lf 1695889) (lf 1695889)) (lf 8707655931444491223180) (lf 14564384921) (lf 572024230805094462)) (node (lf 1253401) (lf 135252212498582) (lf 53332488618016) (lf 3326269)) (node (lf 35736342749209) (lf 13758931077) (lf 1908841) (lf 14362001415))) (node (node (node (lf 1237127) (lf 13893025846) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 12396644407632502292496) (lf 679987)) (node (lf 14026940557) (lf 16040452263) (lf 14832853147) (lf 3162371)) (node (lf 972878685320454294) (lf 532533) (lf 7181475939) (lf 3342663)) (node (lf 123705863954589) (lf 44535120453641) (lf 15638241481) (lf 109961363914776))) (node (node (node (lf 92919001325701) (lf 1695811) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402149) (lf 1728659) (lf 8523800631)) (node (lf 115459056910483) (lf 106114751766673) (lf 15101305037) (lf 3211535)) (node (lf 2214830107) (lf 4362592289) (lf 486445941139456068) (lf 3178861)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 1639370194860933196) (lf 13892812828)))) (node (node (node (node (lf 1335429) (lf 12215222326) (lf 1335429) (lf 1335429)) (lf 10773348927598900822020) (lf 7315529805) (lf 17114718383)) (node (node (lf 918820095555379332) (lf 15302516836) (lf 918820095555379332) (lf 918820095555379332)) (lf 15772000427) (lf 122610110881991) (lf 2056427)) (node (lf 100615582834835) (lf 34638307581975) (lf 140202699612375) (lf 3227943)) (node (lf 4228112407) (lf 1728707) (lf 4353900032388126785574) (lf 12214919222))) (node (node (node (lf 11074084997) (lf 13422362676) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 647239) (lf 1071986469257216176)) (node (lf 1695919) (lf 1433647) (lf 15101272217) (lf 140204578824415)) (node (lf 18143619751945) (lf 106115288604825) (lf 141302345490641) (lf 3277119)) (node (lf 35736342732817) (lf 1630279) (lf 7047274569) (lf 15301927012))) (node (node (node (lf 22541666164741) (lf 139650191573046) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 14027432081) (lf 2023635)) (node (lf 14027202705) (lf 35737416572945) (lf 14698569883) (lf 3252619)) (node (lf 1270064574955225115) (lf 35738356211759) (lf 15504023779) (lf 3260747)) (node (lf 88521223381137) (lf 468418346611163144) (lf 1049465172316979368) (lf 125354526933016))) (node (node (node (lf 110511187435657) (lf 14362894422) (lf 110511187435657) (lf 110511187435657)) (lf 128105521160359) (lf 14564352197) (lf 17114783975)) (node (lf 29139004497941) (lf 12953460905) (lf 1008927827197264028) (lf 3326223)) (node (lf 3394345040695296950284) (lf 106115288670369) (lf 486445941139210276) (lf 3285391)) (node (lf 11208532131) (lf 876623) (lf 15906676941) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 13423181896) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 14027432133) (lf 16040960209)) (node (node (lf 647185) (lf 17047347326) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 9076798002144061571270) (lf 1007709)) (node (lf 118209782161559) (lf 531454995955236886) (lf 9371950412022486253726) (lf 3178801)) (node (lf 10805829787) (lf 55530236715013) (lf 135805726941351) (lf 1597447))) (node (node (node (lf 13221798021) (lf 15033172020) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 1695943) (lf 1007735)) (node (lf 3288473609) (lf 4228243499) (lf 1794139) (lf 1153061709118554334)) (node (lf 17593863929864) (lf 105565532782744) (lf 9445746397716005191888) (lf 3195205)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 7047258153) (lf 17046757502))) (node (node (node (lf 40133852274697) (lf 12885549120) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 8265082710607389065360) (lf 137455464104146)) (node (lf 3422724115) (lf 106114751783085) (lf 6510321755) (lf 3350935)) (node (lf 10537361555) (lf 69823350956063) (lf 15504007331) (lf 3211601)) (node (lf 123705863938193) (lf 128107668906183) (lf 7449960547) (lf 11544002588))) (node (node (node (lf 7379382255801213173892) (lf 15435874371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 14497235140) (lf 16577781943)) (node (lf 1237015) (lf 3557187619) (lf 69825498701911) (lf 3277077)) (node (lf 87971467575436) (lf 140750441873584) (lf 1062977070778040484) (lf 3187075)) (node (lf 15235080355) (lf 1679555) (lf 1067481769849749676) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14aa459c3a908f5 0xc7245ac4e109f6 0xd6445bc4910c9e 0x124a1acc10d0a02) (w 0xc6a45cc6750212 0x22ee11c85950c9a 0xa1a205c40b0049 0x2e245ec5cb049e)) (q (w 0x1c7a45fc1df039e 0x29c16c86ed0efe 0x4436f86dc85b3 0x1b543be87548dbb) (w 0x1b52460c01107f6 0x1bba36ac0110dae 0x4405386d30f02 0x230e23a865e8daf))) (q (q (w 0x12a245dc6731175 0x8e418d48c588d6 0x23261788382918f 0x2172465c1fd04b9) (w 0x23406c48cd869e 0x2346272852a919f 0x1b7e05386df0ded 0x23415a46f78e9e)) (q (w 0x1654326831e91a7 0x5741a348d58ce6 0x1bb43bf86e091af 0x4f246cc0a700d2) (w 0x16e444548db80aa 0x237e1a7883691bb 0x127a470c46f08f9 0x33c31e48e388d6)))) (q (q (q (w 0x23962fc82f3056a 0x128a473c2390b29 0x13e435648e988d6 0x23b627f852a91d7) (w 0x23be0d280eb024d 0x1292478c3b30901 0x11dc2c048f388d6 0xe6c23f48f58cba)) (q (w 0x1bbc3c0875291ef 0x5aa47cc0a707f6 0xbdc31d48fb834e 0x23fe2e7884091fb) (w 0x240643381e7114d 0x11ea481c46f01dd 0x16c42b949058cba 0xcdc41849078a9a))) (q (q (w 0x1c763c0871c9213 0x242e11085d30505 0x243617682f71031 0x11fa384c7810e11) (w 0x79c0a6490f8cba 0x244e236847c9223 0xa1a48ac2e30171 0xc9a48bc2e30496)) (q (w 0x92c1934919848e 0x247617e831a9237 0xe541f5491f8cd2 0x1aea490c0250726) (w 0xbf418649238cf6 0xb741228282924b 0xea42c042458432 0x24a63298346924f))))) (q (q (q (q (w 0x19f4252492b8656 0x1ddc3a6492d8782 0x24be2ea88368e9b 0x1aba498c67b0655) (w 0x155c2be493386b6 0xbb41108288926b 0x24e612580b8926f 0x24ee14381f70511)) (q (w 0x53249ec65d08f9 0xa441a2493f8972 0x250e27f86b09283 0x103a4a2c15d1255) (w 0xa4c1a5494782c6 0x144433c86bc9293 0xd2614f83489297 0xfea4a6c15d0355))) (q (q (w 0x57c481494f8ea6 0x254e1d4857c92a3 0x25564a088d70171 0x255e32186490d61) (w 0x1ace35a863f0d65 0x1ad61ea80c107a5 0x25660d384d50a39 0x256e2ed85df0add)) (q (w 0x98613081ef047d 0x257605f80bd06e9 0x15c24afc7810da5 0x1d441fd49618a9a) (w 0xb9c05c46d18da2 0x196435d496385f6 0x184c12785a492cb 0x1c41d583ea92cf)))) (q (q (q (w 0x17c42ac857c92d3 0x25b617280b892d7 0x168a4b7c11b0171 0x16024b8c60d0aba) (w 0x11ea4b9c2230766 0x1dfc37c4975875a 0x1be600880fb0d9e 0x25de37987770e6d)) (q (w 0x78c17a83370709 0x8e42dd826692f3 0x25f60d2816a92f7 0x25fe1a283430d32) (w 0x8e41324981865e 0x12418f49838b6a 0x171c1404985808e 0x231e33988c6930f))) (q (q (w 0x165a4c4c0630275 0x25415a498b8472 0x263e1168596931b 0x1b6e1fd86db0ead) (w 0xeb42c147578ed2 0x26462ea863c8ed3 0x15fa4c9c14104fd 0x80c18649958b8e)) (q (w 0x47c19a832a932f 0x266e33288b09333 0x6d44cec063027d 0x268608f832a933f) (w 0xfea4d1c5250271 0x19a442b47558eaa 0x26962e1857e90af 0x11ea4d3c11901dd)))))) (q (q (q (q (q (w 0x26a632d8549083e 0x29a4d5c54d0b25 0xb7c05c46ef8dde 0xee42cb49ad85de) (w 0x42433a831c935f 0x26ce10689249363 0x26d608281010dad 0xd1a4dbc65d0b59)) (q (w 0xd3c43549b98d2e 0x26f622583d69377 0xc7a4dfc65708f5 0x8b419749c185fa) (w 0x2716235847e9387 0x12f23adc75b07f5 0x271e240848308d6 0x246a4e4c42f012d))) (q (q (w 0x184c2d149cb8662 0x1df437249cd8cee 0x273e03d82868dcb 0x423a0c77d0e81) (w 0x622367c77f0d9e 0x1ac24e8c08d03ae 0x13ec24749d38d0e 0xa4c10049d588c6)) (q (w 0x86414982aa93af 0x155c2ac861a93b3 0x27762ab89cc93b7 0x18ea4efc5cf0af9) (w 0x1afa4f0c443087a 0x245235fc6c10ca6 0x17043d346c185ea 0x237440349158f16)))) (q (q (q (w 0x17042db881091bb 0x110435f48dd91ba 0x180447549e38886 0x266e331899a93cb) (w 0x279e26584c9093d 0x24e24f4c24b0651 0x24e619583290236 0x128a4f5c11f0945)) (q (w 0x5f41a549ed8232 0x27be267834682fb 0xa5c4f8c6970689 0x133626689ee93e7) (w 0x1afa4f7c05507d9 0x6b41c149f58c2e 0x1724309863a93ef 0x27ee1a987de93f3))) (q (q (w 0xdf24fec33d06fd 0x280617b89ff866e 0x2142467c45b119d 0x231a428c6670cd2) (w 0x8344144a0385fa 0x215e3318856940b 0x233e17881dd119d 0x2732503c2910685)) (q (w 0xdf24b2c61312ca 0x12342cb4a09867a 0x1bce3bb86f29417 0xd9c4bbc977014d) (w 0x19f41e084a6941b 0x128432b84a6941f 0x17e411085848943 0x1bb43bf870a894f))))) (q (q (q (q (w 0x71605381c50e17 0x2622508c23103e9 0x1c2c0534a1381fe 0x285636383828e17) (w 0x285e34a88d712c5 0x286617886cb0705 0x23e20bec17d0561 0x286250dc5070a0a)) (q (w 0x285c1c14a1983c2 0x1a5c2f28344942f 0x28762fc85848bcb 0xc9a50fc60f0d75) (w 0x1f92510c04f00a2 0x19ec1974a2386a6 0x13c02887bf144b 0x10b421782b0944f))) (q (q (w 0x1a04092832a9453 0x28b619983809457 0x18243a987810ee5 0x13e4358475387f6) (w 0x28be14983448ee7 0x28c617982e10171 0x57c519c699068d 0x1dfc3b785ee946b)) (q (w 0xcaa3a8c3fb0ea2 0x1a1c351476f8246 0x28e63268570946f 0x80251dc5fb0561) (w 0x13e43614a3d8ab6 0x290614a82ac947f 0x99a521c0c104d5 0x1b2c2a24a458472)))) (q (q (q (w 0x1b4e3698010948f 0xc7a524c24d05a1 0x25dc1b24a4b8212 0x19ec34a86c292ef) (w 0x444af8700949b 0x1bce37980a692bf 0x293e33e83c10b45 0x251a528c54d0b29)) (q (w 0x251e3d687a313e6 0x2562477c04f11dd 0xe541e249598882 0x186e221861a878b) (w 0xf1a1e1c3950785 0x110428d43c7872a 0x147e220851e8a37 0x14721dac3930769))) (q (q (w 0x14412e451d8882 0x966028825884bb 0x232a12dc05104b5 0x13c09548cb8596) (w 0x49e02781268257 0x4a2096c04f0259 0x10f422f4129809e 0x20e026808288bf)) (q (w 0x1f203fc04d00fd 0x134040407d809a 0x276e22189da8103 0x44a088c0470221) (w 0x10d42274113808e 0xeee02583ba889f 0xefa1dec04b0779 0x11403243bf8096))))))) (q (q (q (q (q (q (w 0x19e022806680cb 0xe82034c04500d1 0xe2c1d143a18716 0x142621c85088747) (w 0x1132304c43b0c11 0x10ec305444d886a 0x11a61c784688c17 0x43a120c0490481)) (q (w 0x12411f410f808e 0x90e0248242847f 0x24da48bc331122d 0x16c44b049378ba2) (w 0x986022826092c3 0x26a24b4c4b912d1 0x11446c49a989de 0x1d4e21d875291b3))) (q (q (w 0x26d21acc67506b1 0xcd449c49b5808e 0x4636c80109273 0x29a36cc6f1014d) (w 0x1bd405346ed8dda 0xfee3ac83fa814f 0x11a2378c76508d1 0x1d8c23446f58ece)) (q (w 0x1d1e3bf874688d3 0x1bb2398c77f0e61 0x1e0437546ed8efe 0x1bee3c086fa8dd7) (w 0x1cfa394c7810e51 0x1e04369473f8f02 0x1d663c0894e8da7 0x1bf23a5c77d0e95)))) (q (q (q (w 0x1df438146fd8efa 0x1c3e3be870e8e07 0x11a238bc77d0e2d 0x1ddc38844698efa) (w 0x1d0e3bb87428e23 0x29a008c7770021 0x1db41fd40a78eda 0x1b9e39d86e687f7)) (q (w 0x1c4a383c73b0e0d 0x1cec38d47138e76 0x1c9639d87248e37 0x1ce2397c73b0e5d) (w 0xe6401247398e76 0xe4e1c980248733 0x921ffc3ff0049 0xe240124397872e))) (q (q (w 0xe561ca80248713 0x92204c4090049 0x21c4012473b8f3e 0x1d9643980248ec7) (w 0x923b3c86d0049 0x2014012476d903a 0x1df644280248eef 0x923bfc87d0049)) (q (w 0x220401247818fd2 0x1fa643b80248f3f 0x92402c8350049 0x212c012481d90b6) (w 0x1f363e68024906b 0x103a012c8790049 0x6420740218042 0x8e011840e8033))))) (q (q (q (q (w 0xeea207c7a3081d 0xe341de43bb871a 0xefe1c683be877b 0xef21ddc4370775) (w 0x10dc1df43bd886e 0x1d963d68764877f 0xf0a1e2c43f0789 0x10fc1e343c3887e)) (q (w 0x1e8e02888ca878f 0xe521c4c7a10711 0x10c39d439580a6 0x1d8e3d587628e77) (w 0x1d9a207c7ad081d 0x1e3c3b647678f4e 0x1dde3c587768edb 0x1dfa3bec7bf0ef9))) (q (q (w 0x1e1c3c0477f8f6e 0x1e1e3dd879e8f03 0x20123cfc7b10fd1 0x1e6c40e47e98f26) (w 0x20763cb8834900b 0x923e6c7830f99 0x1b1c50b40258f66 0xa5c01088048f67)) (q (w 0xa5c00c88610526 0x64114483590c2 0xaac2f985f90046 0x17b410a484b8562) (w 0x1b3c36a870d0eaa 0x216e01e8096842b 0xa4414987650171 0x21c61c9848090db)))) (q (q (q (w 0x16aa439c1690811 0xc722d3c5a70caa 0x8343fa487785fa 0x196c23f48798fba) (w 0x22060ae834290fb 0x154432848858172 0x1d6c36d86f10dba 0x2212465c4fd09fe)) (q (w 0xd1a4a7c2df05de 0x1b406c4a178d2a 0x295634a834494a7 0x197404183e308fd) (w 0xecc2c285830082 0x1a6443983468107 0x266c12a877c94af 0x10a42404a598cc6))) (q (q (w 0x10ac2404a5b885a 0x296e52d8a290562 0x297634c8167068d 0xbfe17f83010da9) (w 0x362519c1631465 0x197a52fc07708b6 0x19f41e24a618ab2 0x136a531c4a10946)) (q (w 0x26e40104a658d32 0x299e26684f502be 0x8a534c9f30041 0x96a4f8c29313e2) (w 0x194c33f83450526 0x27fa535c3270656 0x46c53549ff85d2 0x27fc1be82df135a)))))) (q (q (q (q (q (w 0x1d8c36b42df8666 0x9d40a743898712 0x8b418f80ff029a 0x29ae32d847c84eb) (w 0x29b60d280eb0259 0x29be21b86f7077d 0x218a538c2311369 0x8d45384a738212)) (q (w 0x8c010878094e3 0x29de32e849e94eb 0x29e601080230ed9 0x182253dc3b70941) (w 0x201253ec0a70ef2 0x29fe01180210032 0x8c01080190fd1 0x29e600c8a789503))) (q (q (w 0x12a2541c05704cd 0x6fc09f49b7936e 0x140c47c4a8580ba 0x15342cb4a8789fa) (w 0x19cc11c85b51513 0x1b643a583bc9517 0x250e3368942951b 0x2a3e2258447150d)) (q (w 0x2a46092851d093d 0x8c00c80211039 0x20ec5404a93909e 0x1134368875c9503) (w 0x15342da8570952b 0xd741af86d8952f 0x2a4654884a49533 0x29fa53ac01914e9)))) (q (q (q (w 0x3fc1974a7f90c2 0x15f254ec22d1537 0x277a54fc3a70b8a 0x843bb43a7874e) (w 0x277e40580190046 0x2a861c783910ca1 0x2a8e21d84390d59 0x1ac20e4c70b0391)) (q (w 0x44a0c8c18f0322 0x6f41ba495f92be 0xcc1354aa585ae 0x10e42964aa780ae) (w 0xe6432f4aa9886a 0x11409e4aab872e 0x15542cb4aad808e 0x2ac60318266955f))) (q (q (w 0x2ace132802b04d1 0x2ad602e81bd027d 0x6c455bc1970271 0x2aee10385709573) (w 0x2af61b183610ddd 0x10c255fc4590a89 0x6d409c4ac1812a 0x9ac0f782689587)) (q (w 0x2b1e0488040958b 0x2b2602b820f04d5 0x1b62565c55b0b05 0x1c3410b4acd837a) (w 0xc6c538831c959f 0x2b4e238865e95a3 0x20843c6881b11f1 0x2aee2a88aba95ab))))) (q (q (q (q (w 0x99a56bc9850f29 0x10e42944ad98266 0x18c1eb4adb886a 0x139e3ab84e695bb) (w 0x1d5e0d881050279 0x9a256fc0c3027d 0x26c0508ae185b6 0x1c9436e80450092)) (q (w 0x1c8c16d47258eb6 0x4f2572c0a715c7 0xb6c5624ae78226 0x1bbc05386d30e46) (w 0x157c12a85a48e47 0x2bae2e48ae98cfe 0x9a2576c0910311 0x1f9c47c4aef862e))) (q (q (w 0x154436a4af18f0a 0x1a4435c4af38eaa 0x1b3c5674af58c1e 0x2bde3258596959f) (w 0x1d4a57cc54f0add 0xaf41324afb857a 0x6642954afd858a 0xbbc4694199831a)) (q (w 0x48c239892c91a7 0xe1e178838695ff 0x2c0633684ff0d59 0x2c0e1ad866f0d61) (w 0x8e41344b058d0e 0xea44878580960f 0x262e339898a9613 0x16ec4c5864d118d)))) (q (q (q (w 0x2c2e08483209317 0x2c3618183050da5 0x23ca587c29d0401 0x2302588c681023e) (w 0x25ba589c46308ca 0xccc194832b04ae 0x2c5632486ae92df 0x2c5e02b80f5027d)) (q (w 0x21f643e842714d5 0x164c11b86f70775 0x1d2c3aa46f78b2a 0xd6c18e4b198776) (w 0xbe44b64b1b85fa 0x2c760fe829e92db 0xc3258fc15f068d 0xb2c58e4b218422))) (q (q (w 0x2c8e2288430963b 0x2c9636987490775 0x298a593c4b908fd 0x102a594c0ff09f2) (w 0x262a595c21d044a 0x7041ba498b8772 0x2cbe1dc8592965b 0x2a5a598c3b70929)) (q (w 0x193c2484a97841a 0x11fa599c1091362 0x1a3c3564b358756 0x11fc01c8150966f) (w 0x2cee2ae865e9673 0x128259ec64b0b25 0x1a3c47c4b3f81fe 0x2d0e235847a9683)))))))) (q (q (q (q (q (q (q (w 0xcba5a0c68d1681 0x15ba5a2c67f04aa 0x8144da4b478736 0x8e44bd831f0416) (w 0x2d2603182fd0ce6 0x43a5a5c6450d45 0x6d4468410f8e06 0x2d361cd84808e07)) (q (w 0xd745a7c35f11f1 0x2d4e106857696a3 0x11f25aacb4b0add 0x6b41be4b5789ba) (w 0x2d6e26f875496b3 0x2d761ad866f1239 0x29c2577caef0279 0x193c2494b5f8896))) (q (q (w 0x2d8e58686ee96c3 0x1b5a5b2c4dd1699 0x125236bc2350462 0x3cc3694b678772) (w 0xbb431a4b6981f2 0x2db657b848e96d7 0x2dbe06080bd0a59 0x2dc630986770d75)) (q (w 0x2772588c3c11621 0x8842bf49dd8b86 0x238a5b9c5570bf2 0x1a1c4994b75895a) (w 0x2dde0e680b89267 0x16925bcc2ed1319 0x293a5bdc60d0aba 0x2dda5bec60d0aba)))) (q (q (q (w 0x82436a4b7783ba 0x2e0638b86d896ff 0x14ac063819b0db1 0x5425c1c2bb0a5e) (w 0xe825c2c1550342 0x25ba5c3c6cf0e7a 0x13f4294496f8cfe 0x5d42974b8989c2)) (q (w 0x12bc4794b8b82e2 0x2bca5c6c11f0d02 0x1a343284af38a9e 0x14aa5c7c7550de2) (w 0x13862708b9189fa 0x83418080f30619 0x2e56363837e9727 0x2b4e349867915a5))) (q (q (w 0x19f42e683c10b55 0x164c32286ac8b57 0x2e5e1dc866d09fe 0x8a23f7c7ef14e9) (w 0xf1253ac015003e 0x954196459d8b3a 0x3e402c813e9733 0x2e7625c84829737)) (q (w 0xf7e2d283df0b59 0x26725cfc1a50251 0x1e41444ba18382 0x2e9603d82889747) (w 0x1ae25d3c1210655 0x2e25d4c4430882 0x152c3284ba7974e 0x2eb628186b09757))))) (q (q (q (q (w 0x2ebe3378abd0dde 0x5625d8c6170d75 0x2ddc1be4159898a 0x2ece3ae844c898b) (w 0xa225dac0550511 0x2ee60398bb78446 0x19ac1ae86070d5d 0x6944dc829e9777)) (q (w 0xba417a80b9110a 0xca41258247098a 0x3ac5cf429f8656 0x2ef657b8492973f) (w 0x2efe4b9865d0901 0x1b45e0c21f0511 0xdc1434bc385d6 0x13942974bc58502))) (q (q (w 0x1441964bc7836a 0x109c1da4bc9809e 0x62213c47f08fa 0x2efc2ac84f509da) (w 0x1ab25dfc9730766 0xd3c3e54bcb8d0e 0x250c323848e979b 0xe7c4604bcf89fe)) (q (w 0x112c1ec4bd1873a 0x16cc2a689ae97a7 0x2f560af8186935f 0x14ba5ebc44b0a59) (w 0x12a25ecc44b0386 0x2a225edc4730246 0x28ac05c4a898b66 0x2b403f89169457)))) (q (q (q (w 0xf0e02983c297bb 0xb8c5ee80370501 0x2c62171c9170496 0x2e7a58cc4ff09fa) (w 0xbd45d14bdd8d02 0x2f7e32a857e85eb 0x295a59ecb3d0925 0xf9a52bc01f002a)) (q (w 0x5aa5f0c49d0932 0xd1c06c843102f6 0xfc01b82a1054e 0x15c25f1c08b002a) (w 0x1df22d9c54d0b66 0x2f9644f80230042 0x2f9e1cf82110ae5 0x11fa561c1091585))) (q (q (w 0x194c1a24be98752 0x2fb614b834a97d7 0x4b25f7c0d10101 0x15c5b14bf1970a) (w 0x7f412d4b6380ba 0x227c00c8be497e7 0x2440af877c97cb 0x29025fac1890306)) (q (w 0x14c1e24a41843a 0xf1e02983c6878b 0x167242dc42b10b5 0x208c53c459d80a2) (w 0x2df62e48b7c94f3 0x215a5edc68117b5 0x11cc4d34a5994b2 0x29be0258a6e934f)))))) (q (q (q (q (q (w 0x2a7a1d3c5f7074d 0x155c4d24a9f8aae 0x2fde3638bb0934b 0x29025dcc5d31771) (w 0x19dc4b24a418bea 0x2de62fd8b7892cb 0x2a42171c33105c5 0x1fb45784a918d02)) (q (w 0x2c4e1c78b1295e3 0x2dca5c3c38b170d 0x6c5d34b738b86 0xa7e198829e974f) (w 0x2cf258cc4391631 0x10e45434b3d8ce2 0xe2639d8388950f 0x2c2a50dc4391435))) (q (q (w 0x19d45994b0b8cea 0x1b5e02486d69667 0x2f3a45bc675116d 0x10e45474bcf8cda) (w 0x2f461c58bd0951f 0x2e0a5b1c04516c5 0x10e44654b839552 0x10fc22185a69197)) (q (w 0x14402985a697f3 0x2c3e2b08b0e97f7 0x2c6252bc01b14ad 0x17c4de4b19871a) (w 0x232e55088ca97fb 0x2ffe1d484b9121d 0x243c2be4c0192a6 0x301632e857c9807)))) (q (q (q (w 0x179a603c16314c9 0x302614b85f30c1a 0x2c6a605c163030d 0x8e418f4b1b8cde) (w 0x49a606c2fd0ce6 0x238c0d48427002a 0x8644eb4c0f88d6 0x255c46349d78abe)) (q (w 0x304e08483be9823 0xcaa0e3c70b038d 0x81436a470b8666 0x18c09e4c158416) (w 0x22bc1ad8852982f 0x1bcc382811290a7 0x306e06e81129833 0x4f24f6c47313d9))) (q (q (w 0x137451b4c1d81ba 0x7740448188983f 0x308614882aa8113 0x308e27a84ed1525) (w 0xd2a612c5f10afd 0xa7440e434b8d2e 0xd1240ecb1f068a 0x308c34b829b8536)) (q (w 0xac40468884984f 0x205c17885f3052e 0x1e5c4278c23184e 0x287e3488a1e910b) (w 0x1de2611c03b02fd 0x17409e4c27814e 0xb1c3564c29837e 0x24415a4c2b8d62))))) (q (q (q (q (w 0x30be0ae8182985b 0x20721a5c29d0695 0x20760b18a930d2e 0x30c62fd85f31525) (w 0x254048881d0305 0x207644288170312 0x58c0bc8c310561 0x3012442c2910686)) (q (w 0x30c624089c70b9e 0x108e31d84230c69 0x258c5bb8885102d 0x20744278797039a) (w 0x22160638a42903b 0x2522521ca390619 0x2624a4c1630d32 0x30ce0c181870196))) (q (q (w 0x30a409d8b690ddd 0x192c355848e96d3 0x19d446385970b32 0x30d62dd82390772) (w 0x11ea4dec0611379 0x8a61bc3a509ea 0x17ec4254c398bfa 0x42460b484b8562)) (q (w 0x30f61a787c69877 0xbf44d84c3f8382 0x310e1a788649883 0x17d461c4c45907e) (w 0x30fe61f83749873 0x1da2623c6871285 0x296a3b4c21d0bfa 0x15c2624c65b1462)))) (q (q (q (w 0xaac2f48c4b8406 0xd3c4344c4d8562 0x27c2628c843189f 0x28bc00e89491892) (w 0x3126149834302ba 0x27c24ebc24913ad 0x211a4f8c949012a 0x10643a94c53869e)) (q (w 0x1934320831a98ab 0x316628883c298af 0x253c4eb89f11095 0x316e00e89490526) (w 0x28c262eca290311 0x744a4884b1102 0x25264eb89f10526 0xc6619086430631))) (q (q (w 0x1ff2190ca311475 0x16fc3fe49f1869e 0x13943f74a3b9082 0xff40f381d91126) (w 0x26da62fc405080e 0x3fc08488910cfa 0x317c3e98063027a 0x11042218383035a)) (q (w 0xd3c41d49b7887e 0x26dc631c86118c3 0x172444486870d46 0x2ea24dbc89b17f2) (w 0x26dc44f86950cee 0x97c12c8bf90c52 0x213c44d85e9016e 0x158c2ff82a30526))))))) (q (q (q (q (q (q (w 0x1b0a4dbc40707fa 0x110422186950cee 0x319648e883a9753 0x19f44624c678cd2) (w 0x4f407f81091122 0x317c14487d300aa 0x1fbc0c481ad06f2 0x2184365889309ca)) (q (w 0x1a8c26e8c6706b6 0x1014203844107fa 0x1a1c5fc822d087e 0x10f431d8ba9113e) (w 0x26dc40585cb0886 0x17fc15382a30552 0x17a420383fd0ac6 0x2fe2462c84f1136))) (q (q (w 0x101c2fc85c3163a 0x2c76106883a936f 0x202c2df8ba98ae2 0x2fe42d1824f0a96) (w 0x319e221867f087e 0x83407f89c304cd 0x1f4c031813d1076 0x21841c181ad18be)) (q (w 0x222440586a318c2 0x16bc2e486290b96 0x293444f868718ce 0x110422188c50cfe) (w 0x17fc15188970bd2 0x101c1fe889b136e 0x20ec54b880a918b 0x3184430837f0662)))) (q (q (q (w 0x40418f49b7912e 0x1f4c5c389c3860a 0x1a8c20c838318be 0x8e433987a90d0e) (w 0x25842b78abb041e 0x15342c385d70792 0x278c44f85af112e 0x445c74c679016)) (q (w 0x4e4080810908d2 0x130c0d68c5f0fa6 0x824185839d0706 0x25842b78be70d46) (w 0x222441d82fd0ca2 0x227c3438c670baa 0x21bc3d4843313c6 0x19cc2d788970a9a))) (q (q (w 0x17e431489b7109e 0x231463185e90546 0x4fc5da880a8987 0x1f4c4b0830b152e) (w 0x6240d6837918be 0x1a8c1a984dd0fde 0x1b1c44f86871076 0x225c26189e118c6)) (q (w 0xa9c15182a90bf2 0x17a4202840707fa 0x2fe2151c823118a 0x9c44f042a98b96) (w 0x93c427427184ee 0xd3c43042779136 0x27fc3e944c38d8e 0x1b740bc8101118b))))) (q (q (q (q (w 0x80c10482110556 0x232a4dbc86f0f52 0x275c3568765004e 0xc3444d875301ba) (w 0x10cc3ad89b712c2 0x202c176886f0f52 0x138c26f834f10c2 0x57c17e86870d46)) (q (w 0xd4c3f782a30686 0x208c2fc88970bd2 0x27861fe8405080e 0x22241f480730ec9) (w 0x226c2de839b13ae 0x10f44b085710aea 0x4244624073887e 0x26dc15586f502f2))) (q (q (w 0x194407380730406 0xd0c0af89e10a9e 0xbf448e831f06c2 0x18a440582ed0546) (w 0xff420383530fde 0x2184365889309be 0x227c34386a3069e 0x208c2fc88970986)) (q (w 0x3132039c5e9080a 0xd0c2a685b102f2 0x93c198889b06fa 0x130c039884e8987) (w 0xd3c1a988610fde 0xbb4151840707fa 0x17e444b84051016 0x9da261c22d1046)))) (q (q (q (w 0x202c26186650cd2 0x1a0447142779076 0x31841bf88608987 0x202c13b82ed04e2) (w 0xcc41bf42719046 0xbb441d834f10c2 0x2316101896084ef 0x110c3438a4d113d)) (q (w 0xcc4631491d8882 0x18a44b082030502 0x225c17685e904ee 0x9de154889b0bf2) (w 0x4ec09f81bf1369 0x1b2c19b88930fa6 0xc2c0398861047a 0x21bc219834f0412))) (q (q (w 0xcc13b884f0cca 0x16c42f4854d0ade 0x17e444b82a91136 0x18a414180550502) (w 0x80c41182ed04e2 0x1202039c83b1016 0x28dc32884dd08c2 0xc1c4f1889f0d0e)) (q (w 0x15bc1cd80731076 0x19942a685e912c2 0x225c154889b0b62 0x202c41182710bf2) (w 0x9c636389e280e7 0x208a13bc20d04cd 0x258444b42a98bf2 0x168a4dbc897163a)))))) (q (q (q (q (q (w 0x110c12c81ff17d6 0x2fe412f843f016e 0x168c2a58570816f 0x226c58e80b70cfe) (w 0xaa444b85bf136e 0xa8c2f4843f0886 0x2e4c3e940b780e6 0x2440c48c5f1076)) (q (w 0x2f443f780db0eca 0x153c26e84e509be 0x2aec2b885770d46 0x101c1fe8893163a) (w 0x22243d48433080a 0x18c0ba813e83ff 0x317c0f087d30fde 0x1a8c26e8545035a))) (q (q (w 0x101c21e844107fa 0x24740ff891d080a 0x2ea20ffc2551112 0x19fc0ff85ad0a96) (w 0x16bc21f84430b92 0x226c54b883a83ff 0x225a0ffc1ff0547 0x30ec3e942a38546)) (q (w 0x12ac25b81ad1122 0x10f4220853f0a8a 0x1f4c62f8382936f 0x1d6c39783551726) (w 0x153c1cf839d0e4a 0x10cc58e85710aee 0x18ac314836b10de 0x17a403985af1576)))) (q (q (q (w 0x137c05b85c91112 0x13744db889309ca 0x7fc42786870d46 0x22242f480730c52) (w 0x227a0ffc0b70b92 0x17fc15181ff13c6 0x18a444b840707fa 0x1ce2f48073016e)) (q (w 0x123c18b83cd04cd 0x2de27f89430922 0x318a0ffc0ff0951 0x14aa039c2a900e6) (w 0x2682151c4ff16b2 0x17fe19982a98d02 0x22441518c5f06f9 0x18bc363889f0bfe))) (q (q (w 0x208a315c8930666 0x18ac317c63905e2 0x18ae039843d0886 0x18ac317c6cb0c5d) (w 0x18ae039843d0886 0x10f403984430c5d 0x9ac15c82668e4b 0x3cc07c87230616)) (q (w 0x30a409e81b11076 0x3fc44480631312 0x11ac47184a9095a 0x1ea421f84330882) (w 0x1c94449868110de 0x16bc430862b0fa6 0x2a1455c8976936f 0x25da4f0c7a90866))))) (q (q (q (q (w 0x1d624f1c7a90866 0x17243af889b0c06 0x138c0318889089a 0x14ac296813d09be) (w 0x10cc4f181b1020e 0x9aa55cc4ff10de 0x14b439a80c7182a 0x27402e81bf06ca)) (q (w 0x16bc43787a91572 0x30ac4f080f309fe 0x20ec48e8c471796 0x199c138889f09fe) (w 0x1c9444989b71122 0x2184187862b0fa6 0x1d3c60989bc8c57 0x1d5c36e86d716d2))) (q (q (w 0x10cc0318b9301f2 0x8e4118886f0f52 0x238a392c9b3046a 0x10fc220867d095e) (w 0x11945f386f8923b 0x13fc18b84910c96 0x1f4c48e88911286 0x20ec4d983530e4a)) (q (w 0x170c2e488971112 0x1ea411882391136 0x227c343866910de 0x18ac42785af04e2) (w 0x1bec07d46f990c2 0x16c03080dd175e 0x26cc13b8353063e 0x1a1c3d4843305fa)))) (q (q (q (w 0x170c2e488971112 0x1c9609785af0cd2 0x1944245c48b0b2d 0x22242e788970a9a) (w 0xc7c392889b186a 0x250c1b0883b05fa 0x227c34385af0cd2 0x1282392c86104e2)) (q (w 0xbf418f80ff095e 0x20ec334843f0882 0x18ac42787251122 0x99c017813a8e4b) (w 0xd8c5d78b63161a 0xc7c18c8c2906c2 0x247643787a90866 0xbc5598a8515c9))) (q (q (w 0x22224dbc7a90866 0x1c8c44b80630b9e 0x1ea421989b5040e 0x40408285af10de) (w 0x2a14185883a93c3 0xd8408289b713c2 0x9c444f8687123a 0xb6a4dbc5af10c2)) (q (w 0x17457249e18e3e 0xd844db826704ca 0x247408287a90866 0x19a4138889f0d0e) (w 0x18ac42785af10c2 0x19a463287250fa6 0x9c637c862b109e 0x110c138862f1125))))))))) (q (q (q (q (q (q (q (q (w 0x9c64308073087a 0x2af42cb823b0da5 0x63c06283cb13c6 0x274c615852b0a52) (w 0x194448380e11196 0x20ec5f383090616 0x10cc51b85ed0bd6 0x1534332886f0f52)) (q (w 0xc2c2d943098d0e 0xc26184883b0d42 0x1d9443682190559 0x2be3d680b5015e) (w 0xcc45ed82a31121 0xc1c51c884f0d42 0x2d621f844105fa 0x14a40c780c50ddd))) (q (q (w 0x232c4e98c2b0a56 0x10cc51b85ed0bd6 0x2d9a21fc6870f52 0x137c2718b8f09fe) (w 0x1b4c36a8011087e 0x3fc05a830d0412 0x10cc06d815f1206 0x1534332886f0f52)) (q (w 0x101420383530fde 0x87c61640b587fa 0x1fbc05a80af0867 0x20ec5f3882306a6) (w 0x101420383fd0612 0x224c2a6880b10c2 0x18e436386cb113e 0xbdc44b889b1112)))) (q (q (q (w 0x202c2e885cb0baa 0x10f4221886104e2 0xc62057c5af00e6 0x29dc2d640b58472) (w 0x2be63080ae84e3 0x19e03386e50db1 0x318a184c1170659 0x10f4221863705e2)) (q (w 0x1ce41180af00e6 0x1252057c65b0951 0x7f412c432d81fe 0x10162a881f487fb) (w 0x290a203cb810485 0x7641be443d841a 0x2f74193443f8666 0x5c429544418652))) (q (q (w 0x1bfc07e417182ea 0x12022d9c0110887 0xee4247462b807a 0x1be605e83d88c5f) (w 0x1c9607980f90db9 0x26623b2c1d913fd 0x42459e47a98d02 0x1f4e264893c8f5b)) (q (w 0xf0425688e31522 0x1054296480b8cba 0xea424148238a56 0x1f6068807c9077) (w 0x3022427c4ad1165 0x29fc430c55d0d2e 0x1f9440c84ed09ea 0x134c32f486d86a6))))) (q (q (q (q (w 0x4f40d8872289a7 0x35c14347239852 0xe424140d781a6 0x2aaa01cc21f0506) (w 0x13340108019081e 0xd3c3f2486f80e6 0xec42c2488986a6 0xebc24143b1844a)) (q (w 0xec62fe83b09123 0x3172449c34f1031 0x17e44a94897812a 0x1cc45f489b8aae) (w 0x2e603980b8913f 0x258a45fc07312a9 0x1cc518491d80e6 0x24e6039893892ab))) (q (q (w 0xb7a3d9c0730f65 0x1cc01142df80e6 0x253e039894e8047 0x29a24b1c0731359) (w 0x1cc533499980e6 0x860398020935b 0x25b200cc0730031 0x1cc4b7496d80e6)) (q (w 0x26de0398b7692df 0x28aa4f1c073177d 0x1cc5d349ff80e6 0xa7e039829e9457) (w 0x3122262c0730989 0x1cc4254a3180e6 0x299e0398c389097 0x316a360c0730d81)))) (q (q (q (w 0x1cc4a44a6980e6 0x1ce03983209293 0x1422190c46b109d 0x1fea427c52f0982) (w 0x303c2524a05940a 0x19c43fb4a7788d6 0x13742414ab98fe2 0x2c7630985a495cb)) (q (w 0xd1a12cc1f704b1 0x8b41934b59973e 0x155c110858096d3 0x2e061cd8ae496ef) (w 0x26ea5d3c1970279 0xeac2414ba98cc6 0x2ed60118766975f 0x155c23586950cbd))) (q (q (w 0x19841a7886910c6 0x2efe33386651752 0x120a5eec0ff0279 0x184c19586c30932) (w 0x15cc1cd869510da 0x218c423820d0b7e 0x2efc1a7886710d2 0x198433286670cd2)) (q (w 0x2ea4097833f0c82 0x12641a788008933 0x2efe12a83288933 0x1612448c4f51121) (w 0x197a5fcc3ad0bfa 0x2ebc52c4c098ab6 0x2bfc54885a909da 0x202c25683c10b92)))))) (q (q (q (q (q (w 0x11ac4cd88570cc2 0xd4c3fc8667114a 0x155c32f480b8cc6 0xae454d872294b3) (w 0x2e4c1358267045a 0x2964457820d17ce 0x202c44685c100c6 0x12641b586410cc2)) (q (w 0x215c44e88830f7a 0x229423588ab1336 0x1df2391c6630cce 0x27cc11283ad0042) (w 0x15fc2be8a311466 0x266c2e1882d0bf2 0x1ef633183530ff2 0x27cc27a80190ef9))) (q (q (w 0x120451889ad1466 0x16fc41685730736 0x1fe43de88af041a 0x11ac391865906a6) (w 0x199c3318641114a 0x8c00c87868e47 0x184c49147bd8042 0x2324415480b8d8e)) (q (w 0x8401183929107 0xecc1d6840f1157 0x214640588509247 0x12624d6c44d0a51) (w 0x126440e8a599016 0x26da548c7230cd2 0x1b1c5fb88c9144e 0x198454888551056)))) (q (q (q (w 0x19a433284990cc6 0x29643f14a918e46 0x2a44391866906a6 0x2a6e1a987f694b3) (w 0x1a543328a9114b2 0x8c01247238e46 0x1e7a52cc0210032 0x2a4600c80210046)) (q (w 0x22fa4d4c4ab1351 0x27cc4164aff85de 0x22942a1850b17ca 0xe0a5d7c6630cce) (w 0x7843df882d15fe 0x198c39184990d96 0x2bfe33183530ff2 0x78427889a9175d))) (q (q (w 0x199c45284ab0d96 0x198c1a987f90cc6 0x26a6391849915fe 0x1b244a588511145) (w 0x1c8c4d486670cca 0x1c8e4d486950932 0x202a044c4f50111 0x1ffc33288110d2a)) (q (w 0x1c8c40984990cd2 0x12b461b44998cc6 0xcc4194472388d6 0x266c3ffc24f0cc2) (w 0x202e42b8ba90932 0x61c0d080cb03d9 0x248c2c048138306 0x214612580b88b03))))) (q (q (q (q (w 0x29624a5c41907a5 0xf6c240499b82c6 0x1a4453049a988fa 0xcbc24d893c95ff) (w 0x184c2d385a510da 0x218c423824f0b96 0x199c334834f10d2 0x202c24c86610cca)) (q (w 0x1ffe3ff84988937 0x1ffc405c81d0fc5 0x1ffe334849b06a6 0x207633286671145) (w 0xa7e1988bc9053d 0x19a442a86611536 0x1ffc33284990936 0x126e1a788628933))) (q (q (w 0x199462747ff8cce 0x18642ae85ac975f 0x304e10486dc981f 0x172c616c6130b4d) (w 0x30e628b86bc986f 0x2e261dc1d702a9 0x1dc61d4c4980ee 0x316e03581549877)) (q (w 0x317630084f90d7d 0x24e262fca611245 0x9542d449399792 0x318e349892298c3) (w 0x301a45ec96d1179 0x8c3bf4c65899a 0x2e2633c0190042 0x1d405c4c6983ae)))) (q (q (q (w 0x31ae0a78155023a 0x1ae2636c0210f99 0x2daa637c6930a2e 0x74405c4b6b8b96) (w 0x8942c14c7183c6 0x1a5458f4c738766 0x146628c80b898eb 0x27e261cc6931871)) (q (w 0xecc23f4c7788b6 0xcd4127832698f3 0x19843858ba898f7 0x199c4528857023e) (w 0x1f6e33184990fb6 0xf4a42bc4991799 0xe6c31b8ba9888a 0x1ac0eb814c98fb))) (q (q (w 0x101a640c8bf18ff 0x34c31b44078092 0x321626e852a9907 0x289c63a8c811009) (w 0x1a5444488931292 0x218c423811f108e 0x19a43338663069e 0x1f2a42bc8570fb6)) (q (w 0x215c24c834f095e 0x8c63647ff8ffe 0x22445f48578032 0x31d451388570f9a) (w 0x1a545198a6913e6 0x1f241a987c10f8a 0x1f6c33486630932 0x76416f40898ffe))))))) (q (q (q (q (q (q (w 0x1f261a987f1104a 0x28843e486611341 0x22433387ff0666 0x19a41a9880a8113) (w 0xe52044c0890ffe 0x47c2578b8d1672 0x146628c86bc8f93 0x2eba3edc15f01dd)) (q (w 0x82436947ff8112 0x1ffc19989a09293 0x215424c87d90cc2 0x22440e86650cd2) (w 0xdc01f83e88113 0x1ffe2af8c608933 0x207627684f51501 0x215633f8257065d))) (q (q (w 0x301a4d0c11712a1 0x1d4c3564a2788da 0x19fc1944a699856 0x2ebe19a8b39849e) (w 0x14aa603c34f0fd1 0xd3c40a41b38366 0x2e6633f8b9898c3 0x31b60278051065d)) (q (w 0x12041c983af0031 0x22fc32d86970d32 0x268451889d118da 0x31841b78c8518db) (w 0x20f427f8c471903 0x19fc1a78845095e 0x22241a887e0990b 0x2a32642cc85190f)))) (q (q (q (w 0xd3c41f4a8d886e 0x3a2642cc851913 0x21b463640e982ae 0x3214418867f1126) (w 0x55e64288311112 0x1aba5ebc1b917ad 0xd443f94c858d0e 0xd14165825a9917)) (q (w 0xd343ef4c8d865e 0xcbc0fe8344991f 0x31260268c4883fb 0x208c29682d71529) (w 0xee43a94c9186ea 0xdd44118c9105aa 0x12c24a4c91886e 0xee43f54c93808e))) (q (q (w 0x323264bc7f7192b 0x65c5b341fd83fa 0x32660e5817e991b 0xe3c43a84ff091d) (w 0x2dbc1354c9b871a 0x327e1b7852a993b 0x43c54c4ca193a6 0x123c4de849508ca)) (q (w 0xd7c25c88370772 0x12bc41e84ff188e 0x211442187fd0b72 0x4bc1a787911072) (w 0x43e6448157061e 0x14a40c880c50389 0x217254ccc2b0a56 0x1ccc25c8365191a))))) (q (q (q (q (w 0x180c27184df0eb2 0x311c5808c2b1532 0x4bc257886309fe 0x1e6442c885f061e) (w 0x21941a9868710d2 0x55c087883110d6 0x2fce1658bf2821f 0xad2646c3450652)) (q (w 0x2a3a651c5f912aa 0x1a9c2ca4ca58c06 0x214419346a78c8a 0x72c63448519442) (w 0x329e1a7883c98d3 0x32a603a81d70295 0xf52438c39710e1 0x208c5a74cab8772))) (q (q (w 0x181c5e789d517ae 0x16dc0dd8b970c06 0x20dc3f0883d0772 0x2d3e3c888331072) (w 0x2142656c4af1079 0x251619a8ca9128a 0x210a5a7c889169d 0x25145a78caf869e)) (q (w 0x32c627f8ca6969f 0x43c0ab87a9169e 0x20dc5b3883c969f 0x47c658834f1086) (w 0x55c25c8b4f01fe 0x32c63d4810e969f 0x32a40a581cb0171 0x2da42cb4cb380de)))) (q (q (q (w 0xee45b4c48f0c96 0x218c25c885d0b6e 0x21a408783351962 0x2172658cb4f02ae) (w 0x47c43184b916ce 0x55c4348cb101fe 0x1ea44314b67969e 0x43c5a78b6709fe)) (q (w 0x2d9e0e58850969f 0x9fa5a7cb4f1889 0x87c5634cb18496 0xb7417580b8958f) (w 0x165a65ac21904fe 0x3742494cb783de 0xd343fc4cb988ca 0x87c416434d928a))) (q (q (w 0x1efc4b6827e9977 0x1df465a882c997b 0x165c1168cbd1976 0x46c0a384930c96) (w 0x1efc19a80ff022e 0x12e444683b90b6e 0x1ea4452834d1162 0x2d3c4358157021e)) (q (w 0x2102087cb4f108a 0x128a0a3c8150bf2 0x196c34c80b30a3a 0x1a0419781fd04b6) (w 0x31c29641579462 0x15345f4884084b7 0xf14197822d0b2e 0x1a04479846b076e)))))) (q (q (q (q (q (w 0x4c45f434d8b0e 0x27444d08a6b0fd2 0x31843f084dd1462 0x20f427f83511942) (w 0x1ff42dc810f069a 0x32043f0434d869e 0x1244323894306a2 0x47c191883d09fe)) (q (w 0xc8e1a7834d01fe 0x224a1a6c5cf1801 0x11320abc11f02ae 0x65c29684950772) (w 0x1cdc1b2809d0322 0x137c36886db0eba 0x30ac54c860309c6 0x218c27f8c471602))) (q (q (w 0xc3c09787e502ae 0x216442f8587021e 0x20c41a986870f32 0x2d5a191c32302af) (w 0x311c6408ca10cae 0x43c1548ca709fe 0xf92154c323190e 0x55a191c3a90b9e)) (q (w 0x32620abcc450552 0x22243f042a982ba 0x27cc40e8c6c914b 0x314433f834f18c2) (w 0x20761a888a502ae 0x2e25a7cb6f04d1 0x2d140c5839518fe 0x1ac461589bd12ee)))) (q (q (q (w 0x128c42e84f90b82 0x11ac5888855076e 0x217c187811f11e6 0x268433f879b0f32) (w 0x137463688929343 0x268443184ff1532 0x43c097816d0d0e 0x21a433f879910be)) (q (w 0x55c40088311446 0xfb20abcc45103a 0x1184247481d88b6 0x2d161968b689343) (w 0x20725b4c93b1241 0x174c1f5481d8baa 0x300603d83eb8752 0x17544b6896916d1))) (q (q (w 0x2ebc0ab4b6980f6 0x16dc1dc8b44975f 0x54c0eb8b66968b 0x13fc5a2885d00f6) (w 0x1ea40ab4b67866a 0x31b619a815098a3 0x31b408d8c3b0171 0x2d1441b807b13d2)) (q (w 0x329c27f834f1086 0xcd40878bc9066a 0x24a25e4cc5102ae 0x11f419a815502f6) (w 0x86c5874c3b8cae 0x251408b83250726 0x1bc03d84271246 0x11fc2768c3b009a))))) (q (q (q (q (w 0x43c5e4865708fa 0xc965d78c8702ae 0x45c08d8b6910b9 0x218c27f8b67168a) (w 0xcd408787a9078e 0x288c434879b02ae 0xcd41928b391062 0x26ec087cc4502ae)) (q (w 0x11fa087c10f108a 0x1f6a0abc427007e 0xb5c559432588e6 0x1c043828b0d0de6) (w 0x181c1c685030222 0xc144ab80470876 0x2d445d8c570b2e 0x16e41ad8239118e))) (q (q (w 0x1f6e2c886b28223 0x251632886a90b29 0x2b5c511c43b14f9 0x2c0c4ab86b30d1a) (w 0x180411685a694fb 0x2d9e54783d2961f 0x282a12dc0c304b5 0x16e460880b518ae)) (q (w 0x3140e34a0b8472 0x2da620e8576838f 0xc925d7c34f105d 0x13fc58243258232) (w 0xf601e83b4960b 0x20ba5e4c9230901 0x12bc6534c3b98a6 0x29f40e18c9098a3)))) (q (q (q (w 0x2c146284a7d846a 0x29f418d4c3b9876 0x255c359868d0d1e 0x29f61ac8943179e) (w 0x117a5e7c10f1875 0x170c319857d083e 0x18ce30085570bf2 0x15dc2b8864b016d)) (q (w 0x18cc433820d0d42 0x30d4434889313a2 0x2a6426e8bcb05fa 0x13fc0b687990d0e) (w 0x21742e0812f10be 0x218c3668831016f 0x43c5e788471002 0x18ce62284b9095e))) (q (q (w 0x274602380490631 0x6de16b81b706e9 0xd6c27f898b14f9 0x1f743f387f10fd6) (w 0x12bc25c83510fc6 0x20c24c5c10f0c66 0x2f3e3f28a7d86a6 0x21924c5c6331316)) (q (w 0x18ce319898b1916 0x1abc27c860104e1 0xc74116864912ae 0xc6a138c67d0632) (w 0x3fc138498b858a 0x2f42138c3c1141e 0x28e435785730bb6 0x19243268303060a)))))))) (q (q (q (q (q (q (q (w 0xaf458a831a941f 0x8e45284c358572 0x23541db8b3e9877 0x2cfe11c85b90b32) (w 0x31460af8bed0041 0x4461ad8a0b0221 0x31841928a310fd1 0x1b5a636c46b18f2)) (q (w 0x26f418c831d060a 0x9c41b83b701fe 0x1fa4138849f0946 0xc9451884f90a06) (w 0x31b451d8c6113a6 0x20cc41c88430cfa 0x4441ad846b0fc2 0x4464178351025e))) (q (q (w 0x9c618e8b2913a5 0xd3c319810f0221 0x1b7a088c34f0ffa 0x18243a9877b0892) (w 0x20bc582883c8893 0x43c1a781111477 0x2a863438aa08223 0xd1444882970031)) (q (w 0x196c236846f072e 0xfc15948919462 0x28c44024b058122 0x17a45824b29864a) (w 0x224c35188351652 0x11fc26e84f509da 0x1a1c582c46b08fa 0x1a842bb4b299062)))) (q (q (q (w 0xea443385bf041a 0x5b43cc8a99016e 0x4bc42f868709fe 0x137424188310736) (w 0x2ca443184ff1532 0x4bc0b686cd0d0e 0x211c3cc885f0c66 0x2de08781111002)) (q (w 0x2f3a263c463098d 0x15da05bc111016e 0xee45b641118736 0x2c7c01246338b76) (w 0x20fc05b8c429653 0xb7461040b7816e 0x2f3e1108bde96db 0x283a5efc21f0505))) (q (q (w 0x283e41b88410b7a 0x70c1ba80c70a5d 0x6ce28181b28387 0xad24d5c5b11355) (w 0x31b6048821f121a 0x12bc51dc34f1475 0x256c10a856e98ff 0x19341818305141e)) (q (w 0x2c0c27e82710d5e 0xe6c1d588370b7a 0x24463c80411082 0x1fa4013806f043e) (w 0x97c63083251462 0x20cc3c8879308d6 0xd443f086871072 0x2dc1a7882f06b6))))) (q (q (q (q (w 0x43c51d810f18fe 0x9c636e86f4842b 0x1254247831715ed 0x256a507c5b70772) (w 0x1bc5634a3b8b7a 0x11de2378477072e 0x20142d18653163d 0x2b1e1d985c70aae)) (q (w 0x112447c86f90a59 0x2b1c43385bd1476 0x1e6442c885f0736 0x120437cc8690c02) (w 0x283c4498a3108ee 0x137427184df06c6 0x2a646238bcb1856 0x21741e187e509fe))) (q (q (w 0x12bc25c835310c6 0x1e6c3cc885f025e 0x2c143f244778d0e 0x11dc431868706a6) (w 0x224c4eb86f8958f 0x21741e18a0f10d2 0x2c041a987e5090a 0xd8c34384ff1856)) (q (w 0x2c7c1c946f9988e 0x1be41d588931462 0x138c26f8a6b0906 0xd4c3f28a9909ba) (w 0x4bc23b8ac709fe 0x1a1c3cd879910be 0x85442380b71062 0x163c35740b7821e)))) (q (q (q (w 0xbf41ad865116ba 0x2de05b8c44821f 0x43c43b848913a5 0x1b5a087c68706b6) (w 0x1a5c5e4421580c2 0x26ea23bc65b0d32 0x2de05b8845016e 0x1ac22c7c41916d1)) (q (w 0x1a237cc68f09fa 0xa0a371c6d30dc6 0x2a661168a0f80aa 0x2b1e17f84690ca1) (w 0x18da57bcb6f0279 0xb0c2ca4b058c02 0x2a1c3b089ac96bb 0x8d45b147618dbe))) (q (q (w 0x2da62f586a2935b 0x2f2603185c104d5 0x31fe23981230945 0x328a640c5f90c79) (w 0x11c60c4c87844a 0x177e2ef87529833 0x25432d847518a1 0x57c4098bd501de)) (q (w 0x322e0de86ee9027 0x32461c683910b25 0x55264cc5e912c1 0x2e8c05c4ca180ea) (w 0x3ba5d1c5d512da 0xa020adc12102b6 0x17544b68ba30496 0x314434b80209747)))))) (q (q (q (q (q (w 0x13ae27584f318a3 0x60a279c06304d1 0x1fa2275c15f09d6 0x6240c1809102be) (w 0xe442b74cbb9462 0x641c44cbd8716 0x2b360d78acc997f 0x2ed2660c15d12a9)) (q (w 0x322a5dac0210032 0x1c5412041af835e 0x2be42a88c570eb2 0x17d45404c8b8ade) (w 0x230c3f44cc38bfa 0x2a7409e4cc58d32 0x331e586831c953b 0x332602781250171))) (q (q (w 0xf2165c2cb07f9 0x19fc3ff403d8856 0x1ffe33b8c0e87fb 0x31fa607c67918dd) (w 0x22443b4c6f8d02 0x1da62ad876890ef 0x2dda44dc5c31135 0x12b45884b778b8e)) (q (w 0x26be33889ae9623 0x2cd240ec0791039 0x12c5464c7f8972 0x270604489c0951b) (w 0x32d249cc3351271 0x16d461d4cb5803a 0x18fe31f86a68b6b 0x321a353c0131965)))) (q (q (q (w 0x28c45fa4c3b8026 0x1f2623587c897eb 0x43a579c39115e5 0x10d40e3410f8cda) (w 0x21b61a7886c838f 0x282a319c6710c65 0x10ec2244a0b8cda 0x2f8e0558be28893)) (q (w 0x2efa3b0cadb0ec1 0x19ec49c4bbf8cfe 0x16d633985b49273 0x2f8a59fc673167d) (w 0x255c18e4be38802 0xc720c9c1950326 0x6560c681910c92 0x2aae00c80231555))) (q (q (w 0x2c563378b151361 0xcba643c15f0f0d 0x15ba659c67f049e 0x1242cb4ccb8bda) (w 0x13ac3c34ccd8096 0x1ec037842689d7 0x13d42768c50999f 0x852409c81319a3)) (q (w 0x248c23d421580b6 0x334e32d86970d32 0xff401fc03f0725 0x155c2e189a50afa) (w 0x335e1d9848299ab 0xf41da8429055d 0x30962ac8c2499b3 0x42458a8b0f0631))))) (q (q (q (q (w 0x2c561cf83d4961f 0xf52560c5fb1581 0x118c2474cdb8ada 0x124266fc4c119bb) (w 0x2d844d84ce188c6 0x338e01e848296c3 0x3396025804507ad 0x2d82673c5fb0c79)) (q (w 0x1a644914b618212 0x33ae2fb857c99d3 0x113a676c22d0631 0x1202227c6ed0eba) (w 0x1a5c5304cef807a 0x33c627a848094c3 0x33ce25488ef09b5 0x2b061d284511581))) (q (q (w 0x2ece4118bb30a59 0x26d267ac4ff1665 0xc6c18e823d0476 0x6c00987cc99ef) (w 0x33ee58286ac99f3 0x2fb267ec0910565 0xa741a24bed8d2e 0x33fa680c76d19ff)) (q (w 0x1a1c5514cff8d2e 0x340e57985729547 0x101265dccbb1029 0x1ebc47c428d851a) (w 0xa6405c47af90ea 0x135447d4875803a 0x34160e08aa891f7 0x2ada3d7c88f0f5d)))) (q (q (q (w 0xbcc6734ab7831e 0x135428d42f388ae 0x845554ce7834e 0xcfc1954d07881e) (w 0x1eec45f882a9a13 0x2d8633a8b60917f 0x11c6238851719e5 0x2e222dc45b1321)) (q (w 0x87c0204bb19762 0x2d2c2b84cf380da 0x4c00e876c9697 0x25b64b682ed0036) (w 0x336a5bccb79081d 0x323c40a4cdb877e 0x2dfe1088b7e991f 0x342e27a84ed14b1))) (q (q (w 0xa02686c6570901 0x325c24a4d0f8436 0x30de1278c36992f 0x2872675c92319d5) (w 0x28762ea82210752 0x60a605c4ed1815 0x325c3f84d1182c6 0x344e2fb863c992f)) (q (w 0x34561c6838f0925 0x182e21d8c270c15 0x298419084ed1a0d 0x15ba190c72308d6) (w 0x63c5d34c278832 0xee42db8596974f 0x31c405b4d178cce 0x1a4459d4d1983ca))))))) (q (q (q (q (q (q (w 0x346e0d081289677 0x1dfa68ec4c90901 0x197a68fc7870b62 0x2bfe2408aff18c6) (w 0x1a25f8cbf102a1 0x22e41e783bd0472 0x2c3407e831f08ca 0x4e409e8d150052)) (q (w 0x199c1a783690212 0x1bbc29783510a12 0x1b6437e86e50e96 0x2ab437987370ed6) (w 0x704295819b1552 0x38406f865086d3 0x4e409e802901fa 0x19ec2e5896681bf))) (q (q (w 0x1b962e88c808a13 0x2a3237ec2471969 0x259e248848f021a 0x26da58ec6771639) (w 0x253c1584a07940e 0x28cc4cc4c63852e 0x25404888711903 0x13fc24a4cb59462)) (q (w 0x3486235847c9a2b 0xd525b4c68916d1 0x1a5c6744d238e52 0x2cf462e849499d3) (w 0xb1c5b14c5d8212 0x8e405a85b5063e 0x1af40d3834696c7 0x16ec2794bb19762)))) (q (q (q (w 0x28fe51f849489e7 0x2b0a24bc4970785 0x6fc09e4ac381ee 0x5740394d2580be) (w 0x349e04a81870682 0x34a62fe85f514fd 0x841c9839708f5 0x34ae20780230032)) (q (w 0x34b604486671079 0x1e6c697c34f0f25 0xeac1d288aa9a63 0x2c4c5e88cca9157) (w 0x2f9c665c46508c6 0x16c1eb4d338ca2 0x23e437784470da6 0x4642524d35937a))) (q (q (w 0x155c4ca447388e6 0x20d467e8804932b 0xa1267eca3118a2 0x2012142c07b0b9a) (w 0x6240c1809102be 0x20d452a4d379462 0x13c405b84f509da 0x295269cc0891a6e)) (q (w 0x76c63480b70522 0x22440c879b1a72 0x12ac53982429a73 0x99c09e82b910ca) (w 0x18c5e484df0906 0x2e1c579839b0e2a 0x15c44b085770da6 0x21642c786a11576))))) (q (q (q (q (w 0x9c5c9879910be 0x2f8a121c20d0b7e 0xd0441a80b908ae 0x255442582b50522) (w 0x58c048879b0bd2 0x191412186a28e2b 0x61c0cf87150ae2 0x83440c825f0122)) (q (w 0x29fa121c1ad0b7e 0x2fb41a380950d32 0x90c402815f17aa 0xd0a121c8191462) (w 0x5ec27a84ed106a 0xac2121c8190486 0x2442f4817f1982 0x204c41a88051696))) (q (q (w 0x137427884f509da 0x34e43e582431a6e 0x16fc3cd88191462 0x34dc4494243841a) (w 0x11b469485828e2b 0xd1a539c4810cba 0x255414882b102f2 0x34dc23b81cf113e)) (q (w 0x219c27885f90f36 0x33f244fc8930486 0x2f5627a84ed1a52 0x29cc1d98b1f1009) (w 0x29ce5188bd508ee 0x20144098c75016d 0x2245188a73044a 0x224c44f824310ce)))) (q (q (q (w 0x204e33b8b3a8487 0xc7c163810b1a69 0x19342aa855318ae 0x345c4ea85990a02) (w 0x199c11c83b90c66 0xe945ce46338b82 0x173c4a9489f89ea 0x15dc5b28a3694e7)) (q (w 0x90e12188309677 0x17429780c704d5 0xee462e4b65837e 0x2b2a5eac6650b6e) (w 0x112c2944bed94ce 0xd044db8c2298af 0x263415882290522 0x1a6434b87bd012a))) (q (q (w 0x1fdc62782f11462 0x1eec2f4882b06a6 0x1ef426e8d2698bb 0x1fdc34c86970d46) (w 0x1a143dd83531056 0x33c262ec25f18ba 0x1a5c3de865b19d2 0x31741a987f70d32)) (q (w 0x1a6434b87bc98eb 0x26dc1a081849983 0x26345b682ab085a 0x61a0c2c09505d2) (w 0x87c3c3815f09ea 0x28c46608095030a 0xd4c627882b0fee 0x61663a88110f76)))))) (q (q (q (q (q (w 0x13c45188aed09d5 0x313c41587f703c2 0x19e435d44eb86a6 0x31d615c8a6e989f) (w 0x33c626e85e9146d 0x33f622c84b50645 0x111431889f70a59 0x18d431c86bf09f2)) (q (w 0x18c61c189b70c2e 0x1a8a4fbc03701b1 0x18c2693c68b09be 0x2b1a318c6c705e2) (w 0x3cc36b4ac78112 0x30a409d831f01f2 0x34a63ab82fd0112 0x34d623584af08f9))) (q (q (w 0x281c14881790561 0x57c0bf4d37936e 0x28c415a82250f0e 0x21a42fc82f11a6e) (w 0x330458f4d398f76 0x34e404880950f0e 0xd4c3fb882b1462 0x343a660ccaf1086)) (q (w 0x1bc5db4d0f848e 0x22b666088ac976f 0x25e636389791271 0x2c7a54dca9b1085) (w 0x210c1a987f7030a 0x26dc2768aec830b 0x17ec2f98b6d0f7a 0x1e1c636821f0122)))) (q (q (q (w 0x1fdc4158a31030a 0x21a442187bb06a6 0x33440c14185995e 0x19e428c4c6d82be) (w 0x210c62e88be8a33 0x61440888ad0ac6 0x21a454d81dd1536 0x220c4344a9b995e)) (q (w 0x233a441ca9b195e 0x22fc4698229006e 0x20ac518856318ba 0x32bc43483530fee) (w 0x210c45681851022 0x58c5038182806f 0x17ec35187bd09ba 0x1eec01b85e90be6))) (q (q (w 0x20ac36388b10d0e 0x21a444183530fee 0x228a01bc843195e 0x120c27f87d9095e) (w 0x2f4426e8a691726 0x1a8c1cd839d0a9e 0x2d4c55d85711a4e 0x1b1c458868710fe)) (q (w 0xdc44585bf0112 0x614408820d1132 0x21a44418843115a 0x321a01bc7b9195e) (w 0x616518818315da 0x1e1c3de809118c5 0x1eec66884f509da 0x17a469b81851462))))) (q (q (q (q (w 0x20ac3fb82f1006e 0x1eec657886906a6 0x252455e40379086 0x12e46004185924a) (w 0x31c40a189ca8f0f 0x1ee617b83828287 0xdc45484eb1085 0x1b60368bde806f)) (q (w 0x1c24079810101d1 0xd9c39a87330daa 0x28943cb87a10086 0x74009801b0efa) (w 0x1db2074c04f00a2 0x4c00d84f5128e 0x2b044a344eb803a 0x1e041a384eb0eda))) (q (q (w 0x74009801b0e06 0x28943df84ff0ca6 0x1a043d8804f00a2 0x6c01284bd0f2e) (w 0x1e5c340801d0026 0x13d423e44eb825e 0x1db44f98a33081e 0x195c27587030f02)) (q (w 0x4c00d802509fe 0x14451287bf003a 0x1e5c34087b1009e 0x1e0c19980b689d7) (w 0x13c0288a2509d6 0x2de3cb8a210cc2 0x28843c183331a61 0xf5c2228a4689d7)))) (q (q (q (w 0x1e0e0f083b900c6 0x1e0c3d386cb157d 0x1e2c2dc87b109d6 0x19fc01b8a210662) (w 0x2894519851f03c2 0x34c4340804f00a2 0x13c405880b70f2e 0xd4c3c040b7816e)) (q (w 0x6c3c980b709d7 0x13c197801d0026 0x103a05bc79700a2 0x764698451f88da) (w 0x13ac026804f029a 0x1e4c00e80130036 0x4140d881388f07 0x1244230847c8f2f))) (q (q (w 0x19a408481390a4a 0x24a23dec4dd016e 0x1284479867912b2 0x1af23ecc053009e) (w 0x13fc3be87f78d8e 0x6c23e84610922 0x204626e801d0026 0x74009801b004a)) (q (w 0x7b4058851b0f62 0x2c43d881090152 0x743c18cf90fb2 0x103a054c0b70cd2) (w 0x1b0c30781890856 0x2014241835b0efa 0x2a427288110f02 0x1ec408480b10a36)))))))))) (q (q (q (q (w 0x33e433484dd0fb2 0x6c01280b70f06 0x1374489801d0026 0x7b626e8a6a8153) (w 0x4437f84e501f9 0xc14292813d0052 0x26c45998c410606 0x2dc08487a10086)) (q (w 0x4c00d80250f62 0x195c23e4811803a 0x1ef40f688110152 0x9426e87d90f62) (w 0x1e0c67c80130036 0x170c3db40a9803a 0x2a345fd83cb1476 0x18042c887bb0892))) (q (q (w 0x6fc32384631602 0xd8c47685290922 0x1e8402184ff1a2a 0x42417e831f0586) (w 0x7b605b86691882 0x1b0c2d687d30a35 0x19dc058805300a2 0x7b43be84850c26)) (q (w 0x1e0c67c80a90f26 0x74009801b004a 0x1ef607c8b208797 0x1e9c07483eb0f6e) (w 0x12441dc850109f6 0xb0c029804d1172 0x8e43c5823b1882 0x2dc08482fd063e)))) (q (q (w 0x4f401486d481d3 0xd9c0df87350272 0x1e843d58043141a 0x66c0d8852a87d7) (w 0x2b0c074846507d6 0x7b41e580370476 0xbf4620831f0586 0x4c00d80250f26)) (w 0x2dc08480a90cd2 0x3a600e878319f2 0x7b605b835706d1 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(8,14794586003383372529668),(12,128657491853445),(16,128657491853459),(17,128657491853475),(18,1008895386771816544),(27,1884262),(28,574470677118281420653844545669),(30,125357748953229),(31,887299847174111366),(50,9740061028098951421956),(51,1582206226354241226135316910358532),(52,9740205152083120300036),(54,70124191570778093304029317),(57,7563944286425543966854),(62,756693258285949060),(63,900803498022609028),(64,900812294115631236),(65,584376915744717109950485201029),(68,974901),(83,14942214005766452543494),(84,123159798931549),(87,9261373532570748764310),(90,463904850170945558),(91,1105974),(92,95668115996806),(107,8560230603689764896913),(111,5598247143644374144471299155763222),(116,9224380961927623008320),(135,4685936913316963606581),(136,887268507200036900),(137,10256777044239291965458),(147,819742003801809042),(148,963857191877664914),(149,963870386419859607),(150,963870386419851410),(161,65591346981557735961862278),(163,15905620020),(171,1026939476390772901),(172,1270067323734286354),(173,945856537733341331),(184,53332622417941),(190,75566571584509400610848925),(194,1416234807144242382560597720137242237185605636),(200,572024230804463647),(201,4686004453566807531547),(202,4686004453566807547935),(204,53332488216599),(215,118477608307068424572575750),(217,572010485164548127),(219,292768063391244305),(225,436899745752399889),(226,1582186419313723367543556622385158),(227,237708969987889299084955287558),(228,1947304459941199242945950717706246),(246,2738437286702721154986178366349328),(254,9224480048819228442774),(255,9076798001593970114583),(266,1582208708279871308746537518120969),(287,10846928735012546469922),(288,10847144907794660253730),(289,105563652882473),(290,8560077475255120322696),(300,819750800968704165),(301,53332622581777),(302,1035927981531652258),(304,10846928735012479344649),(312,222855202038946936513196244996),(314,534841180249096177518981341234),(315,3837377660033761067016),(322,69822882502617717389164697),(326,737844303674773939675023573027),(333,16779141295),(335,1107991623487529117),(337,58337459990928342710452311),(340,87421711753356),(357,100067035119783),(364,23575861470592067547824134),(367,7121267466302190198918),(369,70125077104573321095487640),(377,1153049061714403473),(378,70125113998062017867710609),(383,14647012061241271173124),(388,9076626847212990832787),(396,34088551759894),(400,9224480048271620382877),(401,1031443075883933894),(402,118208037331091),(406,680108421227929670),(420,9224425974836636172442),(421,15771918490),(422,129757741654169),(428,436896996973273119),(451,1153027619828375712),(452,3286111874179291240596150509764612),(457,887298196832829572),(458,109412279795844),(459,950348591616016516),(460,1022406185653944452),(464,1459208065542299652),(465,1459221259950268420),(467,125909249663177),(472,1044961021390069893),(474,1026932878649892996),(477,179226167279687),(478,179227241021511),(479,179227241136199),(481,14362935495),(482,15436677319),(483,15436792007),(495,74357719596934553291792550),(501,183773415445792589616739995296497175543826),(509,14942340130748496445506),(510,1044962120432017571),(511,923326993851793540),(514,3726467505962992566307),(515,252563344060155608334577418256),(516,986377388634980484),(517,1058434982672908420),(519,128657491853447),(529,1153052362061488304),(531,1026939476390772868),(537,8707655931444424056965),(542,3984965149811403989012),(543,869295345208893593),(544,828762947891454104),(545,14757629461542836781060),(548,18445188629502782599727253331441336326),(550,1513254010118275088),(551,237708971168674583382570696710),(557,9445795925764081000593),(559,1008921229187940496),(564,1787978535861379090),(568,5172633493307874108342654270357656),(569,9076770979995400216723),(571,16846201052),(581,292185285143130405016711774231),(587,122610110759111),(588,8560226109437932511365),(589,117660629778485),(592,999917878962077846),(595,1044961020786090153),(609,999917878962077879),(610,7121271971552024567942),(611,4501428942933745917978),(614,1810651),(617,1108009768114151634),(624,572010485097168925),(627,262472305979671133941301526556),(629,729668911339962421),(633,3800358068347996520473),(644,1148544913740587177),(652,77380661420831975073251462),(653,1008928926708973726),(654,1144037465621479582),(655,128657022091399),(704,8634121187518869880996),(711,468429892825489444),(718,128106528039079),(723,1071984270166769830),(725,8781690628810659405990),(729,163423802475829895813851561988),(730,495452590638030889),(751,33551455076002842580369454),(754,1941739),(767,118210453495961),(772,1648378493627318318),(773,38085258972452033805811718),(781,1144045712696983726),(789,120960373072005),(791,4353895523839958990921),(792,77077728732925247171379297),(793,2089328375840758014932640925556742),(799,4686026994657910317094),(851,55617007930405251917725829),(857,69826371108926),(858,468414498119122961),(863,140754603065566),(864,869292046204256390),(871,14351864145614343290884),(872,14352044320389790793794),(873,14499438098204019703812),(874,14647012050793696116740),(875,1582191373794258791636246970105860),(876,14610172612439680614406),(877,14794766178158820032578),(878,15089733908562725355524),(879,15089787958356128956422),(881,1460496911638618596537382763282436),(882,9445764404414980137129),(883,3350793),(885,3219725),(886,14351918195407746891782),(887,14462598659850004201478),(888,1801489334743490578),(889,14794640053176776130566),(890,1837518131762454546),(891,1315893708236805254329856215789287278739849222),(892,572022030372397118),(893,3219733),(894,55617339989819574940057736),(897,53332622417945),(899,3350807),(900,3219739),(901,1107991623487398038),(903,3252517),(904,3285285),(905,3350821),(906,8117432171532124684341),(907,3252519),(909,3350823),(910,3219755),(913,118211258949789),(914,123615100264523036400721926),(916,3219773),(919,3350845),(920,3187007),(924,3350847),(925,89070240825351),(927,3219781),(928,3252549),(929,3285317),(931,3187015),(933,3252551),(934,3285319),(936,32947139744651717431099458),(937,33551602663466231138893870),(938,14610298737421724516418),(939,436879402505281544),(940,14499618272979467206722),(941,15053020595190753755202),(944,172881056634402425068398018199786461724678),(945,89070240825423),(946,869289847180992665),(947,900808995714924616),(948,125907840114851),(950,94568872820868),(951,1108003718182658195),(953,1004372544080232510),(955,756693807639068712),(958,1144003375592931454),(959,1026909785281298532),(960,729668911339962396),(961,14496768135),(963,1031434828875374745),(971,436879402505281556),(975,963859390498111574),(977,126456052408487),(980,118209782292633),(982,33249297426088228964196377),(983,529870376669163829950157144080),(985,1148524018590261382),(988,140750441750688),(990,454892702778204165),(996,7932928714642730197138),(998,729666712316706840),(1005,4685936917165657014311),(1012,89070240825396),(1015,1053962173263609884),(1019,1148555360443547841),(1023,1148547113099509926),(1026,864780198695960640),(1029,106115086336028),(1033,140203505017042),(1038,972888033719558289),(1041,53332622811168),(1050,8043699256026075586624),(1053,125908847100105),(1061,8043573144790947397772),(1063,866596112242180292797012377630),(1064,6789226070776260771984),(1065,9371972910221762240575),(1066,127005875363990),(1067,1053962173263577112),(1069,108312365498509),(1072,15772475565),(1078,127008425639989),(1079,9224480051020802130082),(1080,990880988262350980),(1081,986377389238960260),(1082,94019184214160),(1083,34088551882774),(1084,8412471988114417819676),(1086,16846094541),(1088,11409809565),(1090,468418894219214865),(1092,12886179893),(1096,972893529599877254),(1097,12886310965),(1099,7563957798874498990237),(1101,127008962584749),(1103,112713432015001),(1106,12886179868),(1109,1053962173062619270),(1113,1031445275444134089),(1114,436899197472735261),(1115,423386197889835030),(1116,391858252256043033),(1117,4058752127206357917737),(1118,69822255308815611099938950),(1120,2150158270771006118228631549427716),(1121,1126035161941237907),(1122,90716957892709),(1123,463904850171019305),(1124,140750441783456),(1125,1416263397510015110796392331513835558891732996),(1126,109964048269365),(1128,53332622442525),(1129,8707732492637753811089),(1130,4058752127205888016406),(1131,16778518685),(1132,193140408490553001469529890820),(1133,75318694191126),(1134,126457260343401),(1135,13422362689),(1136,14765719699),(1137,1108007568621101254),(1138,9445777926758532939921),(1139,35667370430758769427669033),(1140,1108007568621101206),(1141,1004372544080232558),(1142,572010485164728352),(1143,100065961246871),(1144,125908847050885),(1145,1108004270018969750),(1146,1044961022195687588),(1147,14497235013),(1148,2150158270771006118235229424582662),(1149,122606016749714),(1150,9445804950007913652393),(1151,128106594336820),(1152,8412440461270913384512),(1153,10335994003),(1154,124809335472324),(1155,56631627382820),(1156,833258850064269364),(1157,69218419556783805007446152),(1158,11879653440),(1159,15235481796),(1160,8302007716801951219848),(1161,14765744344),(1162,109962438172777),(1163,8560158545546373832840),(1164,828762948092846230),(1165,828762948495548566),(1166,106114751643782),(1167,34088551882790),(1168,574469467638996418572978274436),(1169,128658230165701),(1170,30240126828564),(1171,1044961022799585444),(1172,2023578),(1173,101167351939222),(1174,8523368657784919367830),(1175,128104446623796),(1176,140200082071702),(1177,572022031244599351),(1178,1062977070912282820),(1179,1031425481348817032),(1180,1148518521636069520),(1181,8560118009301034098824),(1182,15235514584),(1183,905311496300576904),(1184,16778649773),(1185,572024229395619902),(1186,2576158204948905274243567503949862),(1189,3837341646082565283910),(1190,999887088878067862),(1191,7121240444705097097350),(1192,10537320595),(1193,1062977070778040521),(1194,97318390186118),(1195,69825297104947),(1196,139653010940059),(1197,499958389490360388),(1198,35738288791561),(1199,1744450650320982405170890815881220),(1200,59380540940324),(1201,869292046472691846),(1202,1153061707910537414),(1203,2393576901411878191349221695012880),(1204,1044945627757355141),(1205,129208187396292),(1206,11879653534),(1207,8523265057397478129798),(1208,1108014716520554694),(1209,1044961022799323269),(1210,1031445275444134093),(1211,193137991266166129909121024006),(1212,1148524020133863577),(1213,3800358072196287201288),(1214,981870491076845714),(1215,93468958580882),(1216,9076622336466537906322),(1217,3800484172986323378212),(1218,64874877435911),(1219,69823915520289693616095396),(1220,328785314464317460),(1221,4353931535042644164655),(1222,8707786537483153735837),(1223,6161744002556537618502),(1224,9445795929614049476777),(1225,455615133428830169469295992983),(1226,1062976521021759652),(1227,90713266470932),(1228,119860459053203),(1229,8634085144973324542048),(1230,328785314934104084),(1231,3578997135614385790996),(1232,950324398870159430),(1233,3579096243393221804052),(1234,129757876101284),(1235,118207836004499),(1236,120960373563591),(1237,531485236082286662),(1238,1582191373794627735529869023584265),(1239,463926292795432998),(1240,391847256133091353),(1241,454893802491289620),(1242,1582191373794443236556237485244420),(1243,869290396399935622),(1244,1925274),(1245,139650862661685),(1246,3837359656632314044433),(1247,135804451750084),(1248,30240126844950),(1249,531454995149824019),(1250,14497276100),(1251,1008927276233425048),(1252,995381289220677764),(1253,869295345141883030),(1254,1148545463832297670),(1255,70125113957525223174881433),(1256,4161200135),(1257,69826907979838),(1258,531478088451285062),(1259,127005204226211),(1260,792728653515743372),(1261,1144045712361414830),(1262,140203236565190),(1263,1053962173263708200),(1264,1747431843080552464),(1265,1044961018974019717),(1266,1076482915011870838),(1267,9076793500193768792262),(1268,1107986675685253289),(1269,74357129233564152391721113),(1270,9076798002144061104275),(1271,8560262142083443769353),(1272,11274821672),(1273,1925293),(1274,140754602934447),(1275,62870636617056572025176197),(1276,9445881510651823202480),(1277,11544002613),(1278,9445602260534743597208),(1279,7932928714643535429766),(1280,106114214789273),(1281,463904850171043881),(1282,1026915284315185189),(1283,7121222423708645408902),(1284,7121262964352367198360),(1285,4685936913316762279977),(1286,311984466314865308045613858822),(1287,8560081976655523119113),(1288,29620711947609596695445539),(1289,680083678659026964),(1290,140200685994144),(1291,2089114),(1292,123708011552925),(1293,2576128491667288936085706539925510),(1294,125907571679401),(1295,140754603131115),(1297,33551602663442038795665414),(1298,140200014823574),(1299,122060556427421),(1300,995408229403304106),(1301,9076626847213527654544),(1302,1153027619761160345),(1303,16778633379),(1304,11611168925),(1305,1794205),(1306,14698127507),(1307,8523710556),(1308,486445941139071012),(1310,1031417784297619619),(1311,631424986976139860375411146774),(1312,1058471818326024355),(1313,3984965149811403948052),(1314,3837386668332527419400),(1316,8781690607368437842089),(1317,4353823444802960932889),(1318,140203706269879),(1319,8781695141208057897161),(1320,4353927054535982620710),(1321,62870636635070970534658181),(1322,2089130),(1323,1794195),(1324,1053965472738410592),(1325,945868633502228650),(1326,1794207),(1327,7416383839136856023180),(1328,135255702675666),(1329,67103352950441143751065734),(1330,999920078253867162),(1331,1067479020399337635),(1332,2576168112700570624422408457125954),(1333,16846127320),(1334,117659959255191),(1335,3763523139640452431888),(1336,1582191373794258791633498526580740),(1337,129757741859017),(1338,125355601207443),(1339,609135416070086952840190148760),(1340,128657491853484),(1341,999917878961684551),(1342,12885426205),(1343,1053962173263904832),(1344,128657491853364),(1345,3837107435809445978117),(1346,436871705521192977),(1347,2576128492272046993798200480104454),(1348,4353895527687310065702),(1349,463926291654434857),(1350,3763460089245669244944),(1351,2576128492272047016320048250077190),(1352,1053962173935091798),(1353,1053962173263822902),(1354,262470492148165809933201719312),(1355,486445391383273513),(1356,8560081976655387877385),(1358,9076622264439532625928),(1359,1062976521022054601),(1360,69826907758642),(1361,8523792463),(1362,292768063391211537),(1363,3837233542096906035205),(1364,6510207008),(1365,75566940577960761782059142),(1366,2147688455),(1367,4353900032386247475235),(1368,3837251552646923583513),(1369,468400752277372933),(1370,292756517445337105),(1371,34636696854548),(1372,1035945572509343772),(1373,486445941138989091),(1374,118479416146543790589607942),(1378,468400752277348360),(1379,65965413987461547400656257359443705860),(1380,3837377657284981891077),(1381,1062975419295498403),(1382,119686534126683053747281926),(1383,247607957051727731906119254020),(1384,19607695129203419520865495694713159684),(1385,140202900938967),(1386,51987721358538431929761808),(1387,100063477383175),(1388,31433584114150981452881941),(1389,6510313551),(1390,3837283095438648746009),(1391,220690126978818056),(1392,752698978318211617057430175752),(1393,1819489437118480400),(1394,14497120349),(1395,688320655740185639014228967432),(1396,1071984270166646947),(1397,1071983718397567139),(1398,990887036516016261),(1399,257510570782376071020819980296),(1400,386269332112014665571836854288),(1401,250093812170447533423001124868),(1402,1153061708850094302),(1403,3579091706258489786385),(1404,486447590608248900),(1405,33551602663466231138893873),(1406,499956736397221924),(1407,9408947489009454252242),(1408,572024230268117079),(1409,572024229194113079),(1410,1062977069368344687),(1411,3837386668332997222408),(1412,1044961022128496804),(1413,391847256132993049),(1414,14499438109751106387972),(1415,574474000999981850562608422937),(1416,1040449724912951449),(1417,262469585527588075253608267780),(1418,3837377671030823256069),(1419,184665178854596613),(1420,38387305919409498479984711),(1421,571992890495377430),(1422,1148545463832297638),(1423,16778502291),(1424,454892702778163205),(1425,8707854107422362206348),(1426,212947450041573385342862540804),(1427,115462211403929),(1428,9224380932242285822048),(1429,8671001134076987064454),(1430,436884902143983641),(1431,35667370430758769427931209),(1432,896281203341713430),(1434,118761350307973),(1435,572022031244836955),(1436,127005942538409),(1437,7748204527491295780900),(1438,4058752127208035762198),(1439,67103352950386161659338793),(1440,2576170576490284032236265043787782),(1441,120960776331460),(1442,55617339742085306919870537),(1443,887268507200036962),(1444,17115392654439071734999309483184955408),(1445,486445941139406884),(1446,14765670469),(1447,31435650401695414199042065),(1448,21103644591356310488466182758950109190),(1449,3984965149812410720297),(1450,486445941139406916),(1451,14497235037),(1452,137453316014231),(1453,119687567288492211101597762),(1454,35667370430758769427734575),(1455,132043018380990154376873807476548587151364),(1456,391851654649405465),(1457,160630393045845194110829033518820856348681),(1458,31435650392684366317953041),(1459,172881056776391677436787119654297764478982),(1460,7181475932),(1461,9445804952208480247977),(1462,788225053888381068),(1463,53332622319625),(1464,140754603163879),(1465,127008962355369),(1466,1108007568553877702),(1467,1040457421158719657),(1468,70730204007087599359598727),(1469,1108014716520554662),(1470,129208120172745),(1471,119989614136321549866778630),(1472,14496276549),(1473,119687235224564391571881990),(1474,972878685253345416),(1475,22972247214591635689095172),(1476,572010485097562141),(1477,53331682893845),(1478,118210789040281),(1479,4460688068079215394915491723432973351153713170),(1480,572010485164761120),(1481,454892702174224403),(1482,140200686059696),(1483,38387453524891685003911241),(1484,1040432681274597526),(1485,328791912003870725),(1486,120959769542809),(1487,117658147291287),(1488,3578997148809330630676),(1489,60755311661705892692476038),(1490,70125113957525223174865049),(1491,34636696854536),(1492,941309501624598596),(1493,1022384193541914674),(1494,4686022498754461417503),(1495,12214345782),(1496,9445881521099733336198),(1497,14315110302044345597968),(1498,1053962173263970376),(1499,70126146975193350909665413),(1500,8449514110450958409861),(1501,572024229798092847),(1502,35667149065317487313469462),(1503,127005942538403),(1504,70124486732196270763475077),(1505,8560118007651766509701),(1506,8560118009301034123397),(1507,53331682893849),(1508,328789163828871193),(1509,69826908110942),(1510,105563317248024),(1511,9113754549483296104617),(1512,2150185509078721673959301611405318),(1513,3837359656632179630088),(1514,77380660758732454326886425),(1515,436900845800628241),(1516,436899746289295377),(1517,999917328065290387),(1518,83015275585544),(1520,67405547480326508163293320),(1521,619032891349254385142416416901),(1522,1144042962843959422),(1523,3837377684774920298501),(1524,125908578615497),(1525,2023594),(1526,8449590678241492107427),(1527,900812295256481924),(1528,65289890294415920385376392),(1529,126455314186407),(1530,9371936876480968237182),(1531,1148555360443310255),(1532,1044961021390069924),(1533,130857454854279),(1534,3837359656632313913361),(1535,125909316739225),(1537,1062977070777958596),(1538,1062977070777917636),(1539,89070240825409),(1540,1126035162142490787),(1541,14698127500),(1542,463901001746030614),(1543,1153061708313092311),(1544,4685936917165052977193),(1545,1012665479947595263106229518340),(1546,119988322805682997972582406),(1547,328785314934104086),(1548,212949262803023434589264822288),(1549,10256777044239291965461),(1550,144128933380644872),(1551,14832099436),(1552,792729753295814796),(1553,743181909983707269),(1554,129208187396260),(1555,3984965149814424313933),(1556,436871705521209361),(1557,572024230804963375),(1558,1148545463832068262),(1559,120957017776285),(1560,8707894650265644073112),(1561,8117486221324723634308),(1562,4686004453566807679023),(1563,1148544911861538985),(1564,1153061708849963223),(1565,1031419433027993733),(1566,10201079832),(1567,684600474036846640),(1568,391847256133115929),(1569,123158187999285),(1570,15033958496),(1571,69825498636350),(1572,905319193217540233),(1573,743153319124181090),(1574,53199119402182096639008866),(1575,1153061709118554327),(1576,981896880563921043),(1577,105565330522165),(1578,274854729019128883985483579438),(1579,436900847076057105),(1580,1148541615004516551),(1581,7969822190145161535621),(1583,9224480048271821783237),(1584,1409089),(1585,71335294196267611172470918),(1586,122060489244829),(1587,1053967671761666148),(1588,783714856385847430),(1589,534855083523274103454310801542),(1590,95118494507155),(1591,999917878961954963),(1592,869290396399902854),(1593,1062975421308838021),(1594,30830781559936236193562640),(1595,9445881510651353235601),(1596,125908578615429),(1597,1040432130579177622),(1598,589330793883374830065117896774),(1599,115462211051653),(1600,112161797152915),(1601,8781713156152967176329),(1602,69826908110910),(1604,15033172033),(1605,9866295829585907323077916081015823115552981106728),(1606,9224480048819295674536),(1607,11544002625),(1608,531485236149411907),(1609,64877494984711),(1610,7379400247656378327068),(1611,569517102982024565017628868630),(1612,130299040931876),(1613,963840147165290563),(1614,31435650401695414199025681),(1615,436900847075991615),(1616,7969822195093433688209),(1617,8449387998665067561094),(1618,21103746035596512866925192324785225734),(1619,14362001473),(1620,6789163013784072274065),(1621,3837386685926861209608),(1622,119307279974452),(1624,55617340003333672759754888),(1625,127005875314838),(1626,990887036314558598),(1627,35667149065323534627414051),(1628,531472589483319315),(1629,120957017759796),(1630,59380608049219),(1631,318540521038896236604414160520461632536580),(1633,1067479020399337524),(1634,9076816018188281086004),(1635,973056536625236998775969464324),(1636,968374536876777616),(1637,144297005587189144928536317850731700862980),(1638,531481937547378695),(1639,8412688190591131132041),(1640,121507645989011),(1641,138004079018200),(1642,71335146784458353721622662),(1643,125908847100037),(1644,564561111473924030507882152068),(1645,6612335433154843671788973482876936),(1646,531476439183843398),(1647,531475889428029510),(1648,531476439183843350),(1649,1026941675816681613),(1650,57179973951495),(1651,123160269340827),(1652,16846201029),(1653,8634121187518869881037),(1654,91813382119446),(1655,1026941675414028429),(1656,15906611327),(1657,7231902892548143808645),(1658,4685909891718998056985),(1659,19608202219155280939571775580621897732),(1660,89070643503128),(1661,584377823914875376269286883422),(1662,125909182521542),(1663,1925283),(1664,1126029111002808452),(1665,17282012691426659095524608977703845892),(1666,53331616079897),(1667,1126035162478100684),(1668,9076662876010144006294),(1669,1053965472939352160),(1670,16577691844),(1671,70126146975197199670255779),(1672,120960977207453),(1673,9445777926760882086064),(1674,4686004472810408820758),(1675,463924643527991334),(1676,76773209737630265895862390),(1677,963858841145106578),(1678,122610245058756),(1679,8486529183691675041897),(1680,14765719767),(1681,216058330251292),(1682,436889297707253777),(1683,7248552027),(1684,1967586870149645954648578988359688),(1685,1053963273715253452),(1686,1753207),(1687,1105985),(1688,1572999),(1689,11145265872911853645257592385191572159207764672518),(1690,14765711513),(1691,71333744593204226173411462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469771,get4 s2469771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331c1ba82b90ddd 0x13ec06081ed0632 0x4f4295852f0052 0x7041ac88ed0272) (w 0x1eac021810901d2 0x4c00d80250f42 0x19a400e878319f2 0x60a074c0a9016e)) (q (w 0x7b64ac851d0992 0xd66029804f11e5 0x1e041ac867903d9 0x13e429581ad036a) (w 0x13c07487b10942 0x6c01280b100a6 0x743c18cf90026 0x21f420740a98152))) (q (q (w 0x2a605486970d32 0xdc074c591063d 0x180424883df0c9e 0x1efc58084ff1a2a) (w 0x196432986850d2a 0xd6605b810900a2 0x2fec61485cd0f15 0x164430087bb151a)) (q (w 0x193c323831f1602 0x3454248836106c6 0x2dc08484ff19ea 0xf8468e43698792) (w 0x2c43618bfb0a36 0x1eec1e5c6130cee 0xcc2b743df8152 0x6fc57b43e192c2)))) (q (q (q (w 0x2e9c01486e28943 0x1a163d08043156e 0xa401589250f25 0x3e43c946e3816e) (w 0x1a141c486e30276 0xf7c11c823b0942 0xda43be83c9090a 0x6c01280a906b2)) (q (w 0x1194230801d0026 0x26c4084831f0586 0xf7e05b86690c9e 0x1bcc39b81c106cd) (w 0x1a163d582c30086 0x4f401486d700d1 0x1bb437086850272 0x2dc3d087ab0086))) (q (q (w 0xf2c05447838586 0x15bc20e8b128797 0xe6c1d487b712b6 0x1eac0218b3d0902) (w 0x1f4e26e864b08c2 0x347c3ecc3a90901 0xf2c01b823b0fa6 0xa4060852f09ba)) (q (w 0x1e0c0df8139027a 0xc7c1ef8501090e 0x118432784651362 0x1df41e48109090a) (w 0x94054835906d2 0x19a400e80130036 0xbf43c943cb816e 0x162c243c31f07bf))))) (q (q (q (q (w 0x121a2c5c0b70cd2 0x147a243c0b70cd2 0x30c424085f108a2 0x6fc060852f09ba) (w 0x1b8c2e988d907d2 0x121c16182390f16 0x14c02687ab0752 0xf2c24885010792)) (q (w 0x12f4009801b004a 0x19a408480a9090a 0x114600e8cf9016e 0x343435e86250d85) (w 0x121e029804d07d2 0x121c1cd869b0add 0x30429784dd0baa 0xc4446c8651037e))) (q (q (w 0xf2405b87ab0586 0x37a188c78b0a9a 0x1bfc09c852f02ea 0xfac0d780df8182) (w 0x2c3416383890022 0x192417e8303060a 0x1b8c188831f11aa 0x11443db8b630a9a)) (q (w 0x1e843d580430b16 0x22e41ac83690efa 0xf2c248850109f2 0x4240548485097a) (w 0x9405b866919f2 0x5d600e80130036 0x1eec33b86130d85 0xd641b4877d02ea)))) (q (q (q (w 0x12f41e5849109f2 0x33e408480a9090a 0x6c01280b70cd2 0x26b20bac01d0026) (w 0x6be05b87a10f56 0x8f43dd85cd1859 0xc4605b805300a2 0xe2400881bf01bd)) (q (w 0x6bc3c583110dc6 0x19243268303060a 0x5d44d88c410632 0xda43be87a10086) (w 0x12f41e584910a02 0x33e408480a9090a 0x6c01280b70cd2 0x1e4a06fc01d0026))) (q (q (w 0x2da0bac0b71882 0x1a1418f41af87be 0x4243348175035e 0x4f40df8501016e) (w 0x4241e5849101be 0x2a424284bd06d2 0x2dc334802519f2 0x37e00e80130036)) (q (w 0x37c3d884ad0151 0x1eac0318d2882eb 0x28320d7c0b70f42 0x12a40f683118d4a) (w 0xe2411d87bb0cfa 0x13c09d80f901e6 0x2c402987ab0086 0x7040d881bf035a)))))) (q (q (q (q (q (w 0x1ec423581b50f02 0xc7c06f82c30f26 0x33e405b8669063a 0x74009801b004a) (w 0x1eac021831086b3 0x1db414b8b788087 0x6c32983451466 0x12a2188c01d0026)) (q (w 0x80c021831103da 0x1e2c1ac8137124a 0x1e9c2358793035e 0xc7418f82c302ea) (w 0x19a40588053009e 0x6b406f87b1016e 0x1e040e081b1037e 0x740128cf9036a))) (q (q (w 0x7b20bac0130036 0x2852021c0b10086 0x245413440b185d2 0x1df43b680b10f16) (w 0xc5c02182bb06c2 0x743cd80130036 0x37c3d884ad016e 0x82c53840438152)) (q (w 0x2c605b87a10f56 0x2c8467b85cb0f75 0x1e843d585d10f6e 0xbdc14141af816e) (w 0x247c058878b035e 0x6b4028804d0086 0x7043cd81b1037e 0x6c01281b50f02)))) (q (q (q (w 0x249410181350026 0x7467c81750262 0x1f6a021c0b70cd2 0xcc1ec83d50a4e) (w 0x1e843d5891f19ee 0x1e2a026c1bf016e 0x1341b08b490622 0x19e401b87bf0b6e)) (q (w 0x1e9c02184a90cfa 0x1eac027846b095a 0x1ec405480530f42 0x6d43c081bf01be) (w 0x4d4009801b004a 0x5d409889250406 0x2dc334801d19f2 0xe0417b833c8087))) (q (q (w 0x10c3c9404d8706 0x25ec63a82668087 0x2912027c0631792 0xd0432f405180c6) (w 0x1eec52d854b0cfa 0x16f4483890d0ae6 0x11ac3db8229076a 0x74009876d0f4e)) (q (w 0x14e1cd82030036 0x1e2c15882d31791 0x14c4918221052e 0x2a425687a7138e) (w 0x302c3b680df0f62 0x6c07b8781030e 0x1e4c10189250026 0x2c605b801d19f2))))) (q (q (q (q (w 0x61c058857b00a5 0x4c00d80f70f02 0x1e4c1018925138e 0x12b405b801d19f2) (w 0x14e06f87b10152 0x34a41338b5f07b1 0x8843c5891500c6 0x271c1cd8053007a)) (q (w 0x1e9c01287a10f56 0x37c3d880a9095a 0x80c05b8cf90eda 0x6c00e80130f26) (w 0xa5c178817c80a7 0x13d420785f30d2e 0xdac3b6805309da 0x249407b87811a62))) (q (q (w 0x2e6c009801b0406 0x12b43d380b70f26 0x33e406f87b10152 0x103a021c043003a) (w 0xbc44c682ad052e 0x28cc20740539466 0x1db402985f30bf6 0x1e4c1a987811a62)) (q (w 0x10c009801b003a 0x103a021c0b707be 0x103a029c4ed09ea 0x6240c1809502c6) (w 0x1db40ec89f300a6 0x4c00d83530f02 0x34c43c98043003a 0x99405f82668087)))) (q (q (q (w 0x2a6535834680a7 0x1e3c0218a190f35 0x74009801b09d6 0x18f2009cd2f0f26) (w 0x313a00dc2f70ba2 0x161c341401d8d2a 0x2c62e180368087 0x186a05bc5870789)) (q (w 0x161c1e340df8b0e 0x5f62ab803682eb 0xda0d7c55d006d 0x184c01b41ed8b3e) (w 0xd662d180368623 0xda1b4c5a9006d 0x169c01b43898b4a 0xf1e2d68036878b))) (q (q (w 0x1e8a12ec58704b9 0x172401b43cb8b0e 0xfae2e2803687bf 0x175a207c67f006d) (w 0x173401b44518b0e 0x13ae2e38036890f 0xda28fc5cb006d 0x19dc01b45578cfa)) (q (w 0x93e12780368abb 0xda2afc55f006d 0x186401b457b8c1a 0x167e30a80368b17) (w 0xda1e0c3c1006d 0x92401b425584aa 0x16862d080368493 0xda126c24d006d))))))) (q (q (q (q (q (q (w 0x94c01b425784ae 0x168e496803684a7 0xda2d2c987006d 0x27e401b45a7939a) (w 0x16b62c388dc8b53 0xda2e1ca49006d 0x2bac01b45c595d2 0x172654f80368b8f)) (q (w 0xda2e5c96f006d 0x2dc401b45cd93ba 0x18364d280368baf 0xda309cb7b006d) (w 0x259401b461596fa 0x186e52780368c33 0xda312cb73006d 0x275c01b45ab8b56))) (q (q (w 0x19de43080368c93 0xda33ec86d006d 0x161c5f9467f9136 0x1a1663d80368d07) (w 0xda1fec3fd006d 0x1ffc01b469b96ee 0x1e0e49a80368dc7 0xda3c5c5871571)) (q (w 0x2dac01b478f917a 0x1e6e63b80368f27 0xda3d0cbbf006d 0x215401b47a39732) (w 0x1eae58880368f4f 0x32320fec58703f9 0x2ce401b47b18b0e 0x1eee66a80368f6f)))) (q (q (q (w 0xda3dfccb3006d 0x25c401b47d3961e 0x161e2c38c968fb7 0xda3ffcc37006d) (w 0x142401b4811963a 0xa1614280368a13 0xda409c813006d 0x93c1b44037932a)) (q (w 0x127a415c51f081e 0x6442954843895a 0x202c42348558a06 0x21a6023895e90c3) (w 0xa441a08be30171 0x5ec4b18897056a 0x1084216809102ba 0xeec557417b8026))) (q (q (w 0x2e600980b88683 0x2552436c0131239 0x4c3d9487f8026 0xb7e00982de8f67) (w 0xffa441c01314c5 0x4c4a743ff8026 0xe5e00983969117 0x2482205c0130815)) (q (w 0x4c20448978026 0xe6600983988813 0x258a1c9c0130725 0x4c43948998026) (w 0x172e00985ca90e7 0x26da44dc0131655 0x4c4ff48a38026 0x131600984c49153))))) (q (q (q (q (w 0x1ca360c0130d81 0x4c3c740738026 0x22b60098c6a8f1f 0x21c2458c01318e1) (w 0x4c65148718026 0x224600988909173 0x1eea45ec0131745 0x4c55547bb8026)) (q (w 0xfe009803e917f 0x22aa467c01318d1 0x4c65a48ab8026 0x24560098a0691bb) (w 0x318a48ec0131761 0x4c68c49218026 0x18c60098630925b 0x146249ac0131a6d))) (q (q (w 0x4c0a145198026 0x11ac2ab865e8027 0x251e207832e8287 0x11841e484bd08f5) (w 0x125424884a1151a 0x33d4084836106c6 0x22624a4c4ff0a42 0xe1e1c3837f03a2)) (q (w 0x9dc15d80bf00cd 0xc7c50181971306 0x19e11c82fd0112 0x2e205fc11b0171) (w 0x93c142494f8522 0xcd43db4285866a 0x256608d832692ab 0x21ba4afc3370d82)))) (q (q (q (w 0x21cc1a3486f885e 0x259625685a292c7 0x1ae24b7c51f0789 0xf0423946b98622) (w 0xdfc0e8886c92e3 0x2c2447a84809307 0xcdc4e748f58752 0x26562ad8398930f)) (q (w 0x5d24d2cad31245 0xcc43db49ad938a 0x1e3c03d83c2936f 0x172a4e2c3350ffe) (w 0xb2412c49c783c6 0x273e0f18ca0939b 0x127c35f80b70621 0x27762e7892693af))) (q (q (w 0x29ca4fcc40f0651 0x17d415949ff82fa 0x17545d242b3852e 0x209c5188b28940f) (w 0xab41668634942b 0x286611085f90ba2 0x24542fd85f31335 0x3442510c827126a)) (q (w 0x17ec2f98a591a16 0x31b40124a3b904e 0xba45108a3b0866 0x32244138a3110ca) (w 0x21961a987f28867 0x67c49544338866 0x10cc41f492b8342 0x14665fb85188867)))))) (q (q (q (q (q (w 0x116e22d8c990f35 0x22c412589931395 0xbac16e80b88f37 0x5fc490899a85d7) (w 0x32040124993904e 0x26344138a310122 0x222a4cdc827056a 0x5ec4c94a3b8542)) (q (w 0x24449a81891846 0x30824c9c8271476 0x22660e688a31132 0xda2155c88b0555) (w 0x89444c4a45876e 0x237423b8189142a 0x222c1564a15904e 0x334414b85f51136))) (q (q (w 0x222e4138a151a16 0x226e4bd83cd1515 0x85a4bdcce90689 0x1b3e367870d0616) (w 0xb6a44dc89b120d 0x28560618721159a 0x8a2432c88b10c9 0x17a4518899b1326)) (q (w 0x229c1a98a970fe6 0xbc4219880f10ca 0x10ce41f8c43104e 0x232441382f11441) (w 0xd4c41f480f904e 0x203e622880f0fe6 0x219640786c71889 0x31b46858aed0049)))) (q (q (q (w 0x1fcc5188a210cee 0x1b34178843306a6 0x20fc4328827101e 0x10ce2448650804b) (w 0x14ba244cab71759 0x11f23f9c44709c6 0x1a45d3480f9122 0x2e0c2718b5a904f)) (q (w 0x10ec2c9483f9552 0x2242dc8865886e 0x33f425a89ac9117 0xbdc4c348918752) (w 0x1ec4858820914f 0x242c17688209217 0x6d43d987ec9217 0x10e421a852d035a))) (q (q (w 0x22743e880251327 0x242c3e88d0510be 0x221c5518891004a 0x21942cd85b7045a) (w 0x202421d84370112 0x16c4432459b9116 0x166e044859b112a 0x1eca445c0891545)) (q (w 0x22461a7885f03c2 0x227444883530fd9 0x17e441048919116 0x153444a854b14e6) (w 0x11ac240490b8b36 0x10d429484dd1337 0x223c1e9839b0872 0x242c44385b70c5e))))) (q (q (q (q (w 0x166c3258891004a 0x10e421b84350112 0x123c32588648b37 0x242e2e08adc9123) (w 0x275a4d6caa31139 0x11ac2ab85110d8a 0x14a24ebc59b111e 0x10e421a84af15ca)) (q (w 0x14a426e84809443 0x223c2478461086a 0x10e40448a219442 0x244442f4a47886e) (w 0x275c24a80ff069e 0x22745238025096e 0xe6c21c84371116 0xf5c1e980550112))) (q (q (w 0x10d42e0890b0fa2 0x1f42488c3c9086e 0x1ecc42f8d051442 0x10dc04481730fda) (w 0x10e421a8529113a 0x28920b9caa9035a 0x93c3ff8a4d093a 0xbf4247884d111e)) (q (w 0x10e421b80890c9e 0xf4a4ebc59b0622 0x5cc1cd8437086a 0x2254312882082e7) (w 0x20242cd81730b7a 0x5ce0448aa31222 0xc4430c8c590d7d 0x147c445889d0d8a)))) (q (q (q (w 0x244440483c90b36 0xda0b9c173004a 0xf041b440378442 0x643b143698aae) (w 0x339a30cc0230042 0x1a541a38617003a 0x78436388a313ea 0x12d401247b38f66)) (q (w 0x7860f08024896b 0x92364c6c90049 0x1b2c01244b7896e 0x77e0ef80248d97) (w 0x920edc1db0049 0x1b1401244f189e2 0x13be27780248d8b 0x9222ac4550049))) (q (q (w 0x144401245338a66 0x143628680248a23 0x92287c50f0049 0x14dc01245158a2a) (w 0x144e28980248a6f 0x92298c5310049 0x14e4012445988b2 0x117622e80248a73)) (q (w 0x9229ec53d0049 0x12ec012453b8a76 0x12c625880248977 0x92255c4ab0049) (w 0x79c01245358a6a 0x13a6274802483cf 0x92285c50b0049 0x74c01241d583aa)))))))) (q (q (q (q (q (q (q (w 0x73e0e7802483a7 0x920f4c1e90049 0x152401241e583ca 0x14fe29f80248a93) (w 0x922a1c5430049 0x150401245458a8a 0x962a380248a83 0x147228dc5210a35)) (q (w 0x148422f451d8a42 0x12f629084bc88bf 0x7aa27bc52109ed 0x148436641eb8a42) (w 0x129e2e884a68a43 0x289a2a3c0ad1259 0xcc41c046cd89da 0x244625989709117))) (q (q (w 0x229a496c337139d 0x19b468a48a78baa 0x25c6338862e8cdb 0x1e6a4c1c3331305) (w 0x19bc0c9479b866e 0x10062008cea8327 0x652028c5bb00a1 0x1e2c2c3418f831e)) (q (w 0x161e33a8966832b 0x33da2ddc66b1689 0x79c2a4478b8ce6 0x167c31d49678976) (w 0x1eba4e7c0b910da 0x116431e49f58a22 0x10e421b88909443 0xf0442148918ce2)))) (q (q (q (w 0x199c2e689ac944f 0x291c2db8890948f 0x29262de8890948f 0x18c42687ff1011) (w 0x2a8c1eb8109113a 0x22542de8a49092a 0x221c1e18667148e 0x12dc25a888f0fa2)) (q (w 0x10e421b84350956 0xf4c23088f6948f 0x10e421b8435091e 0x293652385bd11ef) (w 0x293e22a84ef0a7d 0x13a430c8af51359 0x29343d785571a42 0xfc405280a3013e))) (q (q (w 0x291c52783f707ea 0x1862526c887112a 0x1ebc57a8311181e 0x19843318667113a) (w 0x294051809f149a 0x293c1fb83f507e2 0x199c4d64661948e 0x18542bd888f0d7e)) (q (w 0x116429f84e90c32 0x19865238a4f0cc2 0x16c42a6866510c9 0x2a8a330c8950cc2) (w 0x13a430c47af8cc6 0xea42e7853f12d6 0x19845238a4f08b2 0x2936274847c8cc3))))) (q (q (q (q (w 0x22444474a5988da 0x2bd42ae86790b6e 0x1ebc44e8a590c32 0x19844438a47149e) (w 0x22460b988388cc3 0x198c33389f51139 0xfc405280a3013e 0x242a04fc3f707ea)) (q (w 0x11ea051c437086a 0xe9a052c4c909a2 0x29430c84ef120a 0x12d41d485cf12d6) (w 0xfc4448888687e3 0x153443243f18cc2 0x16a443f882087eb 0x2a8c44e851507ea))) (q (q (w 0x27c1f8889508b2 0x79c0a743f78cc2 0xfdc47b88868b53 0xfde4478661013e) (w 0x42444e87ff1099 0x28c40484951546 0x125c3e888871492 0x223c1fb84b7096a)) (q (w 0xfc444a8439086e 0x26b2051c661013e 0x198404f80a30a22 0x185445583e48147) (w 0x116425a850b0782 0x18ec13983c487ef 0x2e42878618892f 0xe9424b859f0af6)))) (q (q (q (w 0x198440e83e507da 0x152224bc459096a 0x2940d1861909de 0x198403c83dd0172) (w 0x132448940a5896a 0x167c05283ef1156 0x125c22c84b50cc2 0x29445583ee87bb)) (q (w 0x18ec4b682e50a1e 0x116425a866107ba 0x14544d640a5892e 0x2942bd863b12da) (w 0x16c4404888708b2 0x28c2d785bf0b7a 0x198404f83f1112a 0x204c0be89a4813f))) (q (q (w 0x1b1444e40a388d6 0x173204fc09f0f5e 0x221c2db80a30786 0x2a8c44e83d30752) (w 0x10d41cd83a9110e 0x123c44740a5886e 0x1374240846108d6 0x10e421b84350a52)) (q (w 0x29605282e5813e 0x2e721eecadb013d 0x16c41fa43f189ba 0x34144c9885e87eb) (w 0x125e551889d013e 0x125c3e883f107b9 0x42413a87d087bb 0x8b4426831f111e)))))) (q (q (q (q (q (w 0x14244eb861b07b6 0x6b418885a71022 0x10ec5e58aa9113a 0x221c1ef809f0872) (w 0x14a20b9c59b02e6 0x20242df8b530d42 0x10e421a883902e6 0xe6c0528895013e)) (q (w 0x279c455409f85ca 0x24f42ab83c10c2a 0x29444a83f5095a 0x240a0b9c2e5013e) (w 0xd4c3f68161065a 0x157c0d787631156 0x27c21c84370b36 0xf741d58173111e))) (q (q (w 0xe6c1e9409f9072 0x27c44385bd05ca 0x10dc21a80a5112a 0x27c0448838813f) (w 0x135c26c865e813f 0x5ce26884d2814b 0x9d632683150b2d 0x20ba172c9831459)) (q (w 0x89a18ac4f917b6 0x1522196c015003e 0x27c46c43db88aa 0xfc604f89b487bb) (w 0x1d521fac09f0db1 0x27c3764435813e 0x29e04f80a6886f 0x1bca21cc09f0ddd)))) (q (q (q (w 0x27c36f443b813e 0x134604f875a892f 0x1b6a269c09f0eb1 0x27c36844d7813e) (w 0xfee04f83fa89b3 0x1d42273c09f09cd 0x27c47c4509813e 0x169e04f8abc8b37)) (q (w 0x72230ac09f15a1 0x27c37b41c9813e 0x186e04f8a0c8c33 0x1b5a330c09f1625) (w 0x27c5e846d1813e 0x1b6604f8b8e8daf 0x25da0e2c09f0389 0x27c57946db813e))) (q (q (w 0x1bb604f8b408dbf 0xb62377c09f1831 0x27c10a42d9813e 0x1bce04f8c8a842b) (w 0x1e2a37bc09f16a1 0x27c6814751813e 0x113e04f844e8eab 0x2a523acc09f1181)) (q (w 0x27c699475b813e 0x101e04f84068ec7 0x18ca3c5c09f1995 0x27c0c24633813e) (w 0x19e04f8066830b 0x72204fc09f1429 0x1b541fa40bd817a 0x1cfe39f83a08393))))) (q (q (q (q (w 0xe843d7c7410869 0x155c2358a268fa3 0x5842768c328fdb 0x1ae23ffc4010042) (w 0xbec1c146b98aba 0x1d343b5480983d2 0x210c1ef83f68e9b 0xfde23585570782)) (q (w 0x204623684e91165 0x273a2c0cc250b01 0x204e36581e903aa 0xfa40ec4d50a39) (w 0x19dc196882183f2 0x25ac2f886970bce 0x20e60be857b184a 0xa0a3bac7750c11))) (q (q (w 0x144435e407980f2 0x175451048438cf2 0x217e0f08382909b 0xfb2432c0ad08bd) (w 0x7a405c488788b2 0x21fc31c488f83aa 0x225633189d29123 0x8e42dc810911a9)) (q (w 0x22ce1768990913b 0x1ae2460c4ff0b75 0x77c05c46b98a1a 0x23de2db8b2e91b3) (w 0x184a305c2c50c15 0xfba47cc51f049e 0x22a2482c5d508b2 0x23da454c68113d2)))) (q (q (q (w 0x249a4bbc5dd0bb6 0x10fc22049838ba6 0x17cc490443f868e 0x24862cf85c28be7) (w 0x2f924c8c20f1505 0x24414b877d146a 0x28c44c682b5055a 0x57c0bd877c931b)) (q (w 0x24d40bf417b9462 0x5ec5f249359476 0xa9449a417b82c6 0x26320bdc17b0686) (w 0x31920bdc17b05e2 0x10b45f284cb0992 0x1cc5f2417b82f6 0x228c0bc81630522))) (q (q (w 0x5ec5fa8915033e 0x1df404885f282f7 0x5ec201840d18a2 0xbbc42d417b9462) (w 0x156415982ad0b06 0xad2152c2970bea 0x2842159c2ef0116 0x1b5436f82070606)) (q (w 0x40411886d28993 0x132e5868cc70636 0x44c38086fb01f9 0x1d2c1a045f381ba) (w 0x42408283f507e2 0x82c07c89248683 0x20b40bd87f89147 0x2f409d417b86a6))))))) (q (q (q (q (q (q (w 0x1b2c1bf40bd8272 0x2c1a48ac33105ee 0x13fc12d493585ae 0x264e0f38384931b) (w 0xc5c68b49a58d96 0x654323864b1286 0x13fc24283c912e2 0x934458837c832b)) (q (w 0xcdc17b851f078a 0x26345a749ad8c02 0xf3c57049b589fe 0x71421b852d0e3e) (w 0x26b43ee85c1136a 0x18bc2478491062e 0x12141e1812f06d6 0x13fc61587850792))) (q (q (w 0x250c1b18b010cc6 0x7d460a8354935b 0x1784570805b0daa 0x2c044d686090c96) (w 0x1cb438f87790dda 0x10dc05383f51046 0x1f044da81c50876 0x4240858313062e)) (q (w 0x1f9c31985c109fe 0x1f941b083630f0a 0x83c3fa405b86b6 0x1c7c16d80b104d6) (w 0x8543c284370da2 0x8341aa41f58fce 0x1b7439587450746 0x9ac20c80330daa)))) (q (q (q (w 0x112c4c68c5707b2 0x85430083c503ea 0xc7c580822d0462 0x1244327864708ca) (w 0xd6c1b1836100b6 0x18cc2e084ff0cd2 0xf241e187850fce 0x31541ec405b890a)) (q (w 0x854224852903eb 0x434085831b058a 0x1acc4ab868f0d1a 0x18cc02d8943116e) (w 0x19a43c287e70b82 0x1d2c3ba405b89fe 0x191c346848f077a 0x178627f89430d66))) (q (q (w 0x7d236ec0c50a51 0xf142d785e116de 0x14a41168601076e 0x191c24785910892) (w 0x4344ab831b058a 0x326c359868d116e 0x250c34789d1090a 0x9020fac4ff0cd2)) (q (w 0xf6410a8065000a 0x1bb437087190832 0x7d421b80a70b0e 0xf1422485af0a52) (w 0x8b416283b70b22 0x1a34300831b091e 0x43408586470d1e 0x22dc4a186b312ae))))) (q (q (q (q (w 0x121433489d11936 0x2102032ccf509fe 0x1f1c3fe88370f0e 0x19142c68b00821b) (w 0x856245894483eb 0x13fc32581f5091d 0x85610a831e83eb 0xc4e32783130921)) (q (w 0x112627f898d1939 0xf12245c5db0c11 0x123e11683171662 0x1f1a2c3c6dd0a55) (w 0x12143348b9d1292 0xc4c10a45e18752 0x19a411c85b903ea 0x2c02323c06509fe))) (q (q (w 0x424189849501d2 0x19a40ba8647021a 0x1a1c03284ff090a 0x1784678895281d3) (w 0xf24074817d07d6 0xbdc1be40e98ac6 0x161c2f68760821b 0x7121f5cb69146e)) (q (w 0xef4296866d0212 0x1d743a78603089a 0x13fc21b84970b36 0x2e7451988aa877b) (w 0x123c18f81090f8e 0xc4c2ec860307be 0x164424a45e18c02 0x7d42d88215062e)))) (q (q (q (w 0x19a427f80650626 0xd842f08752862f 0x138c3f083171066 0xfac26e84e509be) (w 0xd8c27f86691602 0x2104343806506c2 0x20cc3c883c901d2 0x111c263859a81d3)) (q (w 0x28dc294816f0bb6 0x13fc27288d117ae 0x33842cd416f8d0e 0x176c0e284470212) (w 0x28dc29585870a52 0xd8c1ad84ff0cd2 0x169a263c06506c2 0x6b465d45e19a46))) (q (q (w 0x5bc26384dd0fc2 0x2c04032836306c2 0x1e4407488370d0e 0x112c2f0464f9066) (w 0xd6c27f864f0a5a 0x1941b1836102de 0x3a441b86871602 0x1942074c8330f22)) (q (w 0x11f423089710bbe 0x131c26e84df09c6 0x121464d86a906c2 0x13fc03283131926) (w 0x16c3ee416f8cd2 0x16242c8821480b7 0xd841b18a8d03ea 0x125410ac4ff0626)))))) (q (q (q (q (q (w 0x162627f81090942 0x1f922efc74b0869 0x12f45ab45e18486 0xf2426384610c9f) (w 0x121408485890922 0xbf456b8aa100ca 0x13fc5e58353061e 0x131a2c4c66901d2)) (q (w 0x2a8424283c90c9e 0xd4c18782fd15ae 0x13fc5e5849108c2 0x1f3a263c66901d2) (w 0x16441e284c707be 0x270424a822d076e 0x3a427f8bcb0c02 0xef2263c5890cd2))) (q (q (w 0x8540e289d51046 0xd841b1835b09fe 0x2bb40488898842b 0x1f1451887cd0932) (w 0x93450443bd888a 0x60c0ae80b90592 0xf141de852d035a 0x26844d442c98c02)) (q (w 0xf7c16443bd876e 0xef426380ff12a2 0xd6c3e587c10176 0xd4c10a858709ba) (w 0x2a841878ad71796 0x16243e7806505fa 0xb2633484ff01d2 0x19443eb84610fb1)))) (q (q (q (w 0x137416481f5062e 0x2a843e782150b0e 0x1a1c18782fd15ae 0x19433484ff1796) (w 0x7d607483530b12 0x7d41e484bd02dd 0x19a427f8bcb090a 0x14aa0b7c0e906a6)) (q (w 0x12420fac587038a 0x1602164c4650216 0x2814323817d0162 0x237410180e90ff6) (w 0x2b5c0fa84dd02c6 0xd6c1b18361061e 0xbf4097835300ca 0x5bc33484ff01d2))) (q (q (w 0x280426e81890306 0xd841878ad703ea 0x4bc1a9835b06c6 0x19a427f80e905fa) (w 0x19fa1dec06502de 0xf1643c87eb0c8e 0xef43ef805b0fba 0x3a41a9816f1402)) (q (w 0xf7c2478262877b 0x1fac3238b6f131a 0x19402d87dd042a 0xc3c17e8ad71542) (w 0x18041a9816f025e 0x19a407484ff1796 0x98c2d7848e8923 0x1945b7898d0892))))) (q (q (q (q (w 0x19a427f8bcb0c02 0xa413542638c8e 0x1c7c2e080fb05b6 0x169c21b82150df6) (w 0xd841878ad704c6 0xd4c032835b06c6 0x2a840b7812f1796 0x249427f82c905fa)) (q (w 0x1dda07dc0e90cd2 0x1fec5188aed18da 0x28041de849101f6 0x4bc1a981f509ba) (w 0xc3c17e8ad702de 0xd8c1b0866901d2 0x3ee27f806506b6 0x137407d87150fc9))) (q (q (w 0xd841878ad703ea 0xd4c032835b06c6 0x3a417e816f025e 0x170a07dc66909fe) (w 0x28641488867062e 0x224c467880105da 0x1a9429087e50486 0xd4c07d8bcb0c02)) (q (w 0x19a4074816f09fe 0x1fd2032c06506b6 0x65418b87eb0f0e 0x180424285c302ea) (w 0x1f7c458829105ce 0x76433484ff1796 0xd4c0b780fb00ca 0xf14248419581d2)))) (q (q (q (w 0x1f7c0ca805b0fba 0xd4c07d806503b2 0x232202dc0e902de 0x79c3ef80658d96) (w 0x1f9207dc05b1112 0x6561b586cb0702 0x65207dc0fb0fc1 0xcf402e813d035a)) (q (w 0x1f9c187825f0da2 0x6563f087c11382 0x6b410ac6cb0f71 0x3cc07c81950fba) (w 0xd8c3c28361017a 0x1f8458d87e510ee 0x16c07d87c10212 0x3b452d87ee8487))) (q (q (w 0x91410f878110e6 0xab2122c2910506 0x1844122861d04fa 0x1f7c148834305a2) (w 0x20241bf81d50172 0x15436582f7042a 0x6543ee8243027a 0x8b405e80f301f2)) (q (w 0x27043f2836306c2 0x4243f08b1b10ee 0x16c3c280fb0f82 0x3ee365885e817b) (w 0x78407d8c2f10d9 0x90e02d819589e2 0x1522122c4b50079 0x532131c4b508b2))))))))) (q (q (q (q (q (q (q (q (w 0x9241b4407180e2 0x11bc1cb42c98abe 0x7940e980b885cf 0x106c20b83d2862f) (w 0xef62e988f486d3 0x257c08d82730295 0xdf400983350d82 0xdf2139c013066a)) (q (w 0xf1619a895f0f36 0xcd449680bf029d 0x9cc1e2824b1162 0x9ce3228594817f) (w 0xc9a1e2c5d11081 0x9b605f833504da 0xcd44e588b10295 0x2fc10f881e891f))) (q (q (w 0x1d9c10c881e8923 0x9bc19a83090922 0x4c1be4491817e 0xcd4248865702ae) (w 0x123a009c0bf04f6 0x86c009427b822e 0x88c0094491817e 0x2fc13d84910ece)) (q (w 0x79c25b81548027 0xcd446088248447 0x2fc10f80b7171a 0x182c59e4491936e) (w 0x12444164499977a 0x88c05f8979043e 0x2302248c013066a 0x88c4db84c7866a)))) (q (q (q (w 0x8644124223866a 0x4c05f82230f3e 0x9ec4db80b7171a 0x25e441640138922) (w 0x1df2111c0bf0432 0x1244009822312f2 0xdf2009c5d504f6 0xcd4247811b0d82)) (q (w 0x4e00989171162 0xdf2111c2d11161 0x9e419a826d0282 0x25b2009c0bf0026) (w 0xcd41238d0f12b2 0x5060378bc0817f 0x2142136c2dd1961 0x195c195427982ca))) (q (q (w 0x333a13cc27901de 0x195432b82010436 0x91c19a89e90532 0x20f4009849a84f7) (w 0xb7624d883c8533 0x52a247cca90fc1 0xa62248c0750a8e 0x7940a942998f52)) (q (w 0x246c353415380ea 0x56a24dc335191e 0x1a9c05c87e908de 0x56e19a87e1091e) (w 0x181c301818b0b35 0x2e5c428882317ae 0xcd4422854709fe 0x1a1433887911066))))) (q (q (q (q (w 0x16dc4988299116a 0x52c0a884b9106e 0x6ec342833500de 0x19ec24882788297) (w 0x24640a587e90656 0xa643428671066a 0x2464193824b02b6 0x176c462414b866a)) (q (w 0x2ec03a849904fe 0x2cf424a85011272 0x25b44d783b9045a 0x121419a8837138a) (w 0x52c08d80ff0f22 0x199c2d786a51082 0x35a0adc5d50532 0x25a41f687e9048e))) (q (q (w 0x6ee03a83350972 0x26bc11682f9050d 0xcd40ba81bb106e 0xa640a58117090a) (w 0x27140ddc0751082 0xa640a5811b090a 0xa1a0adc93902b6 0xbe6125833512da)) (q (w 0x20dc3f488c107f9 0xbe403d806f0786 0xbe614c8485066a 0xfb64aa88c1125d) (w 0x46c08b833505f2 0xa640ad88450296 0x211419a83ec85f3 0x1e3a0adc29902b6)))) (q (q (q (w 0x2e403a815b0376 0x52c08d833505f2 0x2fc5db87e882b7 0x17440ddc33512da) (w 0x52c08b811b02b6 0xcd425b81528297 0x12ec44341538296 0x9e43f4415b80f6)) (q (w 0x158c19a83c5017e 0xf140dd40bf82a6 0x158c05f81170236 0x6ec08d849a817f) (w 0x158c19a83c5126e 0x2fe05f806f002a 0x2e40ed826d191d 0x12dc5c2815503ca))) (q (q (w 0x323a0a9c3350296 0x5540ed8153043e 0x54e19a814b096e 0x54c3f486fd191d) (w 0x2e140aa811703b6 0x52c25b833502a2 0x45c13d839282a7 0x76c278814f0906)) (q (w 0x6ee03784b7066a 0xa3c1008cd9121d 0x2cc175824b0432 0x1fa42378cce83cb) (w 0x2fc0dd8c8f03ca 0x1bc03d814b096e 0x74c0a7406f82a6 0x1d403780b90236)))))) (q (q (q (q (q (w 0x52c25b833502a6 0x2fe38d84d080df 0x2ea2088c2030221 0xf0c1e3414b8736) (w 0x6ee1768a0682a7 0x179a0adc5d502b5 0x12ac69041af835e 0x9fc45e807e83a7)) (q (w 0x68400a801f0456 0xc9c1c28d1b03d2 0x110449441e58662 0x23ca136c3290457) (w 0x9ee09182798956 0x9fe365888f0709 0xbae1f784ad02e9 0xbe6073810908d1))) (q (q (w 0x1472193c4b70b51 0x20841a243c78352 0x11f4535848308de 0x168c1e388e287db) (w 0x156c4c143c78782 0xb2624382c887df 0xd745dd863f0d65 0x14fa1fec607046e)) (q (w 0x10742b7444188b2 0x123e449881488d3 0x4a45cf80b30691 0x165c162823e8253) (w 0x2d0a1a4c3bb0b26 0x294412744918956 0x100453c4499845a 0x123c3d989fa8937)))) (q (q (q (w 0x16064db87fa8a8f 0x1f122c4c5ff0f89 0x349c39286cb05ca 0x18243a9830d0ef6) (w 0x15c457e864d0a9e 0x20a45028abb0b1e 0x1fec247881b0f1a 0x5f441c849a8b23)) (q (w 0x1624412449b8162 0x139c2688b010e4a 0x19342a784c1061a 0x2aec2c785710d5a) (w 0x126c4148a050b22 0x206c3c689b70ff6 0x123c351808906a6 0x16262a3882d0d0e))) (q (q (w 0xa7c24c8653087d 0x2584502890d0662 0x123c044836b1052 0xa6c3ff876c887f) (w 0x278c68786550ca6 0xcc42e8829f098a 0x1266247836b121a 0x20944368b0101f5)) (q (w 0x123c329868111ae 0x149460b40fb8d0e 0x2e7c19081d3103e 0x7f419980ff0f8a) (w 0x137424783470f62 0x126407d84770ff6 0xd4c3ef86ad087e 0x1a1c35184dd0112))))) (q (q (q (q (w 0x11ac62f848081f7 0x1ec40fe8333173e 0x2a5c4148477068e 0x28cc247829f0ff6) (w 0x29e42fb85828643 0x10fe14e81f91246 0x10fe21f88f10ed9 0x15bc32884190cc1)) (q (w 0x15341088209060e 0x209421f882912c2 0x194c3408345163e 0x180c19086550cae) (w 0x28cc26e858901f6 0x1e341a987df0d46 0x151c41686870112 0x16fc2d8858081f7))) (q (q (w 0x16e424d4321891e 0x20a451984990ff6 0x3ee07d89fb0642 0x16e440f89ff1051) (w 0x50a190c5c10b7e 0xcb43dd83c319d2 0x27fc058860d0afa 0x1b5404f443f82fa)) (q (w 0x262409e80f901e6 0x8cc11b832f01fe 0x18c5e48267045a 0x1e342ff86810f8a) (w 0x337204fc48f1036 0x25dc1b485090a0a 0x72223bc81b0772 0x262469280f901e6)))) (q (q (q (w 0xcbc24f80ff0956 0x8cc11b819b09f2 0x165435786ad045a 0x1a1c04485dd0bb6) (w 0xf620cdc68108d6 0x160a0e4c41b082e 0x248c17f84671756 0x2984101820b182a)) (q (w 0x17bc25f8771013e 0x18c0cd81c90a12 0x11ac3408b8d0f8a 0x207c05b8477104a) (w 0x1a1c044881b0f1a 0x66e2b185e90642 0x243c256812903f9 0x7ec196822718fe))) (q (q (w 0x30142c286550cb2 0x173c1d48a7312d6 0x17a43fd843f0336 0x215430383ea8253) (w 0x66e3438b0109fe 0x1b2c0f084f104c5 0x1d8430386188393 0x17fc3e28b6510aa)) (q (w 0x1a840e4819b104a 0x22440d878d0792 0xc842a3882d0d0e 0x123c2f585ed0bd2) (w 0x141436b419b8a9a 0x1d8c3c583010c5e 0x2f9c41289af0466 0x241c0cd881f013e))))))) (q (q (q (q (q (q (w 0x17a419086870a9a 0x20a41a987df0bd6 0x4a4502878d0ff6 0x2242a3882d01f6) (w 0xb4c5e487c4813f 0x123c365885f05ca 0x2bf442a86da8337 0x1a1c5808c470892)) (q (w 0x2a1c36d89d283f7 0x2f245b282670572 0x21542ff87c500c6 0x66c35081fb104a) (w 0xdac187881b0f1a 0x17b4343848f0112 0x12b41e3419b8bd6 0x21543b041fb88d6))) (q (q (w 0x2094580844915fa 0x207c0e486a103f6 0x28cc04f840f0336 0x17b42f583530fbe) (w 0xc840948829140a 0x22440d878d0ff6 0x151c4168687091e 0x2b5204fc0fb0bd2)) (q (w 0x107426f81bf0322 0x18dc22285290a5a 0x13fc30085db0c0e 0x4a62f486871602) (w 0xa7a0c8c6cb1099 0x1f7c09488250d02 0x2242ea819106a6 0x1edc00987c50bd2)))) (q (q (q (w 0x123c1b5890d0662 0xd4c14f87de8253 0x7920c8c681091e 0x2a242b186cb045a) (w 0x20941dc84771182 0x4a440f85b70322 0x4c48683310f6e 0x2241b580fb013e)) (q (w 0x20542a3882d091e 0x3ee436837c813f 0xe041bf81d510d9 0x170455841298d96) (w 0x66e43683828323 0x264a0e4c5a70c29 0x16e447341e5866e 0xbc13341fb8cd2))) (q (q (w 0x1a2c21a40298052 0x2f543e242278d12 0x205c25584b7104a 0xbec06c4263813e) (w 0x90c41640d983c6 0xd4c2a388930fbe 0x20940f1c09f102e 0x25c214fcd350487)) (q (w 0xa7c40a432189f2 0xa7614e8a54853f 0x19e423880b70145 0x27c14f83c9097a) (w 0x156c57f40a38d26 0x11b428684db10e6 0x1b24247432d8d26 0x28c196855d04c6))))) (q (q (q (q (w 0x1db2051c3b31226 0x33a432f855b14ae 0x2052131c3b308da 0x23bc532432d86a6) (w 0x11b4255850b1106 0x180c2258ad4878f 0x30ac356852d06c6 0x1f7c36684f913a6)) (q (w 0x12fc33487f3065a 0x27c40b882d0d0e 0x6d451987de87d7 0x1f141e483c707d6) (w 0x27c021809f053e 0x1db40b38874878f 0x295c1a383451012 0x5bc1ad88190d96))) (q (q (w 0x2c441283c30fa6 0x98c32983c70aae 0xecc49180a3105a 0x205c14f87c50792) (w 0x266c41240a3813e 0x27c40b80a300b6 0x2c6c0ca881884c7 0x205c4128109102a)) (q (w 0x1f7c1318491013e 0x28c14f87c5065a 0x124c1dc85cc832b 0xf241e1882d0cd2) (w 0x27c40b88250212 0xa7c3e2848108c2 0x28c4cd81950146 0x65638b83f48147)))) (q (q (q (w 0x1d245fe81e3077d 0x1d5c11886d30da2 0x18c13b8b9300a2 0x206c3c687fb140a) (w 0x205c17e87bd0b7a 0x30aa0f1c829013e 0x149c41683f1044e 0x4fc2a3820916fe)) (q (w 0x19a440d878d124a 0x205c08082fd0f7a 0x232c2954263813e 0x17ac34e86a1105a) (w 0x8242a885710a8e 0x205c17e86690f1a 0x1b7c36c4277813e 0x151c4168c2b09fa))) (q (q (w 0x1b5400883f1044e 0x404131813104ee 0x1ef42de881b0f1a 0x27c40b82fd0cd2) (w 0x15c460986f4844f 0x28dc27186df0ca2 0x4dc0c242638d0e 0x4de17e87bd00be)) (q (w 0x2da435185ed09a1 0x166c3018bca830b 0x119c0c284e30a4a 0x1a1c120854d0ca2) (w 0x125c053861b0e32 0x4e443b8d250586 0x270c0808797069e 0xbf4334800d01e6)))))) (q (q (q (q (q (w 0x137c350826284ef 0x122c11d89c084c7 0x4dc3bd86d3044e 0x274c5e584970872) (w 0x161c294852b1856 0x1a8c42a85ed1196 0x16c343826316d2 0xbf433487bd0b7a)) (q (w 0x158c0f1825f04ee 0x1e3440d809f102e 0x1b5c02c83d4826f 0xc6c1df83030daa) (w 0xb14303874b1386 0xd8427e86af086a 0x16f4334805b150e 0x89e0d3881c83c7))) (q (q (w 0x3122131c0350131 0x29e415486970536 0x1dc04c818909da 0x12e444f8071127e) (w 0x220428d409983b2 0x1b8c2c582cb0d86 0x16c319882d0aba 0x27c40b881b0f1a)) (q (w 0xcdc41286970ff6 0x16c3d9882c84ef 0x12bc04f8817104a 0x33413142cb896e) (w 0x60c0bf837d09ea 0x53c0aa809f14da 0x3ea066c1d90596 0x764165814f023a)))) (q (q (q (w 0xa6c05c40cd819a 0x89a07dc69702ba 0x1ac441876d053a 0x13c416580fb00ee) (w 0x51427a84ed14f2 0x1db2035c46b019a 0x1ac1a5817f006a 0x13b453c81d9064a)) (q (w 0xf0c13b403589ea 0x51401a8099103e 0x13b453c84f1019a 0xedc51f403589ea) (w 0x8e4371858b0aba 0x20b434889c1045a 0x27c40b866900b6 0x1de2c586c280d7))) (q (q (w 0xd8c1b48a8703e9 0x26f403b882d146e 0xf0424e881f0b82 0x176440d878d076e) (w 0x1de2ab809f102e 0x1dc47186e30a39 0x8d411c85570d2e 0x205c43b89c1045a)) (q (w 0x3fc0358825013e 0x3fc0358825023a 0x13d453c8035029a 0xdac0b684f109da) (w 0x1fec16581d9025e 0xa7c0668815066e 0xd426e829e806b 0xc4016813e806b))))) (q (q (q (q (w 0x140c0ce402d8742 0xa32035c1050326 0xfd438e86d316fe 0x270448f81970872) (w 0xd5c4c5407785fa 0x33625a88108133 0x3ee34a86c51085 0x1e2a08ec6d30391)) (q (w 0x42460641458c96 0x24342ea8634829b 0x13540d3851a82ff 0xc7c02983408393) (w 0x1b4c58682c7040e 0x270c1dd87490996 0x19a411c85b51516 0xc4c18f42638b7e))) (q (q (w 0x11ac09642779616 0xd8c035412d88de 0x9344c3406b8362 0xa3658f8d008363) (w 0x2cd43918a790d2e 0x1f7a14dc46b1466 0x12b414d829d865a 0x1b7a121c8150486)) (q (w 0x3cc5a5857109c6 0x2784134429b8616 0x2b24368429f886e 0x97c19e81288597) (w 0x206404f80350627 0xa7218dc29d18c2 0x852146c697051a 0xa74630881903c2)))) (q (q (q (w 0x12f218dc31b0ff6 0x335c240832588d6 0xd4051828d0766 0x318440c8243103e) (w 0x20b2051c31b053a 0x1f1441481370a8e 0x2064121881f006a 0xc6c40a829d18c2)) (q (w 0x80c02887fa826f 0x25ac2c185d10162 0x206401a87c50be2 0x156404f881718c2) (w 0x13b453c828d0766 0x207c14e80a309ea 0x120a01ac1370486 0x20f204fc481064a))) (q (q (w 0x4de41780a381d2 0xfba074c0e9105d 0x171c0a9421b8436 0x54e2af8255081e) (w 0x5460a78bef02a1 0x8fa121c1cf11b1 0xb1c5ae423f8586 0x396072849284ab)) (q (w 0x238a146c4fd166d 0x41c2cd429d8956 0xee44b8849508c6 0xf5c062813c8637) (w 0x1ebc1d140c580be 0x3fc25043258716 0xd0655b86da865b 0xd2e2c38c2b0ec1)))))))) (q (q (q (q (q (q (q (w 0x212a179c2f30069 0xbc401a43c790fe 0xfbe43e8a8087d7 0x10e220dc0c30279) (w 0x1ac220ecc2b0b0e 0xd9221fc6630a0e 0x20da224c4d10e72 0x9ca238c8410b7a)) (q (w 0x253405c42738cca 0x34c49d825c88ef 0x34e22f80d7015a 0xe6206bc2210069) (w 0x841ca42218abe 0xac2247c0230032 0x10b445f449186ee 0x2fa441d846f08da))) (q (q (w 0x87610e80348927 0x18f42a2850f10d9 0x259a24cc6cb1026 0x19fc01a449b88b2) (w 0x140c4de8496893b 0x64c0c7819c898b 0x63e28183630332 0x20ba0c9c5d1179d)) (q (w 0x19944d5419d80de 0x132e2748a8086c7 0xd2284c0ed0901 0x17e401a451b91ca) (w 0x154652980b88a8f 0x30ea2afcbcd0f8d 0x59c43980b90116 0x150a2c0c695068e)))) (q (q (q (w 0x80c03c45858a16 0x7aa03cc5d508b6 0x2cfa059c0ad0166 0xe0a22dc68711d6) (w 0x31cc3e645898d96 0x1f044a885f91462 0x152c3e38353006a 0x1f1c60680ff03f6)) (q (w 0x163c2da87d68b1f 0x2bbc15d83f08b1f 0x4c609981310052 0x4ce2798ab31649) (w 0x210c33c8511015d 0x3fc08483b71142 0x1534457831f0b32 0x8e42dc86690c9a))) (q (q (w 0x13e42558b3e815f 0x191436580af0d5a 0x7ec46a81091142 0x219c33485b90472) (w 0xeec014899c815f 0xc7e41f874b0daa 0xc7c0df8135053d 0x4cc1b682bb015e)) (q (w 0x15542a98109020a 0x7ec45d88d50b32 0x16d443d87b51386 0x163c11c85b90cd2) (w 0x4d60538ae2815f 0x30c4ce80290d9d 0x4d41b8899c8187 0x16e402880c30262))))) (q (q (q (q (w 0xaec08280470472 0x15c0148ade8263 0x1d243a786d3092e 0xaec08281310776) (w 0x16e411c80470266 0x7ec2cc88bb0aaa 0x19a44e188d51922 0x2bc2b182390b72)) (q (w 0x2be2c7889d0b1e 0x2e438680bb086d 0x2acc148815d042e 0xd143fa803504ca) (w 0xd3c1a8836d068e 0xc3c1ab88530d2a 0x8e446a8197008e 0x16e445d81fb0aaa))) (q (q (w 0x1fcc2cd41318b6a 0x71402d828d0776 0x1cdc420835306ce 0x4bc24b843b0e9e) (w 0x19a42cc8c91015e 0x8e446a8197008e 0x7ec2a985b91176 0x1fd2099c1310b6a)) (q (w 0x210443383530f66 0xaaa0e2c361115e 0x1dfc04882a9129e 0x28143fa8a3112a2) (w 0x14c101884106a6 0x97c0e281330176 0x8e446a80ff015e 0x4c443385b91176)))) (q (q (q (w 0xa4423b41318b6a 0x18c40bd8bcb09f2 0x2bc33481d911a6 0x16e411c88d501fe) (w 0x4c42fc82f1055a 0x248c0b489028267 0xa4c63985830f02 0xbc41568133052e)) (q (w 0x235407f83530bc2 0x7ec2a582390b72 0x2cfa099c1310bf2 0x2f2c41e84f9095e) (w 0xe0c363884500b6 0x19a405782911162 0xd42fc82f1055a 0xd409988310262))) (q (q (w 0x14c15d81348263 0x80c098405384ca 0x23540cb804700a6 0x4c62dc88bb0472) (w 0xeea099c84f0a59 0x30403081330e9a 0xdb41344169926a 0x1d3c09983bb079e)) (q (w 0x5a421d84970ed6 0x11c11c85b906de 0x16641ab835b032e 0x4c411c88d50cd2) (w 0xfd2099c5b91176 0x2acc13486d516de 0xdc421b8bb282d3 0x42c246816905ae)))))) (q (q (q (q (q (w 0x4c41ab81330c66 0x22ec02381970aaa 0x235464881fb0b32 0x42e11c85b90cd2) (w 0xd2098c5b91175 0xa4033413397da 0xee42cc4029841a 0x5a641e883700cf)) (q (w 0x23220e2c31707b5 0x42c05788671202 0x16d41a788670d96 0x2bc25d84590646) (w 0x43c44642178216 0x232436586c510ba 0x19c1a7885d03ce 0x42c33485b90472))) (q (q (w 0x19e01a8217015e 0xd3c43181e700c9 0x19c01a810b015e 0x16d4420406582ea) (w 0x1164191406780ca 0x19a403381690976 0x42c05782390b72 0x203a032c06502ea)) (q (w 0x1b2c0cd406789e2 0x1ab41a7886b03ce 0x191427c85110a26 0x12c433481fb167e) (w 0x43e057810b00ca 0x4c41ad80fb1089 0x3ee087810b00ca 0x116a098c10b0d95)))) (q (q (q (w 0x42c03284b10cd2 0x10845404169815e 0x150c01286910d26 0x5a442285111086) (w 0x79c08780650962 0x20c409880af0216 0x1fc2032c10f01f6 0x165a057c7c10212)) (q (w 0xd207dc38d0722 0x5ec4dd406780ce 0x211c14c8800821f 0xb244b488968263) (w 0x24441e0807b090e 0xa44d941698aae 0xbf404489850472 0xb14163891e8053))) (q (q (w 0x66e148803482f7 0x7ee5b083b70fa5 0x9d210bc2df0069 0x231c05a80ff14f6) (w 0xa46177803484cb 0xd214cc2ed0069 0x86401a4225844a 0x87e10f80348433)) (q (w 0xd214fc5fb0069 0xab401a42a9856a 0xab62fe80348557 0xd2047c08f0069) (w 0x25401a40938126 0xac61588034812b 0xd2157c2af0069 0xa4c01a42b585d2))))) (q (q (q (q (w 0x24604880348527 0xd2153c2a70069 0xa5401a42c98bea 0xa5e14b8034852b) (w 0xd216fc2e10069 0xa3c01a42a18542 0x22e0458034851f 0xd2046c08d0069)) (q (w 0x250401a42e1926e 0xbb64f9803485d3 0xd2177c87f0069 0x296c01a42f193b2) (w 0xd5e5148034863f 0xd21b8c9990069 0x232401a438d906a 0x10de5e18034879f))) (q (q (w 0xd222dc7690069 0x28bc01a447797c6 0x12ee62680348963 0xd2279ca410069) (w 0x299c01a458f9096 0xec61d880348b23 0xd201cc0390069 0x189401a407380e6)) (q (w 0x171e5fc80348b53 0xd22e6c8b90069 0x129c01a45db943a 0x17765b68034894f) (w 0xd22f7ccf30069 0x1d9401a45f18dca 0x17de3c980348beb 0xd22fcc6770069)))) (q (q (q (w 0x1b401a45fb8c92 0x17f634d803480db 0xd201bc0370069 0xacc01a4387870e) (w 0x182e63980348567 0xd230cc8b30069 0x224401a42a5854a 0x6ee0dd80348c3b)) (q (w 0xd2312ccc30069 0xf1c01a41418282 0x12462488034878f 0xd20c9c1930069) (w 0x10b423d40358b02 0x16442bf44298852 0x8400c8c0688f7 0x16460df85a68b03))) (q (q (w 0x179a317c5d11849 0x160214ac561052a 0x43c42245618046 0x38607086f08b03) (w 0x18c61a38b9f03f9 0xbbc2f28297055d 0x18fe14f89de8c67 0x18da323c5471805)) (q (w 0xa5c1e3464993b6 0xdac17e88608c9f 0x19de0cd82aa8cdb 0x174419882e304fd) (w 0x1154689467f85ee 0x40c07881388d0b 0x98c11c89908d13 0x87409942638b7e))))))) (q (q (q (w 0x8be11784048267 0x18da202ca7d0bc1 0x4bc4fe468d90ca 0x1ed2347c30f04be) (w 0x1a3a025c04b1516 0x1a3e1f585810d8e 0x18ec21180bb08bd 0x1a9e12d81348d37)) (q (w 0x1be427e8c2b0db5 0x2bc417f822e8d53 0x215435484350eb2 0x83404487850fce) (w 0x1b1c23b891c845f 0x8bc3fc86950cf6 0x2da45b28229004e 0x16fc187828b03f2))) (w 0x10441f5833d06ae 0x4bc12f85630842 0x8341a787e51726 0x11de26e84ef0fc2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(8,14794586003383372529668),(9,106115154387097),(12,128657491853445),(13,9445795941159391469737),(14,140754603065559),(16,128657491853459),(17,128657491853475),(18,9445732883617782431840),(20,257522661737780766182893494296),(22,11953832472922518978585),(26,1148543813759123618),(27,129757741391974),(28,70125815077915212213698693),(30,125357748953229),(31,108312969625746),(33,1144050109400924263),(37,1026877343580626951),(38,1153027619694051480),(39,17281708413190526589696146536373886992),(40,3800358072196287201305),(41,257510873308947353011075923974),(45,69825498636343),(50,60480052191273),(51,14496800864),(52,9740205152083120300036),(53,572010482681241625),(54,8560081976655522963589),(55,824251650809536564),(56,7969898751338826875013),(57,112711351648396),(59,144296506416699916336662265421263611674628),(60,633902376551498977443769884773),(62,756693258285949060),(63,900803498022609028),(64,900812294115631236),(65,584376915744717109950485201029),(68,974901),(69,9731940485),(70,10537279629),(71,13758505101),(72,10537246853),(73,13758472325),(74,13758603405),(76,4353931536691911606319),(79,990901882338869345),(81,963840145755660340),(82,135255098613915),(83,1823983139865886726),(84,14765719706),(87,7895909108656132816919),(88,15638241382),(89,788218455946100833),(90,463904850170945558),(91,13423403111),(92,11678236816),(94,702631366697082908),(95,1328620170230988866),(97,9500875779284213765299878234140064316683632910342),(98,3837251568588969656337),(102,125908779868256),(105,38551851406509712621966464366888673377),(107,15369314469),(108,7674714813513627435144),(111,1144045712696524903),(112,1801489334743490581),(114,4353823459647710191635),(116,819724957680066612),(125,531481937547124774),(133,495452590369595433),(134,106115221495968),(135,17046683701),(136,887299843549888613),(137,10256777044239291965458),(142,1416257944351127874002426289137878434924511236),(147,819742003801809042),(148,12953518176),(149,963870386419859607),(150,116010691838103),(152,7084238822330750910504),(153,125908712718499),(154,2361403943107344596998),(155,963870384339034164),(160,8560118009301034016901),(161,137454121836646),(162,2150192940043835476612703305383940),(163,15905620020),(165,941360630995689542),(166,3800421122591875735577),(168,65289373785574159936569476),(169,1071974371340607590),(171,1026939476390772901),(172,1270067323734286354),(173,905332388095271008),(180,7969961824274672197734),(183,684616968858951735),(184,53332622417941),(185,135255098646747),(186,14362927207),(189,61026586763311),(190,15369789542),(191,9445804952206466949184),(194,15053092658833045274690),(199,4686004472810744242207),(200,328785315336847385),(201,135805525598377),(202,1328587180855132166),(204,53332488216599),(205,1433771),(206,761192454027657268),(215,9224444023324234039398),(216,574464933872088024874136838246),(217,572010485164548127),(219,292768063391244305),(221,905324691513966745),(225,436899745752399889),(226,77379369995618930515976288),(227,237708969987889299084955287558),(228,122609909063777),(231,88521357631584),(233,14765711456),(234,106113677910112),(237,88521223381088),(239,88521223315552),(240,106113677893728),(241,11602029736067659326807038243826720089420366741510),(242,9445602257235738828896),(243,106113677860960),(244,106113677795424),(245,5940563246247708852321),(246,135805726416998),(250,1967626492089252924174547663650822),(253,70122383470058209267867673),(254,9224480022979698409575),(255,9076798001593970114583),(266,106114214789216),(267,106115154313369),(268,11342749859),(269,125907571646627),(270,15369281699),(271,11342749829),(272,124804368728166),(273,71938207503009891828899993),(274,15369281669),(275,139652943274081),(277,1112490275312550040),(279,64181056018827340297925637953834145772361940409579618921158410244),(287,10846969271807239315490),(288,10847144907794660253730),(289,95668317429856),(290,1026940025273688160),(292,92919941062758),(294,96218610196582),(295,100616656707686),(297,96218475946086),(298,4353900032388126728239),(299,100617059360870),(300,819750800968704165),(301,53332622581777),(302,819750800901554279),(304,10846928735012479344649),(305,2089338279058619450611052665053190),(306,4503229787091758822713750058360873),(310,101167352037528),(312,222855202038946936513196244996),(313,554003234286264358),(314,35667149065308140458106903),(315,35666780058360824750874646),(316,1108003719121911904),(317,9076766467048917327968),(319,869295894964846688),(322,7416415369282788204646),(326,572022031244861531),(327,11745452195),(328,12953460881),(329,1400995),(330,1126030764565946531),(331,1925291),(332,1450153),(333,17946687563788351765350593908302725124),(334,1108007568553853024),(335,1941709),(336,11879669925),(337,58337459990928342710452311),(338,1058471819466801308),(339,15906201765),(340,129754184581260),(341,129754184630436),(342,15906676941),(343,1062946280492531852),(344,129754184630412),(345,1062955625938559109),(346,12953460905),(356,15906726117),(357,141574247481332407117613531112983203299344),(364,1807988106798641053702),(366,14362869846),(367,1450159),(368,125906430795912),(369,70125077104573321095487640),(370,140750441865369),(371,14161297540),(372,2048175),(373,70125372288516094969315431),(374,235),(375,1450142),(376,96768365977740),(377,140753059291281),(378,70125113998062017867710609),(380,14647120164125271072791),(383,14647012061241271173124),(388,9076626847212990832787),(392,17114718310),(393,869294793841967145),(394,7932991745241806979124),(395,95668317397088),(396,34088551759894),(397,1315888263552598450917190089326914755518136326),(399,115462479675562),(400,1004359347591594057),(401,1031443075883933894),(402,3911160153072286081028),(403,869295893421146208),(406,680096876355330065),(416,158475367602643144885317795846),(420,443777057987330707907093976387748037460002),(421,1416263397510015100891965212185630043409727494),(422,129757741654169),(427,121509793628330),(428,9076870068534930620518),(433,60480052568134),(436,490949539156009030),(440,14631403667),(451,140750441873561),(452,9076870068534930358374),(454,981896881839104064),(457,108312768168068),(458,109412279795844),(459,116009349562500),(460,124805442584708),(464,1459208065542299652),(465,1459221259950268420),(467,125909249663177),(472,127558718431365),(474,1026932878649892996),(477,179226167279687),(478,1031445274437165220),(479,179227241136199),(480,118210990497894),(481,14362935495),(482,128104446853172),(483,981878188530712716),(485,100067035111527),(487,17181450400),(493,9445723876418326364256),(494,21762362033678585266511876),(495,15638012006),(496,3984965150914137309189),(501,1581233),(502,14765719717),(503,1130532163961946164),(504,163424709612943488351884935172),(506,1783450743219552262),(507,118210989703264),(509,1824016129241743426),(510,4685941425712683933737),(511,112710814679172),(512,1053969871523299533),(514,12885426217),(515,30829600855720030204313616),(516,120407396073604),(517,129203489095812),(519,16577388646),(525,220690127113035784),(526,7951019038278024659525579240095750),(529,1153052362061488304),(531,1026939476390772868),(532,130306625126605),(537,36876591371252581406228503),(538,1783483732595408962),(539,1044936279962296453),(540,1765436344710070278),(541,1805968741356404742),(542,3984965149811403989012),(543,572024228724326431),(544,9445732885817342894176),(545,14757629461542836781060),(548,2150158270166174264548588851150878),(550,1513254010118275088),(551,29017208385589903601303558),(552,1049464070926041191),(554,14027432032),(556,14027399264),(557,15369609379),(558,14026940512),(559,941364485729419361),(564,3837377684776262672452),(568,125357748199476),(569,9076770979995400216723),(571,36724081735614738062988030072898945049),(573,8560320698775344808099),(579,128106594902118),(580,38387896309796545851760660),(581,1648378493828644910),(583,128657491853511),(584,8707732499235226263692),(585,75566940591480358435487945),(587,1841997538375368710),(588,584377824357790933357278576736),(589,9445723868171183792224),(590,15369576550),(592,436900842579345425),(595,15369535657),(597,14564384864),(600,2048163),(602,14564270176),(603,14563876960),(605,6494019602855209246818),(606,977398780306587745),(609,999917878962077879),(610,67959357408044335892045904457857572870),(611,453137137139603599034868752457),(612,540385181999502115706661357786036221034500),(613,1053963822530560052),(614,1810651),(616,1837526928123854914),(617,1769972933713297474),(619,1806001730732261442),(620,1751958535203815490),(624,572010485097168925),(627,32040076413534073833144348),(628,14832853088),(629,128108473950310),(631,14832738400),(632,14832345184),(633,129207985635491),(635,995415378107793505),(644,120959433662611),(645,122610245099616),(646,140202699612256),(647,122610244640864),(648,140202699579488),(649,122609976205408),(650,140202699120736),(652,77380661420849020255346832),(653,1153049063324942481),(654,1144036915529629793),(655,15637749862),(656,141304291393633),(664,122610379268192),(665,141302211256416),(666,122610110439520),(667,141302211158112),(668,122609573568608),(669,141302076940384),(670,119311038685280),(671,9445732885817342951520),(672,8191345279406278180960),(673,9445732885817342558304),(674,9445732885816805687392),(675,1941733),(676,9445723876418527690848),(680,515036255499009372001206894725),(683,16577650790),(686,17114783846),(687,12886147096),(688,128657491853377),(701,16040943718),(704,2080894),(706,77379370009135779463561312),(707,53332622934033),(708,106114684551264),(709,140203773485158),(711,981881487199895692),(712,970583377773463007312172228614),(717,262470491963644309505084358662),(718,128106528039079),(719,16040452198),(720,131404995551334),(721,7969961829224621981798),(722,69217792367483099658092646),(723,14462819345579271913478),(724,15369314406),(725,8781618563517892575334),(726,109962437927015),(729,163423802475829895813851561988),(730,495452590638030889),(733,55617339782617703566205001),(737,8781442908838841098342),(738,1071984266945257574),(739,127558718431396),(740,1062975419899781222),(741,869295343665283174),(742,125905088528524),(747,140754603163750),(749,15369576617),(750,96218610172044),(751,1472735358306844738),(752,105557411569692),(754,1941739),(759,882798445429096581),(760,1153047412648313001),(761,212942009174246711825828847620),(762,106114214764697),(763,1153052362329628774),(764,1925222),(765,11342733414),(766,125907236102246),(767,118210453495961),(772,1648378493627318318),(773,129757741858949),(774,129757741351014),(777,1108014716520022118),(778,2393487760056462351299445629517828),(780,1153051260939215017),(781,38083524784854321131028486),(782,1153052362329948318),(786,130307497607220),(789,120960373072005),(791,129207985578148),(792,75566940487869525365293159),(793,129203623411852),(799,1067481769178365992),(803,127558718521540),(804,628944875140651142094492401838),(807,1058465770475077772),(816,32039744327097051387052036),(822,869294787197820956),(827,129754184671396),(830,121508920606773),(831,69218382739862348811665504),(833,94019519832167),(834,9445777926760680521824),(836,391830761713639443),(838,589330793883406368461481697377),(839,869264001006379033),(845,77380034150460429452451857),(851,29319919401797932156174342),(852,21103969179240354066210739760404758534),(857,69826371108926),(858,468414498119122961),(860,9445881521097921052768),(863,140754603065566),(864,106114751733918),(866,17249067104),(868,141304358510688),(869,17248559200),(872,163424709428498568361369796612),(873,14499438098204019703812),(874,14647012050793696116740),(875,262473817026188621641226010630),(876,544517586435451098012144985769526446931986),(877,19345137646807024857645062),(879,30529029805961730265759748),(883,3350793),(885,3219725),(887,25993897577256564964868112),(889,1204381815134998452523554919791654952472264744),(890,1837518131762454546),(891,2576128490155725788161253572739078),(892,572022030372397118),(897,53332622417945),(899,3350807),(900,3219739),(901,1107991623487398038),(903,3252517),(904,3285285),(905,3350821),(906,8117432171532124684341),(909,3350823),(914,123615100264523036400721926),(916,3219773),(919,3350845),(920,3187007),(925,89070240825351),(927,1769956439830863876),(928,3252549),(929,3285317),(931,3187015),(933,3252551),(936,255035597656455968619560566788),(937,33551602663466231138893870),(938,2109620689871344523598971118075908),(939,436879402505281544),(940,262470491963644302907209203716),(941,32039854998554296940249104),(944,172881056634402425068398018199786461724678),(947,900808995714924616),(951,1108003718182658195),(953,1004372544080232510),(955,756693807639068712),(959,1026909785281298532),(960,729668911339962396),(961,1062977070777794662),(976,101167352012902),(977,828762947690086502),(979,100617059221606),(981,968384433085423718),(982,33249297426088228964196377),(983,1463728159052103746),(984,9224480023530461003879),(989,8707894635969509474406),(990,454892702778204165),(991,100616656568422),(996,7932928714642730197138),(998,729666712316706840),(1000,32039854976034099578814468),(1001,574464024742419781414476505113),(1005,1108014716520284262),(1012,89070240825396),(1014,122060220735590),(1015,1053962173263609884),(1017,53331481927712),(1019,1148555360443547841),(1026,864780198695960640),(1028,140750441554016),(1029,106115086336028),(1041,53332622811168),(1043,653654103731903762788488708100),(1045,1017922379719188582),(1052,1058473471150194790),(1055,980480551227206587906200436742),(1062,9445795925764081000544),(1066,4686022498754461663263),(1067,1053962173263577112),(1069,108312365498509),(1072,100059853537308),(1076,212945636025510547506212257796),(1078,12953460894),(1079,9224480051020801785997),(1080,120957151887492),(1081,120407396147332),(1083,34088551882774),(1084,8412471988114417819676),(1089,8191327264458147430550),(1090,468418894219214865),(1092,12886179893),(1093,1153027619761234080),(1095,106114550341728),(1098,8523595838),(1101,3800484182882397790244),(1105,247727119315181573),(1106,12886179868),(1107,905329639316308121),(1108,968375087236718736),(1109,128657491828933),(1110,65289927187899670831825049),(1112,106114550341785),(1120,55617339782617703767531593),(1121,1126035161941237907),(1125,1416263397510015110796392331513835558891732996),(1126,109964048269365),(1128,53332622442525),(1133,75318694191126),(1135,13422362689),(1136,14765719699),(1140,1108007568621101206),(1141,1004372544080232558),(1142,572010485164728352),(1143,100065961246871),(1145,1108004270018969750),(1147,4353927053985891147849),(1148,1108014713231712358),(1149,122606016749714),(1150,9445804950007913652393),(1151,128106594336820),(1153,10335994003),(1154,7969898771131109802080),(1155,56631627382820),(1156,833258850064269364),(1157,360328107062009881),(1158,11879653440),(1159,15235481796),(1160,9076766468696171503718),(1161,14765744344),(1162,106115154387040),(1167,34088551882790),(1168,792729753094529126),(1169,128658230165701),(1170,30240126828564),(1171,1044961022799585444),(1172,2023578),(1173,101167351996575),(1177,572022031244599351),(1178,31435871632023757810442248),(1182,15235514584),(1185,572024229395619902),(1187,100616455241830),(1189,3837341646082565283910),(1197,499958389490360388),(1198,35738288791561),(1200,59380540940324),(1201,137453651640452),(1202,968389382095683686),(1205,129208187396292),(1206,11879653534),(1207,1071965574308085862),(1208,463922444504809545),(1209,1044961022799323269),(1210,1031445275444134093),(1213,15369543850),(1214,981870491076845714),(1215,93468958580882),(1216,9076622336466537906322),(1220,328785314464317460),(1223,6161744002556537618502),(1224,3837377653436489867269),(1226,125909316288644),(1227,90713266470932),(1230,328785314934104084),(1231,3578997135614385790996),(1233,3579096243393221804052),(1234,869295894964674656),(1235,118207836004499),(1239,463926292795432998),(1240,391847256133091353),(1243,106115154387046),(1244,1925274),(1246,3837359656632314044433),(1247,135804451750084),(1248,30240126844950),(1249,531454995149824019),(1251,869295344202227814),(1252,995381289220677764),(1254,819752450236145829),(1256,4161200135),(1257,69826907979838),(1258,531478088451285062),(1262,125909249630372),(1263,1053962173263708200),(1266,1076482915011870838),(1267,9076793500193768792262),(1268,1107986675685253289),(1269,74357129233564152391721113),(1270,9076798002144061104275),(1271,8560262142083443769353),(1272,11274821672),(1275,62870636617056572025176197),(1276,101167352037478),(1278,9445602260534743597208),(1279,129757741654118),(1280,106114214789273),(1281,463904850171043881),(1284,7121262964352367198360),(1285,4685936913316762279977),(1287,8560081976655523119113),(1289,680083678659026964),(1291,2089114),(1293,2576128491667288936085706539925510),(1295,140754603131115),(1297,33551602663442038795665414),(1298,140200014823574),(1301,9076626847213527654544),(1302,1153027619761160345),(1305,1794205),(1307,8523710556),(1308,486445941139071012),(1310,1031417784297619619),(1313,3984965149811403948052),(1314,9076843043634604195911),(1317,4353823444802960932889),(1318,120411020476512),(1322,2089130),(1324,14698610784),(1326,1794207),(1327,7416383839136856023180),(1328,135255702675666),(1330,999920078253867162),(1332,2576168112700570624422408457125954),(1333,16846127320),(1335,3763523139640452431888),(1337,129757741859017),(1338,125355601207443),(1339,609135416070086952840190148760),(1342,12885426205),(1343,1053962173263904832),(1344,128657491853364),(1346,436871705521192977),(1347,2576128492272046993798200480104454),(1349,463926291654434857),(1351,2576128492272047016320048250077190),(1352,1053962173935091798),(1353,1053962173263822902),(1355,486445391383273513),(1356,8560081976655387877385),(1358,9076622264439532625928),(1362,292768063391211537),(1363,3837233542096906035205),(1366,2147688455),(1369,468400752277372933),(1370,292756517445337105),(1373,486445941138989091),(1378,468400752277348360),(1379,65965413987461547400656257359443705860),(1380,3837377657284981891077),(1381,1062975419295498403),(1383,247607957051727731906119254020),(1387,100063477383175),(1388,31433584114150981452881941),(1394,14497120349),(1395,688320655740185639014228967432),(1400,386269332112014665571836854288),(1404,486447590608248900),(1405,33551602663466231138893873),(1408,572024230268117079),(1409,572024229194113079),(1410,1062977069368344687),(1418,3837377671030823256069),(1419,184665178854596613),(1420,38387305919409498479984711),(1425,8707854107422362206348),(1427,115462211403929),(1430,436884902143983641),(1437,7748204527491295780900),(1438,4058752127208035762198),(1443,887268507200036962),(1445,486445941139406884),(1446,14765670469),(1449,3984965149812410720297),(1450,486445941139406916),(1451,14497235037),(1452,137453316014231),(1456,391851654649405465),(1458,31435650392684366317953041),(1459,172881056776391677436787119654297764478982),(1460,7181475932),(1463,53332622319625),(1466,1108007568553877702),(1471,119989614136321549866778630),(1472,14496276549),(1474,972878685253345416),(1475,22972247214591635689095172),(1476,572010485097562141),(1477,53331682893845),(1478,118210789040281),(1480,572010485164761120),(1481,454892702174224403),(1482,140200686059696),(1485,328791912003870725),(1487,117658147291287),(1488,3578997148809330630676),(1491,34636696854536),(1495,12214345782),(1498,1053962173263970376),(1500,8449514110450958409861),(1501,572024229798092847),(1502,35667149065317487313469462),(1506,8560118009301034123397),(1507,53331682893849),(1508,328789163828871193),(1509,69826908110942),(1513,3837359656632179630088),(1515,436900845800628241),(1516,436899746289295377),(1517,999917328065290387),(1518,83015275585544),(1520,67405547480326508163293320),(1523,3837377684774920298501),(1524,125908578615497),(1525,2023594),(1528,65289890294415920385376392),(1534,3837359656632313913361),(1535,125909316739225),(1538,1062977070777917636),(1539,89070240825409),(1540,1126035162142490787),(1542,463901001746030614),(1544,4685936917165052977193),(1546,119988322805682997972582406),(1549,10256777044239291965461),(1550,144128933380644872),(1551,14832099436),(1554,129208187396260),(1555,3984965149814424313933),(1556,436871705521209361),(1557,572024230804963375),(1562,4686004453566807679023),(1564,1153061708849963223),(1566,10201079832),(1567,684600474036846640),(1571,69825498636350),(1573,743153319124181090),(1577,105565330522165),(1581,7969822190145161535621),(1587,1053967671761666148),(1591,999917878961954963),(1596,125908578615429),(1598,589330793883374830065117896774),(1599,115462211051653),(1601,8781713156152967176329),(1602,69826908110910),(1609,64877494984711),(1610,7379400247656378327068),(1615,436900847075991615),(1618,21103746035596512866925192324785225734),(1619,14362001473),(1621,3837386685926861209608),(1622,119307279974452),(1627,35667149065323534627414051),(1628,531472589483319315),(1630,59380608049219),(1631,318540521038896236604414160520461632536580),(1634,9076816018188281086004),(1636,968374536876777616),(1638,531481937547378695),(1639,8412688190591131132041),(1641,138004079018200),(1643,125908847100037),(1645,6612335433154843671788973482876936),(1647,531475889428029510),(1649,1026941675816681613),(1650,57179973951495),(1652,16846201029),(1654,91813382119446),(1655,1026941675414028429),(1661,584377823914875376269286883422),(1663,1925283),(1667,1126035162478100684),(1668,9076662876010144006294),(1675,463924643527991334),(1680,14765719767),(1682,436889297707253777),(1683,7248552027),(1685,1053963273715253452),(1686,1753207),(1690,14765711513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2469771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c5ca822f021d 0x1b44029422f8fca 0x19b43478615031e 0x8a4013822f10c2) (w 0x2d9415481f908ee 0xd5c2df828b16d2 0x2e4c1a787e507d6 0x1f9c3f08089041a)) (q (w 0x10bc26e84110f0a 0x97c2b184ef085a 0x7e64e3821680a7 0x8be458869905d1) (w 0x167c111859d0c6d 0x27b425484b3016e 0x1c2c430805b0fe2 0x43c1138653084a))) (q (q (w 0x29541a28073053e 0x5ac075837101da 0x7440cd8343045e 0xfac1b581e71162) (w 0x10ac284407386a6 0x1fc20e8c371085e 0x43c0a480bd1106 0x1b2c36380d9044e)) (q (w 0xe0c1be845714be 0xa5c0cd87ef0172 0x3b40b281d10562 0x85c43083eb01d6) (w 0x3661a9836b00e6 0x128c3c086530961 0x11ac257888300e2 0x1b1c08780bd0fe2)))) (q (q (q (w 0x23ec0b581a50706 0x1cc10b886107d6 0x1fba038c35306d6 0x1c406c85e5053e) (w 0x12bc241407186a6 0x2d4c05e839b0fe2 0x1f7436385bf021e 0x21841f58a010706)) (q (w 0x17a41b58073042e 0x3661a985470fea 0x43c05e8d350fe1 0x1c426783830d8e) (w 0x1cc10b886107d6 0xaa2038c35306d6 0x31fc23f8157007a 0x269c3c040ed98f2))) (q (q (w 0x1fc423584af01da 0x1b1c149810f017a 0x21841f583830686 0xd4c1b58073042e) (w 0x307c087407180e2 0x1b1c2f480d90293 0xfac039838300e2 0x18ac2ee855080e3)) (q (w 0x1a64258816710e6 0x290c101834708da 0x12b43f585bd0536 0xcf43de87f11a42) (w 0x1e1418782fd02de 0x1a6425f85470fea 0xa7c3f7862d06fa 0x1b2c51b84dd0bca))))) (q (q (q (q (w 0x43c2f480710f82 0xd4c1f583830d8e 0x16fc14d843c80e7 0x21cc3ee802701b3) (w 0x1cc43083470662 0xdac1c1837d0d96 0x1c43e0878507d6 0x12fc2a387f50bd2)) (q (w 0xa7c3f786990962 0x10da039c5e506a6 0xcc40b7c37f0c52 0x2e401380d90fba) (w 0x29741748873111e 0x1f043c283eb068e 0x151c3fa85e900e2 0x1fbc34c84b1097e))) (q (q (w 0x1cc2f28353053e 0x5be1f5816e834b 0x4e4104825507e1 0xa6c4b0854d0ea2) (w 0x74604485af0a3e 0x27040f684a9015d 0x1b4116825d0b42 0x5bc1bc81d10c76)) (q (w 0x13540f580bb01aa 0x1f9c1f5819f11de 0x12c425f85e90f0a 0x1ef41b588610d32) (w 0x151c3fa81a50cda 0x1f0403981ad08da 0xd4c14f87ef00e2 0x1a1c475419f8bca)))) (q (q (q (w 0x1684057810f0952 0x18ec4e085d70c02 0x49c1bc822d04ba 0x2ac06a816f00da) (w 0x1a6425883eb0112 0x541b581a510c2 0x1fbc038807308da 0x24a42f28353053e)) (q (w 0x1fdc0a4410f833e 0x1fbc34c85e909b6 0x24a42f28353053e 0x2ec0e8810e824f) (w 0x67c09381a303d6 0x12fc2f487850fce 0x19b43de836b10c2 0x11b42a387f5034a))) (q (q (w 0x1c43e08073035a 0x17941a9829f0fde 0x2ce03980710166 0x1a6405982e9111d) (w 0x1cc2f2829f0fde 0x364094407386a6 0x17a43c2833d0fba 0x179414f87ef097e)) (q (w 0x1fd40d2866d0f7a 0xd4c03887c10a8e 0x2cc03989628167 0xa7c3f786990962) (w 0x1072039c3530bca 0x22442a84d31196 0x1822059c43505fe 0x1b6c3bc80770476)))))) (q (q (q (q (q (w 0x10742c380a70da6 0x1be427e828d058e 0x1de04488550166 0xefc30382550d5d) (w 0x149c0348af107a6 0x1b9c3a4841d037e 0x61426981390276 0x1944232846701ce)) (q (w 0xc342b3856b0ada 0x1dc18080f31726 0x1e143f3808910aa 0x17b42f5869d0d42) (w 0xae409a406986a6 0x2ce22581911792 0x1f9206cc4df1721 0x43e1a7835300e2))) (q (q (w 0x21a206cc1ad01b1 0x1b2c24d4127891a 0x25b403680b88293 0x1fc2036c16710e6) (w 0x15742ab87f9017a 0x167c0cd85c282cf 0x67e08787e082df 0x1f8a0d2c46b12c9)) (q (w 0x151c306416782ce 0x59e207816683a3 0x337c27384151295 0xd4075897c83db) (w 0xba4258834703fa 0x2a1a01ac6950cf6 0x182c1ff422387fa 0x11bc27b8133055a)))) (q (q (q (w 0x2c9c241822788da 0x8be1d48bff0972 0x89e23f890f044d 0x89402083e30761) (w 0xd1c0b2886c8083 0x160c32c88a50552 0x28220b2c2ad0752 0x2e7c150807d03fa)) (q (w 0x15e41a3834507d2 0x35c0ba86550cb2 0x1043c08165074e 0xab4210842f0b92) (w 0x89c256822f114a 0x285c3fc40418752 0x10426684f680fb 0x17a451b807c8083))) (q (q (w 0x8740998acb099e 0x1061d484dd0082 0x182c15682c90fdd 0x11b423781330f02) (w 0x104240407d8cba 0x1fe2020c3a900fa 0x6343778a25188e 0x2a143f1834101fe)) (q (w 0x1e144928989133a 0x2f2415c88a506d6 0x11fa03ec191045a 0x21cc3408923097a) (w 0x5961738903065e 0xd1c0c6cce908fd 0x59409180eb097a 0xe8a0b2c2e705da))))) (q (q (q (q (w 0x6b43a28bd30fe6 0x1d5c1be87250da2 0x5943f1833d0462 0xb4c116807d01f2) (w 0x1f045e4819100c6 0x17042b187e70f0a 0x1e043f088a501b6 0x35c3ee821d044a)) (q (w 0x43c02087eb0406 0x144306407d8fc2 0x2f4c1cd858283fb 0x89611c86d102fa) (w 0x270415d80c307e1 0x8141128269123e 0x1e14451875703fa 0x18c2e085630fce))) (q (q (w 0x96c09389bc8187 0x1abc3fc41279852 0xaec0e8803504e6 0xfd201ac25f057a) (w 0x27416d4127824e 0x8143908035024e 0x9a4133820b182a 0x22941b587e70f0a)) (q (w 0xd63f180630b82 0x1f8c01a822d02c9 0x5400f80db0186 0x1f0403e80410fd6) (w 0x12044378082803f 0xacc32a86590cba 0xd600b860b0766 0xd43c082931479)))) (q (q (q (w 0x20e45282a504be 0xaac14980350f01 0x20c116826905a6 0x229415285c104be) (w 0x1fac00f87c100c6 0x25ea00fc07d0082 0x7a01acacb0526 0x7e2a387e1021e)) (q (w 0x15fc06786c70c91 0x129c2e8885b0a36 0xaac0cd82b50552 0x7c3ee82b500fa) (w 0x1f8200fc547114a 0x272428440418112 0x1a64674816b0076 0xba41a184910556))) (q (q (w 0xf3c44781d50336 0x151c1f586cb1012 0x10400f88a50252 0x10634a87f6803f) (w 0x295203ec88f0705 0x1b1c1c1888f0336 0x14d41c14083914a 0xfac04140c38852)) (q (w 0x1044524083914a 0x23c13e82a88083 0x1fbc1bf829f05e6 0x10435b85170a32) (w 0x19e43638a1f003a 0x30e200ec8a505ee 0x3441e740418cf2 0x18f422884ad07ce))))))) (q (q (q (q (q (q (w 0x2a5c48385e90736 0xbec00e87dd10f2 0x1043f7851908ae 0x18041b183b7143e) (w 0x1b1c2eb86790d76 0x1f8400f87f5114a 0x7241a3401d8d2a 0x229436386950d7e)) (q (w 0x1b52020c083003a 0x6fc39a813901e6 0x2e40c5861b06ce 0x2bc4d887bd00f2) (w 0x1f7417b88a70f82 0xbf42da823d0476 0x1a941b587e70f0a 0x185c04188a50d8e))) (q (q (w 0x16541168363192a 0x743f886670a9a 0x10418885b10c02 0x1e63f0801f0fea) (w 0xca419983310c61 0x1a5403c87e30cf6 0x15342ca822d114a 0x180400e87f10cce)) (q (w 0x1fd402083110b62 0x7dc4c0401d803e 0x14c3f740418526 0x1a1c00f87f5099a) (w 0x14e176801d0ff2 0x2c8c21884bd08a9 0x11ac1a287ef054e 0xfb4240865b08da)))) (q (q (q (w 0x1043c0803f0076 0xccc176801f14ea 0x24c1544041914a 0x12c43f78781053e) (w 0xfac32d846d08de 0x91203cc8a505da 0x1a8415487bd00ee 0x1cc326854f0bda)) (q (w 0x1e141cd857316a6 0x1fe4343836b0fce 0x22942df83eb003a 0x1fd43f08b93041a) (w 0x1e423e8481003e 0xccc3e080530082 0xa6a020c8a504be 0x15c09c806901b2))) (q (q (w 0x6b445882670f82 0xdf4116825701fe 0x10409489f90656 0x1fe41b5878502ce) (w 0x22942df83eb003a 0x7c3fa87e1041a 0xd0c075897e80f3 0x20e194832b0d06)) (q (w 0xba434188b104d9 0xdf40418653068a 0x195c02984808107 0x20c19980410f82) (w 0x83403c89070736 0xfac00f87f50fc2 0x1f82020c25f114a 0x97c19e405380e2))))) (q (q (q (q (w 0x14e45280530082 0x1f0445180691675 0x4a43f0820d021e 0x1fd42df88a506d6) (w 0x2f43f8846b003e 0x743fc80410fc6 0x55c155404180a6 0x223c039819b109a)) (q (w 0x7c36584ab042a 0x1f743f088a507d6 0x2f43f8846b0082 0x1a8a029c01d0ff2) (w 0x22941b5806916ae 0x2f43f8846b0d0e 0x7c3fa82fd0f7a 0x14c00e87f90fc2))) (q (q (w 0xaa2038c19f0f82 0x1374492820319de 0x1a43518d270536 0x12b43f585bd00e6) (w 0x67c3e087bd00e2 0xbf43f8846b00a6 0x1fd41b58785017a 0x743fc8687003e)) (q (w 0x7e3f088a507d6 0x1cc154826f0c6d 0x7ac06f80cb01aa 0x434136892b0496) (w 0x26dc198801305da 0x1f8400f87e3122a 0xfac00e80410fba 0x223c1e7401d914a)))) (q (q (q (w 0x1ff2020c6cb003f 0xd4400e4053866e 0x1c60f0801c80d3 0x1ce04080ab0259) (w 0x1e6128828f1479 0x2702040c4f10039 0x814118892515b2 0x24e173847c8107)) (q (w 0x72033c0671111 0x1ae42c040af83b6 0x11ac2568be8817b 0x33e08b81508197) (w 0x78a068c3b91779 0x87c2ee40d58896 0x3ae2f0880081b3 0x181c32282550d65))) (q (q (w 0x43656b81f51856 0x42c08686ab1405 0x14c4d2410b831e 0x43e25b81c4821b) (w 0x49e0d081d30255 0x4a620787bf1a11 0x4ae07b808103a5 0x132096c555196d)) (q (w 0x25d20abc19b111e 0xcc4454416589de 0x1a6278806882cf 0x172a0b5c5f50039) (w 0x720c5c33318b6 0x1a1c580418f89da 0x71639a8364833f 0x3bc08b81230fa9)))))) (q (q (q (q (q (w 0x72623a840f014a 0x3aa0eaca330039 0x4640a841db86a6 0x2734346825883c3) (w 0x7de19e827e83d7 0x4840fec0a501dd 0xf0c0fb840f0f76 0x143c2a184b70956)) (q (w 0x126422e86270172 0x223c491846d09d2 0x1e0c0be859f0af6 0x11ac0fe41218d96) (w 0xb2430541f78246 0x81617583e883fb 0x29320c4c1890039 0x792105c46d096e))) (q (q (w 0x5a20f2c2f70d96 0x14442c041698972 0x1140248266844b 0x4f422289ee808b) (w 0x168c27c80ff0a5a 0x11ac1ef87ed0782 0x19740b24227895a 0xc8c4b5848f0802)) (q (w 0x12d41d484590b9e 0x1b142c040cd819a 0x4f406e86ee845f 0x6ba118c063133a) (w 0x147c0a041af852e 0x87c154423b8532 0x2ae055896d0116 0x23c21881110551)))) (q (q (q (w 0x1244e08794811f 0x100c2004111808e 0xab41648560848b 0x49428984a284a3) (w 0x14342c041258d02 0x966128860a84ab 0x24d2121c2430039 0xa5c2f3426f80c2)) (q (w 0x9de084827684e7 0x244213ec6810edd 0x103c47c427f8aae 0x64e2a381928517) (w 0xb8a0fec55903f9 0x22c2f7428f8026 0xa9614c85f08543 0x6ba03cc21d00f1))) (q (q (w 0x1a6446141af8d2e 0x9d63218274854f 0x1f42156c21d08f5 0x87401a42b38716) (w 0xaee38a8888806b 0x23da16dc0b11071 0x4c33f42e38ce2 0x34633880d085d7)) (q (w 0x30d200ac015019d 0x198c35640cf86c2 0x9de33a827685e7 0x13a17dc54d07c1) (w 0x19cc132404f8b82 0xc8e42a841c84cb 0x23a218dcc930635 0x1a542c04329895a))))) (q (q (q (q (w 0xd5e33d85808683 0x16021bcc6790b01 0x1a4c2c043a38d22 0xec62ae8580874f) (w 0x16021e0c6c70b01 0x183c2c043118622 0xf8e30b858087c3 0x16021f3c5170b01)) (q (w 0x1b242c043e98b16 0xfd628a858087db 0x1602200c6bf0b01 0x1af42c0441d8d76) (w 0x37e35280de884b 0x10a214c6a50a39 0x1a9429040438d4a 0x57e0af801c8857))) (q (q (w 0x720b0c1610039 0x57400e417982f2 0x58e0b1801c82bb 0x72217c4f50039) (w 0x76400e4095812a 0x75e0eb801c83b3 0x720eec1dd0039 0x23400e40918122)) (q (w 0x7360e6801c811b 0x720e5c1cb0039 0x73c00e41df83be 0x60e0c1801c839f) (w 0x720c3c1870039 0x5b404b401d8302 0x5b60b684f6812f 0xb8a0c0ccbd0de5)))) (q (q (q (w 0x10c630083110a9a 0x187221bc3e30839 0x5740d544758bca 0x80632c82008357) (w 0x87e10c821f1009 0x26e223bc1630305 0xa4c402447b82be 0x12463008400891b)) (q (w 0x10a224cc15f1009 0x126e25281a98352 0x120a252c15d0685 0x63c48944ad8102) (w 0x1336046801c897f 0x80614982010961 0x1ab441e835b0629 0x198c34382e3190a))) (q (q (w 0x13a429b8a64862b 0x180431b86350856 0xe4c439854b062a 0x15fc6048837016e) (w 0x64c14c85db0766 0x1a641b584a70a8e 0x171c6128a8108da 0xc5606b81d101ae)) (q (w 0xbcc6158bd71445 0x6a43f644e78cc6 0x22c419e41a9834a 0x1072276c37f0706) (w 0xd0418883c10762 0xe8c247835889e3 0x13d61d88659074e 0xb9227bc3570849)))))))) (q (q (q (q (q (q (q (w 0x158453f42e58d96 0x116436588fc8a13 0xe5c23f450d8baa 0x1f61f1807c872f) (w 0xa72287c3570839 0x2a02288c22506f2 0x13a421685e506a6 0x89420045138102)) (q (w 0x18d429d86368a2b 0x57c0c145178a26 0x146e01e81888a33 0x11a2076c0ed084d) (w 0x2d9c2978a6f0b1a 0x256c24b84d1151e 0x155c1108172884f 0x31fc0d487ed04fe))) (q (q (w 0x104c159417388d6 0xd1c2d58b9e8353 0x20bc037824f0f7e 0x4a4417422186b6) (w 0x12b213fc36b06b6 0x19345f344698a36 0x146e671818889a3 0x8ae125822b13d1)) (q (w 0x6220d8c1b11161 0xfb41c2451d8122 0xc441e0841c870b 0x10844fb82a88a43) (w 0x1092045c08b085a 0xfd43604421844a 0x13c58a86d0885b 0x404082810904ce)))) (q (q (q (w 0x4b4133404f80c6 0x44c36a83b90466 0xc4427a8520820b 0x100c0b641138762) (w 0x2dc245412d881a 0x29c3b087790792 0x13e43568c2b0b0e 0x215423588f30946)) (q (w 0x11142938cfa814f 0xefc27e85de82db 0xd2a133c90b0a52 0x250c0ad434b90aa) (w 0x100e24281750ffa 0x125c2f68c270309 0x103628385051436 0x2a942a080af0f8d))) (q (q (w 0x6de25a8069036e 0x6b403886890eb1 0x151410784190f8e 0x25842b78a370292) (w 0x18e42f485131576 0x6dc41886cb07d6 0x16e43c8883308b2 0x180c30088410a9a)) (q (w 0x19420a4c665190a 0xe7c36b814501ca 0xee44d786b50466 0x14142068149106e) (w 0x1ac4301860709f2 0x19943c88833190a 0x21042a689430b72 0xda420c8a3681cb))))) (q (q (q (q (w 0xf5c1e980611436 0xda420a8a3680c3 0x71c1ba82d71436 0x311c1dc835100c2) (w 0x141c64286070c06 0x18633285b90d62 0xbbc057811b0355 0x23fc22c863706a2)) (q (w 0x20c42a38061106e 0x20bc30084f905ca 0x282c6238c850d62 0x19943c88833025e) (w 0x412030c0e50ac6 0x3143808aa70206 0x286c2698435018e 0x242c0318cab0826))) (q (q (w 0x141406688370772 0x321435886030c0e 0x20cc21f8a0b188e 0x3942dc86650f22) (w 0x31f2030c0610f8e 0x174425382990a8e 0xd440f2883081cb 0x1ad41cd84b7095a)) (q (w 0x394420854d081a 0x1ac430086030c0e 0x16dc1dc8c47190a 0x1e444198403106e) (w 0x18603087fd0cca 0x39625589bf0539 0x20bc3e381090929 0x15240a589be820b)))) (q (q (q (w 0xee408281e7096e 0x13e420e850f0762 0x1004112883d1a5a 0x115406186388237) (w 0x46c32d83a31502 0x10041fa886d04aa 0x179414f8a808187 0x20dc22c86390237)) (q (w 0xfd443682550186 0x1eb43e340c38802 0x150c1dc882f096e 0xe9c12a883d09ee) (w 0x2dc2658a810a22 0xf8c18883e1111e 0x30a0a4c3c90c02 0x2a020a4c1490a2e))) (q (q (w 0x14f423e85e508da 0x18ec31a85170706 0xaac01d80968297 0x1c40f4861f0562) (w 0x51a01dc88f059a 0x12ac41e83b906c6 0x13e401d853f0c7a 0x167c30884cb05e6)) (q (w 0x52c3008687111e 0x31c553403b8292 0x32ac20983250b36 0xbac3fe80631216) (w 0x21042a982c3105e 0x164c2cc8c850212 0x141c2828b3d06c6 0x20cc2db83b905e6)))))) (q (q (q (q (q (w 0x20dc34386630f22 0x51e3138588818f 0x15ec44784cb0a8a 0x12dc3e380c70b3e) (w 0x20f430086cb096a 0x223c26585428293 0x52e365859f0af6 0x9636581470049)) (q (w 0x1f1c2658441018d 0x9444781e70c22 0x180436581490296 0x1a1c33188eb107a) (w 0x23405c40258c02 0x5260ae8346828f 0x1dfc14b80910561 0x52e0b1815f18ce))) (q (q (w 0x5220d5c34105d1 0xd5c19541498682 0x71e0ee80b8836f 0x292a0f4c4f90921) (w 0x2443bf429d8cd2 0x1400680fc8587 0x10bc04a818881fb 0x18040328310812b)) (q (w 0x137c27e834a85cb 0x58c1a342eb8d0e 0xe0c1fa886c864b 0x20425b84688657) (w 0x6240af82c286d3 0xcc41be42c38306 0x5744dc4403856a 0x63c217886d18ce)))) (q (q (q (w 0x57643383830586 0x734161c1ab0171 0xa4c252441583ba 0x219c1c1815d10da) (w 0x364178877e82bb 0x57c0bc83c701b3 0x21b40cd834302c6 0x5740ee81cd0172)) (q (w 0x52c1a1415d90ce 0x1a5c14b85e50962 0x11da0a5c3eb18ce 0x2540a582f1831e) (w 0x3642c7414b90ce 0xd0c0b1815f02f2 0x7740e680b90336 0x574433814b06f6))) (q (q (w 0x210206cc841069e 0x14fa06cc0d906a6 0x27a4447414b8a26 0x222c0aec33106ae) (w 0x108c089437b87da 0x10da089c3c107be 0x51c0c443c78682 0x2e20a3c1490356)) (q (w 0x108e0d5841d8292 0xd04258815f0fd1 0x11061a084b0886f 0xb0a22ac3410a1d) (w 0x6220e7c1cf03be 0x52405c808d03be 0x624048843683bf 0x73c1a780810306))))) (q (q (q (q (w 0xb0e4f88800839f 0xf841fa853108e9 0x11de14f850888d3 0xf1c54084ef021d) (w 0xd041d880bd0bf2 0xc1c34f8650817b 0x2bc15d40898112 0xa842ee841c821f)) (q (w 0x1d6406d88050122 0x8441cd839d0d16 0x1a8c5b482030412 0x21643cc8b4b16aa) (w 0x77a183c3410962 0x77e1a0808105d2 0x109220ec83106a6 0x8941bc848b8682))) (q (q (w 0xda60578368844b 0x52e22c814b1099 0x77a248c0ab0fd1 0x28b220ec41d06a2) (w 0xf3a24bc3ed03ce 0x12b603884a587da 0x79c27ac3530f8d 0x77e0ef841d094a)) (q (w 0x132a252c3530ff9 0x30c20084ef08d2 0xf6a061c3ed05ca 0x1c41c143db89de) (w 0x2492265c35308d3 0x30c234820d01ee 0xfb41fa886d0b7e 0x11d414f8a928187)))) (q (q (q (w 0x14e406183e30c3a 0x9544368383111e 0x7a061c3ed07ea 0xfb4061840107c6) (w 0xcaa00fc0d9083a 0xf1c44740c387da 0x77c00f83570186 0x13da061c41d07da)) (q (w 0xfb400f80c30682 0x18fa00fc1df083a 0x14e41f1861d08ea 0x9541fa83ed111e) (w 0x10741f583ed0706 0x30c03e84008187 0x10741f6801f07d6 0xfb40ab8344803f))) (q (q (w 0xad41bf407d8682 0x30c19b807c8187 0x10c441e40c387da 0x7c061841c81ef) (w 0x7e00f841d06f6 0x1082061c2b508d1 0x10b41c241df86f2 0x20c2195c3ed09ee)) (q (w 0x75c21141db83b6 0xe160b18a8086f7 0xdec1768347012a 0x30f41a783510682) (w 0x83c2d943f583b6 0x267409e8101009e 0x2ab42df834f00c6 0x1ebc016441d8382))))))) (q (q (q (q (q (q (w 0x15dc2b884e30a9e 0x2d52210cd271696 0x349c2978b690352 0x15840b181868353) (w 0x18cc0d4829f09ba 0xbbc101820f0552 0x70455d841d0842 0x10b61a788330b7e)) (q (w 0x16fc031804f0279 0xf7c27d8262809f 0x80c02788370eb6 0xbbc22282a90c6e) (w 0x1a84297852b05ca 0x10b42f485eb0bda 0x52421180bb011a 0x20cc0e08aad105e))) (q (q (w 0x2f843f6404f869e 0x158441b8453074a 0x58c5cf805500c6 0xbb407f8347027a) (w 0xd0421187b1036e 0x2ee1ab834f025e 0x704097833f009e 0xfd40ed801f01b2)) (q (w 0x642027c1db06a2 0xb0a0dbc063153a 0xdec0a3404f809e 0x6be1f481ae828f) (w 0x1794158808d0845 0x10bc0c78a7f071a 0xffa177c90d028e 0x108c53f815f0156)))) (q (q (q (w 0x17a41768325068e 0xd4c2208341060e 0xa6c52143079062 0xa7c22b808e86f7) (w 0xbb4192842314fe 0xd0418384dd0d42 0x1422047c83106a6 0xacc20882ed064a)) (q (w 0x349c5aa8b4b0066 0x2c8a183cb690682 0x29fc455808d085e 0x17a417683250846) (w 0xc1e42e8341060e 0x22ac046829f1645 0xbb4192842314fe 0xc1c26e838d8682))) (q (q (w 0xd4c486808f10ba 0x63c284408f9062 0x21741c68307885e 0x23c2d885bd0bf2) (w 0x7c06c883106a6 0xebc150408f809e 0xbb41a38a81086e 0xd3c1a08423064a)) (q (w 0x13e047804f06a2 0x93c184821f0509 0x72c05c408f866a 0x3fc09441cb83ae) (w 0x8c0108cbe8253 0x10940d181c683af 0xf041a083c70706 0x2e1436081b08347))))) (q (q (q (q (w 0x87e1e083868363 0x5520e3c1cd038d 0x6c603d84870362 0x44e18883eb0225) (w 0x15c43208ad70dbd 0x7641c042859472 0xdfc15a87c28543 0xf3a150c3c10542)) (q (w 0xc960ec83098782 0x10540264381809e 0xa5c42b404d8782 0xd161a3834502c6) (w 0xe043e183310099 0xa8602782a1009e 0x13c27a835300a5 0x87c02743818542))) (q (q (w 0xa86150838109ea 0x8342df889b0051 0xfac0d584ec8053 0xccc1c0c25f0782) (w 0x622150c2a1009e 0x2340ee83ff0116 0x108c1a2815f0522 0xd4c1a08441068e)) (q (w 0x22e02782a10f8e 0xa861e083eb06fd 0x132045c04f0116 0x2e41f18455025e) (w 0xf0418481cd03ba 0xa4614884228613 0x68e14883570345 0xd0a07cc0f906f5)))) (q (q (q (w 0xc24027429182f2 0xd161a983098116 0x166c21c873f15f1 0x97403689288707) (w 0x13e41988a81084a 0xdfc14f85e507c6 0x12c430c863b0e06 0x44c29784450682)) (q (w 0x6d427283450baa 0xad400f808b0612 0x3da036c04f0782 0xd04212840106f2) (w 0x1b441b870309f2 0xc241a2808b01b2 0x1ff402783c1003e 0x13dc417406d868a))) (q (q (w 0x13e41a083c10d1e 0xd14184806d0e06 0x7e027801f0116 0x2140bb80e302b1) (w 0x11343af86eb0e12 0x4e40cc81a90bda 0x139458b899f150a 0x16fc5e381b511a2)) (q (w 0x1b61b083dc809f 0xbf404188a30239 0x180c2f140858cc6 0x90469281948117) (w 0x322071c9c30202 0x3260df805f0896 0x4e207bc22b038d 0x3ec131411381ce)))))) (q (q (q (q (q (w 0x16c42a68ccd0472 0x19bc2d389d281f7 0x242425981b0823b 0x5de5c4859a82b3) (w 0x127a0cac2cd01bd 0xc720ccc9e70936 0x2c6417c83630d56 0x17b4175834b086a)) (q (w 0x15343288a3716d2 0x7c34380d90cc6 0x268c5e541a985fa 0xacc5c386030202) (w 0x258414d856f0412 0x6a426f84e30d42 0x1ef4331854d0b62 0x6a600f80d905fa))) (q (q (w 0x30e36583530185 0xa6402081571241 0x2fac53b41b18d96 0x55e36584ab02ae) (w 0x71e24a86ab16c1 0x20f408483b9018e 0x20dc0d880b702ae 0x2454417801f0cc6)) (q (w 0x52a061c0c30f8e 0x30c25a850d13ca 0xa6400f86870cc6 0x180c0a240c38d96) (w 0x30e0f280c2828b 0x180431c847508ed 0x13e429c850b05e6 0x11ac3408125093e)))) (q (q (q (w 0xb420a5c01f0956 0xd4412181578336 0x26bc171822d0c02 0x3642a68831106e) (w 0x8b430081568363 0xd4c4d782e30486 0xb740d8834f10ba 0x1a1c0a580d90a9a)) (q (w 0x6c600f80b70532 0x180423a85311a41 0x13e428582f30a12 0x1a041ed8125093e) (w 0x49600f84ab08d6 0xf5c02f840d0635 0x17a42f68639088a 0xd440f2c1ed146e))) (q (q (w 0xee417186010c06 0x20c441988371776 0x1534666868705ba 0x3642d8801f0cc6) (w 0x180430181e48457 0xee44d782e3058a 0xd3c42c885d06a6 0x6c409282dd0456)) (q (w 0x15342d880b7199a 0x198c14c868701b2 0x1dca092c01f0abe 0x6c60918c6f04fe) (w 0x17ec0348039072a 0xa6434388310296 0x93c28f801f0cc6 0x55a0a5c4ab024a))))) (q (q (q (q (w 0x7961a982430b3e 0x25bc2cf83510485 0x794418814b0786 0x30c092824f0532) (w 0x142427485848297 0xcba115c4ab07b6 0xf0c415865916b2 0x103c127814b0456)) (q (w 0x49606181250516 0x11ac261853308f9 0x110a0a5c0b70956 0x1ad426b813f073e) (w 0xdbc232846300be 0x2eec4e989710636 0xee434386630b62 0x3642a682e30c06))) (q (q (w 0x3f436b405f803e 0x1ad437f813f0206 0x135c0de895d018a 0x17c3558505081a) (w 0xd440f68a370bda 0x2eec1dc82e30c06 0x1a1c4188833106e 0x7c331854d199a)) (q (w 0x112202fc0d90b62 0x25c424a8463020e 0x3f61dc866313a6 0x10d406282ff0865) (w 0x17b407e8505081a 0x181c30181ed146e 0xd4c1718be70772 0x17c1a7885910ba)))) (q (q (q (w 0x16c4666814b05ba 0x198c34380d90a9a 0x316187801f0abe 0x1a401c81b10fd1) (w 0x198c34388310bf6 0x3f6255824f003e 0x20401c85191009 0x41e0f283530bf6)) (q (w 0xa6425580fd069e 0x251a07ec24f0a3e 0xf0c415865916b2 0x494062824f01fa) (w 0x19c41840c58186 0xb8c08481c681fb 0x217443188470772 0x90c26641258cc6))) (q (q (w 0x21c42cf807f02be 0x8b44b78bc5050e 0xbf41a9829d0102 0x147c14c8831108e) (w 0x1f4a0a5c55f0bf6 0xb740a58baf06b6 0xf0c00f855f0676 0x12ac07e414b8a3e)) (q (w 0x23bc093801c8363 0xd440728883007a 0x2ebc0348b0309f2 0x11ac25586870362) (w 0xe2200ec01f016e 0x180407f893d19da 0xd6c27c8c851106 0x6c45d780691606))))))))) (q (q (q (q (q (q (q (q (w 0x12ac00f86630d0e 0x742ab851f08d6 0x17e02f82dc803b 0x3642a68125069e) (w 0x740a5801f0abe 0x22aa00ec0c3018a 0x12d45ba83e50a16 0xe5410c8200818b)) (q (w 0x8b419780390246 0xbb406283b70b2e 0x20c41a98081018b 0x116400f86630532) (w 0x153434085d5096a 0x39606c83f70b62 0xa6407280690189 0x12d422c801f0cc6))) (q (q (w 0x16c42a686810baa 0x8fa062c0d907ee 0x1ab40f78505017e 0x18dc3008c850b2a) (w 0x15bc2f485eb0bda 0x5d41f2839b120e 0x1a1c06c854d0b62 0x2a205fc01f0cc6)) (q (w 0x41c41840a982be 0x216443180bf049e 0x175425a84590532 0x30c00e80c5061e) (w 0x301c1a880a881cb 0x93c03485fb0072 0xd3c41e8833017e 0xa6418780c501ca)))) (q (q (q (w 0x175425a84590186 0x12d40334039803a 0x106415940a99062 0x1a8c2b782fb0982) (w 0x180430186370bd2 0x2ebc581835b190a 0x16c42a686630d0e 0x2a405fc01f01b2)) (q (w 0x11641e4829907ee 0xd6c0fd40c58baa 0x3962af82dd175e 0xe406280a9017e) (w 0x741e484590baa 0x7600f80c30532 0x20c41a98081021d 0xda201cc0c3003a))) (q (q (w 0xd6c03040a986a2 0xe2030c19d107a 0xa0a01cc01d0152 0x16c44838203131e) (w 0x296424740a98a9a 0xe6c1d280a90bf2 0x1ec0ad8905076e 0x7425b80390baa)) (q (w 0x7c06c82990cc6 0x7426587fc803b 0x7416186cb07d6 0x167c12b8156803b) (w 0x1e9c5cf83428073 0x24424c407b8336 0x301a054c1890306 0x60c0c4815f0122))))) (q (q (q (q (w 0x2440af8392817f 0x12c40c484830306 0x45c19340c394d6 0x41e3658468818b) (w 0x72087c35307d6 0xc7c01d41258626 0x66c17484510cb6 0x97c02083cf0072)) (q (w 0x1b2c1f58837003a 0x49400e80d90b7e 0xfac2c44039821e 0xba452c83ee8077) (w 0xe425a82ed0082 0x79c1e74039821e 0x30a01cc6cb0072 0xd4453e4041896e))) (q (q (w 0x4960728830821f 0x20c405f807b0485 0x181c642407b8102 0x43e01c810e824f) (w 0xe74330850512e1 0x180c119839f0dae 0x153417189af1956 0x18c06c85bf003e)) (q (w 0x3f601c80fc8297 0x2043d081e50151 0x2e4c0a5810f067e 0xb4c3cc84ab10c6) (w 0x21740c8822d1792 0x97c2af80fd096a 0x7401c8831041a 0x106c042414b81b2)))) (q (q (q (w 0x2f240a588610212 0x12d4431885d00c6 0x8345c980fd0956 0x3642df855f1062) (w 0x2164087801f003a 0x20c207ec0390f32 0xe407e80af0576 0x301a07ec10f0102)) (q (w 0x120c1d5834702be 0x52e0408a6b0962 0xb7c0cd81630b1d 0x146c01e8243030e) (w 0x97c040814b0906 0xf6087801d01fa 0xb2a03dc7a100f5 0xc6409e830506e6))) (q (q (w 0x4244d88aa5087e 0x18c03d882f06b6 0x20cc41e805f106e 0xf425584b5067e) (w 0x1a1c01c855f069e 0x16fc07e825f021e 0x7600e801f01b2 0x20400e80af0081)) (q (w 0x6ec42e401d821e 0x66c14882b08073 0x1060ea8508807b 0x2e2c27e88850eb5) (w 0x17e00e801f02e2 0xc8a03dc5ff1079 0x56441b40af89fa 0x218207ec7fd107a)))))) (q (q (q (q (q (w 0x7400f836b00b6 0x11ac2ab8198821f 0x17e42478a91095e 0x25400f801d031e) (w 0x17e4548414b83b2 0x30c0c184af02c6 0x52e0ec80950296 0x1cb439480af09ad)) (q (w 0x28dc5b483550bda 0x1a1c00e866301b2 0x32b406140af803e 0x7641b580af09ba) (w 0x52e087814a82af 0x566217818f10ad 0xc7c0adc16310ad 0x77405c819b0686))) (q (q (w 0xfac2fc837d039a 0x1f54235825f067a 0x60a087c10f0296 0x5660ac809502b6) (w 0x7340ee816f0171 0x1f0c15a85f902b2 0x215a087c10f0296 0x66c32d8699063e)) (q (w 0x77443680b905d2 0x52e1768159039a 0x8a2087c10f03f2 0x33fc155858f0122) (w 0xa4430415b852e 0x55a014c36b01b2 0xa4405805b199a 0x7400f866b0a9a)))) (q (q (q (w 0x55e08780d90b62 0x17a4500815b13bd 0x25426e818f146e 0x56e1f5801f03b2) (w 0x5be0ec84b90185 0x14740b783b50901 0xbf4328846102b6 0x76404a866b0a9a)) (q (w 0x56e00f868701b2 0x12bc2358ccf02a9 0x7643fe8053107a 0x55c405805b02b6) (w 0x55e087801f003a 0x55c08780290f8d 0xd0c0bc84ba8053 0x7340ee80b90336))) (q (q (w 0x1f0c15a82ed02b2 0x15340ab85b10052 0x85a014c10f01b2 0x52c014810f83b2) (w 0x21b401e80b88053 0x15ba01ec1cd03ba 0x52e06c86df170e 0x21dc09d81bf00d9)) (q (w 0x52c036c1010272 0x1b6209dc01d003e 0x1a8414240118022 0x2145b284df09c6) (w 0x2e4c08888611146 0x742df836b041a 0x21600f802901b2 0x58c129801910e1))))) (q (q (q (q (w 0x66c1a182d102be 0x2e414f85e50b3e 0x28240e681dd007a 0x17e40eb415787d6) (w 0x24005809b0142 0x10bc0c780af0002 0x1ac12f815709ba 0x4bc042801f003a)) (q (w 0x1d62000c36b0052 0x2bc10384df09c6 0x26444e181910c06 0x8e42da80fb0096) (w 0x16fc1b5805b0002 0x198c01480d9003a 0xdac4308085003e 0x26104813a8003))) (q (q (w 0x134c09c859110ed 0x1dc17580f30202 0x198c51b8b690bda 0x7417e87bd0d0e) (w 0xdea005c0d9003e 0x138c350829b0012 0x1ef4035800b09be 0xbf400f80d9003a)) (q (w 0x38c1b088768013 0x7400f800d0202 0x2da42f680768017 0x7c00e8687146e) (w 0x2dfc008404b81b2 0x1a841bd86df0412 0x2c02584df09c6 0x1ac02d86630012)))) (q (q (q (w 0x7c00e82fd0f7a 0x3cc492400981b2 0x1ef451b804b0ad6 0x2e06c801f05fa) (w 0x15d436c87430741 0x249407986df158e 0xbf43de805b0cc6 0x4606c801f003a)) (q (w 0x1594328806d04e1 0x198c00882090616 0x1ef4035805b0d0e 0x16f400f801d05fa) (w 0x137c27186a101b2 0x2600e80090016 0x119c692823d0b35 0x12c2f681011386))) (q (q (w 0x1ef40358a3716d2 0x742a686510352 0x7c34380d90cc6 0x180c179400b85fa) (w 0x349411e85250b36 0x9c408089c30272 0x1a844b0829b0412 0x194400584df09c6)) (q (w 0x242a685b10352 0x16c03582fd0f7a 0x74343866301b2 0x4444308009803e) (w 0xe82005c02906d6 0x153c57c85710066 0x1cac396874109ae 0x1814642401181b2))))))) (q (q (q (q (q (q (w 0xefc5fe843b0b4e 0x1ca4008874b09ae 0x198c1aa872b0e5a 0x7c00e806b00b6) (w 0xbe017813e8067 0x1a84019406d8056 0x7405784df09c6 0x7c437a86508067)) (q (w 0xe842ba8213001a 0x3600f866301b2 0x7c0df85250239 0x1b42ba4085803a) (w 0x153c0068085005a 0x1cbc3a0870f09ae 0xd54395872d0e52 0x138c00f805b0d0e))) (q (q (w 0x16f400e80af09be 0x4e2006c0d90066 0x60a019c2f901c2 0x17e401e8095070a) (w 0x2bc26e800d0bd2 0xdac01480010016 0x241c015813c80db 0x16c1dd802d04ea)) (q (w 0x3642d8801f003a 0x16401789068057 0xc1436a802b073e 0x21401986510606) (w 0x10d426987410e96 0x16c343866309ae 0x137c06c854d003e 0x1cb2015c01d09c6)))) (q (q (q (w 0x7cc10983550e22 0x22c4b082fb0b2a 0x1a1c33185eb0c06 0x3642d8854d003e) (w 0xbc01580ae805f 0x4005836b00da 0x2c3c8880b0052 0x3dc20140018002)) (q (w 0x4bc3fe800b8662 0x2032017c0010052 0x7c27c84ff0fda 0x2d342ba4033803a) (w 0x9e013821105ce 0x1b9c0e2809d104d 0x128202cc7450e82 0x71436d8b7f01ce))) (q (q (w 0x15d418580890912 0x171401380590742 0x30ac53486010a9e 0x1a840198bcb13a6) (w 0xdac2d785bd100e 0x13743438663061e 0x7401484e309be 0x201a013c0d9003e)) (q (w 0x39c5bf40598066 0xdec09c85690112 0x201c1e98b9b0536 0x148c2928033077e) (w 0x36435084df09fe 0x29a43a5801f003a 0x137c3438663086a 0xce00f801d09c6))))) (q (q (q (q (w 0x13fc292811304e1 0x4fa036c01d003e 0x30ac36d81bf16de 0x224244806d13a6) (w 0x15c410482110616 0x9c35080330a9e 0xc3c1b584df136e 0xbc34386630002)) (q (w 0x36400f801d0052 0xce097800a804f 0x7400f80590695 0x21626887bc80b3) (w 0xaac04882930eed 0xc044cb409b8552 0x12c06d80f30136 0xcc02c85bd010a))) (q (q (w 0x2da42f485ed07d6 0x41b580270d46 0xbc343866301b2 0x1e22013c01f0052) (w 0x409780270016 0x180c22440278052 0x1b417989d31856 0xa6c10480890912)) (q (w 0x138c350896105f6 0x16c4666868709be 0x7c00e854d0cc6 0x2f9c1a4405981b2) (w 0xa2002c54d000a 0x80c04d40338066 0xbfc06d80f3061a 0xc8c27f80050096)))) (q (q (q (w 0x10d4269871b0e96 0x17a45b483eb030a 0xdac02c86a30bda 0x198c2d88ccd0d0e) (w 0x7c00e80290a9a 0x161c354400581b2 0x2154019800509fa 0x15342d88ccd00b2)) (q (w 0xdac06c802f004e 0x743318001061e 0x1600f86870052 0xe001805715cd) (w 0x9e41e87ed106d 0x13fc29183bf1216 0xbe00f801d09f2 0x1a1c21a874b14d2))) (q (q (w 0x138c26f801f0cc6 0x30743694033803a 0x9c3a48063133a 0x13e427f8525005e) (w 0xbe3c8801f003a 0x1cc40318ba706c9 0x16fc1aa87270022 0x274c615801181b2)) (q (w 0x2aec2b8820f005e 0x138c01985eb0a9e 0x742df868709be 0xce00f866301b2) (w 0x99c3a58cdb0165 0x13f4013843500c6 0x742df84f909fe 0x1b63c8801f01b2)))))) (q (q (q (q (q (w 0xbcc61585871445 0x2da442a85ed00da 0x7434380330d46 0x1e4400f866301b2) (w 0x8dc1308bdc8067 0xe842cb8329120e 0x198c2df8b19106e 0x20f427c80d90a9a)) (q (w 0x1b600f801d09fe 0x18c4ce85f30279 0x1cf438c800300da 0x135c26c83fb0e0a) (w 0x7c00e850309fe 0x321415f80108007 0x1a1c2f586030116 0x3642a6801f0cc6))) (q (q (w 0x4600e84e309be 0x149441e86810005 0xc3c00e801f09fe 0x2b245d386a68007) (w 0x36400e85bf00ae 0x16fc350856e80af 0x322036c0d90a9a 0x18c5d3859b04b6)) (q (w 0x15c043806d0566 0x1ba400189d31856 0x137c271801109b2 0xdac18780330d0e) (w 0x7400f86630f22 0xdac3c880af0052 0x1a8407c843c8007 0x74106804509be)))) (q (q (q (w 0x2642008c0d90b7e 0x1aa42cd8ac90572 0x21545b2804b0bda 0x11400886a316d2) (w 0x16fc001820d1726 0x4187836b000a 0xa400e866301b2 0x2a12000c01f0d0e)) (q (w 0x166c3838c291836 0x17b442a8b69030a 0x198c00e86870d46 0x20ca001c0d9003e) (w 0xe441c7865105fa 0x4424801f0cc6 0x1d52002c01f0d0e 0x26dc40185bf041a))) (q (q (w 0xe2c00780070f3a 0x20cc06c83f907e6 0x2a003c001000a 0x241a002c0050026) (w 0x1c0028803041a 0x41c580d91066 0x1627c80268003 0x17dc300819f1796)) (q (w 0x1e00f8663003a 0x211a005c5e90ffa 0x261a781110012 0x2ff40f186f7108d) (w 0x339421a874b077e 0x32140cf82f3051a 0x17dc31e8601088a 0x7433182990a3e))))) (q (q (q (q (w 0x3642de801f0d0e 0x17b4004800b0ffa 0x17a400080d90bd6 0x20c4499882e8017) (w 0x198c3fe85f70c02 0x400f801d0856 0x2a42cf81ca801f 0x3ac2fd867d0bee)) (q (w 0x2c2af800f069e 0x7c00e842b0bd2 0x34423400b8002 0x3600080090f32) (w 0x494113869b05b1 0x7400f82990a3e 0x33c3008aad025e 0xd6c0358c3f190a))) (q (q (w 0x340e087fd105e 0x10ac331812f0012 0x2c000801f003a 0x60415e8374801b) (w 0x2c0c1cd8525190a 0x28dc26f84e315ca 0x20f4257816908e2 0x20c4417835b00b6)) (q (w 0x7433180d90ffa 0x3e00f80010d0e 0x16c431867d1a69 0x3c00e834f108e) (w 0x7c000800d0abe 0x2acc264400b8016 0x26411a82c1060a 0x1be457d8753086a)))) (q (q (q (w 0x16fc1ad89d1190a 0x17ac00f8663003a 0xd3c41780d90bda 0x36000800b0bc2) (w 0x2a9427c841d004d 0x20bc1ad805b1606 0x3e06c801f003a 0xb5416b839b084d)) (q (w 0x12bc013837515ca 0x20f427c85030a4a 0xd6c02d8c85112a 0x3c2af882f0f22) (w 0x28dc55d834f1a4e 0x2c2df85e1001a 0x1a1c00e866301b2 0x20c2005c01f0002))) (q (q (w 0x70c16c400d8002 0xd6c015806b187e 0x33340068bbb105e 0x74331812f0012) (w 0x16c42a6801f0d0e 0x36400085eb0016 0x2a1c35081c2801f 0x1e441ad88951776)) (q (w 0x1a1c00e800d105e 0x3642f685eb0016 0x2c645e54011803e 0x21740bf860106c6) (w 0x17a400f8663003a 0x9e06c85ed0bd6 0x12bc01383c901d9 0x243402d886308d6)))))))) (q (q (q (q (q (w 0x441a78c5301d6 0x74215800f0abe 0x42f4800b003e 0x2a1c1378b18801f) (w 0x3641ad8a8b1822 0x4600f83fd003a 0x1784666834f105e 0x198c2f585ed001e)) (q (w 0x16c42a68001003e 0x3212007c0d90016 0x1e441ad802b0c06 0x7c3318a37105e) (w 0xa6005800f001a 0x12bc51b8b4715c9 0xa42af87fd00c2 0x7c0008687001a))) (q (q (w 0x36400585b10a9a 0x12bc5c04029801e 0x211c02d88630ade 0x241a78a370abe) (w 0x400e801f0052 0x36400585b10a9a 0x180c0084009801e 0x138c666882f0b6a)) (q (w 0x242f08a37069e 0x2c2a685b1001e 0x7c331800101b2 0x3fc6924009803a) (w 0xa3437b827f0017 0x17dc0038601190a 0x17ac2f4842b0ffa 0x198c55680010bda)))) (q (q (q (w 0x7c61e81c101b2 0x1ff2007c01d001a 0xc3c0078011833a 0x2cb2007c00d0012) (w 0x13f4001835d05aa 0x2ab435088ed0a56 0xe00f801d0382 0x13e423584af13d5)) (q (w 0x744a18895107a 0x7a014c01f0d0e 0x29a015c01d11da 0xac41e84af023e) (w 0x1e44350802906de 0x103c00780030abe 0x24187801d0cc6 0x17b42f5801f0d0e))) (q (q (w 0xe006800101b2 0x2a3c3fe8619106d 0x1a84295852f088a 0x30f40e08ccd1776) (w 0x1a1c00e842b0cc6 0x342f585e9003e 0x36400185b10a9a 0x2418780110002)) (q (w 0x1aac1b1400f801a 0x1d841a58b190386 0x16c4331854d199a 0x7400f81b301b2) (w 0x88c64f88948023 0x17ac343801117b2 0x333435083fd0bda 0x198c06c85b10a9a))))) (q (q (q (q (w 0xc007801d003e 0x2ac4024003801a 0x17ec3df8cc90246 0x3ac00f819f10c6) (w 0x18042cf8001003a 0x3ac00f842b0bee 0x1232007c001003a 0x80c15482ab0122)) (q (w 0x36c18080f3061a 0x7400f80d900ee 0x4600087990bd2 0x442af84c70261) (w 0xc3c01386a117ce 0x17ac00f86870856 0x3ac14c85e10bda 0x3c2d8854d003a))) (q (q (w 0x242f480030002 0xe001834f01b2 0x67c4a186010441 0x89c28482dd0d32) (w 0x10ac0038471053e 0x740e080010d0e 0x16f400f800d187a 0x2252003c5f901b2)) (q (w 0x1a1c00e8943000a 0x25b45074011803e 0x9fc07f81a1027a 0x20dc10184870022) (w 0x36400e81c10842 0x2ff2013c01f187a 0x744b782d9076e 0x321415e85030c02)))) (q (q (w 0x2ab43318c3f112a 0x7400f8c3d0382 0x153c62582828057 0x25b42cd80550a3e) (w 0x3fc0d08d25027a 0xac1af835d04fe 0x1c2fd80bf004e 0x137c26e87fd049e)) (w 0x7045568a3709c6 0x74004800d187a 0x1e00180d9003e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15302402076),(1,125351640973340),(2,459419394566062132),(3,68914379987635720027439132),(4,125356539920412),(5,680096874946043921),(6,125348620959772),(7,8707890124118108405788),(8,1026876794965835828),(9,106115154387097),(10,65289373785582407280435347),(12,128657491853445),(13,9445795941159391469737),(14,1867872),(15,1867902),(16,128657491853459),(17,128657491853475),(18,72241213847278076256059444),(20,9076825005595721973812),(22,11953832472922518978585),(23,37885066920886392272874463649320869892),(26,15839568035),(27,129757741391974),(28,58035228504519832748228672),(29,12953321568),(30,129755325407260),(31,108312969625746),(32,128656552230940),(33,1112506767919538279),(38,869294793842212892),(39,3726679174595119095828),(40,3800358072196287201305),(41,869296443176157224),(44,564531791185380152528628785177),(45,69825498636343),(47,37885148072802589873383621491949805589),(50,60480052191273),(51,118760141488181),(52,14831845441),(55,824251650809536564),(56,106113677393948),(57,63778216502048674079121540),(60,125906363736227),(61,869295343664807988),(62,869294793842212960),(63,900803498022609028),(64,14831845404),(65,3837170494450901999641),(66,3837377671029682544645),(70,9731940380),(71,609127254935216706321675763776),(73,120960775897220),(74,13758627868),(75,918813498284212253),(79,990901882338869345),(81,963840145755660340),(82,135255098613915),(83,184098786894740150909149991832672085007172834289008646),(84,8117432172631837638684),(88,15638241382),(89,1967594299905833838603212238823430),(90,463904850170945558),(91,13423403111),(92,11678236816),(93,3732416503905819103264425375924249),(94,9445422085758356553780),(97,120960775880732),(98,7121271975398905897056),(99,4056959803972951761959797733621785),(101,15369691337),(102,15369576544),(104,3837386685926860963862),(105,38551851406509712621966464366888673377),(106,11602029736067659326807039755094706603395811319814),(107,15369314469),(108,1867876),(111,1076488965479981159),(114,574468862844135293222097043521),(116,819724957680066612),(117,105564391079964),(126,477891100340280185868410847272),(130,55011733134140474068090932),(131,106114684026908),(133,136200170558174712865529352214260090995041693040082968),(134,7121235930105386532904),(135,106115154255900),(141,15906586676),(144,4848080273097438978073436172894304),(147,572022030774812719),(148,864791743970459671),(149,968326699999764501),(150,129207448117277),(152,7084238822330750910504),(153,125908712718499),(154,2361403943107344596998),(155,963870384339034164),(160,8560118009301034016901),(161,137454121836646),(162,172881887543903900103584405902558645764100),(163,120956547743772),(164,10671341596),(165,37885188637626028564694090926505639940),(166,3800421122591875735577),(168,65289373785574159936569476),(169,1071974371340607590),(174,7121267464103233831008),(175,10403078172),(176,120406926319644),(178,1031443076018184288),(179,968380035039043728),(181,106114214731804),(182,4787223123837444722041542645784609),(185,7933005259341371850849),(187,172881056634372714507233718063515660582918),(189,61026586763311),(190,15369789542),(193,120957017735196),(194,15053092658833045274690),(197,65289115526649130328825958),(198,138004078985426),(199,14832853020),(200,328785315336847385),(201,16577765545),(202,1076488965278654567),(204,609133300449902632736692101217),(207,69826371133527),(209,106115154034716),(210,118210990096486),(213,1433726),(215,129758143692902),(216,118210385674304),(219,74355689743415987142918169),(228,68312389306370385913757720),(229,95668317397020),(231,69275675533340),(232,15369273446),(233,14765711456),(234,1794076),(236,106113677860892),(237,12886278208),(239,1153058957989757024),(240,534855084113614949259064533124),(243,106113677860960),(244,140745944981599),(245,39549320097733549837842482221934747745),(250,1967626492089252924174547663650822),(251,9076816018191838273683),(252,106115154255974),(254,15772459141),(255,9076798001593970114583),(258,8560226109437798056039),(261,14698094688),(266,106114214789216),(267,106115154313369),(269,125907571646627),(270,15369281699),(271,106115221364862),(273,1416241617112322320978191464731873665345519622),(274,140751917793376),(279,17248010336),(280,1744467981481975171897052941721616),(285,828755250437464166),(290,127558718603469),(292,92919941062758),(294,96218610196582),(295,100616656707686),(296,130307497607233),(298,122610244370528),(300,1031448574112604225),(302,819750800901554279),(306,549710667369536414716009046057),(310,101167352037528),(311,31435871668058053327265809),(313,1126030764565946594),(315,423386197419933721),(316,1108003719121911904),(317,9076766467048917327968),(318,118209849516179),(319,45944715740591253635981364),(327,8560190076241860485289),(330,1126030764565946531),(332,1450153),(333,17946687563788351765350593908302725124),(335,1941709),(336,12953518206),(337,58337459990928342710452311),(338,140752857989289),(339,135255098613907),(340,129754184581260),(341,129754184630436),(342,1044961022799724707),(343,1062946280492531852),(345,3911115109379162546180),(346,12953460905),(356,15906726117),(364,1807988106798641053702),(365,129207985569894),(366,14362869846),(368,125906430795912),(369,495452590436966473),(370,131400095686697),(371,14161297540),(372,2048175),(374,235),(375,7084310916762589200412),(376,14698151964),(377,69827176546398),(378,70125113998062017867710609),(381,486445941273698309),(387,128657693081628),(392,16040050790),(394,8560320667433155698740),(395,95668317397088),(396,34088551759894),(400,1004359347591594057),(402,106113140768796),(405,619028357102712614083636478048),(406,680096876355330065),(416,2056318),(421,172883715516359265245601222190628667408390),(422,129757741654169),(427,16577388670),(428,9076870068534930620518),(433,60480052568134),(440,14631403667),(444,16577650814),(448,106115086925865),(449,1204381814968621811881270167616687441633656836),(451,140750441873561),(452,9076870068534930358374),(457,108312768168068),(459,972885282524381316),(460,124805442584708),(465,16846250110),(467,16846119038),(472,16576921702),(477,179226167279687),(478,1031445274437165220),(480,17248559230),(481,14362935495),(482,128104446853172),(485,100067035111527),(487,17181450400),(496,16040943742),(499,122610245099646),(501,1581233),(502,141300197212256),(504,163424709612943488351884935172),(510,4685941425712683933737),(512,140753462083710),(514,12885426217),(515,30829600855720030204313616),(516,120407396073604),(517,129203489095812),(519,16577388646),(528,2190757759251507702798627941646361),(529,9664708636),(532,1004422574275289185),(533,141300130111585),(535,14832738332),(538,1783483732595408962),(551,29017208385589903601303558),(552,1049464070926041191),(556,14027399264),(557,15369609379),(558,14026940512),(559,941364485729419361),(569,9076770979995400216723),(573,15771787292),(581,140753998954622),(584,8707624400198174908468),(585,75566940591480358435487945),(587,869295343665135712),(590,15369576550),(594,11274616861),(595,15369535657),(597,14564384864),(598,106111328583708),(600,2048163),(603,14563876960),(606,977398780306587745),(607,14698610716),(610,67959357408044335892045904457857572870),(617,1769972933713297474),(624,572010485097168925),(627,21103969149531304502132178767990464518),(629,128108473950310),(632,12953043046),(633,129207985635491),(634,10200784920),(635,1153058958459986046),(644,128657491853504),(650,1153052360919990368),(654,120957017563164),(656,1126035159725883494),(675,1941733),(676,9445723876418527690848),(683,16577650790),(687,12886147096),(717,262470491963644309505084358662),(722,69217792367483099658092646),(723,14462819345579271913478),(724,15369314406),(726,109962437927015),(729,163423802475829895813851561988),(730,495452590638030889),(733,55617339782617703566205001),(739,127558718431396),(742,125905088528524),(749,15369576617),(752,105557411569692),(754,1941739),(764,1925222),(765,11342733414),(766,125907236102246),(773,129757741858949),(777,1108014716520022118),(781,38083524784854321131028486),(786,130307497607220),(791,129207985578148),(792,75566940487869525365293159),(803,127558718521540),(807,1058465770475077772),(822,869294787197820956),(827,129754184671396),(834,9445777926760680521824),(839,869264001006379033),(869,17248559200),(873,14499438098204019703812),(874,14647012050793696116740),(891,2576128490155725788161253572739078),(897,53332622417945),(905,3350821),(925,89070240825351),(928,3252549),(931,3187015),(940,262470491963644302907209203716),(941,32039854998554296940249104),(947,900808995714924616),(955,756693807639068712),(961,1062977070777794662),(977,828762947690086502),(981,968384433085423718),(984,9224480023530461003879),(989,8707894635969509474406),(996,7932928714642730197138),(998,729666712316706840),(1005,1108014716520284262),(1012,89070240825396),(1017,53331481927712),(1041,53332622811168),(1055,980480551227206587906200436742),(1066,4686022498754461663263),(1072,100059853537308),(1080,120957151887492),(1095,106114550341728),(1098,8523595838),(1105,247727119315181573),(1107,905329639316308121),(1110,65289927187899670831825049),(1112,106114550341785),(1120,55617339782617703767531593),(1126,109964048269365),(1128,53332622442525),(1133,75318694191126),(1135,13422362689),(1136,14765719699),(1142,572010485164728352),(1153,10335994003),(1157,360328107062009881),(1169,128658230165701),(1171,1044961022799585444),(1182,15235514584),(1185,572024229395619902),(1200,59380540940324),(1205,129208187396292),(1207,1071965574308085862),(1208,463922444504809545),(1209,1044961022799323269),(1223,6161744002556537618502),(1226,125909316288644),(1235,118207836004499),(1243,106115154387046),(1246,3837359656632314044433),(1249,531454995149824019),(1258,531478088451285062),(1262,125909249630372),(1263,1053962173263708200),(1272,11274821672),(1278,9445602260534743597208),(1279,129757741654118),(1280,106114214789273),(1281,463904850171043881),(1289,680083678659026964),(1301,9076626847213527654544),(1307,8523710556),(1314,9076843043634604195911),(1324,14698610784),(1328,135255702675666),(1332,2576168112700570624422408457125954),(1333,16846127320),(1337,129757741859017),(1342,12885426205),(1344,128657491853364),(1349,463926291654434857),(1351,2576128492272047016320048250077190),(1352,1053962173935091798),(1356,8560081976655387877385),(1362,292768063391211537),(1366,2147688455),(1370,292756517445337105),(1373,486445941138989091),(1378,468400752277348360),(1381,1062975419295498403),(1383,247607957051727731906119254020),(1404,486447590608248900),(1409,572024229194113079),(1410,1062977069368344687),(1419,184665178854596613),(1420,38387305919409498479984711),(1438,4058752127208035762198),(1456,391851654649405465),(1458,31435650392684366317953041),(1460,7181475932),(1478,118210789040281),(1488,3578997148809330630676),(1495,12214345782),(1498,1053962173263970376),(1500,8449514110450958409861),(1501,572024229798092847),(1507,53331682893849),(1508,328789163828871193),(1517,999917328065290387),(1518,83015275585544),(1528,65289890294415920385376392),(1538,1062977070777917636),(1540,1126035162142490787),(1542,463901001746030614),(1554,129208187396260),(1556,436871705521209361),(1566,10201079832),(1567,684600474036846640),(1571,69825498636350),(1596,125908578615429),(1601,8781713156152967176329),(1618,21103746035596512866925192324785225734),(1619,14362001473),(1621,3837386685926861209608),(1628,531472589483319315),(1634,9076816018188281086004),(1638,531481937547378695),(1641,138004079018200),(1643,125908847100037),(1652,16846201029),(1667,1126035162478100684),(1675,463924643527991334),(1685,1053963273715253452),(1690,14765711513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2469771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9fc017832d0705 0x44107835f06ba 0x28dc27184df0842 0x16fc55d81c1155a) (w 0x7c61e80d9003a 0xb5428182308023 0x250c61f8aa5112a 0x18c09e80ff04fe)) (q (w 0x740e086870022 0xc3c003801f187a 0x1e004800d0006 0x29ac06182e90395) (w 0xf4420382688023 0x29a42968af90896 0x12bc41b883d09fe 0xdbc1b680110972))) (q (q (w 0x138c014835f06ba 0xc3c51b84dd09be 0x198c55d840f0d0e 0x1ff400180d90b7e) (w 0x1c004800d00de 0xeea003c01d003e 0x1cf41b1819f0e8e 0x74159802d0c06)) (q (w 0xb62013c0d9003e 0x11ac34084a90016 0x225416e84f90a06 0x1a1c00e8943187e) (w 0x2f72005c01f187a 0x11ac34084a9079a 0x13fc35582dd06c6 0x36400f801d09f2)))) (q (q (q (w 0x1bda014c3c9016e 0xbcc29686030896 0x198c666800b0052 0xf2405b86871776) (w 0xbec2a6856f004e 0x137c27180d90b62 0x740e08003146e 0x7c004800d187a)) (q (w 0x16ca005c0070002 0x2e84103813d01ba 0x15bc013800b00c6 0x137c2718ccd05f6) (w 0x30f40e08961146e 0xc00e801f0cc6 0x1c2d8854d001a 0x5144b8400b81b2))) (q (q (w 0x20dc41e84ff033e 0x333400884b9095e 0x28dc107820709ba 0x2c03787fd12c2) (w 0x34003854d0b62 0x7400f866301b2 0x102003c0030012 0x16bc309800f053e)) (q (w 0x4075824f081e 0x40c0d288628017 0xc2c0a5813901fe 0x108442e82090422) (w 0x28dc27184df0f32 0x3606c801f003a 0x21414d81290271 0x2a40d6800b001a))))) (q (q (q (q (w 0x28dc26e84df0bf6 0xc00f80d90abe 0x740758799000e 0x25ba005c0090002) (w 0x13fc1e182f30c02 0x2c098808f090a 0x24187840f049e 0x3ac2f0801f0d0e)) (q (w 0x28da005c001003a 0x3600f855f00b2 0x4c419a88c10071 0x2c4b08203001a) (w 0x7406c85e101d6 0x7c0008009061e 0x1c1a780070006 0x21641a788328007))) (q (q (w 0x12000c0010006 0x7c0da870311da 0xe000801d09ca 0x2ab438180d5105d) (w 0x14bc51b84470bd6 0x3643e381b50006 0x74272801f0d0e 0x2cc02f40038002)) (q (w 0x21540788759040e 0x2c5c2978aad09c2 0x139434381b5009e 0x7c00086630b7e) (w 0x1f1c002c0d9003a 0x4fc07a8212800f 0x165c060857303de 0x7c58c875b005a)))) (q (q (q (w 0x40da80d90a9a 0x1c4c21a8741003a 0x234427080d5030a 0x139434381b50a5e) (w 0x153400e8ccd0002 0x3642d8801f0cc6 0x17b4003882f0f8e 0x3640018a370bd6)) (q (w 0x400e84e5003e 0x59c13e84908007 0x9b42f4883d048e 0x13941988a3711da) (w 0x7400081b50ffa 0x105c0024007803e 0x13945e38a3716d2 0x36400f801d0002))) (q (q (w 0x20c43e38003000e 0x161a980008007 0x3a407e40038006 0x16f42d8801d003e) (w 0x464053400781b2 0x8ec2fd85570fd2 0x1e4400e801f0cc6 0x2c644c74009895e)) (q (w 0x198c41b834b114e 0x15343c8801d003e 0x169c093400b81b2 0x14bc269844b151e) (w 0x198c5b484e111a2 0x139400f8a370bda 0x3606c8001003a 0x2c00681ad1401)))))) (q (q (q (q (q (w 0x20f43fe87910012 0x1a1c0298b6900b6 0x139400f8a370bda 0x1c06c8001003a) (w 0x7a003c003105e 0xc62004c01d02e6 0x26f426285a7046a 0x127c0c284d3076e)) (q (w 0x20dc27384f909fa 0x155c05380ff0012 0x16c41e846b095e 0x21545b485bf105e) (w 0x28dc2f686870cc6 0x400e84e5003e 0x2c641a5400981b2 0x2e00e801f0cc6))) (q (q (w 0x11440dc816d02ed 0x181c00583c9001a 0x241f58a8b0b6a 0x17a42f68791105e) (w 0x97c51b8b6910aa 0x1a1c33180d9000e 0x400e84e5003e 0x1e00288310006)) (q (w 0x47c00a87a30f91 0x4c19984af0f56 0x2e242807a8013 0x28dc2f585ed0695) (w 0x2c41e84ff1182 0x434384e503f2 0xccc00e801f0cc6 0x1c002879101b2)))) (q (q (q (w 0x1441840038006 0xd4400040038006 0xc00288328003 0xe2b180018002) (w 0x42a380370ff9 0x2a0434c8142800b 0x91402d883d05b6 0x1e000817d0162)) (q (w 0xd454085571989 0x151c2fc883d0c16 0x5f4058824500b6 0x48431a400b8002) (w 0x1b2c058854707d6 0x2c006c001019a 0x14417825f09e2 0xec415382508017))) (q (q (w 0xc5401b85fb0fd2 0x40be84eb12e6 0x74c05880e4801f 0x3c1a880070102) (w 0x40978831105e 0x6bc22d8508800f 0x11b412c82510fd2 0xec41a0865f08de)) (q (w 0x40be8831000e 0x12bc05140078016 0xe4c08a814f0416 0x92403a88b10172) (w 0x18942d28289049a 0xdc15a85fd066e 0x5f4275897301ae 0x6340a1400b8002))))) (q (q (q (q (w 0x16c41e846b095e 0x34007c00102fa 0x2005c82f0016 0xe9c24940118b52) (w 0x27fc25c82c90c4a 0x2a0200ac0010762 0x13c200ec3a70746 0xcdc10f400b8016)) (q (w 0x334c25887e8803f 0x12dc0348cd711c2 0x3e0008831001e 0x74412281eb0711) (w 0x5f405885470622 0x5400880010762 0x5411780bc802b 0x1f1c417800b001e))) (q (q (w 0x12bc0f04007800e 0xf541168a448017 0x18c2e0839b0322 0x74441b87830406) (w 0x1f1c0be849d0a8e 0x103c007c0010162 0x8200ac9b70ffa 0x1f6c08b8903014a)) (q (w 0x12742a383c30f76 0x103c0be80b1048a 0x2c41ac40218002 0x5f41e182f30c02) (w 0x441e84ff0d0e 0x4004840f093a 0x9140128152804f 0x1fa4000817d0162)))) (q (q (q (w 0x12dc0f380c50316 0x260048333004e 0x2c4122801d0a41 0x54004800102fa) (w 0x12004c007081e 0x10a2002c40f001e 0x269c034800f834e 0x1fa469a84a30392)) (q (w 0x1214235811f095e 0x744010860b043a 0x4bc207817d0a8e 0x5641880050002) (w 0x914010801d0285 0x54000817d0162 0x160038009000a 0x2003c5d30001))) (q (q (w 0x174400040098752 0x862a38000802b 0x2012c5590001 0x15fc00040278ab6) (w 0xae2be80008053 0x2016c3b30001 0x173c000402f875a 0xde17080008067)) (q (w 0x201cc5830001 0x249c00040419772 0x12e6028000808b 0x2027c45b0001) (w 0x248c000405789e6 0x16e63c800080b3 0x202fc34d0001 0x335c00040618b9a))))))) (q (q (q (q (q (q (w 0x1b6612800080d7 0x2037ca610001 0x129c00040778bb6 0x216565800080f7) (w 0x2043c2a50001 0x4cc000408999d2 0x23e05880008117 0x2048c49d0001)) (q (w 0x2774000409982fa 0x27653980008137 0x2050c96b0001 0xc1e240a385b6) (w 0x29e1de8000814b 0x2054c21b0001 0xc56740ab9812 0x2be10e80008007))) (q (q (w 0x2058c2ad0001 0x182c00040b38b8e 0x2f60c980008173 0x205fc0d70001) (w 0x32c000407980f2 0x30e34280008183 0x2062c6470001 0x18bc00040c983a2)) (q (w 0x6e00d80008197 0x201ac0350001 0x7f400040cd819a 0x3560b28000819f) (w 0x162000c9950001 0xfc00880a3054e 0x23c04c80210056 0x16201fc0c9015e)))) (q (q (q (w 0x12f41a984bf0bf2 0xac048803f0aae 0x3404780990042 0x21c2006c0050022) (w 0x1a64055403f8a3a 0x1640c781828123 0xd4c0ec85f902be 0x2e401580af0726)) (q (w 0x23c04c80210192 0xbc2006c00d000a 0x44075402b83b2 0x34002834f06a6) (w 0x5841f384da800b 0x63c25f8409097a 0x1022006c2e7074e 0xb404f401183ee))) (q (q (w 0x2f6c00780ee811f 0x3e23580110246 0x11f45f8807302a1 0x1c410a401180d6) (w 0xfac010863c80e3 0x29a039c6cb08b2 0x195432c8d07031e 0x2fc02280b300da)) (q (w 0x19545154099800e 0x11417a83990496 0xad405f80410502 0x10619880a9000e) (w 0x2e4067829f1a0d 0x197432d846d05ce 0xa8c54840458902 0x63c1f580330142))))) (q (q (q (q (w 0x10c02284dd085e 0x10e00280c10012 0x11624086570089 0x28e32c80251a0d) (w 0x26a021c0430541 0xcf40218027015e 0xb1c30d40438132 0x9dc61480b50a02)) (q (w 0x20f411c80650212 0x20bc3c887c70ffa 0x9404e4099800a 0x10bc0c7811b1502) (w 0x277a012c009008a 0x404e409b85da 0x17a41b882ed0032 0xd04683409d946e))) (q (q (w 0x63c04e835705da 0x2402284dd085e 0xd043188004813b 0x240ea808a814f) (w 0xd9a021c043013a 0x1ccc134883f0c06 0x1b4c36a805d037e 0x270c0bd819707e2)) (q (w 0x8e40328a03181a 0x19942dc88a30106 0x8402f405d800a 0x1ca021c04300bf) (w 0x10e02180738066 0x111408488db0409 0xd4c5e3883d105e 0x13d40028009036a)))) (q (q (q (w 0x1c02180c10082 0xd4c09b8098800f 0xd041e084f68083 0x1c0c41e84f909fe) (w 0x10427a808386a6 0x304021800706d6 0x1060578084800f 0x7c042c353026d)) (q (w 0x129402180070182 0x2141c0401f8086 0x7e02180c1003e 0x22c446884ff0355) (w 0xd4c41e8217035a 0x3040038043003e 0x7e1a087b0800f 0x19da003c00700e5))) (q (q (w 0xcaa021c88f06ee 0xa0a039c15d0662 0xaac04683cb00fe 0x1ec05f82a9005a) (w 0x1417b80070042 0x652045c0a5010b 0x2fc31b82ab0196 0x22c5e384450042)) (q (w 0x1417b80a50f8e 0xf6454781f48117 0x15415b88550bb2 0x13742178a810736) (w 0x12fc23f8155115a 0x19ac1b581d91a6a 0x20dc2db87911066 0xcdc097846b000e)))))) (q (q (q (q (q (w 0x25a04cc005095e 0x2cc154803700ea 0x139451b85e9017e 0x22c19b81410132) (w 0x1a1c09b80a505ee 0xd4c00a808480eb 0x1d2042c16b00ea 0xdf203ac08506a6)) (q (w 0xcf41f58021007a 0x1c0c3038ca4810b 0x20dc3e38065178e 0x20cc3c887fd105e) (w 0x2140038353000a 0x1794139408580ea 0x180454086550ca6 0x11ac25f8199085e))) (q (q (w 0x4dc2578d3500ca 0x1c05b87fd105e 0x11ec3bb408b800a 0xfa04cc9df019e) (w 0x26408584dd06e2 0x16b4335836b006a 0x840028095000e 0x4bc1b588610056)) (q (w 0x1d4045866d03b2 0x133c540402b810a 0x11fc4d3812d005e 0x17a401a87e91a6a) (w 0x11ac2578a3700b6 0xac1a9813709ca 0x37c641402b810a 0x84065802d00fe)))) (q (q (q (w 0x1405f807b006e 0xcc400a82f7051e 0xfe01580070026 0x75401e80951501) (w 0x1354077403d85da 0x3c0918bdb0146 0x23c04f8871005e 0x14340846b016e)) (q (w 0x9c057802880eb 0x33c007840a804f 0x10bc0c78a810146 0x1434080b700ea) (w 0x11ac34081fe80ff 0x6d404184f9027a 0x1400380b70e06 0x20c010803c8107))) (q (q (w 0x1f1c3fe80630f8e 0x26a01ec007106e 0x11f2041c42f031e 0x23c03a82e7097a) (w 0x20e00380350106 0xd203ac00700e9 0x8dc09a40358042 0x2d940c88bc910aa)) (q (w 0x1f3439d82030d0e 0x2e400780390ece 0x63c0cc80a308f2 0xd403a84dd085e) (w 0x2dc1b5846b0d02 0x1433580070042 0x15c25f8d2a801f 0xfac0478093009e))))) (q (q (q (q (w 0xe5a01ac007097a 0xbb41b880590032 0x8a00cc18f085e 0x10bc0c7801900ae) (w 0x20c00784bd006a 0x1c2d6802107d6 0xd4c002802b007e 0x3e01f802b007a)) (q (w 0x1441b88c11079 0x641a9810e8033 0x1c19980b7171a 0x3e015800f000a) (w 0x6e222801b0ff9 0x6a015c00f0099 0x2f1c1e0868f0042 0xac1a987c7105e))) (q (q (w 0x3c0d1801b801e 0x1c0c27c848a8057 0xd5c1a987c70782 0x6e015800f0036) (w 0xf041c08053070d 0xac1a983248057 0x7a015c00f0036 0x141ab83330026)) (q (w 0x3e007801b0056 0x25a009c3eb020e 0xb3c12e82af002e 0xdc14183310796) (w 0x111422e83d900aa 0x2fc31a80c30736 0x1b2c00a807b010e 0x5e00283eb0042)))) (q (q (q (w 0xea009c3530025 0x5c038401b83ce 0x1c41b87fd0b6e 0x5e0078013000a) (w 0x6b40218203036d 0xdfc01086cb079e 0x97c1f589fd0d02 0x1f1c0038837002e)) (q (w 0x4c41e800f0d96 0xae5098278803f 0xfac31c8601018d 0x1436580070042) (w 0x1f1c1dc890b088a 0x7c00b800f106e 0x5e0098005000e 0x11c02480d10f49))) (q (q (w 0x3c00d401f800a 0xfb41124017802e 0x4140f48b3c8037 0x6c41e83b90212) (w 0x30c00e8073105e 0x1f1c2db801505ee 0x199400388370ffa 0x14007801707da)) (q (w 0xd5c05340138026 0x3c00b807c8037 0xd040ef801a803b 0x3c009825f07da) (w 0x432009c017003a 0x100200dc25f05ee 0x1468b864b0642 0x7428a883c803b)))))))) (q (q (q (q (q (q (w 0x6c3fe823905ca 0x20bc003883707da 0xd4c2564007800a 0x3c0098017000e) (w 0x3c00b8013092e 0xa6420f80d2800f 0x5403b808700f6 0x233441b400f800a)) (q (w 0x180c1114013800e 0x1ff43f9806504de 0x2ebc58188330f22 0x16b4343834f0382) (w 0x1c002855f0026 0x200402e8830802f 0x1c42388590f32 0x5c06081368037))) (q (q (w 0x10ac007801b069e 0x3e003833b0abe 0x2fc0148a590145 0x35400a8021017a) (w 0x5e007846b0956 0xdc1cd80551955 0x5c16e800500f6 0x33400985b70676)) (q (w 0x5e0028007001e 0x99200dc0070361 0x2c0c3fe835b09f2 0x12ac00d834f175e) (w 0x20c200dc0050d0e 0x144238801029a 0xd6c5b0401d800e 0xb741dc801d175e)))) (q (q (q (w 0x4c2db80170036 0x142af800f019a 0x2b406f400f800e 0xbc065863508be) (w 0x1ec05f829900ee 0x1400a8021010e 0x6e00381da802f 0x8401980270049)) (q (w 0x13c0488022803b 0x1a04235806f00fe 0xd3c1a8801d0032 0x10ac00b833f0036) (w 0x345a00cc007001e 0x9ec16e8cab1532 0xb401483930a96 0x2fc14c80270736))) (q (q (w 0x2dc010807b017a 0x5406680130b6e 0x640078007000a 0x1a04095802a8037) (w 0x2040208044803b 0x32ac1cd802106a6 0x2004031801d05ba 0x4c2db80b71062)) (q (w 0x760038005019a 0xc41358ac50005 0x113c55a82d71972 0x32ac48585070826) (w 0x74c16e83b90b76 0x20cc3c887fd00c6 0x741a780691776 0x4c2db801b067e))))) (q (q (q (q (w 0x19ac3438019019a 0x1c002800f0abe 0x58412a84da8007 0x1974000818f001a) (w 0xa401680590cb2 0x1ec03b806d004e 0x840018015017e 0x29f2000c00701d6)) (q (w 0x162000c001000e 0x1b4013802d001a 0x5405f807b00ee 0x1202006c0210006) (w 0x2402580a1060e 0x2600380210066 0x524101808d00c1 0x1ff441780510846))) (q (q (w 0x2400980bb000a 0x70400687fd067e 0x1c0008003069e 0xc0e78001187a) (w 0x600083510002 0xe00380171001 0x10ac001801713e1 0x1c1774003800e)) (q (w 0x20c440083530002 0xa52004c0070006 0xe4c02c83e10746 0x16c23984bf08fe) (w 0x841bc846b095e 0x14000805f016e 0x2ed40c78146801b 0x1ec05f802f0196)))) (q (q (q (w 0x3e000805f100e 0x152c2228b0505c5 0x2fc1cd802907a6 0x8400a829900f6) (w 0x27c400283b90b6e 0xc0068ca7001e 0xe00483510012 0x237c004c0070809)) (q (w 0xe4a006c00100be 0x16c04484b10016 0x11ac257833908fe 0x17c05b883d171a) (w 0xd3c00280070002 0x2e001800904be 0xd7c1b788230b35 0xff462384ff0c06))) (q (q (w 0x19942dc89d5033e 0x193c540400f800a 0x524217818f011a 0x20cc00781470846) (w 0x17c00f800904be 0x16e400683b9137a 0x2c1a780050002 0x241a880030012)) (q (w 0x32c02c40038006 0xc25b80c5017e 0x12dc03340058002 0x20c400380010006) (w 0x74c0084009800e 0x400184b711c2 0x82c00a80048017 0x244f880010006)))))) (q (q (w 0x1c19c800a800b 0x18843118548800f 0x1e40588295062e 0x42f28003096e) (w 0x24f44388059000e 0x23840358a6b0906 0x1412f820b096e 0x1a40008003019a)) (w 0x30012 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h28 h30 h44 h56 h58 h60 h62 h64 h74 h89 h90 h93 h95 h106 h120 h122 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3984,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z859 u89 89),(R u101 Z1891 101),Z2806⟩,⟨⟨Z190,Z4094,Z190,Z190⟩,Z1018,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z3041 121)⟩,⟨Z496,(R u57 Z1245 57),Z2389,Z3424⟩,⟨(R Z700 u74 74),(R (R Z1655 u94 94) u95 95),(R Z2591 u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4006 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u101 Z1933 101),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z312 7),Z4141,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1103,Z2218,(R u62 (R u30 Z3178 30) 62)⟩,⟨Z531,(R (R Z1366 u28 28) u155 155),Z2435,Z3547⟩,⟨(R u71 Z736 71),(R Z1734 u42 42),Z2639,Z3913⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4028 u90 90),(R Z87 u74 74),(R Z87 u74 74)⟩,Z940,(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57)⟩,⟨(R u7 Z341 7),(R u7 Z1145 7),(R u37 Z2278 37),(R Z3262 u95 95)⟩,⟨Z577,(R u93 Z1493 93),Z2483,Z3635⟩,⟨Z777,Z1799,(R u60 Z2667 60),Z3939⟩⟩,⟨⟨⟨Z160,Z4069,Z160,Z160⟩,Z973,Z2064,Z2999⟩,⟨(R u1 Z396 1),(R u120 Z1212 120),Z2333,Z3351⟩,⟨Z632,Z1571,(R u121 Z2532 121),Z3696⟩,⟨Z800,Z1858,(R u37 Z2716 37),(R Z3962 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3988,(R u1 Z9 1),(R u1 Z9 1)⟩,Z873,(R u101 Z1898 101),(R Z2829 u56 56)⟩,⟨⟨Z284,Z4104,Z284,Z284⟩,Z1022,Z2183,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z503,(R u30 Z1294 30),Z2408,Z3443⟩,⟨(R (R Z704 u74 74) u94 94),Z1659,Z2600,Z3899⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4011 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z914 u90 90),(R u101 Z1937 101),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z319 71),Z4148,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1112,Z2222,Z3226⟩,⟨Z541,(R (R Z1389 u89 89) u95 95),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3599⟩,⟨(R u71 Z749 71),(R u106 Z1752 106),Z2644,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z947,Z2026,(R u57 Z2925 57)⟩,⟨(R Z360 u136 136),(R u71 Z1161 71),(R u101 Z2304 101),Z3300⟩,⟨Z592,(R (R (R u93 Z1497 93) u94 94) u95 95),Z2487,Z3644⟩,⟨Z782,Z1818,(R u120 Z2679 120),Z3943⟩⟩,⟨⟨⟨Z164,Z4074,Z164,Z164⟩,(R (R Z995 u28 28) u148 148),(R Z2086 u42 42),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z410 u137 137),Z1219,(R u106 Z2356 106),Z3372⟩,⟨(R u93 Z644 93),(R Z1579 u29 29),Z2551,Z3746⟩,⟨Z804,Z1867,Z2753,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3994,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,Z1905,(R u120 Z2836 120)⟩,⟨⟨Z290,Z4117,Z290,Z290⟩,(R u93 Z1051 93),(R (R Z2193 u44 44) u171 171),(R u121 Z3142 121)⟩,⟨Z515,Z1352,Z2414,Z3493⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),Z2613,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4019 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,Z1957,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z327 71),Z4161,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1126 u94 94),Z2256,(R (R Z3234 u64 64) u191 191)⟩,⟨Z547,Z1425,Z2463,Z3606⟩,⟨Z765,Z1757,(R u60 Z2649 60),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z954,(R u120 Z2049 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z365 71),(R Z1177 u95 95),(R u101 Z2313 101),Z3318⟩,⟨(R Z596 u74 74),(R u62 (R u30 Z1516 30) 62),(R u57 Z2497 57),Z3661⟩,⟨Z790,Z1831,(R u120 Z2686 120),Z3949⟩⟩,⟨⟨⟨Z182,Z4083,Z182,Z182⟩,Z1001,(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨Z441,(R u120 Z1223 120),(R u106 Z2368 106),Z3385⟩,⟨(R u30 Z664 30),Z1614,(R (R Z2563 u58 58) u178 178),Z3813⟩,⟨(R u1 Z819 1),(R u37 Z1873 37),(R u120 Z2780 120),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4002 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,Z891,(R u37 Z1910 37),Z2843⟩,⟨⟨(R Z296 u69 69),Z4122,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1060 93),Z2203,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z523,(R (R Z1362 u28 28) u155 155),Z2427,Z3505⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1704 65) 101),(R Z2619 u179 179),Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4023 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u37 (R u7 Z1973 7) 37),(R u120 Z2909 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1135 7),(R u106 Z2264 106),Z3258⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1442 u90 90) u124 124),Z2470,Z3612⟩,⟨Z773,Z1773,(R u60 Z2656 60),Z3929⟩⟩,⟨⟨⟨Z156,Z4065,Z156,Z156⟩,Z964,(R u120 Z2054 120),(R u121 Z2939 121)⟩,⟨Z386,(R (R Z1205 u22 22) u56 56),(R u101 Z2322 101),Z3323⟩,⟨(R (R Z625 u5 5) u29 29),Z1559,(R u121 Z2519 121),Z3668⟩,⟨Z796,(R (R Z1844 u44 44) u164 164),Z2700,Z3955⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,Z1008,(R u106 Z2154 106),(R u121 Z3037 121)⟩,⟨Z454,(R u120 Z1227 120),Z2382,Z3412⟩,⟨Z680,Z1651,Z2571,Z3824⟩,⟨(R u65 Z843 65),(R u37 Z1882 37),(R u120 Z2792 120),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3985,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,(R u101 Z1892 101),Z2817⟩,⟨⟨Z192,Z4101,Z192,Z192⟩,Z1019,(R (R u106 (R Z2169 u74 74) 106) u122 122),(R Z3050 u124 124)⟩,⟨Z497,(R u57 Z1250 57),Z2392,Z3425⟩,⟨(R (R Z701 u74 74) u94 94),(R (R Z1656 u94 94) u95 95),(R Z2592 u122 122),Z3896⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4007 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z906,(R u101 Z1934 101),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z315 7),Z4142,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1106,Z2219,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z535,Z1377,Z2437,Z3550⟩,⟨(R u71 Z740 71),(R Z1737 u42 42),Z2641,Z3914⟩⟩,⟨⟨⟨Z88,(R Z4029 u90 90),Z88,Z88⟩,Z943,(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57)⟩,⟨(R u7 Z342 7),(R u7 Z1146 7),(R u37 Z2281 37),(R Z3263 u95 95)⟩,⟨Z579,(R (R (R u93 (R Z1494 u89 89) 93) u94 94) u95 95),Z2484,Z3637⟩,⟨Z778,Z1813,(R u120 Z2674 120),Z3940⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,(R (R Z991 u28 28) u148 148),(R u57 Z2076 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u1 Z398 1),Z1213,(R u62 Z2343 62),Z3352⟩,⟨(R u93 Z635 93),Z1572,Z2541,Z3701⟩,⟨Z801,Z1864,(R Z2722 u181 181),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3989,(R u1 Z10 1),(R u1 Z10 1)⟩,Z878,(R u101 Z1899 101),(R Z2830 u56 56)⟩,⟨⟨Z285,Z4109,Z285,Z285⟩,Z1023,Z2185,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z509,(R u30 Z1305 30),Z2409,Z3469⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z2604,Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z915 u90 90),(R u101 Z1938 101),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z320 71),Z4152,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1123 u94 94),(R u106 Z2250 106),Z3231⟩,⟨Z544,(R (R Z1390 u89 89) u95 95),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨(R Z754 u95 95),(R u106 Z1753 106),Z2645,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4037,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z948,Z2029,(R u57 Z2926 57)⟩,⟨(R u71 Z362 71),(R u71 Z1167 71),(R u101 Z2307 101),(R u120 Z3310 120)⟩,⟨(R Z593 u74 74),(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2488,Z3645⟩,⟨Z785,Z1819,(R u120 Z2680 120),Z3945⟩⟩,⟨⟨⟨Z178,Z4078,Z178,Z178⟩,(R (R Z996 u28 28) u148 148),(R u121 (R u106 Z2093 106) 121),(R u57 Z3010 57)⟩,⟨(R u65 Z424 65),Z1220,Z2359,Z3373⟩,⟨(R Z647 u69 69),Z1606,Z2554,Z3754⟩,⟨Z806,Z1868,(R u62 Z2758 62),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z885 u22 22),(R u37 Z1906 37),(R u120 Z2837 120)⟩,⟨⟨Z292,Z4119,Z292,Z292⟩,(R u93 Z1054 93),(R (R Z2194 u44 44) u171 171),(R u121 Z3143 121)⟩,⟨Z519,Z1353,Z2415,Z3496⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1692 65) 101),(R Z2615 u179 179),(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1958,(R u120 Z2906 120)⟩,⟨(R u71 Z330 71),(R Z1127 u94 94),Z2258,(R (R Z3235 u64 64) u191 191)⟩,⟨Z548,Z1426,Z2464,Z3608⟩,⟨Z768,(R u106 Z1758 106),Z2650,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4044,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z956,Z2050,(R u121 Z2935 121)⟩,⟨(R u71 Z367 71),Z1182,(R u101 Z2316 101),Z3319⟩,⟨Z597,(R u62 (R u30 Z1519 30) 62),(R u57 Z2499 57),Z3663⟩,⟨Z791,(R (R Z1839 u44 44) u164 164),Z2689,Z3950⟩⟩,⟨⟨⟨Z183,Z4084,Z183,Z183⟩,Z1002,(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨Z443,(R u120 Z1224 120),Z2370,Z3386⟩,⟨(R u30 Z668 30),(R u30 Z1620 30),(R (R Z2565 u58 58) u178 178),Z3820⟩,⟨(R u1 Z823 1),(R u37 Z1874 37),(R u120 Z2783 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4003 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R u37 Z1911 37),Z2858⟩,⟨⟨(R u7 Z303 7),Z4123,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u93 Z1064 93),Z2205,(R u62 Z3166 62)⟩,⟨Z525,(R (R Z1363 u28 28) u155 155),Z2430,Z3506⟩,⟨(R u7 Z725 7),Z1712,(R Z2620 u179 179),Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,(R u37 (R u7 Z1974 7) 37),(R u120 Z2910 120)⟩,⟨Z334,(R u7 Z1137 7),Z2267,(R Z3259 u95 95)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1443 u90 90) u124 124),Z2475,Z3613⟩,⟨Z774,Z1787,Z2657,Z3930⟩⟩,⟨⟨⟨Z157,Z4066,Z157,Z157⟩,Z966,(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨Z387,(R (R Z1206 u22 22) u56 56),Z2325,Z3324⟩,⟨Z626,Z1560,(R u121 Z2523 121),Z3670⟩,⟨Z797,Z1846,(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨Z187,Z4091,Z187,Z187⟩,Z1009,(R (R u106 Z2164 106) u122 122),(R u121 Z3038 121)⟩,⟨(R Z462 u42 42),(R u120 Z1228 120),Z2383,Z3413⟩,⟨Z682,Z1652,Z2586,Z3825⟩,⟨(R u65 Z847 65),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120),(R Z3980 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R u1 Z6 1),(R u1 Z6 1)⟩,Z866,(R u101 Z1895 101),Z2821⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z4102,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1020,Z2170,Z3105⟩,⟨Z499,(R u57 Z1251 57),Z2394,Z3427⟩,⟨(R Z702 u94 94),(R Z1657 u95 95),(R Z2593 u122 122),Z3897⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4009 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,(R u101 Z1935 101),(R u120 Z2893 120)⟩,⟨⟨(R u7 Z316 7),Z4146,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1108,Z2220,Z3211⟩,⟨Z538,Z1387,Z2439,Z3551⟩,⟨(R u71 Z742 71),(R u106 Z1749 106),Z2642,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4033 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z944,Z2011,(R u57 Z2923 57)⟩,⟨(R u7 Z343 7),(R u7 Z1148 7),(R u37 Z2291 37),(R u120 Z3298 120)⟩,⟨Z580,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95),Z2485,Z3641⟩,⟨Z779,Z1814,Z2676,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z162,Z4072,Z162,Z162⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2080 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u1 Z401 1),(R u120 Z1215 120),(R u62 Z2345 62),Z3353⟩,⟨(R u93 Z637 93),(R Z1574 u29 29),Z2545,Z3703⟩,⟨Z802,Z1865,(R u101 Z2736 101),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z879,(R u101 Z1901 101),(R u120 Z2833 120)⟩,⟨⟨Z287,Z4113,Z287,Z287⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2188,(R u57 Z3116 57)⟩,⟨Z512,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2411,Z3488⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),Z2606,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u101 Z1939 101),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z321 71),Z4153,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1124 u94 94),(R u106 Z2251 106),(R (R Z3232 u64 64) u191 191)⟩,⟨Z545,(R Z1391 u89 89),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩,⟨Z758,(R u106 Z1755 106),Z2646,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z950,(R Z2034 u56 56),(R u57 Z2927 57)⟩,⟨(R u71 Z363 71),(R u71 Z1171 71),(R u101 Z2310 101),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z594 u74 74),(R u30 Z1512 30),(R u57 Z2490 57),Z3647⟩,⟨Z787,Z1822,Z2683,Z3947⟩⟩,⟨⟨⟨Z179,Z4080,Z179,Z179⟩,Z999,(R u121 (R u106 Z2096 106) 121),(R u57 Z3011 57)⟩,⟨(R u65 Z431 65),(R u120 Z1221 120),(R u106 Z2362 106),Z3382⟩,⟨Z652,(R u30 Z1608 30),Z2560,Z3756⟩,⟨Z809,Z1869,(R u62 Z2770 62),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3999 u22 22) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z887 u22 22),(R u37 Z1907 37),(R u120 Z2839 120)⟩,⟨⟨Z293,Z4120,Z293,Z293⟩,Z1056,(R (R Z2195 u44 44) u171 171),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z520,Z1355,Z2418,Z3500⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1698 65) 101),(R Z2616 u179 179),Z3905⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4021 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,(R u37 (R u7 Z1962 7) 37),(R u120 Z2907 120)⟩,⟨(R u71 Z331 71),(R Z1128 u94 94),(R u106 Z2260 106),(R (R Z3236 u64 64) u191 191)⟩,⟨Z551,Z1428,Z2468,Z3609⟩,⟨Z771,Z1761,Z2651,Z3927⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z958,(R u120 Z2051 120),(R u121 Z2936 121)⟩,⟨(R u71 Z369 71),Z1187,(R u101 Z2317 101),Z3321⟩,⟨(R Z598 u74 74),(R u30 (R (R Z1521 u22 22) u29 29) 30),(R u57 Z2503 57),Z3665⟩,⟨Z794,(R (R Z1842 u44 44) u164 164),(R u120 Z2692 120),Z3952⟩⟩,⟨⟨⟨Z184,Z4087,Z184,Z184⟩,Z1004,(R u121 Z2109 121),(R u57 Z3015 57)⟩,⟨Z451,Z1225,(R u106 Z2373 106),Z3388⟩,⟨(R u30 Z671 30),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3821⟩,⟨(R Z833 u145 145),(R u37 Z1879 37),Z2786,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4004 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R u37 Z1913 37),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z304 7),Z4130,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1067 93),Z2214,(R u62 (R u30 Z3167 30) 62)⟩,⟨Z526,(R (R Z1364 u28 28) u155 155),Z2432,Z3519⟩,⟨(R Z728 u143 143),Z1724,Z2630,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4026 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z935,(R u101 (R u71 Z1988 71) 101),(R u120 Z2911 120)⟩,⟨(R u7 Z339 7),(R u7 Z1139 7),(R Z2274 u124 124),(R Z3260 u95 95)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1444 u90 90) u124 124),Z2479,Z3632⟩,⟨Z775,Z1788,(R u60 Z2661 60),Z3937⟩⟩,⟨⟨⟨Z158,Z4067,Z158,Z158⟩,Z969,(R u120 Z2057 120),(R u121 Z2942 121)⟩,⟨(R u1 Z389 1),Z1209,Z2329,Z3327⟩,⟨(R u93 Z628 93),Z1562,(R u121 Z2525 121),Z3689⟩,⟨Z798,Z1848,(R u37 Z2706 37),Z3960⟩⟩,⟨⟨⟨Z188,Z4092,Z188,Z188⟩,Z1011,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u121 Z3039 121)⟩,⟨(R Z465 u42 42),(R u57 Z1239 57),Z2385,Z3415⟩,⟨Z687,(R (R Z1653 u94 94) u95 95),(R Z2588 u122 122),Z3854⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),Z2798,(R Z3981 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3987,(R u1 Z7 1),(R u1 Z7 1)⟩,Z868,(R u101 Z1896 101),Z2824⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z4103,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,Z1021,Z2181,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z500,(R u30 Z1293 30),Z2401,Z3430⟩,⟨(R (R Z703 u74 74) u94 94),(R Z1658 u94 94),Z2594,Z3898⟩⟩,⟨⟨⟨Z35,(R Z4010 u22 22),Z35,Z35⟩,(R Z911 u90 90),(R u101 Z1936 101),(R u120 Z2895 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4147,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1109,Z2221,Z3225⟩,⟨Z540,(R (R Z1388 u89 89) u95 95),Z2444,Z3598⟩,⟨(R u71 Z746 71),Z1750,Z2643,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4035,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z945,Z2022,(R u57 Z2924 57)⟩,⟨(R u7 Z344 7),(R u7 Z1149 7),(R Z2299 u173 173),(R u120 Z3299 120)⟩,⟨Z581,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95),Z2486,Z3642⟩,⟨Z780,Z1817,Z2677,(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z163,Z4073,Z163,Z163⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2083 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u1 Z402 1),(R u120 Z1217 120),(R Z2351 u42 42),Z3359⟩,⟨(R u93 Z641 93),(R Z1577 u29 29),Z2548,Z3706⟩,⟨Z803,Z1866,Z2748,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3992,(R u1 Z16 1),(R u1 Z16 1)⟩,Z880,(R u101 (R Z1904 u69 69) 101),(R u120 Z2834 120)⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,Z1050,(R (R Z2191 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨Z514,Z1341,Z2412,Z3491⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),Z2607,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4017 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,Z918,(R u101 Z1940 101),(R u120 Z2903 120)⟩,⟨⟨(R u71 Z322 71),Z4157,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1125,(R u106 Z2253 106),(R (R Z3233 u64 64) u191 191)⟩,⟨Z546,(R (R Z1393 u89 89) u95 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨Z764,(R u106 Z1756 106),Z2647,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,(R Z2035 u56 56),(R u57 Z2928 57)⟩,⟨(R u71 Z364 71),(R u71 Z1174 71),(R u101 Z2311 101),Z3317⟩,⟨(R Z595 u74 74),(R u62 (R u30 Z1513 30) 62),(R u57 Z2493 57),Z3651⟩,⟨Z788,Z1825,(R u120 Z2685 120),Z3948⟩⟩,⟨⟨⟨Z181,Z4082,Z181,Z181⟩,Z1000,(R u121 (R u106 Z2100 106) 121),(R u57 Z3012 57)⟩,⟨(R (R Z436 u74 74) u89 89),Z1222,(R u106 Z2366 106),Z3384⟩,⟨(R u30 Z655 30),(R u30 Z1609 30),(R (R Z2562 u58 58) u178 178),Z3810⟩,⟨(R u1 Z814 1),Z1870,(R (R Z2776 u22 22) u56 56),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4000 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z889 u22 22),(R u37 Z1908 37),(R u120 Z2841 120)⟩,⟨⟨(R Z295 u69 69),Z4121,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1058 93),Z2201,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z522,Z1358,Z2420,Z3501⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1703 65) 101),(R Z2618 u179 179),Z3906⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4022 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R u37 (R u7 Z1971 7) 37),(R u120 Z2908 120)⟩,⟨(R u71 Z332 71),Z1129,(R u106 Z2262 106),Z3251⟩,⟨Z557,Z1437,Z2469,Z3610⟩,⟨Z772,Z1765,(R u60 Z2655 60),Z3928⟩⟩,⟨⟨⟨Z155,Z4049,Z155,Z155⟩,Z961,(R u120 Z2053 120),(R u121 Z2937 121)⟩,⟨(R u71 Z370 71),Z1199,(R u101 Z2320 101),Z3322⟩,⟨(R (R Z623 u5 5) u29 29),Z1558,(R u121 Z2516 121),Z3666⟩,⟨Z795,(R (R Z1843 u44 44) u164 164),(R Z2697 u124 124),Z3954⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,Z1005,(R u106 Z2145 106),(R u121 Z3036 121)⟩,⟨Z452,(R u120 Z1226 120),(R Z2379 u126 126),Z3390⟩,⟨(R Z674 u142 142),Z1649,(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨(R u65 Z840 65),(R u37 Z1880 37),(R u120 Z2791 120),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4005 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z306 7),Z4131,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1072 u69 69),Z2217,(R u62 (R u30 Z3168 30) 62)⟩,⟨Z529,(R (R Z1365 u28 28) u155 155),Z2434,Z3545⟩,⟨(R u71 Z733 71),Z1728,Z2638,Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4027 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z938,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57)⟩,⟨(R u7 Z340 7),(R u7 Z1143 7),Z2276,(R Z3261 u95 95)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1446 u90 90) u124 124),Z2482,Z3633⟩,⟨Z776,Z1791,(R u60 Z2662 60),Z3938⟩⟩,⟨⟨⟨Z159,Z4068,Z159,Z159⟩,Z970,Z2059,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨(R u1 Z395 1),Z1210,(R u62 Z2332 62),Z3328⟩,⟨(R u93 Z631 93),Z1563,(R u121 Z2529 121),Z3690⟩,⟨Z799,Z1852,(R u37 Z2712 37),(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z189,Z4093,Z189,Z189⟩,Z1017,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 Z3040 121)⟩,⟨Z493,(R u57 Z1244 57),Z2388,Z3417⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1654 u94 94) u95 95),(R Z2589 u122 122),Z3866⟩,⟨(R u65 Z853 65),(R u101 Z1890 101),(R Z2804 u126 126),Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
