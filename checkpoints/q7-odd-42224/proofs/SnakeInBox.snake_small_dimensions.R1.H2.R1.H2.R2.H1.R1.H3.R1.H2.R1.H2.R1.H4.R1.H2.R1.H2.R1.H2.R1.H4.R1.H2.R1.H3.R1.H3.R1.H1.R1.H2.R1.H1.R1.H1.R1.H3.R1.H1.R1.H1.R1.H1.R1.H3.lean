import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2438079 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116559507521576) (lf 155653) (lf 155653)) (lf 55528357404677) (lf 128107132035269) (lf 9076843046387410583718)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664867) (lf 1008921229322190992) (lf 2056419)) (node (lf 47830433718291) (lf 11215841098488869093392) (lf 6241869907) (lf 3244301)) (node (lf 120957017759884) (lf 516127) (lf 1008928926708908190) (lf 3277149))) (node (node (node (lf 1409359877) (lf 138550008840236) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 1925325) (lf 549499634860179498)) (node (lf 1433735) (lf 33538393350181) (lf 51132995625029) (lf 1007675)) (node (lf 18143619751945) (lf 12148170899) (lf 53332555817045) (lf 3178785)) (node (lf 12819095707) (lf 1614019) (lf 9445746397716005191840) (lf 11543830572))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 15906513101) (lf 1067481769849749676)) (node (lf 10805715085) (lf 1062946280693907620) (lf 52232641470487) (lf 1153060609606910172)) (node (lf 32437539397651) (lf 34088216215574) (lf 105180088500219139439820828) (lf 3309867)) (node (lf 10805829789) (lf 112713432342661) (lf 15504007331) (lf 12080840728))) (node (node (node (lf 92919001325701) (lf 116561655005256) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 1827023) (lf 7449747505)) (node (lf 12013723795) (lf 16040468655) (lf 119311441764553) (lf 3187075)) (node (lf 1286173) (lf 33539064438813) (lf 139103053717661) (lf 3342663)) (node (lf 6644129827) (lf 7896134315035445444742) (lf 1044961022799544484) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 7969930299079227113608) (lf 128108608659625)) (node (node (lf 112711552966797) (lf 138552693194836) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 5704933395) (lf 1859763)) (node (lf 5838659603) (lf 97318390276241) (lf 4501428942933745877018) (lf 3260687)) (node (lf 4228128799) (lf 12819308721) (lf 53332690051105) (lf 3277151))) (node (node (node (lf 2483200005) (lf 1474639) (lf 2483200005) (lf 2483200005)) (lf 8412490009117514285188) (lf 1925315) (lf 16846282987)) (node (lf 927837191354318982) (lf 270242368941539340) (lf 50583239802948) (lf 16980598971)) (node (lf 17593863946248) (lf 101167217918116) (lf 51133398294557) (lf 3326241)) (node (lf 14966841503) (lf 1613893) (lf 1859683) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 126456320278586) (lf 22541666164741) (lf 22541666164741)) (lf 1035920284480454790) (lf 13758931085) (lf 7449960551)) (node (lf 14026940553) (lf 1062946280693858444) (lf 51682885648406) (lf 140754468831452)) (node (lf 10404369013426501156891) (lf 12416524441) (lf 123709890977949) (lf 3195197)) (node (lf 10805813401) (lf 125908377247941) (lf 6778798148) (lf 10201194520))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 5436448841) (lf 655408)) (node (lf 15944596496403) (lf 12819226791) (lf 119311441666201) (lf 3252619)) (node (lf 33537319477269) (lf 1423171021246398492) (lf 1826911) (lf 3260747)) (node (lf 12013838499) (lf 44535120453701) (lf 61029808365639) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 8560262142083443753096) (lf 128108541542568)) (node (node (lf 385041) (lf 138552827412566) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 14430150867) (lf 16577773782)) (node (lf 118208171548823) (lf 1466419) (lf 14832853147) (lf 3277077)) (node (lf 4228112407) (lf 12416589985) (lf 53332622835744) (lf 3309923))) (node (node (node (lf 11074084997) (lf 15033860192) (lf 11074084997) (lf 11074084997)) (lf 3154452519) (lf 5436448837) (lf 139104127639781)) (node (lf 5435957261) (lf 130304007577771) (lf 50583239688212) (lf 68727731888189)) (node (lf 828750302635278472) (lf 12349513892) (lf 53332555767837) (lf 3211559)) (node (lf 53328528793625) (lf 46734143692805) (lf 7181492323) (lf 14362402902))) (node (node (node (lf 40133852274697) (lf 1695939) (lf 40133852274697) (lf 40133852274697)) (lf 22542605918217) (lf 8707854109071898083468) (lf 7449927727)) (node (lf 1543675923) (lf 7449485359) (lf 135804653068439) (lf 8188182622)) (node (lf 102814874558611) (lf 4501284810151336230938) (lf 123709890928845) (lf 3326269)) (node (lf 15100813465) (lf 8412634141899923931268) (lf 130307497681093) (lf 123155503644696))) (node (node (node (lf 7379454313395251101828) (lf 14362992726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 53331750363153) (lf 811091)) (node (lf 46731190542357) (lf 1450033) (lf 123709622395033) (lf 3326211)) (node (lf 3394471143134332141588) (lf 1423205656064000028) (lf 6510338135) (lf 3211601)) (node (lf 8338730055520019054755) (lf 43985364631620) (lf 60480052543558) (lf 138548935098396)))) (node (node (node (node (lf 1597603) (lf 117659287601196) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 1486246157188972620) (lf 7449960547)) (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 14430134419) (lf 8389615707)) (node (lf 1253401) (lf 3959840803) (lf 14698569883) (lf 3326231)) (node (lf 10805829787) (lf 140750240546992) (lf 123709890961569) (lf 3219847))) (node (node (node (lf 13221798021) (lf 13087752250) (lf 13221798021) (lf 13221798021)) (lf 6912532515) (lf 6241755149) (lf 139104127590573)) (node (lf 3288604689) (lf 97318390243469) (lf 118761551708356) (lf 8389361724)) (node (lf 7969822190145161576584) (lf 4161159206) (lf 68725718556749) (lf 3162411)) (node (lf 53328528744465) (lf 11953868503918762827780) (lf 15504023779) (lf 16912539772))) (node (node (node (lf 9740205143287027277828) (lf 15302418532) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26391030841380) (lf 778319) (lf 7449960495)) (node (lf 1812127763) (lf 7449600047) (lf 9076770979996205891734) (lf 67077592039486)) (node (lf 120409073868947) (lf 1126004372998078634) (lf 123709890863261) (lf 3227973)) (node (lf 2885984291) (lf 1468220762757857351) (lf 130307497435301) (lf 92369446043676))) (node (node (node (lf 24740957888517) (lf 15435874383) (lf 24740957888517) (lf 24740957888517)) (lf 10994520702001000833058) (lf 123709085556937) (lf 2056439)) (node (lf 10182981046450943836164) (lf 26941055115281) (lf 1008925627905540248) (lf 3227913)) (node (lf 87971467575436) (lf 516155) (lf 6376087583) (lf 3195219)) (node (lf 55528357404707) (lf 119310502125765) (lf 135805726957799) (lf 13087604776))))) (node (node (node (node (node (lf 286725) (lf 117659019165736) (lf 286725) (lf 286725)) (lf 10773096719422698307588) (lf 128107668906181) (lf 9076870068535266164902)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 102816082665643) (lf 1728595) (lf 2056403)) (node (lf 2080579607) (lf 11879702701) (lf 6241869851) (lf 3162383)) (node (lf 1302559) (lf 12819325103) (lf 1004422578034032798) (lf 3162463))) (node (node (node (lf 2483101701) (lf 12483723322) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 1794255) (lf 16040960235)) (node (lf 1433759) (lf 33538124849165) (lf 51132995624981) (lf 8255135803)) (node (lf 144128933447761928) (lf 12550824099) (lf 68725987057755) (lf 3211553)) (node (lf 14966579355) (lf 1630403) (lf 9445746397716005126304) (lf 1474695))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 14027432077) (lf 1135037413930401964)) (node (lf 11879456909) (lf 8707655931444491223180) (lf 47834326425623) (lf 140754468946156)) (node (lf 50031738724379) (lf 12416622761) (lf 105181121531399715726917660) (lf 3326251)) (node (lf 10805829785) (lf 125908377215173) (lf 15772442787) (lf 102264782405656))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 97318121808009) (lf 1958095) (lf 901200)) (node (lf 12013756563) (lf 11745452199) (lf 119311441764505) (lf 3195139)) (node (lf 18143888236565) (lf 68723570860077) (lf 139103053652125) (lf 3162443)) (node (lf 3615787041520735256611) (lf 8486430125394151096454) (lf 1062975421309026468) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 918820095555379332) (lf 123159664394326) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167038635) (lf 6107619411) (lf 1728691)) (node (lf 5838725143) (lf 11879686289) (lf 14967087323) (lf 3293455)) (node (lf 6375612447) (lf 12819308705) (lf 53332555735073) (lf 3318163))) (node (node (node (lf 4630683653) (lf 1695924) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 1925339) (lf 16040943787)) (node (lf 1187857) (lf 270240719472721932) (lf 50583239802900) (lf 16846250171)) (node (lf 17593863929864) (lf 12349513906) (lf 68725718605853) (lf 3178789)) (node (lf 1318945) (lf 46734412161093) (lf 6913040483) (lf 1105999))) (node (node (node (lf 40133852209157) (lf 138550948364346) (lf 40133852209157) (lf 40133852209157)) (lf 1035923583015338118) (lf 15906611405) (lf 909419)) (node (lf 11879587985) (lf 1433647) (lf 47834259308566) (lf 8255299647)) (node (lf 10404369013426501148690) (lf 101716906541208) (lf 139103053766869) (lf 3244349)) (node (lf 10805813393) (lf 117111747289221) (lf 6778798116) (lf 13892780056))) (node (node (node (lf 110512261177481) (lf 138551887888456) (lf 110512261177481) (lf 110512261177481)) (lf 8560118005452542083208) (lf 6510223437) (lf 1007715)) (node (lf 46730922074131) (lf 16040452263) (lf 123709622493385) (lf 3260675)) (node (lf 51129505521685) (lf 1423205656064114732) (lf 53332690034775) (lf 3293515)) (node (lf 11476983971) (lf 40136939708425) (lf 61029808365607) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 109962706092076) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 745549) (lf 128108541313192)) (node (node (lf 385055) (lf 125359358771296) (lf 385055) (lf 385055)) (lf 1053937981860438178) (lf 14698586323) (lf 2056315)) (node (lf 711652314142883974) (lf 483379) (lf 14967070931) (lf 3211543)) (node (lf 6375596055) (lf 17248493745) (lf 53332488618016) (lf 3285391))) (node (node (node (lf 13221568645) (lf 15302295652) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 6241787981) (lf 130307900350637)) (node (lf 2214731785) (lf 95119232770189) (lf 119311307530437) (lf 8389607516)) (node (lf 972865490711134344) (lf 4228276263) (lf 68725987057741) (lf 3227943)) (node (lf 18143888220177) (lf 55530236715013) (lf 6913024035) (lf 15033491552))) (node (node (node (lf 40134926016521) (lf 14228676692) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 1695823) (lf 909359)) (node (lf 1812111379) (lf 7449468971) (lf 9076798002144061571270) (lf 8188182590)) (node (lf 120407060603027) (lf 4501275802401721630746) (lf 139103322218709) (lf 3350935)) (node (lf 15100813457) (lf 8412670172895966150788) (lf 130307766132933) (lf 125354526933016))) (node (node (node (lf 1155085) (lf 15033172047) (lf 1155085) (lf 1155085)) (lf 32438747504683) (lf 5436416017) (lf 811059)) (node (lf 46730922074117) (lf 26941189365801) (lf 1008925627905638600) (lf 3350935)) (node (lf 3394471143134332092428) (lf 1564735) (lf 53332690001951) (lf 3244369)) (node (lf 1351717) (lf 40136872591368) (lf 60480052543526) (lf 94569274638376)))) (node (node (node (node (lf 873787397950718084) (lf 123156845821996) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 1695949) (lf 8255299691)) (node (node (lf 1433745) (lf 138553766936676) (lf 1433745) (lf 1433745)) (lf 33538393350187) (lf 14698569875) (lf 8389615675)) (node (lf 18143619768341) (lf 3959840787) (lf 16846119067) (lf 3195163)) (node (lf 10805829783) (lf 140750240546976) (lf 141302345441489) (lf 10201653272))) (node (node (node (lf 882795696314450053) (lf 109963645616186) (lf 882795696314450053) (lf 882795696314450053)) (lf 6912598055) (lf 414375151351136268) (lf 130307497500845)) (node (lf 5436088337) (lf 130304007577765) (lf 120960574963908) (lf 141304224768221)) (node (lf 972878685320454280) (lf 4161159190) (lf 51132995575837) (lf 3195179)) (node (lf 10625473221738958618640) (lf 11953940561512800755716) (lf 15772459235) (lf 85772107743256))) (node (node (node (lf 9740205152083120300036) (lf 15436636262) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 22542538801160) (lf 909391) (lf 7449927727)) (node (lf 3422740499) (lf 11879702699) (lf 9076798002144061472918) (lf 17249050849)) (node (lf 981871590655615122) (lf 1126004372998078618) (lf 139103322218653) (lf 3211591)) (node (lf 6644080675) (lf 1468229558850879559) (lf 1062977070778040516) (lf 94568469331996))) (node (node (node (lf 9887797112474236461060) (lf 15436734566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 123709085524113) (lf 2023651)) (node (lf 1237015) (lf 3288703017) (lf 1008925627771322520) (lf 3326217)) (node (lf 120957017759898) (lf 4228341807) (lf 6376054815) (lf 3277139)) (node (lf 24741763391493) (lf 110514274869385) (lf 9076870068535266394310) (lf 109962437656616))))) (node (node (node (node (node (lf 286739) (lf 123156577386536) (lf 286739) (lf 286739)) (lf 10773348923200854310916) (lf 128107668971721) (lf 9076870067985174806694)) (node (node (lf 95118293049477) (lf 125358553464916) (lf 95118293049477) (lf 95118293049477)) (lf 129204361732267) (lf 5839167571) (lf 2056371)) (node (lf 5838675991) (lf 11879702697) (lf 6376087635) (lf 3211535)) (node (lf 2214846491) (lf 12819325087) (lf 1843297) (lf 3211615))) (node (node (node (lf 4630585349) (lf 1597620) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 1925327) (lf 15906726115)) (node (lf 1695903) (lf 270242368941539364) (lf 46734814781461) (lf 16980599019)) (node (lf 17593863946260) (lf 12550824083) (lf 53332555816989) (lf 3244321)) (node (lf 12819095703) (lf 1728707) (lf 9445746397715736690848) (lf 12483354682))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 127005338427555) (lf 14832738501) (lf 9298226494919463764140)) (node (lf 14026940557) (lf 1062946280693907596) (lf 52232641372183) (lf 140754468946140)) (node (lf 10404224882845128286226) (lf 12416622745) (lf 123709890978005) (lf 3178801)) (node (lf 15100813471) (lf 117111478853765) (lf 1876069) (lf 13087473688))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 6789194545579406164104) (lf 1712209) (lf 901168)) (node (lf 14161240211) (lf 12819226795) (lf 123709622509769) (lf 3219847)) (node (lf 51131384569883) (lf 68723570860061) (lf 9298167940976811344076) (lf 3195211)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 1062977070777794724) (lf 13892812828)))) (node (node (node (node (lf 1335429) (lf 12081004588) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 918828891648401540) (lf 125358687682646) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082649251) (lf 5839151123) (lf 1126035161941164210)) (node (lf 10256777031044749778962) (lf 11879653521) (lf 14832853203) (lf 3326223)) (node (lf 2080595991) (lf 17248542905) (lf 53332622934096) (lf 3342687))) (node (node (node (lf 4630814725) (lf 14228553812) (lf 4630814725) (lf 4630814725)) (lf 2751782947) (lf 1053962173398220994) (lf 15772442795)) (node (lf 1140957193) (lf 270242368941490188) (lf 46734747664404) (lf 16846119099)) (node (lf 119309428007063) (lf 101167217918116) (lf 53332555767885) (lf 3227941)) (node (lf 18144022470681) (lf 55530505183301) (lf 7181475939) (lf 1695879))) (node (node (node (lf 40134925950981) (lf 13423370312) (lf 40134925950981) (lf 40134925950981)) (lf 1384489) (lf 14832738445) (lf 7449960495)) (node (lf 7674638256168252833928) (lf 3288719399) (lf 51682885550102) (lf 8255168575)) (node (lf 102815008792731) (lf 1531963) (lf 121510733455517) (lf 3277117)) (node (lf 15100813469) (lf 125908377182341) (lf 55531914428452) (lf 116558433779736))) (node (node (node (lf 110512261243017) (lf 14227767375) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 5436448785) (lf 1007699)) (node (lf 46731190509587) (lf 16040583343) (lf 123709622493337) (lf 3285391)) (node (lf 51131384602653) (lf 1423205656064114716) (lf 6510338139) (lf 3342667)) (node (lf 12013854883) (lf 44535120453641) (lf 56631493189671) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 13892943916) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 876621) (lf 128108407095464)) (node (node (lf 1216014783430770704) (lf 126458870415456) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1053944578930204834) (lf 14295916691) (lf 1024123)) (node (lf 963857191877664902) (lf 417827) (lf 16846151899) (lf 3227927)) (node (lf 6375858207) (lf 17248493729) (lf 141302345490641) (lf 3252619))) (node (node (node (lf 11074117765) (lf 15436513382) (lf 11074117765) (lf 11074117765)) (lf 6912548903) (lf 5436448781) (lf 139104127639725)) (node (lf 3288473609) (lf 130303739125925) (lf 990910679573217476) (lf 8389607484)) (node (lf 972878685320454294) (lf 4228276247) (lf 53332555702301) (lf 3309863)) (node (lf 53328528777241) (lf 55531042086981) (lf 7181459491) (lf 15301927012))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 663631) (lf 7449960551)) (node (lf 3422724115) (lf 4228243495) (lf 8191327264458147414166) (lf 8188051518)) (node (lf 120409073885339) (lf 4501284809600976371738) (lf 123709890928797) (lf 3178821)) (node (lf 1335331) (lf 1630279) (lf 130307766132901) (lf 126454038577176))) (node (node (node (lf 24740957921293) (lf 15034081376) (lf 24740957921293) (lf 24740957921293)) (lf 32438613270563) (lf 6510223377) (lf 679987)) (node (lf 46731190509573) (lf 3288719405) (lf 1008925627905638552) (lf 3178761)) (node (lf 88521223397517) (lf 4228341807) (lf 6510338079) (lf 3260753)) (node (lf 24741763391523) (lf 43985364631560) (lf 56631426072614) (lf 12080971816)))) (node (node (node (node (lf 1089541) (lf 125355869110316) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 1679555) (lf 7449960491)) (node (node (lf 1695889) (lf 138553901154406) (lf 1695889) (lf 1695889)) (lf 33538124898341) (lf 8043744303020015894674) (lf 1007723)) (node (lf 13745439023113) (lf 12550840499) (lf 9224371956933029675162) (lf 3244315)) (node (lf 12819112095) (lf 140750240481440) (lf 9445746397716005191888) (lf 10470088732))) (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 10847144907794660253730) (lf 14027432133) (lf 139104127393965)) (node (lf 5436219409) (lf 130303739076749) (lf 120960776315076) (lf 139105067180253)) (node (lf 1269787) (lf 3355754518) (lf 68725718556701) (lf 3244331)) (node (lf 10625756950164884652048) (lf 117111747322053) (lf 15369789603) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 26391030841352) (lf 1712335) (lf 131407344877774)) (node (lf 3025491222364862709779) (lf 11879702695) (lf 9076798001593970114710) (lf 17249042656)) (node (lf 981886983952629915) (lf 1126004372998013082) (lf 139103053717709) (lf 3227975)) (node (lf 2886000675) (lf 1468229559387799623) (lf 1062977070778040484) (lf 12080873500))) (node (node (node (lf 9887797121270329483268) (lf 16912449615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318609451) (lf 1008921229322191048) (lf 2023635)) (node (lf 17044108140563) (lf 3288702993) (lf 1794139) (lf 3178765)) (node (lf 990879889489084556) (lf 4228341791) (lf 105784551419033653416149022) (lf 3342675)) (node (lf 55528357437477) (lf 128107668906183) (lf 9076870068535266394278) (lf 11274936360))))) (node (node (node (node (node (lf 141839281831940) (lf 125355600674856) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 112710479093893) (lf 126458065109076) (lf 112710479093893) (lf 112710479093893)) (lf 102815948431523) (lf 6107603027) (lf 1859795)) (node (lf 2080563219) (lf 11879686313) (lf 6376087579) (lf 3244303)) (node (lf 2214846487) (lf 105015844126878) (lf 53332690051153) (lf 3244383))) (node (node (node (lf 1409392645) (lf 13423247432) (lf 1409392645) (lf 1409392645)) (lf 6641602578041397330052) (lf 1794243) (lf 15906726059)) (node (lf 1695919) (lf 216197523944275980) (lf 51132995510293) (lf 16980599003)) (node (lf 13745371906056) (lf 101716973740197) (lf 68725718605909) (lf 3277089)) (node (lf 14966579351) (lf 1859779) (lf 9445746396616225063072) (lf 1597575))) (node (node (node (lf 22541129293829) (lf 125356808634426) (lf 22541129293829) (lf 22541129293829)) (lf 783718705347707014) (lf 15906480325) (lf 1957999)) (node (lf 11879456905) (lf 1062944631225090188) (lf 51682885648454) (lf 139105000063196)) (node (lf 10404368998033204142098) (lf 101716973658265) (lf 139103322218715) (lf 3178813)) (node (lf 88521223381137) (lf 125907571875973) (lf 55531981545509) (lf 109961363914776))) (node (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123428) (lf 53331750395977) (lf 7382630448)) (node (lf 945853788618670227) (lf 16040452267) (lf 123709622509721) (lf 3227907)) (node (lf 18143888187405) (lf 68723570745373) (lf 8265136760400524181660) (lf 3244363)) (node (lf 11476967587) (lf 1646665) (lf 1892455) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 102266124582956) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 8560262142083443769480) (lf 128108541542600)) (node (node (lf 253969) (lf 126458199326806) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 12470404365078758055954) (lf 16577781975)) (node (lf 118207768879251) (lf 797232803100295312) (lf 16846135515) (lf 3178773)) (node (lf 6375596059) (lf 17248542881) (lf 53332622934048) (lf 3228003))) (node (node (node (lf 2508919334607006007301) (lf 14362771542) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56627600613411) (lf 1679437) (lf 9224444023324234498218)) (node (lf 2214731789) (lf 97318390292645) (lf 414377900465750036) (lf 2072701)) (node (lf 119309428072601) (lf 12148162724) (lf 68725987057749) (lf 3309861)) (node (lf 53328528793629) (lf 55531042054213) (lf 6778806307) (lf 14228185172))) (node (node (node (lf 22541666230281) (lf 1597519) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 15906480269) (lf 909415)) (node (lf 1204243) (lf 4228259887) (lf 135804250415255) (lf 7449862207)) (node (lf 120407194837147) (lf 4501284810151336230954) (lf 139103053766813) (lf 3309885)) (node (lf 10805780625) (lf 7822338331541218279556) (lf 6778552356) (lf 117657945423896))) (node (node (node (lf 6198790635083801870468) (lf 14228774996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034107016) (lf 6510223433) (lf 1007667)) (node (lf 15944596496389) (lf 8781505959783715651750) (lf 119311307448473) (lf 3293443)) (node (lf 51131384569877) (lf 11658900734477227884572) (lf 53332690034719) (lf 3178833)) (node (lf 15235113123) (lf 44535120437257) (lf 61029808136231) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 116559775957036) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 876635) (lf 1925227)) (node (node (lf 1187975) (lf 138553498501216) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 14698602707) (lf 8389615723)) (node (lf 963857191810515078) (lf 417811) (lf 14967070875) (lf 3277079)) (node (lf 3468267126628559306774) (lf 104465954111648) (lf 123709890961617) (lf 3187075))) (node (node (node (lf 13221601413) (lf 16912908412) (lf 13221601413) (lf 13221601413)) (lf 3154436131) (lf 6241755205) (lf 139104127590605)) (node (lf 5435957257) (lf 130303739125901) (lf 120960776315090) (lf 68727664771132)) (node (lf 972878684850667656) (lf 4228177943) (lf 68725987057693) (lf 3326247)) (node (lf 53328528777233) (lf 55531042021381) (lf 13060772241828668530722) (lf 15436144742))) (node (node (node (lf 9740061028098951421956) (lf 15033983072) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 216195324652584968) (lf 647239) (lf 61030076833839)) (node (lf 5570207763) (lf 7449468967) (lf 9076798002144061571222) (lf 7382745150)) (node (lf 120409073901723) (lf 855786745484361882) (lf 139103322218701) (lf 3195205)) (node (lf 2617548835) (lf 56630687899719) (lf 128108474179749) (lf 138548666662936))) (node (node (node (lf 42334217707533) (lf 15302516836) (lf 42334217707533) (lf 42334217707533)) (lf 58827831877675) (lf 101553310987325458780586000) (lf 67076786634802)) (node (lf 10182728842672787832836) (lf 3288719401) (lf 977398781112287384) (lf 3211529)) (node (lf 121506572230797) (lf 4228341791) (lf 6376087639) (lf 3342673)) (node (lf 55528088969251) (lf 43985364615176) (lf 60480052314150) (lf 102265856147496)))) (node (node (node (node (lf 872488965) (lf 126455380754476) (lf 872488965) (lf 872488965)) (lf 99517413499013) (lf 1794253) (lf 7181459499)) (node (lf 1302663) (lf 24741897609229) (lf 1744981) (lf 1007707)) (node (lf 18143619768329) (lf 12148170915) (lf 1810525) (lf 3277083)) (node (lf 10671579287) (lf 140749837828256) (lf 8302034753247350751392) (lf 11275395112))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 96218610196643) (lf 14832771277) (lf 1135037413930598604)) (node (lf 2951695242168969035784) (lf 792728653582860428) (lf 1761367) (lf 141304224653533)) (node (lf 32437673631771) (lf 4161060886) (lf 68725718491165) (lf 3260715)) (node (lf 88521357631641) (lf 125907840344261) (lf 15772475619) (lf 94568200896536))) (node (node (node (lf 110510650499205) (lf 13893173320) (lf 110510650499205) (lf 110510650499205)) (lf 26391030824968) (lf 1695943) (lf 131407344681134)) (node (lf 10403111059) (lf 12819243183) (lf 123709622509781) (lf 3162371)) (node (lf 981886983952621714) (lf 1126002723126591642) (lf 121510330736797) (lf 3293511)) (node (lf 6644097059) (lf 127008023060679) (lf 8707908163813707907236) (lf 102265050841116))) (node (node (node (lf 86321394720901) (lf 16913129596) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318601250) (lf 941365585509941392) (lf 2023603)) (node (lf 1677910035) (lf 3288670225) (lf 6376104027) (lf 3195149)) (node (lf 120956816408716) (lf 516143) (lf 123710025195735) (lf 3178845)) (node (lf 55528088969221) (lf 119310502125705) (lf 8781695141208057757862) (lf 13892911144))))))
set_option maxRecDepth 524288 in
private def p2438079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc240544a5d8a5e281652e8a0495130a1c1ac471d8d560d62373c147000e1b9c38e4a8788420a4a542c6970d652a0e225844d05891e9641f87a4950301b409d4a7f8d560a2c1ac4a7d8d2a1aca53dc15b06b529e62bd857711e122b6456809494ef16f42f14a6f94de025253ac5b90d1e1812539c67f09b929c604a81bb14df1c0c3cb872091c71a3c471409b813602641c344db846a193c2fb44d589aa19f426d4a6d8d1e0f7c26d4a6b867a097407d8045026529a611582351342207a384c6070bb50d763c9870886af0d74342835694cf07cc164450f8a1e14441ad4a65908a15c44214a6386e628aa1e9c3a107a529861b9839c94bf0dcc1ac4a5d8cda1aca52dc671094a173252cc10f09ad295e10b8a558b7217822efc2170b72177a529c22b04cd294607d8130949f06940544a4d8a1a142c2694a4b8c8e236a48cc39b073e069448c4a498752101a523c30d123129161eb8a3e948719b42544a4187aa28fe24284ca947b11bc3344257808a095a459c8b3026128ee34a86b6947303ec26b47a58f4a02a251bc62b052528d610e85dc9467081c14382be94630a1c0f84a2f82a205ea516c48b0ad6131a515c6950da9071e04081c703011b7e3cb86df000d1d663ca8758945304140934a2780da09b2512c46f0ccd288e07f81268df31e5437c4a2189b2136c24b8580943f12ec25e849109f1287634d85370d6d286e1a183308edb1db420c4a19863a0cba50bc4e112a1285624884e1096d284e2a5851c942311c41fa43ff89ae0ffc26e4a0f89721a2c1974a0d8d0e1812505c32d0d1612e2504c06d0819281e2d885b31161281629784aa93ef01144fb4a038cda12aa500c10301fe22d24ffc05513fb11bc1fb49fb81f627e62b484dc93ef08ac12e49f5820a0cea4f9c1cb124527c61eb85f48e8b0c2c18180a886030c043a2809493df06d42c947058e0a02524f6c3d713d716ac2f849e9888e12ea4f3c1a302bd279604a876f0f2e1c0a4f1c3430655278629884aa93bf04ac09289dd809e1b92220c441087e1b224edc4850955265617d899493b31a14496c21b1259275e110832e93ab11242f149d381e2270a4e8c6850655273e2378592939b1a1419747678ece10624e5c485095127261d785ce935b037c4d649c78b9a19c425649c5875e12c24e1c1b51383015409549bf839206024dec6090bb926ee044818093730dcc1788396936f113c0c049b58c7a1b224d9c1fb04bd1da63c086ed88321bb43b449b181120b22372c31301fe040c00386e30dca1c1404a89af84620dd419c429785c607ac14b49ad833e057a4d5c055024d26a61e385e0934f19ac2e549a585160b1a4c0c5b90c1226024d1c46f07e926862dc868f07be181c300499f846a0ce24cec60904cd266e34a894c9333172c4cbc66b0d69265611a825893270d641ab86ad033e056a4c8c23504b5261e2a58986931f14440ad498d868a262e18e832893130f2425a4987892612ea4c2c5b90786181c2f04983843a0f342f04981841617724bfc5bb0bb525f603183c5081925ee1de84b48ec7032c17080a88dc31b843b1841892f316ac2e549778f321b8a4bac4750cd125ce311865f05da0b9c1ac497187be24dc343860092df18642e4496d8346145c2c0496b890a13224b4c3f3016e0fc24b3c6a1069d259633786d492c70de419d492f83a224ba4b0c66f0d6d257e28f84ba92bb0c141cb82e904d924ae1a1892a92b70f0c2ed49598c9e198a4abc6810d8d25561ef84dc8ecb1d9420c4953850e0d7a4a8c561129f124425b46f38de61db2491c383124525362b886d4928b0d6c1af819d1289252e34384b6929309b40f2826e928f0a1c160494585ca02a24a1c5b90bb52506106832e927f088449ec6390bb924ee10683289273111c22286c0926f0f7c34784d8926b1a5435a49338d361ada498c67906b524be36d839e925b0d0c194492b860e084c137492987861782493c01b124b0e841d1840c92470e14054492185be0674054491f8a6e24761b386b892370f0c48685e092330c14054491784120ca248ac5ab0b99244e18f83289223124c25b490f881e103421e83d2921b1a1c25c490b8e261c6e3cc871a92130c1c109834304c9241e31c86c2920b14c4258473b8f321cea481c6850d8d2406109881c90a7214c00d48ff8f5e21bc05448fd890a12b247dc49501cd20e641c87a500351cfe3c9873e91f3068c0ad48f78cfe0caa47ac3790da923ce328864911e3025420c870511df1e643b248ed89220ea425c44b38d0e12cc2f048eb8aaa12da474c5610d89239e190832a91cb1aa434648e38b7218242fe48e1833e037c08948df8c9e199246ec5710b1d236e2b486d091b3158436348d7846a17ca46ac49109a5234e24a84b691a314f435b48cf812a016c38187970de923360a6835a919717cc339833c9193147c35948c7868e0cc2462c7610e1b0254379870c918714dc2c748c183d6092a45fc1c503a602a245ec343073122ee24d868c9173002c00a8228916f05cc0b88079028204fc45ac007012a1b8c3cc87048dd3001c373c6e90dcd22ce07d833a9163001c20c86e70f2a1d9a457c69b0d691d1638187970e8910a6214801a915b1c14455c6e50dc608b400348a9820a132a453c23b0ca217ca452c4c90cea0cea451c46b0a6a164a450c5250ad6163a44fc3c30969) (ReplayFast.packedGroup 6 0x1b8a5aecb61169a2d744e34b6183ee07fc37184890cee171c2564b5f969a173c5aec3b50ec9255e4ab85e296ab1ffc5aa42bd8ffe05ec0c08aa5011202143c5832102a60cbc00b82bd16b71a943634b598c8e17f25abc21f06612d560078019002e1e2a5a9c56916a3193c3684b4f8b22198436b4b4d8b5a172a5a5c4870a4212aa5a4c64b0cc92d1e1be86d48e130efc3844b45827a15a428e4b438b9609642d4822b0bf92d0635286310d8d1f8600787e0967f06c40924b3d8a5212aa59dc60510f52b460078ad0967318dc3188af990562be259bc1fd0b95278607889e0966b1a844a64b33844a26a2598c6a1152d2cbe1108328965b17ec3008b2b85d6197a594c3df0b7226842fd82eb0cbe091c31181e50bb92c9e17d8a3c964b1bc4591c521164314b43b64b1f8c8e199258ec47108ce2c4258dc64b0ec92c661ea83f0962f1bbc58ac75d07b52b4e11a85ab0be905c60078ad282972c3c0da853106ba04942c781710e3e03fc2b6814a962702541ae87410e3e09ec0a38354962315b42ba88f0961f013c0dc812a961b015412f4b0b941a1372584c12b024a013c5004b078092096a582c48901fe0372581c2f900ea0ab2572c86f15972b945654acf8b0a06d45674ae3801e2b8a580cacd009e2bfe17f825e95fb0bec12f4afb891212aa57cc019002e003c3cb4af7836a06c40dc83710e921c1257ac23106712b5641f8ad495e72b1c0478acc95e30c7c3d74ad595ca2b5256ccae515b12bbe07d896295db11ac4784aeb8ad20f5426a4ae98c3a2b9e003874104f52b9636286c90d4a1a9c31e800e95c7005c00c878295c307cc194490b81b2051c485810c95bf1a1c2694add80aa11bc4e083f7094e164a56dc1f3065d2b361bc8313159a258a56cc6c50d921a94353863d15af006400b879895ab1b1436486a50d4e18f4569c019002e20e2568c019002e1e42567c0f102560494024804f159e14c42c9845515992b3e4398acd958a0ce24d1c05513452b2e36286c90d4a1a9c31e87e180321f82017c0f500f20ec402681fb005d2b161188ac495931e242be4ac786261a844b383510daa09d428386e6916b09cc45a4ac5845a2802561c3b109612b0617d8668957f280411882f304b92af611681f504b52aee22b88c507b92ae62f085dd088e0f3a55bc099061d2ad60cf80df022d2ace34184b6956321cc45a47538ea622d2557c30706920e5a556c3cd007218fc1644aab850e1c7400c4a7f864a29fc00b4aa9864a143c2af8151002e1aac1ad4aa78d5a1472509c4d509ae1a3c1f149e98b761a324b9c3250646109a498c85d15060b14460c4490975217622589e890b71ab43fc835a90b30174066484f86060c2c42748578cfe24c242ac56d0ae21db4376870b0de2214e2d7867690a30c9447d484f924602a40a68356909b0c8c1af48258d0612e2408c68b097517fe2ff867b0c051fe60ac84268fc3005c3ce47c58d160c8c3d9c3a10975006e3d9801a8f5f1ee43e247998f361e623cbc7a30f2d1e763d788528f2b1ec43ca47938f6e1e4a3c8c79d0f211e3e3da878e8f171e7c3c547838f421e0a3bec7a90ef91eb63538a12885b1eb421647538f561d4a1d1c04307451e9e02088c087cb117c1f243e188be0f821f1c45f07c51dee3d6877a87bb115c1ee43db88ae0f6a1ecc45707b110b63d3842c80330064216400f801e10b200bc0170859006e42b801a8f8b217400d47998f8a006a3cbc82500351e5642a801a8f27216c00d47918fc2006a3c7c85900351e2e3fc801a8f07204400d477d909a006a3bdc85100351d4e427801a884f109c00d43a38746006a1d2c3a50035107620e801a87430e8400d43a7874e006a378c7530de11d463a987508e871d4c3a147378ea61cda394c7530e511c663a987188df71d4c37d44198f16106204ac78b0129001e3c580068ebf1e2c3af46eb8f261baa3bac7930ee91dae3ca876a8e671e54399472d8f2a1cb238ac7950e291d763ca875c8e0f1e6438347658f321d92371c7990dc51d5e3cc87568e931e643a446ff8f321bfa381c7970e051ce63cb87388ef31e5c3c145b78f2216da3b5c78f0b6d123e3be848e8e171dec24747078ef2123a20cc76b0831025638580948e071c0c04a46ef8e0e0252003c6ef000d1bae37580068de31bc400348b786c222da48cc03f123124962318972921f249448749718d1e25c22efc6090bbd284e2498a1292fb13bc4be49a58c6a2692552c31f1281258e18989628afb11642be447788aa11da3b1c4630ec524ee18f893a879f0e841e74071807a01c2037c03d00dd11fe22e847e89031174240447d88ba11f208bc03f022d044e01f8112822b00fc08a48c185c62302123c041048d092e020824a8b0311842c0449d874a12721e8c3a107a11976231865c8cbf118c32f458388c2160a1f2c3a307c90f861d183e08493010412443e387460f8a51bc2e7146d25b6230896c91c300fc4704aa38c9e2a862d585f2953f1a3c1ef85fa953b121454dc105099128261ef8a0886bb0d7404a4977821a001c4bb87129533041419e4a558c122952477c57d083223bc3c246e38dc6001a54bc64f0da52a5632788d69527198c334864b05fe23c2144c28905812a4629786b28de708f420c86f30e6d2a3e35786dc9243161436e40cb81962482546c52f0d6d2a2e33985ca8613)) (q (ReplayFast.packedGroup 6 0x19a43c0854315f62c82532c87f0032003c00b87ae8297052c42087cd14ca1f3441686a10d9221b443786c515961a1435286a7102e1f8417d842f088218dc44281fd15ee220c2d1856916ca097c58685cf0daa012402783b906fa2b62532c82d1082299436386a50d4e1f8421786850d0221b44208b43102e0bec36d888315ee22145b28b6b16ce255c2ed81f3044a084412c825f161a1e74024804f10c2033c37786070dd208bc4434b6787520efc4ff886096871b1c35286a70fc210bc342868110821b6c4418af7110a08842f1832908922bfe1c982c895ef2d94350886d15b62bdc5a682ff162223d257bc86d04be01240278acc94cb21b45328885168218e431b88170fc20bec27e86db11062d945b58b1a94cb21b4532881703fa2d9c2e786db11062dac17d8669161a2e54235847507722b663ac86ee94cb21b414c863d0c6a2d9436d888316d61f8427e8b1b05fe1c14386873b14ca2d342e585cf0eda19cc2d7843708d609ec2c686630b261b3c57b896694cb21b40ff8acc8fc321bc3f0414b829629943e186c90f961b1456c87bf15ae10bc31b87d305f607f45a48afe95af1a9c35287cb001e2b5a57fc7cb15b21efc5b386c50d4a1b2435087c905f61904334825f06f2110405b86d50ad22c442d187d094cb052c57f883f0d8a1a0433c86a50d4e05c43648ad5088218dc407884705f607f446f8665161a09642e588490c8e20ec1158671168618141ea83df07fa210c2d38a65098d2f2e17c825e9793013c0d9812a96cf1a841bd82f30da60b5c12c4aff96ce03c40798aff0fba1b240c0844f178f1b145e2c6a50d4e2be257fc6a116de1b14342832f03e6258c566811d15fd2f0e027825e96cf1a845b78b7f16ca2e2c386878d0e0a2d9c5e08373177e0bc41ce4bc196de1b543698b7d0afa192c2428b92977f1c343bb87050d4219a4332878108ee192c4e087650a1229ba5b3c6a116de2d3e5c58b66959f203431e863515f1052e567883d0f861b6c422814b01e203ac07988230fbe06040bd8073027a2de45a786e317722ef632982f70cc92ee65d08a010e0a15d40d8819697430e041bf8704969f0754116831515ba0cf417d811d101e096c04281f3175620e256ec22d062a0cf408e825c82971f0c36d884516962c3c41e814b15ba0bdc5d086c717821c142ba81b1169d2e8641e883f17712b765a5883d0cca192c3298bbd0aea06c436a8b9115ba0494095866b0cda1db43b380fd009212b4378875917412ee634986a50d4e1b4c36a81710c9610bc588414b8db621145a58b0f107a20fc5dc8bbf05f60bdc40787050e920dac0a587df17821b1c35286a7137605c25e0c2fb101e0bdc41e8639108e2d7c0fb81ff04aa28040934bbf86fe1b6c4228bbd907a2c6a5dcc1b116bb06440924acf959e2ee45ae4ad78f961a943538ad697731b6c3e88b6b0d420c4c1bc8963067208b436a8b3501a215b40868bb90e2603d43714b5d8f821b6c3e88b4b16d62d9435087c9177224141d48bbd05f60bfc3df870516ba1f4c110863912ad2ef65b58b650f922c6a5ddc1b70b252ee636d87d116d62d9435087c906f21b54369864b16360bfc330870316221c8429681bb0b252c6e3348b1b08ea1c125dacb8f17192e0612c802304b92c8637186e90e0a19343b34acf959e2e0407880f316422ed25dbc81b0442224a5dacbb1009e0bfc12f825d03e608ac1978689062219fc34586db0fd60de44b1899f020a05ec334866501f62254445896d08e6191c2fe84d709ba0ff44324b2181e603ac5904bb380aa096a590c6a116de2ec402781b905fe11d412f825d0b22199c2c981d70ada192c5904bb18d422dbc5664baf8a42163a5d6c5b30be92eae190832e975315bc2c74ba788aa116c3334781886610c425845438a861e041ae864d0dd92e961d283a70d192e8e17b82d90cc92e861dd8b9f83ee172a5cec76d0dc21bc43aa8b9b8632214c1dd4b99846209725cbc64d0cc92e56024802d04bd2e4e5c78764972311ac296858c971f12ac21b84ac971b1bb43c085428eff2df4381835d0efe1e242be848511fa12ac21b854297032e045c5c04f025602ec05c866897131b8c3984b218de22c825c2cb4b16de12ac33b852d0b121d9430c86d097032e045bf86a116de2d941ae878906262dfc5c24509890e050c2948b7d0a112e1e44982fb0442206a5c2c6a106f227d436a8b8396fa15f25c0c6a116de2d9e5b3812b00922b325b3cb4b16fe1a845b78b650e0a1c6c3818747036a2e0433a848916ce051c1b8837906a12ca6347860716512e065a58b6f095614b42c58a9296db18e43634acf8d422dbc56780f101e61f744b18acd02361b6c418818100e62db2567cacf161e1b6c4184acf959e2dfe3508b73168e0492567c6a116de0c4c1bc8963159a1b6c36a86d3067203fc001883116fa192c1188acf16262d9c3824b7d890e13fc2554b7b96ba03ac0798b690dc52d765a58b5c96f306e45b64b77890e14842b6850896e3141c5b84b478d42064c5a34b758e061c143aa86e3091212ac256843707752dce0c4818b0da929be53781bc96e303643734b6f88b611643684b6d809e0bfc23a80be96d30c645b44b6b8d4215d45a34b6983ee16bc52d867696cf0bec58dc6690cca11ac58d4b658d420dec5b1c6530da52d765ae867506320c6c5b0c4ad076e) (ReplayFast.packedGroup 6 0x40c09246b18d6224d241ec52f14f91ac653e8b67107a14f429786b10a4e14e45cc82fb0cca192c32787670eca1dc45eb81f5173a2efa5ebc76b13762e7e24483170ced2e6641e83690e9a1d24376864b0cca1b4c17f8ba096cf20f43268b990d6619ac3368b669733193441e853d0a5e1ac4293853917320bec0fe8b5f04be1dc45cec04f173d2e661b4874d0e7e1bb45b4c5ad1692192c17b82790c412d9e34b86990b9212ac01583b516cd094e0428180830b0a6c0c287cd04a61f023e4c3b703fe271a129c69b04a61ad23a1c379152d094e5b483650f760d8c3df869b06361f2435985270eda1d0c5b2825304f605ec09e8add86262dfa129c1d50c9a1f4c0c08221010a0cbc1908798830b0a6c0c2882d0d36094c35a4377809e0bfc5df425396d20d94414869b06361acc293876704a603ac07986e906322b72129c69b0d66149c297831b06ee2f541294b698d362da25bfc37906a9196624384a886ef1d943c2876d0e522dfc47881bd06f62704092812b0daa01242be848511fa04045ce43758cb21b4a0c2c29b0d36061435a836306ca1f9c1bb818106ea05ea436c32f06420c7c3ce4375902e1f9c1898089010a01cc436869b06ea29f45cc896306f2046c19c822d16ca0c4c4b18379023a2d1c07f86d509fe1504589843305fe02fa5ccc61717311da6178866486eb0224042807310da1a6c5bc86b30a66148c1898b990c2e0dd43b48bd18362040c0944b998fc2054c552879c96f701541f9476986260dd4478861f85ee2e621bbc365062621b434d8b690c3e0de419c822d06ed187e34d86b306262c3c299852306ea187c09547218c961b4a2a0c7690a810dde5b2886d16fe0ddc372cbd514dd187e0d8858b11e20bdc33443778256012443689de830b1a6c0c286b486eb013c024835306ee0dd4478454380aa0fd2129c69b0d66149c3fe831b16f5061634d831b0dca2f4c5b78253062603cc075869b06ca0c6c3598bd50a4e128c33b8bd10b6a187c36f81850e4206f218dc5390d65094e1b2869b0d661ff42938bd504a6150c334831b0eca2efc3b8805508ed2f5617f80bb0cd1150e3fe82530ffa199418d85430c3a0c640c2c189030a0d52129c2f714de06240c3812704a60cfa5e9c69b15212f463b686f115bb08b456e8339067a0bdc17f819111e11b9634d86b30a5e149c29c87fd16f603ac07984a709460c4c372876d0de219dc0ef81db1783096c08e833c8dcb0c4c5e0805502520fdc23986e50b6a19da372c7fd0dc92f0633b85b50c321bc433286630eee0bfc23b4b9f8cd22c3423b4b8586f20ce25bdcb65138204ac5bf804f13ca2a4a563c76f08ed1ff622a845b0cc519362d78b9e863719a433280bb0a86061c0c289ab024e11dc02487730dd20c6c24480dc8a8706f453787230c9a1d9215ec5b90c0e177214dc14b0fee0a6c4058b650d421ff436286c90d4a1a9c5aa842f088218f43f983790daa1b4c2b4864b0b4620142b68b1116d60bf458d429b90021ef440587fd0db620143508b6516d6150c07880eb01e61fd43ec82bd02f61fcc09e8b7706260de4563835505362c6a2a1c54316f606e4028812a96f711bc5b58b6516f60de44b181051662047c55d83f496f72d943fe846f0d42273c2c8852d16222da63258b4f86f21b4a2a1cb4b16d62d943fe8543037204ac05a8b1a8a871fec5b58b650d421ff4382854306260de44b18105170a2cc436a80fb1006120c404856912ab1a3c4aa454396ca1bbc399812b119e000c189837906722cc411e429d8c9217c20a5c54302960a7442549bb90fa1ba44d9c049136521f60fa822d04b10d4e19c8ac506750a763eb88890d420a741be8b4716d62dcc36a8897025215a42bd80550b422244272886a853b21f44dd80f101e61fc40bd813d053a0bfc566429d81e603ac350887d06a60c4c566837915ba013c1aa83510dbe097c14e87418e5608121a9c0f101e603ac5b286a110fa2dec5a48b690dbe001c3a3874106e209ec1898352937721f45b28b8b06ba1e2438286a1137621f45a74bbf84be075c12e4af3836a04922a1c14b106e052c3eb88891096150c4108bcf05f621f45df80f101d603cc3f8817b06262b7409e86e91782013c12f86a106f22bcc14e835497830c4c37786e504620cf25dfc87d05f61b745b28b8b0b0a2efa5bdc2fb03fa1994586825904be172c2e782d7009e19ac1da870516f62bda3bfc2a5055207ec03d454382961f5c444884b10fa2f3c2a1889b04421dfc36e86a116ca2e2c2c2835d0e0a1e244ddc37917811dfe078832f0fe20c8418f8181010a1eba2a1c84b179e0a6443e89bb0c2e150c17b82ff06ba1bbc38287890dba1a841bc858517a1150e43e86dd0d422d942c285430efe03c407580f316d21fc4374817b06f21cf4189813d159709ec1aa477f96ca1a845c585090efe23d24ddc84b10fa26ec17b82ff12421a84565835d0dde1c143c4837917a32f0407580f316d21ba25e7c10306262f361bb833a9377212c5e6892115961a8443e8543137603c428449bb93761fc25e6c87d14ca13f4490854315972d1c4b1454395962d245b281ff03ee19a45e68bbf01e2150a5e6cb8b08da2d9e07588b08a871bbc2a180eb0dd12d0e07580fd02492bde332866905ae27964f2847695b3191c3174acb84b2097c027866516be0b5c38245438cca))) (q (q (ReplayFast.packedGroup 6 0x26e63278a971372199269dc62b0cbd34e662b85cb1a6f07cc1984d3587060d5a699c3cd102134c6148884c9a5f0ebc6524d2d84220cba695c811065d34a636a82d90da1349e02781289a4b1aac147c383051e0d62426c6ab1099348e356815506b51c76313871c9a43147c53e4d1f807a0cc447380310852293e18f832a818f00f41cf839b05be031c5274a598932296268ec4ed11a5346e2c785910c96148c53c4d1980aa04a268bc6fb0ec13456106821f0f5d28c64b2899e840f0c8c2e0820714612d661158b589a2705540bf4d1182aa2a9a687c34900ce04c2686c04f19052ab61e58aac98b701445084b0581d62c120acc01102b12ffe2e18bfe974f010402185fe96df117c23185fe90ab116442a4b6396de2d8a549c7fd15252bde5d38af694971a3c52548f3974e23ca590c45b16412ab601b8aac963b116458e4aed88b6316a53cc45515d915ae22c856a8d47116453c45098d461422588c4591621302622c8c0895570c8c5554a1d86ca2872647c363191d32463038c90960b0c5c58247c5864a1f12144c63305110566356815897ff0c8c5ff4b778d3e2dda384c5b90e112b8e40a8ae282e320fc0b84cb38d5632ca63cc31d18f10f9602183e487c7010c1f14289841e0a22685c6790cf60b94176862e853b121c24486f10ec21db41ec829c98ef013c0248c769a1308641964d079932045a682c28b06bd340e1e184b89a0318d43614af3820a2bca67fc46f07e133f6114832e99f710f423f4cbd8c6a1b2242dc38306be079c149415982b20c9400a800b0856216c65e835e98870f5c62184ca99f319ec2ee4cb7861a32da67bc639059133d61788668981315c42b68c0899e70bd43324cf1878625fe306897e92af0f342f189570b76152c2ae800e99df18c436143e180860f82676c5630d9133ae34584d280bb0c3402e826e99d30e641cd83051929339e2e082410bf93396238859099c705440bf4ce18b5627c266fc47107ed33761d683b31161336e34a86d0998b10846624cd9892a335c345832c99af082410c83a4999b260c1e68ccd0b76157c2a6800e99ab12e425b844507a1334e190832c99a306d429b8592999f08541374ccd93061a1c25d4a4b87be2a7c52584d2999708741374cc98d2a2a5a663c795122f0c7c48b4cc58856159a661c6a915a133061ef840c997f0de45984cbd85ca0a4a65dcba10e0a15d436a4cb9905a2a444184cb780d609ba1fec5fd07fa18121e9c03307a532d629e89da86130b7c1844ad1863a0d6a3f2c7e515a1180e347860b07be180a659c6a90d5a2992658c0a5014e0e1a4eac44f13a9244e1088912995f0c84656c345065532ae1b0835099530f145074c7f98fe0cf2653ca030d6532962568ca38ce21722650c5250ada163a64fc46f0b192e762d68b9c98d314ac6344c9d8a4a15b42c64c1d983a203a64dc6df0eaa0ee264cc13b033604da64bc7330ddd32560e581c10151324e0bd8179089a0232648c5b913420bac54f4c8f9836208a646c0b5016e19a2645c0b7016616425ebcbd7098d32264cf82350ce617ca643c0f113b532160828129031227d2641c1b9025122b611888ac9903147c62f4c7f84a2049a63ec1a7022531ee0f985e098f30c7c190883898ef2fec3824c758cea132a522c105148931ce0938c7181d603cc3714c6f81d6049a5cccb99025131b65fd833c98d719f425c4c698d321ada633c37303560e5a2b5c5730ad623c2632c66b0b91318e62b85c898c3147c2554c5f875212ea62ec6970d69316e329864b11e131662378958918706d446149eb8c9e27aa60bc221182d27b632789ec98af19ac3594c5587521722629c46f0b21314654b866b0be130de10983288dfb30dc2ed407b8e061bf403d4c498d3a3122627c485098d313624884b49897193c54b86d70d3a2c42624c69f11e1311e1d683f0988b03ec26a4c438ce217c2620c54b096d30fe34f86d0987b0f1425c4aed88ea2bb261dc10513ea19d42644c398cea0d4a61bc039079d30d6353854b0d892b5656a880e986719b45fb4c31839630be186839e985b0bec5864c1d985a2b5431a8c1c985b1b0c36486a5183930ae4538a00983b20fc2a58c1c985311142f24c278432082441c4c25841e088c2144c23907e18c431b8170982f0cb45058321063e305a610c0fb0ad2284a60fc68b096d30762ae81709837086c50d4c1989de12e260bc3cd0741305619e83390dd6064438b810c98271b8c608c75b07b130361718c0c95130c8c5444c0f864a05441ad4c0d83d60a4a605c213131530261ec875d0ecd23162f985f1046623141ec40e181c2045a603c825088a2aca602c04901de04aa601c66f0da53006245848d11612ffe14881f097fb07f44ca4bfb862a0c5c3714bf9820a0cfa5fbc5710da12fd62588b4b075623c2175c2eb048d2fce1d78bf18b9219c42544bef86560cc4190831f04422fb6112878297d7239c3c14be98c3219da479c6690cca11d423588f297cf0de459a4be586260de44cf4be38b4610142d0449b89360c843464be186c628ea5efc5ad166d2f760c381930b1d214e18c885297b70b5c168825891a31a6c1b288d097b316b42e449af862626ba5ebc6710be91d0612f86df0e812e5e17b8b96973b1d9c358c5af0dd106160c287c310821ac414d4b99866e09725b1c76517422d8c4784b6796e6) (ReplayFast.packedGroup 6 0x102a229cb6508a61d9c37784ff168e2dcc1be8196955700ac25386eb0e2203e243fc9350561029e053882a90f722b419e446389061a32230ca010679029e3e5831d08c6029c2308151065e21c60f98b85102a0bec12c86650456193c6ac887a88c319e4341845f08a6108c052846102b6037c26e8a1910e207cc0828b3b067a0cfc12d838106fe31da053c31d0562093421180a7014a109420d835910fe1f940ad801501ca0a4c5858877143207cc555886f03d625e443d8b6f0b96100c658c66b11912aae15880f1125f14f4653487f863a0d64607832f0b3b029c21281e7170a0a4a231c8e1063a0cac1b982b108ba11841c6838b08c621c44cd88751a42168a231c2b10d2a2a5c43d824d014e118c12381e5065d0ac61268423014e109420d887f10560ac443a859d02e21aa418e892f155620a43e58d670cde2a5c4a6887b10e232c44708463048e07ac0f283591a330e344c54cb1863a0d6c1c6832a966b216c1ad4aab90561094211841b0b3a05c418e8aab195a1f2a555c0a7049a20ac2128423083616740b8831d10fe1aa41b9835903d60d6c08c88e1155632c419e8b35020a19ac36588710be6118c43d4cb1884a108c20d859d02e220ac18e887f0d520dcc1ad811911c2029c126835903d60dfc1c082b110ea114c11a833710f6343423186ef10e21d742b884c9099a0f6c246846f00aa26ac1fb802b11592cd62128423083616740b8882b063a21fc354837306b6046447080a7049a0d640f5837f07020ac443a8d53020a21c4231887b0c9e35ec5a885f310ee15b42d88a79161635a4333446388be1184231884e95570ac443a866f06660cd46a9492f90561094211841b0b3a05c418e887f0d5224bc1b98d7506b124be415887f05621094211841b0b3a05c435488290f9621d42298d670cde259436985750ada194c58d82fb05fe205465d890717f621dc0ff8a8a90530c74656459d856221d418983791a322cd443842b1856220fc1898cb106f207446b387ca856321fc41586db0b3a21bc55586c50a3e106c211842508c2117441487e5049a117c18e82b1125e06ac2cc87cb01e2276c0928c4510e10ac643f882b0db616744378aab0d8a147c361841b08461094230845d10521f94126831d125e1f2c07889db095621c4158867506e63462158c31d1aca0e741588358925f029c04e8345195e0ca44978b85061d32c643f882b0db60d3418983791962359c1cd83450f952aae43f86a9167635522cec87f0db6117423085530b3a13ac555885e9af708d45514d7982de05a42c74d7783920e5a6bac6a90d86359415a8a189ae7124425c4d718cda2d426b7c6a90d8d35b610882251ad712541d24d6985f620520f5c1eb048d359e68c89f510e1359618e80a7084a0d6414981e7065d358e026825e9617088450c4adf95be18124a0c41b065e25045858403897612dc2eb803908060f426b0c235067d357e0f98a1a9abb0d0c4738a1b122e08643bd4d5b8426286a59dc6790d02117c231822b046a2cea6acc45f08c61a0433c86049aab213441f4d5388a60cf419f8d0d06fe0e0465d8c7717f6096c01481269aa3130c2fa4d1988be1184231899f06720cec43d822b01f6213a5c2c20d043e1dea585c21f092a1dea555c55308ba11842ce85a309be13b40d588711a321f2a541c68106bd28ce068833c92a70c5c07f833c909f1a3c585484d86262e12414c6db039a156c2d1465d8686245a2e1cc31124633a2184c46f0cc50036006842100260a1c184884f150619746a982870612004c42782bf03ca003454182ef192a0602006c323050e004c00689530032170c426820d03e208ac5558309057e032c1b988290302147c359866f06712136009800d12a60c241438aab1052355442789231066072c426866b146532e60ff83b70b9d071e18488290d2a28cc0098287109e0c2415f820d038e20a40e68c9507062a243498cb8958f19cc19c49f38d56197a498c6e1158d20a6009800d12a60a1c184884f058a0afc1068d4f106d071e19189411aa220dc009800d12a60a1c1848d55038e0c8c4a089310b8227cc0f881f305320584419869510520dcc1a68a7d126a0da451586d30e9a13fc32585cf086e1bb26a9c92303960602519c6b30a3e06024f9c30900260a1c0f28d5892630c24009800d12a60a1c5448aab0d0624c40f2885d058d24c6009800d12a60a1c1848d55038e1704555855f15121a0c103893106ae05340c086790d061d8c2fe8ab30976100c30a4309802600344a980891aa62aaa103c241040d071e14381c71512004c006895306122aaa426c2bf03e6172a184c683109e24c20e3cd531aa227cc0e386dd0aaa06020e3cd53002627cc42681a1038e0c2451941c79aa6004c14381c703e6356642782be838f0c8c4a08d5313e621340d08013001a254c1438d550e8a355c491839f0696071c28f8a7d113625e444e49f3802627ca6abc6a911d135561078d4d058d21361438013001a254c0be884d0abe00626a6c6331a9934660828d189aa7004c04089229aa3004c00689530d5215843638d4f8c7a18d400c4d4d8c7600626a5ca97106935261de855f0969351e361844b0d89240e481832e9423014c5084d4582f605fc060808c9a870c74195495382aa1ab44b989529a8303cc3e44afb81d62bea69fc2ff05ee2c4269ec3950309)) (q (ReplayFast.packedGroup 6 0x1e0a729cbfb06a52b5636286a915a90dbe350869d0d3e0dbc728c7510ed9217e2a7885e9c9f082410c87989c9b2bb43314e4b85aa17ca724c6370d8d391e37d87769c8b1aa43624e4388d62c82720cc8b025138fe024812a9c7b1b146a3850f0acd38ee1da84b09c7314b423585929c6f16ec2ee4e35989223c45768e338b5a1882718c5631c5f18f43634e2d8d3e15b436a4e2b886e173a6f6c6830d5a1aac6f64e29844a0cc26b6c3c31ada2612713c3c3141e35b66b684b89c4b07cc50c4dcb9b9628fa711c0531159372e3ad83da9b471a241964c518c9e31426c0c5bb1b0131062498c409a13372c6848495065a086c6d14e2186ca1ad222dc4a708b5387e0eb823c9c3b0d1c70dc8e71b6e0cc2592c3470655116e59285cc88b3116c22c86d69c33239c58bcb170661385e6e6833097af0f5c5eb4e158ae2327a709c53714f9308661086d49c070d64701835e9c23170419188e495bf24dc1ef8ade9c1f19ac2e64e0d87aa2842705c3c70bc937263278dc89c132bb462486d29c0f1b5c36a869f15d938162428489021937d649d8df50651380e0d0815a91770c9445d4e01864a05446828016988b08d42fb88cb07aa3112550c235154137fe6018338928f08344a34dfd813202326fcc67f1bf137ee48780390819375e0ff8dd69bf30c443458a39067537de5c0805895bf03ec56f4df5843e1e4a6f9c211044a1e4a56fc68f067e0cec115866f12ca1b4c2b4864715bd33ae33f8cea9aff152c6bf493f8c0e16e449f4df1968237be34186a71bdb356425d4deb806e0f42592c5af0b5a2c92211c42307b537a634a831b15d9379e375871101ed0bae1da85ce83cb18042fd81e505d5379618e88e49bc718d400b800f0ef936fe05c8dbe9bc307f44e44ddf843e0cba6eec3b70951376e323822b0bfd37665fd83389baf0edc2e64dd59576311a6e9c81d075e204a6e8c6770d9617ca073c151181e1a0c0734dcf844a08443c54dcd99aa00e425c4dcb80da018401e832d0412086c6b58cd49a1304dc1968d09007e082466b83a1097137262f9866b16a135c66b884c89b8f01b41e1860d0819371601e81369b8716ec3174dc18322132228ccc8b04b9127628c849c9aeb181c6ba4dbf817a16425d7c56d175d36f665989229b77123406884ca9b73082410c801a9b6f082410c879c9b6b082410c87949b67138c41747b3874a1eca6d8c64f0dad36be112821100351c9639281ba9b0b00f46c24dad8c7229da6d5c877034205e2672c20d162f087c00d41b7836e33923afc75f0e69115e22b8b169b5307dc374470f8dbe1c3a6d3c099033a04c401880709b4b1aa43614da3865a086466a4d8f801e00646c74da18356273a6cfc3cd09713676063813a9b370f346ccc2230bc5365e0e781c3015136560198cd49b2701a409d493d842e24f26c8c4e312a1363e00b8798822304d409d811100ce02a26c6c00f002e00643c74d8b8a9a35625c5c7d917161fca6c4c81b0c6a35926c3c9e91ab1361603480a89b070044004879295d703ec5754d818c62178a6bfc55d1ac935f624f859d0e5d35d62dc83c312b6261c31886371acd352624884e11a9135a624c868c9acf003c00b80190f29359600b800f0032006a6aec00f044d35661e683c9085a355600b80190741354e00b8019001e1e4a6a7c5bd0d1935361e4863b0bc934762a986c499d30f1425e4ccd80321df2660cabb07e5325601f804309b131f6441855b0fcd2eee36286350a9e1f825c5c54f0c6a2d525c2c19102512dbe1d48b6e848f07941234b6f8a3e12f2437cc7d09a5170e248886e80df01bc2e141c780de071a006c06f0019031e03780c6948f01bc5234b3b80de353a555c06f1a99255e0378956955301bc6744a7f80de3332510c06f1929003e037800e802f01bc00b49d580de2aa24a2c06f14fd1d160378744803301bc00c40cb80de032a48cc06f123125060378a20917f01bc45f492380de251243fc06f124502a603780a8878301941e08cc090ef05e40c0851102bd21d6178826e90e316e45a08b2c85cf0b9c32f45158a2a1a32437c4e1113d217e24b8d1090b700dc4ea83ce907f0ea4206482b8856152c3974815878612f23ffc88d0c7220623e5c58f08661642397c8890fe2157c2a68a648b3b15842a5855d0fc9117e05b866688bb11d45dd442580720f42211c6f10ec1106e0e48aae8563086419840a586e6215a037c06f1aba20aa003c0070e5e080a037c7ff014a01bc212882b05620c7420d84230b3a21c442d835688470ac450c882a883702944158b8514320ac6052882b056220fc22f8363102a2e1420d8423084a0d943f2869b00de1acc28f845d0ef702140bf445f907e22bc158445d8ef60c7c19740a5814a29f415840a590560c84158800b00de108c212841b0a3e02943f28d4502f6275c43b845d10de14bc0e6887488bb0c8424a832f0976114e0f9815d8752173a052c2b10a3e0c8403780a50a6e14f443a886f092a12dc68e88fb09be0452053c53f0d71027629e8a7c80df20ac03784250846106c04e882902e102760378423014a0d340af8caf105501be05380a50846057c04e824d001601bc07180cf02ba0584158883f0d361f2c09e845f08ba20ac43f8363102a275c43b864d0d66147c19781f3169a173c1d4843715562e2c22986e90766350442f886f1282) (q (ReplayFast.packedGroup 6 0x11a45768a6f090e2cf255fcabd157d3cde22b84cc95572aac53b4f3583fa2662728cc570cda1a5c34c84a9166e1ae41da8e5106d13cce0dc804f0b2602f412f4cd586360ebc75f4c818b9e320453e4bd7846a2aea4f8c23507ae2f5c4f88a2d0bee15cc33985b30b622b1c19e82d902123352798c69b0d653cbe036860b04d526f62dc89bc9c1718347054f2d83ea07ec4584f2b91ce24ec5ab842693cf145c4f34f2985ee0bfc1ae410f8932043c26c4cd5942223c438284670dc601341fa48b5873e0e640e7887e827f1a841a88967027e050445a413799aa12e400581369e4f009c06886e89b7b05540bf8dbd010a25ca086c33d067206440864f258d162e926aac3c5077a3552752cea50c1a371c4c1820b07453c8e41b83650fb93c8640e8915103d3c7e2168019001e005c1d083a509693c7633e8ba49e3721746c64e1f84a2387a78cc651046617da78bc0531e2b0bfc12e4f1386f230825a7c6a1169d3c461ed8109147d320e0288c829e1f041424284cb153a0cf44fa822d046a08c40ca845707b6013c639875a9e1b0c4c5e7887a958703cc5614f0b8d9619da784c2351ac22a8419e82d918ed3ab63558eac826f00cc09b4f0785fe0bdc4784f058eb21dca781c6ab0d1935ae2dc8985113e260c1058d6a8f8b15c4266437d838e0224040808510fe1ecc3e28d231289063e1be8351031e1b52755c6491d553c0631b8d8e99370a441ac4c97992e08f21bdc37b069e0b4c36942958d0216ec14a829305ca0d6a139c41f0856190207ec361161a19a458182a5055a09cc03c86650c3a173c2188c9b077205043aa86e10e0615e41be81ad01fa065a77fc485084615dc3b388b10eba04241ed84ca884712144b584c70212108a77ec4c9098e042c22b4ecf85f63b3a77dc64f1df308d477b8dc915d617da77bc64f046a232a683c6d10dae0b3c62441379a0e04da6e2c03f1b893bd6408832a9de3089477a4dfd82f6060477880351bf93bd610883a4833306640af4ef386c622ba778c4950926057a777c4ed02752e160c48b849ddb11a4239845895bf12442708ade91d7124426f88ea9dd71dcc23b4e3189fe13225ddce3117761b0a689c54d1a25362e25c8d8b096d38de3198e369dd327e46294ee58cd234bc65287811dc93b9e2ac854908593b9657b83b708ee0ce45fd87709dc705fc060817a9dc308e40034edf98ae172a76ec51f194d2c5658a8766996b03c465a4de3902618f46f14edb8a5a38ea739ce73166d3b664898c909daf0c544584b6198e22d8249cc9390c6e250a76ac4750b253b4e4db86c6974b10b45d24ed1890e12aa5d2c01717493b3e0fe82589d9b1fc42ac88969d9707cc5864b5d83122d72764cbfb1d8619da47cc51711f13b1e112832e9d8b18ac6064ec383be0cf2760ce5d14310c6618c827512cd08fe11f81f09d6f1aac75b4ebf8cb22e742e44d058d5634126dec17f02f602240408dbc99c7338c0448e009d7b0ec41f94e5b8892396a37ec6fd0bb93a566e7832e964b0d1c4738b251d293aee41a83df105d196629386589d730044004879884770ce419d823b04722802708c43108a930ee2b88c3a91cb38444724eb78c4e0d7a75ac63519f93ace18989f491cb239419283a29d6313f46ac49e98d5627a2757c2e309753ab63568d589d5716c42f847078afa1c1c3c24c75820a31d2610c6a11842258a68acd1510413aa617184bc98eb31d44fa4ea787660fca6edc1051806376c19f4ea58c1a246a751c3cd097900e601c83a09d431a0c35586ad1ab212d274fc6ad0031388e0268e2296772cec3634e9d80da018466a4e638432398a74dc0b304bd294652889629807300c4fa4e99947e04a402a804f08ad1276072849c974b003c00c8ba49d2f39741984e95984e0cc2592c31d16493a4e0c38b730cde0cea748c653046237fa747c18f031a259419d4e89906a180c4134e098c123a224f2ce6906510a76242829c88ab11544f24a098c1628226d6c20f1b59116622c8e08976b1a545da436f8d2a0dba69ec24d1a792bd61bf8af49a130d1c6844da7834a369a0c2c24d0309039e19280e69717112c5c54a0989d228221e0c60b07813a362778c3c9d171aa41ad4a578c12295a687c1cf1a1d35fe2a98d7e9057127c4154deb868a0cc2171c4491bd507ae17181ea9d1316e449e44af8ce212ba743cb390d8d3a165fd833a976b1a7434f866d1769003600688489d0718ec3198af88de717245ec85af0de62b1a740c12107ed39fe14c8cfc9c8f0164723847699fb1904313831d1c06002c00a8cfc9cfb18dc5714ccd802e003c6664de390262cec6f14e7b8d4a1a9c3f249b58aae26d273cc55b1c8939de0ff86e89ceb087c50c400d863a1fbc006881e9ce719cc1a94e7183ba08f2737c1210f022792736c05504b9360e3c6857c93cb013c02a89e4801b00346c18a19043e1e4c0a88e6d19c605ec044808112461ab47004e6d8a921564700ce010d56005a735c063027539a64738e5c9ccf019c09d4e6583e625e2731c2090f5d398629d83b5095129ee21586ab14f5397e3ec82190f21373e10d8dce9cbb3974109820904321e0a72ec7f3043e08343c54b59909a2d643694e5b806e0f3a71fc0f31c7d39262b18e489cb308c463b4bb5976a280a70cc93b1c3122de45b807502e5395e22c83531ca619bc65d4e558642) (ReplayFast.packedGroup 6 0x41444788eb110e187c71f883f06f20dfc00682fb10fa19a45cc80b7140120fe30887ef01fa0d143ea8723020a223c4758887068620242c281cd086a1a5430f8e3f107e0bfc027825f03e628644648184907f21e47298e910e09187e07e83450faa0d0c4048879023e20fc30f8a6e907f03f41a18bd510111c8e21a861101fa0d0c4048585068a1f5443c883f116e1c8c4fa833f062208c463b8a6f05fe2b6c12f48b781fa0d0c40483450faa04940948055009e008445b8dbb117d1c8e21a861101fa0d0c404858510f223bc07e834310120cf41888313065e00340f982fb04b11b96477833d0dca024417b81bd17022fec39148ef85aa1b9241fc4350c221fbc07e8343101216141a287d510f2223c4758887107e23bc19e82d50dca04940948e3f009e03ac45648ef8b0a21e4199837f18ee097409488cd817229ba41fc58510f20cec19f823118ee1b9409444358c221fbc07e834310120d143ea8879020610d444788eb0d2a221c18d838116e628ac369833b168638fc2bc864b1dad10d607e83450faa040c3b78435062e035c4fa819509911dbe081812516ba062c452443581fa0d0c40483450faa2f3c424831d011e024c3088585001a0cbc17d89bb10fa07cc334873d0ee62c3423b8415086a2332308c0fd068620241a287d510f21edc3b783e5111e041465a888710f603a407788d11e1a22fc42481ad063a04a4197804500aa07cc43484eb1c4e2264308883f0b9d23460d98d26917f03f41a287d5020a0d0c4048879115a0cf4188867517f6132c382832f116e0bdc765487b820a2f2445989ab024e012445b84cb0cea123443d48b787b6115c3ad823118d91dbe34a86b30a3e14f43b788869167040c0d681248edf124426f84b68eab147c48e459981e2221a07ec0fd0edd11061668aba855f0bec4d98e7281fb03f4157427584ea225436d83bb936a0e3c36286c30a8e18d46a9438f8d4e1a946a9427581e206d429881a990f204ac25884ab0b2601140128675016e0ce41a9822b1212202207ec33103e6239c13a81a901fa0dcc43c8a8b0b960cec19c8df50cd616bc08186d50ada2c6c17d82fd192d0ac65768cf28353350c1588895071e1fbc44e86db04ea03f41b988790f6e21241898361035206ac45f82cb0d420eec36286850d4e1a941948d5303e610bc5e789f506a21b545a6814311dd0eee1b088790a3e154c44380f1063222da0d4c2b1112a0e3c3f7889d0db609d407e839f05e20b7c4248361112a0dcc1c3818303520eec28f8553110e03c47728075036605ca1ddc6db0d8a168c35386a50882354a1c7c89d0db603f40e68e790ab60e7c36286c905be1a9c35283871aa60684227817c85633d0c40f893506c6350c424427786ce1ad213ac7d5195e03f41b98275112a074413b4275995e03f41b9827504ef1664198832b00620c4445942758776234440f8caf01fa0dcc43c87b703560e3c06581c91b2e22d43f782cb10920c4c1b08277110e0ac44048331065607f4345831f0f2600e400e8e8d097609d409f88690a3e11c42c9427786c20c4c29886a10daa15d42b689670b2609dc53c43bb913232bc7a940fd81fa1dba1bac53101e204ac09289051696280c4f783ef016e040c012843107761d5438186e106fe0dd2528c31d1259245e1b3893481fb0ac407e48d1995e3d0207ec0fd055f3d0c40f40fd90120abc44380fd035621e43db88d10faa245c44a88bf039a0b2c3f789d181e207f44e383b70c9a2c2248bc80911a21f54157888705f63d3a468c0fd055e221c40487b71b2e07243f781d1112a0b2c17d8f508b33293c3c942af81fa06ac3db88e705622024198832b03e637cc7a283110d160c7c18e8899103e1e4c01c8849097612e428f8599112a2f8444e85610fde0abc4688868855f007474682af0fa923466d08894855f21e4270888f020a09d45e7833d13be343407488ac84eb16bc116827503c503f61cb82f1055e293c158880911ce127c3db879306620cac0f98df31e8a00e4018868b063a207c25d88490a3e03f43f7856117c2227207ec81f1092226412c822d01fa29443ea42b191ce245c1588792855f0abc3b7c8990662239c6f942af910e0e6c1cb82f11eaa22744e8876f0a7a2344424831d06b2247440f82af13151dbe443839b072e0bc47aa889d13a21dba466c27f054d1dbe3f787b70d2a1dbc4048307148e207c35a836310920c74466476f910e39441788879126a29f428f85390a4e32e43268b490cd222c420c86e1019e1d3c3b78f57109206141b18f471bd53d5e126834d063a0d641b482db053207f44e4830f015611da728c7ef10f21edc2978a910d36212418e835b029a291c72888089eab21e436d88951e9e1f546578df51a8621241bc86a116d61b542b68b1a9ea314c47aa8f509beb194c5b28cf31092207c18e8df49ea33d443344f5596ee32840b18b4a9ea737cc1984f5188d611d443c8b4911e22c440d7858e9e9f19a423a88790662239c0f98df31132172c332866b0ce216bc3298cbb16c22d7c2908afa93df14c44f740fd90f203f27a6c3b70dd13d2e15782db0525347636d8d1c9e931a6c7104f47903e3d1610f820d0f253d0e4738f4192762d5c3c94f3f83260cea79ec32306b13cee35686ab1aa53ce60a98d44967b2d041e68987001d061e09581270cca19a405d81870ca6))))) (q (q (q (ReplayFast.packedGroup 6 0xe041bf8c8b1ae2314c22b48358a3e028404f80970a5e23fc25b84830ae21322052c043007e13542b480a1013e025c4438c9512da030c3d280a51069221e04f8043007e19f44a0487982062cfa434c7a3068a3712424c193008601043d58a75174e182430387b10f3e1ea42bb8109098a388c77683f4907f1b6c73c48358d1e36c400640c7818e04d240fc349116a0e6c186887e9013128433b400d801a20d23f7c4750fab0bfc3344793979e2c3c4d781b79576268a0d7c46f193a38542b885350b2206dc0d78aed1a0e199a3bfc4ef1b8d1bfe036834904dd187e5c8861195da341c332418983123a4a2ccc39f07360c2c43f43bb8ad2030a157c87f0152053474542a9869222d20d4c061199503f624884e3096d021e20f8d1302aa00d46a24083864223ea006c0fd068620241a287d5001a22545de88790352020c4248bcf0d420de406186d30ada192c1dd8a790b25020e154881f035203f41a1880901060d143ea800d112a021c44e8bbd071a21e418e86a906b2184413887ef036a228c65085930b1e11d42ba8e3513ae2262154c1a901fa0d0c4048083068a1f540068895010e22745de838d10f20bec4d986690cca11d4235864b159a2c4472b88490b1e0e045d0831d0d520d640da807b0e9209c41b682a88353020c043889d01fa0d0c40481a9071a147c15786930cd61a843638849063a16643f786111a46207c6a98b370c6e22622ccc0fd01060e34043889d055e1a844248cc3027a147c34986c70d3e1a741a18809068a1f540068895177a21e40da88a3180a1d942cc881f05f621f433484751771166607e8083071a0c7437f8358855f147c07e83431012020c1a287d5001a2254043889d177a0e3443c8599103e187c0da88a30a4a0abc424831d0d520d646b786ff856a0cba157cbcf055e030a30fc81f01fa0d0c4048083068a1f540068895010e2ef41ca88790fde18444248313179e0de44b1884d0186060436980ff045a15b4039864b16f22c4a308c89d01fa020c1c6831d0d522a246078ddf0f25166617d887d136619a4332847508d6162c3258acd19761bfc39d87490eca09fc650836d0efd10d6712825885b71a6429186b28353185c07e83450faa003444a8343101221e4043889d0d4a06a42b68575177a29e416d88490776164c28f86c7168218d444c8a93103e07f471543bb909a08b44b180ff06f21a8418981b503722b34589838f85f626ca16dc00d112a06a42ba8083010e22742b680fd068620245de86a5071a21e418e83590516207c17d8b1a8353020c07e83450faa003444a8087113a1a941ca8393071a1edc0618849063a330c1ac871d051e0a44363851f0b1e16340da84650fde303c0a68177065e1e4c05480310199030e35088f4810f020c0068a8e810700340d4889d01060e3c44a40838106003444a81a9113a10d418e80c31aa61a5469183731456266c2b4888f092e34442a680868187030c04184351e760c740068895035222743db8617051e28841ce83730d2a21fc0558a2b0ada15d41dd8b628187020c21a8f3b063a06a444e80fd06860e441c48d2306b2354c14582db061e030c6908180886b03f41a287d5001a22540d4889d0686202443c8849004f009c1ddc53314f902fe1b18350810706a444e86950106021e21a8886810721e407e83450faa0d0c404800d112a06a444e842f004e21241dd80831a421a5450c81f3010e0dcc1bf8381073a06ac05f8bf7111e12446a484bb10d20df61d489fe817f1b3c68d40878d2a28ac36985750ada192c5768f071785009e34a8bcf135e0de44b1884d14561b4c07f822d0ada192c57688b114f23c1c0dc8b0f009e009c05f408381fa0d143ea800d112a348434a842f068620241c8808310922f3c1bc818114561b4c039856d16f22bb2041c0fd07120e441a187b7086a221c0c0817b06fa020c224808702a20c3c25d879305b61a0c79e4435801a2a4444a43bb801a22540d4889d071f384c3f742af8b0e2a4a13ac31d1a4506a607e83450faa003444a8343101221e413a86c50d86351c28f81a911d2153c4438d5315f618c431a8899103e07f459b8ecf0c9a19ac33882311e662d8465d41a981fa0d143ea800d112a09d436286c31a8e0d0c40487ef071e171415788490352152c75a8d528353003444a80fd068a1f5413a86c50d86351c1a188090fde0e3c2e282af10920c740da851f110e38f466280f106e606a4320438f836a21e444c86311aa6152c1ba8886855f06d443c89af180a0abc40f89070c6a22646a9864d0a96166458442af836a21e41c782af11310e3e0da8c05179e147c43c86311aa60bec2a5887d0b26221c23a8434855f0d8460289af03fa19345818b09140203a47864275801a225407e834310120d143ea88790d520e3c4248379055e1b24676855d0fde221c0da837504ea207c4d789d0855f21e431b863d1132207c17d866908ea0aba006c00d113a1b6c1dd87ef039a156c36286c9136e0e3a1ddc0fd06862024006889d0db60eec40f861f11320d143ea88790c222124391c36103fa0de458182ae8c3f003444e86db0c3e1b143648637071d187e2ab8547071e33bc6a9461182c2003444e86db077603f41a186a91c8a36946a3854719fa18c46a94435935e1bbc37481411609003630887ef01fa0d0c4048585068a1f5443c84350e46) (ReplayFast.packedGroup 6 0x4140788cb509561ee428f86038db617ae722888e803f1e8c00980110012006c00f867f0d1631e42f58be70f6117ae021803f0776137200fccad003d119e2978a8488830e341ac43fd839200f401f87a304d70d1409840a584b202d412d401f813e025c050801f06261e943d18317062a19d433788350f62004c75c80a50012004400d826b1a521b541c08335110e1d4c1fe80f3004200ac47f84e114321ea42208cc087fb028404f8097024e012c01287a9095a138447f426b813e025c050801f06261e943d188350f62004c75c80a50012004400d8043007e15a42ba826b11fe124427084dd0f521a3c00683fd08ce06ac0da879114321e840f9887688cf0c5c18a866f00260024008812502560cd402580510da6196c3a943fd906a1ec405280970142027c13588ff09c21ea40218569007e124426e868f001a004c0048011003615d42b6801f06261e943d183111d72119c1fe851f143e0ea4220832e88cf00ac2208a1887fb0c5c18a866f0f56004c004801117f61bac38880f9036a164c23884670ea62e8445886570da509ae41a856900260024008801b0aea027c04b80a1003e0c4c3d287a3062e0c5433a866f06221ec475c80a50f56127c4f084fb0f2209ac0798c71065e0cac37881f306861e7c1fe8f330ea62e845ed86d287fb1eac2978b2308b61ee430b87b50d52217c724842c84d715d43d5826b09561e7c2c48e3f177a2c2200fc7a300260024008801b11ba1e7400f883d0f71007e00980090022237405284fb106a1ec4020801f107221343508b4f0186191c2b486030d0e120c33e83fd0cee17ac0064603807e2554327800c803f004c004801100363ae446e879d014a13ec00f88350f621eac18e86a911f6147c29685211ade2494301859108ea187c08183810675180e02085870cc619a44ac864b1a7e1edc301879e91f7004c004801100363ae446e879d014a13ec00f88350b1e164c23a8e390ad22bec18e87ab0ada15d457688fb01e60cbc6a181f306861e7c4568bc091f70f9c3d887ab007e09ac255879f090619c44aa88c5001923763d188350f62029427087a9003e237447d867f065d23ee24880130012004400d8043007e3ba246ec0130012004400d8eb9106a1ec405284e10f521244021803f11ba3ba2220c1f30022112448a844091bb07cc008868f001a11246e789790f6921de3cf844980aa2642220cdcf0f6905de02a8b0d1322110412d401f906a1ec40098eb9014a0024008801b012e010c01f81ab036a1e4400f811b023e1e8c47d84fb092211240bb854d0302287c0bd808d05c6145c53989d682ef06ac0098eb90012004400d81b50f22029427d8449106a1ec43d0879f0f52027c216894102ee21dc50c81f3161a096c16688dc82ef15843dc851f00260024008801b012e02340bb896d065e34140f9883913221e4a4b6c0091e6231e24a0c449013e025c00480110302287c0bd808d05c62c2c0af44498abe06042248a1e91f71e8c0098eb9003e047c08d80ff0012004400d81b1037220d43d880a500821eac1f384e10f3a2d2c135879f11f625043db89a10f6a35040fb88ad06a62804167825c92831eac4cf823504ba0b3c38687050ec20f642fa86710b622e4a47dc0410f56096c11a8ac50f6e35044d087b484d7010401e834304d60994136821b0c161ed4732800c84d700f4020834316961eac17888fb04d607cc10d87b5138e172c3348431076e2e7247dc60b11e6003247ac02d13f923be16d88f2803f004c75c8835014a0cec19e82d5003e13ec3d188dd8f621ea400480110026006c0da8791036206e40d587a10f3e08d40db47a18922025c0218041007a002401f801112120d0c6498d430656279c539401f8f56004c004801100363ae40dc81b105aa0d743a68373036a06ac41a87b1014a028404f809707ce13843ce883d0f72258c3d287a306da330c09e8b05003e049c0798d43115a0d0c3cf401f8f561c0c37a801f009222b200fc041007a1e7c02d89090686008c00f87a1072e0bc4156483580260024008801b1d72029425f883509f122fe08289f5067a0b5411a8456916f0d0c6a1475f87b61d7c11e489d8f563962443c1b91c8121a64bc802d0b9120d61f381050ae230ec3e284c906fe0e0433a866d067a2fdc2f786470f6e115c5d38d0d0c161e7a052c0130012004400d88691d7202940218683007e19e426c87b1106a028404f80970ae22f9c54e87a511fe1ab4603842c906b004c00480110d562f9c41c40a5906a02943d848358f46025c050809f110e23fc00988691d72041441a80090022006c2b88be718760e041bf88dd0b1a13243d28c7906e606d4241848b06b61e4425b85110abe10b430b8a78910f004c4348eb900120044443801a91331d2c1b4489593ea19bc3594835802621a475c80090022006c05287b1112a20d400980090022006c61d87b0912b147c009800900222acc44a483580260024008801b10d23ae405287b10a3e20d448888958f3a221e2b88a9c906b0dcc009800910d23ae405287b1020a147c04b8887112a20d444c81810d8e113c21686350119226604f801102b6330c3d1483580260024008801b10d23ae405287b1020a20d43dc489580260024008888e910f004c4348eb9014a1ec408281ab110e04a2447c9631071221e3d880130012004400d85710f8a)) (q (ReplayFast.packedGroup 6 0xf8a020c5e70c2500fe2f38690807b0e741cd83070695007e2938ed0802702f41fb400980121e8a008c6a70d89002601f87b1012e028404f826b11fe007c01e8013001200441598eb9020a01043dc86db0aa617aa020c03f0f62004c01e801f012e028404f826b11fe0acc75c810512c6007c04b80a1013e09ac47f80410aaa07342c28013007a0acc75c803f0f620414021817b02c21eac00487a518f228646a1808d081207cc1a183590f3e0dcc2bd89f518060cfc5ed889d0252233412f40418d2a002400880130f223d2404f809701421e9400f803d04d623fc1598eb9007e1ec402086b506ce1e0c4848b0b0f3e1ed4200816f0d65100608287ab10f6049c3b78f0882d705ac09442b383a20d147774043807e1ec404b80a1013e09ac47f801f008200f400980090022030c34a8a2b0f4a31e453186d10702191c021840906b202343c88a7b11f2056c4c78293083e124c484879f08020acc3468691174e100c1974401803e004c0d581d11d72041426484cd11a204a433a8055117d0ace323864f0f6e2e9c2dc861509d6167c20084b4811b028404b8013001215540e68a1903020acc543808c8813025c050809f11fe0044341851b0d56056c2168555039a23040c040438086010442b835b0d02181424e403f812e028404f826b11fe007c021803f002223ac24884df192a135433c856911f234743dc80c30f4a298c42b426b803e09ac3d880130012004420587910a120c7441f832f0f721a5420485690da2191c23f849d96a2003223fc1f3008601043478a750c0a1ed42d485ca8813102400480110026102c3c8801f04d61ec423f8eb90a120c7419583430f3e20fc3dc8695065e07cc07980eb00861eac01f84d509ca1ea42248cd50f6e1ed4347849d161613743238a370d06297c369450980260024008883901860de45a785690c8e1274598800c893b010c020803f109d102600480110026102c3c8801f04d61ec423f8eb90b0a028404f80970f562ed424e87a5081220fc1b987b914562d9c00f87b1008600fc2b484d509ca1ea42c287ab176a1b4c5c187850f121e343948509037a0d7409582d700963762284c785003e1ec4021803f0ad2135427287a90c8e2df43d5809100a2049c09580bb07ee0eac1d883af0eca2fec3da8655067221243db449d803e16143d58bb50f62010c01f8313179e258c42680c306f22d3c5c180ff0ad22df416b87850f12135438d835d09ca051c3d4835500a21874095876501760eac1fb44098816007c2c287ab176a002413587b10142027c04b8043008200fc3d28c790812135427287a9093a14243db868f09ba1a1c34186051a760d62284c01f0b0a1eac54b864f032a0dfc5c1878906ba11cc33144098816007c2c287ab176a002400880130f22073413587b10ad21b44323849d0f521394204839b06861e7c2848efb001914260218041007e24dc3478a0c88131394021803d007e1654204864f07521edc2568483126d1276205801f0b0a1eac5da86d10c8e09ac3d880430082193c3db8a751a5e1ed2205c01f04d61ec4009847f1d72027c04b80a108161e940048c7901e2127427287a911660cac197834303e61e7c5e489ab01fe01543d5817704b60fcc1d888ac893b0584021803f002213542b488f906560d0c3cf849d09b2120c34184ab06b6147c29e838d1c8a1ee224ec68f10ae00341b98a3088ff00f401f84e703a20d1409c440b84d61ec400f8043007e030c2b4840b09ce1352205c01f04d6030c5a787b10b0a010401e87ab002600240088eb901e22f3c20584e50f52213423f82d717061e0c3c4890906ba2f243cf447f86c203c42848bcf06261eac1bc8963169e030c4b3831901fe2e0c30e87870f0a1ba43b2853b1585102e021803f077613521fec44308fd09ae00f80090022004c135879107fa3ae42cb8a9d0ad2073425f849f012e102c1f384f70b3e11fc22181808817007c0048011002609ac3c883fd1d7204142cb859b0f721a5418d8a9d0aee1214265840b0cae12722cdc01300120044301449d820a028402180410f561a5424e8c030b361edc1ed85ff0eb6197c30b87648caf2a7427f8569001200440098791039a1ea42428105099616143d58be30db61ee429c86950af61274601837f0b361edc305879f0dca3a622cdc8cb066617b433b449d8f56192c3278b148817007c2cb801300120044135879107fa3ae454e8569039a1ea425f849f02f6060424e840b17c61b6c53e87b888f31d341b4440b80260024008879107fa3ae44e583a913b603cc57d87a9153a15a400f81cd093e025c021803d0816103423c859b011a24ac3cf81851a222c2c21687b5197a195c3dc459780260024008826b0f220ff475c801f008600f428f8ee70ab2272c1d4865b0ea61ea4205859708191d4e24f804300820f9c52283af0f6e1ed42df85ff0c461bf232dc01f04d6004c00480110f220ff475c851f1396156c3dc8485020a132c54e85850f56196c52283af07d61edc3da81290c12062c3cf86e51129196e1358013001200443c883fd1d7204143d4865b0f6a306c303879f1dee003232dc01f04d6004c00480110f220ff475c851f15f6156c3dc89db01e6195c3cf8d5f1dbd195e7878673062a0c4c4b08b370c3f1ba444c426b8c3e1e6c00f81d1007a00fc135461f890a007c00980090022) (ReplayFast.packedGroup 6 0x36041d484a9090e0cbc458831d108a19a42368acc88c326cc43e825904be08c40278ac51e1a0db413f82a484eb20c413a8321065e09d4067896d100a06cc3e887231106061c28f883110e607cc5db84610fd603c44e383b5076e2f244598ed1169a22b4783825888c320c45db81f304ea206c4b6880503661f443918883030e225c43985630a9e38044228d41160109d640d883119ca206c13a883108c21e06552801a88c3206c0c38897106211842b1854f1bbe02146b28d890d0a2bfc6804461803a25b440281b30fa21c8c441883110e61fac0788bc9159a286442242759c3220c20d9c831068a32bc0d9881b12762c5a0d9c97311261c8c441896d00b220120c3c87b0e46220c44b883112da20140d988931682359427e86a716da206c17d89730fa2061c3f582751226239c23041878cca192c334887301e22f240c387811261061e4398055030d25ce4188345195e244c230ce29003506ce44b883112da2014391888300b2206c43d8973130a1fac35386c509fa11844ce893b036632bc58b41b388c225b44028723110619343f587d11a8203c44398bbd161206cc4598e6f152526764418873068a0e343d387d1063a0d640788bbd04e22f244598e34930b09d44914973912e35946c48b5a88c325b44028723110619344188873076a17242e786730ce207cc0ff8af5095210cc3348deb05fe093c23087d084eb1a9c362838d04ea1e9a02cc1fd0b9e0ed402c487b8e46220c4b68805112e10bc43d86370c7a224c40d805985f619a40fe89c904b2097c59b85cf0c9a323433583b715ee11dc5b987730df21ba45a1805890f725b44028723112e20c43638d6f0d921a1419587a7868a34f2391c96d112e1c8c35488450d4a35fc3538d650d2619e434186810f4e37bc25d83bd06f218543b747a7912e1c8c4b688050d522f944224723906225b44028723046a2f94422831d065e07cc5518b8704b11c8e41887a7065e07cc39185a90142172c44947238e4620c444b87a706560e3419781f3130a1f444b6880510e6207c4458105177a258c422835906b607ac0f3813d133a19f44b980cf181e1fac43d88d101de268440d828b056a35fc36349a1820a0bec43e825f156204841c0857b032d25ce0f988971062006c01c8973043e12ec449881b0ac20bec4c7825f0cd2173c0c18e10933b079c41888971bca120c24a84cb00360f5410f8a3708051e9e4c287d112da20c434483110cfe0c7418f8321108a006c350837912e61dbc4fa86150f4e222a4c2c96d100a20c41a28caf195a23dc6a183310d121a2c18f88450072006c5f284b9044a2612391c96d100a20c444b86c50d86351c6bf854b0c4a18c46808d8911262ff43918345195e32b447b83310d160c7c01c822909722616746898189c60f84474c61503c91c8e44b883111d21b0c3628d7f0c6225b46a3854b1a0233f44228805112636243f588730e461f42087c3df021d25ce44b8831044a0f344c38d811afe359425d86370d0e178a4b8c4e10a3525b6418834311ce36e419849619afe12da4aac63119e1250e2778ea4836704ac09381b3140125064268963047a03fc5c4419b822606940cd839c927f21241ad4939857a1afc30549378542199245ac10512c504060808126851b166445a81c30e8908fe191828d047d24ae00a8287038e380a493c4830975207e248849d0d190026004881e8b3300242cc42af80120aba154c0090551248e0048f2a801b0024006490980123bc247fc0091b7923ee0048d5491d700247894039801200e245ac009116923960048c208dcb002437248e38012389a46ec00919b11ece00487b2919b00246cb411180120442037c00900dd22760048a469133002455448958012335a447c009182d21fe0048a2090ef002461247f980121fe2438c00912e51d160048744874300241d043a780120e9a213c009084d21be00489268853002421443a580120e9220ec0090839217e0048a1281970024065476380121d8a427c00912452126004887e81530024054413f86c204fa41fc3d9175920d65e48055157e049a3dcc24108011ede2ba8b730b1d1ed627084d28f6319e4342832906860d143c586d90f311eae17d86648f5321bc26c46d980121a841bc8313074a0e9c1d1884d12c6267c4fa822b01f6100c3ca84dd0c8e15a436c400d9ad600323d3cadf00191e964de800c8f473cbc00645e78bce3c823d0ced900191e7e49c800c8f372394006478791c600323b7cb5900191d4e6ed800c8e53339c00647099c120032372cd6d00191a4652a800c83cb0794006468f927e003232dca570019195e504800c8c2735d400643c187820032307ca6d0019182e438800c8c13255400646078bce352a103c20700191816525800c8c072a7c0064601965a00322ffc943001917f6648800c8bf71c2400642bd857a00322fccb29001917ae53a800c8bbf177c00645c1930200322dfc985001916e64ce800c8b3725c400645979342003228dc93700190916122800c8487090c0064241848200321efc3df001914262e0800c893b1a3c006447f8c120032216c60b0019102e303800c8813179c3d3424b8bce092a201c605001910062ff800c87cb17f400643e38c020032159c5fb001909ae2fc800c849316fc00640a18b72003204fc5e707c9025e2f38248811b179c30740438bce))) (q (q (ReplayFast.packedGroup 6 0x27764ee840b141a2f944074a0d8c9e1eaa4eec7fd1076204c17d89b306260de419d884d045a277412f49d185361ec410d895f0d52210440089d110c228265f2840a93a31ec410d895f10020894108879d195e1f341108817134307cc616429b8f62084410d85d512be1a9c35286a90d0a1a0435785db0072005c65784450d920a6c35ec395065517563d885d50d7a19e435386a50c6e005c00780190746182c3548cbf18451ec63d886a70d4a2be43408b390bc60efc41385dd07521aa441186790d06268423f87f5109a2d3c115864708060f541f083f107e623ac237805509ce1f024decb6516d6014e23783f107ee014c55d49b78db61b224d0c7b10d52208c349899d86f2181a4b6c0a3156d1ec634087b10c6e178c222890292c30e5414d47b18d4e1a9435480170032003c3d8817092bf1a9c35286830d0235644b086a50d4e356434189b50d4a1a9c0f9895f12da1a145aa8af9044232b45718c2d15ad257e4b686a50d4e356433c8681133a176c2f0895f0c6e1af44de8211002e0e8c4d0860a933b1a943538d590d0626744de89b713a21df44da801693a326744db86810d4a1a9c6ac85e30422209a4dec6a70d4a1a0c4da800e936f1a9c34186a508161a046ac85e3134226d62ae84ba934325b435386a516aa193c57c82210f562b8a4cec96d0d4e1a9431b8639002e00640078b5515c61df417d88df081525b635286a71ab21a0c3408961043637c42ae8bc492c312ec35e85e292bf1a9c35286810bb6178431b8639003235724adc81904622f5c5348ebd1025145624f8edd0309144e28985148bdb12140828677099617b419e49018436240200dc47b03a6006a486c3df09ca101a45ec21b19a5224e2498545096d222e27586e49107102c050895a8f6b0f7c3da487b8aae1b22439c219143521163b788318aa61b123f5c331097207a401c46118ffa18421bac1b506e90dee350837a831f1a840c740878a9a021a04fc4ef013d003623f800c839f0d240e7410f89d2043a3b7c4eb0edd16962778ce88b0b154c63e44f38b0a13ca27dc58509f513d62c284f48acf16142b345658b0a159227cc58509f112062c2848088fb161423e45818b0a160200dc5a50035167e2cf801a8b47168c00d45a18b42006a2d3c5a70035074e0e9801a838b071400d457f8afe006a2a4c5490035151e2a3801a8a8b151400d41d183a2006a26fc4df0035139e273801a89cb139400d44f189e2006a23dc47b003516562ca801a8aa3154400d45598ab2006a2abc557003515562aa801a8ab7156c00d44ed89da006a2a9c553003507360e6801a8db71b6c00d44eb89d6006a225c44b18511e0631b85fa8edf1a0c352896084f312741ef83e284a7085c3d241b3892212ea0c3c3790edd016602c891482bf0f0c277890c80b326441f58ad2803709e402c8299030e20c43c088450d362a940af81f3043e2edc2e7801b075212544af86b282bf061c418827900b21e04422869b0d5e0cbc19881b306421ad435983650a3e1fac40882530ef607041c8815f08562ab2432c3cd119220423c0c059106239d43c0851f030e0a6450c81f31dbe2eda3c0c86510621e0402c4865906209e402c8299143212540f98bb7109f057425d4805868a2d5a3e8c393066109e641880590fa2211442781870d2a220c4b6880506360a64439831d13ae224c5de86b514fa19341b485270e9a1cfc37682790c9638ca427c187013a220a3e8c059109e1f4441883451c31213e427887b0232016427d883106260de406189f50ad2222c6fc89d6909f25b4402887b10ca220c08c81870d360d34439889314fa147c0c281ab109d21ee08c8883030e25b44028873117a21ec44948bd910625b440283e717ca0c4c78785f9111521ee34d831b069a32e432686b30a3e06140d589df01d6129c75f484f9c7e27040758cd490370c1c45e477f9dc6213c0bd46dd851618cc163406f9376097402786ee80b320c44ce80591b720c844f140599036061c402805906ce01bc3f54059830e20c43bf87d1133a07cc40d82fb161a219402c88831e6a224c6d783c3092a21ec25d406f90621dfc3e88805133a07cc40d82fb161a016443989b304b2097c560804f158a04542e788931b5e033c0378f0d1089045621883b91e0a11da037c8050efe1f4440d82fb133a07cc12f804f04b208d4118822b10fa26cc586886500b2220c06788b902a22ac42cb88510306045202cc99d03e6061c418881b0efe1f444d0836306ce21143f589b500de201417d8059161a224c6d780cf04be0c6c560804f13763baa037c1870d5e0d0c36e806e80b3016440d49b58d2a061a4d0c1870d2a1ad40c3499d830e20c440d899d063a3bcc422499d865e20c24c2c647080525ce17d8adb161924c630689a8839f073c733491b81be04d244bc4ef0dc90b7616e82468eff20c41a2877f030e1ad434d8d4310891dfe418881b030e0d8c41488448c0b10b4302409f87861dfc6b9809e90f7147c35c47238b7a0e9a236c349144d11861e1891b096612ea13ac0a10d1906ce18f83210035061e391888312da201443981870a3e06cc3e8827505f611843f580f1179221f44d98afb095630e43718ba088c3061c44b85630a9e359430b816112da201413a82fb03661f4439188830a3e20c4439887d13662bec374873d0e9611840f981fd1126) (ReplayFast.packedGroup 6 0x11940138391111210bc0e38841137e1f345e7866905e226c40f98221042622144008181169a073416d8a6e85cb009c1c88889038e0b943f3808910821a6c359851f08a22cfc1d485db13620c0c183887f030a20022edc1f30442173c44242e5872222240e38f49108106760ce82e48723009c36186c90d4a1a9c3f085570ac61f9c226829b110a147c0e388410bb61f340da8b6b16ca164c6508a7913be2d341788a66804f071c4208027111218e431e8635110a1f8427e86a70d8a2eec28f85470fce176c3e681b50b2611d43bd8b4d07222c6c400477b979e2d9453c45db868a24ec5b04391979e26bc32681ff0e0a176c07486e2804f009c11081c710821a6c1898a1b10021ad41b287e70d662c541988bab0a3e06141c88aa50f3a1dec042813d057e09c45bf4b678d120c8418f89310f392d864028b5f995e1e725acce210fcd2c5e1ef8614804f22140e38841126a0d943f38b150f9a29f428f8b1706620d0c4008185004e073258bcb4f0c96030c27f81f3042638ac40080270a812c561a28deb03920aec1cf4b03883e10ac31f428d893a0f7c52641c7851a071c3f3428d96160a3458187cc851b0d1414641c796b234840e34b0396b229f449a853f0a6e14ac0b6816f16060dcc40d880107022ef4549845502552c0e4428b59126a29f40b7852b0a6e14fc34a8a2b0da6194c3258b15103620045e48b02962b2d641c28745162e2c541a1880096b30c744448b590d4e36945728bbb0a1e14442a387e706e621241af80ab056a262c1a283430f9a20040da8bbd180a395a5adc1c503a602a25acc8890d5222243618d470c6a1f8259fc089137d2cb611a8055089239b455e81fb05e60be43d84b29863a0d144738ec712261e72591c1cd07390b9617280a880d701ac1344b1b9ab620b258bc5990732074c42441c7838e0c743bf8ce31bbe1e7258ac6950da6192c5158bbd110a29f427f8b0916062c4e0558848961310dc2198e2b0b9219a41278ac696071934478876703260cec33983171cee172a580c5850d891dfe35681550efd2bfe35586ad0fc12b7e0f38038959b0d1409a4ac5868a373409d8d9514152afe28b8580913f124c2a2889e956f3514460817e95630a6c5a08e49002d2ab634a813d02a21fdc05fc31306f202fa554c46f04360894108832713ae07cc55487830fe6033c02a8b0d13462f4412d83f705fe05dc45681050056049a554c1f3185a0c9c4eb821b08de0f9c08c822504221e2c55689cf0b1a06d43ec8a7d10160a6c5548e490ac2153c00b84fb0c621b0c1c68c0f0ae21fdc401837909322392556c51f1552202c2978ef3123e20043fb87d91bda05443bf4aa985362aa45a08e491e72005a554c1f3019e2aa43ed87f3036a01545868c0517a2096c17f88ac955307cc5548c2d0fb12aa6237829b036a27bc4e7851f0d8e2d0431b85d90cd2005c17d898710012a8e18e86a91d6e2cd454fcd1906b51ed624e84910f692a3e1dc87598eb21d9a231c3a908c612a2543c757077129ee41687e10d560c74763832f04221e740a88c0f1d6e0cac28f838d0d8629f44444a758dd21bba3fec647056502ce05989dc80df1ff403741af8ffa06ba41ac7fd10690dd63fe8374804f1ff401349f18ffa27c2539c7fd1dfd29c63fe8f2894df1ff47834a6d8ffa3c32534c7fd1a0d04fe3fe813e94c71ff47964a5f8ffa2e3222dc7fd08b5295e3fe8ebe91631ff4458423b8ffa08ea379c7fd0de529563fe8e2294971ff45da436f8ffa0dba523c7fd189129163fe8b9c946f1ff4538429d8ffa0a72518c7fd18ed0c063fe8300944f1ff466e4a218ffa2c8a50fc7fd1975284e3fe8c4a915b1ff4456407b8ffa01ea504c7fd1801281e3fe8bf494031ff461548c58ffa23124efc7fd163527763fe8a6e86a71ff41a949d18ffa2dd24cec7fd174115063fe854092ef1ff45af48f18ffa23c220cc7fd08311b863fe86e08ddb1ff437647658ffa1d923b6c7fd0ed91c363fe870c86bb1ff41ae47058ffa1c1204ac7fd01291c0e3fe870292c31ff456247678ffa1d9a377c7fd0ddd257e3fe8b0892b71ff458948cf8ffa281a3d8c7fd1401176e3fe89de8bab1ff4467429b8baa176c14d86a90bf72f9441145d585361a9c3528af90bb60a6c2ea86a90cf21a0c217887b0bf6208c4138379135e258c5b58be7018603ec41785690ada137470684588c1721344b18be7045a25da2edc60b0bb5089e0058015044d176e2ea87b10d4e1a943548681002e00640b88b550072176c65f847e8c170a6c4ad86a90d26208c305899d08fd182e35488230baa21ec34986790d02176c1d48445077e209c23783f107aa2674305495b8fea0a6e2ea87b112be1a9c35286a90d5e086c4e8829b12b62d546e78caf0f7a21ec23789ef0fb2239c2b1896119d921ee36d887a92b70a6c3d88221042208940f986a912b6203c41c8caf185a1f0a4adc7fd13a20a6c3d88221042208940f989dd0f06033c65787bf00aa2c3412d831306f22f3c4fa82ff12b622b24eec29b0f6207cc34986790d020bec4ee80cf0ffa0c4c1bc82590daa0cec12f81931c452776108822503e60e8c5f282590e8708ac2018647169d1a8e2428b8f0d450a6e14d87b104361aa434989dd0fee1fec3a1840a93bb1ec43548211044a2774657883914121df24eec22103e627743e18a090f8d)) (q (ReplayFast.packedGroup 6 0xdfc1c082ab160225d2583cb0713162c561a283430f792c1e50d87f6887328b421c47cb963e163a39ac0a10bb90aae2b882ab08ae3bf45168c330873192c5768a790f96163429a8a36855715c40d78b06812b2c94001837f070215c408284c9099a221c336848b08ae2fdc04a8055162902562b88105099a000c19a833d164a13243368bf706fe0e0444380950e6a26743a4845709161abc1bc823d1ce2075c70a81af15da10e44ef836d05560c0219ac675066a1322594cb290679131e2b886710bd2131a594cd511ba117a633585e917ed2c9600185711ae20cdc6e44b1b964a29566a187c2914b01b4277813a8e0738743e646f59a861fdc6138a1a8163262c4254003987615c4452894d0dae259408581090cda1a7c34e8339098e0b5c2f78a790b1a02c438180951dfa291c37a8735086e0fdc52a8057000608f2058c5710dae259419c82d7163502be05780b10b212c7e05d858c9637023c4a68b010d3e1a7453c8668962b11bc64f8aed086e0fda583ca3718a514662b88519160315c46df4a0992762822565c34d030902ce09280b3024d2b2634a8a2b0da60cec32581930dda2b2254dc5390a4e0de44fa8bcf14562d3c5c1864b14f71bb43c44a0991ce2d5c3c848f3864235a241fc10502061bbc3d8875d107d22ae5fd8e85067203fc45544af81ea0edc2578dd6917b22b412d477b83fe2c1a12acd4104aa09640fb89530dd222f443686ef0ef62d2c08e8ba3067d1dee3348e430cc9095645e886d1a820bdc12a8b4d0ef6116c5a58edb10f229ba22dc11d0242116c19e833f0b1e065451848bd90da35045e886c104ba07dc17b88a98f6231cc382486d809e3c522b7c22d1a8225842b78417082a2d3412782510cca2f4409380eb164115be118822d0ef622b437881b11442163c71c856f11611dee24480eb171e2d2c43c88f08d832f4412f825b05ee0bfc11687b118de22b22acc68b06421ea227ac60d125113ce52285c8887b0ebc2e48d2f0b9e2f6433885af005203b425486f10a5214ec3b64435868e22f2208c5530d81098e207843d0819011e17f804704bd00ce382895b0e76141c56540278066098c01388170822222414d86c51a8e1b0c28f86310ef61f8427e88750fce26c43e681b5086a0d0c40082fb046a163c4798bdd032a0cfa21ac2630822222414d86c51a8e1b0c31887e10a2200cc21a8cc3197e210221acd4310820dcc59880328823098c01388170822200410d834313162822208c027102e0bec0198ef3046a10d4420403384c6009c019841109e613d444488170ab2152453d8a0889eb098c27a886110da306c400486d804e098c019841109e6222440b8ef310820c7459489730f9913d60138263102e13d440082fb163e009c40b82630066104427988890d2a13d440082fb08160584050860311023bcc35986650cd22104325846508662ca40e685a30a821f342b4848b153513ce0b0829b160110463f38027102e104448b8888882300cc208855704c60a6c208854719de1f82208c26307f70a6c362403384c6009c40b803310020fec44482fb1de621045948b4911510fee0198801004e205c17d84f304c60a6c3618b1b0142102c334866508ca191c4fb83fb082217641e3886c87f701141fd8c7b04bd27de20089f7081d299e14d8cee94133bcc42048a985f602843e689b305b619a4332846f08d6191c430876508161d6c30183db110221f450488a8806700cc13148758a9e1b12019c03310c213d61a1821b16ce0cb2019c21b014211fc2f083e708de2ae4019834310ea19a2279c26309e613d41ef84fb13630d143d1c913136113d605083e109ea102c1fc85e1042208945af44f384c6299c4008b1509ea1e8c2794b1584c6299c400821b0f4a028423f849d0566188c3004a6784c6009c40b82fb162a299c2748b1b947a218258ac263110213d45948be71081299e05084fb08162c7c30149b191ce38a43ce493190920d6242dc29b0d851e8e050821b068e24c43d18cd304821e723bdc5470aae1f82385c0ab0475176e2ab86c088a308041d985cc888708d4670443f84560f542014263910a098c420843f116e200221fc027102e0fbe17d81fd05ca2ef4334825f166e173c237846b08ea009433583b90eae287a131c26307232004181c3431c35098e442826306050c3e0a0814311610c0e01382e5102d07161a183990736071444e42e583fa0bec12f85cf0cd2323401283ef0229098e172834d004e0d1418187e7039237ac1cf839b05be026c187891904c604c2181c027102e387440082fb06c21a84189837915ea063c1a8814313bd0b9644287cd004e205c15ccb6516d61a84189837901862f9c4b18a97067215b407f89df05f60bf41ae80950e161cd4429823c850b0f84159428184420af20e3c36518d1067605082bd10b6178a060c2c9058203040ce4027872222240e388410d36009c35a83650fce0a0440082130686206c1838c31058206741cf4281838e21041c888890d361ad41b287e70d66147c01382e5135e0ae418181cd03920b6c29987cd179e1f9c0e487cd039a21fc14082c9058a087c10682850f3a05fc0a987e085031f9c039808516f223c421f82c105022eac3ce443f83e608845a6888486070e7c1a2818485730c0c43f81851bd60ae44df42e5872222240e388410d362d64172843f0886) (q (ReplayFast.packedGroup 6 0xd145f749018a2a0d0c60d881d1a7220262538d370b9d187e18983150c3d145652e892f0a2a2754406869512021efc5178a7d101e0da429c8527063a1d2c3a6892d0dda20742d68ca5129a2022480c515101a266c1a18deb1202086c0388dd3194928be1898a9b14f9214633288510cc527564068515143607cc4cc89009337073404e87da8e9f20343ed831d145e133c19746df83e62eca28ac7f3194e14bc29e87db13361efc0e68515069a1d3c62e8b9706d21d343a389d502062d74093833b00920c5418b86de93ab29c41ae8669191a02ec095474f994e14f429c801f08321d3c1a683691269266e3f98ca70a7a1f6c29785390a3e007c0e4899b103a34bc65c8ca50c9a204c250880d09e227543b388b1129a05ec09e80dd01f62b324eacb4d136b07cc6f5499b901a32bc2678dea929b19d418a83171e9a12b21a9c315133a0d4a492c6d10da60e042be4915853609d2096c49109c204b2142c6150509214605e8300909f1b6c41846e58b56193c4f585c907d2198a32ac4df1899179e40687db1432303c26745d781b628622e6c6830d4a1a9c47d89b515c5131e25b84c70979133e1088bec856710b426042578b7a13d20aec55509d62a02096c3df0a36295446a40db9a860c74043815d04ae036c10882250f0612540a88851156e04b42aa855f09f22b8c26789e881b7021c18e81f3103a036c2488979093a08bc571855f109d08be1248f0281b7095c06d881d103207cc56f84bb075225342e684ed0ce627d43df40db82ba0f8440c881d04ae204c18e81f30d0e120c33e8683092a225472e80db104223644bc8615124a0aca06dc99b0d2a28ac27686d30aee1efc323805504b608ac20185ab122a0f5c32a822f0cee132c06d8a2684af179c0ae8087063a086c10882250fe61e0c24a8151096e12e46c588511d6e27542eb8ead1b0e03ec685835f0c56358424e83e104ad179e0ae81f31b9a124440c881d15be12f41d482e3129a07340c0415d83e6057458088e318d60ea42f3849d0dca2062580c4e11032057433e81f30dca2b7c25d83a90786179a0aec15d11db13ac27081a7815e20620aec15d03e6238c40e81a7097a0ea448a41a795be206447685e682bb021c372881909c212441ef851b11aa05740d385810aa91b9656f815d015e13aa0aec1f30dca20740ae84bc929b383c4a64adf8ac215544cd8820950312dc55984bd092a2b7c1ac4a55834e1602516c29b0d861b142a7813f8c6239f203ccb6f0d6501d603c8075062604fa45fc4df129d1f16124862e8e6f19cc335835080c30184667413f863204fa2f6c06d09e204e2064c4bd19f60264064813311a603f408b44618c1a11822f4c495074914665d285631da5131e24a83c507491306284824104f100de01a80371a5500ce3ee80330f7604144b187df063a02bc26387db0a321fb449687d909821f9c2f487e300aa04a40c48adb0e6d17a63ec8ef71115130601987bb020a258c3ef831d0a321fb449687d9098e1f6c26087f115b600cc3dd8a9d0af61a5408280af0bda1f1451881290bd2097a3e2c37f17b6300a39bcb0d00aa0bcc17c861993ba04a22f6c0330f762a742bd8105015e27d42f68f0f06fe2c3474c85e985f2277228cc4c70fb600cc3dd810512c613043f887df015e29f426681fd166e2f7c5458e2b0ce213242bb85411bc23c3a266c31d13c61f62263c0330f7604144b184c10fe21a543ef82990d6a29f41b4874d16161fb40828e250b9638ac33885ad0dda15dc26444c38fda2c2c3ed44c180661eec08289630fbe02bc35486db1a8e1b0c36285470fca18d43188d43068633f2019c7dd006602bc1a281d10db60e6c1cf82df098209346a18331070e06946d384f1026913061a281df91ce1f6432e8e5f143501c62788a8080671fc449a86950fba02bc1a281d109860de41898963109a0d8c0618b4f16ca03ec085810909821f6c325867716ae077c01980ab026204d46ad84f100e1130e3ee88290fbd10e61db8a72839f073c42442ab845a16bc785833882af055c1ab425781421004159824719f1039e2ab854719de1f92057c57108722a740018379163e0aac04a8373189e25ac05780fb066e212c3f887d701ce37ac0e48b3f068a398c0f9813105e2095c4054439963e2cc404a800307020de42b884390986131c52a8105015e1f12263cd43108220ec19584ef0d1630f463c44c38ae2000c1bc8381012a2c7c598843919b6133405787c5145a0cdc58a8a7d0a66146457640af8ae2336c00183350d2a0aac598837f06f2131c3e580af160214cc2918737098619dc2f4861907b6221e3ae87668e6f132419e848d0bde0f6c3ad87610e921d9439b861d0d6a0da415381d7047a07ec37144cd8ae2041444384c7099910e6425831d1a86278c1a2880b0fae041444384cd066a22fa155cb1f16620254001837f07020de42b884390a6e212c18e832b068a0d0c3eb880b020a0aac4438f3688732c7c04a800306f215c42c781b50872336c42588290fad10e600183810ae20dfc3e5858f036a2cc421c84c78ae20cd41bf838108ae131c2f78b2896b3350c3fb4b3f868a35da598c095124215c462981ab08de000c1b98cf507392c9618288cc963f025441b869500060dfc1c08bf714fa148c2998aed1602277a155c0030ae208d426383351651025604a8b250006) (ReplayFast.packedGroup 6 0x350436d8ae11602147c2ad8afb0fb61b8c0788bc913392c064b18ad495c30cec1888adb95b62a2a4a6c6db0ff220741f388ed068607141b9894d14670cec1888ae1151525361a1811901f6041440c84e5093a0f7c28d85590932225419448ed8b56175c3f98343038a0dcc4bc85c903e600b4194831106760ce407f8ee090b71b6c43d86c90d86151c3528ae28ff31b6c4a6885a8baf35045508abf020a2a743678d6080c71efc01f8817034e0d14195896900c6175c39bc4f103a204ea2ebc7bf195e37ac72e84cf103a07cc2e58345065625a400e83111a86203c1bc8963031e1cdc06c860a834f32bc6f584cf103a07cc4e48812807f203447688130ff2175c410803f0a3e15843ed89990f7e17bc0d34999836a273a2f7c491068a138c5f78e16807f1fe440688ed1026175c410846f146600fc5a087bf0d4a207436380af0c4a20642488c590cc6127440f8de50622203c0c780c3109a12ec1d485ee8baf1ad4349869b101e23b440987f908de203458087bf19a21f6c2eb8a19103a07cc4cc4b0181c21f6c50e8829101d1fe64768813101a2c043fc8b1d8db6154c35286c496031d3c01f4ad38d4a190a19acbf9066a0cf2566c1b5180a2afe11a8aa115a6254c1ec875b11561b8c5fd82d903ee0cf4052883e92a330144af4079901a2a6c24f8079065d23b64768abf101a2b343fc88cf815e20642488c3d0f7e25443ed81b51942228c56f864f16021fcc77b88d7180a03fc4674b018cba0d0c5f54adf988204b2566c93513aa208255fc80d068a13bc553c32b15371a2c61e896894bb238c40e4a2f878613ac25e41b3897a06cc27c412d893a04b2507c0af13ab1b6c42245e798ca1ad22ebc161101a179c1b985d6913f13ac44f461b8c362fa24a6c13f0a8e0fea474cdf704b917360818e8f0aea065a1dcc3b90056009409544438ab61b120ccc3471149036e40b894b101a12dc33e84950922242444a8e5d1032207403c881307c2110c4744079902e036c03c88210ac231042e686c7097a12dc22383c5092a35140cc8dfc80f3205c40688e3103a07cc06d880f0d3601e42e740db901a0c7450c81f301b6238c1b9881d1502147c2b0894c92df0cbc507831f06420f143c1415d901a0734252881709d6155425e8c1f096e0ef41978dfd01b60dcc0ae40e1953603824a6cedf1041038651981c901c204ec2a6855f15c6347c40640e189c62a6c406894d1bd6239c1958855167e3974070824d12d925360e4880d1bd60d146a188e7065636ac0f480350f0524060d18abe90ab07241a28caf1bd604c4195803103d21e0a32ac817075e2f3c4b18105018621342f78b4e86671f6c1888313101a203c4f1832f0fe607cc06d80550666096a28ec1b117510b5651987bf1906337c08283a90a3900fe16a8643104228cc3df803f103a11bc16d8a3d0cc60b4432a87f300aa193417f8bd107ee1c3438283b3075a1db43718b4d049e254a32ac643104200fc40e82d514660f9c1a188dd1a7212dc25d853309f20ea425f894c891719741a18a1b11ce00e216ac643104228cc3df803f103a127c42a86550ce619c42d585ad18ae0b5445f881885ab04144fa848b067a13240ca890105aa10cc715843707ee014470f89278e661bba32ac855101a190c4108a330f7e00fc40e849f0b9617240f983a9075a195440c81050916240434b892713aa19da245c699091638c43594901820a1a54359877f0a81215632187f9926a20823d6ca270b911dfe0b7816d0249190e406864315aa1eb4321880f063a00fc35486c707ce1244212c4bb10ba1094197464394661efc01f881d093e0f9c1898bcf116a206424886a1109a258c5a780c311d603fc26f85ef07660eb432588548bdf0b5c4b78b1d07ee0fc402885ef157517462de83230d1900fe01f8a5c8a3b06cc40c403f94661efc6ac85d110421a5428e8493079a0f241f386430efe00fc3278b51169e15a44078aa71a2223843ed885f09be06d429b89ce8eff19fc24e8819020a258c40786950d6a29f40ac87830b821fcc4d5816f0efe1f6a2e8c51d14660fec2e8849d0f5b28bc40c45d189260f9c01f8c5909be15fc3d688e110bd147624983cd075228cc3df851d0ff2208414d868d0ba21b1a3fcca330f7e0ea41e684930a3a1a54480880f1d5a1a3405085bd0ff22d4c553490194661efc189837912c6030c4fa80fb0ad2206426b84dd1202137a28ec3110d0a21c428e880e92d30c7c72a451d86f227d440c86a10676213436986d501f60b5c2b4851d09ba04f41ea8b7f12d20fcc0ee804b0f6128ce07e8819146602bc2764a9b868a203252ec8110976125452e4a339466307c46984b714bb203452bc909065d28ce40e8a3309da12f41d485cf09da307c0f9832f101928ce07e81a6945f02bc36d47fd8ba617443fe8662929b318c2e4846f0a462f642d583f10ece1d741ee490187aa33fa3a7c5510a8a2b8a2e3cc0715c514562518676894b2034252881d12021fcc28a8bef068a1efc0788a7d0fb6127c28f852f039a1d3c0c244a592021fcc28a8a2f03e600a40fb8a57094e12941da85c714661ba419883450f7e03c452e894d0ced297634b86990ecd295e28a8a2f005207cc65184a90a72295c519c0eb1bd61efa517c5cf0a2a129c76f49d586220cba010c0210052096a4cdc3171465253630f86b6925f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c12683450626039402e896d133e12741ef813f05ba100c3b182e11b0a04ea09fc68104921b0c6a3864081bf017400486a901061abc02e84bf07ce00fc3f9826307f61b0c09f80df0519098e354880d0d86351c1398cfc81cb0394041806300ba0b9c131400985522c9400442e7853a0dcc3618d4715c6159c31381d106f20e6c1ce880f06921c741ab896d01c6263a14ec6a906f2203a131c05d06f22b52072c05d04c60fec0724263851a0e041bf864f1df62142072c2730d91020e02e8063101a01e632a87bf068a07246ce885480c701e40318a9b1019018e3ed805d007e018c40783651042203465688cf1089018e03186ad0d56171a031c49100ba203461e8cad00c60d6c1af893f06e603940e9847b0036169c3a78d310c5a1e0c34684d10105039646788210d2a2a5c056c12d051a253a031c491187a018c056878311ce0d0c471822912dd02b602e8491195a238428d801511f2006c26a884907aa07140724063892232b4470851b0f7e1f6c25f83e7154e0d0c3f98acd14b901760318921015a01743f9880d04c61efc46788171df6023c2fc881d04aa08ac2b7859b01f63432131cdeb195e1fcc1a284cf103a35ec24e83df03ca1a24195405d80ba203c65f805d101e1a84056849d030e258c343859480bb02b403189210d520a7424e83df09822b7c131878300ba087449c426387be127424c81590a362954269405d80c6017426083df093a1e0c3d483c100ca1a1c345840f1bf609e430184811d8a110465b405d89820f7c24e8657021e01b41a487830072098c207805d09010a760cf864f049a0a72056c0ad049a1834216881d0c9e16ac453819f070221420cfc64f152e19bc628833b15d61b5a056c06312421abc25f83e7007e1fcc06f80ad0186258c2b480fb0c1d02b640780ad071a203c6a1880c81bf2f941b5874b0eba0f6426d40ad80c6248435483df015a0c7440640ad86b20d6c4808463012318ac1734063897e1b6c410869500c6024424e83df085a102c3f9881d14fa02b4323819f018628ac407837308c611b420186810d0e1a241ad851b01be057447c446d845607ac23683110d160cf42cac0fb0a3511b61ab83590d06146c06f815d1325118e24e84d319d61a1c341840303d60d620cfc4bf0d2a29f405683df093a00fc2b484ff0d9e23545848817159214f465c83170c3d02b636886d30cca065427f8a710f122492048c64f1df2116a031c06301221b6c4108463015a135407d8ef701f619e433f864f0fe633241b98379101e232c1ad822b033e238444e846c88c719fc1ea84db0fe627ac40e892d1019018e04886db1042018c1ea84db08b7193c664829d8702044e1bf885081cb136c3f9406381221b6c41080ad11aa018a056c6db10421a545a940918db6208401f849d07be20340ae87db06ca203c18e809104f2180c3008ec50c5210ac1af8e0301ca037c28d409187be12742d486870142134c40e859518aa243203fc24308d900fe01f880c80c7129440b403f807e205c031807d894a2082031c03f102e018c42d846300fa14b4290807f011e2bb430885870cc5023e0d883810b9901fe0dc84750b2211d40dc808f012214842968c8d12b2198c549812b0d9e129c379407d80fe118c01f881700c6216c056811915f601f438087db101e0c746b78aa3027a23840a8890116ee044c11cc1b91da9044e57d823901e6044a11cc0af103234bc76d84b1095621e440983b7090619c457686090be608e414e407f88c600fc40b806310b602b428f8afb0e02203c03e87db0a9e01fa03ec99900f901fe18e86bb0d7e147c2e280af103204642b18ae3051e0abc05580990b0201fc22d8aa10fe60d0c4f2445b863a2bec24e82491bca23cc24184a909560edc089c32f03e639743608bbd0ade116a03fc31d051e0abc04c887f0c8e193c24e82491bca18bc47984830522044c2548d430f06374c1c9805f00fe180c307840501991c0618983790d422d945e7884d06a20d3c5a780c30a0e18740ee8a7913de164c0dc895a88c700fc40b806310b620741ba829b0fb6392438086c70a3e153c57185bb08c6203c18983790d420d3c5a7827115b1118e2dd829b10b602bc40c8817063a0a3c49682af0fe602ac5de8899093a23cc23184cf1b01226677b864f0206235c38286710b6631c42554701807e018c42d80ad015e205c1ba87db103a0a6c40c86bf027e125c0b9880f02aa2a8a0b9c31306f21a841a88b45018502b601f806310b6205c32a87db06ea00fc40b806310b619543ed80f111320f9c03ec531036a03c448283b5076e04ac0b98afb13c202b403e86710e02172c37c86e903ee016a44cc5c51ba6241232ac85b102e28b440e86550a3e153c2b18ae315f622644098dd3138a273c2378e80913328b440e86a50d86189431183e713f6253444c87f31a8219346868ae10dc6267244cc34311320dcc51949fb945a20742eb89791abe1fca4a6c1051032040c24e83df0c06100c216822b04aa1fca32aca2d103a216c3628ad50d0619e434983790caa02bc54b881310322c0406183df13f5216e40b86db0ff2207442d8813139207cc21e87db065e156c476c6850d89216e42d87f9103a1b6c40b83e711da253459480fb020a206427283df09aa146c13985690d061b146a3855b018633f44074b298ff220744a687f30c9a) (ReplayFast.packedGroup 6 0x124407042af89be235214ec7cd09be1f3a147c5050a021632146c56d187d099629084a884c7202c40187bd0fb2364440041b385b2392a070c4df11d5035e1b086a119560c64187403f81c200fc01b81b304c6035c413426390ce1584413805d07de1fea0d9c0e10366275212bc2fd12e9090e34186a50d4e23ec25d41d78416095a0d9c0e10366285c07241b381c2158401b80d7142a0174057888d07de200a0d3c0af0f9d046e364868310b9038601f80370226046c44280e107de200208dc86101c2046a0aec64f07b21d844ac8665017a11ac38683811425046e36d811b0c8e193c20580a10c06054e057888082371eac400403f806e00fc070880102262c9c36d4113804e20b2070c303105900fe01f80e11b22044c06b80e482270f9c6c88561137e0b8c4088cad01cb02bc41740e1807e158401b80e10536035c743846f0cd2316433182fb0142191c3fa847f14fe2c7c4178787103e08ac438884d1045035e14d88d90ac22d047248b3d01ae35146ac85d902a60cbc18f87b281c303842b080e50fa60fbc3de40e5815e023c2378c590cc619a432982fb05fa200c55d849118be0fc2070c46f07ce158402e87c11066316433482f101c203941d482e307ee173c02281f3030221fc1ca80de81cb15840d940e18ac201746ab82b910450176245805c81bf090c13240d78ac22cf45a0898709762ac400c83a480fb1aa414d884680f31a840c3405d8976204424a8895065d01662398668807f158436d884f0d061a94353803f0032005c00787b2807f158442e86c8806f01744098059006e00fc2ad8079102e2b4c4274079806e016401f86db00fa127c32a880c807f0174409807d023200dc357805902c200fc40683710e961d7406b84fb01ca20642378079103a2fbc1a187f30a863bec1ee407980ba204c03e803700b2035c40b846f0d5e058401f83710e920ebc03c83f700a2267206bc0370d5e01640b0803f06e21d24406807d00ba204c2b080b70fe6035c02a82d51339036e36d8b2280fb1efc02e805901c2205c0d3880c80f3017406b8817023213ec01b86af00b2058401f880d06e201e4072874b10321d7403e819f07b9035e01b805902c2017440985610c861a945a080af0d8e206423786230c4a023c19986630cd2316419c82d7093a08ac1f284030c2a0f541268c5b060100de01b88208173014418040838d560c8c64d403780b2017440984a5102e03843df8161101a02dc3f980550666020c06b81cd0aaa060401b8969065e07cc06d8b0d09be20640828c85025202e44ee40d7894a205c40680df00ba204c252881700b202dc3f980e10f7e01545e8808302c20ccc23783f70056044c40e83ad147a0b6c331864d05fe23c459080d70c35044e02e8813094a205c02c80e10f7e2fbc554832f143225a4407869b10c9037e02c80e10f7e0174409803f101a02dc3f9805517a2020c0b08b0f024e0414382874906d211bc4d1879307ee05dc02083a9005a07cc3d8832f03ee1a242f0881c8107016405b87f301c21efc02e8813135e08c44078e25176501663ed805d1026016440b84a5104220340d387bf10b614c44cc40598fb6020c41080df0fe601643df805d102600fc0898643163a06d44cc816f1381044e02e88130a3e26642a9405980ba204c3f9880d195a0d146f588f70bde1a245f781f307c2207430a805903c9037e05b880c8107203404180b70fe5020e01f880d06ca203c18e8cad0f7e0174409808301be234407d8105065e20640f9849109be217c22484b91b9a15fc24e8ead1b0d037e01f805d102620341b2880f063a32b43df80df138205b453e40df80aa03bc0b4832f025207cc4b08bb2810701544e18bd119a203a40778471065e22b436f405d80ba206405780df1042020c407805d103200fc406815d063a1f6c65687bf020a1dfc53e40df901a017440c80df068a1efc50780e5815e216a06fc05d10320cc419589690062037c3df80af0e6d037e6a1880f00ba22d440c40b7849a0d0c7348a1a80c722b419e405d87ce00fc25f805d09ca138427488170f7e1294410880d00c6058432a83710e961d741ec807d103a306c02e84e509c2205c27487bf00c61294410880d0caa0f9c25f803f02c20dc43a5875d07b201f440e87f309b617e203ec4a51042023c01f816106e21d243a6874b101a27ac24e807d01d603cc37480b70c3e0cec19c811b03ae2ebc71c8b4d0dd902de1b98379133a203c05586a9063a350c1578d23072a0a3c28c407d96963b6c376836f1692192c53881130da5018e02e84e90f7e138440b84e5097e0f9c3ed853101e206d41ba808f024a04ac4f089050b1e164c07d8025090619d42b480b70c122afc2ea837f04750176031881700ba01f2041c03f06ca05743ed405d80c6205c02e80830fb6037c3df80f101ca120c3418c610d89039614680e50d260a7454b40e580c6205c02e80830fb6037c3df80e5051a16ac2e581f304c61fcc40688170fb603c41a1885b0d8a351c19481b50ace19fc092850b14710a3613187f301be20341ef849d06861564195426380c6205c04187db01be1efc07280f107ce175c406885b036a278409284830b29039640e83750ff1037e06f880f101a32bc6f58e5d099e0d1402e80e5073e0e6446682e905da2f9424e83df027e100a072c0df101e20346578deb1cba)) (q (ReplayFast.packedGroup 6 0x19ac55087d303361f3c4f88109098a1f1c0dd87cd0a5e12ac546858f0f9600846bc86e90e4906ee1e181bb092a32c425d41bb8786315c28f84bb1022295a0cdc1670fae235c33982350bee16c42d9867115421f4c25f819b0376124462b851f0a4614cc3b28713097604341e680cf0f3207be18f8d2c83771f3427d852f09560f9c010899b1825066e0b387d7188a15a466d41678c9e059a0c3c7ab006d059e11a8c8911ae16c4465819105d60a341bf8470812302541758091030e059c31b8445034e06ec2d48689014224b40cd41bb8bc623cc1088189844a1e620b3c167030e02541758d8f0c6216ec0d388f303121244346831f0f3208944ab418982ce061c6c781890f860de435080950b760bac0d388f3152e06ec345831f0f32173427d88e48377059c0c38d8f05d602542dd81a711e6295c3464189812a061c2dd82eb034e23cc18e8a571bc902460b380950d8e02443e986311e01059e04a82eb02ce02443e981a7092e06243e1831d1bca24b413a85a903372a543de418985d6069c21586a106f2062454b80a108160f7c3004189892e107c17587c708de2564050827509360c7c3cc8b3d0f9a13ec3d483d5169e2d945b583f107ea192c1d58c8d0375059e04a82eb0a9614340b387c3053e1f4c3508379034e2a5c050827509360c7c3cc85cd09f623aa0b3c5110a1a152c2158095063a143c6f2835f070607bc149818902ce061a0c4c31d071a2cbc0c3c7d3012302442ec416785d602546a386c514ce12946c7851102ce193c5a789590f8608cc18e8b35160d059e17581a7012a1b146a38a671b1e143428580a104ea126c18f87990b9a1f1c27d846f09ae33d40cd40958cf2061a048c3e7012a0bac04881a70f7a12742168187053e1f0c155818902cd0aae1ef849d06e60e0c15586870492197c200822b067e0ce407d89f912c90aae1ef849d07c6180c11586471bfd059e1ef849d06b60d6447089010c121a1c301862b0c01024612682eb034e12741ef8187053e1f0c26887cd02ce06241ad835911c224040f586090d0e02442014189863a1f020b3cbbd06e62124055818908d62c241da8edb1c72165421d8167146d06267168bbd08b215d474781890daa1b5c4b281970cd619b434e82ab020e375c458409585d602540aec5ab13d6229c0ae45d985d61f1c62c82eb0f8e11bc04a85c50c3609345de86150bb215d40c485908bb311bc2ec8425082a2a4a212c46f084a17ce23787d48bb3104c20b828d0376191c5088f1707aa08ac200429f85d602543508379053e17643e38a971c5a186c5b58b6508de26f41d68a928bb30bac0d384e115be1f045f282a38be61ef214fc29f006e0de435082eb034e02543e68a9701862d945b586d31c5a15a43258a790f820a8c2ec8aef0c1117663e687c709f60ebc58c84d285470de435086d30c8e2a5c0d3868705461f1c1d789bd1ab61ef2151c6a10bae180c21687bc853f0bac30f87cd06f2176414f852d076a11ac21d82a30b9d0a7e1bc85d90a5a0ed4235843b07360a7c2e7461f893e0fbc30dc7bd0f8217ce1a188e71c9e286a0c3c187006e1aa43e1837915ae10bc17585d996ca2dac716845905fa277a0c3c1870f7a1a142ec8c370f81176658a87c0830f17640c387c68bb30bac0d386a90f861a4c34085d786f22f941ef835d909a1b4c1158984830f0a6c35487c30d261a041ae8be5030d0d761f3824d0c2906ee237835d162223c43938c53193a06ea212cabb0e1a311c3b642eb8db61f042ec82eb0f9a20c42a9876f0d0a1a0c21286c885d71b6c2ec87d305d61f3c30d85d70d8a391434086790f8621345a789c912f208ac32387c707be100a2ebc6db0bb21f4c2ab855b0bae2b5c3dd8d010d8610f401b86230c4a25e43e3849d07be180c201842d04563b3c3de42eb8c360baa21cc3130ced0bae24286db0bb21f4c5a682eb139217cc3628e450d261f0c42989790872173a2f9c6db0bb21f4c4e482eb169a147c4e583b70be5186e36d87c10bb21f4c0f98331065e2c5434281fd0d8a00dc68085d68be725e42e585af14e517c62bf85a08bdf0bf402c45d987f6299c2ebc5470aae363a110c221006d1736112840b1351171e1da8a430635169e49d803688db2db401b42d18cd20b4433142178c1a085c37f42338c9e11bc23a846b051a169c6e486d70da208cc335866d0d3a291c2f8876508da30422d3c64f08de11d423585710aea23142d88b1118123c620abc38502ad166e27381d109222b122cac57507022f747478189032d146e124849d0c4614662018b1707c914262ba8a110e1914162a38d8c8a0304146388dca89b7152424044d189c22b7a140c281006d083e1078036899f006400780170745130628483a6894b0a6c483448b842e00da241c9490495120624085571d991206532855b0fc911c653c866288db15cc6e0400d801a1fd2231cd41063614f429388b101d62d7405944418a661aca05ac46f0eca23c43ad83dd07ea02d451e43c1803e29ec5c1439b86260de44b343999a521f2c382436f9b3200da1b5c381133a22b4636433381e603ac522430f88ca168a181c23511ae232c2d987b085cf076410142e18eba1bba16ec0eb116106961d085e081370e6c1cf809b034a0b7c05442d5868a074436d839a83bf0d0c12681de857309343ee865d0686239c72f833081c3) (ReplayFast.packedGroup 6 0x39c15c87d90fda1a84357880f0d8a1b0c2a38481098a09240fe89c90fc600cc3f4849d0bad039e14d80e707f51426350880f06f20c4c01987e9093a203457a83390676030c5a38e2d169e045c11580fb0ad2191c28487ed084a1f8c30486870bad142612687e9101e17e42f587e307aa14244de83ab0ed9206e3f88e450d86351c2a3848114ce3ad240cc64f126e25e240bc913195e38a43c848138fb202dc3ee480f853a203615c87d8900b08cc4ac476f8ede12e23ffc3430c5104060748100837b083c0de47f98e161a2431a47f3864218d23bdcabf046a1dea3edc0e90249120e0a3871b0e0909b6241826c8f970c4c5ee8bcc81db122407684aa8f7f0d143d1c6fb0f2731e4195478984420c2c2f14743884e10a420e878907460e9c1a28d4302e22f94195867f0e8621323c4cb551cba231a3c3c50b11ce1bfc3c7478390221d3c25d4777843e32a23b7c21f041a17a23b1c6830dbe1b5c2f4474f8a161d3c19747578642087c3d9474f843e17a23a2c21f0f1d1b0635286c08337083401c4037833600da10bc217006d0186030803685333a0c01b4273853209ca01fc299007d04fe14c813e8e4f33dc01b472585322ada390ce2f006d1c5e50480368e17366c01b40c1818200da384c29912d91b7636e80368e03377c01b46ff96ae00da37dc805006d1b7e73a80368daf24ac01b46d1903600da113c299044d094e12980368cb7196c01b45df8bbe00da103c207006d021e14c80868d83340401b468f8d1e00da01ec03d006d16662cc80368d7f248c01b46bb853222e2336c8ff006d0a5614c82948caf2cec01b441b883600da32ace37006d191668280368c871c2401b46419b5a00da31ecd4d006d18ee49e80368c732c2c01b463593ae00da144c289006d18ce54480368c5b0a6459a415985320562314cc37006d189e14c8c0c8c3f21dc01b45d9981600da2e6c945006d16ce55780368b631d1401b454b95ca00da286c9a5006d142e55280368103020401b42b7856e00da145c28b006d0aee15d8036898b18d401b44a58c6600da24dc2990c890ad615a803688bf0a643204085810a00da143c287006d0c1e183803684530a64114429385320a4a163c2c7006d0b0e1618036858b0b1401b4089811200da224c63b006d110e31e803685830b0401b42c9859200da185c639006d085610a8036841b083401b421f843e00da111c223006d084e109803685f30c2c01b42f38db6110a16cc6a906b107d60278bca814b08d44a9800105e607d412d80a517b6012441f8d61067a2fec22441f5846a254c0fd81f50dc61d6c16c8ac7067e17d408283d885b307d411a895303f61b8c16c8449067a040c3d882f900dd11263ad86730bea0f643678a9c85e708d402a8449165a39b455e81fb1ac20be417986e9170a1bba209c0eb14450fb64a3803687d70dcc385884887332374562430389ce1682170ca151d5d0afe42483968507129401b41c38692028c0e1811082c70a0c01b4145857e00da069c49d021e0f7c036842d056625f4437402b890e15b434f84130da2194c5bb87b707322d2c1328c9f0f96163c37787570e3600ac0b180d30dd22e6c0a2429d8c9e000208bc69d0e41026655a8117013224fa0ddc3450f4632bc48981bb079a0e820cdc34516ae2a9465787ae81b7121c70287190ed9000606d819b0002139c77d42058ce616cc60a4191912222343ff829b0db61b0a000c19b01b6046411a8c891542235c2fb88cb0ce619c40c880010cca29c438b829d07ae223408680d104090a7664482351196064414e85f70cca0bdc386876107b213146e4429d85fe117a102c3ed07d62b042568037110213b44178345111d000606d823502323224465819111ae16cc3398aa104b6097417d82ff14e20bdc37787170e5a0a74086800104090a7611a85f71196235c33584c50da106f6555803683770d1450589090971066e6448235119606442fb80db023202bc0cd82cf05fe1c343b0830907b1066e512866707b211d43b086fb11d1061e31c818682cf2a844198aa101b62f94414884681b7059c06d8235020a232a06dc167046a21b406d824d0336235c46583e700aa39b422485a90b62040c596804105ee07cc01b8303003a00b41fb84691572178471b8eb111e1066e11a886d12a6235c2fb88cb0b66066c1ec810305ee0b8206dc167037608d406d89531196235c2fb886d020a040c2d9819b05ee1bbc181875d00920f6447a825a81b72a8444d88d7046a17dc2d98673046a254c19e8105033608d4339833d158e0dcc2d986db05e20bdc17f87b101b60e743f681ab180906ee0b382350376254c46b88cb0bee21b42d981050206066c17b8a710dde1ec4393875d009200841ec825b138200b44fe81bd02da315a0ddc99711ad066e7368b811825059e3e0823502ce1f5c55088d70ce619ac4cf833d0bee06440cd81bb09361f1c1eb87cf053a236c622449b87ce315c3318665086602f4167844588ee0aae3868776837719cc4cf8235067a06442d885b30ce20aac0dd87c6855708d41eb82ab095600844cd8c1485570f5c4cf8235067a064429385390eca1b84389872b021a000406884ad07d6264412e8205059e0be447841bb8ce60cf41f38c570a4e14e43b2875b07b204244588a6f1701066e0b387d711ae19cc4cf8235067a06442fb85b30ce2))) (q (q (ReplayFast.packedGroup 6 0xfe65de89de864f0d24182839685af058426d42b58d66147c35a8f4906ce1fdc3fa8289863a0a220a3c3130afa1e1438d8765028e18745bf429590161ef434a8295100e0ad4057808f10060cbc33f868b06420c7c18e878b0fee007450e8ef312c60de45a780c3109a00cc07d8e2d0ad20b5c04284d709ba0c9c24f83f909f60ffc01d432787aa258c07f8803100213843fd804318b62504386848f10a50ad60f986951522200405788030922320214ac2b50bf20c9c10882211b9e089448f80331de61fdc0a885f3052a2a0a2f9cef30fee247c01980af100612640ac81510d2a23cc35580170be6157c39245f98d2a0cbc0f783210f1621942f943f9815e200c4b180c301f615a426b84dd07f213ea15ac67f065e08846e7891f006602bc401849d1de62ab43fb82b510ad17ce54888008be312442708d028a0b02bc40141c9839200ca09ac6c1026a141436245d7860e0e7a0d9c1b3032a21422cec5e9096d161e64685d48b0b1754093446d853611b22aac44310f513e62a385f089030f0c4a184951831114e274849d090110462aa803287f727f436d43098a3e1e0a15cc1cd00650a2619784530f0504d62ab87208137321c17581d1068a13c404d813483bf1f5c4488eb3109503661a483450fe902f61b28932806702f43f387dd01b21fb415c871703be0d143ec87bb1af600cc5de87e906121fc4144808f09a21f8c1f2c9a308de1f5455d4309817a1f9c3ee82b90e2e00cc3f481df0fb20d143dd8a7d0a3e22fc5de82db011e14cc4ef8a9305fe161c30842b981b21fb405e87dd03be0fbc3ec4289817a1f9c42786db0b0a39ec22186c8837b0f14408418b87522c643fe40d983161f7c0de87f1017a1f9c06c859d05120a6c42786c70c6e1f945b58b6509fa203413ac2fb13bd062e0de87f1017a1f9c06c859d0536213c0c587d900661fa42e187e318b20fea0c5c0bd0fce03640de87f10536167436386370fca124c14487ab0c9e0ae413a8b3d10e1036614481bd0fe202f43f384110c5603643f183c312aa36043ec81f305f60f9412c40d9882209c405e87e7037a1fc414d8631059e0a24184818b0fbe2d0428f8e1516d61a84327880d01860c4c4b1884d16fe08b417d89bd0ada03643738b951215062e05e87e7037a1fc414d863106120b3c5a0851f1c2a194c32789cf193e1fa40c583fb0bae1f62208c1bd0fe20a6c31885bb0c5e191c20883090fc510462dd81bd0fe20a6c318862f0c8e02f43f38955110600043ec4309817a1f9c18482cf8db61042144c1bd0fe20a0c14483930e2e1f72144c1bd0fe20c2c05e87e7053611b46be85bb0e160a243c887f30fb90ad61b98cc8837b06f415a86951992193c5a88665032a0b3c14e8850856b06f477987df0fba294450687d8837b1a5405080bd0fce06f43ee84f9103e0ad227cc0bd0fce0c7c19084f8837b1f7434281bd017a1f9c44589d9195a1f8c3ec87bb12e618d227cc8650f2106f60de85f914321f720dec1bd0fc617cc35780bd0fce1f7c34d86970892129435986b50fca147c791846f147a124c38b82d1068a0d0c3dd87d900aa2f3c4d182ff17ca27f455d83a9097e13e425a46978bf206f43f185f3017a1f9c34b87dd0e2e1fcc3fc83450f221eec1be8a768d2f17cc409460194ee0a1c1918ead12620be416045f98be617e20dec5f3017a1f9c1e181bd1a4212ea0dec0bd0fce1a1c2498495037a1e443858449094a1f922fcc2210fb917ce49a83630fbe1f7418e8a51195a1f643dd82fb15820b6c3328a3d08d61f8c32382fb017a1f9c1f2825912a607cc53186490b7d0f9611582350572028420583e48a130c7c6a744c389261d8a10bc49112e1039e1838216817b039c05e87df0a121fc434a831b00660c4c1bc8ac90a4e29f205ec5f301ce1f743f8834d09861a5418d893515221acc1b485270e9a1dd43768bd90c962d241d78663017a11da2f9c03301ce1fc453e85270d2a0c6c49a85f91de61f743ef831d0be60a8417d82fd0fb224b43f689771516267456445f380661fa407387f10be629f430085f91de61f743ef831d101e1994334864b0ca6119423187d9125a1fb42b388090fc6329427283df085a2922231c5270d2a0c6c3b3887d08c626ea300c5f901ce1fc43ee85f3101e0d0c3ec82fb10fa19944d9869514fa00cc5de864b0636149c458876708c70c5c5cf80ff1592118c3b545f981ce1fc477987dd0be61f7c18e852f15220b6c6538afb0d2e03cc2fc83430fb20bec560887d08d622c22fcc32b0fb917ce3dd80e70fe23bcc3ef87dd0d2a2a441a2881703a21fb42b387e309e217cc038813b0fb2011457e45f38fba0d142b7c1f31315159e69b89c8890310b403682b3021e21ba15cc49d056b00cc3f440e78fba039c2e28481049a0ae435486af093e0c742b78e450d86351c40d856704e614441af82b5143115be36d848101ce0ae441487bb011e09543f7856e81cf1fb4240824d101e00cc3f485f90fc60ae435485f30db6039a2f9c46f0be6147c560846c8be72ef42ca89cf0baf17cc266cabb134628da240c2b9099a1f721fdc49d0d520fec10e820b0f220c9424c827487f711fc050849d0d221e941d486310c020f541ef8cff0fc50ae63ef85090db6039c15c87d90fda1a841fd86810cf239ec43d844303fa27243f180330bae1fa21fdc5090db6) (ReplayFast.packedGroup 6 0x22434341019a421c5c403829d096e22fc275888d10ce18541f0810500aa1d4c46889ab020203bc1b5425b8176221434a87190686201c53e82fb1de62b0435a851f1692211c2198367063a150445f832f09fe22340f98a2b05e630b40fa838115ed02ee34a87190686201c18d819714fa0bec43e8527169226cc16e80ba832f027434a831b032e041412d4197977a1adc07580f3032e018c3a0861880c7013c5188062832f0e045b9851b032e0cfc08b8579045a22c235bc0b316e6049212dc3550d2a0c6c5de810304b6007c28a886d066e28ac08b83c08a2b1a543868de90f1a249212dc10301fe02745de869501e604743a087050f6225843a48bfb04b60da40ed85150d6d1d0643682ff045a1d021aac09d0d2a0c6c1898ef3109a22d44b18379169e2f3c061822d01fe045c1e080f3055b0ab41aa47198e3217d23eec1510065118e49f814d015102ee34a86b3177a0a7417d8b49158226cc231895f020a25ac05d86a28e333bcc3c345f59a86211a10cc1cb0151074e0e98c2e84130864104878e840b1b0c3628d47098a17e46c64021846a266c010871907b208142fa47198eb61d845fd8719021915d6419882708de385464f8c9d0aea35ec5de84248fb31a2459987d586422bc23bdc80b0ef605dc0f981ff03ee1f5441b87b1135e31e4197417780aa03fc081810504b605dc75388ac8ef70414448849101f621ac3bd89708fab00740fe81f7106e1b7c3d889af10951bc64058d0d009e03ec08280ff0faa1bc412d47d5820a03ec19b823511561d6c3ea46f1901607cc0fb8a190de2212c3b08be50fab224410b83dd142221aa3e2c5af03f2172a3ddc32506461e5a3dcc0850d0d1e46405879111351e9e03683490e6d1e4660d883680ff01fc46647758102021442486330f5e0c940a8893e8ee702bc0ae476f8822137c3b1c2b90e9f3aa43434657893618aa289cc410cad043e2488e8d025a1ed4087849d10e21304289473b8542173a394c4110dcd1c862758683196615444bd449b85c61a1a120c24117fd103e0a88684880f21ac44d8bf31111003e00784cf0032005c1d384028527000440541578436126c10940a38856028c149815687a7101c1e9840e8e370d240e4839e8daf158c36443558d420d545b886d48d972b6c4fa46bf810205f235dc1fd03ea35044e482fb1d9e2b044d3864d01a611dc57b877316e62d0c374469f8056277a304c56901f618220d0c4ed082212da0adc1a102b519b62a689108c57104425e4613850e032c0aa835e8c1f195c2f444d994aa1362300c1510c8905e604482c882c32ef44a8408b82c2022a0adc16102b500ce0bc803282fb05f4019417f82fe00ca2adc55b006515262a48032837f06fc01941c1838200ca040c0810065021604280328397072c01945618ac200ca044c0890065157e2af80328ac7158c019415582aa00ca0a7c14f006505360a6803282eb05d4019415182a200ca266c4cd13b901d61b080748b8f16ac43441cd905607322c0cc1f1501157629c85c6890f083c3004265890e09922acc68b14ad153e33f85588a431a54369451b87023a3a261c29b1d0d12062f8861288eb1ab445d41358d5604d2065c3230dad030606580c0885f19cc76142e18d4a0b8220dc5bb0c5500462a38010882b0c74261410f893a043a1fec21d1c150cd606283fc861f079c7a542f3820a0cd2170c6311b850b4e0af8480855b0b4c57442a58a8a299213fc55d0e410736019866d0f85004636d801080f71c1439d82ad054a01ec20a827e831b19243288a788303249c11e417b831a242a09ac28b0f89034e21885ce813713bc069408786920176439805c810702ac424841b006614c422e405d8cba239c3c740038db61b1436486930106000a01fc2171119000e35780330006110c2628d8d0d4e153c41986bf10ea19b4423817309261e9a001cbbd053a00cc17d82730cd2199401f805d0cde1a4c34f86cb05e6277c001833b08de060c081888d01f6219c2c087d309d2183a041c0830d4a1a9c03e8d8d06f210bc43d844305f61b4c3258379062601d406b81fb0559020e36d81350d86351c22f86c50a8e147c17d884f110a0584126829d177a19a44198e7f108e0c4c4268379031e08ac1a8851b02862234776809b10cd017644286690cca1194325805d08ea11ac50f876500571484015405d8ab6073436d85a30ad2030c03e86c4807f021c02e803f039a20cc04188bf02f6211c0a6815102aa2b042c1871b061d00fe24f803e80bb127c02e803f1135017635788330106017442340878a3e127c01f8a7d1135020e779889a80bb01744038a191a86021c35d83450fa60b840c0838b010612ec2488725815e2232041c1f3075200e404188fb10ce02bc04781f500aa05dc1f942e1815e223424882e08e370c746a18a19072a0e340c080350f1e079c041835900321a0c460448386f6120c1a847178d161d3a373c4b7183e1d3a34bc0070b9e2d345134687830200ca342c17b006519f62de8211125118be1a285a68c5712943854611815e22422fcc54f0065066e0cd876e85af0b5c019454d8a9a00ca2f9c8730ef90d7633e86870d420d722bfc55113110f1e183839686df0f1c1b7457d882222fa181c57f060513764198d2f104d136e078882c89af1ca43dc849d07c1123e2a984ed1e3d0ffe2a385571acd)) (q (ReplayFast.packedGroup 6 0xc7e52285ca84530c1c38d421786da08ac74440358bf21f82018c34503920cac6a18331063e08a4018803502621a1c01985111359070e07d8105042e224206fc4e31b9a3a740e1813b113a037c466407f80da10b403f813a8a1b0d0c23dc8e71cc6286a161c0fb020a085c417421f843e095c16d89a7169a0b0c23d84410eca06c4168870488d70b6c331846b08f6080449b85e718ba2a3a23dcedf0b160b0a10cc1c1043101fe64c889d00fd101e14a8b5884df3a746e6826e87a325e4001439d8f620e721dcc5d511510e761ce8c710dee1c1402d8bd0873b21e42c2421f8a5e087a1c5c8e70ef90e264c388111e3a12ea132c085042a14320dfc3af04ca2fc42968028829f06fc0a7868486db0ebc23789fd07e201441688aba868f0ed45f841d588860752199c6c317161b12181c05502ee04a216cc15502fd0b0e16d8edf0b9e172c29985ad056f1d641dc412f8a161c5c37384bb09de0b8c15b86870eae04bc19842b78dce13bc38b84bb06561c0409782dd07a10a5e3618d470c46117a139cda51a8e117a12dc30705720e72123cef3104505ae082816b145108e641783470dfe239c66342318426231a10fc55d15f62fc476f8a850d660edc0fc8699116108160e48100840714f448e41eb852e0b0a0f3cca5066617220eac4c516a906f617587d682f3127c28f840680530ebc69785cf0b922f6401485af0dc21cac101416782a21e5a080c41109da195a001c003106502ee31286230c05021e191861280fb110c0bc405f82aa1afc0be8849056e0d5a02ec55b1c8900ee02f803a807f151c0e88302800700fc001805d100d00fe05d889b007e1b6c00886c10aaa3632001c0bb113600fc36d808700061b1436486a500fa117c1b0844f018f0ae434340878176226c01f82fb010e1f4c2a9855b110a03c45de88b317920e3c43e804e810f093405d889b007e1b6c1a2810103a20b541cf870905be350c1c3407b8ab61b12027c9d10f6226aa01fc05d100e02ec44d804f03aa0c7c285832b065e0bec1a281f303ce097c12c87d303ea012411887b1007e2214043884705b2023c1b98a31067500fe01f80bb02ce226a027c03f00ba201c05d80c7068a1f4c03d878f019e0c8419781f3045206f418989af179e013c382874906e21a841bc8e2d0905013e02780470e8106f605d889b108e01f40a88205071a2b4203dc3450fa600fc02e8807017600740de834d063a0cbc5de808f03e6087c17d81f510fa01ec382874906d906f600e83450fa6017440380bb1136211c0f5832f139a06f428f8239176108264ff846f139e0eac2c681b90ad613320dec67f0d122f943628d3d00f206f430a41eb803a0d143e9803f00ba201c05d889b03e6087c17d8087110a059e2b081ea818f00fc02e88070176226c198832b1a8607cc19088470f1e007410f8031006a0bec06387d3161a021c43388850ac206f2063c1c90d0e04c401985f91359021e17d825910fa26bc5e781f5161a22b407589d080bb0d0c02e403f810e04043e980b7100e059c106821f0f1e033c0f981b5180a00fc5de808f018e1d0445e403f810e04043e980b7100e0a7401f416782ce28644234167810e02dc08087d306ea221440381b5180a2f945e789af007e03a406381290e8203ec0828abb111a268c32240c7823a018a01fc375110a06d44e0812515e6219c07d803e810f059c442808706ea1f4a043c0c702ce221422e80ed068a021c40382fb100e0cac6a18331063e211c0f982290f96096400e88ac82cf031c12388e70662082440381670fa632b447b86890d160c7c18e82290072211c74684b917ca26020b3c8e70662082440382fb03e62c3412c81b5180a0bec43e823102ce03a44af4247818e0d141a187d3100e06d44cc82fb180a21f40b380ff0fb5059e0da858f0ad2219c451845d0dd21b8c3ad81670a3a2284377888d07b23c643da41678ad222c43d58b210c9215cc28c40c78176226c28f85310a6a149444280c7068a0d0c3e98807036a0bec602887d03d6059c0748903065e22c4139868b0c2e3c6a0b3c1b5180a2704587812515e621e443380fb01fe22345908167042d07ae1a18807068a1f4c0f98b0d10ce285439240c78a62221428f8331149e239c01c8ef4817702ec3e980c702030d143c340c781761f4c1a28ef30be903160e884f1018e1cda05dc719068604041b9838d07120e2c30c86950a421b54323856904b602ec54b88850af23d2442388490706031469085a2818b201c232847b018a219c30a805507ea0f5420081eb048e0512322c21710cd186638c810106e60d0c4038695011e1484716811708822bb43b38b0f1a1a21b45bc822d1e4d0fe647888b101fe34320cbc14d0d0904061fc81970e320d0c40381010a6e0dd44cc88c3110a219c2b480af053a14663da888c8203065c38c8343013a040444241978e320d0c40383f90a320ae42bc8197110915e639484110f0613ac24d451987f21c641a188070a3204f42bc884702a2142c3a28a188af31a5422082db177a023c426896306f22b7411680ff022e11645738b0f0052011a28cc3f90e320d0c4038695015e023c14e8bbd05b611044468519108e21344b18379045a045c22c8767161e3c9c5bc4519893a0c741ab8ad10c8a058c0f586810cbe14621fcc7190686201c17d825b05b6023c1fc42dd8abe) (q (ReplayFast.packedGroup 6 0x16c34a80b101a60d9c1b187c1105a29f4293853903ce0edc25383bb074a1adc0fc82a1020607165a48148816302c402d81c502720d9c01841c580b602c41a2813903330d8c4398792827324d402d411b8d2a1abc54880fb9242009a058c827016203ec3fa40b181621fd207dc05b0d2a09dc1a4851c816320b402d869501a607441a48827016213c403685ed1cd610b403f80fb121e290441740d3952220b2058c05b0d2a000c40c86b480b7000c058805b03fa2724069405b81620f9c02d80030332046c40583430272159c44488b702b7212c1bc80e103bd046e058805b000604e400886db02b607144008b1d0aa620c408d8b54838b272421e81f30ab62734362415b8db6016c05880030686159c0138b1d0aa620c4364868310ba117a09cc1990162000c237813f04ae0eec09c87c50f7a02bc0478abb02b6012c1fa41398162016c1a181c502720a8a0e2c0030162016c1a185670e0604e6001846f0cd20bc4331864b0776095c09f80af011e375409c419981620f9c02d8003068a06640e881c51016074c44484ed0731074e4da89c8838b066402d827900b632bc00880b10cba21cc20e8429091e0a3c70e4199800602c402d8345195e159c0cc8031035e0e6a0ccc34502320a8c70e415b8e0a1bbc3718733047a254a09fc6e50005047e35d82e4816302c408f80248163047c02d813f101621ac0588889116e212c350831306f2056c0de89f5152e17d4448415b83a20662058c13f10d6202c08f805b02b606f4218842d016222440828a9d05660eca058c05b06860f7c158852d03e602c20adc34303a201c209fc11f00b61b6c09f802713aa1fec1a182ec827f047c36d805b038a1fec13c81bd086204fc40188b50fee391428f8c870ab504fe36d813f04f20044272849d07be153c29687f70d5209cc7228da511e63adc38e815b0ab5071608f86db00b619741a181d3038a21241b98297068e06f4218813f04c220ec759884d10c608ac24e840311ce21cc1d142618db604fc0e283730686197424f842d04c20f441d9cc7507aa1d4a1a3c3430db6074c32e81d1195e21cc48c85ed0ef90ace2bd86cf147e0dfc33282fd08ad0ac600185cf0b96269c1d485a90565047e1ce805b023e1434405411f815e000c08f82b10ff6200c3de815d011e0f7c12b852d0fee179c400843b00560d1c0fc820115da33cc1dc42b1823e016c057865d06860ac41d983d191ce21cc3ca43b3868634dc1d943bb8ca633ca1d9c3d10686000c24e8091011e172c12b85af1a86060441d84d1108106064268b6503010ac602d834300b634dc21d411f80b602bc0018119195e047c018839b087607cc1008b07068e035a08fc05b195e0464057865d10e61df43ca845307a207cc65f8b0680b7000c02d811f05621fd40fe89c905c90ac602d8837023e1b6c147882d0aa6391441183e7056206f407088b5105d0ac608f828f105a154c36d81d109da00242d083bb10450a3e36d83e700060ebc5f8851f087a172415c866b0d0e1a1419a85a30ad2068c36a889d14c104e65888e0718ce164208fc46f0006198c32582d104ae3164057882f02721f040478abb0e0a1bbc1f883f5075a0ecc5888a4711e22fec2c8858d051e140c090811f0cee03743584139827220b42488c5908de2b043fa83e701b2037a09cc46f0006198c3258ac104ae27240158347075e34bc0fc82010ece22c41fb86f901d6015a069cb2705c9016e158805b004b0bec00181fd07de1aec560825f0b9e034c012405b904e0ac402d813910590456001864f0b5625e433281150cc504e64ea883680b7127c3fa8827106e0ac40018139037a10c421683a503f208041e9882f020a140451f8a2907b6323468b805a87a71b6c27283df027e180c05d864710f6198c23283d2874b10c400187f5104e269c54585cf0b960ea42d485af056620bc4fa8a99020a0dfc3af8a3e856710b427283df05661814206849900ca0e92218c0030c9e16ac4bc85c7114e199433185c903f20bf4218847714020ee43b883811d0904e63fa86db104e036403684f103a204e46c98918804b32340128e4685630ac41cec00303fa10ec1f742b1904e02bc00182b1105a20dc417815d09a10ac60578003068e095c3fa882f02ba00ac21d81f9040201fc3e0808f05620e7203fc34909d201fa21dc0030056095c1a389a7169a25dc5b18093143d0bb632e88e70be50b7e4ce8a2a84f30d146a1827885ab14ec234843a822b172410082fd02290a5e14b82ed0d4a197a13cc6db03a20d1416a839f0e120b7c1c34261868610b427283df04f20cc41308dfa8177180c05d8b2b04f114760e488a4836314740d8895e8c1319dc366833881af0d8406b44398d4210e21cdc3451002200c656849109c61faa151c24d0cba0a8c43988e70bd20e8450d80af0972138c6da40d786260de41cd80d7169d17d61ef852c88f70a5423d880a8a5b0de4061896306ba18220a4c6ed11621c7c0a48b0481af187406b43478a5a0d1a2eac12d0baa1ed22f3c491093a0f7c270812d02b21ea21e5c55f07961e0a2eac54d0a2e1a122c2c8e71d2d0a561a182948ad72c542ae80b70f7915767348dea8aab23c43828a8717b105d60ba83568a6b0934587877b0249149612686f10ef629b228ecb0f1db62d2c47887b118fe2d3228cc0b710151446194867f0121) (ReplayFast.packedGroup 6 0xd240b340f581ea1f2209bc8b10dc6045c5a482ff1339041e2bb84228117009400185ab0c9e229c428404b81e206b45ae8b43022e22c200dcb2b07c500560258003004a006c00a81d1082213b4069810701961a54342813d0c560ea44a58c1f040a16942e788230c9a2f640f981ff177a213456e8ae7045609c406781f10f2d006e012801509da032c08380dd00362754083801509da022c02540cb868a32bc0cd83308117348400183e7093e16940b08a7d0a7e14ac02381f303fe022c3cb84bd019e0ea4279408b804a032c045404780062ef42e78b4d0b961d945478673008e1c144ce8f3f05bd032e20f8ab30195022e012828702860b1c04582c0820f009409b801481bb3d24411401b804a005409b8d21004a00540018137009613b400d8827126a29f40b2853f0a5605bc5de864d00b212f41d485cf0b922f640ff86730ce223c4458810701b904de09b8037195a1b6c2a988ec82c3009420a8777031e12d41068287077a050c1f682c701170be40454143804a2c0c08f863e8163173409a83730161047e35580ca803700943734015802a012c08f84eb02860ae400d81610f8105de6bd800282c3012c20884eb004a0a74161896301a6208a0a1c02514fa147c0a186e70f81050e001864d126a29f40b7816d02c1016617f8058823f012c00a814300361f04126811f05721044012861506961dbc34283e1105e1d4c45a837310460e5c0a685b082870054001804b004a24d453e83650a3e05b40b7864d02c21f0c14487c081df0cf419f831706d500560128137003606f400a80ee8037009415c8578802b012c01284eb0eee27543ea829d0386258c42584150e42050c00a88e7031e224c25c855111f61734124838d10920e1440f85830035050e3ea8d150f5e0ca41438633019624c41af838d0a2e006a077c04b049a18540de8025026e03bc0ad86db109e3074340867917ca01e2077c00300960c740a1886b177a05dc07480ef065e07cc5868bb305fe22b40d6830282ef2f244d588b302ee03fc37781ff1b51034e559808701a505060cb85b08097012c01281411016000c34a82b5057215e43fa41418db6154c61a81d50d91012e02587a7028106661a48070831f1ddc2ce4141831e05040258025016e1f04411896300a20b0a0c7c0250282012c275893514fa02dc28f87c100a20b0c103877f0572034e34384bd0d0a02140a883a08097012c10284ed01a6063c0e88025126a0d942d981cf1045063e012813682cf1b6c2eb41438db6154c722404b8096050601280b7026d04e66598774826f20dc36d8553186a2b3c364404b8096049601280b680a3000c34a80250b56193c66481b316a1012e53e851f004a1f04413811f00a2137c0928823040e012c15c86870d0a02140b34125905e22d43e04051904e29f428f87630097000c53e86950d6a00940b6816f0a7e14ac092812b116603fc028804b0d2e0c7c5768b63148a0764310411f904e000c53e851f13da22fc41740f98d2a0d941bc831301f1046e0b182ee81f319dc0c783510daa05040a187068163191c29040ab89b2134a02dc6c106661a9c0ea86d716a900d62b18034806302a40b18356804b000c05580b1000602ac0fe805b01f2046c018811f0f9a2724012411f8006047c055402580b603e408d8025015500c6001805b01f202ac79a8367049a00c207cc0ab00b6000c0fe8695105a2a444e480248163127c172839d0157016c34a86af000602ac1f380b1026e3bcc53e86b50fee0d9c18e813910022d646568b15052a1dbc07c880282730ebc0e985270a72079c3de4137827202c2069c3431a12166c345813681631fd405583e700b61a54058849f1de629f435a83671046034c3e0810101f21dbc41740f98006016c0558a7d02020eec34a86b506ce041435b8199038a19c424684510b9603e40fc870e838b000c02d86950d6a132c26486cf0cca198c1f4873a8333016c34a8003022e1b544fa84ff0ce60c5409fc3170f590406291853304ae11bc0478e4c81a702ac1f3805b0d5e07240808921147a0bc415440b18156016c34a800314fa1ad409f882d139234bc18d83bb075e149c0fc8201054217245ec88b10cd219cc3b280d108e61cc44ce823d068102ae02d86950d5e000c05880d3015606643fd87bd14fa1ad428f83630fee2d6450a831d052a200c19784eb0d960dcc2c0419981a604e602d86950686066435a40ab8162034c055805b023620043de800300b629f429c852703ce129c1db83bb0d2a1ad41b18203038902ae02d811b0d2a0d0c05586b506ce0d8c53e82b91082147c342833102a236da055c3430006016c08d869501561f1c1018a7d0d6a149c29c836303ce20241dd83b7038902ae1a1805b0d2a000c09c836706c629f4293853910120eec65283b70156071635b8105020603fc28a831f05fa07e40e240ab8006016c09c836706c60d0c15c821f14fa20241dd86950f860c7412087cf01560e5c186889d060a053423183570d560c3c19440ab86e6212408b86d501561a8a120c3430ade0ac210fc05b03bf1a544dc411585e2237a069c0b101a61fd424f882703be045402d800309d604e41b383630572104441184bd0d0a0ea41de83c502aa05442e78af90f2e07cc12041df80b6000c09c87c114fa087c23585230542194c04789de81a7016c34a86b50006))))) (q (q (q (ReplayFast.packedGroup 6 0x11f207bc003000e2d3401580f70b9e1c441da86ec80bb01740038b650d4200a401280af062621345a780c306f2258c116864b0ada05ec56e835104f60dc439c874680bb00f40018007004a048c02e87c91db62d2c0a180af026e051608681f712ee1c4a086c22d062a04320a1c1c9019e1224255851f0f72035441c862f10450356354808710521e5a02ec05d0006001c5de81f703fe00ac6f380d501a2266c19d824f0702277a091c00700061f040578d7b0122031e24e87ce80bb000c2e78003000e2ef40158b4d076a129c3b685950e1a29e45378e9b0b2500f601480c70fad00ce0e58032805320f4003401b8c2a0a141f0801a802b22c40a4851b1609001e01e8015000e0ae4012802900ba2102014c123000600f400a8007005222244168345066207cc53e8b4d1c56150427f80c2824700f400a800705720094091805d80ba222453e851f025504e602c899c825704ac044c113105a0834143808715fe262c04483930289048e091803d002a001c15c8139111204fe690818482730ae42ad818482571a1c342808502a21e72091c015000e20b400a8007024a2002014c03d002a001c01286db0ab6152a003c0290d2a000c003831b007a0ae400a86b514fa193428f8527023e2b2c01e8007000600a434a831b0d6a193453e8527023e05dc65c8123026e258c08480d1105e17d426e4123807a001c00180290d2a0c6c35a864d14fa149c08f8cb9068a0cc4404856703e6258c0618b4d168e059c1e0411f804a11e401280030e7e2da43764029805200f415c8025018e1b6c2ad89b708862f1c1a28164818f009401dc037106d00a601e82b9000e0934012803b106e0d2c01486db0b3100ee01e82b9005200ec02ec6db00b900ee18e8003004a00f408380c70a3e0b5c2a4817917e21aac145811f0c020ea449884291a2a00ea063c025007a031c083c0890271011e52586b68053000c00381bd1a8200f400a80250296147c2ad8afb1096258c426837906262f3c5a7822d0559001e02387f5020e000c0038a7d0a72149c34a86b5007a0ae402380250f8200b4014834906d2209c57785ec820f001c53e85390a4e1a5435a803d004a00b40628368800f00f4012800710161b6c02d4007804a011c0a18047037a001c012803d106e156c15c8837136e017c56740078006011c01e802510461a845b288370db6096c1b98a97022e1b540038bf1076a0edc025c6a1109a25040ee804a800f00f4001802509fe297c1da8e2b194a172407980eb0b5e001a025c0c3018a141c56e4047808e000c012803d057229f428f804b068a08c46f585670ff61a1472e84f11235012e02386950d6a009401e8a7d0a4e14e4016836900962c54062c8b5179e258c0618b4f01fe051a025c6950d6a00942938539005a0da41a6804a805b000c012874b0e9a1cb437685ad169a2f643258621005a0b9a025c003004a159c02587bd0f861f1c183821300a221342168a528097000c0128809194a01441db84a10096030605b87f68097000c34a8b6510a62502023c025007a011c2ad8160808f009428c403d802a00f4416803d002a009c36d88890d2a000c02586b514fa0d9429f852b1082193406081d1068a2ef4062856f008d031602c80c506e60e041cb8aed0ed103160018a2b022e11640c9833b0ce604fa060c03d002a009c36d88890d2a000c35a804b0c9a29f40b6852b0a7e05bc3e680031382011c0ff813701fe254c1288122809700f400a882d007a005402588890d2a009440083430d6a0d942ec88408097005401e86db022500f604e80c5037a03c4001803d1a82012c0768ed11c7604aa025c53b0a5203041f380c5037a03c4001804b0079030606281bd01e2000c01280c1020e2712060c86b01821b6c00885570d823332083c003004a147c21e80c190d600446f189b6807b027406281bd01e2009401e8003031e271406081070db600440b086c10aae276c1ff8b55099e13941a1854f0c51030643587fb0db600446f180c0831f009401e851f020e058636d8011136e23b43ff81d4820f202c092803c8183084c18383430da203041cf403d813a000c06281bd007a03c408384b1076a3b4457d8d410257000c3268136820f041c1f3853b0a5203140de80f1000600f4025cbc91a8219340258aed0cc6199423b82f7055500f6001803d018a06f407884b1076e009408388370db6276c1f388b3105e139409585470aae2b3c5e286c282571b6c01289b7159e04ac27c403d820e03140de8837000603c465283b70db60f9c06280251166022c095803d06e605841d9842d0fe904ae0d58b5b02560b2c2c3416181e214ec2948373022e1d943c28b830186381c5898822820f03140de80f109b9031604e8025020e1bec1a280030ace058401b83450db603120b3c003053a059c3b3864d0b5a1a745cf813682cf1d74788819682cb1b6c4db88ed073e0aec19441618b4e0e2a083c09d000605840128165095e20dc14e8bbd02ce209c0c784851cc203b40cb873d020e16bc0fb8315045a2d340f1843904f9041e14e8107026d065e24280030eba1ba41ed85af062a08b43048c4e831f1b6c012882f1d7600fc2968acf1b4a208a0b3c43d00050596001816103a2009428f88370db61b24567829d087a193401f8827105e13c42d080f50ad2108a0b0c09d004a050e0e887f5106e) (ReplayFast.packedGroup 6 0xa6402f88228067000c44f888311160a6200dc119015e006c7798a7d004a00b4417800b0202209a00dc01b006a20bc24e8032806b0a542c2403380061fd441382530cb611bc0c5401b8006220c2df800b0892129400d402d9836000a012c4070fe9006e4018157105d002e001812d0a9a170a003c5c50007000c019800b004a02144164003806600d40018177049a0094003862f068a1bec06588e711ee130427784e30852006a003c007005a0094057882f0922138c02688eb10461aa413f80fd1882147c57c86170ae90136003810f0bea208a001c0250066001c00180d90aba1fd4057830704721244271804d02ba0f9c046826e809b124404d80de806b00cc003802d004a384c01d4033800e000c016800b00661f3441681b5011e228c6508125100230145de80510c96198c3f7846f0aa900ce01a80330246001c0198805000e00b40da8ca100c201540d7846f009a031a030c007000600b40da8ca1180a002c0478bbd11461fbc2aa405191e20ddc1fc404d8c96198a019c61b006a001c026808f0116001c057802d036a3284451805108de00ca028c007024a1fec2688802809b001c01a808f009a31640018773000d013600380af105e00b40da8ca109a2209c23788a30067198c576864b006500d60038003005a002c012803511121f5c41b81b5016e202c0478c050a6a03a437888ad0ef603ba01ec04d07e500d60038e13005900ce64680c6805b00cc01e800b000e02bc44080510006023c0168805177a00d442080c306f217d42b68117084a218201ac00b105a0094044807d063a00d4300805b8e021e7201ec0510066001c01e8b6b005a1abc0128b650fde1c143a48371000e2dac35080c306f20c4c4b1856d01fe120a01ec00700a200cc012802d0ac21fbc0bb803d104602bc5de808f0dce210c55d84e1134620ea01ec025005a15840288003000e00cc3548d6f04fe13141c483a913fe173c0f98a1915f2209c07284e1188100ce0058033100204944164033805a15840288007004a00cc5b28b6b10a2193c0308585016e1e0c02d80c3072a00f424d4061800e00945b58b6510a2192c32780af018615a42b6808113be02e4063403380661fdc05b88228067018401987f4810320bc3da882680af15340b8403d800e15a42b887b5100500b6028803d005a20dc08c80250016001c05b850b08f6015c040884b020e1b7c18e87af02a21804397817e8103000c003896301fe1dec29281ff1e65015e0018007015e2244012851f142a1e0c43583a900aa337c1fb877b0b1604a2016c05100ae001c001808f015e1a5400580250d6a29f416d8441005a0da41bc8b650186332408b86f30b1202d415b403d801600f4003407d8016044c416802502560c7435e40678382072c2d888490152058c0ba82c480a30204012800b00a21abc03387cd012a158413f86c7098a363c65f81cc80cf014400580d50181014604080670fae01f402840678102020c012800700ce15ac05781c90fea036441784e309223a7409d40678102020c012803b0102001c01280af17ca1efc03388228107002c3e6829d0105020601280070006020435780cd0ac2035404a827f0d8e02bc26287cf1b1e127414f81cc81ab158401281c90d0e1ee406a82e3130e12ec341860e81ab158427782430a26131a066c00b0183030441640c7800e11bc00183f513fa0f741d688868183002c3e68025010b1bec2858b5e8103009403e856b0f8201f4012800b000e02bc042808104c5021600380af010600940428081100502160e4800709c61754690874e8107002c003802510020206490822880fb01f402b87d680fb009402b803a80cf07240128a7d0a3e034c0978db280af000c00386950d6a2ef4220864d05b61fbc08f8b6b06f2116201ec921022500a638a810d0dd1002e0058007005214c40da80f108ba280c45187b7000e00ac57686d3007a00945b1837f06022d22014c0250052015c05b8003000e2dac01e800b015e32fc401836d0bea1fea02bc003000e2dac01e800b0fea02bc5a7884d105e191c3278216805300a401e802500ae0304030c8b71a86016c760838d00bb05446614057804a00a401e87f5104600ce35483070066021410a826500fa2be42fc82d88067021c3cb87bb006500a601e8029004a202c05b88368067054449f8081006500f60018007001635040478bbd04aa08b401e80eb062e06c201ec0070fde22b2011ccaf1071002e0148025007a002c3eb87bd0f82084c58a8510801700f4003800b0a621174012802b00462d945b5830113bd008e012803d01b2008c03086fb18f2279201ec0070006002c298802b01ea117407680af028a16545de8a748017017400380af007a000c00586a106f22a5c02b80c7053d015e01280d90aba0184011c003000e00940df400b80ba002c3de87c106862c6a005c02500ba03643d187f5060e072441185b31092019c04080cd08ca000c0038373022e020c0058edb16961d9437b8061075e0fdc4e3802300ad018600380af000605743fa882f00fe209a005c05d01b2072400380af004a00f4030800b019e0354342851f0ac617e400b80e303e637ac41187bb0c01038e0018a5b1bba03da06ac15101c6208c31487f680c303640e48025000e1bd43fa8823105e0c1c2d980d507062124042821510b20184088807d080a)) (q (ReplayFast.packedGroup 6 0x63c0dbc827164e1fd206ac00b036e02bc06380610142058c06a817f0f2e20bc24e881f064a01e441140f7815e03da0dbc12b02c60284054813d031604ac0b180a101aa0d0c32e88e70741062e41380af08de20bc24e818a831f07140bf82cf041a070c0f987c1038a063c0df87f5104e02bc0478bb3161a0b3417f81b6841b07140bf82cf0142071404d81bf038a063c1d480a1035e081c105c1e70a160e82103c7f50f8227fc4134205813612e441280d31e49080e43580a1015e11bc448849d00c6202c0b1820182c2062c065417d82aa05f20d0c6ad0341001e003874080071c8c00141ff8fb2000a0fec0070f21013e003804e83f70dbc00141f985c2000a0fbcd330005062e0c5800283df07bc00141f18ff2000a0f3c7f30005078e169800283bb17c400141d98a12000a0ebc78900050756111800283a7122c00140e781ce000a0c8c0070321057e0af8002839f187c0014187830e000a0e6c68f0005071618580028387088400141bf8c86000a0ddc283000506ce2ef80028363094c00141af8e16000a0d6c63d000506a62368002834b340c00141a38532000a0d0c5d1000506762ac80028337075c00141978e4e000a0c9c9150005063e44180028313299c001417f8536000a0bdc9b1000505e644f800282ef13d40014175833a000a0b8c461000505be140800282db1b74001416b8352000a04fc09f000505a6225800282cf1e0400141658bd6000a0b1c47f000505863d2800281430284001415d8bfe000a0adc5c10005055e3cf8002828f0af40014145800e0dd20a1c40b000504f62df8002827717f400141378f42000a09ac815000504be2cb8002825b16e4001412b8d22000a093c3fd0005049632a800282471bf4001411f8986000a088cdcf0005043e4718002821b190400141019b3e000a07ec63b000503de240800281eb33c400140ef92fe000a076cc8f000503ae611800281d32d0400140e39672000a070c0070ed5037e00385b681bb28d400140d59306000a069c4a50005033631880028197178400140c98ba6000a063c20b0005030610e8002817f089400140b98422000a05ac449000502c631b800281531774001409b8bc6000a04ac5e5000502362de800280fb16ec00140618436000a01dc3bf0005005e1e18002801b1834001400b801600343eb8003106e005c435807d1016127c01d8b270129005e44b8002801b000c00b800b093e0184006808d012b13b40dd408d802e002c030800d010b02bc041c003068a127c47381bb03de0cc427182250f2901f600180a108fe260c10d84350cba0692006c00d122e000c34a8411057207bc342813d00fa02fc3e1407d800628640a88188801b02bc3e7802d0f7a003459387c680c3000c497800300ae3d2431c87c2806718e4001401780161f0400b8033122e000c2768411034218ac44980fd1d4617a41e48af9000613b440a889303a20324779859f1046160c0d18d308067247c00180af105e138c2488d9f093a03f4336851f0abe2be45f088230f7627a200bc00300c213b4019807d002e020c3458d9f0f76037200bc00309da083c11185e90f2e224c2bf84b70532005c28f80bd0162208a041c03300fa13b4449800301420a642f187351ab2037400180a10e16121c09a8ead0bd209ac346407d83a213b4208868511a6034c4f380c90b3d018600180a1015e20bc24884e31b3e018447588230f76207c75684b880c3000c0508883081602ea005c00b106e0184001807d1016020c445886b134201f40418084811730b40fd8834810b000c44581191432056a041c80b015e224424e8063001b0034001407d8006028423f898304360d0c3ea832c80c7000c17d80a110d6199402a89a30c8e10fc12e4061800620dc11080b70b7e202c435806300c2000c3f9850b0c6a1ebc20d87f91a661124152406380061fcc24f850b0c6a1ebc20d872f1a6501864ff899907520c22006c40b0cfa17f2005c00d001601f448b8060809304144d5812707b60124031848d099501f624f807d00ae0bec3328ac10d2a29f45a48653010310cc2a084ff0daa01361c08455009a2e6202bc00303de1fcc31a80570d36219446487b280af000c31a86390fe607bc41c841b1a660f2c02b407d85b62ef4047827500c3000c34a81ef0fe618e431a88650cfe1b6441c400b8016018403e882700aa020c41788bf0eaa0202041c10502d628a409481691475020600184df0922038424e88bf0afe208c2a28af9045e106c3dd407d922e00ca030c537118626642b480af0101002e00584110d2a2ef400d882700aa22fc417810502522dcc026cbd513b9006e0018411145d002e5de80af011e20bc00583e5104d00360068e130036245c05b80030fe60134401810514fa1dfc49a404d8006222c05084df0922038424e857f0fee1b7c18e878b103e27a474f401b800602843fa8a7d08fe260c28f89351e92208c3bf87bb020a0184417401997de000a006c0030036104415c804d1de6003401687f70d0a0c740a88e94801b000c208800d01421fd4411847f13061eec03083e1105e1d4c1b986851bda1a1c0a6815102aa0d6419a85830f2e0a442cf85c104160064259885c80c3000c05084df1d42207a006c003111613ac006404d80060ae4208857d009a1fcc01681ef0f060f343c5404d80061fd44178253116a) (ReplayFast.packedGroup 6 0x1ce039802b0572050c009800b014220b441b87f5010e13c417d8a7d0a3e1994334864708ca180c4fb859f105e0f542b48c4e810f20dc34a800b105a050c1f3801300561f04059801d105d01ce009808700e5024e05a80d3019e1f82043c119001620b441b87f50d2a021c4118379109a17d411689630186045c417831b0216036c2bb818e810f1a543fa800b105a0f9c1a68087105e0c6c49a83690e961d343a8875d07b6313c2bb857b0eda29c45a440738056004c0a183e7001620b441b87c100e61a540598087105d01e64578840802702b4015801300f220dc4118ef306920ae40a3830703a616cc0d1812d05d20e1c2a4814e80f3004c0b1807381421f044118379076601e424e882e802700ac0568073002502161c1832680e7021415c800b105a20dc4138a7d0a3e149c29c85ef00e60d24342814d156a227468782be80e7002c41686950692058c25f84e7093a01cc0c18381113a1b54290816b0ad2191c52c84d70f2d004e01580ad010a0d3415c8163001620b441b88270f8229f428f8013097e2a741d984f70ad21b3c2cf84650cc5004e2f78a7d0a4e1a5418d82b901ba004c039809302061ada039caed0a2a0dfc29040138a3e03cc25384a302021a1c33b81e10b6a10bc03981db0206047415380130291037633a8315020212b41d8801517f60372080c0f318e2005406ec7850177192c492408581ba0212056c02b0176208c41b8163020202b407341018d2a002c41683e70f8202cc07dc5f5105d02ee07d802b020220dc05d882f02c60ae434a83e7016606643e040b3890a041454e83b3147e15ec1bf83db01661d6c0798ec90a0103ee12681fd00560ae453e851f024e056c207879681bb068c067c5490061033605d816e810f02840a1813b0c0604bc043824513e502ae0b48564811f267408b4083868a32bc5278331017e1eba037c0cb075201ba03fc14303fe0cba037c52f14862a42028c03b012900de28083151e1d00ae01b8051005a00640158345195e01dc17d8053149e02bc3ca8a4f08521074213849d026e350c3be8839144a2134323822b001d014e1a280bf066100ae01b802b00a1007605d801c8033071400c402b805a02bc029807f034e14140478bbd005601bc13a81a880df051428f85f90ac62bec6b38617041229e44318593039a06e417d838f115a01ba03fc02d00a602bc24e8091011e020c0e280bb04ae01fc237866305a2192c3868abb14420fd44e78121140d020e0bf80a1093a23cc016801d0032020c0bf86c70a3e1b0c4e780ab0752026c0f9813c815712c409083fa8107023c03fc7fb177a0bec34f401982fe1b0c00581c302ea065c1c9801880a702bc00581530f9a20045de808f00a602c406681c50fc20bec27e89de80a7002c400817f0d8e007428f8861139e266407d405181ca00dc02880bb00a606dc0e2405380a202ec24e80a102c601e424e80370142038c0c58823092e04ac23a81a101821e5a028c03700a2039408c80dd020201fc41387f508de2b045de849d015e02840d4851f0b2a014c1d483b1013604340ea8797019e1264305816080a3039401b800b01ba040424e801d09f605fc3e08827010602ac3fa82070056023c1ea8bbd07620eac3638a4d00a2158c30b8af881bb058c0ad815d014203741d080e50142127424c807902c3064c19288228203002c41640fb8372133203bccaf00c704441984037801600dc0a9883d0c2100de080849d00c603ec0b087d7006e02ec435846f0cd20bec03b41618016222424e8145011e02ec015886b08de0b4433186690c96058403bc80b00c201da0b0c9ff14de10dc1044063820203ec03187d7006e01fc4358161164e202a0b0c06102c101fe03f801c80c712740d781b10406018c030880a8363050c0ff89e3003906be050816f038606c4435809b06fa202a07dc6951522002c07d810082931d944788149133a0c5411b8338831f10e40708766828f002c0b181d3060e0d240d9814704ce396c21081ea810b002c0e98307010a06ca0a3c0e70016058c1838349036605ac1e74101801620b402fc83d106d00c60aa805f039607044248030817702840a180ba815b091c41b40ab8f82209c4d187f4810b396c1644083905a1f0441389d30fe9007624e80a102860f7c0f281468017002c0bf884f003a020c04280e48107007427180ad0156007425f84e30922020c07bc8eb104502ae005817f109e02ac00e882901c902ae00e80a109c6127424880f70202007405084e3093a1e6c05540ff816a034c53240f7892611d40d08101084d03560e281af0416075a03bc1630142080200ec00b003a05fc427401d8016035400e807701ee069c24e809081ef03dc0c780bf017207cc0bf80af01fe06fc6168802837f07cc0bf80a1093a23cc09ecc2d022103fe050877d10c60c8440f40778016035400e80f7031e1f04057817f014201dc40f882e80ef089c0f480391022147c2b08999104d007606a800b031e04f400e80af0f9e127404881b6803b0354005818f037e04f40bf80a1015e01dc5938803003a1274248881f11e637940ec87f70f160d842b081f6803b05fc0508803093a124440f88f31bca076418887f70f160de41bd8319003a250203bc0a10ff6218c1c7849d0922379441d837912c62ec4716811701fe07d45bc807714c506fe06a813d0016))) (q (q (ReplayFast.packedGroup 6 0x2e9404c8d25026601a4231403b83921fd401d81e301da01e201dc0050fea00341a4806d010a09b4178889d03060112015c1c9105a005c277815f034a209463582dd0cda1a2c24a8ba5039e0812011c0230056001441e87d7007e00ec023c00d03fe278a01fc005005a202c5f28033109500de00280a5022100c60f38689011a1c041d3402b8056008c41b8bd3104500ae0158023006200da01dc0a5101500de00287c1014a1fd2018c031106e030406387970f76054401b862d0d262a4201bc0050d560d6c1b98036806300bc006849f015600c441b40378d2a181a018c0050a5e00bc00687c1006e00c40d5821904ae119c2c9858f05962a4416d8ca714f219bc0798195047500de0068af900fa01ba018c03b012a113c343402f82b200bc06380c1084d00be002815502b210ac006802f0146109c44e806504d2092c3138d34805f0554356842b001a023411f832308c60c34035862706bd00ae41b8005004600ac1a587f50002191c01b80050396019c0178849034600c404b81ed0a1d00de4908598805f072c0e08219109216c408d402b860e074c0148005001a01bc33d86810d1200640aa802a8047008c0178005006e21045f28390806f07bc0138037007a0c7401f832f1a86159422680bf072a1f743ce404591de001201fc31d004e0cbc6a180bf072a103c3ce403d863a10ac35681550c5a2a7a01bc31d03ce022402d402f804620b2015c35f127e1024035402983a6003405a80508047004c0ee8611002e009425d851f03ba015c0118be1015e210a012c4950339008e02b802d069a0c74012832f03e62654002401f800a17ec3fa40198d021a2403e8ba48017066c00b800a80270774072400b82e212ec06085e8800b00ac002801300161b6c0168019004e004436d801503122d5417d800f04f20bac0788bbd11662f2443e838f009d00560bf80b10bb5004e0158005000e002c009801f001e20b400e88230fea209c0178014803f1abc00f81bd03a2001c0a1816709e2003c36d801d10460c4c1bc86a106c221345a780c3069e08ac323856904e210042d081f90a8e133a00fc00f000e002c00f84db0fea022c41340138056001436d8007001605fc050816302ae008c0e88009069201c4091800f10460d8400983790db605fc071803f07c20d740b940238056001400382eb0046002c00784db049a22cc00e8827104617bc1bc836106320602011c2eb003f007441188b501f5007636d8da51c8a004e2a380e2801f1b6c0bf807a800f1b6c0dd4005800a00ac009800f0106001a00ac37901ae01d41d582d4800f202c0058889037a001c0788bbd179222cc38687610f1a012444883dd1706007443580551356150c01e87b108d22efc3308a68800f002c44481bd1016001c17d8bbd071e21f400a81f3161a07d443587b1003a011c01b8890802b0e3c03f886b065e0c7442580591761001e15c800b111206f40e1801510d60154209801f0a3e152416b8ac301fe001c0ba8bb102da212a00fc14b020e05040be80ff059100560e180a107ce050c06680cb03220ea401b88fc801f00ac0028013001e245c04e800b100205ec3e6803310820de41b288b5038e213407c8117014e106411680de801f004c002802b057200a400580730286012c0268a7d1de60bec28f86650c8e00540f980b9017e097c12c8c79008a08ac00780230309003e207841d0852109c1d1801f001e05941a281310cf2026200fc77d185a1e6200aca7d0a3e002c04982fb169221f453e85271de61a5418d898d0832037c5cf80150f8e007c5318d62802b0bec43e838f0029013615c800b009a0202025c69506360ae43fd804b14fa3bcc28f87f7010e103c088404b8d2a070c0268a190f7a1fdc0628b650cb20ec40254073857200a40058073011e0bec53e851f0cca191c04d81f3017202fc12c822b08020e8c657840f0309026e15c800b1432024e6f58184811f01cc15c808f02223bcc53e87f70a3e103a047c0731de6021e50c87f680e70ae400580a10386049405480cb088e0134039808194fa147c019818480e7070c34a8a1916aa1ef43fb84fd14fa14e4062404d838637aa014c695001620040bd87cd177a00a417d8a7d15822d240404029801601340a18113038600a40648e5b0fa20b22014c1c3001605ec15c80a10052026a026c00b177a05ec3e6807305f629f45608b490866150427f804d145501ce005817b057202840e180a90053024c09f4013805a0016002883700160274416400580e6004c005802b105a20dc41387f50d2a021c08c800506360bec53e8059169221f42938b6308321d9c3b280df0eba0b7c5cf857b00520f7401e401f9162379c00f4005801620b434a831b000a0de44b1884d022e2d1c06d822d0872037c20c8659003e0ec40688de6800b001449a83690e9a1d24059808f015a1bac08481390675023e34a831b0762196402c808f0dd902ce18a822d1e2e267419c40058d2a24d41b4874b0e8e1d743bc83dd007a00a40028b9f01c2105c05d40ad862a0c5c375403d876200f2043c013106e1fd40398827001620b434a802b0f8201540438ef306362af417d8a7d071e2d242938014810f1fd43e0800b105a01542098bbd010e041454e8a29025215ec079800713b9021e1aa8055082624d41b4874b0e921d741ee8b7b0a860ec423983530dd1) (ReplayFast.packedGroup 5 0x13a4298819f08ba16541bf86ef0eba0f647558470801b006c002834900da00340e4895d022a09b2001c0050002027c00d4001800a002c00082eb000e1b6c00a8003002e009c0088189005a02945aa401780160004009c01d000a193c5a788228007275400540018026000c002800b0002024433f829d13c61ef2000c017028a0002001c0130016007c00181dd0a0a006617d80050c9e0082001c1c501aa079c0f88002802f0014005864f002e024433f89e30f7a08cc00c8024804308cc3334017800a002c00b802d0042009401485f90ac60a745aa8189000a0a7402287f7063a350c197838d00ba00da014c0050c9e05fc36286c701d202c40c38b55008a00f43fb4025801607140f380310092075a00bc0170ac2009425d401985f6199a009c01300310086002829d10010066002864f001605fc3e0882d003605145a7800d10460064017811f01c6147c2b1812715f21eec03e80ef01520ea40638039095212c40a8867501e60fac1ad4019801a002c07e81a9005219ec2fc80188017002c015800d00420d0c030800b007500ae01f880a8043002c41b401b80560012005c0210036002c04e8001800a193c0008390804329f400d800b0a7a20b200dc01b09d6043c010401f8686007a010c03f003605e400580330a3e1544010403389d604d2010caf90fea03d448e80d28037006c0198083004100ce005801b004200cc29b86b88043039400d8021010620da010c01b03ba002c29b8021147600ce1a28367195e293c37d8742804304640058033000a14dc25f83e70fea20b40108ca68067002c29b891d01cd006e00d80350fae00cc002880b11220a4c0028105046a002c0da82f3067a15cc0948651146100ce01a8047006500ee0ff832c806b00ec019801b034e002c0da85370b26230c02588a10ae6247c01a8005031a0002025c03f100500ee01983430096007e0308da3003d00ce072801b80361f5c0ee8889028a002a00dc01b00160f9c0ee804d000a14dc25f80330f9a1ef40108a04806700ec48f8032809b077400d804b916e002c29b803b017a1f0a01dca1d028a210200fc06102ed006e00581dd0f820514416400b803e002c01f802d1016012c00d83e7005a200401d80048097070c0168a19008a1fda024c1fb03de0e82022ccbf0009002e41b800b007f0a74002400b800a007c3fa800b105a008c1f3803b8d2a332432788df0636198c1bf838105fa1112005c4110015008e22d8004803f0014011801f068a0cc41958077017e2f9463c401f8046017c00f402b853a1fd200fc837005600ec126882d003e072400b84ef03ba30644128c6b026a19b434584950abe)) (q (ReplayFast.packedGroup 4 0xc00080170ff60274020800d10022a5c0e181e706e60de409281ad0fee2d5436f86ad0c661e2a00bc69504ee02dc00140138006003c00480070572000c009802d001b001432787bd001a005a009c00500263324001837306f21fdc1a183c68027000c0f38ec0800f000400387fa801300fc0018009001f0d1403b400980061abc14a800311ce018a003c02d0007001414e800500060004003800f0c9e006400480130ff50026002864f0002006c36d80090026001465f883a80370014327886b00270f5c621801318a10066001800f0fea07441a481df0009004e19b85f6801f001c002864f0002209c3e0800d820a310a003c003000e004c00b8836800f0014001800d105e1fd400388370d2a003c0e8860706e616ca007c0050006001c41b86950002010c54b8b51013a0dcc2b4882d09be124415784d519d619e4470835b01ed00360078837001a005e002869511be2a5c5a88a7d05ea0bf40ca84ff0e1a360a006c00f004620da005cc590009000e002800118b2209a000c00b07ce00040018007001a0d1c13c400d800a002c001800700020744278801d10460c4c006823505f629aa006c0030002074406c80710fe9000e0008003195e014c1a28a4f0e86046400c804502222c1a001c00100060034002864f051a0f9c072882d097e) (q (ReplayFast.packedGroup 1 0x1c022800902fe1b6c00a80110d8606245aa88b701d5001e002829d0016001a004c005053a07f2000c005053a000400780028003004c00480050d2a) (ReplayFast.packedGroup 0 0x140008003053a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438079 : (runProg 6 (evenMask 217) (s2438079,get4 s2438079 0) p2438079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h63 h64 h74 h94 h96 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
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
  have u130 := (R Z3330 u207 207)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2438079 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,Z883,Z1856,Z2644⟩,⟨⟨Z287,Z4132,Z287,Z287⟩,Z1050,(R Z2061 u120 120),(R u121 Z2939 121)⟩,⟨Z497,(R Z1203 u32 32),(R u37 Z2281 37),Z3375⟩,⟨(R (R Z704 u74 74) u94 94),(R u63 (R u27 Z1572 27) 63),(R Z2432 u127 127),Z3746⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,(R u101 Z1892 101),(R (R Z2722 u54 54) u181 181)⟩,⟨(R u71 Z328 71),Z1087,Z2122,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z557,(R u121 Z1271 121),Z2330,Z3469⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1692 65) 101),Z2484,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R u101 Z1934 101),(R Z2802 u120 120)⟩,⟨(R u71 Z362 71),(R Z1124 u94 94),Z2183,(R Z3205 u122 122)⟩,⟨Z605,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2351,Z3524⟩,⟨(R u96 Z787 96),Z1751,(R u121 Z2529 121),(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z181,Z4105,Z181,Z181⟩,Z999,(R u101 (R u71 Z1999 71) 101),(R u56 Z2869 56)⟩,⟨(R u65 Z427 65),(R u71 Z1165 71),Z2251,Z3318⟩,⟨Z652,Z1508,Z2374,Z3651⟩,⟨(R u1 Z830 1),Z1813,(R Z2591 u122 122),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,Z1866,Z2677⟩,⟨⟨Z293,Z4138,Z293,Z293⟩,Z1056,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨(R u27 Z509 27),Z1220,(R Z2299 u173 173),Z3386⟩,⟨(R u7 Z713 7),(R u96 Z1637 96),Z2439,Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4023 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,Z913,(R u101 Z1899 101),(R u101 Z2740 101)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1100 u54 54) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1336 u94 94) u122 122),Z2336,Z3475⟩,⟨(R u71 Z751 71),Z1712,Z2488,Z3916⟩⟩,⟨⟨⟨Z155,Z4060,Z155,Z155⟩,(R Z967 u91 91),(R u101 Z1938 101),(R u56 Z2807 56)⟩,⟨(R u71 Z367 71),(R Z1128 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z623 u5 5),(R u96 Z1437 96),Z2359,Z3599⟩,⟨(R u96 Z796 96),Z1755,(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,Z1019,(R u56 Z2023 56),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨Z441,(R u71 Z1172 71),Z2258,Z3322⟩,⟨Z664,(R (R Z1521 u26 26) u32 32),Z2382,Z3666⟩,⟨(R u65 Z845 65),Z1819,Z2606,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,Z1870,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u7 Z305 7),Z4145,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1067,(R u121 Z2093 121),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨Z526,Z1235,(R u101 Z2311 101),Z3417⟩,⟨(R u7 Z722 7),(R u96 Z1649 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4027 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z922 27),(R u37 Z1906 37),Z2784⟩,⟨(R u7 Z338 7),Z1106,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3168⟩,⟨(R Z593 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2342,Z3500⟩,⟨Z765,Z1727,(R u57 Z2499 57),Z3924⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,Z973,Z1957,(R u56 Z2813 56)⟩,⟨(R u1 Z389 1),(R u7 Z1139 7),Z2215,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z631,(R Z1470 u157 157),Z2366,Z3604⟩,⟨(R u96 Z803 96),Z1761,Z2573,Z3953⟩⟩,⟨⟨⟨Z190,Z4117,Z190,Z190⟩,Z1023,Z2029,(R u57 Z2926 57)⟩,⟨Z453,Z1182,Z2267,Z3327⟩,⟨(R Z675 u142 142),(R (R Z1526 u26 26) u32 32),(R u63 Z2388 63),Z3690⟩,⟨Z859,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4009,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨Z546,(R u57 Z1253 57),(R u101 Z2320 101),Z3430⟩,⟨(R u71 Z733 71),(R u96 (R Z1654 u94 94) 96),Z2474,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z932 27),(R u37 Z1914 37),Z2797⟩,⟨(R u7 Z342 7),Z1114,(R (R Z2167 u74 74) u122 122),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z597,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2346,Z3517⟩,⟨Z776,(R Z1734 u33 33),(R u121 Z2516 121),Z3936⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4092,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),(R u63 Z2821 63)⟩,⟨(R u1 Z398 1),(R u7 Z1149 7),Z2220,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z644,(R Z1495 u94 94),Z2370,Z3635⟩,⟨(R u1 Z817 1),(R (R Z1787 u3 3) u33 33),Z2586,Z3960⟩⟩,⟨⟨⟨Z264,Z4122,Z264,Z264⟩,(R Z1044 u5 5),Z2048,(R u121 Z2935 121)⟩,⟨(R Z465 u26 26),Z1194,(R Z2274 u124 124),Z3353⟩,⟨(R (R Z699 u74 74) u94 94),(R u63 (R u27 Z1566 27) 63),(R u63 Z2398 63),Z3699⟩,⟨Z871,Z1846,Z2625,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3991,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z885 u26 26),Z1858,Z2645⟩,⟨⟨Z288,Z4133,Z288,Z288⟩,Z1051,Z2064,(R u121 Z2940 121)⟩,⟨(R u27 Z499 27),(R u96 Z1210 96),(R u37 Z2285 37),Z3382⟩,⟨Z705,(R u96 Z1581 96),(R Z2434 u127 127),Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4018 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R u101 Z1895 101),(R u101 Z2729 101)⟩,⟨(R u71 Z330 71),Z1093,Z2124,(R u57 Z3124 57)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 Z1279 121),Z2332,Z3470⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1698 65) 101),Z2485,(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z950,(R u101 Z1935 101),(R Z2803 u120 120)⟩,⟨(R u71 Z363 71),Z1125,Z2185,(R (R Z3206 u94 94) u122 122)⟩,⟨Z609,(R u96 Z1431 96),Z2353,Z3525⟩,⟨(R u96 Z790 96),Z1752,(R u121 Z2532 121),Z3944⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,Z1008,(R u101 (R u71 Z2000 71) 101),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u65 Z430 65),(R u71 Z1167 71),Z2253,Z3319⟩,⟨Z653,Z1509,Z2375,Z3661⟩,⟨(R Z833 u145 145),Z1814,(R Z2592 u122 122),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1867,Z2683⟩,⟨⟨(R Z295 u69 69),Z4140,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1058,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u27 Z512 27),(R u96 Z1222 96),(R u101 Z2304 101),Z3388⟩,⟨(R u7 Z714 7),(R u96 Z1638 96),Z2450,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,(R u101 Z1901 101),(R u101 Z2742 101)⟩,⟨Z334,(R (R Z1101 u54 54) u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2339,Z3488⟩,⟨Z758,Z1723,(R u57 Z2490 57),Z3919⟩⟩,⟨⟨⟨Z156,Z4063,Z156,Z156⟩,(R Z969 u91 91),(R u101 Z1939 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨(R u71 Z368 71),Z1129,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 Z3226 63)⟩,⟨(R Z625 u5 5),(R (R Z1444 u91 91) u124 124),Z2361,Z3601⟩,⟨(R u96 Z798 96),Z1756,(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),Z3950⟩⟩,⟨⟨⟨Z186,Z4112,Z186,Z186⟩,Z1020,(R u56 Z2025 56),(R u57 Z2923 57)⟩,⟨Z444,(R u71 Z1174 71),Z2260,Z3323⟩,⟨Z665,(R (R Z1522 u26 26) u32 32),Z2383,Z3668⟩,⟨(R u65 Z849 65),Z1822,Z2607,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R u37 Z1875 37),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u7 Z314 7),Z4147,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1072 u69 69),(R u121 Z2096 121),Z3105⟩,⟨(R Z540 u91 91),(R u57 (R u27 Z1248 27) 57),(R u101 Z2313 101),Z3424⟩,⟨(R u7 Z723 7),(R u96 Z1650 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,(R u37 Z1907 37),Z2786⟩,⟨(R u7 Z339 7),Z1108,Z2145,(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R Z594 u74 74),(R u27 Z1352 27),Z2343,Z3501⟩,⟨Z769,Z1728,(R u57 Z2503 57),Z3926⟩⟩,⟨⟨⟨Z160,Z4086,Z160,Z160⟩,Z976,Z1958,(R u63 (R u56 Z2815 56) 63)⟩,⟨(R u1 Z392 1),(R u7 Z1145 7),Z2217,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z632,(R Z1472 u157 157),Z2367,Z3613⟩,⟨(R u96 Z804 96),Z1763,Z2579,Z3954⟩⟩,⟨⟨⟨Z247,Z4118,Z247,Z247⟩,Z1025,(R u56 Z2030 56),(R u57 Z2927 57)⟩,⟨Z455,Z1183,(R Z2270 u124 124),Z3328⟩,⟨(R Z678 u142 142),Z1553,Z2389,Z3691⟩,⟨Z864,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,(R u101 Z1889 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z321 71),Z4156,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1078,(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨Z547,(R u57 Z1254 57),(R u101 Z2322 101),Z3443⟩,⟨(R u71 Z736 71),(R u96 (R Z1655 u94 94) 96),Z2478,Z3896⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4053,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u27 Z935 27),(R (R Z1931 u54 54) u166 166),Z2798⟩,⟨(R u7 Z343 7),Z1115,(R (R Z2168 u74 74) u122 122),Z3187⟩,⟨(R Z598 u74 74),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2347,Z3519⟩,⟨(R Z779 u32 32),(R Z1735 u33 33),(R u121 Z2519 121),Z3939⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4094,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),(R u63 Z2824 63)⟩,⟨(R u1 Z401 1),(R u71 Z1158 71),Z2221,(R u96 Z3306 96)⟩,⟨(R Z647 u69 69),(R Z1496 u94 94),Z2371,Z3644⟩,⟨(R u1 Z821 1),(R (R Z1788 u3 3) u33 33),(R Z2588 u122 122),Z3961⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4123,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),Z2055,(R u121 Z2936 121)⟩,⟨Z493,(R u56 Z1195 56),(R Z2275 u124 124),Z3359⟩,⟨(R (R Z701 u74 74) u94 94),(R u63 Z1568 63),(R u63 Z2401 63),Z3703⟩,⟨Z876,Z1848,Z2641,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z889 u26 26),Z1861,Z2646⟩,⟨⟨Z290,Z4134,Z290,Z290⟩,Z1053,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨(R u27 Z503 27),(R u96 Z1213 96),(R u37 Z2287 37),Z3384⟩,⟨(R u7 Z707 7),(R u96 Z1582 96),Z2435,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4021 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,Z910,(R u101 Z1896 101),(R u101 Z2732 101)⟩,⟨(R u71 Z331 71),(R (R Z1098 u54 54) u150 150),Z2126,(R u121 Z3136 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 Z1280 121),Z2333,Z3471⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1703 65) 101),Z2486,Z3908⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z956,(R u101 Z1936 101),Z2804⟩,⟨(R u71 Z364 71),(R Z1126 u94 94),Z2188,(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z620 u5 5),(R u96 Z1432 96),Z2356,Z3545⟩,⟨(R u96 Z794 96),Z1753,Z2541,Z3947⟩⟩,⟨⟨⟨Z183,Z4107,Z183,Z183⟩,Z1017,Z2011,(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u65 Z431 65),(R u71 Z1169 71),Z2254,Z3320⟩,⟨Z662,Z1510,Z2376,Z3663⟩,⟨(R u65 Z840 65),Z1817,(R Z2593 u122 122),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3999 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,Z1868,Z2689⟩,⟨⟨(R Z296 u69 69),Z4141,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1060,(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z515 u3 3),(R u96 Z1225 96),(R u101 Z2307 101),Z3390⟩,⟨(R u7 Z716 7),(R u96 Z1639 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4025 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z919 27),(R u101 (R Z1904 u69 69) 101),(R u101 Z2745 101)⟩,⟨(R u7 Z335 7),(R (R Z1102 u54 54) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z582,(R (R Z1338 u74 74) u122 122),Z2340,Z3491⟩,⟨Z759,Z1724,(R u57 Z2493 57),Z3920⟩⟩,⟨⟨⟨Z157,Z4080,Z157,Z157⟩,Z970,(R u101 Z1940 101),(R u56 Z2810 56)⟩,⟨Z386,(R u7 Z1135 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u63 Z3227 63)⟩,⟨Z628,Z1447,Z2362,Z3602⟩,⟨(R u96 Z800 96),Z1758,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,Z1021,(R u56 Z2027 56),(R u57 Z2924 57)⟩,⟨Z447,(R u71 Z1175 71),Z2262,Z3324⟩,⟨Z668,(R (R Z1523 u26 26) u32 32),(R u63 Z2385 63),Z3670⟩,⟨(R u65 Z851 65),Z1825,Z2610,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u37 Z1876 37),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4148,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1074 u69 69),(R u121 Z2100 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z544 u91 91),(R u57 (R u27 Z1250 27) 57),(R u101 Z2316 101),Z3425⟩,⟨(R u7 Z725 7),(R u96 Z1651 96),Z2469,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4029 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z926 27),(R u37 Z1909 37),Z2788⟩,⟨(R u7 Z340 7),Z1109,(R Z2164 u122 122),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R Z595 u74 74),(R u27 Z1353 27),Z2344,Z3505⟩,⟨Z771,Z1729,(R u57 Z2506 57),Z3928⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,Z982,(R u37 (R u7 Z1962 7) 37),(R u63 Z2817 63)⟩,⟨(R u1 Z395 1),(R u7 Z1146 7),Z2218,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z635,(R Z1473 u157 157),Z2368,Z3632⟩,⟨Z811,Z1765,Z2580,Z3955⟩⟩,⟨⟨⟨Z261,Z4119,Z261,Z261⟩,Z1028,(R u56 Z2031 56),(R u57 Z2928 57)⟩,⟨Z458,(R u56 Z1186 56),(R Z2272 u124 124),Z3351⟩,⟨Z680,(R u27 Z1564 27),(R u63 Z2392 63),Z3692⟩,⟨Z865,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3981 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,Z906,(R u101 Z1890 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z322 71),Z4160,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1081,Z2112,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z548,(R u121 Z1268 121),Z2325,Z3445⟩,⟨(R u71 Z739 71),(R u96 (R Z1656 u94 94) 96),Z2482,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z940 u3 3),(R u101 Z1932 101),Z2799⟩,⟨(R u7 Z344 7),Z1121,(R (R Z2169 u74 74) u122 122),Z3192⟩,⟨Z599,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2348,Z3521⟩,⟨(R Z782 u32 32),Z1749,(R u121 Z2523 121),Z3940⟩⟩,⟨⟨⟨Z179,Z4100,Z179,Z179⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),(R (R Z2853 u120 120) u127 127)⟩,⟨(R Z410 u137 137),(R u71 Z1161 71),Z2222,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨(R Z649 u69 69),(R Z1497 u94 94),Z2372,Z3645⟩,⟨(R u1 Z823 1),(R (R Z1791 u3 3) u33 33),(R Z2589 u122 122),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4128,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1047 u5 5),(R Z2058 u120 120),(R u121 Z2937 121)⟩,⟨Z494,(R u56 Z1198 56),Z2276,Z3372⟩,⟨(R Z702 u94 94),(R u63 Z1569 63),Z2404,Z3706⟩,⟨Z877,Z1852,Z2642,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3993,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,Z1865,Z2676⟩,⟨⟨Z291,Z4135,Z291,Z291⟩,Z1054,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R u27 Z505 27),(R u96 Z1219 96),(R u37 Z2291 37),Z3385⟩,⟨(R u7 Z710 7),(R (R Z1605 u91 91) u127 127),Z2437,Z3753⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,Z911,(R u101 Z1898 101),(R u101 Z2736 101)⟩,⟨(R u71 Z332 71),(R (R Z1099 u54 54) u150 150),Z2135,(R u121 Z3137 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1316,Z2335,Z3472⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1704 65) 101),Z2487,Z3914⟩⟩,⟨⟨⟨Z153,Z4059,Z153,Z153⟩,(R Z964 u91 91),(R u101 Z1937 101),Z2806⟩,⟨(R u71 Z366 71),(R Z1127 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z621 u5 5),Z1434,Z2358,Z3598⟩,⟨Z795,Z1754,Z2551,Z3948⟩⟩,⟨⟨⟨Z184,Z4108,Z184,Z184⟩,Z1018,Z2022,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z436 u74 74),(R u71 Z1171 71),Z2256,Z3321⟩,⟨Z663,Z1520,Z2377,Z3665⟩,⟨(R u65 Z843 65),Z1818,Z2594,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1869,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z304 7),Z4142,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1064,(R Z2086 u33 33),(R u121 Z3039 121)⟩,⟨Z523,(R Z1231 u120 120),(R u101 Z2310 101),Z3412⟩,⟨(R u7 Z720 7),(R u96 Z1642 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4026 u26 26),(R Z61 u130 130),(R Z61 u130 130)⟩,Z921,Z1905,Z2748⟩,⟨(R u7 Z336 7),Z1103,(R (R Z2142 u58 58) u170 170),Z3158⟩,⟨Z591,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2341,Z3495⟩,⟨Z762,Z1726,(R u57 Z2497 57),Z3922⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,Z971,(R u101 Z1941 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z387,(R u7 Z1137 7),Z2206,(R u63 Z3231 63)⟩,⟨Z629,(R Z1469 u157 157),Z2365,Z3603⟩,⟨(R u96 Z801 96),Z1760,(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z3952⟩⟩,⟨⟨⟨Z188,Z4115,Z188,Z188⟩,Z1022,(R u56 Z2028 56),(R u57 Z2925 57)⟩,⟨Z451,Z1177,Z2264,Z3325⟩,⟨Z671,(R Z1525 u26 26),Z2386,Z3689⟩,⟨(R u65 Z856 65),Z1831,Z2613,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u37 Z1885 37),Z2700⟩,⟨⟨(R u71 Z319 71),Z4151,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),(R u121 Z2102 121),(R u57 Z3110 57)⟩,⟨(R Z545 u91 91),(R u57 (R u27 Z1251 27) 57),(R u101 Z2317 101),Z3427⟩,⟨(R Z728 u143 143),(R u96 (R Z1653 u94 94) 96),Z2472,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z928 27),(R u37 Z1910 37),Z2796⟩,⟨(R u7 Z341 7),Z1112,(R (R Z2166 u74 74) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z596 u74 74),(R u27 Z1358 27),Z2345,Z3506⟩,⟨Z773,Z1732,(R Z2511 u33 33),Z3930⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4090,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2819⟩,⟨(R u1 Z396 1),(R u7 Z1148 7),Z2219,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z641,(R Z1494 u94 94),Z2369,Z3633⟩,⟨(R u1 Z814 1),Z1773,Z2583,Z3958⟩⟩,⟨⟨⟨Z263,Z4121,Z263,Z263⟩,Z1032,Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z461 u26 26),(R u56 Z1189 56),(R Z2273 u124 124),Z3352⟩,⟨Z687,(R u27 Z1565 27),(R u63 Z2394 63),Z3696⟩,⟨Z868,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,Z907,(R u101 Z1891 101),(R u37 Z2719 37)⟩,⟨(R u71 Z327 71),Z1082,Z2117,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z551,(R u121 Z1270 121),Z2329,Z3446⟩,⟨(R u71 Z742 71),(R u96 (R Z1658 u94 94) 96),Z2483,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z944,(R u101 Z1933 101),(R Z2800 u120 120)⟩,⟨(R Z360 u136 136),(R Z1123 u94 94),Z2170,Z3198⟩,⟨Z602,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2349,Z3522⟩,⟨Z785,Z1750,(R u121 Z2525 121),Z3941⟩⟩,⟨⟨⟨Z180,Z4104,Z180,Z180⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),(R (R Z2856 u120 120) u127 127)⟩,⟨(R u65 Z424 65),(R u71 Z1163 71),Z2250,Z3317⟩,⟨(R Z651 u69 69),(R Z1498 u94 94),Z2373,Z3649⟩,⟨(R u1 Z827 1),Z1799,Z2590,Z3964⟩⟩,⟨⟨⟨Z284,Z4129,Z284,Z284⟩,(R Z1049 u5 5),(R Z2060 u120 120),(R u121 Z2938 121)⟩,⟨(R u27 Z496 27),(R u56 Z1201 56),(R u37 Z2278 37),Z3373⟩,⟨(R (R Z703 u74 74) u94 94),(R u63 (R u27 Z1571 27) 63),Z2409,Z3742⟩,⟨Z880,Z1853,Z2643,Z3989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438079 ok2438079)
