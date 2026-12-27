import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 12617810068) (lf 123709890977949) (lf 3350935)) (node (lf 1745045) (lf 105015911309487) (lf 61029808136231) (lf 3424627)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 8855513644349823500462) (lf 139648446742556)) (node (lf 11208532105) (lf 990909030104334484) (lf 1157561459784024256) (lf 123158724870216))) (node (node (lf 13490135177) (lf 105015642742935) (lf 69825364418591) (lf 3244363)) (node (lf 12282224791) (lf 11806208975238511067168) (lf 136905372803303) (lf 3408255)) (node (lf 35736342749209) (lf 761933) (lf 1153054011328954544) (lf 102266795671606)) (node (lf 128655344124075) (lf 119311441764505) (lf 3195149) (lf 16107823216))) (node (node (lf 2214731785) (lf 1126004372998013082) (lf 1585320401457250336) (lf 3539287)) (node (lf 10330428900450345582600) (lf 55531042086981) (lf 909419) (lf 17046683655)) (node (lf 123708011454623) (lf 62128917192781) (lf 17114816699) (lf 13893058618)) (node (lf 91277957943850287122169894) (lf 136903761928345) (lf 3522841) (lf 139652339056726))) (node (node (lf 1237141) (lf 69823350956079) (lf 6913024035) (lf 3424613)) (node (lf 1286173) (lf 44535120453701) (lf 925741) (lf 16644243480)) (node (lf 55528357404707) (lf 14698586323) (lf 1153061709118554302) (lf 125357211287616)) (node (lf 11879702701) (lf 16846151899) (lf 3260721) (lf 11879702701)))) (node (node (node (lf 2483200005) (lf 12617810068) (lf 123709890863261) (lf 3506497)) (node (lf 14295474325) (lf 140200551833759) (lf 13208364209916567142438) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 876635) (lf 7584211025) (lf 11543273516)) (node (lf 96768164659336) (lf 1540282755446358038) (lf 3227907) (lf 16644636744))) (node (node (lf 9887797121270329483268) (lf 12282282134) (lf 105785658223678075989245982) (lf 3178833)) (node (lf 18143619768341) (lf 1153027620231151776) (lf 15638257865) (lf 3539327)) (node (lf 53328528777241) (lf 13758931085) (lf 203416228479026) (lf 116560447045686)) (node (lf 3288702989) (lf 136903762043081) (lf 3260687) (lf 117661971955796))) (node (node (lf 5436088337) (lf 12953559213) (lf 141302345474209) (lf 3211615)) (node (lf 972865490711134356) (lf 117111747322053) (lf 7181459499) (lf 102264782405656)) (node (lf 123708011454621) (lf 101553901283135817486237712) (lf 3113052) (lf 125356808634426)) (node (lf 16040452267) (lf 9150562459341049888920) (lf 3326235) (lf 16644833376))) (node (node (lf 1728663) (lf 69823216705591) (lf 128658297356515) (lf 3408231)) (node (lf 103914654638235) (lf 57729796874249) (lf 630829) (lf 102265050841116)) (node (lf 1876133) (lf 1744981) (lf 141304358969585) (lf 139650862661696)) (node (lf 12953460909) (lf 53332555817045) (lf 3424567) (lf 12953460909)))) (node (node (node (lf 319495) (lf 31339772698647) (lf 53332690034775) (lf 3227975)) (node (lf 47832447000599) (lf 35738356228145) (lf 1071984270166769830) (lf 3391869)) (node (lf 14966579355) (lf 1925325) (lf 13577312605488242360368) (lf 116559775957036)) (node (lf 127555161342088) (lf 999917878962176198) (lf 3326211) (lf 14362001487))) (node (node (lf 1302673) (lf 171527639580696) (lf 140202833862815) (lf 3473749)) (node (lf 31338296188951) (lf 581699) (lf 136904835899593) (lf 12482723847)) (node (lf 53328528744465) (lf 778319) (lf 141303956185305) (lf 126456051843126)) (node (lf 3288719403) (lf 136904298930389) (lf 3277077) (lf 131955623329876))) (node (node (lf 11879456909) (lf 1564735) (lf 9445746397716005126304) (lf 3375457)) (node (lf 1269787) (lf 125358017413317) (lf 15772442795) (lf 10201194520)) (node (lf 8265006124671624773776) (lf 132506252353737) (lf 210015244632126) (lf 139650460008506)) (node (lf 1450033) (lf 6376104027) (lf 3178785) (lf 16644866148))) (node (node (lf 46730922074117) (lf 69823216672799) (lf 128108474179749) (lf 3211631)) (node (lf 121506572181645) (lf 12101532530700077006856) (lf 69826572574767) (lf 13892812828)) (node (lf 56628540137507) (lf 12544200348022960848916) (lf 141304358904001) (lf 15301640259)) (node (lf 12953460881) (lf 6510321749) (lf 3211577) (lf 12953460881)))) (node (node (node (lf 40133852274697) (lf 11437260579666835947542) (lf 53332690001951) (lf 3457353)) (node (lf 12282175639) (lf 11806208975238511067168) (lf 62129454243913) (lf 3506557)) (node (lf 1318945) (lf 128657491869900) (lf 1153054011731804336) (lf 126455380754476)) (node (lf 58827831877675) (lf 999917328870719638) (lf 3547567) (lf 15301640271))) (node (node (lf 1695919) (lf 1414164371814563866) (lf 1585320401457348688) (lf 3408215)) (node (lf 10330320810210796666888) (lf 46734412161093) (lf 16712081641) (lf 15033171975)) (node (lf 88521357631641) (lf 1827023) (lf 16712007896) (lf 105565599039546)) (node (lf 3154468903) (lf 136903762026649) (lf 3408153) (lf 125358687682646))) (node (node (lf 11879587985) (lf 69823350956091) (lf 6913040483) (lf 3514795)) (node (lf 1270064576834289691) (lf 117661570236615) (lf 876589) (lf 123155503644696)) (node (lf 6644097059) (lf 5839167571) (lf 141304358887615) (lf 13893107776)) (node (lf 62126769446957) (lf 12765570287955625000986) (lf 3326247) (lf 139653412798566))) (node (node (lf 10537345173) (lf 106115691372703) (lf 127558718357668) (lf 3457393)) (node (lf 4228128799) (lf 128107668906181) (lf 110621361578709332567638062) (lf 125354795368476)) (node (lf 15503581351) (lf 119311307415701) (lf 141303956119745) (lf 17046683715)) (node (lf 3959873587) (lf 6510321693) (lf 3359035) (lf 3959873587))))) (node (node (node (node (lf 872488965) (lf 1540260) (lf 121510733455517) (lf 3375425)) (node (lf 10537345173) (lf 105015911309471) (lf 13208364209916567371846) (lf 3506547)) (node (lf 4228112407) (lf 8560262138234951729288) (lf 9372026984762365821102) (lf 100067101294636)) (node (lf 15637733541) (lf 990910679573102740) (lf 3162371) (lf 125357748158536))) (node (node (lf 109961364504713) (lf 104465886920854) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 14429905047) (lf 1441187618644951072) (lf 16175145191) (lf 3441023)) (node (lf 53328528793625) (lf 14027432133) (lf 811091) (lf 105565330604086)) (node (lf 1417261) (lf 123709622509769) (lf 3162383) (lf 2031695))) (node (node (lf 3288473609) (lf 12953559227) (lf 1585320401323032608) (lf 3391835)) (node (lf 88520954912905) (lf 46734412128261) (lf 876587) (lf 85772107743256)) (node (lf 88521223381137) (lf 62128917192777) (lf 16846250171) (lf 116560715481146)) (node (lf 12819243183) (lf 9150593986187843240136) (lf 3195163) (lf 125359358771296))) (node (node (lf 1269909) (lf 69823350956063) (lf 15504023779) (lf 3457381)) (node (lf 10478164982626875818004) (lf 40136939708425) (lf 827469) (lf 139648178307096)) (node (lf 10773348923200854310916) (lf 1745107) (lf 1153061709118423230) (lf 126456722931776)) (node (lf 106114751783085) (lf 14967070875) (lf 3309873) (lf 106114751783085)))) (node (node (node (lf 4630683653) (lf 1499191) (lf 121510330736797) (lf 3522881)) (node (lf 1237015) (lf 7084410014100092207262) (lf 128108608413863) (lf 3187075)) (node (lf 10805829783) (lf 12175328519692063703106) (lf 7584210993) (lf 109962706092076)) (node (lf 127555161342116) (lf 1540278906820018198) (lf 3252619) (lf 139651399532616))) (node (node (lf 112710479126669) (lf 104465886920854) (lf 140202833862875) (lf 3375445)) (node (lf 13745439023113) (lf 1153027620231053472) (lf 136905372803301) (lf 10200743943)) (node (lf 35736342732817) (lf 14832738445) (lf 2056419) (lf 117659958689846)) (node (lf 846773498580123812) (lf 119311441666201) (lf 3293455) (lf 123159530176596))) (node (node (lf 5436219409) (lf 12953559197) (lf 123709622460577) (lf 3277151)) (node (lf 972861642219094152) (lf 125908377215173) (lf 16040943843) (lf 105563317338136)) (node (lf 106113677861009) (lf 101553901350691461298487312) (lf 2089087) (lf 126456320278586)) (node (lf 12819226791) (lf 9150593986187843141784) (lf 3391773) (lf 139653010145376))) (node (node (lf 115459056910484) (lf 69823216705583) (lf 1876069) (lf 3424615)) (node (lf 103914386186381) (lf 12101532530700077023300) (lf 1957999) (lf 105563585773596)) (node (lf 15369347237) (lf 1531274456545771588) (lf 141304358969569) (lf 14227767363)) (node (lf 11879686289) (lf 6510321755) (lf 3473719) (lf 11879686289)))) (node (node (node (lf 581639) (lf 30239992635415) (lf 69825498701915) (lf 3375433)) (node (lf 47832447049751) (lf 35738356228129) (lf 1908841) (lf 3416479)) (node (lf 12819095703) (lf 1794255) (lf 141303419363561) (lf 117659287601196)) (node (lf 127555161325704) (lf 999917878962176150) (lf 3350935) (lf 14362992726))) (node (node (lf 1433745) (lf 1531963) (lf 8265145767599913156766) (lf 3490133)) (node (lf 18143619751945) (lf 680003) (lf 16712016101) (lf 12885426183)) (node (lf 53330676293657) (lf 909391) (lf 140754200363224) (lf 131953610063926)) (node (lf 3288719399) (lf 123709622493337) (lf 3227927) (lf 16644735060))) (node (node (lf 10805715081) (lf 35738356244535) (lf 9445746397715736690848) (lf 3408225)) (node (lf 32437673631771) (lf 125358554316997) (lf 925803) (lf 13892780056)) (node (lf 8265006124671624741008) (lf 132505178546321) (lf 210015244501054) (lf 12885450816)) (node (lf 35737416622125) (lf 6241869851) (lf 3359011) (lf 139653278580836))) (node (node (lf 46731190509573) (lf 96114251522628260181950494) (lf 127558718603460) (lf 3285391)) (node (lf 121508719730829) (lf 128107668906183) (lf 69826438324327) (lf 116558702215196)) (node (lf 56628540203047) (lf 1531274456545656852) (lf 141304358772929) (lf 15435874371)) (node (lf 16174817457) (lf 53332555767837) (lf 3227961) (lf 16174817457)))) (node (node (node (lf 9740205138888510980100) (lf 11437233557518980268054) (lf 69825498701855) (lf 3490121)) (node (lf 14429659287) (lf 1441187619047669808) (lf 132506789404901) (lf 3539325)) (node (lf 18144022470681) (lf 5436448837) (lf 1085498367650955440) (lf 131952938975276)) (node (lf 58827831894059) (lf 123709622509781) (lf 3178761) (lf 15302516836))) (node (node (lf 113261375897744) (lf 105016045559979) (lf 12986944728738600452128) (lf 3424599)) (node (lf 10330428900450345598996) (lf 55531042054213) (lf 16175145161) (lf 15435874311)) (node (lf 123705863954589) (lf 1958095) (lf 140754200363224) (lf 12482797626)) (node (lf 7449468971) (lf 136904298930377) (lf 3424537) (lf 126458199326806))) (node (node (lf 14027071633) (lf 35738356211759) (lf 7181475939) (lf 3539297)) (node (lf 10671595675) (lf 126457663258823) (lf 925797) (lf 125354526933016)) (node (lf 6644129827) (lf 6107603027) (lf 141304358756543) (lf 116561118134336)) (node (lf 62126769446929) (lf 14967087323) (lf 3244331) (lf 16644964464))) (node (node (lf 1253525) (lf 140200686117047) (lf 1892455) (lf 3482023)) (node (lf 6375612447) (lf 119310502109321) (lf 140203907735787) (lf 126454307012636)) (node (lf 15503646887) (lf 990910679573217476) (lf 141303419248833) (lf 13422420040)) (node (lf 3691405347) (lf 6241820749) (lf 3391803) (lf 3691405347))))) (node (node (node (node (lf 2483134469) (lf 1540244) (lf 123709890928845) (lf 3408193)) (node (lf 117108525703317) (lf 140200551866551) (lf 13208364209916567371814) (lf 3539315)) (node (lf 6375596055) (lf 8560262142083443769480) (lf 9372022478413690945710) (lf 102266124582956)) (node (lf 15637733513) (lf 1761367) (lf 3187075) (lf 126457259802696))) (node (node (lf 24740957921293) (lf 12752183462) (lf 105785658228184424664121374) (lf 3293515)) (node (lf 118209782210711) (lf 141300197744829) (lf 136904835915977) (lf 3473791)) (node (lf 53330676293663) (lf 14832771277) (lf 811059) (lf 109963377180726)) (node (lf 26941055131661) (lf 136904298930391) (lf 3211535) (lf 2031823))) (node (node (lf 5435957257) (lf 12685107373) (lf 141302345490593) (lf 3490139)) (node (lf 119307280490633) (lf 55531042021381) (lf 7449960547) (lf 94568200896536)) (node (lf 123705863938201) (lf 53331750363153) (lf 16846119099) (lf 117660227125306)) (node (lf 11745452199) (lf 8265118743802991411352) (lf 3244315) (lf 126458870415456))) (node (node (lf 1728661) (lf 34638576148527) (lf 15772459235) (lf 3506533)) (node (lf 10478164980977407000588) (lf 44535120453641) (lf 827437) (lf 94568469331996)) (node (lf 1417381) (lf 14698602707) (lf 1153061708313116862) (lf 131954281152576)) (node (lf 12953460911) (lf 9224371956933029675162) (lf 3359031) (lf 12953460911)))) (node (node (node (lf 73735) (lf 31339772796951) (lf 1008927827197264028) (lf 3547567)) (node (lf 30238650343447) (lf 9371810785588751483038) (lf 1071984270166999238) (lf 3219847)) (node (lf 12819112095) (lf 1695949) (lf 62129856716849) (lf 11543371820)) (node (lf 1044931881714614408) (lf 1540282755446259734) (lf 3260675) (lf 14227767375))) (node (node (lf 112161730035853) (lf 35737953558553) (lf 140202833862871) (lf 3391829)) (node (lf 31337759301653) (lf 1153027620096835744) (lf 132506789388489) (lf 11543085063)) (node (lf 53330676293661) (lf 663631) (lf 1859795) (lf 123157516910646)) (node (lf 792728653582860428) (lf 136903762043033) (lf 3326223) (lf 125358553464916))) (node (node (lf 9731940489) (lf 12684992669) (lf 141302345375905) (lf 3318163)) (node (lf 972865490711134344) (lf 125908377247941) (lf 16846282987) (lf 10201096216)) (node (lf 123705863905425) (lf 114912724066449) (lf 69826438225983) (lf 131953878499386)) (node (lf 16040452263) (lf 9150593986187708924056) (lf 3522845) (lf 126459138850916))) (node (node (lf 1220629) (lf 69823216705567) (lf 13134550210374361710628) (lf 3457383)) (node (lf 121508719730843) (lf 12101532526851584983048) (lf 69826572574827) (lf 109961632350236)) (node (lf 1368103) (lf 1531274456545771540) (lf 141304358969537) (lf 14362001475)) (node (lf 16174686381) (lf 53332555816989) (lf 3506487) (lf 16174686381)))) (node (node (node (lf 1122313) (lf 34638307581975) (lf 53332690034719) (lf 3408201)) (node (lf 10256777031044749778950) (lf 35738356162593) (lf 62129454243941) (lf 3441021)) (node (lf 14966579351) (lf 1925327) (lf 141303419363537) (lf 123156845821996)) (node (lf 32438747504683) (lf 972895731106496662) (lf 3449251) (lf 15033172047))) (node (node (lf 1695889) (lf 1414164371814629418) (lf 9371954918371161129118) (lf 3539285)) (node (lf 31338296188949) (lf 811075) (lf 15638241481) (lf 14227767303)) (node (lf 53330676293649) (lf 1712335) (lf 17181909224) (lf 16644489270)) (node (lf 4228259887) (lf 136903762026697) (lf 3277079) (lf 139652204838996))) (node (node (lf 11879456905) (lf 35738356244527) (lf 9445746396616225063072) (lf 3440993)) (node (lf 50031738724379) (lf 56630687899719) (lf 876645) (lf 116558433779736)) (node (lf 2885984291) (lf 132506252353681) (lf 1720444884026638398) (lf 109964048269376)) (node (lf 62126769446959) (lf 6376087579) (lf 3178789) (lf 131956831289446))) (node (node (lf 1243008891927830532) (lf 106115691405495) (lf 127558718603428) (lf 3309935)) (node (lf 8117288054694580748428) (lf 119310502125705) (lf 69826438291503) (lf 117658213859356)) (node (lf 10847144907794593103878) (lf 121510599237843) (lf 141303956250849) (lf 16107044931)) (node (lf 16174686353) (lf 6510321741) (lf 3277113) (lf 16174686353)))) (node (node (node (lf 10268844169) (lf 11437260579666835849238) (lf 69825364451415) (lf 3162443)) (node (lf 100615985504407) (lf 1441187619047669792) (lf 136904835916005) (lf 3359103)) (node (lf 35736342749213) (lf 6241755205) (lf 1153054011731607728) (lf 16644407340)) (node (lf 10994736874783114616866) (lf 119311441764553) (lf 3227913) (lf 15435874383))) (node (node (lf 1187857) (lf 138001528627387) (lf 1585320401457348640) (lf 3473751)) (node (lf 10330428896601853558792) (lf 46734143692805) (lf 16712016073) (lf 16107044871)) (node (lf 106113677910169) (lf 1712209) (lf 17114816747) (lf 109963645616186)) (node (lf 7449468967) (lf 123709622395033) (lf 3473689) (lf 131955757547606))) (node (node (lf 14027202705) (lf 35738356211743) (lf 6778806307) (lf 3375461)) (node (lf 12550643867) (lf 126458200178887) (lf 7584129069) (lf 126454038577176)) (node (lf 87650737709102135901454371) (lf 6107619411) (lf 140204578824415) (lf 117660629778496)) (node (lf 11216124826914795126800) (lf 16846135515) (lf 3506479) (lf 139654083887216))) (node (node (lf 14295441557) (lf 140200686117039) (lf 61029942616103) (lf 3359091)) (node (lf 2080595991) (lf 119311039013001) (lf 140203907735783) (lf 131951865233436)) (node (lf 126456052433063) (lf 990910679573217428) (lf 1157564758855778496) (lf 116561655005256)) (node (lf 3959840803) (lf 6241820701) (lf 3522875) (lf 3959840803))))) (node (node (node (node (lf 4630618117) (lf 1343636) (lf 123709890928797) (lf 3440961)) (node (lf 14295441557) (lf 140200551833775) (lf 13208337187768711561254) (lf 3252619)) (node (lf 6375858207) (lf 8560262142083443753096) (lf 1974385) (lf 105564659515436)) (node (lf 15637717129) (lf 1540282755446358086) (lf 3195139) (lf 131954818023496))) (node (node (lf 24740957888517) (lf 12752183446) (lf 105785658228184424395685918) (lf 3342667)) (node (lf 1253401) (lf 1153027620231151792) (lf 16712016103) (lf 3506559)) (node (lf 35736342732825) (lf 14832738501) (lf 679987) (lf 12214460470)) (node (lf 3288703019) (lf 123709622509721) (lf 3244303) (lf 17046683727))) (node (node (lf 3288604689) (lf 12685107357) (lf 123709890896033) (lf 3162463)) (node (lf 720660063086346376) (lf 97926681079912863791333380) (lf 7449960491) (lf 100065759117336)) (node (lf 123705863938193) (lf 62128917192721) (lf 1144052309766652090) (lf 123157785346106)) (node (lf 12819226795) (lf 9150593986187843240088) (lf 3277083) (lf 131956428636256))) (node (node (lf 1269911) (lf 34638576148511) (lf 15772475619) (lf 3359079)) (node (lf 10478164982626875768844) (lf 44535120437257) (lf 6778626093) (lf 100066027552796)) (node (lf 15369347237) (lf 1761491) (lf 1148555359906676926) (lf 16644571200)) (node (lf 16174686383) (lf 1810525) (lf 3408183) (lf 16174686383)))) (node (node (node (lf 188423) (lf 34638441930775) (lf 1826911) (lf 3178821)) (node (lf 47830836387863) (lf 1581121) (lf 1044962122311188646) (lf 3375485)) (node (lf 12819095707) (lf 1794253) (lf 7583965233) (lf 13892943916)) (node (lf 127554490237064) (lf 119311441649815) (lf 3285391) (lf 14228774996))) (node (node (lf 9961593105864873607174) (lf 171528109367350) (lf 123710025162911) (lf 3424597)) (node (lf 18143619768329) (lf 565315) (lf 16175145189) (lf 12214255623)) (node (lf 35736342700049) (lf 647239) (lf 16779067602) (lf 125356540198966)) (node (lf 846773498580074636) (lf 123709622493385) (lf 3227925) (lf 126458065109076))) (node (node (lf 10805715085) (lf 864795044787617948) (lf 9445746397716005191840) (lf 3342687)) (node (lf 972865490711117960) (lf 116561924391109) (lf 16040943787) (lf 109961363914776)) (node (lf 123708011454609) (lf 132506252353741) (lf 210015244632158) (lf 16644522042)) (node (lf 16040583343) (lf 1794139) (lf 3440927) (lf 131956697071716))) (node (node (lf 46731190542357) (lf 69823216672815) (lf 125909316706469) (lf 3506535)) (node (lf 121508719763613) (lf 12101532530700077023240) (lf 69826572574823) (lf 10469629980)) (node (lf 56628003266595) (lf 1531270608053633044) (lf 141304358904033) (lf 15033172035)) (node (lf 106114751766673) (lf 6241869909) (lf 3522871) (lf 106114751766673)))) (node (node (node (lf 40133852209157) (lf 11437260579666835947558) (lf 69825498701911) (lf 3424585)) (node (lf 10256777044239291965446) (lf 35737953509409) (lf 57731273498697) (lf 3473789)) (node (lf 14966841503) (lf 1925339) (lf 1153054011731804368) (lf 125355869110316)) (node (lf 32438613270563) (lf 999917878962077846) (lf 3514795) (lf 15034081376))) (node (node (lf 1695903) (lf 1414164371814629402) (lf 1843297) (lf 3359063)) (node (lf 31337759285257) (lf 1613893) (lf 136905372803273) (lf 14362001415)) (node (lf 87046200935750735069642768) (lf 1695943) (lf 17181909208) (lf 139650191573046)) (node (lf 7449485359) (lf 119311307448473) (lf 3375385) (lf 123159664394326))) (node (node (lf 14026940553) (lf 35738356244511) (lf 1859683) (lf 3490145)) (node (lf 1270064574955225115) (lf 98531217785703672605851654) (lf 7181475885) (lf 117657945423896)) (node (lf 2886000675) (lf 1728595) (lf 1720444884026638398) (lf 12885549120)) (node (lf 35737416605713) (lf 6107586587) (lf 3227943) (lf 16644882534))) (node (node (lf 1243039678521843716) (lf 106115691372719) (lf 1044961022799544484) (lf 3342703)) (node (lf 1302559) (lf 119311039013061) (lf 110620845065368920025317422) (lf 123155772080156)) (node (lf 12282355879) (lf 121510599237829) (lf 141303956250817) (lf 2031683)) (node (lf 8855301943827497320592) (lf 53332555702301) (lf 3309881) (lf 8855301943827497320592)))) (node (node (node (lf 13490069641) (lf 11437260579116744491030) (lf 52232909938719) (lf 3195211)) (node (lf 118209782161559) (lf 1441187619047604256) (lf 15638257893) (lf 3383707)) (node (lf 53328528793629) (lf 5167947789) (lf 9445818464106941382832) (lf 139649520484396)) (node (lf 128654538801323) (lf 136903762043093) (lf 3326217) (lf 16107044943))) (node (node (lf 3288473613) (lf 1126004373065261210) (lf 12986944728738600452128) (lf 3490135)) (node (lf 10330428900450345598984) (lf 55530236715013) (lf 1925227) (lf 2031623)) (node (lf 123705863954585) (lf 53331750395977) (lf 17114816731) (lf 12482895930)) (node (lf 7449600047) (lf 136904298930329) (lf 3490073) (lf 16644751446))) (node (node (lf 7674638256168252833928) (lf 69823350956087) (lf 7181492323) (lf 3391845)) (node (lf 981886983952629915) (lf 1646665) (lf 925773) (lf 131951596797976)) (node (lf 1351717) (lf 14430150867) (lf 1153061709118554334) (lf 123158187999296)) (node (lf 11216124835161333678096) (lf 14832853147) (lf 3178801) (lf 17047683198))) (node (node (lf 1286293) (lf 140200686117023) (lf 61029808365607) (lf 3391859)) (node (lf 4228112411) (lf 8560262142083443769540) (lf 140203907735727) (lf 16644276252)) (node (lf 11879637157) (lf 972894631594852500) (lf 1157564758318907584) (lf 117661166649416)) (node (lf 12684927125) (lf 123709890978005) (lf 3277119) (lf 12684927125))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc421444238662108a212c3310849006e006801a85af004c16b434b865a0d2a213c331084d025e0078096812b003c04a495d850a257248bc575122d140619d8500886b0ce421a45038676140a219c3390865141619d850482230ce4088496184f615c4155495f86b202441c445a98b5200ba4aec5410acd250e04887448b0f161c000460d8bf61a4c35045fd8c1a17f22fcc69f0bf1070e02c81c2904b028c11345c58d3e20922c4c0d7000216242e2461f861613dc30f868d0ce100b6016894292b702941134959885a159a4abc90d0a91255604f839692a7108420e88608ba3174401742e188720b841c345e18ce617822e8c5a30d1617424a8c16708f116a633985a887bb0f741ef823e929f1d1c3a884170e8925361ac836c92970cec19b84909147089c112809d114525260bb822484ef09e413b803a83cb07c40f249478aca158c19d84cd044a05ec2804945850e0a2401d4943803a017a4a0c6950a9124fe1ac838a927b139427087ce9277118c246493988c624b249bc1f5126b007c0c8493386ba10441c345838d16160c00049318ab20892497c08b07151676343859c860f0f0425e8021060d24b627e848c9257126416a863b85d60e1c31b86128b2b165431d4365872a0e5c1b284348187014c061802292530aec3e9492787f21522313c62706152016481880505392496123843e8413091410449238a7214dc25b857e924302fc19582a2923f0d14177488b8452089c0e5888a923b088c0c0820692372464317c62f0a910c0e010830288bf117c23087f092330fc41b64917896e0eec29d4915811a1fea489c16d045124461268202921f103c1cc490d8c5e0db2485c57912130e9429b49078aee1ffa482c4b9096624043ee490381220862480c4db0fa5223616a848683c707bc0f1803a8b8304a422145bf911a16fa2ddc6890b7516662cc85c091ff0ec429b45a58b4a00ba47ec2d508b2120a47dc089040923e6030820691ef01fc38048f580c20812479c251044d23c61a1844291df01b410348ed814608a2475c15f040d1886310830a905b049c14e462d905a18b2474c4bd11cf0f0429c48e5826602ea471c3ad0a7123861f988dc91bf0aec44248dd85760dca46dc3ad0a6d23661df85368c47027c113458f8616163c31148d782da121a3fec6590b7d0cae3fe85ba827f04fc19548d5813e08a2469c41707e223462a988cf91561522466c4ab0aee14d231bc69f0c6d17fe121820284e700bc13985a90ce617fa465c25f05352326266852e918f079c01d48c582f6123a30ec09b072516162c2861d0615230e10b817302e21fea020c04300820a82088c11107c610d2460c359071122fe176804505d522f6129854910260a7a317c69502a31a24317410b8216054245dc269043122e60f9819288e70b2c23948b78c3e0c2a45ac42d0ac522ce20b85529163020c10248af850a089a456c4bd113910fe03f820487a70f541e9843e9157211c34748a984fa09fc01d48a787e2110a452c275044d228e0bb803a91430ee404280ca913f059c0c9489d878214ea2e5c6930b95226e0b2889983da064a44bc289044d22562a08240912701ec063480784a20902226c80708d905462268150910f059412488869123092410146638cc619ec318488f83d205940c9488982ee2222446c6590d31070e0e1888b821a00ea444c277044517362cc85cc83cb079401d465f8d26197a443c07b04010b4e182830306460b4a2cac5950ca922161ac836e910710b41c945c38d1a170a440c165040d21fe43f81e903da1d9243fc70703e61c6a43ec4b10a7121ee0b2871690f307fc3f0487787820edc3d9487586c601aa330c6890cc121ce0b4820290e31654317837290df1eac3da856b0f6521b61e083ab0f7d21ae0f9851e90d312cc29a48678a9e2196423865090c70e7c29b4861805e0c2c2d2868d0c3d217e1d8885d880e0df242dc49d0a6921660b4878290af182432bc6590cad2156298847106fd214e1dc853890a310f4348c6910d26194a427c35f072921360b4884b8102081a418c20500c608fa34ec8310d3919ae344866a909312cc29c45ef8b3217ba423c69f0d3921160408204908719ac34486a290831344234483f86c614ba41ec417087920ee35185e98d1217a241cc17b044a123c2488467039e140a41bc6a3106b1a2431d483386c214ba418c69f0c0520be1af8390905b1a4c2dc467d8a52152433e869f0d1d20ae0b4882980f6081a413c3fd0a910cae0a6803a805b0cac01648258cfa14a2411c35907fa0db22cdc02f0036168c345859a8b5b0d9c1cc4593805e164c2d6482187f210f240fc235034e0a6a40ec2b706dd206e0b584748c6707d400e81908b2f165c31948198266205e14e88158a92204e30288118d261a42407c3b90a6d20360b4820690170d54228480988d214ba403c65d0ccf1a7c33348058c06179634f85e4900701841144801813208a23ffc4b90a691ff634486068ff7000401785870d1a16922c5c0010b13162c2c447f98cf6198a305c5990c151fde349862c8feb0b3c23947f386aa07d428f47f18616189c2c8c0010b2616423f7c02f03ba168c34585de8fdb09240a3c165040504ee0a3813b00751fae251817b03211fa639e87490e860aec1b547e786820fdc22147e587da104421e47e385960dea3f0c07b0409) (ReplayFast.packedGroup 6 0x122c11440cd8a7227b43a28a1f01991a0e2ca8386819b1d3429c84930e8e12f439e83430d060b5439c88a1019a1d0c50e85490d2a1a6430b865705d6110c15b812d14360dfa066c3f106b20332450c7470e9a12f439e82d50686124c1ab80cd07e222843a140cd8a921a3c34a86990c6e185c32b838b05de110c0458015019922861f3874707f21ba40428383056e0d5c3a684930e820d0c34182d505d615fc30986370716022c45082270192014c4a24a1f897214e250ec3e707f20df450dc0850dd123f627788fc906f156c11347e989b61d22066c11901991a0e21b856d0d061d44277808b013e1d144a782d510e220dc1c64683897a1d04341814b11151a0e23d8a170e8a1cf416a84930d060efc1dc87470e860d0c1f887e905de0054063806d13e626444a747e98e860fc41ac86150fee12cc3f4468385aa14dc06685790ada00543a38751068613bc177868310e128660c280cc942f0eb43a08537121615b44ff8116942b279c1c6444186861102509c061072928462868550941f17a435188b286cb215c2204117872e0d9408b895a941b0b6c1d482d6871f0b641c783ad0d9208b43908a0b82f608a2504c0cd00c2033a503c6670c2528160b3867886f70d7c1bd4a03894e14e2500c4670a5d27fe25e82d686830d1c1a049fd9206149c1c449fb931a180c42388b293f312f429a495f897a22b429d86c9076a257c3a149f78fee0db24fac4830cd61a8c43849f386b20db41c389f18fee18e2331c66306d527be259874893db129c3a549eb86b20da43f449e985aa1d121bcc47906f214e24f3c63f0cdd2796253853493c70df419382d093c3118c24749df82d21d224eec25d024a0a724edc4bd0a71276608c80ce921b01bc1fe890d104d275e4da870693ab0e7c41749d3839607342b049d18ad624220e2c1c5033d037606e823e9373240c4dc895e918f07d446349cf8576116416a88850c5618c433385dd0906142417549cd82ca091410140ff81c6039c07f80290b4216922f5c6190bd5107e1c6858b0c42107c2c649cb83f6161a4e3c2cb138e11da4e4c42d105d271e296837e90e3105c2a7445b82d6244216ec06f07fa21c441342c183f218dc1ac895f129a10442e2836b00e2116c16082dc938b1a6432b869502a21a3c31b83f106b202a44a6869f0e0201b44e1c24b040918b631680bc898708d411b84c301ae172431349c186b60fbc4dfc9a90a9107be12481ee937b12c44ddc3bb0a7126e631f85ec90cf219c21c49b7887e1b924dac24d087d1a464138691135d26ce1a38131114d26c6069811b01c526be1a189ad8252229a054c3f106b2105c48c8389015210f24d5c26903f222cc41d8902903315b429a426787e22062132c26704ca1632438c8710d2926a634a815106d5269e03f86fa83df0aa415681ef115126961fc86f2934707f422e85aa912305ac44849a184d215424cfc5c301ad2676360877910c1266e35e877510c1266637e824d0e35265e37b824d0e29265612582490dc903f607e82368c8701fc37b42b3865a0cc421c42af85660abc1b5419d898e0672307c60f0c8610a24c9c27b0449264613d8226931f103c2a9498d82660a724c5c34f08a126261a88450930f022c113426f84e209bc2d24585825a0a721f4c3e908790036007800d017d0b7631385850b22183c0fe82dd058d2616196833108810c76322836d063a0dba4c1c2b3055e0dba4c0c12104ae0a724bfc121020a02ea4bec0f901f6154a4bdc3330662153a4bcc26b09e215424bbc6a50c32120a4bac2590d0d25ce277868c894b0eec2524971844a08a415288f4894b129429c496f89620ea429c496d86b60fa41b6496b802a0302416c259105925a61c7822892cf0e941ca40a5814a0e524b2c26104c616324b1c6310ff211b249bc259116522de0b68802912b04cc09386f687230e2431b85b6814b029421a83908d3f01bc1f9836c8d27123424781cd0a051a362a7868b906e0e1a344c345067e1a02343c4ef0aa11a1622c84868d07185c35146818826106c4304461832e11840ae467f898e00bc33a84f68b7b17742de43418682218233dc4a10a6919e624e867388c611d2336c3f9025a038a32cc76f0f2a1ae43fd464d86aa15bc22a464783aa134c430460186aa15bc29045438b26193a1eec3dd0816037418c8543047d1756232852e8b070a1444a42dd88ba17120b1c5830b16175431084e302c50b6e19b82dc85b30cdc16c42d7866e0b6a158c32f05620b5a2ecc6010bb1172630085c88b3f18042cf430b8c9a0c2a017c64d005d000633980008be71a1c2f945d78d0e175a2d9c6870b6516be34385ae8c231a1c30846458d1a22da2c3c68d0b0d168634685a08b471a2c2d146438d16191a2e7c6890b9d185e34486168b571a4c2d545a78d26169a2fdc6930bf50f6632c83d88c7f196431f461b8cb2186a312c67b0cf1186633d866c8bbb19ec30c415d8d3e0572294c6830a51174e34285288b9f1a0429445ab8cfe14a21ecc64507b1169e32183d88617189418541c18bba07020aec5d302b904262e78108805f16ac01745a38b4600ba2c6c5a7005d00062c68000922b003c48a461f8666187a22fc2b508bd166e006859a821712ec49b405b80b6042a45dc1f9117505d6008817489f30ccc27c4349865a0d22163c2af058d13de19984f68853)) (q (ReplayFast.packedGroup 6 0x1ff651f874c872303e4138c74502370e944848575140a1d3207cc0cd0e4203e42938117011a0e443a3811b04e202fc1d883bb0b6e1d0c39e863713d60e243a58421146627921c8c12308320e4405f4271819a1c8407c8527022e023408d80bf0b6e18dc1c484210ea215ac29b411b822e0464090811b0e721ba42bc80fb84960ab207cc0cd0e42045c04682710b6e03e448185ed0c7e02f405f806d0246046c07d87470dd226e41c4874306ae217a276c5790a7503e60668721022e023407c80be84e303343908117011a179431b890304ba09c408387390ea215b44af873d13ca1d2c16a838c868317b42f487fd0c7e195c35180bf071221c4098835d09da28ac1a083f5087118f6125843e8bd7024416a863d0716149c291821b0bd6121a31ec6410c7a17bc30c821b0a4a121a528c133149f0fc421e49fd8a960334390811701220e143a3894f11661aa435385ef0c7e27f2525c527071521962a98865087904561af839f13aa213c509811506fa0f6c21a4a438e86099c08b4a418aa220ec10e49eb81220b5449f49e981122172471c117019a1c8429c829b07620e7c30387470e8a16ec0998091017d161e0388586857b0fbc4304117822e1cf447486c8822f1b2408b82bd0e8e0efc51d481b908e1a1a3a0c8ab0d0d0af615e874b094e238c3a289e910b6117c23187410ad2206c3a649e9948614e2471c2bd0e96129c47142bd93d612cc47189eb057a1d0c4b9c3b910910af63a282d513d6033439084370d621cfc1f8835914821d3424c897313d224fc10882bd0a9127a631c863d0fee17744f449738e8a1d444a78972948312cc21b8a40947b15a429a49eb819a1c8416f8749092e1fa4471874505aa214c3a183f113d628f4315821105d318dc49f41178d92045c52586250e8e28fc3a682e913de1ce251fc5690ffd18962b588d885d3292c066872105d2096c51f82a303b6189251fc0cd0e42096c09a86258fd20d0c26986b10e761cfc29a853910a618941d687430c2e1d141f886550872137c51f42e985360a740ec812d05d1292e3a08a3b8fd214e240dc4e109b61c1440d87488fd312e425987e90e991d061d683bf07721d0208bc6c90c06181430386090c6e211c3fb86170cae0b7c5278739022e20642b684b3147614da08bca23075a0efc1dc8a4b0e8a1d1c3a183f106b2045a511ca230a6d293e066872113d21d4412f85530aa2292c29c8a4d894e12e43a584ef0e99292e1d683bf129d27a616f86250a6e21a451d46258ad615a43a3874d0686136c3a481690966189423c86790a720adc3a583ad13d20baa51dc3ad077e0ee43a2874714761d0a524c54906420fac3104a478c0a204430188470aa615442a483d109820c8431347418e821d0a522c29b0546277412d813510c1290e3a48385077e0ee43a184db0e9a1284520c5350ad21d0222fc49d0a710af61ac82d50d1e1a5431b866702a224cc243836b057a0ae422f49ed89de27b2341c683087128fe20c841110c128f6235845913d6121c51cc6190c61033606687ff14721d3251dc3f113d528e606688690fd128de2558534946b22141b9874507e20e943a348d78cce235c1144a338ad61d42518c06d00de270c3744a2f897a28b61da8538945713c4514c4ed10c1246e1ac83f1123521464288548944f211c2a94a25853a0cac05f4a238aee287e4f7874c93ef04a441049ef89c2136c38288910e91033606688a1040e01b4040807f0e861ba44b7c3fd0c5e2532450c1650b5b05a438284e50e9114462538490871f15640e7828c85d31ba44da8704819b033436487450a221d342bb85750e721d1c09988a105d212e429c839f0e860fc42a486990cae10f4207838f0a63028c2d6438f871e283205bc2e7016e0dca174c8a10e7a14443a685690ea215dc39c80cd0d9215d43a381330e8a082c358873f12de14c41cf874307e2099c2a482630d1e1a6c34c86670c16166432b82a3088610f40e8804b0a9a25942d989ef002a0b9417487eb03221d2c0b6848893df025c05f496f8a22287c3a648a18a221d343a283a9096e14e2288c8a10a221d0a450c745073e281234bc9f70ca51896270870509322282288c74513de1ce42bc874707e215b43a880cd0d921ac439d873f0a921a5c34c86250cae26cc4b78a210e7a0d0c221843909b6048c209874909be134c27088610e0a13c40b385110cf212643a54a218752276a4b7c7e9019a1b243a289ef0e7215e43a383f10ada1d442a486990cae26cc347884712de1cf41a184390d621cec39f84df09a613843408705036a059c34386790e9527be4f78a21142e1d1a510c9ef019a1b2429c813307520e7c39e87430686229e1f888a7143b194c50dc8110a91285e1d28538819b03342ba874d077e281629c89ef89b627ba4f6c687118b210c2444837877e280a066c747019a0ee43a183ad0e8a0f0416c873d0a621d042b488370e992286502874a906f1cf41a1835907e2152434786950d3218dc30b81510cae27ac48c836b088601b408c8837002a0b8c063808b127d20de1a188370e96118c462483789320b5417747418e8a0d643a383f1129e152434786950d3218dc0a8848b8cae045e170836a819b1d0429c80cd013e129c245874d0ad212dc16b8116891714e4066848b094e141c2bf89ff013e20dc1cb448b813e1d042b68117142e) (q (ReplayFast.packedGroup 6 0x1bd41f8882702521a3c34c88470cae284422147e98122177c39f85e70f56140c321474989c21c0a39fc09104d2283c2ef45af84ee16ba358c4bd13f21ac439f8a21145e1f043da835904061d0e125890d0e011cfe28385390e0b0eec2bf46b1897a07440c5849b0ad615b45108a2f0d621c143ad875f0e771a343ae4705845a0764374872b0e521cb43818359121a246c373806d0de3093410046e982ee25142d746b18f1e1e4c3cb868d840e191e036891a8b5f16bc01d462187f204a442845df83f209a410f45af8142089a2d6c0810e51048e0ed80e301aa048a2c8c70303b21cca281c811104d126e25e8467803e064a06bc5a90b8e035c11b442b885614fc2b14055831601540c7438987f221420e7c225039e1564114806907122324281438988ce08942ac8502864305ec4b4851085eb05ec11282290226129c29c89e5129601840518207040a25c40b283410642064417a851107120e3a17ac2f505b10e26253817b0452252c4f28099014625c41128061040e05941028341064206440b48113050200ec00f82d90a2220e427585750712126c299c7d3094b139438f449b844a09442a886a10d4e204432b849b09ca15241fc871489371b6c3e187b90252105c41043898df213943724341850a093a190c17b044a08a408988c701462794253883905b212942bf42fd8de20c6214ac2d5082e27d4291868c822f05b40c440cd836e06cc24240bd82f60892059c1f3031502ae24d8938811b10b42b7855e80ef14742b28355086200ea020c7e9019a1c8408b8041045a1ce403b8295019a1c8408b8041045a1ce405389ef14461d342bb852100ae0bf40114077819a1c8408b8041045a1ce44f788a111721d32020c7e9016602f400a80410e7215dc3a684e109b61c143a481e9113d01060598077017a045c06687210d621cec39f825f011a180c34788cb131a010414e85490e8e0e24090832107de15d4323874c811b01dc066872104be02f400a873b0e7e179442385530aa213041a081d1119618143fb88110a920c841e8858f0c9602340b688a1031d02360668721017a045c10e82170122023405585270e8a108c48c885e868302f400a88a103250b8e0e88190816701dc066872105c61ce412f80b3108e15445268534816701dc066872105c61ce412f80bd002a045c301862b1196263414e87e903a21d1c1c480b30a76064c1dd8a350e7a0aec4ef42e3817a005414a87e9111e16b40c9429583e6287a03bc75100ee0d0439c407780ee074405e8015147e1d340ec870502ca1fa40c9427184b609742c985a30bbe15241f583f50c8e189c26c81dc80ef09c430288630e8e01dc316874280ef218c3a38117026609c430486570c0e16ec05e80cd0e421cec39f836914760e7c1da87450e7a024400b80bb0ffa04cc26983430882110c20883f907ea18842d7807684e3045c08d88630e8d046e09982a281f70b8c2cd40bd81f602f413840f9894e27fa05ec0cd0e42045c04880fb02361ce407c89210232049c3748295017a01b42c887430762101c42e838306ae0adc47187510ad614cc2278455094e12e425e840f067a1d2c3a6892b0e79238e0668721022e024407c811b0e720a5405e85910e86097c3f488e28b23033439080fb02361ce407c81170d621cec39f807110c61d4412f829b148e180c2c885e503f6240a14ac0fb02361ce407c80cd0e4216ec303829b04be218c3a840fb82361ce407c8117019a1c843a381330546181c2dd80fb0fd2045c07c811b0e721d1c14a885f8e861fee1cf8538852b04cc151862d0c09086e2c7864b0851046e4838a1e81f7250c05f40f981f21d1410d80fb00da1fec39c811b0e8e0a544068748852b0da4066872109b6290c3a6825f147e1d4207dc117043603e43a280fb0e72217c2dc86a101820a540998747074a242429c856b0ea229342a8485f8c5a046c3a3462d9022123a07dc117043603e43a2890b0e8e0fc407d80c1143616e207dc117025218f437440f98436074408b80cd0e42024407c87390ff618b43fd8359129a24641fe87470dd215e40a480fa8ff728c408b40f990be1d3410d8117019a1c8404880f90d621cec39f8a3f0ea2097c4fe89170aea1cf44f2874b13d6190430585990bde0a7405e8219043a04bc03881fb03661fea42fc117019a1c8404881d90e0a217c0b289110dd2049c51248638ad61fa429a485f8436045c066872101220a5412f80bf0ea216dc2dc86371022218c39e89eb10be1d2c3a3894f8ad62792431c9db07761d1c247c3f10a91086e3a1821b07131d0c3a383b11475086e21b895f0e72218c517821b06831fa440c421b83a210dc08b87450e7a0b640668721012203e405386b10e761cfc3a8894f13fa06d4502874b094e27942bb874d068228ac1c48527043605b40c8848f0a22119c2818a338066008a515c8350d46142e2858870940b0b541c686410c7220d42cc88110d4602fc2a4887102620fac1fa84f310c1218e1cf8863145e14e42b684a705ae04524afca2f0e7a217c3a2839f1475217e08b813301f2033439086b10e761cfc04880bf0b76181c32a829d04be1d4451f874d03b6110420881228d3b1a744c6439183b6048e26f864681f307441c88747147603e43a283a90e7a0e7c3a180cd0e42045c0468123017e16ec32a83f1149e110c20d83430ea2) (ReplayFast.packedGroup 6 0x2a4252820b045e17d425e8539077614d451781df14421644125824305ea010440c88630f521e3435a87af0de6217c20b84ef07f209ac1368867068e16a2431c24912be28aa40cc7b70f561bdc3f3c3591219164625e84a50a9614e41dd81df1442080c1028873087e018411387e704a216443a1c4db0f8516464318a0e894b129405481df144212f451782910eba1d6c3b485350ad61d7c471891b00de1bac12684ed89c21c1a148ca21097a206414887c10f6a1f2c1ac874311c512960548a21094a1c8c39582910e5a02c44b844a583be13b42c884a4852312f4148485f8de61eac094885e8b23152c51084bd145e14d42bc85910f551f9e1da88b90f5512962a584a489db152c0ef8507097a1c1425e8a2103be0a4427687b706b224344ff44ed81621db435b87910c7a1bd42768041139a28aa276c12907e209a4413890d10ca1a3c34c835b0836211c32b89790aa226cc3f38a288163105c0584291877613b2054c1df015208b41488a2f13b61ca41dd87ab026628bc4a18251044e23e4518c4db0f5923e60b488f89287276c1dd8a2f0f560a7c3028811124e138437989b50e21245e27087108523077c054891712860a42515c4e10e25250e51089db07761edc0998a0f040e18b4302829f04a2250a511c4db0f71283e0b481650f721374389434180c20d041134917922e077c27084db141e1c5c0b4868c943f27344db4a0f82ca1a32502c2470409245e48b84bd0a6a15ac1ac81df140a13844868996940b276c1dd820302d205943e184dd0e2927f61dd89da922f0a3c0ef84a58a0e12f438242c580fe1be20efc4bd0a6a077c16289f513de223c20b89170aee1b2c0588a2f0ff902c61ac84a5016a02c44d28918922f0b144f7888f03be27f4517868d0f610b160ef82c5122e1f742b58a2f0f8e1ec434689fd82d205944ddc5e10f9d250e0308226922f0b140ef8917147e1f2c51787b50d1a142e0b481650a650b160ef84bd0a16250c4fe89bb058a059446449fd8dbe245c36c4943882e250c1f888d313bf0a4c428494389360b140b28a2f13f924e645986a110221ac40b2889e8d63081c044854907f21b0a285c1df0a161b7c36d891702d21b64346849a8a17077c28581690f9e245c51787c30f5a04cc20b84a48a170b140ef44a587e22812162c4bd0a72081c51783bb00da0b143d5835912ae0ff432142c580da04cc20b891b00fe0e2437941df944202a425e86d712721ef41488917145e1edc3d483f103be1ee40b4820700da152414bc69502a20dcc15b847883bf28843de89170f6e0fc451f87c1127204cc3c882df03be081c036854910a218b434a841b0c0a16e43298151053e110c1b9825104c20b14113808b017201142cd4291845a288439541df82ca28844a140a9852e142c4fc80a902d2059451086b1129612f429c83bb02d228bc0ef87c313be1f3c3d68291147e218c3e941df82ca077c2528a3f0bc1281621e86510ca618dc3fb88c1015a25320efc16503be1786272871a83bf12f429c8165145e0eec464820b0aee281412881b50522089c112822f0eb202840bb85f50076178401e81de940b218c4fec4e50e211ac64fc84bd0a720eec510829702ca05a451789fd0ada136c3e987c30f5a1ac43dc49ff8dee190c4e149fd89b61d840ec871693eb17fc3b485690ec927be2ba85790ec9277e3b085770f9d27163ea85770ec526964f888c092731d742bb87bc8153142c0548939045a25c65178728927302a44fc84bd0a1624e42b585750af21c1249cc539076a0ea43ad87ab0ada164631e88b8858309a434340a9897a14e414b89f90a160b7c1dd83a902ca05a449c894b06b202a4396822d0ebe092c48686f6815305940b483f112be152448d868f0d2a1a64037863702a2195c05482af056625a451f85910e461acc3b086eb058224940204591845a16424b4c769045a1cda4afc3f10ada27142a449399272252e3dc894389ca1c4a49cc8e312571c54490c4e50f85242e102807f0dd5238e32382049193139438a48b98f6a1ea437986e9882e1882285c50b0dc61ba451f86de8dd30a5c28586e3097a1ba440c86ca914305a40b286db113f1394362426f84de169420d85528dd307640b286c48a1727e451786d513b60eec1d486d90dae0fc428586df0aee1ba436546978d2e10f2374c29111a5142e20b850a8d63105c1f8850b8a161a9c32b850f08710a5e14b89db07761b641da86d514421a3436b449b945e1b5214bc6b1145e12f40e8818b093614e4510853507760a5c2ff86e90ad21ed43e0868d0f951ba63b287a10fba08b437487328e77028401d45ff8ada15dc3ee4297897a14d40e88539077628843588a2f031605b424d82970ffa223c39d85ff0aee01043de87a10e7e1ccc0bb85ae911f1d7c2bb87c690c7105c1f888b310ca1a8405a87f712991ff63ad85770f610a5e1488297045a1ff43b686b70f221ea43db872b07e205ec103854910a21eec036807f0d1e1a6c34a841308361bd442385cd02a215440738373036e13cc01f831f10c1217e3d586f3082e0fe443247fd8ffa1eac103841710ca217603f89a48ffb0d64469890d0fd3190c10346b1897a141c358854b0fd21c1629c87050a691fa63588a2f097a07440c5816d0a6a28842ff85790082080c103824904960a9403082270e9209a43f487b70f52)))) (q (q (ReplayFast.packedGroup 6 0x10424d86b30e461c1c1348235032a035a24dc22d04b2126c357870303a6035a1b0c7fb135e105c3108347128205a40b283410d6208b42728702868f1b9c11686ea864b125c342423d899a04543ff8575120e12e417480a90a720f1416c84b90a7215d40408207040a05a40b2823d048e0c941a3830f06c2100c1bac2d107010d1e1a383e706ea151c25f892b0e7604cc2fa8533065a21442a484170d1e1dfc3b687bb0d6e211c10786888e771d84358c4e50e0d17d609985f48a8f151c4044347868e1ac42a3883e8d630c44168854586c60e021a3c52d08d20e0418882d0864b05ec1a38490847b12e417a824f06c61514192838105a20c44191823c864b0c942064545862e1514419432586220c9411ec4690a5e08f4112817702fe141428d44cd822a1ffc2ba84b90a0e0ba405487fb099a1ed43fe87ab02660d9c0518229044e05ec12882d70a62103c088886510ba01aa266c1150ffe15d448382e9015213343b487cb014608a40bd82d70a62103c352c94314a113362668251104913363ff8575120e0ba435284cd07fa1bdc3218205048e0a361b380a30452089c0358177021e0a32352c3f1099b233c25c80a9099a13ac190836701460b5c4c78398899b12e417480a90aaa103c26683210d2f0b5c298405580aa1a5a30cc207121a269a266c5f311da05dc28284cd09960d9c29745f382f623b2190c3210a7114261a2813508850ae624b84591119045608a820b05d21b8c3ff85750db2241c36580a9046217c42f9850905721a8440888a10a921ac41f886d48a131b4c35586d104a225941138225007a05dc39d42b9897214e42ba86d90d9e1b3436888b30dae0e7c36a83f10a921a540a88509040e01b446e837312da1b6c15c82f10c8a154427986dc8a1305a436d80a30a1208a40bd86dc822b0ba437187ff0aea1b6448386cb01521b3c25c85070d8e097c08a86dd0a720bc436d86190daa0aec1f889c10a92286c34786950ca61a842fc81510aa20dac1b9852700da081444f86cd139a093402086c3046a04b426381bb08860cfc30f4619873e24e436b4615849a23ea178c1690cf1045605484b908f6045436d816903ce11ec17841e78326079c0c742f182d200ce25c8023006605f402a4115815211ec16b82e90dc61b1c48386cb04be1ffc2ba86d90d9e1b3435586d10972125c30c86d7022a1b5415d83f109c6139426a8a1b0d8a1854350889b0aa6083c00a8681068a0bc230cc459092e097c20b88b305aa1a9c352863f0c320e344d9c211090d229e15d846c815b0b5415d849708b202b234bc023031d079e0f3817c815b02b424345e18452044c11240ad8cd219bc3fb863f110a02b449f43418ec208b439742e9914e0d0443480a905d226cc51f87c70f0e27943ea84e50e36059410182071332020449383f90f62142434a42e9914e0d0443482e9147e1f3c3f685e085d30d044348697114e26cc0548a3f0a6a14dc4f289090eca1e1c24983b10faa1ef411687b108b20b5439982bb05d2081c03688850c56018446b42e98926057c0c1846d0452197404582e8936728fc3e748a78d2e0d0443480a90a6e26cc26d8761114e0ec448487ad13c621a43dc8359121a0b12453c7830f860d0c09988a7078a02044f1c20702ca217a453c39f114e1eb24d9c34109b626ca294c38b0c7e14a24d9c8690fda217a4d7c75d045a1caa4bcc72d045a1d7a4b8c729045a1d6a4afc63f0cc920ce234883292630b540488a15090522e603682048d2f0d043ff86df0cc321a41174341815215b42b4856b06821b3c36586df0db2136c36d81690cc22504361466186860fe409685f5943a110a2c8c9cd0d8912964f1837e8683129405485f50b221984259820704061a5c1a0856b049a136c3e186f90d2202043d6469789b61e0a1a0c207040615b44a083408cc312cc45c4591896615a43c387cf0cc212cc2b487cf094e1f542b587c7040e02042c887b08beb129425985690ada152c47189f5045a1cca2d6c089040d12962b5856d015217d434b8867126216b43af820700da02043ad84a50ca626bc4a086ea8b5b08b43968343040e16b409988a6928718b4329494180fe081a498c16911c709b411688d389b61cba433c755045a1c9234bc8670d2d22e60b2886290cf05940b4886389b6217e27087168d2f14e434b820683ef062c02a81f6903305dc14382248d2f15ac040806500c201fc1e2822705ea156c50683988beb14e42b585690a9602a44fa87c7045a1ccc2fa87cf02d2081c04083c50f6218b43298a51081e028c1b3807f07320bd450645f58ad214e42fa87b10ad20204103866182ca17822fac5690f0e15ac3e38369078a16443ea817b12620c822c8c3f11282142624b84590576054433088dd08da01b447544a587e21fdc46e83730ec20adc270847902ce1c1a24dc25902660a7a1a3c2250452044c1c7429189aa2182107c26109ea15420efc12d07e61a5a054c0a903be27f436c41df81520a443718a210dae077c24d8417068e20d4460808b11a6094410782270d8d0d1e1f884170caa1a8c21c850910e10a4605481df097a28bc29a86d50ad61b641f882910c5e288436b835911de2462148c169045f136c36d40a983be288425e80a90a7228bc1dd822f05221d743ad875f123601b4103816904db136c3b0422f897a077c283854b0e0a) (ReplayFast.packedGroup 6 0x74088807b01320c5406449298222239e03d8970913312e444c44c38976130a46ac227044a022c0b688c785720b5450a44c386a60c121f4c07b0197027c06580c900a60c520c2c41307d1044624e81110f961f6446387c111aa01ec1dc87b506b20f043c5820702be05a43e984970cc606141f98700830b02641e0878b05aa0ee43da814309860054114816d02ee06040c2803b01b601ac29684750fa6125c15d82b9140e0bb246ac1110fbd231e1d687de8223127408883ad07820ee446387c50f6e1e043d58099045205b4414844d82be05a43e18459092e0aec22682b8892b12cc25c87c3092a1f1a463c111118e01ec1dc820702ca05a4024871109ca1eb2463c07b075a081c0b281691295130e26180c6847b08f43e7411182221f2209bc29d0536011c0e9813682231274088487790561f42088c11110ee0124436411185ae04441e18087040e22a60b487d1114705943c9c4e50e39044603d8110828700740a180c6827304e43c948918aa2083c27986808cc7116415d866308d9222e37f83b90de521563df83b90f5120e620b8389825a0e2221ec00f002624fc35b4125824a10f224ec17b1001122e1ac86a10d4e1fdc31f848a852b127414a44c382860c52088c367014601ac088853081fb03f426147a58a7214dc250857e8f4301b44ab409d813a225a06ec54101b904f60a5813d0075014602880f48f37026c0654797875a14ea12dc25b03aa0a6a3c9c14300751e3e2b4856b0f8d101620286848eb314fc166470f80760ce44ad433586720cd2382c4330acd11161df8705013e288429c853705ae0e5c2228a1911a91c160bd88d4810b0f9c1fc837d010a1bfa369c7f30671124625184fd092109ce08382728bab14f42ea45af8a7a13ec2b344778a7e11dc166c2cd0631023627e808c8a671504297451789fe00ea1b2c2b706c90e0e0ec811a86cb0f9c1c141e582660d9414e4035806a0792255c0350b5d0a0601a828080ef00d403b41ef806a07ba1eec035118d0c6601a8318867700d41ee41e3806a078a13bc03504ed070e01a81c2867300d44a24337806a22a219ac03511450c5601a888a827f00d409f4313806a20e201dc035007504ee01a813a80bb015c02e8190861b16643058229044a022c12880bf0542005417142fd8fae12e43ea42cf894e214a145c2b705aa14ca0fbc13503b60a8a0c7c243108903161b184a4807305a44a0403782ce080a01ac03509561e6a01ac0350eb20b3c27088910e1d00d6167803509b61e6a01ac28f059e141c01c8037006a0ce419d87a509660bf418681690a7207dc4e6828b0626063c06280230e0a0bec2b3852b08ed0c4e19a893a83ef0cd425982cf0a0e00e40be81f6861b12ac406879a85fb12ac3cd8169040e0c4c18a830d12820bf4036833706720204298878f12de1e4a255c4db059d117616a838686f3021c429820706c621520aec45d02b90cd624e8928859f0b3c3cd87a50f420cd419d84b90a3607b4272870e859f1e843d2833b066a12ac28b85770eb215d43cb851b03a20c344738169059e1b4c08d82070c0a0de4316878e91cf1e843d284ab061a00cc167c16908f2239c42982ce92f3021c40649718132032a4b4c165041111c61c0837d08e20be4168496782ca080241fc1f9107d254e04489c2927700e40be493988f605f2495c1d710c124a619b833b127502ce2578169016523f632281d303ae169211ec7cd047a1f0a471c3bb074a0b6246ec6a30d0d2306041820091431f44447c4db0fb5223651187bc90e30eb41e082d890cf1b042b586b890bb1f7c3e4856f0fb520fe1348216903b15dc40e4833805e19d240ec1f3055918761b3861c8ffb16a42da80968feb1f4c12f872e8c23263451386028ba30fe4096841710c910e60418a04869312dc51641378ba204da190c35f14261292170c3bf09990ac600e80c68263006409841bf894e0c82024c3f10a921a3c42388710c6e0d6420b83870d2a05441b586990cae0b8445981bf1182040c199800f087a10e4024858d0c220ac418d85a30c5213bc1a440778ade01da344c3310d111d3e19889528d030cc434041ef8ada07ba39dc499139d1ac63d3899c8d5f1e7c4cd4495892a23f2230c1fd08c1019605380648d2727bc44746858f4a0c62332c0410e9d174e48185ef0ba5186e494878a86df11641ac82d50576121c51c836e8beb0b541ac8459092e0aec236865d0cca18dc30d859707160bb41b7808b002a01b40654345897214ea098c34502620bbc2dec5bd017d151e165837e80b70084067830500b6032a299c34309320baa266c4b90aea14ea11ec783047a1ee225fc7b306be1efa24dc7d7068f05ec1a341f183e2119a1b0c01f0d2d0bce1cc82f307250d1e24f89e08623094445942f188ae148c40e8476852b118c34983110fe90a0613b895b007502d60bb82810449019601980b500ca21a4471423d893213bc14a41e780de2382032c033016a0ba42bf88e3015205a44a08347040e0204030806512e219e448682d706b2259c4d74115886e15fa05ac733045a1d92019c2e9015212e448387ff0aea045411e886712d225e41b08971006602d41a04033897205a4178803303cd02d61f885490d32195c159869502a21a6c305868f0bf20aec46e89c106d602d4037852710a2110c1a3841b068a10fc1a3824d048e)) (q (ReplayFast.packedGroup 6 0x2561f8854b051e0a4400082670092152436b868f1442211c04a85530aa21b1c20784eb037e1a5a1d0c1b3036e29021cac36701460e4a150c603108e1544275851a8523000414882a104a2097c167873501620c1e41287be859f1b1c02488250dad0a862be82a1059e04cc3d187770d7e0fc443284e10a92106c3ed868f0d361a64423860b0cae154414f844309d607440e981d7067a0614161851e859f000437042a1859e04cc3d186bf07e2219420d82a08607273438e42cf80021b141f885e308360594167812d12221b0a167c3f10d561b44150c5490d1e1a6c34c88470c16195c2a882a1053d0a46000829104a2097c39a8825135d0b0e25787d08523099c3704185830a138c148426f8bc20f740c4421f930e02ea106c07f0df907fe0b487d083bb215c14e41a789b224aa0cac6f7112a024e1fe881680b70964020400180b61f7c0ca800080172774049400180b61f7c3da87cb07e21da40888737091e1a3c34a86990bf2054432b81ff0f820d6448c836b00da0adc00581a70e3e0004380812d0886081c19e8169060e186a000c7790d82029c07084390ea2094c0fc8235032e00020d3c7a70ef21b0409b89cd0e021d4409688210fca094c0fc8443117a106411a85cf0636012c0d884c910c104de12687e0824b020c378409391fa2912042c2450fc1016e0428093010e09bc1b187c907720b3c3f0805b06f9024e042875f02221cb412f87ab0f921f840ff87b706b2069c347869b0d2a1794423860b02a2154c2a8841d0842024c3d287c505b61a1c10787c70972077409286f707fa1eac1ac836b026e0adc1814125810610e4103874702d207e409241dd89e60d6412f86b90ede1e54465829d03ba011c1fe85a510c206e40fdc2c300e60dc20dcc9cb1185024e396825f0f56069c34788470aa213ac34a815106b20f044388781012604dc3e284a7091a115c23185cf0f8607e415d874713360daa0d3c7e10a920ff437b89970106139440687c2826f1e0416a87ab06b21cb431b8667127e125410682110b8a06e4226845708ea1f0a049c8710fc2097c09b85e5108e024c2a887c509d6129c288848d02da118c41f87c30e8e2734464413784be1ae43ca80a70c061a3c465829d0a920ff437b8997087204dc0d3874712fa07e4306823481270f043c082d506b2097c35c876f0f2a179431b8847127e1544107809303ba0ff44b7881700e604ac46181fb0cb1077612f86b90f2a029c37b8997087204dc3a3860503f220fc23f85aa83730b5424b84590b5614a433489b2824b1f0c22c85c4810b0494042808706c609bc3ae81b906fa0f9c0ee405b85b6016c1bd41dd882e021c428811903b906e61dc8766810b0494088826f010a0656407819510a5016e4568021097a016c07780ce810b1cd40dc825f0f7e0d8c4598085119d06e61b483b704be0e543d1877710aa1f843c484170ba222cc2f186ff0d521a8435383f507d610e412685ef0bfa204431f86650e3a07e407e84d9046a087c1c68a490372055c16a8970872b097c4c788550fc21bfc4598439049a1aa4332871d0c1617f40fc881e84df021c1d0835f06fe0df41378327040a03bc20683db0c390dee1038169094909be04381dd928a033a09ac2d106f50496092875b02221ca412f87b303fe1ea43f085d10de6020c126871109ca20343d64125824a04d402481ff0eb904d609288e9024a1f8408880a704de097c0ff83f1009202542a486b70eda1e443bf85e30d1e1a64209841b0bf2211c32b850903ba1bd409a824d0f4a1c4c3dd84e9112107761f885490d1e211c2a886990cae1a6c305841b00921e443b686b7025a0a7c22181b70d1213640ee413584be15442d88247008207e411a8237037604d2137c11100921cac0ffc3ad0a6e14e40cac4b90afd04963f081110afa1d9c0248395032a1cd43df83f10a921a3c423825f0aa2008434c8657024a25ec34d860b04de04b414f8443036e1afc0ff85b503b909be12f802107e2152434d860b04de07fc38e86ff0b6a020c4ec829e872b0124436819587e2152434c8657024a1a3c423897b0d36182c39a825f0aa206540d1826f025a0a7c22181b70d7e0772137c24d0dfd06561f885490d1e211c12f855109d6154c34a8151055e1a6432b869b0c160654096829f08861afc3c4871d03a2012c0ec833d067e1f6c448851f09461f5a0cac3f10a921a3c423825f0aa6104c34c8657024a25ec2fc86bf0f121c7437f8509048e19940fc8235046e065409ac99f04dd02561f885490d32195c092869502a20abc12f868f108e15441ca869b0c16179403a88cb026a06dc04a85a50a4e272c48c800b06d526be02487be91831bfc0b288c0933b28843aa479b8dda288437a45b583a207640c984bb0fb507fe0ff879a812b085c04a8218824b106c09242a1888606dc0ee4135826a0a8402584428aab06643444095872a02542da85a9037a15421cac3330662155204dc367013614e407c839493370ff421c86f6931f04b41fc881691a30d6404a483b907e20ec2a9488b810603222f1c9df11a10776025802f1422178c0ee45b18dce222c37a86ed04be122a03ac00f00220872000c0010b6201d24c6c15f08d9122e20b83f1091622ca4b8c5d702e9256e38b82bb0e151c8612f82590e41252e4738945804224ee0438929840e05a406241119252) (q (ReplayFast.packedGroup 6 0x1b403f86ff104e0ff434a8151129a1efc1d18292807f05a4103806d095e01fc37f882707fa0a5a012c13f004a00dc3ed822d0e6a1f4401f84a302f617841ee88a3031500fe09f87d10fae082c01f88810419084625d83dd01ee05dc0c540db8142036c03540f789760f74233803a807f01b404a813f004a00dc3ed878906a212ec11687350f461afc10681a302ca07b444d89cd0406062c00f8665049a05dc12c86ff0076049c41383fd01ee1a3c34d82a1108e173414f820f01ce00fc3f7420d827e1e4a105c025027e1f4415d84e501061c72056c7bf100605b4056408382ca080c12682dd0dfd00de012822d027e1cd401b87d702f608a447c820a806f04fc10581690406138438e8037049a199404186fe8417051409fc025014e025401980a9027e1e1c26d878310b221240bcc207074a1dfc1ac890d00fe1bb209fc025014e0254019813f02d2212410383a500da05e43de896f041905e60bc813e816f0894045816d016d05e6147802500ca05a4103806d012a21241d2854b014e00cc13181790f7625bc4d3417982d2081c25980a9093213bc23a845700aa01840b68227090a094433588dc827f00940538033027e1f3c27282bb0e3626d416e86fc827f00942a58095051e0194053803304c6136c3e684e10e2e273402089b504b21a1c1b786f88107209c12c8740804b0254012820b04220db42068095072a1e241de84a90042020c37f88270d36182c5048119027e0a7c0bc82e2828b136c3e84083828a020c067440d82d20fae24f867286db025410588370423152c1b486e10066129c05486df0a72238c14a822e8417009410582110fae20ac1ca878900420db43e887db0976226c3c94395812a1f4415d84e50e3a059409286ff104e1a3c4238553081e0e541f5861d0f7d0fae1ac830a872b0e9c18583590f7d0db61f581690d0e13843508811104e1bfc092871c8423082c012809505c20efc10883d713b61e141f587868423025417083bf081a0844424836d072a1f52209c24d04090db604a83bf1092104c04a82e10f9e0aec1ac830b09ca0db44cc88b0882702541df884907d5103604a83bf01350fae34386a11022136c09bc82709c204da108c2e1077e2124446420b8416009404a86c70dba1b8410880330dbe2124117421181521b3c01986df09320e9436b82d50d0e27b435382110c7e24fa1f4c66712260c92148c3fb0e9d082e148820b05fb0bf424e80950fae1e141df89da85fb0b7c04a826105b20bf424d83d7877e212217ec2fd093a1f5a17ec3bf0a72280c17e839589b61f321b7c8ab104d0db63e786fd05760c2e1fe89a9104d09861d383e8841709841488095041608c63c483bd0042239a105c29110560984148820b004a02543e882310bee0c2c41384e5062b1bfc38e8313849a2302185c7a30eee11ec16f82d70d1e211c2a98551081e13cc2718313061610743df4313874e255209bc6f9026e1c5a130c2910416009404a83bf0a7211144ed884901f208c42f8809511b215d4446835904c21e7c3ba87cf0f0e0c4c15d862b13820dac26a83fb0c89098626d87710f320982189c8d90aea0efc31b88470aa6103c4aa87bd05aa0c4c49f814d01160c52189c2d5127e022c44580c90dfa01b44b742cf86b21172148c2910dc10a4e2178394839f05ec50188e3039e1442148c20b004a02542a5803304621b7c2f882630dba1b44366826084c7129c50188e30625098634386a109be134c4088645043f0fbc2a441bf8aea19ea05bc4ef093202da0c2c49706dd02de16a893f13ce1222012c18504be009405b882902d2139439740b7837e00963708025030a00cc0b486df09ba1b6a012c2590d92061405b82470d860ff42a4869502a21a6c2e688ef0da21aac149826304c2096407380e3004a16942e1836d032b0f5c06c40b784be1b1c12880b6830b097c12c8185032a06fc39082450e0506fe1288099044d065636482450d8906163f082590b221b2204ac54b051e02540df80010db20a4410f819501c2061438a87e902d2248210fc25104b2097c3a3872d048e1bdc44a83fd00de152434d8599043d0616122818504b21d1a148c6d90a960a3c3e480a900661e0415789970afe21a416e82bb0f8506fe14881bf012a152c14780010db20b3c21f8194859f1f2401982af89c21f1a148c09504a2097c05b872c837f02540a38714830b09340ca40fd8c0617942fc80fd117502de47a822681632444373409780fe1bfa04ac54b051e0a440008095012e00cc36f857f0cc100de1228036812f02541f8854b051e0a44000822d026602c42f183310836025c2a4868f0d361a5434c88470c1616640a886570aa20a7c1578443036e012c28681bf016e0b3c05c806d040e00cc0b486bd030a1f3a167c00f0ff9025e1478065016204cc1f8854b04a2096411386650a92022c4e6869b0d2a1a642cc81510cae110c04b84e1037e02dc05c806d00de081412380330df906fe05480330f0d025e14783eb11e200cc38d40958a960a3c000809504a2097c167809507e204cc4a18443012e012c0df43eb8e260edc385409794a2105c1f8813308862614131826104be0fac2a4869b0d2a16640a8800d055e25942ce85b3012e239405f80710036136434443eb94a2105c12c866504be09444e68713104a1c0a1dbc3a9124506fe2a488130235) (ReplayFast.packedGroup 6 0x23541288610839f13940e742e1814e00ca0dbc4e5036d04ae26d8007058a049c24b8459014e04ac49383890d1e1a6c01984b90cce0c344c7816d0a9a1212095c007014e00cc25c84e50e2a059444d801502550b163e388390f790a461d88081125109864f486fc84631ccc3de825f01222892052c39f014a1e9416b41fb873e0c8209ac33306621e444988726814b0e7c1af89d5014a0c3c1ed8134836f1bdc4cb88fa81b3010406c87ad000e029c019804109ca1c440b28899136a005409586f281b3010406c415989b61ec2095c007024e080c103824500da199414880c08223119423a40e587fe1012039c8c50aa1001e039800701ca1ecc088873504be021c406854b051e00041d9808706c60df41f3812b019e152408c8449088e1a3c34d88470c16154414f84eb03a2055c28e87da82af1384440871c81cb01cc2a5828f01ca00041dc808706c620341be812b101e1124067412b80421292062c0c5040d039600380e500e50446003854b00e604ac3d9894b07660442095c00700e6039408ec3b9129503962a5828f00020b841eb80d994621ec2039c0070daa1b840398539109212e4117407387620e7c36c86d700e6020440686da80e7105c1c486c311f6093444f40138aea23fa008c0130022121a017c1f90bca17e4423883f046a15440de84c702ae13dc2ec8676800f001c332804104621cd43d186bf0dc20b14017807305c501d627287d080e707e401280850126209c08e812b0d1e1a6c2f285f9108e182c41f82350aa2232c0d9867e805f010411887350dc20b1403a82e2800f01041188735058a08cc02087a30eee1afc37081fb08f6056404a8437004a021404983fd104e0474095868f0d361a54423860b0b9a05442a88553119606dc2d4802f0b4a192c2e3867509ee0c24262842306b219f44e580d900e60dc400380e483f7010437087d702b201d602087a30eee1afc3708095004a024c1fe8827023a04ac34786950bca211c0a885510aa6083c279840f00ea1efc1d3861c80eb16941ac807503f61d3a118c0410dc2025411882610f7d08c602086e104620b8e18a84e510ed08c602082310dc10b1612c866500821b840ac804104be1cd437082510c461efc118c09506b208c418582bb10ed098e2f987d6837f098c2bf89e482af07e40ab883e834f0d6c1ec416b83a6069a062c16b018906e624b866280eb01d40dc4137837e04da158c2691075098e0df826281370eb404d4297803e130a14ac3a50999052e0a582b083c309244b341db86520b42014c007005105e602080850fb505d60f0803a810b00940428175041a1384020871d136a1bfa0bac175010902c60b280b082eb096402080250cca05d437f824709b621cc3e84175824e209c34d860b054607641814085808205e404286e1024a0c4c37f415988721bfa042c041004a0ff441388170d1e1a6c095811d0bca211c305897b0d0e154414d84f103b21afc370871d0b1a16cc2eb82fd0e6a021433288bb107e07e4468817502b219f20bcc25900821b8433287e1048a0496270871c816f0a5c38c4041812a049402d80b700820494012809506d2152c0bc81db04be096c3ea820d052e138438c41db84b61cc20bcc4b3026e285c3dd816906b2186205bc3690a960254092804107ae096c36e4041824a0254020805b8aea21a2020c095024a0104259846b13fa14e41eb86cf10b205e2020c1250966025450b8295014e0b7c09280250082016c05b805502da062c35e8775008e1cca02ac4b302d201520c5c49905aa27b205bc25f0e421ccc4e6874880b71adc3de87910eda1cac12f86870d521a84305881103b5010614a8125004a016c02080b7041a05a44a086fc816f009414a805b00820b5424c881b0c060494012829b03a212cc0b4818b02da27b2020c359052a096405b8041124a243437e405b8f7a138438981cf139a016c1064295824a12cc04a8a17024a12cc0128095052a0b1416a83d70dbe1b1c0b4849904be27b440d816d0c06062c0e888ca858b0f5c36b4295824a02541eb86df0dae05a424c80b705aa27b445b8206816f094405b822684730d6415d8459047204fc036865d131a081a11cc35911be04fc315421d84be009411c86030c0a17944238a1b043a154426a83fb052908e612f88cb053a0e8411c41cf8e2626d437a4125839e049215ec5750ffd073e25c80950aea14d209fc2d50c6e24bc1f44137839e2792092c025024a04dc3e7813f0082096410682a189ca1bf44cc843e827f27344dd4137824a009409b804104b2136c10686f909c204fc38b4137939a218a092c025012a0a840208259026e1af43cf87cf0dbe0efc50187d509ca1c6c0b281250dfa209c1fe868f0d36205c423860b0256047410787ef053504de04a813709b61b6c41b87cc826f25d4350881109b604dc36d42a1939a218c4dd422f845e1b7a148c32b105908e609787ee808f097c01289eb0c8218e441a860b10221a8c14d829d0a92154c2a8820f008e1304148419d8b1616242ed82390376067214ac1bd0c3d0a4e093806f0526209a0abc23502ae05d209fc24d027d096e22f89bd11c60a520edc4df04be232c12d829d0a92134c0ed812105790a5e37d816b049a269c10042938b7e02ea106c127012504fe1628204806f204c4134025827e00dc3ed803f0049082e0b48211040e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c2a4869b0d32166432b800d04e6293a031c0fd04a2018a07dc0fd04a20fc4031c1bf047e018c07e8204807f00dc0da81d703b2001c12e81e5026a1a3c34d86950c6e16640a8803f06b202444a6838b06d602fc03880fa807f1a6432b869502a21a6c2cc80fd007e003452785930c9e10a445c896c826b087c27481b681fb091c38086fd147e1bfa072c1a70f7900fe34c8251037e03f401f80e50b2608fc32780d1084e04d406642018f1e15820fdc7c10f961f7414a87de83cb097401b81b5000e0fbc1fd81b6837f15043e587dd057a1f7a0dbc1d703b2136435886af036605ac51f86be836728fc3bb41a7947e1efa0cec541140a1c02072c76f0ef21db40728774807f08cc123803f0e021bf407286f6806f001c0538037139a03fe38f82e90e3900de09785030c0a00dc0da82a2806f04bc001c003001f00dc15140038526003c1fe806f104e1a6c34a85990b9a054406080e706e6010c001831f01fd062e3168653149d05e62b588b4826b0fbc0d3412f826a287a07ec6bf0d821ae443386b70a8222d2072c56f1169016e0fe81970469010600f805e807f1d1412386f4804b085c10c817302e22452003c025007e016c04a802500b6010400380e50f9204cc01f839d0f7e105c07e886507f21bfc0b485ac81fb009401f805b0596010412882590cca03f437f8089048e0d8c19d838081fb010407287c9004a00fc1ce88390f7d039602d803f004a0ebc04a40a9815212b423940a9875e14b423280e50fc5025625a81690102271a042c2451089016e02087d109ca1c74026802580821ecc04a805b00821ecc0208085000e009410680390dfd021602080850fb600fc12f820b0e69016e02087b30fa202a407e80410f661f440038025041a016a07ec04104a2097c4128734815301043df8359000e243402dc6ff087e09343c94041807e2884020803f145e02a44fe805b01fa0812014c5a1005103f63d4807f02f102a601f84bd145a00fc00380a701522884097800700821ea43d580fd0cca091c0bcc8390de504d612382450dc904be4fe803e81fb096407e41218686079207ec69d126d016e02087aa808f1ffc3d8403f80b6011c01f87b3109a011a01fc03f02f1033627484d90c4d01ce1f7835b12ad011e02d80070fa2011c3e480730e6a08b412f84e5131e025438e86ff0c2a1eca039c05b008e1f2409a866504b2033407e87b30a960a3c03940fd800e009413340cd80b604d43328259000e1e2402387c9014e1efc1e5883909161bfc3d980891251011e02d87d1026a199421b80470f6601343c9407381020a32026c1651095011e02d82590f121e8c35f8777000e021415d82dd1382013439a822d008e01cc090812f019a232c27184d50c062184423820f005d033604284e509c613543f7858f0366192c21182b080e707e412c829d09c603f2023c22d0576270416e808504b20244023818b09ca260410e404d809a0e1402d80250f12001c15d82dd0dfe270412c87a30d7e01cc4c0829d053604bc131808508b2125c27287ef041e210c06640738f461ddc00386030c0e211c2dd855309ca138c26a871d0b1e0594126864b0402108c036897e809b016c0128789000e0aec16e86ff138202143ed82590f461afc3bb80a70f7e0d644df83e70316260414e829b023204bc0e880730fae282c0bd87eb00ce200c011804d01e901ce042849709ca0b543f784f5036601ca0c5c3590c0618142fc88470fee268c2a98551110a13942108071033904d602d87d100b627343c940c58b4618a41a5405b80b62134062412b8122179431b813482270a3c032405b80b6031400380a70a960a3c25980410f5621a40b481330afe00cc089866504b20a7430385bb10e6081c03f806d049e06dc0604113814e05a43d581330966081c10182470de60fe408987291092097c1e2867908ea219416b852d00c2243a089c20700da029c0198539078a20941288283053a0f7430381930b7625aa02dc0c5000e044c332825900b612cc053854b00821df43d8805502da096c50b87af03161ea2089c8690aea01043d889cd122d0366040837a818b0364089812b0f72001c06c80c50f86105c2a5828f037e1fd41a08610837f1ee400380d9018a1f0c20b80a70a960a3c41c86f911f6091c33282590c2200cc0df823c826b292c48140c5876213343e780c510bd044e06c8113025707ec1cf80f90a71044e08980d9025608c426d813484630ec42668a03039f136c3ea412b800e136c0958135800e04d4130828f00ca073c4fd823084c3097c39086e7048e23ea118c6f709ca265c21f41cf8dea139404484130e2504d61478065024e0b1425c813510721cb412f84e50122289438a81b7802a226a09ac72b0f6e097c4c7412b89b60ec409584cd0f0d04ae1d884db0256049c1d884cd06c60982095c4db051e01942668459092e04d411887bd0e661dd435e80170032024416a825f0bd60a7427184d502e205cc3018637083d044e06c812b02261dfc00380a709b60a443c387810066105c1c486110dda096447d82470cc904ae2a5828f014a04dc16b839f0146213a089c0d905b204ac14881b7039e0a3c4f28a0b017a0bd40bd811311f61444123838e839f1bec47d824d09ca1c620dbc0e105ea1eec41c87c4818b0204062412b800e0a4409584db054206dc17081cf082e) (ReplayFast.packedGroup 6 0x29c03482e900d2000c00380a70dfe1afc3d1843f048e093433280ff00561f2409983f101ad00ae05380690dfe10fc003824d01fe00ac21b84e110b900ae03480a705d200ac0348003000e029c37f86bf0f461f2421f813307e2091c126866501fe035e42885490d36182c14f81d703a6035c036807481af152434785f900e6255c29382370202035a015c069014e0ba403480fd000e0da405386ff087e093407f815d0dfe206409d802b028a025c204840101e6081c342816b09f60d540fa81790fe500ae216802b0e1d05160a2843100760f7432683c9097618020c3c4a1147905ae34283390a7a03ea012c019002e0092097c5bd05d901a6097800300d205ac0c3819704ce1bda0cbc2f50df615ac4fe853510d21bb424982390df106561428224830f28fc37e80030dea1e6c4e886f7112a0fc40ee88f082d701a40978a3f0dfa000c00386e702d604d427086e5139a056c332416b80d21bd40b581350ded01a6097800300d210fc1338a3f030e065421f8a3f0ad614dc1dd856b0a6a124c126894f10d224f438c870b04721c5a034c12f032e10fc123824d0cca000c133800702b61d24034415b86b20e1404881f9043226e42e985e70bda0cc415a85fb0fee18fc11a8237087a056a0cbc12f032b000c21f824d04ce28fc0c3816b0e2613843de4187855e265a0b5c9d1025f05ac0974179830e017a0b5c6ff049a1c7404b8075840e05a403a415d89c21f6a015c56f005504be21f86fe805704ec405802b08021a1429e812e82b70f5408084c902b610943248587063905164c483c9089d04d60018266825f157c27d83190812262a089c4e9043e05aa081c62d0f91038e0718750805300a42d240e3939a1c7a058c12700de038a038c4410032150c2144063899e0724280404587e6038a021c8df006f27c4167400d894224b2001c251000e0034001875104aa095c12980b0805704ec204880a800700dc1288003001a199412b82550a7a14fc1b4828f014e02f440c8225044e05b40458067008a209416d810305d228fc1498063040a081c0218165030606040b4824f0a72028418c83c500760b7c1a68301007a00ac19380f502321d0c1f88851143616e405f88e500e20cc42cd4043800e04d43e386bd0f3e04cc1f880430a91040e16d816d06d21f5c1e387bf0f92246c1f8806d0a92081c3478183030205a416986670fa20ae43c4406380da190c31685b911c901161288003006e089c1128007008a040c03187bf06b2041c4868097040d041e0b4814480c715ac0318534820709444128002808b02f40228a3f0ad627f44e887d50f7a14d44348787092608e43e74045886e089440c853d0a7e1a143ed885d069e20943df8359121a025c37f8207081204ec0c1817f08a2157428c40438d1e1a6c3058599054602fc05d804300da01c42c687ef040e162c0cb815f02d207f40ae84610f99000e006866504a61cd412980450e5a0fc42a4869b0c1604cc39380fd04aa28fc399838300050116129804481f715bc2b185610862145a01bc00d04a2199412a825704a600dc00380b18e6e1f7c1128369014e02c43e5813307e2152442886950d32054432b8443067a03ec3e0835912360dac03682b7040e02f40c1818105b614e418083c481f71f2c1f887a70d820a3c1c283b70f1614242c9864f085225b4036828c8163001c3ef80b10f820d644868701136a1c7c4a0816901bb13943e940b1800e242450b85750fba001c259890080c701840314069947e1cca01bc00d0cca094c1288037016200dc113808b01ba03ec4128069014e0ba40b28293040e1bdc32386f481f700dc11380dd051e2094034824f11e901a611380bd00d202844a0852f02d211a418b84cb0e0902c6128825504a6037408987270e5a04cc1f888510a92103c34d85630c1615a4151873303b2000e3818003016103762b58045044e14d4030822500c7060c10340458ad628fc43488d30e6500de39a80370dfe0106037882707fa1a540a8894d060d00de39a828f014e00dc3e4813307e221442a4840f0d1e1a542b185670c6e05442c085150a2613f401fc7d706d2209411387bf078e0b6c045835907160dac16a82b705fe1e2201bc735136a001c1b480a70e3a2094270843710ba1f6c2b18561085613fc27d843102761a1401d834f081200ac22a83c900370f74020400d84a2003419887a300361a943ca401b800e1e9c2a08331065e05e43c8801b0dde01bc1fe89f28037091c06e400d801a049c097800d0266049c128800709c200fa006c23304a2001c0538037001a03f407d80630316041c113808b00361ddc174877880370ff4037862d0ca6110c2dc80b9008a18e40c58103129a104431a80cd0b9a24fc2cf80e705ca009c00d410380de001c27484d90206087c10d41358ef206cc3ba41038d361a542e681510cda24644b68983032a17240664063814e001c1288037001a03f407d806309c206fa031c7e70346094427081fb115e0894031810300ce0902081c4cf0389018e100806281f703ec41882470e020ba437f40fd845a044c39a40fb8a8223dc0ce400d801a003c01b81b5001a001c07d813502060a4a07dc3fd00de1a6c2e681a901cd003601b84e10019018e3e489590f7d003600682a30c0a18b41288007007f03f40df8830801b00fc01b81b503ae0764119800701f6)) (q (ReplayFast.packedGroup 6 0x5ec0bf80ab00be03ac43a80b104420c642d780ac80a308a40c8806700a1023604482070016020e0ed82d106460164046401b870217543ac852e80170d8c47d80ed0816100c20380890106036c18c88750a7a02a4051852f0156132c2b3800b06ee0b444ed801a8107102c20185d50631006e04488fb01da102c201840712a6129406d831910ea206429e80a3007614bc16d80ab052e1604265855e80170a24044836306720e041bf801b0016028c43a80ed0409002e04482050816100c18c83630a7a14bc2658407051210cc2af808912a6152c076887501320f2c041800b04da27d2005c2e9049a002a00dc08906c60e042058403063214f429784cb080e0dfc4a98059073a0ed4219855f0b020d4c47d80f3003502a629e8a0080b302244a982051032093407480ef027204ec1b1837d070221d406d80a90146054c1e5805900a60be41648191044205ec05580ad016216bc18c40b18a7e0f92056c581128d02ae21983e1062e2022054ca3f05d202a4005c00b045d02a62768764811b03d4033822704520ce40bf818100bd020e51f83ca80eb05a4257819280e30ccc41984f88097012c026800a80d30fe4478404b809601b4440800a8097012c00580030ed61ad43c6854b147e27343d8866500d21ca44da86f300ea21bc1fc8071131d01de408892680e3049c1288257044e022c05d85b90b76172c303807080eb28fc02ac0550f6101c609182a280d3000c12981f900d21ea448185e50c06136c14e87ad026621bc434406983f2094c001876b0d6a1e341c28a210efa01a443781330686048414e86030c0e18242fc85bb0cae08dc11a80c112fe110c1e9842907ea01c4324819b0c8901a6001805590d228c2025c00b000601343d94017857e005c097403f8102082201cc253131d002e0058039007e213402580930ad224f2025c5691375011e517839f06be036201fc00b10d21ffc4dd809310d21ffc49e403980061c4400580390ad213843d840398006002c3888003007e011a005c03900061ecc005828f108a093c05a88af00ce160c1b1819f09a214ca020c17b092100fe001886909ba1eb2015c2150649002e01c800b005600fc02084e10e060fe4270870d0e121ab40018711026628bc38588f10cb6194c305881101061612020c4e10dc900fe00184e10e2200fc38a402b801600ac51f871a8057002c0348003147e21343d8400b801600563c987d0801700e400187b30e3a1bfc09387350eee1e8c35f816909c2136427487db002a12bc08883f908f20b341e788150015005600187b302d21f6c25781110056152c3e4885d002900ae2958476802b000c3d980a900561f5c0b484af0082094400a402b8156023416c40158f12000c39a802b0f6611ec16b80550f7e0b5409585b70c0602fc14c8015009500e603a80770071024e26d871680ef01dc03ac71d00061ecc04480748107046c0fb8270807328fc38d84db00721c5a03bc03900d328fc49e405587362722025c1d1031a274c0be404181f607d4300403f8ad623fa015c7b3011602443df84bf0736220a002c177050e08aa001c007000a000c3ef80a700660a3c01f802b0fa500fe002800700061f7c053803309b61f72015c86902d2212401c857f040e0e94380806d12de1f02001c007000a00ac00280070fbe01043e08437007e1f740258737026e27f43ec878b05aa240400280070f1600fc3ee84990fbe029c02a8169096605b4103806d0006180c30286670fee0bc42434003800a001c01f87dd00060a7414d812703b21c0422d871e80970014001800702b613840714041800a001c3ef8905142d00fe00380050fbe001c00282bd005704d43e54005814e001417480d6805301bc4114005800a00ac01487c907e601dc04987a30d7e049c001828f0b02040c0c585070c0a18e42dc8653081e0a7c221833d00960104332828512ba02f4289803e808301bc413890d0d1e1a6c29385f90b9a08d407389b1036206943f7403f8f9201bc093818b07e61ddc3d186bf000e029c113803f104a022c0a887bf01721a5420c80150226226c07f40298056024c03b8069014e00ac0028093000e10dc42e80770082156c19c8029121a088408384e106ae0d6407f87bf03d60d84080819280ef03f40494005805600143e483f3024e000c08186050ca60a7c22180770a1e1f6a03bc02b01ae00143e483f3024e040c3298443067a000c302829f03a2001c29080a7097612bc3c487d10576020c27280fe80d305ec014c0fd121a0d6447687be800b035c00280fd00561f6c3d186bf00de049c00183fd00d20a1419c8665007a209c16e84e10d36182c2e6829f01ce26c40ea831f005101a640c8227128e022c207842d0f7e26944a6400581ae03f400284fd017a128c36940058fae00ac06b83fd0eee1e8c35f80fd00de049c0708003051e02b403b8289050a0ce41ee8665007a0d54300851d092612ec25784eb0f121f4422c82bb06e618d4318859700d2138c26a85cd0ff202c407389b108da0354430800502c605540b781c080ef089403b81f502fe07b40a282030a82093a056c0fd03a201dc19c860105ba12ec257878905761f4203bc8190856089403b84fb0d0a0d3c29084bb095e060c3c487d1040e20940564145867203ea080c39905e60b5a06bc02b0127049c001809280d3139416186008057) (q (ReplayFast.packedGroup 6 0x10dc1e64181886e10d2047c453011d05f622a808e829b0534047414f829e023a0a0c141011d05ee1cd808e82f30e9c0474175877a023a0b7c44b011d05ae1aa808e82c70d44047415d885a023a0adc57b011d05562ba808e82a70ecc047414b877e023a0a4c579011d05162b9808e827b0e94047413b8762023a09bc149011d04d62b5808e82670ebc047412b82ce040208dc11b011e0cc419986130c2e211c32a854f02562612071c3bb011d024604881230f1902460718331065e1fec3c8812f071a022c04880fd0e4d04be08d808f0c6e20d432886a3130a25ec095c1330f4e15b43ab41238236023c00183f10eae0acc2b686510f4e211c4bd412186620cbc19683b9075a0efc3c68791011e0fc41ac8682823b12e4259879f09b61e6208dc7a30ad615e408cc7a7000e1d5a089c6370cce0e1c291832f0666120a085c1eb02e9023e04787c8821307a412482a681f3092442240c9849e2112063c09900f622240a5813d04ee247406340a5878221f2047c08f0db220a40b487c309b602943ff87c6814b1a4c3c780a4811f023c3e180c90f56000c3af887304921c5448382ae811f023c3af890709b61f1a064c84d0f86023c040875f03c22322052c0070f95023e053800701721f2a015c277055500661b4808b01f203241dc83b507621ef436f878705b21f1c047809100561ccc24984b301c61f3c4a986fd003226443ee401988b222943a682d5020e235c16a810b0252184c3288019021213cc47980a4821709ac27a80a48213042421d833f0d5e0d7449980d50b4e18e2084c3ed07ee1aba00cc019123d00ae04580c90f7a0244399828f0a6a27d44a987c7011603243de86fd005603ca07cc7b10116032407d87bd051e14dc4fa86930056042437e40c9873e1fec07c884e805728bc20b808b0f0e0b540648667108e154c128884d044e1f3c0158732819319444fb88210dbe04641dc80870191042600987b112a61d92083c40f082e27543de40ad8fb602b436f410388f62102019c67b006504061f580328083010401940ff830e00ca006c00d006503f6505803281f7280c01940f5868e00ca05ec0bd006503ce17a803281df279401940ed8cf200ca075c17b006503a6251803281c7129c01940d9895200ca069c47b0a01034623d82da817f11ec28240b788f60b5a055c85b006501a60f984af0a41018e0968068808b0ee429d40338fae00cc0748763000e1f6440680d8806703a43b180070fb202ac3d780030dba18943e2803308721bec2a0879d0ee61aec03688790406091438c80b706b201140ef823b081e158c2b3856900c502de38c80e90ec6001c3ec80ab0f5e000c36e80eb0ad2038a022c12d07e60d6448c81df143618d40a884190c0a173434a804502260344403829e80671f5c01980ab815603a43b180070fb202fc3eb40338f5e1f5c0748763000e1f6400186dd0c4a1f1401987310e96094c0fc879d0ee61aec1f885490d1e17e411b80ed0faa138426d87cd016e04b406a80d3072222f2076c0e90ec61f5c0038a3f0fb103a607482490e3203b407140eb91b61eea074c0eb01d103b648387d681d703ac3eb84db0ffe1f52075c7d7051e136c4e240e990e61f3206bc2ad055209e401a403380661f5a025c099115d00ce019814710e6012c38c403380661ebc06b82490e32241c071c4e10fa9012e27287cc8067047436e884d0f9a136c3ea89070066012c3b140d78ec6001c3ec80d701b31f3451f81ce81af000c41586dc818315b42b1404b800e012c3ec40bf8dba02e6174804a814b02942ab85230d1502d625b889c8163221c38d40ad815202ae1dc893b0772276a054c9070f6102964bb8556810b0ee449d40658832034c1c68835021100be4b188de804b00943ff8764804b1a4c012802f00ca00043ad86cb040a093402440658d260004017875b0d9601fc024c0a90dd500be00086cb005e00944fa8693010a1ce40328048805f27bc3b2856900021b2c34989f5014a1bac054875b02520fe4426834910a2105c01740a5936a009638380ab004900be052875c804b000436580250d261d6c01780a9048e1baa024c0470eb9009601280490d2500be017869280932114017c75b0152242a012c7390e0e012434989f500021b2c032875d0e4609a40fc87650d661d5c3a98033008e28843ad875507e2152434786950bca17e4423802f0c2e20fc11a801b0aa2154c012847d0902066434482ee80cb1c8c03289aa80931c1c024875b01572134272876080931d9412780130eba15a403f828c80271a4c02489f4800302ac3ad8001015a004c3b240ad84da02ac4bc875a80030004055875b101e0de43b0854b015902ae41588e90ec201ec05588d909b627ba055c7550ebe00042a580ab0ec6136c0c38764815702ac3ae83ad0a6e02b626d89f481570fc41ac88eb037102a61fe862f00de0ff41b98a1b0d3e00a43b3875d0252194c410840f07fa110c2dc806f0152022c05c82e7133902a63ae83570886029c1c983a90eaa0d0c173876500660302051c41707190236112810b0671020e259895080b3001c3da80030dc501461d68848803709ac11a81bb0aa1002e044800b0a8a0224103800b00a211bc1b1801a80a30224103800b010628bc0448207040a002c4a9808d0592206402c836301b60df4238803b073a0bec1d782f700a2) (ReplayFast.packedGroup 6 0x1482016c71d097200840a4853b02761c4400486390fee00a43728137132a2072010c009002b0054383401f825a23c200ec27b0182159429e80d3039a0892004c0090d89002e005871c80131c7400484b30e2e12e400e40098e3a00240168031003e1c1c0108711008a15dc00e402180421c7c23583f109b61c6c05a85770e16256c3cb871306b2105c01b836a804315b4010401f80621c74003801f0e3d00c64158716805b1c740168717012203b2016c71d09b61c6c07f871f000e050c38340098e3a052c29d813502920022010c8690e2e007e51f801d89b61c6a00ac71d000e02e438f400b8ad215dc004c71f000e1c1a002c01d0016007c0bb8009033a00140c181690fa2008426d82ab0fb609dc0b58520800b002c0048015000a1b8401887bf0082199401680310f7e069401e87df10961ecc35f87770492092c38e86ff00de0ff4413868f0d3617e442385cd13622434039852700360464043403190961ecc1ac802d0496243437f402d90e6035c450400980121efc454884b0d1a1eca004c0150fbe002c00488a9034a00c442587b307e215243478847104a094401685530fb6103c10880b70a61010600582751049005600a800b003e05dc2554015801609ec00e804112c215c4029810900ea0052020c7db001626440308156806b056c0ce82aa805b094413d86870fbd00860ad888e803f22a4005801d001200140c4820710961ecc4c987df0dc2025c47680a100c21efc444822306b200a401d82510c56080c00f805300ae18dc42382a50f120f2422e88b3081e023a005c0050dc21d9c00187b30102081c0b280050dc21d9c00187b3108a001c3ef800b001205a41b1824f115e14cc03381030b05007600e81f30fb607a4092401d800a1b843b380030f6600740bf884a803b17840858767000e1f7c00286e1032a000c01087b28013001400486e10ece000c3d98845000e1f7c0758195001601341274009801203ac06c822504f209dc01a8934801303d43e88009009e03ac40181e080131f6c07580fd00c223b40048767000e1f7c020808d05b1002607580e90bc20f7405e827700ba08141528520800b01f43ed800501d603a4065400580fa1f6c00287890976032c0bb80c70ece001c3ef809d07ba00ec1a980990302089a002c00500fa00243ed804b00d60e1404f87d10e3a031c3b380070fbe1afc3bb82df05aa20040b68177057219a4337865f0c7e24cc04e83dd007600b400e87b30316017c06e81ae805b031c3b380070fbe008600580c880131f6c035838501a2027c3e880c70ece001c3ef885d00421e240048335045200740fa816b011609bc016815f02a606c43d940cb818e1d9c00387df0c660cd2010c4bb004100260b687d100d61c740638767000e1f7c35f8777057219a433787f70cbe18fc19a81f502d600b40a987b306b20aec46f81af059e139c26b836b001205841e88120813f031c3b3800703321f7a03ec005105207fc027c4dd0e39012e0638767000e012c3ef4005813e031c3b380070fbe02640258005066a225c09c81eb009e032c067807d06c621d406f830f062e0f7c0d0837502ce06b2067c06b070a031c3b380070fbe027c19a814d003a062c47340cb82ca031c3b380070fbe0cd404c8005003a07ac44b819301ee12d4450409f818e1d9c00387df01320cd400e889280bf17d40c2815f022d00b60a6801d00be033c01680f102f90086010817502dd01e64d4848e80d7039404f80fd0452089c03d817701960eac05b80cb02f2027c1b3807900d614c408783e3024622bc06f40e5836620ac3dc84db01c906ce063875d000e1f02016c02d02f906c616a893f12be06be22c8497114d06ae3c387b1030a1f3a0d4c24310e5069e2ca883c81bb002406e40d783e6035c0ad82a681af056c06b41438aee00ca06dc50b01b61b8c0a1800310961ed20a1c1430ed1069613b8949050100ae0ad802a8287050c27087ed0e3d050e3ee87df0bfe1ffa082c25303f2201206ec4e709ae058409040c5820a06f406240db9052059438f882b01b901e604c80790286036c01d419982d212bc19a81f50331028613c80a10445067e41586d4829f12f4071853a81af09dc0a780d681ab03540904141854e0aa40a0803480ab1ecc0cf8054834705040a781e3066e0a9a0cdc2ad021b06bc0d5804f021a066a0cfc907147e1d6c00387b4833b05040a7803a82df058c182402b82d605bc015419b838e00ea08fc4bb023d06660c9801d0669060629085590a3504be071813d05b1048e1f18180819b052c29b4087810e0332090c0870fe1031604380c4823b021c132411b810e191208cc0870b25044e043858c81eb03d407588ed05b102be2928213090d02460b4887a810f1e8c08e8535010e1e3409186d1024214e2043c1990ef61e8c043819d0a6a02bc36887a30122213424b8798815f0cc4197811903321dec0cd87910f46021c368819d0a6a04bc1c6811b065a0bbc05789850122044c328419d823a1e8a043c11903321dec0cd87910f460cc4197832d0772021c4298973092606741ab863b06ca1a0a0cec087077212920cdc0470f45066651787a2823306643d18149026a04620ccc7a3032f04ec29b419182d204420c6c13d0a6d044e198832f0225047e0b1852080cb047c03240b9814e02e205ac5770169062e21b83c2830f)))) (q (q (ReplayFast.packedGroup 6 0x1bc09480e680931ecc024800701b602e40cf40498f5a1ecc0078158808f10fc017404582ba036a020c089005d00f61af839d0a8d00de0078010803f003c00f8010805f00bc37f4033829221a2017c00f0dfa007e2708000801f28fc28380db000e241c0124009895e0442000c013009a002402a8065000201fc0078033006d003e026800900aa000c007800d0ffe1b7a007c04d00ca01fc00f800f001a0ba402c401f809a002402a800300ca01ec361400f8002013400480550006019403f806d09b600bc00788db014a007a017c12d07e2000c36d85370782140c3c1865311e100260268001001a00bc02c803d002601840048050807b0034026802f00b200f401b402f801a15b4026800100a2006401780b900121d6a017c2e9001e00bc36d401f87e2286c48d86530efe007c37a403380060122007c00f0d8500be51f8046801b0074414400980320122000c001026a065c004800d000204d401284db10d21d82006c001026a0154066800d0032002400186c307fa00cc09e80e30dae1b3c1ac802f008a1b6c02087a1040d011616a8359057611641b5862b0c6e199c09f85c5127e0ae410986c6806704d429b402f80aa00cc055801109b60112006c009000204d40cb85370a6a015409e80e3025e052c249820302be0104022802f040a01b4006402f8006018a006c6d70d9e00bc22b8459001a011e26d8010808b01143b04009800204d400b8009008d0006009804b0002013c031c4db0049012e000806310d2012a031c017040a00040a78001002e00740a08043055a067406181cb031100be15d802e809f065c29b814b00b10006031806502aa05240278001006e275c3758067104e1a540a880290eba04f426d88490095019e0a4808100c1019600e820680c7001c06d406180b21d6a004c1a30011017e086800880bb03e4004405b8212002201fc03f0011015e4b3800880a3051c004404783de0022021c1e9001100760b2800880330934004401784920022009c7ed001100463ed80130eca013c05c86df11d2004404287b08023004c027876501721b7c4748787002e04d400880fb075a1ef41ac882b0f9e0aec1f880788023004c027876501721b7c474809b0eea005c009804f026a1ef43c380110f9e1d9405c882b0dbd004616a835907e20aec24b8010802f004c3b2804f01721b7c3ba80ef115a236c43485350a6e1e1c3de87cf0926052c1ac82d505760fc4008c36b0c5618c431b86670bba0b3c45f84d509c60042009c01d002e006436f828f00861f3c02880130f79010e27280b0803b005c00c863d0dfa0ff436f80c70e6603bc45688db0f0e21a43de87cf06b20b5422c82bb092e0dac31586370cce0e2c05785c48033005c053863d0dfa015c00c88690f9d006600b80a70c7a1bf402b80ef00de0da435e846b08b20ff400c818d029e1ef43c38359129a06ac02182d50576125c31586310c6e199c2ee84e30716120c45f80c505d500662358017014e18f437e805701de0a3c00c878703ce18c43fc81af02be24f4004887f021209240cd4019802e029c31e86fd00ae27e200bc0a9002e063c33240178152011c00b8733018e28bc36f82d900ba0ba43ee80190292041c4a986210df900660238733018e017417487dd0f7a28bc3c382d9003203bc434819705aa1f3c00e8107118e20d40b686a300b5017602e863d0df9017606386df008e1ef451787870032038407982d500ba17fc0a483f9014604a40d3405d808e1ef4517878701c203cc16a80c70dbe006429a81970252007432088350b321a8c05d806d040e060c02dc993044a0c443ee401d871a028c207801c802f02a402387bd00320a3c3ba86bd0c7a1bf402d89f50fba21a40cb8a2f0a6a203c07782e90f9e1e1c24986df05aa17ac094813102e605c400b858b023a0194089405b8c7a1bf405480470f7a02b43748149032d015e3ed86df00061d940a4805702a21a5449340578dbe01bc001876502920fc401483730f7a0adc510878711c21f3c259816908f1007600e87dc80a702044b48008809b0134004400f8d96003c02986df000e1b8c2b48a36801f1b2c1fc800f0d9e015c36f8a1d003d015e0038a3f0dc5003e36584b10daa001c37189db10d215a40b486df001e07440ec819300120bec041405380a628bc36740538d96014c0ec800907f204b41a18849073e110c36b86550c2e020c145812a80a704b4151800f0c121b5432b84e10012020c16580630d9d003e096800e809f1f74003802480971f4c0038760808b000c36d404182ce002201ec03d120e1b7a01ec4db0db605a446682030dbe09242708008806f0004365403183f209a411a402d82f620ba008c45900220c9424181bd0d0213e40388671082a046a015c23700b60352010c0050e6900561fc85c08017056c08f40098e3a0024015800b0ada0052005c02b0042002c08a802d00620024010812907f21c74015800b0e3e1c6c34c865711e220f43858a210e2500c64938020805700ac38d87ff0e3900ae04988690e39008638e8021029214dc38e8021029221a401587170e3a04f4389813b0e22038c385802102920024077873b00da01bc4ca8204805b26544db402b8e3a00840a4871b00561c4c09e834480571c6c38e8021029207cc25c814f0e1600b4077871d0042052429d813b0e2200244f587030056) (q (ReplayFast.packedGroup 4 0xfa00ec03d070a00ac16f80750d7e1ddc37087350f661994037812907f2209c16e885100e6140c347869b0ca61a842fc85cd002626b402589b10636009c00e860f008500f6040803c80db0b04034c05300d9015602a8010800701a400140338066000a004c009000501d60d48002807b00f4001405f80be000a036c101000501ae03a800280c30254001405b8166000a02cc8690005010e02182c680af11d40014055895e000a029c1690005013625a8002809320ac0014047909a000a021c46b0005001e0038024807f07c40d2401d83f209a4018801d134100ae03d8046803b131c0154017803a010c00b805b00b20ab2001c04900260124012800d0006013402a403980060154010801d003208b401c803f0cc9003e39a800f0e650036000800c80830184029866480330064020805680931394024400d801a1b82024c01f0fa101160018048805b0114016403b80da01ac01d407d8976058c0ad886a8047147c0c9816b004500be33287bf0e7e013a012c767000213840124019803200ba03dc24b005d01e62a580be80e3051406d406d84fe036a035c27d01b5019e27f80da80cb15c406d40638ada036a030c22d0209012e1f9804a801707cc005405f895e064202cc1c300bd0156024875a80a31e240078786809f1b8400786de8097) (ReplayFast.packedGroup 3 0x2c008815b00a60154004805b03e6008c00f8068801f0124014802b003a00dc0088013001e013c03487770d7e04a41fc800b016e01d402d816d0cca00bc1348865081e00542ef808b072e061c1b18398802b04a41fc826910ca07e42f385ed0bd217ec32b86a30062006c2aa8014803b002c392800b00a200ac00580750e7a01b403b86a0800701c401d816b0005002e00e802700e2002c01ec4e1002d002e008801d0015009e013802989c2004a013c01d002201a402f805b00fa007e0e68078803b007c024801d005601340298075008e1b843d987bf00421994014835903f218ac2e2845700ad007600e804d00a6))) (q (ReplayFast.packedGroup 2 0x2c038805900061f6c004800b00e200f2001c0090006002e03480090056002c00b84e1001e0042005c0090016018c03286e10fb61e243488014801f015402d81f30a32019c49c4003801607cc0358003146600d2004c0490056003c00480750066199439a806d0d42204441380158f66138402e4009801e) (q (ReplayFast.packedGroup 1 0x11400c81270042001400380b7005a01043df40038006000400680390013000c012400782660182002c0070007000c00984e1006d000e00280490012) (ReplayFast.packedGroup 0 0x9200240008047008a13840274001800601a400680010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h54 h58 h59 h60 h61 h62 h64 h73 h84 h90 h92 h122 h123
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2359,Z3613⟩,⟨(R u90 (R u73 Z476 73) 90),Z1590,Z2613,Z3837⟩,⟨(R u7 Z720 7),Z1867,Z2855,Z3979⟩,⟨(R u84 Z999 84),(R Z2168 u122 122),(R Z3316 u126 126),Z4107⟩⟩,⟨⟨(R u84 Z187 84),Z1384,Z2401,Z3665⟩,⟨(R u73 Z531 73),(R Z1631 u64 64),Z2678,Z3882⟩,⟨Z764,(R u54 (R u37 Z1913 37) 54),(R Z2911 u118 118),Z4034⟩,⟨(R (R Z1075 u69 69) u81 81),Z2253,Z3373,Z4125⟩⟩,⟨⟨(R u7 Z339 7),(R Z1499 u89 89),(R (R Z2460 u44 44) u64 64),Z3724⟩,⟨(R Z572 u44 44),Z1729,(R u54 (R u37 Z2703 37) 54),Z3937⟩,⟨Z794,Z2025,(R u121 Z3144 121),Z4055⟩,⟨Z1151,Z2269,Z3439,Z4146⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1562,(R u57 Z2503 57),Z3778⟩,⟨Z652,Z1819,(R u62 (R u54 Z2768 54) 62),(R Z3957 u60 60)⟩,⟨Z871,(R u121 Z2096 121),(R Z3259 u123 123),Z4073⟩,⟨(R u84 Z1209 84),(R u101 Z2316 101),Z3548,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2370,Z3618⟩,⟨(R u90 Z485 90),Z1598,(R Z2619 u59 59),Z3861⟩,⟨Z728,(R u37 Z1885 37),(R u54 Z2862 54),Z4003⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2193 u44 44) u59 59),Z3321,(R Z4111 u60 60)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2408,Z3689⟩,⟨Z547,(R Z1655 u92 92),(R u84 Z2683 84),Z3886⟩,⟨Z771,(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4041⟩,⟨(R u54 Z1092 54),Z2257,Z3386,Z4132⟩⟩,⟨⟨(R u7 Z343 7),(R u90 Z1537 90),Z2477,Z3752⟩,⟨(R Z595 u92 92),Z1749,(R u37 Z2719 37),Z3944⟩,⟨Z800,Z2034,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4059⟩,⟨(R u71 Z1171 71),Z2273,Z3449,(R Z4150 u60 60)⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z1566,(R (R Z2537 u81 81) u97 97),Z3786⟩,⟨Z681,Z1837,(R u62 (R u54 Z2773 54) 62),Z3964⟩,⟨(R u90 (R u84 Z905 84) 90),Z2117,Z3295,Z4078⟩,⟨(R u84 Z1219 84),Z2330,Z3575,(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1349,Z2383,Z3645⟩,⟨Z503,Z1611,(R Z2645 u123 123),Z3874⟩,⟨(R u71 Z746 71),(R u101 Z1892 101),(R Z2884 u64 64),Z4008⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2217 u123 123),Z3327,Z4116⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1418 u20 20) u26 26) u60 60),Z2418,Z3712⟩,⟨Z552,(R u37 (R u1 Z1672 1) 37),Z2687,Z3907⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),Z3095,Z4045⟩,⟨(R u7 Z1132 7),Z2261,Z3417,Z4136⟩⟩,⟨⟨(R u71 Z363 71),Z1553,Z2485,Z3758⟩,⟨Z599,(R (R Z1761 u66 66) u97 97),(R u101 Z2745 101),Z3949⟩,⟨Z808,Z2054,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4064⟩,⟨Z1182,(R u37 Z2278 37),Z3469,(R Z4155 u60 60)⟩⟩,⟨⟨Z455,Z1572,Z2583,Z3820⟩,⟨Z696,(R Z1844 u44 44),Z2815,Z3970⟩,⟨Z932,(R Z2142 u58 58),Z3299,Z4091⟩,⟨(R u84 Z1225 84),(R u62 Z2341 62),Z3582,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨Z159,(R Z1364 u59 59),Z2389,Z3656⟩,⟨(R u73 Z522 73),(R Z1627 u30 30),Z2653,Z3878⟩,⟨Z758,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2907 u118 118),Z4012⟩,⟨Z1032,(R Z2222 u123 123),Z3339,Z4120⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1471 u30 30) u61 61),(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨(R Z568 u44 44),Z1723,(R u84 Z2691 84),Z3925⟩,⟨Z785,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4050⟩,⟨(R u7 Z1141 7),Z2265,Z3433,Z4141⟩⟩,⟨⟨(R u71 Z368 71),Z1557,(R u57 Z2490 57),Z3763⟩,⟨(R (R Z625 u5 5) u9 9),(R (R Z1813 u67 67) u97 97),(R u62 (R u54 Z2762 54) 62),Z3953⟩,⟨(R u1 Z827 1),(R u57 Z2067 57),Z3246,Z4069⟩,⟨Z1197,(R Z2299 u61 61),Z3506,Z4161⟩⟩,⟨⟨(R u73 Z467 73),Z1585,(R (R Z2593 u118 118) u122 122),Z3829⟩,⟨(R u7 Z713 7),Z1858,Z2830,Z3974⟩,⟨(R u84 Z950 84),Z2158,Z3309,Z4101⟩,⟨(R u57 Z1248 57),(R u62 Z2345 62),Z3589,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2362,Z3614⟩,⟨(R u90 Z478 90),Z1591,(R Z2615 u59 59),Z3840⟩,⟨(R u7 Z722 7),Z1868,Z2856,Z4000⟩,⟨(R u84 Z1000 84),(R Z2169 u122 122),Z3317,Z4108⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1388 u89 89) u92 92),Z2404,Z3666⟩,⟨(R u73 Z535 73),(R (R Z1632 u30 30) u64 64),(R u84 Z2680 84),Z3883⟩,⟨Z765,(R u101 Z1932 101),(R u57 Z2926 57),Z4035⟩,⟨Z1076,Z2254,Z3382,(R Z4126 u60 60)⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1527 90),(R (R Z2461 u44 44) u64 64),Z3735⟩,⟨Z583,Z1730,(R u54 (R u37 Z2710 37) 54),Z3939⟩,⟨Z795,Z2028,(R u121 Z3149 121),Z4056⟩,⟨(R u71 Z1163 71),Z2270,Z3443,Z4147⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1563,(R u121 Z2516 121),Z3780⟩,⟨(R Z675 u30 30),Z1822,(R u62 (R u54 Z2770 54) 62),Z3959⟩,⟨(R Z887 u20 20),(R u121 (R u73 Z2100 73) 121),(R Z3260 u123 123),Z4074⟩,⟨Z1210,(R u101 Z2317 101),Z3550,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1341,Z2373,Z3619⟩,⟨Z493,Z1600,Z2630,Z3866⟩,⟨(R u71 Z736 71),(R u37 (R Z1888 u5 5) 37),(R u54 Z2863 54),Z4005⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z2194 u44 44) u59 59),Z3322,Z4113⟩⟩,⟨⟨Z288,(R (R Z1393 u89 89) u123 123),Z2411,Z3707⟩,⟨Z548,(R Z1657 u92 92),Z2684,Z3895⟩,⟨Z772,(R u101 Z1940 101),(R u121 Z2939 121),Z4042⟩,⟨(R Z1124 u118 118),Z2258,Z3388,Z4133⟩⟩,⟨⟨(R u7 Z344 7),(R u90 Z1538 90),Z2479,Z3754⟩,⟨(R Z596 u92 92),Z1752,(R u101 Z2738 101),Z3945⟩,⟨Z801,Z2035,Z3211,Z4060⟩,⟨(R u71 Z1172 71),Z2274,Z3452,Z4152⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1568,Z2541,Z3787⟩,⟨Z686,(R Z1839 u44 44),Z2806,Z3965⟩,⟨(R u90 Z908 90),(R (R Z2138 u44 44) u58 58),Z3296,Z4085⟩,⟨(R u84 Z1220 84),(R u62 Z2332 62),Z3577,(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1355,Z2385,Z3652⟩,⟨Z512,Z1612,Z2647,Z3875⟩,⟨(R u71 Z748 71),(R u101 Z1895 101),Z2890,Z4009⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2219 u123 123),Z3328,Z4117⟩⟩,⟨⟨(R u71 Z321 71),Z1447,Z2430,Z3713⟩,⟨Z557,(R u37 (R u1 Z1677 1) 37),(R u84 Z2688 84),Z3909⟩,⟨Z777,(R u37 (R u7 Z1974 7) 37),(R (R Z3099 u122 122) u123 123),Z4046⟩,⟨(R u7 Z1135 7),Z2262,Z3425,(R Z4137 u60 60)⟩⟩,⟨⟨(R u71 Z365 71),Z1554,Z2486,Z3759⟩,⟨Z602,(R (R Z1763 u66 66) u97 97),(R u62 (R u54 Z2755 54) 62),Z3950⟩,⟨Z809,Z2056,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4065⟩,⟨Z1184,(R u37 Z2285 37),Z3477,Z4157⟩⟩,⟨⟨Z458,Z1579,(R (R Z2588 u118 118) u122 122),Z3823⟩,⟨Z698,Z1852,Z2817,Z3971⟩,⟨Z935,(R (R Z2143 u44 44) u58 58),Z3300,Z4093⟩,⟨(R u84 Z1226 84),Z2342,Z3583,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z1365 u59 59),Z2392,Z3658⟩,⟨(R u73 Z523 73),(R (R Z1628 u30 30) u64 64),Z2674,Z3879⟩,⟨Z759,(R u37 Z1906 37),(R Z2908 u118 118),Z4013⟩,⟨Z1038,Z2250,Z3351,Z4121⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1475,(R Z2457 u44 44),Z3719⟩,⟨(R Z569 u44 44),Z1726,(R u84 Z2692 84),Z3929⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),(R (R Z3104 u92 92) u122 122),Z4051⟩,⟨(R u7 Z1145 7),Z2266,Z3434,Z4142⟩⟩,⟨⟨(R u71 Z369 71),Z1558,(R u57 Z2493 57),Z3764⟩,⟨(R u73 Z626 73),(R (R Z1814 u67 67) u97 97),(R u62 (R u54 Z2764 54) 62),Z3954⟩,⟨(R u1 Z830 1),(R u57 Z2070 57),Z3247,Z4070⟩,⟨Z1202,(R u101 Z2304 101),Z3521,(R Z4162 u60 60)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1586,Z2594,Z3830⟩,⟨(R u7 Z714 7),Z1859,Z2834,Z3975⟩,⟨(R u84 Z952 84),(R Z2164 u122 122),Z3310,Z4103⟩,⟨(R u57 Z1250 57),(R u62 Z2346 62),Z3591,(R u57 Z1250 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2366,Z3615⟩,⟨Z479,Z1592,(R Z2616 u59 59),Z3841⟩,⟨(R u7 Z723 7),Z1869,Z2858,Z4001⟩,⟨(R u84 Z1006 84),Z2170,Z3318,Z4109⟩⟩,⟨⟨Z261,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2406,Z3668⟩,⟨Z538,Z1636,Z2681,Z3884⟩,⟨Z768,(R u101 Z1933 101),(R u57 Z2927 57),Z4038⟩,⟨Z1079,Z2255,Z3384,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1531 90),Z2471,Z3739⟩,⟨Z587,Z1732,(R u37 Z2712 37),Z3941⟩,⟨Z797,Z2029,(R u121 Z3150 121),Z4057⟩,⟨(R u71 Z1167 71),Z2271,Z3445,Z4148⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1564,(R u121 Z2519 121),Z3782⟩,⟨(R Z677 u30 30),Z1825,(R u62 (R u54 Z2771 54) 62),Z3961⟩,⟨(R u90 (R u84 Z901 84) 90),(R u121 Z2102 121),(R Z3262 u123 123),Z4075⟩,⟨(R u84 Z1213 84),Z2325,Z3572,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1344,(R Z2379 u126 126),Z3620⟩,⟨Z499,Z1603,(R Z2641 u123 123),Z3868⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),Z2869,Z4006⟩,⟨(R u84 Z1019 84),(R (R Z2195 u44 44) u59 59),Z3323,Z4114⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1400,Z2414,Z3708⟩,⟨Z549,(R Z1658 u92 92),Z2685,Z3901⟩,⟨Z774,(R u37 (R u7 Z1962 7) 37),(R u121 Z2942 121),Z4043⟩,⟨(R Z1125 u118 118),Z2259,Z3390,Z4134⟩⟩,⟨⟨(R u71 Z361 71),(R u90 Z1543 90),Z2481,Z3756⟩,⟨(R Z597 u92 92),Z1755,(R u101 Z2740 101),Z3946⟩,⟨Z802,Z2050,Z3231,Z4061⟩,⟨(R u71 Z1174 71),Z2275,Z3458,Z4153⟩⟩,⟨⟨Z440,Z1569,(R Z2565 u58 58),Z3789⟩,⟨Z688,(R Z1842 u44 44),Z2808,Z3968⟩,⟨Z917,(R (R Z2140 u44 44) u58 58),Z3297,Z4087⟩,⟨(R u84 Z1221 84),Z2333,Z3578,(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨Z141,Z1358,Z2386,Z3653⟩,⟨(R Z515 u9 9),Z1614,Z2648,Z3876⟩,⟨(R u71 Z749 71),(R u101 Z1896 101),Z2893,Z4010⟩,⟨Z1025,(R Z2220 u123 123),Z3333,Z4118⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1469 u30 30) u61 61),Z2432,Z3715⟩,⟨Z558,(R u37 (R u1 Z1678 1) 37),(R u84 Z2689 84),Z3921⟩,⟨Z778,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4047 u60 60)⟩,⟨(R u7 Z1137 7),Z2263,Z3427,Z4139⟩⟩,⟨⟨(R u71 Z366 71),Z1555,Z2487,Z3760⟩,⟨Z609,Z1773,(R u62 (R u54 Z2758 54) 62),Z3951⟩,⟨(R u1 Z817 1),Z2057,(R (R Z3236 u59 59) u64 64),Z4067⟩,⟨Z1191,(R u37 Z2291 37),Z3488,Z4158⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z1580,(R (R Z2589 u118 118) u122 122),Z3824⟩,⟨Z700,Z1853,Z2824,Z3972⟩,⟨(R Z940 u20 20),Z2144,Z3307,Z4095⟩,⟨(R u84 Z1227 84),(R u62 Z2343 62),Z3585,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z1366 u59 59),Z2394,Z3661⟩,⟨Z525,(R (R Z1629 u30 30) u64 64),Z2675,Z3880⟩,⟨Z761,(R u37 Z1910 37),(R Z2909 u118 118),(R Z4014 u60 60)⟩,⟨(R Z1046 u5 5),Z2251,Z3353,Z4122⟩⟩,⟨⟨Z334,Z1477,(R (R Z2458 u44 44) u64 64),Z3721⟩,⟨(R Z570 u44 44),Z1727,(R u84 Z2693 84),Z3931⟩,⟨Z790,Z2011,(R u121 Z3142 121),Z4053⟩,⟨(R u7 Z1148 7),Z2267,Z3436,Z4143⟩⟩,⟨⟨(R u71 Z370 71),Z1559,(R u57 Z2497 57),Z3775⟩,⟨(R u73 Z631 73),(R (R Z1817 u67 67) u97 97),(R u54 Z2766 54),Z3955⟩,⟨Z833,(R u57 Z2076 57),Z3251,Z4071⟩,⟨(R Z1205 u20 20),(R u101 Z2310 101),Z3542,Z4164⟩⟩,⟨⟨(R u73 Z470 73),Z1588,Z2601,Z3833⟩,⟨(R u7 Z716 7),Z1862,Z2837,Z3976⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2166 u122 122),(R Z3313 u126 126),Z4105⟩,⟨(R u57 Z1253 57),(R u62 Z2348 62),Z3596,(R u57 Z1253 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2368,Z3616⟩,⟨(R u90 Z482 90),Z1597,(R Z2618 u59 59),Z3854⟩,⟨(R u7 Z725 7),Z1870,Z2859,Z4002⟩,⟨(R u84 Z1012 84),(R (R Z2191 u44 44) u59 59),Z3319,Z4110⟩⟩,⟨⟨Z264,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2407,Z3670⟩,⟨Z546,(R Z1654 u92 92),(R u84 Z2682 84),Z3885⟩,⟨Z770,(R u101 Z1936 101),(R u57 Z2928 57),Z4039⟩,⟨(R u54 Z1080 54),Z2256,Z3385,Z4130⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1532 90),Z2476,Z3750⟩,⟨(R Z593 u92 92),Z1735,(R u37 Z2716 37),Z3943⟩,⟨Z799,Z2031,(R Z3155 u126 126),Z4058⟩,⟨(R u71 Z1169 71),Z2272,Z3446,Z4149⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1565,(R u121 Z2525 121),Z3784⟩,⟨(R Z678 u30 30),Z1831,(R u54 Z2772 54),Z3963⟩,⟨(R u84 Z903 84),(R u121 (R u73 Z2106 73) 121),(R Z3263 u123 123),(R Z4076 u60 60)⟩,⟨(R u84 Z1215 84),Z2329,Z3574,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1347,Z2382,Z3632⟩,⟨Z500,Z1606,(R Z2644 u123 123),Z3873⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),(R u54 Z2875 54),Z4007⟩,⟨(R (R u84 Z1020 84) u92 92),Z2205,Z3324,Z4115⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1416 u20 20) u26 26) u60 60),Z2415,Z3710⟩,⟨Z551,(R u37 (R u1 Z1666 1) 37),(R u84 Z2686 84),Z3905⟩,⟨Z775,(R u37 (R u7 Z1971 7) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4044⟩,⟨(R Z1128 u118 118),Z2260,Z3415,Z4135⟩⟩,⟨⟨(R u71 Z362 71),(R Z1550 u126 126),Z2484,Z3757⟩,⟨(R Z598 u92 92),(R (R Z1760 u66 66) u97 97),(R u101 Z2742 101),Z3948⟩,⟨Z804,Z2051,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4062 u60 60)⟩,⟨(R u71 Z1175 71),Z2276,Z3463,Z4154⟩⟩,⟨⟨Z453,Z1571,Z2577,Z3791⟩,⟨Z694,(R Z1843 u44 44),Z2811,Z3969⟩,⟨Z930,(R (R Z2141 u44 44) u58 58),Z3298,Z4089⟩,⟨Z1222,(R u62 Z2335 62),Z3579,Z1222⟩⟩⟩,⟨⟨⟨Z156,(R Z1363 u59 59),Z2388,Z3654⟩,⟨(R Z519 u9 9),Z1623,Z2650,Z3877⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),(R Z2906 u118 118),Z4011⟩,⟨Z1028,(R Z2221 u123 123),Z3337,Z4119⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1470 u30 30) u61 61),Z2435,Z3716⟩,⟨Z560,Z1712,Z2690,Z3923⟩,⟨Z780,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4049⟩,⟨(R u7 Z1139 7),Z2264,Z3432,Z4140⟩⟩,⟨⟨(R u71 Z367 71),Z1556,Z2488,Z3762⟩,⟨(R (R Z621 u5 5) u9 9),Z1788,(R u54 Z2760 54),Z3952⟩,⟨(R u1 Z823 1),Z2064,(R (R Z3237 u59 59) u61 61),Z4068⟩,⟨Z1196,(R u37 Z2294 37),Z3501,(R Z4159 u60 60)⟩⟩,⟨⟨(R (R Z465 u9 9) u26 26),Z1584,(R Z2591 u122 122),Z3825⟩,⟨Z705,Z1855,Z2829,Z3973⟩,⟨(R u84 Z948 84),Z2154,Z3308,(R Z4097 u60 60)⟩,⟨Z1232,Z2344,Z3586,Z1232⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z1367 u59 59),Z2395,Z3663⟩,⟨Z529,(R (R Z1630 u30 30) u64 64),(R u84 Z2677 84),Z3881⟩,⟨Z762,(R u37 Z1912 37),Z2910,Z4016⟩,⟨(R (R Z1072 u69 69) u81 81),Z2252,Z3359,Z4124⟩⟩,⟨⟨(R u7 Z337 7),(R Z1496 u89 89),(R Z2459 u64 64),Z3722⟩,⟨(R Z571 u44 44),Z1728,Z2700,(R Z3933 u60 60)⟩,⟨Z791,Z2022,(R u121 Z3143 121),Z4054⟩,⟨(R u7 Z1149 7),Z2268,Z3437,(R Z4144 u60 60)⟩⟩,⟨⟨Z386,Z1560,(R u57 Z2499 57),Z3776⟩,⟨(R Z649 u69 69),Z1818,(R u62 (R u54 Z2767 54) 62),Z3956⟩,⟨Z864,(R u121 Z2093 121),(R Z3258 u123 123),Z4072⟩,⟨(R Z1207 u20 20),(R u101 Z2311 101),Z3545,(R Z4166 u60 60)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1589,Z2607,Z3835⟩,⟨(R u7 Z719 7),Z1865,Z2841,(R Z3977 u60 60)⟩,⟨(R u84 Z997 84),(R Z2167 u122 122),(R Z3314 u126 126),Z4106⟩,⟨(R u90 Z1331 90),Z2356,Z3610,(R u90 Z1331 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
