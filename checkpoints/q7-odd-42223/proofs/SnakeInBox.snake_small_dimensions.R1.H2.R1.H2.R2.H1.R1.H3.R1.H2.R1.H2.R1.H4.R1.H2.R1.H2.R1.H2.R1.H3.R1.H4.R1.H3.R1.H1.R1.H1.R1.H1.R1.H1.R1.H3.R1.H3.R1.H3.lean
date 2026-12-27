import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2475566 : Store4 := (node (node (node (node (node (lf 1204357) (lf 140200551866527) (lf 8389607532) (lf 1204357)) (node (lf 13745439023113) (lf 9003002017000365523092) (lf 125354526933016) (lf 13745439023113)) (node (lf 1351717) (lf 123710025212121) (lf 1351717) (lf 1351717)) (node (lf 1450129) (lf 16980484301) (lf 1450129) (lf 1450129))) (node (node (lf 10268844169) (lf 125908377215173) (lf 9445881521099733975230) (lf 10268844169)) (node (lf 10671579283) (lf 123709622509721) (lf 125356540198966) (lf 10671579283)) (node (lf 127005875298467) (lf 15369789603) (lf 127005875298467) (lf 127005875298467)) (node (lf 294932) (lf 1153052362330144944) (lf 294932) (lf 294932))) (node (node (lf 10805715081) (lf 8560226109437932765320) (lf 3244303) (lf 10805715081)) (node (lf 14966595743) (lf 68725987057749) (lf 125357211287616) (lf 14966595743)) (node (lf 96218878664867) (lf 7382818854) (lf 96218878664867) (lf 96218878664867)) (node (lf 12953526425) (lf 2056419) (lf 12953526425) (lf 12953526425))) (node (node (lf 14295408773) (lf 14027399313) (lf 3277151) (lf 14295408773)) (node (lf 123708011454623) (lf 1826911) (lf 139651399532616) (lf 123708011454623)) (node (lf 12819226795) (lf 1908967) (lf 12819226795) (lf 12819226795)) (node (lf 69823350956063) (lf 16577650871) (lf 69823350956063) (lf 69823350956063)))) (node (node (node (lf 13221568645) (lf 9371810785588751483038) (lf 16980484317) (lf 13221568645)) (node (lf 119307817394327) (lf 712726) (lf 1409068) (lf 119307817394327)) (node (lf 11611185285) (lf 123709890961617) (lf 11611185285) (lf 11611185285)) (node (lf 483379) (lf 69826438291503) (lf 483379) (lf 483379))) (node (node (lf 9731940485) (lf 125908377182341) (lf 17249067261) (lf 9731940485)) (node (lf 1319061) (lf 119311307448473) (lf 109963645616186) (lf 1319061)) (node (lf 15637733541) (lf 59380608049188) (lf 15637733541) (lf 15637733541)) (node (lf 30239925518358) (lf 1153051262549885104) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 14027202705) (lf 1925325) (lf 3227927) (lf 14027202705)) (node (lf 12819095703) (lf 14832853205) (lf 1736788) (lf 12819095703)) (node (lf 1417261) (lf 9076843046387410583718) (lf 1417261) (lf 1417261)) (node (lf 1532077) (lf 1859763) (lf 1532077) (lf 1532077))) (node (node (lf 1252030385236410391) (lf 14698586323) (lf 3342703) (lf 1252030385236410391)) (node (lf 15100813457) (lf 1576329145188270110) (lf 138552693194836) (lf 15100813457)) (node (lf 1450033) (lf 15638241481) (lf 1450033) (lf 1450033)) (node (lf 106115691405487) (lf 8523833403) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 11074183301) (lf 4362584096) (lf 69826438225983) (lf 11074183301)) (node (lf 119307280490633) (lf 9076798002144061571222) (lf 138550008840236) (lf 119307280490633)) (node (lf 56628540203047) (lf 9445746397716005191888) (lf 56628540203047) (lf 56628540203047)) (node (lf 12282388627) (lf 16040943791) (lf 12282388627) (lf 12282388627))) (node (node (lf 148437157003280) (lf 15436677319) (lf 17249050817) (lf 148437157003280)) (node (lf 1810573) (lf 14967087323) (lf 126456320278586) (lf 1810573)) (node (lf 15637815461) (lf 9003074085041039229092) (lf 15637815461) (lf 15637815461)) (node (lf 7010591510958326464662) (lf 2056437) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 7748434236364146507923) (lf 14832738501) (lf 3260711) (lf 7748434236364146507923)) (node (lf 35736342700049) (lf 15101305045) (lf 1884262) (lf 35736342700049)) (node (lf 4228259887) (lf 7047274597) (lf 4228259887) (lf 4228259887)) (node (lf 2072749) (lf 16980549845) (lf 2072749) (lf 2072749))) (node (node (lf 118208171548823) (lf 1744981) (lf 3219847) (lf 118208171548823)) (node (lf 123708011454617) (lf 140202833862871) (lf 139652339056726) (lf 123708011454617)) (node (lf 11879702701) (lf 9224444023324234498218) (lf 11879702701) (lf 11879702701)) (node (lf 106115691372703) (lf 16980599003) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 9731907717) (lf 141300197744817) (lf 69826371108926) (lf 9731907717)) (node (lf 7969822186296669536392) (lf 123709622509781) (lf 1490998) (lf 7969822186296669536392)) (node (lf 15503515811) (lf 9445746397715736690848) (lf 15503515811) (lf 15503515811)) (node (lf 3422855189) (lf 1144045712696983726) (lf 3422855189) (lf 3422855189))) (node (node (lf 11678236816) (lf 5369307144) (lf 3293449) (lf 11678236816)) (node (lf 6375612447) (lf 14698569883) (lf 109964048269376) (lf 6375612447)) (node (lf 1044931881714614408) (lf 9003074085041038983332) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 9076653869361651826838) (lf 2056439) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 117108257235091) (lf 184723389874192) (lf 3277119) (lf 117108257235091)) (node (lf 10805829785) (lf 139103053717709) (lf 117661166649416) (lf 10805829785)) (node (lf 11879702699) (lf 15638257893) (lf 11879702699) (lf 11879702699)) (node (lf 35738356211759) (lf 17114783959) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 118209782210711) (lf 119311307415701) (lf 1245208) (lf 118209782210711)) (node (lf 15235063971) (lf 1144036915530088606) (lf 138553901154406) (lf 15235063971)) (node (lf 1450157) (lf 16980484331) (lf 1450157) (lf 1450157)) (node (lf 105015911309487) (lf 17114816699) (lf 105015911309487) (lf 105015911309487))))) (node (node (node (node (lf 10872832132) (lf 140200551833775) (lf 8389607516) (lf 10872832132)) (node (lf 88520954929301) (lf 1761367) (lf 138548666662936) (lf 88520954929301)) (node (lf 6778363941) (lf 123710025212113) (lf 6778363941) (lf 6778363941)) (node (lf 12953460881) (lf 16980484269) (lf 12953460881) (lf 12953460881))) (node (node (lf 13490069641) (lf 117111478853765) (lf 9445881521099197104318) (lf 13490069641)) (node (lf 12550627475) (lf 119311441666201) (lf 138550679928886) (lf 12550627475)) (node (lf 1035927981531652258) (lf 15504007331) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1499191) (lf 1071986469257216176) (lf 1499191) (lf 1499191))) (node (node (lf 11879456905) (lf 8560262138234951729288) (lf 3260687) (lf 11879456905)) (node (lf 10671579287) (lf 123709890978005) (lf 138551351017536) (lf 10671579287)) (node (lf 837765199746654370) (lf 9076870068535266394310) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 549473243359494170) (lf 2056403) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 1237015) (lf 15101206673) (lf 3318163) (lf 1237015)) (node (lf 10805780625) (lf 69825498701911) (lf 117661971955796) (lf 10805780625)) (node (lf 16040452267) (lf 15638257865) (lf 16040452267) (lf 16040452267)) (node (lf 69823216705591) (lf 2056315) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 10000375941) (lf 9371806279240076607646) (lf 9445872513900345131228) (lf 10000375941)) (node (lf 119307280507017) (lf 122609976533143) (lf 109962706092076) (lf 119307280507017)) (node (lf 15369347237) (lf 141302345474257) (lf 15369347237) (lf 15369347237)) (node (lf 3959873587) (lf 201219084509230) (lf 3959873587) (lf 3959873587))) (node (node (lf 11611021453) (lf 954875284611965060) (lf 17249067233) (lf 11611021453)) (node (lf 1220749) (lf 123709622395033) (lf 116560715481146) (lf 1220749)) (node (lf 11879637129) (lf 6980149284) (lf 11879637129) (lf 11879637129)) (node (lf 100617327796375) (lf 1007667) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 7674638256168252833928) (lf 15705260236) (lf 3277079) (lf 7674638256168252833928)) (node (lf 14966841503) (lf 16980353243) (lf 1753174) (lf 14966841503)) (node (lf 59926672416805) (lf 9076870068535266164902) (lf 59926672416805) (lf 59926672416805)) (node (lf 2072763) (lf 1728691) (lf 2072763) (lf 2072763))) (node (node (lf 100615582834835) (lf 14295916691) (lf 3252619) (lf 100615582834835)) (node (lf 15101075617) (lf 123710025195735) (lf 139652204838996) (lf 15101075617)) (node (lf 35737416622125) (lf 1908937) (lf 35737416622125) (lf 35737416622125)) (node (lf 106115691405471) (lf 1702429936701104186) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 13221666949) (lf 4362469408) (lf 69827176546398) (lf 13221666949)) (node (lf 6789122479188201341064) (lf 9076770979996205891734) (lf 139649520484396) (lf 6789122479188201341064)) (node (lf 161631833538599) (lf 8302034753247350751392) (lf 161631833538599) (lf 161631833538599)) (node (lf 12550824099) (lf 17114718439) (lf 12550824099) (lf 12550824099))) (node (node (lf 1302673) (lf 15436792007) (lf 17248821441) (lf 1302673)) (node (lf 990879889287708812) (lf 14967070931) (lf 138550948364346) (lf 990879889287708812)) (node (lf 15637881009) (lf 8707908163813707907236) (lf 15637881009) (lf 15637881009)) (node (lf 9076653869361651925158) (lf 2007267) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1220629) (lf 15906480325) (lf 3309863) (lf 1220629)) (node (lf 53330676293657) (lf 139103322218701) (lf 2064508) (lf 53330676293657)) (node (lf 7449485359) (lf 57731273498697) (lf 7449485359) (lf 7449485359)) (node (lf 1564735) (lf 16443547861) (lf 1564735) (lf 1564735))) (node (node (lf 118209782161559) (lf 753749) (lf 94568200896536) (lf 118209782161559)) (node (lf 123708011454609) (lf 140202833862815) (lf 138553498501216) (lf 123708011454609)) (node (lf 12953460911) (lf 1941613) (lf 12953460911) (lf 12953460911)) (node (lf 140200686117047) (lf 16980598971) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 10268778629) (lf 17248559281) (lf 140203773386943) (lf 10268778629)) (node (lf 7969822190145161576584) (lf 119311441764553) (lf 109963377180726) (lf 7969822190145161576584)) (node (lf 12282355879) (lf 9445746396616225063072) (lf 12282355879) (lf 12282355879)) (node (lf 409636) (lf 16040960209) (lf 409636) (lf 409636))) (node (node (lf 5435957257) (lf 6979919880) (lf 3326217) (lf 5435957257)) (node (lf 4228112407) (lf 16846119067) (lf 116561118134336) (lf 4228112407)) (node (lf 1044936279761125512) (lf 1892455) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 9076653868811560468630) (lf 2023651) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 10268876933) (lf 184724396580880) (lf 3350935) (lf 10268876933)) (node (lf 15100813471) (lf 14832804045) (lf 125357748158536) (lf 15100813471)) (node (lf 12819243183) (lf 128108608659657) (lf 12819243183) (lf 12819243183)) (node (lf 35738356211743) (lf 17114783927) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 963857191877664914) (lf 9003002018649834406084) (lf 109961363914776) (lf 963857191877664914)) (node (lf 11476983971) (lf 1843297) (lf 139653412798566) (lf 11476983971)) (node (lf 11879686289) (lf 16980484325) (lf 11879686289) (lf 11879686289)) (node (lf 105015911309471) (lf 16846250171) (lf 105015911309471) (lf 105015911309471))))) (node (node (node (node (lf 10000343173) (lf 140200551833759) (lf 8389492828) (lf 10000343173)) (node (lf 84122774184073) (lf 770135) (lf 100067101294636) (lf 84122774184073)) (node (lf 11611185315) (lf 123710025179345) (lf 11611185315) (lf 11611185315)) (node (lf 1466419) (lf 139104127590605) (lf 1466419) (lf 1466419))) (node (node (lf 13490135177) (lf 125907571875973) (lf 9445881518900173848766) (lf 13490135177)) (node (lf 14698373275) (lf 123709622493385) (lf 105565599039546) (lf 14698373275)) (node (lf 11879637157) (lf 1876069) (lf 11879637157) (lf 11879637157)) (node (lf 34088551858214) (lf 1153052362329948336) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 11879587985) (lf 8560262142083443769480) (lf 3293455) (lf 11879587985)) (node (lf 12819095707) (lf 139103322218715) (lf 139650862661696) (lf 12819095707)) (node (lf 1053937981860438178) (lf 9076870068535266394278) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1581243) (lf 2056371) (lf 1581243) (lf 1581243))) (node (node (lf 47830836387863) (lf 1008921229187940496) (lf 3285391) (lf 47830836387863)) (node (lf 12953329817) (lf 53332690001951) (lf 125358553464916) (lf 12953329817)) (node (lf 12819226791) (lf 15638241481) (lf 12819226791) (lf 12819226791)) (node (lf 96114251522628260181950494) (lf 8523849851) (lf 96114251522628260181950494) (lf 96114251522628260181950494)))) (node (node (node (lf 11074117765) (lf 1581121) (lf 2089087) (lf 11074117765)) (node (lf 88520954912905) (lf 9076798002144061571270) (lf 116559775957036) (lf 88520954912905)) (node (lf 15369281669) (lf 141302345441489) (lf 15369281669) (lf 15369281669)) (node (lf 12550856883) (lf 16040943847) (lf 12550856883) (lf 12550856883))) (node (node (lf 112711552868493) (lf 1026932878649892996) (lf 17249067201) (lf 112711552868493)) (node (lf 14832279693) (lf 1008925627905638600) (lf 117660227125306) (lf 14832279693)) (node (lf 15637815463) (lf 130307497435301) (lf 15637815463) (lf 15637815463)) (node (lf 105015642742935) (lf 999474) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 10134659219) (lf 14027432133) (lf 3178785) (lf 10134659219)) (node (lf 1318945) (lf 123709890928845) (lf 1835104) (lf 1318945)) (node (lf 8707655931444491223180) (lf 9076870067985174806694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1581229) (lf 9224480056518695862450) (lf 1581229) (lf 1581229))) (node (node (lf 118207768879251) (lf 14698602707) (lf 3187075) (lf 118207768879251)) (node (lf 106113677861009) (lf 140202833862875) (lf 125358687682646) (lf 106113677861009)) (node (lf 35737416605713) (lf 16846282987) (lf 35737416605713) (lf 35737416605713)) (node (lf 140200686117051) (lf 17114833147) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 13221798021) (lf 12953575601) (lf 69827176546366) (lf 13221798021)) (node (lf 7969714099905612644488) (lf 9076798002144061472918) (lf 102266795671606) (lf 7969714099905612644488)) (node (lf 11745419427) (lf 9445746397716005191840) (lf 11745419427) (lf 11745419427)) (node (lf 12550824083) (lf 16040911023) (lf 12550824083) (lf 12550824083))) (node (node (lf 1433745) (lf 1646665) (lf 1157564759124213952) (lf 1433745)) (node (lf 2214846487) (lf 16846151899) (lf 139650460008506) (lf 2214846487)) (node (lf 828759099600830600) (lf 9003056068993060733092) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 9076653869361651925142) (lf 2007251) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 5704458261) (lf 13758931085) (lf 3178801) (lf 5704458261)) (node (lf 53330676293649) (lf 15101305037) (lf 2080894) (lf 53330676293649)) (node (lf 7449468967) (lf 7047274569) (lf 7449468967) (lf 7449468967)) (node (lf 35738356244535) (lf 138554908639444) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 100615985488019) (lf 6174711828) (lf 100065759117336) (lf 100615985488019)) (node (lf 11208532131) (lf 140202699612375) (lf 138553766936676) (lf 11208532131)) (node (lf 1450159) (lf 68726792429613) (lf 1450159) (lf 1450159)) (node (lf 140200686117039) (lf 17114816747) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 110511187370117) (lf 9445602264933327044768) (lf 9445881521099734106334) (lf 110511187370117)) (node (lf 7969822190145161560200) (lf 119311441764505) (lf 116560447045686) (lf 7969822190145161560200)) (node (lf 15503581351) (lf 15504023779) (lf 15503581351) (lf 15503581351)) (node (lf 409620) (lf 17248886993) (lf 409620) (lf 409620))) (node (node (lf 3288604689) (lf 128107668971721) (lf 3162383) (lf 3288604689)) (node (lf 10805829783) (lf 9224371956933029675162) (lf 117660629778496) (lf 10805829783)) (node (lf 1044936280432230536) (lf 7382827111) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12953526455) (lf 2023635) (lf 12953526455) (lf 12953526455))) (node (node (lf 14295441557) (lf 15101206733) (lf 3178833) (lf 14295441557)) (node (lf 106113677910169) (lf 16980353237) (lf 126457259802696) (lf 106113677910169)) (node (lf 16040468655) (lf 15638257893) (lf 16040468655) (lf 16040468655)) (node (lf 69823350956087) (lf 16577781975) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1253401) (lf 9003002018649834406036) (lf 116558433779736) (lf 1253401)) (node (lf 12013854883) (lf 53332690051105) (lf 139654889193596) (lf 12013854883)) (node (lf 12953460881) (lf 15906676941) (lf 12953460881) (lf 12953460881)) (node (lf 140200551866551) (lf 16846119099) (lf 140200551866551) (lf 140200551866551))))) (node (node (node (node (lf 11074084997) (lf 7084410014100092207262) (lf 17249050875) (lf 11074084997)) (node (lf 88520954929289) (lf 6308945942) (lf 102266124582956) (lf 88520954929289)) (node (lf 15369281699) (lf 123710025179297) (lf 15369281699) (lf 15369281699)) (node (lf 450611) (lf 1957999) (lf 450611) (lf 450611))) (node (node (lf 900803498022609028) (lf 125908377247941) (lf 9408965512754617893054) (lf 900803498022609028)) (node (lf 1319067) (lf 123709622493337) (lf 1523770) (lf 1319067)) (node (lf 11208532105) (lf 7248609381) (lf 11208532105) (lf 11208532105)) (node (lf 34088551858198) (lf 1153052362061512880) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 14027071633) (lf 1794253) (lf 3326223) (lf 14027071633)) (node (lf 14966579355) (lf 139103053766869) (lf 1638472) (lf 14966579355)) (node (lf 1053944579064430763) (lf 8781695141208057757862) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16980123835) (lf 1859795) (lf 16980123835) (lf 16980123835))) (node (node (lf 47832447000599) (lf 14430150867) (lf 3309935) (lf 47832447000599)) (node (lf 15100813465) (lf 69825364418591) (lf 126458065109076) (lf 15100813465)) (node (lf 16040583343) (lf 1908965) (lf 16040583343) (lf 16040583343)) (node (lf 106115691405495) (lf 8389615675) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 13221601413) (lf 4362584112) (lf 69827243663455) (lf 13221601413)) (node (lf 101715631349909) (lf 8191327264458147414166) (lf 117659287601196) (lf 101715631349909)) (node (lf 1368103) (lf 123709622460577) (lf 1368103) (lf 1368103)) (node (lf 12282388643) (lf 17114718443) (lf 12282388643) (lf 12282388643))) (node (node (lf 918828891648401540) (lf 14362935495) (lf 17249050849) (lf 918828891648401540)) (node (lf 1810581) (lf 977398781112287384) (lf 125356808634426) (lf 1810581)) (node (lf 12416508041) (lf 9003074085041039229124) (lf 12416508041) (lf 12416508041)) (node (lf 135802505322647) (lf 2023669) (lf 135802505322647) (lf 135802505322647))) (node (node (lf 10403111059) (lf 15906513101) (lf 3277089) (lf 10403111059)) (node (lf 53330676293663) (lf 139103322218709) (lf 1867876) (lf 53330676293663)) (node (lf 3288719399) (lf 1908841) (lf 3288719399) (lf 3288719399)) (node (lf 2072769) (lf 16980549861) (lf 2072769) (lf 2072769))) (node (node (lf 100615985504407) (lf 14430134419) (lf 3195259) (lf 100615985504407)) (node (lf 123705863905425) (lf 123710025195679) (lf 138552827412566) (lf 123705863905425)) (node (lf 1369121227842879504) (lf 16040943787) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 106115691372719) (lf 16980599019) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 145137145610249) (lf 17248559295) (lf 69827176415294) (lf 145137145610249)) (node (lf 7969822190145161576596) (lf 9076798001593970114710) (lf 105565330604086) (lf 7969822190145161576596)) (node (lf 12282290339) (lf 9445746397716005126304) (lf 12282290339) (lf 12282290339)) (node (lf 837769598262853778) (lf 17114718383) (lf 837769598262853778) (lf 837769598262853778))) (node (node (lf 1433759) (lf 6979977289) (lf 3350935) (lf 1433759)) (node (lf 4228128799) (lf 14967070875) (lf 1572928) (lf 4228128799)) (node (lf 1044936280432230564) (lf 9003074083391570215076) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 9076626847213796245654) (lf 2007219) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10268876947) (lf 1712209) (lf 3260721) (lf 10268876947)) (node (lf 10625756950164884619280) (lf 16980386013) (lf 116561655005256) (lf 10625756950164884619280)) (node (lf 7449600047) (lf 7047258185) (lf 7449600047) (lf 7449600047)) (node (lf 69823350956091) (lf 17114783975) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 118209782145171) (lf 696340) (lf 102264782405656) (lf 118209782145171)) (node (lf 12013838499) (lf 1144037465621479582) (lf 139653278580836) (lf 12013838499)) (node (lf 12953460911) (lf 15906726117) (lf 12953460911) (lf 12953460911)) (node (lf 140200686117023) (lf 17114816731) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 13490004101) (lf 125907840344261) (lf 9445881521099734106302) (lf 13490004101)) (node (lf 1269787) (lf 123709622509769) (lf 123157516910646) (lf 1269787)) (node (lf 15503646887) (lf 15772459235) (lf 15503646887) (lf 15503646887)) (node (lf 3355738132) (lf 1153052362330144976) (lf 3355738132) (lf 3355738132))) (node (node (lf 5436219409) (lf 8560262142083443769540) (lf 3211535) (lf 5436219409)) (node (lf 12819112095) (lf 1810525) (lf 123158187999296) (lf 12819112095)) (node (lf 1044936280432214152) (lf 6980165670) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12416639129) (lf 2023603) (lf 12416639129) (lf 12416639129))) (node (node (lf 117108257235077) (lf 15101206729) (lf 3293521) (lf 117108257235077)) (node (lf 123705863954585) (lf 16980353229) (lf 138551887888456) (lf 123705863954585)) (node (lf 11745452199) (lf 15638257865) (lf 11745452199) (lf 11745452199)) (node (lf 69823350956079) (lf 16577781943) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 18143619768341) (lf 9002984002601856041108) (lf 117657945423896) (lf 18143619768341)) (node (lf 8338730055520019054755) (lf 53332622835744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581233) (lf 15906676909) (lf 1581233) (lf 1581233)) (node (lf 140200551866543) (lf 2072701) (lf 140200551866543) (lf 140200551866543))))))
set_option maxRecDepth 65536 in
private def p2475566 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92a27fc22104f5 0xa22165c2cb05be 0x47c09e450180ce 0x11b422a450386c2) (w 0x1156018816f087a 0xca2282c3730801 0xb4c12545078206 0x61c0ce4509858a)) (q (w 0x14360c4819a8a17 0x842287c1d10915 0xb34125451181a6 0x6240ce45138586) (w 0x145e1bf83308a2b 0x48a28cc1870759 0x40c0cd40fb81f6 0xc421b84468247))) (q (q (w 0xdcc15f8404886f 0x164135827c880b 0xa36133828c888f 0xd1228dc1910005) (w 0xa4a28ec31d06ba 0x78c20b451f84ce 0x114623284508a43 0xcaa291c0590005)) (q (w 0x97c122452586a2 0xaa402c80988a4f 0x14ae1ec82908a53 0xf1c190852304fd) (w 0x9a413e452387a6 0x14be0b980388a5b 0x14c60b9811b0279 0xe2299c1ef0361)))) (q (q (q (w 0x14de0ad8535817e 0x14e608b818f0361 0x7bc1dfc3bf0371 0xe2299c11b0a66) (w 0x61c0d241eb83d6 0x45c0c781b68a77 0x45608a81388a7b 0x14fe1e982210669)) (q (w 0xa2a0c3e70805 0xdd42004543822e 0xfb4205454587ca 0x152608f813a8a8f) (w 0x152e12982510815 0xcba2a6c37b0661 0x46c01c454f863a 0x4f407a813e8aa3))) (q (q (w 0x7d40fb80388aa7 0x97c155831a8aab 0x156616b80e70aaf 0x156e1f783f10495) (w 0x157608d81f90361 0x7aa2afc2e3082d 0x99c13e41e983d2 0x1740f5c2dd07a2)) (q (w 0x158e0c7851a8ac3 0xe22b2c189033d 0x6d20ffc1ff0402 0x884197420187b6) (w 0x15a61d584028acf 0x9da2b5c3ab082d 0xec11b456d80aa 0xadc17b403b8476))))) (q (q (q (q (w 0xf9420040c7818e 0x8cc1b1822e856f 0x15c60e0821c8adf 0x90a0c1c1830a5d) (w 0x9fa121c01d0446 0xc7c197452f80be 0x5d401c457386ee 0x15de1bc839e8aeb)) (q (w 0x8a419a4579871e 0xe22bdc3d3021a 0x4ea2bec0c1008a 0x119422c457f821a) (w 0x79601881e50886 0x1166076817d0ae1 0x8aa2b8c073036d 0xcc419a82530012))) (q (q (w 0x262bd810d0276 0x102a129c2250669 0xf3c1e0831f0a12 0x160608b81b28a13) (w 0x156a043c0870269 0xd9c19845838702 0x66c080810309ee 0x161624983c10762)) (q (w 0x161e03981bf0369 0xdcc1c2832709ed 0xcc22c4c3ed0ab6 0x40c27b858b86ba) (w 0x4042c181d10926 0x12d41e083b10a1a 0x16122c1c3f307da 0x13ec1aa858903a2)))) (q (q (q (w 0x12d40c484e10b06 0xcc227dc3ed07e6 0x40c27b858386d2 0x161608083c10762) (w 0x14342c281d10925 0x13ec1f983ed096a 0x6ca27dc55b0702 0x1cc0da458583a6)) (q (w 0x163603b81b68b13 0x14322c7c11f0365 0x40428645918206 0x165612683a88b27) (w 0x69a21fc43f0061 0x61c0cd406780ce 0x9d616082748b2f 0x6dc0da81650a69))) (q (q (w 0x166616382bc8a6b 0xbda2cdc2dd04f9 0xbde149829504da 0x102a299c1bd0a65) (w 0x16761dc83af0702 0x167e1eb83930685 0x6922d0c0250279 0x74c0d245a3829e)) (q (w 0x169e1f284168b4b 0xcc22d4c0230279 0x5122d5c3cf021a 0x15a40ce414586de) (w 0x167e18e859e86df 0x15fa201c3e50805 0x15a40cd401f803e 0xce41d983328ad3)))))) (q (q (q (q (q (w 0xce615f82728667 0xee621283b90845 0xe2211c0210095 0xe2212c203040a) (w 0x6ca0f7c1f103de 0x1bc2a8457f8236 0x16922d6c1b50366 0x1b414845a5821e)) (q (w 0x110e232844280db 0xa3e14783bd0529 0xa561bf810b0665 0x11322d7c3dd0a39) (w 0x1136018843d08da 0xcca07ec0fd0799 0x1cc14745b186fe 0x16d61cb83a48b67))) (q (q (w 0x1e61f080790369 0x113e22b8465089d 0x5c60bd81710071 0xbc412f829f0621) (w 0x115e03b81b482f7 0x3fa232c3c10689 0x11429b45b78642 0x14de1b383a0808b)) (q (w 0xc52221c4430061 0x10b410e45b985e2 0x58c0a245bb83e6 0x3ee0af80fa828b) (w 0x1572298c1bd0a61 0xd44194455d831a 0x15e621485788b7b 0x1662121c2a90485)))) (q (q (q (w 0x6fc2d6459984d2 0x110622080308b5b 0xc221ec43d0061 0x11bc1f54031888a) (w 0x10f6236843c87d7 0x11221f5c47107d5 0x118c21c444588d6 0x1126231845e8873)) (q (w 0x10ea018c4630061 0xfc42cc443b88b6 0x64e0c9800288b7 0xd1e1a383bb0695) (w 0xcda1a5c187034d 0x64025433787a6 0x117e1e984fe8033 0xf320c9c1950325))) (q (q (w 0xaf2231c3d3063e 0x8401c446b87fa 0x254097809688db 0x4be08781a900c6) (w 0x92a02ac0550339 0xfa42af41a98702 0x11c6026807a88df 0x13fe1f481d70abd)) (q (w 0x11060ef81e10881 0x166604f82e10579 0x87e10f835b065d 0x105a224c44908a5) (w 0xe1c1a245bf83ae 0x2dc05c84168b83 0x10c421484c4816f 0x17160c481c28b87))))) (q (q (q (q (w 0x171e1e7837b0815 0x1072100c1f30401 0x104a2e4c38f07ea 0x77420b45cb870e) (w 0xecc1e3827e8b9b 0xa36178828c8b9f 0xf4c11085cf0669 0x174e009822c8ba3)) (q (w 0x8422bac1810ae9 0x175e0ed85d5819e 0x15322ecc2a904fd 0xc741a4454d86ce) (w 0x17760c380548bb7 0xe622efc0150455 0x5761d4839f02ba 0xcba111c2230a5d))) (q (q (w 0x32c03c452f8bbe 0xa3c14982f70796 0x14008813a851f 0xbde08783408527) (w 0x9021a0c0d50425 0xdac1d342418046 0x159e1e985668bbf 0x1786178842b0839)) (q (w 0xcba2cfc3590b3d 0x179618e85e3879e 0x6fc0d945e786b2 0x2622f4c11f07be) (w 0x26a2f5c09d017a 0x15222f6c1bf00de 0xeac2004549837e 0x17be08183750336)))) (q (q (q (w 0x1cc1f0829d0a3d 0xe403781b88a3f 0x7040be817303de 0x17c60c381228373) (w 0xa0d8c3bf0361 0x17ce08683bf820e 0x4ea2c6c1910b19 0xa021c1370086)) (q (w 0x1404d45f5831e 0x4840db4005812e 0x30c03d4121831e 0x17de012813e8187) (w 0x17e60fa8397083d 0x10522fdc10d027d 0x30a0efc1df0712 0xf1c140404f809e))) (q (q (w 0x1862bd80610187 0x4fa2c0c18f0b01 0x1c09e45fd8212 0x94411645ff826e) (w 0x92a300c27f04fa 0xc7c164c2db0592 0x1862bd822900c2 0x8a60db80c90365)) (q (w 0x120a16dc2e30509 0xd4c19f46038a8a 0x9bc03b82968c0b 0x8b611682808c0f) (w 0x182619181190689 0x9e02180270275 0x10e0f780790071 0x7a03cc35d0bb5))))))) (q (q (q (q (q (q (w 0x6340d9401f86d2 0xf7c03c45db83ce 0xd4c194460b823e 0x1836110827e8653) (w 0x179a307c3530655 0xf8430345e786f6 0x16361f0858c8c0f 0x153210fc31d043d)) (q (w 0xc742c5454d879e 0x17861ec85e08b17 0xc9a2fcc42d0bf1 0xf4c030432786a6) (w 0x2600f800880c3 0x102a00fc2c10805 0xd4e27d83d1058e 0x18461e985cf065d))) (q (q (w 0x1702052c0a508d5 0x113406b446b821e 0xdf41bb824a889b 0x1b6137806c8b83) (w 0x119a1bbc3770661 0x93c1d040318062 0xf142fc424f874e 0x184e0f181a488cf)) (q (w 0x12ea30ac18700cd 0x62c30946178672 0x186608185bc8c27 0x6960c381dd0349) (w 0xd0230dc373056d 0x16221a0c44102da 0x1ac0db444187c2 0x187617182868b13)))) (q (q (q (w 0x161e1f0818d0b0d 0x18c30fc18d036d 0x188e0eb82108c43 0x117a164c2c909d1) (w 0xad41e646258536 0x17cc0048026856b 0x152c2e94027863a 0x9f22e9c27b04fa)) (q (w 0x9a009c27b0026 0x99c312402786ba 0x42c18e851684f7 0x189621485c68a2f) (w 0xf32313c3790351 0x89c12546298642 0xb2219ac335044f 0xf32164c27105ba))) (q (q (w 0xd7418e857b0ac6 0x47c2ff85628c57 0x119623285e08bff 0xd361a6856f0689) (w 0x11961c9836108c9 0x4d22b7c0570005 0x1404c80450022 0xd7400445e18036)) (q (w 0xa4c02280928013 0x47c0d881b70bfe 0x16b2022c01b037e 0x1241d04293884a) (w 0x18b62ba85028093 0x11b2317c0e30071 0x1c604b809d00e2 0xe2318c1d30421))))) (q (q (q (q (w 0x37401c4633823a 0xbd421340dd81da 0x47c0dc442787ee 0x6fc08f81b08373) (w 0x1142b181b68c6b 0x158a31bc1bf023e 0xedc1e4811f0012 0xc1b080448013)) (q (w 0x8ec01d8016808b 0x28e0518050802f 0x1dc02880c70c0d 0x38c29a40c784de) (w 0x18e602d80028477 0x22411d463b80ae 0x8a4045862c8477 0xd241e481b70c5b))) (q (q (w 0x6fc08f83df06c2 0x8ac00a858a8c7b 0x48231fc5e706f6 0x94431f412187be) (w 0x18fe16d84ca84a3 0x17fa0f0c1e10ba9 0x74c107816906c2 0xf7c0398635036e)) (q (w 0x16122eac1bf023e 0x5a40cd820f030a 0xd8c2a4813d0202 0x6fc08f83df004a) (w 0x634316861e8b0b 0x187e1ef811f037e 0xe1c0d983c90699 0xf7c2af841303a6)))) (q (q (q (w 0x18f21a6c2e3023e 0x104e2ea8585045e 0x1cc2c681210089 0x1160df811f07be) (w 0x187c25283e90699 0x13140df8045097a 0x1292022c413097e 0xd341f482870c42)) (q (w 0x12f4171811f07be 0xd361bd85828243 0x8441c480d50885 0x84a1c4c1e10832) (w 0xd041c4441382da 0x784034844b088a 0xd0617e821083c3 0xe26049801b0005))) (q (q (w 0x6dc11d80c7022e 0x31e03983e1037e 0x12c411dc3e90b7d 0x46c31881b0888b) (w 0x33407180d90072 0xc0df801b0126 0x8c40638191031e 0x12c613882ad00e6)) (q (w 0x17d41f08543036d 0x6fc258805700b6 0x11413882ad00e6 0x131631d80928963) (w 0x18fa2a1c5510361 0x31a258c4b10546 0x364317455180b6 0x157e31d80d98126)))))) (q (q (q (q (q (w 0x12aa2c1c01f09dd 0x18ec063818d0476 0x6fc1f0829d0a7a 0x8407180928b7f) (w 0xf2c31d80c681c7 0x6fc1f082970a7a 0x175614384ac818f 0x75c2ea45f587d2)) (q (w 0x132a2eac5f5082e 0x16fa2eac5d505c6 0x8c431f80c705c2 0x1322063c4b1008a) (w 0x1cc31f45bf8552 0x31e25885bf018e 0x14f407185510add 0x15742c381fb0072))) (q (q (w 0x12940df83e1031a 0xa8c118841707d2 0x16c06c4417808a 0x12c600180d98036) (w 0x6c40da811b0322 0xf8429e841703a6 0x72c2614417837e 0x157623785a7094a)) (q (w 0x14e40d8811b0abd 0xab4012855d03a6 0x6fc1388417097a 0xa1425e4417818e) (w 0x31c20b84bb053a 0x1cc14384bc882f 0x105e063841700c6 0x181c1e585510005)))) (q (q (q (w 0xa8c29e8231052e 0xb8c25e83e100e6 0x114063841705c2 0x5ac2264045837e) (w 0x31e108820f007a 0x11626a80450999 0x14d214bc3d30c19 0x1cc04c80970082)) (q (w 0x742b1404187c2 0x8841b2823e8547 0x2641518230847f 0xf84039828f0082) (w 0x2ee05d82868547 0x912147c073051d 0x7842ea43cb84c2 0x132c17184ff090e))) (q (q (w 0x72c26582e3088a 0x8c414781a300fa 0x7860e88045037e 0xa3e03580570131) (w 0x1cc151853d0c71 0x18e404c4417837e 0xb8c14380630a7a 0x6fc012828f0996)) (q (w 0x6fc022828f082e 0xa0f0c1e1004a 0xdac1e5428f8aa6 0x7841f0863e8797) (w 0x111602e859a83c3 0x13fe2d5822b065d 0x6fc1518057082d 0x14f42f080028547))))) (q (q (q (q (w 0x6fc039858d0c6a 0x146a20bc11f07be 0x18d429e81b70bc2 0xb8c1438063036f) (w 0x47c1ef81bf0996 0x78602281e1082e 0xa1e1ae85f30a91 0xa8e02283e10545)) (q (w 0xa171c3d10889 0xb6c25e444580be 0x105c090451b8546 0x6fc02281e10a36) (w 0x78629484448243 0x14d228dc58309c5 0x25c071801b0ac6 0x14a602e81bf0132))) (q (q (w 0x6da151c2a30c7d 0x6de08f83df037e 0x146c0db80630c39 0x18c30e84ca836f) (w 0x105c0db83df0a52 0x133409080450546 0x40c195404589aa 0x180400a827e8243)) (q (w 0x28e13780a2836f 0xa8e0ee81d70929 0xa02051c1950145 0x8941994281844e) (w 0x100c1a085cc844b 0x89a199c3e503ba 0xf941d64341858e 0x111228dc4d3082f)))) (q (q (q (w 0x11424c452980b2 0x15260e584a48a6b 0xfa42a8c1cb094d 0x77410882fd0b9a) (w 0x132425b853504e6 0xbf400f84d285fb 0x12ec19984e88a6b 0x11417e8535093a)) (q (w 0xcce1ab850685fb 0x18fa283c1cb0929 0x18fa29ac2fd053a 0xbf629a82fd0ac2) (w 0x14d624c81870a35 0x113217ec04505fa 0x8440a7803d016a 0x16ac115414f841e))) (q (q (w 0xdec16f84fe8abb 0x53c0d242df8b8e 0x12fc0ee807d0696 0x11602282fd093e) (w 0x54c0a7c0b70899 0x14620d2c211007a 0x11426a42fd87ca 0xd2e02f8522808b)) (q (w 0xf0c1fe83fb0501 0x13242b684788503 0x179a1fec0450787 0xe8a128c5c704a2) (w 0x1dc148449f870e 0xdfc1d444bf84de 0x83413883fc89ff 0x3c1154519881a)))))))) (q (q (q (q (q (q (q (w 0x184c23584148abf 0x11560a9845488d7 0x149a2b0c3df0b1d 0x103c19e452786d6) (w 0xa241738068881f 0xcba034c1a3050a 0x10bc1b3837b0a12 0x103c14242e7879e)) (q (w 0x112c2288112881f 0x68c034860503be 0x68e010809c80d3 0x1420efc2330a4d) (w 0x113203ac0750142 0xdcc19340a18172 0x112e1f085708173 0x114623c85e909a1))) (q (q (w 0x12fa213c3d9084d 0xd6428b44bf87c2 0xd361e7834c8a2f 0x88a011c0230795) (w 0x64403a42238552 0xf2e1ec846480eb 0x18da0dcc3df0371 0xf7c315435d86ba)) (q (w 0x149e1e885d288cb 0xd72149c3db0525 0xf4c232435d87be 0x83c01e80a088cb) (w 0xeac0d340a18422 0x28a05ac0b5016e 0x47c0dd40a380ee 0x1cc24141a787be)))) (q (q (q (w 0x183c26f41bb89de 0xd541a884da8ae3 0x1a620780688b07 0x103e14284110679) (w 0x18c20882f70361 0xbde0e98289050a 0x942c3856103bd 0xa0efc2ab037e)) (q (w 0x10bc2e34411802a 0xdac2ba85528b1f 0x14fc1a585d08b37 0xdda1a5c22106d2) (w 0xdf41974377863e 0x10f422e825a8b4f 0xfee1fd84628b7f 0x12220cac1950005))) (q (q (w 0x17a426e44638392 0x13760c6835106ae 0x4841ab84a90936 0x7740eb81d30c06) (w 0x17360e484728937 0x174624d81d708ee 0x9dc1d681990655 0x6660e984dd07ca)) (q (w 0x13bc034c06909f1 0x137c0df85870ac2 0x74c26e818d0332 0x6660eb85d1094e) (w 0x1584271840f09cd 0x13740c681bf0b0e 0x74c0cc847d0956 0x724242419983ae))))) (q (q (q (q (w 0x126c0cc82a3081f 0x17320ccc4cf03ba 0x120c0eb84770a8a 0x126e0c681de890b) (w 0x13760eb84a703a6 0xa8c2518545081d 0x66424281dd09ba 0x128424d84ae881f)) (q (w 0x74c0cc840f0902 0x11f20ccc1dd03ae 0x103410680450a32 0x11da0ccc199081f) (w 0x11de0cc81d70396 0x66223ec42f0ab1 0xd5c19544858396 0x11f424384a90206))) (q (q (w 0x11dc24284af03a2 0x6660cc81d7081e 0x35e0b7844f01ad 0x8440a9803d016e) (w 0x15140b7c415041e 0x1a426f444f87ca 0x161c0ef856109de 0x1242034c1bf031a)) (q (w 0x98c211802b0242 0x1a40fc81fb0072 0x161426f402b81ce 0xac1a8835709f2) (w 0xbec227820f02d2 0xae23c8199081e 0x12cc1f481a50829 0xbec015820f089e)))) (q (q (q (w 0xae2678199081e 0x8440cd83ab016d 0x7442398103018e 0x66420782fb0902) (w 0x189c1d240698056 0xb141708419070e 0x5a406685570632 0xaac217820f0422)) (q (w 0x40c24441a584be 0x77e1ab81d10656 0x5ac0cd80a10ad5 0x28610782fb0206) (w 0x77c05081a50a1d 0x1a40158199081e 0x35a015c499099e 0xf420a80b702a6))) (q (q (w 0x84405a80c680d3 0xac0cc840f05f6 0xeac2d1844c8143 0x84401e8069016a) (w 0x103c17d80a1041e 0x132a015c02b0332 0x6fc2c3845105ee 0x74c24c84a7031a)) (q (w 0x1a623c81dd03ae 0x53a050c01b0ac5 0x83c108816d02d6 0x1a420782fb07ca) (w 0xf940b740b589a6 0x2d4034840f05f6 0x105405b8454818f 0xf40e484b307d2)))))) (q (q (q (q (q (w 0x31c248820f0422 0x103a01ec069016a 0x1a601e847908fa 0xb4c17383670ab9) (w 0xdec28483f30b8e 0x15840ae40b5885e 0x8ac1e283ef04ba 0xd9c0df85ab05be)) (q (w 0xdec217850905ce 0x2d415140b7879e 0x2d620681d3016e 0xf8c20a83870a6d) (w 0xdec21782d70b1e 0x83c0b4802b081e 0xac2078069016a 0xcc201ec03d08f2))) (q (q (w 0x9542af40698a5e 0x2de03e83c2816b 0x128a063c2d509e5 0x34c26640d78a16) (w 0x152c1c285e4829f 0x2e605c84ec82df 0x81a0bdc42b02f5 0x62424a40bf817e)) (q (w 0xdac2bc418d830e 0x69614c828c8333 0x7261ba81030651 0x4da0efc3ed0c49) (w 0x89c2d341f9820e 0x95614c85b8840f 0xea2146c19108ad 0x18cc1e542d586fa)))) (q (q (q (w 0xc4405e823104c6 0x1724289825502f6 0x99c29583d9034a 0x83a05ec29905e2) (w 0x132a0b5c1d902d6 0x2f424c817b8a02 0xd5412c40bd816e 0xbfc21e833d08ba)) (q (w 0x84c268816d099a 0x53c0d2c1db02d6 0x10841c3839305c2 0x133212ac1d3083e) (w 0xfe425342598a22 0x122412c81d504aa 0x104a05ec0bd07b2 0x2f40bd40d181a2))) (q (q (w 0xc41c540bd8932 0xc740c983cc8063 0x6941e9836700c2 0x11842f882e9099e) (w 0x129c221803107f2 0x99c1ec8283081a 0x76c0ec81d501a2 0x2f4215814f04b2)) (q (w 0x12640bd8489016e 0x3461aa833e817b 0x13fa0a7c3f70579 0x30c19b417b86ce) (w 0x64e13083a68187 0xdc20d2c3e70759 0xefa0eac41f02c2 0x76e1a583690af6))))) (q (q (q (q (w 0x158212ac18d0335 0xeb212cc3610bfe 0xb9e0c482df87d2 0x262112c3690449) (w 0xf84039853d03c2 0x266012829d037e 0x4ee01283630275 0xf20f0c3d30501)) (q (w 0xfa4290403d8ada 0xba621485468503 0x7e217bc43b08d1 0x6c2fd41f9822e) (w 0x37423382928653 0x10b42dd83db08b2 0x67a19bc1bd02fe 0x224299419f80a6))) (q (q (w 0xd64268408981ba 0xd4628184d08697 0xe62118c33b0461 0xcec11943578676) (w 0xc7618e84d08467 0x13421acc39309a1 0xd2426843438686 0xd161a284d08693)) (q (w 0x3ea1a3c34709a1 0xd7c26840fb8676 0xd6e1ad84d086bf 0x13421b1c3df09a1) (w 0xf74268436186c2 0xe161eb84d086eb 0x134208fc11f09a1 0xe3426843238646)))) (q (q (q (w 0xe4e1ca84d0871b 0x134208cc11909a1 0x87c268411d823a 0xe562cf84d0843f) (w 0x13421ccc5e709a1 0xcec0ae43bf8b16 0x1e603c84d082bb 0x1342013c02709a1)) (q (w 0x1194268433b86ba 0xf2e2a784d086bb 0x13421ebc51709a1 0x147426840098012) (w 0x6e60dc84d087bb 0x1342143c28709a1 0x182c268425184a2 0x103e2b084d087bf))) (q (q (w 0x1342209c60909a1 0x11ac26841a7834e 0x10ee2d784d08833 0x13420b7c16f09a1) (w 0x4ec268425984b2 0xe5c0fa83b88277 0xd8c08f8348887b 0x984120434986c2)) (q (w 0xdd41e6424186d6 0x1bc01c426184ce 0x113603781b08887 0x8660e082190306) (w 0x8720f9c1f3066d 0x840f7433783de 0x8c428f425984b2 0x37404d40998132))))))) (q (q (q (q (q (q (w 0x76e15481da889f 0x102228c3590839 0x7042d04041853a 0x115e2fc803888ab) (w 0x68a22ec3210005 0x62c0d240ed81da 0x6961b482528347 0x162208cc1190275)) (q (w 0xdac2fb413b8322 0x96612c835084a7 0x37408d80870a65 0x8841548522810f) (w 0x784314800286a3 0xd9c02980610146 0x52c26781a107a6 0x12641f084630bde))) (q (q (w 0x129c1338185057e 0x146c20181dd056e 0xffc26a82e70c7e 0x12dc06982130a22) (w 0x11423c83fd099a 0x116022847880c3 0x1542051c1d10911 0x133402280d30c46)) (q (w 0x12dc03084d309aa 0x1860f18418808b 0x1120a5c17f08a9 0x15da022c429085e) (w 0xa9426641d1871a 0x3ae07584cc83c3 0x1332152c42f0999 0xa9c26642cf859e)))) (q (q (q (w 0xff621984cc854f 0x1332180c3010999 0x3a426642d785ae 0x39e07384cc81d3) (w 0x1332168c2d10999 0xb4c26644198856 0xb3616684cc85a7 0x133212ec25d0999)) (q (w 0xbb426642f185e2 0xbbe17784cc85db 0x1332179c2f30999 0x97c26643038606) (w 0xc3618684cc84bf 0x1332131c2630999 0xc24266430f861e 0xc1618284cc8613))) (q (q (w 0x1332185c30b0999 0xa7c26642ab8556 0xa8615084cc853f 0x133214cc2990999) (w 0x3c42664307860e 0xb0e16184cc81e3 0x1332162c2c50999 0x38426642eb85d6)) (q (w 0x37e06f84cc81c3 0x133206dc0db0999 0x3bc26640f381e6 0xc6e18d84cc81df) (w 0x1332188c3110999 0xc5c2664315862a 0xc4e18984cc862f 0x99218cc3190999))))) (q (q (q (q (w 0xbec156426585f6 0xbee17d8434855b 0xa52022c4310089 0x10b421e429586ce) (w 0x3b60e080ec8857 0x9620a5c36b0295 0x70404342598382 0x81e1238206810f)) (q (w 0xe40c18393074d 0xc4418d80c101e6 0x10be178841c874f 0xc42219c25f0751) (w 0x159a023c315008e 0x15521adc35b063a 0xaec1e6443584c6 0xacc15a42b98572))) (q (q (w 0x6a41b3832e856b 0xfbc1f882270782 0xf042a642bb879e 0xfbe08f83dc879b) (w 0xf7c08f858d045d 0x5fc2ca85e2887b 0x101c1bd83c106ce 0x97418d43c18ab6)) (q (w 0x143401e84aa880f 0xf3408082bb07e6 0x164c1e642bb89f6 0xf0415d83f3094a) (w 0xf061c284508577 0x15cc16682c30495 0x117a166c22104f6 0xcd21e6c2690586)))) (q (q (q (w 0x92a19ac3d306ee 0x1156162845185a6 0x10ca1f7c36307dd 0x98c1d2443386d6) (w 0x98c187833688bf 0x11861318318861f 0x171a122c25f0489 0x3cc01c44658576)) (q (w 0xd6410440e181c2 0x9341cf40f38726 0x3a401c4209865e 0x936037809281d3) (w 0xe92233c3550679 0x1ac143446b8aea 0xb3c20542878676 0x1d401c433b87a2))) (q (q (w 0x1d6035805701c6 0xc3a071c5c309f9 0x15fc021430f87fa 0x14fa021c3e103de) (w 0xd9c034447386d2 0x11f612e822a88ef 0x12061fe80f10439 0x3720d2c10d0349)) (q (w 0x78c033417382e6 0xc5c06582f880cf 0xc6a242c24704ba 0x2fa243c1e104be) (w 0x108421281ff02ce 0x7fe1d780bf883a 0xaa212c2710079 0x15b413884fb0576)))))) (q (q (q (q (q (w 0x125613580028923 0x126e07780df0071 0x4d40438021066d 0x6e412c44ab837e) (w 0x96622284e88373 0x6ac049818f0c75 0x2840bf8135010e 0x6fc03a40a1837e)) (q (w 0x224049801b0006 0x6d41de85390a66 0x14a410b81bf0142 0x6ae0df82170a72) (w 0x86c0d582ad0901 0x2840df82170882 0x108c01480028357 0x46c08b8039073a))) (q (q (w 0x1bc0458135027e 0x86c04481ab00d6 0x6fc10d8253037e 0x22e16d83fc8053) (w 0x38c04581cf0375 0x22c26a40e3841a 0x86409a80210526 0x13b20d5c0a1037e)) (q (w 0x504247854506ce 0x13540d5800301fe 0x1ac037803901c6 0x7bc2d681b10776) (w 0x4d400d80210526 0x1f410c81370896 0x25a050c0a1037e 0x3740df80ed0886)))) (q (q (q (w 0x2c1ce801881c7 0x60c01c8003027e 0x6fc035806f010a 0x46c07180dd022e) (w 0x1362005c0290142 0x6fc01280210086 0x6fc002856e8087 0x46c07180dd022e)) (q (w 0x2e00580290142 0xe2014c173010d 0x21603781ad08b2 0x21e0c182150899) (w 0x28600581bf0956 0x28408d800b0109 0x840958336810b 0x284014800b037e))) (q (q (w 0x28408b8085098a 0x6c2005c1bf0052 0x6fc093802103de 0x2ac21140298016) (w 0x6fc0148093061e 0x7bc0be853301ba 0x14cc06e8092810b 0x14cc22740a1837e)) (q (w 0x15140e784de8157 0x138426d81090916 0xa9a07fc00b03e6 0x67c076412788de) (w 0x16040e981ef024e 0x62409d80ff0006 0x4040df85db0952 0x147c26c800b0252))))) (q (q (q (q (w 0x6e40f984e10462 0x71c2b284a881db 0x414245854509be 0x14c00880590006) (w 0x22c10e40ff8202 0x2840db81af0112 0x3b41d783bd01fe 0x6fc26d81f309c2)) (q (w 0x147c26c800b0262 0x282076c1b90462 0x3b207fc06b00b2 0x3b2093c00b020e) (w 0x3fc0938003021a 0x272076c00b09ae 0x13b2093c0f1054e 0x147c08082db0a4a))) (q (q (w 0x6e4005810d0462 0x4de0aa838a8257 0x13f209dc1f309a9 0x4ea09fc4310392) (w 0x6fc00881270256 0x11840f7412b8016 0x4ee078848107fa 0x6fc16d805d024d)) (q (w 0x15140e784ee824f 0x414083848f09da 0x147c00581270006 0x4ac07f81b90462) (w 0x2240418600824f 0x14e410e83af077a 0x4c40df81e70bb6 0x20e00581070252)))) (q (q (q (w 0x4fc041850d0969 0x41c0f9849309ee 0x6e40058101020a 0x3fc09581270006) (w 0xb6c042408381da 0x138c06e84eb0136 0x163429981b10402 0x3b60df819100d6)) (q (w 0x13ac2a281cf09d1 0x41c24684e503e6 0x4160058003020a 0x2740f7830f0845) (w 0x138c16d80f10902 0x2840f9807309d6 0x3b40828011001a 0x4a409881bf0106))) (q (q (w 0x6fc05540838016 0x20e1b580828157 0x17b400181830aa5 0x3740df82a90486) (w 0x26411980ff0a62 0x3fc00140ed8372 0x4160f8844c81ff 0x6fc07a80870aa5)) (q (w 0x22c27040878016 0x10c4277408b81a2 0x13c4276848f0a8a 0x6b422c81f30116) (w 0x60c01c813d021e 0x4408480a100de 0x26407680ff021a 0x14c400581b9037e))))))))) (q (q (q (q (q (q (q (q (w 0x904156408b810e 0x6b422c830d0133 0xe4119813d0032 0x38c03780730306) (w 0x54008800d0142 0x37400581b9037e 0x56041808b0a62 0xc03580570141)) (q (w 0x560418087002a 0x20e05081170c75 0x62043c0990901 0x9c4043400d801a) (w 0x45c0358411002a 0x1cc119806f0072 0x46c04181ad0372 0x660058125037e))) (q (q (w 0x38c043c0110005 0x46c041811700d6 0x98a00cc0190016 0x36006823d055a) (w 0x7bc240836b0559 0x9c40058003001a 0x4140c1813d002a 0x360448019037e)) (q (w 0xf5418b82b505f1 0x6bc21181cf0162 0xc3c04283fd03de 0x52c0f982ad0902) (w 0x2c07b810701f2 0x4140c1801504e2 0x20e0448019037e 0x9c40a582ad0109)))) (q (q (q (w 0x1ac00c81b1002a 0x36041800d037e 0xac40f782630635 0x4ec24083fd05f2) (w 0x4140c180f103e6 0x20e0068019037e 0x9d40e7857109e9 0x216083810100a6)) (q (w 0x214044c0e50139 0x6e400a8083001a 0x4f41b581bf0016 0x640df81050306) (w 0x340df8088802b 0x2ac0358015010e 0x21a006c00b001a 0xf842c680a10a7a))) (q (q (w 0x6fc00c800d00e6 0x1c001400d8016 0x2c006802900d6 0x10c30784ec800f) (w 0x3dc08381010512 0x18c039800b000e 0x1e0dc800d0052 0xebc0fd8377028d)) (q (w 0x5e403782290362 0x16dc0fc81590aea 0x6fc0c78117020e 0x3600d85fc8017) (w 0x560df807301b1 0x661f481d70b89 0xa60df826f00e9 0x4341a7832b0981))))) (q (q (q (q (w 0x56c09a813d0202 0xd401b811b0a86 0x1cc0df801b002a 0x46c0144015800e) (w 0x5400180298b1a 0x6fc1f080730a7a 0x14f425840158996 0x6c408d83e1051a)) (q (w 0x10e2658073037e 0xe406582310b65 0x158c225811b023e 0x26c00280250042) (w 0x10c2658073037e 0x74c1088014800b 0x160028043019a 0x4d4086802b09a9))) (q (q (w 0x1f408d820302b6 0xa740218015037e 0x364265801b000a 0xc2658073037e) (w 0x1cc1f081bf0a7a 0x6fc01440058996 0x912002c4cb000a 0xc6a00ac0250556)) (q (w 0x84025809d015a 0xb1418b402981de 0xdac00a404385da 0x7bc0c185a8802b) (w 0xc5a025c1bd03e2 0x38410e406f85de 0x9a4293407587fa 0x11ca03ec2c707e2)))) (q (q (q (w 0x55408940838642 0x83a042c33d067e 0x30a043c15702a6 0x15040808053057e) (w 0xc5a044c50d0a2a 0x22e216842b01c2 0x12a04cc3fd0865 0x1192025c11f06be)) (q (w 0xb8414240a1808a 0xf4c28280888157 0xfc2df408987ce 0x2b62b6802a807f) (w 0x9f2058c1e10799 0xa02061c2670532 0x78c1f481c30b32 0xfa403040d98316))) (q (q (w 0x164405084c080c3 0x73c0e584a505ba 0x38e14c81ea81bb 0x12ea06ec0dd0911) (w 0x99206ec0dd039e 0x97c23e40498092 0x3a606d80e881db 0x21400b843908a5)) (q (w 0x33c06a843e810b 0x175c0b6843e819f 0xcea067c0cf0426 0x57c1a240d58ab6) (w 0x107a07ac1450286 0x47c01340f782b6 0xaec1284027887a 0x3fe2d8848881f3)))))) (q (q (q (q (q (w 0xc42082c49b0631 0x2ea084c25f0832 0x2420740bb85ca 0x92c16980c68013) (w 0x42e0858488818f 0x43e23f856d09c5 0xf3c232834101f1 0xb6417440f98732)) (q (w 0x97c082411787a2 0x784167822c820b 0xdfc244412587a2 0x8bc2f98082824f) (w 0x20e133826b092a 0x11aa094c37d0411 0x15d422f412b84ba 0x12c00441318072))) (q (q (w 0xf1c11183508013 0x13404e404b87a6 0x734244404d8136 0x4d61ec842e8137) (w 0x122209dc1790911 0xb4244413d8706 0x4fe0a68488805b 0x1222017c149005d)) (q (w 0xf5c244414182e2 0x51614a84888287 0x122205ec1490179 0x52406e414782f6) (w 0x3d60a480f481bb 0xdda006c00d0911 0x15b426b414986ce 0x45c125414b88f6)))) (q (q (q (w 0x148a08bc40d06a6 0x3fc19786110022 0xf4c1664011824e 0x8cc1be821e81ff) (w 0x2c407f85730496 0xf4c1b28221047e 0xb52058c1e104be 0x4741ee40ff84ba)) (q (w 0x186c1d0411d8726 0x74c03a414d87fa 0xf941c38393082a 0xcea03ac361029a) (w 0xdbc164414d8852 0x4dc2334153857e 0x110a068c39501a2 0x126c04e80970042))) (q (q (w 0xd742bd80828043 0x20e1ef834b063a 0x176208ac1070229 0x8840ed805904d6) (w 0x2b425b413787a6 0x55626a832504e2 0xa5a0abc1830901 0x15f20acc2670536)) (q (w 0xe94203859d01ee 0x56e152838105a6 0xfb42e380b905d1 0xf0420e83af05ae) (w 0x2e615283ed026a 0xa94179830308d5 0x584098415f86f2 0xecc1d78371083e))))) (q (q (q (q (w 0xbcc1bc815f05d2 0x4aa098c2a507da 0xa94098824b0702 0x43a095c2ed05e6) (w 0x92c0ad810f8556 0xa941f6813505da 0x43c084413184be 0xfb409a84550262)) (q (w 0x9c412f8199054a 0x136409580b8821f 0xa941f68135021e 0xebc16b85468173) (w 0xfb41528379083a 0xecc1d781d4821f 0xc0c13182e90072 0xbcc1bc83ed054a))) (q (q (w 0xe3c15282f308d6 0x43e1c7810f06f2 0x167412580a7029d 0x115418b80bf077a) (w 0x4ae1f682a5021e 0x10a098c2c5018d 0x43c1c0824b01d2 0xd60958035054a)) (q (w 0xa9401a81170991 0xf3c23b4035821e 0xc5c02180c6822f 0xd42b6847901de) (w 0x4ac152810f07fe 0x31e15e824a806b 0xee41d7839b0a8d 0x133a077c3ed0842)))) (q (q (q (w 0xebc2a38373064e 0xa941f685c70782 0xed406280c68257 0xe6c1cb82e90072) (w 0x131c077812b083a 0x974131825f0612 0x43c1f682a5006a 0x108a055c0ab006b)) (q (w 0xe4081802d0282 0x12b41cb81890336 0x2ac276824b0172 0xbcc178810f0992) (w 0x171c182830705da 0xd418083ed029a 0x5341e181cb054a 0xd4176862707da))) (q (q (w 0xf04176824a805b 0xe0408783ed054a 0x136c09580be806b 0xb140848315008e) (w 0xfb4152824b05da 0xe041bd802d021e 0xd41b985bd0157 0xd6055813d0206)) (q (w 0xc5402381ff05d1 0xa9417682c50157 0x2e601a802d07da 0xb41f682a50155) (w 0x3dc1d240ab806a 0x2e412540bf872e 0x119c0a540b9821e 0x126c01c82330046))))))) (q (q (q (q (q (q (w 0x304178838706b2 0x101c055815b017e 0x2e4169825d0b3a 0xa940168035029a) (w 0x5dc2da402387da 0xc6c17882ae805b 0xbcc22b40358116 0xa9417480ef075e)) (q (w 0x8c131855507da 0x2e608784550157 0x384021810f08a1 0x2e41528023005a) (w 0xbcc0c18098817f 0x38405f808b006a 0x53415280b9005a 0x116201ac02307da))) (q (q (w 0x60c01c83a50836 0xb401a808b05e6 0x10c22882a50046 0xd4078810f054a) (w 0x4c4055402d8046 0xb608783ff005a 0x10d407740358812 0xd401182a50116)) (q (w 0x8c17681a88047 0x102a011c10f005a 0x742016c3b7078a 0x45a01ac25f06be) (w 0x10e1bc8249063e 0x139201ac2a50069 0x1c2045c4c1015a 0x552038c49b0542)))) (q (q (q (w 0x22c26480ab8046 0xa94124837901aa 0x22a056c02309aa 0x8c26a82710156) (w 0x2a420340ab839e 0x12ba05cc2990186 0xe1c20a81d70242 0xe0412e8175074a)) (q (w 0x8c26a82a50146 0x83c0d982a2817f 0x12140b48133025a 0x2fc1ab80e9074a) (w 0xfcc05c80a301ba 0x13241e8833b07c6 0x1674016815d0156 0x92c22a838104ba))) (q (q (w 0x73c1528583015a 0x22a016c02309aa 0x572055c4d502aa 0xa94125838106d6) (w 0xb6016825f0046 0x2ae01180ab0991 0xb4124837901aa 0x1192016c1cf054a)) (q (w 0xb6152802d05ae 0xb3c22a803500d1 0xdec18e834b05a6 0xb41528465079e) (w 0xea201ac1cf0156 0x35412e802d06c2 0x1a61528627006a 0xe7a056c5cb09a9))))) (q (q (q (q (w 0xc5c17080ad06c2 0xb3c06a825d005a 0xa9401a833b07c6 0x372016c0230c4e) (w 0xb406680a30426 0xd4138806902d2 0xd62f88496805b 0x22c01581550975)) (q (w 0xa9405383148057 0xbac1f8826d057a 0x2da034c02d058a 0xa42034c0690532) (w 0x1a423c80730542 0xb4175826d07c2 0xb14073831480d3 0x1ce23c82a5005a))) (q (q (w 0xacc171802b09a9 0xb14232847900e6 0xae01182a5005a 0xb416284650155) (w 0x2dc0154073854a 0x14b405484868057 0x119401583d100fa 0xae152802d058a)) (q (w 0x22e0e58619095d 0x11c403d80010249 0xf241a4407b854e 0x1a401581e1045e) (w 0xe6c03780f2814f 0x72c1b0811f068e 0x3540e98211019a 0x1a40f0822f048e)))) (q (q (q (w 0xac152802d058a 0x1ec177845a80df 0xa9c1348247009e 0x29c03781a6809f) (w 0x1194034802b009e 0x13e01682a5058a 0xb8415e809f0031 0x1194027808b0476)) (q (w 0x4f41b98269058a 0xfc4152824701aa 0x6601184d5005a 0x6426083330971) (w 0x3540f08373027a 0xb41628465048e 0x66039802b054a 0xb1423280350981))) (q (q (w 0x91c06a813d0032 0xae01682a500e6 0x72c07180d90959 0x77430a819d00a6) (w 0xfc413482c5030e 0x48c0e5818c806b 0xb1423280350942 0x91c06a813d0032)) (q (w 0xac01682a500e6 0x166a00cc02309aa 0x121c047808d01be 0x1f429680130006) (w 0x6423c82a7088e 0x9a41e882c508ca 0x73c01682a500e6 0x14c16880c28027)))))) (q (q (q (q (q (w 0x8e28283be8033 0xad40288279097d 0xae03b82670572 0xb61c98165068d) (w 0x9a415382c304f9 0x126024839e806b 0x129a027c2f109a9 0xeb41f3805188c6)) (q (w 0x62402840698bde 0xd62028c5ef00d2 0xe8a034c387067a 0xd9c03484270b82) (w 0x2f2034c23704ae 0xd540a1835907de 0x14426783d300d2 0x14440e9856d0992))) (q (q (w 0x1a6069821302d2 0x5642b9805302a5 0xf4c110836504f6 0x29411383ca80df) (w 0xbfc11b82e106aa 0xd9c1e983a904ae 0xafc25383e107f6 0xb9c0c283730932)) (q (w 0x146c15b81dd0806 0x131c03484d505f6 0xffc106826700de 0x144267856d0992) (w 0x34c10981690a22 0xd5401d843680d3 0x8bc068839508d2 0x118a037c4d5098e)))) (q (q (q (w 0x22425381e502da 0x2ec280806f0442 0x132403484cb0c7e 0x54402884cf0ada) (w 0x1a628880d30426 0x1be1f381890759 0x21c089844904b5 0xec19e833f046e)) (q (w 0xeac080802306aa 0xf4c0ce81a10a16 0x133c03480b1098e 0x8e2b684c900a2) (w 0x84411c8151007d 0x19403f80810426 0x8c00c84cb0512 0xf4c03480b1098e))) (q (q (w 0x1442b684c9099e 0x8e20c84d48033 0x9ca01fc0fb027d 0x1a626480658582) (w 0x1ce267833903bd 0x134c0c480a30246 0x1de264803d09aa 0x33a03dc42509a9)) (q (w 0x1ec20680a307d6 0x44403ec187075a 0x1ec17080450782 0x76403e407f8922) (w 0x1dc283807f0a76 0x129a03ec0690992 0xf6c022842103fa 0x1324248807b00fa))))) (q (q (q (q (w 0x134c034807705c2 0x1a4269407780d2 0x11e4142800480d3 0x1de03b84c90ada) (w 0x1dc03481cb04a9 0x1f6051806880ef 0x1dc03e810300e5 0x1ce264806900f6)) (q (w 0x1de1e98249040d 0x133c051805109a5 0x16442a884d280f7 0x14603d84cf00a2) (w 0x15b426482dd0141 0x6403dc4d300a2 0xf7c141822e8033 0x12c09b407d800a))) (q (q (w 0xf601e84c88097 0x51a03fc10d0449 0x5fc04c40818276 0x2e1b3800a810f) (w 0x5ba004c1bd0011 0xaac0824089879e 0x860df80208117 0x42013c07d004d)) (q (w 0x644015401187a6 0x2361fc84d48057 0x1352047c3db09a9 0xfd426a409987b2) (w 0x28e1fb84d4813f 0x1352052c38509a9 0xd6426a40a7885a 0x2ae1cb84d48153)))) (q (q (q (w 0x1352056c1ed09a9 0x81426a40b185ea 0x2e610184d4816f 0x135205dc1f509a9) (w 0xbcc26a40bd83ee 0x3061dc84d4817f 0x1352061c41f09a9 0x10341ab40c7883a)) (q (w 0x33e206820a819b 0xe2068c5750bbd 0x11e18a804701b6 0x7600e805b0139) (w 0x12202dc35f0325 0xdec1a58089071a 0x12600982bb01f2 0x92a044c32301f9))) (q (q (w 0xe204ec0a3013e 0x134a04fc0bd0176 0x31a051c4050026 0xe8a04cc04f0132) (w 0x2ee05183a10616 0x87406480af012d 0x3c41fe817f0382 0x59c0148038812f)) (q (w 0x60c1fe80a3074a 0x62c16f402982ae 0x98c04f81e90966 0x7040bf821d0052) (w 0x1c25180f107fa 0x13a2003c0970026 0xafc00382a704e6 0x29c06140078026)))))))) (q (q (q (q (q (q (w 0x26411740298152 0x2a406140398686 0x27c04e8028812f 0x2e40d94099814a) (w 0x22e05f808a813f 0xd7c02d824f0131 0x2e4060405b814e 0xde01b808a8133)) (q (w 0x27a045c0ab0131 0xdc06840998236 0x26204fc25f0152 0x8c04f4099811e) (w 0x1c40578046813f 0x29404b40478542 0x137c0bf805a80e3 0x58c066405b8152))) (q (q (w 0x2ae00c84b6812f 0x18fa037c06f094d 0x61c24c81bf0082 0x10602e8417030a) (w 0x17602883d30285 0x14400481bd004d 0x9e1e980508013 0x142057c36900a1)) (q (w 0xdec02840b98442 0x2fe1b38050817b 0x142060c12700a1 0xcbc02840c38662) (w 0x3261968050818f 0x142066c10d00a1 0x15ec02840d1820e 0x3562f9805081a7)))) (q (q (q (w 0x14206cc22700a1 0x51402840db869a 0x206040805081bb 0x14203fc07f00a1) (w 0xc74028407980f2 0x3861df805081bf 0x142071c3df00a1 0xca402840e98876)) (q (w 0x3c60d2805081df 0x142079c28700a1 0xfbc02840f7866a 0x3ee094805081f3) (w 0x14207ec2bb00a1 0x2c028410386b6 0x28605080508017 0x142082c10b00a1))) (q (q (w 0x3fc0284107822a 0x46008805081ff 0x142025c04b00a1 0x20c0284109823a) (w 0x42e0a480508107 0x14203ec07d00a1 0x10c028407780ee 0x43622e80508087)) (q (w 0x382024c04900a1 0x14601382b706e6 0x6425b80ad0051 0x132c1ba82fd011a) (w 0x11e40d18501094e 0xa623c807b0932 0x130a015c02b01b1 0xac11740098012))))) (q (q (q (q (w 0x9c06f8103018e 0x3541b6861b06c6 0xd8402880e30106 0x9c00c800901f2) (w 0x20a004c4790052 0x26014800901fa 0x2401480a901f1 0x24025807c8013)) (q (w 0x982015c5350033 0x34c209822f032a 0xd0c00480270096 0x294054836101be) (w 0x3241b84051811a 0x9fc05880f70496 0x3d40cb805900da 0xa7413382610112))) (q (q (w 0xd0c1a2809d045e 0x37c054836100ee 0x12c0528009004e 0x174015800900a2) (w 0x11402440198032 0x2600c80090096 0xae0e7801980d2 0x37c1b080610a91)) (q (w 0x125c16d84bd06ea 0x24015801900e6 0xae00484c88033 0x1c2022c3b701e1) (w 0x93c04e80e90b4a 0xd8405480a702fe 0x4bc03c4049830e 0x8d4072822f055a)))) (q (q (q (w 0x177402d80530906 0x1240c38065033a 0x2400c80a50056 0x127403284a28033) (w 0x660e780090032 0x24015c073096d 0x19c25940198032 0xa7c15b84ef08f2)) (q (w 0x21c1b980a3074e 0x61c1b083fd04be 0xc06881188093 0xaac012804d003a) (w 0x11d200ec0eb0382 0x634024849d00aa 0x2400c801d038a 0x12601e84b6803b))) (q (q (w 0x11e200ec009003a 0x27c014404d80aa 0x132200ec019003a 0x7140c68009009a) (w 0x33c06580468053 0x1d2023c3750212 0xa3a026c17f0382 0xc5405980570122)) (q (w 0xcc06580c5005e 0x11c117802d019e 0x1c10e80ff01de 0x3ac1b083fd02fe) (w 0xa4026809b0382 0x12400e8019038a 0x8c01c40078012 0xa605280df0152)))))) (q (q (q (q (q (w 0x2a401180fb0139 0x1c01483b101be 0x4c00c8361003a 0x241e140078032) (w 0x1f401280f28013 0x42003c0070012 0x2615480b9015e 0x73c26981c500dd)) (q (w 0x11e400cc0ab0023 0xa600884b6803b 0x72016c2dd0141 0x24263402f8082) (w 0x127c2334009803a 0x2fc09d823704ae 0x2400383550182 0xcf401d80308013))) (q (q (w 0x1c1aa85d702d6 0x5e00c80168063 0x131c1aa80310109 0x7400c80070096) (w 0x134c0148009005e 0x3642e74009805a 0xd4153810b01ee 0x2fc00e8009004e)) (q (w 0x5d41c880ba8033 0x165c2b484a30042 0x9f413f82bf01b2 0x40406880cd092a) (w 0xd415380bf0032 0x4c00e8009004e 0x40406140198012 0xeac20081a106e6)))) (q (q (q (w 0x4340298027033a 0x2fc00c805900be 0x2c06b4021803a 0x14c138802104b2) (w 0x4c00e801900b2 0x4e26480098012 0x6600880090055 0x6c007803f0271)) (q (w 0x3e00e8007020a 0x8ac09f8249012d 0x860048007016a 0xa2c01e86170625) (w 0x41c119849b012a 0x8401282ab002a 0x3b404083a30046 0x37400c800f0006))) (q (q (w 0x30405f81050276 0x1c00e80110012 0x2c0068002801f 0x7405f813b037e) (w 0x13c119400d801e 0x97c15580150622 0x3e00e80070046 0x5ac00b82f70715)) (q (w 0x131c24c8355067a 0x1e0048007007a 0x3c2ba80a30865 0x1c00e8023006e) (w 0x1cc003c009007a 0x36004800d0052 0x16b415683c90089 0x15d40c080b70bd6))))) (q (q (q (w 0xc047801b01de 0x6fc0058283003e 0x130c00680bf000a 0x4c008801d0012) (w 0x15d424d824c801f 0xc00d80ef02ea 0x7405f81bf0016 0xe22007c00d001e)) (q (w 0x22c144849b00c6 0x6fc005828505c2 0x1cc01e8023000a 0x340078009003a) (w 0xc06880da800b 0xe05e807f021a 0x28400180430595 0x4a001c0050012))) (q (q (w 0xc029800584ee 0x2e004803c8007 0x2406e80ed0101 0xc000800b0046) (w 0x1c004802900e6 0x6004802900e6 0x39c05b846d0125 0x6fc0298099036a)) (w 0xf400e808f000a 0x1cc000806b0322 0x2400e80030052 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2475566 : (runProg 5 (evenMask 217) (s2475566,get4 s2475566 0) p2475566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h26 h28 h33 h44 h56 h58 h59 h60 h64 h84 h94
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u67 := (R u33 Z3913 33)
  have u78 := (R u33 (R Z3966 u14 14) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u120 := (R (R u33 Z4095 33) u56 56)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475566 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1595,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u65 Z21 65)⟩,⟨Z548,Z2168,Z3954,Z548⟩,⟨Z864,Z2462,Z864,Z864⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2793 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u84 Z184 84),Z1752,Z3260,(R u84 Z184 84)⟩,⟨(R u78 Z626 78),Z2256,Z4044,(R u78 Z626 78)⟩,⟨Z958,(R u121 Z2523 121),Z958,Z958⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u120 Z2907 120),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z365 71),Z1867,Z3385,(R u71 Z365 71)⟩,⟨(R u71 Z740 71),Z2341,Z4073,(R u71 Z740 71)⟩,⟨Z1050,(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),Z1050,Z1050⟩,⟨(R u84 Z1437 84),(R u121 Z2939 121),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u78 Z484 78),(R u120 Z2056 120),Z3754,(R u78 Z484 78)⟩,⟨Z794,Z2382,Z4113,Z794⟩,⟨(R u71 Z1169 71),(R u120 (R u84 Z2680 84) 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1563,(R u121 Z3041 121),Z1563,Z1563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1603,(R u94 Z3204 94),(R u65 Z65 65)⟩,⟨Z579,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),(R u33 Z4003 33),Z579⟩,⟨(R u84 Z902 84),Z2472,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2824,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u78 Z284 78),Z1758,(R u120 Z3292 120),(R u78 Z284 78)⟩,⟨(R u94 (R u78 Z690 78) 94),Z2264,Z4053,(R u94 (R u78 Z690 78) 94)⟩,⟨(R u84 Z1000 84),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u120 Z2911 120),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1892 101),Z3425,(R u71 Z370 71)⟩,⟨(R u71 Z748 71),(R u78 Z2362 78),(R u33 Z4085 33),(R u71 Z748 71)⟩,⟨Z1076,Z2644,Z1076,Z1076⟩,⟨(R u94 (R u78 Z1534 78) 94),(R u121 Z2943 121),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩⟩,⟨⟨(R (R Z514 u3 3) u9 9),(R u121 Z2096 121),Z3825,(R (R Z514 u3 3) u9 9)⟩,⟨(R u78 Z799 78),(R (R Z2408 u39 39) u45 45),Z4138,(R u78 Z799 78)⟩,⟨Z1182,(R u84 Z2689 84),Z1182,Z1182⟩,⟨Z1581,(R u57 Z3118 57),Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3231,(R u65 Z69 65)⟩,⟨Z587,Z2219,Z4015,Z587⟩,⟨Z935,Z2482,Z935,Z935⟩,⟨(R u121 Z1277 121),(R u120 Z2836 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z3305 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u94 (R u78 Z698 78) 94),(R u101 Z2304 101),Z4060,(R u94 (R u78 Z698 78) 94)⟩,⟨(R u84 Z1009 84),Z2589,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1388,(R u121 Z2931 121),Z1388,Z1388⟩⟩,⟨⟨Z436,(R u101 Z1936 101),Z3503,Z436⟩,⟨Z775,(R u78 Z2368 78),(R u33 Z4093 33),Z775⟩,⟨(R u7 Z1137 7),(R u60 Z2649 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u94 (R u78 Z1546 78) 94),(R u121 Z2978 121),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩⟩,⟨⟨Z526,Z2117,Z3868,Z526⟩,⟨Z803,Z2414,Z4146,Z803⟩,⟨(R u120 Z1212 120),Z2748,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1585,(R u121 Z3137 121),Z1585,Z1585⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z1641,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z179 84)⟩,⟨Z596,Z2250,(R u33 Z4036 33),Z596⟩,⟨(R u84 Z947 84),Z2486,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u26 Z1296 26),(R Z2858 u103 103),(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),Z3357,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z714 7),(R u101 Z2320 101),Z4067,(R u7 Z714 7)⟩,⟨(R u84 Z1019 84),Z2593,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1392,(R u121 Z2935 121),Z1392,Z1392⟩⟩,⟨⟨Z470,(R (R (R Z2034 u38 38) u39 39) u56 56),Z3610,Z470⟩,⟨(R u78 Z785 78),Z2372,Z4106,(R u78 Z785 78)⟩,⟨(R u71 Z1158 71),(R u120 Z2674 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1558,(R u121 Z3037 121),Z1558,Z1558⟩⟩,⟨⟨Z538,Z2158,(R u33 Z3946 33),Z538⟩,⟨(R u65 Z847 65),(R Z2434 u103 103),Z4160,(R u65 Z847 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u120 Z2781 120),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1590,(R u121 Z3144 121),Z1590,Z1590⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1597,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z573,Z2170,Z3958,Z573⟩,⟨(R u26 Z882 26),Z2463,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u120 Z1228 120),(R u120 Z2794 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u84 Z186 84),Z1753,Z3261,(R u84 Z186 84)⟩,⟨(R u78 Z631 78),Z2258,Z4048,(R u78 Z631 78)⟩,⟨(R Z969 u67 67),(R u121 Z2529 121),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1341,(R u120 Z2908 120),Z1341,Z1341⟩⟩,⟨⟨(R u71 Z366 71),Z1868,Z3386,(R u71 Z366 71)⟩,⟨(R u71 Z742 71),Z2356,Z4077,(R u71 Z742 71)⟩,⟨(R Z1070 u69 69),Z2641,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z2940 121),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z493,(R u120 Z2057 120),Z3756,Z493⟩,⟨(R u78 Z795 78),Z2388,Z4132,(R u78 Z795 78)⟩,⟨(R u71 Z1171 71),(R u84 Z2683 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1566,Z3105,Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1605,Z3205,(R u65 Z66 65)⟩,⟨Z581,Z2214,Z4005,Z581⟩,⟨(R u84 Z903 84),Z2475,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z1248 57),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1760 u97 97),(R u120 Z3298 120),(R u78 Z287 78)⟩,⟨(R u94 (R u78 Z695 78) 94),Z2267,Z4056,(R u94 (R u78 Z695 78) 94)⟩,⟨(R u84 Z1002 84),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1381,(R u57 Z2925 57),Z1381,Z1381⟩⟩,⟨⟨Z386,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3427,Z386⟩,⟨(R u71 Z751 71),(R u78 Z2365 78),(R u33 Z4087 33),(R u71 Z751 71)⟩,⟨Z1089,Z2645,Z1089,Z1089⟩,⟨(R u94 (R u78 Z1536 78) 94),(R u121 Z2944 121),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩⟩,⟨⟨Z522,(R u121 Z2100 121),Z3854,Z522⟩,⟨(R u78 Z800 78),Z2409,Z4139,(R u78 Z800 78)⟩,⟨Z1184,(R u120 (R u84 Z2692 84) 120),Z1184,Z1184⟩,⟨Z1582,(R (R Z3129 u45 45) u53 53),Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z70 65)⟩,⟨Z593,Z2220,Z4016,Z593⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),Z2483,(R (R (R Z938 u3 3) u17 17) u20 20),(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨(R u121 Z1279 121),(R u120 Z2837 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z3310 120),(R u71 Z320 71)⟩,⟨(R u78 Z700 78),(R u101 Z2313 101),Z4063,(R u78 Z700 78)⟩,⟨(R u84 Z1014 84),Z2590,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1389,(R u121 Z2932 121),Z1389,Z1389⟩⟩,⟨⟨Z440,(R u101 Z1937 101),Z3505,Z440⟩,⟨Z777,Z2369,(R u33 Z4099 33),Z777⟩,⟨(R u7 Z1139 7),Z2650,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1553,(R u121 Z2980 121),Z1553,Z1553⟩⟩,⟨⟨Z529,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z3941,Z529⟩,⟨Z804,Z2418,Z4151,Z804⟩,⟨(R u84 Z1213 84),Z2753,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1586,(R u121 Z3138 121),Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R u94 Z1647 94),Z3257,(R u84 Z181 84)⟩,⟨Z597,Z2251,Z4038,Z597⟩,⟨(R u84 Z948 84),Z2487,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u120 Z2888 120),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z3359,(R u7 Z341 7)⟩,⟨(R u7 Z722 7),(R u101 Z2322 101),Z4070,(R u7 Z722 7)⟩,⟨(R u84 Z1020 84),Z2594,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1393,(R u121 Z2936 121),Z1393,Z1393⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z2035 u38 38) u39 39) u56 56),Z3613,(R u78 Z477 78)⟩,⟨(R u78 Z788 78),(R u78 Z2373 78),Z4108,(R u78 Z788 78)⟩,⟨(R u71 Z1163 71),Z2676,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1559,(R u121 Z3038 121),Z1559,Z1559⟩⟩,⟨⟨(R Z541 u67 67),Z2164,Z3948,(R Z541 u67 67)⟩,⟨(R u65 Z849 65),Z2435,Z4161,(R u65 Z849 65)⟩,⟨(R u120 Z1224 120),(R u120 Z2790 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1591,(R u121 Z3149 121),Z1591,Z1591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z1598,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u65 Z63 65)⟩,⟨Z574,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z4000,Z574⟩,⟨(R u84 Z891 84),Z2466,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1235,Z2796,Z1235,Z1235⟩⟩,⟨⟨(R u84 Z187 84),Z1754,Z3262,(R u84 Z187 84)⟩,⟨(R u78 Z635 78),Z2260,Z4050,(R u78 Z635 78)⟩,⟨(R u84 Z997 84),Z2541,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 Z2909 120),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z368 71),Z1869,Z3388,(R u71 Z368 71)⟩,⟨(R u71 Z745 71),Z2358,Z4078,(R u71 Z745 71)⟩,⟨(R Z1072 u69 69),Z2642,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R u121 Z2941 121),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩⟩,⟨⟨Z500,(R Z2059 u103 103),Z3823,Z500⟩,⟨(R u78 Z796 78),Z2389,Z4134,(R u78 Z796 78)⟩,⟨(R u71 Z1172 71),(R u120 Z2685 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1579,(R u57 Z3106 57),Z1579,Z1579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1606,Z3211,(R u65 Z67 65)⟩,⟨Z583,Z2217,Z4008,Z583⟩,⟨(R u84 Z906 84),Z2478,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z1274 121),(R u120 Z2833 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z289,(R Z1761 u97 97),(R u120 Z3299 120),Z289⟩,⟨(R u78 Z696 78),(R Z2270 u124 124),Z4057,(R u78 Z696 78)⟩,⟨(R u84 Z1003 84),Z2586,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1384,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z1384,Z1384⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1932 101),Z3469,(R u65 Z415 65)⟩,⟨Z758,Z2366,(R u33 Z4089 33),Z758⟩,⟨Z1125,Z2646,Z1125,Z1125⟩,⟨(R u94 (R u78 Z1540 78) 94),(R u121 Z2945 121),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩⟩,⟨⟨Z523,(R u121 Z2102 121),Z3866,Z523⟩,⟨Z801,Z2411,Z4141,Z801⟩,⟨Z1196,(R u101 Z2740 101),Z1196,Z1196⟩,⟨Z1583,(R u121 Z3132 121),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u94 Z1634 94),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z71 65)⟩,⟨Z594,Z2221,Z4034,Z594⟩,⟨(R u84 Z944 84),Z2484,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u121 Z1280 121),(R u120 Z2839 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1818,(R Z3313 u124 124),(R u71 Z321 71)⟩,⟨(R u7 Z710 7),(R u101 Z2316 101),Z4064,(R u7 Z710 7)⟩,⟨(R u84 Z1017 84),Z2591,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1390,(R u121 Z2933 121),Z1390,Z1390⟩⟩,⟨⟨(R u26 Z456 26),(R u101 Z1938 101),Z3545,(R u26 Z456 26)⟩,⟨Z778,(R u78 Z2370 78),(R u33 Z4101 33),Z778⟩,⟨(R u7 Z1148 7),(R u60 Z2655 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1554,(R (R Z2998 u90 90) u124 124),Z1554,Z1554⟩⟩,⟨⟨Z531,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3943,Z531⟩,⟨(R u65 Z840 65),Z2420,Z4156,(R u65 Z840 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2771,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1588,(R u121 Z3142 121),Z1588,Z1588⟩⟩⟩,⟨⟨⟨Z182,Z1657,Z3258,Z182⟩,⟨Z598,Z2253,Z4041,Z598⟩,⟨(R u84 Z950 84),(R u121 Z2516 121),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u120 Z2902 120),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z342 7),Z1861,Z3382,(R u7 Z342 7)⟩,⟨(R u71 Z736 71),Z2325,Z4071,(R u71 Z736 71)⟩,⟨(R u84 Z1021 84),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u84 Z1425 84),(R u121 Z2937 121),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u78 Z479 78),(R u120 Z2051 120),Z3689,(R u78 Z479 78)⟩,⟨Z790,(R u78 Z2374 78),Z4109,Z790⟩,⟨(R u71 Z1165 71),(R u84 Z2677 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1560,(R u121 Z3039 121),Z1560,Z1560⟩⟩,⟨⟨Z546,Z2166,Z3951,Z546⟩,⟨(R u65 Z851 65),Z2439,Z4167,(R u65 Z851 65)⟩,⟨(R u84 Z1225 84),(R u120 Z2791 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1592,(R u121 Z3150 121),Z1592,Z1592⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z1600,(R u94 Z3188 94),(R u65 Z64 65)⟩,⟨Z577,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4001,Z577⟩,⟨(R u84 Z894 84),Z2468,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2806,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R Z189 u67 67),Z1755,Z3263,(R Z189 u67 67)⟩,⟨(R u94 (R u78 Z681 78) 94),Z2262,(R u33 Z4051 33),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u84 Z999 84),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u120 Z2910 120),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1891 101),Z3390,(R u71 Z369 71)⟩,⟨(R u71 Z746 71),Z2361,(R u33 Z4079 33),(R u71 Z746 71)⟩,⟨(R Z1073 u69 69),Z2643,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u94 Z1530 94),(R u121 Z2942 121),(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨Z503,(R u121 Z2093 121),Z3824,Z503⟩,⟨(R u78 Z797 78),Z2401,Z4135,(R u78 Z797 78)⟩,⟨(R u71 Z1175 71),(R u120 (R u84 Z2686 84) 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1580,(R u57 Z3112 57),Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3225,(R u65 Z68 65)⟩,⟨Z584,Z2218,Z4009,Z584⟩,⟨Z917,Z2479,Z917,Z917⟩,⟨(R u121 Z1276 121),(R u120 Z2834 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z3304 120),(R Z296 u69 69)⟩,⟨(R u94 (R u78 Z697 78) 94),(R Z2273 u124 124),Z4059,(R u94 (R u78 Z697 78) 94)⟩,⟨(R u84 Z1004 84),Z2588,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1386,(R u121 Z2930 121),Z1386,Z1386⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1934 101),Z3472,(R u65 Z424 65)⟩,⟨Z768,Z2367,(R u33 Z4091 33),Z768⟩,⟨(R u7 Z1135 7),Z2647,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R u121 Z2977 121),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩⟩,⟨⟨Z525,(R u121 Z2106 121),Z3867,Z525⟩,⟨Z802,Z2412,Z4145,Z802⟩,⟨(R (R Z1205 u20 20) u56 56),(R u101 Z2742 101),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1584,(R u121 Z3136 121),Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R u94 Z1636 94),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨Z595,Z2222,Z4035,Z595⟩,⟨(R u84 Z945 84),Z2485,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1282 u90 90),(R u120 Z2841 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z3328,(R u71 Z330 71)⟩,⟨(R u7 Z713 7),(R u101 Z2317 101),(R u33 Z4065 33),(R u7 Z713 7)⟩,⟨(R u84 Z1018 84),Z2592,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1391,(R u121 Z2934 121),Z1391,Z1391⟩⟩,⟨⟨(R u78 Z467 78),Z2011,Z3548,(R u78 Z467 78)⟩,⟨(R Z780 u14 14),(R u78 Z2371 78),Z4105,(R Z780 u14 14)⟩,⟨(R u7 Z1149 7),(R u60 Z2661 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1557,(R u121 Z3036 121),Z1557,Z1557⟩⟩,⟨⟨Z535,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3944,Z535⟩,⟨(R u65 Z845 65),(R Z2432 u103 103),Z4157,(R u65 Z845 65)⟩,⟨(R u120 Z1217 120),(R u120 Z2780 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1589,(R u121 Z3143 121),Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z1750,Z3259,(R u84 Z183 84)⟩,⟨Z599,Z2254,Z4043,Z599⟩,⟨(R u84 Z952 84),(R u121 Z2519 121),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u120 Z2906 120),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z344 7),Z1865,Z3384,(R u7 Z344 7)⟩,⟨(R u71 Z739 71),Z2329,Z4072,(R u71 Z739 71)⟩,⟨(R u84 Z1022 84),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u84 Z1428 84),(R u121 Z2938 121),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z481,(R u120 Z2054 120),Z3694,Z481⟩,⟨Z791,(R u78 Z2375 78),Z4112,Z791⟩,⟨(R u71 Z1167 71),(R u120 Z2679 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1562,(R u121 Z3040 121),Z1562,Z1562⟩⟩,⟨⟨Z547,Z2167,Z3952,Z547⟩,⟨Z859,(R (R (R Z2460 u44 44) u64 64) u176 176),Z859,Z859⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u120 Z2792 120),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1594,Z3158,Z1594,Z1594⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2475566 ok2475566)
