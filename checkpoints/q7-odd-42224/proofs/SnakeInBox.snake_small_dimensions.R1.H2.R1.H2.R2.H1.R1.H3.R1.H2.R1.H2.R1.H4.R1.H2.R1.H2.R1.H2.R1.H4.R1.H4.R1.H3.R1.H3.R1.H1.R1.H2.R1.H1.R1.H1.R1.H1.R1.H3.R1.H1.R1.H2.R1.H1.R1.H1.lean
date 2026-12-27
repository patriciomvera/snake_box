import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 155653) (lf 1044931881915957384) (lf 68725718605853) (lf 2072701)) (node (lf 2951695242168969035784) (lf 1466531) (lf 15504023779) (lf 3211543)) (node (lf 120407060603027) (lf 5167980613) (lf 132506789388489) (lf 139648178307096)) (node (lf 123708011454621) (lf 62128917192777) (lf 140203773485287) (lf 123708011454621))) (node (node (lf 10000375941) (lf 1433647) (lf 139103053652125) (lf 69826908110910)) (node (lf 10403111059) (lf 4228276267) (lf 130307766132963) (lf 3309863)) (node (lf 2214846487) (lf 127008023060679) (lf 16040960235) (lf 1835104)) (node (lf 11476983971) (lf 1080987069898653840) (lf 508967238012370992) (lf 11476983971))) (node (node (lf 92918464454789) (lf 16040583343) (lf 123710025195735) (lf 141304358904001)) (node (lf 47830433718291) (lf 69823350956079) (lf 131407143297191) (lf 3244363)) (node (lf 14966841503) (lf 8560262142083443769540) (lf 139104396091627) (lf 139651399532616)) (node (lf 25841275035683) (lf 531476438915366982) (lf 811059) (lf 25841275035683))) (node (node (lf 13758603405) (lf 106114751783081) (lf 53332488618016) (lf 3293443)) (node (lf 17593863946248) (lf 35738221944865) (lf 7584161893) (lf 3260781)) (node (lf 53330676293657) (lf 6241755205) (lf 62129856929895) (lf 138554572243056)) (node (lf 26940786663433) (lf 119311374549144) (lf 974951) (lf 26940786663433)))) (node (node (node (lf 1335429) (lf 7181000739) (lf 53332555702301) (lf 8389361724)) (node (lf 11879587985) (lf 12013854871) (lf 15504007331) (lf 3195163)) (node (lf 33537319477269) (lf 6778560517) (lf 1080992019110461640) (lf 131951865233436)) (node (lf 123708011454609) (lf 12396644407632368042000) (lf 1080995317913796782) (lf 123708011454609))) (node (node (lf 13221666949) (lf 7449468971) (lf 53332690034775) (lf 141304358887615)) (node (lf 7748434236364146507923) (lf 34088887336986) (lf 8707908163813707907236) (lf 3309873)) (node (lf 6375596059) (lf 1646665) (lf 1941613) (lf 2064508)) (node (lf 55528088969251) (lf 679955) (lf 141303419314385) (lf 55528088969251))) (node (node (lf 92919001391241) (lf 62125695688745) (lf 140202833862815) (lf 141304224555201)) (node (lf 118207768879251) (lf 12953575599) (lf 9076843046387410583718) (lf 3178833)) (node (lf 53328528793629) (lf 8560262142083443769480) (lf 16980484331) (lf 131955757547606)) (node (lf 1324114368627269666) (lf 9076798002144061571270) (lf 2023651) (lf 1324114368627269666))) (node (node (lf 148437157003280) (lf 11879653521) (lf 8302034753247350751392) (lf 3211529)) (node (lf 720660063086346376) (lf 35738289045536) (lf 7047258153) (lf 3309935)) (node (lf 87046201075363972919820304) (lf 14832771277) (lf 62129856897071) (lf 87046201075363972919820304)) (node (lf 468396903785332744) (lf 6376087579) (lf 7986798679) (lf 468396903785332744)))) (node (node (node (lf 4630585349) (lf 128654538793122) (lf 68725718491165) (lf 1153060609606910172)) (node (lf 1204243) (lf 135252682358950) (lf 59930162520133) (lf 3211553)) (node (lf 121506572230805) (lf 125907840311429) (lf 1080992018976014504) (lf 105564391079976)) (node (lf 2617548835) (lf 132505178579145) (lf 62129856946257) (lf 2617548835))) (node (node (lf 22541666164741) (lf 4058562945784431853606) (lf 53332690001951) (lf 9445881521099733975230)) (node (lf 1946361877) (lf 8389140541) (lf 1892455) (lf 3195205)) (node (lf 10805829787) (lf 468414498119122952) (lf 68727060930661) (lf 131954281152576)) (node (lf 11342749859) (lf 6241804309) (lf 8892402629997261095088) (lf 11342749859))) (node (node (lf 900803498022609028) (lf 62125695639569) (lf 1843297) (lf 1157563658807279808)) (node (lf 10671546515) (lf 140200686117023) (lf 62129454243941) (lf 3178845)) (node (lf 18143888220177) (lf 181426532859980) (lf 139104396091597) (lf 138553498501216)) (node (lf 15503532199) (lf 9076798002144061472918) (lf 2056403) (lf 15503532199))) (node (node (lf 11678236816) (lf 16174686353) (lf 9445746396616225063072) (lf 3211535)) (node (lf 972865490711134344) (lf 141300197630113) (lf 62129453998121) (lf 3219847)) (node (lf 106113677910169) (lf 13758931085) (lf 69826438291503) (lf 106113677910169)) (node (lf 92919941079177) (lf 14967070931) (lf 16577781975) (lf 92919941079177)))) (node (node (node (lf 9463472261) (lf 129754184630436) (lf 139103053766813) (lf 140754468831452)) (node (lf 3422740499) (lf 1107989973884518550) (lf 486445941139456068) (lf 3309861)) (node (lf 990878240020267148) (lf 56630687899719) (lf 7315742763) (lf 138549740404776)) (node (lf 2886000675) (lf 123709085524113) (lf 62129722499121) (lf 2886000675))) (node (node (lf 40134926016521) (lf 12819226795) (lf 69825364418591) (lf 141304359002353)) (node (lf 86321931657363) (lf 1564735) (lf 4353900032388126785574) (lf 3227975)) (node (lf 10671579287) (lf 110514274869385) (lf 13429734148749317144652) (lf 125357748158536)) (node (lf 15369314469) (lf 6174687252) (lf 974947) (lf 15369314469))) (node (node (lf 9731940485) (lf 11216124835161333678096) (lf 53332555735073) (lf 3227907)) (node (lf 18143619768341) (lf 1581121) (lf 62129454243913) (lf 3342687)) (node (lf 53328528777233) (lf 1679437) (lf 16980484325) (lf 138553766936676)) (node (lf 1035923583082487970) (lf 119311441666201) (lf 1728691) (lf 1035923583082487970))) (node (node (lf 5435957257) (lf 132504104607889) (lf 6778806307) (lf 3326223)) (node (lf 6107144219) (lf 1153027620231053472) (lf 128108608659625) (lf 109961363914776)) (node (lf 106113677893785) (lf 8707854109071898083468) (lf 132507192090855) (lf 106113677893785)) (node (lf 128104447385737) (lf 1810525) (lf 16980599019) (lf 128104447385737))))) (node (node (node (node (lf 286739) (lf 1044931881915941000) (lf 6510321741) (lf 68726792364093)) (node (lf 9731940489) (lf 1466515) (lf 15772459235) (lf 3227927)) (node (lf 119857371898002) (lf 6778593349) (lf 132506789388457) (lf 92369446043676)) (node (lf 106113677861009) (lf 53331750363153) (lf 131407411994799) (lf 106113677861009))) (node (node (lf 11074117765) (lf 3288719399) (lf 1135030266232520908) (lf 69826907979838)) (node (lf 14161207443) (lf 279256165601591322) (lf 128108474425541) (lf 3178801)) (node (lf 4228128799) (lf 14362935495) (lf 16846282987) (lf 1867876)) (node (lf 15235080355) (lf 1728595) (lf 508966138500743216) (lf 15235080355))) (node (node (lf 92919001325701) (lf 8781505959783715651750) (lf 140202833862875) (lf 141304358772929)) (node (lf 1252017190694215698) (lf 69823350956063) (lf 9076870068535266394310) (lf 3260747)) (node (lf 8191210140627843104918) (lf 7969930299079227113608) (lf 16175177963) (lf 123159664394326)) (node (lf 56627600613411) (lf 531476438915366934) (lf 679987) (lf 56627600613411))) (node (node (lf 918820095555379332) (lf 132503030849705) (lf 123710025212065) (lf 3326211)) (node (lf 17593863929864) (lf 35738289143856) (lf 62129454227529) (lf 3309933)) (node (lf 53330676293649) (lf 7315497029) (lf 69826572574827) (lf 139654889193596)) (node (lf 26940786647049) (lf 123159866572952) (lf 974935) (lf 26940786647049)))) (node (node (node (lf 10872832132) (lf 11745452195) (lf 68725987057693) (lf 68726725247036)) (node (lf 14027071633) (lf 12819161239) (lf 15772442787) (lf 3277083)) (node (lf 51129505521685) (lf 11953940561512800755716) (lf 1080992019110461608) (lf 138548935098396)) (node (lf 8265006124671624773776) (lf 12396716465226405969936) (lf 1144046262788374702) (lf 8265006124671624773776))) (node (node (lf 13221798021) (lf 4228243495) (lf 69825498701915) (lf 140203773386943)) (node (lf 1220629) (lf 32988704620570) (lf 1044961022799544484) (lf 3326269)) (node (lf 4228112407) (lf 40136939708425) (lf 62129722712165) (lf 2080894)) (node (lf 55528088969221) (lf 6107619411) (lf 141303419314353) (lf 55528088969221))) (node (node (lf 110511187435657) (lf 62126769446959) (lf 140202699612375) (lf 141303419248833)) (node (lf 10671562903) (lf 12953575583) (lf 9076870068535266164902) (lf 3211601)) (node (lf 35736342749209) (lf 745549) (lf 139104396091621) (lf 138552827412566)) (node (lf 11342766243) (lf 8191327264458147414166) (lf 2023635) (lf 11342766243))) (node (node (lf 1302673) (lf 16174686377) (lf 9445746397716005191840) (lf 3227913)) (node (lf 7969714099905612644488) (lf 35738154827808) (lf 57731139051561) (lf 3342703)) (node (lf 88521357631641) (lf 15906513101) (lf 69826572574767) (lf 88521357631641)) (node (lf 468400752277372936) (lf 423388948615282714) (lf 17114783975) (lf 468400752277372936)))) (node (node (node (lf 2483200005) (lf 11879669901) (lf 105181121531399715726917660) (lf 140754468946156)) (node (lf 1812111379) (lf 135252682358934) (lf 59930162520101) (lf 3277089)) (node (lf 720662262378037388) (lf 112163609419908) (lf 1925227) (lf 109962437656616)) (node (lf 2885984291) (lf 132506252353741) (lf 62129856946225) (lf 2885984291))) (node (node (lf 40133852209157) (lf 12819243183) (lf 69825498701855) (lf 9445881521099197104318)) (node (lf 1677893637) (lf 8389107741) (lf 61029808136231) (lf 3227973)) (node (lf 10805829783) (lf 468418346611163144) (lf 62129722662989) (lf 138551351017536)) (node (lf 125905424130211) (lf 5570600981) (lf 9445818464107209818288) (lf 125905424130211))) (node (node (lf 900812294115631236) (lf 62126769446929) (lf 53332690051153) (lf 3162371)) (node (lf 14429642899) (lf 17114325167) (lf 7047274597) (lf 3211615)) (node (lf 35736342732825) (lf 1925325) (lf 16980517101) (lf 139653010145376)) (node (lf 11745419427) (lf 9076798001593970114710) (lf 2056371) (lf 11745419427))) (node (node (lf 1187857) (lf 106114751733905) (lf 1859683) (lf 3244303)) (node (lf 972865490711117960) (lf 106115624206496) (lf 7047028777) (lf 92369177608216)) (node (lf 123705863954585) (lf 15906611405) (lf 13503521126143666995246) (lf 123705863954585)) (node (lf 97318121824393) (lf 16846151899) (lf 2023655) (lf 97318121824393)))) (node (node (node (lf 10000343173) (lf 129754184630412) (lf 139103322218701) (lf 2089087)) (node (lf 3025491222364862709779) (lf 4228358195) (lf 486445941139456036) (lf 3326245)) (node (lf 990879889489035404) (lf 179226167279687) (lf 7449960547) (lf 1572928)) (node (lf 3615787041520735256611) (lf 132505178546321) (lf 508967238281003088) (lf 3615787041520735256611))) (node (node (lf 40134926082057) (lf 16040452267) (lf 12913153249393756520478) (lf 141304359002337)) (node (lf 86321931657349) (lf 4362592303) (lf 4353927054535982366758) (lf 3342663)) (node (lf 12819095707) (lf 128107132035271) (lf 13429788193594314408012) (lf 126457259802696)) (node (lf 125905424130181) (lf 5503483924) (lf 974931) (lf 125905424130181))) (node (node (lf 10537279629) (lf 11879702697) (lf 53332622934096) (lf 3252619)) (node (lf 18143619751945) (lf 35738356260913) (lf 62129454243881) (lf 3178861)) (node (lf 53330676293661) (lf 5436448837) (lf 15906676941) (lf 139653278580836)) (node (lf 1384489) (lf 123709622395033) (lf 1126035161941164210) (lf 1384489))) (node (node (lf 3288604689) (lf 1466419) (lf 7181492323) (lf 3178773)) (node (lf 10404368998033204142098) (lf 1153027620231053472) (lf 132506789404873) (lf 117657945423896)) (node (lf 123705863938201) (lf 1712209) (lf 140203907735787) (lf 123705863938201)) (node (lf 792726454291169416) (lf 6510321755) (lf 16980599003) (lf 792726454291169416))))) (node (node (node (node (lf 141839281831940) (lf 1400875) (lf 8389402717) (lf 8389492828)) (node (lf 10805715081) (lf 12819259559) (lf 15369789603) (lf 3277079)) (node (lf 1286173) (lf 4899512325) (lf 128108474212521) (lf 1277980)) (node (lf 123705863905425) (lf 62127843385361) (lf 140203773485231) (lf 123705863905425))) (node (node (lf 13221601413) (lf 4228259887) (lf 1008927827197264028) (lf 69826371108926)) (node (lf 12013756563) (lf 34088887402538) (lf 1062977070778040516) (lf 3211569)) (node (lf 6375612447) (lf 15436677319) (lf 16040943787) (lf 1884262)) (node (lf 8338730055520019054755) (lf 712787) (lf 141303419363565) (lf 8338730055520019054755))) (node (node (lf 110511187370117) (lf 1450033) (lf 140202833862871) (lf 141304224686305)) (node (lf 1252047977422446610) (lf 8523341871) (lf 9076870068535266394278) (lf 3293515)) (node (lf 1318945) (lf 8560226109437932765320) (lf 139104127639781) (lf 125358687682646)) (node (lf 56628003282983) (lf 531472590289027094) (lf 64877763379250) (lf 56628003282983))) (node (node (lf 385041) (lf 132504104607919) (lf 123710025113761) (lf 3350935)) (node (lf 88520954929289) (lf 35738289143840) (lf 62129454227497) (lf 3211631)) (node (lf 87045020344130017658339344) (lf 7315628109) (lf 62129856929839) (lf 87045020344130017658339344)) (node (lf 57727649128457) (lf 1794139) (lf 8523800679) (lf 57727649128457)))) (node (node (node (lf 1089541) (lf 15772016811) (lf 8389369933) (lf 68726725247036)) (node (lf 14027202705) (lf 16577454247) (lf 1053968771944571042) (lf 3326235)) (node (lf 51131384602653) (lf 125907840344261) (lf 1049465172316979368) (lf 139648446742556)) (node (lf 8265006124671624741008) (lf 12396716473473078755344) (lf 1144046262788341934) (lf 8265006124671624741008))) (node (node (lf 7231862348606289805445) (lf 7449468967) (lf 53332690034719) (lf 9445881521099734106334)) (node (lf 1677893651) (lf 34088216248346) (lf 1062975421309026468) (lf 3350935)) (node (lf 6375596055) (lf 44535120437257) (lf 68727060930667) (lf 117660629778496)) (node (lf 1315073083908046852) (lf 14698602707) (lf 9445818464107210014928) (lf 1315073083908046852))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 140202699579551) (lf 1157564759124345056)) (node (lf 118208171548823) (lf 17114341567) (lf 9076870067985174806694) (lf 3244369)) (node (lf 53328528793625) (lf 876621) (lf 132507057823949) (lf 139652339056726)) (node (lf 11745435815) (lf 9076798002144061571222) (lf 2023603) (lf 11745435815))) (node (node (lf 1433745) (lf 12953460881) (lf 9445746397716005126304) (lf 3326217)) (node (lf 972865490711134356) (lf 141300197744817) (lf 7584161865) (lf 3252619)) (node (lf 106113677910173) (lf 14832738501) (lf 69826438324327) (lf 106113677910173)) (node (lf 468400752277356552) (lf 14967087323) (lf 17114783959) (lf 468400752277356552)))) (node (node (node (lf 4630683653) (lf 11476967565) (lf 139103322218715) (lf 140754468946140)) (node (lf 3422724115) (lf 135251876954262) (lf 55531981545509) (lf 3326241)) (node (lf 990879889489084564) (lf 125358017388676) (lf 7449976939) (lf 126455112319016)) (node (lf 3422855203) (lf 132505178579089) (lf 62129856913457) (lf 3422855203))) (node (node (lf 22541666230281) (lf 16040468655) (lf 69825364451415) (lf 9445881518900173848766)) (node (lf 1946329093) (lf 68723839311901) (lf 4353927054535982596166) (lf 3342661)) (node (lf 12819112095) (lf 468418346611146760) (lf 68727060930637) (lf 117661166649416)) (node (lf 15369281699) (lf 6241689621) (lf 9445818464106941382832) (lf 15369281699))) (node (node (lf 1155085) (lf 11215908654132681310224) (lf 53332690051105) (lf 3187075)) (node (lf 14429708439) (lf 17114325151) (lf 57731273498697) (lf 3277151)) (node (lf 53328528777241) (lf 1925339) (lf 16175177933) (lf 126459138850916)) (node (lf 15503515811) (lf 123709622509769) (lf 1859795) (lf 15503515811))) (node (node (lf 2214731785) (lf 132504104607913) (lf 6913040483) (lf 3260687)) (node (lf 1269787) (lf 140750441922736) (lf 132506789404901) (lf 1245208)) (node (lf 123708011454623) (lf 14832738445) (lf 13503584177088541573166) (lf 123708011454623)) (node (lf 128104984289447) (lf 14967070875) (lf 2023639) (lf 128104984289447)))) (node (node (node (lf 11074084997) (lf 129753781928076) (lf 123709890863261) (lf 69826438225983)) (node (lf 10403094675) (lf 4228358187) (lf 468429893160960036) (lf 3211559)) (node (lf 1302559) (lf 179227241021511) (lf 7449960491) (lf 1638472)) (node (lf 11208532131) (lf 132506252353681) (lf 508967238281003056) (lf 11208532131))) (node (node (lf 9740205143287027277828) (lf 12819226791) (lf 12913288357932669026334) (lf 141304359002305)) (node (lf 1237015) (lf 4362592287) (lf 131407277777063) (lf 3162443)) (node (lf 14966579355) (lf 128107668906183) (lf 13429788191944845590604) (lf 131954818023496)) (node (lf 15369281669) (lf 6174572564) (lf 974899) (lf 15369281669))) (node (node (lf 112710479126669) (lf 12953460911) (lf 53332622934048) (lf 3260675)) (node (lf 17593863946260) (lf 35738356260897) (lf 7047274569) (lf 3195245)) (node (lf 35736342700049) (lf 6241787981) (lf 16980484301) (lf 131956831289446)) (node (lf 26940786663461) (lf 123159866687688) (lf 2023543) (lf 26940786663461))) (node (node (lf 5436088337) (lf 417827) (lf 6913024035) (lf 3195157)) (node (lf 87421711769747) (lf 140750441808032) (lf 132506789404841) (lf 131951596797976)) (node (lf 106113677893777) (lf 53331750395977) (lf 140203907735783) (lf 106113677893777)) (node (lf 1044931881915957412) (lf 53332555816989) (lf 17114816747) (lf 1044931881915957412))))) (node (node (node (node (lf 1204357) (lf 3154468899) (lf 6510321693) (lf 8389492796)) (node (lf 11879456905) (lf 12819259543) (lf 15772475619) (lf 3326231)) (node (lf 51129237069845) (lf 6778626117) (lf 132506789159081) (lf 117658213859356)) (node (lf 123708011454617) (lf 62128917192721) (lf 140203773452463) (lf 123708011454617))) (node (node (lf 11074183301) (lf 7449485359) (lf 1826911) (lf 141304358887647)) (node (lf 14161240211) (lf 34088887402522) (lf 1062977070778040484) (lf 3260721)) (node (lf 2080595991) (lf 15436792007) (lf 9224444023324234498218) (lf 1966192)) (node (lf 1351717) (lf 745555) (lf 141303419363505) (lf 1351717))) (node (node (lf 110512261111941) (lf 35737416622121) (lf 123710025162911) (lf 141304224686273)) (node (lf 10268893331) (lf 8523341855) (lf 8781695141208057757862) (lf 3342667)) (node (lf 35736342749213) (lf 8560262138234951729288) (lf 15906726117) (lf 126458199326806)) (node (lf 56628003266595) (lf 531476438915268630) (lf 2056439) (lf 56628003266595))) (node (node (lf 385055) (lf 12953460905) (lf 141302345474265) (lf 3178761)) (node (lf 119307817394327) (lf 292768064666468384) (lf 7047258185) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 14027432133) (lf 69826572574823) (lf 87046200935750735069642768)) (node (lf 468400752277372964) (lf 6376104027) (lf 8523800663) (lf 468400752277372964)))) (node (node (node (lf 2483101701) (lf 15771984035) (lf 8389369885) (lf 141304224768221)) (node (lf 7674638256168252833928) (lf 104465551376534) (lf 1876069) (lf 3178785)) (node (lf 51131384569877) (lf 125907571875973) (lf 1080992019110232232) (lf 1376296)) (node (lf 1335331) (lf 123709085556937) (lf 1974385) (lf 1335331))) (node (node (lf 1122313) (lf 7449600047) (lf 69825498701911) (lf 9445881521099734106302)) (node (lf 1946329107) (lf 4362575901) (lf 1062977070777794724) (lf 3178821)) (node (lf 6375858207) (lf 468418346611163204) (lf 68726792478821) (lf 125357211287616)) (node (lf 1315106069256880132) (lf 14430134419) (lf 9445818464107210014896) (lf 1315106069256880132))) (node (node (lf 110512261243017) (lf 62126769446953) (lf 1144037465621479582) (lf 1157564758318907584)) (node (lf 14429659287) (lf 140200686117039) (lf 1908841) (lf 3342673)) (node (lf 53330676293663) (lf 876635) (lf 16175177957) (lf 126458870415456)) (node (lf 127005338443943) (lf 9076770979996205891734) (lf 2056419) (lf 127005338443943))) (node (node (lf 1433759) (lf 16174817457) (lf 9445746397715736690848) (lf 3162383)) (node (lf 972861642219094152) (lf 141300197744801) (lf 7584161833) (lf 3187075)) (node (lf 123705863954589) (lf 15906480325) (lf 69826438324271) (lf 123705863954589)) (node (lf 97318121824421) (lf 14832853203) (lf 2089207) (lf 97318121824421)))) (node (node (node (lf 4630814725) (lf 11879620749) (lf 123709890977949) (lf 139105000063196)) (node (lf 1812127763) (lf 135252682260630) (lf 59930162274341) (lf 3178789)) (node (lf 990879889489084556) (lf 1630279) (lf 7315742819) (lf 131952670539816)) (node (lf 6644080675) (lf 132506252353737) (lf 62129856716849) (lf 6644080675))) (node (node (lf 40133852274697) (lf 11745452199) (lf 69825364451359) (lf 9408965512754617893054)) (node (lf 10182728842672787832836) (lf 1423205656265465884) (lf 4353927054535982596134) (lf 3211591)) (node (lf 14966595743) (lf 114912455614661) (lf 68726792429645) (lf 123158724870216)) (node (lf 11342749829) (lf 6174687300) (lf 9445818463007429755056) (lf 11342749829))) (node (node (lf 86321394720901) (lf 11216124826914795094032) (lf 53332689952801) (lf 3195139)) (node (lf 1253401) (lf 1144019871287591070) (lf 7584161895) (lf 3318163)) (node (lf 35736342732817) (lf 15705260236) (lf 139104127590605) (lf 131956697071716)) (node (lf 15503581351) (lf 123709622509721) (lf 1859763) (lf 15503581351))) (node (node (lf 3288473609) (lf 132503030800529) (lf 7181475939) (lf 3293455)) (node (lf 1946378259) (lf 140750441922720) (lf 128108608659657) (lf 105563317338136)) (node (lf 88521223381137) (lf 15906480269) (lf 13503584176538450182190) (lf 88521223381137)) (node (lf 97318121808009) (lf 9224371956933029675162) (lf 17114833147) (lf 97318121808009)))) (node (node (node (lf 13221568645) (lf 129754184581260) (lf 139103322218653) (lf 69826908110942)) (node (lf 14161191059) (lf 4228358171) (lf 486445941139210276) (lf 3227943)) (node (lf 2214846491) (lf 179227241136199) (lf 495455339820105770) (lf 1753174)) (node (lf 11476967587) (lf 1080987069898653896) (lf 4169459615997977296944) (lf 11476967587))) (node (node (lf 9740205152083120300036) (lf 16040452263) (lf 12913288357382577635358) (lf 141304358904033)) (node (lf 17044108140563) (lf 8523358271) (lf 128108608413863) (lf 3195211)) (node (lf 12819095703) (lf 128107668971721) (lf 132507057873125) (lf 138551887888456)) (node (lf 1368103) (lf 1761367) (lf 811091) (lf 1368103))) (node (node (lf 10537246853) (lf 16174686383) (lf 53332622835744) (lf 3285391)) (node (lf 13745371906056) (lf 35738356162593) (lf 7047274537) (lf 3244397)) (node (lf 53328528744465) (lf 7315529805) (lf 1957999) (lf 139653412798566)) (node (lf 22542605918217) (lf 123159866687640) (lf 1040503) (lf 22542605918217))) (node (node (lf 5436219409) (lf 417811) (lf 7181459491) (lf 3277077)) (node (lf 120407194837147) (lf 1613893) (lf 128108608430249) (lf 138548666662936)) (node (lf 123705863938193) (lf 62128917192781) (lf 140203907735727) (lf 123705863938193)) (node (lf 1044928033423917192) (lf 8389369947) (lf 17114816731) (lf 1044928033423917192))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e418f436f8956129c1b7831291bf092c296878e8fc70e7431f85b68de3188c17282e30c1204941f3843b00f6199436c46ef8b02121c29346ed84ce0bca373c3cb079a17c419246e180960e6c04746dd8082023a36bc4770b89132e23c85c4898f131c2e484ca8d5b00a418946638d5a198a355c6ad0d551a6e356869a8d2b1ab434a468d8d5a1a32343c6ad0d0d19b6356866c86a31b5c1a840698dae01a2002c6d700091976373865c8d8b1b9c370469f8dda1a7a341c6ed0d051ae637686b88d631bc43f146578de2195a33ec6f10db919de37886b08ce71bc433e466f8dde19ba1a8c6c506a101a633b80688cdf19bc03446618ce601a2002c6610009197632e80048cc7198c002487d8a0e21f2254c4f909511ff626987fc8f8f140c3e347a18a021e821e8c7cd0c86112431983d108d923762b388db88ea12da46cc5f10642130a46bc6850ceb19d403447fb800a1fec34048d58b42157c31b48d387521712468c6f1002e195e32b8004919f01040fd48cd8ace1882465c59b0b46158c128878e9193157c25b48c7884e18da462c303093d1eb604487ac9187101430448c1890a069245fc0d3052522f6138825f00e122ee07d82aa9173083c0d246bf884e188a353c3510ae61afc37886e48d271a9c3738692916f17d406a8292916b0dcc1ba821a9167033c1e548b186d20dcc2d948af8a9e12ba456c05b042122ae21c84350f1d22a644983b6914f19042be85ae9147228c03448a580d20594451c66f0dde1a3a1e8c37b0abe16821e5c3cb0b960f42450c5f106420f4244fc6550d5d19d63738674913b15542d9489b85720be244cc4fb0afa16d244bc14505f122563e6807104ba0be2449c5bf07661272448c0c9079912a60dc84810951223e149829101961f22446c1cd05211cee26b84ed0e75222e15c88898abe1882443c3ef07da0f223afc5df0ebd1dfe1b6836906811c5616582c900e11c4e38984f309ba1c52389c77f0e251e9e13987a68a4717bc31986310ba6148c14881d10b110b5616982d500e1221606780f08c6b012404746338c6a171c3194883874a0f12440c5010949202e023880a90ff1204439487d84ee21ee026820087570eac21483c08ca71bbc32980048d671bb4359487983a221de02782008cd71bb43354875880a1812439c5eb0afa130a438c3cf07a20eb4227486f84ce0bd2436c40b0c111b1e363835090d70fe4434c5290c2d1eae14a8293047a1eaa433c40510cb0ac4304486386060eea430c47b08fa1dba42fc405077120fe181883e90bb0e0419a485b838612e242cc3190971215e136825d00e11da612a876900d119c6338806890ab11d425a485380d21b24377866e90a30744148484f82b60baa426c4070771212e1d283b890930dc4256484789ea129a416c0b1105921161c084609087034c14a46bd855e1af2360c6c106a11af60a982e48a770d4429d86bc90830e941db483f88ea126241ec0cf079d20ee18184e3093d20e60b080dc903b028440e4837880e20c241ac49d0b7e0eea419c3030f4520c618183bc905f033c149482d82aa20a2415c2ff077920a601d80e2904f17dc395475f8bc21d7a412c0e503f5208e28385b69043157430c46c383960a4232fc3510cbe1b0a40fc061043d207609c8102903700ec06f47718b9e120c3b8861090330c3c2554817837607fc25384ab06de007c189481589e20e041994813819e0a52408c4810be20c8427b84c88fb3179c3ec480f8fea184c1b687d2901b14c4303480b837607fa404c137011201c2403c441075a0f22402c0cb00e1098e131807084cb09e413280709007022411a80708cab195435e83509003033c19083ce8fff159c21786248ffb11d424d47fb8de2195a3fcc253070e168a3fbc32709fe0c8a1fac3f50c6d1fd630c86150a8215443e847f380ee01d417447f18a2a146c24c413d827a0fd422747ef874a0f0a3f6c33100f20cba3f5c6450f491fa62b3859a8fcf173c30b47e585621bfa3f1c6bf06a11f862f782928fbf18ec3eec4450bda18c23edc40507791f6621786228faf17d438f47d584f60a4a1c7c38f08e11f4e2fc87d18bf60d5a3e7c39707b611c23e6c2cf05a201c23e5c40508c11f260e680708f8f09ac0dc82028f8b06cc0ff47c3890212923e0c559094d1efe2a584a68f7b09ac2a985b68f7707440ff47b98bee18423dbc1cb05020a523dac47509a612723d9c1cd0f531ea416487b18b9a0a5a3d7c1cb05020a3a3d6c2330f5704d403847a985920a3a3d3c26100e11e962a986128f470e941dd47a18a9e09bc1cb864b0b6d1e7e15a860c8f3b0c84264479b8d021a2637886888e63099c13587308f3315643094797880e0ef23cac7230a021c9a3c9c2750b691e462b485610f1f01a41a886710de21afa3c6c5f70c251e2e203878982b611723c3c48109f213123c2c42f08b91e0e0a982ea8f03103c304477f89be1cea3bec069007e19bc37786668ef70fe430246798d76199603486650cf11de617f83ba8423087c10d819f04211dde0b082e48eeb0e74236453b8caa1b6c29d465b82b60b9232cc0050cb619623b9c3ad07a51dc620a841b06ad1dbe00283510cb21bb4360476d8562181a3b5c06904ae1da633786ef0d451d9e0bf816f00e11d960c082f88ebb13f40e882008eab1d743aa84d70ead1d7627084d30eb9) (ReplayFast.packedGroup 6 0x374414899d049225144c2812b024e194c35786c906160e241dd859b0b8625ba2dcc0170615026e4b986cd049209441ef8121023e206c06f803103c6126c494849f0b8216e42df809b12b1232e41480e3077a00c418548538bbe24ec41480e3067e00d442988ca933f14c4302840507fe10344b9899f015a02cc1da849908ee1dba4cfc99f12e711e44b946cd8b46167403e89a10242047c40d80df071200c4366865904fe0ea404d49a182d20f7c34885650d61267e41480dd01c600c401a899d0492078c24d8929093e16e42df878f130a25624cec5a30b3a0e2436686cb0d92196435880bf0aca19ba4cdc48109ee129a4afc2b1049e257c175815d0faa181c30485350a5a0ffc3c7477981561de24ccc0810e1d265e15c82e4932b0f5423549938ac212d24c8c7a3018924c617e893105ed1a8e3518258931f194c0f688958d2e06ba1e8c3d11129263616682f69317057433049898a020c4a3bac4450eea0b54319498783da06440f5424383ae090a19fc5df067d25fe0e481ea892b06a44bf849481030204394493d925224f429986b0930b02b405f80dc930708a415649818a6614ac24b86c70cc60ea405683ba92ff09fc32c485390a60e22473c55f11b1020604088e692fb152c308497b872611b20a8c03502a2038a4bcc7270a961c8a4bbc5e30fdd25d6413861492e706a424d4961806a2582040c0810de925c60ac84609203168c48083870ce1196e157865a801f079c00781ea92df1474156496d844e18824b5c3fb08b925a606280e092cf09f42b9847d09712596216845c92c70e2c230496182ba038a4afc2bd029623a21adc35d06b60ef20ccc19903cd257643485a292b700c407149598d8e195433186af12af09f4265830a92ab0d8c1de4953849200ec4a8c38103d608b42d040178062005c0f646d186fe100c22d436187720d841dd441387ce19bc33a86d10daa10ec1d287a307720d84209494f8d3a07221fac10d077104e61f3843a810304e41fa80ab016202b4059872b0d7a1c1431d86390e421c9c0b0824f02360454174805500be0ae415d82bd010219c42f78657031e002c14180a105250fd641386bd0e5618ec31c87210e4e0584277824f01ba0bac05e82af0e0a0ba415c85ef05260a0c1408617001614a42a4855d00be16741ab81170abe0fd24a6c14b12430af417240018cde19d435786850616000401880c501bd1f5612382bb05c51af6395863d0e350de62ac8616867f24fc49080dc8273177c19f82bf0d7a188c382894d06f202ac05680b30236045402d806100be253c32b8139029610cc1748721049e1914393413981ea18843388221127615c403887250ae604ec09c85f30fa9253e0c7800b02020d5c2fc85490c2d0de62ef82bf129a188c4a48378929b09340ae82e89293052c09680dc86f3177c15f862307ce18841bc87210c8a1c9c49d85630ce219d435886d50876212c1b087a287cf0e9c1f383b886f30afc16c861b08a2058448888390c9e20a407182e90b1e00c412386750d0a0314001827f0752025c4a285c508ea15ca19fc5df067e1c6c32486470e421c9c4a184ef12760de405580b1015a02cc382811b00aa2524338894b82be02024a4c7210156045407a89390cae25044a4872292730e9c1fd842b07d50de62ef893b09de1c844a1892711f219c41bc872312921c144168155080e212c49c49498ab21c8430d891d0c2e17442e385fb06ae0d6403086b1022e158c09e881d0c3e0f344a3c42f0e3d1fee3fd80c4924304b449049458cde19c4357865707520ee41dd8361061524fe09181250c450f7e4518168867f177c49f871b0c92191c39083e307be1c9c4a18329077e13bc49d8939015602c405680b30e0a046c02a8081067e19c2040c03504a20e1c040494184fa250249cc0dd01c6249c47c80310ce219d433b83790d0a24e406249438866248249fc5df0e361924323872107c61c9c0aa814d02be13bc382893b0ce224fc05680b3067f195c13e833f128306a423c88930b8924fe4938379067f0cfc39149018b4616741bf890092770b142b5862086f324ec2e1827d04fe0eec1848656867f24742ac86170b9e17ec1ab830d00c2129419f837892771254494893b106912560d481ab0cae0ea42e28495077524f6494849f12770c1c358493987520ee41dd840306151f9e3f384ac926f14cc3604935857e188a499c2bf119924c61658264925f0ae4179492d8ace179430f492b88be165c31249298a5611dc24d4927874e0fec1dc49258ac6248e295859c92430b1c3114881861a220248fc30d09ee129248ec5f90a8a185a48dc2bf0d79246617e82f70596215a3e8c5490aba1f4430a4917862e157c261491585820b0c33049138aae15141ab4911857e1f62487c0bd01bd24362908588909b02c4426458b8986132411f858a92170c0c24e49098cc6241e1fd84030d8d241615f82e292070dec236437d87060df447d49018ac61ac2466c5e5119923fe33086b9063923f61bd85a291f710ac219878e91f300d40af80e291ef00c40f448f587520ee2479c55d11e315241ab43e987d203ea2b9c621055a08a428e80690dd215ca477c37f0f1d23b62ea83c891d700ec278838110520cd41da846091d3093c17448e78c2a18642fc85fb11cb15741ab481580762052471c6d508750c1618283bc91c3)) (q (ReplayFast.packedGroup 6 0x1f544a6878f0cca19c428a85190d761b6434489a304b20c7421e872b07820274121871e80ab133c2ef8055035e1d4a02ac5e3099e027402a854f033e15f42d683970eea1cd210bc9911185084e07c8938835f17742ef85e30ebe1d043a68481072e0f5419084c3100e0d042bc830d06ad067e38982430e8d02961908872813b18fc02ac7430e6e1d3c190887e80631bd44cc8055053600c404e8609080a10341ff81690c0e14b405280c1931a1caa052c7050d8e0b6406040319332015414d8031013b24c43934031934205a438281af0e42085c39580310a52180c2968531014a0be438a805b0236045c10d821f013a067c06fc027001502962ef893b05b2091442b811d014a0e9c1db83b9002a02b419f834d007619c433b85b8814b177c49d80a50f1e02b4059834c806305a438281af0e42085c39589a105b218141ff821301be158c01886c7015602b40598663023604540c7805f00b6002c38a80fd10ae1d9206fc59d01be188210bc2cd07a21d92109c5df0bc61cac38f82cd088a1d94236824511f906be4d084050c0a14b4298872310a602ac05680b30236045402f805b0e2a0be412288570426085c07e800b031e12141408653034a1a5c0df81af03cd0a6e4c8895f02d21824303871b080a0ffc20689a50faa2534338878f0d12145c28c852f053602b405980fb053a195a090c121025a11721e8c24504da0f4208fc2bd023e0b92265c27d0995125613f88d2871308b411381e682d30acc3c0411f823e0a9a06fc2451135026e23b849880cf206c09088288063181420683ff080a181c15986cd092a1ac432a809b133a1adc34886cb0dca1abc0b48067024a04844bb881b01be0c6c1c480310b36168c185857703c20eec2f084378b7e12e21a6c03504a20cfe4c3898e85bf194c44a42ab8af617f431642a98d8211e432c429d84fa0aaa14dc5bd0cc219d434582590776171413e827f0cb203ec018801705520b7c07142598b860ea445d4243888a265211fc24705820b8a106c5f309120754262405580aa1bd207fc309035620d202ac0551331036e296860680ab015406d86070c121c9c202836507fe1c84325863f0e361cac3ea894d134a268c28a878e81b7015415882b313221c9c382864b0c8209bc390872b080a177c4a18605053e000407f836306be0ef41db8461015602b405985c302be036c08a80f503320b1431085710ae5066633880690cae1aa412c898681ff177c29c86c701fe02b405986e281ff1ac435b86c70d1a177c4a183b9077a212c47c883107520c243c7831b01f6198c16281c112cd000629485df1286101415987050a260d3428a85170a5e15bc30f86210e4610bc14d85c507520004055811b022a016c02f806106ae040407f800b00e206d4105821880030ef447c800080ab26844af82d900aa181c304852d081e10141ff87050e421b1c321872b0183177c05280ab015a02cc08d811500b6017c0308198814b177c49d86b1129e030202ac95f05b2268430082b30e0a0a7412185290a62180c02a87210c861cac2ef893b014a02ac05680b30236045402d805f00c203d40cc86bb0d6a1b1c1d383eb076e10dc21a830b0076083412883850b420ccc2b3831e841b19d41ef868512d1066607a893b0a52198c0c7800b020203f41ab885700e2083410c81a703320b1c332803504a2261a0ccc27d0c420ab42c98198814b0ee41de833f113e0e9c1d4878f00f61b1c01a8017130e198a02ac58f08a2214c32680ab015a02cc08d811500aa016c02f806101ea252c3e680a507ca0e9c1f58357076e109c21684290bfa1c7c2f686370b0a01c407e800b031e195c32986710d5e254c18540a590a602cc05687230d8e160c3318841031e1c7c00585ed014a040407e80a106ae0a6403885fd090608fc10685268b07195446586af029a23ac1854243853a0acc382895f05b22684302840507fe1c8436086430e56177c24a80ab015a02cc1d8811b022a196402d805f00c2063c13e800b0b8a040407e88610e2a0d5c42b80710e4a08342c18242892b18141ff8405134203044ce86cc853b0acc4af82d9134214b430284050e42190c39585df1276158c2ce861f0c420944097829d0cc2125428f80ad016611fc32c495f92be1c6a4c8c2b10e351b8e4a086628a7314e41a886e2853f10ac49c829f0c45000633080010d06031440d4945874e0eda060c6b10da61b1c34a833f0bbe1e3c0b482c5105203740718623006210ec1d287a3018225622b7c2c50ade188224ac3df0ce2198441480dd01c619dc3418031092a251418580031321125623b849509352696126896182ba0baa2dec9610b7a16ec2f185e1054a0eec15e866f00022384364803b071a0cca4d1c5df057e1882292c4270a4a18da4cfc5630c411f8616687e0929f00d412880e3130e07ac03e85a10ace253a4c2c03b06651b3630283ff1342267c366485391f2214c0a689849343103429a8604933b094403e85a2930b0ef449388cb8f1e195412489530d5e16e244fc3b911960e9c44f4853924e227c46546cd81c600d4018882910a61b341a886b10caa1ba435b86cb0d5e0e24185859b0b460eec3d1824903c216ec2df831b097215da366c0e3006a037441486cd04fa11fc104851f0aca25bc33786c90712168c0f181e1033525be095812705591b3607180350062) (ReplayFast.packedGroup 6 0x49c04b49f98a8a12b200ec1d1003a0a723abc9f90eae139c39e49f989da138439c49f7875e176a487c90f07a527d61c5845a900b15f440249f38a96184a28cc5010a3127c605e80e0922f109c48b845c93df13cc277873c93db0b54318862f089a27ae2bf807091e3106447849e9825603824f3c1bf13cb0ae4147477388961dca4f1c24f05d5014627c84811092202c028458b890224742c543f387e6176a4f0c2ef05251e6e1fc8616812f025c07d879b0189277e2ac874486bb11741ae845e93bb0c041db49db84a625824ecc25305d125c60b1825305d51a661c38970800b001434c81ac93af14d430649d5860e1262208c535082218324e9c22b03cd27462078604939f0a4c05e89768033044c00c80528d3f055422e41c98d3e07221fac10907e900060ed8000939b10bc3c543c7817a0f1a4e5c0c7052920be2fa882e834b17240d249c991da13324e3c42108320d5a4e2c59d0a3e166a4e1c72309d21c3a4ddc14505d1139627281ab061226ea2adc24505c508760da855b0439270639389bf849e1c3a2adc5470ab60d5a4dec727119a1c924ddc531093d26e62ac85fb0c2d26de05980fe91eb02b447a4975883e25d24dac5b506d616ba4d9c4e713630c0c44e49af8c4608bc30f46e980d21ba213cc2fd05ee09e43e64989895a129c1b68988935b15043094891875e22424d5c6750d0a0312451c8a302cd21b62aa854306ad17562ea84a4902f13842d04775806a1dd2400c5f510011cde129873684ef16fc13b43a183760e82405c80b102d20061ec8800907f0acc43646cd84921b323cec2690f390a262e6828889ab135441f40478a0a011a4a7c505129d257e2f7895e900b17b4402483d8bea20f2423c481108d247e240891e9103153444048438bea210a4c6c5f5131921ce2a588728ddf17f437749a98c8e1fd24d3c5c70b9208e4120852693270e9c1d48663132506860d081d893271aec363831b132526961fc83b6921711d426a890a86df17241b749a38a92184a21ec6d90879263e4c7871e8a3f166428f499d8a9218622c1c14107e2113a26cc4d90632160c1e249958b92129a1d0c505061e011c1d084ae890b07442f98484919f09cc46f48b78ab2087a3cec1b7119d18a627f85f303a20c8431484c904e6098445b433d87a60cf41e6462983a213fc314879c872b10bc21583949017141440546298bae17240e884ff0c5124be49788cc890b13e424242898bb20a241e948b78bae021e38a88b700e10146043805103fd26462108618931f159c12c4837816220da4c6c3af01a60f4a4b4c38308bd216626a847510b1259e207860a88170554205846092bf07341698290803b07f400e8200808309a402081b704051b0e14086c2886f10dc1e24047808e0c3c1a24629852208040268714827f07442628291052a04fc31442c18bca0b044a9c5710c41253e023894b8376080a1d0c36b074124de15c8622922f0fe430a48fd8b2e12da365c5e50d9523be14188ee91f314c443a48ef8e2a23bc03844d188ea134425b48ef81a20a4a475c04f0405237e02682028a3f15e42cb851e91bb152c40786130b9e12b2469c4430bfe18c2465c28103aa0a5245dc05301e1006e076801b01e1002600481d8862b007c18a48ad881e212a453c2810015021e0fe808703fd210e1418842909306ec0d9800a8f63093c171428f8f620a3a1bbc3771091227e2978606913b0eec2df849891370e0422d42a988ee0aa244ac567096d0a5e13982610e2a01c4065829688031004304487f8212043c23043fd87fa10ac22d429f8be60a7a099c0f3026603ba34fc69f0cc1088e1138223096d1ef632287bc90e713d43e1485f8842154430b485382fa05b4038407780ee01e42d1480789ea21fa402c4450c7e18b23dfc3db00011e8618c83c08f231b4c21e477582be03823b2c5c109711d7e1d183b68ea714bc0d4876e8e9f0c644414747815a02cc32b4743849a058c1754431886210a43c746918e2a1a42366c4db0d991cde46f86068e2715ac2b1878e8dcb006c01381fe8c5318a412082d68dc706fc25d46cd8ad21682365c4d111b91a4642b82f48d1b185c2e784a68d170e0422f46798b2e1882301c42708bd179e1e583cf10e217640a088b68ae715cc25245dd874a0f022dec2c104960ba22c2c52b126d030e04c80c28b0716fc25a4579870e23ba2b9c02b062513c61c084f10b4115be0b082e88a33152c309880f0b9e129228bc1b509d706f40054485890213221e8c5030f7d09de2dd83a5075212e432b86b70635098e13b8262872b0c6c1a6c6b90d810cfe25b84b5038a19e418d429f8e2a0a4414981d710090a76140828300150a6e1388395113909662f3842f0c3d090e298876c842f179c1e089170c3d06be2bd88ac833f0c0c2758115893216fc1db40a587fe1822050c38702be1f2a02ac5a30b3a0e1c1bf8790806310141d285e7085e217c1e180d908b9000601889990dea13bc39384ef09be13cc27484cf00aa0004391871d013b1e8439040018e3a1c9446187230902027443a81690e0a1014137854f114e1cac000829f0a720d8c1af83b7077a210422d83a301561c7c213811b022a17c4408832107a6017c05081d5001502762ef85e30e56029438f405582d2137c27984e9099e264410b872300aa181c304871d0e361c841b283ff134a))) (q (q (ReplayFast.packedGroup 6 0x1e6e17483c3086624aa354c4210aba185a034c0690c411a363ec8621018a089c46b46798856188a32dc48313f1179e26988548a83139c50e44b38866286a034c2e908c2089c03444ab82c60ba403f846087a315640dc84ab083210843e9835709061e641e8864e89571a3430c85030c9d1156217889a878f0d7c29d43c38e2618821e0c54111c901a603f80690cf21aa20c5c42b0c4223342b683c0807b06ac0c5400f801e00f21e0c7fd0f6a0c1c29d4107820e0eda1a3c24d02ae0ba219cc47b096d0b5e03e88a283170c2424e416b886610ac181849d143a11dc20184550c421ac41748389049a19c2099c79b08b9022e1d3843e810b12cc2d0400980121caa02bc06b05ad014e0a7892080131c84004871a801b13e442487ba801300340048053144a07442f980cf108628343db80270015014e02985f51449014e5128009010a033c0068339009e03c404581bf00ae05ac18b80530e49022e0c5828e810b002419c804f001a0f0c0428a2480af00240068057067204cc1938723009e14143e28349068e0c3c005829d018e03c404587aa82670034391804f019e03c40c5804f019e03c4149828f0bb20a740e683cd1012253a02bc009001a0ce402b8722810b033c04287b71429015e02783c30a0a1f1400583c101760c9c09980568787031c05c80ee8783285c04241a389ba0c640d14339801a0c940b58a24847b120c29341a3878e0f020cfc24f120905ae06785e68013002439040eb82560f0a004c71b0e1e289442f800d019e160c32d80cf0bea00240068725057e188c21383cd114203ac1d1871d143e067c391855306062692075c5d101d5002639080090e3502162fa80cf0bce02140778871064900260048a25001a033c2fa85e709620c9418b80cf0bea196c05d80b900160a7414982950e1e08f40df81a3033a24cc26f82d7097205ac23a80f10f2a1c8c19c84aa801312c400689110cb61c7c0678009010a03bc438c045053902162fa80cf01de03b404287aa8b0717d42ec80eb922a0f32037c42b12d5014e23a84d30971002606785f5064a20f443883cb0bb201bc035816b0b0603ac14c800900a50036006872a928f06c40fd826984b609a40384937931e1c9a0c5c13503160b5a478c2af0e09229e02187ad04b606dc1d0c1cd03f50036006872080af0c3c02b83a104c6253a006c00d0e350f061e085bf0c46279c25c47ad808602ec0bb80e902d601c2354c6a904ad05de024817701d1169e0b588f0801b00341ec8947126904f63e4828e801b0f7406785f5001a169c3d6813d01560afc19288a70772101c38248a787461afc1e9413d801a0f7406785f5064a24dc2d383dd019e17d41498295047a072c0068325027a002c02180e9026a0b5a3d6c3dd019e1eb405c80bb114e17d414a81cb00151eb61ee80cf0bea0c943d689378bb20f4c48ac42712691eb606785f5052a27f409e81cb01d2010c00542378a9e22f410f41a1846e06822d3c71b0b4e1c823c0c2e305ca093445145a790be1c6c390872b0b4e033c51245a78b4e1c82061c23f018501d603a88a28b4f1cac512800d0bea0f6419285a70ba6176414083d30cb61b9414781d900de113c20c8a228dcb109c49b45a78cb617d414a800d052608f40ec81a3033a06841ec832505ae05041e985d10bb60eb447986170c2608644e3864f0b4e149a343c42f12ed0d7615a8780801b1c6c390800d06ba1cac3828a2502b607442f980cf07b2210c465871d0016101c37284fd108a1c9a28dc79d00150d76006872b144a07440678843141a232c00581b70176010c3d681fa82b305644b4400d8e36003439040c381860bac172824d1229030e0a381570cc1003625880d7001a0ca41ec872b0e1e1c7c21783a5145625dc18e86b70d761a1c0618259029e058c514823f11fd096622e835d07f61ac2061c2590fb2146c16180c30b8928ae21785dc94530b743ec400d801a1cac32dc65b0e09289e3308915048e0ba250cc36d1431288e5118614944b244438f4a238c2e154c3274a21889e0f4a006c3dd019e003405c80bb0016232e2f988ca943f12042ed83ad1226184c30b864f0842286250ec303115220c250dc14f08b90036006885f803219ee15887288033230c394400d87ba033c06b80190ba60a0c140870f0e3a04140cf84f310be28640058723001a0c0c2a9861707f20edc41883a9016e2504329867a934b269430b4a1990e6152c189802b108d067e32786150c260fe420c8529033e244c39140198be627f414a829301d2075c16b806b027600624fec0e713f9285e05c8a158176002a32dc2bf0cb527f60bb87aa827b0ebc06980a9027a2632244c48913f9202e2eb81d110160a72509c029095528461fc845c8f53281c0eb87a893ef0a0c4fb4a0f83a21b9414e8294941b07441474a0b83a20a5a225c5ff089618da504c1bd0959281e0c1817100e128162ff844b0c591f060dc87c091e305dc038470391e21c0a3aec2630eb9280e2c384cc940316b404685ae93ff156425649fd83aa13224fdc2d5111d1f160e587c480af06ec02b802c831701b40c548ed809601c2372c04303a20a3c14a801d0dca1eb63d680e8901713e440540278086006c07787ad004e07ea3fbc5f70c7618b2266c4cd0fee1312263c4fd0afa131a243c3d509fe0c8447684c8824f160424384cc812f) (ReplayFast.packedGroup 6 0x177c38e830302120434157824706060d1c274813f05ca030c0a386b90a1a0c7c1978331071a078c1af88708a1b0c0c419810b108104360ed84b10a1a1d52084c2e305d2042408683bc8c4b0abc1cb83db0c8a0b8c1728245028a1f3c2378415084e18942af83c10b651d56122847509d21354485852903ba23242d74693827e1c9a2dec1310de204fc3c086fc826316f415f86f108a21ca433d813084af188417182e5044e01ec49f82570d26059a2dec35d0e5104c62ef813f0b7a04c2378c5df00d1193e2068538871b19bc364838c8b2b14542c1c47b0969158e322897c899b09343274487890213d442384a5091210ee015800a8873177c0348451057e16f2129c537093104fe15f82530c0203dc06b858f0bbe01a446684510e4a24ec3108623101a246c2af87050876107c2c1813f029601bc33287470db217cc0e887870e46132c1d28438827f163c07b80d704a6180415f85df00d2246c382841f0b06076c31085630abe2034311893b119a1c9417485930b2e165409f872300661c7421385f303a2121c2664583938226ec4cc443b81ee177c406806908a2094c300843a890f0c841ea89c884a7163c0cfc5df033d03de2ef80f6827f13e437840f78dea04fc07b806908a2163c15f819f0e0a107c39d893b0c4618844de855f0ac617cc0e8848704a6164c26683d7019e160c14a44cd8f0e1c8c38f84cd115611cc4ea4487890e0ba239dc4cf09ae13843e044878b1e24ec31089bd127e157c16b85a30a52185c0e885f30b9e174c40984cc827f0afc4df82e90e1e13bc2c7819f00d203dc382841f137e180422882bf119a24ec310893f0ac60b5c03a85a303da261c346869d0cfa04fc391853d123a20e41ac8356827f06ac24984950cad041e38f87250e3a033c45040f78dea21e42c7819f055e0afc03482d905c6091407b84cf0eaa06e43b88203027e013c39d40f78b1e0abc03486210c4626f42af8593084e17cc0e887870e4603dc181810681ef1c7407b84870e3d21e615782bf137e0b8a092c2e505c601ec0924859874a216209fc5f3027d21c627388c490a317cc428485f8bde27ea42cc5bb132504fe27c813e8f7f076c3df47818c8a1e0242ac5ef13d9214627c8a0e89b317a426c47038be6282a2f8c3730e05121e2f8848684f3190413c40d1850603421e8c5e907a120ee2f48858907310644dc444b8bda112a3abc5ed1409049e2f58126891317cc2444755899e1d5443c87568f831c8c39286f189021f02353c4ef03d5035606a80708c9f055c175443b8c4625243534439874e10ea0cfc7290c9e067c0ed82bf056204c6310806908a204c417182270de104c6311862105c60b9421c8130904325241f3878e901b05744ec4717817a220a327c2bf0562188432786068d4f1884311856b0825067e394880d033e1c5c1588609047e181c20683ff057e1a9c31045bd8b7a188a0cfc70f0562067a406c9330e4d0b0e20682c28fe717d440947eb85621c9c40687228ee315643b887c080df052c0374033860620ec19a8499113a00cc23c80ad00091e6e20d88208f03154c3f5861908361f4a092c12511451b3e0a5898a8d1b261c4bf464f8b260b8a2dec23f05ca04943c040d181a203f4054456f8a0e098c46f807081ef0e943108623020e158c21a83070612256413f80f7054d041e24c889d0b8216fc08382a689670f5c45943d1874a1e821d8c3a513ba22aa0a8c5f310a104c603d82270ed501be0ae867080d31c8430d82d9001204c437a8151057e058403780ad016601a400283b1032a065c2e2415185b2186c00486f502c204c415f82e903c6093407180e1015a250c346406f82c201bc17480e30fe601a420181510c4610cc0c54025804a0c4a098c61b05b204c21e3c0b312b508de0de8236826304c442f435b807613cc0f6432d8a5e1812161c5370c0908ee45a8375116208ec10841e588420d6a0c6c3b506121df4071418b92da1daa0b5c1c30e8d04c639086cf02c201bc09887270f6a0afc0a8c2e904a61e6a098c7210d9e04c40b0858f02a21c1405884070f2e038c008832c82a31c8436781310e1e05840a882bf0e1e1c74283858f0e4218040b583f907a21c8c0c587250fb21c7c51186210b9e239a0c5c06f0ffa062c22f86250a2a0f1a0b5c72100d312cc03441518e4205441e887230606139c24e883508f211dc05980ad121105462a083d10e4504c6367872102c2054409880ab1052038c38e82bf11d21c9c390883907f218042b781e51446173c3e9816b11021c8a0a8c1610162101c0a889cd01ba23d42598a270d0603120b5c16b10aa1c743ec87250e3e13ec44488d882631c1439086cf02c201bc00481db10720fe409889c10e4e193c17484ef0b7a18641618529120104c643881db0c0209142a98a230bf21f4c4cc806102320844098806d031920e60ed816111ea20e44e08871857e0ba241cc2bf0b1e058422e842f08c20dec259856f095609141238a270ce21a0c2a986210abe16c406284cf02c220e4070874700762504307c7950e39020630780808d4f1454353416b82d6188a42ac18b0c451b3e00486f48cdb199447d86cf13e90e2e11584b6827f1204405813e86b7155c30b432d877a1184071807906b60cb41c5803f0cda1b3a424c97d143221ca404c3a7075203ea3ddc30707791ed6201837f08c1)) (q (ReplayFast.packedGroup 6 0x4344ce86190a52104c0958356802301a40f4882700de08fc474870f09661c84174824505421c8c037841305d2092c3da880d11d201a441386a90066004430b83f9083223d422e83570a2604cc21880b30242038401f877d0cd210b435840118f6a14a42a4835707ca004405680b30552126424d83b5000a1174230827d0326165c4e281290559004606e80e3113a004401f877d0cd202fc32b893d04fa064c4b742a18bde156441c83790372086410f832b00b60b5211fc1e9021a17bc39386390fea0fe42108419047d0436082810c826701a441385130a922084099423f8e420d5c22e8427055507a633d8096835f100c1fd83b5068d048609089aa82bb18e43d2409780d2025c3954153816222b20a5c4d50e7d025e04b81530541026620187ba812f026438283b1012d04ae2f7841f0886234c3fb82d30abe1d9c481859e806705840348827108a0e0427183f910d200ca04bc0970e5103ee43084b70a3a066a06cc04d0689025e04b8099847e1c8204bc0fb012e18fc037870501320e5c2ad8898813301bc172871d0c7e035c0a2809907c20c8c38f88070e460c0c42083f90f4611ac06c842712ed02662be863f088a20143ab81af0bfa0d5a04bc0fb012e0e5c31f858f00de1c942f082e505c6052c0ae82450132181c29485b7099e14041118438812f025c07dc06f02561c9a04bc63f0b1e01bc38e87250bc2137417282e30132088c1a7803b0666025a04cc0a508ea11ec304864f0c0d025e03782e502ba052c05284dd069e19c4330803b0d121a0c04b881b015a1d1c07d81c303d2064c0ca82a2812f031404c8096872706a432b4333828a0e942f4831907a20f14199842701b20dec42583f908d90d3e03782e505c6052c0ae876a812f01bc15380a5012d04ae171894d02550a8603782e4847f01bc3bb41af883a25ea095c1e3014a1cda037c06f00d21caa075c4d7096d01be07588f1035e01a4037882701d60b7415c812b08521c8415d85ef0bc60e9411f87270f6a104c15086710a1a0d3c1c9442980de0ec603484b284b30e1c23041af81d623c415c806900de209c38f87df0e4203ac16e82db05760af40d7825884e3157c46341af8bda18e442a855304e218bc03681ae84b31c9c3da8413054209641f2844b10721e3c2af89230e45096603488270e3e1f7c39082a10cca1b6433886770f6a1aa42f683570a26152412c878f120e185c41083a7108a0edc1d8832b0e8e16e437789410bc21c92209c4ef0e761c3a195c3f908421174292835685430e1c3fc886b08c10636213878a81d701a40c683a500de209c2f180eb0e42058409582eb044a2134382832b0c721c9c4e089db0f6a19c439d82a1085210c41c9c5130d520d5c20c88390c2e1c8c2948477099624f404d849511a10a86112812b0bc60e941c6845d08be1a2c12c83fb11fe11ec2e282a10a3d0cae2f7882705720e4a075c18d00de17bc0348827057218ec46986310c5e109c259870501d6104c39340eb8bc60e9405880eb02a6276c1c68783044a038c3d1832b0022278c3be44138c7615ec20983568a1b10c412c44cd8d520d5a0c6c18d0e3d12ce31d89748827154420d87b8831b01a40378827057a0aec15c87df0e42058420989e30e1e25c4332873b0db20ec41fc83fb120e0de421f87230d1614ac0c6809a8763211422e88f5087e26ac1d8892688270ae403488270fbe1c840b085ed0e4e08fe31c823e87d30e9c1dc43b181c202cc3be4393922e18c2037c06f0e510e3e385841d0ea108fe318842714221fd2037c0690e5601bc433872080df0ac415c806f05760af411f838f07621c9a1c7c5ff0bfa0d5c2e985ef0c7e104c1c9871f084e273a11fc1690e0904ae095812f12ed01be11f8727071e0bac05280db03c61ac415d806e871f1c9c11282bd076108fe2f782b90c7e0fa446987dd0c6218bc035839d0e3e109c2be857b071a25dc392835702560c6438e84b305d61e0c0a28705083a01741c7823f0f7e1c3a259c073048a089421c854f0a021f8a21cc2b50e45104e31f844507270e4c20e863308da15fc3b343e98c7e18c4317844913d50ec60f180a501b61cdc4b0878e847f098c11f438d8bc6177215ac0a5113e1e3c20685370c19078e20689d680d30e340f185df057e0b940a5815305c601ec03484510c42188c11382b50d9e01bc05680b30cb21a2413e83e9054d0e360f185df057e0b940a5814505c601ec09f80d70c1218841fc822700021daa1a3c2a909390ad62ef84130c4508fe026808e82130424154849d0ea612620f1c2af0bbe01a409f867b021b0434393418b856a1ca20abc70f0a06153c0dc826b043e22bc012c3710049051e09f8727057e177c0ab814703c6030c0c5854b0de219142de871d0c42188c11f84cd05c6157c21382450b5e16cc27a8393064a1c943e9856d0ac60fe425983b10e3d095e2b984a683c7062c09f80c30de2078c393414782ae177c09f82bf028d078e322851882af10e409f86f108a20afc0ab418b8e520d7421c86f108a20afc09f835d02af177c12b414785c6051c172410d8c8a0432098c72506421c7a084c3ff1289030e39185bd02620afc37886930c8a0434061870f02121c741cb85070f790426181810902ae0abc17241578bbe04fc0a3c157028e062a061c64501860436382841f0fe9030e312864508a2) (ReplayFast.packedGroup 6 0x13fc38e81170e0a10844c8805d0dea020401d814513e2278202ec29f02f20174081811a822f209c2ef89430ab200bc0d385f70bf6171c2e885d30b9e101c41682130dea0a7c039806b0306045c05780b5033604cc2e1827d076e195c17f86710a1224ec393419b90fe0e043938647123104ce09986710f1e195c104847f054a066c0df830c822f101c3cb884b05fe129c38f410380d605f44cc81170172040a253c5ab09490fd60ce81d8879f0e6c38f41b383661f4a1c2c48503a2210c191437783a215ca186c2b9052106ce3878827005e06ec0d9800b0b8e174c18684e30a0a140c385430d8ab203ec41385f70b8e173c25282ff06da0c3430c871d0c8e1c9c2768381065e0c5c2928937125a0cc6213898c83271c5414940fb8c9203ea0a4c1890e2900be2fd85f906ae173c48984ad061a129c1bb83f5104e064c20984e30e4e177c38e84cf12761c3c17f85fb0bf20d5c2e385d102921c7c381864913221c1438983cf070a1afc198802f00761bd41eb86e88d7f0c5c47083d3058e1afa1e7c5c70ba20cbc19a831700760f3c1eb86f48e0724ec4a18381065e0cd401c88e08293177c2fd85f906ae0db417f85c70ba61e8c05581490e061c120a4c71d0bf617e41ab836d02920c463248618832717ec2fc83570b9e244c256830d104e129c18883f50b8e174c0c9870a8e2702f406786f50162206a385c71d0e4e147420482b90d860a4c26c800b01a61c7a381c9910232046c40e89e08b571fcc25f839a87eb1c6c41385fb0bf2173c349854b094e051c15788dd0e0a16ac40f835682e305c4498434387320d0a1f9c3a507e90fc61f883f28de30f5c45946ef87b2111c03888ed07320d22374c18701e11b8e2fc89ac81f7106c30c4003800603ea36cc53112cd068e2f281a289b3179426c464d8bd21e82151c4db054518a6283862881930f64064400980da0022228c4510c990f7622883dc87c711441f1442588a21092211c451084519462288650873f11441cf444f88a2113a237c46f0e4111a6234872088d711ac390447188e21c820c2c1850e4106260c4872082df05bc390417382e61c820bac1750e4111062208720882f105c3904415882a1c820c3c1870e410f5e1eb872087ab0f5439043db87b61c821cec39d0e411196232872087330e643904397872e1c82231c4630e41111e223872088931124390444388861c82222c4450e41107620e87208837106c390463f8c7e1c820bdc17b0e4105fe0bf8720883f107c390464b8c961c82233c4670e41191632287208c7718ec39046438c861c820c0c1810e41192632487208d9f093c40b45578aae13fa327c4f3130918a613a887684f3190413c4625940e073441287b28be7141c47545eb8506272a2b0c505103109e613c82f503061f3201fc03f0ac2013c191433383a209d443e87150665165621c85da860b032c18241718b2a05c413243f585d20fd417140c986420322285c54b0a15167e50380f08b2f18bc50082d48b2b24c417a82c9140d163617687a70b17032c14744d98ace135c18c86e309b108360ea820d0b13222c1484587853a033c00d4583886624fc22e439b8bea20f406783d714410366283839b01b113662b384d9017a2794466412182421c92199c3330e4912c6258890c807f00fc3924487890e1c920a8c1510e49121624287248b032124392400d801a1c922bec8cb0e4915d638187248ae71e1c392456390161c9200ec01d0e4915863ae87248ab72834392453f8f521c92093c1270e49122624487248a73214439241a189620682292c58b0e49014602887248a3f18a4392451d896226f228cc8010e49143e46c87248a1b1f0c392450b908e1c92284c8730e49085e10b8724853f0a7c39244ff923e1c9227ec99b0e4908361068724895312a439244fb90221c920ebc1d70e4913062608724897f12fc39241d583aa1c92190c3210e4912f625e872489f3161c39244f78b021c920e8c1d10e4913d62f5872489c713e439244c989fe1c92263c5f30e49131627b8724898713ec39241d989620762259c4b10b11126e2628724891b1324392448189861c9223bc57d0e4911b6258858c889712c4246443989021c92193c4b1064d10b6258850a885312c4284432589620c92209c4f50e491026258850e87d30ffc1f443fd82be11821f2c6470f49051e008814680eb01d417543e1809e033c1da87b3140d05661c382510b4505261c083fd08aa10bc204845f02b20524389861e878b06e44ff40e7940e039c3d943b587b222121d8c043129500ce0e5803281031804040422b85fa0bdc16587a683db14fc2a6835680eb0b8c0f381ed024608ac03a43658c8e184a1a7c3890c4208944e9407f82be00d4230807f03d90d1e1818108866713f400e815086570924128867481930ebc06483ce860b006c45d42ab8e520acc38242a98bc61c7a151c569038a12ea150c0b30609092e12882490f1d08fe1cd85b48453048c03a41e98c0e18241b285950a71073e1a2837b0b41064e32388dc82c315842c14133858a0a9411486208257072c4a34129812a1712090c1cf140504361fc886480130614503800881c3178c18c84dd097102fe09189e8812f1ba42ba406f8ba618da034c283117d00fe0e884c6806706cc0fe401180d21cac04b88f103d2025c00881610e420b8431d841f0f36)))) (q (q (q (ReplayFast.packedGroup 6 0x39c08b8704804f1c7c06785f50f6e002c38f80cf004e04840fb87ad03ea07c20fbc04302ee048406b81cd05a608cc0fd81bb01861caa0f8c1210e3e07c40bb4117804e101c090871f022e051c06785f503ee0f4c182872a83ef1c7c2ec83af0bea033c3db800b0fe607343d6802702ee0ae4090811705ca07d60ad870483df05dc0f7871f028a04840f8c117132d07be0bb871f019e03c400d804f00920a743f981cd03a207bc038402782ee1c7c2fa80cf07ae009c14e87f3039a07440e787ab00e2080c0f7c141064a22ca0e7c049030a03c2013c71f07ae05dc2fa80cf0036009c0c282850f5505de38f85f5019e20bc2ec817707ae0a741e6801b088e061409e41778e3e033c2ad828f039a06fc41785f500d204843db81cf08ea178426984b9062e05da0e7c1cf0e3e20bc2eb829d07ea1c8a0e7c1210e3e033c2ad828f039a20bc2fa80690f6e0c940bbc289084e05dc3d6800a82ef1e2c3824117822e048600c871a822f17d406787b711e2039c453800a811b1c1450b8176808f253c046804681cf0a0c3f983af039a0342072c25b0741037e26e871c804309ac0194019804200640fb81f101ca073a00cc0210032039c06785f5108609cc3db80de81cf039c0108279018e0a3409040e780320a1c3d38201022e008414b80e707b606e421440e7852e006414681ef018e0a3c15c82830fc2039c08b82d90e4e08ac0fa84510ffe1af214bc0190c520f741ac428d836200820f9c39d085107be00581b70041006601081cd03de281c0f981cd140e09cc146822b0396285c16682b9022e1cac466872706b2191c1558018851b00840e68a0703de0bca143c2cb0b1509e63d9859e84e71ecc50380e883e300840f880490e2a0a3a130c7270a061c8a07cc3190bd210dc32684bb025a15a4153866501f210f2101c04f07b603c2010c0210456098431241f385160bca0e7c04904e5008601081cf039a281c10180f1009207cc139c71505e5080e0e781cd140e032c14587a705e5073e2c6828703f50086073811700420f5c321864b07b619240e782f305721c5402481fb03960a2c07480ab09c607d450b88ad0e1a233438441f58e9223343a641cf804219241ed864b0c860f5c07382970f4e09cc2c682ed0196223c0df81f503e603a42e480ab039e284c1b741cf822e138c27f8561115a20cc292875a80430a5c0e7802104e6021c1ee402184f2045c0e7832501ce0a5c179871505960b34024845103f6080c0e5828b051a10a4074802f0042002c04f85db0942128c3f383dd05de0e6a010c02900421b741cf836b06d21f9a13cc1cf022e039c14b827508fe09e438a82cb009207ec10181cb05160a3428185a901d218d4010832507ba002c04f898d07360d5422583f0839f073c13a85f2839f045c1f08327009e039c14b8573048a1e9c139858d0196217c0e581f501d202ac2a587490e9a285c26b85670e0e073c203882a8a97045c16c84510a961af22b9c3e1009e045c07382d905e623ac0fd82b9059a14140df84510ac21f6435e45618e921d3436587448a9710bc49687268a4b045c2f0831909b2220c38480bd0f660a4c3d787ad0b96034400544ff8e7a1ce43658740852f0a5c13381fb0c4a0a1417944e38ec21d8c39f84d90e950a5e2e6828703e60a5a143c0490e2a1894179411783a215d408b81fb008601240fcc29d053d045e2ba8117009207e400e829e822f06c40e88117098e0a540638121836e002a08bc2810506045c0c18121050e037c0744121822e060c2ba82f2822f15d4263829f0e2a175c2ad80cb019e01c409082f3019e02f40c381170e5513560c2817300e112d60088827005e030a253c3970b5911fe13a82f284c30984503444f8e4e25e41b243f58376158203ec07d08b90f3e33786a286ef191c02e43718a96185a03ec07d08b50d9e325818705f5084e324822b042605d43d382f486b309d41ac864b05e90d663258212867b197c47143398cbe1b52043c5f50e2a22340434097863211d418183d1110620ec25a84d50fda0cbc096822d0fe2164404b40d1818e02e40bb80d100e1003629c80c700190c3625283670b590c16213878908890bbe2fa841507da0eb444383d3019e0f8a152c41b0c21068e21781a284271c540c4822a841309ac411413586f6180a081c135020506ce45e85b2833705d40c4807082670e5c1a441198566182a081c23900e103f6263837681f70f6c06784fb06420f2c0eb86ee810301ac1824061819e061c078858700961c54417405d93e600be0178061036a0172030c1bd005d017602e871b0bf217ec4138357001602042ef85f70ba2173c34982bf028e004444088f10b7a0c942108061142e046408d862301fa05ec21783ce8103209c2ac85f90bf60d5c2fb85c70ba61a4c0a380110a120abc38285bd06e20db44078a170c8a046408d891101fa1c7c22789fd112101762fd85f906ae156407d882700ba06cc0ed802f0b8e174c0408103017a033c08bc6870e3d040e14a829305920fd2040c55901f6209c02e81b30b8e17442e985cf0dea02043828407105a02c40aa87971096117438e80dd05fe1c7c21380bd067a1292040c6f509be0d642f281db0c0210844c889990c8e0bbc4f088530e4e0a4405e82210ace24b40df8775067223ea02ec1b303b615642fd85c70ba618043e9835901f6) (ReplayFast.packedGroup 6 0x246450382c904ba0bd205fc4d30bc2159c365818d0242071440b87e904a207842958533119a02fc3c742398aaa0d5a11ac0110dfd08ce00886f8845f122c1078526844f13a41a340af875202bc1dc41af9252127c41a849d0a6606bc23c80f8842f17e44d14203886a085a100c40511521f6a0ffc3d708d5072e24588b8824b04940978032809b17d414086c30396021c165804d128d07ee1d3842b0696177c30f856b1272160c09e8927022e226c03e86610cee005404989570cb107de42b82f883eb1e3430a841511e507ce3a587450e5a277c01786490c2507c61cb85010b6d01e612784f103d616742d0807906be003c29e867d0cd1062645287b482eb24640ba81890d2107be0dd863b0c921c040eec5bd0ded05460148150837706ec30c87d10377106c0dd87d3134506ee20a81ba839f153418641bb88360d5a0dbc5a3044e166a0d8c5e10bcd05061cb814081e317dc39389790c7203c20d2c505037223aa0c6c92d030b136c2b38381070e0dfc2178433067e11ec47d8395054505de13785b682e713ec38e416380221bea0b0c02f0f31056e1ab841b071d05462b1815081fb03f426381d10ac616220abc3db0265050626a846e82730fa419c8138827b26bc03e8670827711f40e18894826f00bc2c04051870a0744028413380221bd2096c07d135e19b2095c749108a1cd2090c42b0c3d04760a781630ce1045e1fd83b681f30edc1d483a70edd03de117838a81e313d423b859681df00bc20f837881cb05d440182f480ab135c02a40e182c60962007c00f0d4d036600880c281a305344b240c7865a181429b86c6812f16fc1d4808d84a60422044c39707b611ba037c40d12a901b6017859480af192c17b805705e900861d283db00da012c010877901e5016613282fc80af05d4132402983a21324014404986c60d7c19a404783ba1672021c38109e209c422d4041874a10bc10b403f83360bea014c2cb0e2a1e9c43d402180e223b40c2834301e20c5c38b400980120084021803f0052073a01fc043001206140248021004e0e9439183db0e3a00a407480ab10c500a6024806b025609a40c280c7007e002c0e8804100b200a40474043808e008406b80c30e5617bc004885f05aa174c14182810c5e18c40058449008601c40e68056808f008406b80c30e561c8c004863f0c761c9c39485310cf6181a014c39903e500860238089004e0084021800d0bd2002401484cf0a0a1c7418c808d074a04fc08e817301d202ac1e8816100dd023604480290a0a1c7401380210086003418c84cf0bd200241d2813f01c21cac1e88161025a01bc05580e9030a0b5409e406f86c20f9c019c6b10f2100a60108007006609a40108043037607fc0e680890b1e0034004806b02e603a401484af027e12c4395844900dd0226010804301a10086247808d018e032c044872704c20082044c08901ae03da046c08901ae03dc01383bf0a720c9c247800903b61c9c1308157009e0f6c09940898012009c39585ef011206fc0e581d100160a0c063885f052601cc0248185011a0ae410182af0e3a037c1d2809701a31f1c39340978632178c3b280f881131cac2f785eb0016011c3db4033876200cc005402184c600841d8800a80df17bc16a806f10bd00fe06580c700921e74095800a801300240638089007e0a2c072851a807f022403680d70012009c02380c30e561c8c2f180bd01a2031c00c86c3001600fc39387ef084e148c32885f70c6e157c3ce81bf09a2074201fc08900da035c0048027008e030c39587230bc6032c1df803f064e134c04b871d01b200ac2b740e58112012400480cb0255022606b8009004e011c061872b017a034406580c700e20b540e686c30112002a023c0cb018e02f401383bf01c2013c282800d0f8a0c9c00581bb008e1f240ff40e18bc60efc191871d0e9e1212068c5ef0d0e1caa044c0270bc6010c00480bd01ae030c39585ef12be174c3f784270c6e015e11a81b703f5002602b87af051e073400487050b4e285c0684009804e015c2ad85e9077e0a3c0df87af01c2012407280d1001203bc04485ef0526174c141800b07ba253c39184d308ea12dc2af818d0c6d038607080e58156101c425802681c3015c09e80270ab617a414781bf0f5e0efc06882af026e039c2f7885f0bae174c14186370016157c02180ef07ba0fd439184d311b5034601383bf01c10026024800901d1015e06880570396073401383bf055e1c142d38a1701c303b4074804f07b9034602b81d10396009c06882d5011a0e9420380e1076e230c39484750e4611cc17f83c481c3015c0e580d105aa0234203815b03a206fc01383a505aa01242f483bf064e0ae4070871d05ce0edc23082ff06f603641a28727099e23f202bc05701ca045c00585eb0bde039a08bc7b70bde034601389110e55015e072805704720abc33d870501a2002c50b82830bd6172c2e380a90d5204041ab8549134d034614087b70362069202bc01911e219ec068800b05021edc0d885c90b96171c45c89c7022e17bc02b411780e204ec0a086a907ee0d5a068c5eb0b960342072c043022e06dc07287ad11e1045e08b80e6804f035c38f80cf024207bc1ec8027064a14e4061872b0e3e033c2fa81ef07b2009c19281d10f6e210c0058177022f1e7416a40e7828e1caa013c0270e3e)) (q (ReplayFast.packedGroup 6 0x129a016c05f00590ab62af824e81e7011405d80f2811f016c04742ab8a8606ca082c1050849018e08280628227044c382416f82de1c120bfc17f0e090a8e20f8704852f10743824291882e1c120b6c16d0e09016e02d870480bf017c382411182221c1205dc0bb0e0905f60be870482f305e438240b981721c12147c4210e0904060808704851b186c228428b8c3611b2142c6370e5509f6316872a84d718c439542538c5e1caa127c6330e55091e224872a847b190c395423b89ee1caa116c2d10e55083e167872a841b1134395420589f21caa100c2cd0e5507ee2bf872a83db15ec39541e588ee1caa0e9c62b0e550726313872a83831904395418d8c7a1caa0c2c4f50e5505762ff872a829f17f439541418bda1caa09ec5ef0e5504ee12983de824f160c09e411d8b7e216208bc281041903ee2f2818c81e317940c240eb86a608ea073c4ed10b903861ed81408187179409d40b7874e045a049c4c501f5022e1aa820e80fb06d40e9406187b6018203cc5f900f101a62fa806880f3151411e406580ba1c9a013c027090a0efc191405588861caa029c63b0e55010e2ef834e805711f4075400f80221bd400488670e52014c021802b0e56057439389c1001d00ae2ef8934801f053c394870f005623c415784b5002204fc368872b00ca117403e845b07021c7400787230ab20794289809300aa167403c853d038a022c36f40938022030a02ac3890ad20802007c45b070201f409f872b0da200ac25a8011012625cc2ce80550ad21594116808b001e1b0405b866880ab116c1c0807d08ba053c008811d0cde19cc333826b00a9024e22d838100fa117409f872b0da2053c25a801101ce024c061c11d0f1e02de339826a812700ac04985850cd6022c0e2800e81270e9c493826b076e0fac00a867f092e024c32e81c103cd022e27a871d00561bd435c866b063a003c1c681bf0e3e04c406781270ee61332032c14f0e1e00ac25a801107f20fec1bc872300ca23a422c895c80cb0aec16e845f0d160e1c2bc866f0a56199c4b9805580aa0724007404390ce1ca4387802b096a004402183f908a60de4061872b02ba1c9c4e0895c8087219c394870f0056014c47884b50086091417089c1049e091c16d84610aa605741bd872b01b2177c24781e50c42144c2af837d0c1e16c2015c4cf09d213bc01584df01e1010e02988f1055e1c3c4338729096a004437a80430e4e154c0ae872b01b2177c15f837103ca188425582e90a26120c2af81450a4e08bc1028a1700ca0edc2e182ad01ea044c02f82151311019624782ff094a14243ca806506021c72021c14f002204fc0708043057223a422b85a10b4614540f681fb0cea19bc332878f0daa19fc36d86eb124e022c29e8577002a02dc24885e1092907ee28a85290d9a0e240d381fb0daa022c17f84970e4610e4256408b9082022c1db41fb8d8a197c29e83a7092e0eda0f6c0e1027e07b41b186d30daa0edc34486750b8620244c14043827e1cac070814f0e5212d40fd80430cea1b540f6414f829e0af417441fb884e0aec47484570b421b342af84f50c6d010e09f872b01c21ca425a80110dea19bc33086db0d72109c39485ef0c6e010c2af871d0b3a039c29e84310e3e0c6c1ec81b1020d039e289852b03ca1c8a029c70f10ce1ca425a801101ce014c3a187d50cca07ec0ae87271382278c27787b1109e0ae42f7828504fa109c22b88d4850b116448385a10a2a168a13ec5ef0e0a13bc33786670cea19fc021800f04d61e3c28981e50e4614ac4b980550391079641c81e506ad09ae1d38927076e0fac00a8093016d057625a815c83f71d0c02987d50cea1b54073814710ce1ca425a81ed02ba1c9a0f6c4030696093c27786d106fe10fc2d183631081067e31f872a833b1114395417387f607ea0a4c0730c46267c455411b82361c1204ec3d5088211ba02bc64b1262052402b402b80561c6c0b984ef09e6067438e809d0e4d06760b984ef033a1ca41bb8726833b05cc26f84f30e56133c38e8439098e06740208130833b131c21c85df091212042af80410e3e067430f8427131a13aa0cec4c7087212042af84890bbe21d429484af0c3e0c3c198800a82e7076c4e1415b88321c12015c02b0e5613bc0a387270cf6244402e402b8e3e137c26384e909e60b640cf81ed005e09ac4f781730a12142c0ce802b08760a740ad426b89be13bc00886f501921c9a0f6c26b0e55067e39584e905b209ac39584df09e6051c008819f0fca1c74064c4c70642032428c83ad03da121a13cc2b1028d075e0eb849a84e70c3c5044265846a1cca0fac72313621c7202ec64500ba09940fa872b04e3036438d426b81b21cba132c2650c8a1b8a134c303060e0c244ac426584ca098c4d44265883626a2131c41506ad07d62fb864503e909863028732843b0044388417b82f61c12100c1a709f901de0af807701c507460178378803b131c0e884c900520a44133801c80a3121419183bf004e01420e9c1d304162302077c0ef0e09025e2028201076e06ac04b418183021c12107c20f0439019616088fa8073019401c868c84b7177c49d41a584ce069212cc52d10e9094e47088151149056e1d7859480d7180430a8613082a15240ad402180d60082001c475007a132c4a0897304fa070c0d483a7106a0d8c001853a83c3) (ReplayFast.packedGroup 6 0x1c8c27480110ace1ff402386ca8027004c387406980d21b944c640138e4e040c1378023080a00442ef8723021e047c19483030a820f8c43a81a70a5214bc29b821f10620edc05b884100260e8c06386b10d361bd438f81ad024e20dc0c7842700be1b9c069800a823f008c081810f0e4e1c7413785070dea0ccc20280110bbe1c8c43a85290a5e14dc09683950362157c2b885b111f60dec1fe410f8032040e13880108047004406c870f0e4e1cc408180230e361ca4085c7230606154c4d4864707f20ef437a82bf01621f4c08741038e4e1c6c39485531352191c1fc871d04120dec23081450455008e38d87290aa6008a075c217021617ec47982cd06ad008e4d4864701d609dc437822b0306040c01141078c8e05c204bc303012d00460088107107e047a083c7230022041c08f88f90e4e07040b1402b838600ac2c981e6823f1ca408f814f0022041c413818d080e1bd416a84270d3d053e083818d03c1047e08f8728822b07941378114823f041c0c6811f04da053c42b416d88ba215c44b416384de047a031c16d00c5039e10080e6829f0ba40b680e6823f0bd417e817d05d1043e3fa861302b60f02073c18d05ed00de2708303070202dc073832f006e0c7c47086b90b0a06da07bc0f70ad2071c10382230461042e30985f10c29041e38d800f0021015602d86e0807f003c38d4011807e00440838827047a0bdc02a824f08c61852072c23d048e118c0fb4071828205da02ac0e505ed00fe3948011047a01c4393826f00aa041c12781fb007d015600880710e4e09bc11e810b05f20154123823d033611940fd81b3055608e2085c055048e08f417481d3073a0a6c155835680e3004439181070a62138411e8070820f0804008407180e2274404d4071847a01c2060c0cb050e076414082928137060417c4095830a053c11d8252811308f40c380c080e3091442b859d048e0ab202cc14f09650046008871b001204ca008c01100e2023c38c4011812a0164008808906ba041a044c723012a016404480530e52014c0c5819f0db21c9a044c723012a01640448141033a0f5c1ae8729104e019413e826b0482135404d408d8bc20232044c0950e4601641ae810b0e521c7c413805d00ca27041f982b9027a094c135855f084e1b3c1c6837b062e0abc4f1814507b60174238841b04c60224216823a82171c7c085806b80d61c9a085c3a50e3a0c0c4318841021e042c4f14095812a01c60b4805980e2016410e86f280e3016439180710e35041e0f786fe80e300440f78265020e00040a2816f02fe01c411082b105ca0bac15e824d0569041e00881070dfa067c1fc8291052e0d5c0a781ed04fa058c420830304660e5c155824705b9041e00881ef04860992035c05d0e51016602c8729104e014c035409b833a11bc13e837b0abe1b3a04ac733011f014c0dd405980b21c3a03ac30309ce26cc24f84990136004c23c86550d2e06b202cc71b02f6041c0cf807507b60e5c238846f00b2091c45e81b303f623b4047807080eb067c39184e902f6035c3b6852f0a6e01d424b8493035606a438e803d021203e4431809507f21714154819d03fd01d627486010e3a0c0c33d849d00ea1f542e0824d023e0ad2083c7eb0e3502362f182a9033a041a01ec5bf075200f4046423f863a177208ac1c1098608fc4da811481c3097c45e824701c109e60ce88b280530ae4466802883130b6415c871500e606241e1427784ce0b02130c05505a904ee0a58381108a0c0422d815f086204ea11ac179023603a4089815b103908b60af838308c1086e48c816d02fa1a42031c17d00e1008e10d82190046018a0efc1df0e52233439387d905b609e438d41df8fb2017428e412d8b0604b20eec64f08b60c7c215834c822b061417482d1022905de0ce826a829700ec0734119890209f4191411583ca070412940e386a6108a04ec05f0176046a041c53f01720a0c074811b01060a7a044c77f02ed016643680590a520fe402e81dd0112192c13040898a520fe4302809d00b207741f6805d0e66038c0c3808881c714a41fc86050a520fe402e80e2813b14a41fc805d013a1814071c54f0229027602c852907f201740a5809d0c0a1bfa04ec397052214a41fc80b102320b9c11a860500ba1c641cb8329099e130c280875905a61ff404e89b70352051407183b903be09da107c0110b79016608c82e10522016429483f900ba1c6c0c5860d0e510166170819f07da093c107822d00b10b862a182ec841f066c10782e085db0dcc1ab41158e7e1d642738303022909f60ce814104f90b86325846305c2066a11ac26f0b6907762a780d88297077400882608233015c11a854f023201742d2852901b207ec0f2877b0eb221b41f680e1029508d629483f900ba098208cc05d0a420dcc29483f906ae0a4411a81190e6508d63cf823485d308b4107807085cf141c1cb864b0f250b760cf82dc85c307ec12742dd827a09f216dc64b02e10b5609e820104d50b4e302884b0e950b460ae814f06ad05de1a08315069104de09b85fb07c904de09b864709861b8c0bb42cf84de16ba0bbc357072215440bb41378aa604dc2fd8364858305e417e4137826e191c37141378c8e04dc16042cd851e1862160c3570e3a1c8c1e082bf8c8e18641fc83750a82069c137821e847f130c11f42bb8986))) (q (q (ReplayFast.packedGroup 6 0x23da018c1070352007438781150e4e13bc47a8329098e02cc01881bf03aa002c02482ff0766017c02889590d5e069c068866f0492079a024c1070402131c08d8841076e1c7c09883a30a1e034c1e98427041a07240b64031820e0ca408d8103091a1c7c18b83a510820eac4ac4015841e1c6c00a803100921ca400985df081e1bd438e870f01620a84279803b103620a40338153015e05143fd80c5030a261c342832b0e4d012600a87290bbe1bd420786050a52054c0d64015841e1c6c01880150302177c39486f50e3a03f438784f3007600041fc8291052e181447a82a106ae01240c285130e4e096c0b2815906b616642c982510c9e187c31088ab058e23820acc03b02b206540cb89870b8a09441d383b300ce1e3a0b2c049066a03e42cc8986802b00c40c0801d020e0ca42ef84c702361ca437a870f00020fe4148829711ea18141ab8529025a144c0d48727035e26841d282031096210400a8958806300fc0d580310e51010e146821a8063177c202858302ca083c37a870f0e3a00c4279817f0e4e06340d3835b008601fc1e741ab8bbe041c263811b0e5221d40208529035506be083811b0e3e04c428784890abe002c198861e835b041c0d5c11b0e3e04c428784890abe187c213898d001606a6039817700a10696017855d0549063607a826f031300f40c6411981ea062408c419b82d21ca20b2c6050a5205920c8c0b9001506260f2819f007a0aea0c2c0f50c9609bc01e82f9111616ba0a8c0e90e35051e148829706ad04b6325839704de00f42db41198232046c0f2819f025a0b4208cc185023607940cf8118820b04cc38d40e98cf6051a066c3ef020901e601786170236042c1b680ea80af079407a81c1007a0b3a012c21500f1007e01786130c2e046c02b802506da0c4c3568151003e0bc442b80cd01d105960ba8267031205920c7c6f50e3a1c3c40a8726831b02640c4c025043d060e0ea815f03960d5a0bfc3810c0a14d429681dc829706340b040ef8e1e1bd438e814b0e4d00de01b8726800703bc001417d84e6000a03cc079000503260648002804f009c001408b8116000a03ec07d000505de0de800282eb06e40014173834a000a008c01103e505c628b800282df1564001416182c2000a0b2c4a90005058e0f8800282bf06d4001415d83a2000a0acc01105bd03f607e800282a322dc001406d80da000a017c02f000504b60e780028127024c00141298022113a006c00d0005049e2ab8002823710e4001410b8a1a000a084c4fd0005041e2628002820713ec00140f58826000a079c01103d103ae12b800281b308dc00140c78cb6000a05fc5d5000502d64ca8002815b253c00140ab802216e204cc8af0005025e00887948123151c00140778a02000a039c30f0005017e008830a80af12b40014051895e000a023c483000500f62a78002806f140c00140298a0a000a011c23d02ba0982009c00302a20142008c48f0005001641f87288007004406c871b0022177c39180290026001401184e9006e00f406b89b70e4e04dc4d4810b128611d400183f9092a198c32b81270d7610bc3fd831b0eea12e40e28670807b00f408386f4807b0014393403780261ca2002c01104e200442ef8723005213844a18173008e001404c803d00ae0e1c0af807708be03742c28493085e1a0c01b40578022177c391802909c2250c49d817300ae03643b489250f1d00f639180110bbe00a42708099128624ec0b98047125224f441a878f0af21a040af807708be0374248842f006f1254062400580ae1c3c00885df0e4600a44a18047016602b401e80050322132c36583a5006e1c7c28f871c807b011c05680b3002200a439184e102e6177c01e40578022177c391802909c2011c05f8173136e24ec4a18035127a015c0d48981075202b413f81590dae02643c740358d3a19c401a82510d19011e37a801101b21c6c02380190e1d011e02380110bbe1c8c01484e1128624ec05a84070d3202bc0b9867100af0e4c49e40478022036438d86f50022177c391802909c2163c10d828d02f2250c49d801301b205cc0c482f3048a09b442b825d124a240414385790a5214cc0df88170d8e1b2c35584c703aa0a7c15b88ef04f6174c005861700be02ec1fc811308b603d430e82a6807b24a44498269035d004e02386f5002600a420287230022177c27486050a6e14bc47c8097007a04b403f804311f5011e00880d9008e1c6a009c0290e4623e400940478052101430480470566086a023c0110e4600a420286090c0a14dc29785290c020a3413782b3005200442ef84050b061c8c47c80d701b205e417982b90e2a19e4039805b018e195410f86950d92069c0b2854112c500f627481ab0926125c01e810902520eea014c1030052015c393402981d61c8c0148163030214c430283f900021c8c01484e9002203ac298860507f2011c272858f0586058c0c081db0bbe131c01085110e3a07d408b82270156024408d805f001500860c083db00c203cc38f802103f103ae0b1872900eb192415187d1062100a608180290e4e0d64387402981d61c8c298860507fe1034387872301d614c4008816303021bb401480750e3903ae0b1816f0e321924075416f84261ca20b1c1690206053e394811f8c9205d207fc55f036502d605a80fe821f177c1628952808f) (ReplayFast.packedGroup 6 0x1ca441f801582f2005a002c003000a001c009858f0812002c09e83250e521c740c780ef07020c6417f871f080a21d41f1845b0a52109c05f83c880270014003800b04021ca438e838104ce0bcc0a287ca800b0014005814a800b002c00282010e4e070401e826f05f2051403181fb0b6604d4127400b8016004c001856709ae001c38e83810b4209140ae83f908c205144974013804a002e00580030bca159c09084d7000e0b64394871d080a268431082590702160c35885a10f961a94112824b00f60952005c013000617943948405000e18142948727064a09bc00a806902d205e4179871505920b2c02d80d90016022c10840138032163c14680128033000c003871d0dea1ca420285e509ba08b415088f50b060b64006870f0076043c0cc400d800e003200ac0030e3a068c38f400d8e4e09d40064013800e1ca438e86f50702102c10d400d82ea1c9c01b8188800f003408f800d0296009c003800300321c3c0108015028a05e420380fb08c1001e006811f001a052c0038003001a263c01240078dea009c003800d02ba0fe401180130e1d001e2c78003001a00bc0b7815d02b60a3c003817d0052002c1ab828100fa0a2c11740298bea00bc4fb4027801a009601781288047000c0aa869f01e21182010c98f000500360068728803f000c20788cd125a1814097852d0a6a006e0588153027100360b4800c802700a41338175009a02b4467800b0506021a006c0030026003400f84df07b6006c0308003043608f40c087270e3e159c0ef82b9125a0bcc213824510ae1684065837b01da050c0888468803f05cc387400d801a1ca200ec23d0402026c12e8857048e0b5402c824e801b004c00683290036060437a872700020fe414b81470a26268400e813d040208f416880e504d5007600188f509be24b446680c3025e007409c80b30cc6007c07c401d886a212c059876e803701dc096400d801a1c3a00ac5f5019e0ed41ec804b0b0e064a009c003002605cc0bc821b002a0a3409e8201002f0bcc12e80c110ad00560bc826f05e6015438a40138e52000c2f08405001a0ca416c86f50e1e137c43a8529002a1c9c04b826f0026069c03f801d021e250c00d83cf0cca1f6c0378017003f1ad402f401d840207042d782f903f6018a00dc003080a137c2f0807f021e250c1e7867102d6079a00ac0030bc221d426f840511ea02844d08015016e249c06880b300be1abc33786530056065c07b40158006137c12c86550d621abc35b801500be02ac1e3814d0495005600184df080a17843ed8841076e02cc18d85bf10b60472009c003001a09bc03b80990432087c0d480b505fe0a740d0805b10821c5438f829901a60354105800a801b00a4133817503fa233c0e6871500c61bb2003c04706ad000e0038013002a000c0b7800d005e1c6c387800f00ca04fc02981a50c220abc20a87b106ae0ae404a4003802a001c01f8002800f004c00a8007003605741fc814b02de01e408f8137098e1c9c38e838108aa1c7c067801f08b615f40bb84270016263425f85ea800f004c00a801d02f2039c03a800702ba0fe40b781370e4e1c7422a8171003e1c7a00ec107023605bc085810902fa07e40af843b00b6012c05c8234802704cc38d86f5002602c400e8015026e131c37a816f0296047c0ae807902aa0f8c1fc80dd017a11743c2842702561b9c1e585d9097e0a5200ec013002a006e09384c7023605bc08f815d02fa033414e806c8027005400d8075026e004c0ae815b051e001c00e82810305001e0ae828f02b605bc03c8161098e001c1418357062601b406380a3014e027c14a89e1022612f4012401d801605dc1ab80c705fe03ba00dc015020e131c08d816f02ba042c0be83f905fe0a743af806c802b006c00a87290e36103c0c58608802b007400a801b0e521c6c43381190e4e0034433811913821c3c06b80210e3a0ac427782e313c6036c05281e3024619541a8868f0d4200e40b34021801a219c08c89c10652055c049808d0e3e0ac417582e301b602940f181230d8200cc35c823e803b006c0a8400d804e013c006401b8336006c0118015003a006c10081790032131c179826d10ae0a7c14380810ba60f74106828509820a2200dc01d002a1ca4010802d0e4e05e400d871f0bbe268412d803105e60ae40a487148063086c0bc8019098e09741368857053e23bc04082810016119c04e401b819e0f5c2be801b032203b2016c64b043500862ef801d0e52005443a8529008605e4263811b01ea010408b871f019e09bc0c682f302ee1c54164800b00b60a0c05c83af0152040404180e30421007600a80210039008e11e821a803b041c00e820102f2131c179826d053e23bc140800b00e6011405d8177005900862ef801500420054011858f0085008e08384c702361c9c06480410e3d005608280150e510076263811b040a075a00ac169002a007400982010dea1c74387802309e6101401d82d900ae1c9c422814d10ea14b409d824912a1007600a8201003a00c4011c023047a02540c0870f06ae0a5c0004031880a007408a810706521bd4387872709de02844d088750a5214b402480b3006216ec15483b702060bfc02f81bf00a21abc33b81a70caa079c068824900690126202810706521f6c493884b05fe1b0438f80510d66040c0d3805f037e)) (q (ReplayFast.packedGroup 4 0x4009800d0e4d004e003800f0e4e03a40098005033e00f407081628027000c192801101be01ac38e871f0632000c2f082b1014a03ca008c00507ae09e2006c03f00b9002e06b8004800f000438d4005820a00060028001011200140a78169000e163c0008005003a000a003c001000a04f4100800b0dea1c9c00180070e3a00ec11e832504de026c00681530e3d00360ce8071016217444874001800a000400680030026159c2f08007064a0b6408f873f09b2187c00884270de1004e08f8761000609bc2f08016801b000400680050032001c38e80150566000c26c8012802b000c0ed80070e3a233415c84d90fae005200cc0030bc21c9c137801780360d9a000c001000a053a000c003001a076c00c80070b1e102400280170302000414b8147008e0244075401b807a192c15c82cb0e2a18841ce80fe80330014393864b0dea00341378019057205a404d4019800609bc01e864b000e1c7401d84df0bc21884311855f0ada16cc1bd839d066a1c54180809b0162019c00d40138006159c2f08621125a100406d8411025e0cf2006c003000a004c005858f0e1e005c0c3800d0a39005e002811f0e52007c37a401380160604001870f119a003615c86ec8017003438740058016052c0058013002e001200ac0150005005e001813d0402) (q (ReplayFast.packedGroup 2 0x3c000813f011d000e39480090336001c000858f13821c3c002871f0016000c003800109ae04fc00782b103c602943d880db13c61f5409282bd04520e3416b808503d50016003810d000a000c003800f02f6000409f8141033a0f5c23480cf00221db41e6832506760cdc29480be8013001400480068003) (ReplayFast.packedGroup 0 0x3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h29 h33 h42 h44 h58 h60 h61 h64 h90 h92 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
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
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u86 := (R (R (R Z3999 u22 22) u26 26) u90 90)
  have u91 := (R (R (R Z4017 u26 26) u27 27) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1021 u92 92),Z2339,Z3158⟩,⟨(R Z360 u136 136),(R u121 (R u91 Z1276 91) 121),(R u121 Z2516 121),Z3424⟩,⟨Z632,(R u42 Z1723 42),Z2685,Z3959⟩,⟨Z800,Z2028,Z2843,Z800⟩⟩,⟨⟨(R u65 Z66 65),Z1129,Z2375,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u29 Z1458 29),Z2568,Z3505⟩,⟨(R u7 Z710 7),Z1799,(R u101 Z2729 101),(R (R Z4027 u26 26) u90 90)⟩,⟨(R u65 Z849 65),(R Z2061 u103 103),(R (R Z2884 u64 64) u184 184),(R u65 Z849 65)⟩⟩,⟨⟨Z179,(R u71 Z1175 71),Z2409,Z3299⟩,⟨Z497,Z1562,Z2639,Z3665⟩,⟨(R u71 Z751 71),Z1865,Z2781,Z4113⟩,⟨Z918,(R (R Z2191 u44 44) u171 171),(R u57 Z2927 57),Z918⟩⟩,⟨⟨(R u86 Z293 86),Z1213,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3325⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1620,(R u60 Z2658 60),Z3814⟩,⟨Z777,(R u37 Z1910 37),Z2807,Z4163⟩,⟨Z976,(R (R Z2273 u106 106) u124 124),(R u60 (R u57 Z3001 57) 60),Z976⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u29 Z1041 29),Z2344,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R u91 Z1381 91),(R u121 Z2529 121),Z3443⟩,⟨Z664,(R u42 Z1732 42),(R Z2694 u124 124),Z3976⟩,⟨Z804,(R Z2033 u39 39),(R Z2855 u103 103),Z804⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1145 7),Z2383,Z3246⟩,⟨Z436,(R (R (R u29 Z1471 29) u61 61) u157 157),Z2590,Z3550⟩,⟨(R u7 Z720 7),Z1818,Z2753,(R (R Z4032 u26 26) u90 90)⟩,⟨Z868,(R u57 (R u42 Z2074 42) 57),Z2902,Z868⟩⟩,⟨⟨Z184,Z1189,Z2418,Z3306⟩,⟨Z523,(R u91 Z1584 91),Z2644,Z3689⟩,⟨Z762,Z1869,(R u86 Z2788 86),Z4143⟩,⟨(R (R Z943 u3 3) u27 27),Z2217,(R u121 Z2936 121),(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u86 Z1220 86),Z2483,Z3352⟩,⟨(R Z593 u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2662 60),Z3824⟩,⟨Z782,(R u101 Z1933 101),Z2813,Z782⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 Z2291 37),(R u57 Z3013 57),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1075 u69 69) u93 93),Z2349,(R Z3205 u122 122)⟩,⟨Z387,(R (R u91 Z1389 91) u92 92),Z2547,Z3470⟩,⟨Z685,Z1757,(R Z2699 u124 124),Z3984⟩,⟨(R u1 Z814 1),Z2049,Z2862,(R u1 Z814 1)⟩⟩,⟨⟨Z155,(R Z1151 u151 151),Z2389,Z3260⟩,⟨(R u42 Z453 42),(R u29 Z1504 29),Z2594,Z3633⟩,⟨(R u71 Z733 71),(R (R Z1842 u44 44) u164 164),Z2764,Z4075⟩,⟨(R u86 Z891 86),(R u42 Z2124 42),Z2908,(R u86 Z891 86)⟩⟩,⟨⟨(R Z189 u67 67),Z1201,Z2435,(R Z3316 u124 124)⟩,⟨(R u91 Z531 91),Z1589,Z2648,Z3742⟩,⟨Z769,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2793,Z4151⟩,⟨(R u91 Z952 91),Z2221,(R u121 Z2940 121),(R u91 Z952 91)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u86 Z1224 86),Z2487,Z3384⟩,⟨(R Z597 u92 92),Z1652,Z2666,Z3868⟩,⟨Z790,(R u101 Z1938 101),Z2824,Z790⟩,⟨Z999,(R u101 Z2313 101),(R u121 Z3039 121),Z999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u86 Z1124 86) u94 94),Z2365,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u1 Z401 1),(R u91 Z1393 91),(R (R Z2562 u58 58) u178 178),Z3495⟩,⟨(R Z703 u94 94),Z1773,(R u37 Z2710 37),Z3997⟩,⟨(R u1 Z823 1),Z2055,Z2875,(R u1 Z823 1)⟩⟩,⟨⟨Z160,(R u71 Z1169 71),Z2401,Z3292⟩,⟨Z467,Z1553,(R Z2618 u179 179),Z3645⟩,⟨(R u71 Z742 71),Z1848,(R Z2776 u22 22),Z4108⟩,⟨(R u86 Z903 86),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z2920 57),(R u86 Z903 86)⟩⟩,⟨⟨(R u86 Z285 86),(R Z1206 u22 22),Z2450,Z3321⟩,⟨Z547,Z1606,Z2653,Z3757⟩,⟨Z773,Z1905,(R u86 Z2797 86),Z4156⟩,⟨(R Z966 u67 67),Z2258,(R u121 Z2944 121),(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z341 7),Z1228,(R u57 Z2497 57),Z3390⟩,⟨(R u29 Z609 29),(R Z1656 u94 94),Z2677,Z3948⟩,⟨Z796,Z1957,Z2833,Z796⟩,⟨Z1012,Z2329,(R u121 Z3136 121),Z1012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1022 u92 92),(R u42 Z2340 42),Z3178⟩,⟨(R u71 Z361 71),(R u121 (R u91 Z1277 91) 121),(R u121 Z2519 121),Z3425⟩,⟨(R (R Z651 u69 69) u93 93),(R u42 Z1726 42),Z2686,Z3960⟩,⟨Z801,Z2029,Z2845,Z801⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1135 7),(R Z2376 u106 106),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨(R u65 Z428 65),(R (R u29 Z1468 29) u157 157),Z2570,Z3545⟩,⟨(R u7 Z713 7),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2740 101),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u65 Z853 65),Z2064,(R (R Z2885 u64 64) u184 184),(R u65 Z853 65)⟩⟩,⟨⟨Z181,Z1177,Z2411,Z3300⟩,⟨(R (R Z514 u3 3) u27 27),Z1563,Z2641,Z3666⟩,⟨Z754,Z1866,(R u86 Z2783 86),Z4140⟩,⟨Z921,(R (R Z2193 u44 44) u171 171),(R u57 Z2928 57),Z921⟩⟩,⟨⟨(R Z295 u69 69),Z1215,Z2465,Z3327⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2659,Z3816⟩,⟨Z778,(R u37 Z1911 37),Z2808,Z4167⟩,⟨Z982,(R (R Z2275 u106 106) u124 124),(R u60 (R u57 Z3002 57) 60),Z982⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u86 Z1050 86),Z2345,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u71 Z369 71),(R u91 Z1384 91),(R u121 Z2532 121),Z3446⟩,⟨Z665,(R Z1735 u33 33),(R Z2695 u124 124),Z3978⟩,⟨Z808,(R Z2034 u39 39),(R Z2856 u103 103),Z808⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1146 7),Z2385,Z3257⟩,⟨Z440,(R (R (R u29 Z1472 29) u61 61) u157 157),(R Z2591 u122 122),Z3604⟩,⟨(R u7 Z722 7),Z1822,Z2754,(R (R Z4033 u26 26) u90 90)⟩,⟨Z880,(R u57 Z2076 57),Z2903,Z880⟩⟩,⟨⟨Z185,Z1191,Z2420,Z3310⟩,⟨(R u91 Z525 91),(R u91 Z1585 91),Z2645,Z3690⟩,⟨Z764,(R u37 Z1875 37),Z2790,Z4145⟩,⟨(R u91 Z945 91),Z2218,(R u121 Z2937 121),(R u91 Z945 91)⟩⟩,⟨⟨(R u71 Z320 71),(R u86 Z1221 86),Z2484,Z3353⟩,⟨Z594,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2663,Z3825⟩,⟨Z785,(R u101 Z1934 101),Z2815,Z785⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2299 u61 61) u173 173),(R u121 Z3036 121),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u86 Z1105 86),Z2353,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u1 Z392 1),(R (R u91 Z1390 91) u92 92),Z2548,Z3472⟩,⟨(R Z699 u94 94),(R (R Z1760 u97 97) u106 106),Z2700,Z3987⟩,⟨(R u1 Z817 1),Z2051,Z2863,(R u1 Z817 1)⟩⟩,⟨⟨Z156,(R u71 Z1163 71),Z2392,Z3261⟩,⟨(R u42 Z455 42),(R u29 Z1510 29),Z2613,Z3635⟩,⟨(R u71 Z736 71),(R (R Z1843 u44 44) u164 164),Z2765,Z4077⟩,⟨Z894,(R u42 Z2126 42),Z2909,Z894⟩⟩,⟨⟨(R Z190 u67 67),Z1202,Z2437,Z3317⟩,⟨(R u91 Z535 91),(R u91 Z1597 91),(R u60 Z2649 60),Z3752⟩,⟨Z770,(R u101 Z1892 101),(R u86 Z2794 86),Z4152⟩,⟨(R u91 Z954 91),Z2222,(R u121 Z2941 121),(R u91 Z954 91)⟩⟩,⟨⟨Z334,Z1225,Z2488,Z3385⟩,⟨(R Z598 u92 92),(R (R Z1653 u92 92) u94 94),(R u60 Z2667 60),Z3940⟩,⟨Z791,(R u101 Z1939 101),(R Z2829 u39 39),Z791⟩,⟨Z1002,(R u101 Z2316 101),(R u121 (R u91 Z3040 91) 121),Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u86 Z1126 86) u94 94),Z2369,Z3211⟩,⟨(R Z410 u137 137),(R u29 Z1448 29),(R (R Z2563 u58 58) u178 178),Z3496⟩,⟨(R Z704 u94 94),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2712 37),(R (R Z4019 u26 26) u90 90)⟩,⟨(R Z833 u145 145),Z2056,(R (R Z2880 u64 64) u184 184),(R Z833 u145 145)⟩⟩,⟨⟨Z161,(R u71 Z1171 71),(R Z2404 u39 39),Z3293⟩,⟨Z477,(R u29 Z1555 29),(R Z2619 u179 179),Z3651⟩,⟨(R u71 Z745 71),Z1850,(R Z2777 u22 22),Z4109⟩,⟨Z906,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2921 57),Z906⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1209 86),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨Z557,Z1608,Z2654,Z3810⟩,⟨Z774,(R u37 Z1906 37),(R u86 Z2798 86),Z4157⟩,⟨Z970,Z2267,(R (R u121 Z2945 121) u122 122),Z970⟩⟩,⟨⟨(R u7 Z342 7),Z1235,(R u57 Z2499 57),Z3412⟩,⟨(R Z621 u5 5),(R Z1657 u92 92),Z2679,Z3952⟩,⟨Z797,Z2011,Z2834,Z797⟩,⟨(R Z1017 u92 92),(R u42 Z2330 42),(R u121 Z3137 121),(R Z1017 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1023,(R u42 Z2341 42),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z365 71),(R u91 Z1378 91),(R u121 Z2523 121),Z3427⟩,⟨Z652,(R u42 Z1727 42),Z2689,(R (R Z3962 u26 26) u90 90)⟩,⟨Z802,Z2030,Z2847,Z802⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1137 7),(R Z2377 u106 106),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u65 Z430 65),(R (R (R u29 Z1469 29) u61 61) u157 157),(R Z2588 u122 122),Z3546⟩,⟨(R u7 Z714 7),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2742 101),(R (R Z4029 u26 26) u90 90)⟩,⟨Z859,(R u57 (R u42 Z2067 42) 57),Z2887,Z859⟩⟩,⟨⟨Z182,Z1182,Z2414,Z3304⟩,⟨(R (R Z519 u3 3) u27 27),(R u29 Z1568 29),Z2642,Z3668⟩,⟨Z758,Z1867,Z2784,Z4141⟩,⟨Z924,(R (R Z2194 u44 44) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z924⟩⟩,⟨⟨(R u7 Z305 7),Z1217,Z2470,Z3328⟩,⟨Z577,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2660,Z3820⟩,⟨Z779,(R u37 Z1913 37),Z2810,Z779⟩,⟨Z989,Z2276,(R u57 Z3010 57),Z989⟩⟩⟩,⟨⟨⟨Z35,(R u86 Z1053 86),(R u42 Z2346 42),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),(R u91 Z1385 91),(R Z2537 u97 97),Z3449⟩,⟨Z668,Z1750,(R Z2697 u124 124),Z3979⟩,⟨Z809,(R Z2035 u39 39),(R Z2857 u103 103),Z809⟩⟩,⟨⟨Z87,(R u7 Z1148 7),Z2386,Z3258⟩,⟨(R u42 Z444 42),(R (R (R u29 Z1473 29) u61 61) u157 157),(R Z2592 u122 122),Z3613⟩,⟨(R u7 Z723 7),Z1831,Z2755,Z4071⟩,⟨(R (R Z885 u22 22) u26 26),(R u121 Z2102 121),Z2906,(R (R Z885 u22 22) u26 26)⟩⟩,⟨⟨Z186,Z1199,Z2427,(R Z3311 u124 124)⟩,⟨Z526,(R u91 Z1586 91),Z2646,Z3691⟩,⟨Z765,(R u37 Z1876 37),Z2791,Z4146⟩,⟨(R u91 Z948 91),Z2219,(R u121 Z2938 121),(R u91 Z948 91)⟩⟩,⟨⟨(R u71 Z321 71),(R u86 Z1222 86),Z2485,Z3359⟩,⟨(R Z595 u92 92),Z1641,(R u60 Z2664 60),Z3854⟩,⟨Z787,(R u101 Z1936 101),Z2817,Z787⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z2304 101),(R u121 Z3037 121),(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u86 Z1108 86),Z2358,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u1 Z395 1),(R (R u91 Z1391 91) u92 92),Z2551,Z3475⟩,⟨(R Z701 u94 94),(R (R Z1763 u97 97) u106 106),(R u37 Z2703 37),Z3994⟩,⟨(R u1 Z819 1),Z2053,Z2866,(R u1 Z819 1)⟩⟩,⟨⟨Z158,(R u71 Z1165 71),Z2394,Z3262⟩,⟨(R u42 Z458 42),Z1516,(R Z2615 u179 179),Z3641⟩,⟨(R u71 Z739 71),(R (R Z1844 u44 44) u164 164),Z2767,Z4106⟩,⟨(R u86 Z897 86),(R u42 Z2135 42),Z2910,(R u86 Z897 86)⟩⟩,⟨⟨Z247,(R Z1203 u22 22),Z2439,Z3318⟩,⟨(R u91 Z538 91),(R u91 Z1598 91),Z2650,Z3754⟩,⟨Z771,(R u101 Z1901 101),(R u86 Z2795 86),Z4153⟩,⟨(R u91 Z958 91),Z2254,(R u121 Z2942 121),(R u91 Z958 91)⟩⟩,⟨⟨(R u7 Z339 7),Z1226,(R u57 Z2490 57),Z3386⟩,⟨Z599,(R (R Z1654 u92 92) u94 94),Z2674,(R (R Z3942 u26 26) u90 90)⟩,⟨Z794,(R u101 Z1940 101),(R Z2830 u39 39),Z794⟩,⟨Z1003,(R u101 Z2317 101),(R u121 (R u91 Z3041 91) 121),Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u86 Z1127 86) u94 94),Z2370,Z3231⟩,⟨(R u65 Z418 65),(R u29 Z1449 29),(R (R Z2565 u58 58) u178 178),Z3500⟩,⟨Z705,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2716 37),(R (R Z4022 u26 26) u90 90)⟩,⟨(R u65 Z840 65),Z2057,(R (R Z2881 u64 64) u184 184),(R u65 Z840 65)⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1172 71),(R Z2406 u39 39),Z3294⟩,⟨Z493,(R u29 Z1556 29),Z2627,Z3661⟩,⟨(R u71 Z746 71),Z1852,(R Z2778 u22 22),Z4110⟩,⟨(R u86 Z909 86),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u57 Z2922 57),(R u86 Z909 86)⟩⟩,⟨⟨Z288,(R u86 Z1210 86),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3323⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1609,(R u60 Z2655 60),Z3811⟩,⟨Z775,(R u37 Z1907 37),(R u86 Z2799 86),Z4158⟩,⟨Z971,(R (R Z2270 u106 106) u124 124),Z2999,Z971⟩⟩,⟨⟨(R u7 Z343 7),(R u57 (R u29 Z1253 29) 57),(R u57 Z2503 57),Z3413⟩,⟨Z626,(R (R Z1658 u92 92) u94 94),Z2680,Z3956⟩,⟨Z798,Z2022,Z2837,Z798⟩,⟨(R Z1018 u92 92),Z2333,(R u121 Z3142 121),(R Z1018 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u29 Z1034 29),(R u42 Z2342 42),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R u91 Z1379 91),(R u121 Z2525 121),Z3430⟩,⟨Z659,(R u42 Z1729 42),Z2692,Z3972⟩,⟨Z803,Z2031,Z2850,Z803⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1139 7),Z2382,Z3245⟩,⟨(R u65 Z431 65),(R (R (R u29 Z1470 29) u61 61) u157 157),(R Z2589 u122 122),Z3548⟩,⟨(R u7 Z716 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2748,(R (R Z4030 u26 26) u90 90)⟩,⟨Z864,(R u57 (R u42 Z2070 42) 57),Z2894,Z864⟩⟩,⟨⟨Z183,Z1187,Z2415,Z3305⟩,⟨(R u91 Z522 91),(R u29 Z1569 29),Z2643,Z3670⟩,⟨Z761,Z1868,(R u86 Z2786 86),Z4142⟩,⟨Z930,(R (R Z2195 u44 44) u171 171),(R u121 Z2935 121),Z930⟩⟩,⟨⟨(R u7 Z314 7),(R u86 Z1219 86),Z2473,Z3351⟩,⟨Z579,(R (R Z1630 u64 64) u160 160),(R u60 Z2661 60),Z3823⟩,⟨Z780,(R u101 Z1932 101),Z2811,Z780⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z2278 37),(R u57 Z3011 57),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u86 Z1056 86),(R u42 Z2348 42),Z3187⟩,⟨Z386,(R (R u91 Z1388 91) u92 92),Z2541,Z3469⟩,⟨Z671,Z1754,(R Z2698 u124 124),(R (R Z3981 u26 26) u90 90)⟩,⟨Z811,Z2048,Z2859,Z811⟩⟩,⟨⟨Z141,(R u7 Z1149 7),Z2388,Z3259⟩,⟨(R u42 Z447 42),(R u29 Z1503 29),(R Z2593 u122 122),Z3632⟩,⟨(R u7 Z725 7),(R (R Z1839 u44 44) u164 164),Z2758,Z4073⟩,⟨(R (R Z889 u22 22) u26 26),(R u121 Z2106 121),Z2907,(R (R Z889 u22 22) u26 26)⟩⟩,⟨⟨Z187,Z1200,(R Z2432 u103 103),(R Z3315 u124 124)⟩,⟨(R u91 Z529 91),Z1588,Z2647,Z3696⟩,⟨Z768,(R u37 Z1885 37),(R u86 Z2792 86),Z4148⟩,⟨Z950,Z2220,(R u121 Z2939 121),Z950⟩⟩,⟨⟨(R u71 Z330 71),(R u86 Z1223 86),Z2486,Z3382⟩,⟨(R Z596 u92 92),Z1642,(R u60 Z2665 60),Z3866⟩,⟨Z788,(R u101 Z1937 101),Z2821,Z788⟩,⟨Z997,(R u101 Z2307 101),(R u121 (R u91 Z3038 91) 121),Z997⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u86 Z1114 86),Z2359,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u1 Z398 1),(R (R u91 Z1392 91) u92 92),Z2560,Z3488⟩,⟨(R Z702 u94 94),Z1765,(R u37 Z2706 37),Z3995⟩,⟨(R u1 Z821 1),Z2054,Z2869,(R u1 Z821 1)⟩⟩,⟨⟨Z159,(R u71 Z1167 71),Z2398,Z3263⟩,⟨(R Z461 u26 26),(R (R Z1526 u22 22) u26 26),(R Z2616 u179 179),Z3644⟩,⟨(R u71 Z740 71),Z1845,Z2770,Z4107⟩,⟨(R u86 Z902 86),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2911,(R u86 Z902 86)⟩⟩,⟨⟨Z284,(R Z1205 u22 22),Z2444,Z3319⟩,⟨Z546,(R Z1603 u93 93),(R u60 Z2652 60),Z3756⟩,⟨Z772,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2796,Z4154⟩,⟨(R u91 Z961 91),Z2256,(R u121 Z2943 121),(R u91 Z961 91)⟩⟩,⟨⟨(R u7 Z340 7),Z1227,(R u57 Z2493 57),Z3388⟩,⟨(R u29 Z605 29),(R (R Z1655 u92 92) u94 94),Z2676,Z3945⟩,⟨Z795,(R u101 Z1941 101),(R Z2832 u39 39),Z795⟩,⟨Z1008,Z2325,(R u121 Z3132 121),Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u86 Z1128 86) u94 94),Z2371,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨(R u65 Z422 65),(R u29 Z1450 29),(R (R Z2567 u58 58) u178 178),Z3501⟩,⟨(R u7 Z707 7),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2722 u61 61) u181 181),(R (R Z4026 u26 26) u90 90)⟩,⟨(R u65 Z843 65),(R Z2058 u103 103),(R Z2882 u184 184),(R u65 Z843 65)⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1174 71),(R Z2408 u39 39),Z3298⟩,⟨Z494,(R u29 Z1557 29),Z2630,Z3663⟩,⟨(R u71 Z748 71),Z1861,Z2780,Z4112⟩,⟨Z917,Z2170,(R u57 Z2926 57),Z917⟩⟩,⟨⟨(R u86 Z290 86),(R u86 Z1212 86),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3324⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1614,(R u60 Z2656 60),Z3813⟩,⟨Z776,(R u37 Z1908 37),Z2806,Z4161⟩,⟨Z973,(R (R Z2272 u106 106) u124 124),(R u60 (R u57 Z3000 57) 60),Z973⟩⟩,⟨⟨(R u7 Z344 7),(R u57 (R u29 Z1254 29) 57),(R u57 Z2506 57),Z3417⟩,⟨Z629,Z1712,Z2683,Z3958⟩,⟨Z799,Z2025,Z2841,Z799⟩,⟨(R Z1020 u92 92),(R u42 Z2335 42),(R u121 Z3143 121),(R Z1020 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
