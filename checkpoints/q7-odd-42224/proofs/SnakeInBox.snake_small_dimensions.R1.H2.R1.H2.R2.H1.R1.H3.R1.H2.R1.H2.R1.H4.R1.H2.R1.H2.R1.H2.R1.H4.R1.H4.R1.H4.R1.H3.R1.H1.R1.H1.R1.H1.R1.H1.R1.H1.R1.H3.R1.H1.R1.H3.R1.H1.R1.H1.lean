import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2451551 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11215908654132681342992) (lf 139104127639781) (lf 138553766936676)) (node (lf 99516339658901) (lf 35738356211743) (lf 16846119099) (lf 99516339658901)) (node (lf 14966579355) (lf 7315628109) (lf 3178801) (lf 14966579355)) (node (lf 12282290339) (lf 23623073824) (lf 3482023) (lf 12282290339))) (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 8523735087) (lf 7231862348606289805445)) (node (lf 118209782161559) (lf 105015911309471) (lf 1720444884831944766) (lf 118209782161559)) (node (lf 4362346521) (lf 1540282755446358038) (lf 3375425) (lf 4362346521)) (node (lf 127555161342088) (lf 1062977070778040516) (lf 3383707) (lf 127555161342088))) (node (node (lf 112711552966797) (lf 99517749035156) (lf 1007699) (lf 112711552966797)) (node (lf 972861642219094152) (lf 1441187619047604256) (lf 3227907) (lf 972861642219094152)) (node (lf 6644129827) (lf 6376087579) (lf 3227987) (lf 6644129827)) (node (lf 11068532859376786292772) (lf 1071983720075411622) (lf 126455380754476) (lf 11068532859376786292772))) (node (node (lf 10134659219) (lf 105015911276699) (lf 1900760) (lf 10134659219)) (node (lf 720662262378037388) (lf 15302434948) (lf 3178773) (lf 720662262378037388)) (node (lf 15369281699) (lf 1826911) (lf 3514795) (lf 15369281699)) (node (lf 12819243183) (lf 1941613) (lf 1523770) (lf 12819243183)))) (node (node (node (lf 10872832132) (lf 12953460909) (lf 139104127590573) (lf 139654889193596)) (node (lf 810731505810817156) (lf 69823216672815) (lf 208915598884956) (lf 810731505810817156)) (node (lf 1318945) (lf 15906611405) (lf 3473717) (lf 1318945)) (node (lf 15503646887) (lf 6778806307) (lf 3252619) (lf 15503646887))) (node (node (lf 9731907717) (lf 12282388643) (lf 140203773452463) (lf 9731907717)) (node (lf 963857191877664914) (lf 140200551833775) (lf 141304358756543) (lf 963857191877664914)) (node (lf 106113677910169) (lf 119311441748167) (lf 3506497) (lf 106113677910169)) (node (lf 58827831877675) (lf 1062977070777794724) (lf 3506559) (lf 58827831877675))) (node (node (lf 1433759) (lf 1396149973036711974) (lf 679987) (lf 1433759)) (node (lf 50031738724379) (lf 141300197744801) (lf 3326211) (lf 50031738724379)) (node (lf 8338730055520019054755) (lf 16846135515) (lf 3424599) (lf 8338730055520019054755)) (node (lf 130303739076749) (lf 860263) (lf 105565196386356) (lf 130303739076749))) (node (node (lf 7748434236364146507923) (lf 138001260044443) (lf 8389615707) (lf 7748434236364146507923)) (node (lf 990878240020267148) (lf 1753287) (lf 3424537) (lf 990878240020267148)) (node (lf 15369347237) (lf 6376054815) (lf 3424613) (lf 15369347237)) (node (lf 16040452267) (lf 68726792478821) (lf 126456722931776) (lf 16040452267)))) (node (node (node (lf 10000343173) (lf 864788446912544912) (lf 1067481769849749676) (lf 10000343173)) (node (lf 47832447000599) (lf 106115691405471) (lf 1153060609606910172) (lf 47832447000599)) (node (lf 2214846489) (lf 6107619411) (lf 3424567) (lf 2214846489)) (node (lf 15637815463) (lf 15369789603) (lf 3375485) (lf 15637815463))) (node (node (lf 24740957921293) (lf 29140480991253) (lf 139654017630382) (lf 24740957921293)) (node (lf 1261025489527685140) (lf 9371810785588751483038) (lf 1148555359906676926) (lf 1261025489527685140)) (node (lf 106113677861009) (lf 972895731106496662) (lf 3342663) (lf 106113677861009)) (node (lf 102815948431523) (lf 13208364209916567371814) (lf 1277980) (lf 102815948431523))) (node (node (lf 10805715081) (lf 105015642841255) (lf 2056371) (lf 10805715081)) (node (lf 102814874558611) (lf 1153027620231053472) (lf 3482023) (lf 102814874558611)) (node (lf 55528894275619) (lf 8389369947) (lf 3211615) (lf 55528894275619)) (node (lf 1062944631225090188) (lf 1908967) (lf 138550545711156) (lf 1062944631225090188))) (node (node (lf 29139004497941) (lf 1126004372998013082) (lf 8523833403) (lf 29139004497941)) (node (lf 6375596059) (lf 180326886850568) (lf 3244315) (lf 6375596059)) (node (lf 99517413499013) (lf 122610245099679) (lf 3408231) (lf 99517413499013)) (node (lf 8781505959783715651750) (lf 7315693613) (lf 1867876) (lf 8781505959783715651750)))) (node (node (node (lf 11074117765) (lf 3557187619) (lf 7449960551) (lf 11074117765)) (node (lf 100615582834835) (lf 140200686117047) (lf 140754468831452) (lf 100615582834835)) (node (lf 35736342732817) (lf 14430134419) (lf 3391803) (lf 35736342732817)) (node (lf 96768164659336) (lf 1876069) (lf 3473789) (lf 96768164659336))) (node (node (lf 112710479126669) (lf 1387137825643986964) (lf 202317522370608) (lf 112710479126669)) (node (lf 119307817394327) (lf 35738356162593) (lf 17249050817) (lf 119307817394327)) (node (lf 2617548835) (lf 14564376728) (lf 3195211) (lf 2617548835)) (node (lf 129205167022243) (lf 1071984270166999238) (lf 100067101294636) (lf 129205167022243))) (node (node (lf 7674638256168252833928) (lf 104465886920854) (lf 137454121795762) (lf 7674638256168252833928)) (node (lf 10478164982626875818004) (lf 6778560517) (lf 3211535) (lf 10478164982626875818004)) (node (lf 55528894275589) (lf 139103053766813) (lf 3408225) (lf 55528894275589)) (node (lf 7449468967) (lf 16040960235) (lf 125356540198966) (lf 7449468967))) (node (node (lf 86321931657363) (lf 35738356244527) (lf 16980598971) (lf 86321931657363)) (node (lf 12819112095) (lf 1925339) (lf 3178789) (lf 12819112095)) (node (lf 56628540137507) (lf 6376103969) (lf 3375473) (lf 56628540137507)) (node (lf 35737416605713) (lf 68726792429645) (lf 125358687682646) (lf 35737416605713))))) (node (node (node (node (lf 1204357) (lf 11879702701) (lf 130307900350637) (lf 139653278580836)) (node (lf 99516071190661) (lf 69823350956087) (lf 2072701) (lf 99516071190661)) (node (lf 12819095703) (lf 14832771277) (lf 3375413) (lf 12819095703)) (node (lf 15503515811) (lf 1859683) (lf 3539313) (lf 15503515811))) (node (node (lf 1122313) (lf 12148170915) (lf 140203773485287) (lf 1122313)) (node (lf 118209782145171) (lf 140200551866551) (lf 1720444884026638398) (lf 118209782145171)) (node (lf 4362346513) (lf 1540278906820018198) (lf 3408193) (lf 4362346513)) (node (lf 127555161325704) (lf 1062977070778040484) (lf 3408255) (lf 127555161325704))) (node (node (lf 148437157003280) (lf 12148048020) (lf 1007667) (lf 148437157003280)) (node (lf 972865490711134344) (lf 1441187619047604256) (lf 3252619) (lf 972865490711134344)) (node (lf 11476967587) (lf 6107586587) (lf 3277139) (lf 11476967587)) (node (lf 11068532859376786243596) (lf 1908841) (lf 138550008840236) (lf 11068532859376786243596))) (node (node (lf 10403094675) (lf 105015911211163) (lf 2056315) (lf 10403094675)) (node (lf 8117288054694580748428) (lf 1630279) (lf 3211543) (lf 8117288054694580748428)) (node (lf 99517413499043) (lf 6376087639) (lf 3539297) (lf 99517413499043)) (node (lf 16040468655) (lf 7315742821) (lf 125356808634426) (lf 16040468655)))) (node (node (node (lf 2483101701) (lf 11879686289) (lf 139104127393965) (lf 2483101701)) (node (lf 1237015) (lf 69823216672799) (lf 1711436586065690716) (lf 1237015)) (node (lf 35736342749213) (lf 14832738445) (lf 3522869) (lf 35736342749213)) (node (lf 127005875364007) (lf 7181492323) (lf 3449251) (lf 127005875364007))) (node (node (lf 10268778629) (lf 12282388627) (lf 139654017663206) (lf 10268778629)) (node (lf 963870386419851410) (lf 140200551833759) (lf 1153061709118554334) (lf 963870386419851410)) (node (lf 88521223381137) (lf 119311441748119) (lf 3522881) (lf 88521223381137)) (node (lf 58827831894059) (lf 1892455) (lf 3539327) (lf 58827831894059))) (node (node (lf 11678236816) (lf 1396149973036711958) (lf 1666398938913718322) (lf 11678236816)) (node (lf 10404368998033204142098) (lf 106115624206496) (lf 3350935) (lf 10404368998033204142098)) (node (lf 1351717) (lf 14832853147) (lf 3490135) (lf 1351717)) (node (lf 792728653582860428) (lf 860261) (lf 1474612) (lf 792728653582860428))) (node (node (lf 1220629) (lf 855786745484361882) (lf 8389615675) (lf 1220629)) (node (lf 990879889489035404) (lf 1884359) (lf 3473689) (lf 990879889489035404)) (node (lf 12148056197) (lf 8523603999) (lf 3457381) (lf 12148056197)) (node (lf 12819226791) (lf 68726792478765) (lf 138551351017536) (lf 12819226791)))) (node (node (node (lf 11074084997) (lf 1466419) (lf 1135037413930401964) (lf 11074084997)) (node (lf 47832446984211) (lf 140200686117051) (lf 140754468946156) (lf 47832446984211)) (node (lf 4362346527) (lf 5839151123) (lf 3506487) (lf 4362346527)) (node (lf 15637733513) (lf 15772475619) (lf 3391869) (lf 15637733513))) (node (node (lf 86321394720901) (lf 169328347856932) (lf 202317522370664) (lf 86321394720901)) (node (lf 1261025489527685128) (lf 9371810785588483047582) (lf 17249067261) (lf 1261025489527685128)) (node (lf 864779649745649816) (lf 999917878962077846) (lf 3408201) (lf 864779649745649816)) (node (lf 129205167038635) (lf 13208337187768711561254) (lf 117658213859356) (lf 129205167038635))) (node (node (lf 11879456905) (lf 104465887019174) (lf 1859795) (lf 11879456905)) (node (lf 120409073885339) (lf 140750441808032) (lf 3547567) (lf 120409073885339)) (node (lf 29140078338053) (lf 8389369933) (lf 3318163) (lf 29140078338053)) (node (lf 1062946280693858444) (lf 1908965) (lf 139650057355316) (lf 1062946280693858444))) (node (node (lf 29138736029701) (lf 1126002723126591642) (lf 17114833147) (lf 29138736029701)) (node (lf 6375596055) (lf 181426532859980) (lf 3277083) (lf 6375596055)) (node (lf 125906229502117) (lf 140202699579551) (lf 3424615) (lf 125906229502117)) (node (lf 1450033) (lf 8389501005) (lf 1884262) (lf 1450033)))) (node (node (node (lf 11074183301) (lf 3557187603) (lf 8523735147) (lf 11074183301)) (node (lf 118207768879251) (lf 140200686117039) (lf 2089087) (lf 118207768879251)) (node (lf 2214830097) (lf 119861130453138) (lf 3440955) (lf 2214830097)) (node (lf 127555161342116) (lf 13134568226422340206660) (lf 3506557) (lf 127555161342116))) (node (node (lf 112711552868493) (lf 169328347742228) (lf 202317522337840) (lf 112711552868493)) (node (lf 88520954912905) (lf 1441187619047604256) (lf 141304291885248) (lf 88520954912905)) (node (lf 2885984291) (lf 6376104027) (lf 3244363) (lf 2885984291)) (node (lf 1053937981860438178) (lf 1071984270166999206) (lf 105564659515436) (lf 1053937981860438178))) (node (node (lf 1204243) (lf 11585104751532957909034) (lf 17248887001) (lf 1204243)) (node (lf 88521223397517) (lf 125907840311429) (lf 3244303) (lf 88521223397517)) (node (lf 10773348923200854310916) (lf 139103053652125) (lf 3440993) (lf 10773348923200854310916)) (node (lf 7449600047) (lf 15906726059) (lf 126456051843126) (lf 7449600047))) (node (node (lf 99516071190675) (lf 35738356244511) (lf 17114816747) (lf 99516071190675)) (node (lf 14966595743) (lf 15705260236) (lf 3260711) (lf 14966595743)) (node (lf 56628540203047) (lf 23623090268) (lf 3408241) (lf 56628540203047)) (node (lf 4362477613) (lf 68726792429613) (lf 138552827412566) (lf 4362477613))))) (node (node (node (node (lf 1335429) (lf 106114751783085) (lf 139104127639725) (lf 138553901154406)) (node (lf 99516339626117) (lf 69823216705591) (lf 1711436586065690716) (lf 99516339626117)) (node (lf 14966579351) (lf 14832738501) (lf 3391797) (lf 14966579351)) (node (lf 12282355879) (lf 6913040483) (lf 3359091) (lf 12282355879))) (node (node (lf 1677860873) (lf 12148170899) (lf 131407411994799) (lf 1677860873)) (node (lf 118209782210711) (lf 140200551866543) (lf 141304358985919) (lf 118209782210711)) (node (lf 88521357631641) (lf 1540282755446259734) (lf 3440961) (lf 88521357631641)) (node (lf 1400875) (lf 1044961022799544484) (lf 3441023) (lf 1400875))) (node (node (lf 1302673) (lf 1499191) (lf 811091) (lf 1302673)) (node (lf 972865490711117960) (lf 175926222913568) (lf 3260675) (lf 972865490711117960)) (node (lf 11476983971) (lf 14967087323) (lf 3359063) (lf 11476983971)) (node (lf 97318390292645) (lf 7047274597) (lf 139649520484396) (lf 97318390292645))) (node (node (lf 10403111059) (lf 138001528610971) (lf 8523849851) (lf 10403111059)) (node (lf 990879889489084564) (lf 6912925767) (lf 3375385) (lf 990879889489084564)) (node (lf 12148121765) (lf 8523604059) (lf 3375461) (lf 12148121765)) (node (lf 11745452199) (lf 8389501035) (lf 1572928) (lf 11745452199)))) (node (node (node (lf 2483200005) (lf 106114751766673) (lf 1135037413930598604) (lf 2483200005)) (node (lf 30238247673875) (lf 106115691405495) (lf 1711436586065690716) (lf 30238247673875)) (node (lf 2214846493) (lf 8707854109071898083468) (lf 3359031) (lf 2214846493)) (node (lf 1035927981531652258) (lf 15504023779) (lf 3187075) (lf 1035927981531652258))) (node (node (lf 10268844169) (lf 12550824099) (lf 131407344877742) (lf 10268844169)) (node (lf 1253401) (lf 9371810785588751548590) (lf 1153061709118554302) (lf 1253401)) (node (lf 106113677893785) (lf 119311441649815) (lf 3547567) (lf 106113677893785)) (node (lf 10994736874783114616866) (lf 61029808136231) (lf 1245208) (lf 10994736874783114616866))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 2056419) (lf 1187857)) (node (lf 87421711769747) (lf 140750441922736) (lf 3416479) (lf 87421711769747)) (node (lf 29140078338083) (lf 9224371956933029675162) (lf 3244381) (lf 29140078338083)) (node (lf 1062946280693907620) (lf 15638257893) (lf 125356405981236) (lf 1062946280693907620))) (node (node (lf 29138736029715) (lf 1126004372998078634) (lf 8523833451) (lf 29138736029715)) (node (lf 6375612447) (lf 180326886850628) (lf 3522841) (lf 6375612447)) (node (lf 15369412773) (lf 12913288357382577635358) (lf 3539301) (lf 15369412773)) (node (lf 16040452263) (lf 8389501029) (lf 139650862661696) (lf 16040452263)))) (node (node (node (lf 13221568645) (lf 3691421747) (lf 1135037413527748780) (lf 13221568645)) (node (lf 47832447049751) (lf 106115691372719) (lf 140754468946140) (lf 47832447049751)) (node (lf 35736342732825) (lf 1522266157846519826) (lf 3522871) (lf 35736342732825)) (node (lf 15637815461) (lf 15504007331) (lf 3416479) (lf 15637815461))) (node (node (lf 95117487743109) (lf 169328347856916) (lf 1657385143260479536) (lf 95117487743109)) (node (lf 1261025489527668744) (lf 9371806279240076607646) (lf 141304359002305) (lf 1261025489527668744)) (node (lf 864779649745617040) (lf 999917328870719638) (lf 3424585) (lf 864779649745617040)) (node (lf 102816082649251) (lf 131407143526599) (lf 139648446742556) (lf 102816082649251))) (node (node (lf 11879587985) (lf 104465887019158) (lf 1859763) (lf 11879587985)) (node (lf 981871590655615122) (lf 1613893) (lf 3383707) (lf 981871590655615122)) (node (lf 55528894341157) (lf 8389369885) (lf 3342687) (lf 55528894341157)) (node (lf 3288719403) (lf 7449976939) (lf 102266795671606) (lf 3288719403))) (node (node (lf 29139004465157) (lf 1564735) (lf 16980599019) (lf 29139004465157)) (node (lf 10805829787) (lf 1794253) (lf 3326235) (lf 10805829787)) (node (lf 125905692565637) (lf 122610177982622) (lf 3506535) (lf 125905692565637)) (node (lf 35737416622125) (lf 8389500973) (lf 2064508) (lf 35737416622125)))) (node (node (node (lf 13221666949) (lf 3959873587) (lf 8523735143) (lf 13221666949)) (node (lf 100615985504407) (lf 140200686117023) (lf 1720444884832075870) (lf 100615985504407)) (node (lf 4362346525) (lf 1761367) (lf 3522875) (lf 4362346525)) (node (lf 1044931881714614408) (lf 13134568226422340206628) (lf 3539325) (lf 1044931881714614408))) (node (node (lf 95118293049477) (lf 12148162724) (lf 202317388120112) (lf 95118293049477)) (node (lf 720660063086346376) (lf 175926223028272) (lf 3162371) (lf 720660063086346376)) (node (lf 6644080675) (lf 6241869907) (lf 3260747) (lf 6644080675)) (node (lf 1053944579064422562) (lf 1044962122311188646) (lf 1409068) (lf 1053944579064422562))) (node (node (lf 1812111379) (lf 11585104751532957909018) (lf 2097384) (lf 1812111379)) (node (lf 121506840682651) (lf 15302492357) (lf 3293455) (lf 121506840682651)) (node (lf 11611185315) (lf 138553297944780) (lf 3473761) (lf 11611185315)) (node (lf 11879702699) (lf 16040943787) (lf 138550679928886) (lf 11879702699))) (node (node (lf 99516339626131) (lf 69823350956091) (lf 17114816699) (lf 99516339626131)) (node (lf 10671579287) (lf 1679437) (lf 3309867) (lf 10671579287)) (node (lf 1324114368627269666) (lf 193520355475488) (lf 3441009) (lf 1324114368627269666)) (node (lf 3288702993) (lf 59930162339885) (lf 139652339056726) (lf 3288702993))))) (node (node (node (node (lf 1335443) (lf 12953460911) (lf 139104127590605) (lf 139653412798566)) (node (lf 702645114753925252) (lf 69823216705567) (lf 208915598884972) (lf 702645114753925252)) (node (lf 14966841503) (lf 15906480325) (lf 3424565) (lf 14966841503)) (node (lf 15503581351) (lf 7181475939) (lf 3424627) (lf 15503581351))) (node (node (lf 84122371432581) (lf 12550856883) (lf 140203773485231) (lf 84122371432581)) (node (lf 819742003801809042) (lf 140200551866527) (lf 141304358887615) (lf 819742003801809042)) (node (lf 106113677910173) (lf 122610110882003) (lf 3473729) (lf 106113677910173)) (node (lf 32438747504683) (lf 1062975421309026468) (lf 3473791) (lf 32438747504683))) (node (node (lf 1433745) (lf 34638307581975) (lf 811059) (lf 1433745)) (node (lf 1269787) (lf 141300197744817) (lf 3285391) (lf 1269787)) (node (lf 15235113123) (lf 14832853203) (lf 3408215) (lf 15235113123)) (node (lf 130303739125925) (lf 7047274597) (lf 100067638165556) (lf 130303739125925))) (node (node (lf 12013723795) (lf 102816351084699) (lf 8389615723) (lf 12013723795)) (node (lf 990879889489084556) (lf 179227241136199) (lf 3408153) (lf 990879889489084556)) (node (lf 11611185285) (lf 8523604055) (lf 3391845) (lf 11611185285)) (node (lf 12819226795) (lf 7315742765) (lf 125357211287616) (lf 12819226795)))) (node (node (node (lf 9463472261) (lf 12953460881) (lf 1135037413930598572) (lf 9463472261)) (node (lf 30238650343447) (lf 106115691405487) (lf 208915598770268) (lf 30238650343447)) (node (lf 35736342749209) (lf 1712332) (lf 3408183) (lf 35736342749209)) (node (lf 11208532105) (lf 15772459235) (lf 3219847) (lf 11208532105))) (node (node (lf 83572548509828) (lf 12550824083) (lf 139654017663150) (lf 83572548509828)) (node (lf 13745439023113) (lf 9371810785588751548574) (lf 1153061709118423230) (lf 13745439023113)) (node (lf 106113677893777) (lf 999917878962176150) (lf 3211591) (lf 106113677893777)) (node (lf 102816082665643) (lf 13208364209916567371846) (lf 125354526933016) (lf 102816082665643))) (node (node (lf 10805715085) (lf 1396149973036613654) (lf 2056403) (lf 10805715085)) (node (lf 102815008792731) (lf 140750441922720) (lf 3449251) (lf 102815008792731)) (node (lf 55528357404707) (lf 1810525) (lf 3277149) (lf 55528357404707)) (node (lf 1062946280693907596) (lf 15638257893) (lf 126455917625396) (lf 1062946280693907596))) (node (node (lf 29139004465171) (lf 1126004372998078618) (lf 8523833435) (lf 29139004465171)) (node (lf 2080595991) (lf 180324605132808) (lf 3195163) (lf 2080595991)) (node (lf 15369281669) (lf 140202699612375) (lf 3359079) (lf 15369281669)) (node (lf 16040583343) (lf 7315693645) (lf 1753174) (lf 16040583343)))) (node (node (node (lf 10000375941) (lf 3959857203) (lf 1957999) (lf 10000375941)) (node (lf 10256777031044749778962) (lf 106115691372703) (lf 139105000063196) (lf 10256777031044749778962)) (node (lf 2214830105) (lf 14698602707) (lf 3359035) (lf 2214830105)) (node (lf 15637717129) (lf 15772442787) (lf 3441021) (lf 15637717129))) (node (node (lf 95118293082253) (lf 1387137825643986964) (lf 1657385143260479536) (lf 95118293082253)) (node (lf 88520954929289) (lf 1581121) (lf 17249067201) (lf 88520954929289)) (node (lf 864779649611399312) (lf 14564384921) (lf 3457353) (lf 864779649611399312)) (node (lf 129205167055019) (lf 131407143297191) (lf 98967589650476) (lf 129205167055019))) (node (node (lf 14027071633) (lf 100617260679318) (lf 1728691) (lf 14027071633)) (node (lf 1286173) (lf 6778626117) (lf 3162383) (lf 1286173)) (node (lf 55528357404677) (lf 12839492372788972978204) (lf 3375457) (lf 55528357404677)) (node (lf 7449485359) (lf 7315742763) (lf 1490998) (lf 7449485359))) (node (node (lf 10182728842672787832836) (lf 35738356244535) (lf 16980599003) (lf 10182728842672787832836)) (node (lf 10805829783) (lf 1925325) (lf 3391773) (lf 10805829783)) (node (lf 1368103) (lf 139652943790238) (lf 3285391) (lf 1368103)) (node (lf 4362477615) (lf 7315497005) (lf 2080894) (lf 4362477615)))) (node (node (node (lf 13221798021) (lf 12282405043) (lf 7449927727) (lf 13221798021)) (node (lf 118208171548823) (lf 105015911309487) (lf 1720444884832075838) (lf 118208171548823)) (node (lf 2214797329) (lf 1540282755446358086) (lf 3350935) (lf 2214797329)) (node (lf 127554490237064) (lf 13134568226422339960868) (lf 3359103) (lf 127554490237064))) (node (node (lf 112710479093893) (lf 12148162708) (lf 1007715) (lf 112710479093893)) (node (lf 972865490711134356) (lf 175926223028256) (lf 3195139) (lf 972865490711134356)) (node (lf 2886000675) (lf 6241869851) (lf 3342667) (lf 2886000675)) (node (lf 1417261) (lf 1071984270166769830) (lf 125355869110316) (lf 1417261))) (node (node (lf 1812127763) (lf 11585104749883086422042) (lf 2097368) (lf 1812127763)) (node (lf 121506572230805) (lf 13691822212) (lf 3326223) (lf 121506572230805)) (node (lf 12148056227) (lf 121510666272924) (lf 3490145) (lf 12148056227)) (node (lf 11879702695) (lf 9224444023324234498218) (lf 139650191573046) (lf 11879702695))) (node (node (lf 86321931657349) (lf 35738356211759) (lf 16846250171) (lf 86321931657349)) (node (lf 12819095707) (lf 5167947789) (lf 3522861) (lf 12819095707)) (node (lf 11745419427) (lf 23623090208) (lf 3457393) (lf 11745419427)) (node (lf 4362477585) (lf 68726792233005) (lf 126459138850916) (lf 4362477585))))))
set_option maxRecDepth 524288 in
private def p2451551 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10f235fc495093211d423b840b05f5137e26f82e68d7707ec21e4623879a0e342cac3a507460c1c16f458f8c4602d22c5c4230771162607e80650155161e01b81ca8b0307dc1f2865e8aab132c2aa457f84120b2a2bbc1b109820bea2b0c4810699086e117822d0011086610c821b0985154e11382a30a9711f413645438d02012c067826a8a7308b4139451f842a092a27cc215049112f60d982fa82b712f426184f90a760fe40ad44f58a3e13d2021c553008500062bb8000862b162418a452d8b1e14e225fc58f097d13fe29684fe8897162c22545358b1614d228cc5950a3115062b0854a8a6f16042bf44dd8b0214da225c58708950c562a0831489b7150c18a404389ba010a262c4db0085000626280008d6b089c35d468f880a1b8a31bc2270d690f7610e86be8697088c34741e583ca18da0f4c1e907b9037e06f834a8d931074364473b8312066a328c3cf0ca112fe25f80008e7306f40e545a18052066228ec41703e1145e296851c83c3168428b405580aa0782353c20b0d4d1cde223839c8e6b028c12a45858b421612278c1b104d9130623f826c855f032c00084c109e10ab6157804905591cce01580c28e63029412a434986920d14257430b86120c2c0e7472f88a2094a396c22708fe06cc136472b88fe0f64256427182d20ea2135c27108a209aa394c3670b191c9e01b80e08e4b059c0d1472388ca1222390c09b065d1c7e0b486508d2b0954129809d0d291c760c282528e3709d404582588e330a5c14a804a8cf7083c33d471785520aac025471580d608d2389c02d00b10e3e1c783a28e230fd424743dd87ba06ea387c16f07451c360ae81b103951c2e0d881488ce70c441b1831e8b1b119425044bd8b1a12f4000437786620ccc18b83768b2719cc2c940bb84120b32008c051002202ec01747098c521642383c46b0a7f0d5424442f38a7e0bca382c4bb08bd159e2ca85668e070854126467d84ae09540f5867c8daf11fc36b4241843e09022b5c56b07391c06047808d0c411bfe24386fd8c9e10f237dc09104951be61e983a489af0b941d94205841a081402542018402135c02146f7890e15ac1cd4689822e0e022b5c6890ad513b61f6848689d3162c27444d389a613b2286c4730bed136626c804289ab143426a8521057d1bd61728385075d1b9620586e48a7714ec17946f3822a0afa378c0a106611bbe09082be8ddb0cdc22f46eb8146095a374c0a104a902de05b81988dcf101c1d1453d8302094a263c2f3098e14f2372c04103a50aee12b8253011609d405882bb0c47188c27446e383660742370c16f033e0e8c1d28307002a0b7a36fc0a104ad1a7e23582850d3e121a2b3c5670b261b761ce843f090d199e22186668db7189c15e46d98242195c24345458b42151236bc227051a09ba1a5c06306960352270c3d302de067a03bc00100ee12f42c684e08dab027402546d385060af231dc63b0a2d167e2cf85a10a051b461ca818307791b3e02a81e300951b3620e836709451b2e2328486826f0f6421781ef03d209b2099c133008a04da364c38507611b1e238825a8d8b110c25046c38c3a08ca360c1ed03c6068235fc28504951af622184888d771ad402582a1819e0a8413746b5835e1ad235cc41d08651ade25a865a8a7314e417946b5853e09b2359c21f047d1ac615282a700951abe0d882728d5b06d41364681851e1a02355c36709411aa607a826f04e61a4e07c86928d4f080c02546a585460952351c07d047d1a861a0833f06f91a7e250869d8c8e164234dc29b053a012a34cc4b908b9198e1a783808adf198c2b74697851a095234ac18500951a4e0f3804a8d230e341d0468f82c608f227bc59509ed19461c683a48a0b08ec266c505099a1942346c46507f6121a345c46b09111a262c085988d0f060411482568d0b085411b4239847215aa341c21f04791a06148804a8cff061414a825883c3078433ec0f9009513461038185034108e611c84d10a1119ee103804a8cf315ec33bc5950acd19d60af823c8ce713342ac838089c7138c277c58f09dd19c6112807b047d19be20484928cdb1404291466b844208f22b4c58b0ad119a62e484b90ba113ee2bb84fa8ccf192c15e466587a61172331c5a10af11986058850d0b42139232fc04305e613642c785388cbb094c12b81030151196e23984928cb30f3422e46578c5a0b1232ac5290abf15842af46538b2616542ac46518a460b12327c62b0af5193632385788c97127c31ec63d0b3d15ce2c585728a2b134c28a464987a60e8a323c5a10b3d191610f82548c8703f403280a68a23162c2884641843e062412983bd077e0e4c0f7842e8a9316942c585488c7f0f84249463d8b421482285c4d30a1518ee2d085908b0b16142254531806e074a26fc5310997010c26584de8c7305541194637828a063231ac4cf0b2d18ce10b82348c63074c0e78143037918be15f862d8a4618ae2ca85928c5316842b746278a4218962d0850c8c47162c29246218002010c25f858f09b1130e00084c18986130230fc39d0c3b142430dc5810ad5186610b82328c2f08541194615842a08d2295c4d30a55184e00082f30982162429d4507842a08cc267c4cf0a0d132600084cb0991184623584868a03165428244d789ae1634280460f82ca08f2306c17b083e0ec2305c1fb0579) (ReplayFast.packedGroup 6 0x192c23043c7878e0e1426b47f385ae0b64309478f88fa0a8c256478585a60b3414d87d88ee711cc25784ab03de10b41ec84928ecf0fc436bc1210f0908e61f8815504721882019c03301c115d62ba84328b270d5408e85928883045c1aa85928767066c0298210855306141548252864710fc22083b30f1e0c8a33ac3ed0ee61b022b7c19b002606822a1c20b00521c9229ec2290a790ac62b784348153062412b406580ca02a2107c1890776094c12b8103056103f6113828d04aa094c0c281810fd20824107804b0a8603f436b81ba82bf090c11f815f02d61d9a111c2230ce91fc604287f0893b11e424e47f182d6090a3f7c5e503f616f23f6c5e903f617023f5c5e703f616fa3f4c7d905951f9e2f284b90be91c26259845c8d830fb4310c385078a0e722c0c3ed08ca121420e85910c520752245c41d0e1207561c283c5076103260ff80d9091603242c0419f82460ae412d813b03aa1882054c0fd0151014e0cd8053033d0b060c483d105821b0412984550dd51d2603885ac8d830f44360818903de129c375c2e90779129e3cc8189094d1b060c482e90f6514fe232853e85830624160832d84561baa160c3d108c2192c3cc81890582067c0d086c10312129c1de832d04ae09641148227058e00241588167008a0842253c4550726094c253842e8c9706241e887b307760cb422a82568ae705bc0b0800885830f442308799031215cc196825704b21154114822704ea0eec00485e1082e129c009802903361c640f985b10bee11c42f2811d0c960b022b9c18907a21ecc1de8455072a095c1298009020607bc014804a89b705ac0af8008893b0884137446d88821272222c2e506ce15cc21f84450e91079e24082fa8293079c0f5814887d3119c1f48486871314ec26d846d0b090e1e1c383888fcb083c103871900961f8e04e82588d1b15ac346411982321ea23f0c09d01851f7e06280f701811f760c4825280df05440ac8219097e01bc11a47db82a2130a3ecc12f024e012a2c9c593091d004625b879904121a6c0b2823d04860b341118011053606340cc47d78a421bba3e9c50f0c4a18ac29082bf0f970a043e983510f951f5623383eb090d1f4e244848f08d216023e8c12105891f3e0cd81a1002600ba3e6c3ed0d9516362c6863d0ddd1d760ff858187e61602192c545064919ce3ae849e8a670e6c29982ec8a8f11a4339854709111f2e1a987bc8f930d4c1f9848e8f8f1224243830106a214ea3e2c43d0dfa1bfc2c1835106a6119c29582bd058a1e1c13f81230cbd1f0e1e684608f83041405545478c56151a1b1c36906c6197a3dfc23b046601cc10c47bb89b2131425f821900da08d239bc73704651bf637e848e87cb0f943dd47bd83ee160432f87bb88ce121a3dcc4210836197a38dc52b09a60afc38d80b28f6f0f4c0b4819a8f6b0f2435c47b387a20efa158c4a703de0ac23d8c62b091d1ebe20e864e8f2f0fb41e586fe8e131c24365441f87920b9420f87968f5b0284378833308ae12a412a4653890a194c1bd46c9878a1b22355c3d308c10c1616f8407060a125c22683a28cdb0e441d283a3080e0b7a330c6610a3d15f633686ee858714942ad857d0b4a0b0c25186ab0226048c210841b08de197c21e830106f51e7e28985110a8216943cf46558caa0dfa1bbc33306620ddc22b81070e610e863a6879b07411eae1e884608f5307fc162458f8586163c21c47a78a560af23d2c41d0e82128c3d1c46d0e7d137e1b3873f09be0b5c176444981221bec22483208f4318a41d7479f86421104355479d85c60c923cdc01f05bd1e661e8845c8f2f15d421d46278c4e147a336c66d046915d62b783ae8ae70ebc2ba85730a82169418f84410ee11e56097820f05a51e4e2c285028f23066c0cf8053005d1e3e2a085748f1b12cc25644dd89ba15723c5c38d07791e2622585968f0f0a0408982be8f0b0b0421e858f8a6e149a005c0730a0a0b14005858e846f056411b44f1845a13c23c1c22f01a209ba3c0c2150506092a3bfc1650cd51a5e113869680cf019c055418b8e32094c12a818b0da91df618883130c251dee0dc81488ef308a411580088caf195c2474777893a19342194775884e12b20b1c21f047e1a0c0b187608ee7186c2cc84868ee30d9c24e464f890e193c219476f890e18d411944f584b609741eb80cb09ea0bca3b6c4b708b902be057824c8d370b3c169820d0d350e2629d838909851dae0b9823c8ed313bc0654767844a0022145c28b051213623b2c11b07011d8e08e82be8ec301f4042800889f7102424b40f3821e03cc058428788e20dac14344f3882e0eea0ecc171048505f62388277043a0afc290862503c2191c1ee82490d8e09743af84a1093e023404781d9027e0d04065817d09f613ca3afc27d0e9518c620e849c850f0a1c250403b807618c23aec64d08691d6e23a8401092d1d663368232840b0b4c167829704091d56319827d0ea91d5e33682bc899b133431947558cda0afa299c6770a651d4e238827d0d551d4633c84348e9f11c4355474d871a0f341d1474b88e21d020f6c3b9077a07b42174749893a152418f474788e209f415e863d0e811d162af83808e8710842624741883a127a39fc36506d6197a39ec4b9096617b2275c0b509ba13aa351c2250d45138e02f80978196138c04b46e387c2)) (q (ReplayFast.packedGroup 6 0x2841bb842f88c210ae1e882ea882b0ef41df845504a607bc2534407823a1d521e0c2e9078110060c4856f0ef10d3618b834c87df089c35241d183a208ca1f1c495080a0ec61ac82fa8747019413743978bee12cc2fa434783f61f42195c1210caa0afa194c61f04650c9e0fb82bc863f1cb417d431b879e0e342b986e10f210c3608480b085bf1d6416242c984fa0afa147c3670f3d099625c866484af07fc0fb83e307de1cfa11dc2d5061907c609187a882d704b42bf414782d6051a0f3c3370d55078e1e283ed037311943d741b585ca0c7a0c1c3f5090d05fe147826e80eb01d411d414988f2125a0a3c083048502060408242826f026412b40fd82ca090a044c21d0d79014e22983348073187430c4007826e00e400380fd00a6051c2f6405381fa17a423c82230b9203fc2dd808900a60d6c24b8407029102262f4849b08f208b41cb81b904da02241ef84010293179c0a2c3c50ff103f625c8328800f00e409b80fd09360adc23c822d000e125c1ad8053072e06e41ef826d011307bc2184007845a11e415b814500a606e413682750a72033c1cb845905f203fc24d8223000e0f84200831b02fe0acc0a4814b01120adc3f585cd0da617620bfc2b70302095c36f832b011211841e187eb0dae16ba0a2c0ff08f20d6c24b83e1080e088c24d82b701121fac2ff841d079210d42c1852b057a09d429e877a81130adc2f9841d0fde172c04485bc80a703fc23c822d05f6034c1ac8273092e05140da8053082103f601c80ff01fa051c301816107a619b20a3c479045a001c2598803092612541ac814705f503f61cc82b7007211e41118137045a03f42e085cf0fda181c0aa84b31006124c20881b90982154c13a85db0eae185a07ec399007211e4111822d000e03f40c1817f0ba6171410a862102aa1b0a07ec18101f9060e1cc8479045a001c2ef817f8966200c249849508220d640a3c39707b21164255831b064e117a07ec223045a094c13a82a30ba617140fd86210f4e15b2044c3f1011100e611185d101fe170c09b8605045a00e41c1844d0722051c1cb860104da09cc31083c504ea034c2b282fb0c52191c17e80fd0bd6152c14686810c121774026841d0e82128c30687a281fb18842b6850b02aa0fc40fd86170bba0a8c304841d011100e611185d101fe170c11680fd0c0205841e983a3074a0c1c20984c1082a09d40bb81810bba00e42f581fb0db613e207ec0fd007217aa07ec1370c0a088c2e880ff0b8618842b6850b02aa08b415b86170bba060412982a30bd607ec16f8609083a022430080e789761992044c621078a1d42029c16107a60eca01cc0ff0b860b7c09b860501fa088c2ee85d1065212dc304841d0792078c0f9817f04ea1a0416480390112060c24f8579087e18a43fc83b10c0205dc0b083d300a502262d385370d7100e6002800703ce099401c80e701c20c0c389808882ff08b43f4817f036a09b40f8847f08550ca63ca86810fb1078e20e82230ba2170c16f822d086a15ec33b86210c0205841e983a507460c1c20984c104ea1a0402681e285bf0f841f8860102c219220f1c41d000a10d433985790af610fc31486470cee18343d2862105fa18040b083d305be0e920c1c22d03e6060c35687e883070a4c35c8608826f078c1ca818307a20ef41dd822d000e17d423c846108b21e6440283290966197409b8346884b12ec3cc41e3872a060c1e883bd077608b43b68461100a1094194845908fe10bc0f180470f9d10961ca81830dd50d1e1ca822d089e125c1a3835b05f606e429c83df084a09b406782b283a31424267861b0b2e1b7207fc0ff0e1a06c407f81d1045a1ad4067826b04e601540f3830901cd10be23f847d085d078e0f1842e83a306c407f815d03a103fe0028481008203fc2bb458b8306162a35ac6a70e19072610a86fa81ff06c40028481045a010401b82fb0d021ac41cb853908fe03fc35a82b3029207bc0e483de8a0b01c408a85048da708543ac86d2900b0cdc1744803896611cc400c4930612125235ec28504911abe280862b0d7a08d211fc221047d01d603a82188903034c240821b0d5d152e149854a8fff0bac19a453988fe14e23fec1af03951fc624087bd81a609ba260c3db09811c8618c87208ef7180c14185d88d471a8c111870b8fe20022354c27504ee12bc23e85e08b1708b41ca815d0e1513ce0bb84f2819311ac06444d787a2135a20ac3970b15103e20782f708290b0e1b382c2860b07fc3de42e1860a0b82336c0050cd91a6e25b869a8aef08b42bb45a1841616822c5c22d0ef5138602286a887270e4c2c541e788fe079a0efc02b09c2068c0ef818c8f6306cc139430d85ca0c3226ac355091d0c361e482ec838f135427c40dd8c6a123a00fc3f50f61000e01a8003003e004c0e281c704de016418680dd01a90a3e1478273028606ea3fdc1890d7d1e2e146822704a516860b385a08d7f0f3c3c544df879611941f684850ca6165c2cc859b06d614d429b855f08660e0420d8421023e137a268c6bf0b7900be2688185040e00bc009819a8ff30fc431086790d711fde1f6864e87430e341dc81ed05ee0f641d0402f808e00bc26847f58e321cc4025429f844e061414f82528c4305541f886208fb30b3416782070fb111161e4841d08891a7634e874a8c970e540c183ba89af) (ReplayFast.packedGroup 6 0x5d61e7871e814b029402541498c4a191c127849f02ee105c3d940758a56142c15e82bf03fe07dc03a4135805a0312099c1650101042e3128647011213cc24f40e789360adc07340dd8506177206cc5490d8903562f0821f08f2127413686b300c61a0c00d81d88137087c30740018002179204ac4790929019610c83150b090006000800d0b5a17d403282830bae09f42f0822704ea12ec33282530be21e640bb83ed091617ca032c4650dde1634290852306ca191c280862b093e1b2c39183d5060214ec3df814b07c211943a083ed0be61d342f8400782ee008c0ce4001801a00042d8800701ba1782003c5b1026616b423c800704ea0a0c2eb822704de0254278863704aa019405180a50012012c06a86a7005200d402c82f5061d025623c822704de031c1368071024216f43f783470a0a148c0aa84f70be2036414f853d069e1d6c0dd40078b6201c43b185230a02001c2d887630a46140429086470582026c11a40078c2a175a000c001000e09d4141827d0bae06942f0400781ae00342d68121000e178423882c90a42191c3a7875f093e17bc2f9841702fa135c2eb4007801a16b409086ef000e17bc1b38654800f00342d686ef0a52157c29385370a4614042908647000211e404b800703e6025424b840505f6034c18b856106c20dc4362871501a6176c07480370269025607f847906b2025427d85d0800f11e4090838102ea0d3c2f8849707961b8a000c00d0b5a048424185bd068e14a42af800104ea0a0c13e85d70bc2089c23c826d000e0a7c0dd84c10cc60522000c00d0b5a16f41a385210c8e1fbc06b8121000217842388747093e105c085817d0bad042e1a385210c8e1d3c2f784d70be5000600685bd0fde00042eb85ad068e148431287810242002c04682150df617bc294855f0a46140430b814d02aa130c2f8854d08f2035c241837f07020d841b2834f06ae1d6c17e82fb01a60d32000c479001a16b411382a1053e012c02685bd068e148432387ef0242002c00082bb0afa062404dc4430e8217ca000c5bd068e148c28085210c8e0484036800104621b141b5809a8003191c2de87ef0466052c0a6810b098600042f9841d0e821b3421f846f07120fdc2c741a588f2025c113826f01a60c7a0c9c3d10e75042e1e88189076503763a48406813707ec30585230a0208cc10c87430ccd025e1ad840b092d02561ad835905f612f420281ce812718e41fd80dc80ef1e1c04a8369064a1482006c00d0bed01be1e886d0800b0014037407582160102037c3d303bd010626c84c500de01d2006c00d028e172a006c5e506ee175c14180410bea02b410a861f00ee17bc39485ab0a16145430a8233049200343c0407780820cdc3824041866217941418377028e172c02087ab0be6107403b87630a421894323878109461b3404583610bde10bc199407786ee0cc402087ab0be6051c30385b10f5617cc2e585e506620ddc23086ab078617c43fc85bd0136025a020c5e5028e172c14183370bde0d9c1d8808b012601042d8811d0caa1d8a020c3370bde20142f281470b96085414184450be60e842f883cb00ee01042f0875305ba16ac0ac852b0a16145c21540418906001c02040778bca0a0c2de87ef02aa141c1614041808201dc0044097842a0c7414180ad012d027e1e583f10d75025e15685e108e2025c28185210c660b2415e806b021207cc06280bf0326022c04f851f0a1e144428c85a504b6127c0d2851c8137026c07f800902ce16ba0bac3d3081205a40ba82e1075101de03f8076812f11c410a82830c4a0784323878104ba0a1c250805f0682025a215c4710592173c30c4147844619c40a3800880ef059c015803d004201dc2dd42dd8c32167c3a9407780ee0b7410186e486630ddc2eb409b8632026c230842b066116be355802b00fe00f43ef80c5004204ac02582030b5e0b72324c2030ff918f610c814d0465003609c80930019187e08e83550c3d0ec6147851e85671d8c31e874a83b3050c004408381060762020c47900f208bc068878304e606cc0d782b301c2039402083b089f708bc06887b105f505d623c84fb06b20d6c01e81750d1e0bea30fc62f0e4501a61178068856703e415945db81a6176a2ddc03d0b751836141827d0ba901a618c806886ef17dc30687ab0c1a0ddc30dc61b0bdd0ca6221843f0651179e06785e68c3b0d54357460d8c1a17da0aec15d0d4e066230dc4450be5183620a85f3066e181e22285ee8c0b00ac0044125830a066203bc5eb0249003600680768bff05dc1e345e9805601fc2f44125824a012a2f5c02d025602f22f4c0bd0903049424045e7824a03822b9c3590ae5177e06887270095176e1ac80e480eb01d411945d1807a00222e7c19f057917261ad803f01d5170e23c8492882b062440283d108290e861e683a08b8301e403f800885b70b6c01045bb81d600841ad82dc80d3034403445af8816074a2bbc01d074915ce1ad82fa8adb06243f241a183121f940d0456b8ad6121a2a9c02b018914e60c482588a1300b406144a7826204a4025409f817e031404f802d00950c9e13f8326890304ac025442988e61e321e0c4290781116602587170e61114e38b8694889f1afc40287c2886b1eb422f402780fe009c062419f8226067a218c3cf0dc1030601587330182015400d819886ef))) (q (q (ReplayFast.packedGroup 6 0x19d2053c121040606143db81990be2008c276871b0b390226115873480c711f411382a3053e03cc07f87f108b21e0c0598008805305941204007808601ac2fa800b037e02b42eb80290bde0244031874900e601b410a85b1000e178423582770392143c28985010a32150430b825b04ba04ec044810f02f20aba044c27702b5001e09080ff08fa17bc0318091054209d43c1800902ce00f432480890096033c13580e901c206cc1a780fb096210b41e8800702f9022601e81670bea082c298858704ae02cc1f081b3060e034c20680e907a60d3c003859d091d00a62eb804300d617d400581bf00c600a42f0827700d304840ad4029824202b403585d700c61d242d8821500e603fc06480a704ea0a9415386ef0542071c02585210a46022c0bb804d0416189428080690112185c00485f3029600a41e8819c814f03fc23e87830012059c01e8649014e042c22d854300960dcc06784b104d609bc07481b308aa115c1a7842d066a0edc2b786e103e6092c2f840a78c86029c07b80e0821703fc23e87830012059c01e8649050602cc0258373019e0cbc22b826e816700f40b380b2819302b403580630e9216c40368073063a126c06486ef0542071c2918529011e1404315855f0c2e0f9409c84bf098615443e384690215032607f847d04ea1aa43c1836f06e600240b3803d0c92012c059c20b0a62095c2c383070979018e0af85ca808717d400581bf015a018c05980c90bde048402185e101e711f411382a307460fba021c04302b503260058063037e048406485e1044e0a8c14f83ef0e6214f4025808b014600242a183d30be202c427385010c56094c11a40c982b609ec0a440b38bea002c03185d70c2a133c2cb85250242054c15f40638936172c3bf85e10166175c0b185b106aa018c08a827504f6191404580b109ce13a427b862b0a4a032206cc3ed0be1032606482c4816709dc10e80d90bde02cc37d40d9843a09dc235831d02420cac15f85210a4a14a40f084e90abe097412d80b501e60e04350836d06a605ec2a881ab0a59032e10b85910b3a0784295850b058a08cc0ff84d90f7613bc09e813b0b0a097c18880ca808709e413d821708d618cc0a684cd0a06133c0ff81e10b2e010c1f2848709fa1d74188833f01b2097c0a081ac829318cc0a684cd099e0d4c1a8814882b7085c23582bf0a42148c0f085010c56096c12e86330c321a2c243813b07ae017419f807302b505e61a183410641058613b80638e0e18b43b1401f87da1102005c5bd001612cc031400b801616c42de85f506aa007a0a6c68b0c6a18ca031c66500c617c209fc1610335023618484128017023400586a308e612cc0bc85e10cca16f425987990be2172c2f9803982aa00e4310400b8b7a002c06b83f5068e0f9c1fb85290abe0532031c063068d002e2fa808d001617c415b87ef03c61b642e5846b027e1782005c2b703e2002c2e541f187a6087c0b682a904820ecc0c08760829b04841bf83810676131c2a78356811b02342de40b38c4a1f5a046c5d7011a1a8c2e5814d016617c20a6c4b30cc902360a686a3011a171a0f1c3fb068e07ec29186d90a02110c31c408d8bba16e4005c121068e0fd40fd85230cae1b64005850106a60d4422184670a7608d4036808c829b05342de41538fa207c43e5414d8d4605342fa40b382aa185c2678525068d001e10a852b0a16134c28a82c50c2e02cc12681f30296001a0a6c1e302420afc29086250a4614042e5851f0c2e054c047814d03f207d4156401f803e0d1a0f1c5cb04fe054a0c1c46b0305054e09087d10a46140431586170c2a1f540a6815300da130c26487c708d2078c30983530cad09fe140827f03f21f2c31a8617029a0ab630b81530f750a8631382be851f05643ed4287868a1dca141c31706de0cba12bc02902ce0082129c44309d9092e1f6865682f30a8c0bc4249842a085c2ea40d988d6036209fc47d054604fa107c2a304a5007e00f852283b318bc243417d8ac60e020bdc37f004a15541b64179895a12541a4880109260f6417d41498b2e0c1209fc7830a7a1c2a085c36d06fd037623f80dc81b3085c3c98632811b18f426140898492092c0bd81790e01014e048836700a5018e2938537013d014e14786fb01b2112200dc0630036014c0b6866b0bc202242f986510c46007412140898d460acc2d840538036076424d82b705060a1c2f084710be2048412b85f3041e175c02982e30d4616c410e83cb08e21bcc2908525065618940f086470a6a0d9404483dd0d8e127c176808d027e106c3f94053824205f41e884710de61484195814902160d840458052841f1e641e8821f09ae19041da820e84af0f2c20e87410b52169c2af853706fe1ed412b843a850f0adc3bf85f10b7a0f2c3f787668507076405683390f56186a06ec3db04e5006e00d80dc80c7126c031401b8936006c031c2b70002172a00dc48300c6006a0f1c3ff07d60bca073c15503c5037607380dc84fb0e2c1d7424f83fe1e5a118c37f09ba0bc20f1c3fb0d1903762f885f509360adc21281e30be5006e00d80dc83b316b424d82b7001903561fc839a80c709d413e80d4803709d4306849d044211e4335823f04da006c03181d8843315dc2ca41df882a1eaa001c2f5000500160b780048007011400141cf86a2151a0d2c38d0861) (ReplayFast.packedGroup 6 0x4a404d809d017a01ac3f087e50322082410f821308aa020c3bc801d074a02242e9860304721712044c21f0fca05dc10481f3010602242e685b7083a0f1436483f1056102263f2819102ee08241138083083a03542f184710112168c19b87710bf1022631582270d32022206ac083083a07542b886770c4216f204dc22b04521812041c2530326094c041802d032e09340c540898c02178c0c185be8107071c0d0408188fa01e43c186b1054a0a9c09585de80a303fc0284061840e129a027c177048e1e740d6401787f6005a01dc1f7083d00c60c4878a803f08241e98169039a066c0dd81e4802f055407940118e321c743fa40078cca01842f2801f000e1784027803a800f005c03085e50be20044003401780c2179400f86a3002d001e0fa83c5000e16f41f8803103e60b3413a86b90c9a1d2a018c47103ea107400385bd0d4616c41e283f1086e15e42c1857b0c8e13fc33b81c10386042c0d481a700621cfc3184011803e17d43518007029608f422884950022124a00fc5f1000e16f41f8801f0bee11940fa83c50f5d007e03085e5003e02242f0401f800e16f403085e50eda0f0c0e285f107e2060c32786ff0b22165c0eb81f303fa15142b481f50d820e1420c8157029e0e6c16b80810bde1bb42d6801f0f0a16c2040c38501aa0d8c0da4061803617dc02ac00b035d013e00385f508f2170c06e84948077088416682cf0cf6138407a847f04d619ac111813c802f17dc00385f50a1a054c35b80119002104417c835e800f001c1f080110bee196c2fa866501b1004600383e1069603f403d8761002217d406c81730ed6115411283a7003a021a008c01b0bca0d2c07e87610b6201ec2d6800707c21dfc2f08499092611d423b834f08a20bec11e8171022e098c00485d700c2081401d820d0cf9001e00385f70036179410480070bee006c2f28017059a0b4c0b2804e800f001c2f2809b0021001e3bf85e1002e196c2fa846b00aa175c13b80070b5a04cc08081d880ab1dfc2f080170cb617d423580550cca13b42f840558b36157c0b1404f83a60734027869280770bdc166829500761c6200bc0810bea051c2d6840b080a0bec23b8495068a0d2c00b80830011005e1a580690b62045c24a834f0efe17840b886830486175c00b82630bee12bc02a800b0bc9015634d829b00aa1ce2131c2850702155c323874b03e9020633285f1010217941a58083001205c434185d704c600442fb42638efe178423587cd050a1644323874103e9020e112860e810302cc3bf85e108d6121c2cd855f0906001c0b285ad0102020a0b1c163010700a42d8407b8106002403d80fc835f051c2d64101823a16c202bc6a7054e12c4080826e80a31704156400384d206bc25e82630096015c028800300420c1c0e942ad81fe039407580d10ba1054e23981528543157c1be429989061434150801b02da0f4c00082988553096c0c4832d05d10a8623b8475089a0bec1e986e6853319a433241ed896607d209cc46b0271050625b81ec811312dc0a04047808e0222000c7090d3202cc0004137896e0a6416840b7894e061405b867e826b08ac09b4131826204d2054c21f0151083e113820e852f0f2412bc3f5037104160f8880504ad031606280bd020a050e19b80aa828319ac149814108fa050a0e2c46308d6178433582930282050e16684ad028607140f44291858e1f8c33d42878daa17a2141c02505e109fe0df840e84fb19ec165427982f607241d241ed88b607b2052c0a50be5018e03185f284e3192c2f941df83be17ca054c0a90be5097e3ee85f284b71fec2f94193832617ca037c06f0be500161d5800484af0e842f942538ada17ca126c4010be5092e29c85f28483113c2f9417582ea17ca0d0c1a10be506960d285f2846f1eac2f94235863617ca10ec58b0be5086631185f283db07b42f9420b8d2217ca0fcc7b30be507d63cc85f283e31f0c2f9418b831617ca0f2c74d0be5078e1c985f2830f061c2f941dd884617ca0e8c3950be506260c485f283930f342f941c787a217ca0ddc3ab03c906ce1d5842c831b0eac0c641ad877e17ca0d5c3bb0be505fe1de85f282fb0ee42f9417b871a17ca0bcc3ab05d5057632c85f282b701cc11b4153896a1252014c11d005102e625380b90cfd04fe0c0813e829311a41a884848027004c02c41418442152a06fc243047a115410c40dd844208fc335829101be03740bf413d838a07740dd413b85a60b3c14b867a8133026411585eb08a504e612e863b090d048625c8097001904561aa871081ab0c4c188877d0fe60352087c47b0ee9042e1fe81c305fe0e7a079c1d10652111c2b54001800217b2074c7890919032e20c827c81930f4c13840b3803617da053c18102b902960c383c08113129c006400b800e02240054097896611cc24a4089896611cc3cc880309261254202828705f501a604b83e30925018e1e881890fba11541de404d88060e3a021c451096100a61aa8380800f17d4021800700d602b400580290b961d24039806d015a002c01485cb0b62018c2f081bf00d204842f0804d0bde11ac056827904f6032c27685f106721aaa026c46b001606fc090815b04ea09e413d853d011200240b380a7009a1164052804b08ae09641b981890ffd01360b3804d0416150c26c819307a612fc2f985f102a2)) (q (ReplayFast.packedGroup 6 0x9dc07985d702b205440ef80b3008d000e00d85f7009217d413a805703b612c41b0805106a20d4c1aa85b1000600342f0846b04f609dc127865f0bae10640ef4003809217d41a9835103b609d400d85f700061784235827b04ee093c32f85d70832097a028c48f0dfa166c15c82a080070d3c1aa85b10f7a020407f826f0b8200241368051019e036c001405783e61e5c37e846308d60d542f085b1001a015a037c01b0bee00cc2d685f10092105c033c5f1079617d406c84330c9e15ec21f846b0cee18ac2f086dd0736035404080ff02960b5400485c1005603a2024c275003617dc23984b3085212bc034841706c216c408e845d0dda0f0c2f7837f0aae18a437a81f48067006c00585f6804f11ac2908591057a122430883510eb9006607585b0801f17bc04885d6801b08bc1168009001a01fc1178227001e00ac062400f801a08bc113800f008a01fc2f58143004d003e006800f00fe154a007c019045a0254228807f001a01bc01984b10306040c25b80dd045e0884113821308aa116c19b8805001e0124033808d01d5019e22a870e8093172c03f802b017a022c05585890092038c0b881b3069e05fc0bb81a3029608cc28186250e06177404985d8801f003403f822708a2003c03380bc8033114403f800d00de00cc06e8095020612dc116822705ee0be407380c306ba012c0b8818d019e038c00780190fbe116c0ce410380fe00340378033045e089c22884af005602f437687c081bb01bc006807f08a203742e484b305f6124c39580338d6209840194095807a01fc00680e104ce179c0d4816502a500362408105025a179411085cb001a04240fd821305be05542f8400d844e0254006807f005605bc01f816f030200140f2403f807e0b6a04ac00d0ae6048404a400d890211540068103030e071c0d54103890204ac08185f70d62043c2598481036e0034228845507be089c002827f020b00f40b281a08207126c037400d890204b4213800c81cf109c09140e5888a17ea033c58904e609ac081806680df01bc2fb801b0fce1bb430381f4819b05cc169406f8bee006c232811b066e20142f285ef06ce111408285f101b20f2c3298777069e0d5420b85b1025a00440e3806f03f205f42e081870706051c2e580e702e605ac030805101ca0ad40668130823717dc08d810503ce181a08dc5f101b21f342cc8537020208da074c03d004101c607480710ab1032e12d82e9063a011c08d40b385ca0e141e283ed0c2211ac04e859105ae18a42c280cb0ef902b60f5818c810f05ec0f8815d028204640f2408588ca04ca03dc46b03b204e43b480fc80e301c430e401d800e00740a7807b0b5900760af80ad010e058c00e80850be2063c22a86f8810b057c0568087010a16c41cc80b3056e1f9c06c84408167179400580b2815b08940c84087815a057c043814f0ec102ce05985e482d705ac2de4015802a16f2030c0610b79020e04185bc80af015c2de405180a216f2001c0030b79020604085bc80f701ec2de41ad837e1fba0d4c6a70b79069e10e85bc811b06fc04640c9819216f2053c0a70b79068632485bc809b01342de406980d216f207fc0ff0b79065e2d085bc832b150c2de40bb817616f20c8c60f0b79063e3b585bc831715fc2de4185861616f20c1c1bf03d100de01b85bc806b00d42de4181837e104a0bcc4050b7900f601e85bc82eb06c42de4173841216f20b8c1bf042105a620585bc82cf074c2de416582ce16f20b1c1710b79055e0f781b2825304a42de4153839616f204dc0070b95025e04d8096829f0d2c2de413d87da164a09dc43d03ae10ca09bc23f0bc104ce1fa876e826307440044129853219ba092c1690b79048e23e86b10961046e1548189046904661ec817c802b0f4c104817502d2068c00a8218803f007c2de4117882e05ec0e4817c821b0fa432f410b8b120382080c3c50d71029614280a481fb044c09184d881f31bb43034001838e000207ac4b903e903a61aa868880eb046c08682008083142c295807502320c9c140804081bb176c03f821a8187077425840c1804a1c0205cc1c9041502de05b825d067e0d0c07440b78a3607842258591067a1232052c69d030502860c48047063a114c38b845504b2029436a40438e2e010c22940478bde0cdc2f780a10d0e02dc004802b018602e406080f9030a06240258179086a011a05cc0a10dd2092c22b81790de102de2f7832d03120c640bc83370de102761e2838507da11ac37b4089813e19e4310408384060492030c02b0e49004603080a10cfe0044253833701850186030809d016e02e4041867b026e022205bc08308be12dc04440118022063c016871904b10186008867f094e018404180898bde11142fb4061896e04dc0ca845c8023004409d8061016d004625b80dd01ea05dc0c0818501fa022425380110202020c15b810b0e7a170435586090b6a180c1aa83ed091e164431483c68217037407a81770302061407e8089094e004408084450105040604185c1096e12e435585b30bfa17ec2fc83550b0100460508509002103f625381310daa02fa07ac291033200b438c80890d29037606e8719058e00b422d81a281bb02e406e809d04f90376044825481ab17c42d885f507da135204dc34506e9022604d8089033202dc12882ca81131f940c8876d0cf6) (q (ReplayFast.packedGroup 6 0x262f8801909be0d4c1a883cb00120c74007842108360bcc296852f05ce005c14584cb0222023c3304017804a047c2758282801f17c41e5821507da0064232877708660de42bc85830c8e142c269849f02b61a1405880b5051205440604009848a006400785ef00a6013c13a84e500b90006003801d0b96000400485f480270a7c34b818b01ee0112004c019000a001c25c80bb019a09d408484d1069e0e042ab855d0c8e14dc3a087b508c618fa001c019000611942418007003600142f8817300220fb400b81c70bae01841e58013001214fc1aa864f0f2e166c21080750e89004e0e385e10d3e0d9c2f7833700450026024818b02e6069c3408009008e004a011c4650bc21a7c3278361082e1c841388008802f000c005c5f107da00641e281b88007002c00181f48017006400180f8800f00b400b80050be20f2c00380230bae00bc0158237038e002c054818906720b1c05184db033500ae00c84650be20fc43d740238be200b41e5801700320fc401180350b5a137c1aa835106a600ac232869f0dfe193c1b581fd0f7100d60a38016804700b400b80190046029408a802a805b00b400bc5f1006a172c1e58016806b00642e585f1028a000600085f4805b000c003402b8bc204dc01a866a804700642cc85370be20fc40804019803200b41aa85f10046001415b802707da123c22e85990b360f0c29b855f0eca0dec09d86fd070203b41004019804600742fa8023000a00b42e580010056143400c816902f2134402c8345007d00b60028023004e05cc016403980aa0112017c0110bad008e01180050053009c0fa4023804600a4002402d859a0b4c028802e804717c400285cb004e008c01c85e08047008c016803b007a0b3c16680fb0d9d00a60138006803314340144013806e006402b804300820d740c2801302ea002201dc02d00750116028804a806b011426d40298052124a009c03506120c0c009816680bb0c3416540338b3a165c28585690e6d00be019802f0095016e0e481190171013e323854501220d9c0278321082e11b2027c5450c4a02441b38053009e1c0a01fc03f02ae00f202cc0d706bd015e07085b080ab049c2d84037806e16c2028c12f0b61012609685b0808f01e42d8404580fa16c2021c0d30b61010606885b0807f12ac2fb403d895e17da01dc4ad0bed00ce14e85f6805f0a6c2fb402d852617da015c4b50bed00a625985f6804f12dc2fb402388fa17da010c1c9010d0036008802e8017087c12f400380061f9a002c5e50007008400e85cb003617dc001800b024a0f4c2d6866503ce0e5c2f780230b62003417281cf000a16541c18391007600242e0805b010202642f082490bae11ac13b8077004e078403d83f309e900161e98125000a00ac0ca8083050d00360f381250482003410c818700fe00f42f484810215008e092859300520f842ad81e5019214d411d40218036000c01083970cc900861fa82b7035a006c2fb8003001616b43558805004215ec21e84390792045a010c003003617dc00585ad0d560fd440281e70bde14043158611090e178401085d704b6083c1f783c905ca05dc04583228043000c00d85f70906002c2d686ab07ea164c2d881470b9620141e982b7035a185c3e2861502960f24035821903c60794015803f0301000e00d85f70be2000c01085cb013612cc04f857b0c561a8c06a40218be2008404480028043006c2fb81ed000617c42fa802102aa0fc404f83cb0ace15ea010c01b0bee01542e5400d8312028409a8045005a065c0538008800717c41e580330b5a17c400d85f70006105c00685f5072e11cc03485b100420f84248834f023a07d437683850bde0e0417287a10aad008620b85f103ea1bb41c2857505ca17ba006c003082e006c2fb80330b5a120c0334003801a006c2fb80330b5a000c2fa8473085212ac08386ed012d000e006801d0b96006c2fb80330b5a17c406c805700061e3c0fa80470bc20274235821705b219d40a880b2800717c4241801d0b96036400180330b5a175c10a80f30f8a052c0ac815103ee008401185e108d6184409c81d90b3a03f428584bf00ba1852011c01b0bee11f407f80430959008602085f0801b000c00e85cb003617dc01985ad0be20e5c25980d900ce015c00684a90042175c01180f30f8a052c0ac815103ee010c02485e101fe01062d880d500821672024c21508d604e40b081d9068203c41bc807b00ba0532021c01b0bee010c015802d00121ac402d85e1097e11ac07e81d88087068c0cc80ad038d008615180430556178401680a7042e04e409e80c70b621704095803700b2038c181830e801b16b400e85cb001a006c2fb839700ae12c41b080230bae011c29e831d05d204f403185b1070a0b942e0853301320b54004802b007a0594010402380360e5c3e281f703fe008c28787d30c56044c0a487c90219008e00e85cb00360e5c079815102b2052c10a85ad0a3e13e404581770336066422d81c700460eb402485e10462042408e80bf0b6203fc2e04049870a11ac09c8161016602dc07784e2801b006c2fb839708c611f425284ed0dfe17842c8859d042e04e431281e10c52142c00685d70a3e185c0ec805f02b2067a006c1df008e17fc3974003803a172c01985ad0be2006c2fb80490bea036403783cb00ce000c23e85e1042e) (ReplayFast.packedGroup 4 0x14000800b001e0092000c009000e000c000802f0019000614b8000801b006c0728000800f001c0088002800f000400180150026006c0724003800600041e48007005e17d2003c2570001000e2d680150bea005c2e58071001e001c0b98033001a008c00c8039037a062c0018152802f005400985f4802b12e4018401380020f24232841d0c9e0f8400f4009804e004a000c00501ea002400081c7006900060028015038e00ac0fa8461100a050401082f70f36000200ac005005200542e58005038e00ac2eb85f50b5a08541fa80850d96052c2c8859d0b2e007401080170c4a142c29a82d505c600b430a82ef02ee02ba00ac015000900d600580248003016c000402180420002019c1250001005600a8000806304a4000401f803e0002017c265000100b60d28000805705ec000402581be0002011c13f0001007613c80008037079c0004019809a000200bc5950001004e3328000801f0f4c000400b82da0002004c0cb0001001e1468012800700dc38c40018002001400385f102e600742e583ed0006175c1e5800b0062064c2f0814b00661842001c019000e007400180050002172c2d685f107da05cc23283cb0016071c26f835106a60024039806d070e1fdc20d853b051e0e742b2804f00c9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451551 : (runProg 6 (evenMask 217) (s2451551,get4 s2451551 0) p2451551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h42 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u124 := (R (R (R Z4137 u42 42) u60 60) u106 106)
  have good : Claims4 f s2451551 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1203 u20 20),Z2784,Z4156⟩,⟨Z478,Z1559,(R u121 Z3150 121),Z478⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),Z3545,(R u71 Z746 71)⟩,⟨(R u84 Z945 84),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3830,(R u84 Z945 84)⟩⟩,⟨⟨Z87,(R u121 Z1268 121),(R u56 Z2815 56),Z87⟩,⟨Z529,Z1591,(R (R Z3234 u59 59) u64 64),Z529⟩,⟨(R u48 Z777 48),(R (R Z2193 u44 44) u59 59),Z3614,(R u48 Z777 48)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2588 u122 122),Z3881,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨Z293,(R (R Z1338 u92 92) u122 122),(R u57 Z2924 57),Z293⟩,⟨(R Z596 u92 92),(R (R Z1630 u30 30) u64 64),Z3321,(R Z596 u92 92)⟩,⟨(R u1 Z830 1),(R u37 Z2291 37),Z3701,(R u1 Z830 1)⟩,⟨(R Z1098 u30 30),(R Z2646 u123 123),Z4012,(R Z1098 u30 30)⟩⟩,⟨⟨(R u65 Z415 65),Z1485,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u65 Z415 65)⟩,⟨(R Z699 u94 94),(R (R (R Z1762 u97 97) u100 100) u106 106),Z3412,(R Z699 u94 94)⟩,⟨(R u84 Z894 84),Z2382,Z3763,(R u84 Z894 84)⟩,⟨(R u71 Z1163 71),Z2753,(R (R Z4056 u42 42) u106 106),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u84 Z1219 84),Z2797,Z4167⟩,⟨(R Z490 u106 106),Z1571,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z490 u106 106)⟩,⟨Z758,(R u101 Z1939 101),Z3568,Z758⟩,⟨(R u84 Z952 84),(R u57 Z2497 57),Z3854,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1276 121),Z2850,(R u84 Z179 84)⟩,⟨(R Z541 u67 67),Z1597,Z3247,(R Z541 u67 67)⟩,⟨Z790,Z2198,Z3618,Z790⟩,⟨Z1032,(R Z2593 u122 122),Z3885,Z1032⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1363 u28 28) u59 59),(R u57 Z2928 57),(R u71 Z330 71)⟩,⟨Z609,Z1642,Z3327,Z609⟩,⟨Z859,(R u101 Z2310 101),Z3719,Z859⟩,⟨Z1121,(R u56 (R u36 Z2653 36) 56),Z4019,Z1121⟩⟩,⟨⟨Z436,Z1493,(R u57 Z3111 57),Z436⟩,⟨(R Z703 u94 94),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3434,(R Z703 u94 94)⟩,⟨(R u84 Z903 84),(R u48 Z2389 48),Z3778,(R u84 Z903 84)⟩,⟨(R u71 Z1171 71),Z2758,Z4074,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1232 u120 120),(R Z2802 u120 120),(R u65 Z63 65)⟩,⟨Z503,Z1582,(R Z3205 u122 122),Z503⟩,⟨(R u48 Z765 48),(R u57 Z2076 57),Z3575,(R u48 Z765 48)⟩,⟨(R u84 Z1003 84),(R u121 Z2523 121),Z3873,(R u84 Z1003 84)⟩⟩,⟨⟨Z261,Z1296,(R (R Z2857 u103 103) u120 120),Z261⟩,⟨(R (R Z569 u28 28) u44 44),Z1603,(R Z3263 u123 123),(R (R Z569 u28 28) u44 44)⟩,⟨Z801,(R Z2220 u123 123),Z3651,Z801⟩,⟨Z1054,(R Z2616 u59 59),(R (R Z3971 u42 42) u106 106),Z1054⟩⟩,⟨⟨(R u71 Z365 71),Z1378,(R u121 Z2941 121),(R u71 Z365 71)⟩,⟨Z631,(R Z1657 u92 92),Z3335,Z631⟩,⟨Z873,(R u48 Z2332 48),Z3752,Z873⟩,⟨(R Z1127 u94 94),(R u124 (R u84 Z2682 84) 124),Z4032,(R Z1127 u94 94)⟩⟩,⟨⟨Z452,(R Z1497 u94 94),(R u57 Z3118 57),Z452⟩,⟨(R u7 Z720 7),(R (R (R u36 Z1843 36) u40 40) u44 44),Z3445,(R u7 Z720 7)⟩,⟨Z907,Z2421,Z3786,Z907⟩,⟨Z1177,(R u56 Z2766 56),(R (R Z4134 u42 42) u106 106),Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1244 57),(R u56 Z2807 56),(R u65 Z67 65)⟩,⟨Z522,Z1586,(R (R Z3210 u94 94) u122 122),Z522⟩,⟨Z772,(R u121 Z2106 121),Z3591,Z772⟩,⟨(R (R u84 Z1017 84) u92 92),Z2541,Z3877,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z288,(R (R Z1313 u30 30) u58 58),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z288⟩,⟨Z579,Z1614,(R u124 Z3303 124),Z579⟩,⟨(R u1 Z814 1),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3663,(R u1 Z814 1)⟩,⟨Z1067,(R Z2641 u123 123),Z4000,Z1067⟩⟩,⟨⟨Z386,(R (R Z1392 u92 92) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123),Z386⟩,⟨(R Z675 u30 30),(R u36 Z1728 36),Z3384,(R Z675 u30 30)⟩,⟨Z884,Z2365,Z3759,Z884⟩,⟨(R u7 Z1148 7),(R u101 Z2729 101),Z4044,(R u7 Z1148 7)⟩⟩,⟨⟨Z467,Z1555,(R u121 Z3138 121),Z467⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),Z3488,(R u71 Z739 71)⟩,⟨Z932,(R u48 Z2439 48),Z3826,Z932⟩,⟨Z1196,Z2770,Z4141,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1209 84),Z2786,Z4157⟩,⟨Z480,Z1560,Z3158,Z480⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),Z3563,(R u71 Z748 71)⟩,⟨(R u84 Z947 84),Z2488,Z3832,(R u84 Z947 84)⟩⟩,⟨⟨Z141,(R u121 Z1270 121),Z2843,Z141⟩,⟨Z535,Z1592,(R (R Z3236 u59 59) u64 64),Z535⟩,⟨(R u48 Z778 48),(R (R Z2194 u44 44) u59 59),Z3615,(R u48 Z778 48)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2589 u122 122),Z3882,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2925 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z597 u92 92),(R (R Z1631 u28 28) u64 64),Z3322,(R Z597 u92 92)⟩,⟨(R u65 Z843 65),(R u37 Z2294 37),Z3703,(R u65 Z843 65)⟩,⟨(R Z1102 u30 30),Z2647,Z4015,(R Z1102 u30 30)⟩⟩,⟨⟨(R u65 Z418 65),Z1487,Z3105,(R u65 Z418 65)⟩,⟨Z700,Z1765,Z3424,Z700⟩,⟨Z895,(R u48 Z2383 48),Z3764,Z895⟩,⟨(R u71 Z1165 71),(R u56 Z2754 56),Z4059,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1220 84),Z2799,(R u1 Z38 1)⟩,⟨Z493,Z1572,(R (R Z3182 u30 30) u64 64),Z493⟩,⟨Z761,(R u101 Z1940 101),Z3570,Z761⟩,⟨Z961,(R u57 Z2499 57),Z3861,Z961⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1277 121),(R (R Z2853 u103 103) u120 120),(R u84 Z181 84)⟩,⟨(R Z545 u67 67),Z1598,(R Z3258 u123 123),(R Z545 u67 67)⟩,⟨Z795,Z2200,Z3619,Z795⟩,⟨Z1038,Z2594,Z3886,Z1038⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1364 u28 28) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z621 u5 5),(R (R Z1653 u92 92) u94 94),Z3328,(R Z621 u5 5)⟩,⟨Z864,(R u101 Z2311 101),Z3722,Z864⟩,⟨(R Z1123 u94 94),(R u56 (R u36 Z2659 36) 56),(R (R Z4025 u42 42) u106 106),(R Z1123 u94 94)⟩⟩,⟨⟨Z440,(R Z1494 u94 94),(R u57 Z3112 57),Z440⟩,⟨(R Z704 u94 94),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3436,(R Z704 u94 94)⟩,⟨(R u84 Z904 84),(R u48 Z2392 48),Z3780,(R u84 Z904 84)⟩,⟨(R u71 Z1172 71),Z2762,Z4077,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1235,(R Z2803 u120 120),(R u65 Z64 65)⟩,⟨Z509,Z1583,(R (R Z3206 u94 94) u122 122),Z509⟩,⟨(R u48 Z768 48),(R u57 Z2080 57),Z3578,(R u48 Z768 48)⟩,⟨(R u84 Z1006 84),(R u121 Z2525 121),Z3874,(R u84 Z1006 84)⟩⟩,⟨⟨Z284,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R u56 (R Z2880 u40 40) 56) u64 64),Z284⟩,⟨(R (R Z571 u28 28) u44 44),Z1604,(R u124 Z3291 124),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z807 u112 112),(R Z2221 u123 123),Z3653,(R Z807 u112 112)⟩,⟨Z1058,(R Z2618 u59 59),Z3972,Z1058⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1389 u92 92) u123 123),(R u121 Z2942 121),(R u71 Z366 71)⟩,⟨Z635,(R (R Z1658 u92 92) u94 94),Z3339,Z635⟩,⟨Z881,(R u48 Z2343 48),Z3756,Z881⟩,⟨(R Z1128 u94 94),(R u124 (R u84 Z2688 84) 124),Z4033,(R Z1128 u94 94)⟩⟩,⟨⟨Z454,(R Z1498 u94 94),(R u121 Z3132 121),Z454⟩,⟨(R u7 Z723 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3446,(R u7 Z723 7)⟩,⟨Z908,Z2427,Z3787,Z908⟩,⟨Z1182,(R u56 Z2767 56),(R (R Z4135 u42 42) u106 106),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1245 57),(R u56 Z2808 56),(R u65 Z69 65)⟩,⟨Z523,Z1588,Z3211,Z523⟩,⟨(R u48 Z773 48),(R (R Z2112 u97 97) u106 106),Z3593,(R u48 Z773 48)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2562 u58 58),Z3878,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z289,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z289⟩,⟨Z583,(R (R Z1627 u28 28) u30 30),(R (R Z3314 u112 112) u120 120),Z583⟩,⟨(R u1 Z817 1),(R u37 Z2278 37),Z3665,(R u1 Z817 1)⟩,⟨(R Z1072 u69 69),(R Z2642 u123 123),Z4002,(R Z1072 u69 69)⟩⟩,⟨⟨Z387,(R Z1469 u30 30),(R u124 Z3095 124),Z387⟩,⟨Z680,Z1757,Z3385,Z680⟩,⟨(R Z887 u20 20),Z2375,Z3760,(R Z887 u20 20)⟩,⟨(R u7 Z1149 7),(R u101 Z2736 101),Z4045,(R u7 Z1149 7)⟩⟩,⟨⟨Z469,Z1556,(R u121 Z3142 121),Z469⟩,⟨(R u71 Z740 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3503,(R u71 Z740 71)⟩,⟨Z935,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3827,Z935⟩,⟨(R u56 Z1197 56),Z2771,Z4145,(R u56 Z1197 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1210,Z2788,Z4160⟩,⟨Z483,Z1566,(R (R Z3179 u58 58) u64 64),Z483⟩,⟨(R u71 Z749 71),(R u101 Z1936 101),Z3564,(R u71 Z749 71)⟩,⟨(R u84 Z948 84),(R u57 Z2490 57),Z3833,(R u84 Z948 84)⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1271 121),Z2845,(R u36 Z159 36)⟩,⟨Z538,Z1594,Z3241,Z538⟩,⟨Z785,(R (R Z2195 u44 44) u59 59),Z3616,Z785⟩,⟨Z1023,(R Z2591 u122 122),Z3883,Z1023⟩⟩,⟨⟨(R u71 Z320 71),Z1341,(R u57 Z2926 57),(R u71 Z320 71)⟩,⟨(R Z598 u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3323,(R Z598 u92 92)⟩,⟨(R u65 Z849 65),(R u101 Z2304 101),Z3716,(R u65 Z849 65)⟩,⟨Z1103,(R u56 Z2648 56),Z4016,Z1103⟩⟩,⟨⟨(R u65 Z424 65),Z1489,(R u57 Z3106 57),(R u65 Z424 65)⟩,⟨(R Z701 u94 94),(R u36 Z1773 36),Z3432,(R Z701 u94 94)⟩,⟨(R u84 Z901 84),(R u48 Z2385 48),Z3775,(R u84 Z901 84)⟩,⟨(R u71 Z1167 71),(R u56 Z2755 56),(R (R Z4070 u42 42) u106 106),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1222,(R Z2800 u120 120),(R u1 Z43 1)⟩,⟨Z496,Z1580,(R (R Z3183 u30 30) u58 58),Z496⟩,⟨(R u48 Z762 48),Z1957,Z3572,(R u48 Z762 48)⟩,⟨(R Z969 u67 67),(R u121 Z2516 121),Z3866,(R Z969 u67 67)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1279 121),(R (R Z2855 u103 103) u120 120),(R u84 Z184 84)⟩,⟨Z546,Z1601,(R Z3259 u123 123),Z546⟩,⟨Z796,Z2205,Z3620,Z796⟩,⟨(R Z1046 u5 5),Z2613,(R (R Z3951 u42 42) u106 106),(R Z1046 u5 5)⟩⟩,⟨⟨Z334,(R (R Z1365 u28 28) u59 59),(R u121 Z2939 121),Z334⟩,⟨Z626,(R (R Z1654 u92 92) u94 94),Z3331,Z626⟩,⟨Z869,Z2325,Z3745,Z869⟩,⟨(R Z1124 u94 94),(R u124 Z2675 124),Z4028,(R Z1124 u94 94)⟩⟩,⟨⟨Z443,(R Z1495 u94 94),(R u57 Z3116 57),Z443⟩,⟨(R u7 Z714 7),(R (R (R u36 Z1839 36) u40 40) u44 44),Z3439,(R u7 Z714 7)⟩,⟨(R u84 Z905 84),(R Z2408 u39 39),Z3783,(R u84 Z905 84)⟩,⟨(R u71 Z1174 71),(R u56 Z2764 56),Z4078,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1239 57),(R Z2805 u120 120),(R u65 Z65 65)⟩,⟨Z512,Z1584,(R (R Z3207 u94 94) u122 122),Z512⟩,⟨Z770,(R (R Z2086 u33 33) u42 42),Z3579,Z770⟩,⟨(R u84 Z1009 84),(R u121 Z2529 121),Z3875,(R u84 Z1009 84)⟩⟩,⟨⟨Z285,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R u56 Z2881 56) u64 64),Z285⟩,⟨(R (R Z572 u28 28) u44 44),Z1605,Z3294,(R (R Z572 u28 28) u44 44)⟩,⟨(R Z809 u112 112),(R Z2222 u123 123),Z3654,(R Z809 u112 112)⟩,⟨Z1060,Z2632,Z3979,Z1060⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1390 u92 92) u123 123),(R u121 Z2943 121),(R u71 Z368 71)⟩,⟨(R Z647 u69 69),Z1712,Z3341,(R Z647 u69 69)⟩,⟨Z882,(R u48 Z2345 48),Z3757,Z882⟩,⟨(R u7 Z1132 7),(R u37 Z2703 37),Z4034,(R u7 Z1132 7)⟩⟩,⟨⟨Z457,Z1553,(R u121 Z3136 121),Z457⟩,⟨(R u71 Z733 71),(R u101 Z1891 101),Z3449,(R u71 Z733 71)⟩,⟨Z909,(R (R Z2430 u103 103) u112 112),Z3791,Z909⟩,⟨Z1184,(R u56 Z2768 56),(R (R Z4138 u42 42) u106 106),Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R u56 Z2811 56),(R u65 Z70 65)⟩,⟨Z525,Z1589,(R (R Z3232 u59 59) u64 64),Z525⟩,⟨(R u48 Z774 48),Z2170,Z3596,(R u48 Z774 48)⟩,⟨(R u84 Z1019 84),(R Z2563 u58 58),Z3879,(R u84 Z1019 84)⟩⟩,⟨⟨Z290,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z290⟩,⟨(R Z593 u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3317,(R Z593 u92 92)⟩,⟨(R u1 Z821 1),(R u37 Z2281 37),Z3666,(R u1 Z821 1)⟩,⟨(R Z1075 u69 69),(R Z2644 u123 123),(R (R Z4008 u42 42) u106 106),(R Z1075 u69 69)⟩⟩,⟨⟨(R u1 Z392 1),(R Z1470 u30 30),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u1 Z392 1)⟩,⟨Z682,(R (R (R Z1759 u97 97) u100 100) u106 106),Z3388,Z682⟩,⟨(R u84 Z891 84),(R (R Z2376 u106 106) u112 112),Z3761,(R u84 Z891 84)⟩,⟨(R u71 Z1158 71),(R u101 Z2742 101),Z4048,(R u71 Z1158 71)⟩⟩,⟨⟨Z472,Z1557,(R u121 Z3144 121),Z472⟩,⟨(R u71 Z742 71),Z1905,Z3524,(R u71 Z742 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3828,(R (R Z940 u3 3) u20 20)⟩,⟨(R u56 Z1198 56),Z2772,Z4146,(R u56 Z1198 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u84 Z1213 84),Z2796,Z4161⟩,⟨(R Z488 u106 106),Z1569,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z488 u106 106)⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),Z3566,(R u71 Z751 71)⟩,⟨(R u84 Z950 84),(R u57 Z2493 57),Z3837,(R u84 Z950 84)⟩⟩,⟨⟨Z178,(R u121 Z1274 121),Z2847,Z178⟩,⟨(R Z540 u67 67),Z1595,Z3246,(R Z540 u67 67)⟩,⟨Z787,Z2197,Z3617,Z787⟩,⟨Z1025,(R Z2592 u122 122),Z3884,Z1025⟩⟩,⟨⟨(R u71 Z321 71),Z1358,(R u57 Z2927 57),(R u71 Z321 71)⟩,⟨Z599,Z1641,Z3324,Z599⟩,⟨(R u65 Z856 65),(R u101 Z2307 101),Z3718,(R u65 Z856 65)⟩,⟨Z1109,(R u36 Z2650 36),Z4017,Z1109⟩⟩,⟨⟨(R u65 Z427 65),Z1490,(R u57 Z3110 57),(R u65 Z427 65)⟩,⟨(R Z702 u94 94),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3433,(R Z702 u94 94)⟩,⟨(R u84 Z902 84),(R u48 Z2388 48),Z3776,(R u84 Z902 84)⟩,⟨(R u71 Z1169 71),(R u56 Z2757 56),Z4073,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1225 84),(R Z2801 u120 120),(R u65 Z62 65)⟩,⟨Z499,Z1581,(R (R (R Z3184 u30 30) u58 58) u64 64),Z499⟩,⟨Z764,(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3574,Z764⟩,⟨(R u84 Z999 84),(R u121 Z2519 121),Z3868,(R u84 Z999 84)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u121 Z1280 121),(R (R Z2856 u103 103) u120 120),(R (R Z189 u67 67) u100 100)⟩,⟨Z548,Z1602,(R Z3260 u123 123),Z548⟩,⟨Z798,(R Z2219 u123 123),Z3644,Z798⟩,⟨Z1051,(R Z2615 u59 59),Z3954,Z1051⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1366 u28 28) u59 59),(R u121 Z2940 121),(R u71 Z362 71)⟩,⟨Z628,(R (R Z1655 u92 92) u94 94),Z3333,Z628⟩,⟨Z871,Z2329,Z3746,Z871⟩,⟨(R Z1126 u94 94),(R u84 Z2677 84),Z4029,(R Z1126 u94 94)⟩⟩,⟨⟨Z446,(R Z1496 u94 94),(R u57 Z3117 57),Z446⟩,⟨(R u7 Z716 7),(R (R (R u36 Z1840 36) u40 40) u44 44),Z3443,(R u7 Z716 7)⟩,⟨(R u84 Z906 84),Z2420,Z3784,(R u84 Z906 84)⟩,⟨(R u71 Z1175 71),(R u56 Z2765 56),(R (R Z4132 u42 42) u106 106),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1242 57),Z2806,(R u65 Z66 65)⟩,⟨(R Z515 u3 3),Z1585,(R (R Z3209 u94 94) u122 122),(R Z515 u3 3)⟩,⟨(R u48 Z771 48),(R u121 Z2102 121),Z3589,(R u48 Z771 48)⟩,⟨(R u84 Z1012 84),(R u121 Z2532 121),Z3876,(R u84 Z1012 84)⟩⟩,⟨⟨Z287,(R (R Z1312 u28 28) u58 58),(R u56 (R Z2882 u40 40) 56),Z287⟩,⟨Z577,Z1606,(R u124 Z3297 124),Z577⟩,⟨(R Z810 u112 112),(R u124 Z2259 124),Z3656,(R Z810 u112 112)⟩,⟨Z1064,Z2639,Z3999,Z1064⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1391 u92 92) u123 123),(R u121 Z2944 121),(R u71 Z369 71)⟩,⟨Z652,(R u36 Z1724 36),Z3382,Z652⟩,⟨Z883,(R Z2354 u42 42),Z3758,Z883⟩,⟨(R u7 Z1139 7),(R u37 Z2710 37),(R (R Z4041 u42 42) u106 106),(R u7 Z1139 7)⟩⟩,⟨⟨(R Z462 u42 42),Z1554,(R u121 Z3137 121),(R Z462 u42 42)⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),Z3452,(R u71 Z736 71)⟩,⟨Z917,(R (R Z2432 u103 103) u112 112),Z3823,Z917⟩,⟨(R u56 Z1191 56),(R u56 Z2769 56),(R (R Z4139 u42 42) u106 106),(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1265 121),(R u56 Z2813 56),(R u65 Z71 65)⟩,⟨Z526,Z1590,(R (R Z3233 u59 59) u64 64),Z526⟩,⟨(R u48 Z776 48),(R (R Z2191 u44 44) u59 59),Z3613,(R u48 Z776 48)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2567 u58 58),Z3880,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨Z291,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2923 57),Z291⟩,⟨(R Z595 u92 92),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3319,(R Z595 u92 92)⟩,⟨(R u1 Z823 1),(R u37 Z2285 37),Z3670,(R u1 Z823 1)⟩,⟨Z1076,(R Z2645 u123 123),Z4011,Z1076⟩⟩,⟨⟨(R u1 Z398 1),(R Z1472 u30 30),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u1 Z398 1)⟩,⟨Z685,(R (R (R Z1760 u97 97) u100 100) u106 106),Z3390,Z685⟩,⟨(R u84 Z892 84),(R (R Z2377 u106 106) u112 112),Z3762,(R u84 Z892 84)⟩,⟨(R u71 Z1161 71),Z2748,Z4049,(R u71 Z1161 71)⟩⟩,⟨⟨Z477,Z1558,(R u121 Z3149 121),Z477⟩,⟨(R u71 Z745 71),(R u37 Z1912 37),Z3534,(R u71 Z745 71)⟩,⟨(R u84 Z944 84),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3829,(R u84 Z944 84)⟩,⟨(R u56 Z1202 56),Z2773,Z4153,(R u56 Z1202 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451551 ok2451551)
