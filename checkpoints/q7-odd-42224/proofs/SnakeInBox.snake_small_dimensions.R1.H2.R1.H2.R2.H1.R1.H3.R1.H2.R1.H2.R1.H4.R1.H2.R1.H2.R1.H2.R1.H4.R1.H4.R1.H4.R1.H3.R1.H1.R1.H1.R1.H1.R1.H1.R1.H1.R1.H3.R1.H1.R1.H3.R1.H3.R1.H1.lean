import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2487461 : Store4 := (node (node (node (node (node (lf 286725) (lf 59926403915789) (lf 1876069) (lf 3187075)) (node (lf 15944596496403) (lf 105015642841255) (lf 140203773485231) (lf 15944596496403)) (node (lf 119307817394327) (lf 175926223028256) (lf 3449251) (lf 119307817394327)) (node (lf 29140078338083) (lf 1540282755446358086) (lf 3227975) (lf 29140078338083))) (node (node (lf 13221568645) (lf 12819226791) (lf 13208364209916567371814) (lf 98966515908636)) (node (lf 117108257235091) (lf 9224227823600260169882) (lf 1666398938913718322) (lf 117108257235091)) (node (lf 1286173) (lf 125358017388676) (lf 3227927) (lf 1286173)) (node (lf 15369347237) (lf 8255168603) (lf 3490133) (lf 15369347237))) (node (node (lf 24740957888517) (lf 12953460881) (lf 7449960547) (lf 139650057355316)) (node (lf 30238247673875) (lf 35738356244511) (lf 8255266875) (lf 30238247673875)) (node (lf 14966579351) (lf 15705260236) (lf 3227943) (lf 14966579351)) (node (lf 15503515811) (lf 121510666338508) (lf 3440993) (lf 15503515811))) (node (node (lf 2214731785) (lf 12282388627) (lf 7315497005) (lf 139652339056726)) (node (lf 118209782145171) (lf 140200686117047) (lf 1153061709118554302) (lf 118209782145171)) (node (lf 106113677893785) (lf 1744981) (lf 3522871) (lf 106113677893785)) (node (lf 127554490237064) (lf 193520355475488) (lf 3539303) (lf 127554490237064)))) (node (node (node (lf 1335443) (lf 11068532859376786243596) (lf 13134550210374361710628) (lf 3359103)) (node (lf 46732801122323) (lf 104465887019174) (lf 7449976881) (lf 46732801122323)) (node (lf 972861642219094152) (lf 141300197744817) (lf 3547567) (lf 972861642219094152)) (node (lf 55528894341157) (lf 122610110882003) (lf 3424585) (lf 55528894341157))) (node (node (lf 13221798021) (lf 1450033) (lf 1044962122311188646) (lf 126454307012636)) (node (lf 86321931657349) (lf 12550840493) (lf 1859763) (lf 86321931657349)) (node (lf 14832378013) (lf 1753287) (lf 3424537) (lf 14832378013)) (node (lf 99517413499013) (lf 14832853203) (lf 3424599) (lf 99517413499013))) (node (node (lf 95117487743109) (lf 3959857203) (lf 109412288176133265261609002) (lf 1523770)) (node (lf 47832447000599) (lf 69823350956087) (lf 17114816731) (lf 47832447000599)) (node (lf 35736342732825) (lf 1712332) (lf 3440941) (lf 35736342732825)) (node (lf 127005875298467) (lf 8523604059) (lf 3539297) (lf 127005875298467))) (node (node (lf 7674638256168252833928) (lf 169328347856932) (lf 130307833233580) (lf 1884262)) (node (lf 963870386419859607) (lf 140200551866551) (lf 17249067201) (lf 963870386419859607)) (node (lf 1335331) (lf 1531274456545771540) (lf 3522875) (lf 1335331)) (node (lf 32438613270563) (lf 6913040483) (lf 3408241) (lf 32438613270563)))) (node (node (node (lf 2483101701) (lf 8707655931444491223180) (lf 128108474179749) (lf 3473791)) (node (lf 29138736029701) (lf 1531963) (lf 202317522337840) (lf 29138736029701)) (node (lf 50031738724379) (lf 6778626117) (lf 3195149) (lf 50031738724379)) (node (lf 10773348923200854310916) (lf 999917878962176150) (lf 3195211) (lf 10773348923200854310916))) (node (node (lf 1677860873) (lf 35737416605713) (lf 7047274597) (lf 102266124582956)) (node (lf 117108257235077) (lf 12953493661) (lf 17181769944) (lf 117108257235077)) (node (lf 4228112411) (lf 180326886850568) (lf 3244315) (lf 4228112411)) (node (lf 1368103) (lf 6241869909) (lf 3539291) (lf 1368103))) (node (node (lf 385055) (lf 3691405331) (lf 16846282987) (lf 1572928)) (node (lf 10256777044239291965458) (lf 69823216705591) (lf 1720444884832075870) (lf 10256777044239291965458)) (node (lf 4362346525) (lf 5704933395) (lf 3424565) (lf 4362346525)) (node (lf 15637733541) (lf 12913288357382577635358) (lf 3457381) (lf 15637733541))) (node (node (lf 82814444134824463330082835) (lf 169328347742228) (lf 7449960551) (lf 82814444134824463330082835)) (node (lf 18143619768329) (lf 140200551833759) (lf 3227907) (lf 18143619768329)) (node (lf 6644129827) (lf 121510599237829) (lf 3408193) (lf 6644129827)) (node (lf 102815948431523) (lf 6913024035) (lf 3506545) (lf 102815948431523)))) (node (node (node (lf 78582687194285503361908741) (lf 12819243183) (lf 1062977070777794724) (lf 105563317338136)) (node (lf 46732801187861) (lf 11585104751532957909018) (lf 1007667) (lf 46732801187861)) (node (lf 102815008792731) (lf 125908377247941) (lf 3260687) (lf 102815008792731)) (node (lf 99517413499043) (lf 119311441764505) (lf 3375445) (lf 99517413499043))) (node (node (lf 10268778629) (lf 11879702701) (lf 15638257893) (lf 100067638165556)) (node (lf 117110136348821) (lf 102266662387868) (lf 2056315) (lf 117110136348821)) (node (lf 12819112095) (lf 181426532859980) (lf 3391779) (lf 12819112095)) (node (lf 1324087980348203042) (lf 6241755165) (lf 3318163) (lf 1324087980348203042))) (node (node (lf 1433759) (lf 12148170915) (lf 7315742821) (lf 1736788)) (node (lf 100615985504407) (lf 96114251522628260181950494) (lf 141304358985951) (lf 100615985504407)) (node (lf 4362346513) (lf 14295916691) (lf 3359031) (lf 4362346513)) (node (lf 15637717129) (lf 139652943790238) (lf 3408231) (lf 15637717129))) (node (node (lf 14161207443) (lf 1396149973036711974) (lf 8523735087) (lf 14161207443)) (node (lf 88520954929301) (lf 1581121) (lf 3293443) (lf 88520954929301)) (node (lf 12013854883) (lf 972894631594852500) (lf 3522881) (lf 12013854883)) (node (lf 1053937981860438178) (lf 15772475619) (lf 3424627) (lf 1053937981860438178))))) (node (node (node (node (lf 141839281831940) (lf 11068262641749675245580) (lf 59930162274341) (lf 3219847)) (node (lf 29138736029715) (lf 100617327796375) (lf 140203773452463) (lf 29138736029715)) (node (lf 119307280507017) (lf 1441187619047604256) (lf 3482023) (lf 119307280507017)) (node (lf 55528357404707) (lf 1540282755446358038) (lf 3342663) (lf 55528357404707))) (node (node (lf 11074117765) (lf 16040452263) (lf 13208337187768711561254) (lf 105563585773596)) (node (lf 99516339626131) (lf 12953542837) (lf 2056419) (lf 99516339626131)) (node (lf 10478164982626875818004) (lf 1630279) (lf 3277079) (lf 10478164982626875818004)) (node (lf 12148056197) (lf 6376087579) (lf 3539285) (lf 12148056197))) (node (node (lf 9887797112474236461060) (lf 864788446912544912) (lf 8255299691) (lf 102266795671606)) (node (lf 47830433718291) (lf 69823350956091) (lf 8255135803) (lf 47830433718291)) (node (lf 1318945) (lf 1679437) (lf 3195179) (lf 1318945)) (node (lf 12282355879) (lf 121510666272924) (lf 3473761) (lf 12282355879))) (node (node (lf 3288473609) (lf 12550824099) (lf 59930162339885) (lf 126459138850916)) (node (lf 118209782210711) (lf 140200686117039) (lf 1153061709118423230) (lf 118209782210711)) (node (lf 106113677861009) (lf 51132995624981) (lf 3359035) (lf 106113677861009)) (node (lf 127555161342088) (lf 23623090208) (lf 3441003) (lf 127555161342088)))) (node (node (node (lf 10872832132) (lf 11879686315) (lf 13134568226422339960868) (lf 3383707)) (node (lf 15944596496389) (lf 104465887019158) (lf 202317522370664) (lf 15944596496389)) (node (lf 972865490711134344) (lf 17248559281) (lf 3383707) (lf 972865490711134344)) (node (lf 55528357404677) (lf 119311441748167) (lf 3457353) (lf 55528357404677))) (node (node (lf 7231862348606289805445) (lf 35737416622125) (lf 1071984270166769830) (lf 1277980)) (node (lf 99516339658901) (lf 12550840477) (lf 1728691) (lf 99516339658901)) (node (lf 8117288054694580748428) (lf 1884359) (lf 3473689) (lf 8117288054694580748428)) (node (lf 125906229502117) (lf 16846151899) (lf 3473751) (lf 125906229502117))) (node (node (lf 95118293082253) (lf 3557187619) (lf 16040960235) (lf 116561118134336)) (node (lf 47832446984211) (lf 69823350956079) (lf 17114816699) (lf 47832446984211)) (node (lf 2214830105) (lf 1728595) (lf 3457325) (lf 2214830105)) (node (lf 127005875364007) (lf 8523604055) (lf 3375461) (lf 127005875364007))) (node (node (lf 1543675923) (lf 169328347856916) (lf 130307833036972) (lf 139653412798566)) (node (lf 963870386419851410) (lf 140200551866543) (lf 17249059008) (lf 963870386419851410)) (node (lf 2885984291) (lf 1531270608053633044) (lf 3277119) (lf 2885984291)) (node (lf 58826892337187) (lf 7181475939) (lf 3441009) (lf 58826892337187)))) (node (node (node (lf 2483134469) (lf 3288719403) (lf 1062977070778040516) (lf 3506559)) (node (lf 46730922074117) (lf 34638576050203) (lf 202317388120112) (lf 46730922074117)) (node (lf 10404368998033204142098) (lf 6778691653) (lf 3162383) (lf 10404368998033204142098)) (node (lf 11611185315) (lf 972895731106496662) (lf 3244363) (lf 11611185315))) (node (node (lf 1188963496839159812) (lf 4362477613) (lf 860263) (lf 116559775957036)) (node (lf 117110136316053) (lf 12953428125) (lf 2097384) (lf 117110136316053)) (node (lf 4228112407) (lf 180326886834184) (lf 3326235) (lf 4228112407)) (node (lf 30239724199971) (lf 6241869853) (lf 3277149) (lf 30239724199971))) (node (node (lf 148437157003280) (lf 3959840787) (lf 16040943787) (lf 139650862661696)) (node (lf 87421443301523) (lf 69823216705567) (lf 1720444884832075838) (lf 87421443301523)) (node (lf 35736342700049) (lf 6107619411) (lf 3473717) (lf 35736342700049)) (node (lf 15637815463) (lf 140202699612375) (lf 3506533) (lf 15637815463))) (node (node (lf 10134659219) (lf 99517749035156) (lf 8523735147) (lf 10134659219)) (node (lf 1261025489527685140) (lf 9371810785588751548590) (lf 3252619) (lf 1261025489527685140)) (node (lf 87650737709102135901454371) (lf 121510330671253) (lf 3440961) (lf 87650737709102135901454371)) (node (lf 129205167038635) (lf 15504023779) (lf 3539313) (lf 129205167038635)))) (node (node (node (lf 9463472261) (lf 16040468655) (lf 1892455) (lf 116558433779736)) (node (lf 46732801122309) (lf 11585104751532957843482) (lf 811091) (lf 46732801122309)) (node (lf 102814874558611) (lf 125907840311429) (lf 3326223) (lf 102814874558611)) (node (lf 125906229436579) (lf 14564384921) (lf 3391829) (lf 125906229436579))) (node (node (lf 10268844169) (lf 12953460911) (lf 1908967) (lf 117659824472116)) (node (lf 117110136283269) (lf 1564735) (lf 8523833451) (lf 117110136283269)) (node (lf 14966595743) (lf 1794253) (lf 3178789) (lf 14966595743)) (node (lf 1324114368627269666) (lf 12839352759550854397980) (lf 3342687) (lf 1324114368627269666))) (node (node (lf 11678236816) (lf 12148170899) (lf 7315742765) (lf 139652204838996)) (node (lf 118208171548823) (lf 106115691405495) (lf 141304358887647) (lf 118208171548823)) (node (lf 88521357631641) (lf 14698602707) (lf 3408183) (lf 88521357631641)) (node (lf 96768164659336) (lf 6376103969) (lf 3424615) (lf 96768164659336))) (node (node (lf 14161240211) (lf 1396149973036711958) (lf 69826438324327) (lf 14161240211)) (node (lf 84122774184073) (lf 35738356162593) (lf 3326211) (lf 84122774184073)) (node (lf 15235080355) (lf 990909030104334484) (lf 3547567) (lf 15235080355)) (node (lf 1053944579064422562) (lf 15504007331) (lf 3506547) (lf 1053944579064422562))))) (node (node (node (node (lf 1204357) (lf 11068532859376786292772) (lf 13134568226422340206660) (lf 3277179)) (node (lf 46730922074131) (lf 105015642742935) (lf 131407344877742) (lf 46730922074131)) (node (lf 720660063086346376) (lf 175926222913568) (lf 3514795) (lf 720660063086346376)) (node (lf 55528894275619) (lf 1540278906820018198) (lf 3375433) (lf 55528894275619))) (node (node (lf 11074183301) (lf 16040583343) (lf 1071984270166999238) (lf 116558702215196)) (node (lf 117108525670547) (lf 12953542829) (lf 2056371) (lf 117108525670547)) (node (lf 10478164980977407000588) (lf 6912925767) (lf 3375385) (lf 10478164980977407000588)) (node (lf 15369412773) (lf 104576584825608357357961242) (lf 3359063) (lf 15369412773))) (node (node (lf 9887797121270329483268) (lf 1466419) (lf 7449960491) (lf 117659958689846)) (node (lf 30238650343447) (lf 35738356211759) (lf 13946306040904549089338) (lf 30238650343447)) (node (lf 35736342749213) (lf 14832738501) (lf 3375405) (lf 35736342749213)) (node (lf 15503581351) (lf 1826911) (lf 3490145) (lf 15503581351))) (node (node (lf 11879456905) (lf 12550824083) (lf 130307900350637) (lf 1867876)) (node (lf 819742003801809042) (lf 140200686117023) (lf 1153061708313116862) (lf 819742003801809042)) (node (lf 864779649745649816) (lf 51132995510293) (lf 3391803) (lf 864779649745649816)) (node (lf 127555161325704) (lf 23623073824) (lf 3285391) (lf 127555161325704)))) (node (node (node (lf 1089541) (lf 11611234445) (lf 128108474425541) (lf 3408255)) (node (lf 29139004497941) (lf 100617260679318) (lf 1657385143260479536) (lf 29139004497941)) (node (lf 972865490711117960) (lf 1153027620231053472) (lf 3326217) (lf 972865490711117960)) (node (lf 55528894275589) (lf 119311441649815) (lf 3490121) (lf 55528894275589))) (node (node (lf 1122313) (lf 3288719405) (lf 1908841) (lf 139648446742556)) (node (lf 117108525703317) (lf 12550774941) (lf 137454121795762) (lf 117108525703317)) (node (lf 2214846487) (lf 180326886850628) (lf 3490073) (lf 2214846487)) (node (lf 125906229436549) (lf 14698569883) (lf 3490135) (lf 125906229436549))) (node (node (lf 112710479093893) (lf 3557187603) (lf 15906726059) (lf 117660629778496)) (node (lf 47832447049751) (lf 34638576148527) (lf 16846250171) (lf 47832447049751)) (node (lf 35736342732817) (lf 5839167571) (lf 3375413) (lf 35736342732817)) (node (lf 1035927981531652258) (lf 6376054815) (lf 3391845) (lf 1035927981531652258))) (node (node (lf 5570207763) (lf 1387137825643986964) (lf 130307430383788) (lf 2080894)) (node (lf 1253401) (lf 140200551866527) (lf 3162371) (lf 1253401)) (node (lf 6644080675) (lf 1531274456545656852) (lf 3350935) (lf 6644080675)) (node (lf 58827831877675) (lf 6778806307) (lf 3457393) (lf 58827831877675)))) (node (node (node (lf 4630618117) (lf 3154468903) (lf 1062977070778040484) (lf 3539327)) (node (lf 46732801155093) (lf 11584834533905444192282) (lf 1007715) (lf 46732801155093)) (node (lf 10404369013426501148690) (lf 6778560517) (lf 3211535) (lf 10404369013426501148690)) (node (lf 12148056227) (lf 999917878962077846) (lf 3260747) (lf 12148056227))) (node (node (lf 84122371432581) (lf 3288702993) (lf 860261) (lf 1409068)) (node (lf 99516339626117) (lf 12148121757) (lf 2097368) (lf 99516339626117)) (node (lf 6375596055) (lf 876621) (lf 3391773) (lf 6375596055)) (node (lf 56628540137507) (lf 6241820749) (lf 3211615) (lf 56628540137507))) (node (node (lf 1302673) (lf 12282405043) (lf 9224444023324234498218) (lf 117661971955796)) (node (lf 100615582834835) (lf 69823216672815) (lf 1720444884831944766) (lf 100615582834835)) (node (lf 2214797329) (lf 5839151123) (lf 3506485) (lf 2214797329)) (node (lf 15637733513) (lf 140202699579551) (lf 3539301) (lf 15637733513))) (node (node (lf 12013707411) (lf 1499191) (lf 8523735143) (lf 12013707411)) (node (lf 1261025489527685128) (lf 9371810785588751548574) (lf 3260675) (lf 1261025489527685128)) (node (lf 11476967587) (lf 990910679573217476) (lf 3473729) (lf 11476967587)) (node (lf 129205167055019) (lf 15772459235) (lf 3359091) (lf 129205167055019)))) (node (node (node (lf 10000343173) (lf 11745452199) (lf 61029808136231) (lf 1245208)) (node (lf 86321931657363) (lf 11585104749883086422042) (lf 811059) (lf 86321931657363)) (node (lf 120407060603027) (lf 125908377182341) (lf 3522835) (lf 120407060603027)) (node (lf 12148121765) (lf 14564368537) (lf 3424597) (lf 12148121765))) (node (node (lf 83572548509828) (lf 12953460909) (lf 1908965) (lf 125356405981236)) (node (lf 7822230220957683957892) (lf 35738356244535) (lf 8523833435) (lf 7822230220957683957892)) (node (lf 10671579287) (lf 1925325) (lf 3309861) (lf 10671579287)) (node (lf 11745419427) (lf 121510733455517) (lf 3375457) (lf 11745419427))) (node (node (lf 1187857) (lf 12550856883) (lf 7315693645) (lf 125358687682646)) (node (lf 118209782161559) (lf 106115691372719) (lf 141304358887615) (lf 118209782161559)) (node (lf 106113677910169) (lf 14430134419) (lf 3424567) (lf 106113677910169)) (node (lf 127555161342116) (lf 23623090268) (lf 3457383) (lf 127555161342116))) (node (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 69826438291503) (lf 7748434236364146507923)) (node (lf 119307280507029) (lf 1441187619047604256) (lf 3350935) (lf 119307280507029)) (node (lf 8338730055520019054755) (lf 1761367) (lf 3227973) (lf 8338730055520019054755)) (node (lf 1417261) (lf 15772442787) (lf 3252619) (lf 1417261))))) (node (node (node (node (lf 1335429) (lf 11068532859376786292748) (lf 13134568226422340206628) (lf 3416479)) (node (lf 29139004465171) (lf 855784546461073558) (lf 139654017663150) (lf 29139004465171)) (node (lf 972865490711134356) (lf 17248559295) (lf 3522821) (lf 972865490711134356)) (node (lf 29140078338053) (lf 1540282755446259734) (lf 3408201) (lf 29140078338053))) (node (node (lf 13221666949) (lf 8781505959783715651750) (lf 1071984270166999206) (lf 117658213859356)) (node (lf 117110136283283) (lf 12953542813) (lf 1859795) (lf 117110136283283)) (node (lf 10478164982626875768844) (lf 179227241136199) (lf 3408153) (lf 10478164982626875768844)) (node (lf 15369281669) (lf 14967087323) (lf 3408215) (lf 15369281669))) (node (node (lf 86321394720901) (lf 3691421747) (lf 7181459499) (lf 1490998)) (node (lf 47830836387863) (lf 35738356211743) (lf 17114816747) (lf 47830836387863)) (node (lf 4362346527) (lf 15906480325) (lf 3391789) (lf 4362346527)) (node (lf 15503646887) (lf 6376087639) (lf 3514795) (lf 15503646887))) (node (node (lf 11879587985) (lf 1482805) (lf 130307497500845) (lf 139653278580836)) (node (lf 963857191877664914) (lf 105015911309487) (lf 1148555359906676926) (lf 963857191877664914)) (node (lf 864779649611399312) (lf 1531274456545771588) (lf 3440955) (lf 864779649611399312)) (node (lf 1400875) (lf 1859683) (lf 3375473) (lf 1400875)))) (node (node (node (lf 872488965) (lf 15906250925) (lf 130307497681093) (lf 3441023)) (node (lf 46731190542357) (lf 104465886920854) (lf 202317522370608) (lf 46731190542357)) (node (lf 32437539397651) (lf 1613893) (lf 3178765) (lf 32437539397651)) (node (lf 10773132750418740527108) (lf 999917878962176198) (lf 3539273) (lf 10773132750418740527108))) (node (node (lf 1677795333) (lf 4362477615) (lf 7047274597) (lf 98967589650476)) (node (lf 99516071190661) (lf 12953493677) (lf 17248887001) (lf 99516071190661)) (node (lf 4228128799) (lf 1477237857080344584) (lf 3195163) (lf 4228128799)) (node (lf 8412526040113556504708) (lf 1810525) (lf 3539287) (lf 8412526040113556504708))) (node (node (lf 253969) (lf 3959873587) (lf 16040943843) (lf 125357211287616)) (node (lf 10256777031044749778962) (lf 34638576148511) (lf 2089087) (lf 10256777031044749778962)) (node (lf 2214830097) (lf 6107603027) (lf 3391797) (lf 2214830097)) (node (lf 11208532105) (lf 8523603999) (lf 3424613) (lf 11208532105))) (node (node (lf 1812127763) (lf 1387137825643986964) (lf 1957999) (lf 1812127763)) (node (lf 13745439023113) (lf 140200551833775) (lf 3195139) (lf 13745439023113)) (node (lf 2886000675) (lf 119311307530437) (lf 3375425) (lf 2886000675)) (node (lf 10994736881380318601250) (lf 7181492323) (lf 3482023) (lf 10994736881380318601250)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 1044961022799544484) (lf 85772107743256)) (node (lf 29139004465157) (lf 11585104751532957909034) (lf 1007699) (lf 29139004465157)) (node (lf 87421711769747) (lf 11953940565911115702276) (lf 3244303) (lf 87421711769747)) (node (lf 15369281699) (lf 14564384981) (lf 3342667) (lf 15369281699))) (node (node (lf 9731907717) (lf 4362477585) (lf 15638257893) (lf 139649520484396)) (node (lf 117108525670533) (lf 105565599924380) (lf 1900760) (lf 117108525670533)) (node (lf 10805829783) (lf 876635) (lf 3522845) (lf 10805829783)) (node (lf 56628540203047) (lf 6241820701) (lf 3277151) (lf 56628540203047))) (node (node (lf 1433745) (lf 12550840499) (lf 1941613) (lf 125358553464916)) (node (lf 118207768879251) (lf 69823216672799) (lf 1720444884026638398) (lf 118207768879251)) (node (lf 4362346521) (lf 14430150867) (lf 3522869) (lf 4362346521)) (node (lf 15637815461) (lf 122610177982622) (lf 3359079) (lf 15637815461))) (node (node (lf 10403111059) (lf 34638307581975) (lf 7449927727) (lf 10403111059)) (node (lf 1261025489527668744) (lf 9371810785588751483038) (lf 3285391) (lf 1261025489527668744)) (node (lf 11476983971) (lf 990910679573217428) (lf 3506497) (lf 11476983971)) (node (lf 129205167022243) (lf 15369789603) (lf 3391859) (lf 129205167022243)))) (node (node (node (lf 11074084997) (lf 16040452267) (lf 13208364209916567371846) (lf 139648178307096)) (node (lf 99516071190675) (lf 12819325107) (lf 679987) (lf 99516071190675)) (node (lf 120409073885339) (lf 116561924366468) (lf 3211543) (lf 120409073885339)) (node (lf 11611185285) (lf 6376104027) (lf 3473749) (lf 11611185285))) (node (node (lf 1155085) (lf 11879686289) (lf 7315742763) (lf 1474612)) (node (lf 1237015) (lf 35738356244527) (lf 8523833403) (lf 1237015)) (node (lf 12819095703) (lf 1925339) (lf 3211559) (lf 12819095703)) (node (lf 12282290339) (lf 121510330736797) (lf 3408225) (lf 12282290339))) (node (node (lf 1140957193) (lf 12282388643) (lf 7315693613) (lf 1753174)) (node (lf 100615985488019) (lf 106115691372703) (lf 141304358756543) (lf 100615985488019)) (node (lf 88521223381137) (lf 981902380739747986) (lf 3506487) (lf 88521223381137)) (node (lf 1044931881714614408) (lf 193520355475488) (lf 3506535) (lf 1044931881714614408))) (node (node (lf 1220629) (lf 11437260579116744491030) (lf 140203773485287) (lf 1220629)) (node (lf 88520954929289) (lf 175926223028272) (lf 3416479) (lf 88520954929289)) (node (lf 1351717) (lf 52232641372183) (lf 3211591) (lf 1351717)) (node (lf 59926672416781) (lf 1053968771944571042) (lf 3449251) (lf 59926672416781))))))
set_option maxRecDepth 524288 in
private def p2487461 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17f623a84d287b703241a6854d0aaa169438b850507b517ee2c485ea8bf30fa421143db8b060f6c1b445f787920f3c36045ef88be1cca2f6c1130d9e033a28dc51b064d179611984928bc710dc1f985dd882e10541a3831e8b8f11fc21245bb89fa16ea2dcc3f5095916c612e82e90d5d16b6125824d09e50e660868105073203aa2c0c24704f515b612382788a6715b4299450d8ada1432001c5b9000513d62f284f48a8317f42a045218bfa14822bdc5fd0b010bb630182ec89df180c27745118c061442029c60100a501c62bd8070803315ec00c45138bfe144a2c4c5ff0b11141e303850682e7181c0b945658c0e15922c6c5c70b59162e2e3858c8a7317bc2f6451d8bde177228bc5ef0b15131630284c4894317ec25045138bf21282283c5f7094111262f18448874b16c41d241738a7205ca038c51d00e1014e289805289f3145c02940198a0e0062001c4f9000513d627a80028deb093c37a456985d215a22d0c21d0b411b6e23a86fe8c17071c0ee4583869a03241c1451f8a46146628c805282cf000c0b3851e8ad3132c27344ef89de000a2b1c3c509cd089e23782268a7715ec2b444ed8c16158a033c0670db5127624e84068323000c0c884ed0c0214ea278c60b0b050bd6089800309e214c2179c2f500b20bca3bdc03902151de61e2838e81c7038c145474b8e9609aa0bcc17b02f212b23bbc03b02091dd60d882788a33179428c4773833e07923b8c28b05120364378476f83860a221d4c3a9074e0e3a16fc2df05ba016a36bc2410dad0bc617782f100b51db61fa84148ed70d341c24769838a120c2134767817e0f141c84765834e10520f8c1f102f91d8e1a983c7070115f62fe857c8ec302fc1c2475f87f612b23aec433064a0cb41c085a50b09171613585f506d1165e1f285c50b8e15dc18043398b2e0ce23adc4eb09691d6607a868906091d5e04a875181ee14b63a8852c8eab091c3a9c09504d51d462e3855504d51b66123827c84430a3414582210db10a1e14381cf04e51d3e12a82728e9b09cc255837885fb0af412782fd0d1a1d2239bc3130e6d1d2e24f83688e93032413d4747887a105a3a2c32508451d0e0df86bc8e83052c1f245298a5217fc2e083e48d7717fc29445158a2a014a2acc24f057a032435d450b8ab2142c2b783008e7f0fa420f473d8d6e0f922c9c59306711cee0a483008e731ac4394473787d2101239ac0dd07250f6e1ed80f28e670c4c21a840a8e630254397c15701e51cb604c872a8d9b1b34204472b876e1ca6189836c8e4f055c180472585760a22391c39b09691c86079871f817e0a2a38ec0e105191c6e04a836a8e33037414540ff81fe076a2cac1bf051113de19c84f70b2907ee10e817703f51c5e2e3852c8d131a24294470987e610e438447158e1a069c0f08415082e0d1c010831e8d1f091c34747138d1a0bfa388c09504e1169630585a48ad7058c120830c85b3014c16c85190bca15aa387c43d034e0782386c1a7063a105a385c0d900b51c260cb84148e0f1144256470581620de2381c3fb038210a20b3c60309dd05960b2805502cd1c061a683828dff0fa421046fd897e0a5a37dc49909a91be634282688def088c10d81e28b3b17fc2ce46f3847a1bca37ac2d104f5164623a848a85db164419c42eb85d60bb402d46f38326076a361c4cb0cd910fe1e584d485cb0ba414542098406082421f81ee85c70b8c172805a8baf1b0c2eb42db85b60a2a378c1c300b51bbe0cb81e08ddb0fcc20945358c0e14d2375c6cb04e1153e0e381e089ff13fc2a746e9813e09ca357c4cb054113fe27f86ae8dcf0c2c25946e5837e097c14645d1848e09b2281c5030ba1138617084e08dc709b4370c68508111b7e2e885ef0b3d1b760e182dd051d1b6e10c86d98272016a29bc23b0386078a281c26f0a06154a284c5090a6d152e2f7854a8daf08ec02d46d58bd2173630385cc8da7173427f85e909251b462df83e48d9f147c297c6030a5d151e30385468d9b126c1b546b187ca166e358859a8d9719d42b845438c06150a34bc6970a691b261ac807c8b9f17fc2e746c7887a12ca362c39709691b0e30585e68d83014c19c85150c06164235fc33f07851af6144828d027e039a1b7c4a706de105a35dc3010d1a09ea35cc43709651a3e164868f05fd1ade2bb86b58b8e1712208c4af08220de2359c39d096d1ac630385be8d5f15c418246ad86ae0e4a34fc6a90bcd1826269869f0c11176e2ff85da8ac314242b046ab887a1052354c60b0c111a9e12a828a8d4b0fcc21c84268d47183c2aec5ff0ab91a8612a81c7051210a421583f9044a121a2d4c60f0bfe16a234fc60b0add155e28485568d3b0d5c1c7469b8a9e181c29345f58a0a1552050c0a106b20dda2c1c5f50941146e2c184fd80a613f428d45a182ee0732282c5050b411a66124826a8d2f181c2b84695873a12d2349c1a504e51a4630585d68d1f09e4346c56f0d17182c2ac46898bfe15ca343c00300a613bc301851489e7000c278c4f309e11a162a986838bde1742340c24904d119fe12382688cfb091c13545798a1215e233dc6070b3519e6001833909e217f42c9467780fe09ca2a8c573048e09a4280c5010aa113ee00184fd09f519d6303854e8ce7127413c4671836e11dc21043b987720f921d9c3b3078e0f7a337c23305fd) (q (ReplayFast.packedGroup 6 0x7a40c1842302e61762250c3850b1a1282224c47103da1122394c3130f6e1ca23d1c58d0ba5140e22f81890a06184a073c26101cd0fd61ac8839095609ca05bc70d063a02dc1fa83bf877e0ef41a0432186f20ddc1a283208f2b096c05182728e87077403282428e3b070c17782888e0f125424b84230fae0e1237bc1dd003e078a241c1c7085610a424186188d5f097c3a145d7847e00dc3b9459584be165205bc70d016e129c1bd448d8f5e0e1223ec5d7091904f60c084f280ef01dc09e42cb859611f426946a3834e079217dc151076e0bea289c4bf0f02093c28946a188de10aa327c2d10d5d18963d18515079e1352309c3e9085e101a17dc7e107bd0b8e405861284ff0324168827f0d4610fa09dc05b05c60c3409d84e284ff093c168827e84270fa4217842082d7056417d829702d6084c343413d827a039a310c091005e03da032c1dd00ca07821c6c1c708760e3431082890952188a310c43b0c42071c11286190c470ca421446198fd2071c30c4621838e0ca440744dd84c20a2411284dd051a01e430c8707090d0e360e3838d0a9f098438e438d887612dc30b87e9038e153c0f081e30dee071c30c8429071a0a34147825f04ba0c24005880d033e0154121461989520fe414484dd090d185e0e3843b101e109c1c684a9051918260d381970015153e21d84b707360e5c2a787e9038e00b4350838d051a0a3c254824504be097415d84270016192423784dd0e2a007c01b81dd05be08a430486170c4618943ab86208c1318640a883030ae219ec32784bf0c11193e333865b0e5a1902304c61902a2182418146198c9e186432584350bfd1a860e3843b101e10a425483fb051a0a24005813f044a00dc02d454f887612dc3f481c704aa0a3414487950a9e0e3440784dd0d41153e0e38255051a10ec25b86bd0206153c41cc1a3032b065400547958876071c12a828d0fd203843ca828900e61d3c0ce883905d20ada41cc3290d41181640083dc89a3125c26845df864a0f2c2ef8495093618123d6c36b093610121f5c3eb0f590906120823b05be016c41bc0d9051d05360a68802826f043409b8108906b071c144483386260daa043c185031a16b4277808704d51e1e0c284f280c301841f140f181de03c43c3826a906315bc393482f86ae0e5c1bb482d82ae0c12415c397096d20a635d85c107c5209e0ee81e3003e00f2412c18504d10e1e2d283868f4b09643d24823810a024c27745fb892617ec1994785880a1e1419648218cf60d9a40fc437096d20762748694903705040754819879a0f1c36048178a2a13e427785ad010609aa24ec49d04d12056192832c9027055c1f2401d803a00940f0481188661642407c43b0855203626e822505ed034607b80f5010a03423dbc7b706651f863f085be8f7710cc19284770f750cc621983250661202e35a83dc872b037439a83950956137c145473f885e11d439f46db885e1b6a404c43d096d0b661e583cd05b11d36059874c900f1f5c1c347ef87260e3c0a0807301c91f8e3f187268abf157c2ae858d0c1e1fba35bc6b707c5143e36787eb0825014e029850f0085201621d84b6900708dc18248018b360d9a3ffc34d07011ff6196841f0ff71a442c2479788b21e5a201c40309251fd622e87f48ff30d5c1ba47f788ea17f426b84bb0bed1fd618884048fe7126c20f44bd897a13423f8c0c90e92127c1c147ef8706125c21f47ed86460e1a3f5c029063d14b629680f287b7091c1ed47e9887612ca3ddc7bb09211f9e34685808fcb054404c83050fc71b2c13547e18cf60da23ddc5d7083d177e20f85df0bb616343078381092e1eea39cc08f02960edc39c43db812a0f6c3a947df869a0da41c0867b0b4d1b7e36f83668c070fa430145f1876e05442f847dd84b21d0a3edc1dd03c2019401e47d9829603ca3ebc58d0bbd17c61f285f109251f46139874d04b609643e847d587e610a23e9c4ab06ed1f4618e800a8f9f0b1c3e6c147060117d62fa826a8eaf055c3ab47cb86021b2c3cd421d872e1a720bbc21d02ed1f260c6826c82ef05dc0fc47c7848e0b2413d47c584aa0a2216dc25d05b5011609181270262011428885148f8715ec2c947c1887a19923dfc08f02960edc21e87390cc907de1bb80270641072e16f82890516072c385417d83ee05f23dec25f04c2002a063c0c701861a1a34fc4d10d3e122a3ddc3cb09a11ee6202849b06cd02d605a800a8f6f145c2cf47b585a2093c37f86a30e911ece27484b2826b0d441b5412d825a04d41ef47b184a60d4428342cf87d61012062c24f018a0b3a3d7c49b08451eb62c987ab87da13ca3d4c2d109a51e9e170828a8f4b096c00542cf859e09ea3d1c2d705aa14520a7c14f07c91e860a883008f3f0ec41ef479d876a0f723cdc0950d31059e0b380d085a712fc1e782d28f3311bc21345138a26183a3cbc45d0b2517fe0a583b70bfd1e5612a830705111e4e23a84d08f2311641f584068f1f0d3c1d8836885a70b4c26a478d805a03da3c5c6cb04d11e2627f86988f0f1b2c18047858b9a161a3c1c5d508111e0625f82c3087d1dfe22584848efb1b5424645ff8bfe12422f8c6b50be11bfe25f843e8d9f0fcc21b84148d5f12fc2fe4607884a10a411184868c0b13442d483808c070c4c204460189f60ce61d883b5067117fe2f886b507c9) (ReplayFast.packedGroup 6 0x782110c0d50dde002c387828505061dc440b830f1019078e21e8667062620320adc34d02a202641db86b080cf1b94192839d0cb6057c033802d0072002c130828d0362070c0e781d500b6045c03e84a70bba199c21883130f5e1fec197406782be1b941ce865b020a078c110867702b610b421e826103860864333800b00ce0fa418981db0f0a067c22f863690e7064c0ed8871847208fc02d486f813e02bc07e886d8dca002a435c3b707ca1d2c2df4869844a19a4433c5df0736197a0f1c10502be08840ad81e30431214e1db885290cb00e400548278386076a33bc15f104d0bee315866505f6069433b486383621eba211c6a90b4a108c32f46f1807202a4378482782b6016a0d6c5a50d5206b41c14423864a108a0afc03b02be0412378c10505ef056c41341e182fe078210cc6f1051d078e12e828105ee08640f146b18d620da2165c4d3059611ec2fb46df87d20c4c36f84088e0f1c1c250474b8cea19ec3a54861873a1952208c3b708211ffe1e587fe812f025c134485f8cbe1e04324485d82d60bfa400c3cb069a18ac3328151076e0c4c40083de8dff0f2c37f85a90e01214e358872c844b071c30b843b0449143e32f86590c560f2c4294437886e143a42dc1010441216604e80a90015214e1a6885280570c6c015422182be088242bc27303460c8205dc0a70176002a42ac02d0209214e04c82fa8e0b18d4159862a863b0c743824851838e0902427c1c70482078a426c0390219212e0e3828e909300ec085484782c6057402d484586f200841904045802a0112421c3130f0920be083810d01b600ec02d4743858a1d0a413c15f00b5038e02d82f101c5209617887708ddf06fc3774817834e011c015403d807a185c40f4395872a12d23c5c5b90f1500d60548035021905ae0a3816a90070f5c273477b80721dec0848067004a076a3eec4b70d4310ec1954225885210ac2548289044a1862191c1b106461a8229ec53d04d11f460e386f70f791e6626385b88f27132420b878b86320d023bec31908ce1062172c25d05c91da6265825d09591d9e119882c8d6f055c35b830081cb0d5c07283928ebf09940054743845e0bfa38fc4cb04c61d7a369c4390da51c4e079876707c51be61ba802706ed1b4e1f986090e2a1f6a27fc23309fe1d4a361c43b10551afe3c58304877f0efc31546ab8cbe20bc32c468f85860c02342c43b0d65157e1e5855e87170e2c39b4623848e02543f1453d830a205a24bc159100510461a6809906d1063e1cd88088007000c29e818e87030c941c04097812e09c20d6c4970f25066e059839d0d661f44208819b035a16b61ac800a8b230234138444d904a13ca1fdc24f0b590e26035827c843700b438f80f483e3091c164827883831a143404197885e16420bec4350da505ee30981890df10196155806504c619a415686350c7e0a9c328817d0cca184c0c481c107f617540bd85570cfe0a24323417d80ca19a415682ab0c7e0a9c32881f10d8619b431a823307ee065c21e8415082e0d1c23582ab0c7e0a9c328819702fa06fc32381b107120aec10d4389832e0fdc21e841508960cfc13184ad089a139c08c83d7071212da0f8c635046611d40f8866507ee065c21e8415082e0d1c235817d036206fc347864683e3117c0f843fb8c2617542ab818908be08cc33f864705d219b423a81f084371c4c2b641c183820a9c32841c180ca19a4155863f055a18d430985d50aae062413182f90cfe191c0df828905d2194411981c10cda11d40f8866509d61b1a0f8c613085e1df20e0c45708be19940cb86aa80cb0fec0e0843b085201940bac82b0651019632c821b03e218d421d806502ea13ac3f44175838207c41fd826309961da4175805b0e8604640ba82a080cb07041fd843b084e11bc032817f032e199422f848b8e6610d41c5c5cf0bd6122a10dc3fb038210ec214842704c61ecc25b86170c460e2c25684cd0d7e086c02b88268c470fec0e086228ef304cc07946cb8d9619f234dc69b01e51cfe34886a90e7e1e4c19187788d7f133426584868437086c24341f1838207c234ec5df0cd1185e1cd83288b5b0b4413c41a9867a1afa04bc0970b5906660cc81a9001507c613183fb032607c2072c3570d3a1fbc0a08321000a0392236c1b10f311136266844d05410ff621d861682fb0ff40be446988d20cf42364729886a1ca2039c4a700e509fe25f827e801300243ee473788621cda0bec26302f9171e1fc85c690830bfc18282bf02b213e21b5c325069a0fa421883130812172c2e985a50b1614141c2832f06d602fc016807f021120fe01c870f03ca085c0e6483d815e068c13948219042161a41dc13701d517e634885f88fb303243ec4839864a2036219832c8a17142c2b6480b862a063420447f38b4a1a443f983848fab071c01e453784ba0a2201ec4390fa9007e29b81c3047600f400f81dc8b23117c30986d50b21143e1f984250c0e0cf4225850e807b015c01e85368fc30b7c071805a85cf09740e182e7051101ce1ba8377004e01cc00546138312117c30945df886611d42ef420f841e112c23547d7811e1caa2fcc4310bf11abe00486ae8c0710c430146178c2e12da3dbc15907c91ebe21883e90e8916360d180bb0e9d108e1e5843f092e0e0209fc28d027e0a220c1c67b0e5505ce12783e9036a))) (q (ReplayFast.packedGroup 6 0x15dc04783b701821aec35a872f04960f7c03783a301ea045210cc4cb0c91039e02b871d01ce0862103c12f0ef1037e064869a80f31a9c12a88350b2a02d403c80df0f2a12b40d283ff067e113c40140b58b2a002c05a81a383461d3a021c0bf05c9004e10382050026010a1c5c3d107c50e1e1f5840884e3026c0c3827085a703241e5855f0e9210fc3f8400980120b4a1c0c68b0b890d8e26685b885a7069405d874e8587052404682d3060205fc161435f87de107a161c57303ca1aec3c641e383c60b0a18ac5510e4d078e26782f903c6197c26784eb0fd21a72165c2cb06ed0bfe1ac832085a7052404686eb060106660cc863485971be4052800a85930b24361832a85930e5c07242c3802e196212dc029001508961ba840d0959078630e84cf05f2013a03dc07b03c1022e11288048033022c00c424d82b20e1a003c1a7000d08ae22d822a846310cc1184019862a0062125c1550e79017e219838a801f017c007422b898211220fcc24d045500de01b8816822f098408b41e782c61dda0a9c03b03b50226044824d04d505160a4808f01e5007621e81a50fb600740f38714805f0d8c33e400386261ccc19984050f5a00bc1f680850005028e2bc855705fe0c0411b822f0289027631580a3013901060a980310eb10066020818b005e00643c1411781be045c03e401d803a1f6a091c34d0701041e02c81f881a31a2c35483fb08da134a060c157011e0edc091409d816a18aa00bc4cf05f20d84027861d002e18fc04e824504b6095c12c82550c92002c28b8647097e0d7c006862b056a1c9c31a824b0ade1a2c27686f5052e03040f681e90c01027626782f906c2013c00b863f0c3a055c1648649097e0d7c161862b056a18d4393856f0ae615dc34584ed0d521aec35a885f0f020b4c04e824b076a034412786f5052e0a6406081ed020d0346269846f09aa055c32383fd0cd211ec16584f70062148c068424b8586092a164c4cf05f20d8402780170c7e1874155862b08060edc26782f906c2005c31f804f0c3a055c15d82c90c8e0a2c05f82ab0c56023c294872e887f16a437d4423855219221afc3b705860d7a201c3b706bf0d7c3d04387846e194a007c00f00a5048e182869702450d7e0ab873c8647023c119872f0d1220b2125c8130b9215e43934017802e19420b3c14b10d503d6297851480c3018407a40178cb2013c0b386490586005a0b3c16705760b2412584eb0c8e097436387e90cca0a2c1448669017e06c423a873104261474295424b809e18720b3c04f002f18740ab809506021f8c2b785710ae6126424f82470496093435486750cf61aec21f84d50e361c4439783cf002e059a17dc3b507c90bce21d860a836709340d9404f809e19b2171c7cf019a0f341c3856e84630c142b885730aea19d42c485390cfe100c406422b811217d409642278dc219fa0fbc43b0e05079e2548272800f001c0f34145828a019a0f8c25b0dd1079e21e883e809f0d7c02741e389d61b120cac0b3032a0d64065c273034a215a04bc5df0c89021e0fb87f880cf145427c8087012d013e32c8651009e08ac113863f0cbe0d341e582c900ce192442f84bf049e1bfc289861505c6032c066853b076e0ec437e8299088e041e08985330671019e1a683cb0556095c400840105f5013e11582c901da07c4033804f0a1e0ca432482ad03c5019e1cd880904560df416481f100ce03b431586650626079c1568107096d08ae0338646844f0e6c3ad41f182a2190a0f3c2c90c6a12ec0c4868b0cfe08ac3e341e38c6a197c1e582c90976135c211843d064619a2083c24706fa0b24076810683ab10d422f85e4809f0b24123804e82d7078c313410785e6192425f851f0a9a15bc34c868f05fe01fc0a18229021a041c0ea80bf105e16042ad855d0aca183c14b84d303ce089a027c04f0d621e0406586150af2155c29d8699013608c2027c4bf0592091c28f854d0ade16f434c86810d1e1f3c17f809b011205640b585670aca157430687c7009e07c226bc2c907961a2c2d286a903e21ffc26b81b108de107440786df0cc517162b7866e8457155428085050ae604b4115451f897e091c164868b09da1aa43e3829905a6135403783a30bd912ee2a6856f0cfa1f3c0448686846312fc347885d0d0108ae17f87cf046208ac28f80ce836702242e2404f809e033c0d9851e826b026c3e4412d811204d2027c4fb09ea13bc29180cf00a2013c096862509760ce2343c54d0ade19f433f82ff01360604118822b0d0d1d961db81510ca51b7e0c4817d88be08cc0be85ee8d9708cc32946b18abe1602191c68b0b4a1aa41914677886a0c4c410832c8cd70d341a880ce8ca71cf418143238ada1ffc19184d68b8b0d442e2464381321b2c1804629897e19222d5c0990cf9145e16482c30c85104e190802906f1019e033875a86d70dac3334195816609cc41e8194875b0544429435f89d61a52197c765063e104a110c289017e06c43d78325100d078e2ef862883c30eb41af415b855218d204ec3c90f3d019e11288690cd60e6c330809d0c8221bc04e8641073a196c1a6874f02fe069433384310dbe019c1db862c813b194c1ce865b02b618b403380fd015202744364067864a0e7432d8067017e040c3b585a70b56173428b851d03c6088433383e908620c4c3d784090362) (q (ReplayFast.packedGroup 6 0x20c27a82f50b660a641dd84950fe901060ab824905760afc16080730cd2012c0418077008213e404e80910899027619284350a9a15543f9858b0d6a11c4406831101d101de19280bf01de0a3c19881b10bf21612025c2490d3214b42a680bf0d22218c147401d887a012c052801c80e710ec0e38835095210a2025c1a1087a1df405b8809003a031c3ed836f04c2045c1a0810703f6070c25683bd00b60dec11f804b081e0842006c00f00d2192412480f300ca0e5c362882b10121a84356821d017e03841e284df0b2a199400581570d6e010400683e3057e0b0408d85c880d303cc032800905f203b412e82e905ce0b9441a8073055a01dc0b281570b6207cc105820d090a15a41e2814100b60f5c19d834900d220a410d407385d2165412e883505ca0e5c1ab88090ed201cc1ff82ad0351019600780bb00ca192432382bd013a197a032c00f00ca02ec0ab80cb011a18aa065c647048e045432f4041846e0102063c4650ed902ee07680e501e5007605b800a801f03cc00480ed001e007435780bb0c7d031625284e6817702ec07a401d872e0d5c362882b0d42087426f8595019618fa007c0f30012003c00e8649028a031403f819d056a09cc12286470c56197c15e80c6803b0024154863e801f03cc00486470c7e0ad400e862b001e1adc41583c502931a8410e40c58c7218ec15e824f0189051607680e5872e20ac40486a101c9046e2ab853c81eb06743a740c78e921a3439d40c5818a1d22024c19f009101961568008803b0af4211400980ca055c079801d071a0514004862b0c6a031c200800304660c142b985770d76162435a80f50772197c334863f08b60ecc19286210b2620342be831680130074076806501e605141c68009023505161c683971012046e06386348197095405d80ca818f08cc3b385750a72199422f80c6822b0324296401d80ca000c0ab862b0cb218d432387670ae615dc35d86b5003a18fc04687d90cbe0e5c1ab8712803b1d9c2ba85390ae61aec2b7868b0006196432380ed03aa199421e801d034a20ac0d8865f01921f6413e807f048a09ca083c4a30f25037e0c481c10c25019631a806502421d9c22d84610aee1ad4074406580ca03cc06f832901ea10ec24140df8ece15d429c823301be20aa07ac2330ece15d429c80c7818e19a2079c0030cb103a60ab800307c60f941cf84f70b660eea06fc42d0925031e2198492818b1a2c418409d82ae027205ac1890cfd01963238635016a18fc03280c50cca062418a40c58c7e000c32c8157018a197c04ec0c90139031621e863f072e0d5c25880c50a1602fc0d883930722136c352832a80cb000c32c80ed05760af4324821900ca19940c4867f0a0215cc3b34065887a02dc063806500160d64052826502361b241b182a1020e03a2063c43d016e04841cb8357018e0efc032875f0b7102d631a8003016a055c32c82ab0172192411986cb05fa0ebc35540c786ae0ddc16587ef0e3e0caa062c7e70cdd030606f867c813b1f9c1804043831a1e1a018c3b507620d941c3401782fe05f2001c017000619b2007c1490c8e197c3ec86890601000e00183b70292003c2cb4003801e000c31f81570062191c18087cb0ae6192435d80428063003c31140038c56000c15a863501da1d9c2ba853903aa19940d2801d0e9e06fc04e40038c56055c3238267001e005c1558649049e0c042b785710ae615d42bb868b0cf6173435d85890a721ad43a482fb07ca0ec4018841b0182199421a831303aa000c19684590f860c9a060c62b0556192412780ed0eea0072018c3e30c8e093c3a48669018a09e41e881b5036e16d4018882301ed024e174828880f3088c144400f802e003c336404380861cc2031c1890bdd00c61f1803100f1003e0ab809300c6191c12f826100160974324800f012a09143a985550e2e1534348875101e6030405f82bf001e0aec14781b1038e19a4016800d012a13fc3c48635045208dc0cf81e5018e10b41f887448183024c031864704ba192415f800f012a09143a985550e2e081c28085730d6a141400b84970181024e0ab80630c8e003c04a81150c9203d4049862b0a4e0edc3a54115812a0aec3cd85550e2e1c8207ac15701261aec2b9876701c70ab431a40938c8e025415d872080c7003c1ed800f0eaa14042b985550d6a141412382c7058a005c04a81570eae0c1403180c0810b12441f1846f0ac501e62dd83d080df0af4323404588a6087c242400f8c7e01bc1be82bb01ea1a9c05f807909721324263821906820afc1a18157001e18ac0478145076e149c35d85350cf615cc093836d0ece125c022400f82ae0b0415f82bb0d4e02fc1a68121056a18d43b382330ae215cc2bc87590a8e1aec007872f00fe0214049874f02fe080c0f6829303d219e41d883c7074901e615d86a7017e055c08a8649057e038c15d8078822b0aac154862b064618d207ac647058a03240ab80b501c718ac0478145076e149c35d85350cf615cc2e0812706da1d9c24b83b9008902d615e82ab0c910126024821080df18fc03782bd0cbe0a4415d82f90c8e095435380e10b2a1c7405a800b01c618ac15b87bf0bad01be31f864900de0aec0ab815b05561d9c3158573011e1aec07980bf0d4d030628c85b70f1e0e2a037c647058a0b1c0ab815b05561d9c119862b0ae6) (ReplayFast.packedGroup 6 0xacc31a41af854a19220d1c3c90979051e0a381590a29060e1d8836682d70d9c1a8834f0cf104ce11a84928263092419b81ed098204cc14b813105e9034625f80d0810b017411b815905d602120b1c6910d1619c40db82c50ce50536163827a80cf155c2bc80a3029a1d0c163806682bb083c273413984a20e22079c20d052101e617080f309ca1294263807903f5042e3578329060a06ba062c2f1018a209206ec29509320a6a006c65f0736197c06e86e502ba002c01c810b02c61dec09c81c3038e016c0aa83950019058e06e871905ce12ac0aa873482bb197c2a781c706ba05541cd87348203075436a861281ff08e441340f9815e068a06cc0390ee5025e18884630f0900ee26183530941009601280dd0dba00ec42382ca804b009406a80ff0c12009406c80f90202072c36b8373073a02fc07f817f0cbe060c04b83250ed61e8c30140f9804a03fc0bf81cb02ba058c07c8809096a104c274816a8307177c333416b80ea19841b5865a82bb009406c86d706e6072c33680758bbe197a012c6dd108e00ec085803b073a009201dc0ff039e00ec16f828e804b1b74423810501fe1b7442380750396009432a80978bbe196a03ac4e906e6075c259402585b61924372866d0396216403a83b700fe12fc012832507961f7a03ac16b0c5900961db80ff004a05fc0e5800b0cc2079c03a8433012e18ea07fc1cb03b2057407f8241036206fc14282810216041403f828305f6216443086270d8e074c32e81830bb10bee14280ff05020b2e1cd810a850b09040e181d9050909060ec824106b50a1606c82850ad6016a141c15d039608ee2ef866c81ff08ec07f415d83b2057441282e10ad50766274866d03b20a0c0e1815d108e0b2c32f85df03950b2e06e8849070d0a0e18481db050300ec16f815d0ee1076618381d901b2040c36b84af03c907660ae828a83a7198436d865c82bb07640ae81db03ca03fc1418281061a12bc08540b18cb202c4005415d8482074c3d9815c804f009c3de415d8dae05740ec80d9020a01fc12081d3047a095412284a903961ef40588027082e0b2c32086670a0618da165c255048206c411e822903960b2c31e862f08ea10bc36d845f08f90b2e12081b1047a19940e5847504ba091410983e90bc217642ab85cd0c2618c431984bf0f62141c137834f00861e5c39b41d984c2097c43241cb85fa0bcc17e82cb0076076417d81ca8597082c165439f8c7e18d4031865886b7076c07f803b06b50e462c1861c847708ec4234277836209dc3f681f2871b059420a437583620c3c1d780e906e90da611787ba81e303c41b4438b869a0c9433b438785be1dbc3f0437b8cf617343dc41e7813e03540f34111821e044433c42c185821f321b4c0db07b10386119843508be17c204bc249013209bc2a685550d221aa42828369093611d421080e10bfa06c4392809685df0c140e3854f0651059e04c816685a3115c408422d88ee08b42484293834a07c205bc0b3073a02dc209874e810f0d5c04340e789d20a4a02bc2ef01cd003602b800c81a30b44068437389d20b84186429d8d7a0a7414640ff908e070c07f86dc86e30354172428784ae06520f3c2550dba079c42382df050e0412049c25d01250dbe1fb800a86cb092c30b8300814b063c003843d00721d1c1948223014a06d21b1c10d020a05041afc39b01d50b76151864882c712ac423816305ba1dc21adc2df06190c2618488370dad0d6638586f086970e5c41586a10d590d262d2869109190cae0fe846886470d5c256432182ca083420b4293895e0a4a022c41b00890c5e20d877e81a30344334408b811619a218ac8350cd10c163ea866885e70bcc33441f783ee19a20b5c41b02d5001e20d8006860310dc33442fd90a219a217dc7d10cd10b9e4258668807b00f433442cb909e19a2161c6850cd10afe4028668855b1b4c33442a98c3219a2150c5e30cd10a7626e866885330e3433442938c0e19a2148c6ed0cd10a36407866884fb1fa4334424b903e19a20e5c1cb0cd1088e3678668843f171c334421b8e1219a20e2c1c50cd107260e48668841f11fc33441c7838e19a2106c4390cd1082e21d8668840f106c2d041fb883612120e6c41b039907ce215866883d3109c33441c1885219a20dac4250cd106a61fc866882cb0fcc334415588360caa0a9c6b90cd101860aa8060812302443e4414986e20dcc08640e780b2039a080c84702021b720a2c0390d4504ce124829c8237066c34a4117829220aa08ac3b70e81042612f81bf02a62092083c0d504c2057c41240f389d2138a078c35b071e0f4c02740d786ba035c1c940b786420de400280b6819f09f413c8133019d03be26784ea81d312ac1a587610519038625f87a88197037417240c7811a1f6205dc39d101102de0108040814b0c6c10781e4813b11c41af407784aa1a4a039c1e30cb6000c30f406988ce11941a04065873a0c82020c83b02110076328800f80121872006c847009d0026079800901da003c03280690c92092400686af0652197c0ab801d071a18ac334808d0a5a02fc02086650ea2012c15d80f0808310f4020828b05760bc411f82c2808312a4130870d001500760ab8249000603b4090801d0cca10d402087270d6e15bc2b885730aee0f1c1e684ed0cea173435d86b504d21a6431083e5030a)))) (q (q (ReplayFast.packedGroup 6 0x13e403b80ed0cc900f601e86648027078c33682190c9219640018012802b078c336865900060af416282c70c92086427c80138c3a078c33687c10cca063c194808508660e34190821f068e07da000c6590c7e091c33782bd058a0b1c0008675005e125c27c40018466196431f82c5048e0b1c24b84f9005e154c2a5854d0bd21f9427e85150a22004c0f18001002a061c0d984f2802b091c16282c7092e13e401785530a96155428282330fca13f428a85110026150c1048053013600541b640538a2a150c10480a900a60cd40f74001858a0b1c27c8521048e08cc3f285bf000600040c080a902de07ac0b886d90cd613c404983dc81530814101846100a500be1388089027a09a2009c247076a0ce422d848f088a110c22080130a8a15242788501005d024e1d084c50a3213dc1da87b680e70aac3154039887a066c003803903fa03fc1ac405b82f6097c0df8109027e08aa02cc0e30c5500260f180090cd9015619f83c0809f024c0bb85b0809b0ac4315403580e61942011c3e90862210a00dc26504c6002c02680a904ca097400d803906c5006e026826504ba006c02a80a902be0d7c01a401b809a006c054884c8037006c07184a5009a02f414f84e7009e13a4132825704ba091425484af0736185c31f80a90072041405f80eb00b206ac0fd81c1036207940bf82690a9a1a2c36c864680371294054804d017a0a7c09680e3009e13a4131825d067a0cfc07b815d0782016c0d581cd023204ac00d8023026e12bc0ef412d81520134255839d0fa60c741bc88450291013e054804d017a0a7c132825d094a138c01c81050e46206a026c0e302c2194412b863f009a050c12282330d7e0624332404d84ba013c0548039034e00ac0d381f7000e088a015c04d0055013e17b84a9009e04b40e2820b03d104b617b81f5009e1294254845504ba001c19580e28227133c05e404f85ee0584240804e81ef12040ec40b9817218aa078c3250691036e189826f0dc6155424d8505106502f633680db01e202f408780f70c7e062422f8475091502f633681e30ca2036c07880f70c7e043c1f4842f08ea219c25b86a100ea0c4c02f80d708b2117405e802d00720ccc00585850b0e05a4354867b0b9a068c096880b0cf102f60f68361017a064c0ed81b104261764382867b0e5902f60058211037a211c41781c30179043e0f18651008a197c1cd82be81ef03dc007845f0cbe0e6c15f810b88ea017a07bc1e30ca20df403a804481eb19ec208865e81e3199433680db06c20d942ef80ed831e197a06dc6590cda078c1ce80db05861f742ef864d069603c408b40db8d2a0b0c1ce81a10cbe063c1a5811701b6072a056c0ad0c5503663e784f8819b0a9c31540b3860a0ca41be800d03ad02be24b86c080af02bc426405189da1a2c12482bd04f206ec0288057042a044c2618296814b0594125815301ce074c11140a18a5203da04fc16d07d6064203bc0cd0299007630185d30b160c4c40a400f81ba1944007801d0cb201dc05080af013e12d407e800b014a1b9432340a1801e01ce32c80498006187200ec00f014200740398048803b0284274801c8143028403b80af013e1e9408780dd0ca2078c3368647104a04ec084800a8143028430e800f0cb2037432880b3014b01dc055807f0c560edc0a880a507ca166c39540a580ee027c005819904ea19941fb80a48167028403b80af0c39028600780a101ba03b43258009045d0286001804880ef037432880770006043c30e80a10e9e09cc25480a58cca003c03cc43d014901de050865103c6003c32d865700f2002403b843d04e6186c25480a5814a1772050c00f0cb2028407a864681431944001810b02b6192430e82bd0c560edc0a8810f03e209cc3b28259086a0f94114800b0b7a16fc06c80390d22173410581db07d21cdc0d88489084100c63c8840b0d9a102422e803107da05aa007c00f00930374328400f83c619b400780b30d2a0e7402480a10fa60664139422f80e6192a06cc0d90c6906be0d7863481ff03fc31a422b90e218d2034c0690c6903d607a8634844321cc31a41fd8bae18d20bbc1fd02ed0846379863483ef07f423541ed847a18d20d5c1fd0485067e1088634833b07f415b4193833e18d20bdc1930c6904ee11f8634821f067431a410b856a18d206ec2af0c69020615481c080e3094c087808106aa01c42d78384816f210411784f880f306ac31a4057859a1a2c276856d042a0372024c0b70c6901161be832903ee0f2c26780450c8e0d841a683010cca10d41898605076e18ac02485cd05620acc1cf4049876e18ac2d385870e020e4419980bf02c2216442a404582160a640d0817b087a1994012810b05320df435785df0cda01e402b83c503da129412a826104ba138400582b9008a0c5c11e8049027507b617082210f4d05ee08581ed0531042e08582a70c92048415887050c7e0924115843d02f61992115c10b03db12cc0d0c4e90475042e012837d0416071c15882b303420bcc37b810a8343082c373419b834218d205bc19d03da002415a861d073a066c16180b30e9a05541fa8345016e0f0c1e9821c83db0abc328415782ae156432f41e787de08aa097c12f07c5076626582eb09cd075e17781c70559074e22581b4839f0a9431a41cb87b20cec1d3808682c71d0c0b1856e8387) (q (ReplayFast.packedGroup 6 0x18fc00280030036187402787050296023413e86c50cbe0304323805d009606ba008c005000619940088659002e1964001861d0f7e013c25940178c7e073c3248249076e02640f68025086a1cb439480db0b46167c016817f031a0614284868303ca076c10582070e6e115c22e8459033e044401f81248023000c3828005800a000c006c04f04f9001600b80110006199402782dd009a187425980050c8e1efc32c805d0b1a16543e2800b03a2029c3a74005800a1964362824f085e0fa432f80c9064a05cc00e80370032025c006401d83ce176c04e4005885e001200bc6650c7e06240088003002e184c2ea85570b22187200bc63f019a037c32440118cca000c008804f009a006c39186590cbe0edc1c540118c7e000c33286130ba61414008872d017900463328003004a00443234015819a1922008c0bd048e01f421783e90c26174c2c5845f03120c4c04983330cbe00b41cd810d00fe1b8a006c03b0cf100161f487d70626168c2cf85090d06180c20282010025000e328800d000600143328011046618740ea85f30af220b2008c0e10cb20e74143808880071944029801100061944002866500f6005432c8647002e1d3a001c0110ca2000c00e827501ca01cc32481570c3900760088003002b02e41fa839d00ca015c0ca40038cb20044328800500e6192415e80030cca08cc22f817d031610d418981d50bf617cc2f485790b9a0dec18182cf06720564286803280231944006c0050cca18fc004800d0c3a0404161400d800a18fc32c86650dbe1942002c6510012003c31f86510c3a199400882c3073a00140a880150c8e0034192801d0b1e16bc2e485e110720f941ba87ae803b0fa41b483250c8e054421785790146007424b82bb05b219241f180bf0b7900560a88665058610bc13a816300ce17242f08015064a0f8c1dc8231013a08dc40c40158d661a8434a839d06c2197c00a811706ae035c1a5805500d202c407d81790441001633282c307d20e7405680050c8e003402c832506d2192400e858f0b5e178441c87af061e06c40748378803b092421783e90af2155c24b82c104d609a427c8185016e1504036806b03721c1a002c39d015a0014161866504ea00742c785c9002a0df4198802d008100561ce800506c2197c355811706ae0ebc1e28069108a00541f0401d848e09d42bc85570ac2125c024867d0cfe010c035827b00b201ba008c6510cca196400e843500210076323861d001a1964007863f0cca022c1a68313064a00740fc875d0046010c0614011801e18fc1d6800f0c7e00441f48247062607e4113818d030a010c27a8523007a00c42bc8050807b091c39b80230126017c2e5841d0d16033a008c24704160c4c00881f9006215e42ab80c480630c4c2d185d500561e5c02180db013600c2008c247062607e40088229092617cc2f485eb0aae19ec2e6837b016a04d40158405076a027a008c31303f209d402c806f007a0ec41da80470b1e17541998733080a004404f40478af2011c028403d86260dec12685710ab6161c2df80490b020cb41ee857b0079011e2ab85610cfa19fc0bf8043008e0772062c4970cfe010c02440b78582010c05b40c3878e1e5a05fc25d017e0c52023c1b1027100e602380390681016e02d8536817f097402d8085051202fc0d880f0810b016c145405780ae02143e9406f80de192205ec01b0cb102ee0da844b01cd001600282fe816b14042e7849c815f08340e980f281571aa42d280c9079602ac1c1846f09a102ae2d2868b01920f2c16982770db102a612a81c7053902960d6852480f30e4c0a0807881270c94011408982420672042c1290c5501f60b0862a80f702ac3154079899e0f6203bc4cf090d01c6107866c80d30f54336405d85c219b202dc2e90cd9015626c866c809f13a43364047899219b201cc4c70cd90076218801c806f030c0384013876e004a017c20d014900ae1a78182803f009400f401b903a02f2000c053000218ac0a8843d031e1acc32c83b701ea1b42000c0530012078433680370036000406582e905ca0dc40718809017620942ca885b01fa040c00581a70056011c017804f00aa04aa017c11f00f61e641a0400180a602ec01b80e30cb2191c12380010ab61a2c33a856f005d00061338000806f00e4119864900a600240f0866d08020be43e0818f0d66197c32c805b011610cc19280370b0a16242d285eb03ce048c3b1822d0922124c1e283cd08de1184062805d0d8100de045818f0cbe0cc441c802d061e1bbc42c81070016051401b870f042e06aa02dc2670c8e0af41c080008073014c00481e10cda01a4323808b00b600e442c8107001501a613a805308021f040c7880903361acc32f8659069a01dc2198007064a058c2ee82e307ce129c25483f70016216403c841900d2047403e80d3020608ac0f24079864a10cc187831f10721d743fe83430b1e0f1c2388579015d01de0cd816500f1014e004861c805f00bc028c49700931d0c06c403d86fe0c9a00ac1430731004e047814b024d000632c863f048e00042b785710aea15dc27686750a721ad42d58271016a0224134802f02fe060429884ef09f614fc00a856d002604c40288339036e051c1f240138c7e00042ba85390aee1ad432c85710cea02d4123802f04d205fc00a856d0362004c024803d036e) (ReplayFast.packedGroup 5 0x4002863f04160144023817f0ba200542a6403f800a1962005c0f9007e002c0e4805b011100fe12a80d5010a0222014c257000a01441058019107a00e200ac0d10029005e00c8044800b0b0c0028001002e18740028001001a001400080290416014413e8175017612da014c04500aa00a410580050002014413e8049105605d425b85ad04b606d4073833f08a200fc13286490c8e1ed432f405d801e000632880010c7d0016007805d0056001202ec20b02ea0064017400386de000a02cc0af000500060008002805f00bc00140578336000a02ac0f30005014e149800280a30594001404b8236000a024c21b0005011e1508002808b088c00140438642000a020c18f000500fe3c58002807b0cbc001403b844a000a003c007000500e62ee8002806f1b1c0014033834e000a018c31b0005007e20c8002803710f40014019834a000a008c0b3000500160018165041a1c343d2800302ca08340d28011082e0ca418c80048023000c0b2820d034a088c20b81b5063201c40fb400580720c8a001c019000a0044001815500ea0e5c1ab8023003a0cec04340118006007c01540058032191c01b80050c7e000c01580310066000c015801b00220b2432f4011800600441e580c70192029201bc647000a18fc001802b006200cc0018011041620ac32f80c701561492002c0030056001406e401180060044015401f838e082c00f8175038207cc0d480768067196400d861c80630d8400c402b83c61942013c7d3004e1fe2011c3a9003b01e41c740198006078c00c86650cb2187439c80050e0a194200cc6590032043c00140198cb2199421883e90006078c3288025000a003c31f847500be117422c864700220edc39685990b3a1a442e08671029e17dc1ee40118e0a0016002800303c61944332845f0022006c21a8019003a09f415f820b072e05d40548646803b000c0f18651000a0044332845f102201d42f38357072e1cfc15186288033078c328801b04ea039419480750546187432f8649079612fc13f869f036211bc14640118cb2000c00281e30ca2199400882bf008a197c1cd861d0e720132008c66508be042c0014005800a18fc00181e30ca219940088647032e005e10581c702ea007c040828c8023000c0f18651000a006c31f80110cca062422f82470c3a065c15f820b072e197c1e580ab01920b4c292854d0b7a172c03082d505ae09b4048840709f2020c3d540058c7e1994001819703c61944008818908be1964022831300c6122c2e985cf08f211cc2c585050d6a17ac196802b02660012008c4350cc90016193851b0afe0f3c3ce82ec8007001400786650022))) (q (ReplayFast.packedGroup 4 0x1400a800b01ba055430e801d0022005c33d865900421efc1db808f022a0db42e1830f0a720064168801e801700340898647002a0a8c324800b0c2a18442848539000a005440884750866124430e801b003a003c41581ff0cb2004c0264021809a005600a800c803b01d40024015800a00540208074802b187400e80150c7e00840b38658804319640088675019a18fc3cd8648803b187400a80050c7e10cc23a8659012a1c140a583b70bfe1efc0508229005a015c0f24015800a055400a8075002f08741ab83971056007401183ab004e00ea00ac00502aa01d41ab839700461fbc1bb4011800a10cc2df85e90c1a001423a81a310221244116846108b608d43fb86c10bee04ba006c04f006d002e3278005800a00340088651000201740158659046600d40058765005201ba008c20b000a014425984b700220054002800d0cb20edc30e808f02960f942df867b06da0c3c00c8042802b18fc00a803f001a059c30e40118c2e06d4073833d089600f2006c011001a003c105800500a2008413e801501de12dc30b8019002e06d4021803900e200c40fb4021800a00340268034801b0004006801584160014028827d096e185c073802f067a1fac02c400d8002003431f803f0c3a02543238001041609f400a80330086008418581e4802b) (q (ReplayFast.packedGroup 1 0xe001800c8003002c000400980a60022003c0f90011001600280070011003601c800b0012012c00040098c3a0024328800b801a003c012800a801f) (ReplayFast.packedGroup 0 0x2001400380090032006c00140058002002400c801b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487461 : (runProg 6 (evenMask 217) (s2487461,get4 s2487461 0) p2487461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h62 h64 h84 h92 h94 h100 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u124 := (R (R (R Z4165 u60 60) u62 62) u126 126)
  have good : Claims4 f s2487461 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1095,Z2541,Z3866⟩,⟨Z441,Z1378,Z2847,Z441⟩,⟨Z579,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3333,Z579⟩,⟨Z869,(R (R Z2191 u44 44) u59 59),Z3645,Z869⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1172 71),(R Z2616 u59 59),Z3962⟩,⟨Z470,Z1499,(R (R (R u57 Z2929 57) u58 58) u59 59),Z470⟩,⟨Z652,(R (R Z1761 u97 97) u100 100),Z3425,Z652⟩,⟨(R u84 Z903 84),(R u37 Z2290 37),Z3713,(R u84 Z903 84)⟩⟩,⟨⟨Z264,(R u84 Z1225 84),(R u37 Z2712 37),Z4033⟩,⟨Z496,Z1556,(R u57 Z3123 57),Z496⟩,⟨(R u71 Z749 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3501,(R u71 Z749 71)⟩,⟨(R u84 Z947 84),(R (R Z2376 u112 112) u126 126),Z3760,(R u84 Z947 84)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1277 121),(R u56 Z2769 56),Z4146⟩,⟨Z535,Z1586,(R Z3259 u123 123),Z535⟩,⟨Z796,Z2117,Z3579,Z796⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3792,(R (R u84 Z1020 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1102 u30 30),(R Z2565 u58 58),Z3880⟩,⟨Z450,(R (R Z1389 u92 92) u123 123),(R u56 Z2863 56),Z450⟩,⟨(R Z596 u92 92),Z1641,Z3339,(R Z596 u92 92)⟩,⟨Z882,Z2197,Z3654,Z882⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R Z2644 u123 123),Z3975⟩,⟨Z477,(R u94 Z1531 94),(R u121 Z2943 121),Z477⟩,⟨(R u94 Z694 94),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3434,(R u94 Z694 94)⟩,⟨Z907,(R u101 Z2307 101),Z3719,Z907⟩⟩,⟨⟨Z285,(R u57 Z1242 57),Z2722,(R (R Z4063 u62 62) u126 126)⟩,⟨Z503,Z1560,(R u121 Z3143 121),Z503⟩,⟨Z770,(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3530,Z770⟩,⟨Z958,(R u48 Z2385 48),Z3764,Z958⟩⟩,⟨⟨Z386,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2801 u120 120) u126 126),(R (R Z4160 u62 62) u126 126)⟩,⟨(R Z544 u67 67),Z1592,(R u124 Z3297 124),(R Z544 u67 67)⟩,⟨Z811,(R (R Z2140 u44 44) u58 58),Z3596,Z811⟩,⟨Z1028,(R u57 Z2490 57),Z3827,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1125,Z2583,Z3884⟩,⟨Z454,Z1447,(R (R u56 (R Z2884 u40 40) 56) u64 64),Z454⟩,⟨Z609,(R u36 Z1724 36),Z3373,Z609⟩,⟨(R Z887 u20 20),(R Z2219 u123 123),Z3663,(R Z887 u20 20)⟩⟩,⟨⟨(R u36 Z159 36),Z1196,(R u36 Z2650 36),Z4001⟩,⟨Z481,(R u94 Z1538 94),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z481⟩,⟨(R u7 Z719 7),(R (R (R u36 Z1843 36) u40 40) u44 44),Z3445,(R u7 Z719 7)⟩,⟨Z917,(R u48 Z2330 48),Z3741,Z917⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1251 57),(R u101 Z2740 101),(R (R Z4077 u62 62) u126 126)⟩,⟨(R Z519 u3 3),Z1566,(R (R Z3232 u59 59) u64 64),(R Z519 u3 3)⟩,⟨(R u48 Z774 48),(R u57 Z2074 57),Z3566,(R u48 Z774 48)⟩,⟨(R u84 Z1000 84),(R Z2408 u39 39),Z3780,(R u84 Z1000 84)⟩⟩,⟨⟨Z410,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u56 Z2807 56),Z410⟩,⟨Z551,Z1598,Z3321,Z551⟩,⟨(R u1 Z830 1),Z2154,Z3615,(R u1 Z830 1)⟩,⟨Z1054,(R u57 Z2503 57),Z3831,Z1054⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1163 71),(R Z2593 u122 122),Z3945⟩,⟨Z459,(R Z1470 u30 30),(R u57 Z2925 57),Z459⟩,⟨Z628,Z1755,Z3386,Z628⟩,⟨Z895,Z2253,Z3707,Z895⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1209 84),(R u84 Z2677 84),Z4017⟩,⟨Z485,(R (R u94 Z1551 94) u126 126),Z3105,Z485⟩,⟨(R u71 Z739 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3479,(R u71 Z739 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R u48 Z2344 48),Z3756,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1270 121),(R u56 Z2754 56),(R (R Z4138 u62 62) u126 126)⟩,⟨Z525,Z1579,Z3240,Z525⟩,⟨(R u48 Z778 48),(R u121 Z2100 121),Z3572,(R u48 Z778 48)⟩,⟨(R u84 Z1012 84),(R (R Z2432 u103 103) u112 112),Z3786,(R u84 Z1012 84)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z1363 u28 28) u59 59),(R u56 Z2815 56),(R u65 Z428 65)⟩,⟨Z573,Z1606,Z3325,Z573⟩,⟨(R u65 Z851 65),(R Z2167 u122 122),Z3619,(R u65 Z851 65)⟩,⟨(R Z1072 u69 69),(R u121 Z2525 121),Z3837,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1097 u30 30),Z2560,Z3868⟩,⟨Z443,Z1381,Z2850,Z443⟩,⟨Z581,(R (R Z1630 u30 30) u64 64),Z3335,Z581⟩,⟨Z871,(R (R Z2193 u44 44) u59 59),Z3651,Z871⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1174 71),(R Z2618 u59 59),Z3965⟩,⟨Z472,(R u94 Z1527 94),(R u121 Z2939 121),Z472⟩,⟨(R Z675 u30 30),Z1765,Z3427,(R Z675 u30 30)⟩,⟨(R u84 Z904 84),(R u37 Z2291 37),Z3715,(R u84 Z904 84)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1232 u120 120),(R u37 Z2714 37),Z4034⟩,⟨Z497,Z1557,(R u57 Z3124 57),Z497⟩,⟨Z758,Z1905,Z3519,Z758⟩,⟨(R u84 Z948 84),(R (R Z2379 u112 112) u126 126),Z3761,(R u84 Z948 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1279 121),Z2772,Z4153⟩,⟨Z538,Z1588,(R Z3260 u123 123),Z538⟩,⟨Z801,Z2124,Z3589,Z801⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3805,(R (R u84 Z1021 84) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u94 Z1104 94),(R Z2567 u58 58),Z3881⟩,⟨Z451,(R (R Z1390 u92 92) u123 123),(R (R u56 (R Z2880 u40 40) 56) u64 64),Z451⟩,⟨(R Z597 u92 92),(R u94 Z1647 94),Z3341,(R Z597 u92 92)⟩,⟨Z883,Z2198,Z3656,Z883⟩⟩,⟨⟨Z87,Z1184,(R Z2645 u123 123),(R (R Z3978 u62 62) u126 126)⟩,⟨Z478,(R u94 Z1532 94),(R u121 Z2944 121),Z478⟩,⟨Z700,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3436,Z700⟩,⟨Z908,(R u101 Z2316 101),Z3721,Z908⟩⟩,⟨⟨Z287,(R u57 Z1244 57),(R u101 Z2729 101),Z4070⟩,⟨Z509,Z1562,(R u121 Z3144 121),Z509⟩,⟨(R u48 Z771 48),Z2064,Z3531,(R u48 Z771 48)⟩,⟨Z961,(R u48 Z2388 48),Z3775,Z961⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2803 u120 120) u126 126),Z4161⟩,⟨(R Z545 u67 67),Z1594,(R (R (R Z3314 u112 112) u120 120) u126 126),(R Z545 u67 67)⟩,⟨(R u1 Z817 1),(R (R Z2141 u44 44) u58 58),Z3610,(R u1 Z817 1)⟩,⟨Z1030,(R u57 Z2493 57),Z3828,Z1030⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u7 Z1132 7),(R Z2588 u122 122),Z3885⟩,⟨Z455,Z1461,(R (R u56 (R Z2885 u40 40) 56) u64 64),Z455⟩,⟨(R Z621 u5 5),(R u36 Z1726 36),Z3382,(R Z621 u5 5)⟩,⟨(R u84 Z891 84),(R Z2220 u123 123),Z3665,(R u84 Z891 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u56 Z1197 56),(R u56 (R u36 Z2653 36) 56),Z4008⟩,⟨Z482,(R u94 Z1540 94),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z482⟩,⟨(R u7 Z722 7),(R (R (R u36 Z1844 36) u40 40) u44 44),Z3449,(R u7 Z722 7)⟩,⟨Z928,(R u48 Z2333 48),Z3746,Z928⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1254 57),(R u101 Z2742 101),Z4078⟩,⟨Z520,Z1569,(R (R Z3233 u59 59) u64 64),Z520⟩,⟨Z775,(R u57 Z2076 57),Z3568,Z775⟩,⟨(R u84 Z1003 84),Z2420,Z3782,(R u84 Z1003 84)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1338 u92 92) u122 122),(R u56 Z2808 56),(R u65 Z415 65)⟩,⟨(R (R Z569 u28 28) u44 44),Z1601,Z3322,(R (R Z569 u28 28) u44 44)⟩,⟨Z833,Z2161,Z3616,Z833⟩,⟨Z1058,(R u121 Z2516 121),Z3832,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1165 71),Z2594,Z3951⟩,⟨Z460,(R Z1471 u30 30),(R u57 Z2926 57),Z460⟩,⟨Z631,Z1757,Z3390,Z631⟩,⟨Z899,(R u124 Z2259 124),Z3708,Z899⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1213 84),(R u124 (R u84 Z2682 84) 124),Z4026⟩,⟨Z486,Z1553,(R u57 Z3116 57),Z486⟩,⟨(R u71 Z740 71),(R u101 Z1891 101),Z3488,(R u71 Z740 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2354 u62 62),Z3757,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1271 121),(R u56 Z2757 56),Z4139⟩,⟨Z526,Z1580,Z3245,Z526⟩,⟨Z785,(R u121 Z2102 121),Z3574,Z785⟩,⟨(R (R u84 Z1017 84) u92 92),(R u48 Z2439 48),Z3787,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z1364 u28 28) u59 59),Z2817,(R u65 Z431 65)⟩,⟨Z574,Z1614,Z3327,Z574⟩,⟨(R u65 Z853 65),(R Z2168 u122 122),Z3620,(R u65 Z853 65)⟩,⟨(R Z1075 u69 69),(R u121 Z2529 121),Z3840,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1098 u30 30),(R Z2562 u58 58),Z3870⟩,⟨Z444,Z1384,(R (R Z2855 u103 103) u120 120),Z444⟩,⟨(R Z593 u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3337,(R Z593 u92 92)⟩,⟨Z873,(R (R Z2194 u44 44) u59 59),Z3652,Z873⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1175 71),(R Z2641 u123 123),Z3971⟩,⟨Z473,(R u94 Z1528 94),(R u121 Z2941 121),Z473⟩,⟨(R Z677 u30 30),(R u36 Z1773 36),Z3432,(R Z677 u30 30)⟩,⟨(R u84 Z905 84),Z2299,Z3716,(R u84 Z905 84)⟩⟩,⟨⟨(R Z270 u5 5),Z1235,(R u37 Z2716 37),Z4042⟩,⟨Z499,Z1558,(R Z3129 u62 62),Z499⟩,⟨Z761,(R u101 Z1936 101),Z3527,Z761⟩,⟨(R u84 Z950 84),Z2382,Z3762,(R u84 Z950 84)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1280 121),Z2786,(R (R Z4156 u62 62) u126 126)⟩,⟨(R Z540 u67 67),Z1589,(R Z3262 u123 123),(R Z540 u67 67)⟩,⟨(R Z807 u112 112),Z2135,Z3591,(R Z807 u112 112)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3823,(R (R u84 Z1022 84) u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z1110 94),Z2570,Z3882⟩,⟨Z452,(R (R Z1391 u92 92) u123 123),(R (R u56 Z2881 56) u64 64),Z452⟩,⟨(R Z598 u92 92),(R Z1657 u92 92),Z3359,(R Z598 u92 92)⟩,⟨Z884,Z2205,Z3658,Z884⟩⟩,⟨⟨Z141,(R u56 Z1186 56),Z2647,Z3979⟩,⟨Z479,(R u94 Z1534 94),(R (R (R u121 Z2945 121) u122 122) u123 123),Z479⟩,⟨(R u7 Z710 7),(R (R (R u36 Z1839 36) u40 40) u44 44),Z3437,(R u7 Z710 7)⟩,⟨Z910,(R u101 Z2320 101),Z3722,Z910⟩⟩,⟨⟨Z291,(R u57 Z1245 57),(R u101 Z2736 101),Z4071⟩,⟨Z512,Z1564,(R u121 Z3149 121),Z512⟩,⟨Z772,(R u57 Z2067 57),Z3563,Z772⟩,⟨(R Z969 u67 67),(R u48 Z2389 48),Z3776,(R Z969 u67 67)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z1312 u28 28) u58 58),(R (R Z2805 u120 120) u126 126),(R (R Z4167 u62 62) u126 126)⟩,⟨Z546,Z1595,Z3317,Z546⟩,⟨(R u1 Z821 1),(R (R Z2143 u44 44) u58 58),Z3613,(R u1 Z821 1)⟩,⟨Z1032,(R u57 Z2497 57),Z3829,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1141 7),(R Z2589 u122 122),Z3886⟩,⟨Z456,(R Z1468 u30 30),(R u57 Z2923 57),Z456⟩,⟨(R Z625 u5 5),(R u36 Z1728 36),Z3384,(R Z625 u5 5)⟩,⟨(R u84 Z892 84),(R Z2221 u123 123),Z3666,(R u84 Z892 84)⟩⟩,⟨⟨Z178,(R u56 Z1198 56),(R u56 (R u36 Z2659 36) 56),(R (R Z4015 u62 62) u126 126)⟩,⟨Z483,(R u94 Z1543 94),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z483⟩,⟨(R u7 Z723 7),(R u37 Z1876 37),Z3452,(R u7 Z723 7)⟩,⟨Z932,(R u48 Z2340 48),Z3752,Z932⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1265 121),Z2748,Z4132⟩,⟨Z522,Z1571,(R (R Z3234 u59 59) u64 64),Z522⟩,⟨(R u48 Z776 48),(R u57 Z2080 57),Z3569,(R u48 Z776 48)⟩,⟨(R u84 Z1006 84),Z2427,Z3783,(R u84 Z1006 84)⟩⟩,⟨⟨(R u65 Z421 65),Z1341,(R u56 Z2811 56),(R u65 Z421 65)⟩,⟨(R (R Z571 u28 28) u44 44),Z1602,Z3323,(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z843 65),(R Z2164 u122 122),Z3617,(R u65 Z843 65)⟩,⟨Z1064,(R u121 Z2519 121),Z3833,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1167 71),Z2613,(R (R Z3958 u62 62) u126 126)⟩,⟨Z467,(R Z1472 u30 30),(R u57 Z2927 57),Z467⟩,⟨Z632,Z1758,Z3410,Z632⟩,⟨(R u84 Z901 84),(R u124 Z2265 124),Z3710,(R u84 Z901 84)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u84 Z1219 84),(R u124 (R u84 Z2688 84) 124),Z4028⟩,⟨Z491,Z1554,(R u57 Z3117 57),Z491⟩,⟨(R u71 Z742 71),(R u101 Z1892 101),Z3495,(R u71 Z742 71)⟩,⟨(R u84 Z944 84),Z2362,Z3758,(R u84 Z944 84)⟩⟩,⟨⟨Z334,(R u121 Z1274 121),(R u56 Z2765 56),Z4141⟩,⟨Z529,Z1584,Z3246,Z529⟩,⟨Z790,(R u121 Z2106 121),Z3575,Z790⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3789,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z436,(R (R Z1365 u28 28) u59 59),Z2824,Z436⟩,⟨Z576,(R (R Z1627 u28 28) u30 30),Z3328,Z576⟩,⟨Z859,Z2170,Z3635,Z859⟩,⟨Z1076,(R u121 Z2532 121),Z3854,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1100 u30 30),(R Z2563 u58 58),Z3875⟩,⟨Z446,(R Z1388 u92 92),(R (R Z2856 u103 103) u120 120),Z446⟩,⟨(R Z595 u92 92),(R u94 Z1636 94),Z3338,(R Z595 u92 92)⟩,⟨Z881,(R (R Z2195 u44 44) u59 59),Z3653,Z881⟩⟩,⟨⟨(R u65 Z70 65),Z1177,(R Z2642 u123 123),Z3972⟩,⟨Z476,(R u94 Z1529 94),(R u121 Z2942 121),Z476⟩,⟨(R Z678 u30 30),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3433,(R Z678 u30 30)⟩,⟨(R u84 Z906 84),(R u101 Z2304 101),Z3718,(R u84 Z906 84)⟩⟩,⟨⟨Z284,(R u57 Z1239 57),(R u37 Z2719 37),(R (R Z4048 u62 62) u126 126)⟩,⟨Z500,Z1559,(R u121 Z3142 121),Z500⟩,⟨(R u48 Z768 48),(R u101 Z1937 101),Z3528,(R u48 Z768 48)⟩,⟨(R u84 Z952 84),(R u48 Z2383 48),Z3763,(R u84 Z952 84)⟩⟩,⟨⟨(R u71 Z368 71),Z1288,Z2798,Z4157⟩,⟨(R Z541 u67 67),Z1590,(R Z3263 u123 123),(R Z541 u67 67)⟩,⟨(R Z810 u112 112),(R (R Z2138 u44 44) u58 58),Z3593,(R Z810 u112 112)⟩,⟨Z1023,Z2488,Z3826,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u94 Z1117 94),Z2573,Z3883⟩,⟨Z453,(R (R Z1392 u92 92) u123 123),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z453⟩,⟨Z605,Z1712,Z3372,Z605⟩,⟨(R Z885 u20 20),(R Z2217 u123 123),Z3660,(R Z885 u20 20)⟩⟩,⟨⟨(R u36 Z156 36),(R u56 Z1191 56),(R u56 Z2648 56),Z3999⟩,⟨Z480,(R u94 Z1537 94),(R u124 Z3095 124),Z480⟩,⟨(R u7 Z713 7),(R (R u36 Z1842 36) u44 44),Z3443,(R u7 Z713 7)⟩,⟨Z915,Z2329,Z3724,Z915⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1248 57),(R u101 Z2738 101),Z4073⟩,⟨(R Z515 u3 3),Z1565,Z3211,(R Z515 u3 3)⟩,⟨(R u48 Z773 48),(R u57 Z2070 57),Z3564,(R u48 Z773 48)⟩,⟨(R u84 Z999 84),(R u48 Z2392 48),Z3778,(R u84 Z999 84)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1313 u30 30) u58 58),Z2806,(R u1 Z398 1)⟩,⟨Z548,Z1597,Z3319,Z548⟩,⟨(R u1 Z823 1),Z2145,Z3614,(R u1 Z823 1)⟩,⟨(R Z1049 u5 5),(R u57 Z2499 57),Z3830,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1161 71),(R Z2591 u122 122),Z3939⟩,⟨Z457,(R Z1469 u30 30),(R u57 Z2924 57),Z457⟩,⟨Z626,(R Z1737 u33 33),Z3385,Z626⟩,⟨(R u84 Z894 84),(R u124 Z2252 124),Z3670,(R u84 Z894 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u56 Z1202 56),(R u124 Z2675 124),Z4016⟩,⟨Z484,(R (R u94 Z1550 94) u126 126),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z484⟩,⟨(R u71 Z736 71),(R u37 Z1885 37),Z3458,(R u71 Z736 71)⟩,⟨Z935,(R u48 Z2342 48),Z3754,Z935⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1268 121),Z2753,Z4134⟩,⟨Z523,Z1572,(R (R Z3236 u59 59) u64 64),Z523⟩,⟨(R u48 Z777 48),(R u121 Z2093 121),Z3570,(R u48 Z777 48)⟩,⟨(R u84 Z1009 84),(R (R Z2430 u103 103) u112 112),Z3784,(R u84 Z1009 84)⟩⟩,⟨⟨(R u65 Z424 65),Z1358,(R u56 Z2813 56),(R u65 Z424 65)⟩,⟨(R (R Z572 u28 28) u44 44),Z1603,Z3324,(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z849 65),(R Z2166 u122 122),Z3618,(R u65 Z849 65)⟩,⟨Z1067,(R u121 Z2523 121),Z3835,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1171 71),(R Z2615 u59 59),Z3959⟩,⟨Z469,(R u94 Z1474 94),(R u57 Z2928 57),Z469⟩,⟨Z635,(R (R Z1760 u97 97) u100 100),Z3424,Z635⟩,⟨(R u84 Z902 84),(R u37 Z2278 37),Z3712,(R u84 Z902 84)⟩⟩,⟨⟨Z247,(R u84 Z1220 84),(R u37 Z2710 37),(R (R Z4032 u62 62) u126 126)⟩,⟨Z493,Z1555,(R u57 Z3118 57),Z493⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),Z3500,(R u71 Z748 71)⟩,⟨(R u84 Z945 84),Z2373,Z3759,(R u84 Z945 84)⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z1276 121),(R u56 Z2766 56),(R (R Z4145 u62 62) u126 126)⟩,⟨Z531,Z1585,Z3247,Z531⟩,⟨Z795,(R Z2112 u97 97),Z3578,Z795⟩,⟨(R u84 Z1019 84),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3791,(R u84 Z1019 84)⟩⟩,⟨⟨Z440,(R Z1367 u59 59),Z2843,Z440⟩,⟨Z577,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3331,Z577⟩,⟨Z864,Z2188,Z3644,Z864⟩,⟨Z1092,(R Z2537 u97 97),Z3861,Z1092⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487461 ok2487461)
