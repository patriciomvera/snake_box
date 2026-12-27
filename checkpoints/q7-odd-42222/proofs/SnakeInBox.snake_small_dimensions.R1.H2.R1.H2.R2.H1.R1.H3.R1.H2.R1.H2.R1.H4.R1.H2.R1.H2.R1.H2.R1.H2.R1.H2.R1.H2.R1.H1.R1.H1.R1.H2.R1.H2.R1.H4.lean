import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 125907571875973) (lf 1071984270166999238)) (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 1712335) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 109963242962996) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 48934106603545) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 17047289928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810925) (lf 139103053766813) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (lf 125906229469349) (lf 1646665) (lf 7047258153)) (node (node (lf 3288604689) (lf 109961632350236) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488486564) (lf 1728595) (lf 1007667)) (node (node (lf 118208171548823) (lf 13893025846) (lf 118208171548823) (lf 118208171548823)) (lf 65424633159703) (lf 123709622509781) (lf 3162383)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (lf 103915996946589) (lf 12913148743045081579550) (lf 3342663))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 48933972254741) (lf 1693419988264484952)) (node (node (lf 88520954912905) (lf 123157785346106) (lf 88520954912905) (lf 88520954912905)) (lf 1482905) (lf 136904298930377) (lf 3244315)) (node (node (lf 15100813471) (lf 138553766936676) (lf 15100813471) (lf 15100813471)) (lf 140200551866527) (lf 6913040483) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 15436144742) (lf 92919001391241) (lf 92919001391241)) (lf 26940786647049) (lf 6241755149) (lf 7315497005)) (node (node (lf 29138736029701) (lf 13087637548) (lf 29138736029701) (lf 29138736029701)) (lf 1466419) (lf 1761367) (lf 139104060407996)) (node (node (lf 837756402579759250) (lf 15301640259) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 68725718605909) (lf 3506473)) (node (lf 11208532131) (lf 1859779) (lf 130307497681093) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 7822338331541218279556) (lf 1908841)) (node (node (lf 9961593105864873607174) (lf 125354526933016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 53331750395977) (lf 7449976881)) (node (node (lf 7822122132367603810436) (lf 117659824472116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136125476) (lf 48934106505241) (lf 3482023)) (node (node (lf 2214846487) (lf 15033172047) (lf 2214846487) (lf 2214846487)) (lf 12685107373) (lf 139103322218701) (lf 3244349))) (node (node (node (lf 10000343173) (lf 10200743943) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 99135164195684672269221896) (lf 8121032777)) (node (node (lf 14026940557) (lf 117658213859356) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 6107619411) (lf 13651140118577370775602)) (node (node (lf 7896026202252887867526) (lf 125356540198966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437512780695877238806) (lf 123709622509769) (lf 3293455)) (node (node (lf 18144022470681) (lf 125358687682646) (lf 18144022470681) (lf 18144022470681)) (lf 34638576148527) (lf 53332689952801) (lf 3457353))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 8560262142083443753096) (lf 7181459499)) (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (lf 3288719401) (lf 12544182333624451366932) (lf 8389615675)) (node (node (lf 1269787) (lf 138550948364346) (lf 1269787) (lf 1269787)) (lf 2039977) (lf 8265118743802991411352) (lf 3490077)) (node (node (lf 10805813393) (lf 17047535718) (lf 10805813393) (lf 10805813393)) (lf 1564833) (lf 6913024035) (lf 3359063))) (node (node (node (lf 6198790635083801870468) (lf 16912539772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940888539839889416) (lf 15906513101) (lf 139104127590605)) (node (node (lf 46731190509573) (lf 116559775957036) (lf 46731190509573) (lf 46731190509573)) (lf 3557187603) (lf 103367511432038939215052822) (lf 17114710206)) (node (node (lf 18143888236565) (lf 16644595832) (lf 18143888236565) (lf 18143888236565)) (lf 855787295844221082) (lf 68725987057749) (lf 3440941)) (node (lf 11476983971) (lf 55531042054213) (lf 1062977070778040516) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 88255274414894044026257412) (lf 56630687899719) (lf 57731273498665)) (node (node (lf 1433735) (lf 17046896664) (lf 1433735) (lf 1433735)) (lf 102266259726498) (lf 5436416017) (lf 860209)) (node (node (lf 30238247673875) (lf 136351522422836) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136010772) (lf 53332287332377) (lf 3178761)) (node (node (lf 4228112411) (lf 16912449615) (lf 4228112411) (lf 4228112411)) (lf 139100906021037) (lf 121510330736797) (lf 3350935))) (node (node (node (lf 13221601413) (lf 11274616839) (lf 13221601413) (lf 13221601413)) (lf 8412526037914533249156) (lf 99135754527527676485861384) (lf 136904835916005)) (node (node (lf 11879587985) (lf 136349911810076) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 14295916691) (lf 15168323762)) (node (node (lf 13745439023113) (lf 17047142454) (lf 13745439023113) (lf 13745439023113)) (lf 1499317) (lf 119311441666201) (lf 3424531)) (node (node (lf 53328528777241) (lf 17047404630) (lf 53328528777241) (lf 53328528777241)) (lf 12819325103) (lf 123709890961617) (lf 3195211))) (node (node (node (lf 40134925950981) (lf 14227767303) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298467) (lf 1794253) (lf 8389501035)) (node (node (lf 29138736029715) (lf 126455112319016) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 121510330785989) (lf 8389615677)) (node (node (lf 10404368998033204142098) (lf 647235) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 67624059232283) (lf 6376087579) (lf 3178789)) (node (lf 123705863905425) (lf 1597507) (lf 1876069) (lf 3539287))) (node (node (node (lf 24740957921293) (lf 92369177608216) (lf 24740957921293) (lf 24740957921293)) (lf 11879653543) (lf 13758931085) (lf 138554371768524)) (node (node (lf 117108257235091) (lf 126455380754476) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 118761685926038) (lf 991329)) (node (node (lf 85837127663781805736280084) (lf 2080963) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 68725718556749) (lf 3424565)) (node (lf 1351717) (lf 55531042021381) (lf 1062975421309026468) (lf 3539303)))) (node (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (lf 125905692565667) (lf 127008023060679) (lf 66527500754985)) (node (node (lf 2214731789) (lf 100066027552796) (lf 2214731789) (lf 2214731789)) (lf 97318390292645) (lf 123709085524113) (lf 974931)) (node (node (lf 47832447000599) (lf 12214362166) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 66526963769417) (lf 3178765)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 16980091061) (lf 8265136760400524181660) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 12080021511) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 119311039013063) (lf 136904835915945)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 1744981) (lf 7986798679)) (node (node (lf 10330573015638421454856) (lf 12482895930) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12282306713) (lf 123709622493337) (lf 3473689)) (node (node (lf 10805829789) (lf 138553498501216) (lf 10805829789) (lf 10805829789)) (lf 17114325167) (lf 123709823778976) (lf 3457357))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (lf 57727112241189) (lf 6241755205) (lf 7315693645)) (node (node (lf 46732801122323) (lf 98967589650476) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 990910679573217428) (lf 16980476092)) (node (node (lf 120407194837147) (lf 14362001475) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550600218) (lf 120960977617050) (lf 3309863)) (node (lf 2617548835) (lf 811075) (lf 13134568226422340206628) (lf 3408225))) (node (node (node (lf 9887797121270329483268) (lf 102264782405656) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438747504683) (lf 663631) (lf 1957999)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 12550856883) (lf 1777753) (lf 3227907)) (node (node (lf 103914654638229) (lf 123158724870216) (lf 103914654638229) (lf 103914654638229)) (lf 33539064438813) (lf 139103322218715) (lf 3359031)) (node (lf 29140078338083) (lf 117111747322053) (lf 108203214782563847118798886) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 125908377247941) (lf 1071984270166999206)) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831894059) (lf 1695943) (lf 139654017630414)) (node (node (lf 117110136348821) (lf 12080242740) (lf 117110136348821) (lf 117110136348821)) (lf 6863008549520194945170) (lf 66526963769431) (lf 3391749)) (node (node (lf 8117414155484147122316) (lf 14227767375) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810909) (lf 123709890928845) (lf 3359035))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 40136939708425) (lf 66527500738633)) (node (node (lf 5436088337) (lf 10469629980) (lf 5436088337) (lf 5436088337)) (lf 8707709976289488486540) (lf 5839167571) (lf 811091)) (node (node (lf 118209782161559) (lf 116560447045686) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 119311441764553) (lf 3211535)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 1843297) (lf 3375433))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 51132995510293) (lf 16712016089)) (node (node (lf 10268876937) (lf 125356808634426) (lf 10268876937) (lf 10268876937)) (lf 2039989) (lf 123709622395033) (lf 3277083)) (node (node (lf 88521223381137) (lf 17047519332) (lf 88521223381137) (lf 88521223381137)) (lf 1564861) (lf 7181475939) (lf 3473749))) (node (node (node (lf 110511187435657) (lf 16643981319) (lf 110511187435657) (lf 110511187435657)) (lf 57727112224777) (lf 100344827939109294114897932) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 109962706092076) (lf 46730922074117) (lf 46730922074117)) (lf 3691421747) (lf 103367511432038939215151174) (lf 2089198)) (node (node (lf 981871590655615122) (lf 15302418532) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 51133398294557) (lf 3522857)) (node (lf 11476967587) (lf 1613893) (lf 125909316706469) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 8412634141899923931268) (lf 7047274597)) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (lf 102815948431523) (lf 5436448841) (lf 909361)) (node (node (lf 7822230218758660702340) (lf 123157382692916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136125460) (lf 66526426882073) (lf 3514795)) (node (node (lf 4228128799) (lf 15301640271) (lf 4228128799) (lf 4228128799)) (lf 12685107357) (lf 123709890863261) (lf 3309885))) (node (node (node (lf 11074084997) (lf 10201653272) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 99135754491495030974873608) (lf 8121032745)) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 5839151123) (lf 1859795)) (node (node (lf 7896026205551489900678) (lf 126456051843126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437512784544503480342) (lf 136904298930391) (lf 3326223)) (node (node (lf 53328528793629) (lf 126458199326806) (lf 53328528793629) (lf 53328528793629)) (lf 34638576148511) (lf 6510338081) (lf 3490121))) (node (node (node (lf 1630343) (lf 647175) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 647245) (lf 109412288176133265261609002)) (node (node (lf 12013756563) (lf 117659019165736) (lf 12013756563) (lf 12013756563)) (lf 26941055115281) (lf 12544200348022960848916) (lf 8255266875)) (node (node (lf 32437673631771) (lf 17047175226) (lf 32437673631771) (lf 32437673631771)) (lf 2039961) (lf 9150562459341049888920) (lf 3178785)) (node (node (lf 123705863938193) (lf 138555109113976) (lf 123705863938193) (lf 123705863938193)) (lf 1548465) (lf 15504023779) (lf 3408215))) (node (node (node (lf 7379382255801213173892) (lf 2080775) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920940892388331929608) (lf 14027432077) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 117659287601196) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 103367511432038389123694614) (lf 17114710206)) (node (node (lf 33537319477269) (lf 16912449603) (lf 33537319477269) (lf 33537319477269)) (lf 855787295844155546) (lf 53332555767837) (lf 3457325)) (node (lf 12013854883) (lf 46734143692805) (lf 1062977070778040484) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 98530627489893313900199942) (lf 8121032807)) (node (node (lf 927837191354318982) (lf 92369446043676) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 101553310987325458780586000) (lf 13577299093589848621104)) (node (node (lf 47830433718291) (lf 138550545711156) (lf 47830433718291) (lf 47830433718291)) (lf 12148170901) (lf 66526426865737) (lf 3211529)) (node (node (lf 6375596059) (lf 16913129596) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 11074183301) (lf 11275395112) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855876) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 14027071633) (lf 138548935098396) (lf 14027071633) (lf 14027071633)) (lf 4228243495) (lf 14698602707) (lf 8121147495)) (node (node (lf 10330320810210796666888) (lf 12482797626) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499305) (lf 136903762043033) (lf 3490067)) (node (node (lf 53328528744465) (lf 125359358771296) (lf 53328528744465) (lf 53328528744465)) (lf 12819325087) (lf 123709823844560) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 1794243) (lf 68726792478821)) (node (node (lf 46730922074131) (lf 136350717116456) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 117112149942421) (lf 14020088513050138345532)) (node (node (lf 10404369013426501156891) (lf 1597519) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 94902964506261946789871642) (lf 14832853203) (lf 3162407)) (node (lf 15100813465) (lf 565315) (lf 55531981545509) (lf 3162463))) (node (node (node (lf 24740957888517) (lf 94568200896536) (lf 24740957888517) (lf 24740957888517)) (lf 11342749833) (lf 15906611405) (lf 138554371768492)) (node (node (lf 99516339626131) (lf 136350985551916) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 972895731106496662) (lf 3162371)) (node (node (lf 85837127663781805736230924) (lf 13422420040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064504365) (lf 68725718556701) (lf 3473717)) (node (lf 24741763391523) (lf 97926090784102505085681668) (lf 1062977070777794724) (lf 3457387)))) (node (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (lf 125906229436579) (lf 7896134315035445444742) (lf 57731273269289)) (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (lf 97318390292621) (lf 1008921229322191048) (lf 974899)) (node (node (lf 47832446984211) (lf 13087719478) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 53332287234073) (lf 3195149)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (lf 12684992669) (lf 9298154428528259072156) (lf 3342661))) (node (node (node (lf 1105927) (lf 12080701492) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 128107668906183) (lf 128108608430249)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 51132995625029) (lf 7986798647)) (node (node (lf 10330573015638421438472) (lf 13893058618) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16711606441) (lf 136903762026697) (lf 3490073)) (node (node (lf 123705863954589) (lf 17047486560) (lf 123705863954589) (lf 123705863954589)) (lf 17114325151) (lf 123709555343520) (lf 3244369))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663433) (lf 7315497029) (lf 7315693613)) (node (node (lf 15944596496389) (lf 100067101294636) (lf 15944596496389) (lf 15944596496389)) (lf 11879686289) (lf 972894631594852500) (lf 16980345020)) (node (node (lf 102814874558611) (lf 14362894422) (lf 102814874558611) (lf 102814874558611)) (lf 94905178115550791936065562) (lf 1810525) (lf 3375401)) (node (lf 2886000675) (lf 1614019) (lf 13134550210374361710628) (lf 3490145))) (node (node (node (lf 95117487743109) (lf 10201096216) (lf 95117487743109) (lf 95117487743109)) (lf 58827026571307) (lf 647239) (lf 7449960551)) (node (node (lf 117108525703317) (lf 102266661453876) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 53332287348821) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 125357748158536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860077) (lf 123709890977949) (lf 3408183)) (node (lf 55528357404707) (lf 125907840344261) (lf 108203214755541699262988326) (lf 3441009))))) (node (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 117111747289221) (lf 1044962122311188646)) (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736874783114616866) (lf 1958095) (lf 131407076245678)) (node (node (lf 117110136283269) (lf 13893009460) (lf 117110136283269) (lf 117110136283269)) (lf 1482805) (lf 53332287348761) (lf 3416479)) (node (node (lf 8117414157133615890572) (lf 14228774996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570745373) (lf 139103322218709) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 44535120437257) (lf 66527500738601)) (node (node (lf 10805715085) (lf 13892812828) (lf 10805715085) (lf 10805715085)) (lf 8707709974640019669132) (lf 6107603027) (lf 811059)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578662) (lf 136903762043093) (lf 3244303)) (node (node (lf 855771900802187414) (lf 17047388244) (lf 855771900802187414) (lf 855771900802187414)) (lf 139100905906333) (lf 6510338141) (lf 3408201))) (node (node (node (lf 1122439) (lf 1105987) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 1049465172316979368)) (node (node (lf 12013707411) (lf 11274936360) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 12544200349672429731908) (lf 16712007896)) (node (node (lf 14563877013) (lf 126456320278586) (lf 14563877013) (lf 14563877013)) (lf 16711590057) (lf 136904298930329) (lf 3326235)) (node (node (lf 10805813401) (lf 136354877866086) (lf 10805813401) (lf 10805813401)) (lf 12819341473) (lf 6778806307) (lf 3490133))) (node (node (node (lf 110512261177481) (lf 16644104312) (lf 110512261177481) (lf 110512261177481)) (lf 10920688686960707141640) (lf 14027432133) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 11543371820) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 103367511432038939215151126) (lf 17114710206)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 68725718605853) (lf 3309867)) (node (lf 12013838499) (lf 46734412161093) (lf 130307766132933) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 8412670172895966150788) (lf 66527500755045)) (node (node (lf 1302673) (lf 136349643374616) (lf 1302673) (lf 1302673)) (lf 95669055742114) (lf 6510223433) (lf 893033)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 53332287332425) (lf 3547567)) (node (node (lf 6375612447) (lf 16643981391) (lf 6375612447) (lf 6375612447)) (lf 16980091067) (lf 139103322218653) (lf 3211583))) (node (node (node (lf 13221568645) (lf 10469212167) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 99135754527523827993837576) (lf 7047028777)) (node (node (lf 11879456905) (lf 125354795368476) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 14430150867) (lf 1859763)) (node (node (lf 7896026205551422750854) (lf 136351656640566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819292311) (lf 123709622509721) (lf 3358995)) (node (node (lf 53328528793625) (lf 136353804124246) (lf 53328528793625) (lf 53328528793625)) (lf 1432179320012783646) (lf 53332555735073) (lf 3539273))) (node (node (node (lf 1122313) (lf 1105999) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 12544200349672429617172) (lf 8255135803)) (node (node (lf 32437539397651) (lf 13422362691) (lf 32437539397651) (lf 32437539397651)) (lf 16711491737) (lf 1794139) (lf 3277089)) (node (node (lf 15100813469) (lf 17047683192) (lf 15100813469) (lf 15100813469)) (lf 1548449) (lf 15369789603) (lf 3473751))) (node (node (node (lf 7379454317793297612932) (lf 2080903) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940892388331913224) (lf 14832738501) (lf 130307497500845)) (node (node (lf 46732801122309) (lf 123156845821996) (lf 46732801122309) (lf 46732801122309)) (lf 3691405347) (lf 119311441748167) (lf 1024121)) (node (node (lf 51129505521685) (lf 16913031292) (lf 51129505521685) (lf 51129505521685)) (lf 846779546229620890) (lf 53332555702301) (lf 3375413)) (node (lf 12013887651) (lf 55530236715013) (lf 8707908163813707907236) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3539321) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 98531217785703672605851654) (lf 7047274537)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651620) (lf 123709085556937) (lf 1007735)) (node (node (lf 30238650343447) (lf 17047126068) (lf 30238650343447) (lf 30238650343447)) (lf 99517816152213) (lf 48933972287513) (lf 3227913)) (node (node (lf 4228112407) (lf 2080847) (lf 4228112407) (lf 4228112407)) (lf 12685058221) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 13221666949) (lf 11543085063) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 119310502125765) (lf 128108608659625)) (node (node (lf 14027202705) (lf 17046929436) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 14430134419) (lf 8121147479)) (node (node (lf 10330573015638421454868) (lf 13087752250) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1499289) (lf 123709622493385) (lf 3375385)) (node (node (lf 10625756950164884652048) (lf 126458870415456) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 17114325179) (lf 1013430876934635680) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 14362001415) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 119860593524930) (lf 59930565189677)) (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (lf 11879702697) (lf 119311307415701) (lf 139104127525053)) (node (node (lf 10404369013426501148690) (lf 14227767363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94905178124558541550665770) (lf 14832853147) (lf 3211559)) (node (lf 15100813457) (lf 581699) (lf 59930162274341) (lf 3211615))) (node (node (node (lf 42334217805837) (lf 98966247473176) (lf 42334217805837) (lf 42334217805837)) (lf 8560081976655523119240) (lf 14832738445) (lf 130307430383788)) (node (node (lf 117108525670547) (lf 138550008840236) (lf 117108525670547) (lf 117108525670547)) (lf 12148170915) (lf 118761685827734) (lf 3187075)) (node (node (lf 88521223397525) (lf 116561655005256) (lf 88521223397525) (lf 88521223397525)) (lf 33539064504349) (lf 68725718491165) (lf 3506485)) (node (lf 29139809902627) (lf 97926681079912863791333380) (lf 1892455) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 8486430125394151096454) (lf 8121032805)) (node (node (lf 3288473609) (lf 10469531676) (lf 3288473609) (lf 3288473609)) (lf 130304007577771) (lf 941365585509941392) (lf 1007715)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 34638307680295) (lf 66526963769369) (lf 3244301)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (lf 16980091053) (lf 53332690001951) (lf 3211591))) (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 119310502125705) (lf 136904835899593)) (node (node (lf 1812127763) (lf 102265856147496) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 46734814781461) (lf 7986667575)) (node (node (lf 88520954929301) (lf 116560715481146) (lf 88520954929301) (lf 88520954929301)) (lf 16711606425) (lf 119311307448473) (lf 3522841)) (node (node (lf 10805829785) (lf 126459138850916) (lf 10805829785) (lf 10805829785)) (lf 140200551866551) (lf 1013430876934635680) (lf 3375445))) (node (node (node (lf 79791760533807327459983364) (lf 15301640199) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 57727649128487) (lf 5167947789) (lf 8389501005)) (node (node (lf 29139004497941) (lf 102266124582956) (lf 29139004497941) (lf 29139004497941)) (lf 11879653521) (lf 990909030104334484) (lf 139104060407996)) (node (node (lf 120407060603027) (lf 15033172035) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124557991190806554) (lf 53332555817045) (lf 3408169)) (node (lf 6644129827) (lf 1630403) (lf 13134568224772871192612) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 13087473688) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 778319) (lf 7449960495)) (node (node (lf 117108257235077) (lf 12080144436) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 48934106603593) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 136352864600136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 139103053766869) (lf 3473719)) (node (lf 55528894275619) (lf 125908377215173) (lf 128108608643271) (lf 3457393))))) (node (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 125908377182341) (lf 1071983720075411622)) (node (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (lf 96218878664867) (lf 1712209) (lf 139654017433774)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 66526426882121) (lf 3449251)) (node (node (lf 2214846491) (lf 14362001487) (lf 2214846491) (lf 2214846491)) (lf 11658900734477227884572) (lf 123709890928797) (lf 3440955))) (node (node (node (lf 78582687194285503361908741) (lf 3383707) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 99135754527527676485877828) (lf 57731139051561)) (node (node (lf 11879456909) (lf 116558702215196) (lf 11879456909) (lf 11879456909)) (lf 8707709976289488437388) (lf 5704933395) (lf 679987)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512784544503578646) (lf 119311441764505) (lf 3260687)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 53332690051105) (lf 3424585))) (node (node (node (lf 1237127) (lf 1597575) (lf 1237127) (lf 1237127)) (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 1117020815994978472)) (node (node (lf 10403111059) (lf 13892911144) (lf 10403111059) (lf 10403111059)) (lf 26941189365801) (lf 12544200349672429731860) (lf 8389615723)) (node (node (lf 7969714099905612644488) (lf 136351925076026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1384601) (lf 136903761928345) (lf 3440925)) (node (node (lf 123705863938201) (lf 138553901154406) (lf 123705863938201) (lf 123705863938201)) (lf 1564849) (lf 7181492323) (lf 3539285))) (node (node (node (lf 110512261243017) (lf 16912449543) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331929636) (lf 14832771277) (lf 59930162339885)) (node (node (lf 29139004465157) (lf 13892943916) (lf 29139004465157) (lf 29139004465157)) (lf 3557187619) (lf 103367511405016791359471638) (lf 2089150)) (node (node (lf 1286173) (lf 16643981379) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 53332555767885) (lf 3391789)) (node (lf 15235063971) (lf 55530505183301) (lf 128108474179749) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 1630279) (lf 57731273498697)) (node (node (lf 1302663) (lf 138548666662936) (lf 1302663) (lf 1302663)) (lf 102266259734699) (lf 53331750363153) (lf 892977)) (node (node (lf 17044108140563) (lf 126455917625396) (lf 17044108140563) (lf 17044108140563)) (lf 11363464594523139899412) (lf 66526963769429) (lf 3383707)) (node (node (lf 2080595991) (lf 16644694136) (lf 2080595991) (lf 2080595991)) (lf 103916399599773) (lf 139103053717709) (lf 3277119))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (lf 8412526040113757855906) (lf 99135754527527676485877768) (lf 66527500509225)) (node (node (lf 14026940553) (lf 126454307012636) (lf 14026940553) (lf 14026940553)) (lf 3154468903) (lf 14698586323) (lf 1728691)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 136903762043081) (lf 3391763)) (node (node (lf 18143888220177) (lf 138552827412566) (lf 18143888220177) (lf 18143888220177)) (lf 12819325111) (lf 106389051217826615441096736) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 1695879) (lf 22541666164741) (lf 22541666164741)) (lf 127005338427555) (lf 1679555) (lf 7315742821)) (node (node (lf 15944596496403) (lf 125355600674856) (lf 15944596496403) (lf 15944596496403)) (lf 3288670225) (lf 119311307530437) (lf 2072701)) (node (node (lf 50031738724379) (lf 13423370312) (lf 50031738724379) (lf 50031738724379)) (lf 1116992775226982552) (lf 6376104027) (lf 3359011)) (node (node (lf 10805780625) (lf 17047715964) (lf 10805780625) (lf 10805780625)) (lf 104466222547104) (lf 15504007331) (lf 3490135))) (node (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (lf 92919941079177) (lf 15906480325) (lf 139104127393965)) (node (node (lf 86321931657363) (lf 125355869110316) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 118761685926086) (lf 1024097)) (node (node (lf 51129505521677) (lf 2080835) (lf 51129505521677) (lf 51129505521677)) (lf 855786745484361882) (lf 68725987057693) (lf 3391797)) (node (lf 8338730055520019054755) (lf 55531042086981) (lf 1044961022799544484) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 99517413499043) (lf 98531217821735768159698950) (lf 66527500755017)) (node (node (lf 1140957193) (lf 98966515908636) (lf 1140957193) (lf 1140957193)) (lf 90673421238059478307602444) (lf 123709085556881) (lf 974947)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 66526426865689) (lf 3293449)) (node (node (lf 6375596055) (lf 2080975) (lf 6375596055) (lf 6375596055)) (lf 12685058205) (lf 9298167940976811344076) (lf 3195205))) (node (node (node (lf 13221798021) (lf 11543830572) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 7674638256168252833928) (lf 94569274638376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 14698569875) (lf 8121147447)) (node (node (lf 10330573011789929414664) (lf 109963645616186) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 2039991) (lf 136904298930389) (lf 3408153)) (node (node (lf 10625756950164884619280) (lf 136354475212896) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 17114325175) (lf 123709823844512) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 14362402902) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 5436448837) (lf 8389501029)) (node (node (lf 46731190509587) (lf 17047027752) (lf 46731190509587) (lf 46731190509587)) (lf 11879686313) (lf 990910679573217476) (lf 16980476124)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665754) (lf 14698569883) (lf 3227943)) (node (lf 1335331) (lf 680003) (lf 13134568226422340206660) (lf 3318163))) (node (node (node (lf 9887797112474236461060) (lf 100065759117336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1400875) (lf 15906480269) (lf 138554371571884)) (node (node (lf 117110136283283) (lf 17047060524) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 118211594469526) (lf 3195139)) (node (node (lf 88521223397517) (lf 117661166649416) (lf 88521223397517) (lf 88521223397517)) (lf 68723570860085) (lf 123709890978005) (lf 3522869)) (node (lf 55528088969251) (lf 97926681115943859833552900) (lf 108203214782563847118798918) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 5435957257) (lf 13087506460) (lf 5435957257) (lf 5435957257)) (lf 6936768500368374268044) (lf 1008921229322190992) (lf 1007699)) (node (node (lf 118207768879251) (lf 12214460470) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 66526426767385) (lf 3326221)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 16980091037) (lf 12913153249393756454942) (lf 3227975))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 30239724199971) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 82814444134824463330082835) (lf 11274838056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 51133264076869) (lf 2039929)) (node (node (lf 10268893333) (lf 117660227125306) (lf 10268893333) (lf 10268893333)) (lf 1482921) (lf 136903762026649) (lf 3195163)) (node (node (lf 123705863954585) (lf 136354743648356) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866543) (lf 1859683) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 15301927012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727112241161) (lf 7315628109) (lf 8389500973)) (node (node (lf 46731190542357) (lf 11543273516) (lf 46731190542357) (lf 46731190542357)) (lf 797232803100295312) (lf 990910679573102740) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 15033983072) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559987) (lf 53332555816989) (lf 3457321)) (node (lf 87650737709102135901454371) (lf 1728707) (lf 13134568226422339960868) (lf 3375461))) (node (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (lf 58826892337187) (lf 909391) (lf 13503516619794991923246)) (node (node (lf 117110136316053) (lf 13087703092) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 66526426882133) (lf 3326211)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661785629) (lf 121510733455517) (lf 3506487)) (node (lf 29140078370853) (lf 117111478853765) (lf 131407277777095) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266a4e8c3fd09ad 0x22124e9c9990a06 0x139a281c5030a3a 0x275635e81190a0a) (w 0x275e1cd81cd079d 0x20344ecc81f0edd 0x277640f880c93b7 0x1b624efc7070ee1)) (q (w 0x161436b49e18732 0x1be440487b293c7 0x11524f2c001089a 0x1efa4f3c5790b12) (w 0xb8c18549e9903e 0x27b63ff87e493d7 0x27c62ec89ef8ee6 0x437dc6fb0df1))) (q (q (w 0x1e40a6871d13e7 0x1c8a03cc17302e2 0x404486f71032 0x27de413877893eb) (w 0x1ac23f5c8270fd5 0x27dc40549f9896e 0x207640f881c93f7 0xa9c15181e30521)) (q (w 0x27fe172830a93fb 0x2082500c70b0f89 0x1b4c1858a0393be 0x81c1844a0585ca) (w 0x1b043868814940f 0x12b427b4a098eee 0x7040ea80929417 0x283e1068308941b)))) (q (q (q (w 0x7fc1844a118702 0x224380872a9427 0xa9a395c7a10e03 0x40c18c4a1580fa) (w 0x1c8440b8710942f 0x1aa250cc08900be 0x74404948039006 0x3c425884d89437)) (q (w 0x287e5008774943b 0x1cda510c3b70dcd 0x1dbe3b78a23903e 0x12b42774a25826e) (w 0x1dde3868776944f 0x1b62514c50b12ed 0x12b42784a2b8c9a 0x67c0638126945b))) (q (q (w 0x172c31a8602945f 0x28ce25886b09463 0x1e0251ac14906ad 0x12b427947818e1a) (w 0x1f6e3ee87da946f 0x1b9a51cc58509b1 0x164c36d4a3b874e 0x28fe2c384d8947b)) (q (w 0x17ba520c5cd0d61 0x19da521c6ab099e 0x20643d84a4588e6 0x291e044844d0e46) (w 0x1de63bc88270e69 0x79c3584a49826a 0x292e4fb875a83cf 0x18c43624a4d8652))))) (q (q (q (q (w 0x151c29889ac949f 0x294e1cc86da94a3 0x24d649a88430029 0x523f1c80f0fc5) (w 0x26140494a5581e2 0x255c00a4a5790a6 0x296633586de92af 0x1b6252dc9e91019)) (q (w 0xe743704a5d8cd6 0x1da252fc66b0dc3 0x1d9a530c771101e 0x206439f4767903e) (w 0xe0c2b986d28e7f 0x29962ad86dc94c7 0x13fc533c4a30991 0x173452a84da94d3))) (q (q (w 0x74c0a34a558d56 0x29b61ce86d894d7 0x11942064a6f8cd6 0x1362223c447088a) (w 0xed43734a71895e 0x29d64e1894314e7 0x24a53bc81f0fc1 0x27743f042d585aa)) (q (w 0x1dae3ff876a93bb 0x24a53cc7090ee5 0x1f0a53dc2b5033a 0x24a53ec7e50ffe) (w 0xb8c1924a7f8766 0xc344f785da9503 0xf6c1ee84449507 0x1b92543c015150b)))) (q (q (q (w 0x18342ed4a89876e 0xb8c186460d8b82 0x2a363bb830c9517 0x208a547c3fd0bdd) (w 0x106427948238ffe 0x2a4e38488109523 0x1b5a54ac6e71375 0x1b5a54bc46f08da)) (q (w 0x17aa54cc64d0ab6 0x85c18c4a9b8cd6 0x2a7e4ed8a8a953b 0x1b6a550c5cb0bd1) (w 0x1dcc1884aa3873a 0x176c552c7e50e12 0x2aa615c8092954f 0x1b12555ca1f061d))) (q (q (w 0x287c2644aad8a76 0xee41dd8092955f 0x2ace37888aa9563 0x164c55ac39f0db5) (w 0x2ae624a85bc956f 0x1b6a55dc58d0db5 0x2afe2c98abd8726 0x2aa2560c55b0db5)) (q (w 0x2aa61b4836d033a 0x136253fc3b114fd 0xdb2561c593095a 0x1e0c1ab4ac58516) (w 0xf04049470f8e1e 0x1ddc5454ac7877e 0x67454a4ac98f8e 0x1dd4188419d837e)))))) (q (q (q (q (q (w 0x1d223e2c7c50e16 0x1ec4226470b8e16 0x1ec620c84f68e93 0xd9a54ac3fd0bd1) (w 0x203c3e04acb8516 0x26fa566c8210f83 0xc22567c911040e 0x2b4e2ed8ad193de)) (q (w 0x145418586a70991 0x27c2134ad581ca 0x1aac3024ad7885a 0xd9a56cc4191522) (w 0x2b6e34382c10576 0x176256ec1a102c1 0x1ebc2264adf8b82 0x106451346f58dea))) (q (q (w 0x229c28988a08f5f 0x1adc510889895c3 0x16145704ae3916a 0x7542dd85b70932) (w 0x1b9c16083bb0126 0x20bc37688b30dc6 0x2ace55984f9114a 0x1b02570c6ed1165)) (q (w 0x2ace57188b51566 0x17aa571c0fd09b5 0x12bc26b4ae5842a 0x2ba625984ee95cf) (w 0x16e2575c3c50dcd 0xeec1e280930932 0x22bc37186e70d02 0x229441786db0c26)))) (q (q (q (w 0x22d455986f11156 0x22ac452889f13ce 0x17ba1e2cae10de2 0x2282457c223080e) (w 0xf1655983c50c52 0x17ba4f3c4ad0d61 0x2ace2e583fd0c66 0x1e3a576c4af09b9)) (q (w 0xc223c7c7270fee 0x1c1194aef8702 0xebc1b4422f845e 0x209c3e4423385f2) (w 0x2bc607283108f93 0xc22576c57d15d9 0x186c1344af393b6 0x8f41334af5847a))) (q (q (w 0x18e445b4af78c22 0x1704106820711e2 0x2be630485d70bbe 0x2bee35b85190d81) (w 0x2bf635d823d0649 0x181256cc63715b1 0x2bfe2e584190c66 0x2c06316848d085d)) (q (w 0x2b9250dc1bf1435 0x284a572c5cb0c6a 0x2c161b98b0385ca 0x1762583c533149d) (w 0x1f94584c6d30d3a 0x1dcc38387091042 0x10042f747078ee2 0x1cee3ee873a8ee3))))) (q (q (q (q (w 0x2c2e11d83a90649 0x9b2586c081054d 0x11dc0c24b0f8402 0x11de1cf81c50dba) (w 0x17aa588c0e50991 0x1acc4e44b138c6a 0x2c5e02c813a962b 0x18f43624b198a2a)) (q (w 0x2c760d88b169637 0x299a58fc3e90999 0x143458f4b2187d2 0x176c35184c8963f) (w 0x2c9632d85d89647 0x3ac593c56b163d 0xfa430f85de9653 0x169e2d381349657))) (q (q (w 0x1d72596c5c10bad 0x288c3df4b2f94ee 0x1d7c3ff87389447 0x1f845914b318276) (w 0x1ecc22647bf8f7e 0x1f8635b89308f67 0x1a642ed8a7d0991 0x1c1440686c10d2e)) (q (w 0x37c58e47058f7e 0x2cce11383188f7f 0x128c3608a5b098d 0x1c243af4a5b8d6a) (w 0x2a4e549875e8e13 0x1b1259ac0810549 0x30c0b24b378c6e 0x2bce57986c09673)))) (q (q (q (w 0x1e9259dc76f0275 0x1c8c0444b3d93b2 0x1c36386873c8e47 0x1f9239ec51b1639) (w 0xb4c04947e59046 0x18fc2f7482385b6 0x46435e8326963b 0x1b4c56684c6967f)) (q (w 0x1d7e53c875e959b 0xc3453cc6a7098d 0x2cb61f48b2c9683 0x2a2a4ffc37713fd) (w 0x4444fa4b43840e 0x33c0da4b45822a 0x205c37c874b0002 0x22439287211012))) (q (q (w 0x2d1e1718aee8df3 0x131a5a4c69f098d 0x17244f24b4b8ad2 0x19c22245c98b8e) (w 0x1b4c3f285d8969b 0xc623f2c6a10d4a 0x10ba5a7c4db0d5e 0x15f42ac448f891e)) (q (w 0x3741ba830a96a3 0x2d562c984d896a7 0xca25abc62b11ad 0x1dbc1854b5985c6) (w 0x2cbc2ec4b5b8276 0x2d762e0861115ee 0x2d7e103862104d9 0x2d8628880e516b5))))))) (q (q (q (q (q (q (w 0x2d6a3dbc7b70899 0x287c2634b5b81ba 0x14ac2784b638616 0x2cfc3bc813896cb) (w 0xa40a0806896cf 0x173c35840ab8156 0x1c5640487148283 0x4da5b4c111026d)) (q (w 0xe9c1924b6b8232 0x20243cc4b6d8dce 0x205c37980008f33 0x1f40e181848de7) (w 0xb941bb830e8387 0x2dc614581ee96df 0x2dce109828b053d 0x18a45bac5130e09))) (q (q (w 0x1a645b14b7787d2 0x1a043014b798d36 0x128c2734b7b8496 0xbe41c5836896fb) (w 0x18603080b696ff 0x1b9a5c0c7c91015 0x2e1624c8b839562 0xb525c3c4990b75)) (q (w 0x3ac43742d585ba 0x2e2e1718a129713 0x2e3610681ff119d 0x2e3e3f287070611) (w 0x2e4637483a715f9 0x13ba5c9cb850b75 0xbc0424b958aa6 0x2e6625184c6972f)))) (q (q (q (w 0x17b610f85cb0bd9 0x12f635184bd0bb5 0x2e6e186875f04cd 0x2ac404982d3079d) (w 0x18941038af2973b 0x2e4a5cfc2e30d6e 0x59c2cd4b938a52 0xe241da83ce8b37)) (q (w 0x2e8e1d383ce9743 0x2492206c3db0819 0x269a5d2c6b50d6e 0x2bf25d3c50f09fe) (w 0x81c4774ba985c6 0x143c28b88869757 0x1c9e3fb8726975b 0x1e3e1d6878f0111))) (q (q (w 0xd3a3fbc2c9059e 0x265c53f4baf85ae 0x106427a4bb1876a 0x211c42784549767) (w 0x210c5c9893e908f 0x1c8440b874a909f 0x144c28789789727 0x2e4e5c98088976b)) (q (w 0x1312375c6790dd5 0x29cc45a44bd897a 0x2ee61da86e8976f 0x2eee1c183771135) (w 0x1b025dec1eb0d61 0x81c4444bbf8c46 0x11d41514bc190e2 0x29e41854bc388e6))))) (q (q (q (q (w 0x2f1651088f694f3 0x2a2a5e3c4f90b6d 0x1bec3a04bc983e2 0x200a37dc1510002) (w 0x56c1b44741904e 0x2f2e31786c09007 0x2f362ec86a50619 0x29ea5e7c6a50bb1)) (q (w 0x209c3c140b18162 0x29ee1ab876d0f07 0x2f4640889ed0bbd 0x9a25e9c143016d) (w 0xa4414f4bd5847a 0x1bde37b800097af 0x2225ecc03317ad 0x10645a647278e4e))) (q (q (w 0x128c08c84e4969b 0x2f7620c860097b7 0x28ba5efc5c10bf1 0x1140554a2f808e) (w 0x2f8615d828c8157 0x4a2036c04500d9 0xf7420e4129808e 0x106e1ee841a883b)) (q (w 0x1a1a20fc3dd083d 0x12143414687890a 0x102e1ed840a8d07 0x94a4e9cba713a5) (w 0x121434242538092 0x4ae023812a8d0b 0x4b2093c047024d 0x120424d412d808e)))) (q (q (q (w 0x127e240849e8937 0x1aa240c4810939 0x114034406b808a 0x10261ed840880d3) (w 0x104a249c4790925 0x10c20a44138086 0x105e0218416882b 0x17202dc03d00b5)) (q (w 0xf402f405d807a 0xfce1e983f280bf 0x167a1fbc3d307ed 0x11f42d0449d88fa) (w 0x168623f867e8b3f 0x9121fac3d307e9 0x10412342458082 0x19fe2978ad8848f))) (q (q (w 0x17b256cc4af16a1 0xebc5bf45ed8c6a 0x11de2ca847696a3 0x28625bfc50117b5) (w 0x2a142234a19807a 0x29561f08a54888f 0x296a542c48515b5 0x14343df4a5b89fe)) (q (w 0x17261ec85c88f7f 0x2d1256dc0e516ed 0x1bfc0004b45807e 0x637e80008dff) (w 0x222013c703004d 0x1c8404446fd8e4a 0x22639480888e07 0x2fa390c72f017d)))))) (q (q (q (q (q (w 0x1cc405f47258e66 0x2fe39680be8e53 0x11320efc74f03bd 0x1ee4231444d8f6a) (w 0x192e3f9864a88c7 0x1aa2396c8050d51 0x209c05f46a9900e 0x77e41381de817f)) (q (w 0x1fba397c7ff0f51 0x1ffc3fe47318ffe 0x118e3ff84628e67 0x1eaa325c7ff0c95) (w 0x1f743e7474f8fba 0x1c963ee87248f53 0x9a3c2c81f0f09 0x207c3904027903e))) (q (q (w 0x1cb640f872c8e43 0x1ca23d3c80f0f4d 0x1e4c3b14729901e 0x1e4e40b87d28ec7) (w 0x1c0a3a9c8170ea5 0x206438d4703902e 0x1e5e40c87968e37 0x1d2237bc8190ded)) (q (w 0x20243cf47499032 0x1d5e40487568f3f 0x238bc7d70e2d 0x1f5c04440018fae) (w 0x11363eb844c8113 0x1d1238fc7910e3d 0x1e4437f47458f22 0xf861f080148dff)))) (q (q (q (w 0x521edc3db0029 0xf7c00a444f889e 0xf461e8801487bf 0x521eec3dd0029) (w 0x254c00a445388a6 0x1eae4a780148f23 0x523dac8e10029 0x25c400a47b99182)) (q (w 0x1f4e4b180148f9f 0x523ebc89f0029 0x23fc00a47dd92b6 0x1fce48d80148fdf) (w 0x523fec9690029 0x25b400a47ff90fa 0x564af8014900b 0x1152008c01108a9))) (q (q (w 0x4c22a40098012 0x104e1ea84128027 0x105a20ac3d50829 0x11ec20943d587aa) (w 0x105623d84148827 0x10721eac47b07a9 0x120c20d44178906 0x1076241841e8837)) (q (w 0xf721e8c84507a1 0x21343c843dd8096 0x115642487aa883f 0x1ee2241c8370f69) (w 0x21b43e747919066 0x1ed642f87d28f57 0x1f723dcc82f0fad 0x214c4ab47cf90ae))))) (q (q (q (q (w 0x1f5e41d87ee8fa7 0x1ff23eec83f0fe5 0x20ac3ff47ef90ca 0x1ff643488048fe7) (w 0x2dfa00ac85b0029 0x24ec42747ff8d7a 0x201e00887d2900b 0x22b2404c2e3064d)) (q (w 0x1372407c893040e 0x55c1b548178d5e 0x233a40cca7f0126 0x170c3a0481f8cae) (w 0xb4c16d8818904f 0x11bc26e42d38712 0xba44f9482f88e6 0x57c5a8484f85ce))) (q (q (w 0xc0417f845290a7 0x147428c887e90b7 0x221c28f897890fb 0x147c442487d90fa) (w 0x28a443f489f8a0e 0x147c4c0489f913e 0x27643bd48c19122 0xb8c404830b11c3)) (q (w 0x269c285888691ff 0x14743f945038a06 0x19c4153491b802a 0x27d24a7c407006e) (w 0x254e4ae898910b2 0x255e1c7807d053d 0x31e0cf80c70259 0x9e4192869506a9)))) (q (q (q (w 0x9b2096c2eb0476 0x11bc204419f8406 0x257e2f785eb12b7 0xf524b1c6310b96) (w 0x9a2395c47b0e56 0x9aa4b4c23703e6 0xb1e5a2823b058e 0x25b63bf87a909cd)) (q (w 0x25c64a48a5311f5 0x2b7a514c3eb0999 0x8dc5a24b518406 0x4c00887ee96ef) (w 0x4b61d4812c96ff 0x2dda5d3ca3b167d 0x8040134b778476 0x3a403983eb00a2))) (q (q (w 0x8060098806804f 0x201e02c851b1601 0x2f6e00980110f71 0x24d25f1c0591601) (w 0x120a5f2c0130022 0xa125f3c0110026 0xf7a5f4c0010eca 0x12c25984b50026)) (q (w 0x1ce25f5c4f509e2 0xbd43fe4bed8e5e 0x2fc629786c497df 0x196c5954bf38c6e) (w 0x2fde072830a97eb 0x4ea5fcc10d09e9 0x1d8c3d64bfb97da 0x4400487d697fb)))))))) (q (q (q (q (q (q (q (w 0x2cf42184bff8026 0x129c2634b3d861a 0x2f9e0048be69803 0xa5a601c3710db5) (w 0x23da602c2cb00e2 0x44405f4c078dce 0x5bc09a4c09894e 0x14042518119098e)) (q (w 0x302e027826882df 0xca409b825b052d 0x1af4280811902de 0x164316826c82df) (w 0x4ea606c97d04b7 0xc32607c0530366 0x245bf4c1191c2 0x304e31b860296ff))) (q (q (w 0x14543628637126d 0x245f24c1589f2 0x189c1f48b2297cb 0x30662978b1a982f) (w 0x169e3ff85a7098d 0x2c040d6823b0e55 0x1643168b1904d2 0x1d3c3848511181e)) (q (w 0xc343ba87730e76 0x1c2402c8af501ca 0x306e072830d0ee6 0x1f2439d8a010b4d) (w 0x128c288876d0eea 0x1e7c20a45a78232 0x8f402c80530dfa 0x139c09b83ab0752)))) (q (q (q (w 0x1f2439d8b3f0652 0xbac3b6877513ee 0x1d2a3cfc1190d7a 0x6340da849d0f26) (w 0x4d43ff854f00a6 0x1cec3d484c7026e 0x14043bd877f13d2 0x176a3a5c1190946)) (q (w 0x3b44f2479387d2 0xafc3434c1d81b2 0x172c57f86010d0f 0x1a1c3024c1f8832) (w 0x18c42f546878c02 0x15ac2634c218b96 0x1cd2611c51101be 0x309e2728c258f92))) (q (q (w 0x4c00480110fb9 0x19e437147dd9242 0x30a610185d89243 0x19a4482c90517fd) (w 0x30ae4f685d897ff 0x30b639b89e9163d 0x1efa617ca770f49 0x30b606f856b185a)) (q (w 0x30c62e086110bb1 0x1dca598cb3116bd 0x117403b4c338e62 0x9b261acb110042) (w 0xf409b4c378ebe 0x7fc5d54c39807e 0x2f6e0048bda9757 0x236a61dc515182d))))) (q (q (q (q (w 0x43c3924c3d866e 0x27cc38084a7029a 0x9e414087b30f6e 0x43e07282e504fa) (w 0x1c9631b85c11289 0xa5403a8073021d 0x1dac3ba8c05052e 0x43e0ff8af10ee6)) (q (w 0x2c4261fc14d06b5 0x1ddc500830d0d4e 0x31062ed87e90fce 0x310e1d386e71349) (w 0x802375c3a70dd5 0x8d430142018012 0x31162ec82670b7e 0x311e1fd86330bd1))) (q (q (w 0x3126252855d098d 0x312e32785c30bb1 0x2732626c0c30215 0x31464968c4f9442) (w 0x2c6a629c757048d 0x1b9c4e74c558a82 0x31661038c3a98af 0xe7c4494c5b81ca)) (q (w 0x4c008879098bb 0x19643d94c5f8012 0x231e4638c5e98c3 0x312c2ef83ef0e91) (w 0xf5c1ec874098bf 0x6d65c981b498c7 0x153e252854f098d 0x13225c9c633183d)))) (q (q (q (w 0x1d5260fc3d707a6 0x11642644c658dee 0x31a63a48c67898e 0x1ac2000c0010f15) (w 0x26ca3c5c3df07c2 0x1eca635c8ed044e 0x1bdc4f987230cfa 0x31b60fb85d88cfb)) (q (w 0xe7457881ff11b9 0x81c5e64c6f86e2 0x2f36326866b1286 0x23e2638c3a70dc9) (w 0xb945fb4c738d6e 0x31de29485b698eb 0x31e602981af0275 0x802165c2cb04d9))) (q (q (w 0x443fe4201930a 0x26164c980130012 0x1bfc25380d30991 0x196432785d50f6e) (w 0x317c32c87489327 0xeac1934c5f9896 0x9b40ec826a98f7 0x13c104826c98fb)) (q (w 0x8463a8821098ff 0x1d461928b77064d 0x7ce0f9823704cd 0x1ac2587c04f161d) (w 0x288445d4c818966 0x18cc2f54c838d6e 0x17146364c858b96 0x321e18f835698db)))))) (q (q (q (q (q (w 0x32261cb83951129 0x4e2645c51f12e9 0x1312646c1ad022a 0xbac57e4c8f894a) (w 0xfc41048b229923 0x27ca649ca7713d2 0x84264ac7b30b8a 0x31ea108c26d0de6)) (q (w 0x2c2a63dc2eb022a 0x170c2eb4b0b85d6 0x2e8e1628ba2992f 0x30a20c4c189026d) (w 0x129c2644c998b86 0xb6e16d8a149937 0x28564bc8419134d 0x327625b82f70d61))) (q (q (w 0x327e1d583a90df9 0x243a650c5111695 0x2e62651c9010c6e 0xbd43f74ca58a02) (w 0x1cbc3e14ca785ee 0xe8407983189953 0x299e2808a669957 0x49609284b51521)) (q (w 0x2362656c22b0905 0x22aa657c8970736 0x17ba658c8ed0736 0x1c0f08c2112b6) (w 0x1814300868104a6 0x1ea43bf495b8b96 0x256e318895a9967 0x32d62648a23026d)))) (q (q (q (w 0x94a65bc52b0d89 0x18143008253857e 0x32ee3328c289973 0x7fc3b9870915e9) (w 0x18dc4a24cbd9426 0x45c11c867c997f 0xfac1f284910226 0x10bc5be85fb0bee)) (q (w 0x1eb43e887f1085a 0x3306208851500b2 0x17e433c8c710649 0x136a638c6bb047a) (w 0x330e1fe85ef0d56 0xbb617682ef0ded 0x80c166865b16b9 0x45c08989f4998b))) (q (q (w 0xbec17e83da998f 0x12a425589e485fb 0x326632a8c988953 0x332602780db0275) (w 0x102a665c5770b6d 0x333e26c8ccd806a 0x49a668c7310ef9 0x81c6204cd38336)) (q (w 0x335619b892e9883 0x2e6a66bc30d05c6 0x16da66cc20705c6 0xc3266dc55b034e) (w 0x1a943518aaf955e 0x175a620c2071882 0x17246604cdd9326 0x2df42b183eb0226))))) (q (q (q (q (w 0x10446528a6718ce 0x145406f86b90946 0x27a439a87c90e1a 0x14ac27a45c98e6e) (w 0x27644f48ad49983 0x337e2928a2695ab 0x1ffa146c1e90519 0x200a659cb3f1966)) (q (w 0xbfc56548038602 0x7400f8aae9597 0x3386107830c955f 0x177a146c2b70519) (w 0xfa43138b1f14fa 0x338e50f830a856f 0x144417180e51696 0xd9c1c5816299cb))) (q (q (w 0x14f426d416386de 0x339e2c78be486df 0x339a674c6af09b1 0x172c3024ce78afa) (w 0x24ec3348be499d7 0x33b636d86d90af2 0x1ac2677c1b10269 0x24ec6734cf1818a)) (q (w 0x27dc3f58c7099cf 0x339e67386da99e7 0x310267ac5410d89 0x305660a8c4181ca) (w 0x33de2c4857917c9 0x80c47d83451179 0x33da67cc5df15f2 0x182467c4cf79276)))) (q (q (q (w 0x33dc36d4cf991ba 0x22f45a8894499f7 0xfa449b86430c6e 0x2d4646e860919f2) (w 0x2cac2ec8725126d 0x33e64f787258c12 0x131267ec75f04b5 0x23fa67fc5d714fa)) (q (w 0xb043424d0181ca 0x1dfa681c6e70dc6 0xfa460a4d059402 0x341e4a18c158c4e) (w 0x32fa684c5370d89 0x96c5cd8937047a 0x1dcc06e8709059a 0xdc41cf8a131136))) (q (q (w 0xd2c43c82e30db6 0x22f40ff8337122e 0x237436789710692 0x1b1430485851546) (w 0xb3412d49718a6e 0x2d0c6768942997f 0x2d42637c0e518de 0x5ba5a8c8dd0cb6)) (q (w 0x32dc49f8ca51532 0x27dc17180e516a2 0x1dd4500873b0eda 0x31bc3b989ed0ed6) (w 0xd2c43c8337122e 0x226c1b88971127a 0xe7446e81ff073e 0x23ec1a488bd19f6))))))) (q (q (q (q (q (q (w 0x31544a1416f8686 0x18c465b416f82de 0x4644a2893f16a3 0x316c09b8cbd1286) (w 0x5bc49b851500b2 0x33ec1b8839d11ba 0x1dcc39d8a0113da 0x3941718c6f0eea)) (q (w 0x21e445e88fb122e 0xd2c1a48343066e 0x2e6a0b7c971127a 0x169c5a14971847a) (w 0x24fc49e8c5b81ca 0x189c49b8bf30a76 0xd0c43c88bd11f6 0x2514362834b0692))) (q (q (w 0x245c0b789410c16 0x19ac46e4c6f866e 0x32f60f881ff1842 0x14ec49f85a71279) (w 0x18b449b4ced97e6 0x25041868ced19f7 0xd2c43c8a4f02de 0x32f419b891705c6)) (q (w 0xd2445e834311f6 0x33ea676cc6f1286 0x33b4072893d0a76 0xd0c43c88bd11f6) (w 0x250c527834b0692 0x27a43e54c6f98de 0x33ee1a488bc99db 0x31be63789450c2a)))) (q (q (q (w 0x138a685c34311f5 0x33b625184c719da 0x164c43c80dd1135 0x16a42744d0d8a7e) (w 0x1cec3d4842f0272 0xca43be877f0e5e 0x146c35d84110232 0xca43bc81368b53)) (q (w 0x8141678b448ef3 0x9ac57a82ab03ea 0x24e43bf876115fa 0x16411e82e31266) (w 0x81400083869a1f 0x2fdc18681ff03ea 0x2e8c135400181ca 0x1dcc4fb870915fa))) (q (q (w 0x69c1cf80010eda 0x1cec3df813b1136 0x3943bc81111a1e 0x31bc36788411266) (w 0x1aec1a188fb05c6 0x8f40b789410a36 0x22f402c8337122e 0x24dc1a588790692)) (q (w 0x2e8e29286c48003 0x16a449f8001127a 0x21e445e823d00b2 0x250449b834b0692) (w 0x23ec1718c6f02de 0x619b89170686 0x2374652855b14bd 0x1dec0ff894313d2))))) (q (q (q (q (w 0x169c194830d1686 0x1aec17189410232 0x2ab449e80e5047a 0x23ec0b78337122e) (w 0x41a588790686 0x45f8893f19f6 0x2d0c65e89428003 0x250407285a7061a)) (q (w 0x250a2d4c2e302de 0x18144ec85cb1686 0x1de409b82350e6e 0x2ad444d4aad85c6) (w 0x1645568d0d01ba 0x24f429d89370836 0x138435e81190b52 0x23ec19b89171086))) (q (q (w 0x21e436284f90686 0x25141a488bd0696 0x32f460d45a98002 0x24dc49e8c151286) (w 0x16a449f852f0a4a 0xd2c1a48879117a 0xb8c00089450d8a 0xcdc48b834311f6)) (q (w 0x60b789411082 0x10c413483ed16ed 0x1d3c3848137181e 0x146c3ba87730e76) (w 0x2d0c103848d00b2 0x18c431b8943126e 0x16a630489331272 0x7d410282ab1689)))) (q (q (q (w 0x2bf46078af504d6 0x1dcc4fb873b0e12 0x1643bc876d0eea 0xb8c28d823d0d76) (w 0x250c52e88dc98df 0xc2c5a181ff06e2 0x24cc49c8c6f061a 0x16a44a282e30c12)) (q (w 0x31be0b789410002 0x27b42fc86890bb1 0x33643b687730fd6 0x250c2e08b43040e) (w 0x8f463789370c7a 0x25042d489450d76 0x31be000860902de 0x226c49e85251585))) (q (q (w 0x31bc06680dd01ca 0x16042ca8be4997b 0x32f46854be59276 0x3366510894a997b) (w 0x245a5f2cbe50db5 0x33ec65e8d0d99b2 0x343e1a58878997b 0x17d43224cbd997a)) (q (w 0x31bc19b89169a23 0x226c1cc88fb01ba 0x31be1a58879073e 0x196c2e08aa50bb1) (w 0x22f431f8943041a 0xdc4000860918de 0x23ec06e839d11ba 0x21e41cf889b0732)))))) (q (q (q (q (q (w 0x164598463f8696 0x250c45e8937059a 0x2a9631886390c6e 0x4552863f1289) (w 0x237465e893f0a0a 0xe6447d80dd073a 0x25041cf889b0362 0x18fe1a5887902de)) (q (w 0x1f0c4f68a2b0e49 0x3292392c63f0002 0x3943928aa59582 0x250c1a188fb040e) (w 0xd2c43c8cbd127e 0x2c62392c93d0c7e 0x226c06f81b10b92 0x18c45f28937128a))) (q (q (w 0x24cc49c87250c7a 0x18240b789411082 0x21e465e893f0002 0x33ec49e863f0696) (w 0x1b6a000c63f19ce 0x1b6433a816f88e6 0x18fe29d8b368b93 0x281a392c57d0db5)) (q (w 0x1bfc3cd4ac185c6 0x3942d38bf69663 0xdc2044be585c6 0x15742b38c1c98df) (w 0x1a9c34c87508abb 0x30c61038c30983b 0x2b8a65ec0dd0e79 0x15f426c4d1387fe)))) (q (q (q (w 0x345e35185f69a2b 0x318268cc4ad09ad 0x128c271464f8c9e 0x1c6638c807698c3) (w 0x31bc2f447038e06 0x346e0ff826c98df 0x16da524ca491011 0x19a42044d1d8b0a)) (q (w 0x347e2e685ef0bd6 0x2c4435184a519b9 0x18a41f48adb03fa 0x9441974adb8a3e) (w 0xf8c2eb42fb85f6 0x8f43188944865f 0x33765af826b1286 0x18c449f841709e9))) (q (q (w 0x4dc4a1810d0232 0x1d844ec873b1686 0x108407288430eba 0x2d12690c0590a2a) (w 0x2bd43bc820503ea 0x16417186bb047a 0x25143188d069a47 0x337416782c91a46)) (q (w 0x24e428a80591a42 0x341e07286c51266 0x195c5a1820719f1 0x341c49b8b1b1286) (w 0x22f443c88fb01ca 0xd241a58343122e 0x44a486c5066e 0x341e2ad84d699f3))))) (q (q (q (q (w 0x10c2690ca271279 0x1fc5eb4ca99952 0x3945a54d23843a 0x81c1334d258946) (w 0xfa46204d278c42 0x34ae37789409a53 0x81c56f4d2d8a56 0x2f3c1844adf8cae)) (q (w 0x1d744ec8a77179f 0x34be32b820716be 0x252259dcb3b0621 0x2504698c0010dde) (w 0x34d632b85de9a67 0x109a69bc0011292 0x237269cc5d7185e 0x81c5ae4d3b841a))) (q (q (w 0x34f636184f496bb 0x34fe06980e30ded 0x2df26a0ccb71281 0x350e35d81190822) (w 0x351632981f713c9 0x1b9a6a3c6a709cd 0x12d46a4c1270346 0x17ea6a5c4ef09ea)) (q (w 0x1e0439883290d4a 0x353635d87d10f9a 0x1a8c1948cd10bf5 0x10446a684e70d4e) (w 0x334635d81190a12 0xca457e81150f1d 0x25226a6c23d0d76 0x334449f80011a5a)))) (q (q (q (w 0x245c687823d0c36 0x186c67c4d2d99b2 0x24fc6968d211a5a 0x24dc30d823d19a2) (w 0x343c2fa8843082e 0x13ca67cccd9122e 0xca42fd810d081e 0x250a690c9f70fd6)) (q (w 0x1dec53b8adf1636 0x252449f81190652 0x8f435d8d0f0002 0x336448b82e319f2) (w 0x2d0c4f78ade9a5b 0x353c60c89429a9f 0x44a480e51a9f 0x336448b8cf91a1e))) (q (q (w 0x7c42f74d519a5a 0x46a789489aa7 0x34b466c891719f2 0xb244fb8d4c9a9f) (w 0x2b7c5ae87df059e 0x136c1fe89430cae 0x24f42568d4f019a 0x24e41718d2d1aa2)) (q (w 0x245c00089491082 0x342c67c8d0f19b2 0x34141944d2d8c2a 0x341608c82e31a4a) (w 0x34b467c85411a55 0x135a67cc0011292 0xb8c6854d2587c6 0x3502695ccd9122e))))))))) (q (q (q (q (q (q (q (q (w 0x102a696c93f1a62 0x135c2de810108ca 0x35062c38a3f039a 0x27b42ad8d251a6d) (w 0x252456087730e0e 0x81c66c89170002 0x10c461785de9a6f 0x123406684db07c6)) (q (w 0x35044a0851b0b52 0x24f42568d371776 0x250c60a8657040e 0x34b430486c30c62) (w 0x44a4842100b2 0x25146878cd9122e 0xd0c47d893f19f2 0x16a45f989368b53))) (q (q (w 0x16a649f8cf9128a 0x1b1460a8541126d 0x336448b8c5b1282 0x16a467c89451a1e) (w 0x30be12b8136982b 0x169c3e3830d0e1a 0x46435e8b4b1a0a 0x341607285010946)) (q (w 0x24dc20d80591559 0x250c682894118aa 0x210c28080e5182a 0x33e44a280011292) (w 0x46435e84e11a56 0x336448b8d0f0b52 0x24f46848d32955b 0x8dc4fa4aad955a)))) (q (q (q (w 0x2ab468549f58476 0x1be406d81b4955b 0x30565128b428df3 0x1e0409c818b167d) (w 0x1272682c1190e1a 0x33746854d2d8faa 0x342e59f87f719bb 0x24e43c087631a0a)) (q (w 0x336448b8d2b1082 0x24dc28480590c12 0x2ab468785a90c6e 0x1a4a699ccf9128a) (w 0x1ba43c786790146 0xca41d387f70476 0x28e08c86bd167e 0x182466c8cdd122d))) (q (q (w 0x2ab431b893700b2 0x1ba66878cf9128a 0x1ba416782c90df1 0x4e4051877d0e12) (w 0x21044998939026e 0x336448b81191a56 0x18dc49b850900b2 0x252c6988d0f0b52)) (q (w 0x34cc3f48c6d1002 0x182400089490cae 0x251455686311286 0x1c2468540a399f2) (w 0x28c39a873913ee 0x336448b88411272 0x16430485a91a56 0x2ab46878637126e))))) (q (q (q (q (w 0x2d9a051ccf9128a 0x1a8c272818d0332 0xd0c47d82070bb2 0x34cc3e887e90146) (w 0x250c02c85090cae 0x182431b8631126e 0x16a435e8119155a 0x252467c89451a56)) (q (w 0x343c66c89170002 0x167461381388003 0x190c36240a3835a 0x60008cfa835b) (w 0x167607080d10ded 0xb8c0728a2517ed 0x13622d4c5010232 0x1b4a374c4ad0a4a))) (q (q (w 0x277436046f98d3a 0x43768946944b 0x2d9e1718ba6955b 0x2834613c3b90dcd) (w 0x16e266cc93b1086 0x24ec4218cd9170a 0x2bfc1298bdc970b 0x11d40414cd98b96)) (q (w 0x24a23ac17f02f6 0x18744a34cdd8372 0x72466e4cf98002 0x33ee10385de99bb) (w 0x17e2685c1fd13e5 0x1bf2156c2ad0552 0xf8c55345f98eae 0x161426c84d7019a)))) (q (q (q (w 0x2b0419a8916954f 0x156c52d88049a1f 0x24f41ce80eb0dba 0x193432d89e311ba) (w 0x34ae00089470c4a 0x34c634083b90dc9 0x201427f8d1d1279 0x1764352869715e6)) (q (w 0x343c3b989ed1a56 0x44a386251296 0x25242a181d3040e 0x33dc2db4805955a) (w 0x74c40283831292 0x27742ec48058a86 0x1bcc3ca83f29a1f 0x34ce1b88ce69a57))) (q (q (w 0x250222dc45b1a55 0x251c4028d378de2 0xfa45ba48058002 0x2dd6103862501d6) (w 0x35361338a930d81 0x14644a081d31a39 0x25246998b9f09f2 0x24f419a8917155a)) (q (w 0x22f4402893716ea 0x251a402c001128e 0x34325bac0010de2 0x343600089470d6e) (w 0x251408380c11521 0x136426b85c107fe 0x161469984ad154e 0x142c49b893d127e)))))) (q (q (q (q (q (w 0xc1427c851f0a2e 0x2504556894902ce 0x81c402887916ea 0x44a388bd0c4a) (w 0x2f3453284c696eb 0x34cc35388dd127a 0xc44186837106fe 0x20343bb89e914ee)) (q (w 0x34345ba86c1102a 0x21e406e8aad1292 0x22f43128207100a 0x2992402c001128e) (w 0x24f42ec84c70c9a 0xdc469986a50d4e 0x20543bb8311061a 0x29964068a7713d2))) (q (q (w 0x2b6c49b8b851295 0x251c42089331272 0x203453b89e90002 0x33dc1ce8ce7127a) (w 0x2994106820f11ba 0xd1c402484181ba 0x2a8c69d83109267 0x145c49e85851a66)) (q (w 0x24cc43c80dd1082 0x20543bb8001128e 0x210600089470c3a 0x2104499caad1291) (w 0x24ec5068bc69083 0xd1c43c48439086 0x161449e8517126f 0x1b044a58d311086)))) (q (q (q (w 0x210e6868001128e 0x12b45518d3b154d 0x24f449f85851a66 0x1b0427c85170a16) (w 0x2104000894719f2 0x170449b89331a1a 0x33e44028843128a 0x2bba402c9331082)) (q (w 0x210610687070fca 0x34da421c5c31929 0x20160008947100a 0x1a6c3528d0f0d81) (w 0x264c25284c89267 0x1a8c2eb45d58baa 0xc3249dc4c9126f 0x24f610382e901a2))) (q (q (w 0xca21d0c3a1142d 0xffc5a7493f985e 0x25160758a5a87ff 0x1e2a50bc4850dc5) (w 0x4400488470606 0xb8c35b8af294cb 0x12dc0618558954f 0x12de0098a648187)) (q (w 0x7ba532c37906ad 0x4ea15cc2b9057a 0x2dfa15ec0590a36 0x26ea556c98f0cd2) (w 0x22945ed4adb8de2 0x10f621e841a914b 0x2d3e07580dd1105 0x2dd6002800f0461))))) (q (q (q (q (w 0x2e1628a86271a51 0x28e25e3c5731949 0xa0c37e4a398a42 0x14f426f42838f66) (w 0x1b2c1ab4bcd81f6 0x1c9c3a18a4702a2 0x221c27d888482a3 0x14044d347439106)) (q (w 0x14144cc4bdb8a22 0x1d0e3a18bdb1336 0xdc41cf8b89061d 0x170430585d89713) (w 0x24ba617c65717b7 0x3dc1ed4c959442 0x2362673c4d909ae 0x23d267bc37706f6))) (q (q (w 0x33de67b891306e6 0x136c26c846d0815 0x34362ff86e299f3 0xc3a687c04b082e) (w 0x1b8a68ec381041a 0x1ea43f34d298d0a 0x12346548b1e9a67 0x37c5664d3787d2)) (q (w 0x279269dc4a30ae6 0x1b4a6a7c3e707da 0x29f45954d51903a 0x355e06f8b269aab) (w 0x3566106865b17b5 0x106a654cca90989 0x172c343441b8096 0x17560fe85d49ab7)))) (q (q (q (w 0x27f26aec63519d5 0x163c4824d5f8102 0x13dc21d84f09ac3 0x13261f484c88877) (w 0x139a6b1c1010fdd 0x345e3e487eb1a2e 0x35964d084ad1359 0x359e29b84ad134d)) (q (w 0x273a6b4c4650901 0x443d54d6b8dde 0x33426b6c9970026 0x160c0094d6f8c36) (w 0x8f46b74d718aee 0x4642828cee9adf 0x35d605780689ae7 0x176c2ec80e108b5))) (q (q (w 0x276453b8b43127a 0xb8c0eb83290ef6 0x21ac4b789150462 0x75e46b89c303e2) (w 0x1aa222dc75f0611 0xca26bbcb3f0f02 0x304617180e51822 0x35b2511ca231845)) (q (w 0x1eaa6b6c9970012 0x6140bf807f02b6 0x44a34d79871e 0x105e0258416928f) (w 0x10f220ec04b0839 0x263c5bf443d8096 0x239e4738be6931f 0x1caa5bfcc89195d))))))) (q (q (q (q (q (q (w 0xe6c16d472b8086 0x2f9e2e58c4685b7 0x2cb2623c2f71955 0xbbc604460f8c1e) (w 0x2cb61728b5285df 0x350a5a9c63319b1 0xe2c40c4c0989fa 0x12a61eb84a89033)) (q (w 0x347a655c0071a45 0xf4c6954caf800e 0x2b7e30a8ade99b3 0x2aba68bc6b91a2d) (w 0xfc6634aaf81da 0x30761eb8c1c998f 0x34da4fac04113e9 0xf4c6a74d1f8c3e))) (q (q (w 0x253e018894e9a47 0x306a50bca171705 0x11fc33e4b8385c6 0x43e1bf810e8cfb) (w 0xbba51cc4ad1471 0x143468f42ef81a6 0x253e202894e9837 0x1b5a68fc6211a5d)) (q (w 0x13ec5b14d2b8afa 0x34be2b580eb0946 0x17ea69bc15f0305 0x1aec11e8b431866) (w 0x67a2fdc6110b82 0x84c5b8419f8c4e 0x2caa5b8c2ff0b9e 0x80c0cf865b165e)))) (q (q (q (w 0x353e6868d4a9a87 0x30a26bdc52d0b6d 0x27ca512c5c1144a 0xda26bec20503ea) (w 0x280c3694d7f82be 0x834501c6c916de 0x2d026c0c3810cca 0x5243874b4193d2)) (q (w 0x360e02981388e1f 0x86c18c4d858366 0x2a3654688149b0f 0x36261f485131275) (w 0x21dc48e8b851245 0x363620388169b17 0xdaa6c7c46509bd 0xed41b34d918762))) (q (q (w 0x3656376892e9b27 0x324a600c0d31801 0x3942634d9781c6 0x33842ea830c9b33) (w 0x24cc18645d581ca 0x60403e8b9c9b37 0x216c5624d9d8736 0xc42562c38f02be)) (q (w 0x15ac62e4d9f8ede 0x1c8a62ec8cd11aa 0x16766c281370b3a 0x106a0b7c16f0db1) (w 0x2062299c5330a8e 0x7840f4824f12ae 0xfe42c884d683d3 0x1884316897a9b43))))) (q (q (q (q (w 0x11bc0f38b349b47 0xe3c17f80070816 0x164400941e78516 0x79c6d2c4d7166b) (w 0x79e0068007158a 0x79c6d284030025 0x79e0068007158a 0x3696467860b11a1)) (q (w 0x369431086151379 0x79c6d080129b4b 0x36860068007158a 0xe826d3c66d0025) (w 0x11a424d43a1842e 0x36ae33780129b53 0x2b141c785930dbe 0x2da6d6c00d000e))) (q (q (w 0x29fc03e82a31b52 0xa2c006838f0792 0x347a6d4c00700da 0x2b140094daf80b2) (w 0x4a6d8c00d000e 0x36a45b98db38102 0x340038ac5071e 0x1c5628db29b53)) (q (w 0x12b420d4db3801a 0x36d63588a850c0e 0x36826dbc2e3167d 0xb4a6dcc4ad0a4a) (w 0x2b2c0068da90516 0xb4c5b94da9871e 0x36cc145838f001a 0x51c19680c69b77)))) (q (q (q (w 0x2c415a8093015a 0x191436240ad8342 0x51e29f8db5018f 0x51c5638b350385) (w 0xa8c14f8da703c2 0xdb46d98dbb015a 0x14fc0f386ab06ce 0x2b141c78da901f6)) (q (w 0xbfc145800d000e 0x14dc06340ad9b72 0xa7c0f08db4818f 0x24a0a3c28b05fe) (w 0x2c415a85b5016a 0xdb40d0800d028e 0x2c617f828b06ce 0x51e10c8da70549))) (q (q (w 0x161c1da80b1018d 0xd9c6d981470d56 0xbfc056853703ce 0x340038ac50516) (w 0xae404940b1871e 0x2c41098b7305b2 0xd9c1b68db30342 0x2b429b81e70d56)) (q (w 0xa2c1c782ff001a 0x2dcc13881ee815b 0x2c614582ff0426 0x31e26984d10309) (w 0x36cc00682d3053d 0x10720f3c38f0516 0x9c622484410c6e 0x8f42e0811903ad)))))) (q (q (q (q (q (w 0x26c444889c90d7a 0x12e45e689311386 0xebc59a8da50842 0x1aac05881e7018e) (w 0xe3c1b38db3028e 0xe846dc8da10516 0x340038ac505fe 0x2c446b80ad0a76)) (q (w 0x36841c78db30d56 0xd9c1da80ad0a76 0xf2414582ff071e 0xe3c05683670c7e) (w 0x273a056c2ff0516 0x31e4e680b18dda 0x75e4df86571395 0x2dc20f3c6ed1225))) (q (q (w 0x364c4e642a58492 0xe3c17f80ad0dda 0x364c4e740ad8516 0xbfc6d680ad056b) (w 0xa8a056c38f0516 0xbfc15a8dab05a6 0x340038ac5071e 0x223215acdb30516)) (q (w 0x46427342b981ca 0x29dc618432d8946 0xe865e1801286db 0x26ea20ec34b0215) (w 0x1dbc09a44d18dde 0x33741d88aca8b6b 0x165a322c38f001a 0x2f4c53f4ac79786)))) (q (q (q (w 0x36c42348b35879e 0x2b1c0c2810b0546 0x85c56282b50d9e 0xe3c6d982d3053e) (w 0x2b4003800f0516 0x612563c645001a 0xb4c32280cd0742 0xe3c0068007158a)) (q (w 0x26021d0c28b1b66 0x27b44e189a51656 0xfa46544b718ee6 0x21d448080590a2a) (w 0x24725b9c90d120e 0x362c4944bcd970a 0x12845b88b731516 0x1b405b86b1090e))) (q (q (w 0x156c5428c131b46 0xd2c53f810b030a 0x364c2e7800f13ae 0x7c4151864d03d2) (w 0xa7c10b8ac70c8a 0x51c05682a505a6 0xe3c0068007158a 0xe8417f828b1b66)) (q (w 0x51c37689cc828f 0xa2c1c782b51b26 0xa946c988d705fe 0x51e17f828b071e) (w 0x4c0858bc30309 0x85c3228147066a 0xe3c00782d3053e 0xa2c0068007158a))))) (q (q (q (q (w 0xc8a0a3c0ad1b66 0x34d20f4c32b0d36 0xad6310820907e2 0x42a191ca4b15ed) (w 0x337405b81850286 0x1c00782c31032 0xa8c2348bc3015a 0xa7c10b81e11b62)) (q (w 0xe3c6d9800d05a6 0x2cd408541438516 0x50c53f81c9030a 0x2f0c23482170d06) (w 0xb4c6c982a3053e 0xa2c6d982ff001e 0x2b41c7800d000e 0x39444440ad9b62))) (q (q (w 0x65409a410b933a 0x2b60a380ac8287 0xa2e2a0852b0835 0x2b42161c4ad1345) (w 0x265a195cd59041a 0x4a1d0c4850dc6 0x30c2242c5950b02 0x13da322c20715a2)) (q (w 0x282459646838d56 0x265e10382689033 0x144c1f48bd10d81 0x2a1615482689497) (w 0xc442ad83710db9 0x17438a86fc958b 0x2cd60ff8310958f 0xf7a5adc1b116b5)))) (q (q (q (w 0x86c1158b718962 0x17e62fc824696e7 0xca25e8c2071b35 0x4646804bd393ea) (w 0x362e09384f69827 0x28f26cdc37f13d5 0xe3436c4da1874a 0x36b61f48b109b53)) (q (w 0x2c4418683e31aa5 0x10642918a269aa7 0x15f42c788a49b63 0x15fc4c24db38b26) (w 0x36d64d188b30b22 0x268445885931395 0x1dbe3b7830c8b27 0x26fa6dcc3fd09bd))) (q (q (w 0x27144d6897d15fe 0x1a6c22d826c9b77 0x26e429589ae88b7 0x15e44c74dbd9396) (w 0x18846144dbf8b12 0x10045504dc18cb6 0x2ba409287ef155a 0x1064294863304a2)) (q (w 0x26b44e2897d1b76 0x18842ec4125937e 0x370634b8dc084a3 0x26a26e1ca1f0619) (w 0x37164bb8999170a 0x25e43ba8a011941 0x3945c2830d12fe 0x371e10386990d36)))))))) (q (q (q (q (q (q (q (w 0x1e943bb89e91aa5 0x371c4e04d538f5a 0x195c4f8830c9b93 0x1a5c34d82070c42) (w 0x1a6434d8d529b97 0x1cec09b4d5381ca 0x373e166845a9b9b 0x2a0a6e8c52313a1)) (q (w 0x135c541c0cd07c6 0x12b434b869b0dd2 0x2a0c26c4dd38a4a 0x2a0e34b869b09ae) (w 0x230a3b7c76f0e79 0x233a6eac6390c6e 0x36626ebc6390c62 0x370c6ecc6990a2a))) (q (q (w 0x25e26e1c69b01ca 0x2fda6edc5110a2a 0x2a5c6664ddd8eee 0x263a666c4d709b2) (w 0x22c26efc57d0b1e 0x378606680dd1586 0x378e26b803509b1 0x14545fb8a1f1b59)) (q (w 0x5bc2c08d6c9bcb 0x2fcc5c189809bcf 0x15f44e489b1134a 0x35b435d86bd040e) (w 0x21ac4dd89311386 0x37a66b6857911ae 0x2e144548bf31141 0x226445588ad18b6)))) (q (q (q (w 0x340c2c08893114e 0x12dc1ba85790afa 0x29746f48a73128e 0xcdc0b786db0d7e) (w 0x37a61d08371060a 0x2fcc4d28dc31301 0x22d44e489b1147a 0x7fc1bf86bb0d7a)) (q (w 0x156c46b88f71262 0xcdc53983710db6 0x160425b4deb9bd2 0x251c1b98375112a) (w 0x1b6c0b78de91bd6 0xdc435f8305066e 0x101426f4de98742 0x270c31885ee880b))) (q (q (w 0x32843e387771686 0xcc01a89a51376 0x5ec2bf857b019a 0xa243568cdd0302) (w 0x35b40af836b06d2 0x272440187ab00fe 0x24c41c186bb116a 0x1a6446b89cf10da)) (q (w 0x37ae1d083711596 0x37b649786bd135d 0x37be44c86bd1151 0x37c61d08cdd1b39) (w 0x1ac26f5c6e71bd5 0x7c42e5895706c6 0x26946e38dc31386 0x6042ad857f0af6))))) (q (q (q (q (w 0x26046b6815f0966 0x1f44e489b117e6 0x24c35d86bd116a 0x273c43689310706) (w 0xec41e483c711ae 0xdc46f583b50766 0xd8e1d083371bd2 0xa7c5e180330309)) (q (w 0x20bc4d243b18102 0x7c401989bb1706 0xa7c15186af13ae 0x21ac46b836705a6) (w 0x200c3d5808110da 0x372a1d9c3a11596 0x30840bd89c3019a 0x208c14e829902ae))) (q (q (w 0xecc1448cdd079e 0x26c40408bf31302 0x1aec35e88b51392 0x273c43689310706) (w 0xd8c19b8de911ae 0x372a14cc3a106e2 0x22ec494892301ca 0x81c32b85d8853b)) (q (w 0xa6637382988767 0x56c05b84670301 0xb6a227c44f00da 0x6040bd84730066) (w 0x2fcc22783b106ca 0x1f44e489b1028e 0x29fc35d86bd116a 0x273c43689310706)))) (q (q (q (w 0xa641da83c9078e 0xcdc6f4837106c6 0x126a0a3c3a1025e 0xa7c1188631196e) (w 0xa6603e829117e6 0x27043588b850585 0x4a161c21903ca 0xb0c14f81ed1902)) (q (w 0x2da0f6c3a10b9e 0x1f45f9806d0532 0x6142aa81648533 0x145ec82c382f6) (w 0x4bc18281ed0532 0x33745f9897f11aa 0xe8403e88691a62 0x61459c8df083db))) (q (q (w 0x7b422889fd08e6 0xf1c1dd8ab100fa 0x21a46988cdd18ae 0x1aec4e389cf1bda) (w 0xdd445983a1125e 0x1afc0a3894706ee 0x51e19b8de906e2 0x7b647b8381139d)) (q (w 0xdcc14cca73128d 0xb6e0f686bf11ea 0x7b416d83770531 0x51e35f8de9028e) (w 0x23aa14ccde70db5 0x239a16dc8db0d7a 0xd240a343638b02 0xd964f88308828f)))))) (q (q (q (q (q (w 0x19344e182070c42 0x1a5c34d86d914ba 0x16242bc8d6c889f 0x24e1d0809292af) (w 0x28324fec3a11551 0xe8450d4a0d8742 0x29fe1d08ab09437 0x4a554c3a11739)) (q (w 0xe8416940138742 0x2ac61d08bea85a7 0x42411c3a11045 0xe8400440118742) (w 0x2b2e1d08cdc8013 0x35c225bc3a1096d 0xe846ce4b398742 0x2f0e1d08da6973b))) (q (q (w 0xb525ecc3a11b55 0xe8405642d58742 0xe861d08484815b 0x289a242c4ad1ba1) (w 0x113a5f5cb1b082e 0x13444e7444f873a 0x2b0432b89f089a3 0x182431889c3040e)) (q (w 0x1a5c4e784d1196e 0x26c435d89c9028e 0x24c422784d18d7a 0xd240a388d7066e) (w 0x26c42928a4e98af 0x24c435d86bd1392 0x37044e14cdd866e 0x284c3b989ed19ba)))) (q (q (q (w 0x51c62b88f711ae 0x2ad445a4cdd8d36 0x14445b18c230ab6 0x280466e89a501ca) (w 0x1a6c46b8a130eea 0x315c47b81470d32 0xcdc4984cdd8692 0x3374268c4d11ae3)) (q (w 0x269431c8ba29b3b 0x1af467289c91362 0x235c19d89310d76 0x1a6466e89cf1b3a) (w 0x32fc4c04ba3828e 0x182461489c318aa 0x278c29b864d0d8a 0x18b41344cdd8d2e))) (q (q (w 0xcdc09b89310642 0x31544c080590a2a 0x26940728dc11386 0x1cec38489ed19ba) (w 0x7fc50987750ee6 0x315c47b81470d36 0x32da62bcba31376 0x1af44e489b10c72)) (q (w 0xcee19d89310d76 0xcec46b8c5709a1 0x5219dcba31376 0x2eac45b44d18602) (w 0x1af44934639971a 0x1ae44924ba3934e 0x3376010817298af 0x367649586bd1355))))) (q (q (q (q (w 0x26a262bc6bb18ad 0x25da6d3c9290d7a 0x1f3a6d5c91d0d7a 0x290c3584dc38026) (w 0x379e19b8daa9b8f 0x232c19b86bd1175 0x37ae19b89269bd3 0x369a515c39d1455)) (q (w 0x28ac4714da7866e 0x25fc4bd8dc10bb2 0x34345134df18d2e 0xc244f78df09a1b) (w 0x37c634d897b040e 0x116c3b9868f1855 0x1a5c34d82070612 0x30ac6868da69857))) (q (q (w 0xcec0a38df100b2 0x1b1431b86310c12 0x37cc6868de89be7 0x2282686c6c50676) (w 0x372c25680dd1a82 0x18c44bd89791bce 0x353a6f9c6c50c6e 0x18c46d38d4f866e)) (q (w 0x37de02c8c2a9beb 0x37d430481471be6 0x4bc19d86c50dde 0x37cc6a78de89be7) (w 0x1b1419d812f1a1a 0xcdc62b8d9c9a1b 0x24a25f5cbeb18af 0x23c24dec9bd0d76)))) (q (q (q (w 0x236a478c9c714da 0x23c435d892f14da 0x37042ec864d11e3 0x81c184877313da) (w 0x1a5c34d8337137a 0x2fac3628609028e 0x195c3224a6d9a1a 0x374c2ad87069a9f)) (q (w 0x26f410386570612 0x1a6c5f58a6d066e 0x315c3628609028e 0x1aec45d4a6d9a1a) (w 0x343453688d1066e 0x7ac0f08dc694db 0x172c30283371972 0x315c361853b0836))) (q (q (w 0x189c6154beb8a4a 0x51c02c8beb1b4e 0x149429d8de71bd2 0x2972536c34914da) (w 0x14546d64beb874a 0x248c35d899e9857 0x19a41c684b6933f 0x24ba686c6d70db6)) (q (w 0x315a4e3c9c70d76 0x2c6c52784171a96 0x23a26cec33b025e 0x27b416685d91456) (w 0x2b04103877308b6 0x1a5c49189a3133a 0xe7431c826888b7 0x156c09b86db0642))))))) (q (q (q (q (q (q (w 0x2704494873b0e12 0x2e143ba877316c6 0x116c0728bf70a2a 0x1a6434d8df100b2) (w 0x26746fb897488b7 0x2c6466d8dd89b5b 0x26cc4bd873b1402 0x2fdc6728dcb0eea)) (q (w 0x116c14e8dad01ca 0x51c34c869b0c6e 0x3674362860914da 0x195c478429d866e) (w 0x27b42ec864d0cb6 0x26f45fb82070ee6 0x1a6c6ce829d133e 0x182453681470d2e))) (q (q (w 0x375a14ec3370d8a 0x23445008dd51856 0x22ec5fb86bb0eea 0x1b1419b829d1192) (w 0x29b40a386990d36 0x116e629871c853b 0x25e2468c64d04a1 0x284a478c9b3170a)) (q (w 0x29743d688e90eee 0x1a6c37383c317c6 0x268a4dec97509f2 0x103c4de8c538dde) (w 0x32dc5f8899b12b6 0x51c49186bd1332 0xa743618a6d0676 0x262408749bd866e)))) (q (q (q (w 0x37bc4a382cd0ad6 0xe7c1c682db0a9a 0x37b436d866b1a1a 0xcdc35f852f0a82) (w 0x30e45b1855b060a 0x19340728c1f0e76 0x280458883e30bd2 0x1a6c0a38bf70eea)) (q (w 0x1b0c34c89bd09f2 0x228216dc5cb053a 0x308c5f1897f156a 0xf0c3734be38d32) (w 0x36f2672c6db19b7 0x103c2708ce517c6 0x1afc16d895b0836 0x354c19b8a6d0676))) (q (q (w 0x28040728b630ab6 0x1a6c0a38bf70eea 0x1b0c34c89bd09f2 0x2e8a16dc5cb053a) (w 0x9a25d1c52f0a82 0x4dc19082650d22 0xa2c493897900b2 0xb6c2b48ba312b6)) (q (w 0x2c441f185ef03e2 0x1dcc39d8a010e12 0x3945fb8b630eea 0x1a6434d85cb137a) (w 0x13e4536833b028e 0x99619b829d0d86 0x15a44da86bb124d 0x32dc2ad8ce5138e))))) (q (q (q (q (w 0x267c62b80e516c6 0x51c34c869b04ca 0x1b0c27c8a6d0676 0x1672132c337053a) (w 0x9a411d8321046e 0x25d402c8627191a 0x2fc439d87091336 0x26643ba8773196e)) (q (w 0x267435e82071582 0x248c4c1885112aa 0x1b0c27c8a6d028e 0xa2e1328337053a) (w 0xb6e6f68ab51bdd 0x18e444c8b831141 0x372436d839d073e 0x308c16d84e117e2))) (q (q (w 0x99419b86c30b46 0x280434c8b630ab6 0x2fdc3ba873b1872 0xa7427c869b028e) (w 0x369a16dc28b01ca 0x23c2190cdab170a 0x1b0c5d18321196e 0xa2c1328337053a)) (q (w 0x9945a582da84cb 0x3945fb87751402 0x51c34c869b0516 0x1b6a132c29d09f2) (w 0x156c2b488d518ba 0x32dc0728b63119a 0x1b0c1328de91192 0x1a6434d829d09f2)))) (q (q (q (w 0x51e1a48a6d028e 0x9962e5821f0bdd 0x23da145c581118d 0x1604100429d94ba) (w 0x26ec2c688b485b7 0x266c2c688a68643 0x167637788d48677 0x1a464c0864311ad)) (q (w 0x268a428c69b16b5 0x249a478c9c1170a 0x2e14477495b9442 0x11c02584f2933f) (w 0x271e2be898e937b 0x29b62568ddf1ba1 0x230a5adc01308a9 0x16044c74ba38c52))) (q (q (w 0x315e4588be38b2a 0x251a16dc59505b5 0x5241b08a1314f6 0x1b9c56c88f3074e) (w 0x278c36d8aad0cd6 0xd8634a869b0b0a 0x17d420c81251a95 0x41a092c97d135a)) (q (w 0x5e40834a7b8182 0x378c36d85b70182 0x14842c28a3909e2 0x12542d94179895a) (w 0x1b6c0b789c69473 0xcc5768aac938f 0x18cc1fe822d152a 0xbec60685cb1566)))))) (q (q (q (q (q (w 0x4d46e0810d137e 0x1dcc39d870913da 0x284c06e81b10eea 0x23cc45881ff059a) (w 0x271c1b8839d073e 0x271428283050d36 0x1af449683b70d72 0x272a17dc147139a)) (q (w 0x31760a38c0d8dde 0x1bbc4db4d0d936e 0x26b417d8d0c9aa7 0x23ca17dc147136e) (w 0x18846e085d91456 0x1dcc4f68a2b8d2e 0x37844df8acf061a 0x51c182869b14da))) (q (q (w 0x51c4d08c5d0a46 0x1b642be8aac94db 0x21444584c5d8db6 0x271c0a38371073e) (w 0x15fc4c74851828e 0x146c4288c0c9a1b 0xbec536897d00b2 0xbee0a389b71342)) (q (w 0x23cc2c0837f1161 0x1b6c36c8a5d155a 0xe7c458485186e2 0x156c2b58a6d8db6) (w 0x30346cec85116f2 0x369e28880e5028e 0x156c1cf88d10db9 0x308c6cc89cb1162)))) (q (q (q (w 0x1dcc50089ed1942 0x26fc567830d0eea 0x1a6434b869b1b4e 0x14440728147060a) (w 0xbee0a389b705f6 0x5bc468c57d1ad9 0x36ae1b88da78db6 0x176a1d9c6970765)) (q (w 0x19a436b4dad93ba 0x256a6e3c58f1b7b 0x372617d86b70de2 0xf6a6e5ca211255) (w 0x374642380110026 0x8b26e9c4070806 0x2b6c17d4dd78012 0x8b41ed85ee85f7))) (q (q (w 0x211c00880090026 0x297436d816f0b02 0x4c00a4de1873e 0xbea6f3c0110012) (w 0x193437042fb9b92 0x15cc1c18b629b93 0x37b61cf8aba9bd3 0x23cc4a382cd021d)) (q (w 0x1b6c326866b071a 0x2de42ad85630dae 0x21444318967131a 0x24b2087c0e5028e) (w 0x271437386bb076e 0x140428a81251bdf 0x37b4458810f09f2 0x272c42883611342))))) (q (q (q (q (w 0x17440a3812f139a 0x18cc20c8686821f 0x2c542e586b51362 0xdc41bf829c824b) (w 0x23dc0ff8dce853b 0x18bc02c829d089e 0x37b445a81251302 0x370a092c10f139e)) (q (w 0x2e9214ec0090022 0x16246de43619442 0x2c560658160889f 0x15e42598c810ab2) (w 0xed449585cb0fba 0xd8437383b70776 0x1adc3598ded089e 0x370e35b8c951b7b))) (q (q (w 0x4926e7c3751165 0x2a0a087c10f1b86 0x4962c284ad0a42 0x17642ad8dc911ed) (w 0x28044f68d991b82 0x145c18687750ee6 0x26c409289a501ca 0x270c35a82070c4a)) (q (w 0x1a5c34d89cd139e 0xbec08781470d32 0x1af4510892c824b 0x352a6e1c1471507) (w 0x14a44e28dc98832 0x2e14496897d0d76 0x5e437389a1076e 0x272c4df8dc3135a)))) (q (q (w 0x43c0a3812f060a 0x126429485ba9be3 0x2e145068093123a 0xee44948923107e) (w 0x5e437383b70776 0x1adc097830506c2 0x4946f886b7192a 0x1bb4087c2fb021e)) (q (w 0x32560a389cd024b 0x37a634c869b1bd1 0x2ae62c185351571 0x16dc6658583096d) (w 0xedc1da83b9141a 0x26f629089bd0dce 0x26846e189ad1aca 0x6e1c147060a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16711630906),(4,14631403653),(8,14631403667),(9,14631403683),(10,1008895386771816544),(19,126033652970105136648265733),(45,9740061028098951421956),(46,9740205143287027277828),(47,9740205152083120300036),(48,62870636635070971071570060),(52,756688309946753156),(53,900803498022609028),(54,900812294652502148),(60,212522434562944746281378621978594027842483066687766532),(68,14942214005766452543494),(73,95668115996806),(81,2393564520198096608101986939879432),(85,92369782481033),(86,102815948365981),(88,17047715961),(95,124824616366432827151122451),(97,120960977117331),(99,17047716088),(133,8412670144302153113621),(135,6198664520544702242841),(146,6198651009745820131353),(147,819742003801809042),(148,963870386017198226),(149,963870386419859607),(150,777520038636113977860575043625),(160,127007687327907),(161,84628054283725385901482004),(163,136897184047129),(168,1924881752448672614255098183005977527084704378400391954438),(177,65893467774016297914056850),(183,16980222140),(188,9335065929424987127960),(196,84628054148616846921859080),(206,88521357598816),(207,89464237222574612355031048),(214,136903694819497),(218,237708063293524588113074192390),(225,66497856833785376866992273),(235,1135043460841013357),(239,124825206662251983023669283),(243,138550545686580),(244,1396149973036613654),(246,1144052855360430133),(249,89464347821974261319671843),(256,119860996178004),(264,27038940065495941533316295137257773418283620417540),(279,1026919682631073957),(281,103366643867802),(290,10847144907794660253730),(291,10847144912193109418018),(296,13134568224772870971428),(297,1076460377775333538),(301,10920801280799883427865),(306,8560329707622390669481),(312,75263602228335191608819848),(321,65798611401359282513404559324264660998),(325,9335047908976143605800),(326,11544125607),(332,139654956810397),(334,119861130395734),(338,1040434329870999715),(342,108203214755541699262816303),(346,13134644785965663854597),(347,2190750330402161762012256058769428),(348,9150269673679700271125),(350,84628386370159656816549908),(353,465521675725584822268471689356),(355,27038940035551093305113510616247447296829231792132),(357,89464347776934416151093256),(361,6899879515820582477958),(362,97318121750662),(365,1139532215987970132),(374,14499438109751106387972),(375,15237393441090730926099),(381,8264898015183776325657),(382,887309743919513732),(400,1144053408404865052),(401,93997782959210404656783396),(405,3800484175735438065709),(406,846786653429897556466059370521),(407,13134969048988400787554),(413,9335047913369357680668),(432,140202094829687),(433,9335047908976412041260),(434,267426484283635808378470940708),(438,15385071002865149321257),(439,7859258841836089974932),(464,139103053308061),(472,507612242114560930430376452229),(473,107599010167705960976916521),(482,206718655995932),(488,89070240825411),(490,179227241136199),(493,887298196832829572),(494,109412279795844),(495,950348591616016516),(496,1022406185653944452),(505,11953868503918762827780),(506,11953940561512800755716),(507,11953940565911115702276),(511,534854479687616651637969551493),(514,8117540287063461625989),(516,954875284611965060),(517,1026932878649892996),(518,1026937276964839556),(521,179226167279687),(522,179227241021511),(523,15436677319),(525,14362935495),(526,9187433410794406166660),(527,89070240825423),(541,1049456924771819670),(542,119311374540937),(547,574473094970082794893887996036),(550,14942340130748496445506),(551,139103590686925),(553,986377388634980484),(554,900808995714924616),(557,9924807708507631837218),(561,128452353245149422426816524),(570,465517444485211665817465389188),(571,1139523416203927700),(576,114912656949392),(577,774708206148550700),(578,1031445275377049801),(583,812120101421584147896101642248),(585,12396644407632368042000),(589,123159329734856),(590,1576312652513886238),(591,123159329734800),(596,262469585527588075253608267780),(603,981896881436541108),(606,59157542089216054855065195877165727765),(612,102762421305909871135760404),(616,8264983616569360810080),(641,1008923974476701785),(665,136903761911961),(679,12544213862120780636180),(686,17614238568164229386743450646725435398),(713,9150580424255361155100),(717,9298154428528259072029),(718,138549740183592),(719,1576312102422495262),(720,1648378493627318318),(723,93393098625440303915671572),(724,26297272793356932942602248),(730,11400484171913575448596),(740,139103523274924),(746,3791545929739032714090646036776848729871425542),(758,8707903660212067082409),(764,2068998914540794743476858210353158),(765,31133566412661804620914708),(774,13134626772667739963428),(775,13134568225872584286281),(796,1026915284315185189),(799,136904701550793),(802,32644797613770723155132457),(805,128452869835063674763231274),(807,14610312254268725903426),(830,18444864046566870888793636277804122116),(831,9187518998432269516950),(833,124808999780502),(834,16040902830),(835,1144041864204927174),(840,1144051210186719272),(852,15938536383717355175986),(880,139104060407981),(884,1121517267924459668),(885,17113669695),(889,14351864145614343290884),(890,14352044320389790793794),(891,14499438098204019703812),(892,14020088505352952971324),(893,1825580282690812405835944039596036),(894,14610172612439680614406),(895,15089733908562725355524),(896,15089787958356128956422),(897,1582216129874555527191914881269764),(898,299612925305010673274476331028),(899,765084727195193116863389728804),(900,3481897),(901,3514653),(902,3547417),(903,124827309915346555676090418),(906,3252489),(907,3318025),(908,14315015690164528848900),(909,3219725),(911,3350797),(912,126033542186047456325828627),(913,14462598659850004201478),(914,139102919499964),(915,14794640053176776130566),(916,127242468005662085500534803),(917,3763523139640452431888),(918,15385134061506068627506),(919,3481929),(920,3481959),(921,3481969),(925,3514649),(926,84628386370159656615223316),(927,3219739),(928,15237560108916392214578),(929,1008923978503487577),(930,3350811),(932,14499618272979467206722),(933,6308067097520485065691612328435732),(935,3514697),(936,421969742677092898114105378711087295365124),(937,3186983),(939,3252519),(943,2531625),(945,3547433),(947,3416365),(949,3481901),(951,1967574486820059665611604044750868),(952,8560320698774203957381),(955,3547445),(956,2393542227302386202213211216969736),(960,3547447),(961,3383611),(962,3416379),(965,801729803912790148),(967,23576378033472625478598662),(968,756693807639068712),(969,107598235323386772274618404),(971,3219781),(972,3252549),(975,420603628787006256175701531918310716899334),(979,3449161),(980,3514711),(981,139648849559684),(983,1040450275608535241),(984,1040449725517078678),(985,14610298737421724516418),(986,1026909785281298532),(987,15053020595190753755202),(988,729668911339962396),(991,84628386424220445135052825),(992,3449173),(994,1535760461839237140),(996,3383639),(999,963859390498111574),(1001,954852191243370580),(1003,810737003167514676),(1005,3514721),(1006,119860459126838),(1008,139650191532151),(1009,3449189),(1010,309517654655852345188011106340),(1013,3383655),(1015,1116981777828708472),(1017,729666712316706840),(1019,23576378033474275484352518),(1022,1134996176338190460),(1023,12617996332616766644249),(1025,855787295844049043),(1026,837725059920863261),(1027,12101501001654193168409),(1028,11437512784544503603222),(1031,8412471988114417819676),(1035,990909029164671124),(1036,299617156656059774624187260953),(1038,3416445),(1039,1026913082406707240),(1041,97318390186118),(1043,124826092412248034099478578),(1047,1067470223769706644),(1056,309517654655852345188011122733),(1057,2048768509300306193827614299308036),(1059,14631403655),(1063,14647012061241271173124),(1064,9335169519906755944501),(1065,120409074098333),(1069,986391134744920196),(1086,1008916277895307353),(1103,963880281621602393),(1106,119860458913820),(1111,8560320698775009304709),(1120,1144024266716422233),(1123,119860459012136),(1128,1144053408405823692),(1136,2548021),(1139,119860459044908),(1144,623990696393527666154492207129),(1151,35665599345142918407176212),(1154,119860459110452),(1165,67705823328126532246773849),(1168,2089071),(1177,36573991008492346287743012),(1178,837758600931737658),(1179,13134568226422340083780),(1181,7221379650771543236786418746949652),(1182,11363649242107258019859),(1183,421996660355358394052522362193109764456468),(1186,36573843380488864300179485),(1187,12483231802),(1191,76170185836009530773053573),(1193,554626153516774707917492453380),(1195,139654957113565),(1197,140202765713462),(1199,70126147164364328548991108),(1201,75264155698213596261810308),(1204,89464347821972611783745544),(1206,93998336303003415255498774),(1208,2109625631052552112206480117366804),(1218,138553096503420),(1223,136354073247864),(1225,31058125321384038766863754439154514044222273798148),(1227,89464348029142592689324040),(1231,564552644860652118851946094617),(1246,9408852905719825580212),(1251,1139547059462307960),(1256,8449599696438547857609),(1257,1008923978503233625),(1258,103366736637259346346434585),(1259,1013414381575577757),(1260,3416373),(1261,3088693),(1262,3088741),(1263,3449141),(1264,16980476085),(1265,139104060448981),(1266,2150158270771006118228631549427716),(1267,124259244089522),(1268,3416405),(1269,1387141674270367764),(1270,3481957),(1271,2924853),(1272,11400574283493642354724),(1273,14647012050793696116740),(1274,1582191373794258791636246970105860),(1275,3383607),(1276,124259512238227),(1277,3088695),(1278,56826413405900393277423750),(1279,1387177408666705940),(1280,3514709),(1281,309517654212945821691847933972),(1282,309521886043754398990899519508),(1283,11363649245956354228265),(1284,1391678813230661720),(1285,118211795796118),(1286,123706736386182),(1287,11363649245956354228269),(1288,11363757354887399489581),(1289,11363464594523139973161),(1290,8523404677778193956936),(1291,17113940102),(1292,193140408490553001469529890820),(1293,1013405584475758726),(1294,990910679572750483),(1295,2793781),(1296,2089143),(1297,10367507065323370291225),(1298,2454463748535957987331105765040169),(1299,118761685950662),(1300,102762089264516543759417349),(1301,881489781679406938966418858020),(1302,118761685950614),(1303,100065961246871),(1304,1071983720276500646),(1305,124259109585043),(1306,94906395879884483602112562),(1307,972895731307823254),(1308,1013430876934611145),(1309,2089023),(1310,139102516641949),(1311,8302007727800892760212),(1312,125908175700131),(1313,8560320693827207323812),(1314,138554371711148),(1315,2150158270771006118235229424582662),(1316,2393542229418190921537392270819348),(1317,299617156803705807899793629220),(1318,10957897434779428896790),(1319,136904701681880),(1320,977391630326628438),(1321,16980345013),(1322,567045152502920110435027959940),(1323,954858789118541908),(1324,1139536614571606189),(1325,4464580490782332067860),(1326,139103590383789),(1327,139103590645933),(1328,2531629),(1329,114852565098906732856778781),(1330,777463219196379063835288641562),(1331,12544177830023884120084),(1332,12544330953511867547668),(1333,8302007694811517321352),(1334,1139547059931512860),(1335,16980418733),(1336,990912329042010260),(1337,2089147),(1338,15301640250),(1339,3416421),(1340,841892317396766186440894095380),(1341,6641530511650326749316),(1342,2924885),(1343,140200551514246),(1344,11437512784544503603238),(1345,1148554252475359319),(1346,89464347794952113531158536),(1347,574469467638996418572978274436),(1348,17114710199),(1349,1387138925356941332),(1350,1697886199932551188),(1351,8560320698775009566884),(1352,8523368657784919367830),(1353,3088681),(1354,8707908163813708046537),(1355,16980222149),(1356,16979435613),(1357,9335097462319832473764),(1358,6936791021115491508372),(1359,1697887299645505556),(1360,1062977070912282820),(1361,16980345005),(1362,102768029566469341289062420),(1363,36573843362459620370456612),(1364,77075957755415031748624518),(1365,12580949703387970306068),(1366,9335169524312118607992),(1367,26599504347338682325344261),(1368,972895730703450244),(1369,1040457422299799716),(1370,16980344989),(1371,16980287645),(1372,1013427027905683616),(1373,139103321948317),(1374,139102986395805),(1375,139102516633757),(1376,11363649245956488470569),(1377,9335025397028340605076),(1378,93096623225728386392686612),(1379,1582206226354241226135316910358532),(1380,1535757713060167700),(1381,95668317429894),(1382,2535603290470436162648534027829268),(1383,9150611980239077974053),(1384,1607818055877279780),(1385,257522057164172482776318492708),(1386,126033652970117782307250201),(1387,99135754527523827993837585),(1388,139102919499930),(1389,17047486585),(1390,860289793879400594),(1391,13134644787066249322537),(1392,138548935073820),(1393,7969952822025031721093),(1394,1062976521021759651),(1395,990912329042010308),(1396,120411020517574),(1397,17114308769),(1398,1139531116543770772),(1399,11363757328498919055396),(1400,11363577188362316185625),(1401,299617156656059775173943246884),(1402,89464311009554755215458312),(1403,89464311135655545251635236),(1404,881488572200419183259267137589),(1405,13872496536165609447479),(1406,11437445230550093021225),(1407,1040457422434017446),(1408,99135496273106796059893768),(1409,11363464597821876183081),(1410,1387141124380270633),(1411,1121523316177952921),(1412,7708197100478522779962659396091940),(1413,11437512782895236112425),(1414,71334187369106840803901597),(1415,89464347790447414392070149),(1416,102761941677051505598177305),(1417,8707903660214080315556),(1418,837767947586076827),(1419,84628054328766330044620820),(1420,84627943648301887787311124),(1421,136904567357641),(1422,9187509997279993208996),(1423,102762421346446116274118676),(1424,102762421305910970848714772),(1425,7221379649562506678158901750562836),(1426,13134550210374361522212),(1427,102762421346442267177754644),(1428,102762421346442267177951261),(1429,13134568224771998818340),(1430,1387141124380139545),(1431,2924841),(1432,11990680904179520684036),(1433,8449455562006669402260),(1434,11363464594522804396052),(1435,136904701575369),(1436,123709890928803),(1437,217895582757038166813528195080),(1438,17281748995341499385611522403012345864),(1439,11437373172956055093273),(1440,1032535083446714748774889324564),(1441,11363649243207575085076),(1442,1582191373794443236556237485244420),(1443,11363757329598632009764),(1444,12544339963460102823956),(1445,102763306790159455309414420),(1446,574474001664461016664517189785),(1447,954846687443263509),(1448,1121523316178034903),(1449,69823915659915026832359586),(1450,9335025395928627650708),(1451,139649252008041),(1452,11437512780696078565398),(1453,8043699260422309838920),(1454,32644797613767974376046633),(1455,10920927384338698674184),(1456,240186059508878591315727818760),(1457,227807566732857313112256561172),(1458,1121520016703504534),(1459,11438129791437348708377),(1460,84628054247692739853574152),(1461,84628054391824420939399176),(1462,11438129808479778914342),(1463,11363757331797655191572),(1464,959382729979379844),(1465,8449568168490229342342),(1466,1026919682362613907),(1467,1582191373794258791633498526580740),(1468,35968937730808280984756244),(1469,9408884439714182324393),(1470,103367511405016791560798230),(1471,103907338846236),(1472,3088727),(1473,16118633946589890606718295215505088518),(1474,3726625148993387438105),(1475,1013428676904353937),(1476,6247608612711946062819597301874712),(1477,11363464595622852927529),(1478,1026913077574344741),(1479,309517654655852345188011122724),(1480,93701159931524692765458473),(1481,1144041314314805449),(1482,995415928669397190),(1483,918828893057810573),(1484,12544200349672563974164),(1485,257507548283359593711190442004),(1486,631415917338916857119002280070),(1487,36573732681995178113146921),(1488,1148520721129250976),(1489,900812292571865128),(1490,117659958976631),(1491,11438129791437348683801),(1492,11437445230550093045801),(1493,1026915276597567525),(1494,1008889887535603797),(1495,9150404814660045217944),(1496,105015910989958),(1497,1040450275608436886),(1498,1008916275814670421),(1499,12550635548),(1500,17114710203),(1501,837755300986986549),(1502,124258908168355),(1503,13872496543862459400265),(1504,8412471985915394564120),(1505,1067479020399337635),(1506,12282331180),(1507,102763306745121806009704468),(1508,1387199398630826004),(1509,13872496543861586862121),(1510,495231025565569714135125794841),(1511,881506399244266231986502672420),(1512,6247281772059056059876542721105940),(1513,3456776132010745004018079223040450416768843780),(1514,89464348038150891455676424),(1515,465521676315952699018382164108),(1516,1139541012483776675),(1517,1603340847884836900),(1518,8781695141208057897161),(1519,108203214782563847118823462),(1520,131403183644834),(1521,1139547059998924920),(1522,29319661241962540315353113),(1523,1062976521022054601),(1524,2150098839976533167854894152990724),(1525,139103590260893),(1526,2695449),(1527,9297974263098257735804),(1528,136904768676041),(1529,136904701567177),(1530,13134536690777708666916),(1531,11363577188362316300313),(1532,118761685827607),(1533,12138353934861957496840),(1534,2695465),(1535,9335119980317432512564),(1536,12544200349672429264915),(1537,16980344893),(1538,742796666782169733297973993489),(1539,12752093228),(1540,103366957998189880329822233),(1541,89464347758918368374235141),(1542,138555109081185),(1543,84628386437713650757304337),(1544,292179540974397115527594188822),(1545,292180146544152111757304176665),(1546,2048741264040418498981349084528648),(1547,7221379648655332684584615657373716),(1548,136904567349449),(1549,30528956027997586175721480),(1550,6287752498754880331020211216056324),(1551,1531272257522393108),(1552,1121526065091354788),(1553,12544222866021097381913),(1554,2810137),(1555,2089135),(1556,107598382910851810972770345),(1557,102762421292397422382063641),(1558,30528955996465789566951449),(1559,1603350193733672996),(1560,13134568225872584024105),(1561,2941237),(1562,56497625724535842859483891440925409293),(1563,11400556238304780255240),(1564,1261056275853246471),(1565,7221379648655221950059385349939220),(1566,136900740825132),(1567,777463219122592087540249108499),(1568,257522056795314166893839196185),(1569,14227767359),(1570,484611276759048373525919907085713213300772),(1571,815246651317002387),(1572,12544222869320035377172),(1573,1603340298196131876),(1574,7822230220408129495172),(1575,16644497528),(1576,16643981366),(1577,138552692973652),(1578,136904567431369),(1579,1139547059998621724),(1580,7221379648655221950065982755250196),(1581,250093207596888775321025060889),(1582,9335169519912998109304),(1583,7971868418978875625020946746196004),(1584,103367511432038939215175750),(1585,1860053724232704050),(1586,10883876259756947587076),(1587,12544182333624451440660),(1588,65305221574669726230795419363173744660),(1589,8264956587270854148140),(1590,13134568226422339739683),(1591,584377824689863854081204355237),(1592,7261870238004513334668136271986729),(1593,819754096349077556),(1594,11363577188362718978073),(1595,1013430876867469472),(1596,84628054184644544429195281),(1597,11437512782895235981337),(1598,10920940892388331905032),(1599,89464348029139843910148101),(1600,124259512541362),(1601,1148510272077357096),(1602,1062976521022021796),(1603,6368978691052274403652117551333399),(1604,103915995889692),(1605,7822320273704750841881),(1606,84628386437721347741392904),(1607,12544200351321898524740),(1608,11437445230550361497641),(1609,1032473428561955796012945801221),(1610,9371702659606349422617),(1611,13134568228071808999492),(1612,13134563722822712401961),(1613,12544182333623511449619),(1614,124259512262803),(1615,119686534117683002794442758),(1616,102763306790157805840179220),(1617,9187527986383426224180),(1618,12544200349122673451028),(1619,1116992225403764856),(1620,2109598406346506581414622848909320),(1621,465521676315952699018717667461),(1622,69217681669002059599462444),(1623,76473118411316372855619747),(1624,1008910226822627356),(1625,28412966877252667945926681),(1626,217903139613466025860607934472),(1627,136904768757975),(1628,70126220951332925597876386),(1629,107599010100150317097525289),(1630,84628386370166254490329113),(1631,10920801279150615986201),(1632,1121520016703406230),(1633,70126147119328882098208916),(1634,463926290647719977),(1635,1764762774112797123438590556241924),(1636,84628054184646193965113349),(1637,1013430327178862752),(1638,76472970796833586428920008),(1639,564567156804165031984178462917),(1640,31435871731112846156939289),(1641,819743653069250706),(1642,138555176222774),(1643,93096586390804076559630356),(1644,207996898847158477818741964804),(1645,2089149),(1646,703177750153868048357413519365),(1647,136903627808966),(1648,11363649242107861958661),(1649,1535760461839351828),(1650,17114833116),(1651,544758907139085341769740632196),(1652,990910679572963476),(1653,1044962122512515238),(1654,292182262422707962826025648148),(1655,84628386437707053687554068),(1656,124258908020883),(1657,1022615545308111231649531183145),(1658,136904768757961),(1659,1135006073687089211),(1660,68916741670855888258367620),(1661,107598382910851808959569961),(1662,11400416626716331769881),(1663,2190757759251544686370865824809028),(1664,292179541232683067103909191702),(1665,2089190),(1666,1072082673599152034199323746312),(1667,972894631594852445),(1668,136904768757973),(1669,982954919004746136508650536964),(1670,9150580473189266333816),(1671,140203370545351),(1672,1049464070926041191),(1673,7969952822025367265413),(1674,9335038908376978964628),(1675,1022571721747150195846537592854),(1676,990910679707459780),(1677,89464347812967062064930824),(1678,93091900251237576618647572),(1679,37782658375505168960921608),(1680,562182363670514569638821320455558934183974),(1681,2150185509078721673959301611405318),(1682,990910679573217349),(1683,10920927384338698674214),(1684,17114644654),(1685,139104060399829),(1686,1765463836863447070),(1687,29319661241962540181110813),(1688,17114652847),(1689,2924887),(1690,13134644787616005259300),(1691,66499000599488434212601996),(1692,2190757759251544668352068463411268),(1693,2535603290470288584192343247396889),(1694,1121524414749917334),(1695,118780098020886115820675078),(1696,68917073725761663851364509),(1697,30528513220551081382453256),(1698,1393944954803470532306562123364968728857985028),(1699,103367511405016790554009622),(1700,1148517970739388562),(1701,9408812373322172383384),(1702,299617156656059768576068075556),(1703,37782732347132897147633705),(1704,15385147574504645165116),(1705,136354475253880),(1706,12581165902560712269860),(1707,102762421346442267177754649),(1708,1603338098971156525),(1709,1144041864204951750),(1710,1040457421292904614),(1711,584369662927768277511774249117),(1712,9335047916675745087540),(1713,74961259858751870397988984),(1714,1117008714118381652),(1715,9187455946938645217366),(1716,114912388489360),(1717,17047715937),(1718,17047437516),(1719,3800421132487614603289),(1720,17047691318),(1721,84628386433217747979804692),(1722,941344691298836612),(1723,2474746155116667824822939088732185),(1724,628940037776913479627451900052),(1725,1013430876867133593),(1726,119988322805682997972582406),(1727,8080529691580627828893),(1728,37782658519623655907237908),(1729,84628054184646193696653329),(1730,84628386437713650757320721),(1731,8449455562006669320340),(1732,7221379654700699738004498948890644),(1733,64987511328610068534067346),(1734,8449599694786998206597),(1735,8117540287063730528404),(1736,846779546028294298),(1737,1148521271623303338),(1738,138550679904310),(1739,1032473428561955796012945842181),(1740,102762089264516544363667481),(1741,11363442076524667445268),(1742,42041865971292480252902629069669441556),(1743,1265544484197007380),(1744,139102516519069),(1745,125357748199465),(1746,126459139391593),(1747,139654957015228),(1748,16980476091),(1749,139654957015101),(1750,13909313461470162878500),(1751,309515537891785217990958850073),(1752,127008023158985),(1753,139103053717532),(1754,1135028610454421532),(1755,11437373172956055117849),(1756,8449599696438547783828),(1757,74959525675627517491986504),(1758,9408979014206777925751),(1759,1139547060267884664),(1760,1603346895064113193),(1761,77077322575763161049636889),(1762,564565343267803042475728511001),(1763,139103590588621),(1764,77077544369090394202751128),(1765,140203168415798),(1766,15827702745755375796232),(1767,9297861642865298858037),(1768,119860459249796),(1769,125908712857797),(1770,1121524415822626856),(1771,65893984251321865720864930),(1772,102763085406710922584956953),(1773,1008916273667153945),(1774,15975263206789704204313),(1775,1139547059999383672),(1776,76473118411324068094869661),(1777,990910679573217413),(1778,250089580634908450249656123417),(1779,123159933714528),(1780,37783322584410204592644116),(1781,136904230830134),(1782,16980385949),(1783,1148554259857342583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c4c784b30ab1 0x37244be4df18b72 0x156c5b18dd909f2 0x28041ab81491be2) (w 0x26b43b687750f06 0x1af41bb89ff138a 0x24b44a38a0d0d76 0xedc1da83b914fe)) (q (w 0x1a5434d86e7074e 0x370c072812f0d32 0x3254087814710ca 0x16f2087c12505f6) (w 0x320c46b41259b1e 0x43e0a3810f11a6 0x273217dc58f11a1 0x42468c14715b6))) (q (q (w 0x36d2641c5910afe 0x25ea64ac4b91b66 0x379a6c7c6290c3a 0x27bc2ee4db58b1e) (w 0x136421a84dc9b87 0x2a0e54189ac9be7 0x23441b08df5828e 0x1b9c0d08b149bef)) (q (w 0x1ac44c7838d15b2 0x12b42e58dc718ba 0xdc44e34b15956e 0x23cc1068b2498bb) (w 0x1a5c30f89c7073a 0x3174185877313da 0x36c44be8b15137e 0x1a6c55b88b101ba)))) (q (q (q (w 0x26dc0a38c0d028e 0x2c566fb88d1028e 0x2c5435b895b0de2 0x51c6f74b1591a2) (w 0x372a592c8d1162a 0x2c9435988d10d6e 0xb5c5d04b15962a 0xddc1c0894711e6)) (q (w 0x3176337898e964b 0x1f45ce8c4d0309 0x23cc5658be31956 0x251c1ba83731162) (w 0xeec1da8a7f05aa 0xdc443283050dce 0x234458a812f1a62 0x2e825cec147021e))) (q (q (w 0x1fc14f82891596 0xb5c18687ef03e2 0x1ddc1da82a51006 0x22c43e3894711e6) (w 0x37a465083770702 0x1a6c1b88b9d1396 0x1444432810f0d32 0x2c544d080e5136e)) (q (w 0x272a152c14711a2 0x156c2b4856b14da 0x26dc28882a516f2 0x51c58a89a101ca) (w 0xa9646881471bde 0x29b62c085950fb9 0x23444ad86f10549 0x358a152c2a50d6e))))) (q (q (q (q (w 0x145c64548d181ea 0x2e762948dc8962b 0xc146fa84ad1379 0x26f61528147139a) (w 0x1db44a3870f1be1 0xe9c1da8a7f0af2 0x2144373898f17ee 0x268434a869b089e)) (q (w 0x2dec5068a83137a 0x43c4e686350b96 0x1c3e0a38865054a 0x29fc4a38a351be1) (w 0x156c37383a7076a 0x1dd43c18a011bb2 0x272c5928bf70eda 0x172c5bd8a0d0e1e))) (q (q (w 0x219434a869b0c6a 0x2a0c5108b9d12fa 0x4bc15289cd021e 0x1c3e0a389bd1342) (w 0x251c55d83751161 0xdc44e686e7076a 0x37a40e688b090a3 0x2fdc42889cb164a)) (q (w 0x26fc61587c70eee 0x2e744be85150e1e 0x26840728a831442 0x4bc34c869b137a) (w 0xa940a389cd021e 0x51e0a389cd1bde 0x43c0a383330fc1 0x2aec1ba88988e1f)))) (q (q (q (w 0xdc437383b5122e 0xb5c4eb48519442 0x245c46d8899076a 0x24bc1bb83810706) (w 0x24a2428ca2110a2 0x5e46de89231bca 0x247418286990d36 0xd844288a21173a)) (q (w 0xa940a386b70e1e 0x28846ca812f021e 0x372c0a386b70e1e 0x51c35986b70e1e) (w 0x51e21d8416821f 0x5e634b86270f25 0x1a641f4850d0989 0xd860318092854b))) (q (q (w 0x10ee34b869b15a5 0x33d2387c4af1ba5 0x2a642eb47938c6e 0x1dcc50089ed098a) (w 0x214634c86970eea 0x25f24dec66b0be1 0x160c4c749d78c5a 0x2a0e24b85ba946b)) (q (w 0x53c0a589f30505 0x1a6c1ab8355029a 0x34ac6da42838d2a 0x33aa34ac9e30dae) (w 0xa2c4494a998c62 0x2aee0b784b68517 0x2400880130f69 0x21dc35e888495a7)))))) (q (q (q (q (q (w 0x2dee00887f2964b 0x2e8643b86bb1115 0x7846408aad1909 0x172c5a98aff03d6) (w 0x322e336898e97c7 0x1fba54dc21f1535 0x34e2650c223042a 0x187c24683e90a1a)) (q (w 0x13bc207841912fa 0x1934337898f0966 0x3332655c6d90d2e 0x1ebe2568ddf0f5e) (w 0x1a0450d8dbf1af5 0x2242675c8650dc6 0x34e60878cf58696 0x2de26b1ca7d0549))) (q (q (w 0x21bc0008375169e 0x1b9c6f0855b076a 0x220c1a4830519ca 0x223a5bcc34b021e) (w 0x14944438b790dde 0xd2c27c8b25196e 0x18c42e58a4f066e 0x2c925bccd39021e)) (q (w 0x2c960878d391442 0x280436d855b0549 0x5e442887e71712 0x1494443888307d2) (w 0x1a6c3628cb709f2 0x2b0234dc627021e 0x1b641ba864d13e2 0x1b941da83c30002)))) (q (q (q (w 0x289c55b85ff10de 0xcdc43b8bc10d2e 0xd24438887f0c4e 0x1b0e361810f1112) (w 0xa944378ded110d 0x1b6c5a1855b169e 0x1f9c1b887771402 0xfa40bc843b0fd2)) (q (w 0x189c34d86c31106 0x222469c8bf310fe 0xd245e08871164a 0x43c19b887716f2) (w 0x15a46b181788d37 0x21fc29288871106 0x1b0e5f986c5196e 0x21461bb8a730001))) (q (q (w 0x21c459286c31111 0x223c5bc83491782 0x2b02361c10f0d36 0xecc3f4877710a2) (w 0x1a6c44786c30c12 0xd2419b887110ee 0x43c5bc88891a72 0x288467a469b8696)) (q (w 0xd2c087869b1742 0x73c0de80928d37 0x73e1f28282837b 0xa0e20382290be1) (w 0x24a2cbc46d0b2d 0x2bfc5ee8063057e 0xeca031c5cb0c66 0x1a6c4e642bf8c42))))) (q (q (q (q (w 0x315a361ca210767 0x26842868d9d01d6 0x33945f1897d1bbe 0x26b467589b7068e) (w 0x22341d9892d0d7a 0xa5a428c69b021e 0x2142330c66100ea 0x1ebc4d648518d86)) (q (w 0x2144361892d0d7a 0x1b9c1d947af8d36 0x2c1465588f293e3 0x26dc4df87e90eee) (w 0x24b435e89ad19d6 0x21441a388d30d86 0x1ebc4d0810f111a 0xed44a383c30d36))) (q (q (w 0x26fc51583b313e2 0x21441a388d3159e 0xc1434d810f111a 0x70c1b988f28f5f) (w 0x1b9c1da8a7f128e 0x2ca415288b10ab6 0x1f9c21d8a0106e2 0x26840bc83e90c4e)) (q (w 0x514528852712fa 0xd1c4698acf0f5e 0x219442889bf060a 0x1af44d68ceb136e) (w 0x22341d986c3125a 0x26da0bcc69b021e 0x101c1ed86ef1672 0x47c09f84db09b2)))) (q (q (q (w 0x26844d6886509e2 0xcd449686bd1aca 0x5e44e5810f111a 0x27b415f42a58d36) (w 0xafe4df8ac10ee6 0xed44a38377054a 0x27340bc89cb13e2 0xcd4496834711a6)) (q (w 0xa9634d810f111a 0x18cc20c83fb0889 0x1a6c0bc8c0c8767 0x10ec54189b68877) (w 0xecc574898e8877 0x18e432841900c6 0x13c4259843b131d 0x26b44f8886514fe))) (q (q (w 0x273419a892d0d7a 0xece34d810f111a 0x132c11b83eb039d 0x27dc3c18a0103d2) (w 0x3ac4ff876d0eea 0x218c4b3898d0d32 0xcd4496834711a6 0xddc34d810f111a)) (q (w 0x22c405482c2839f 0x16dc2ad81cf0b76 0x47c09f86ef136e 0x18c4be83b3021a) (w 0x1af44d681791396 0x43c4468335125a 0xf0c1dd83a7054a 0x29fc04a83b5128e))))))) (q (q (q (q (q (q (w 0x1a6c43289cd13e2 0xed44a38377057e 0x27340bc89cb13e2 0xcd4496834711a6) (w 0x18e34d810f111a 0x5e44e5852d1aa5 0x24b435e89ad00c6 0x1a6c087888d066a)) (q (w 0x18c69881bc80c7 0x1a6c4468865139a 0x1aec6284063821e 0x18e34d8063138a) (w 0x28b209fc40715c5 0xcd444841798246 0x18c3f0810f039f 0xafe02085f8854b))) (q (q (w 0x35ec2c480091561 0x13d4259804b1436 0x4c5bd42c389e2 0xdfc44c43b38012) (w 0x297436d88db14da 0x2884152443b86e2 0xa943788926854b 0x1f722fcc0630d6e)) (q (w 0x16ec2db84670af2 0x2e9443b852d03a6 0x18c35b810f054a 0x1adc6ca410f8bf2) (w 0x18e152810f00c6 0x16a087c58f0765 0x356a02dc42d15ae 0x12f458f42a58c62)))) (q (q (q (w 0x12f61f48a7713d2 0x305c2e185c50ab9 0x27a410385db097a 0x21522aec3e914ee) (w 0x17e601f804316fa 0x2e6234dc8051285 0x5fa361c56b01d6 0x1141b047af8b02)) (q (w 0x16042ca8d6c86c3 0x27644f48a788fc3 0x27162c08de690a3 0x27c607c80ef0029) (w 0x2ee25580bb09cd 0x139e2e086111975 0xd9250dc27703dd 0x1fba1b2c6a10d3a))) (q (q (w 0x3ec5aa4a2b81fa 0xff43208444945b 0x2042536c06714a3 0x8341884a798e5e) (w 0x23bc1f488e29507 0xe42aa85969563 0x5ee03f818502f6 0x258a2cbc3f10bb5)) (q (w 0x32e4302800703c2 0x2422a4ad78b96 0x7841294ae38022 0x1eba0f0c6050c02) (w 0x117c2ef425382be 0x1ebe3188ad688bf 0x7a256bc0310815 0x27aa0f4c03f0082))))) (q (q (q (q (w 0x15f46da4b2581d6 0x86c11587ee9673 0x165e104859696ab 0x2d8a5bcc23d17bd) (w 0x106c3d74b7b894e 0x1576286855c9713 0x1ac24fcc30113f1 0x29dc2ed4b9985fe)) (q (w 0xe4c1294ba18ef6 0x2e9606c8c9a84a7 0x2dea5eec0ed19c1 0x287c2664b7b81b2) (w 0x3b41f88bdd17bf 0x7660ec824481db 0x12f628786230979 0x17ba5f1cccf1a31))) (q (q (w 0x12bc68a4c178c6a 0x84c12482749937 0x32ae3ce84148427 0x2bf265bc66f0db9) (w 0x15c4fa43238646 0x32ae6558b7c80af 0x36606c8ce31749 0x136a5d2c0fd14a9)) (q (w 0x2dce1fe8ab316e6 0x21ea22cc45908bd 0xf5c1e989551622 0x117e3cb83f487af) (w 0x2d025bdc2e916f5 0x165465b4b4193b2 0x333e1f784cc9977 0x2582670c6690dbd)))) (q (q (q (w 0x338e1ec83d30bba 0x2592381c0190e05 0x25364ac894d0cfe 0x25965be8c25026d) (w 0x9b2670c59519c1 0x1022675c0590c5e 0xbac4a340318062 0x17043088c2899eb)) (q (w 0x2e1e2a18b869853 0x9aa49bc9370995 0xf642eb4d1580b2 0x76c1224d3987a6) (w 0x356e2c68abc9aa7 0x10b25a8cb511711 0x19bc3ee4d638e9e 0x238c5ec8ae29acb))) (q (q (w 0x440048b5a95c7 0x365633488e696b7 0x2c826cec2930ce9 0xb8c5fb4b2189fa) (w 0x27644f485d49b63 0xbb617683269b6b 0xc2a6dec62b04d5 0x1a8c2654dbf85d2)) (q (w 0x2a6e2e58a9a9b93 0x2ce256bc47115ad 0x18c5404b398b0a 0x202603188089503) (w 0x344a132c63504c9 0x172c60b4d138a7a 0x32ee1d28cba982f 0x34025c3c1d1170d)))))) (q (q (q (q (q (w 0xddc5014d0180c6 0x30460318c109407 0x2d32609c6bd1825 0x160c0924b4d8a62) (w 0xa2e239828a824b 0x3625bcc61116f1 0x18c57940d985d2 0x23fe03188fe85d3)) (q (w 0x35e2524c0631491 0xf644214af3815a 0x1c0e04b87029087 0x2892051c1170145) (w 0x14b416141178c22 0x289635e8d768587 0x1b722aec6270ab9 0x2d326bbc46708d2))) (q (q (w 0x13ec3614b4d8c76 0x2de635d8b788d87 0x28a01ec03d0e05 0x1acc08b40a38a0a) (w 0x1ace3118a4a822f 0x24da381c6351535 0x1e2a49bc3ef0cb2 0x175a525c0090026)) (q (w 0x1e141ab4a9b8cc6 0x2b044708ba89af3 0x15e028805691c3 0x330a6e5c03707b5) (w 0xff43208a8f174a 0x28ae0788a2a974b 0x269a51ac5771469 0x339a6ecc51b0a12)))) (q (q (q (w 0x351c59f4de19bc6 0x3d408080149a8f 0x37a608081849bcb 0x351a6f6c0dd11fd) (w 0x351e08c89f70f92 0x26d22e3c5c70bed 0x25e44d389271ade 0x376428289768bef)) (q (w 0x1fba4dacdd912f2 0x15626ecc10501ee 0x2412517c4f7145e 0x37459d4def8afa) (w 0x37c61758b3e9677 0x2f606880bd0269 0x37d635585cf1bc1 0x1a401580291985))) (q (q (w 0xff4222843f015e 0x135c1fc8dd080d3 0x18f403440af9bc6 0x2ce436d40698a76) (w 0x37de07b8b549ba3 0x2d126fcc6a50bb9 0xc9419382430482 0x36b63528dac8487)) (q (w 0x37ee00580030fe5 0x37f635983071275 0x17aa647c561191d 0x11c40184c6f98de) (w 0x176c6a285d68063 0x259a238cc8f1086 0x31844c3494d929a 0x322c4794d4588f6))))) (q (q (q (q (w 0x352e2958d4a9917 0x37fe3b687c90ffd 0x16d26e2cdc51195 0x36c42808e018232) (w 0x62c0a14e0381ca 0x17e46128c388287 0x3512612c50109c2 0x15ac0b84e0588fa)) (q (w 0x22cc2c589b89c0f 0x188410182669c13 0x292e0088a4a9c17 0x292a706c4a5098d) (w 0xaec3424a4b908e 0x1db44fb8b668577 0x24cc1744b679b62 0x2a82707c20d1267))) (q (q (w 0x3622708ca970cd2 0x277631186c113ba 0x2d8a4abc9571375 0x31a2709c0e505ca) (w 0x77424e87d51a7e 0x17e42a881930c92 0x27a43d4835506ae 0x1dfc23e83d90f0a)) (q (w 0xc9c6598a250ef6 0x128c270811905d6 0x64e35e86c90a02 0x28ba0eec6bd1a8d) (w 0x160448243d98966 0xb8c1728916893b 0x159e2b38cce8aa3 0x23322fcc20d1655)))) (q (q (q (w 0x19264d98979170a 0x13da48bc9c50db5 0x19bc5714147828e 0x37c5e34a2f91c6) (w 0x2cae2fa868495c7 0xfa43608ad51019 0x2f1e03185170c46 0x27a453b8db51275)) (q (w 0x4645244c6981ca 0x60c052817e9967 0x60e5e185f0814b 0x27ee36089fb167d) (w 0x26c24e2c5951389 0x83c6854ccf994a 0x351e70089ea9a17 0x36da6dac1e50605))) (q (q (w 0x15fc6f34e0193ee 0x14944d345918b22 0x14ec58d4e159336 0x385e2be88c69637) (w 0x16da70ccdd30be1 0x377c36b4e1b8a42 0x16d62da89ea9c3b 0x1be2ad806f02e5)) (q (w 0xe3c03f894f0071 0x253e2bf8d368073 0x34de0b78def0db5 0x20226f7ce170db5) (w 0x12bc0b24197832e 0x8ac1ee4e178962 0xf7a70fcab30436 0x1b02710c22b0436)))))))) (q (q (q (q (q (q (q (w 0x147c1744b819702 0x382a712c6231c47 0x161426b4e0b859a 0x29f653e8b209c4f) (w 0x3462714c5211a31 0x114433a4e2b8a4a 0x38be292841a9c5b 0x2de4718c68915ed)) (q (w 0x38d633680109c67 0x2efa71bc6290d81 0x14743604bbf8a3e 0x38ee06f8d729c73) (w 0xe3c56582891b21 0x8341b983089b23 0x19ec2e34e3d85ca 0x43e2be810e8b8f))) (q (q (w 0x2d4233dc2351435 0x286e52783370a6e 0x2dc2087c10f0db5 0x2acc4e888af042a) (w 0xbd46f04b518b96 0x1b925b8c4ad0d62 0x340a15dc3670576 0x1e643dd4de18bea)) (q (w 0xb3c1648a468f77 0x2a7617a8a9c9c7f 0x17ec57a84230bb5 0x1c2431382070b82) (w 0x108e5a1877313da 0x4640ee86eb1a2d 0x1aa43c0832883bb 0x345630d8d148dd7)))) (q (q (q (w 0x128c511ca231c75 0x28a60718a289a2f 0x2f4e1758c7b17a5 0x1adc3128a091685) (w 0x293c26786b09c83 0x3746b94e438b96 0x1540d981389c8b 0x13b6276841a9c8f)) (q (w 0x1baa724c6790d25 0x99a375c5c1047a 0xb3c1354e4b83fe 0x76612b81d89c9b) (w 0x38f43b989ed1ab1 0xa5c22e85de9c9f 0x326c525445d8cce 0xf6c1ef84d69ca3))) (q (q (w 0x211c00980090022 0x41c0df81609ca7 0x36846658ad90186 0x1b6c33a83a30722) (w 0x27446f1845113c6 0x6fe2c28535095e 0x161429a8a391ca5 0x2ae472941bf837e)) (q (w 0x278e30e8e0e8723 0x137c35783f91ca1 0x14d42c281bf09b2 0xfe608c8dec837f) (w 0x21945068a350b6d 0x222251cc3b90a6a 0x222e438888b11c2 0x2ae64d483f91159))))) (q (q (q (q (w 0x2b044d58e010ed9 0xfe444948e191c2 0x238655c88e11196 0x161c0bf8e17147d) (w 0x222e470888a9357 0x24ac45d8d4f125d 0x222e2a8888b1252 0x2bf42ad8d510ef5)) (q (w 0x16dc364865705d6 0x243447c890f1172 0x225a445c88b1226 0x373a470c91306fa) (w 0x136a470c8e11776 0x222c2568d4b086e 0xd2c1e489ab11c2 0xd243c986c518aa))) (q (q (w 0xeec4a383c31472 0x6fc1d38535076a 0x22bc10a83dc886f 0x1e4e5d2864114da) (w 0xc2221bc4370dcd 0x7946e5490f8aa2 0x304669492b96ea 0x28d42de413d827a)) (q (w 0x1b9c53f849903aa 0x35224d5c8650a6a 0x28d62568b650182 0x222a094c0c10251) (w 0xed41e4894711c2 0x315429a86e7074e 0x190c1a58a350c7e 0x10dc4d58d09037e)))) (q (q (q (w 0x2d0c4f78ade886f 0x73466583908c87 0xe4629a84370b0e 0x13ca21bca0d0b6d) (w 0xa5a08fc4b5023e 0x7fc166830f14c2 0x10443ac81d889e7 0x7404d8a190112)) (q (w 0x4d40a182b3127e 0xca45be830d026e 0x1f243bb870d1b6e 0x18c3de87c713ee) (w 0x22608c80e505c6 0x1e444f8850f1c81 0x3bc07c80cd0fa6 0x3e60898caa81df))) (q (q (w 0x36fa445c5cb1625 0x207458448e181a2 0x10440ee49ab94ee 0x187c2eb41dd8c2e) (w 0x60c1ef46178cae 0xb1a0c1c6ab0962 0x36440c042c792d2 0x1fc6f44969871e)) (q (w 0x24c03e8bd693e3 0x340c4e44a359046 0x12bc26981829393 0x8dc13e81de8307) (w 0x35546ab44d38b8a 0x28fe53e8bf49473 0x298608a81a90269 0xbba536c1af1b05)))))) (q (q (q (q (q (w 0x189471c4a7d829a 0x2c261668b0e9573 0x2c4e28d80591675 0xca407080d113e9) (w 0xb8c0318d85026e 0x149c26c4b3b991a 0x5dc1514b65895a 0x5de5658d910512)) (q (w 0xa8e172820d1c49 0x2e9617283770611 0x36425ebc38d0db5 0x342c625417582ea) (w 0x26f610f89bc9997 0x332e37e8ccb148d 0x35f463e875f1749 0x2142669c7b313ca))) (q (q (w 0x1012681c3830ae6 0x1f9450940fd81fa 0x2f2a202c6650e0e 0x16146bd4d098a26) (w 0x4c1484d4983a6 0x354614882a09a9f 0x282e02580471415 0x1eaa6aacb8510bd)) (q (w 0x34001800b1442 0x1bc400a483f907e 0x35ee33584829aaf 0x360e2c7857d108d) (w 0x2cea6d0c49f0881 0x20fc422884d00b2 0x2cee02c8bd4908b 0x4e2235c46b0901)))) (q (q (q (w 0xdd4592416d82da 0x58e40b816297ab 0xf3a6dfc5611c19 0x1bb44344baf975e) (w 0x37a60ff82e89b9f 0x20ea672cce510d9 0x16244234e0193c2 0x2c6728d570af2)) (q (w 0x33966e7800d0006 0x219402580471981 0x7343dc4cc199ca 0x305406680dd024a) (w 0x293c42f8b8514ae 0x35bc284811910c2 0xc0058cc110ae 0x244047808b001a))) (q (q (w 0xd0c41d8059107e 0x11d2092cce510ca 0xf241e18165161a 0x1ee437383b5078e) (w 0x46460a80cd01ba 0x2e1452b8cdf10ae 0x22c025885f0462 0x114441f8091011e)) (q (w 0xd0c41d805904aa 0x5428d8ce510ca 0xc005886d024a 0x35442414b0d801a) (w 0xed46a8c3c70786 0x2e0c37281f103fe 0x35bc42b8a370fa6 0x2c3452789c90d0a))))) (q (q (q (q (w 0xd0c41d8125002a 0x3400180470016 0x20fc048804b0076 0x496672886510da) (w 0x1ee4241839b1abd 0x34543df82c5059a 0x1df43bf87090e76 0x24400680030016)) (q (w 0xbac5c8883f047a 0x27243428bb9126a 0x149400a87d30f5e 0x34001800b1a96) (w 0x95418d80910096 0x4bc672886510da 0x28de0928421107e 0x2e2431884031541))) (q (q (w 0x28dc42b8d6f10c2 0x3394432883f0636 0x1ee251bc42104aa 0xa8406680dd08ea) (w 0xf0c60a829102ca 0x8c41da83c70792 0x2c1a186e71076 0x23c045800d0006)) (q (w 0x21b412a84510122 0x13e402c8ce510ca 0x46451b885f024a 0x20ea092c857107e) (w 0x380443442a18686 0x543e986ef170a 0x217c0928d4b19be 0x34001800b146e)))) (q (q (q (w 0x21b441f831b0096 0x4960978ce510ca 0x33145dc8d510dc9 0xd0c4e486850462) (w 0xc023800b0cfe 0x20fc0488049001a 0x1744672886504aa 0x5462d82a08463)) (q (w 0x219400680030016 0x2124118885719ca 0xa86436883f024a 0x9c441d83e31881) (w 0x14042a084950686 0x11411888570542 0x21244368ce510ca 0x34a2118c621024a))) (q (q (w 0x22c1188a570c7e 0x21944368091011e 0x8c6092884919ca 0x8c442f8be71a51) (w 0x21b404881251092 0x33941a58864824b 0x494138c82b0463 0x33941a48864824b)) (q (w 0x49423ac8330543 0x19fe69487aa824b 0x9546b787af10c1 0x219441f831b0096) (w 0x21a2342c42119ca 0x494334882b8dde 0x34001800b002a 0x38f44f785f890c3))))))) (q (q (q (q (q (q (w 0x20dc49a8a531076 0x1bbc434866f17ae 0x11cc326886110be 0xc0058015024a) (w 0x12454c4861801a 0x12667288650096 0x1244e48d6f08e9 0x20ac00a4049907e)) (q (w 0x11d600680030016 0x20ec4fb873b1089 0x67c1a1875b0ec2 0x33944328059059a) (w 0x217c41f81190a36 0x20ca415c8370092 0x11d4337882b0692 0x218452b8e2b10ae))) (q (q (w 0x2194048808f0116 0x494237847319ca 0x34001800b002a 0x18dc33f427184e2) (w 0x2c13888490886 0x12c022800d0006 0x11bc67288650122 0x1102138c12508d2)) (q (w 0x219402580450a82 0x494234846f19ca 0x11cc2d9447584e2 0x496138812508d2) (w 0x20cc41d86851aa9 0x339443283490686 0x3400580030fa6 0x14ac6fd88570cff)))) (q (q (q (w 0x3409285450a6e 0x21241388ce510ca 0x17d420b412588ea 0x105e2e589c884e3) (w 0x272223ac5fd1391 0x18144e445cb8c02 0x180630189c88bfb 0x2722301c6071391)) (q (w 0x18dc4e446058c66 0x18ce31d89c88c0f 0x272231ac6351391 0x17fc4e446318c62) (w 0x93612689c88bff 0x27222e7c5cf1391 0x10644e446378d02 0x92612489c88833))) (q (q (w 0x2722125c24b1391 0x293c4e4424f849e 0x1a0654889c88c77 0x2722342caff1391) (w 0x2c1c4e4482b9566 0x20de57289c89067 0x27220a0c1411391 0x2fcc4e445ed8bda)) (q (w 0x21165c989c89077 0x2722424cc451391 0x32144e448579842 0x21865f389c890bf) (w 0x2722434ca151391 0x18fc4e4486d9972 0x24d65a989c88c7f 0x27224f7caa11391))))) (q (q (q (q (w 0x258c4e446878d0e 0x285669889c892c7 0x272251bcd5d1391 0x17d46d247b18f62) (w 0x2a465d989c8949f 0x272254ccdd51391 0x9944e44aa1969a 0x2ace5ce89c884cb)) (q (w 0x2722518ca311391 0xa944e447af8f5e 0x2b965c489c8854b 0x27220f0c1e11391) (w 0x305c4e442138426 0x2c1e5b989c895ff 0x2722381c7031391 0x37d44e44b0d966e))) (q (q (w 0x17de2fa85f6966f 0x51a5a6ce111391 0x387c4e441478bea 0xaee2fa82ba96a7) (w 0x27222face431391 0x286c4e4488b9116 0x27265a889c89437 0x181a432cce510c9)) (q (w 0x295c2238c11047a 0xe443da8119040e 0xd0c62a87cf0fae 0x23c045804b1982) (w 0x20fc18d8ce50122 0x1141a587f30f22 0x34005800310ca 0xc006800b0f56)))) (q (q (q (w 0x137c2c387b88723 0x142460a80cd01ba 0x295c66f87cf0232 0x102c1a187d7170a) (w 0x23c045804b0f6a 0x16441f81250122 0x1fcc3c8839108aa 0x2c00188650696)) (q (w 0x13d43e74447801a 0x11542238a1b1ade 0x1e4441f804b0722 0x2194023834b0fe6) (w 0xa84006800b0006 0x115433f87f28723 0x14dc2a085450f9e 0xc00583910a56))) (q (q (w 0x120a1c8c865001a 0x1ff42ad81ff14b2 0x169c5a58d99061a 0x3941b887b50112) (w 0x1f5c5f28c5b05c6 0x213401d84a30686 0x144441f879110ca 0x23c52b8391002a)) (q (w 0x2c001808b0122 0x35ec2f94447801a 0xec5c181f103fe 0x11541c88015107e) (w 0x2c3e788651832 0x257a01dc00d0006 0x306402580470d06 0x1d72241c00310ca)))))) (q (q (q (q (q (w 0x120a33fcaf51682 0x20fc2b4867f03e2 0x23c52b8391002a 0x306422a808b0122) (w 0x34001800b10ca 0x120c01d87fc8907 0x3941c880150a22 0x22c048808f14ae)) (q (w 0x115402c81250812 0x2c3e788651832 0x1ebc69e800d0006 0xc6c02580471832) (w 0x111c3e78791107e 0x3443283430fae 0x368201dc00b0006 0x10345c284550a5e))) (q (q (w 0xd0c3eb803b0f6a 0x2194092804b008a 0x23c52b87910722 0x111c3e7808b0122) (w 0xee006800b0006 0x1a4a023c6ef0ff9 0x8c43f9408f9242 0x2c001800d0076)) (q (w 0x2bb452981068077 0x12420588471b06 0x4941a58ab70fe6 0xec50587cf10ca) (w 0x3400580030842 0x2c1c88015008e 0xca2023c003001a 0x1f5c17182071742)))) (q (q (q (w 0x127c22083e30686 0x18fc11e85c10c22 0x1fcc03481190f6a 0x22c02580450462) (w 0x1af43c88391024a 0x14ec41f8a0b0f9e 0xc005804708aa 0xa8401d8865001a)) (q (w 0x1a843538acc8007 0x365a486d28017 0x1dd44ef8a011042 0x3ac1c1800b061e) (w 0x389c3e9400b8ae6 0xf7c27c85171236 0xee00187f307b6 0x11606e838313d5))) (q (q (w 0x136a023c0dd19dd 0xdcc15140498a76 0x16416381368097 0x1a63b1870d18f2) (w 0x1b02045c37f1669 0x161471440918a2e 0x105c31885ee824b 0x1b9c5c38a7e8463)) (q (w 0x80c35942a18006 0x19cc41180388547 0x4042038037005a 0xc04940398006) (w 0x4060018a548127 0x27f2163c0031761 0xc50643918006 0x102e0018a7e8813))))) (q (q (q (q (w 0xb4a206c0031551 0xc1ef42d38006 0x111e0018a8687bf 0xf82229c00308a5) (w 0xc1ed43e18006 0x120e001882287b7 0x1e2a24fc00310b5 0xc17e45698006)) (q (w 0x19ce0018aca85fb 0x339a33fc003142d 0xc16a46838006 0x6f600181bc85ab) (w 0x2cda3c5c003160d 0xc3c947918006 0x1ed60018dca8f27 0x24aa21bc003086d))) (q (q (w 0xc5b847b98006 0x1f4e0018d908f9f 0x27223ebc0031c41 0xc4b447f38006) (w 0x20fe0018a349047 0x5da0c1c0030305 0xc0ba41778006 0x3c1a1841c8007)) (q (w 0xb740304175800e 0x265c029870080c3 0x1fac38487a1055a 0x4543b687730826) (w 0x2a2c2fd8b9b0232 0xb8c03180e51822 0x2b1a156c23d0b82 0x2bdc4cb82ab013a)))) (q (q (q (w 0x18c1948ba9032a 0x123a04ec23d05c6 0x1ddc71e42dd80aa 0x2df4699860e8827) (w 0x41a20ec4110d72 0x2bc4443448f8066 0x14c38f8c348c1f 0x15842b984bf0f6e)) (q (w 0x32643518b5f08ba 0xb3420284f30bbe 0x2334171862104a2 0x1c243b583491bd6) (w 0x183c3ba87731402 0x195c4ae898901ca 0x1016443820d0702 0x3742307ca731375))) (q (q (w 0x18fc4bc46b999b6 0x26ec35c89b88e03 0x1c7e1ce8dd08d73 0xdc41b98a5d11d9) (w 0x21361ba830e908f 0x20ec156c6210559 0x2241b88aa490b7 0x1d0c4ad80e516ce)) (q (w 0x266c42c8989134e 0x26e435c89bb110e 0x306442d89b290cb 0x246e42c89890842) (w 0x1c2448d8cbf12f1 0x23340ff8a8b0ee6 0x20ec324491b81ca 0x246c4768a6f1bc2))))))))) (q (q (q (q (q (q (q (q (w 0x221c432895b0692 0x26e435c89bb1336 0x32bc43648658696 0x151c19e834d03c2) (w 0x105c31d86310a66 0x246e2a38b0c8a67 0x392a268c2ff09a1 0x94c6f34921859a)) (q (w 0x3ac45581c508ee 0x28844938a8b019a 0x70c0ac840c84a7 0x11dc6f3858102fe) (w 0xdc44558159838a 0xc2447680cd01d6 0x25041728b05061a 0x2ba20e1c77704a6))) (q (q (w 0x11dc3068de710d2 0x144c27c80cd0982 0xe7c0ac425389fe 0x3bc1d086da82b3) (w 0xe7c12a88ed02b2 0x110405a83ce81df 0x1341da867f07c6 0x9b44a088690bbe)) (q (w 0xb341b98d590cb6 0x144c27c87e901de 0x20543608bb509fe 0x266c031862b0386) (w 0x245a0acc1c5073e 0x1c6c38941c599c2 0x7c04b805d00ee 0x144c0ac826d09e6)))) (q (q (q (w 0x274c129816705c6 0xb3403188150d82 0x3bc32d85df07de 0x18ac44381c30fd2) (w 0x266c1cf81c51366 0x94c54587730e12 0x274c3f481c51366 0x221c0e188150d82)) (q (w 0xe7c031862b1336 0x1a2c5bc40ef924e 0x434548415995ee 0x2ed427c83a71012) (w 0x274c3f881590dce 0x1dcc384876d13ee 0x1b0445580eb1516 0x266c0e18063102a))) (q (q (w 0x8f434241c58c56 0x29bc4768921046a 0x1dcc38481c51366 0x3bc45580eb1516) (w 0x1b045da89d3124e 0x18ac44381c3102a 0x26ec19a899b00c6 0x21944db88871372)) (q (w 0x26cc53788ec81df 0x3bc0e1c20703fe 0xdfc54140ef9372 0x26dc5108ada838b) (w 0x3bc1a388cc84a7 0x219412940ef910e 0x18cc032821284a7 0x7c41218979107e))))) (q (q (q (q (w 0x31a45458bdd07d2 0x205440689f70eee 0x26cc30e80911016 0xdd442388ed1156) (w 0x25744c4837106e6 0x145c072806310b2 0x250404a82d505c6 0x25e434289b280cb)) (q (w 0x8d431486130c3a 0x27dc40683250122 0x304c3b689d9134e 0xee41da80651b62) (w 0x1b9c1d383bb0816 0x94c49382e31376 0x3bc4cd80631372 0xda2032c865136e))) (q (q (w 0x66c1e74213858e 0x35fa121c1270346 0x25044558371075e 0x7fc582808b0622) (w 0x19ac33488ed1bce 0x94e3268bd11366 0x1ddc4068ac51681 0x70c4dc42d5902a)) (q (w 0x94a0e1c065119a 0x70c18682d505c2 0x18ac04888150eee 0x145c07280631372) (w 0x21944db80ef1336 0x242129c065119a 0x18c31581c3153e 0x26dc077899b01ca)))) (q (q (q (w 0x249c03288cd10ca 0x2afc455406584a6 0xb941ba830881df 0x94e55b88aa8387) (w 0xb56032871f1371 0x4ec09b81af1689 0x103629e8792875f 0x284c4a0837f01dd)) (q (w 0x1d744ec80ef960a 0x19430c823d1242 0x23b443289b71372 0x3742220c2e305aa) (w 0x1abc0f74477871a 0x5426b822f0b9e 0x287423780fd1b8e 0xa5413b8b391bce))) (q (q (w 0x13e434a88ed0c9a 0xb3449086c1046a 0x1c240ff83050c56 0x25041b987730ed6) (w 0x23344ec880d08ee 0x11044768063136e 0x19416a8347119a 0xb8c07789b910ca)) (q (w 0x1941a388cd124e 0x3be16a88ed1372 0x3f658284771281 0x2ba077c33501dd) (w 0x140c25680af9672 0x1b044bc84f9045f 0x2764384880d04b6 0x18ac16680fd0ee6)))))) (q (q (q (q (q (w 0x26dc0ff888700c6 0x110631586c081fb 0x23b407e83331199 0x13e4117887c81fb) (w 0x26cc5a68de6845f 0x1b0430486130c3a 0x27ac4ec880d045e 0x2adc455837f01ba)) (q (w 0x249c4db888700c6 0x96c5498bca845f 0x11de443897910fa 0x26e407780fd045d) (w 0xb54476806510ca 0x249c42988aa81df 0x2c14545808b1282 0x110406688150eee))) (q (q (w 0x27441fe84f915da 0x7fc257857d00c6 0x3f433a86d681fb 0x15f4228806308ee) (w 0x3f647682cd03fe 0x8be56c8add0dcd 0xb9417484f9143a 0x2f5c55b83711282)) (q (w 0x18ac07e8adb0db6 0x3f647681ff0afa 0x24cc2ef84f91a49 0x2bb467880148883) (w 0x22bc54783fd042a 0x184c314841712f2 0x249a23bc4af0c12 0x1ddc4f584c18666)))) (q (q (q (w 0x2bb436080cd102a 0x18c4e883fd09f2 0x1302281c4af0afa 0xbf435844c185c6) (w 0x33457684070bc2 0x1b0440a87770616 0x12bc031834710fa 0x114433a84770a06)) (q (w 0x37412942fd936e 0x1b0440a877713d6 0x140c031888710fa 0x2334228867508ee) (w 0x6f4030867e84a7 0x26ec55b8a15010a 0x122c4f2406188a2 0x10442e384270176))) (q (q (w 0xf8c20389a700c2 0x27ac0668aed16ca 0x1f243f587770e9e 0x2054409820b03f2) (w 0x262436082e91016 0x1534031885912ba 0x94c24d89790afa 0x19d423b85030982)) (q (w 0x3f446688ed08a2 0x2b6c5eb822e80c3 0x18427c8a2d143a 0x130417e892704a6) (w 0x3f446684af0afa 0x1b5c2be8c03136e 0x19416a80ef0afa 0x26ea030c9b910ca))))) (q (q (q (q (w 0xcfc48540659476 0x148c340408580c2 0x3be20b86b08177 0x374207ec419023d) (w 0x294c4dc411f8732 0x17220dec0611216 0x94e1cc822f8526 0xb5603083411215)) (q (w 0x19626380651839 0x262445580df18f2 0x27dc5d681bd0ab6 0x27a440a870d1016) (w 0x249c35b8091101a 0x266c030890b0662 0xb54443862b0d72 0x271400b8085119a))) (q (q (w 0x42217ec1bd1372 0xbf400a8a9d0742 0x26e4030890b0732 0x23b416a81bd0d72) (w 0x6f44e289b885fb 0x27d471f8d4c8743 0x31e45308e0d1896 0x203438689e914ee)) (q (w 0xfc435b8091102a 0x18ac06f870507de 0x11dc198892688ef 0x7c463583a11156) (w 0x242c42c895d1312 0x2eb40de855b00c2 0xb5444386b91336 0xbf405c8085119a)))) (q (q (q (w 0x2794158864a8917 0x264c3a889530cfa 0x11dc6cb893703ee 0x204442c895d1312) (w 0x31e453b880b13ee 0x383440a870d14c2 0x131c35186a71692 0x1adc048880d13d2)) (q (w 0x29bc4d944778c56 0x249c45580cd08ee 0x122c1988c470632 0x23b417e80b905ee) (w 0x26e4030890b0732 0x266c5d681bd0ab6 0x233416a88870d72 0x2c3c03240b9810a))) (q (q (w 0x1c343b189e918f2 0x202c40a880d13ee 0x37c49386b70122 0xb341d088ab0662) (w 0xb544438bad0172 0x262431581bd0ab6 0x21446680611216 0x2fd2032c6b91336)) (q (w 0xd0c48540858406 0x18603289b700c2 0x1965a980f70f15 0xc3a05ccc811bcd) (w 0x55c41141bd8e0e 0xa6e16984830536 0x26da169c349136d 0x1841a482d58dda))))))) (q (q (q (q (q (q (w 0x330c52184dc85fb 0xbf446643a187fa 0xe043bd89d91426 0x11de171806111da) (w 0x284c245c3491199 0x13064db80610702 0xb346db825b10d1 0x105c2fe834b110e)) (q (w 0x23340ff8afd0c62 0x1c244db823505a6 0xb8c54084c10ee6 0x192470a86c48a07) (w 0x171e6db89a71076 0x171e2e3834b110d 0xb341a5825b110d 0x26dc2e3860712f2))) (q (q (w 0x2334273820d0e12 0x13043b989ed00c2 0x11dc28189b305c6 0x182169c2d311da) (w 0xb4e16984778dda 0xb56030834b05a9 0x6d2260c1ff0915 0x1ffc70181990132)) (q (w 0x13e44d3899b0016 0x21643628c191636 0x18f444380611312 0xa5414b89790562) (w 0xd2446682cd04b6 0x1dcc3e487090ed6 0xe042608aef0eda 0x221c030865f05c6)))) (q (q (q (w 0xb3412d87008017 0x10145ed899b0916 0x28443b9870913da 0x26dc00589b3041a) (w 0x197c16a888708ee 0xb4c171806111da 0x3ac2b98b628017 0xac607884da8133)) (q (w 0x2e4dd800b12b5 0x1dc2169c477136d 0x106427744058c82 0x122e33c860288ef) (w 0x115c1f987bb0925 0xb4e1a182d288af 0x32005c00b1216 0x27a41c284938ae6))) (q (q (w 0xef415d44c1903a 0xe440bf42bb85f2 0x540ad8c83014a 0x2c1c780ad09a2) (w 0x132c3518616814b 0xb4404942f987d2 0x103c6b142d185b2 0xe463f281bc85b3)) (q (w 0x28a47068b7b19a5 0x30644bc8ddb00b2 0x1a3c34689b3077b 0x269c32b865d0ca2) (w 0x21642b98ae314c6 0xbf4466898912ba 0x39437689b70d92 0x277c41087751402))))) (q (q (q (q (w 0xddc16a888718ea 0x266c169890b00c2 0x1a3c34683bc8997 0x1b4c4d3865d0ca2) (w 0x26244ae8859194a 0x26dc36482fd119a 0x1dd450080e50dda 0x221c63a89df1042)) (q (w 0x242c030837705aa 0x321a1dec99b05a6 0x31f413581110df6 0x134602c8515026e) (w 0x269c3a184a30f3d 0xbf4466898910b2 0x221c072837718ea 0xb4c485899b05aa))) (q (q (w 0x1bb44db8337124e 0x814268450380c2 0x1e0c07282e504b6 0x1dcc38487750e76) (w 0x1db44fb806318f6 0x6d4050862d18ea 0x158460c89791632 0x26244ae8859077a)) (q (w 0x1dd439d80e50d92 0x31ec17e88cd1616 0x26dc2658337124e 0x1db44fb80630dda) (w 0xddc16a888718ea 0x266c169890b00c2 0x2b7c41d40a18a06 0x140c05089b30c92)))) (q (q (q (w 0x221c63a877313da 0xddc37689b705aa 0x233403082d31216 0x2502050c99b05fa) (w 0x17f2050c0a10c1e 0xa240b142d3881e 0x6e433981770072 0x29403f89f1129e)) (q (w 0x379403086cf1006 0x2c14d80a1015a 0x63406e81b48073 0x331c09c84e5026e) (w 0xfb412d82c9059e 0x12846b384f900b2 0x137c4bc8cfb18da 0x1cec38489ed09ba))) (q (q (w 0x1dcc2ad863f0f92 0x1b4c322876d0eea 0x21641bb82e5174a 0xd2c443898912ba) (w 0xd0c48580630142 0x18432b86ed136e 0x29617e88cd0c42 0x2940b1ca731281)) (q (w 0x58a16ac1f11376 0x26ec4128777174a 0x1bb44db83431216 0x1b441b2416380c2) (w 0xef40b182d4877b 0x195c17e88cd0c42 0x26dc1a1890b03e2 0x250216ac0610dda)))))) (q (q (q (q (q (w 0x1fa46c98777174a 0x1ed43dc8cfb03c6 0x242c4dd82d507c6 0x2334310865703e2) (w 0x26dc1a185d116ea 0x78e17e80610dda 0x208467d83e30149 0x2dbc3b989df13da)) (q (w 0x32c41c480dd1282 0x195c31083bd03c6 0xbf4466800b0526 0xd2c44383431216) (w 0x7c403086ed136e 0x106c2fb886c83c7 0x178c36283370a4a 0x2c6c44388cd0bce))) (q (q (w 0x1bb44db834b05fa 0x2c10c80610142 0x18c419b81e085ab 0xcdc2fb44cb882e) (w 0x136c292841b0996 0x86400a84b105aa 0x78c4d98b1b0452 0x221c17e88cd0016)) (q (w 0x28437689b70696 0x28842fb401580c2 0xd2c44382fd119a 0x1844dd86ed136e) (w 0x2c6c0f1c27119be 0x18405086ed136e 0x21b40f585fc85ab 0x133c29286b10836)))) (q (q (q (w 0x18c4118863b066e 0xbf458d82d5082e 0x18405086ed136e 0x1fdc12d4015802a) (w 0x1d8c6828db7174a 0x1f7c3f489f70eee 0xe216ac2e300b2 0x2944a083b50b22)) (q (w 0xb5467d83e302c6 0x305406e88ab1962 0xa4c4c488590232 0x188432b83bd0016) (w 0x242c00a89b3040e 0x23344bc80590686 0x18fc4da89a705fa 0x1bb44db834b110e))) (q (q (w 0x37ac03089bb0142 0xe603086ed136e 0x17fc05c8bb90605 0x289c002800708ea) (w 0xcdc67c84db08da 0x149425686e90d8a 0x26dc1a1863f0072 0x1844dd80a10dda)) (q (w 0xe2415d4039802a 0x2e940ac8941124e 0x1fa43f587770ec6 0x81c01c8adf0fbe) (w 0x233400580151366 0xd0c48589bb05fa 0x2e03086ed136e 0x1843768337136d))))) (q (q (q (q (w 0x1fdc2ad8a02802b 0x13e44da818b1a32 0x1d445a28c150266 0x8ec16783e307da) (w 0x265c12d8cfb18da 0x27dc39d870913da 0x2d0c3b687750ee6 0x257442c8657040e)) (q (w 0x2c06680631312 0x242c00a892705c6 0x25e402c862d0686 0xd2c44382fd119a) (w 0x18405086ed136e 0x8c420d84ca8073 0x26cc31d84d50a4a 0x28417e863f0072))) (q (q (w 0x2c03086ed136e 0x1bb40f189b68073 0x29601c80610142 0x29458d86431365) (w 0x33400a89270072 0x26dc1a1890b0016 0xbf446680610dda 0x14f4080400b8142)) (q (w 0x10cc26d401587fa 0x105c34340398872 0x28617086b080c3 0x29631f8e2f0d89) (w 0x228a05cc75f1241 0xdfc4c889391ab6 0x2652080c38106e6 0x30cc5bc41599bc2)))) (q (q (q (w 0x1ccc34941639582 0x1504005418b8ee6 0x1c343c0893e83c7 0x4642d387d1061a) (w 0x231403189871c0a 0x144407282e30692 0x262a15dc34b1102 0x1f4462a87771686)) (q (w 0xaec2808c610016 0x260c072883b130e 0x11f423d80630c7e 0x22041a488c502b2) (w 0xfda15dc91f0696 0x8dc31382d59662 0x10bc07280d101c2 0x1cbc09b83290852))) (q (q (w 0x1f443e6870d0f02 0x18c284811909d2 0x212c23e847b08f2 0x247c17189510896) (w 0x231415d897300b2 0xbf61a588810692 0xf8c5618d351321 0x33406e84db1146)) (q (w 0x1e943bb8a771686 0x247c1a588810f5a 0x81c3628609095a 0x261c292863b1316) (w 0xd24462815905fa 0x195c1c181bc877b 0x228c4c8855b019a 0x35040928e2b09b6)))))))) (q (q (q (q (q (q (q (w 0x201c215800b07c6 0x18244c58207077a 0x149425686c50c76 0xb8c0ac847b08f2) (w 0xaec4b98059123e 0xd2c4408349118a 0x49619b82fd130e 0x286c005847b100d)) (q (w 0x4944c18b851316 0x23141a5888112e6 0x5641a483370576 0xb4335817a837b) (w 0x17bc4b188e5006a 0xdc445181a710ae 0x1cf415e81f103fe 0x1ddc386830d1b62))) (q (q (w 0x286c00581bd0f5a 0x2e144c584170c62 0x25cc092898301ca 0xcdc48f82e30576) (w 0x23141a5888102b2 0x29e4360402d8692 0x18bc28f8059085e 0x43451d8808806b)) (q (w 0x5e448f899509e2 0x144c4c38983095a 0x204c5e584f90a0e 0x22043d1874f13ee) (w 0x11ec016898d006a 0x2642092c06308f2 0x26344c386ed1a92 0x2c4c18179805a)))) (q (q (q (w 0x220428c85070a26 0x11ec016898d006a 0x26320bdc06308f2 0x29aa0dec02d0de2) (w 0x20543bb830d019a 0xb44c680630d82 0x81c0fa82d48577 0x1a9c255810d0576)) (q (w 0x14e40bc84e309d2 0x11ec25c81bd0016 0x2544225884b08fa 0x18c360880b0f92) (w 0x1a4a0bcc02d131a 0x11fc23c85f10c9a 0x5640f88261082e 0xaee539893884c3))) (q (q (w 0x26444ca8261174a 0x48c404891e84c3 0xe9c16082c3021a 0x9844ca86e70dc6) (w 0x48c378800a8247 0x260c1f48e051316 0x1f243bb873302f2 0x205440883e313ee)) (q (w 0x109c02680511016 0x4940bd842f0d82 0x18c31780351102 0xb44c6847b08f2) (w 0x49637689908247 0x141c1a388191101 0xe3470d8939130e 0x285436d88a30812))))) (q (q (q (q (w 0x26544c88ab70b0a 0x23140ac80630dda 0x18a40de800b0246 0xc420bcc02d131a) (w 0x2bfc47281f10202 0x2c09188c5137a 0x20543bb80e5037a 0xfa44c5841707c6)) (q (w 0x244409874f084e 0x11e423d862900c6 0x260c016898d0a26 0x26520bdc15902f2) (w 0x5ec4c889ff0576 0x39404888150eee 0x5e44c1862900c6 0x26320bcc02d131a))) (q (q (w 0x22020bdc02d0dda 0x48c4628179068e 0x5e615089948247 0x1f246a283331565) (w 0x5e444080911016 0x56423e80630c3a 0x260c4ca802d131a 0x262c0918973037e)) (q (w 0x145c150888082f3 0x26540df898302f2 0x48c4b9802d131a 0x98620c85fc82f3) (w 0x5e60bc81bd0015 0x1ddc5eb8c751271 0x318467687d10ab6 0x22044c3898301ca)))) (q (q (q (w 0x13e42a185290a6a 0x25cc23e847b00c6 0x2420f41bd8246 0x15e4150c0130022) (w 0x285422784370577 0x6f4378800b132a 0x2634378800b0202 0x5e438188e5005a)) (q (w 0x19a4430410182b2 0x1bc40df800a82f3 0x25cc016898d1306 0x2e0470241bd8246) (w 0x6fe2db8c7709f2 0x10240df85890575 0x18c3158995142a 0x2c0de8101118a))) (q (q (w 0x263409189730de2 0x2a016c159005a 0x73400541018a6a 0x6f629b800a82b3) (w 0x2a0dfc52b0015 0x14e400541cd8a8a 0xaf62c6800a8577 0x2a0e5c1cb0015)) (q (w 0x161c00541c7838e 0xb5624a800a8587 0x2a17ec5890015 0x160c00543bd8b16) (w 0x102624c800a87ef 0x2a20fc4970015 0x150c00544278b62 0x10be294800a8857)))))) (q (q (q (q (q (w 0x2a21bc52d0015 0x74c005444b8a42 0x113e2bb800a83a7 0x2a23ac5790015) (w 0x70400544798af6 0x6ee0dd800a8383 0x2a0eac1d50015 0x16f400541d183a2)) (q (w 0x11f62d9800a88f7 0x2a23fc5b70015 0x16ec00544958b72 0x125e2d1849a8017) (w 0x166224cc5a30a91 0x2ce419d449b8b46 0x3f629880fc8677 0x391a267c65b0bf1))) (q (q (w 0x18d43f944d18a36 0xb7628d82dc89ab 0x278a057c101015d 0x7ec26944e38cb6) (w 0x134e30d8b3a83f7 0x157204cc3830131 0x14240ee41238246 0x140e35d86ea83bb)) (q (w 0x148621581d308f5 0x294c17e84750541 0xa8601689030de2 0x240c15083431319) (w 0xd0c481402d805a 0x14a617e86dc8543 0x11f2295c2c11655 0x2a52059c47f0166)))) (q (q (q (w 0x2642296c605082e 0x35d20bdc02d02f6 0x10fc110822b01fe 0xff4415878b088a) (w 0xa82032c10100ca 0xb4092417b82f6 0xb40bd898c805b 0x1963028064805b)) (q (w 0x2a092c4ad17c5 0x1ac20bdc40903aa 0x11a424a42a18aae 0x11160098dd6887f) (w 0xb340ff8cfd0115 0x14de0b381068a6b 0x14e64538bf710dd 0xc3a2a0c75d04b5))) (q (q (w 0x8b22a1c0e519fa 0x11fa116c005001e 0x144c360454583a6 0xae615c89a08a93) (w 0x155e0728a8d0121 0x2d122aec02d1431 0xb437e4577805a 0x15ee01687b28af3)) (q (w 0x1e7a2c1c02d16ed 0xb43914585805a 0x162601687268b0f 0x1d222c5c02d0f6d) (w 0xb437a458d805a 0x1136016844c8b23 0x291a2ccc02d18bd 0xb43a845a3805a))))) (q (q (q (q (w 0x6d601681b48b63 0x331a2d9c02d193d 0xb43c745b7805a 0x12a601684a88b73) (w 0x27d22ddc02d1839 0xb40a845bd805a 0x171e0168d2282a3 0x210a2eac02d0ba9)) (q (w 0xb401e45e1805a 0x15e0168056807b 0x11c22f1c02d13c9 0xb45e94471805a) (w 0x17e60168e3e8bef 0x222306c02d0c9d 0xb415f4089805a 0x183e0168cca857f))) (q (q (w 0xab2034c02d00d1 0xb404e42ad805a 0x190e016885a813b 0x1332016c02d075d) (w 0x17ac1f181f10f8a 0x13f426343af8bd2 0x20cc57246498946 0x69c23f464b9236)) (q (w 0x19f604d81b48c9f 0x2cfc70185a90752 0x1db44fb8c7b0b4e 0x1a1e03182e50616) (w 0x15e2345ccaf0605 0x6f436246af93e6 0x1b463c887ce8d73 0x15ea375c4870929)))) (q (q (q (w 0x1bd61f9857b8f32 0x96c37ecbfd100d 0x130626085408e03 0x1c0229ac0dd0a69) (w 0x2a2a2a0c1ff059a 0x189417447058b4e 0x12bc22789d08e37 0x1c9e23a82008e47)) (q (w 0x1cf60f181bf0835 0x2d3c2828c431965 0x26623a1c8830362 0xcdc491874317e2) (w 0x1b2450247438c7a 0x18c52689968e93 0x5bc393475185c6 0x75404947278db6))) (q (q (w 0x1bb44d141c18382 0x1e3e23a86da8f17 0x2e523c9c42f08f9 0x1144338479f8832) (w 0x1ed61a189a08f67 0x1bc43da47b78dda 0x8041d186db08ea 0x1ede3db89a30cde)) (q (w 0x268a3dcc22710bd 0x178a393c6ed0e4e 0x1c9a3ddc14d029e 0xe643c547278de2) (w 0x121c00547278e4e 0x1c9e39387b48f17 0x2a3dac2fd0dad 0x1f3623f87c588ce))))))) (q (q (q (w 0x1f3e23a82fd0401 0x1f9639e81e30f5d 0x13ba0e5c1cb0125 0x2e541ec47f3837e) (w 0x5bc23a8d6c87b3 0x1bc44e7839914a6 0x1bc423a47f78dda 0x206616188b49007)) (q (w 0x297a419c641151d 0x143c38d42fb85f6 0x20fe0298e4c8e37 0x2d62421c3431229) (w 0x105c300484780c6 0x824605484b8c62 0x2446e889a490a7 0x215e03186251572))) (q (q (w 0x333a42ccda7139d 0x260436d883b0ab6 0x26945c280e5055a 0x21ac42b89cd10b2) (w 0x1dd45008207139e 0x35c456089d9101a 0x29744e1834b1122 0x190c4d84857939e)) (q (w 0x252c119893118b6 0xd2c448885706ea 0x81c07582b71302 0x193452e89c310d6) (w 0x35b42aa84750ab6 0x1b643f088b502de 0x119c9cf0db6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711630906),(1,842268248879898773),(4,14631403653),(5,118761215754336),(6,7708157486397265593743519800328212),(8,14631403667),(9,14631403683),(10,8449631219985866236036),(19,126033652970105136648265733),(22,381130873798179934302814576795383159128068),(24,116561655931021),(26,36574359835272035051053081),(28,7859258846234472407188),(29,76470535520332593763393625),(30,2804112281281264459785),(34,11363757329598631878681),(35,84628386437720248095547414),(36,9187437930890198024340),(37,36573732614440633812492313),(43,180759195041015678651917811721),(45,54503702640835042062978554688285376516),(46,9740205143287027277828),(47,9740205152083120300036),(48,1144041864070479974),(49,974901),(50,8449568162992670687328),(52,4828252907569507753503134519829415295063326724),(53,900803498022609028),(54,900812294652502148),(55,85841887288559785981747220),(60,212522434562944746281378621978594027842483066687766532),(66,13134536690777708666921),(68,844301706370777174356961468422),(69,11363433064927097757716),(71,13577952115535817343024),(72,13872496543862660702233),(73,11678236816),(76,37782178872765186451062813),(78,28319894875150207070679122471971175489453024133124),(80,15168323635),(81,35666890738840109945397256),(82,1121523864859893862),(85,92369782481033),(86,102815948365981),(87,9335034403127882752096),(88,17047715961),(89,120960775757920),(92,11400556241053827801126),(93,7933059333877948137574),(94,84628054238689389359341587),(95,124824616366432827151122451),(97,120960977117331),(99,17047716088),(108,3247009800328629886995),(118,30528771542542449228791813),(119,125908175700070),(124,65139108669730006770340270708363567123),(126,968384431072108646),(128,119311307448416),(133,8412670144302153113621),(135,1139527816330805272),(139,36573991003988746660323369),(143,139102516584544),(145,8458014897930269614547881758629894),(146,68916889258322026468835528),(147,819742003801809042),(148,963870386017198229),(149,963870386419859607),(150,777520038636113977860575043625),(158,100066363891861),(159,8449581680390569140357),(160,115460667629670),(161,10330573032681254363156),(163,1049456924771401831),(168,234970917024642749074449764047382063738605271225860102),(172,10805813344),(177,33249260523578037876727849),(182,693274532771876569179268227080),(183,16980222140),(186,136903426072725),(187,71333560175304735051751581),(188,1139536613565079654),(189,118760745869408),(193,69218862436267560658968708),(196,84628054148616846921859080),(197,11400583292892121530416),(201,2535538911241274398373068421914649),(203,11437409201753074081823),(206,88521357598816),(207,89464237222574612355031048),(214,136903694819497),(218,29015916919841163728519174),(221,88521357631584),(222,136903762026592),(223,136903762042976),(224,11678261344),(225,1387141124380196893),(226,11363649242107526488084),(227,88521223381088),(229,783714856452989024),(230,136903761535072),(231,17047150616),(232,88520954880096),(233,10805780576),(234,10805715040),(235,1135043460841013357),(236,10847144907794593128457),(238,1022615545935300524109549985817),(239,124825206662251983023669283),(240,70126036357782601903415398),(241,136903761928288),(243,138550545686580),(244,170428463505415),(246,1144052855360430133),(249,89464347821974261319671843),(253,1022569000003632902621381337123),(256,119860996178004),(264,27038940065495941533316295137257773418283620417540),(265,846779546229489808),(278,810742502202318995),(279,139103523274797),(280,1121522214451314790),(281,628948802525999152940632678441),(289,6936795523614197866642),(290,10847144907794660253730),(291,10847144912193109418018),(292,92919941062758),(293,96218610196582),(294,100616656707686),(295,96218475946086),(296,13134568224772870971428),(297,139103523217453),(301,10920801280799883427865),(304,8560307181928007909478),(306,1031432078418583654),(312,13423403111),(321,8707894651364685750405),(325,9335119975916029411356),(326,11544125607),(332,139654956810397),(333,990894734238392477),(334,119861130395734),(336,124259512238235),(337,299617156803692288304012959785),(338,1144051209919316070),(342,17115859179572330054997606062190960646),(344,7969952822025031721107),(346,13134644785965663854597),(348,9150539907251877355541),(349,119311307055200),(350,139103053258848),(351,30829600855720030204313616),(353,121510330343520),(355,12819325072),(357,89464347776934416151093256),(360,97318390276254),(361,1044959369504800839),(362,114912724066400),(364,129664636426233060046438408),(365,1139532215987970132),(366,99135754568056224639819793),(372,36573843362459620236214308),(374,7971754532725210340484412470247428),(375,15237393441090730926099),(380,881516071277998931781018525716),(381,1144053408942694573),(382,139103053652064),(400,1144053408404865052),(401,255046175757377596626382954532),(405,3800484175735438065709),(406,846786653429897556466059370521),(407,13134969048988400787554),(413,1139532208202743836),(432,905319193217540233),(433,9335047908976412041260),(434,37178453918299658996064292),(438,15385071002865149321257),(439,7859258841836089974932),(456,2535568626940742411780187117355028),(464,70126147137343280607690900),(471,39216931961727911134310329555775561748),(472,507612242114560930430376452229),(473,119860458881048),(478,121509793472608),(482,206718655995932),(488,89070240825411),(490,179227241136199),(491,12544740816812287483957),(492,8080646800015084667032),(493,108312768168068),(494,109412279795844),(495,116009349562500),(496,124805442584708),(505,11953868503918762827780),(506,11953940561512800755716),(507,121510330736736),(508,26296424243129542303260697),(511,534854479687616651637969551493),(514,8449626709787021705349),(516,114912455172192),(517,17114325136),(518,69219342060636069860417682),(521,1950114167948484653),(522,179227241021511),(523,15369789542),(524,118210990497894),(525,14362935495),(526,267426182052135883570458206230),(527,114912723607648),(529,31133566426172603503026196),(531,121510599204960),(533,119310501748832),(535,119311441666144),(539,119311441272928),(541,9335083925671353172021),(542,119311374540937),(543,1067474071724490848),(544,484598648585973674126646964185562207395876),(546,8043699249428938686629),(547,70125667436400930001584260),(549,119311441764448),(550,1824016129241743426),(551,121510733455456),(553,120407396073604),(554,900808995714924616),(555,29017319088586640263872516),(556,13134550210374026240036),(557,9924807708507631837218),(558,7221280614359363798183568682098724),(559,14499591243684718878724),(561,128452353245149422426816524),(565,114912388055181),(568,266421884743309767549925436180803735999758357164507140),(570,139103053766752),(571,972895731106521190),(572,121510732996704),(573,990910679237263456),(574,120960776274016),(575,120960775880800),(576,114912656949392),(577,11879686302),(578,1031445275377049801),(581,1017922378577862758),(583,6641571046246063448210),(585,7708157486397265575727470345429012),(586,120960239009888),(587,114912656949345),(588,8006850814871858249825),(589,8154442781860312612961),(590,9335047908976948912180),(591,120409074065540),(596,32039744327097051387052036),(603,981896881436541108),(606,1032478566496729694434828558372),(608,1393943591513905930966338069691375994540335124),(612,102762421305909871135760404),(613,9187509981884951339110),(615,13134536690777708732461),(616,10330613570575056158737),(617,89464311009554755215458329),(618,69219120713224583445291110),(625,4464566977782614499373),(627,13134644787066249257001),(630,119311173222599),(633,267413184328516435352175673356),(641,302088503152099492075334344726),(656,990906280720932960),(660,1139540461855670368),(661,16040583271),(662,1062975420436652134),(665,9335174023512558084198),(666,2693463350283608498201),(667,6641512495602214141981),(668,762635143024302555813766381596),(672,29319144665570633075466265),(673,1724185573691970525853274863861785),(674,120960775823456),(676,13872496543862660702281),(679,12544213862120780636180),(680,102266795630643),(683,299617156656046260526568996889),(686,21762362033678585266511876),(691,102762421346443917250895892),(692,97867407704196),(699,163424709612943488351884935172),(700,1783450743219552262),(701,1463728159052103746),(705,163424709428498565612926271492),(706,51343216404663848929828644010869293062),(707,1765436344710070278),(708,1805968741356404742),(709,1837526928123854914),(710,1769972933713297474),(712,1751958535203815490),(713,9150580424255361155100),(715,107598235323386772274356229),(716,973128469113632278444939690020),(717,9298154428528259072029),(718,138549740183592),(719,1576312102422495262),(720,1648378493627318318),(721,262470491963644309505084358662),(723,93393098625440303915671572),(724,26297272793356932942602248),(728,51509978324425546537373823031492870148),(729,14610105065593773359110),(730,217895582830901704302031716372),(731,215421515808933400127878594564),(732,2324550987356571828230),(733,767547911855336759653988171780),(734,163424709428498568361369796612),(739,262473817026188621641226010630),(740,139103523274924),(741,1071984269831225446),(743,15235047526),(746,462835196501346766856768260985893861662726),(752,30529029805961730265759748),(753,262470491963644302907209203716),(758,8707894634869326946406),(762,9187509990133234810982),(763,421969742433686649593598532539770254524420),(764,262470491963644311155090112518),(765,31133566412661804620914708),(766,1044959371652808806),(767,131407277514854),(768,1071984269830963302),(769,1071980969417031782),(770,128108474212454),(771,136904835670118),(774,1783485382601162818),(775,3969674219586419081429885365080316408299126790),(779,13134644785966536532036),(792,136904835899494),(793,128106594902118),(794,128108473950310),(795,140203772993638),(796,1026915284315185189),(797,136904567357542),(799,136903493492838),(801,2776735453451516716137324925176354878781595654),(802,32644797613770723155132457),(804,12544200349122673844244),(805,75264081834659612936314982),(807,120960775356449),(816,90672277539926908315402269),(825,11678261405),(829,8338730052221281853479),(830,29015916919841163728461830),(831,2089104),(832,7969961829224621981798),(833,66498890031626628634001540),(834,1031442525658071142),(835,14457078607547908909280440348271869958),(837,344404307581064233851292830727154263425170),(840,1144051210186719272),(842,139104060350560),(845,1026922973514604573),(852,15938536383717355175986),(855,163421989087109479419942584324),(857,36574359961388218787110948),(860,136904768659552),(865,12544222867120810532893),(872,8117540288163510394982),(880,139104060407981),(884,1121517267924459668),(885,120957017260113),(889,14351864145614343290884),(890,262470492258837264976979705860),(891,14499438098204019703812),(892,14020088505352952971324),(893,1825580282690812405835944039596036),(894,10957802869084200968217),(895,15089733908562725355524),(896,29319144665567884027920409),(897,1139536611417333862),(898,240186664894134611164583370772),(899,765084727195193116863389728804),(900,3481897),(901,3514653),(902,3547417),(903,125908377297093),(906,3252489),(907,3318025),(908,14315015690164528848900),(909,2454421655249375110505553195245604),(911,139102516519008),(912,126033542186047456325828627),(913,8449595192838920413280),(914,139102919499964),(915,14228562004),(916,127242468005662085500534803),(917,3763523139640452431888),(918,15385134061506068627506),(919,3481929),(920,3481959),(921,3481969),(925,3514649),(926,136903761911904),(927,3219739),(928,15237560108916392214578),(929,5050887031927743355022222180130845),(930,3350811),(932,37782916774041237999493140),(933,6308067097520485065691612328435732),(935,3514697),(936,257522055577684927996519170056),(937,3186983),(939,3252519),(943,2531625),(945,3547433),(947,3416365),(949,3481901),(951,1967574486820059665611604044750868),(952,8560320698774203957381),(955,3547445),(956,2393542227302386202213211216969736),(960,3547447),(961,3383611),(962,3416379),(965,118757994004561),(967,139102919295072),(968,8375812720143709413478),(969,990910129481785440),(971,3219781),(972,3252549),(975,8154447287659701805158),(979,3449161),(980,3514711),(981,139648849559684),(983,616563358389612630462206115942),(984,968389382095683686),(985,138554371768539),(986,139104060285024),(987,1067469672067473492),(988,8707894637618642919526),(989,2150123604822501335320604474130436),(991,84628386424220445135052825),(992,3449173),(994,995414278663307360),(996,3383639),(998,118761014427744),(999,1139532215987470420),(1001,842268248879898778),(1003,1031440325292630162),(1005,3514721),(1006,119860459126838),(1008,139654957080733),(1009,3449189),(1010,616563358574134105597796991072),(1013,3383655),(1015,1116981777828708472),(1017,1121514518809722976),(1019,17047134329),(1022,1134996176338190460),(1023,12617996332616766644249),(1025,139103053766777),(1026,837725059920863261),(1027,12101501001654193168409),(1028,1396149973036736534),(1031,8412471988114417819676),(1035,990909029164671124),(1036,1144035815681949724),(1038,3416445),(1039,1026913082406707240),(1041,8117409660680814149772),(1043,124826092412248034099478578),(1045,1031441426146426982),(1047,1067470223769706644),(1049,8449626716386238996644),(1051,1062975417483550822),(1053,136903627710566),(1055,10920940888539839799313),(1056,309517654655852345188011122733),(1057,17047691316),(1058,1144040213863538790),(1059,1396146124611698710),(1060,484611276759048336351303370976077159931940),(1061,1121527164468248678),(1062,93089465064845414636953620),(1063,14647012061241271173124),(1064,126033911292098154500366356),(1065,89464348029135995418124293),(1071,1062975419631042662),(1072,1062975419899781222),(1078,70126036357782601903390822),(1093,1062975417483559014),(1103,963880281621602393),(1106,119860458913820),(1111,8560320698775009304709),(1120,1144024266716422233),(1123,119860459012136),(1128,9150544416351546679416),(1136,1387141674135920659),(1139,119860459044908),(1144,623990696393527666154492207129),(1151,2287666511357753344020),(1154,119860459110452),(1159,11364032118995359801380),(1165,136902687793254),(1168,10920940895137379459110),(1178,69218936178212807294337126),(1179,881516070503235680685217390612),(1181,7221379650771543236786418746949652),(1182,11363649242107258019859),(1186,36573843380488864300179485),(1187,12483231802),(1190,50175956077717259765219395),(1195,139654957080672),(1201,75264081834669508272357478),(1202,2393542236975084175330592359088136),(1206,93998336303003415255498774),(1208,2109625631052552112206480117366804),(1218,138553096503420),(1223,136354073247864),(1227,89464348029142592689324040),(1231,564552644860652118851946094617),(1237,1032479775680835256241600561188),(1251,1139547059462307960),(1256,8449599696438547857609),(1258,103366736637259346346434585),(1259,1117002666804584489),(1260,3416373),(1261,3088693),(1262,6896318882398371636432019523182612),(1263,3449141),(1264,16980476085),(1267,124259244089522),(1268,3416405),(1269,1387141674270367764),(1270,3481957),(1271,1062977070777794662),(1273,14647012050793696116740),(1275,3383607),(1276,124259512311955),(1277,2454463747326441799827081155461145),(1280,3514709),(1281,37782916774040687840886804),(1283,11363649245956354228265),(1284,1391678813230661720),(1287,11363649245956354228269),(1288,11363757354887399489581),(1289,11363464594523139973161),(1290,17114194022),(1294,990910679572750483),(1295,2793781),(1296,2089143),(1297,29319661241974634943062041),(1298,302086991478316143573624832025),(1299,118761685950662),(1300,102762089264516543759458309),(1301,9150544416351278243960),(1303,9335119974268909715500),(1304,1071982616738316390),(1305,124259109585043),(1307,1031433177661751398),(1308,267425577441638605167442239513),(1309,2089023),(1310,139102516641949),(1311,30528587061584315644411924),(1312,125908175700131),(1313,8560320693827207323812),(1314,138554371711148),(1316,217896187293811511616619069460),(1317,14631403698),(1319,125355600715879),(1320,69218973125754597615673480),(1321,16980345013),(1325,4464580490782332067860),(1328,84628054247696038992486420),(1329,114852565098906732856778781),(1330,777463219196379063835288641562),(1331,12544177830023884120084),(1332,12544330953511867547668),(1334,84628054184644544429211665),(1335,16980418733),(1336,990912329042010260),(1337,2089147),(1338,15301640250),(1339,3416421),(1341,6641530511650326749316),(1342,124824727087445609443172371),(1344,1396149973036736550),(1346,89464347794952113531158536),(1348,17114710199),(1349,1387138925356941332),(1351,8560320698775009566884),(1352,972895730502123622),(1354,8707908163813708046537),(1355,16980222149),(1356,1121524407165583400),(1357,107599010100150317097787460),(1358,846776247359135892),(1360,7933005282983690838118),(1361,16980345005),(1363,36573843362459620370456612),(1365,12580949703387970306068),(1366,9335169524312118607992),(1367,26599504347338682325344261),(1368,8412616112100734443564),(1370,16980344989),(1371,16980287645),(1373,9335034389382376636596),(1374,139102986395805),(1375,139102516633757),(1376,11363649245956488470569),(1380,1535757713060167700),(1382,2535603290470436162648534027829268),(1383,9150611980239077974053),(1384,1607818055877279780),(1385,125358956970084),(1386,126033652970117782307250201),(1387,125357748953229),(1388,139102919499930),(1391,13134644787066249322537),(1392,138548935073820),(1394,616563358463453651052084396134),(1395,990912329042010308),(1397,17114308769),(1398,1139531116543770772),(1400,11363577188362316185625),(1401,76774906955189633609343124),(1402,89464311009554755215458312),(1403,89464311135655545251635236),(1404,881488572200419183259267137589),(1405,13872496536165609447479),(1407,1031432078150107238),(1408,99135496273106796059893768),(1409,11363464597821876183081),(1410,1387141124380270633),(1412,10920940890739064381445),(1413,11437512782895236112425),(1414,136903694819430),(1416,102761941677051505598177305),(1417,1967574488935790530401647559155737),(1418,954873080286224409),(1419,84628054328766330044620820),(1420,84627943648301887787311124),(1421,136904567333065),(1422,9187509997279993208996),(1423,102762421346446116274118676),(1424,12544240881519320178708),(1425,7221379649562506678158901750562836),(1426,11363577188362450542621),(1427,102762421346442267177754644),(1428,102762421346442267177951261),(1430,1387141124380139545),(1431,2924841),(1433,8449455562006669402260),(1436,139103053717600),(1438,17281748995341499385611522403012345864),(1439,11437373172956055093273),(1440,126033911292098154030465044),(1441,11363649243207575085076),(1443,11363757329598632009764),(1444,12544339963460102823956),(1446,1139538264443166822),(1447,954846687443263509),(1450,9150616484391481917560),(1451,139649252008041),(1453,119860459274312),(1454,32644797613767974376046633),(1455,10920927384338698674184),(1456,240186059508878591315727818760),(1457,227807566732857313112256561172),(1458,990910129816936596),(1460,84628054247692739853574152),(1461,84628054391824420939399176),(1462,11438129808479778914342),(1468,13208364209366676987945),(1469,3394597273063037247507),(1470,103367511405016791560798230),(1471,103907338846236),(1473,16118633946589890606718295215505088518),(1474,3726625148993387438105),(1477,11363464595622852927529),(1478,1026913077574344741),(1479,309517654655852345188011122724),(1480,93701159931524692765458473),(1483,918828893057810573),(1484,124258908332195),(1485,257507548283359593711190442004),(1487,36573732681995178113146921),(1489,900812292571865128),(1490,1387177408666705956),(1491,11438129791437348683801),(1492,11437445230550093045801),(1493,1026915276597567525),(1495,614075690398775837050394640536),(1499,12550635548),(1500,17114710203),(1501,837755300986986549),(1502,124258908168355),(1503,13872496543862459277337),(1504,8412471985915394564120),(1505,1067479020399337635),(1506,12282331180),(1507,36573732668491526392160281),(1508,1387199398630826004),(1509,13872496543861586862121),(1510,495231025565569714135125794841),(1511,881506399244266231986502672420),(1514,11363577187812694728733),(1515,16980345019),(1516,1139541012483776675),(1519,11400502217102437416980),(1520,131403183644834),(1522,29319661241962540315353113),(1524,2150098839976533167854894152990724),(1525,139103590260893),(1526,2695449),(1527,9297974263098257735804),(1528,136904768676041),(1531,11363577188362316300313),(1532,118761685827607),(1533,12138353934861957496840),(1535,9335119980317432512564),(1536,12544200349672429264915),(1537,16980344893),(1538,742796666782169733297973993489),(1539,12752093228),(1540,103366957998189880329822233),(1542,138555109081185),(1543,84628386437713650757304337),(1544,25691703047370651400871958),(1545,26297272802366881110859801),(1546,2048741264040418498981349084528648),(1548,136904567349449),(1549,30528956027997586175721480),(1551,1531272257522393108),(1553,12544222866021097381913),(1554,4353823461293957480455),(1555,2089135),(1556,13134568225872583958569),(1557,102762421292397422382063641),(1558,30528955996465789566951449),(1559,1603350193733672996),(1560,13134568225872584024105),(1563,11400556238304780255240),(1564,1261056275853246471),(1565,7221379648655221950059385349939220),(1566,136900740825132),(1567,777463219122592087540249108499),(1568,257522056795314166893839196185),(1572,12544222869320035377172),(1573,1603340298196131876),(1574,7822230220408129495172),(1575,16644497528),(1576,16643981366),(1577,138552692973652),(1579,1139547059998621724),(1580,7221379648655221950065982755250196),(1581,250093207596888775321025060889),(1582,9335169524311380041848),(1585,1860053724232704050),(1586,10883876259756947587076),(1587,12544182333624451440660),(1590,13134568226422339739683),(1591,71335183677961896250147016),(1592,7261870238004513334668136271986729),(1593,819754096349077556),(1594,11363577188362718978073),(1596,84628054184644544429195281),(1597,11437512782895235981337),(1599,89464348029139843910148101),(1600,124259512541362),(1604,103915995889692),(1605,9150652539580336504876),(1606,84628386437721347741392904),(1607,12544348970109601751108),(1608,11437445230550361497641),(1609,1032473428561955796012945801221),(1610,121510330073116),(1611,13134568228071808999492),(1612,13134563722822712401961),(1613,1139531116745236628),(1614,124259512262803),(1616,9150616477794412150904),(1617,9187527986383426224180),(1618,12544200349122673451028),(1619,1116992225403764856),(1620,2109598406346506581414622848909320),(1621,7951551351285401217082552576704534),(1622,69217681669002059599462444),(1626,217903139613466025860607934472),(1627,1139531665762648237),(1629,139101979648157),(1630,84628386370166254490329113),(1631,10920801279150615986201),(1634,463926290647719977),(1636,84628054184646193965113349),(1638,76472970796833586428920008),(1640,31435871731112846156939289),(1642,138555176222774),(1643,93096586390804076559630356),(1644,207996898847158477818741964804),(1645,2089149),(1646,703177750153868048357413519365),(1647,136903627808966),(1649,1603406818917769252),(1652,990910679572963476),(1653,89464975092337560468619289),(1657,1022615545308111231649531183145),(1658,102262634897459),(1659,1135006073687089211),(1661,107598382910851808959569961),(1663,2190757759251544686370865824809028),(1664,25691961333322227715874838),(1665,126035128777207018860814356),(1666,1072082673599152034199323746312),(1667,972894631594852445),(1668,13872496543861385535529),(1669,119989614136321549866778630),(1670,9150580473189266333816),(1671,140203370545351),(1672,1049464070926041191),(1673,959382182840967301),(1674,89464311009550906924777497),(1675,3579060210200169652249),(1676,990910679707459780),(1677,89464347812967062064930824),(1678,93091900251237576618647572),(1679,37782658375505168960921608),(1680,562182363670514569638821320455558934183974),(1683,10920927384338698674214),(1685,139104060399829),(1686,1765463836863447070),(1687,29319661241962540181110813),(1690,13134644787616005259300),(1691,1139527816331034676),(1692,1603340847951945795),(1693,2535603290470288584192343247396889),(1695,118780098020886115820675078),(1697,30528513220551081382453256),(1699,217903743264660562530653118484),(1703,981896881436475563),(1705,10847144907794861588519),(1712,9335047916675745087540),(1714,9335119974267702583350),(1716,114912388489360),(1717,17047715937),(1718,17047437516),(1719,3800421132487614603289),(1721,84628386433217747979804692),(1723,139102248345788),(1724,126035017979635242799349786),(1726,119988322805682997972582406),(1728,37782658519623655907237908),(1730,84628386437713650757320721),(1731,8449455562006669320340),(1732,7221379654700699738004498948890644),(1733,64987511328610068534067346),(1734,8449599694786998206597),(1735,125357748330601),(1738,9335119980317432447020),(1739,1032473428561955796012945842181),(1741,11363442076524667445268),(1742,130307430383661),(1743,1265544484197007380),(1745,125357748199465),(1747,139654957015228),(1748,16980476091),(1749,139654957015101),(1750,13909313461468149473316),(1751,309515537891785217990958850073),(1752,11363577188362450542617),(1753,139103053717532),(1754,6863008549520194969746),(1755,11437373172956055117849),(1756,8449599696438547783828),(1757,74959525675627517491986504),(1758,10921017453581997228040),(1759,12544348970109601751060),(1760,1603346895064113193),(1761,11400574281844173340708),(1762,564565343267803087557919940633),(1763,139103590588621),(1764,12544231877068844466196),(1766,15827702745755375796232),(1768,139102516641888),(1769,125908712857797),(1772,9150544426797242687608),(1774,15975263206789704204313),(1775,1139547059999383672),(1776,2089063),(1777,990910679573217413),(1780,299612924825269208975067684905),(1782,18740564061042715864014870),(1783,9335011880180466909224),(1784,11437373172956323569689),(1785,8117526774615044055188),(1787,74961850384259005312835704),(1788,13134568224770857787428),(1790,32522202722012614029395851676618008515862229131317),(1791,11400511223751936237593),(1795,703179261901438377002587602964),(1796,9298154421375527026716),(1797,1333121018059104294),(1798,12544200351321898524692),(1801,227807566732857313112659238937),(1803,959382731590189211),(1804,8707894651365021622436),(1806,1139547061006016632),(1809,299612924271866886763781062681),(1813,1121517267924459716),(1814,130307430506668),(1816,732894054970293563059209576484),(1817,886454532660837893746031140900),(1818,1067479020399337619),(1819,1693419988264353865),(1820,13872496543862660800537),(1821,84628386433234242399084569),(1822,1387164214527172653),(1824,36573732681992429199761428),(1826,84628386433217749590450201),(1828,13577880057941779415088),(1831,463926290916220973),(1833,990911779286196428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a15bcd731261 0xd2446b42338466 0x369c11989a49087 0x2452119c9cf1086) (w 0xd0c49882cd16ba 0x2c6c31f89c3066e 0x30644e148579086 0x280465289b10c86)) (q (w 0x3940ff8a8b0eea 0xd0c19b89151262 0x215c4d2842110d6 0x19342ad823311ee) (w 0x273c42186d90db6 0x181c19589c28467 0xadc4d848578c7a 0x1b145f8833703c6))) (q (q (w 0xc443ba873b10ae 0x23dc17280dd03fe 0xe744a588b5122a 0xdc41c6839f0732) (w 0x8ce42189cf0466 0x11e215bc6ef0779 0x273c15b8d6d0dde 0x19bc6b542b78fc2)) (q (w 0x5640bb815f1ada 0xa6c1c48af30fa6 0x2dc0494177856e 0xa4153828908d2) (w 0x55c3d580330762 0x2b4040818102b6 0x1fc24f82128053 0x35b40af882300fa)))) (q (q (q (w 0xa6c0bb80030052 0x2602001c389056e 0x1bc44ab40298466 0x1fe3838ac08067) (w 0x165a040cc8d0b79 0x3a607483f11b92 0x33c09c81a90b79 0xb611b802d0b06)) (q (w 0x2a2a0afc5a10d25 0x22d20bbc20501c2 0xe0c0f6894b0006 0x16e20f6c6cf06ee) (w 0x298409b85b50136 0x3744f587750e76 0x134a109c31f0566 0xa6e10184e7165e))) (q (q (w 0xade23484af1ad9 0xec609a867d026d 0x1012269c4170bd5 0x14f44e844058446) (w 0x16866be85788b2f 0x211a2dac2bb08fd 0x9845488235021a 0x173c12482608cfb)) (q (w 0x1f4e29586e68f57 0x11f2411c2bd0db5 0x120615d85970902 0x215e0ff862f05d1) (w 0x21660e884090015 0x24a42dc4b107bd 0xe820e8c1d1033a 0x112c51343a18c82))))) (q (q (q (q (w 0x21a637889cc90cb 0x244a43eca2b1341 0xb9442648818dde 0x221e51089a4909b) (w 0xd62451c6f10855 0xd5a1a9c3530d42 0x168a1acc6a50d3a 0x34b2350c14f0296)) (q (w 0x319c2a788ab8b1a 0x231620d86028a9f 0x11fa466c4750929 0x3ac55548e58ab6) (w 0xa842ac48ed8d86 0x28044f6893a9207 0x1b42485c7750ee6 0x29ec26c46d18896))) (q (q (w 0xbf44c749179bc6 0x78c586491f88ea 0x24ae5588c23124f 0xc4406e833d10e5) (w 0x2b0446d8bab11e6 0xe7c44a493391de 0x1fa43bb89331273 0x23bc32683711862)) (q (w 0x20ec2c288ea927f 0x30f435188e309f2 0x2be42ee86270d8a 0x1dcc4f6883519f6) (w 0x38ac475494190e6 0x1a8c495858511d2 0x30f427c86210bb2 0x280447788350d8a)))) (q (q (q (w 0xf8c3b989ed0eea 0x253e28481369257 0xaa416788eb0b6e 0x23a412d82691c56) (w 0x238c558805907da 0x24ac304860718da 0x21cc06e894107c6 0x27b41c688dd0696)) (q (w 0x1dd43b9873b0e12 0x2eac49f89391266 0x1b54326837111be 0x23ca154c8ef11e6) (w 0xaa445b85b78692 0x24ce29f86c49257 0x2b9a49cc34b11e5 0x1794473893f8afa))) (q (q (w 0x15f42578ccc9283 0x24e649c887292a3 0x2b921b1c59506c5 0x10846b7863b037a) (w 0x23a22cac25509c2 0xd0c66f88d9170a 0x23ac477893911e6 0x256e36288f292a7)) (q (w 0x3464092846508f5 0x13c24aec1590586 0x2d0c383855b122e 0x257444a80dd0706) (w 0x195c46c812f095a 0xe2c70b491791de 0x2a4046818502fa 0x11ec26c84df1ad2)))))) (q (q (q (q (q (w 0x37444a81590586 0x4642848c15019a 0x2e14474891711d6 0x108446c88ef0c72) (w 0x289a046c8b700b2 0x23ac210863104e2 0x256c304808d0b2a 0xd2445b88db0686)) (q (w 0x5f64798939066e 0x39428a8bf90ef1 0x23ac0be891791d2 0x18c42ca8271047a) (w 0x24e42108059011a 0xb8c0318349116e 0xcdc46d834311b2 0x236479895b0c12))) (q (q (w 0x2b7c47b8cf30fbd 0x18f430388ef0b82 0x256c304808d11c6 0x23641718349116e) (w 0x23cc19b88db0686 0x23a42ca899e811b 0x78c0de88eb11c6 0x236c46c808d037e)) (q (w 0xd2419b8343116e 0x236a046c8f31272 0x24ac34a417d978a 0x108415688e91ba2) (w 0x23447a8939106a 0xd0c46c82070ba2 0x24ae4798349116e 0x238c1388cd112a5)))) (q (q (q (w 0x8f449c85d11256 0x24ae4798349116e 0x245c34a86691281 0x9c4668805911d6) (w 0x24ac477863d11c6 0x22dc46c823d05c6 0x1b1430483490686 0xcdc46d86bb1272)) (q (w 0x245e479808d11ea 0x236423a8c031b61 0x23bc1a287771b2a 0x302420e88b70fa2) (w 0x23d449c81191ade 0x6fc47584f9011a 0x6f447481e311c6 0x30f432688f3122e))) (q (q (w 0x384c46c434591e6 0x1b5c1b883990ab6 0xd146d488dd0db2 0x6f447588e90946) (w 0x24e448b84f9037e 0xd16479808d11ea 0x20ec31d899f11c5 0x280465288eb037e)) (q (w 0x3941728bf70eea 0xe642ad88e911b2 0x1b6436b869506e2 0xd142db88b71272) (w 0x23447a8da911ba 0x3744474441d91e6 0x23bc46c82a9170a 0x22dc49c863b0686))))) (q (q (q (q (w 0xd1449388e30b6e 0x1074479808d11ea 0xaa61a188d8811b 0x249c47188ef170a) (w 0xd142db88b71272 0x23cc04681bd11d2 0x107419b87ae883b 0x249c046873d037a)) (q (w 0x23647983450b6e 0x1b6436d85811b29 0xaac2d04345873e 0x2ea457a883f1a2a) (w 0x45408889f70e12 0x32f43bc87350e72 0x238c11e80590a36 0x20d4304863d0c62))) (q (q (w 0x18c04688f311be 0x1076171893901ba 0x7d4102883f0aed 0x2bd43bc8d150556) (w 0x18c30d823d1752 0x81628d805905c6 0x103c1f181e10bdd 0x18b42468b010862)) (q (w 0x1c243978205082e 0x32f439a873913ee 0x237c47180590a36 0x107449c80dd011a) (w 0x3292102c8b711b6 0x14442b588eb0112 0x81458d87431832 0x234097883501ba)))) (q (q (q (w 0x236c4798345112a 0x23da102c939178a 0x81415442ab9bc2 0x816479834911e6) (w 0x2de457b86891861 0x391447188eb1076 0x1cec38489ed197a 0x1db43ba87730fd6)) (q (w 0x16dc45b86391686 0x23bc479808d01ba 0x23a2154c939040a 0x1084321841d947a) (w 0x16de49c88f3106a 0x16dc4718b850839 0x18e445b88ef1272 0x316c55b88e8883b))) (q (q (w 0x23445b841d11d6 0xe7c49c820511de 0x23cc1a482a9112a 0x8142e4417d82fa) (w 0x5f60be88d90732 0x8162b580df1835 0x211a154c57d11cd 0x160c60a441d847a)) (q (w 0x2322dbc5bd01a2 0x2360be88f50dde 0x9a416780d10b79 0x16431687011516) (w 0x1eb43bb81770ec6 0x1bb447a417d900e 0x18e62c782a88c37 0x216231ec47511cd))))))) (q (q (q (q (q (q (w 0x173441946438856 0x1d0e31987aa8e03 0x2323d5c21b1959 0x112c68c48338c3a) (w 0x23ce376808c90b3 0x29cc47b491791ea 0x8c134492b91ba 0x2a6c238401b8036)) (q (w 0x912011c6a3094e 0x2cfc0ee88470566 0x7764fb82e30232 0x14641fb844f11cd) (w 0x18a40464939811a 0x100c05984809283 0x23d46668d19095a 0x21cc256893911e6))) (q (q (w 0x141c28f851911d6 0x1206210808d09f2 0xaea28cca970ce9 0x146426f86758de2) (w 0x20543bb89eb019a 0x294c36b88d90d82 0x1adc2e886db06e2 0x18a42408bc511b6)) (q (w 0x19d426c4519811a 0x1c3c4774675811a 0x28244f5470f8a32 0x1adc06680ff11b2) (w 0x24e60468bc511b6 0xdc449c870f0ce9 0x1b6c240808d0c52 0x1eac55388d88ceb)))) (q (q (q (w 0x1aac25885f103e2 0x24e457684dd1b2a 0x23bc33a86db06e2 0x12045e288db0a32) (w 0x2e6228cc08d0c52 0x1bc404646758b9a 0x1eae225895c8e1f 0x15e249cc15908fd)) (q (w 0x36c01647578eae 0x31ec5858329036a 0x4dc40589f705d6 0xb640a870d0272) (w 0x6d60468ab70c35 0x4ea26ac10109a9 0x961f98025003e 0x1c8a4a9c78f1b29))) (q (q (w 0x112c26c47238202 0x18e428c495b895a 0x1ddc4f580dd10e6 0x22544a086c1102a) (w 0x236c04686b7156e 0x12064718481178a 0x245a28cca7311b9 0x70423f44818902)) (q (w 0x40459c8c270c73 0x23dc24089170de2 0x5bc1544481811a 0x23761cc8a530553) (w 0x120446c808d0c36 0x186e4a986d88903 0x1b6452984730c79 0xd8c529463d8732))))) (q (q (q (q (w 0x245c387863c86c7 0x1b9c0bd840a9283 0x1bc44aec42f12a7 0x2c9444a495f811a) (w 0x20544778777068a 0x236435b8bcb173e 0x144c5e288db1282 0x25a6046848111d2)) (q (w 0xd1c4778bc710e5 0x236424088e9068a 0x25a445b808d1282 0x25ce4068e3692d3) (w 0x22544bccb2513b2 0x257c471851312d2 0x23a435b88f311ea 0x2344a088d90902))) (q (q (w 0x257e47b8bc511b6 0x250446c86b712f1 0x23427f8bc511b6 0x22524bcc48111d2) (w 0x23cc47a897912d2 0x21ca4b4c95f11d6 0x1b041a388151bba 0x22dc17186b70c3a)) (q (w 0x23d41a288ef173e 0x13fc5e288db11e6 0x1204474895f11d6 0x22de4a088d9011a) (w 0x19fc0e084090929 0x1b043098a1512f3 0x2d8c4ec855b101a 0x22540758b251a5e)))) (q (q (q (w 0x128c4b488e3116e 0x23dc4af88eb09fe 0xb8c24088e90d6e 0x236c046894111b2) (w 0xaa436d4481978a 0x22de04a867e8553 0x172624083710b91 0x1b646ca82ab0f3d)) (q (w 0x12041b885c90db6 0x23bc378861a8557 0x17262408371011a 0x54a155c2ab122d) (w 0x1d141a880bd030e 0x2f62f1858b05de 0x1d0405e86cb1255 0x193449d85d30976))) (q (q (w 0x237c41a855b0dba 0x23cc47a848106e2 0x7f4107880b01ca 0x205438682e30aae) (w 0x2444068a7713d2 0x2345e288db0d6e 0x2541578576817b 0x102c540832706ba)) (q (w 0x23dc17186e7074e 0x1e241c38c7b0df6 0x2f46008b491a16 0x1e0c4f485671892) (w 0x203410781fd13ee 0x20d404885571016 0x23424086b711be 0x2f1446d82e311e6)))))) (q (q (q (q (q (w 0xd14477883301ca 0x23d42988873085e 0x13e429188e911e6 0x24aa05ec1670556) (w 0x120405e889506ea 0x1744716849a817b 0x278452985c902de 0x2364217848106e2)) (q (w 0x148c47988f5017a 0x2f446c83630556 0xca205ec8f311ea 0x10ac2a241538b7a) (w 0xd8c5118894830f 0x236c474863d0946 0xd0443988dd178a 0xaa2155c0bd11d6))) (q (q (w 0x1462154c48106e2 0xbbe240889506ea 0x1c3c24083710f1d 0x11ec16a88e686a3) (w 0x2e9c439842b03a6 0x236417180bd11d6 0x23dc5e288db0556 0xd464fb83510e1e)) (q (w 0x156c15e89451129 0x1adc360880b06a2 0x2f1446d82ab11b2 0x23ac15488e909fe) (w 0x2f6387808d017a 0x2f4419861b11dd 0x2f624083710e1e 0xaa624083710c35)))) (q (q (q (w 0x13c205ec0bd122d 0x23da155c4ad0896 0x1bc431e42ef85de 0x23cc47a82ef11b2) (w 0x3944ee42ef811a 0x2efc40689e90a3e 0xd443d588e886a3 0x1b743268db711d6)) (q (w 0x12041b882ef057a 0x23bc5df880b13ee 0x236c35b89170552 0x2f4471808d178a) (w 0xaa431e88d88553 0xaa61d389170e1e 0x203453b89e91bf9 0xd7628986230d82))) (q (q (w 0xaf458f83070979 0xd7432686dd0ab6 0x188c360880d13d2 0x1adc1a288ef1562) (w 0x12041b88bc511b6 0x236404688e30a26 0xbbc0da88e90682 0xaa443980bd122e)) (q (w 0x2f662485e2811b 0xd42046c08d180d 0x177a0dac51f0baa 0x221c49142a9841a) (w 0xb6e16d8ab485df 0xb6a183c41b0915 0x85438042db956e 0xd4620987e8868b))))) (q (q (q (q (w 0x72a1aec0631a11 0x4742bc41cb8376 0x3740e2436393e6 0x104e596869a838b) (w 0x232240cdb30db5 0x196c36c848b873a 0xcac046449b8c9a 0x23b2195c371073a)) (q (w 0x26844a389ad06ea 0xd9a25dc9111162 0x1b8c48a43bf877e 0x240458689150fa6) (w 0xbf423a8904897b 0x148e47286d28a33 0xc7c41f88530aed 0xe261c4808c8acf))) (q (q (w 0x350a2c5c5191225 0xd2445c8059059a 0xd2c43a839d011a 0x162c36d8913120e) (w 0x33405f458b9226 0x135c26f85f70942 0x841f187bb0aee 0xa5c6e085df0502)) (q (w 0x4b422e8c05052a 0x1e0c0fd876714ee 0x67c3ad875d13ee 0xb34101889706e2) (w 0x23416d8dd10cb6 0x12e430f88fd1072 0x8602c82eb1672 0x84096c3491171)))) (q (q (q (w 0x2ce45eb88fb0e3e 0xcdc43a88f90b16 0x225a010c9130696 0x2322c5c0df156a) (w 0x22e404285c99546 0x13243e1834913da 0x21d427c89130b16 0x6fc48484a3039a)) (q (w 0x146401081bd120e 0xf0c12140219226 0x1fcc25a86e709ea 0x21d41388d6f1212) (w 0xcdc47c84bd0842 0x19346958904839b 0x18c42e542439b8e 0x23e46b784c9882e))) (q (q (w 0x90c34986791512 0x106c484862d091a 0x90e44084210a4a 0x34543ad89f71721) (w 0x2a2447c82eb047a 0x9aa28ccbb911f6 0x132411a840f0dfa 0x16431685191096)) (q (w 0x18c45a68c6e8a33 0x193448987d3082e 0x146433c86930dde 0x18b424684210486) (w 0x146651088f88487 0xed447c8c9111f5 0x27dc37383a7076e 0x172e12187f90b17)))))))) (q (q (q (q (q (q (q (w 0x172c265c4cb0461 0x201c218840f07c6 0x13e412187fb0f4e 0x1643168255091a) (w 0xe740cf808c8487 0x35822e5c0590db6 0x1bbc48985cb0afa 0x1e9c21883e9120e)) (q (w 0x13e440087fb0ec6 0x243402c862d091a 0x126c04745cb8486 0x18b424686ef1226) (w 0x4b42e58243121a 0xc9c17588fa811f 0x1b6a121c3a7076a 0x225c5bf8cbb093a))) (q (q (w 0x23437782051226 0x244c1ce8d36840b 0x23410289070dde 0xd2445c8059059a) (w 0xd24265449d811e 0x23453788808997 0xd2445c85cb859a 0x23e24e890d011e)) (q (w 0x12763c082eb174d 0x1e742d28d3f1949 0x27542728c6d082a 0x12743e387d10fd2) (w 0x22e43108a7311f6 0x1bbc48983490936 0x128c47e8839121a 0x23e435e8119120e)))) (q (q (q (w 0x19cc1e1817e8937 0x1ac444b85530dce 0x4c0f58d170542 0x21b431b83fb02ea) (w 0x105c26484cb0bfa 0x241c480849b0692 0x1b9a0bac8f91946 0x1af408c849b8486)) (q (w 0x1f443c088f9093b 0x23e40ba840f13aa 0x24242518de11442 0x240429d852f120e) (w 0x10c2047c4f9011e 0x11c43f3874f0dd6 0x128c262855b0ae2 0x1a940a9417587d2))) (q (q (w 0x10c430b818d0922 0x1cbc4f684e50272 0x1f1c3e187c90e1a 0x225c0ac81750f7a) (w 0x32d407180d301be 0x128c47e883900b2 0xfa430f86bd0232 0x6fc24e890882a7)) (q (w 0x165445c4175811e 0x17820c6c31b0692 0x185c07180d30ae2 0x29dc59084c5191e) (w 0x11c61f484a313d2 0x84238877b02e9 0x13e441c818d121a 0x78c48081bd120e))))) (q (q (q (q (w 0x146404781bf1212 0x12f46b7812c811f 0x4b651088f9011e 0x1bbc238877b02a5) (w 0x32a20a9c5091072 0xe7c24686db0ab6 0x225c0a989130042 0x22e402c8cb501be)) (q (w 0x243430f83e90692 0x23e408c812d0c76 0x12f428484a31442 0x336c0b74021811e) (w 0x10844898951120a 0x22e46b7863b120e 0x8419b88f90692 0x126a096c08f097a))) (q (q (w 0x1af408c873513ee 0xbac3648d7882a7 0xed412188fb0ef6 0x5a40b586e7074e) (w 0x225c0a981370272 0x16435e81190a12 0x54c161893882a7 0xd2445c812d0dde)) (q (w 0x84483833711f2 0x2412010c08f097a 0x22e40e685ff07b2 0x1b8c09786c50692) (w 0x2d40598467076e 0x102c04781d50016 0x2d601089090dce 0x21602c80850409)))) (q (q (q (w 0x12f436284211a1d 0x172c135412d811e 0x1d6a0a9c23d00b2 0x23e431d81530b16) (w 0xd2445c86c50c12 0x23c25e80b5066e 0x1e9453b808482a7 0x54c48683e90862)) (q (w 0x1640968cdf120e 0x1b1430483491172 0x242405a851b091a 0x8604784bd0042) (w 0x86010834b10e9 0x2161a6833d0c95 0x8a047c0230989 0x1e944f48a771b2e))) (q (q (w 0x14541f48ca90862 0x23a011c0590c4e 0xfa44f48a771b2e 0x2452047c6270a2a) (w 0x6fc36240218042 0x289c219847c816b 0x2292096cb391a32 0x38220a9c985057a)) (q (w 0x2320a9c15305fa 0xdd46974169843e 0x3614040416b85ca 0x5d635d8d208103) (w 0x31c417583b5128d 0x17044fb86bf0dca 0x2de433c89b10c42 0x24220c6c1190fd6)))))) (q (q (q (q (q (w 0xb2469381cd8686 0x4640c6875b047a 0x4c45a181cc840b 0x8142bb81f704d2) (w 0x1d6c3b6883f10a6 0x4644ac823d031a 0x3746cf418d8c42 0x173c1f041cd9c8a)) (q (w 0x81645584ea83ef 0x1c1210fc63f1b45 0x22241a180210216 0x249c5f8891b1352) (w 0x26fc10f8da3133a 0x90e12c8609047a 0x464072850112c9 0x90e3108242857b))) (q (q (w 0x13e40808b7d1341 0x16ac09c434d92a6 0x1ea41a6850509d2 0xbac193877f0e76) (w 0x46435e83b5128e 0x18b46dd897d0dce 0x105c2fe840f0ba2 0x97c1218609046a)) (q (w 0x2adc606434d847a 0x6c469f88b11342 0x4e409b8d850b0e 0x1043e8870d1a0a) (w 0x259c12f82370476 0x14141a6831d0232 0x174411e862d1b76 0x34321ecc2350486)))) (q (q (q (w 0x3344588df3105e 0xf8609c81370362 0x2442205cddf1819 0x37cc0668a8b1bee) (w 0xf8439b89d90816 0x12844d0852d151e 0x14141ec89d516fa 0x17f4207825f04b2)) (q (w 0x1af44be8609082e 0x8f43168dbb0232 0xf6611a82430ba2 0x1c8c31c8473131d) (w 0x15e21f0c52d0202 0x1f444f98d05116e 0x25945be80e301a6 0xf641f089a10a02))) (q (q (w 0x10408c834d063a 0x103c12f82370476 0x105c30086370bfa 0x1af44be89670c12) (w 0x174411e862d1b76 0x254a18ec2350486 0x2234377834d8856 0x263c0bc89cb063a)) (q (w 0x90c11e862d12fa 0x1b9c1da84ba87b3 0xe7c25d43e18b02 0xb8c1f08bd70db6) (w 0x377c2cb43e19222 0x272c1a083e1095e 0x22341a683d90dde 0x36ec4be84e1063a))))) (q (q (q (q (w 0x90c2e882590c5a 0x34ba18ec23d046a 0xed46da434d86fe 0xf662a986e70d62) (w 0xf341e58b97016d 0x8b41ec86db073e 0x10f421a84390bde 0x29431d841715ca)) (q (w 0xf2e53784510686 0xf661a183d90d15 0xf64002822d12c5 0x1b9c1da83c30db6) (w 0x29bc1e586851902 0x19fc1a185fd014a 0x1a144d74005882e 0x223c31682bd12fe))) (q (q (w 0x97c11e82351346 0x441ee43cb80c6 0x141ecc0130012 0xd0c01083cb169a) (w 0xc6c12a80a50696 0x8d420b85fd081e 0x1cf2002c23d0c12 0x105c2fe863b0dde)) (q (w 0x1411e82350c12 0x232002c243063a 0x1ee404642198432 0x41e06281068487) (w 0x11fa18ec22b194d 0x2ac23d43cb8856 0x25b2055c4491b72 0x128c08c8b3f0a02)))) (q (q (q (w 0x102e00289cc87c3 0x224431080851385 0x10ce11e840b000a 0x1430480a50549) (w 0x87c2058433047a 0x87e219840b047a 0xa96205823d0c7d 0x270c05284170bf9)) (q (w 0x8d415289810c4e 0x8f420580050c12 0xfac2d68428854b 0x160c41d89811452) (w 0x4ec09b89b10e56 0x14442d38c8d181e 0x102c12f823d0476 0x144d2896f043e))) (q (q (w 0x28043a7873b054a 0x1f9431d41378eea 0x97c31089c284bf 0x26940728a8b026e) (w 0x96411e831b04aa 0xa9410f840b000a 0x4de1a18020800b 0x2a002c40b000a)) (q (w 0x18ac002421f885e 0x96623c8152800b 0xa9608c8d3f1955 0x6da205c47515a5) (w 0x5ea0dbc5890e9a 0x8fc5404429885e 0xabc1a9423f8752 0xea44fb87831502))))))) (q (q (q (q (q (q (w 0x10ce08089d086a7 0x1dc221cc6f1085d 0x23221ec22b0c0a 0x197c2f88227844e) (w 0xbf41d944678c9a 0x27645c5449b88ea 0x185424ec9210eba 0x346418344bb847a)) (q (w 0x16fc1f186931672 0xaa411a84251106 0x24845af84cf04a2 0x1dcc38489ed0e66) (w 0x368c444865b1c7a 0x12ec493863b10fe 0xd2443881ff059a 0xe3443c837110ee))) (q (q (w 0x2341cc8875066e 0x126c36d4307873a 0x28fa183c307084b 0xe7c106886f169e) (w 0x220c52986db10ea 0x6fc44281e310fe 0x172424d8307037a 0x12ec43844bd8936)) (q (w 0xcdc1a4887704be 0x2341b88307037a 0x10941cc8875073a 0x133a183c4bd1112) (w 0x18a42a4435186a2 0x28544bc887e8977 0x11fa25ec6130c52 0x12f436084f915d6)))) (q (q (q (w 0x2244183888d00c6 0x18e2262c49b084a 0xcac2718a1509f2 0xcae1ce808d06e2) (w 0xd4c208824516d9 0x524389875500b6 0x221443f889f07c6 0xe845768ad90dee)) (q (w 0x2d3c06a887112b6 0x7c410581f9019a 0x70c1858b0310ee 0x27dc3bb874f1442) (w 0x202c40a8813097a 0x222433484c50766 0x23417288910656 0xe341ce886f10f2))) (q (q (w 0x21ec2128371073e 0xc1c44680631052 0x16e24d86d70936 0x21d2122c4090a95) (w 0xe64212405b80b6 0x2a145af405b80b6 0xc1e389805d0b0e 0x161a195ca6f0119)) (q (w 0xe8c04643538b32 0x43e1ce810e8743 0x2c521d1c2f51b0d 0x37444cc89a512ba) (w 0x232208c517073a 0x10961b8839d1426 0x241a00dc01b0139 0x6c5a1449b8e4e))))) (q (q (q (q (w 0x1fc43bb87810ec6 0x6e11e8b79040e 0x563558d130029 0x23225ec3411225) (w 0x2e61ce84250172 0x22a21cec27109e9 0x232212c86f0232 0x6640cb429f853e)) (q (w 0x666144808c832f 0x2cb4144c9db0121 0x10dc23f44c580c6 0x2abc2ae44c983a6) (w 0x16a40d781a90752 0xbac1ba8d4707f2 0x2da2267c4a301be 0x14c16540d381a6))) (q (q (w 0x13962dd8c228597 0x2321cac3950119 0xe6c046438f871e 0x8a6114808c8737) (w 0x232112c2250119 0x8740464217842e 0x13a6335808c843b 0x232153c2a70119)) (q (w 0x19b404644eb8cde 0xa3e149828e8a0b 0x20a16fc29305bd 0xb5c04640838526) (w 0xe961d2808c85af 0x23228cc2930ced 0x1ec0464287850e 0x1f603e808c80f7)))) (q (q (q (w 0x2f822a4c6e10119 0x120c04645798526 0xa36149828c8907 0x2322c4cbc30119) (w 0x2ccc046458b97b2 0x2b6056808c8b2b 0x2322cbcbeb0119 0x317404645a58e06)) (q (w 0x16ae54e808c8b53 0x29122d6ce350119 0x2ebc04645bb8526 0x60e0c1808c8b97) (w 0x2322e9c5ed0119 0xa4c116426584ca 0x11161498444845b 0x232168c2d10119))) (q (q (w 0xa0c04645d58f6e 0xbee17d808c8507 0x2322f6ccb70119 0xa4c67b46179aca) (w 0xe001808c8c37 0x232149c2931c59 0x1044046410f821e 0x10462c485ea811b)) (q (w 0x26c22c4c85b09b5 0x34c2f14623944e 0x323c6368c970ae2 0x29dc0478d970e76) (w 0x14543ae876113d2 0x216a313c3e900b2 0x1284683463d844a 0x1b241be872d0da6)))))) (q (q (q (q (q (w 0x170432b832f05d6 0xc62197c81d14ee 0x216a31ec5ab0c7a 0xffa10bc225042e) (w 0x1372112c105044a 0x2c8a1ffc8170c7a 0x131a071c3f101c6 0x27ea253c4a701ae)) (q (w 0x2f9444444c78d6e 0x81c156464b9352 0xab607285fb0086 0x22ea00dc6110035) (w 0x4da11cc2410472 0x1be42ee424186ee 0x177633183ef0ae2 0x7fc0d8837f1625))) (q (q (w 0x19b607286868cd7 0x1ddc4f68df91a39 0x83433287c70f86 0x1a8c6e18d1c8cdf) (w 0x8343378c2b0d4e 0x19be33283e901ca 0x54a339c6b904bd 0x35bc4c0467788ea)) (q (w 0x36c233fc93111ae 0x15cc1c184cd143e 0x16460a468781ca 0x137a345c0dd0232) (w 0x1a6e06680dd1032 0x1a9e17b80f70b29 0x41414186ad0b29 0x1bae6ff8db08dc3)))) (q (q (q (w 0x80c33283851355 0x85c18b84da870b 0x136e30f88c2842f 0x226a37cc5d904a2) (w 0x142460a46fb976e 0x137c2c188a9019a 0x22741f183ed10b2 0x13ac45246fd80b2)) (q (w 0x1d7c0cf45498a92 0x42a482cd160a 0x6f459c895117ae 0x22b445083491126) (w 0x19cc2a0832a8a93 0x2e1445346738c62 0xd2444988ad19be 0x22d2380c8a110de))) (q (q (w 0x7ac2fa47039bc2 0x21b40f085fd0462 0x7ae3188417014a 0xf8c454808914cd) (w 0x20b43d784cb1832 0x39431d84f91132 0x132e1a481eb114e 0x228433986ef1165)) (q (w 0x17d620783491126 0x22a411885a71791 0x132c2fa8c19086a 0x97c1a1802101ca) (w 0xd2431d81eb114e 0x7ae381889910de 0x140462d81430a9d 0x36dc3ff8c4b0946))))) (q (q (q (q (w 0x1cec50089ed1152 0x1dcc41d89f70f92 0x2d0c450876d0eea 0x84072880f170a) (w 0x2264437889d0686 0x7ac45686210e06 0x2eea21ac3491126 0x2292265cac114e6)) (q (w 0xb3c37e83f7089e 0x27b44cb8b5f19f6 0x195c26587730e12 0x18842a481bd1166) (w 0x18fc4508059115a 0x16da265c3491126 0x265c5af83ed059e 0x1d3c3848c8d0862))) (q (q (w 0x18843ba87730e76 0x152628d848d00b2 0xf9c2de84a90145 0x10c462582cf07aa) (w 0x1cbc4f68b5f1602 0x18c02c86210e12 0x1bfc3d0851b091a 0x15240bb893d046e)) (q (w 0xf5408c84d08147 0x1ce4646817d0b7a 0x8dc37f87a10146 0x24f40bb851b00b2) (w 0x103c0be40a38a92 0x1d4421281150e02 0x8440784cb0146 0x226445a889d105a)))) (q (q (q (w 0x1640f588ad0c42 0x10d4453863f1142 0xd24449886f0e06 0x28e1a583370686) (w 0x22920bbc16f1b39 0xe6436d816f1006 0x224a0bec0a31162 0xce444941eb868e)) (q (w 0x20543bb85391606 0x28c45884b9078a 0x22c21eac37305ca 0x22cc212c0a30dda) (w 0x12a616a847a886b 0x19dc05186f11161 0x1b3c33b44cb8d9e 0x132e26586da89a3))) (q (q (w 0x1b6c0b784751149 0x16de36588268a93 0x1ddc5c581eb0a71 0xf141ea88151132) (w 0x28c45884b90916 0x226c17284cb06e2 0x7ac0be889683d7 0x349a0bec8b514e6)) (q (w 0x5f421a41eb8b7a 0x1d0c07e844682fb 0x1462033c63300ce 0x12b405d40fd88de) (w 0xf5619d895a8177 0x9c221ac2f51481 0x4b6432844b025a 0x21bc4708c6503b9))))))))) (q (q (q (q (q (q (q (q (w 0xf5464d88a90576 0xc2c10581f9019a 0xb944508899121e 0x226c3918a21160a) (w 0x29cc1b888a5112e 0xcec2a48dc714a6 0x227441686f1116a 0xf1440a87771016)) (q (w 0x5f445380a31162 0x28c4588ae10656 0x7e6164824683bb 0x22cc105c48b0901) (w 0xb260be88a7084a 0x1ddc1648e3d0df5 0x77445683c5102a 0x294a0eec0a31162))) (q (q (w 0x77444b86cf192a 0x22c4570817d114e 0x81c0e140a38146 0xcfc47d417d900a) (w 0x25220e1c805117a 0x77644789af1be2 0x17b2164c3431399 0x564051433b85fa)) (q (w 0xf564ab86da878b 0x1982164c7f70591 0x3122212c2cd03fe 0x92223c50f01d6) (w 0x111c65e851d0362 0x1e6c2a68d6d0a52 0x1bfc326860d0cb2 0xb9c42785d90bb6)))) (q (q (q (w 0x81c49e830d0d4a 0x374315896f10d6 0xa2012c2c9122a 0x1b3c19a8891170a) (w 0x26944e682c9122a 0x15cc07583908053 0x14d44c042e78706 0x111e16489150466)) (q (w 0xc1a14cc39f0531 0x11044e143078dee 0x1a5424284ad0c9a 0x142c4d289b11672) (w 0x21a431586c10122 0x18c3678447139a 0x14d44c0837f03fe 0x2764406877313da))) (q (q (w 0xb2448a80dd0116 0x11bc19b80c688df 0xc8436d41cf839e 0xcdc0638485873e) (w 0x273a265c1cf0146 0x28c14cc6ef0532 0x270a0e7c4cb039e 0x122c1958da70052)) (q (w 0x21a435f86ef139e 0x324c0124029839e 0x1ddc38689e914ee 0x270c4d28815101a) (w 0x18ac1958dd10d82 0x28c44880dd018e 0x18c00183350712 0xcdc4e68029039e))))) (q (q (q (q (w 0x155a001c2c9122a 0x270c4d282070c4a 0xcd41958dd11122 0xb2448a80630916) (w 0xa40e782e50162 0xb2448a8337139a 0x142c04680c6804b 0x252c19a80031122)) (q (w 0xa419b89cd004a 0x24c2001c931039e 0xe00188d70666 0x2af2012c2c30145) (w 0x8ca014c0a30642 0x122c6d341cf8d9e 0xdfc16d80a28587 0xe2655f80a28643))) (q (q (w 0x2c92033c53100cd 0x2b405144cb86fe 0x3c4258836e815b 0x2a82078c3fd081a) (w 0xbec4e7436f8802 0x186449042fb8dda 0xb2448a852d047a 0x19a46b6440d8006)) (q (w 0x14f41fe893f081a 0x1dcc38486ed139e 0x245400182fb1716 0x10361a388d70592) (w 0x2bec27c8b390a89 0x10344c0862f10ae 0xbec5c589d9101a 0xc164891505c6)))) (q (q (q (w 0x1bb44e7834711ae 0xbee37689cf1b56 0x103637682c3139d 0x193423d82b70881) (w 0x81c59c869503a6 0x1dcc4f68b9f09f2 0x12e420683211582 0x270c31286ed139e)) (q (w 0xc1a388d705f6 0x1afc43482c9122a 0x1bb44ab89ce856f 0x1c6c21581d308fe) (w 0x2764406835d1302 0x7fc00182e30612 0xb2448a834711ae 0x248217dc2b7134a))) (q (q (w 0x26c44228529847a 0x1dcc38482e909fe 0x2764406835d1302 0x7fc00182e30612) (w 0xb2448a834711ae 0x2d5a298c2b7134a 0xbec4e14539868e 0xa217dc5390a62)) (q (w 0xdfc1b9894b0de2 0x245437689cf05f6 0x21a40c340298592 0x81c32686b31302) (w 0x165c3f089c30dba 0x245435f8063074a 0x26941a388d70592 0xa437689cf056e)))))) (q (q (q (q (q (w 0x14c623a847e85f7 0x74c298833b1ad9 0x390427c850f0916 0x273c1a388d70006) (w 0x28c07580290dda 0x2694164891505f6 0xcac4e742b7856e 0x270a014c0290dda)) (q (w 0x31a014c029056e 0x19f2019c6bf0066 0x260426789b1085e 0x18243098629082e) (w 0x1db423784c513ee 0xdc41cf8db10146 0xcc5eb86db1296 0xcac37880030a2e))) (q (q (w 0x31c4e182c9122a 0xce01488910d7e 0x27644c088c112e5 0x3746b689eb0e46) (w 0xb6c34a80a30cd2 0xcac01989a50642 0x1afc03189c3018e 0x224400182c9122a)) (q (w 0x1102019c6f10052 0x1dcc4d889ed095a 0xc842718a0f0a16 0x1bc400182e31672) (w 0x245410689a50c3a 0x2244019865b0592 0x2692063c0b10052 0xf52063c0c7081a)))) (q (q (q (w 0x834058848b0de2 0x187403180c70aae 0xc17180291122 0xa601982c9122a) (w 0x24540018b431085 0xce01489cd0592 0x2c601488431399 0x24540f686570925)) (q (w 0x31644c040c78592 0x31c4e781cf0162 0x24540728029139a 0x81c42140b18592) (w 0x73c4e7865705ce 0x280405885151302 0x1dcc4ef89ed1042 0xa44e680330eea))) (q (q (w 0xce164891501ca 0x2c601483491399 0x27344e784470655 0x1a3c00640c78052) (w 0x30644c085151a2a 0x208411e8ca51362 0x277c12f8a010e12 0x1bbc6d887750ee6)) (q (w 0x235c06381ed0ae6 0xc6c01989c30162 0x12e401489cd0006 0xce164891501ca) (w 0x26c460c81bf0739 0x97c20e810d0232 0xc18d82c9122a 0x235c4fb8029139a))))) (q (q (q (q (w 0xade0f1847e818f 0x30ec1c889810ab6 0x31c4e18657040e 0x273407284b911ae) (w 0xcc05181590052 0x27b43ba8a010eda 0x24540f68db10ee6 0x242a063c0030592)) (q (w 0xd24063415987d2 0x273a063c029139a 0xcc05180c7090a 0xce01980a30532) (w 0x31e014834b1399 0x181a019c0331122 0xc17186910c8a 0xb2448a81ed1302))) (q (q (w 0xa6601489cd0cae 0x2c9417dc39b0145 0x224422388d68723 0xd2c1a4848b0146) (w 0x27344e78dd1156e 0x253c4d8439b8052 0xfb434d8d190b06 0x27b44cb8d3507c6)) (q (w 0x156c167873b0e12 0x1c1c68f87750ee6 0x16432b82071582 0x18fc31d89811386) (w 0x27340de800312de 0xb2448a81ed0052 0x19fc1388622873b 0x27340de80030636)))) (q (q (q (w 0x270a1eac8910052 0xf542108b1b0532 0x1b141cd8891073a 0x273401989a5037a) (w 0x27341a582550052 0xa44e688430052 0x28c29a82c28533 0xd2455b898111ae)) (q (w 0x245437789cf0466 0x224401489cd0592 0xcc4d28299018e 0xd2c0e788908067) (w 0x31e4c08029139a 0xcc063862d1085 0x2242063c029139a 0x245439e854717ca))) (q (q (w 0xa44e680030592 0x273c0f689a50d8a 0x26c41648915018e 0x270c30480610832) (w 0x18b44c086150c42 0xcc01489cd11ae 0x18b430a89810c7e 0xcc01489cd11ae)) (q (w 0x3ec05140038162 0x8f4190849c8053 0xcec20586da8067 0x71c05140618916) (w 0x31e22687648163 0x28a07dc2f50281 0x18c63941038206 0x235461788ce8283))))))) (q (q (q (q (q (q (w 0x5d60ba875a838f 0x73e168821d053d 0xa0f6c6e50005 0x346c46a421d8dce) (w 0x59c12c42339226 0xa66010891084b3 0xb0e23a82fd0539 0xb0c4c789451209)) (q (w 0x156c23a81530f9e 0xaec72941538d9e 0x144c5ad42c99672 0x9e435042d18402) (w 0x17621cdc35514ca 0x215a1cec5c30caa 0x247445d85510a26 0x4aa1eac8f91246))) (q (q (w 0x4ae0cd813d12b6 0x241a09ec28915e1 0x24020cdc0df01ba 0x1b4a144c90d1b12) (w 0x31a206c5710cc6 0xd541ab8285029e 0x222431082e6818f 0x53e438825f1106)) (q (w 0x25fa142c62b1bd1 0x18a446a89c109aa 0x279a220c62b0c3a 0x12b44ad8de3020e) (w 0x119423e41078da2 0x147427c83f709ae 0x4bc44f8b15095a 0x113651d8002888f)))) (q (q (q (w 0x41a16dc51705b5 0x2ce409785cd025a 0xec06084f0820f 0x12b46f1895b020e) (w 0x111c59c812505b6 0x2c54097889f09f2 0x1bb44bf403b8a3a 0xe045c5403b8076)) (q (w 0x41e31b80028183 0x19a416441258c06 0x15fc051412d8d2a 0x96612c80a28593) (w 0x251a16dc5810145 0xc54247437b86f6 0x3160f288d1018a 0x1de218ac1c50531))) (q (q (w 0x4642808c1104c6 0x98e171800501ca 0x28a223c6211111 0xea45f44185830a) (w 0xd66175835906b6 0x119626c8ce90c79 0x31b40ef825d0529 0x80c2e2827d05e2)) (q (w 0x97637789c083bf 0x25ec27f895d1351 0x102e17e840a88df 0x203436084bb08dd) (w 0x243435b8b2513b2 0x11fc21b834e88df 0x1b9c37182c10396 0x102c18d82550d7e))))) (q (q (q (q (w 0x18ac4ce846f0146 0xa141d288228583 0x28c16089a909fe 0x2434171862b08de) (w 0xe42160c003133a 0xba440a81ff0eee 0xdc417186b70d82 0x102e5dc80028723)) (q (w 0x22a237ca730005 0x1b8c001447d81ba 0x6660cc83be890b 0x20f21c7c38f0145) (w 0xfe01f8041108e 0x18542968aad1819 0x40405543bf93ae 0x14642dd8469077e))) (q (q (w 0x182412a8aad1916 0x275c30a852d07fa 0x12e443e80c48157 0x2bb460640c583ca) (w 0x12bc39186b1018a 0xff420b882b0156 0x5ca055c9d70c2a 0xa1dfc0df0362)) (q (w 0x1cc3dd448f9442 0xa0b8c17102e6 0x163c2f641738332 0x124e22789848333) (w 0x72c051449d87ee 0xac642d82b08397 0x216042853f0c75 0x3c226ac1691639)))) (q (q (q (w 0x276c6cd4015802a 0x3c648680dd0d82 0x1b6c6e8816f02a5 0x54e59c815289af) (w 0x136620b80651189 0xea235c0a908d5 0xabc6a9403b8a3e 0x14c623a8a528a1f)) (q (w 0x28a229cc85b0d05 0x105c21e453f8a2a 0x151e0758d02887b 0x2c5a0fdc2f103f5) (w 0xe0c6f642f18a3e 0x104610c84108a93 0x1bd2156cb850559 0xdfc21243d387a6))) (q (q (w 0x98e35e8262884b 0x2221dfc56b077d 0x140469d40898a02 0xa8e35b82a28aff) (w 0xaf22c0c3770e91 0x1af41f042bd80c6 0x160e284868a87c3 0x1102263c50b098d)) (q (w 0x7a417644418c26 0xbb6297847683d3 0x23223bc101144d 0x13f4238408d8a16) (w 0xa26144829888e3 0x153a1d8cc390761 0x81c04e44fd983e 0x133e28084ce813b)))))) (q (q (q (q (q (w 0xcba152c6bd0549 0xde41cd432f8c16 0x6d603181b48737 0xa1dbc3b70005) (w 0xee400143b5876a 0xeee1dd80028773 0x28a001c3c10005 0x574051415b82b6)) (q (w 0x55e0ab80a282bb 0x28a079c0f30145 0xe5c05140f581ea 0xe7e1cf80a2872f) (w 0x28a1c5c38b0145 0x72405143938726 0x1f603e80a28393 0x28a0dcc1b90145))) (q (q (w 0xef405143c188f2 0x6ee0dd80a2877b 0x28a1d2c3a50145 0x604051417f82fe) (w 0x5860b381608147 0x612084c1670211 0x6ec049416788d6 0x8720c0c47f0166)) (q (w 0x249a0ddc4850a56 0x113459f446b8dde 0x20240a183b088f3 0x3e42f041438aee) (w 0x36fc61882510b32 0x1dcc3e48a0113da 0x1884031876d0eea 0x14045c280e5040e)))) (q (q (q (w 0x1640c48b1881f3 0x14ec0d641898a2a 0x3341f18b3c835b 0x14ae29286e91a32) (w 0x14be2ad83850049 0x29c22a7c50916d5 0x81c03f458f889e 0x81c5688cfa80ff)) (q (w 0xa60148b648b2f 0x28a23bc41908ed 0xdfc55545cd80fa 0x176e10680eb164e) (w 0x15b403a83e708c5 0x5ac14c40758cce 0x5ae4d089ad128e 0x1802231c5cf1779))) (q (q (w 0x272a146c28d0af2 0x154c278437b86f6 0x126a2b6c3d90836 0xee404942898512) (w 0xa8c4bf45798776 0xa8e4e588d51382 0x18c24d83e919fd 0x49a24dc6970d32)) (q (w 0x10dc0f681a3076e 0x441ec84ef09ee 0xede3f18bce8347 0x17b641288210eee) (w 0x6121dbc9df076d 0x9423245f595ae 0x24ba300c1031912 0xda2305c2e30666))))) (q (q (q (q (w 0x7620adc30102b6 0xca43ca82b30ea6 0x1ddc3c083f51516 0x2df415e87d1155e) (w 0x394251811907c2 0x319c53482d303b3 0x105c25180e50112 0x992159c50b0d6a)) (q (w 0x14b41fe84410b76 0x182c49782b31346 0x223c19f89130666 0x1bc431588d510ce) (w 0x18a44bf8261135e 0x18744e084170c12 0xdbc03342b38c26 0x18ac1a388d480cf))) (q (q (w 0x18ac19f88d4857b 0x2c44633845e86df 0x17c4d187130946 0x7c400e809b151e) (w 0x27043bc8a8b026a 0x27a44ec82e312fe 0x211c3bf873b0ef6 0x94220409b8232)) (q (w 0x1bc406e80e51346 0xdbc48982bd111e 0x1adc285809a87c3 0x20ac1378a508137) (w 0x12d420283de8883 0x10bc20c84ef08bf 0x244c1f0809b135e 0x924126892f06de)))) (q (q (q (w 0xaf444782b3046a 0x105c46a897f0de2 0x184c31586291382 0x244a159c6090c3a) (w 0x202c4fb8847067e 0x268c08682bd8122 0x1adc11a84410d02 0x105c124845f0832)) (q (w 0x9344978067111e 0xdbe4e082b30872 0xaf644786b70579 0xaf44d186f10201) (w 0x8d4159888f0232 0xf86451824d125e 0x244c01c80cd0135 0x884137844910b6))) (q (q (w 0x20ac1fe88af0882 0x223c08c82bd1346 0xdbc4d783e1068e 0x8d4124824d125e) (w 0x23544bf86410566 0x252201cc9c1082e 0xdc41bf837302b6 0x24bc26382e9074e)) (q (w 0x1ff448983330c16 0x22bc13281f10442 0x190441583fd068a 0x2df204dc50b082e) (w 0x1b0440587c905a6 0x268c199892f0232 0xacc447850b0136 0x190413089af0d6a)))))))) (q (q (q (q (q (q (w 0xd1c20b88d512fe 0xe646a89c10072 0x1d8204dc10703d9 0x179c67581e105b2) (w 0x16428f825503e2 0x56e20b83e30c5e 0x25f2110c51909a5 0x9366c789bf0c3e)) (q (w 0x1d2130c5bb0be1 0xbdc5f740758912 0xe3c0ab836884df 0x5bc16d8ad282af) (w 0xc0ab42bd8db6 0x5bc1498ad28007 0x26fa169c6d902af 0xbde1a182d98dda))) (q (q (w 0x8421a2c48f1251 0x84641f82cf046e 0x120c04981c9079d 0xe5c17981730006) (w 0xffc08085f48007 0x5ce0818601004a 0xbce1a186f1137d 0xbdc4e0839905a5)) (q (w 0xe6419d8ad285a7 0xbdc4e082f30a62 0xf0c10e42d385a6 0x26a217bc6d905e7) (w 0x148444484cf0f26 0x24346c7862905aa 0x12a44bd433b85a6 0x222427c851303a6)))) (q (q (q (w 0x203419d84c50d82 0x18c59282c113b2 0xbf4169890d0972 0x182401988ce8677) (w 0xb4c48686c5035a 0xcdc494863f0972 0x22465240338a76 0xda62378946835b)) (q (w 0xb4c48682bd06ea 0x15e410e436f86e2 0xdbc3788060871f 0xf8623a84c886df) (w 0x24341b7837314e9 0xd2c4df436f85a6 0x10e437882c08873 0xdbc46783351252))) (q (q (w 0xbdc2758ad30e4a 0x2fc2220c2d30916 0x2434325883b028e 0x4344bd834505a6) (w 0x214439b8047197a 0xaf42ad85530a22 0xdbc4df86db00c2 0x2b4c392810b133a)) (q (w 0x222424582f709d6 0x233c169890d0882 0x1ddc4f58344828f 0x51c3158091102a) (w 0x267422088890216 0x122c2758ad30e4a 0xbdc169890d00c6 0xb020a3c36f119e))))) (q (q (q (q (w 0xaf637882d31ba2 0xdbc15e83351251 0x1512220c8cf0872 0xba427c82f70daa) (w 0x18ac5c6836f05ca 0x2434220838d1286 0x51c21c88cf05a6 0x25c221cc4390de2)) (q (w 0x150c4bd8927149e 0x233c444899d0216 0x42e169890d05c6 0xe7c29a803312f5) (w 0x2e341b7810b1ba2 0x10e444482d3121a 0x233c0a389bf059a 0x42e19b89288067))) (q (q (w 0x20ea019c9bf0066 0x150c5cd897b047a 0x233c444864b01ca 0x1106169890d05c6) (w 0x25ec38485290c7d 0x243423e866b0ee6 0x2674240848985a6 0x24344448b8d0882)) (q (w 0x120646782cd05a6 0x18fc41d864b1339 0xb4c4868a4f1b46 0x12241cf44a9919e) (w 0x12a42208481133a 0xb4c4868b8d06de 0x26fc16684391112 0x42c01988cf028e)))) (q (q (q (w 0x8f423b4033937e 0xec28580b91352 0xb8c1608aa7057a 0x22240a38b8d06de) (w 0x18ac169890d0872 0x4f205cc8cf0066 0x2e41a2410b80c6 0x250c23e83888173)) (q (w 0xba440a82e50eee 0x267405c851d1c72 0x2224019862b0216 0xdbc0a38b8d0872) (w 0xb4c4868063119e 0xcc1a489be8067 0x42e07281ac8173 0x1e0038291039d))) (q (q (w 0x18617b815700c1 0xe7c1b8833b15a5 0x250c17b848b0526 0x4f605c8061071a) (w 0xce01983391252 0x74c01985b51339 0xce17b80610daa 0x3c209ec13d0689)) (q (w 0x24340318d8f0076 0xb9423c40f185a6 0x51e209876d13ee 0x51c4d484ad015d) (w 0xa4c169890d01e2 0x4f44ce83451286 0x122c05c80331112 0xbdc030838d073e)))))) (q (q (q (q (q (w 0x1122019c0b90de2 0x1b342d1406188d2 0x13d41de856c815f 0x6fc5d48a9108fe) (w 0x1db44d4810d13ee 0x233c63a866d1a02 0x21741a583491112 0x2704169890d06ee)) (q (w 0xf1419b89290066 0x2e610e899d074e 0x3c60de802508fd 0x11bc4a183c50172) (w 0x1bb44e040b9937e 0x1bbc05c813d8066 0x168205cc0331382 0x1640c48b8301a6))) (q (q (w 0xcc12e41478a22 0x6b61668c3682af 0x73e1da838b06cd 0x26a209ec13d137d) (w 0x107408681190556 0x1a3c135425d8c7e 0x34c63c800d0b7a 0x16428a81890a7e)) (q (w 0x25ec6d1834b1112 0x3ac2b988cf12c2 0x1c243ba8a010e76 0x2c944ef88210ee6) (w 0x2e401989c10706 0x36169890d1252 0x78c0c4c17b071d 0xe9c2a4400d801a)))) (q (q (q (w 0xaac2ff810d03da 0x1642a789a910ca 0x374467897b1a22 0x270402287750e76) (w 0x243401989290172 0x1db44fb825d05a6 0xd2c35c8889008a 0xb4c48680331382)) (q (w 0x2e649488cf0172 0xb6405c800d1339 0xd2424780331382 0xce08381d0801b) (w 0x360ab800d0279 0x2e60068da309b5 0x24ba09ec25908fd 0x36b41744157867a))) (q (q (w 0x18941f4851306ba 0x16c447425d840e 0x21c04f815e8527 0x21e38987f500ba) (w 0x1bdc2b180d71c19 0x31b400f80870b32 0x1ccc1368c990bbe 0x20443b189e914ee)) (q (w 0x1acc08b8815101a 0x189435a84ff0d82 0x17200fc65b0406 0x35405f40d78e2e) (w 0x45e17e815281ab 0x156c1f483cb12f9 0x251c1bb8b8f0b2e 0x340eb862108de))))) (w 0x268456789cb05c6 0xa641e2834b11a6 0x2a7 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711630906),(1,855786745684656156),(2,57728051781671),(3,465521676242143196477459046444),(4,14631403653),(5,118761215754336),(6,1867876),(8,14631403667),(9,14631403683),(10,1031441426146467993),(13,2231320102577810059113947012988934),(15,164713448857961106152589675848238232698886),(16,16711581748),(17,20771236185315939186819436293623324678),(18,121510329843740),(19,126033652970105136648265733),(20,990910129816936476),(22,34437948204259165061318805912681984205672243331078),(24,116561655931021),(25,1076448831896076384),(26,36574359835272035051053081),(28,76166901973243554691612712),(29,109959283679257),(30,2804112281281264459785),(31,170436516552711),(34,11363757329598631878681),(35,84628386437720248095547414),(36,9187437930890198024340),(37,36573732614440633812492313),(43,180759195041015678651917811721),(45,139098422247448),(46,9740205143287027277828),(47,9740205152083120300036),(48,71637415074307212777652360),(49,974901),(50,8449568162992670687328),(51,8449577170191120539750),(52,4828252907569507753503134519829415295063326724),(53,900803498022609028),(54,900812294652502148),(55,85841887288559785981747220),(58,128452095013248739093880861),(60,212522434562944746281378621978594027842483066687766532),(61,79724056453164),(62,79724055724060),(63,2535568626940742411780187251712041),(64,3122236371975499292792537209709832342381592580),(65,918813498284212269),(66,136904566841446),(67,533623898010600328759268636039325555957764),(68,103064136238452171058913286),(69,11363433064927097757716),(70,9334597489634476130329),(71,69288544831580892699687180014222254086),(72,13872496543862660702233),(73,11678236816),(76,37782178872765186451062813),(77,12752117862),(78,3457018417376734261557510067379293882184417284),(80,15168323635),(81,8117414157133414498332),(82,1121523864859893862),(85,9150616501980647727145),(86,102815276302364),(87,2494998847509509771397143298441222),(88,88520954478620),(89,120960775757920),(90,136904768675936),(92,125357748715625),(93,968391031363125350),(94,3791270979592454923379585587350416290236907524),(95,124824616366432827151122451),(96,11363757329598632009769),(97,120960977117331),(98,9150544425697932386424),(99,28683330122368432716989370272080975888956438888477),(105,84628054382817221684649992),(106,1022563257384606274704002695187),(107,14942186972073120833540),(108,3247009800328629886995),(113,7221379649562506678158899602989061),(116,7221379649562506696173298448048133),(118,30528771542542449228791813),(119,125908175700070),(120,1121513415941816348),(121,99515802738716),(122,117107988783132),(124,28226644314546736549827318389698120453508837720068),(125,115460868956262),(126,138554371514413),(128,119311307448416),(129,117110136283164),(131,16040452198),(132,7822104116319625445405),(133,27808503967441504933453830),(135,1139527813914001432),(139,76473708671099032711266400),(143,139102516584544),(145,8458014897930269614547881758629894),(146,1017922379182293094),(147,819742003801809042),(148,963870386017198229),(149,66498779211523657947078752),(150,9335083945472763830368),(155,2039860),(158,972865488764534812),(159,8449581680390569140357),(160,100067638714487),(161,231995117226369761868230131255459419791885194741547012),(163,209529736040482312624736018381740745536147629751271430),(167,22746983357706700900188310039587696647743373287448),(168,234970917024642749074449764047382063738605271225860102),(169,41875306781555467095005602728752111644),(171,1135044005563695158),(172,765079589112872284153543467028),(173,38053147464695183195453991360865312793),(174,120406926319644),(176,837756402512576541),(177,33249260523578037876727849),(179,66498631718650705507155996),(180,125905424130092),(181,614082944839155254758453551133),(182,693274532771876569179268227080),(183,16980222140),(184,25942836127355588952794822908137608699918113996806),(185,564565040150818895572272250908),(186,49351970876367079877995387930448117798),(187,1139541013154988077),(188,1139536613565079654),(189,118760745869408),(190,11364032074464669016093),(191,8117414157133414563868),(192,990910676955037724),(193,69218862436262611849871404),(194,8117414157133011845148),(195,120959769190496),(196,14497161312),(197,11400583292892121530416),(198,616558820895952932546464129047),(201,2535538911241274398373068421914649),(203,1396168114978594847),(204,1139527817471950892),(205,954862078995406869),(206,88521357598816),(207,89464237222574612355031048),(209,8781632082016107855968),(214,11400556236655512813576),(218,462835196744735681193451219504519966826502),(219,29015916919841163460083718),(220,10805829660),(221,103),(222,136903762026592),(223,136903762042976),(224,11678261344),(225,837725059920756765),(226,11363649242107526488089),(227,107603696131628227092611108),(228,10805714972),(229,95668316930076),(230,240186663971797407479105822745),(231,102816283967516),(232,95668317397088),(233,10805780576),(234,10805715040),(235,1135043460841013357),(236,88307401109078868989063345926040271514768525268238361),(238,767598994579615708725048229943),(239,68628616563011850228200275941207121955),(240,70126036357782601903415398),(241,136903761928288),(243,138550545686580),(244,973114566983057902891163631620),(245,402911105276613148568900767563098376765444),(246,1949886),(249,89464347821974261319671843),(251,124804368728166),(252,88859811120687601754103842),(253,124825317383255969222696995),(256,119860996178004),(258,3813588059840141518484952647327127910731726870),(261,139102515462172),(264,221502997016542753539468717822173406821814476235390980),(265,14622785894009440825189191781567373318),(267,7969952814327443791916),(268,125905155678252),(270,190),(271,968388282584137824),(272,76170886956408315099004973),(274,65289853477492267045396524),(275,125906229436460),(276,125905155432492),(278,810740302977589293),(279,139103523274797),(280,1121522214451314790),(281,6004217218868554824317546430570504),(284,819747498070695971),(287,11437247068318063779875),(288,136897586765883),(289,8707894637618642337836),(290,614083851607424051560550899808),(291,10847144912193109418018),(292,92919941062758),(293,96218610196582),(294,136354744303721),(295,96218475946086),(296,13134568224772870971428),(297,139103523217453),(300,121504357154844),(301,10920801280799883427865),(302,36573732668491526392160297),(303,75264081834659612935897184),(304,76170776262442421956411437),(305,31737512881189049751379993),(306,1031432078149599276),(311,1135006623913246844),(312,13423403111),(321,8707894651364685422636),(322,36573252940544623472123945),(323,96218744381484),(324,59157542396258736274244873745527635988),(325,9335119975916029411356),(326,8560307157736134328365),(327,102266259726381),(329,83571205996568),(332,12080578612),(333,309516143387771241327747211289),(334,119861130395734),(335,6936768498718703976492),(336,124259512238235),(337,41875712469367666014513712629421629485),(338,3813566278777713033836862957217107513436184582),(339,8707709976288884260908),(340,107598382910851808959569965),(341,118211795402848),(342,31133566480215799031472153),(344,65289853454959973378449540),(345,138546787590249),(346,13134644785965663854597),(347,1121517266984501344),(348,9150539907251877355541),(349,119311307055200),(351,30829600855720030204313616),(353,1139532216121688150),(355,12819325072),(356,121510733455388),(357,89464347776934416151158801),(360,8043735291421975847001),(362,114912724066400),(363,11879653420),(365,139103053766684),(366,99135754568056224639819793),(367,797232802831663149),(371,309517654655852341339250524189),(374,1121514518809747558),(375,14227767350),(376,84629271813875194875027476),(377,189),(380,881516071277998931781018525716),(381,12683935772),(382,139103053652064),(387,1814552551650929006536694997817559473934467972803221045252),(394,93093929478680465532755993),(398,9150616484392421597304),(400,1139456889307177005),(401,255046175757377596626382954532),(405,16980418604),(406,846786653429897556466059370521),(407,69290390808163368657252997578497646621),(422,29319661241958691689046045),(424,3726625148993790189613),(425,484579372508107800746192115956751504900102),(428,234973840362473506795293080311229455800009819852685316),(430,13872496525718638207017),(432,905319193217540233),(433,14456693229382109350876470473903882244),(434,37178453918299658996064292),(436,983098),(438,15385071002865149321257),(445,9298276008119836844077),(450,1032479775533247787902085439517),(453,12685107228),(455,144),(456,467977908693236217276134760489),(457,139100906020892),(458,12685058092),(459,12685058076),(461,3501383071578177821898116451357111458084290566),(462,13134563722822712401956),(463,16980090908),(464,139100905971756),(465,1031427680908894356),(466,139100904849436),(471,39216931961727911134310329555775561748),(472,5679312400108075778818017776025620),(473,119860458881048),(474,1564859),(475,127243427479589532511674404),(476,1564847),(477,1564831),(478,121509792972828),(479,85837312243827926678839308),(480,121510732496924),(482,10805313564),(488,89070240825411),(489,32039855012065095822385156),(490,35228598830789708346574142234926956589),(491,12544740816812287483957),(492,14631403719),(493,108312768168068),(494,109412279795844),(495,116009349562500),(496,1139531116677636192),(505,11953868503918762827780),(506,11953940561512800755716),(507,121510330736736),(508,26296424243129542303260697),(511,66498779274588898083373100),(514,1031448572972048517),(516,114912455172192),(517,1949883),(518,114852565098902884566278204),(520,8560320698775344799788),(521,11364221272378262659097),(522,179227241021511),(523,15369789542),(524,118210990497894),(525,14362935495),(526,11437445226701668032534),(527,114912723607648),(529,31133566426172603503026196),(530,11068393250537116868637),(531,121510599204960),(532,118210990055520),(533,119310501748832),(535,119311441666144),(537,8449599694789079015520),(538,125908175724707),(539,119311441272928),(541,9335083925671353172021),(542,1031434827734229094),(543,1067474071724490848),(546,8043699249428670226477),(547,1026904284970950680),(549,119311441764448),(550,63),(551,121510733455456),(553,120407396073604),(554,900808995714924616),(555,29017319088586640263872516),(556,13134550210374026240036),(557,9924807708507631837218),(558,7221280614359363798183568682098724),(559,69219342069648768820912290),(561,115459929432166),(562,66498890031614534005981228),(563,8449626707039047622765),(565,136902687563878),(567,187),(568,1032479775422504269218633162758),(570,139103053766752),(572,1396163716932059161),(573,990910679237263456),(575,120960775880800),(577,11879563308),(578,238),(581,16980090924),(583,183),(585,9298154425778942476384),(586,120960239009888),(587,114912656949345),(588,8006850814871858249825),(589,524922546185099921589197799497),(590,1135028616427438176),(591,120409074065540),(595,12544200349672429297683),(603,981896881436541108),(605,1693419988264329289),(606,138548733771828),(608,1393943591513905930966338069691375994540335124),(611,36573843357957120254689305),(613,11363577185613537189917),(616,139103052759068),(618,9187509997279993208876),(619,76473708639559541668511840),(620,589328677599179778157496287328),(625,4464566977782614499373),(626,462835528564917175901534564938796434063364),(627,13134644787066249257001),(628,139104127590444),(629,139104127393836),(630,119311173222599),(633,267413184328516435352175673356),(638,6896281737547621393248951015292948),(641,302088503152099492075334344726),(642,130307497500716),(647,1324114368425951271),(652,138554371571757),(656,990906280720932960),(657,940899717754669319516704211004),(661,2776742261427275804452364075887839200680378376),(662,1062975420436652134),(663,8458312038600022753794833166737449),(664,139102919237728),(665,9335174023512558084198),(666,2693463350283608498201),(667,6641512495602214141981),(668,8117540287061851127940),(671,12544200348022356516869),(672,29319144665570633075466265),(675,15385147555811403669533),(676,37781219506949420203843606),(679,84628017435285878737109000),(680,102266795630643),(683,299617156656046260526568996889),(686,21762362033678585266511876),(691,402911604447023141743598675672598952747031),(692,97867407704196),(699,163424709612943488351884935172),(700,1564816),(701,1463728159052103746),(703,309521886043731894736724926489),(704,4612172457768638652436),(705,250090184765695795595082702873),(706,51343216404663848929828644010869293062),(707,1765436344710070278),(708,7969952814326168584324),(709,1139541012483694636),(710,1769972933713297474),(711,986407079945338976),(712,1751958535203815490),(713,9150580424255361155100),(714,8449455562006669197356),(715,267426484283500700389649825833),(716,973128469113632278444939690020),(717,9298154428528259072029),(718,138549740183592),(719,1576312102422495262),(721,262470491963644309505084358662),(722,1139536611148349484),(723,93393098625440303915671572),(724,9335169524311379607596),(725,846776246687924268),(726,1067479020399124524),(728,51509978324425546537373823031492870148),(729,14610105065593773359110),(730,990909026748538976),(731,124825944788752548711850034),(732,2324550987356571828230),(733,138554371711021),(734,163424709428498568361369796612),(739,262473817026188621641226010630),(740,16980344876),(741,614075690398775837049522159660),(742,66497856775236931906011164),(743,15235047526),(745,8707894634869057962028),(746,1067469672066744364),(749,250093207523047754730945486877),(750,940942028866975639644047638564),(752,30529029805961730265759748),(753,262470491963644302907209203716),(758,115154169283443240764612644),(763,421969742433686649593598532539770254524420),(764,262470491963644311155090112518),(765,31133566412661804620914708),(766,1044959371652808806),(767,131407277514854),(769,1071980969417031782),(770,128108474212454),(771,136904835670118),(775,3969674219586419081429885365080316408299126790),(779,9335119974267701608492),(781,1135006066237988909),(787,3311830821111945569534510211553012371570237446),(792,136904835899494),(793,128106594902118),(794,128108473950310),(796,120960775995488),(799,136903493492838),(801,110511187435616),(802,32644797613770723155132457),(804,12544200349122673844244),(807,120960775356449),(821,29319144589005041095122969),(822,1764780103460438099277397503451142),(823,37782658488106155097038873),(826,125908175773859),(829,8338730052221281853479),(830,6288121449622525017922019638304821),(834,1031442525658071142),(835,309511609325629358112036331545),(842,139104060350560),(851,8449568155845845475372),(852,15938536383717355175986),(855,163421989087109479419942584324),(860,136904768659552),(865,12544222867120810532893),(880,71335072925418967153025068),(885,28412966877251568434323481),(889,14351864145614343290884),(891,14499438098204019703812),(892,107601777399995598174437412),(898,240186664894134611164583370772),(899,765084727195193116863389728804),(900,3481897),(901,3514653),(902,3547417),(906,3252489),(908,14315015690164528848900),(912,126033542186047456325828627),(914,139102919499964),(915,14228562004),(916,127242468005662085500534803),(917,3763523139640452431888),(920,3481959),(921,3481969),(925,3514649),(927,3219739),(929,968384432145981542),(933,6308067097520485065691612328435732),(935,3514697),(936,257522055577684927996519170056),(939,1328587180855132166),(945,3547433),(949,3481901),(951,1967574486820059665611604044750868),(955,3547445),(956,2393542227302386202213211216969736),(961,3383611),(962,3416379),(965,118757994004561),(967,139102919295072),(968,8375812720143709413478),(971,3219781),(972,3252549),(975,8154447287659701805158),(980,3514711),(983,616563358389612630462206115942),(984,968389382095683686),(985,138554371768539),(986,139104060285024),(989,2150123604822501335320604474130436),(991,84628386424220445135052825),(992,3449173),(994,995414278663307360),(996,3383639),(998,118761014427744),(1003,1031440325292630162),(1005,3514721),(1006,119860459126838),(1009,3449189),(1013,3383655),(1015,1116981777828708472),(1022,1134996176338190460),(1023,12617996332616766644249),(1026,837725059920863261),(1027,12101501001654193168409),(1028,1396149973036736534),(1035,990909029164671124),(1039,1026913082406707240),(1045,1031441426146426982),(1051,1062975417483550822),(1053,136903627710566),(1056,309517654655852345188011122733),(1059,1396146124611698710),(1060,484611276759048336351303370976077159931940),(1062,11363460090922572947476),(1063,14647012061241271173124),(1064,126033911292098154500366356),(1065,89464348029135995418124293),(1067,299608088568588428247082311721),(1068,990910129817288800),(1069,117112149655684),(1071,1062975419631042662),(1072,1062975419899781222),(1074,118211795796064),(1078,70126036357782601903390822),(1093,1062975417483559014),(1111,8560320698775009304709),(1123,119860459012136),(1126,1139531116207931488),(1138,118757994004573),(1142,240186664894157129163659837469),(1144,623990696393527666154492207129),(1151,2287666511357753344020),(1153,1017934476763349170),(1154,119860459110452),(1167,1139547059998621792),(1171,136902687375456),(1177,136904768659609),(1178,69218936178212807294337126),(1179,881516070503235680685217390612),(1181,7221379650771543236786418746949652),(1183,1139531116745236676),(1187,12483231802),(1190,50175956077717259765219395),(1197,990910129816895584),(1218,138553096503420),(1223,136354073247864),(1227,89464348029142592689324040),(1237,1032479775680835256241600561188),(1251,1139547059462307960),(1260,3416373),(1261,3088693),(1263,3449141),(1264,16980476085),(1268,3416405),(1269,1387141674270367764),(1270,3481957),(1271,1062977070777794662),(1273,14647012050793696116740),(1275,3383607),(1276,124259512311955),(1280,3514709),(1281,37782916774040687840886804),(1283,11363649245956354228265),(1288,11363757354887399489581),(1294,990910679572750483),(1298,302086991478316143573624832025),(1301,9150544416351278243960),(1303,9335119974268909715500),(1304,1071982616738316390),(1305,124259109585043),(1307,1031433177661751398),(1308,267425577441638605167442239513),(1313,8560320693827207323812),(1316,217896187293811511616619069460),(1317,14631403698),(1321,16980345013),(1325,4464580490782332067860),(1328,84628054247696038992486420),(1329,114852565098906732856778781),(1331,12544177830023884120084),(1334,84628054184644544429211665),(1339,3416421),(1342,124824727087445609443172371),(1344,1396149973036736550),(1349,1387138925356941332),(1354,8707908163813708046537),(1356,1121524407165583400),(1366,9335169524312118607992),(1373,9335034389382376636596),(1376,11363649245956488470569),(1380,1535757713060167700),(1382,2535603290470436162648534027829268),(1383,9150611980239077974053),(1386,126033652970117782307250201),(1387,125357748953229),(1388,139102919499930),(1391,13134644787066249322537),(1394,616563358463453651052084396134),(1398,1139531116543770772),(1400,11363577188362316185625),(1407,1031432078150107238),(1410,1387141124380270633),(1412,10920940890739064381445),(1413,11437512782895236112425),(1416,102761941677051505598177305),(1426,11363577188362450542621),(1428,102762421346442267177951261),(1430,1387141124380139545),(1436,139103053717600),(1439,11437373172956055093273),(1440,126033911292098154030465044),(1441,11363649243207575085076),(1443,11363757329598632009764),(1446,1139538264443166822),(1447,954846687443263509),(1450,9150616484391481917560),(1453,119860459274312),(1455,10920927384338698674184),(1456,240186059508878591315727818760),(1457,227807566732857313112256561172),(1468,13208364209366676987945),(1469,3394597273063037247507),(1474,3726625148993387438105),(1477,11363464595622852927529),(1479,309517654655852345188011122724),(1485,257507548283359593711190442004),(1487,36573732681995178113146921),(1489,900812292571865128),(1490,1387177408666705956),(1492,11437445230550093045801),(1503,13872496543862459277337),(1504,8412471985915394564120),(1510,495231025565569714135125794841),(1514,11363577187812694728733),(1515,16980345019),(1519,11400502217102437416980),(1522,29319661241962540315353113),(1526,2695449),(1533,12138353934861957496840),(1535,9335119980317432512564),(1536,12544200349672429264915),(1538,742796666782169733297973993489),(1542,138555109081185),(1543,84628386437713650757304337),(1544,25691703047370651400871958),(1545,26297272802366881110859801),(1546,2048741264040418498981349084528648),(1553,12544222866021097381913),(1554,4353823461293957480455),(1556,13134568225872583958569),(1558,30528955996465789566951449),(1559,1603350193733672996),(1560,13134568225872584024105),(1567,777463219122592087540249108499),(1568,257522056795314166893839196185),(1572,12544222869320035377172),(1573,1603340298196131876),(1574,7822230220408129495172),(1575,16644497528),(1576,16643981366),(1577,138552692973652),(1579,1139547059998621724),(1581,250093207596888775321025060889),(1585,1860053724232704050),(1590,13134568226422339739683),(1594,11363577188362718978073),(1596,84628054184644544429195281),(1597,11437512782895235981337),(1599,89464348029139843910148101),(1605,9150652539580336504876),(1610,121510330073116),(1611,13134568228071808999492),(1612,13134563722822712401961),(1614,124259512262803),(1616,9150616477794412150904),(1619,1116992225403764856),(1630,84628386370166254490329113),(1631,10920801279150615986201),(1634,463926290647719977),(1636,84628054184646193965113349),(1638,76472970796833586428920008),(1642,138555176222774),(1643,93096586390804076559630356),(1644,207996898847158477818741964804),(1646,703177750153868048357413519365),(1647,136903627808966),(1649,1603406818917769252),(1652,990910679572963476),(1658,102262634897459),(1661,107598382910851808959569961),(1664,25691961333322227715874838),(1672,1049464070926041191),(1679,37782658375505168960921608),(1685,139104060399829),(1690,13134644787616005259300),(1692,1603340847951945795),(1703,981896881436475563),(1719,3800421132487614603289),(1723,139102248345788),(1728,37782658519623655907237908),(1733,64987511328610068534067346),(1734,8449599694786998206597),(1739,1032473428561955796012945842181),(1742,130307430383661),(1745,125357748199465),(1748,16980476091),(1751,309515537891785217990958850073),(1755,11437373172956055117849),(1757,74959525675627517491986504),(1758,10921017453581997228040),(1759,12544348970109601751060),(1762,564565343267803087557919940633),(1766,15827702745755375796232),(1768,139102516641888),(1769,125908712857797),(1772,9150544426797242687608),(1775,1139547059999383672),(1783,9335011880180466909224),(1795,703179261901438377002587602964),(1797,1333121018059104294),(1804,8707894651365021622436),(1806,1139547061006016632),(1809,299612924271866886763781062681),(1813,1121517267924459716),(1816,732894054970293563059209576484),(1817,886454532660837893746031140900),(1821,84628386433234242399084569),(1822,1387164214527172653),(1828,13577880057941779415088),(1831,463926290916220973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c1f482b710fd 0x251c1208b8f0b2e 0x220c310865708de 0x21c45e0888f111a) (w 0x3414c82e302a6 0xd044464153878a 0x24b2120c34302bf 0x21da15bc34b066a)) (q (w 0x54c15b888d066e 0x276456041538482 0x36dc609877b1192 0x394612866c857b) (w 0x36bc46442c180c6 0xf3c16282c112ea 0x346e282bd074e 0x4442f142bd86ee))) (q (q (w 0x31b462584bf0762 0x165c5858c7b056a 0x1cec4f682070c42 0x21542b0857113ee) (w 0x1dd43b988cb12b2 0x31d416085810eda 0xddc171806301ca 0x239403f42c18cae)) (q (w 0x78c16cc62105a7 0xaf416089a11192 0xbec237894706ee 0x3432b8299078a) (w 0x24ec1f4897c857b 0x27b423f84f9037e 0x1dd43b9855b1402 0xddc0728c750b02)))) (q (q (q (w 0x23240df82d28583 0x3405c82c11342 0x10bc0c441bf86ee 0x195c15e81bf0313) (w 0x11bc4a38299001a 0x2c2c1d841bf878a 0x1cec08c850118f6 0x1db43ba89af13ee)) (q (w 0x3944bf8b431076 0x272c4d182ad11e2 0x11bc4a381bf11aa 0x54c006829900c6) (w 0x1e943c58430837f 0x152c02c83e908e2 0x1404431812f12fa 0xa15ec621135a))) (q (q (w 0x1ea41524003876a 0x28943bf874b0b8a 0x4642818501167e 0x259c210844d0946) (w 0x344d682bd10c6 0x8a15ec8d3078a 0x2c23f84870ab6 0x1b400b85b08017)) (q (w 0x126c04780b70ef6 0x195c097855b084e 0x8e04a85150c42 0xc5c0b287b3054d) (w 0x8c0c285cd01e6 0xeec2bc848300fa 0xbec1e2800d074e 0x2c10e80030e4e))))) (q (q (q (q (w 0x218c4b383c512fa 0x1c9c001894705d6 0x234c00689cb02a6 0xaf40c481bf0686) (w 0xc4a382eb0d92 0x6fc1a187271396 0x2f3445d400382a6 0x234c5c2897c8017)) (q (w 0x2682011c00b066e 0x2492036c923066e 0xfc441d808f81f2 0xddc2b885970c8a) (w 0x251c2a88ba51406 0x11bc32b82070c42 0xcdc45d883d1232 0x314414c802301ca))) (q (q (w 0x340a9800300da 0x1b666a89ca8047 0x3ce1a183311259 0xe001806d0046) (w 0x16d2011c3c501e1 0x8c1a78025078a 0x123c1e282fb02e6 0xfa42cb40038006)) (q (w 0x21c4441887f0047 0xe0405c834b05c6 0x54e00686650532 0x27b42cc8c99010d) (w 0x158468f83f10ff6 0x33142cb83b70ee6 0x2e2c223807f059a 0xd2c438887b1106)))) (q (q (q (w 0xe0433281530842 0xa64171800d041a 0x54c1a5829282a7 0x1c6427941538006) (w 0xfc446185910596 0x1c24072866f0ac2 0x210422c839d0552 0x1dcc4f686650702)) (q (w 0x25d20b2c20d1422 0x2e40b288c9197e 0x1dcc4f68ce30e12 0x34332820d1422) (w 0x8ec25f814282cb 0x21041548c6d0596 0x8343108e0b1612 0x1db44fb86650702))) (q (q (w 0x27b438487750e76 0x3941718a110ee6 0xe740cb84fc8287 0x20ec23c88ca82e7) (w 0x1db44fb8143038e 0x28443b989ed19c6 0xc332820d05c6 0x115c7244143801a)) (q (w 0x181c15482cb1092 0x191431082cd1612 0x59421081431192 0x1dcc38489ed0e66) (w 0x8341c086651422 0x54c171800d0006 0x78c09e41438532 0x50c46a88f112fe)))))) (q (q (q (q (q (w 0x4f614c83c502a6 0x344be8da30045 0x15842cc80868047 0xad403f839d1a3e) (w 0x19141068621059a 0x27b417183810cca 0x259c06087730e66 0x3940b9407f8842)) (q (w 0x1fc13185010dd6 0x8c0c489ad0946 0x1dcc4fb8a0113da 0xe04332876d0eea) (w 0x234c4e589a10182 0xa6410682e3027a 0x9b2011c003001a 0x368c02c8627059a))) (q (q (w 0x80c431896712fa 0x1fe00689cb0cca 0x280415284fd0ffd 0x1f9c3e481fb0b6e) (w 0x140425186bd0fbe 0x26ac3e5408785d6 0x4f628084c3054a 0x1ce42d187090595)) (q (w 0x4f456683b10ac2 0xe742ef8c6d07de 0x64c1d483ab010e 0x11bc4a3837b0d92) (w 0x218c4b38621198a 0x4644e586650406 0x1c9c4d685010946 0x223403f84210312)))) (q (q (q (w 0x1c9c1a188d30682 0x8e001800d0046 0x165c4a382e1039d 0x1c5402e83e906a2) (w 0x6413b80770e3a 0x1da414b8295012e 0x347c1db8365081a 0x19941c0820d0bda)) (q (w 0x55c1494019859a 0x220c19e892280bb 0x21c419e88ba80ff 0x21c3108018810f) (w 0xc006805d00fe 0x1be200cc2990046 0x199410681650d4a 0xad4047405d801a))) (q (q (w 0x17419b883d1076 0x208467184e70bba 0x2bc43b989df13da 0x3410683810cca) (w 0x64011800319aa 0xcdc49140198532 0x22ea00cc0230032 0x660118019066e)) (q (w 0x177453383f101f1 0x28044f68821135a 0x1dd43b989df0312 0xae45c28af112fa) (w 0xe043328335111a 0x218c4e589a1125a 0x83400c88d312ce 0x8c001800d0532))))) (q (q (q (q (w 0x1761a1892c8033 0x6601180f30031 0x2232011c3c501e2 0xd3a03fc0250b6a) (w 0xf1418d807f025e 0x213c1f9859680ff 0x118403b871d0f32 0x14c02c804f052e)) (q (w 0x21041db8d1f0ed2 0xe041068621059a 0x24b419a888d0cca 0x259c43189cb00fe) (w 0x3414c802311a6 0x8e00c84b90006 0x205c35581e10631 0x191c20d8ad709ba))) (q (q (w 0xc6401b808280ff 0x33a426f840905aa 0x1fa01bc10108f6 0x223401b897d0536) (w 0xd0c46989cb125a 0xcc41a0895b030a 0x9401183970206 0x341e280030032)) (q (w 0x30bc1a5814e8007 0x1dcc4f682070cae 0xc6c00683831582 0x14c68f40198532) (w 0x2c2c63d85870bf2 0x11bc2b289470b1a 0x2e3c69c8c4b08b2 0x81c03186210cae)))) (q (q (q (w 0x27dc01f877313da 0xc6c1c18ac10eda 0xa6400680190047 0xde2c083688033) (w 0x232440f857301d6 0xb9a00cc2990032 0x14e10386210cae 0x22ea03fc29905de)) (q (w 0x3400c807f091e 0x1fe1a5888e8033 0x26bc25185010b09 0x11bc4bf89471076) (w 0x2d0c03f82ad170a 0x3ac43388d5001a 0x123c497407f8006 0x644d1807f0107))) (q (q (w 0x661a182990006 0x234c00680530531 0xbe40c4897c80a7 0x20843e087e3135a) (w 0x37c2b9857f0da6 0x75c364837d1342 0x57c006846f128e 0x644e589a100a6)) (q (w 0x8ec1d640198006 0x23fc423814d0322 0x163408d80bf0f1a 0x1a8c2f08885019a) (w 0x38ac26f8c4b07da 0x27dc4f6887f0df2 0x15942ba863f07c6 0x165c3b687730ab6))))))) (q (q (q (q (q (q (w 0x2b0432b8b8f0c8a 0x20a44388bc105c6 0xcdc1a5887710f6 0x3435c8609037a) (w 0x14e1a182990706 0xa6402980230019 0x53405f40238686 0x21642e389250226)) (q (w 0x156c2b2891d128e 0x1a94351863f08de 0x2b7c3838c6d07c6 0x195c69a82511896) (w 0x27b435c86090046 0x1db44fb803f0ee6 0xe0c00682070622 0xd0c14c805301ba))) (q (q (w 0xdc14c4023866e 0x183c25585b6806f 0x153c1d480550b46 0x27dc63d82e31b6e) (w 0x4ac23f407f80c6 0x1fc10940878556 0x211c6db80dd0a12 0x1aa203fc9f70232)) (q (w 0xf4c66c86c70956 0x71c11c85d7041e 0x211c03f8a990b82 0x15d404388cb0232) (w 0xd2c25c855b0aca 0x18c35c8609037a 0x207c41888bf0706 0x1db44fb877705c6)))) (q (q (q (w 0x1dcc4f687750e76 0xcdc01188bb008a 0xd0c14c800300a6 0x207c01b800d0032) (w 0xc02980dd0046 0x8e00c83430532 0x31c2b380bf0b79 0x2c2c4cb82cf0f76)) (q (w 0x96c1f6837518f6 0x25fc4a3805907ce 0x1a74351863f08de 0x9446188cfb18da) (w 0xb8c4b5886700c6 0x1c243b6878313ee 0x2d0c3b989ed1896 0xa4c06e8337125e))) (q (q (w 0x1ae430482070696 0x68a01bc3430532 0x21c2a685ff07ee 0x26bc2fc8865095a) (w 0x34444bf858304b6 0x1c244b58867037a 0x81c3b989ed1896 0xdc32c86b90c12)) (q (w 0x27dc237894718f6 0xa4c06e8b430eda 0x3446a80030696 0x24bc1a1829900c6) (w 0x14e00c83370046 0x14c31f8e3102c5 0xdc237894706ea 0x2d0c3b98709040e))))) (q (q (q (q (w 0xa4c06e8337125e 0xd0c14c80030696 0x3401188d50032 0x14d431f897e806f) (w 0x27b401b865b1852 0x24bc06e8b430ee6 0xa6401188d50526 0x341a583370686)) (q (w 0xb62011c0190006 0x341c1888d03a6 0x75c120829911a6 0x272c00c888d0576) (w 0x8c62880030046 0x14e182834e806f 0x8c01b812f0636 0x31c1d585a280ff))) (q (q (w 0x14240b6408f85d6 0x21a04bc1190a9e 0x25c4d680bf8896 0x1c3441086d30ab6) (w 0xc6c09787e90fc6 0xc7c067872881e3 0x2c2c13480c706b2 0x20843bd875d0f06)) (q (w 0xbac36989ab1036 0x1a8c34b86c906fa 0x1cdc2a740f38f76 0x3344d681110e42) (w 0x15941ff88590b8e 0x1a8c3dd80f30ab6 0x312c1f183e707da 0x218c4b38d3504a2)))) (q (q (q (w 0x1884636805905d6 0x29b406785f681e7 0x46435e854f0a12 0x1c3440d89f700b2) (w 0x113c4c740cf904a 0x3e6225808707ee 0x1ab42e78dd90631 0x27dc19482350bfa)) (q (w 0x33c36980970e6a 0x3cc0f882090836 0x25f4323805901e2 0xe54469800d12ce) (w 0x251c364837d05d6 0x26b435e811908de 0x33e097831b01f2 0xc5c0f782870c71))) (q (q (w 0x156c3c884650a72 0x208419486d3046a 0xe543ef87e313ee 0x251c364837d05d6) (w 0x26b435e811908de 0x329c097831b01f2 0xf3c0d2848281e3 0xa1c1ad81c10292)) (q (w 0x376409481ef04ee 0xf8c2df82170632 0x251c3648d3504a2 0x3ce1ca862108de) (w 0x6bc13b8c3f0bed 0x376409981f703de 0x95c18c80cd01ee 0x8d407981f10412)))))) (q (q (q (q (q (w 0x1c3459f8329074e 0x206c41289f70f06 0xdf4175839512ce 0x46423789470d92) (w 0xc6c07c89ad0d7a 0x3ce0788ca7025e 0x27dc3e48c7b0409 0x17e2081c6bd0232)) (q (w 0x1d6c0998c7f0352 0x13c20a81030e6a 0x1a8c2c683d30f3a 0x188469a82511896) (w 0x336464b404f8232 0xd6a081c14d0f76 0x27dc3c183290cf6 0x193c099411385d6))) (q (q (w 0x1af408c832904ae 0x7bc12786388253 0x1dec3c2835b04ee 0x40c08987350252) (w 0x33418b804f0412 0x15d43c884650a72 0x3cc369855b0aca 0x89465380f118da)) (q (w 0x1af406784210202 0x12e407c89ad0232 0xc6c097886312ce 0x1b241be82eb072a) (w 0x34310846f128e 0x21944d6404f91a6 0x33e4be82711ade 0x43408c82ab1359)))) (q (q (q (w 0x404197877a81e3 0x1aec11e80cf0652 0xbac469800d009e 0x75c078846f128e) (w 0x64001807f0532 0x13e01b80231396 0x16412d81f904d1 0x214c0fc8c7e80ff)) (q (w 0x16343aa807f07a6 0x27b467d8c6d1896 0x15942ba87730e12 0xe0c06e8b8f0622) (w 0x18844b38299159e 0x1fe61888d3001a 0xc443b989ed001a 0x2b3c14c838301ba))) (q (q (w 0x75c469892d0662 0x12e40018037009e 0x13e01189cb0032 0x1d841c2873b012d) (w 0x67a04bc0590eba 0x368c02c8097059a 0x3e44d6800d12fa 0x2cfa04bc12f0636)) (q (w 0x33e1d383b519ea 0x10243bd852f08f5 0x4042bc80cf03aa 0x3e44d68621043a) (w 0x3404b812f0636 0x27b403f409791a6 0x12e414c83150ee6 0x25c006866511a6))))) (q (q (q (q (w 0x644e5804f006e 0x24b419880230006 0x272c0278037012e 0xe00180190046) (w 0x1f40c281450301 0xf142bc83b90033 0x1bb4001402385f6 0x87412c8022806f)) (q (w 0x9740bd897e8047 0x1bc05b404f89f2 0x10241b080e70a42 0x46c4bf8307036e) (w 0xaac4d78507023a 0x8dc086804f1346 0x1c245858a811012 0x1dcc5cf89f70e16))) (q (q (w 0x2541ba876d0eea 0xee44a4817d0906 0xe9c1da83bb0af2 0x18944b588670d6e) (w 0xd04489820703a6 0x127423f404f8526 0x268c03fc2bb00df 0x8c027821c812f)) (q (w 0x3401b88d50526 0xa8c04b40238006 0x1afc32d8259030e 0x13e006800303a6) (w 0xd5421282810735 0xedc1b287870ed2 0x166a04bc65b0406 0x26bc3cf80e78f8a)))) (q (q (q (w 0xa8c00f842b030e 0x25ac43386bf1346 0xb34149804f03a6 0x340118cc50cb6) (w 0x1fc001803711aa 0x7e01b829303a6 0x7e00f80370105 0x8e27c817b0075)) (q (w 0x13e1e78395069d 0x1fe08682ab1345 0x16c4193820901c6 0x26bc4fb89e914ee) (w 0x1b04263880b101a 0x252404a802305d6 0x25ac1d383b50af2 0x24bc10e86b70c4a))) (q (q (w 0xc01b88d5001a 0xf3a001c48f003e 0x223200fc3c50716 0xc1a48037868e) (w 0x103415781508107 0x208419283551b7e 0x4543bd87831402 0x3643b6877513be)) (q (w 0xfa463a8d0115aa 0x259c4d082b90a2a 0x4bc17586c910c6 0x2ca06cc37700c6) (w 0x25f406c844b004a 0x31a06cc0950312 0x36040ed82af0ca6 0xc941aa8a63081a)))))))) (q (q (q (q (q (q (q (w 0x27dc3c188210ae6 0x3c43b689df1342 0x36406e8549008a 0xcfc14c806306ee) (w 0x314417586c912ce 0x5fa06cc9470692 0x3341ab80250292 0x304c47f87851342)) (q (w 0xa643bd837707f2 0xe9c19f83c3019e 0xbac364857903aa 0x314408c83b5128e) (w 0x143c0a5875681c7 0x3ce1aa835704f2 0x20c06c80e31359 0xd241d383b50af2))) (q (q (w 0x20e10e8003001a 0x21e22583f7010d 0x163c06181610ab1 0xa9a061c44f095e) (w 0x2dc1de82730ce2 0x20a06cc07d092a 0x201447d40838dda 0x40e1a489ca81c7)) (q (w 0x27a419381b500fd 0x205440689f70eee 0x1024360897f1016 0x131c4d780d90046) (w 0x1adc4b588670c3a 0xd1c447800d0206 0xc19f891305c6 0xf242bc83a70106)))) (q (q (q (w 0x77203fc3c70786 0x25fc4fb8409043e 0x223c71e804b0eda 0x10a44bf404b9292) (w 0xfe440689af177e 0x1fc209837513b2 0x15e41e489490096 0x40c35b83a7076a)) (q (w 0x223c19f8913001a 0x8740418003068e 0xe2478083125e 0xf0c1da878f1575) (w 0xd0c2d489e08097 0x8ba025c04b0a62 0x12e001804b0786 0x3203fc91f14a5))) (q (q (w 0x1afc26b40838c3a 0x10dc3e684b681b3 0xf241da80d907c2 0xc02580830786) (w 0x35dc6ce40d98682 0xf7c6c54113892a 0xf6416180090022 0x37c52d8d9d0b16)) (q (w 0x1c9c0b7855b09a2 0xd3c29889e114a6 0x1afc04180d900b6 0xeec1e18dd10096) (w 0x5dc6d4404b8006 0x12e025821c8107 0x234c14c853512f9 0x12e247804a81b3))))) (q (q (q (q (w 0x45605982450929 0xa64496810b1341 0x45a08ec863135a 0x16c2ad811d0c3a) (w 0x374419f83490666 0xf2408a83470916 0x37441a383490af2 0x241208ac21d0916)) (q (w 0x1b0440a8777165a 0x247c30e8141011a 0x134423a82fd0386 0xccc1a4833f04aa) (w 0x8741da834700b6 0x17346268184811b 0x25f40ac8bd4822f 0x4a614c892d1342))) (q (q (w 0x27a453b8b2d0511 0x1b0440a880d0eee 0x70c0cd81290282 0x2a41268007022e) (w 0x125432684f9085e 0xf2404686dd0166 0xed41dd85790772 0x122c6e88115043a)) (q (w 0xd2419f8255001a 0x12c1a3805b0666 0x138c482408d8006 0x70c1bc891f0046) (w 0x34268847505fa 0xd1c02d834904aa 0x12c19f8003011a 0x1b72011c579076a)))) (q (q (q (w 0x2341e480230226 0xe179821d0006 0x8e1d08343138d 0xe9436c828b0db5) (w 0x16e0cc8dee8097 0x292a046c4b30f61 0x16ba059caed102e 0x1f5402f859f013e)) (q (w 0xd2c496409f8e26 0xd1c1a588d28227 0x4a61a589ca822b 0x234a095c6f10005) (w 0x1bc460641338686 0x11bc7278946827b 0x8ba0a1c00d0532 0x4ac0a1414b873e))) (q (q (w 0x37c25380bc8287 0x7a42c340bd8ad6 0xcfc099414d8b72 0xcc4662805c8267) (w 0x1bc400681430266 0x3cc540405d8006 0xedc3b6878713ee 0xdfc106830906ca)) (q (w 0x164c36d414385ca 0x1bdc11f8154829f 0x1c404f855d0e7e 0x2dec0768a611892) (w 0x176c1df8e0716c2 0x3740d8856b0a22 0xdfc10681cd05c6 0x1c2c39d876d13ee)))))) (q (q (q (q (q (w 0x7143ba87db1402 0x50c05d824c80e3 0x15e41938095021a 0x196c031805d074e) (w 0x26b410e82e3001a 0x218c03889a1039a 0x1db44fb800312ce 0x45444680dd061e)) (q (w 0x52c1bf800d041a 0x27e14c8c5105c6 0x251c041c38d0105 0x102c4a3409f813e) (w 0x17142ad85ff02e2 0x333436280751896 0x12b446180b90df2 0x232441d852519be))) (q (q (w 0x1c438589ed1196 0x22ec3ba8773039a 0x196c1068337038a 0x20c445f837f001a) (w 0x21c406e80030362 0x52c04f805d0692 0xa038c299022a 0x27e4e580758dde)) (q (w 0xc2ce834900e2 0x1b3c0a7407180e2 0x2ee58485b08173 0x27e1a5814b013d) (w 0xf403b8c7b08b5 0x382c58482cb04f2 0xa5c14a845d0466 0x27dc38489ed03be)))) (q (q (q (w 0xedc3b687730ed2 0x834031888f1c7a 0xb3432d837304aa 0x52c04f86ef0c42) (w 0xc02e829900e2 0x25a01ec369001a 0xedc3b48c05089a 0x8341bf862105c6)) (q (w 0x123406b40778cb6 0x19e412386930eb2 0x1c240f68e0b16be 0x25c03b8773074e) (w 0x5f4172827d04f2 0xa54039808301c6 0x1fec3b48c05052e 0xdfc1068003076e))) (q (q (w 0x218c4b38299007a 0x17431082cd0cb6 0x27e0978071001a 0x38c1e9855f02e1) (w 0x326435180831846 0x2c2463682510552 0x280438489ed084a 0x1dd43b987470ed2)) (q (w 0x19ac06e8315076e 0x188404f888d0362 0x3410680030cb6 0xa6401e837f00e2) (w 0x210204fc86312ce 0x34332837f0c42 0x27c4e580030ade 0x27e01e80710532))))) (q (q (q (q (w 0x6543aa80d50ded 0x25c3dd82bf048e 0x94402086a300ee 0x318c38489ed1c16) (w 0xa0413c876d0ee6 0x38c0be82e504fa 0xa5c14a80730106 0xd943b48425180a)) (q (w 0x196c1668621076e 0x34106806300ba 0xa6401e837f00e2 0x326428880bc8083) (w 0x28044f689a318da 0x25fc3ba87730c7e 0xa5c33581c500e6 0x219c4b5888f084a))) (q (q (w 0x8341db86ef0ed2 0x1884166865b06fe 0xf404f80410696 0xc006829900e2) (w 0x272a01ec12b00ba 0x1bbc01e834304a6 0xf600186f10006 0x12c36d834918ad)) (q (w 0x40c46a404185f6 0x10601e804100bb 0x1c617d8c570db5 0xc8c3bd868906d9) (w 0x19e40f683a71752 0x1fb2039c2e3040e 0x1cc5bc801b0246 0xadc4b388631342)))) (q (q (q (w 0xc006812f0696 0xecc15682008037 0x1c416d83370c2e 0xbec36c816f0db6) (w 0x6e006803d0036 0x1ce01e834b00e1 0x31ec6078c4906a5 0x28044f689471616)) (q (w 0x1dcc23789f70e76 0x18c5a1876d0eea 0xa644318967040e 0x3144310888d0a22) (w 0x1de14c89a10572 0xf7c22a82ed0539 0x440048c5b170a 0x185c1d982010b16))) (q (q (w 0xcdc27586db05b6 0x6c03980770db2 0xf417d8003001a 0x20ec4d7401b8532) (w 0xab462d897f00e7 0x1b41a5888f170a 0x10400d89cb1346 0x1bc4001800d0532)) (q (w 0x3a404e401b8006 0x27dc500870913da 0x1db43ba87730086 0x18445a184230bf6) (w 0x2682020c56b01d6 0xadc02080438696 0x4540978003001a 0x31c0d580ae8083))))))) (q (q (q (q (q (q (w 0x4341ba894d00f2 0x25411a82370476 0x15e45408809128e 0x15ac07583a7076a) (w 0x24dc625821d05c6 0xfc59486c301d2 0x1e0c3858a0113da 0x1db43ba877313ee)) (q (w 0x3ac10383351686 0xcd408986210ad6 0xa6408a80410086 0xf400d8003001a) (w 0x263a020c0030de2 0x106404684431aee 0x4344be83e30c66 0x4d459484cd009a))) (q (q (w 0x1dd439b8a010276 0x14440d88a8b1682 0x2ca402f40438ad6 0x2d843ba87111402) (w 0x4441ba8bd50de6 0x15e45248947012a 0x3b40d883a7076a 0x17e171856b0a22)) (q (w 0x47402181fd043a 0x122c4b38863111a 0x24b42b58299169e 0x7f451c40438692) (w 0x20ec10e88c300be 0x1b64085864d1196 0x22fc41888bb10e2 0x2d3c245804311a6)))) (q (q (q (w 0x2682021c56b0532 0x123c02188c90692 0x17e40f540438376 0x31e46008c491896) (w 0xfbc50089ed14c2 0x1dd43b987370eba 0x2d0c5a08c4101da 0x24b4288862105c6)) (q (w 0x81c4b38863111a 0x170c063405f8ad6 0x165c2ec836507de 0x2a045858005046e) (w 0x161ba820700c6 0x21dc005883b1249 0x1e0c4f68ce3000a 0x23b43b6877313ee))) (q (q (w 0x251c2a88375109a 0x193410e83a7076a 0x122c001805f0db2 0x81c12a8b4f007a) (w 0x1624781bb001a 0x1c2c2cb8cdd0b61 0x1db43ba837513ee 0xb8c5a18947012a)) (q (w 0x248c1d383b50af2 0x17242ad848f043a 0x6c436c86210c9a 0x10c002888312aa) (w 0x3414c8063169e 0xf4245801b0006 0x4a2002c12b0082 0x42c039400b8de2))))) (q (q (q (q (w 0x223c433892f055a 0x23c44bf833711aa 0x344e5810311aa 0x268c001888f0ad6) (w 0x14489800b0256 0x271a002c0030036 0xc1a5800b8de2 0x1dba00dc03d0916)) (q (w 0xb841a4805b040e 0x1b640248a4b145e 0x4400483db10b6 0x66448280dd0026) (w 0x2c105848b0e4a 0x4400d810f0a6e 0x82c0cc87250012 0xf4001800d0916))) (q (q (w 0x2de434482508017 0x1db43b987eb13da 0x18841038b431736 0x6e11e85c105c6) (w 0x1c243988e3304a1 0x17043bd877d14ee 0x12b429281748083 0x1074098818d132e)) (q (w 0x170411e801b0082 0x1061718621040e 0x26bc403840f19bd 0x30543ba81190e9e) (w 0x16428d800d1686 0x14aa021c88f12fe 0xb8c3108207192a 0x25fc02c851b091a)))) (q (q (q (w 0x1b444780410c7e 0x272c1a5800d00ba 0xc002800b1226 0xe1c16785b28093) (w 0x1c246db8a0704b6 0x1cdc39c89f713b2 0x27cc3c480810e6a 0x26bc08c8751046e)) (q (w 0x10c06880e10092 0x18fc4bf851b00b2 0x219c03682e30082 0x174310820712d6) (w 0x223c0068003007a 0x2c48989cb0696 0x6c66a4041800a 0x276466b401b801a))) (q (q (w 0x18fc4bf8cbd0e6e 0x81c02080dd0036 0x272c1a5888f00ba 0x1400589130006) (w 0x4ca002c12b001a 0x232005c0030de2 0x38ec09a89ad021a 0x6e06f85110362)) (q (w 0x27dc4f48d9709c9 0x25400d87350e6e 0x6ec10e83a70af2 0x18842888c2d12fa) (w 0x904038892d0baa 0xc0068023131e 0x5bc19889e10686 0x4ac005803d072a)))))) (q (q (q (q (q (w 0xd0c37889ca8017 0xe002800b0006 0xa002c337189d 0xd2445d400380ea) (w 0x3606789ac8017 0x1aba002c0050015 0xb72005c27b04fe 0x146c02a81b317f6)) (q (w 0x8e08d83628037 0x2aea01ec04b11a9 0x10b2020c6db05b6 0x1744001404380a2) (w 0x17bc20182208093 0xa6419f88d28097 0x6a40a640518dda 0x29b4016813901b6))) (q (q (w 0x202c4fb81190a9e 0xb602c88150e1a 0x1b846c6844f1915 0xe8c35385950fde) (w 0x60c07d40558006 0x89c02a8dd9020a 0x9846c640558006 0x105c18c8ca7080e)) (q (w 0x137202dc00300aa 0xc74519405d87ee 0xc20b805b16aa 0x7bc083828e80b7) (w 0xbd402fc23509b2 0x3346ec87790436 0x142435e805500b6 0x251c02c89ad05d6)))) (q (q (q (w 0x194237897d01f2 0x4bc20b86ef01e2 0xa641798003125a 0x124a028c0510dda) (w 0x1ff43708d8d0a0a 0xc35385ab0b2a 0x60c13786b080ab 0xe543788055020a)) (q (w 0xc4898417044e 0xc20b804a80ab 0x113c25789028097 0xfdc21f85f080b7) (w 0xc641e689851ba6 0x1b6001841700b6 0x26bc08c805f0ef1 0x3dc3fe8985010e))) (q (q (w 0x16c03680cd020a 0x25fc02c803b0d6e 0x4bc19f88d500ca 0x105c237894905d6) (w 0x205a02fc003125e 0x101c08285f10b76 0xc20b805f04de 0x3dc02e898480bf)) (q (w 0x9bc3fe885b00b6 0x17c115821b02b6 0xb34378806512fe 0x105c02a833f11aa) (w 0x1444e580031226 0xc20b8e1880a3 0x176376829880ab 0x1441a086ed1119))))) (q (q (q (q (w 0x12f4447405d80ba 0x146247805100ba 0xa02ec3fd0005 0x17cc001405f87f6) (w 0x1b62f8800280cb 0xa038c5eb0005 0x179c00140738bd2 0x1de201800280eb)) (q (w 0xa03cc6690005 0x1241fa40818a0a 0x21e20080028107 0xa04bc21b0005) (w 0x854001409d8446 0x2be2f28002813f 0xa05ec5ef0005 0x2ffc00140c7915e))) (q (q (w 0x34654a8002819f 0x36ea06acaad0005 0x10ec00140d78092 0x3866e9800281b7) (w 0xa071c13f0005 0x2d5400140e99486 0x3de2d6800281db 0xa07dc7d70005)) (q (w 0x8c4001410390c2 0x43e57f8002820b 0xa088c6310005 0x1a14001411395ca) (w 0x46e49a8002822b 0xa091c82b0005 0x28dc00141298c0a 0x4be42f80028257)))) (q (q (q (w 0xa098cb4d0005 0x27bc0014133906e 0x4e620b8002826b 0xa09dc88b0005) (w 0x18d4001413f9462 0x52e3d780028287 0xa0a6c1790005 0x14cc001414f880a)) (q (w 0x54e121800282a3 0xa0aac3af0005 0x3bc00141578a5a 0x56633a800281df) (w 0xa0adcca10005 0x10f40014085810a 0x58e12f800282bf 0xa0b2c2650005))) (q (q (w 0x119c001416d8866 0x5c610c800282df 0xa0b9c4110005 0x174c00141758506) (w 0x5e6645800282ef 0xa0bdc32b0005 0x89c001417d8b4a 0x60e27480028303)) (q (w 0xa0b4c1690005 0x10d4001418d8452 0x5600a80028323 0xa055c0ab0005) (w 0x3634001419589aa 0x4b609680028333 0x7620cdc2210005 0x12401c419f8092))))))))) (q (q (q (q (q (q (q (q (w 0x19e03380028073 0x842001c45f0005 0x1dc28c40498092 0x14609b805080ef) (w 0x1ac049824b04e9 0x5740bf81b90392 0x4e406382fb0592 0x5940a180e105ae)) (q (w 0x7fc65f406b81ea 0x3d607080bc8127 0x2f209bc62b1745 0x50c09c813b00ee) (w 0x3dc070807280ef 0x5a409c81e107ba 0xf6a07bc18d02e2 0x59403585fd0492))) (q (q (w 0xd3c20d8143018e 0x48c09c8025017e 0xeec0658160804b 0x127c10e855900d7) (w 0x3d4257805b089e 0x2fe09c8143018e 0x234c3ba80591b99 0x9405f804501ba)) (q (w 0x26b428480f1060a 0x2234091897d01f2 0x7fc02c81ac81bb 0x12c46986090182) (w 0x22344be80dd00ee 0x48c37780510dda 0x12c376892c8097 0x1440b480528097)))) (q (q (q (w 0x16ec0b640538096 0x4ac42d841b01a2 0x4e404f809d0286 0x4040308518813b) (w 0x25f402e81570252 0xb34136825b009a 0x8d404e88d30156 0x3e44fb87090652)) (q (w 0xb8c078876d0ee6 0x1bb4496888d168e 0x14c02881f100c6 0x12e367804b0dde) (w 0x108401c8255069d 0xd3a026c04b060a 0x961828025017e 0xc140128169069d))) (q (q (w 0x14e2378948804b 0x1dc0f88e2306e6 0x20543b1809311aa 0xec01282b30d82) (w 0xb8c378804d12fe 0x223c49780510d6e 0x34ac00840258096 0x32c0b0839e8077)) (q (w 0x87456c835f0342 0x1a546e880cf00b6 0x2b62026c139023e 0x16c030c21d00d6) (w 0xc145eb839f096e 0x374434a8079009a 0x4e401286f11672 0x272c1cc89c6804b))))) (q (q (q (q (w 0x13602580250532 0x12bc57680c501dd 0x1740ab812301aa 0x216c06a813280b7) (w 0x4e40a180c7095e 0x4ec01d815a80d7 0x2e201dc1430262 0x127c0304077873e)) (q (w 0x1ac01d80ef01aa 0x1dc06c8143018e 0x134182817b00b6 0x4e401289cb111a) (w 0x96247804b0972 0x21b42fe80e908c5 0xcdc36280a503c2 0x9408881390692))) (q (q (w 0xee09c886c804b 0x114a025c44f08fd 0x12bc4fc815901c6 0x16e0408984809b) (w 0x5c403a82b10ff9 0x16c0ba805501ee 0x1bc415d81d30096 0x18601281390dda)) (q (w 0x28ac2c4406b981a 0x15407b817100ea 0x74c025817902ea 0x1ac01282bb0272) (w 0xd1c012406180c2 0xaec376806e80d7 0x148a037c02503a6 0x30436489df1042)))) (q (q (q (w 0x234c4a3837b0cbe 0x1ac03789cb125a 0x9415d806103a6 0x14609e846f00a2) (w 0x142030c24b027d 0x1be0bd8051891e 0x48c0a6893f0889 0x144012805d0a7a)) (q (w 0x118c01d405d80de 0x4840b040758bfa 0xa450e8ad909e2 0x12b4293857d009a) (w 0x9400a805c8053 0x17609c8074802b 0x3bc0c8819908a5 0x4e4257857d193a))) (q (q (w 0x15203ac02501fe 0x2cc25880fb00f2 0x1d407080ff09ba 0x30c0584055804a) (w 0x4b4025804d033a 0x4e4378804b8576 0x3922026c051004a 0x118c3b986030e66)) (q (w 0x2bb40668a2b0622 0x9409c864d015e 0x12e40288321009a 0xb3469584af00de) (w 0x234c02e80ab03fe 0x12bc014841b00d6 0x123403780250272 0x544be80510532)))))) (q (q (q (q (q (w 0x35470e4015809a 0x560268051002a 0x1340288ddf00a9 0xa400a804a8053) (w 0x123c02880250272 0x540888932802b 0x7840974015804a 0x9609c81290832)) (q (w 0xb5c0bb8031054d 0x2782014c01502d2 0xc0407740318306 0x13608380608097) (w 0x192028c2550071 0x23402d801300be 0x5c411a8847021a 0x156094811b022a))) (q (q (w 0x10202fc0810205 0xea020c39f08de 0x1b6c16d83d90026 0x1860a68129073e) (w 0x1c4032c0fd0179 0x192035c1290272 0x4e408d8025012e 0x12c3f740658252)) (q (w 0x4e40a787430006 0x12e25980ee8007 0x7c41f18bdf061d 0x1be0a1813b026a) (w 0x4f43788c570dbd 0x1d616d86da80e3 0x4f41c9807101aa 0x47401b40718de2)))) (q (q (q (w 0x2684038856b0006 0x1b0a001c0150de2 0x4bc4d681f11592 0x268403880eb004a) (w 0xa644968003002a 0x12cc23140258de2 0xd344d680d70236 0xc01280d50306)) (q (w 0x4f400a89a100e2 0x1bc4496829905c6 0x10409e40038842 0x1064259805c804b) (w 0x19c44640378252 0x268427d8511135a 0x3243f74041802a 0x53c046804b0e86))) (q (q (w 0x1bc06a816b0272 0x24b4171813d0082 0x544d080eb0ad6 0xc4a3802506ea) (w 0x4a020c6f10532 0x1040b5811b006e 0x540a68003004a 0x2c92001c6f1027a)) (q (w 0xf8c26687c70eee 0x4e44fc815b021e 0xdfc075806f01aa 0xc4be850d02fa) (w 0x24b417180250ad6 0x4f400a89a10532 0x25407940418de2 0x1e0c1d385791502))))) (q (q (q (q (w 0x1db410e869f0ef6 0x218c5ea8b6310a2 0x2684075856b05c6 0x251c14c837f002a) (w 0x25f4286817d04aa 0x544d0892d004a 0x104001813d0de2 0x65c0d585ae8083)) (q (w 0x1d743ec826d00ae 0x2e6c5a08b7b0ef6 0x5ec0ff82cd06fe 0x18b4012856b01d6) (w 0x1434246804111a6 0xa64171800312fa 0x24b400a89a112ce 0x294a001c13d0de2))) (q (q (w 0xc09e86f118ae 0x10619f8002804b 0x18b403488010d25 0x5c0af897d091a) (w 0x64424287ef0cf2 0x154c28880df193a 0x294c446864d01aa 0x5ec1a082cd13c2)) (q (w 0x544d089670272 0x1bc4020892d11a6 0xe012813d0006 0x5e21086ed00a1) (w 0x1c6a783c1022d 0x15e4040807d053e 0xbec2e580290776 0x72c00a82d702d2)))) (q (q (q (w 0x1e001846f009a 0x12ec1b989db18e9 0x268c14980511292 0x50400381e70dda) (w 0xc2378017002a 0xfac0214017868e 0x8dc0fa8266804b 0x1060a281668053)) (q (w 0x962021c3c508fd 0x10ac020404b8dda 0xd3c0258043092a 0x10600183c505f6) (w 0x155c447804b030d 0x235415982e303fe 0x5437689a3125e 0x61405382de8097))) (q (q (w 0x7c12c80cd0136 0x1ddc4a48a8b076a 0x215c1c888150c36 0xb8c289835d03fe) (w 0x268c497897f11aa 0x10402581370dda 0x540a08003078a 0x14a00bc1e7002e)) (q (w 0x12ec40a877717aa 0x544d182550072 0x5c0a086ed125e 0xdd4029401f83ce) (w 0x26bc02a897e8073 0x203436084ff06ba 0x2c943b689d913ee 0x24bc00a89a30072))))))) (q (q (q (q (q (q (w 0xe637682b311aa 0x25fc4d781290cf9 0x13e428984ff13ee 0xdfc5c582850eda) (w 0x24bc46a82e30072 0x79c00f86ed1346 0x5409c8141002e 0xf6c64e83d8802f)) (q (w 0x60405e815f0076 0x54c04081290272 0xf042e6838e803f 0x7c17a81730542) (w 0x4a41cb83c50272 0x3c08485aa8073 0x3e00a815f003e 0x10c439583eb0091))) (q (q (w 0x16401a84e101a6 0x10c4bf84870a96 0xf1412c8039092a 0x145c4b58867060a) (w 0x1d3c40a87630e1a 0x27dc5858c7b1026 0xd0414980911016 0x252400a89a30566)) (q (w 0xcfc46a86b708de 0x1bb44978003002e 0x9ac162804e803f 0x942d885bd074e) (w 0x16401681a70e56 0x29f463c897f05e2 0x2c2c00f800f01be 0x1c343b1874f18f6)))) (q (q (q (w 0x202c40a881313ee 0x252428b809105d6 0xd041ca846f0526 0xacc4b588671346) (w 0xcfc46a86b7002a 0x1bb44978003002e 0x26bc207832c801f 0x4a4035806503c2)) (q (w 0x202c3e485170272 0x24bc35b82b30122 0xb7a00fc0151346 0xd41e7840f024a) (w 0x16f404a84910af2 0x8d4237894918f6 0x25fc02c80d31b7a 0x4e41e28397003e))) (q (q (w 0x27dc28b82cd12d6 0x1d8c584870d1016 0x268c35b8091102a 0xacc19f88d5125e) (w 0x7c4bf4025802a 0x2c2401280df00d2 0x145c04888150ec6 0x1adc4d182b312d6)) (q (w 0x24bc19f88d5002a 0x7c1a0888e803f 0xc00b86ed001e 0x13441cf86da801f) (w 0x23e406d83d4802f 0x11d41e186da803f 0x4c4237821d096e 0x1d8c05d40258286))))) (q (q (q (q (w 0x244405881513ee 0x233425b402d8c56 0x8742bc81d50812 0xc007814d08de) (w 0xe61f084b6806b 0xc9c04a80231212 0x23f410e83a70af2 0x22e458582eb1072)) (q (w 0x1ed2011c8fb004a 0x7cc011404180f2 0x27dc3b180270526 0x202c40a880d005a) (w 0x23ec16684bb05d6 0x241c47e88b91202 0x5ec0a086cf002a 0xe9c0128137002e))) (q (q (w 0x10410e8579012a 0xa4c01c89988047 0x25d414285350a0e 0x10436780151192) (w 0x5c1bf8551004a 0xe44bb402d82f6 0x244360887f09fe 0x132c4ec880d0976)) (q (w 0x5ec0a08023005a 0x1040128137002e 0x9401a846f003e 0xc007801502f6) (w 0x8e06f8068803f 0x9c01183410525 0xb4425d8815101a 0x1adc01d812916b6)))) (q (q (q (w 0x231c3ee83d10c56 0xf6400480110026 0x5c29887270082 0x54367833f0062) (w 0x11fc01984848013 0x2400f401388ea 0x263a004c003001e 0x156c29f400f877a)) (q (w 0x76c0a485770ab2 0xd541ab897d055e 0x1e0c500808d1502 0x1dd408684b313ee) (w 0x31d468089ad0eda 0x25436483770326 0xe9c1da8579128e 0x544d08967043a))) (q (q (w 0x2449682e30006 0x1de400e8082803f 0x1e7411a87971822 0x67c20784150bfa) (w 0x46404485711622 0x26b408e84a30a02 0x18c4d088630272 0xae4446892d05c6)) (q (w 0x10840048299002a 0x7600181890252 0x263a003c007069d 0x2410e8579083e) (w 0x156c011c4950006 0x251c003865f0b02 0xae400183c508de 0xa64446801f002a)))))) (q (q (q (q (q (w 0x234a003c009003a 0x19440bb85e30052 0x1934347865f0d1a 0x1a7c25288210da6) (w 0x1d741f183e507d6 0x1a1c04c8b7b13be 0x15cc1c180450a8e 0x744be8515000e)) (q (w 0x26844b38863111a 0x24b414c82e3002a 0xf0423f40078012 0x240078042803b) (w 0xc0e9842b003a 0xbec00c401d800e 0x62c060401983a6 0x18b400c865f059a))) (q (q (w 0x15e4243834711a6 0x87424a8679020e 0xa6449683c1090a 0x25f4001800703a6) (w 0x8a00cc009003a 0xc0e9801d8006 0x640078019000e 0xe3a00cc0030012)) (q (w 0x272c00180070c86 0xa4047401f8012 0x27dc3c187091616 0x1a3c32f86510cba) (w 0x27ac2c0876d0ee6 0x1b241a388d30c5a 0xed42bc8947012a 0x259c431854d043a)))) (q (q (q (w 0x15cc0038063125a 0xe0c00a89a101d6 0x25f44e582990032 0x11fa011c009003e) (w 0x19244d6843701ce 0x8c4f587751402 0x3ac1c1801f12fa 0x1c0e980190ae6)) (q (w 0x26844e5892d0532 0x1e00180150012 0x28c0c283130541 0x87424a85790152) (w 0x661cb83c50782 0xc00c83c50039 0x4e400c800f0272 0x3e0048003000e))) (q (q (w 0x1ec1ca8483053d 0x17fc14883dd0336 0x26b425984f70322 0x251c093837d0326) (w 0xe9c1da83bb0af2 0x121410e80ed020e 0x268409c8451193a 0x24b444689cb002a)) (q (w 0x3c0048003000e 0x7042bc809a8033 0xc00e801f83aa 0x166c23981028047) (w 0x5400780190046 0x60416684c08047 0x11b40b7806d03e2 0x7c00e859b08e6))))) (q (q (q (q (w 0x64011897d0a2a 0x4e4446800f01be 0x234c4e580151342 0x240018007067e) (w 0x5c003c0070682 0x3410e400f8006 0x1db44c789f7006e 0x5ec01284cb01b2)) (q (w 0x24b400a89a1111a 0x3c00180070082 0x263a006c0090532 0x104004842b0026) (w 0x62a007c003000e 0x251c1668b050c5a 0xa6401283b511a6 0x874004800f12fa))) (q (q (w 0x19e436b81830c9a 0x41c0e88495090e 0x1c23a800d090a 0x104004898f0006) (w 0x1c03f8003000e 0xe24780030012 0x1e043818d0179 0x7c41f18bdf0619)) (q (w 0x4e4094812f00e6 0x3605685688013 0x42007c19510d9 0x3609c800d13f2) (w 0xbfc1ed83dd001d 0x44409c800d0602 0x54629400d8006 0xf8c0f88104801f)))) (q (q (q (w 0x2242d38a67061a 0x24bc44789af01ca 0x154400786ef10ce 0x4e402f8007001a) (w 0xc41d81110042 0x3940ff8704800f 0x24bc44788d5135e 0x20ec003800f0dde)) (q (w 0x1e00183490042 0x27dc3868b0b028d 0x201c00d87a30f5a 0x25fc01e80e50c5a) (w 0x219c4b5892f111e 0x84031800f0dde 0x11bc000840f09c2 0x1c24c83490296))) (q (q (w 0xc08886c5002a 0x220c2a088c88003 0x2352006c01512ea 0x1bbc447897f0a82) (w 0x1c0a5840f0002 0xc01080150692 0x1e04280028003 0x1c000834902c5)) (q (w 0xa000c003002a 0xa000c0010686 0x249a000c001066e 0xa008c003001e) (w 0x12cc176401388d6 0x42c00489af00b6 0x24bc44782e30a22 0x442b5801310ce)))))))) (q (q (w 0x400a8007169e 0xbb2004c003124e 0x14445b189af0942 0x24bc44782e317ca) (w 0xdfc008856b0026 0x1c5a789270012 0xc0108001002a 0x44c37780b48013)) (q (w 0xc08880150692 0x201c5f687be8023 0x44447897f11aa 0x44c20780b5001e) (w 0x408883490296 0x2400380150006 0xc003066e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16912908390),(1,2031718),(2,136897251164200),(5,2170381249277916431331445308440580),(6,4056897914526478690604109791666221),(10,1744998),(16,16711581748),(31,170436516552711),(35,84628386437720248095547414),(48,9334957824888967839772),(58,139102919295004),(65,1459208065542299652),(69,11363433064927097757716),(80,15168323635),(119,14094319718),(130,136902352339046),(136,16712015974),(152,139103791849574),(156,1859686),(165,75263454591326708315783270),(168,1139547609150726246),(170,4787223138947726041998715905286164),(177,9187433411895192502368),(189,2072620),(221,103),(230,240186663971797407479105822745),(278,810740302977589293),(326,8560307157736134328365),(355,12819325072),(422,29319661241958691689046045),(463,16980090908),(491,12544740816812287483957),(492,14631403719),(494,109412279795844),(530,11068393250537116868637),(587,114912656949345),(630,119311173222599),(701,1463728159052103746),(901,3514653),(949,3481901),(1053,136903627710566),(1064,126033911292098154500366356),(1280,3514709),(1447,954846687443263509),(1469,3394597273063037247507),(1515,16980345019),(1522,29319661241962540315353113),(1543,84628386437713650757304337),(1572,12544222869320035377172),(1636,84628054184646193965113349),(1795,703179261901438377002587602964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1e041800b0af5 0x600183430001 0x232449181ff0399 0x58c0a888831332) (w 0x1841bf883b002a 0x840bd8349066e 0x2600180010686 0x21dc44282e30699)) (q (w 0x145f288ca8017 0x161a180210d7e 0x109414a818f000d 0x381c1eb84cd1892) (w 0x1dcc3858a010ed6 0x22c6078cc90eea 0x11c00281ff059a 0x1cdc01f800b0362))) (q (q (w 0x21445bd864d0ef6 0x2d3c004856b02aa 0x1084030883b06fe 0xcdc0b181510272) (w 0x840bd80150692 0x436284f90686 0x1d2002c0030222 0xd240a583d9073e)) (q (w 0x4c400a8005066e 0x1e00080030222 0xb1c1e483c7016d 0x2f5c1c6855506d6) (w 0xc0c146802f0056 0x41411681e507ba 0x1dd450084cd07c6 0xdfc5a7856b0616)))) (q (q (w 0x3407780a1000e 0x125c20784ed07b2 0x8427c80050296 0x1b140b1817b0262) (w 0x4e41a483370686 0xc00081510222 0x1bb002a 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h63 h64 h92 h96 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,Z1754,(R Z2641 u123 123)⟩,⟨⟨Z293,Z3949,Z293,Z293⟩,Z1032,(R u101 (R u71 Z1988 71) 101),Z2850⟩,⟨⟨Z484,Z4022,Z484,Z484⟩,(R u121 Z1280 121),Z2227,Z3328⟩,⟨⟨Z702,(R Z4113 u63 63),Z702,Z702⟩,Z1518,Z2365,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,Z905,Z1818,(R u56 Z2660 56)⟩,⟨⟨(R u7 Z342 7),Z3968,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1124,Z2064,(R u57 Z2925 57)⟩,⟨⟨Z526,Z4040,Z526,Z526⟩,Z1361,Z2250,Z3382⟩,⟨⟨(R u71 Z745 71),Z4137,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1543,(R Z2408 u63 63),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,Z1866,Z2689⟩,⟨⟨(R u65 Z415 65),Z3986,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),Z2132,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z583,Z4058,Z583,Z583⟩,(R u96 (R u92 Z1432 92) 96),Z2266,Z3445⟩,⟨⟨(R u96 Z794 96),Z4156,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1595,(R u57 Z2490 57),Z3710⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,Z982,(R u37 Z1914 37),(R u56 Z2769 56)⟩,⟨⟨Z454,Z4004,Z454,Z454⟩,Z1235,Z2170,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z646 u69 69),Z4091,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1476,Z2335,Z3514⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),Z2573,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1760,Z2647⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3954,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1051,Z2022,(R u56 Z2863 56)⟩,⟨⟨Z488,Z4026,Z488,Z488⟩,(R (R Z1310 u28 28) u58 58),Z2232,Z3335⟩,⟨⟨(R u7 Z710 7),Z4118,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 Z1528 96),Z2369,Z3601⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,Z1840,(R u56 Z2664 56)⟩,⟨⟨(R u71 Z364 71),Z3972,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z543,Z4044,Z543,Z543⟩,(R Z1365 u28 28),Z2254,Z3388⟩,⟨⟨Z759,Z4141,Z759,Z759⟩,Z1564,Z2444,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3916,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,Z1870,(R u37 Z2719 37)⟩,⟨⟨(R u65 Z427 65),Z3990,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u56 Z1189 56),(R Z2141 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,(R u96 (R u92 Z1438 92) 96),Z2271,Z3456⟩,⟨⟨(R u96 Z798 96),(R Z4161 u63 63),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u96 (R u92 Z1638 92) 96),(R u57 Z2503 57),Z3716⟩⟩,⟨⟨⟨Z188,Z3936,Z188,Z188⟩,(R Z994 u28 28),(R u101 Z1934 101),Z2796⟩,⟨⟨Z458,Z4008,Z458,Z458⟩,(R u57 Z1245 57),Z2195,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z653,Z4098,Z653,Z653⟩,(R Z1496 u125 125),Z2341,Z3530⟩,⟨(R u65 Z849 65),Z1726,(R Z2588 u122 122),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,Z889,Z1773,Z2651⟩,⟨⟨(R u71 Z328 71),(R Z3959 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1075 u69 69) u117 117),(R u56 Z2030 56),(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨Z496,Z4031,Z496,Z496⟩,(R (R Z1314 u28 28) u58 58),Z2236,Z3351⟩,⟨⟨(R u7 Z719 7),Z4128,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1535,Z2373,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,Z914,Z1844,Z2675⟩,⟨⟨(R u71 Z368 71),Z3977,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),(R u121 Z2100 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z548,(R Z4049 u63 63),Z548,Z548⟩,(R u96 (R u92 Z1421 92) 96),Z2258,Z3405⟩,⟨⟨Z771,(R Z4146 u63 63),Z771,Z771⟩,(R u96 Z1581 96),Z2472,Z3663⟩⟩,⟨⟨⟨Z157,Z3921,Z157,Z157⟩,Z958,(R u101 Z1891 101),(R u56 Z2755 56)⟩,⟨⟨Z443,Z3994,Z443,Z443⟩,Z1209,Z2148,(R u64 Z3162 64)⟩,⟨⟨(R Z621 u5 5),Z4081,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1457,(R u37 Z2291 37),Z3488⟩,⟨Z802,Z1659,Z2541,Z3724⟩⟩,⟨⟨⟨Z261,Z3940,Z261,Z261⟩,(R u92 Z1001 92),(R u101 Z1938 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z470,Z4012,Z470,Z470⟩,(R u57 Z1253 57),(R (R Z2219 u111 111) u123 123),(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z675,(R Z4102 u63 63),Z675,Z675⟩,Z1500,Z2346,Z3566⟩,⟨Z864,Z1732,(R Z2592 u122 122),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,Z1799,Z2656⟩,⟨⟨(R u7 Z336 7),Z3963,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1103,Z2055,(R u57 Z2921 57)⟩,⟨⟨Z503,Z4036,Z503,Z503⟩,(R Z1339 u122 122),Z2240,Z3372⟩,⟨⟨(R u7 Z725 7),Z4132,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u96 Z1539 96),Z2377,Z3635⟩⟩,⟨⟨⟨Z87,Z3903,Z87,Z87⟩,Z921,Z1849,Z2682⟩,⟨⟨Z387,Z3981,Z387,Z387⟩,(R u71 Z1169 71),Z2117,(R u57 Z3013 57)⟩,⟨⟨(R Z571 u28 28),Z4054,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1428 92),Z2262,Z3436⟩,⟨⟨(R u96 Z787 96),Z4151,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u96 Z1588 96),(R (R Z2485 u111 111) u128 128),Z3675⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,Z974,(R u37 Z1910 37),(R u56 Z2765 56)⟩,⟨⟨Z450,Z3999,Z450,Z450⟩,Z1220,(R Z2166 u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z629,Z4087,Z629,Z629⟩,Z1471,(R (R Z2325 u111 111) u125 125),Z3505⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),(R Z2563 u58 58),Z3759⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1025,(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,(R u121 Z1274 121),Z2223,Z3321⟩,⟨⟨Z690,Z4107,Z690,Z690⟩,Z1508,Z2358,Z3572⟩,⟨Z869,Z1749,Z2616,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,Z877,Z1755,(R Z2642 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1038,(R u101 (R u71 Z1997 71) 101),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z485,Z4023,Z485,Z485⟩,Z1282,Z2229,Z3330⟩,⟨⟨Z703,Z4114,Z703,Z703⟩,Z1519,Z2366,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,Z1822,Z2661⟩,⟨⟨(R u7 Z343 7),Z3969,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1126,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨Z529,Z4041,Z529,Z529⟩,(R Z1362 u28 28),Z2251,Z3384⟩,⟨⟨(R u71 Z748 71),Z4138,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1544,Z2435,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,Z1867,Z2693⟩,⟨⟨(R u65 Z418 65),Z3987,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,Z2135,(R u92 Z3098 92)⟩,⟨⟨(R u92 Z586 92),Z4059,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u96 (R u92 Z1433 92) 96),Z2267,Z3446⟩,⟨⟨Z795,(R Z4157 u63 63),Z795,Z795⟩,(R u96 (R u92 Z1633 92) 96),(R u57 Z2493 57),Z3712⟩⟩,⟨⟨⟨Z185,Z3933,Z185,Z185⟩,Z986,Z1931,Z2770⟩,⟨⟨Z455,Z4005,Z455,Z455⟩,(R u57 Z1239 57),Z2191,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z647 u69 69),Z4092,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1484,Z2336,Z3515⟩,⟨(R u65 Z843 65),Z1712,Z2577,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,Z1761,(R u56 Z2648 56)⟩,⟨⟨(R u71 Z319 71),Z3955,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1054,(R u56 Z2023 56),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z490,Z4027,Z490,Z490⟩,(R (R Z1311 u28 28) u58 58),Z2233,Z3337⟩,⟨⟨(R u7 Z713 7),Z4120,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1529 96),Z2370,Z3603⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,Z1841,(R u56 Z2665 56)⟩,⟨⟨(R u71 Z365 71),Z3973,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨Z544,Z4045,Z544,Z544⟩,(R Z1366 u28 28),Z2255,Z3390⟩,⟨⟨Z762,Z4142,Z762,Z762⟩,Z1565,(R u64 Z2445 64),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3917,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z950,(R u37 Z1873 37),Z2722⟩,⟨⟨(R u65 Z430 65),Z3991,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1194,(R Z2142 u58 58),(R u57 Z3123 57)⟩,⟨⟨Z602,(R Z4064 u63 63),Z602,Z602⟩,(R u96 (R u92 Z1439 92) 96),Z2273,Z3469⟩,⟨⟨Z799,Z4165,Z799,Z799⟩,(R u96 (R u92 Z1643 92) 96),(R u121 Z2516 121),Z3718⟩⟩,⟨⟨⟨Z189,(R Z3937 u63 63),Z189,Z189⟩,(R Z995 u28 28),(R u101 Z1935 101),Z2797⟩,⟨⟨Z459,Z4009,Z459,Z459⟩,(R u57 Z1248 57),Z2196,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z664,Z4099,Z664,Z664⟩,(R Z1497 u125 125),Z2342,Z3531⟩,⟨(R u65 Z851 65),Z1727,(R Z2589 u122 122),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1787,(R u56 Z2652 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3960,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,Z2033,(R u56 Z2882 56)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,(R u92 Z1317 92),Z2237,Z3352⟩,⟨⟨(R u7 Z720 7),Z4129,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1536,Z2374,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z916,Z1845,Z2676⟩,⟨⟨(R u71 Z369 71),Z3978,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1146 7),(R u121 Z2102 121),(R u57 Z3001 57)⟩,⟨⟨(R Z567 u28 28),Z4051,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u96 (R u92 Z1425 92) 96),Z2259,Z3408⟩,⟨⟨Z776,Z4147,Z776,Z776⟩,(R u96 Z1582 96),(R (R Z2482 u111 111) u128 128),Z3665⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,Z964,(R u101 Z1898 101),Z2758⟩,⟨⟨Z444,Z3996,Z444,Z444⟩,(R u96 Z1210 96),Z2152,(R Z3183 u58 58)⟩,⟨⟨(R Z623 u5 5),Z4083,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1468,(R u101 Z2307 101),Z3498⟩,⟨(R u96 Z803 96),(R u37 (R u1 Z1666 1) 37),Z2551,Z3750⟩⟩,⟨⟨⟨Z264,Z3941,Z264,Z264⟩,(R u92 Z1010 92),(R u101 Z1939 101),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z472,Z4014,Z472,Z472⟩,(R u121 Z1268 121),(R Z2220 u123 123),Z3317⟩,⟨⟨Z678,Z4103,Z678,Z678⟩,Z1505,Z2348,Z3568⟩,⟨Z865,Z1734,(R Z2593 u122 122),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,Z1813,Z2657⟩,⟨⟨(R u7 Z339 7),Z3964,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1105,(R Z2058 u120 120),(R u57 Z2922 57)⟩,⟨⟨Z509,Z4037,Z509,Z509⟩,Z1341,Z2241,Z3373⟩,⟨⟨(R u71 Z736 71),Z4133,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u96 Z1540 96),Z2380,Z3641⟩⟩,⟨⟨⟨Z88,Z3904,Z88,Z88⟩,Z922,Z1852,Z2683⟩,⟨⟨(R u1 Z389 1),Z3982,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1171 71),Z2122,(R u57 Z3014 57)⟩,⟨⟨(R Z572 u28 28),Z4055,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1429 92),Z2263,Z3437⟩,⟨⟨Z788,(R Z4152 u63 63),Z788,Z788⟩,(R u96 Z1589 96),(R (R Z2486 u111 111) u128 128),Z3691⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,Z976,(R u37 Z1911 37),(R u56 Z2766 56)⟩,⟨⟨Z451,Z4000,Z451,Z451⟩,(R u96 Z1222 96),(R Z2167 u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z631,Z4088,Z631,Z631⟩,Z1472,Z2329,Z3508⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),(R Z2565 u58 58),Z3762⟩⟩,⟨⟨⟨Z285,Z3946,Z285,Z285⟩,Z1027,(R u37 (R u7 Z1971 7) 37),(R u56 Z2807 56)⟩,⟨⟨Z479,Z4018,Z479,Z479⟩,(R u121 Z1276 121),Z2224,Z3322⟩,⟨⟨Z699,Z4108,Z699,Z699⟩,Z1509,Z2359,Z3574⟩,⟨Z871,Z1750,Z2618,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,Z1756,(R Z2644 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z486,Z4024,Z486,Z486⟩,Z1288,Z2230,Z3331⟩,⟨⟨Z704,Z4115,Z704,Z704⟩,Z1520,Z2367,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,Z907,Z1831,Z2662⟩,⟨⟨(R u71 Z362 71),Z3970,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1127,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨Z535,Z4042,Z535,Z535⟩,(R Z1363 u28 28),Z2252,Z3385⟩,⟨⟨(R Z754 u111 111),(R Z4139 u63 63),(R Z754 u111 111),(R Z754 u111 111)⟩,Z1546,(R u64 Z2438 64),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3913,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,Z1868,(R Z2696 u120 120)⟩,⟨⟨(R u65 Z421 65),Z3988,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1182,(R Z2138 u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u92 Z588 92),Z4060,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1435 92),Z2268,Z3449⟩,⟨⟨(R u96 Z796 96),Z4159,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u96 Z1635 96),(R u57 Z2497 57),Z3713⟩⟩,⟨⟨⟨Z186,Z3934,Z186,Z186⟩,(R Z991 u28 28),(R u101 Z1932 101),Z2771⟩,⟨⟨Z456,Z4006,Z456,Z456⟩,(R u57 Z1242 57),Z2193,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4093,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2339,Z3524⟩,⟨(R u65 Z845 65),Z1723,Z2579,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1763,Z2649⟩,⟨⟨(R u71 Z320 71),Z3957,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1072 u69 69) u117 117),(R u56 Z2028 56),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨Z493,Z4028,Z493,Z493⟩,(R (R Z1312 u28 28) u58 58),Z2234,Z3339⟩,⟨⟨(R u7 Z714 7),Z4126,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 Z1530 96),Z2371,Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3897,(R u65 Z65 65),(R u65 Z65 65)⟩,Z911,Z1842,(R u56 Z2666 56)⟩,⟨⟨(R u71 Z366 71),Z3974,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z545,Z4047,Z545,Z545⟩,(R u92 Z1373 92),Z2256,Z3401⟩,⟨⟨Z765,Z4144,Z765,Z765⟩,(R (R Z1577 u32 32) u63 63),Z2450,Z3660⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,Z952,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z440,Z3992,Z440,Z440⟩,(R u56 Z1195 56),(R Z2143 u58 58),(R u57 Z3124 57)⟩,⟨⟨Z605,Z4079,Z605,Z605⟩,(R u92 Z1440 92),Z2276,Z3472⟩,⟨⟨(R u96 Z800 96),(R Z4166 u63 63),(R u96 Z800 96),(R u96 Z800 96)⟩,(R u96 (R u92 Z1644 92) 96),(R u121 Z2523 121),Z3721⟩⟩,⟨⟨⟨Z191,(R Z3938 u63 63),Z191,Z191⟩,(R Z996 u28 28),(R u101 Z1936 101),Z2798⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,(R u57 Z1250 57),Z2198,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z665,Z4100,Z665,Z665⟩,(R Z1498 u125 125),Z2344,Z3563⟩,⟨(R u65 Z854 65),Z1728,Z2590,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3864,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1788,(R u56 Z2654 56)⟩,⟨⟨Z334,Z3961,Z334,Z334⟩,Z1098,Z2048,(R u57 Z2919 57)⟩,⟨⟨Z499,(R Z4033 u63 63),Z499,Z499⟩,Z1322,Z2238,Z3353⟩,⟨⟨(R u7 Z722 7),(R Z4130 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u96 Z1537 96),Z2375,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,Z1846,Z2677⟩,⟨⟨(R u71 Z370 71),(R Z3979 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),(R u121 Z2106 121),(R u57 Z3002 57)⟩,⟨⟨(R Z569 u28 28),Z4052,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u96 (R u92 Z1426 92) 96),Z2260,Z3432⟩,⟨⟨(R Z782 u32 32),Z4148,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u96 Z1583 96),(R Z2483 u111 111),Z3668⟩⟩,⟨⟨⟨Z159,Z3923,Z159,Z159⟩,Z970,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z2760⟩,⟨⟨Z446,Z3997,Z446,Z446⟩,(R u96 Z1213 96),Z2158,Z3204⟩,⟨⟨(R Z625 u5 5),Z4085,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1469,(R u101 Z2311 101),Z3500⟩,⟨(R u96 Z804 96),(R u37 (R u1 Z1672 1) 37),Z2560,Z3752⟩⟩,⟨⟨⟨Z267,Z3942,Z267,Z267⟩,Z1019,(R u101 Z1940 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z473,Z4015,Z473,Z473⟩,(R u121 Z1270 121),(R (R Z2221 u111 111) u123 123),Z3318⟩,⟨⟨Z679,Z4105,Z679,Z679⟩,Z1506,Z2349,Z3569⟩,⟨Z866,Z1735,Z2594,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,Z1814,(R u56 Z2658 56)⟩,⟨⟨(R u7 Z340 7),Z3966,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1106,(R Z2060 u120 120),(R u57 Z2923 57)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1352,Z2242,Z3375⟩,⟨⟨(R u71 Z739 71),Z4134,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u96 Z1541 96),Z2389,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,Z1853,Z2687⟩,⟨⟨(R u1 Z398 1),Z3983,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2126,(R u57 Z3015 57)⟩,⟨⟨Z573,Z4056,Z573,Z573⟩,(R u92 Z1430 92),Z2264,Z3439⟩,⟨⟨(R u96 Z790 96),Z4153,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1592,(R Z2487 u128 128),Z3707⟩⟩,⟨⟨⟨Z163,Z3927,Z163,Z163⟩,Z977,(R u37 Z1912 37),(R u56 Z2767 56)⟩,⟨⟨Z452,Z4001,Z452,Z452⟩,(R u96 Z1225 96),(R Z2168 u122 122),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z632,Z4089,Z632,Z632⟩,Z1473,Z2330,Z3509⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1698 65) 101),(R Z2566 u58 58),Z3763⟩⟩,⟨⟨⟨Z287,Z3947,Z287,Z287⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R u56 Z2810 56)⟩,⟨⟨Z481,Z4020,Z481,Z481⟩,(R u121 Z1277 121),Z2225,Z3325⟩,⟨⟨Z700,Z4111,Z700,Z700⟩,Z1510,Z2361,Z3577⟩,⟨Z873,Z1752,Z2623,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,Z1758,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z305 7),Z3953,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1050,Z2011,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z487,Z4025,Z487,Z487⟩,Z1305,Z2231,Z3333⟩,⟨⟨(R u7 Z707 7),Z4116,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1524 u32 32),Z2368,Z3593⟩⟩,⟨⟨⟨Z61,Z3881,Z61,Z61⟩,Z908,Z1839,Z2663⟩,⟨⟨(R u71 Z363 71),Z3971,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1128,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨Z540,Z4043,Z540,Z540⟩,(R Z1364 u28 28),Z2253,Z3386⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,Z1553,Z2439,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3914,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z943,Z1869,(R Z2699 u120 120)⟩,⟨⟨(R u65 Z424 65),Z3989,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1183,(R Z2140 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z594,Z4062,Z594,Z594⟩,(R u96 (R u92 Z1437 92) 96),Z2269,Z3454⟩,⟨⟨Z797,Z4160,Z797,Z797⟩,(R u96 (R u92 Z1637 92) 96),(R u57 Z2499 57),Z3715⟩⟩,⟨⟨⟨Z187,Z3935,Z187,Z187⟩,(R Z992 u28 28),(R u101 Z1933 101),Z2772⟩,⟨⟨Z457,Z4007,Z457,Z457⟩,(R u57 Z1244 57),Z2194,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z652,Z4097,Z652,Z652⟩,(R Z1495 u125 125),Z2340,Z3528⟩,⟨(R u65 Z847 65),Z1724,Z2583,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1765,Z2650⟩,⟨⟨(R u71 Z327 71),Z3958,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1073 u69 69) u117 117),Z2029,(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z494,Z4029,Z494,Z494⟩,(R Z1313 u58 58),Z2235,Z3341⟩,⟨⟨(R u7 Z716 7),Z4127,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1534,Z2372,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R u65 Z67 65),(R u65 Z67 65)⟩,Z912,Z1843,Z2667⟩,⟨⟨(R u71 Z367 71),Z3975,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1141 7),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,(R Z1393 u123 123),Z2257,Z3403⟩,⟨⟨Z769,Z4145,Z769,Z769⟩,(R u96 Z1580 96),Z2457,Z3661⟩⟩,⟨⟨⟨Z155,Z3920,Z155,Z155⟩,Z956,(R u101 Z1890 101),(R u56 Z2754 56)⟩,⟨⟨Z441,Z3993,Z441,Z441⟩,(R u56 Z1201 56),Z2145,Z3158⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,(R u92 Z1444 92),(R u37 Z2278 37),Z3477⟩,⟨⟨(R u96 Z801 96),(R Z4167 u63 63),(R u96 Z801 96),(R u96 Z801 96)⟩,(R (R u96 Z1656 96) u128 128),(R u121 Z2529 121),Z3722⟩⟩,⟨⟨⟨Z247,Z3939,Z247,Z247⟩,Z999,(R u101 Z1937 101),Z2799⟩,⟨⟨Z467,Z4011,Z467,Z467⟩,(R u57 Z1251 57),(R (R Z2217 u111 111) u123 123),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z667,(R Z4101 u63 63),Z667,Z667⟩,(R Z1499 u125 125),Z2345,Z3564⟩,⟨Z859,Z1729,(R Z2591 u122 122),Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,Z895,Z1791,Z2655⟩,⟨⟨(R u7 Z335 7),Z3962,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1102,Z2052,(R u57 Z2920 57)⟩,⟨⟨Z500,Z4034,Z500,Z500⟩,(R u92 Z1328 92),Z2239,Z3357⟩,⟨⟨(R u7 Z723 7),(R Z4131 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u96 Z1538 96),Z2376,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,Z1847,Z2681⟩,⟨⟨Z386,Z3980,Z386,Z386⟩,(R u71 Z1167 71),(R u121 Z2109 121),(R u57 Z3003 57)⟩,⟨⟨(R Z570 u28 28),Z4053,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u96 (R u92 Z1427 92) 96),Z2261,Z3433⟩,⟨⟨(R Z783 u32 32),Z4150,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u96 Z1586 96),(R (R Z2484 u111 111) u128 128),Z3670⟩⟩,⟨⟨⟨Z160,Z3924,Z160,Z160⟩,Z973,(R u37 Z1906 37),(R u56 Z2764 56)⟩,⟨⟨Z447,(R Z3998 u63 63),Z447,Z447⟩,(R u96 Z1219 96),(R Z2164 u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z628,Z4086,Z628,Z628⟩,Z1470,(R u101 Z2320 101),Z3501⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),(R Z2562 u58 58),Z3756⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3943,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1023,(R u101 Z1941 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z476,(R Z4016 u63 63),Z476,Z476⟩,(R u121 Z1271 121),(R (R Z2222 u111 111) u123 123),Z3319⟩,⟨⟨Z680,Z4106,Z680,Z680⟩,Z1507,Z2356,Z3570⟩,⟨Z868,Z1737,Z2615,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,Z1817,(R u56 Z2659 56)⟩,⟨⟨(R u7 Z341 7),Z3967,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1123,(R Z2061 u120 120),(R u57 Z2924 57)⟩,⟨⟨Z523,Z4039,Z523,Z523⟩,Z1358,Z2243,Z3380⟩,⟨⟨(R u71 Z742 71),Z4135,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u96 Z1542 96),(R Z2406 u63 63),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z928,Z1865,Z2688⟩,⟨⟨Z410,Z3985,Z410,Z410⟩,(R u71 Z1174 71),Z2128,Z3052⟩,⟨⟨(R u92 Z575 92),Z4057,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u96 (R u92 Z1431 92) 96),Z2265,Z3443⟩,⟨⟨Z791,Z4155,Z791,Z791⟩,Z1594,Z2488,Z3708⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,Z980,(R u37 Z1913 37),(R u56 Z2768 56)⟩,⟨⟨Z453,Z4003,Z453,Z453⟩,(R Z1231 u120 120),(R Z2169 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z635,Z4090,Z635,Z635⟩,Z1474,Z2333,Z3512⟩,⟨Z833,(R u101 (R u65 Z1703 65) 101),(R Z2567 u58 58),Z3775⟩⟩,⟨⟨⟨Z290,Z3948,Z290,Z290⟩,Z1030,(R u37 (R u7 Z1974 7) 37),(R Z2832 u63 63)⟩,⟨⟨Z482,Z4021,Z482,Z482⟩,(R u121 Z1279 121),Z2226,Z3327⟩,⟨⟨Z701,Z4112,Z701,Z701⟩,Z1517,Z2362,Z3578⟩,⟨Z875,Z1753,Z2626,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
