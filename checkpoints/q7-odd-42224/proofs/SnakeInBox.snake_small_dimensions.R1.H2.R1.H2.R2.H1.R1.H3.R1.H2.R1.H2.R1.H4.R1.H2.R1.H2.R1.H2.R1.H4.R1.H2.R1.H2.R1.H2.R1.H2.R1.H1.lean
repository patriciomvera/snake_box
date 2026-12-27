import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2462735 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 4228341791) (lf 68726792478765) (lf 3408241)) (node (lf 14295408787) (lf 7315497029) (lf 958515) (lf 138553901154406)) (node (lf 15235080355) (lf 5973385289) (lf 69826438225983) (lf 15235080355)) (node (lf 12819226791) (lf 15504023779) (lf 3522857) (lf 12819226791))) (node (node (lf 1122313) (lf 11806492702015303843872) (lf 132507057823949) (lf 3539325)) (node (lf 1261056276323008520) (lf 16174948557) (lf 1859795) (lf 1261056276323008520)) (node (lf 1368103) (lf 14967070875) (lf 17249067261) (lf 1368103)) (node (lf 3959840787) (lf 1062977070778040516) (lf 3178821) (lf 3959840787))) (node (node (lf 95118293049477) (lf 1026932878649892996) (lf 69826572574823) (lf 126455380754476)) (node (lf 8117414157133615939724) (lf 981902380739747986) (lf 16577781975) (lf 8117414157133615939724)) (node (lf 58827831877675) (lf 16980353237) (lf 3326211) (lf 58827831877675)) (node (lf 94905178124558541550665754) (lf 1908841) (lf 3211601) (lf 94905178124558541550665754))) (node (node (lf 10805715081) (lf 128106595147973) (lf 62129856946281) (lf 126457259802696)) (node (lf 1318945) (lf 990910679573102740) (lf 16846250171) (lf 1318945)) (node (lf 97318390292645) (lf 14967087321) (lf 3408153) (lf 97318390292645)) (node (lf 4094009373) (lf 15638241481) (lf 3318163) (lf 4094009373)))) (node (node (node (lf 10872832132) (lf 11732696719070832476190) (lf 68727060930637) (lf 3359091)) (node (lf 1237015) (lf 14832771277) (lf 1007699) (lf 1237015)) (node (lf 3020202019) (lf 14564384969) (lf 141304358756543) (lf 3020202019)) (node (lf 401455) (lf 15504007331) (lf 3522861) (lf 401455))) (node (node (lf 9664798852) (lf 55530505183301) (lf 132507057627309) (lf 94568469331996)) (node (lf 102815008792731) (lf 1080978823225868432) (lf 8389566565) (lf 102815008792731)) (node (lf 11678310562) (lf 1810525) (lf 2105599) (lf 11678310562)) (node (lf 12550824099) (lf 1062977070777794724) (lf 3408201) (lf 12550824099))) (node (node (lf 918828892453707908) (lf 179227241021511) (lf 69826438291503) (lf 1523770)) (node (lf 4228112411) (lf 102762089264516544363790356) (lf 8523849851) (lf 4228112411)) (node (lf 102815948431523) (lf 16980353181) (lf 3547567) (lf 102815948431523)) (node (lf 9224227824150620029098) (lf 62129454243913) (lf 3391829) (lf 9224227824150620029098))) (node (node (lf 14027071633) (lf 8560262138234951729288) (lf 111225898279994892218925104) (lf 117661971955796)) (node (lf 2214830097) (lf 103367511432038939215052822) (lf 114852675792889672658419804) (lf 2214830097)) (node (lf 8707709974640019669132) (lf 14967054545) (lf 3375389) (lf 8707709974640019669132)) (node (lf 12685107357) (lf 7449976939) (lf 3424613) (lf 12685107357)))) (node (node (node (lf 2483200005) (lf 139650795946142) (lf 68726792233005) (lf 3449251)) (node (lf 10604437650) (lf 13758931085) (lf 111830139851395718072385586) (lf 10604437650)) (node (lf 6778298373) (lf 1777877) (lf 9445881521099733975230) (lf 6778298373)) (node (lf 925745) (lf 59930162274341) (lf 3326271) (lf 925745))) (node (node (lf 15944059559941) (lf 11953868503918762827780) (lf 139104127393965) (lf 125354795368476)) (node (lf 981871590655615122) (lf 5704933395) (lf 8523800679) (lf 981871590655615122)) (node (lf 3288653833) (lf 68725718556701) (lf 17249050865) (lf 3288653833)) (node (lf 1466517) (lf 131407277777123) (lf 3539273) (lf 1466517))) (node (node (lf 1302673) (lf 15436677319) (lf 140203907735783) (lf 1867876)) (node (lf 10805829787) (lf 102762974726248130400518164) (lf 8523833403) (lf 10805829787)) (node (lf 837765199746654370) (lf 69825364451415) (lf 3162383) (lf 837765199746654370)) (node (lf 9224227823600260169882) (lf 7584161893) (lf 3359063) (lf 9224227823600260169882))) (node (node (lf 10403094675) (lf 1794253) (lf 9445818464107210014928) (lf 126458199326806)) (node (lf 88521290514576) (lf 9076798002144061571222) (lf 114852675792886373586534460) (lf 88521290514576)) (node (lf 7449468971) (lf 1153043565163249824) (lf 3359011) (lf 7449468971)) (node (lf 139100906021021) (lf 15906726059) (lf 3408231) (lf 139100906021021)))) (node (node (node (lf 13221601413) (lf 8657559585) (lf 139104127639781) (lf 3391869)) (node (lf 1261025489326342152) (lf 62127843418185) (lf 2023603) (lf 1261025489326342152)) (node (lf 11611185285) (lf 14967087323) (lf 70927023841393) (lf 11611185285)) (node (lf 131953275027600) (lf 107598678058756990325784612) (lf 3440961) (lf 131953275027600))) (node (node (lf 9887797112474236461060) (lf 117111478853765) (lf 9298240007367613317292) (lf 1409068)) (node (lf 88521223397525) (lf 14698586323) (lf 2023655) (lf 88521223397525)) (node (lf 1333122667527847944) (lf 14832853149) (lf 3227907) (lf 1333122667527847944)) (node (lf 103366039732372) (lf 9076870068535266394278) (lf 3260747) (lf 103366039732372))) (node (node (lf 1187857) (lf 99135754527523827993837576) (lf 1080995317913796782) (lf 2080894)) (node (lf 12819095707) (lf 990910679573217476) (lf 16980598971) (lf 12819095707)) (node (lf 90671650296583557193433100) (lf 14967070935) (lf 3293455) (lf 90671650296583557193433100)) (node (lf 8389107771) (lf 128108608659657) (lf 3539287) (lf 8389107771))) (node (node (lf 1946329093) (lf 1679437) (lf 974965) (lf 131956697071716)) (node (lf 11208532131) (lf 1777753) (lf 1139548160517701820) (lf 11208532131)) (node (lf 12819243183) (lf 1859683) (lf 3375401) (lf 12819243183)) (node (lf 139100905906333) (lf 1941613) (lf 3211631) (lf 139100905906333))))) (node (node (node (node (lf 1204357) (lf 8523341883) (lf 68727060930661) (lf 3441009)) (node (lf 10537312389) (lf 5167947789) (lf 1007735) (lf 138554572243056)) (node (lf 15235113123) (lf 14564384981) (lf 115457138711704186634747998) (lf 15235113123)) (node (lf 16040452263) (lf 15772459235) (lf 3309867) (lf 16040452263))) (node (node (lf 73733) (lf 1441222253663879200) (lf 132507057823917) (lf 3359103)) (node (lf 1269787) (lf 16174948553) (lf 1859763) (lf 1269787)) (node (lf 6912532515) (lf 14698569883) (lf 141304359002353) (lf 6912532515)) (node (lf 1532083) (lf 1062977070778040484) (lf 3227973) (lf 1532083))) (node (node (lf 112711552966797) (lf 1026937276964839556) (lf 62129856897071) (lf 131952938975276)) (node (lf 8117414155484147122316) (lf 1744981) (lf 2105561) (lf 8117414155484147122316)) (node (lf 10994736874783114616866) (lf 14832803997) (lf 3350935) (lf 10994736874783114616866)) (node (lf 94905178124558541550600218) (lf 62129454243941) (lf 3244369) (lf 94905178124558541550600218))) (node (node (lf 11879456905) (lf 128107132035271) (lf 62129856946257) (lf 131954818023496)) (node (lf 2214846493) (lf 1761367) (lf 16846119099) (lf 2214846493)) (node (lf 130303739076749) (lf 14967087313) (lf 3424537) (lf 130303739076749)) (node (lf 8389107757) (lf 16175145161) (lf 3342687) (lf 8389107757)))) (node (node (node (lf 872488965) (lf 140200551866543) (lf 68727060930605) (lf 3391859)) (node (lf 2080563219) (lf 15906513101) (lf 1007667) (lf 2080563219)) (node (lf 6778298403) (lf 1777879) (lf 140204578824383) (lf 6778298403)) (node (lf 401453) (lf 15772442787) (lf 3359035) (lf 401453))) (node (node (lf 13422895236) (lf 55531042054213) (lf 139104127590605) (lf 1277980)) (node (lf 102814874558611) (lf 1728595) (lf 8389566549) (lf 102814874558611)) (node (lf 15436464295) (lf 68725718605909) (lf 17249067249) (lf 15436464295)) (node (lf 12550824083) (lf 1892455) (lf 3424585) (lf 12550824083))) (node (node (lf 253969) (lf 179227241136199) (lf 13503584177088541573166) (lf 1638472)) (node (lf 6375596059) (lf 102762974726248130400632852) (lf 8389615723) (lf 6375596059)) (node (lf 129205167038635) (lf 139103053652125) (lf 3178765) (lf 129205167038635)) (node (lf 9224227824150620029082) (lf 7584161895) (lf 3424597) (lf 9224227824150620029082))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 132507192107217) (lf 126458065109076)) (node (lf 270353) (lf 122610110882003) (lf 114852675792889672658419772) (lf 270353)) (node (lf 8707709976289488437388) (lf 14967054497) (lf 3391773) (lf 8707709976289488437388)) (node (lf 16980091067) (lf 7449960547) (lf 3457381) (lf 16980091067)))) (node (node (node (lf 78582687194285503361908741) (lf 8657559613) (lf 132507057873125) (lf 3187075)) (node (lf 2214780949) (lf 15906611405) (lf 2056439) (lf 2214780949)) (node (lf 11611185315) (lf 14564368585) (lf 9445881521099197104318) (lf 11611185315)) (node (lf 132503030849709) (lf 107598678076773038304280644) (lf 3350935) (lf 132503030849709))) (node (node (lf 24740957921293) (lf 11953940561512800755716) (lf 9298240007368016167084) (lf 126454307012636)) (node (lf 1286173) (lf 6107619411) (lf 8523800663) (lf 1286173)) (node (lf 3288637449) (lf 68725718491165) (lf 2105585) (lf 3288637449)) (node (lf 1548453) (lf 128108608643271) (lf 3162443) (lf 1548453))) (node (node (lf 1433745) (lf 15436792007) (lf 140203907735727) (lf 1884262)) (node (lf 10805829783) (lf 119311307530437) (lf 17114833147) (lf 10805829783)) (node (lf 1053937981860438178) (lf 69825364418591) (lf 3211535) (lf 1053937981860438178)) (node (lf 1548349) (lf 7047258185) (lf 3408215) (lf 1548349))) (node (node (lf 14161240211) (lf 1925325) (lf 9445818464107209818288) (lf 131955757547606)) (node (lf 1335331) (lf 9076770979996205891734) (lf 1153060609606910172) (lf 1335331)) (node (lf 4228243495) (lf 1153043565163184288) (lf 3227943) (lf 4228243495)) (node (lf 12684992669) (lf 16040943843) (lf 3457383) (lf 12684992669)))) (node (node (node (lf 13221666949) (lf 1441185969645944864) (lf 130307900350637) (lf 3416479)) (node (lf 1261056276323024916) (lf 62127843385361) (lf 2056419) (lf 1261056276323024916)) (node (lf 15369347237) (lf 16846135515) (lf 8658083965) (lf 15369347237)) (node (lf 131953275011216) (lf 107598678076773038304034852) (lf 3473729) (lf 131953275011216))) (node (node (lf 9887797121270329483268) (lf 125908377247941) (lf 1957999) (lf 102266124582956)) (node (lf 121506572230805) (lf 14295916691) (lf 2023639) (lf 121506572230805)) (node (lf 1333122667527831560) (lf 139103053766869) (lf 3252619) (lf 1333122667527831560)) (node (lf 1531963) (lf 8781695141208057757862) (lf 3293515) (lf 1531963))) (node (node (lf 3288473613) (lf 99135754527527676485877768) (lf 1144046262788374702) (lf 139650460008506)) (node (lf 14966579355) (lf 990910679573217428) (lf 17114816747) (lf 14966579355)) (node (lf 90673421238059478307651620) (lf 17114587355) (lf 3326223) (lf 90673421238059478307651620)) (node (lf 33539064438813) (lf 16175145191) (lf 3211615) (lf 33539064438813))) (node (node (lf 5704491029) (lf 5436448837) (lf 1007733) (lf 138553766936676)) (node (lf 11476967587) (lf 48934106603593) (lf 1153060608667254972) (lf 11476967587)) (node (lf 16040468655) (lf 6913040483) (lf 3408169) (lf 16040468655)) (node (lf 1135011022429847708) (lf 62129722712165) (lf 3285391) (lf 1135011022429847708))))) (node (node (node (node (lf 1335429) (lf 8523341871) (lf 62129722662989) (lf 3457393)) (node (lf 14295474325) (lf 7315496973) (lf 974947) (lf 139654083887216)) (node (lf 8338730055520019054755) (lf 119311441764553) (lf 115457138711704186634747966) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 15369789603) (lf 3391789) (lf 16040583343))) (node (node (lf 139273) (lf 1441222253529661472) (lf 139104396091597) (lf 3383707)) (node (lf 32437539397651) (lf 14027399313) (lf 1728691) (lf 32437539397651)) (node (lf 6912598055) (lf 16846119067) (lf 17249067261) (lf 6912598055)) (node (lf 1466531) (lf 1044961022799544484) (lf 3342663) (lf 1466531))) (node (node (lf 918828891648401540) (lf 1630279) (lf 69826572574767) (lf 138550008840236)) (node (lf 8117414157133615890572) (lf 51132995510293) (lf 140753999036632) (lf 8117414157133615890572)) (node (lf 10994736881380318601250) (lf 16980353229) (lf 3457285) (lf 10994736881380318601250)) (node (lf 105016045559963) (lf 57731273498697) (lf 3342673) (lf 105016045559963))) (node (node (lf 14026940553) (lf 128107668906121) (lf 111225898279995991999184944) (lf 138551887888456)) (node (lf 270367) (lf 103367511432038939215151174) (lf 2072701) (lf 270367)) (node (lf 6936768500368374268044) (lf 17248805085) (lf 3473689) (lf 6936768500368374268044)) (node (lf 8389107741) (lf 1080992019110461640) (lf 3514795) (lf 8389107741)))) (node (node (node (lf 2483134469) (lf 140200551866527) (lf 68726792429645) (lf 3506547)) (node (lf 5838659603) (lf 14832738501) (lf 811091) (lf 5838659603)) (node (lf 3020201989) (lf 14564384969) (lf 9445881521099734106334) (lf 3020201989)) (node (lf 7583703085) (lf 1053968771944571042) (lf 3440955) (lf 7583703085))) (node (node (lf 13422952585) (lf 55530236715013) (lf 139104127590573) (lf 102265050841116)) (node (lf 120409073885339) (lf 5839167571) (lf 7852564565) (lf 120409073885339)) (node (lf 3288653861) (lf 68725718605853) (lf 17249050865) (lf 3288653861)) (node (lf 1548467) (lf 108203214782563847118798918) (lf 3457353) (lf 1548467))) (node (node (lf 385041) (lf 127008023060679) (lf 13503584176538450182190) (lf 1736788)) (node (lf 4228112407) (lf 102762974708232082422267924) (lf 8389615707) (lf 4228112407)) (node (lf 102816082649251) (lf 9298154428528259072156) (lf 3195149) (lf 102816082649251)) (node (lf 9224227824150619963546) (lf 7047274569) (lf 3473749) (lf 9224227824150619963546))) (node (node (lf 82814444134824463330082835) (lf 8560262142083443753096) (lf 132507192074449) (lf 131955623329876)) (node (lf 10805829789) (lf 9076798002144061571270) (lf 114852675792889672658288700) (lf 10805829789)) (node (lf 1433647) (lf 1153043565163249872) (lf 3440925) (lf 1433647)) (node (lf 103916399599773) (lf 7449960491) (lf 3539301) (lf 103916399599773)))) (node (node (node (lf 13221568645) (lf 4228259873) (lf 139104396091627) (lf 3219847)) (node (lf 2214764553) (lf 14832738445) (lf 2023651) (lf 2214764553)) (node (lf 125905692565667) (lf 1777865) (lf 9445881518900173848766) (lf 125905692565667)) (node (lf 132503030833297) (lf 107598678076773038304280612) (lf 3375425) (lf 132503030833297))) (node (node (lf 24740957888517) (lf 117111747322053) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 85837127663781805736280084) (lf 5839151123) (lf 7986798679) (lf 85837127663781805736280084)) (node (lf 1333122667527847972) (lf 14832853205) (lf 3187075) (lf 1333122667527847972)) (node (lf 1548437) (lf 131407277777095) (lf 3195211) (lf 1548437))) (node (node (lf 1433759) (lf 1646665) (lf 140203773485287) (lf 1966192)) (node (lf 12819112095) (lf 117112149942421) (lf 16980599019) (lf 12819112095)) (node (lf 1053944579064422562) (lf 1576312102422495262) (lf 3244303) (lf 1053944579064422562)) (node (lf 4094124077) (lf 7584161865) (lf 3473751) (lf 4094124077))) (node (node (lf 1220629) (lf 1925339) (lf 9445818464106941382832) (lf 139652339056726)) (node (lf 2617548835) (lf 9076798002144061472918) (lf 1153060609606910140) (lf 2617548835)) (node (lf 7449468967) (lf 1153043564894748832) (lf 3309863) (lf 7449468967)) (node (lf 16980091053) (lf 16040943787) (lf 3506535) (lf 16980091053)))) (node (node (node (lf 13221798021) (lf 1441222253663977520) (lf 139104127639725) (lf 3441021)) (node (lf 1261056275651919880) (lf 1513254010118275088) (lf 2056403) (lf 1261056275651919880)) (node (lf 15369281669) (lf 14832853147) (lf 8658083953) (lf 15369281669)) (node (lf 1466419) (lf 130307766132933) (lf 3522881) (lf 1466419))) (node (node (lf 95118293082253) (lf 125908377182341) (lf 62129856929895) (lf 117659287601196)) (node (lf 6936696433977169445004) (lf 14698602707) (lf 17114783975) (lf 6936696433977169445004)) (node (lf 1400875) (lf 139103053766813) (lf 3285391) (lf 1400875)) (node (lf 34638576115739) (lf 9076843046387410583718) (lf 3342667) (lf 34638576115739))) (node (node (lf 3288473609) (lf 99135754527527676485861384) (lf 1144045712696983726) (lf 117661166649416)) (node (lf 12819095703) (lf 972894631594852500) (lf 17114816731) (lf 12819095703)) (node (lf 90673421238059478307651596) (lf 17114587351) (lf 3358995) (lf 90673421238059478307651596)) (node (lf 68723570860077) (lf 15638257865) (lf 3244383) (lf 68723570860077))) (node (node (lf 5704425477) (lf 6241787981) (lf 958563) (lf 139653278580836)) (node (lf 15235063971) (lf 5973401685) (lf 2089087) (lf 15235063971)) (node (lf 12819226795) (lf 6778806307) (lf 3424553) (lf 12819226795)) (node (lf 1564735) (lf 68727060930667) (lf 3309935) (lf 1564735))))) (node (node (node (node (lf 1335443) (lf 8523341855) (lf 62129722662957) (lf 3482023)) (node (lf 14295408773) (lf 14027432133) (lf 1007715) (lf 139654889193596)) (node (lf 1351717) (lf 14564384981) (lf 115457138711704186634616894) (lf 1351717)) (node (lf 1450033) (lf 15772475619) (lf 3457325) (lf 1450033))) (node (node (lf 598025) (lf 1613893) (lf 139104396091565) (lf 3408255)) (node (lf 50031738724379) (lf 16174948497) (lf 1126035161941164210) (lf 50031738724379)) (node (lf 1324114368627269666) (lf 9224371956933029675162) (lf 17249067249) (lf 1324114368627269666)) (node (lf 1466515) (lf 1062975421309026468) (lf 3375433) (lf 1466515))) (node (node (lf 918828892453732493) (lf 56630687899719) (lf 69826438324327) (lf 139649520484396)) (node (lf 4228128799) (lf 102762974726248130400632900) (lf 2056315) (lf 4228128799)) (node (lf 102816082665643) (lf 14832738461) (lf 3482023) (lf 102816082665643)) (node (lf 7010609527555859234970) (lf 7047274597) (lf 3375445) (lf 7010609527555859234970))) (node (node (lf 11879587985) (lf 8560262142083443769540) (lf 111225898279995991998988336) (lf 139651399532616)) (node (lf 270365) (lf 103367511405016791359471638) (lf 68726792364093) (lf 270365)) (node (lf 8707709976289488486540) (lf 14967087265) (lf 3522841) (lf 8707709976289488486540)) (node (lf 12685107373) (lf 1925227) (lf 3391845) (lf 12685107373)))) (node (node (node (lf 4630618117) (lf 105015844126878) (lf 68726792429613) (lf 3252619)) (node (lf 5838725143) (lf 15906480325) (lf 679987) (lf 5838725143)) (node (lf 6778363941) (lf 14564368585) (lf 9445881521099734106302) (lf 6778363941)) (node (lf 401425) (lf 64328745918501) (lf 3277119) (lf 401425))) (node (node (lf 1155085) (lf 55531042021381) (lf 130307497500845) (lf 117658213859356)) (node (lf 120409073868947) (lf 6107603027) (lf 2023543) (lf 120409073868947)) (node (lf 2617548809) (lf 68725718556749) (lf 2105597) (lf 2617548809)) (node (lf 1466533) (lf 108203214755541699262988326) (lf 3490121) (lf 1466533))) (node (node (lf 148437157003280) (lf 14362935495) (lf 140203907735787) (lf 1753174)) (node (lf 6375596055) (lf 102762974726246480931749908) (lf 8389615675) (lf 6375596055)) (node (lf 129205167022243) (lf 1826911) (lf 3326221) (lf 129205167022243)) (node (lf 9224218816401005428890) (lf 62129454227529) (lf 3539285) (lf 9224218816401005428890))) (node (node (lf 10134659219) (lf 181426532859980) (lf 132507191877809) (lf 139652204838996)) (node (lf 10805813393) (lf 8191327264458147414166) (lf 114852675792889672121417788) (lf 10805813393)) (node (lf 4228259887) (lf 999920078052524192) (lf 3522845) (lf 4228259887)) (node (lf 139100906021037) (lf 16040960235) (lf 3359079) (lf 139100906021037)))) (node (node (node (lf 11074117765) (lf 8657559601) (lf 132507057873069) (lf 3375485)) (node (lf 5972959241) (lf 1712209) (lf 2023635) (lf 5972959241)) (node (lf 15369281699) (lf 6376104027) (lf 2105473) (lf 15369281699)) (node (lf 131953275027628) (lf 107598382910851810972958756) (lf 3408193) (lf 131953275027628))) (node (node (lf 42334217805837) (lf 125908377215173) (lf 9298240007368015970476) (lf 139648446742556)) (node (lf 85837127663781805736230924) (lf 14430150867) (lf 2089207) (lf 85837127663781805736230924)) (node (lf 1333122666856742920) (lf 16980353243) (lf 3195139) (lf 1333122666856742920)) (node (lf 1351829) (lf 9076870068535266394310) (lf 3244363) (lf 1351829))) (node (node (lf 11678236816) (lf 99135754527527676485877828) (lf 140203773485231) (lf 2064508)) (node (lf 14966595743) (lf 121510330671253) (lf 16980599003) (lf 14966595743)) (node (lf 1417261) (lf 1576329145188302878) (lf 3260687) (lf 1417261)) (node (lf 4094124061) (lf 15638257893) (lf 3490135) (lf 4094124061))) (node (node (lf 5704425491) (lf 15705260236) (lf 9445818463007429755056) (lf 126459138850916)) (node (lf 87650737709102135901454371) (lf 9076798001593970114710) (lf 1153060609606779068) (lf 87650737709102135901454371)) (node (lf 11879702695) (lf 1153042465383121056) (lf 3326247) (lf 11879702695)) (node (lf 16980091037) (lf 9224444023324234498218) (lf 3539303) (lf 16980091037)))) (node (node (node (lf 7231862348606289805445) (lf 1441222253663977504) (lf 139104396091621) (lf 3473789)) (node (lf 1261056276323024904) (lf 1513271052884082704) (lf 2056371) (lf 1261056276323024904)) (node (lf 1026915284114751620) (lf 14967070931) (lf 8658067569) (lf 1026915284114751620)) (node (lf 3959840803) (lf 128108474179749) (lf 3547567) (lf 3959840803))) (node (node (lf 112711552868493) (lf 954875284611965060) (lf 69826572574827) (lf 125355869110316)) (node (lf 8117414157133615939732) (lf 14430134419) (lf 17114783959) (lf 8117414157133615939732)) (node (lf 32438613270563) (lf 14832804045) (lf 3293443) (lf 32438613270563)) (node (lf 94905178124558541550665770) (lf 9076870068535266164902) (lf 3178833) (lf 94905178124558541550665770))) (node (node (lf 5436088337) (lf 114912455614661) (lf 1974385) (lf 125357748158536)) (node (lf 14966579351) (lf 990909030104334484) (lf 17114816699) (lf 14966579351)) (node (lf 90673421238059478307602444) (lf 17114587295) (lf 3375385) (lf 90673421238059478307602444)) (node (lf 68723570860061) (lf 16175145189) (lf 3277151) (lf 68723570860061))) (node (node (lf 10537312403) (lf 6241755205) (lf 958547) (lf 131956831289446)) (node (lf 12013854883) (lf 5973401673) (lf 69826975227967) (lf 12013854883)) (node (lf 16040452267) (lf 7181492323) (lf 3457321) (lf 16040452267)) (node (lf 4228341807) (lf 68726792478821) (lf 3375473) (lf 4228341807))))))
set_option maxRecDepth 524288 in
private def p2462735 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x60c22d812907de03e41d1474d87f210ec232472989a2080c311c21d0c461c9625884410a091a462d586028c77109c27d462d804e0f5409d46258c86186e21282768c2b0f7418684c48c2715542b246118002160c0a1460f89ae183621882768c1712e42bf4607804e0f540c883cf0e5204ea2dcc1070d21156e0c585b883b7076c03d82f90316039c11285990ac6028401383150c95092e2ad824a895f181425782030e4512be30284af0e461344283834f06e11816262871b07820f741f186510ca619542f9c10f095a1c922f1c5e30c52075431645e587ae0e041d283a3051e08fa2f1c1d703c218ea2f0c3db0989175e087813a8b77127416d45098a86178a1d3c3770a120dba16fc1490eb609da148c1ab0eaa09da132c383094d059e0d581a90011031e063875902ce0a4416f40c785260a3c16f402d89c6031c0e5401f847a0ea41d3801f094200b413282dc8b6b13c4275832d0666132c2db45af8352073a2c9c49d05b90eee1dd8495077d031e057800880bf031c02f45418b2615022c8c5930b2115de2c985768a9f164c2a7426f8bc209ba027c5e1009d00062f080008ae7183c2b9459f8c2a16d229bc6150a6d153630a854c8a8b184c2a245818b3e16022c4c59f0b1116ae30885aa8aa3186c2a845ad8bca175a2b8c5e50b5d004e30380128abb181c30245598c0e17ca2aac6070b5903de31280f680db189403644918c1a12422a8c60b092109be2dd826e81ef15c407b406d8aba01b2027c559009d15162a8804e8a7f155402740138a8a004a000c53f000115062a080008e4712dc32c46fd895a1c8a36ac4ad0da90f3e25683ce8da712ac37e417382fe1d3205dc0bb02e518261ae83708a6f14dc000458b8c4a162a033c0670da506563128608832706540c980568ebb05240e4475b89c2072218dc31b063214423acc293052a059a3abc6ff09d91d56270814b03910d46227850e81ff03fc25342f586a60d4436242ef85de125c17a46df899213b22d0c5a104dd073622886df0e95071e0e6849f038d1d4e26485068ea30ab4165447588ea11dc149851587de09da289c5150926144a1a6c27306991d3e15682e68e9b0fd40a945a38c1e168a3a5c4bd08a20eda3a4c58f0b4d16f62f78578891716f413744818902122a3a3c1a303ce06e23a2c09f0e1e08923a1c343061e0b823a0c2dd0e7f12940dc46d5855a0bec11582cd0daa0e4a39ec48905951c9e11587268dff1bfc165473b824204e239cc4eb0d7211a236cc247075d17ae36c85ea8e6f12a42b3c40309d5158e30885628a9315242b345538aa6013a39ac22704b115fe1ee84c48a8f151c2bf4733809e16fc309855085130a2c14484fa8e631a6c09d457d8c2215f2397c11b03711a6e34d857c8e5b0ca4164472b83ae1caa2dbc5b704dd1cae073821e8d4f134c32c45c98d4e1722394c5e70af51c9e1bd8392879f08ac1e7839a8e4b0dec20383948e470e6424682cc8e4308ac366471f89261c7618a871b87c2131238cc301004e028238bc34f06e51c5611d83a68e27043409d45b983aa087229ec26f0a7a16e2388c04302d51a5624d83830d2a13ca387c69b0ac51c361c084c1049a0f641de470b8d3a087236ec395090e13aa2fdc4a90db917461a0831105c1163e31285d082e701c418e80b080bf017c09a813b02e614d602785510a6a16fc013829c8aaf013c10485570bf6163a382c49d0e091c2611d82d88e0f0e0411b83d907491c1616c84d509ae1c0e11d827686b30d6415e82ec8dbf126c28745b389a61b7a2d0c2330b66184c2d047018a6a16cc13746e7899213aa1f5c4fb09ee105421286e687d30fa41f583928dff18742e5c6110b95122e24584ec8dfb0abc19582ce8df70e141d145b58b6a09ba37cc1e703951bde105820d00ad1bd629286f386ba12fc28846f18292073a377c4d909be1a1a376c21103951b960e581cf01aa1b920f8c1f109ed1bae1f184c48dd31354373c4d704ed1b960be8056885b046c21683a28ad7186c2b540d786da0ddc06b80f08dc70a3c14684f28dc3134c27946df88a2143a36ec4c9081e13aa36dc4b90976094a2c3c15f0b0e13aa36cc6070c3d1b5e11b83a48dab17ac30385cc8da705e406a80568adf15242b745878c3e181c2c346d18c02179e30d85e68d9f0ae416d46cd855a0b32178c4bf05e1161630d85848d9710b427a45e98c2217a2355c47b08f21aac10e46c989720f5c26242218c460882363c0db01611b16027826f0aa618542da42d389420b4c1d246c386860b6a360c3df09891afe14784fa8d7b0d0416d46bb8d3a089235cc6190c011ade23285030d6b1acc2ff46ab8a0a188e35586228d67189431146b181ce0892357c117023a0022356c2b9094d1aae31285948d530adc17646a78c361582352c33109d9182630484908d4702140dc455b8b4a150e02785430ab51a86211811b074505560b5816701f6055234fc21f0d3b165c30cc61b0c310a9e15383728bdf18942f7438d8006001c08f40fd81fa0e3234dc6110b3114ee000804f0a6e18542a94539800214ec29c46998c0e17aa2cec5490b391a5e30d85c88d2b0cdc1a282768d270144029820e8d2301d40dc468f800209bc29c860f0b6d1a361a084f2869b09d41a6447f899e13aa168c0ef01da015a164c2c908fe0b42345c33d069609da344c23705b1) (ReplayFast.packedGroup 6 0x140e25485028a3314643cf47bd896a1ef23c7c5190fdd073625e81cc84af0f2412b42df83520b7a1b2c52706c901861f18060895f12a42574779899a1e3a1ffc4ab0ef100b6271802c878b12a41ff428d878a0a323ecc4bf0fb11ede29987b68fa30f6c3e847a783521e9a3c3c1a70f0d1896312860d883a18323b5c4190ed51fce0f680c5017e0104055800882f704740bd83a08c27184c04f47eb8296073a3f2c70f0135047e08f81b8869b0cd419f8276854b0d0427b41f988b20944152837506da03bc1a640af83f2107427d402d815e06ac003800304ea00b43f281ce8f7b163c2f787bd05cd1f061c083b708b609cc1f787c08f7318642774727844e0e92061c1ed0156030a36cc3c506f61b622d6c229045a1a3a248c63101061faa1b5c5ad09210da61b5836900d50ba6174843b0f710a36256872684830b7416d828d048113c61f984a689df13c423d84ee8fe3102c37344498962081422485048fdf12a4201879e8fdb01ec198828e8fd7002403f86308fd313640d181eb03951d5e0f185fa851f12ac3ab4243851e090a3f3c2db010200223f2c17d02a51f8e1bd83c307291af618186bc8fc30d6c26e85108f9b1a5c2f386fc8df3068c37c47ab856e0c0c1a087aa8e531474394418182fa0604082477589ba12fc3ba45b383e61a8a1ffc4cb07fe13aa246c2cd091a0e4a291c32d0f9913e629184bd0b650d2e1a5842509f11f661ae852b0a1905ee11f827302f51e4e265840109d51d2e25b87d888eb176c1ab43bf81be02421b2c4b707b60732177c35d05da0bbc24e82bf0122037428843198f860d9416d426b896e0c543ec4061862a14cc151826704d60054014806100c61e4c1ba831908e9073622881cd0e960efc1c4818102511f7e29987968fbb021436147db82361d6235ac6b50a091f6629484c48faf02743eac07700fa14da348c4690d2209723e9c1f30e7f021439f86c28e4b1c9422086b48fa312dc29384c48f9f18642bd47cd899a13b22f0c4b90bc11bae18986ea8f97081410386c48f930ff426584ea8f8f0f24123825a8f6f0f8c3db47c583c608723e1c2f305da037c03780908f831d643ddc7bb07411efe15682e48113022417747bd891a0eb21c3c387094d0cee19d82da88e30dec2f783ac88bb062c10d417b87be0e84143847708e205ec22e47bb803a08fa1d7c3c506f60eba3dcc34f0a19174e20384648aff12e4189857e875f174c2ea85e70aaa15641cc8259025e0eba3dbc31509891ed61c281170dad1ece29787968eb71d6c17347b18a42143a3d7c59904351eb61a0852f09ed18b60c8862c8e631cc411246ff8c92133c32b41df895601ec19886ff03bd1d7625d83070d5117360d4875c8b8f06ac05581ca88c714cc26283db07c6094212bc22b095a0dec18084b5048e1b5436685c70b9a17bc2aa83ad08c6095a01dc0b5016e032401d854d0aa5034e06980908f570b6416d801b04810dde15083768f53164c14685ba80f3008c03c80a0856b0acc15a868e8f4f053c082453b811e023429d47a3846e1e8c1d247a586ba1aa23d1c4a105b91e8635d84f08f3f1b9c35cc6b908c91d263a4825a8f3b0f3412384b504b2096c1138297074211c41bc843b0759140e257840f0d32187c27542458966163c35982e5048a140a257c40f095d1e6e25c83bd076e1e660c181288f2f12ec18584c48f2b0b342e4809c8f2714cc151831506ed1e4603d80e70e311e3e25582af06561e1427646098a520c2c30447838c66020c3c1478d8c561e2e04180088d9b0bf43664789896e14a438e478783e601fc0dc46b183221ac23a8c2fd0ea11e1630e85cb058d1e0e319807f00110df60cf837d0aa1077e26781df0d491e0622784db0a191dfe0c4820504391df62f38697045e044437e477b831e03ac1124779865e10242744777823618e23b4c37d0ed11dd615e84a68e27008c389477381d614fa3b8c023022204ea07ac13b01ea04e2386c70d077110160128127027104360ad815d021a00e21fdc40507f60e44245854105630ac403b82cc82eb119423481750e671ccc14e476f883e13ca3b6c2a106e51dae21582768ed3042c1ca4767804a03ac050476581ea049a386c121020e04d2260c27d04f60b22165c1f503ee18a213fc2cb04fe0b321ecc4c107b21c323b1c0e50402087a3b0c18903fe08720edc1db0cad1d7e2b981268d6f0f2c22086b68e570e5409a837902420ee202ac05500a2066235ac6b508c9076e0ed864c8e2f080c395461583ee13da302c2a108ed156e0468538848b091421d83b685130814103853e83b714bc14481da825b04b411243eb84b20e642f385a883b7192432a83eb03a607d40fb86390c56062c0ed42898a5e0a2432444af821e0e521e7c3ef08b10a260c883cf0c9e0a240e981f503ee18e431581db83b6039c03d82250b2a165c2cc86b30bce158c38c84af0c950a2627d84f7098e135426b86a704ee080c2598431051218e42ad85950d661c5c28343cf832212ec1e781d303ea07dc31c862b03b6039c03d82250b2e16642f385630c0a1c6432543cf832213ec27b83f909aa135c353820304ee10c421586390ca207542ad810f0e52165c32985e70c2a0f3c3254615897618523adc58f0abd1b4636884648eb30e041eb83a28eab1344392445b876e0ef40c1845a8e1b09341c0870d076e)) (q (ReplayFast.packedGroup 6 0x100c0c884c9095613ac310859d044a1dec30e85e90b961604103820507a21da439c80970ebe04e204bc097012a130429a470d89720f5c1c0870d0eb103ce07986568fff009c09c40f381e619523c1c7ff101d03ce3f880f28a6b009429a40f381e6194a02ac0550f06203e3a38119001202ac1e180c3017e010c01e86e509c606aa1e1c339068e06ae0d584e104ed03ce0c884c909560f2c2208293100e18e431583c303b2192402a880d020e046c0798650901b18ac3c3878d0e8d0f0e31581910cde0f0c324865100aa059403f878c8d3f039c34f480b86f6059a404c7910e1e1ac2149c1e30525201e0f286b1100b1a743524803868e0312311c1910c4505de28e820303ae05da3f8c51b0a3a1a0a3c2c34509e51d5e15682fb0f090a363ab840f0c3a17a414645d3831a174a334c757081e043c334478589560cc43c286a48eab179c3aa471183c61fc2352c4ab03ca1a9237dc2ad05f6090a273c4e70519186e19584ec878711041e1878e81d307ac074442381d6154a1d4c1170df5022e03b808b0c3505ae21183df07521c440b58019047d20061ef86508ff7018c3ff81648fef01f43fb47e5827a056a30dc7e504451426284835486970d2c32a84d709aa186c3fd434b8caa0d2c31547ff80fe1e2a3fdc62b0caa1a2c29684fa8e7b1a5c23dc47b0e791fe60c585d6801f01ec2b085630ad61a5c2cc80b70592089410f877f0ef6003c141818b007507c626c81f08d3f0cc434f47f7804602823f5c5a304610e6e11b839b0e0d1d0611b8741073705d416e433b85720cea1cbc39708fa0e6a3ecc1c90fb2073a3f1c3d7070212e407c845b08321d623ecc0d901611f161278004835706ac05587eb04ed0d2e296834b09ed1ec608c81b88d3f12ac0f2869f0dbd139e27382c6800b12e41eb80048f33062c3e240f9877a0edc07c87988eab041c1cc45e5883a18e2002c3810f360ef400280f90bc91cce10186488e53090400e82dc8e4312b439043bf8b760efa337c1910e51191619182c081d3079c32240e38efe038c10f80e9044912be1bd83c7095d0a26256822b075d07be26c81ee81d3063c14440e381c603a429f46698bd60e6a231c3d708c512ce33784b30cd11b56040808700111b4634284b30ce51ae61ef86bc83df07bc27a468989a61ec22c9c7030b2519fe35c84ea8ce3196425886528cc31964259864e867b13dc3f784f50c6e0cf432343e787ce1b12306c4d30a4a143215fc2bf094d0c26184837488570d1421586e08c130e14253460388a21f62300c23905c107e60fc80568acf120c23c851f0acd17b6294852f0d0d126e24d86528b5f198417f86708a070f4c1e38660897b194c0b1849b896a193a06fc2b701be0bca1dfc2e1073a13ca1d3c3bf05d90c1615b8304867b0cf43fe439585b2006c16d4305860a1a22177c3df0fbd0a4e0c6840b0a3109f618987a28487091c1724221881213ba0f6c191043906a613e86c483330794358417784421d520bac117023a05a615d800882cf078c281416582361d1a0b1c4bf05dd04d634e86e6822b14bc1a484f6820b0c54185824e8177078c3e2869d0bf5018e089874700ea06a40f6814902c6059402a83890176200c40084290332018c0828121030e0a2c0028167022a1fec12183f90c9a19541e88804825f147c28d868481e7100c36887e280ab015405d81ed0292058c3ff84290ca9015605d82790c1a1fec0f6800502ce05240b18115035203cc22f811302ca05a40c3805507f20a4c1458177020a126c3a381c9039e01d405c867f0dee01641bc81fd08be19dc28f8651095204bc1ca85ed0bd216742c08603044604d431680e502e904be32981110a3e07f41bd864d097a04bc09285af0b8a0e9c3008469053a182436a864e8b5f15042a1808b01ca088c3878098897b147c1d381fd0b2e15ec30082230272119423480e5004e110c39943a78bce0a341d3864a82ef05dc09542df8806194205dc1ed02c60524002816704ee16bc05482df09c20e2c3fd81a9000e044c0b2810503021d1c3fc812b00ce02ec25e84a70c120b02117c3d10952044411787f683330594082817703312016136864b004e0c0411581390af61a5c2f3848c900707b400281670292058c08a865084db0c541ee826c874f0c541d3460d800a059c400860d0cad20060f6814902c61ffe08981688ebf1d7c14447fb835216ca0b1c00502ce07b4021816305bd045608a821102d11c5608a842f0e29084620d87fa82c70524002816703da06a4021803d04ee1bdc1c585af09c203641088181030a058c1fb47fd883a09da2d9c1130b651fee21782768cff05e410846778cfe19dc1e586788cff0f1c1e8867e8ff306a40c082108cbf1fe41e883d50cbd1fe633c83d30cc51fde201839a8feb148426987ef89ea0a4c27b47c38a52191a3e0c479090613aa378c5290cb1059e0f680ad09c6059c378477d80fa1df2368c4410da11ebe1a486a709ed1b5e013864a87070e0c36b45af89c216ba3d3c4e3015a072a1a5c4f506960cf420ac41504ed1aa62be87ae8baf0f4c2eb40df856e1aa43e180df0482000c048479f895a173c2f682cd0b720e6235ec723098907e602981f888c712e43e044398db6118a219c2b70d790fee1c587a6833710cc1398438832f065c029819a871f0e3c1fd448d895a123235bc4b10d6d) (q (ReplayFast.packedGroup 6 0x32e0e98194815b0b0c27e852f015a05ec0ca86490352032c0b581ab8692045427d84d70ed506a609386e90d95065626c809682f707dc0f581f50c92032c0b5c6350cde18ca065c20301ce1e4406585630a3a166422e8642818705ac061864a82db049c13b40c38002194422f816d069608ac180852f00f61e440618561084e1a5c39684fa82db07dc0fa862b018708ac1e9830100f61e442b086970bce030c37e416b8c9602bc000414383a6178c09386e9025313dc04484f4824f0d1421884fa81971e443878716815f194432f852f0caa147406581d3020219240eb81d50c5618e41a48115015e183c27d410183a6136400784f709ea1fbc315833704ee07842f240f383fa1ccc26c81a30fd2072427b84f50fde0c741f8827681970644013852f09ca0b0c404862b069207dc0f8811503b613ec26a84d701c209dc39884310187043c31c40bf87be107c17786950f8a05ec1d140ad8e761b22044c41d0111025e27a84f70fde1064044c33704ed006e3e2830b0d91003e1a481f08003195c00d800107b612e4264851b0a660b0c3db87df098a1f1417c800f03c607640f28649012e01fe0448638801f0b0c3e28651001e0f4c325400f85861f1400780c300fe093c325863903e6146c1158779004e1a7c25c84c90956193c15680890c92032c35987530a0a0d4c21d83bb076e04840808379094604a43cf819502da16742c081a1033e1dec09b853f022214e2044c1f30346018c4068089036e138c0568339017e03bc37240c38a36132404b407f8a36062c05d8650801f132428d84ab03fa1ccc328864b012e068c0f483d30456003c3d386690111000600d80610036000403f81e303b20794324862b0ff618e203fc3df0fbe14cc32780c30ca60bf428d84c9055a1fb42558533058618ac32583df0a36009c03f859d0f32087431c8187023607cc0b540c385fa146c26482ad0fda12ac10282070e66194c325862b079a009c3fd807f0c7202f62c0818b0e26015203fc5b10bee18843ce83f90dcd01562ce85490b021dec07a85530a761f5a000c01b00fe01543ef83c10ca212ec185825106b2146c34f800103c607640448648813b04643a34089811218aa000c2510c96194c28d84ab045619a425d830b06b20b8c34f862b01120004324408983d218e4031880d023206dc00483c30186010c0d540558ca2146c34f8503013a074c0f181d90c9201543258301004e02243274055834618cc02a8640813b192c32786530a3612ac1158669004e0bf415684c9048e18e41448259013a1d3c2d385b10b521924359859d0efa0df422480f280ff0944264851b03fa1ccc32886530c96140c1468301004e18e404e84bb06160d6405e81e700fe18aa04ec64b04560dec255864f012e1d5c123806304b220343aa85a8811308ac25582ad048e09642d486970bce139a000c51b060208ac3bc8027051a0f1c25580cb0d661d4c1a78089078e0dec000807d0efa158404e40cb804e146c2ca85a70c2e1dec3b1877f04ba1b7c1e281a88003146c3bc84c90956162c35987530a0a11241a7844705da0aac3ca819500ee067c29b80010bb6160c1aa81430196070a079c77b0a7502f60f2800f8602146c00740618f6e1b6c03040978ca2192c327862b04561d5a049c0e50ee5006e00d865680a30f44180822b0c5a1f342bd404f8e4e0962022c7590e9a0ee200dc01b0ca900b60318782801f039c198800f0f21006e3f884c9100e064407983ab09fa024c12281d303c60764324804f07ae0e040d1801b07f20e843ac83a9023600740db80090c5200b405580970446038405e80bf052a09dc02284e100a6014437640978992201c093401b858613f41c083d70992201c0c884ab0972049c11180e101ca03ac31c811b02ca1d641d28075085e106c113801b047e116c18a83d904be08bc274832906de0d3c3a986270d2e1b3404b422f899212ac30b861d0d66172c28287530da61b342228508824f0e041eb84ab09fa0b0c2cb86970c72046c0b28759074a01d4217822700361b3411f83d9012f18bc03187870011022e310861d0c3e16042e5855d0272025c234404f8992201c0458403009d022e0d186310c7e018c248880e809f13240c884ab07a21ad421f8445009e0ffc274832b0116088c07280eb0d89022e0c883d10b36157423484ab0b2e179c3b4822f0b3215f426486b5088a013c274832b07fe10fc045848b0b3e15dc2e084050539013e1e881910c42187430f859d0b02172c2f4855d04461da423480e501d6025c09c804f0aea049a045c4c903220f4435a8445087e12ac18080270456181c348810b05320a6c12484e9065616dc362853901ca022a124c6170c421874359859d0b561d4c111825905ea0394125424589920644255821d0b2a165c2cc86b30c3215f428286e7087611841fc84030e1a1942049c7f10992201c07981fd0406192404981d303c618ac31c81a30f4e01fe031880d0232002403f83c30522010c061409389720eac260865107ae024c1fc840b0eee1d62049c3ab098219441c08207040a064426484ab09fa13ac30b86210c3a187c2c7859d0b9615743bd82250a8614642d285c507aa092432583d90c9e0ab417e82450e9e1404049846704fe0a7239dc10508c5146626484ab09d618742e586210b02146439c843b012e14d639d83b88983) (ReplayFast.packedGroup 6 0x1843f8818d043a165c2f38619017e19ec20383d1021e0e5a074c1e90c56079c0e9800100c2039c07980e90c7e038c32140f38002018432a800100c21fc40c682250b3615742cb86190bce02fc33d840707a2043c0b384690ba60e5c01082970882089c1368680817f17ec32840ad83d2079c314409783d218aa022c027017d00060008097008a02b4183852f08660d040da870509ed02b604b8045015a193205fc1d503e1025e0228001017e0c2c29684fd0696025c18e40bf80020114185852f015e025e15b84330f560d0416c81b50d7d000607980450286025c32484fd000202fc188825e800302b412784fd00020a343f1864b09fa198426880270caa18ac28e819101ce05dc2d782048003093c27e800108c605ac337866a812f13640f5852f012d050e07980450352192432581950a5e0d0414681430a3a195411180270c56039c0eb828f8ca207c431c422383ea18ea0a1c195051a13f433081a9004e088c31580e7050e14bc268828f0286087a147c341062214bc2ca85990d66158c28380a1069e01d41b6833b0b760a8420a868c851b0c44065849d0fb9088e111828785fe193a111c4d10caa009c27e866103220814073862a840b0d04188852f044616542cc86b30ac6141c050834f00ea0dc41b685d1050e01a415441f183161aa42eb400185f6000433641a989b207ac3d6819589fa0bd2079c045040619240f5852f01e504d60d1813483070c0438c87f700ee15020bac32b055e0a3a0b3c10f056904d60f486a2824315142df829e808b011432b40df86fe0eb2027c311056e12ec3ae83190f2d011618b80df02ce19240ec8203009e04d432a851b032208742cc859b0afa1574325819107020f5c25c802707aa0114316404f83b2013c32981950ca9013e188804e808b04e408381210089059e18b80df02ce0c440ba8135009f0f7c1778183092a125c35087dd0c72125428d818b0c96194c327862b004e0f3417f824701ce08943988599020e16ac027417583e2195418884b907ae0e040d481750c7106a60d1811b02ca0e9416a82d7051a129a0bac19107020eac28d840b02ea08740d485990c961aac2be802707aa10ec29a41758322192c01383d502ea18ac07386b10e6216642cd81090afa157409c8469053608120bac7dd03d205d439f41f18caa132428d82930ca6188c31c81fd03ce05940438081001217340f884e109c609da149c6530816064427e867104a2132428d83cb08821adc325829308ca0d3c23e85ff0eba17bc14a864e862f037c27e80af05de0bd6330831c81bf037c32b42b583161cc206fc65101be0ace0ec81670c9109761ca87e682cf07940f1807e81bf192c06f816706a5092e3ee862a82cf092c1888653026a19540b3862b020e043c3e986388497038c32a81350ca5059e254851b080618b43e786e6826b0c4412e40e38952146c20181350d61037e1a983ab04a2037c071864a81bf0c1c25d80de81c7146c264816701c618e4315808503e6070c18886c30e7e0aec096c1190011038e07184b10992146c096864e81c7038c327412d848e0bfc08581110952039c09684eb078a148c1c8840d0b6e0ad41d78539011a0b9a096c6170c4217bc2ce812d040d04de18b82b305c9038e12382ff004e0f1c1bd851b01ce1cc40c4818f01c60cb4199824b0abe15e403c809f026e048c29d424b8962146c2f786b3075a111c17a87cb0ea5038e07382ff004e12a4264851b04961b7c11686170c4217bc2ce8549040e038c04f81230ab50d4e05784fd063a0d2e29986710cc20c2c2f040af8c9a02bc32a431d8002193217dc4fd096602bc3684295848e0a52166c5310edd0a5622083c90759007600e8008840b08143af425f868214bc12f428d893a1384271870305b1097e0c184930edd097629985e0830714cc360412b829e0fec1fb8183025502ee0c580ba849712a41e3837b073217ac2764167878e202a057c16708be13f400086710cc21ecc1ee83d7015e192a028c07b07a20c04115879100a2158408581110d2e179c166848d055e0e3a0b6c0730c89059e00084fd0ce2195c23c851d0322059c39986490352076431c821d0b2e18643e0856707f21f6c32841678a3a00042418657100e11e40b381a900fd059e28e8483100e18ac0f481a309fa1984338847908be07f427f87a702ce19441eb838107b2192c1ea82930c72046c0b641678a3a120c403848507a2059c03f424982921f6203fc07f0c55091625e8670847f12a436e40bb8a3602ea117c0630fe5084625a86fa840f12d436c41f1870a1c520edc5250855073e25b8688838706942d941ab820a10e204dc0e700f6026a020c2770082200a0d4c1e3031a1c2c388419583b219ba0bdc44103221e3a0b6c2110745039618a860a819707dc08a40c381ca108a007c2fb0e410006000852f01860c543058061001e1c7438f83e1092a10b40b681d3019604542f1416d8a5e025c0f5811f823e1922007c0010a5e030c18a860b00c219dc007864909a2080c0bd81d303aa050c1a4811509f6135426b83f90c4a14740c8872502da19020bdc52f062a182c08fc6550cde194a007c52f09b2003c0f584f709ea1fbc19b87fd086a0fc40d181cf0fb2000c0038071023d030e00080c3015b13f4161816b017e02b432540bf8a5e02fa0b5c52f03a606a406581ab0bc5)))) (q (q (ReplayFast.packedGroup 6 0x1f42cb85990c3215f407487c90d1e1b1401280f480770bf429482790956195403081ab0542192c1b280270ca60f34123803b09da13ac1fc803f044a16642b185ab0e320b1412c403f830e063c23b8177100100ee01386210c3a16742d5877b0242096a01ac529098e0c2c1ae879702c6144c1e081ab076a10ec32a825103221c7c16f867e801b000432c800b0c9208040ff81fd0002003428b851f0e4614441a7850f00da19543f0835f05fa01842288453089e192c329805704ee009c1e682470422016413c85d50242155412d400d801619240fe800b03fe0804000872302d614a4288850f0fc20d3c1af843b099e0764255864f055a0bf40ef862b001a18e40f9803b0caa064401e867f07f210241fe84030ca2046c3c487590c96194c0138211005600d42ec403d87820f54135864a8077114c227819300ae09dc01e842902a900360ec84cf055a0bf40ef84ab031600ec32a840b09d6003435d403b85fa0184228864b0ca6009c1e68211017a176201ac07d00a900ae0a181750d89003625584cf03b213ac30e85cb0c42162407580c30a9a00340ae804b0219003626784ab028204fc3ea81668017000400580f7042e084c28b84ab03fa0004161802b025e01843338301004e003431b807b06621e442b086970ea20b2433a822b0075003639181a303d21e9c2e381cb039204f40068009008200d4323400d815205340a7810304ee015c16884a7068e0a9c00682eb02d900d60418035037219f4083840f0bae056c2c2857a80570864109851f0a2e068c25581fd00020b0c021802b03ce1c8c288850f007e001c0b981d1014618ac03d8331016a15b42b185cb0ea21bcc33980610e32197201fc723034600fc0e881730206129c18f816b058100fe19086c68057068c0e581c90e461444287832101b605fc1fa80b1000e054c001807100e60a4402b872f0372129c01f816101fa0ec4262831500560da2021c1a303fa00040f485c70086173402080088087068c0f482c30e4605ac011404181061ec2005c00b03c607940e981a303fa000402084df0086191c31b82d100c6051c0e380b9015604b40dc404183fa002c0f2862b03a6171c0d187a70392078c0f286390b9a052c0a382d10f1a01040044035810604740dc400b8016039c01a807e808702b426f84e109c6191c31b827700c60d1c021822f018201c43c540358016039c0008097006a0b8c0fe815703460b0c32c87230de2008c315404b865e0a0c163403581ee07f404c402389be1e9c2e3850f03920b040b98103094d0036299837680170034198807b001612ac011822501921e842cb840f080215ac34b8619016e03a43528035091211ec16783010b41003600584ab0002008c11285970b0a186407487930192016c20584eb098e025c0d181bb03fa072409e815d02b6122c006854f0b22012c01c405b80b60bf40058023019212ac11285970c321e4c07485990ac61a5c2c280010c5607a402e80f789be1962064c4ab065e10443d0405d834606ec0fe81c9027a122c02e859100970134025820880bb122c02e85b680b7008c11285970c32002c25581fd0002016c04cc65900db05ac327405d8b46153c25587f7007205740ac840f0212060c29c82330561016e26384df09d619d4342840f00770bbc33e40238316002e0fe807f0046165c005816f0449008e198807b0956000434b87510075002e0dd807f066201ec0fe800100160bf401d8597044a008c310856f016a02dc064805b0aad008e00081fd00fe01ec0dd800b05fa00ec2cb82250ac20cc40d184ab0d4a120427784c7090e1224265818f0322155c08f80c9019a079c05a8099039215a42b681330262008c09e806d0b9603dc14082ce80770cc42b58619016a1a9405184c70df2191c31e87c30de5002e198807b001608942cb86970c3211ec352400b866201ec0bd86210c3a15242b785cb014202dc164805d00160a0c01d417b866201ec35284ef08f6173c2a4856f014202dc02e800b050a00ea0bbc0e9078a1b14197840d09dd05ae29486f282cf05d413f86c4828b050c2558191044a165c30c80e90f9203cc36241438ece1c3c3bd40f781d2120407b868e823f191c321863d09be14ac37940e9895603a2079c32f044103a6266861a81c7057c0ae810907da051205dc6050f760e8a057c4d7066e0b32014c3850da9000601480bb00020184057831506821eb424e84d509ae019616c804f846a09da014c65705660004014835300ca0f74126804e80cb000403080bb00520d4c074830d07c20c143a0834d036e0e0a014c001032a0c4c01480650e0e06dc1cd4065823e00a400080610fe2195c00080610caa06440328733043a165c30c80f30ca1019600083dd0972064432884a901c60f4420180f30f1e01fc310861d0876043c2c085e90e5500a600080bb00c206541898253023e03a41f0823704d2099c0328741010e00a208fc2b30cad03a633b80e90ca903ce264873681d3194432b817b0ca502ee1a98001017614bc2bf81d303d6018408f40bb86a6000405d81b307c20c540da87a2817700040308655017603a4324800100c21fc432b84d10406074c0798191043a165c30c87370c7e07cc31840f389a21c5c05fc5970c321cdc32840bb81d2192410181d3000201840ab81fb010a1d0c11380bf0d0602ec33c40bf8002) (q (ReplayFast.packedGroup 6 0x136c278850e807b01bc069403b896e1baa01cc4a10716019201bc3cd0ffd00d62d185c2806710f406f402d860e093a015c27104ea10d2014c40f047d009618982dc80471abc383402189b60e1a007c1a303ce046c0b2800f026a020436a86ad0491003e014816480170c0c3d2400380020084001800f0cb6076434386a70bda002a007c0010042000c011863703ca1a1c0f086470dde074c297800f03dd008e00080230d4e032a011c0210002068c00181d30d0e078c016864680430094011800100421a9c001864903aa075c01b40258006008429081008047008400086a70006074c08a40218cae0acc001401b80021962007c4f7024e0222001c00100061962006c0f50272049429d400380021c8c00680e7000614a400782f906020bf43a5801b01ca178432e866306ba00ac01183b50cca143428f84c70071006e0008723001e0bf4180801b0c9e0084353802480430034073800f05fa000439183010036193c00182c30cae00fc32484cf00a600e200dc52903561edc015865c801f003c294800d05860084072801b0c96195432884ad00a1008e294835d00561e5c1da860c8043003c00080410d4e14a4391800d00f6039c001802500661e2432786530caa19440c884ad0436165c34b85e70ea2008c0104033801e003407380030c9619540c8803a804b14a41ae830b00561e5c37a860d04a206141e7826309ea0dd40f58032801f0104006852900021a9c012803d0e461edc03d864f0c961e440138561006a1a5c3c0800f04ee02bc32840418cae000c00680e700f6010c0298040808714a4000872300f606ac3db802b0cae12ac198864f0ea2173c2a4805480830cc410f80390e7a165a012c6f506ba12fc30681850f02180c01e80410066083c01280dd04a20bdc15e8276808300f425f835d0f021bd413b8337057a0c9c0e284f6807b10943c2403b84361c3c3c84039900a087a019c0d5041d0036019800c806f149416586290fea04a2019c0010a4a010c31540258a560a8c1ae830880470f2c2f9400d8cae18ac02082e3095600043918003058614a400686550a3e064401e80250b2a165c2cc859b0b1e161430c857d0aba03a43e480f304de1c042fe854b00660eac01186ff0e6e016c3284023834607a403f81570816008c23286f7089a01640b8810c806703cc07484ab0f9214f42ef87010a9609bc2c1852905fa0ab417187230586126c32980330dfe1cdc32887890c96091c10882e7019e0d5a019c1bb034607a403f815708161c4c01184650dee110c02c803901c5009628f81ec801b14a417e82e300021c8c00182c308be06ac03083650936192c3298027048e0f3401a80330076137426d8277004a003428580e1006e10a4210828e8077192c28685110876113c229869305a2015c00680d904ee0ce4193837309420a5c236846f08d6096c05d85a708e21942019c4df006500d60d583650ca6091c171849b0a520d3c1ad87bf0baa00ec14485550ab209dc3288413006900ce286851108a61bdc168803280830104024864e80b71e2400d404980021c8c161803f0c920124029c51f0ca9012616185290056012426780030caa064405f821c8097184c12c40498a521e2400d8250808314a40d5802b0c9d00fe26f816b0a521e5c185835d00560834105850d076a07e2019c03306720a9a01bc00d0542019c23940338a1a113c13b800d868e1db2005c1d303aa075c19e40038002196400580010d4e000c0e981fd0e4614840194003801a000c00540338a1e13dc18d803e804318e419481f509ed000e29084b70006010400086a705fa07f4288850f006619240ff8201009618ac073809b0ac21f84010403383461fa40f581c906421fbc1fa827680070004353852103fa073c025862b01ce1c8c28880cd00821f8401f81eb0c9207fc0108561035a000a010c521007e07d431c804b0c5601ec2b5869700420ca41a280b7016a09dc0198037014e0f9a010c521009618ac03d84f307de09dc0ed828b0ca2014c007864b07ba09aa001c0010d4e148401f81f506be012c315807b01ce1c8c22f82fd05c60b0c050802100b609cc1f783f308ae1b84253805706ce0d8c16080030092065c035405b80021a9c290804b0c5609dc371834503b613cc328828b00a609b402ac7910c95014e315807b08be194c22c825700a6192c18a80d6807f1fbc01f404b83ee185427a83ef0d15010e0fb87ae8083000435382e303fa19543918521039e13e4288844f0ca6126c1a782fd00c21f843258277004e00ec108400d8c9e002c0fe800c807f145427a400d80021a9c37a400b8cae000432c800d03fa002c28b851f09b61374012c4ab04ee195403081ab0c960d9418080270ca600ac327849b007608441a780250c5601ec19887910b921d42012c2a1068e009201dc2470baa0a242aa85590ca2108401ac3df0f3900ae1858162804b144c1b9845305a1002e0058649001a136c26e827704f208040ff81d9098e12ac0fe80350c9e0ab417e81df0c560d1c01280e101d600ec01e802b01d21f24362402b83fe024c2b9821505fa08040ec8621007e00ac03e809500a900fe310858109560ff433f8739011610f43b2805e80770bf429482790caa048403081ab0542192c1b28373004e194c1a783cd048e1d24108402585fa09e4255803b007a06440a2822500ee) (ReplayFast.packedGroup 6 0x193201bc723006e02ea019c2470b1e17bc019804a811f02cc06c40478166011a046c0ed0c55022e077862a810b0d24315408183ee18aa03ec50d0cb101ee288865880f3143c32c407186be1962037c06f0cb101a622b865880cb082c32c406389ba196202cc4db0cb1013625f8658809712d406140498716024a021c4a5019100fe28f8198807b1364065402d8db600b2012c32906860094277403b86b6196201ac77b0a8e06441e8862d0ee200d201bc35d0cb100c60c0820e805303143154027879a0f2c331402583ca18aa010c33f0e110076042862a80370d0c3154013834a1822008c1e30051003e00d800f0c960044003800d096e149c27e804906221ae432880270145004632b852709a6000c32683110d1a00842128414801f13f418a80bc80170c4c12e81690daa1802003c01b0a52001c0e980d7019a0344324800d0622002c03d80710cae133c009400b800e03443158007019a195c00d84b70a52003400381d301a2035c32481b509fa0c4435e83c10042133c007800b0ca2004c07384a908be00ec32586d70022089c170834d0f020d8c0574011848e0bfc1bd84b504b2012c1f585a70b5202340858111016e17bc2f38537009a0eb42fc83e90895003e25b8529062213f435c871b00a202c432a851f0322193c32580e70022136c2c94007803614a427e80070d4e0a94006c0030c99001e32b801b0a52000c3268311004213f435e83c1003a12dc00686490346027426f800f000e1b540b48241094e095405e83790c56195432880e70a3e022a010c35b00d1003600d85290006193400e8311099e0764006807b00e2004e31586550ca2147c39b869d033100360ec84cf0042006c27e85290006193418886bd0782007425b862b01ce003428f81910332165c2cc86190ac615f42d587370ca21c6c32586d705fe00dc3e3874501ea01e414d853a801b006c29480030c9a0c4400e80210c56039c25a81d9099e13f435e83c1096e19541ef803b0ca2192c36b84a906f60bfc123800d03fa07fc100802500620aac021819f007a06840098058806300c403a81b1014200fc2b2834d0aaa1cd416c403185b606e41a6849f06a100960db80d301aa05a43944013833a0bfc01281b90bba01d429c80a1006208b408880130ac9010e25a8551019e17c41a780430759009617f819d037a06e403a80a10abe15842c7856b015202d41968356801b091c17f80e7096a0094103800d024604940ce848f007a01640c7821b0b32158c2be80a10b7204ea02cc24705fe0dec29d80b7045a0faa01ec75b013d009617f85f70bea16742a485710436027c12c825b031e062404782290241003612382ff06f612d410383ad0246049400681bf038202940538024801b039c2c6858b0ac615f42ca8079013e086c0c7800c804b0fb42d6861102220faa010c01b00061934010800b80b213f429483110d7a12dc327800b06ba0adc131826106ea0bc401e802480b30144058864e8043006c29480030c9a0c4403e80710042068c04e80630daa05a41204021803614a4001864d062213f435e84b70c9e002c1ae806500b202541ae82b70eea144c01082f101ba083c048817d02f20204063827680c7137c0314095893e030404a401d8622034407c8343010a03ac25282bb05c200740dc40f98686021418882da81e70004378402b82ae00aa057c0af0c71027604e863880c7018c31c4007800e18e2078c1570719003e007863881d7070c31c40e982ae065a063c0c70c7103960ab817281c7055c21b40df82ae10d2023c157008d036e0ab815081b3055c0fd40d783ce18e206ac1130c71034e08c863881a307cc31c40cf86d60b92066c1f50c71004612382ff004e0f540668731044a16642b1857d0b56028407a87c700220a6c00640378312049401b8760816f009c1e6810b022214ec0068125016d033625a809f0abe163c17487bc801b023429c808f0a7e062400640a381461fe2057c417015d02f629380bc819707ac15240878472021c16e40c98d5e06e203fc0ad09ed0106189804103661d02024c049005a01fa061c2ff048e04dc17380a90b3e023c23a40ab81560c9a060c0650a1902c618182b7097e02c205fc1a7057d025625281a7012902f61f186bc81770c2c17640358aba1a641cb803508d102be227878106be02ba002c071020a0c5400240378d3600da05cc1dd08fd02de2de820681630d7417640af832611ca056c0010d4d02ae1918325094d01a626e82b9066a0dc416d8069064e021406880f080470c3c011406986e201a41b640a9896a090a01dc527007500b603e802d09890276043809c806b09ec11880350539028e2bd85e7095d022e0f28191080612a435887a10b2e166419985e70c3215f41c985b50ee21faa031c05f00da1ab40034023804602040454007800e052403187d88137055c0cd409980aa01841d24095874e0bca011c0230ca50086010865281270eac095408b8736194a044c0f90ca50016002865281070eac122407f839a194a03ec57f0ca501ee3e8865280ef1e6c32940738eb2194a038c6c90ca501be22a865280db0e24329406787560f92032c3b50ca501861eb865280bf12e4329405d877a194a02dc3b70ca501661d9865280ab0e04329405187560942024c3db0ca5010e21d851280830f8413e40298c32179c0878028807f))) (q (ReplayFast.packedGroup 5 0x160028007001e000437886550816147c18886bd09ca0254009803f0b2e186401282db05c216ec0048019007200ac022808f009205a2009c005000e004400780010de2014401b86550816147c1888083004e062c0f1801b04960b8415582270c961b5c32780930d22169c2d4829900661ee2008c0410022016436a40038002013415b800304ee00a401e40098576010a002c00901e60012004c05500a6017c00480ad0a5e1314016808900ee0174025806c8013017c02980550042000401180130062022436a8009005a093c26180bf0f5200a2009c05f00a6001c000802300aa0084007804f00ae00bc07183ef0052016c12782b7017e004c0044021803200d401d40038042000a02cc7b50005004e00980028047008c0014005800a000a021c04300050106020800280ab0154001405780e6000a029c0610005013e04c800280970b4c0014047877e000a022c703000500f6132800280770e940014039873a000a01ac11d000500c608b8002805f08ec001402b873e000a00cc23d0005005e1c2800280230f84001400b80c600ec19a82b90155000e00086f1001e195422f8003001a004400387230622131401786490016006403386570d4e0d04346807f07de06d400b40198622117c037834d0cae1a9c346807f01be06d437182e0801700bc188872308be005400c86570d4e0d04346807f00f201f4005802b036601c401c803080331c8c07386510cae192c3538019008900be01e86568023000c3288011001e1952014c06300b209da00bc30f012209dc027833f05c1004628f83d1000e00442cb803e8007011c32b800f000e000c3268053002a007400d81e30ca2103c0c5810f0052192404b80f7002e0384046808b044a015c2cb80650b0a1f940e4402983c6103c254810f0172188430f859d006a195200bc01503c6194420784a90316043c01481b9005e03c400b815f0b0e00242c284c7099e03ec2cb8649039207f43cc40478d4e14bc042808109ed007e1a0807e803307f403c4015800e0274000804b034a069c00480030c9a1b54252849f09320cd419f8277001e03cc00a809b07de08f403e836105b900560d181a500960004001864d067e069c004833504ee003c00d86d5094a127c24c84a3013e0fdc0378069002a01ec349804706221af404381af003e019a00ac1a500960004001864d034e002400786d5094a0d8c1b3807106c2015c16e8019002a03a4035409f834a068c24f849901b603940be8078813b012c00183410c99012e0d280030c9a069c00484a5072a000c025409586220242036c06d01fd024e12382ff04b1024619a86ce806f0adc01b404b8622) (q (ReplayFast.packedGroup 1 0x5400486d5002e1c8c008800b0006001a004c015000a0be404880030022001e143864a800b003c0088655000a01d400e80e7007e16642b186d70141) (ReplayFast.packedGroup 0 0x6800100061bc418886bd0cae007c1a081b5008d000e00282f90002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462735 : (runProg 6 (evenMask 217) (s2462735,get4 s2462735 0) p2462735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h48 h90 h92 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u90 Z1424 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u12 := (R (R (R Z3943 u27 27) u76 76) u91 91)
  have u20 := (R (R (R Z3982 u27 27) u84 84) u91 91)
  have u32 := (R (R (R Z4035 u27 27) u91 91) u96 96)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u112 := (R (R (R Z4043 u27 27) u48 48) u91 91)
  have good : Claims4 f s2462735 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u32 Z1556 32),Z2762,Z3827⟩,⟨(R u90 Z476 90),(R u37 Z1911 37),(R u57 Z2918 57),Z4160⟩,⟨(R u65 Z853 65),(R u12 Z2238 12),Z3231,(R u65 Z853 65)⟩,⟨(R u71 Z1172 71),(R u121 Z2516 121),Z3515,(R u71 Z1172 71)⟩⟩,⟨⟨Z141,(R u32 Z1630 32),Z2791,Z3879⟩,⟨(R (R u12 Z572 12) u28 28),(R u112 Z2051 112),(R u121 Z2942 121),(R (R u12 Z572 12) u28 28)⟩,⟨Z917,(R u101 Z2317 101),(R u124 Z3291 124),Z917⟩,⟨(R u57 Z1254 57),(R Z2588 u122 122),Z3632,(R u57 Z1254 57)⟩⟩,⟨⟨Z290,(R Z1761 u97 97),Z2811,Z4012⟩,⟨Z702,(R Z2112 u97 97),(R u121 Z3039 121),Z702⟩,⟨Z1032,(R u112 Z2367 112),Z3327,Z1032⟩,⟨Z1470,Z2647,Z3690,Z1470⟩⟩,⟨⟨(R u71 Z365 71),Z1847,Z2860,Z4109⟩,⟨Z758,(R Z2169 u122 122),(R u121 Z3149 121),Z758⟩,⟨Z1103,(R u112 Z2462 112),Z3433,Z1103⟩,⟨(R u32 Z1514 32),(R u124 Z2687 124),Z3756,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1579 u27 27),Z2767,Z3833⟩,⟨Z493,(R u101 Z1933 101),(R u57 Z2924 57),Z493⟩,⟨(R u20 Z865 20),(R u112 Z2254 112),Z3247,(R u20 Z865 20)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R u121 Z2529 121),Z3534,(R u32 (R u20 Z1187 20) 32)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1724,Z2795,Z3961⟩,⟨Z628,(R Z2060 u103 103),(R u57 Z2951 57),Z628⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2329,(R u124 (R u112 Z3296 112) 124),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u121 Z1279 121),(R Z2593 u122 122),Z3653,(R u121 Z1279 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2824,(R (R Z4034 u27 27) u91 91)⟩,⟨(R u7 Z719 7),Z2139,(R u57 Z3106 57),(R u7 Z719 7)⟩,⟨Z1054,(R u112 Z2371 112),Z3339,Z1054⟩,⟨Z1495,Z2653,Z3708,Z1495⟩⟩,⟨⟨(R u71 Z369 71),Z1868,Z2885,Z4132⟩,⟨(R u32 Z772 32),Z2195,Z3179,(R u32 Z772 32)⟩,⟨Z1127,(R u112 Z2466 112),Z3451,Z1127⟩,⟨(R u90 Z1532 90),(R u37 Z2703 37),Z3778,(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1604 u91 91) u96 96),Z2773,Z3861⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R u101 Z1938 101),(R u57 Z2929 57),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u20 Z880 20),(R u124 (R u112 Z2261 112) 124),Z3260,(R u20 Z880 20)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z2560,Z3612,(R u32 (R u20 Z1200 20) 32)⟩⟩,⟨⟨Z258,(R Z1734 u33 33),Z2799,Z3974⟩,⟨(R Z647 u69 69),(R u57 Z2074 57),(R u57 Z3010 57),(R Z647 u69 69)⟩,⟨(R u20 Z976 20),Z2348,(R u112 Z3304 112),(R u20 Z976 20)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z2621,Z3660,(R u92 (R u90 Z1317 90) 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2837,(R (R Z4044 u27 27) u91 91)⟩,⟨(R u71 Z733 71),Z2143,(R u57 Z3118 57),(R u71 Z733 71)⟩,⟨(R Z1070 u69 69),Z2394,Z3382,(R Z1070 u69 69)⟩,⟨Z1499,(R u20 Z2660 20),Z3716,Z1499⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1891 101),Z2906,Z4142⟩,⟨(R (R Z805 u76 76) u96 96),Z2219,Z3184,(R (R Z805 u76 76) u96 96)⟩,⟨(R u7 Z1145 7),(R u112 Z2484 112),Z3477,(R u7 Z1145 7)⟩,⟨Z1536,(R u101 Z2736 101),Z3786,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u32 Z1616 32),Z2784,Z3874⟩,⟨(R (R u12 Z567 12) u28 28),Z2023,(R u121 Z2938 121),(R (R u12 Z567 12) u28 28)⟩,⟨(R u90 Z907 90),(R u101 Z2304 101),Z3266,(R u90 Z907 90)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2565,Z3616,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨(R Z269 u5 5),Z1753,Z2805,(R (R Z4000 u27 27) u91 91)⟩,⟨Z679,(R u121 Z2096 121),(R u124 (R u121 Z3027 121) 124),Z679⟩,⟨(R (R u20 Z995 20) u28 28),(R u112 Z2359 112),Z3321,(R (R u20 Z995 20) u28 28)⟩,⟨(R (R u90 Z1339 90) u122 122),Z2642,Z3666,(R (R u90 Z1339 90) u122 122)⟩⟩,⟨⟨Z334,Z1842,(R Z2855 u103 103),(R (R Z4049 u27 27) u91 91)⟩,⟨(R u71 Z745 71),(R Z2164 u122 122),(R u121 Z3138 121),(R u71 Z745 71)⟩,⟨Z1097,(R u112 Z2409 112),Z3388,Z1097⟩,⟨(R u32 Z1504 32),Z2676,Z3724,(R u32 Z1504 32)⟩⟩,⟨⟨(R u12 Z451 12),Z1905,(R u57 Z2914 57),Z4154⟩,⟨(R u65 Z840 65),Z2223,(R Z3209 u122 122),(R u65 Z840 65)⟩,⟨(R u71 Z1163 71),Z2488,Z3508,(R u71 Z1163 71)⟩,⟨Z1546,Z2753,Z3820,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1557 32),Z2764,Z3828⟩,⟨(R u90 Z483 90),(R u37 Z1912 37),(R u57 Z2919 57),Z4163⟩,⟨(R u65 Z856 65),(R u112 Z2250 112),Z3232,(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),(R u121 Z2519 121),Z3524,(R u71 Z1174 71)⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),(R u32 (R Z1631 u28 28) 32),Z2792,Z3880⟩,⟨Z599,(R u112 Z2054 112),(R u121 Z2943 121),Z599⟩,⟨(R u20 Z921 20),(R u101 Z2320 101),Z3292,(R u20 Z921 20)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z2589 u122 122),Z3635,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨Z293,(R Z1763 u97 97),Z2813,Z4013⟩,⟨Z703,Z2117,(R u124 (R u92 Z3097 92) 124),Z703⟩,⟨(R Z1046 u5 5),(R u112 Z2368 112),Z3328,(R Z1046 u5 5)⟩,⟨Z1471,Z2648,Z3691,Z1471⟩⟩,⟨⟨(R u71 Z366 71),Z1850,Z2862,Z4110⟩,⟨(R u32 Z761 32),Z2170,(R u121 Z3150 121),(R u32 Z761 32)⟩,⟨Z1121,(R u112 Z2463 112),Z3434,Z1121⟩,⟨(R u32 Z1515 32),(R u124 Z2690 124),Z3757,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1594,Z2768,Z3835⟩,⟨(R u12 Z494 12),(R u101 Z1934 101),(R u57 Z2925 57),(R u12 Z494 12)⟩,⟨(R u20 Z868 20),(R u124 (R u112 Z2255 112) 124),Z3252,(R u20 Z868 20)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R u121 Z2532 121),Z3589,(R u32 (R u20 Z1193 20) 32)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z1726,Z2796,(R (R Z3963 u27 27) u91 91)⟩,⟨Z631,Z2064,(R u57 Z2952 57),Z631⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2335,(R u112 Z3298 112),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u121 Z1280 121),Z2594,Z3654,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2830 u39 39),(R (R Z4038 u27 27) u91 91)⟩,⟨(R u7 Z720 7),Z2140,(R u57 Z3110 57),(R u7 Z720 7)⟩,⟨Z1058,Z2375,Z3372,Z1058⟩,⟨Z1496,(R u20 Z2654 20),Z3710,Z1496⟩⟩,⟨⟨Z386,Z1869,Z2888,Z4135⟩,⟨(R u32 (R u12 Z775 12) 32),Z2197,Z3180,(R u32 (R u12 Z775 12) 32)⟩,⟨Z1128,(R u112 Z2468 112),Z3452,Z1128⟩,⟨(R u90 Z1533 90),(R u37 Z2712 37),Z3780,(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨Z61,(R u32 Z1610 32),Z2780,Z3866⟩,⟨(R u12 Z547 12),(R u101 Z1939 101),(R u121 Z2935 121),(R u12 Z547 12)⟩,⟨(R u90 Z895 90),(R u124 Z2263 124),Z3261,(R u90 Z895 90)⟩,⟨Z1212,Z2562,Z3613,Z1212⟩⟩,⟨⟨Z261,(R Z1735 u33 33),Z2801,Z3975⟩,⟨Z652,(R u57 Z2076 57),(R u57 Z3011 57),Z652⟩,⟨(R u20 Z982 20),Z2349,(R u124 (R u112 Z3307 112) 124),(R u20 Z982 20)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2623,Z3661,(R u92 (R u90 Z1325 90) 92)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2841,(R (R Z4045 u27 27) u91 91)⟩,⟨(R u71 Z736 71),Z2145,(R u121 Z3132 121),(R u71 Z736 71)⟩,⟨(R Z1072 u69 69),Z2401,Z3384,(R Z1072 u69 69)⟩,⟨Z1500,(R u20 Z2663 20),Z3718,Z1500⟩⟩,⟨⟨(R u65 Z431 65),(R u101 Z1892 101),Z2909,Z4143⟩,⟨Z811,Z2220,(R Z3205 u122 122),Z811⟩,⟨(R u7 Z1146 7),(R u112 Z2485 112),Z3501,(R u7 Z1146 7)⟩,⟨(R u90 Z1543 90),(R u101 Z2738 101),Z3789,(R u90 Z1543 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u32 (R Z1627 u28 28) 32),Z2786,Z3875⟩,⟨(R (R u12 Z569 12) u28 28),Z2030,(R u121 Z2939 121),(R (R u12 Z569 12) u28 28)⟩,⟨(R u90 Z908 90),(R u101 Z2310 101),(R u32 Z3268 32),(R u90 Z908 90)⟩,⟨(R (R Z1234 u84 84) u96 96),Z2567,Z3617,(R (R Z1234 u84 84) u96 96)⟩⟩,⟨⟨(R Z270 u5 5),Z1755,Z2806,Z4001⟩,⟨Z685,(R u121 Z2100 121),(R u124 (R u121 Z3028 121) 124),Z685⟩,⟨(R (R u20 Z996 20) u28 28),Z2361,Z3322,(R (R u20 Z996 20) u28 28)⟩,⟨Z1447,Z2643,Z3668,Z1447⟩⟩,⟨⟨(R u7 Z337 7),Z1843,(R Z2856 u103 103),Z4064⟩,⟨(R u71 Z746 71),(R Z2166 u122 122),(R u121 Z3142 121),(R u71 Z746 71)⟩,⟨Z1098,(R u112 Z2411 112),Z3390,Z1098⟩,⟨Z1508,(R u124 Z2678 124),Z3752,Z1508⟩⟩,⟨⟨(R u12 Z453 12),(R u37 Z1906 37),(R u57 Z2915 57),Z4156⟩,⟨(R u65 Z843 65),Z2225,(R Z3210 u122 122),(R u65 Z843 65)⟩,⟨(R u71 Z1165 71),(R u57 Z2490 57),Z3509,(R u71 Z1165 71)⟩,⟨(R Z1550 u96 96),Z2754,Z3823,(R Z1550 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1562 32),Z2765,Z3829⟩,⟨(R u90 Z485 90),(R u37 Z1915 37),(R u57 Z2920 57),Z4164⟩,⟨Z859,Z2251,Z3233,Z859⟩,⟨(R u71 Z1175 71),(R u121 Z2523 121),Z3528,(R u71 Z1175 71)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R u32 (R Z1632 u28 28) 32),Z2793,Z3881⟩,⟨Z605,(R u112 Z2055 112),(R u121 Z2944 121),Z605⟩,⟨(R u20 Z924 20),(R u101 Z2322 101),(R u112 Z3293 112),(R u20 Z924 20)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2591 u122 122),Z3651,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R Z296 u69 69),Z1765,Z2815,Z4015⟩,⟨Z704,Z2135,(R u124 (R Z3099 u122 122) 124),Z704⟩,⟨(R Z1049 u5 5),(R u112 Z2369 112),Z3334,(R Z1049 u5 5)⟩,⟨Z1476,Z2650,Z3696,Z1476⟩⟩,⟨⟨(R u71 Z367 71),Z1864,Z2881,Z4112⟩,⟨(R u32 (R u12 Z764 12) 32),Z2191,Z3158,(R u32 (R u12 Z764 12) 32)⟩,⟨Z1123,(R u112 Z2464 112),Z3436,Z1123⟩,⟨(R u32 Z1516 32),(R Z2696 u84 84),Z3763,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1595,Z2770,Z3840⟩,⟨(R u12 Z497 12),(R u101 Z1936 101),(R u57 Z2926 57),(R u12 Z497 12)⟩,⟨(R u20 Z876 20),(R u124 Z2257 124),Z3258,(R u20 Z876 20)⟩,⟨(R u32 Z1197 32),(R Z2537 u97 97),Z3593,(R u32 Z1197 32)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z1728,Z2797,Z3964⟩,⟨Z635,(R u57 Z2067 57),(R u57 Z2954 57),Z635⟩,⟨(R u20 Z971 20),Z2339,(R u124 Z3301 124),(R u20 Z971 20)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z2615,Z3656,(R u92 (R u90 Z1315 90) 92)⟩⟩,⟨⟨(R u7 Z305 7),Z1799,(R Z2832 u39 39),(R (R Z4041 u27 27) u91 91)⟩,⟨(R u7 Z722 7),Z2141,(R u57 Z3111 57),(R u7 Z722 7)⟩,⟨Z1060,Z2380,Z3373,Z1060⟩,⟨Z1497,(R u20 Z2657 20),Z3712,Z1497⟩⟩,⟨⟨Z410,Z1870,Z2891,Z4136⟩,⟨(R u112 Z788 112),Z2217,Z3181,(R u112 Z788 112)⟩,⟨Z1129,(R u112 Z2482 112),Z3454,Z1129⟩,⟨Z1534,(R u37 Z2716 37),Z3783,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1614 32),Z2781,Z3868⟩,⟨(R u12 Z557 12),(R u101 Z1940 101),(R u121 Z2936 121),(R u12 Z557 12)⟩,⟨Z897,(R u124 (R u112 Z2266 112) 124),Z3262,Z897⟩,⟨Z1224,Z2563,Z3614,Z1224⟩⟩,⟨⟨Z264,Z1749,Z2802,Z3976⟩,⟨Z675,(R u57 Z2080 57),(R u57 Z3013 57),Z675⟩,⟨(R (R u20 Z992 20) u28 28),(R u112 Z2356 112),Z3318,(R (R u20 Z992 20) u28 28)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2626,Z3663,(R u92 (R u90 Z1326 90) 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1818,Z2843,(R (R Z4046 u27 27) u91 91)⟩,⟨(R u71 Z739 71),Z2152,(R u121 Z3136 121),(R u71 Z739 71)⟩,⟨(R Z1075 u69 69),(R (R Z2404 u39 39) u48 48),Z3385,(R Z1075 u69 69)⟩,⟨(R u32 Z1502 32),(R u20 Z2666 20),Z3721,(R u32 Z1502 32)⟩⟩,⟨⟨Z440,(R u101 Z1901 101),Z2910,Z4146⟩,⟨(R u1 Z814 1),Z2221,(R Z3206 u122 122),(R u1 Z814 1)⟩,⟨(R u7 Z1148 7),(R u112 Z2486 112),Z3505,(R u7 Z1148 7)⟩,⟨(R u90 Z1544 90),(R u101 Z2742 101),Z3791,(R u90 Z1544 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u32 (R Z1628 u28 28) 32),Z2788,Z3876⟩,⟨(R (R u12 Z570 12) u28 28),(R (R Z2033 u39 39) u48 48),(R u121 Z2940 121),(R (R u12 Z570 12) u28 28)⟩,⟨(R u90 Z910 90),(R u101 Z2311 101),(R u32 Z3273 32),(R u90 Z910 90)⟩,⟨Z1235,Z2579,Z3619,Z1235⟩⟩,⟨⟨Z287,Z1758,Z2807,Z4009⟩,⟨Z699,(R u121 Z2102 121),(R u121 Z3036 121),Z699⟩,⟨Z1023,Z2365,Z3324,Z1023⟩,⟨Z1459,Z2644,Z3670,Z1459⟩⟩,⟨⟨(R u7 Z340 7),Z1844,(R Z2858 u103 103),Z4106⟩,⟨(R u71 Z748 71),(R Z2167 u122 122),(R u121 Z3143 121),(R u71 Z748 71)⟩,⟨Z1100,(R u112 Z2414 112),Z3401,Z1100⟩,⟨Z1509,(R u124 Z2681 124),Z3753,Z1509⟩⟩,⟨⟨(R u12 Z455 12),(R u37 Z1907 37),(R u57 Z2916 57),Z4157⟩,⟨(R u65 Z847 65),(R u12 Z2227 12),Z3211,(R u65 Z847 65)⟩,⟨(R u71 Z1169 71),(R u57 Z2497 57),Z3510,(R u71 Z1169 71)⟩,⟨Z1553,Z2755,Z3824,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1563 32),Z2766,Z3830⟩,⟨(R u90 Z486 90),(R u101 Z1932 101),(R u57 Z2923 57),Z4167⟩,⟨Z864,(R u124 Z2252 124),Z3234,Z864⟩,⟨Z1182,(R u121 Z2525 121),Z3531,Z1182⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z1712,Z2794,Z3882⟩,⟨Z609,(R u112 Z2057 112),(R (R u121 Z2945 121) u122 122),Z609⟩,⟨(R (R Z943 u3 3) u27 27),Z2325,(R u124 Z3295 124),(R (R Z943 u3 3) u27 27)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2592 u122 122),Z3652,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R Z297 u69 69),Z1773,Z2817,Z4016⟩,⟨(R u7 Z713 7),Z2138,Z3105,(R u7 Z713 7)⟩,⟨Z1051,(R u112 Z2370 112),Z3335,Z1051⟩,⟨Z1494,(R u20 Z2651 20),Z3707,Z1494⟩⟩,⟨⟨(R u71 Z368 71),Z1865,Z2883,Z4113⟩,⟨(R u32 (R u12 Z770 12) 32),Z2194,Z3178,(R u32 (R u12 Z770 12) 32)⟩,⟨Z1126,(R u112 Z2465 112),Z3439,Z1126⟩,⟨(R u90 Z1531 90),Z2700,Z3776,(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1600 u91 91) u96 96),Z2771,Z3854⟩,⟨(R u12 Z500 12),(R u101 Z1937 101),(R u57 Z2928 57),(R u12 Z500 12)⟩,⟨(R u20 Z877 20),(R u112 Z2260 112),Z3259,(R u20 Z877 20)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2559,Z3610,(R u32 (R u20 Z1199 20) 32)⟩⟩,⟨⟨Z247,Z1732,Z2798,Z3972⟩,⟨Z644,(R u57 Z2070 57),Z2999,Z644⟩,⟨(R u20 Z973 20),Z2346,(R u124 (R u112 Z3302 112) 124),(R u20 Z973 20)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z2618,Z3658,(R u92 (R u90 Z1316 90) 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2834,(R (R Z4042 u27 27) u91 91)⟩,⟨(R u7 Z723 7),Z2142,(R u57 Z3112 57),(R u7 Z723 7)⟩,⟨Z1067,Z2382,Z3380,Z1067⟩,⟨Z1498,Z2659,Z3715,Z1498⟩⟩,⟨⟨(R u65 Z415 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2895,Z4139⟩,⟨(R u112 Z799 112),Z2218,Z3182,(R u112 Z799 112)⟩,⟨(R u7 Z1137 7),(R u112 Z2483 112),Z3458,(R u7 Z1137 7)⟩,⟨Z1535,(R u101 Z2729 101),Z3784,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u32 Z1615 32),Z2783,Z3873⟩,⟨(R u12 Z564 12),Z2011,(R u121 Z2937 121),(R u12 Z564 12)⟩,⟨(R u90 Z899 90),(R u37 Z2278 37),Z3264,(R u90 Z899 90)⟩,⟨(R (R Z1230 u84 84) u96 96),Z2564,Z3615,(R (R Z1230 u84 84) u96 96)⟩⟩,⟨⟨Z267,Z1752,Z2803,Z3979⟩,⟨Z678,(R u121 Z2093 121),(R u124 (R u121 Z3026 121) 124),Z678⟩,⟨(R (R u20 Z994 20) u28 28),(R u112 Z2358 112),Z3319,(R (R u20 Z994 20) u28 28)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2641,Z3665,(R u92 (R u90 Z1328 90) 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1839,Z2847,(R (R Z4048 u27 27) u91 91)⟩,⟨(R u71 Z740 71),Z2161,(R u121 Z3137 121),(R u71 Z740 71)⟩,⟨Z1076,(R (R Z2406 u39 39) u48 48),Z3386,Z1076⟩,⟨(R u32 Z1503 32),(R u124 Z2675 124),Z3722,(R u32 Z1503 32)⟩⟩,⟨⟨(R u12 Z444 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2911,Z4153⟩,⟨Z833,Z2222,(R Z3207 u122 122),Z833⟩,⟨(R u71 Z1161 71),(R u112 Z2487 112),Z3506,(R u71 Z1161 71)⟩,⟨(R u90 Z1545 90),Z2748,Z3792,(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨Z87,(R u32 (R Z1629 u28 28) 32),Z2790,Z3877⟩,⟨(R (R u12 Z571 12) u28 28),(R (R Z2035 u39 39) u48 48),(R u121 Z2941 121),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z913 u84 84),(R u101 Z2313 101),(R u32 Z3279 32),(R Z913 u84 84)⟩,⟨(R u57 Z1253 57),Z2583,Z3620,(R u57 Z1253 57)⟩⟩,⟨⟨Z289,(R Z1760 u97 97),Z2808,Z4011⟩,⟨Z701,(R u121 Z2106 121),(R u121 Z3037 121),Z701⟩,⟨Z1028,(R u112 Z2366 112),Z3325,Z1028⟩,⟨Z1469,Z2645,Z3689,Z1469⟩⟩,⟨⟨(R u7 Z343 7),Z1845,Z2859,Z4108⟩,⟨(R u71 Z749 71),(R Z2168 u122 122),(R u121 Z3144 121),(R u71 Z749 71)⟩,⟨Z1102,(R u112 Z2418 112),Z3432,Z1102⟩,⟨Z1510,(R u124 Z2684 124),Z3754,Z1510⟩⟩,⟨⟨(R u90 Z472 90),(R u37 Z1910 37),(R u57 Z2917 57),Z4158⟩,⟨(R u65 Z851 65),(R u12 Z2232 12),Z3229,(R u65 Z851 65)⟩,⟨(R u71 Z1171 71),(R u57 Z2499 57),Z3512,(R u71 Z1171 71)⟩,⟨(R u32 Z1555 32),Z2758,Z3826,(R u32 Z1555 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462735 ok2462735)
