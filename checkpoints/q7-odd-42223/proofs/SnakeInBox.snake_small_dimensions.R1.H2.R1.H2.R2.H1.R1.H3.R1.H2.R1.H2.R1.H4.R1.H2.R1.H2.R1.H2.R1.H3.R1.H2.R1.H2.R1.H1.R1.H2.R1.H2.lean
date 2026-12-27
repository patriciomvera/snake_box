import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2188754 : Store4 := (node (node (node (node (node (lf 155653) (lf 11745468587) (lf 6241755165) (lf 3473789)) (node (lf 10805715081) (lf 132503030833297) (lf 1941613) (lf 10805715081)) (node (lf 10671595675) (lf 70922862583841) (lf 3350935) (lf 10671595675)) (node (lf 8265006124671624773776) (lf 14832738501) (lf 3547567) (lf 8265006124671624773776))) (node (node (lf 11074084997) (lf 90673421238057828838834188) (lf 14967038111) (lf 11074084997)) (node (lf 1946361877) (lf 1396146674501730326) (lf 201218077802542) (lf 1946361877)) (node (lf 8117288054694580748428) (lf 5167947781) (lf 3358995) (lf 8117288054694580748428)) (node (lf 10773096719422698307588) (lf 132505178579089) (lf 3375445) (lf 10773096719422698307588))) (node (node (lf 92919001391241) (lf 12819243183) (lf 195720318353444) (lf 92919001391241)) (node (lf 118207768879251) (lf 12752076954) (lf 141303419117745) (lf 118207768879251)) (node (lf 12819095707) (lf 48933166964745) (lf 3359011) (lf 12819095707)) (node (lf 10847144912193109426215) (lf 1540282755446259734) (lf 3408225) (lf 10847144912193109426215))) (node (node (lf 253969) (lf 62125695672337) (lf 7047274537) (lf 253969)) (node (lf 84626873552489231146975240) (lf 106115691372703) (lf 2105473) (lf 84626873552489231146975240)) (node (lf 87046200935750735069642768) (lf 8560262142083443753096) (lf 3178801) (lf 87046200935750735069642768)) (node (lf 57728185999397) (lf 53332287234073) (lf 3211631) (lf 57728185999397)))) (node (node (node (lf 1335429) (lf 15771984035) (lf 123709890863261) (lf 1245208)) (node (lf 14027071633) (lf 132504104607889) (lf 7584194605) (lf 14027071633)) (node (lf 14698143899) (lf 96718788228421268288176160) (lf 3178761) (lf 14698143899)) (node (lf 1306066984232058915) (lf 8707854109071898083468) (lf 3375433) (lf 1306066984232058915))) (node (node (lf 13221798021) (lf 1062946280693907596) (lf 106390194929469984315408416) (lf 13221798021)) (node (lf 10537312403) (lf 12752183462) (lf 16175194287) (lf 10537312403)) (node (lf 1302559) (lf 1630279) (lf 3408153) (lf 1302559)) (node (lf 11611218085) (lf 6241853509) (lf 3490133) (lf 11611218085))) (node (node (lf 1155085) (lf 16040452267) (lf 1612349146718330950) (lf 1155085)) (node (lf 118209782145171) (lf 4362575917) (lf 9445818464107209818288) (lf 118209782145171)) (node (lf 14966841503) (lf 99135754527523827993837576) (lf 3326247) (lf 14966841503)) (node (lf 127005338443943) (lf 999917878962077846) (lf 3539297) (lf 127005338443943))) (node (node (lf 1433745) (lf 91882494582086001678942224) (lf 7584161833) (lf 1433745)) (node (lf 84628054252200188107210760) (lf 12819292335) (lf 70926084087873) (lf 84628054252200188107210760)) (node (lf 123705863954585) (lf 1925339) (lf 3473719) (lf 123705863954585)) (node (lf 89464347790445215167578120) (lf 123709622395033) (lf 3441009) (lf 89464347790445215167578120)))) (node (node (node (lf 872488965) (lf 59926672416811) (lf 53332690001951) (lf 1490998)) (node (lf 1234000593027235859) (lf 8855301943827497287824) (lf 7315497005) (lf 1234000593027235859)) (node (lf 18143888187405) (lf 106115624206496) (lf 3195149) (lf 18143888187405)) (node (lf 93469629776035) (lf 62127843385361) (lf 3244363) (lf 93469629776035))) (node (node (lf 22541666230281) (lf 3154468903) (lf 123710025113761) (lf 22541666230281)) (node (lf 10537312389) (lf 104465886920854) (lf 1974385) (lf 10537312389)) (node (lf 4228112411) (lf 127008023060679) (lf 3326235) (lf 4228112411)) (node (lf 1368103) (lf 186922882859028) (lf 3424599) (lf 1368103))) (node (node (lf 42334217674757) (lf 35737416622125) (lf 130857454854342) (lf 42334217674757)) (node (lf 963870386419859607) (lf 35738356211759) (lf 17248936159) (lf 963870386419859607)) (node (lf 53330676293663) (lf 114912455614601) (lf 3457321) (lf 53330676293663)) (node (lf 127005875364007) (lf 1777753) (lf 3457381) (lf 127005875364007))) (node (node (lf 1140957193) (lf 106114751783081) (lf 132506789404841) (lf 1140957193)) (node (lf 119307817394327) (lf 1564831) (lf 141303419248833) (lf 119307817394327)) (node (lf 123705863938201) (lf 5436448781) (lf 3326271) (lf 123705863938201)) (node (lf 97318121824421) (lf 14832853147) (lf 3252619) (lf 97318121824421)))) (node (node (node (lf 2483134469) (lf 90671650296583557193433100) (lf 15101321431) (lf 1753174)) (node (lf 84672462880915) (lf 34638307581975) (lf 130307833036972) (lf 84672462880915)) (node (lf 88521223397525) (lf 140750441808032) (lf 3244303) (lf 88521223397525)) (node (lf 3020202019) (lf 12396716473473078722576) (lf 3178833) (lf 3020202019))) (node (node (lf 92918464454789) (lf 7449468967) (lf 9445746396616225063072) (lf 92918464454789)) (node (lf 30238650343447) (lf 35737953443865) (lf 111225898279995991999184944) (lf 30238650343447)) (node (lf 10805829787) (lf 1646665) (lf 3522845) (lf 10805829787)) (node (lf 56628540153895) (lf 1540282755513507910) (lf 3277151) (lf 56628540153895))) (node (node (lf 95117487743109) (lf 26941055115281) (lf 130857387475110) (lf 95117487743109)) (node (lf 31337759301653) (lf 12953575599) (lf 17181819070) (lf 31337759301653)) (node (lf 53330676293661) (lf 7969930299079227113608) (lf 3375405) (lf 53330676293661)) (node (lf 1035927981531652258) (lf 53332287348761) (lf 3457383) (lf 1035927981531652258))) (node (node (lf 3288473609) (lf 97318390276241) (lf 16040960235) (lf 3288473609)) (node (lf 972865490711134344) (lf 70922862583869) (lf 3195139) (lf 972865490711134344)) (node (lf 106113677861009) (lf 100344827939109294114897932) (lf 3440961) (lf 106113677861009)) (node (lf 1044931881915957384) (lf 6510321693) (lf 3375485) (lf 1044931881915957384))))) (node (node (node (node (lf 286725) (lf 11611234467) (lf 761885) (lf 3506557)) (node (lf 11879456905) (lf 106114751733905) (lf 925805) (lf 11879456905)) (node (lf 10537361555) (lf 96716463925156082222497824) (lf 3449251) (lf 10537361555)) (node (lf 8265006124671624741008) (lf 15906480325) (lf 3162439) (lf 8265006124671624741008))) (node (node (lf 13221568645) (lf 90673421238059478307602444) (lf 1008928926708973726) (lf 13221568645)) (node (lf 1677893637) (lf 11437260579666835849238) (lf 132507192090855) (lf 1677893637)) (node (lf 990879889489084564) (lf 565253) (lf 3424531) (lf 990879889489084564)) (node (lf 95119098552483) (lf 132506252353737) (lf 3391829) (lf 95119098552483))) (node (node (lf 110511187435657) (lf 16040468655) (lf 195720049623076) (lf 110511187435657)) (node (lf 100615985504407) (lf 1392794) (lf 9445818464107210014928) (lf 100615985504407)) (node (lf 14966579355) (lf 57729796874309) (lf 3424547) (lf 14966579355)) (node (lf 100616656707747) (lf 122610110881943) (lf 3440993) (lf 100616656707747))) (node (node (lf 385041) (lf 35737416572945) (lf 62129454243881) (lf 385041)) (node (lf 84628054144109948558278664) (lf 12953575607) (lf 8657969249) (lf 84628054144109948558278664)) (node (lf 106113677910173) (lf 2703436) (lf 3359031) (lf 106113677910173)) (node (lf 31339370061833) (lf 123709622509769) (lf 3285391) (lf 31339370061833)))) (node (node (node (lf 1335443) (lf 1053937981860438178) (lf 123160135155916) (lf 1277980)) (node (lf 14027202705) (lf 7084346957107568115856) (lf 893005) (lf 14027202705)) (node (lf 14698111123) (lf 96718788228421268019740704) (lf 3227913) (lf 14698111123)) (node (lf 11208532131) (lf 1712209) (lf 3408201) (lf 11208532131))) (node (node (lf 7231862348606289805445) (lf 1062944631225090188) (lf 123710025212121) (lf 7231862348606289805445)) (node (lf 86321931657349) (lf 12752183446) (lf 16040943847) (lf 86321931657349)) (node (lf 2214846487) (lf 56630687899719) (lf 3424537) (lf 2214846487)) (node (lf 11342749829) (lf 6241689621) (lf 3539285) (lf 11342749829))) (node (node (lf 24740152582149) (lf 12819226791) (lf 1612349146718330918) (lf 24740152582149)) (node (lf 118209782210711) (lf 4362575901) (lf 9445818464106941382832) (lf 118209782210711)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 3375401) (lf 1318945)) (node (lf 127005875314855) (lf 122060287959190) (lf 3375461) (lf 127005875314855))) (node (node (lf 1433759) (lf 97318524526761) (lf 7047028777) (lf 1433759)) (node (lf 84628054252200188107194376) (lf 12819292319) (lf 17248952545) (lf 84628054252200188107194376)) (node (lf 123708011454623) (lf 15705260236) (lf 3506487) (lf 123708011454623)) (node (lf 89464347826474012186542088) (lf 123159866687688) (lf 3457393) (lf 89464347826474012186542088)))) (node (node (node (lf 2483101701) (lf 26941055082509) (lf 192420978090014) (lf 1572928)) (node (lf 10134659219) (lf 1343636) (lf 132507057873069) (lf 10134659219)) (node (lf 85837127663781805736280084) (lf 140750441922736) (lf 3326221) (lf 85837127663781805736280084)) (node (lf 1351717) (lf 62128917192721) (lf 3260747) (lf 1351717))) (node (node (lf 40134926082057) (lf 4228243499) (lf 8302034753247350751392) (lf 40134926082057)) (node (lf 702645114753925252) (lf 35737953558569) (lf 62129856946257) (lf 702645114753925252)) (node (lf 4228112407) (lf 14362935495) (lf 3375389) (lf 4228112407)) (node (lf 30239321546787) (lf 186923151294484) (lf 3490135) (lf 30239321546787))) (node (node (lf 9887797112474236461060) (lf 35737416622121) (lf 130857454854310) (lf 9887797112474236461060)) (node (lf 963870386419851410) (lf 35738356211743) (lf 17248805055) (lf 963870386419851410)) (node (lf 35736342732825) (lf 128106595147913) (lf 3522857) (lf 35736342732825)) (node (lf 819750800968704162) (lf 6510288983) (lf 3506533) (lf 819750800968704162))) (node (node (lf 3288473613) (lf 132503030849705) (lf 128108608430249) (lf 3288473613)) (node (lf 720660063086346376) (lf 12819292335) (lf 141303352131776) (lf 720660063086346376)) (node (lf 106113677893777) (lf 7315497029) (lf 3350935) (lf 106113677893777)) (node (lf 792726454291169416) (lf 14967070875) (lf 3449251) (lf 792726454291169416)))) (node (node (node (lf 4630618117) (lf 90673421238059478307651620) (lf 15101321375) (lf 1835104)) (node (lf 1220629) (lf 11437260579666835849238) (lf 1957999) (lf 1220629)) (node (lf 86322065875085) (lf 1613893) (lf 3260687) (lf 86322065875085)) (node (lf 24741763391493) (lf 132505178579145) (lf 3211601) (lf 24741763391493))) (node (node (lf 110510650499205) (lf 7449600047) (lf 7315726405) (lf 110510650499205)) (node (lf 47832447000599) (lf 12819194011) (lf 111225898279995991998988336) (lf 47832447000599)) (node (lf 10805829783) (lf 40136939708425) (lf 3178785) (lf 10805829783)) (node (lf 56628540137507) (lf 12617996333166656798742) (lf 3318163) (lf 56628540137507))) (node (node (lf 95118293082253) (lf 62125695672361) (lf 1908841) (lf 95118293082253)) (node (lf 18143619768329) (lf 12953575583) (lf 17181687998) (lf 18143619768329)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 3391789) (lf 35736342700049)) (node (lf 1384489) (lf 6510288969) (lf 3539303) (lf 1384489))) (node (node (lf 5435957257) (lf 132503030833321) (lf 15906726059) (lf 5435957257)) (node (lf 972865490711117960) (lf 35738356228129) (lf 3227907) (lf 972865490711117960)) (node (lf 123705863905425) (lf 14027432133) (lf 3473729) (lf 123705863905425)) (node (lf 1044931881915941000) (lf 6510321741) (lf 3391869) (lf 1044931881915941000))))) (node (node (node (node (lf 141839281831940) (lf 15772000427) (lf 6241755165) (lf 3539325)) (node (lf 14026940553) (lf 132504104607913) (lf 7584194605) (lf 14026940553)) (node (lf 14698127515) (lf 96718788228421268288241712) (lf 3514795) (lf 14698127515)) (node (lf 1335331) (lf 15906611405) (lf 3211591) (lf 1335331))) (node (node (lf 10000375941) (lf 792728653582860428) (lf 1843297) (lf 10000375941)) (node (lf 86321931657363) (lf 105015642742935) (lf 16175194347) (lf 86321931657363)) (node (lf 990878240020267148) (lf 112713432342661) (lf 3490067) (lf 990878240020267148)) (node (lf 11342749859) (lf 132505178546321) (lf 3424597) (lf 11342749859))) (node (node (lf 110512261177481) (lf 11745452199) (lf 1603340847951675428) (lf 110512261177481)) (node (lf 118208171548823) (lf 12752076954) (lf 9445818464107210014896) (lf 118208171548823)) (node (lf 12819095703) (lf 57729259970569) (lf 3522851) (lf 12819095703)) (node (lf 127004935774371) (lf 122609976533143) (lf 3490145) (lf 127004935774371))) (node (node (lf 148437157003280) (lf 62126769446953) (lf 57731273269289) (lf 148437157003280)) (node (lf 84628054252200188107210772) (lf 12953575599) (lf 8657969217) (lf 84628054252200188107210772)) (node (lf 123705863954589) (lf 1794253) (lf 3408183) (lf 123705863954589)) (node (lf 89462576903014139050622984) (lf 123709622509721) (lf 3375473) (lf 89462576903014139050622984)))) (node (node (node (lf 10872832132) (lf 1417261) (lf 121510666272924) (lf 1376296)) (node (lf 7674638256168252833928) (lf 8855234388183685070992) (lf 892973) (lf 7674638256168252833928)) (node (lf 981871590655615122) (lf 96718788228420168508112928) (lf 3326217) (lf 981871590655615122)) (node (lf 11476967587) (lf 62128917192781) (lf 3162443) (lf 11476967587))) (node (node (lf 1122313) (lf 1062946280693858444) (lf 123710025212113) (lf 1122313)) (node (lf 10537345173) (lf 12282282134) (lf 16040911023) (lf 10537345173)) (node (lf 4228128799) (lf 179226167279687) (lf 3473689) (lf 4228128799)) (node (lf 11611185285) (lf 186923151458372) (lf 3359063) (lf 11611185285))) (node (node (lf 24740957921293) (lf 16040452263) (lf 1612345848116068390) (lf 24740957921293)) (node (lf 819742003801809042) (lf 4094009373) (lf 9445818463007429755056) (lf 819742003801809042)) (node (lf 35736342749213) (lf 114912455614661) (lf 3408169) (lf 35736342749213)) (node (lf 127005338427555) (lf 118761685827734) (lf 3391845) (lf 127005338427555))) (node (node (lf 11678236816) (lf 106114751783085) (lf 13282160193960348811304) (lf 11678236816)) (node (lf 119307280507029) (lf 1564855) (lf 17248952513) (lf 119307280507029)) (node (lf 88521223381137) (lf 5436448837) (lf 3522871) (lf 88521223381137)) (node (lf 89464347826477860678582280) (lf 123159866687640) (lf 3482023) (lf 89464347826477860678582280)))) (node (node (node (lf 4630585349) (lf 59926672416805) (lf 192420910907422) (lf 1638472)) (node (lf 10403094675) (lf 1499191) (lf 132507057627309) (lf 10403094675)) (node (lf 85837127663780156267462668) (lf 140750441922720) (lf 3162383) (lf 85837127663780156267462668)) (node (lf 24741763391523) (lf 12396644407632368042000) (lf 3342667) (lf 24741763391523))) (node (node (lf 9740205143287027277828) (lf 7449468971) (lf 9445746397716005126304) (lf 9740205143287027277828)) (node (lf 1237015) (lf 35737953558553) (lf 62129856913489) (lf 1237015)) (node (lf 6375596055) (lf 15436677319) (lf 3391773) (lf 6375596055)) (node (lf 56627600613411) (lf 1531274456746983444) (lf 3162463) (lf 56627600613411))) (node (node (lf 9887797121270329483268) (lf 62126769446959) (lf 1071984270166769830) (lf 9887797121270329483268)) (node (lf 1253401) (lf 1432179319744348190) (lf 16040845503) (lf 1253401)) (node (lf 53328528777241) (lf 128107668906181) (lf 3309867) (lf 53328528777241)) (node (lf 1035923583082487970) (lf 5973401673) (lf 3539301) (lf 1035923583082487970))) (node (node (lf 5435957261) (lf 132504104607919) (lf 132506789159081) (lf 5435957261)) (node (lf 972865490711134356) (lf 12819292319) (lf 3162371) (lf 972865490711134356)) (node (lf 123705863938193) (lf 5167947789) (lf 3375425) (lf 123705863938193)) (node (lf 1044931881915957412) (lf 1810525) (lf 3187075) (lf 1044931881915957412)))) (node (node (node (lf 4630683653) (lf 90673421184014633310388236) (lf 14967070935) (lf 1884262)) (node (lf 1677893651) (lf 1396149973103861798) (lf 62129856897071) (lf 1677893651)) (node (lf 121506572230805) (lf 598085) (lf 3293455) (lf 121506572230805)) (node (lf 3020234789) (lf 132506252353741) (lf 3244369) (lf 3020234789))) (node (node (lf 92919001325701) (lf 11879702699) (lf 7315431461) (lf 92919001325701)) (node (lf 87421443301523) (lf 1556650) (lf 111225898279994892218925104) (lf 87421443301523)) (node (lf 12819112095) (lf 57729796874311) (lf 3244321) (lf 12819112095)) (node (lf 56628540203047) (lf 1540282755513507862) (lf 3342687) (lf 56628540203047))) (node (node (lf 112710479126669) (lf 35737416605713) (lf 7584161895) (lf 112710479126669)) (node (lf 18143619751945) (lf 1581247) (lf 140753462083774) (lf 18143619751945)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 3440941) (lf 53330676293657)) (node (lf 26940786663433) (lf 6510288921) (lf 3211625) (lf 26940786663433))) (node (node (lf 10805715085) (lf 106114751766673) (lf 16040943787) (lf 10805715085)) (node (lf 1269787) (lf 70922862583865) (lf 3252619) (lf 1269787)) (node (lf 123708011454617) (lf 14832771277) (lf 3506497) (lf 123708011454617)) (node (lf 1400875) (lf 6510321693) (lf 3416479) (lf 1400875))))) (node (node (node (node (lf 1204357) (lf 11745452195) (lf 123709890977949) (lf 3383707)) (node (lf 11879587985) (lf 132503030800529) (lf 7584194637) (lf 11879587985)) (node (lf 10671579283) (lf 96718788228421268288241696) (lf 3547567) (lf 10671579283)) (node (lf 2617548835) (lf 14832738445) (lf 3342663) (lf 2617548835))) (node (node (lf 13221666949) (lf 1062946280693907620) (lf 106390194929471084095537184) (lf 13221666949)) (node (lf 10268876947) (lf 104465886920854) (lf 16175194343) (lf 10268876947)) (node (lf 990879889489035404) (lf 13691822212) (lf 3375385) (lf 990879889489035404)) (node (lf 11611185315) (lf 132506252353681) (lf 3473749) (lf 11611185315))) (node (node (lf 110512261243017) (lf 12819226795) (lf 1892455) (lf 110512261243017)) (node (lf 118209782161559) (lf 35738221912093) (lf 8892402629997261095088) (lf 118209782161559)) (node (lf 14966579351) (lf 99135754527527676485877828) (lf 3227941) (lf 14966579351)) (node (lf 100617059377319) (lf 122060287959238) (lf 3514795) (lf 100617059377319))) (node (node (lf 1302673) (lf 62126769446929) (lf 7584161865) (lf 1302673)) (node (lf 84628054252196339615170568) (lf 12953575583) (lf 8657838145) (lf 84628054252196339615170568)) (node (lf 106113677910169) (lf 1925325) (lf 3424567) (lf 106113677910169)) (node (lf 89464347826477860678582308) (lf 119311441666201) (lf 3408241) (lf 89464347826477860678582308)))) (node (node (node (lf 1089541) (lf 26941055131661) (lf 1826911) (lf 1409068)) (node (lf 1204243) (lf 8855301943827497320592) (lf 7315497005) (lf 1204243)) (node (lf 1286173) (lf 141300197744817) (lf 3178765) (lf 1286173)) (node (lf 11476983971) (lf 62128917192777) (lf 3195211) (lf 11476983971))) (node (node (lf 22541666164741) (lf 4228259887) (lf 123710025212065) (lf 22541666164741)) (node (lf 10268876933) (lf 104465886920854) (lf 1080995317913796782) (lf 10268876933)) (node (lf 6375612447) (lf 179227241136199) (lf 3522841) (lf 6375612447)) (node (lf 774711505958748292) (lf 186923151458324) (lf 3408215) (lf 774711505958748292))) (node (node (lf 24740957888517) (lf 1450033) (lf 1612349146650951718) (lf 24740957888517)) (node (lf 963857191877664914) (lf 1564735) (lf 1711438234393477180) (lf 963857191877664914)) (node (lf 35736342749209) (lf 119311039013063) (lf 3424553) (lf 35736342749209)) (node (lf 127005875298467) (lf 122060220711062) (lf 3424613) (lf 127005875298467))) (node (node (lf 1187857) (lf 132503030849709) (lf 132506789404873) (lf 1187857)) (node (lf 88520954929289) (lf 1564847) (lf 17248821441) (lf 88520954929289)) (node (lf 106113677893785) (lf 7315529805) (lf 3277119) (lf 106113677893785)) (node (lf 89464347826477860678565896) (lf 14967087323) (lf 3539313) (lf 89464347826477860678565896)))) (node (node (node (lf 1409392645) (lf 59926672416781) (lf 15101321435) (lf 123159664394326)) (node (lf 10403111059) (lf 34638441930775) (lf 131957302051020) (lf 10403111059)) (node (lf 85837127663781805736230924) (lf 1153027620231053472) (lf 3211535) (lf 85837127663781805736230924)) (node (lf 2751766563) (lf 12396716465226405969936) (lf 3490125) (lf 2751766563))) (node (node (lf 9740205152083120300036) (lf 4228243495) (lf 9445746397715736690848) (lf 9740205152083120300036)) (node (lf 30238247673875) (lf 31339772715033) (lf 62129856716849) (lf 30238247673875)) (node (lf 6375858207) (lf 15436792007) (lf 3440925) (lf 6375858207)) (node (lf 30239724216359) (lf 1761367) (lf 3211615) (lf 30239724216359))) (node (node (lf 86321394720901) (lf 35737416605737) (lf 127558852591782) (lf 86321394720901)) (node (lf 18143619768341) (lf 12953575607) (lf 17181819102) (lf 18143619768341)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 3326251) (lf 35736342732817)) (node (lf 1035927981531660455) (lf 5973401625) (lf 3359079) (lf 1035927981531660455))) (node (node (lf 2214731785) (lf 106114751766697) (lf 131957033582792) (lf 2214731785)) (node (lf 972861642219094152) (lf 1581121) (lf 3187075) (lf 972861642219094152)) (node (lf 123708011454621) (lf 7315496973) (lf 3408193) (lf 123708011454621)) (node (lf 1044928033423917192) (lf 794717) (lf 3219847) (lf 1044928033423917192)))) (node (node (node (lf 4630814725) (lf 90673421238059478307651596) (lf 14967070879) (lf 1966192)) (node (lf 1946329107) (lf 1396149973103861782) (lf 201218144985134) (lf 1946329107)) (node (lf 720662262378037388) (lf 630853) (lf 3326223) (lf 720662262378037388)) (node (lf 2751766533) (lf 123709085556881) (lf 3342673) (lf 2751766533))) (node (node (lf 110511187370117) (lf 11879702695) (lf 195720318353476) (lf 110511187370117)) (node (lf 100615582834835) (lf 1556634) (lf 141303419363561) (lf 100615582834835)) (node (lf 10671579287) (lf 44535120453641) (lf 3326241) (lf 10671579287)) (node (lf 10846928735012546469922) (lf 1540279456911376406) (lf 3375457) (lf 10846928735012546469922))) (node (node (lf 95118293049477) (lf 62126769446957) (lf 7047274569) (lf 95118293049477)) (node (lf 31337759285257) (lf 106115691372719) (lf 15973728446) (lf 31337759285257)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 3522861) (lf 53330676293649)) (node (lf 26940786647049) (lf 5973286937) (lf 3162479) (lf 26940786647049))) (node (node (lf 11879456909) (lf 132504104607917) (lf 130857723322538) (lf 11879456909)) (node (lf 155033153003538) (lf 35738356162593) (lf 3285391) (lf 155033153003538)) (node (lf 123708011454609) (lf 15906513101) (lf 3522881) (lf 123708011454609)) (node (lf 163830319906859) (lf 761933) (lf 3441021) (lf 163830319906859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18860d281ab0019 0x5960ba816500d9 0x158628a85f50ac1 0x1642311c563053d) (w 0x141b184fb0be2 0x189e2fe85a28c4b 0x17422bfc5070afd 0x13f427d46298bda)) (q (w 0x17dc28b44fb800a 0x13f6002806509f2 0x6ba315c5f30af1 0x158a0d7c0070016) (w 0x18b62ba85638c0e 0x172c2ebc6070bad 0x6740dc84410896 0x18c61d384348c5f))) (q (q (w 0x15dc319c5fd0bf5 0x18de2fe85768c6b 0x762282c5050b51 0xff42134639831e) (w 0x194280851e8c77 0x142228fc5870a03 0x19401b85150bea 0x18f62fe85288b0f)) (q (w 0xc2a2b3c5f30acd 0x564213463f8572 0x141c2b6464187f2 0x190e31985e68adb) (w 0x1702322c5770619 0x17122fdc5fb0bfa 0x109c2be85c58b8e 0x192631a830c8c8f)))) (q (q (q (w 0xaa41568145019d 0x19362fb858e8c97 0x193e03283630a2e 0x50c0864651893a) (w 0x19561f386188ca7 0x15742e7c5f30b9d 0xfa61f4861a8caf 0x156a31bc6370a69)) (q (w 0x140c2e1455b8bfa 0xd741bd83268a07 0x195c222437b86be 0xafa32bc48d0446) (w 0x17f42e6465985ba 0x1b232dc5e70b9b 0x141c29c465d84e2 0xa9e16f82a68a73))) (q (q (w 0x90432fc13d00d9 0x198e2e386028cc3 0x169a153c1c7054d 0x1b2332c5d10bda) (w 0x17b430042db85b6 0x16942f985368ccf 0x19ae16782c48cd3 0x7ea336c2f50555)) (q (w 0x14d2337c1a904f6 0x18dc08b45358bfa 0x18de123806c8bfb 0x89a338c27303f1) (w 0xb5c15542278406 0x138c1fb84288ce7 0x7e40c581fa8ceb 0xb6e17282da8cef))))) (q (q (q (q (w 0x1b233cc2ed0555 0x4f431b426b84d6 0x4e431bc2bf0586 0x19f610182c28cf7) (w 0x1b233fc41909b5 0x1a0e177868185e2 0xd8a174c2e90579 0xcc41e7458f8b1e)) (q (w 0x1a1e12581f88d0b 0xafa174c20105d1 0xba4036810105d6 0xbae2f985a485d3) (w 0x7e22d2c6350611 0x137a126c24d0486 0xcca344c2bf07e6 0x12f2345c33708e6))) (q (q (w 0x16341b1468d8726 0x90c03644f789ee 0xe940364243810e 0xa2413a806c8d1f) (w 0x9ce139806c84eb 0x1142348c0c300d9 0x21c03646938946 0x146c2f1856e8d2b)) (q (w 0x43228dc06505aa 0x16b21f8c09507e2 0x17d428745ad8c0e 0x16361b180530b1a) (w 0x7ae0dc846503d5 0x119623081b903cd 0xab22f1c1b90539 0x18ac2954697818e)))) (q (q (q (w 0xd8c27f85928d33 0x66e0cd81ee89ff 0x13322c9c1c30551 0x3bc0f9469b88ea) (w 0x1a7606382aa81df 0x110234fc31d0761 0x119c22246a1890a 0x17342a646a3863a)) (q (w 0x168e31e85a28d4b 0x14b62a885ed0a59 0x10a22a8c59106c5 0x18ac2a74591871e) (w 0x17cc2a7462b8616 0x18f60e582a88a9f 0x1942cc85f50a29 0x192354c3970d4f))) (q (q (w 0x141c29745178a2e 0x14ae2f9852a8a0f 0x192297c6670ba1 0x9b403645618ac2) (w 0x2ec14f45d184fa 0x192e0e1864a8ccf 0x10fa355c6430979 0x6c415646ad863a)) (q (w 0x2e405b84fc8d5f 0x18b631686668d63 0xd72359c3f7075d 0x199421f46b5808e) (w 0xaac125865e8d6f 0x1a94220465f855a 0xd8a35cc46108ca 0x140c2d845958b2a)))))) (q (q (q (q (q (w 0x129c2284503884e 0x142e2f8850a8b63 0x1235dc0b5077d 0x114a27ac5f509ea) (w 0x7e235ec4a708de 0x64235fc287008a 0x80c11246c18406 0x11f410546c38346)) (q (w 0x16a433184ce8d8b 0xbcc17a806c8b53 0x1976141865c85eb 0xb7e17082df00d9) (w 0xf1a331c0c10795 0x43c20646c78662 0x11bc25384ca8d93 0x1b3624a84c88d97))) (q (q (w 0x102a367c05b023d 0x181c31146d1870a 0x14542fa853a8c47 0x11c07d453b80ca) (w 0xf2606383c88da7 0x8a236ac41909bd 0xaaa1c3c385070e 0x80c15e40cb8196)) (q (w 0xa04137806c8daf 0x1b6606482aa84df 0x12330c0870cc1 0x19342db400589f2) (w 0xcc435a436386c6 0x193605d83bc89f3 0xfc235ac33108a1 0x92436243f1823a)))) (q (q (q (w 0x18e612286388d8b 0x1afa36dc2ed09bd 0xf5c32646bf88ea 0x18be230862e8c9b) (w 0x19228cc51900c9 0x147403245158a2a 0x1476292809080cb 0x242291c5230121)) (q (w 0x150c0c440918a42 0x14962a081888a43 0xde20c4c5450311 0x181c04843798b2e) (w 0x149630385248123 0x17aa2a0c5ed0bb1 0x171c2d945438bda 0x14762e3851c8a8b))) (q (q (w 0x148a1bcc5c706f1 0x17cc29045238be6 0x157e2c0855e8a43 0x6222a9c5810aa5) (w 0x17d42c141898b02 0x160e2fa85b48b03 0x14522cbc5f50bbd 0x17dc28845158bea)) (q (w 0x162fb80048a23 0x151a2c7c5f70b1d 0x16ec03245478be2 0x14362b9850c80cb) (w 0x14c2289c5730a25 0x15cc29f45318ae6 0x15262b985488a7f 0x15c22abc5730aad))))) (q (q (q (q (w 0x124c1b545718ae6 0x16ce085800c8ae7 0xb6c03681010581 0xaf2136c26d04fa) (w 0x16cc15f42c185da 0x16d617682c48b67 0x16ee21c84d30865 0x8922e3c2550c9d)) (q (w 0x25c06945d980b6 0x12ac22845df827e 0x17b60ce81ee8bd7 0x1a82146c0670519) (w 0x147c19745f1833a 0x147e12d84bc865f 0x322f9c4850d45 0x88a2fac0b10152))) (q (q (w 0x242026c259009a 0x126c3174259816e 0x6e4230844c8bef 0x2841fc83ae8c0f) (w 0x196c25c462f87ba 0x1a8631383b48cb7 0x33a351c5ad0a4d 0x67422046dd8126)) (q (w 0x1b862e6858a8dbf 0x1b8e1cb84f70b31 0xa42219c4330c35 0xe22372c06b00ce) (w 0xb8413a43898636 0x1ba60d682928dcf 0x7b2375c0b10019 0x3aa376c1e70026)))) (q (q (q (w 0x1102018c03102b6 0x1a9c1ca46ef832e 0x1a9e25c84bd0472 0x1462378c2e30551) (w 0x6cc0f346f382b6 0xbc0cd4195832a 0xc520cac19509f6 0xc320cdc3190dce)) (q (w 0x110a373c26302b6 0x173437ac323033e 0x11bc0e784528def 0x1bee0d882a88df3) (w 0x109a37ec4a509ad 0xb6a09ac12b026a 0x1bfe18a831904fa 0x1942380c3dd0d65))) (q (q (w 0x12f425c8393071a 0x19461eb83ae8727 0x15aa381c3d70761 0x14c42ca47058a8a) (w 0x1c1e24686de8a63 0xd2a384c27f0631 0x120c18e843f0dc2 0xd2e1c783df0066)) (q (w 0x1932324c649099d 0x1b32281c3dd0a06 0x1a421d0c2810742 0xb7c15482ab03a2) (w 0x1b361d1836083a3 0x4c402a85110a2d 0x10fa02ac113022e 0xa1c139465b8cb6))))))) (q (q (q (q (q (q (w 0x1c2e0c7820a84e7 0x199e33387050c99 0x1c2a382c103057d 0x544183470b848a) (w 0x554072470d85a6 0xef435180e48e1f 0xebc2d180e48d47 0x19941d645a382a6)) (q (w 0x1c4e14183188e23 0x12e231fc15d0c7d 0x24c0694715890a 0x143c029471781f6) (w 0xb2418247198a2a 0x1c7618d843e8e37 0xa40fb471f86b2 0xf0c15540238046))) (q (q (w 0x1aac267472189b6 0x1c8e208864e8d57 0xc32392c14701a5 0xc420afc26302be) (w 0x1b841a347278296 0x28c0024347887e 0x120c32d46e1813a 0xf741fb84268cb7)) (q (w 0x13f2395c15d0e53 0x1c020dbc1b70366 0x16e420a44fd8c4e 0x161a397c4ff0e5b) (w 0x189c1d647318676 0x135c0a484d88e67 0x13ac26b4735894e 0x1cd434747378832)))) (q (q (q (w 0x58c036468f8d96 0x16062c085988e73 0x114a39dc3290771 0x128c35a473d8946) (w 0x1ce60b987388e7f 0x1d0607d813b01ed 0x1b4157c0c3055d 0x1d0e141827105be)) (q (w 0x1d16123824b0321 0x1d1e0fa808303ed 0xab23a4c4030ca1 0x4fc06742ad839e) (w 0x1d3602281fa8e97 0x185a3a7c04703f5 0x112a30bc3dd07ae 0x1174220475188ba))) (q (q (w 0x13623aac4830ea7 0x1d6617287578952 0xef23adc2d70625 0x82a3aec5bf0b5a) (w 0x1ce41884247848e 0xc9e1c183268e73 0x364328475f86b6 0x17042d68627077a)) (q (w 0xf641fb84270b7e 0x16a41d740d982ba 0x1d2a213c0a10806 0xbcc15445a9812e) (w 0x17ec267474b838e 0x5541fe85fb8852 0xff40ac85fa8ec3 0xe3c27187608bf7))))) (q (q (q (q (w 0x15142e9438f87c2 0x151618e844287c3 0x192a3b0c1030249 0x117c226464b8016) (w 0x1d960e284528ec7 0xa0c01cc03903f5 0x16cc12382c28ecf 0x42c005800706d2)) (q (w 0xf141e183588217 0x10406980f8848f 0xf6438745b380ce 0x138c26743d98176) (w 0x1da610282c28e1f 0xaf23b5c55303cd 0x100c2d1476d8402 0x118c13281e68b47))) (q (q (w 0x7560c781d48edf 0x19ea39fc46f0e7d 0x13b43ac467b80ce 0x1ab622f86ac8eb3) (w 0x1b9a018c2b90061 0x139c39546e78572 0x15ce24a85728e57 0x3622fdc2cb0bf5)) (q (w 0xadc0ca40d989ce 0x171e13385c6832b 0x17ea12cc09d04b1 0x119c1a545fb89ce) (w 0x168e05085a28697 0x11fa3b8c04101e5 0x11fe10284930946 0x17b2251c62b03d9)))) (q (q (q (w 0x68c36045ed88d6 0x14ee29d81608347 0xfee24583fb099d 0x32315c105057d) (w 0x189c1d74773834e 0x1dde14482da8eeb 0x13123bcc319062a 0xaf21bfc4cb06fe)) (q (w 0x2741d744c585ba 0x19f6082867c8ef7 0x1df630d84eb0c3d 0x1a0a3bfc4830889) (w 0x120c30f478180b6 0x9ae13c826a8f07 0x7140d142798d86 0x1e063c086d68347))) (q (q (w 0x8923c2c1a70455 0x1e04101826d034e 0x1e260e782a88f0f 0x80c0e781a70321) (w 0x7b429680e68f17 0xa42296c03307be 0xa461128191047e 0xa6a3c5c78b0c21)) (q (w 0x142c27d8035016e 0x14f40b0429b8b3a 0x148c01a812b0a16 0x36c151452384b2) (w 0x148c27a8509006a 0xe5425e85e50bd2 0x15fc2b6830b0536 0xd405b851c89eb)))))) (q (q (q (q (q (w 0xa6c28584fb0ad6 0x17bc25e83950b3a 0xc8c3bf403589ea 0x5820cfc469033e) (w 0x18942cf82590a7e 0xa8c25e812b072a 0x152c2a785630bd2 0x67c01a84a303da)) (q (w 0x120c13284e508d2 0xd61fb83ff0566 0x1bb425e829b0729 0x158c2a985e903da) (w 0xd42e585d50b9e 0x120c13284e508d2 0x26c1fb83ff0566 0x62c1128087024e))) (q (q (w 0x1bc0c2810f0362 0x1bdc312403587ea 0x14b40f680b70a9a 0x11a405686090066) (w 0x49c04d82b304ca 0x6141fa83ff006a 0x1dd42bb40358362 0x182431f83dd02c3)) (q (w 0x1b44093809b015a 0x36c0f6429b8c36 0x15942a6830b0546 0x18241e887750aee) (w 0x26c1f880ad0b76 0xd414d82930566 0x1e2c15e82c301fa 0x1b94043808b0362)))) (q (q (q (w 0x89411581910522 0x19f41018781034e 0x11a425887870346 0xb3c01ac26509ca) (w 0xb040eb40878dae 0x80c0d381910e8a 0xb0c08082790dae 0x21c06dc7810406)) (q (w 0x7b60568292810f 0x40413c80870c19 0x187c3c082030586 0x184c33e836b0926) (w 0x80c0d3822504da 0x80c3c087850f02 0x9bc24a8228810f 0xb3c01a86128453))) (q (q (w 0x68c3c382bd0c1a 0x8a430f820301b6 0x1e0404382bd05e2 0xfdc32440358406) (w 0x97432740878592 0x68e131830881b7 0xa8a114c1a90525 0x63c0e9426d8372)) (q (w 0xa46057829284f3 0xa6e2438405099d 0xa82151c2650609 0x121c2674187830e) (w 0x121e2d284ce880b 0x110a249c5970b31 0x11a422044a38d4a 0x21404581f889eb))))) (q (q (q (q (w 0x22e2538452810b 0x1b228ec4e90b21 0x11bc2d845238952 0x129c23784c28a5b) (w 0x14fe1f186c68a7b 0x39a2a5c4a70e6d 0xf8c21b40e78136 0x4ec03e81828b23)) (q (w 0xac203ec123024a 0x4dc28d412585da 0xac6272861e8307 0x1b22cbc6d90019) (w 0xbd4065459d8086 0x95418245a580da 0x10403645b185a2 0x16ee07a80fb018a))) (q (q (w 0x17961ba801b00a9 0x183a2f7c41d09ad 0x59c03645738ae6 0x1e24006463f82f2) (w 0xdfe1bf836a8cfb 0x19b2363c1cb0e85 0x404036466d8186 0x1b4615e82bf0402)) (q (w 0x262372c05d024d 0x2bc00646ed8206 0xc7439946f7814e 0x40c367806c8e87) (w 0x1de03b853a8d9f 0xaa40eac24503a9 0x9bc116453b857a 0x110e38884428eff)))) (q (q (q (w 0x20432f4711863a 0x31c040c0f701ea 0x1e06165860a8cbf 0x1c1a056c0ad0c15) (w 0xab437b478588c2 0xd7a063c0c70cbe 0xf4c32042ad874a 0xab623a82ac8f0f)) (q (w 0x184c3c4c2b30c21 0xd723c6c60d0f17 0x89a3c7c37b0052 0x6e42254227834e) (w 0x40c3b4836a8897 0x1ba605786e88ed3 0xc1a0a0c1410219 0xb0a3c8c1590596))) (q (q (w 0xeb20a0c2bd0282 0xc94015479385d6 0x1dbe0dc876e8f2b 0x3aa134c56104d1) (w 0x1a1430e4561805e 0x1e5e00887188d0b 0xa4c3ccc0350be9 0x1e7606483ca8f37)) (q (w 0x18722b0c0a30ac1 0x1e64305479f88e2 0x17d430547a18c1e 0x1e9615c86088f47) (w 0x262350c6a10a51 0x145a03ec10300fa 0x2fc15547a782b6 0x6b40d3800d0f53)))))))) (q (q (q (q (q (q (q (w 0x63c00647ab8c1e 0xa4c05782a9057a 0x6b43b947a98f52 0x1b7e23086de8ee7) (w 0x163a3d6c6210c19 0x55c0d147af87fe 0x55c12e83088347 0xc7c1d647b1858e)) (q (w 0x31c30e44018802 0x175c3578762818f 0x1d8e12f87148d5f 0x1e323d9c04101f5) (w 0x31407c47b585ee 0x1ede164860e818b 0x165a3dcc2290c1d 0x1c143d645978b26))) (q (q (w 0x1b23ddc60b0526 0x1d3623a82730e9a 0x1da23dec409024d 0x18da3b4c4070812) (w 0xe5425d463780b6 0x40c3b481228f7f 0x1bce0a786f28f83 0x9b215dc2bb023d)) (q (w 0xf5434f47c3816a 0x1e9e0a787a68f8b 0xc743e3c467087d 0x16b435d86ae8f93) (w 0x1a7c2d086af8656 0x44c07e82be8d3f 0x1f2e30285390d77 0x8a630787a10451)))) (q (q (q (w 0x5941b5805f0f79 0x1c141008205001a 0x1ef601a862b057a 0xc2a1d5c3ab01c9) (w 0x2323e6c15b04ce 0x55c18647cf873e 0x9e612282788fa3 0xab23b8c1790ee1)) (q (w 0x13b43bc42ad808a 0x13e61f384f88fa7 0x1dba225c4610895 0x139c3c8476f8566) (w 0x1c603887968f23 0x13e2043c4e7010d 0x117c38844f988e6 0x1e5e12880da8e23))) (q (q (w 0xcd23eac3210769 0x1eb414947d787c6 0x1ea63d587a88fb3 0xdaa3d5c7c10ee5) (w 0xa400647db880e 0x1f7613187d08053 0x183c30587a10f79 0xaee15d85d88fbf)) (q (w 0x16522ecc7730525 0x1f8e26787e18922 0x1ac23f2c1c30019 0xa7414f81bd0376) (w 0x6f6023866e8377 0x132a3f3c3850819 0x11d40de47e988ea 0x17c0d6877e837b))))) (q (q (q (q (w 0x1d8431b87c0835b 0xffc20246378152 0x183c368860a880b 0x1ccc1b984fe8da3) (w 0x1b423b0c633099e 0x193c368c2cf00de 0xffc24584ce8eff 0x6223bfc77f0f83)) (q (w 0x1942aa819703fe 0x1b84051809d036e 0x18343bf86050a2e 0x1b4428d86d10452) (w 0x65e3ef861a8313 0xdcc368c5250c49 0x3a40fe81df03ba 0x141c2df8733057a))) (q (q (w 0x18cc1fb84cf0b92 0xc341ee87290b82 0x65c39485c90afe 0x18340c48133026e) (w 0xb3c04e80a30452 0xc434c86e68313 0x1a663e0864e8063 0x1492351c0bb0d45)) (q (w 0x1ac418681df03fe 0x39407585610532 0x17e4302857f0a0e 0xc403285550d32) (w 0x1556202864e80cb 0x62411480650c19 0x18340c480310a36 0xf740cb40318452)))) (q (q (q (w 0x1ca2018c2cf0062 0x65c032c4fd0b82 0xb3c0c48031026e 0xdbc21e86d08063) (w 0x1584399877b099e 0x65c1ee83f70852 0x18340c4c6330c4e 0x15f429585c50452)) (q (w 0xc342ba85770af2 0xc411b822f0466 0x8a43064031859e 0xc601882b90ac3) (w 0x1e4008837700a9 0x141c29c80eb022e 0x28426783af0b56 0xdd402a43778806))) (q (q (w 0x45c1da80790022 0x141c29c82eb01d6 0x2841bb86050bfe 0x58418640558806) (w 0x15620180a100aa 0xa6421e83230da1 0x14ac17580e10766 0x14cc29b81fd04b2)) (q (w 0x45c24582bd01fa 0x9a403c8073057e 0x100c26782cf0142 0x1e4133855480f3) (w 0xb3c3e5803105a6 0x1e601884030142 0xbac08b85e50765 0x1a6430285ff0a72)))))) (q (q (q (q (q (w 0x100c050807904c6 0x1aea03cc2d30062 0xda0b0c4030a6a 0x4cc0708015802a) (w 0x15bc28582d500c2 0xbac1d984ff0aa2 0x122c07e81130a6e 0x133c05082cf057e)) (q (w 0xdcc1d942678806 0x7f404882eb0da2 0x14dc0ef81dd005e 0x44c07082bd0a66) (w 0x98c28d81310266 0xf7c20184cf04ce 0x15dc18680790a52 0xc4050805502c2))) (q (q (w 0x1cc28d402f859e 0x14e408981170262 0xc3403c802f0c0a 0x28416781610aee) (w 0x582017c0310806 0x8bc18640558142 0xc402a8577005e 0x18843a6402f859e)) (q (w 0x1e0c20c80cb0f3a 0x1864306861b0c2a 0x1c041e883df0c22 0x14dc1758651075e) (w 0xaf407e82010226 0x100c05084cf057e 0xad415c860f0f96 0xc40508403005e)))) (q (q (q (w 0x1df426c402f859e 0x1560c280318d8a 0x1c411080130d62 0x7f410680e501d6) (w 0x14041ff85948027 0x8bc1ff80da80e7 0x88203cc2d3005e 0x28c37087190332)) (q (w 0x145c2af85070026 0x154002401383fa 0x96415e8517041a 0x17e416782bf01fa) (w 0x1405187d4800b 0x17fc17586050026 0xde2009c2cf057a 0x193c002832100a2))) (q (q (w 0x1f8400983df0732 0x1630185010b3e 0x4e00285010fc5 0x1ca428085bd0829) (w 0x133a028c6030b8a 0x32e06d80558922 0x1cc2002c0510009 0xefc1d680e90146)) (q (w 0x141eb80bb0ca2 0x17fc2d6850705d6 0x1e406585f90c0a 0x8bc12e825f05a6) (w 0xaf2002c02f04ae 0x63414940518062 0x1e8a03cc2bd00a2 0x88206dc625030a))))) (q (q (q (q (w 0xec406d801b003e 0x189c246809b0122 0x39429385290ab6 0x26c15e81fd01fa) (w 0x24406d401b857e 0x26c01b80e10a4e 0x1b2048c5950a1a 0x81c104836b0f9e)) (q (w 0x10fa06dc02d0f46 0x175c2e6844f08da 0x36c07085270a52 0x6fc315811b0232) (w 0x24400780030166 0x25404d80fd01aa 0x186c2ee85950a92 0x12342c78585065a))) (q (q (w 0x127c00d83df0752 0x4cc03c858f0bc2 0xafc15e851b0252 0x83416783f707fe) (w 0xeca001c22f049e 0x18cc26784810712 0xb407085290c4e 0x4641b5839f011a)) (q (w 0x2cc03681050236 0x1e8c00482070412 0x4cc04d83f1012a 0xaf428d80790252) (w 0xb3c06a861b057e 0x17140c18728801f 0x704368401b8c06 0xd1419d84490422)))) (q (q (q (w 0x15242f08037093e 0x3a43f0858f0a1a 0x28c2eb85070e66 0x16fc2e485c1013a) (w 0x4cc09b872b00ca 0x133c0658491042a 0xc00783dd0036 0x97412f824f041a)) (q (w 0x140178257045e 0x63c09286108007 0xaf42d480790f46 0x1d74395400f857e) (w 0x6c0658133026e 0xedc1eb800f07ee 0x97411780050006 0x83416780d504be))) (q (q (w 0x4043054003805e 0x1bc00dc06d000b 0x14410382bf00e6 0x1e616782bd041a) (w 0x12c1d9801f0431 0x4c24886250146 0x1440c280790c92 0xaf407e81fd04b2)) (q (w 0x15d410682cf057e 0xc342bb86270ab6 0xb4c168802f0006 0x1ca43b0872c8027) (w 0xb4c00983dd07ee 0xc342bb857d0b8a 0x1df433f40138006 0x1cb200fc61b001e))))))) (q (q (q (q (q (q (w 0xfdc3948761026e 0x354009801f07ba 0x1714017820d059e 0xc18685770afa) (w 0x163c1ff87608027 0x193420985b70b72 0xb3c06a800f05a6 0x21a007c3d7076e)) (q (w 0x834009800f091a 0xc342bb85750b5a 0x1862007c02f0006 0x12e3be80138cfe) (w 0x186031806105a9 0x1e61ff84910c91 0x24630d86d50c31 0x1c6403a84bb0936))) (q (q (w 0x15ec2a182d105a6 0x7f410f821b0032 0x15dc2ad82cf057a 0x1840294075861a) (w 0x1654030c5130ae2 0x87c10d801900ea 0x156c16782bd03fa 0x104a03ac30d0aee)) (q (w 0x2ce169864d06c6 0x86c2ca801900c1 0xb3c15e81fd043e 0x122404380750166) (w 0x16b42ad8079001e 0xc18685750aee 0x14943584003805e 0xf7c01b80e10532)))) (q (q (q (w 0x145428d8509084e 0x83c10b8213009e 0x14e408981170262 0x2842fc86050a0e) (w 0xeca007c22f0806 0x14ac17580e1002a 0x14342d1853707be 0x85c3f08133022e)) (q (w 0x28400784cf0196 0x8bc12e80030806 0x1922007c02f04ae 0x100c017800f091a) (w 0xd0c1ca40038006 0x18c11d84bb0972 0x18c11d87be801f 0x18615a8610802b))) (q (q (w 0x1eec154818f0f45 0x11f43854075857a 0xfcc3be84da80f3 0xb1409f8097021a) (w 0x19e4154809100f2 0x18342c986c480f3 0x44c07e82c50122 0x122426786050a72)) (q (w 0x43c10682cf00f2 0x136203cc4030142 0x18343be864b0d8a 0x14e408980fd058a) (w 0x194421385ab0912 0x35403c83b707ae 0x100c050820d059e 0xc15c806100ea))))) (q (q (q (q (w 0x1cba03cc2cf005e 0x2ce1ee84270922 0x45c19f804f006d 0x1f8429c83bf0a1a) (w 0x2cc32884270b56 0x38c03d85af00ca 0x13f42e084290a52 0x2d420183dd0142)) (q (w 0x1e403281370556 0xae403080750142 0xe167802f0006 0x13ec10f80190435) (w 0x17e430282590abe 0xbc3d784ce805f 0x7f40c287e1006f 0xafc15e805101fa))) (q (q (w 0x1b14048404f841a 0x7f401b8051830a 0x83415f82bd01fa 0x1e9c280804f0912) (w 0x5740ad814f0de6 0x1bcc0c3802e806f 0x18142b1855f0436 0x1cc267402f8bf2)) (q (w 0xbe0ad814f005e 0x7f401784910c9d 0x53c15f82bd01fa 0xb4401b80bb02b6) (w 0xb3c00182ff05f6 0x166c3e48014805f 0x641b880530a22 0x150c10f821b0976)))) (q (q (q (w 0x17fc300855f0b9e 0x8cc11d84890c0a 0x86c00c8052806f 0x144312404f843e) (w 0xec2028c09d0146 0x3c00a805107be 0x15742ad82eb0bce 0x13dc2cd850f009e)) (q (w 0x8cc01b84050b1e 0x7c244851b057a 0xde06a82cf041a 0xcf420980d70775) (w 0x166c00780150e06 0x14c28785110b06 0x12ec25c801906e2 0xbac2a1821f0436))) (q (q (w 0x17fc30085ad0abe 0xf5c24485f90c0a 0x52007c2330476 0xee425d84b9067a) (w 0x15642ad85ad0bce 0x16642dc804f0826 0x165427b84ff0a26 0x3c20282330476)) (q (w 0x122401b83d70a36 0xb3c06a802f003e 0x5740ad814f02a6 0x3e106800305fe) (w 0x54c007815d032d 0x152001c2cf0006 0x1a24329400f87fe 0x1edc00140158db6)))))) (q (q (q (q (q (w 0x1c143cc85d88033 0x6b200cc2cf0032 0xec3ca401f892a 0x7c30f834b0c2a) (w 0x1dcc1b5805f05d2 0x1584375800d0c22 0xafc08087050c56 0x7e15e82050dae)) (q (w 0xe00180190f01 0x103c09286a30c21 0x1b431885a907ae 0x19fc025818f040e) (w 0x35430d800d0c3e 0x26c058811d0232 0xafc08082bd0e0a 0x1b420486e48033))) (q (q (w 0x81c104836b02ca 0xaf4315861b0062 0x6600c82bf0202 0x43c00c820d032d) (w 0x19a43284019859e 0x284201804b0226 0xafc07e860b0c36 0x139c27082cf0032)) (q (w 0xc0417c82fd09ca 0x2c42cb40038006 0x1b6430687ad0526 0x192c3d182928033) (w 0xa4a017c60d0f5a 0x183401781a90152 0x6ac01c4031821e 0x185201bc5970b4a)))) (q (q (q (w 0xeb4195831b06ae 0xfb419b80b5077e 0x187401b82ab0c32 0x102402e81208073) (w 0x1b742d1860b02ca 0x1b406a80b50b52 0x148a01dc36b0556 0x13ac26d84d90836)) (q (w 0x59420486308097 0x6743b585d4809f 0xdaa028c4610f0a 0xfe40894055894a) (w 0x11a40ce81e680bb 0x11f412484ae80bf 0x54c050811280e7 0x1ee27e861a80f3))) (q (q (w 0x171a04ec00f0f2d 0x13c02a40a9880a 0x1560b28631080e 0x16e439580b90829) (w 0x158c3b085c5053e 0xc1c2ba85770afa 0x2c6001815d07ee 0xc1a059c3dd0c35)) (q (w 0x32e001815d0c5a 0xc1c182814f0151 0x36e3cc87bc81af 0xc12065c4e70195) (w 0x386272825f0c5a 0x2c2080c2ed0551 0x139415140b187ba 0x40c3b486368227))))) (q (q (q (q (w 0x47623185f08237 0x2c627380cb0161 0x1642025c2f50095 0x32e27583a30832) (w 0x3ac08b80110375 0x16ac2b185070a72 0x187403783af0b42 0xc33f854b0d06)) (q (w 0x100c30f80a102a6 0x3ae05d85a28023 0x178a008c0110c32 0xc1d785a10ac6) (w 0xf2a08bc61d0142 0x14c407f41218fae 0x1e420280b9016e 0x158c29a8633053e))) (q (q (w 0x139418385750aee 0x54c00186110806 0x2de09083ce80f3 0x1b417a84ad09b1) (w 0x1ec2bb87908173 0x3fe30d80a10006 0x132a090c3a50d35 0x129c2388273010a)) (q (w 0x496275807a810b 0x15dc09280790c3d 0x54c0018061060e 0x58203cc4e10142) (w 0xc1c2bb807905da 0x28400184e102a6 0x274337860e824b 0x38c2ff8411005a)))) (q (q (q (w 0xdc05a82eb0c32 0x1d2c06a82ab0072 0xfe405982b90c1a 0x186c050815300ca) (w 0x1b6c31e84bf049e 0xc24214838b05da 0x16bc29485c1081e 0x13cc03d80650aee)) (q (w 0x2840a9800305ee 0x49415c860d09c2 0x186c1fc80b300f2 0xe60508748806f) (w 0xc1a032c5290c4e 0x120c32440798c8e 0x1b402a860a813b 0x13ac19a83cf028a))) (q (q (w 0x182a02ac4a90832 0x12a402a80cb02ca 0x15627587370cfe 0x186c058c0b10c21) (w 0x4600886108197 0x11400383270d99 0x9cc03680cd099a 0x18540a283a308ea)) (q (w 0x441e883df0796 0x13ac33f84190962 0x12a406a854b00aa 0xf2a003c0cb0e6e) (w 0x176c1e8856d0f86 0x1874306844b022e 0x106400184030c22 0x152c39b80550936))))))))) (q (q (q (q (q (q (q (q (w 0x1e058861b000e 0x1ab405a86230b95 0x187419a8615079e 0x15631185748023) (w 0x53c05486230bf1 0x2d402a8307060a 0x187c00883e30796 0x106400187830c22)) (q (w 0x1f22008c0070562 0xbac1d840cb8b9a 0x1a641a485ff01ba 0x16c43e6814f065e) (w 0x32c2bb858b060e 0xf7c001831d08ce 0x1e0c308861f0c2a 0x44223853f0562))) (q (q (w 0x186c20c8007076e 0x1f6c31840078162 0x19fa008c165009e 0x13e00384eb05da) (w 0x7f430e81b50a49 0xaf425380190c4a 0x133c051831f087a 0x1ccc17686db0ef6)) (q (w 0x15dc313863300f6 0x1e4183840f0aea 0x5741fb84e70c16 0x1c001861b01fe) (w 0x35a003c04f0166 0x17542e7857f0bfe 0xeac267404f8006 0x15dc2bc86330a56)))) (q (q (q (w 0xa4a03dc003060e 0x161c302850701ce 0xc1408982550152 0x1a9c22640cb8006) (w 0x175c31985430152 0x32c2ba85770af6 0x1ab403d814f02b6 0xc8c18f87530326)) (q (w 0x1ee22e804f087e 0xa4c0d081850be9 0x95430586f30a8e 0xc14089815304be) (w 0x133c302857f060e 0xca405a807b0752 0xc8c1f183c70796 0x1d4c21f86150326))) (q (q (w 0x1094001845d0d5a 0x187c02787830832 0x185203dc0070562 0x1ec30e853f0f92) (w 0xac43c1861f009e 0x133a03dc419000e 0x5741fb83070c6a 0xac400187830c36)) (q (w 0x1e003807b0153 0x1ee03686830ead 0x136c25480110d05 0x32e27586fd09ae) (w 0x182c065840f0ccd 0x186400183d701d6 0xbb426c40cb800e 0x32c30884eb019b))))) (q (q (q (q (w 0x129426a803a81af 0x18641eb841701ae 0x1844025806700d2 0x136a01dc0070196) (w 0x1844275803b05da 0x6d40c4403b8196 0x1894246861d005e 0xc7c253870503fa)) (q (w 0xb043bd84cf0146 0x14ac2e286db05da 0x189c31984fd0e66 0x15dc2bc857d081e) (w 0x182c18380790aea 0x5741fb84e70162 0xc06a861b01fe 0xee01d80070c2e))) (q (q (w 0x1844070879b0c1d 0xf5c213860b0006 0x1d4c0c980070c32 0x1e1401740a3809e) (w 0x28c17687df0e0a 0x187c02780d50c3a 0xac41eb84270c16 0xec3c180070c32)) (q (w 0x93c3d582ba805f 0x1a0c182817500b6 0x183c02a879901b6 0xc30880e10176) (w 0x15630580070c32 0x11a4220819d032d 0x154176863d0c1a 0x13c1eb8427005e)))) (q (q (q (w 0xac430f86190f06 0x2a4212803b000e 0x16b439d40078076 0x4e2758012805f) (w 0xf7c18e86a101c5 0x100c0f98615005a 0x1eb435f81530142 0x2d406482a50c16)) (q (w 0x152c05b86fd0022 0x1d2c00986190832 0x1834025828709d6 0x11d40d5875e8023) (w 0x19c3a680450242 0x16241a44013850e 0xc7434f86af01be 0x4c30a832b08be))) (q (q (w 0xf5c1db8447066e 0x18740e580848027 0x19c1d380110026 0x18343a584eb0096) (w 0x1702008c0610572 0xab439586150e86 0x136c39083c5081e 0x186c1fb80b30556)) (q (w 0x18343a585a50022 0xbb400380610572 0x62009c00700c2 0x4c01b860b05da) (w 0x1c00882b900c2 0x136c20780d88027 0x4430d806105da 0x6600380130c32)))))) (q (q (q (q (q (w 0xc7c18e84110d51 0x1cac214825104ba 0xbac2e28309075a 0x18142ff86030afe) (w 0xc4307848d099e 0x186400c80370c16 0x5741fb84e70026 0x12c400880b30c36)) (q (w 0x18415c800301aa 0x11f415e4011800e 0x1d2c048863d095e 0x18415c860d05da) (w 0x4e21280070022 0x1e0c158842700e9 0xae4009806107ae 0x18417680070022))) (q (q (w 0x1d4430e4013800e 0x1140f981b10396 0x183c26d81a905ea 0x97c20784b70c2a) (w 0x1cac33a851d049e 0x175c2bf85c50612 0x1c3c2fc86050c06 0x186c279815d07ee)) (q (w 0x1e0c30f80130166 0x18430680110562 0xc17b80070572 0x1d0c29480e8800f) (w 0x4e20e83ca8023 0x1c16582c90451 0xfd40ae80108033 0x1bb403e861b016a)))) (q (q (q (w 0xbdc06a87730236 0x4601983df0f32 0xa54176801f032d 0xcb42c08396803f) (w 0x110422684290916 0x15ac2e685410b8a 0x9b423085650ad2 0x12c435e861d0372)) (q (w 0x173422040318c2a 0x11a418585770067 0xc430f878304ca 0x9e4037815d09ce) (w 0x186c05980b507ea 0x1bb403e82c30d06 0x4408187050236 0x183414981930ee6))) (q (q (w 0xc06a83b70032 0x183c00f86110f32 0x1c16582c90c16 0xbc4068400385ee) (w 0x1dcc08187050132 0x1e6400f80030526 0xb2c164860b0c1e 0x1d2001c00701aa)) (q (w 0xae403082cb05da 0x1c8a001c0070006 0x1a942224007863e 0x67424685ed0023) (w 0x17a00cc46b04ae 0x19943e2401f84b6 0x2f405380f28063 0xee238808a806f))))) (q (q (q (q (w 0x171a022c0a107b1 0x13941828307029a 0x13e16c876c8097 0x133a02ac3a50995) (w 0x1e1202fc489059a 0x25415f40618a5e 0x116032804480cf 0x136c032c143057d)) (q (w 0x33a03ac68300f6 0x7aa03dc147048e 0x1f618e846b0946 0x123c11183750889) (w 0x193c2e387d0810b 0x5e416d40918536 0x28e18c80958626 0x2a61fe84e300bd))) (q (q (w 0x1f1a058c0c10799 0x173438340b38906 0xc54170865c816f 0xc8c27d40bd8632) (w 0xc601885f28197 0x147a010c0210119 0x3c4153408d8912 0x174c27a40cf8c7e)) (q (w 0x35e35b83ac81a3 0x36618e83db07ee 0x11da06dc4470669 0x111c19b40dd888e) (w 0x386253861c81bf 0x1872073c4510c39 0x114c30e40e988ae 0x3c622a861c81d7)))) (q (q (q (w 0x76207fc4590c39 0x111c2574113888e 0x46e22381d6822f 0x1872090c4470c71) (w 0x11cc30e412588de 0x4ce0e5861c8263 0x18720a2c4ab0c39 0xcc430e414f895a)) (q (w 0x56e0e7861c82a7 0x18720aec1c50c39 0x73430e41618392 0x5d6365861c82cb) (w 0x18720c1c5eb0c39 0x74430e41878df2 0x63639a861c8313 0x18720c7c73d0c39))) (q (q (w 0x1ad430e41978e7e 0x686347861c8333 0x7520d5c47f0c39 0x13e430e41ad888e) (w 0x6ee296861c836b 0x18720dfc67d0c39 0x1b1c30e41c18a7a 0x726223853a838b)) (q (w 0x18720e5c7650c39 0x2e430e41cd8d26 0x22e045861c8173 0x1ca01dc03b0c39) (w 0x120c06c4073888e 0xd40a040d988ce 0x1a5201ac00b0406 0x73e18a823f0276))))))) (q (q (q (q (q (q (w 0xcac1df83e10d59 0x7560b0806c83a3 0x75e18782af0cb9 0x135a0ecc2db057d) (w 0x54c05841dd81c2 0x7ae0b3827483bf 0xeca102c19d0be5 0x11ac22285d30a0a)) (q (w 0x38426c4207863a 0x1dc416f82aa8413 0x63413a81a0841f 0x2543e941a18eb2) (w 0x5e60bc87b2812b 0x1d3a01dc15d0075 0x2fc33c421188ea 0x4ee09d82aa8427))) (q (q (w 0xeca10ac2770625 0x18a40594217863a 0x3bc15340b38b4e 0x252077c63f038e) (w 0x70204ac27f09da 0x54c07442198736 0x5de0bb861a81d3 0x186a10fc4ef0c35)) (q (w 0x10ac30d422189e2 0x5c60b8861a8453 0x186a117c4eb0c35 0xe7430d423b8812) (w 0x91e20c861a847f 0x186a124c4170c35 0x10b430d42558836 0x976217861a84b3)))) (q (q (q (w 0x186a131c3a30c35 0xe9c30d42678862 0x9b61f2861a84d3 0x186a0bec17d0c35) (w 0x5ac30d4279880e 0x5a60b4861a82d7 0x186a0bfc17f0c35 0x10e430d417b82f6)) (q (w 0xa6621a861a852b 0x108a14fc4370c35 0x109427942a3884a 0xab6212840a854f) (w 0xfaa0c0c4250301 0xf9c0ef42af884a 0x4ee09e813a83bf 0x34200ac2ed0029))) (q (q (w 0xb2c02540d18906 0x24627280908097 0x4f627682850625 0xa52146c06b0519) (w 0xa2418b423f847e 0x19426f42b582fe 0xa7a032c26b05e2 0x98c1af426984d2)) (q (w 0x5ac0bf806c84d7 0xd941b484968573 0x174416d83128577 0x1032160c16b02fe) (w 0x19ec32e42d98702 0x10a2174c313062a 0x63415142f58dc6 0x9240ee42f983ba))))) (q (q (q (q (w 0x1d6c09d827485f7 0xb44182413b8336 0x1c340af851904a6 0x29c05f820e8337) (w 0x5860b08670841f 0x94e1c584b30e3d 0x133a168c2210e11 0xc7c31242fd891a)) (q (w 0xbfe377843f0dea 0x7fe0ff82330539 0x41e0ec810700d9 0x18fa14ec1330de1) (w 0x98c261427184e2 0xc1e1f486d28603 0x3a2185c2630529 0x5b436740e982ba))) (q (q (w 0x1c1434182ef05e2 0x1a0c26d40a5814a 0x5ec0b4806c862f 0xc86107862082d3) (w 0xc840f980410311 0xa8a099c133038a 0xabc10f418987de 0x1bdc3b841c58d3a)) (q (w 0x1040f981c3054a 0x7160e282df061e 0xabe0e186f701e5 0x1d441d6849d000d) (w 0x16b42eb82eb077a 0xfe405485f90bfe 0x15c02c860b0c1e 0x187c03783550056)))) (q (q (q (w 0x343a6806d0ece 0x2d405f80c301da 0x6c40e381c3055e 0xfa402380cf07a2) (w 0x1e0e286550266 0x11c00381d703e5 0xb7c1884007838a 0x75c07781f30082)) (q (w 0x5e434880f48057 0x70c0e386f70c7e 0x3ba003c0070056 0x1e00380bd04e2) (w 0xae02383e901f1 0x1512020c6550c29 0x18fc079405788be 0x1c10787ac817b))) (q (q (w 0x1cc26f400783b6 0x33e0bd80f88187 0x3b602383e904d5 0x92c036859d019d) (w 0x9b432f40cf854a 0x9e01380fa81df 0xf601e80af01f5 0xa4410987e50201)) (q (w 0x84c3d640af8c1a 0x11d407640af815e 0x4ce14e860c81db 0x4cc0bcc0030c25) (w 0x1822099c0af0c12 0x71605781c382f2 0x51c09f80c30b69 0x1974142867305c2)))))) (q (q (q (q (q (w 0x18240bc81330c1a 0x1bc40e2413f815e 0xb8c06184c4828f 0xb8c09e81c50266) (w 0x1962061c1c50c1a 0x71433980af0b52 0x1ce400a8658815f 0x2bc36c875b09a2)) (q (w 0x71409f82e30186 0x563068147038e 0x33a057c22f0411 0x4c407440c387d2) (w 0x3a61178174819f 0xc4a099c16b04e9 0x4cc189413d839e 0xa8a099c221062a))) (q (q (w 0xa8a09fc4d90292 0x18420a1c3f30286 0x9843464147802a 0x129409f86fc8293) (w 0x5d61e983ac827f 0x189c2e6877b05fd 0x90426c41c587ee 0x19220e3c4a90996)) (q (w 0x22401341cf82b2 0x9e1af837b06ba 0xeb20e7c3fd039d 0x2ce1ea831d0166) (w 0x137a0ebc27f0c1d 0x5a414f420f8d06 0x4bc09583bc8427 0x23432184ce8257)))) (q (q (q (w 0x19dc089412f8912 0x11a4045861e8227 0x9060dc845b0362 0x320bbc1770c15) (w 0x1dcc113822d004a 0x32012c7730526 0x13b40d0424b8d82 0x84e13182128343)) (q (w 0x9861d2804306c1 0x1c52135c3a10c1d 0xb44307427184b6 0x3e404980fa84eb) (w 0x3e6112860e8127 0x7cc0fa804701b9 0x7d6100860e81bb 0x19ca100c2270c1d))) (q (q (w 0x4f616b86f1027a 0x183a112c27d0c1d 0x9ec30741a98352 0x69e0d3860e844f) (w 0x183a116c22d0c1d 0x834105422b8456 0x9ee106828e8417 0x183a13ec20d0515)) (q (w 0x80c307427784ee 0x9fe10684988407 0x183a140c2810c1d 0x16c307405980b2) (w 0x9be137860e80b7 0x183a145c6c30c1d 0x1bfc307428f870e 0xa76106870a8523))))) (q (q (q (q (w 0x183a085c20d0215 0x1dcc30742a58dae 0x6f60de860e855f 0x183a0d7c20d035d) (w 0x6ac307404f809e 0x85610a860e8357 0x183a04ac0950c1d 0x1ba43074035806a)) (q (w 0x836106828c85a3 0x183a052c0a50c1d 0x194307428d8582 0x96012860e80cb) (w 0x272125c24b0c1d 0x1fc115409d84ca 0x17f43c8407f8402 0xeba115c15907fa))) (q (q (w 0xda409f409f813e 0x44e08981f8827f 0x28a160c2550425 0x28a0f5c31503d6) (w 0x1542051c1eb0eee 0x5fc3bc41eb87f6 0x30c34b42d785b6 0x32061c66d0d3a)) (q (w 0x83a16fc0cf03be 0xb2417e42e180de 0x88416b813285fb 0x15623a80548267) (w 0xa6c04882d30095 0x12e2bc85ff0b62 0x182a048c5df0585 0x98c074417182e2)))) (q (q (q (w 0x1ccc2e0864081d3 0x3cc1e187248537 0xc741a342d781f6 0x9b42dd42ff88be) (w 0xcac17f430f82d2 0x2ba17fc6190c2a 0x11ac30a40af859e 0xc8e234861e8643)) (q (w 0xb2c1668613012a 0x73c0578304864f 0x1e4c04f80ca860b 0x93c07483d30336) (w 0x17fc2bf82eb060a 0x18440c284cf0c0a 0x100c22d81990c32 0x27e07081870f12))) (q (q (w 0xf4c0ac87330c89 0xfa416040cb8806 0x9bc065822f030b 0x123421d8201049e) (w 0x22c0b2809f0902 0xc9c22d81990c32 0xc8c07081870f12 0x7043f38294813f)) (q (w 0xbec13183e902d2 0x43c04f84e109ce 0x116c191808b02ca 0x184c31f87d2813f) (w 0x116c0458165013e 0x2fc040408b8646 0x93c30c80cb0f6a 0x131c0ef84e10efa)))))))) (q (q (q (q (q (q (q (w 0xe0c192800d0432 0x1bdc07084b10736 0x2060d086130636 0x103c04fc2e10dc5) (w 0x190421481ab001e 0x1ccc17585c10bfe 0x1df41e98159075a 0x100c07084b109c2)) (q (w 0x132c3308294801f 0xd34007813f0412 0xdac0cb81830c32 0x384087833905b2) (w 0x3e0d086130636 0x186420783d30535 0xbec2f781dd09ce 0x32e309840301c2))) (q (q (w 0x133c207836f013d 0x17042ff86410852 0xf4c1d6873305d6 0x186204fc1590806) (w 0x13843be809f0332 0x184c040800f0196 0x12c419c831b0342 0x914078400f81c2)) (q (w 0x16b41dc82c50652 0x107c320806d0b7e 0x1384207814309a6 0x116c3be83d3041e) (w 0x20630c80e10962 0xb3c207878900f1 0x139c0ac83d30172 0xbec0c6820903ba)))) (q (q (q (w 0x184c0cc86190102 0x100c070845b0342 0x9bc0e3827c80f3 0xbe4074826304aa) (w 0x684309409f85ee 0xbc078409f813e 0x19b432081d30b7e 0xf4c151861300d6)) (q (w 0x27c270877d09da 0x186407084b1081e 0x98403c802f841e 0x76c193808b001e) (w 0x1e619180e108b6 0x77c1ae803f0019 0x76c007807902a6 0x22c191832708b6))) (q (q (w 0x6340e3806c801f 0x564273848680f3 0xa2426c8613059e 0x704127848100f2) (w 0x146a03cc0e10996 0x86c32081370466 0x15fc2af85c50612 0x181430182b303c2)) (q (w 0x56420184cf0c92 0x13841278281091a 0x27e03784ed0c26 0xbac1d6836d0dc5) (w 0x120426785fb0bfe 0x116c037809f098e 0x138420180e10962 0xba037c4ed0c26))))) (q (q (q (q (w 0x13b4309806f0102 0x116c0ed834f00f2 0xc8c07083270672 0xf9c1e884030116) (w 0xc8c0dd800f07d2 0x68c15982d4801f 0x10441cb806302be 0x15e40ac86410852)) (q (w 0x5ec07d402f8b86 0x49c30540438086 0x10e1f4804280c7 0x1ee2037c2ed0f51) (w 0x9ac1b540798dee 0x384117807505f6 0xf6c22140818356 0x100c18e81930102))) (q (q (w 0x294157408b8526 0x22c305809f83da 0x181c1a087108117 0x15c03e85cb0bae) (w 0x182c14984030326 0x1e34190808b013e 0x184417b80790c1a 0x15e30a86f700de)) (q (w 0x15c03cc0950c25 0x1f6052860a80af 0x17143ee840105e9 0x17fc301857f05d6) (w 0x1482045c1590c0a 0x7427d81b303fe 0x159c17583ad075e 0x155c2b8859b005e)))) (q (q (q (w 0x7ac1fd85950b1e 0x29430582cb0116 0x23c1e984e707ee 0x12c41498193055e) (w 0x184c30683390dee 0x25402b81bd0f1a 0x131a00ec06f0c22 0xd442b9826f0952)) (q (w 0x26409c859d06a6 0x3d405880f70026 0xabc30c86550182 0x15c37b8293003a) (w 0x7612383168027 0x4c021822f00e9 0xa4a009c6f700ae 0x8aa017c013034e))) (q (q (w 0x46c07c80810092 0xb3c3a2819104de 0x50416182bd0212 0x1bc0ed878b0406) (w 0xbdc017809b0016 0x69c0f6860b0596 0x14e42ea40578026 0x12407e86ad022a)) (q (w 0x80414582c30902 0x89c01d86150406 0xb2c02b860d037a 0x182c01784030136) (w 0x1e400981a703da 0xaec03f806c8027 0x59401a82c30212 0x2400582030496)))))) (q (q (q (q (q (w 0x6da004c013034e 0x5340ab81e7033e 0x12c04e854f0b9e 0x23c052860b0806) (w 0x11a41498193055e 0x1bc308878b04ca 0x4c30982b10c3e 0x2c3dc860c8017)) (q (w 0xa42005c0090dee 0xb74188402f851a 0x13c083863f044a 0x2c168800d0077) (w 0xec157400b8012 0xb2c03e403b8526 0xa4c157803b0c26 0x2600486f70016))) (q (q (w 0x45c10080650235 0x6441b482bb0e8a 0x341018035054a 0x1bc0048013055e) (w 0xec309400b85a2 0x18342ea85530ede 0xa4c0c981a90eaa 0x1bc308800b014e)) (q (w 0x2600480130c3e 0x2e230800f0641 0x95c05b85770e35 0xb7c0ea8022801f) (w 0x19540da8741004e 0x54c09886f7008e 0xad2011c619019e 0x59c06240278442)))) (q (q (q (w 0x11c020874f0cba 0x79a01ac3b70672 0x1854190831d0022 0xee3cf81608023) (w 0x742020c28700a9 0xfa4109404b87aa 0x1562348270809f 0x73a02bc4690119)) (q (w 0x139404e40658596 0x1d625a825280df 0x182a03cc1030c15 0x5bc305407d820a) (w 0x2060b6860a80ff 0x182a045c1730c15 0x2ac305408f8232 0x16e02d860a812b))) (q (q (w 0x182a04cc1630c15 0x8ec305409d84f2 0x296091860a813f 0x432053c11f0c15) (w 0x43c0c040ab821e 0x2e613987e88163 0xfe01f809501f5 0x37a04ac1250601)) (q (w 0x22418c40c187ce 0x18641eb86088113 0x98c0928360818b 0x70c15c82748197) (w 0xe1413f80130952 0xfbc11784d708f2 0x2b404880f48027 0x8a412386c90386))))) (q (q (q (q (w 0x4cc06684d704ba 0x4c1b5847908f6 0x135a009c385045e 0xbcc26c4091848e) (w 0xa7c26a84c8819f 0x1e415f40e98026 0x3de0fa82bc81e3 0x3e607084ed09b1)) (q (w 0xe141be80210459 0x119c30a402180b2 0xb6c07c40598c3e 0x40e00282be81f3) (w 0x40a07bc2ef01ed 0x5fc389410385e2 0x6e00d81d8820b 0xa52083c02d01c5))) (q (q (w 0xb7426c40e981d2 0x84101800c8213 0x1f403c82ad051e 0x8602d8063014e) (w 0x87c02dc2dd0629 0xbbc3ab407d82ee 0x4b411c8076814f 0xc3400f81ef0972)) (q (w 0x3c2bb854d0bce 0x187c1588469016e 0x95c0ce82c9091a 0x43e1ea812a821b) (w 0x1dc08780910c31 0x1ae405780e10606 0x1de117861301aa 0x1dc048c1010c21)))) (q (q (q (w 0x15fc2af821b0462 0x11142e585d50b5a 0xc8418e81b10032 0xb2424686150022) (w 0x18340868257033a 0x4606a80090c26 0x25435c80cd0c21 0x27c009836b094a)) (q (w 0xfa41318295013a 0x95c0ce848d02e2 0x4406a810d045e 0x4600486130c1a) (w 0x4e07b810300d9 0x70a00cc2f309b9 0x243d240118022 0x3de00880778c26))) (q (q (w 0x1e1405f82f3037d 0x10c2e780f500da 0x18542ff83e9007e 0x187c0b880b305fa) (w 0x5c2c640438562 0xc7401883910cae 0x134c37d81e8802f 0x3ec14a8433005a)) (q (w 0xffc00b861507d2 0x95c0ce804307ea 0xe2c2a681710592 0x11a405b85e700ae) (w 0x186430982b10c3e 0x3a200bc0ad01de 0x96403680fb0106 0x136426b80cf0452))))))) (q (q (q (q (q (q (w 0x27404f836b094a 0x18a018c22f02e2 0x185418e86570092 0xc2a021c19d0642) (w 0x8bc018804307d2 0x2b43c6866d002e 0xb24008825702e2 0x443d280f70c26)) (q (w 0x612008c60d0c26 0xc7406b401780d6 0x12a400c4031891a 0x8143534019809e) (w 0x157c2e781e7010a 0x18142ff854d0bce 0x17c05b8157029a 0xb2c23484e500de))) (q (q (w 0x123412b819d0806 0xc61ea80308087 0x63c04a838304fd 0x12607081250196) (w 0xfa402481b90121 0x6c401680310c2a 0x2dc2a681e703de 0x13e004819d0806)) (q (w 0xc0c3088465015d 0x195c04d811101de 0x674165831d040e 0x10c30f848d04ae) (w 0x2405b854d0aee 0x6e430840578806 0x15c30a80c30092 0x7bc13681b1005a)))) (q (q (q (w 0x13c2a6861903ce 0x10c30f800b016e 0x44004819d04ae 0x10c00440498c26) (w 0x44024822f0c3e 0x124c25040438c26 0x81408e8235072a 0x173c026821b010a)) (q (w 0xbf430285ff0abe 0x139409785e70ec6 0x95c0ce8403016e 0x242428469058e) (w 0x1e2a024c6130022 0xe041ac404d819a 0x5a42ce80df047e 0x129425480e106d6))) (q (q (w 0x98c00c8249009a 0x1864018861507d2 0x6620180090f16 0x30c1e480db018d) (w 0x2c00c824704da 0x19b4024861f0efa 0x182400880430f16 0x2e30686130006)) (q (w 0x460b880ad060d 0xc004c0090c11 0x10e0bd82688033 0x188200cc0190c25) (w 0x12614980a500f2 0x185402c803107ea 0x12c40b880ad060e 0xfa438b802a809b))))) (q (q (q (q (w 0x116c38e402b808e 0xf04194835f06b2 0x99c3248309052e 0x103c12a802b0296) (w 0x1aaa027c04707d2 0x116c345875100ea 0x7cc0fd81b102ba 0x16cc310806b04f6)) (q (w 0xc1c049802b0dee 0x11c1f484b1091a 0x15e24d84de8057 0xbf430085430ec6) (w 0x93426f405989ca 0xc24167805908b6 0x13c015814b02d2 0x175c2bf85cf008e))) (q (q (w 0x18142ff86150b5a 0x100c17e80b30bf2 0x139430c8611009a 0xb24246800b04be) (w 0x1e7c073402b8c26 0x3d405a804b01c2 0x13611480488097 0x13e018845f03b9)) (q (w 0xa641c582ff03b9 0x12c026804f07ea 0xc1c30a833307aa 0x18642468171015a) (w 0x734139837e8097 0x117c12a824901c2 0xc4027833308b6 0x382018c6190672)))) (q (q (q (w 0x5c07680b901be 0x100c018861504c6 0xac30f877d0096 0x2c0ed80150016) (w 0xc3c3a2800c802f 0x5c4056802b807a 0xaa018c62104da 0xc2410b814b0136)) (q (w 0x18142ff857f05d6 0x9b4018840300be 0x139412f86210592 0x15c32d402b859e) (w 0x97c27284670056 0x91c136831d0cc6 0x1df4021801c8057 0x91c01580318c3e))) (q (q (w 0x534353402b84da 0xb3c22683090f62 0x126c03a84df0652 0x150c21f8763063e) (w 0x18042eb857f0b9e 0x1aac2fc86050bfe 0x97c272845d00be 0xc420182c9091a)) (q (w 0x185401180470022 0x2c1db86130056 0x6400b826d048e 0xe30980030c12) (w 0xa005c13d0c21 0x5f402d401180fa 0x5e001821f0c12 0xae001821f005d)))))) (q (q (q (w 0xcc30c85af0c99 0x136c234840f048e 0x904220402f8c3e 0x169c2b286290542) (w 0x31401c80bb0eea 0xbc013801d0c32 0x100c10f82b705ba 0x12340ce80a101aa)) (q (w 0x183400b802b0016 0x2e0088003043e 0xb6c005821f0209 0x87c18980118006) (w 0x2c00182550cba 0xc4c0b582428017 0x2c00884dd062a 0x88a001c003043e))) (q (w 0x7bc2af823700e2 0x18140a8838d003e 0x1bc032812f0a9a 0xfdc05b800f05fa) (w 0x67424284690592 0x184c13284e90012 0x5c0030c1a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,96),(2,10671579164),(3,106115154387097),(4,360472),(5,864783495015628824),(9,9664036892),(10,1499176),(12,1572908),(13,106114550202396),(16,53198639687759736697356316),(17,905316444102508630),(18,129754184433708),(20,108312969625746),(26,70125630542929826556444825),(27,720663361822548104),(28,186922815430681),(29,1085463728806232166),(31,7969898751338826735644),(32,9445818464104860688529),(34,3579060194257251049497),(36,990884837492686876),(40,3800281507154599682086),(42,13577380161132322725929),(43,14899724399),(46,85837312131222542831796244),(48,209463877673001),(50,38689611161272956595077149),(51,12751904915),(56,2804112281281264459785),(57,131957435752551),(59,105556941832233),(60,10403078172),(61,552184129080373470053316837512),(63,106113677860892),(64,88520954880028),(67,32644576090710052696334368),(68,1153036416525402257),(69,106113677795356),(70,111225898279992691584770089),(71,88521089130524),(76,106113677910044),(81,140753663172761),(82,990879889287708700),(83,17181843631),(84,1711429987317686301),(85,981871590588432413),(86,10268876828),(88,7084274890715557535773),(91,229255154081833),(94,7121226922909756457096),(96,977391633413906535),(104,235303071981604),(108,7584096329),(110,72542043191991303742365799),(112,16175194214),(117,130857454321766),(120,12751888412),(124,132504104337510),(127,130855172620390),(131,84629862177234599719125012),(132,17181819073),(133,14698045485),(137,70124412945220525681082471),(144,100067035111527),(152,128106594902118),(154,106390194929469984315006999),(157,140753663172791),(158,17181450423),(161,122609909063777),(162,16040943718),(163,442408),(164,911162558709718157058575278097),(167,16040452198),(169,118210990497894),(173,100616522457190),(174,92919941062758),(186,1531277205794644036),(188,1572889),(196,1004424227301081185),(202,8052849504587070771455789512204306),(204,1071984269093052518),(214,94019519832167),(215,92370050900013),(225,1573016),(226,126034501659972706192662553),(228,104465886937191),(229,1071984266005733478),(235,132504104607788),(260,140753663148134),(261,1053937981793255469),(262,1080961228623568941),(264,8892235963821471334553),(266,1153027620230996012),(274,106114751537196),(313,132503030800542),(315,106114751733804),(334,128654337433645),(339,141303351869537),(342,121510666272865),(343,11074158636),(349,16108069083),(363,67404329779018469718769800),(365,12953575568),(372,140750441922729),(373,3449173),(382,1711438233319514157),(455,34156139337722495504719897),(457,7464243680950011142627150702968862),(512,186922882932765),(634,1603343596998959140),(641,316941969976585269987223273497),(642,3514709),(643,3547417),(649,3350797),(668,3547421),(673,3481969),(680,3244108),(681,3547433),(687,3547437),(688,2953117724),(703,3547457),(714,3342412),(718,905319193217540233),(726,3383639),(738,3514721),(743,3449189),(751,117659959255191),(763,8818030112621461872681),(765,3984933617468998950941),(784,11342749842),(791,186923486519321),(797,106390194929471083826642973),(810,119310501748822),(814,106114751733918),(821,11409768511),(826,12987016787981637386272),(827,1044931881915932808),(829,1319071),(832,12819218576),(834,999917328266346598),(835,8560149534498828394632),(846,118210252169369),(852,33852911664062715025145872),(857,186923487002644),(860,32644797411105990808772644),(877,15973728439),(879,1603340847884378153),(891,10872889493),(909,96718788228421268019740717),(915,106115624206369),(916,12987084341976450203673),(928,972864940955304072),(931,1044928033423917201),(937,1603343596999467044),(938,195720653889572),(957,1531274456746631187),(961,1966189),(962,195719982325801),(963,106390194929471083759804445),(967,8560262138234951475336),(969,231453372383300),(975,132506788896870),(976,9999581212),(977,10872856604),(984,96718788228421267281387537),(986,100066832949305),(988,11342610476),(1004,9933307944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2188754,get4 s2188754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2188754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x15fc26c82cf0e35 0xbf435c860501c2 0x2412b819d091a 0x187c1fb84e70c22) (w 0xc309800b0c1a 0xaf2005c6130f6a 0x1c6c10d82cf03fa 0xb24302857f0abe)) (q (w 0x95c0ce848d05fa 0x183400183f70012 0x1ed4005861309c2 0xc7c038400b8c26) (w 0x18640d8817503ca 0xb3c119869d0552 0xbac38d82230436 0x5442bf855f0aa6))) (q (q (w 0x19404386050bfe 0x123416482fd0c12 0x67412b83f709ce 0x2c30980030012) (w 0x187a007c00b002a 0x4624d80e100aa 0x1b6c162869d0285 0x157c10d81fd05da)) (q (w 0x67416482570c0a 0x17fc2e786df0022 0xbf43008543091a 0x182400184e707ee) (w 0x3c005861300ee 0x2e0bc800b002a 0x139c1fe82cb099d 0x4d420883bc801f)))) (q (q (q (w 0x2041568048802f 0xbbc105806d06ce 0x1e415f82c305e2 0xa4c31081a50216) (w 0x64005801d815a 0x44a00fc1c30006 0x3041ad40278d0e 0x19ac184402b86c2)) (q (w 0x7dc127815d0242 0x1740d2867701fa 0xb1c0ac809b0dee 0xbe27381db002a) (w 0x82401d80410d01 0x19ec01b403181c2 0x1884053811304e6 0xbc00a80310526))) (q (q (w 0x11c30f84750afe 0x123400786050a72 0x7c001800b03b6 0x25c07940318032) (w 0x1a403582c50162 0x44c01386210242 0x11d4023821103f2 0x560ed80150c3e)) (q (w 0xac32a831b02e9 0x5413984c10e82 0x5630f8475008e 0xc243d882510d51) (w 0x100420784df059e 0xf4c3c385fb002e 0xc400a80e10046 0xce41638159005e))))) (q (q (q (q (w 0x139c30f8475008e 0x15fc2fc85ad07fa 0x17fc17586050a72 0x7c00786030b8a) (w 0xc00c800b091a 0x121422e8392802b 0x136c2078786802f 0xb3c16980170046)) (q (w 0x15fc2a185c50612 0x3c30286010c06 0x2c0ed8147054e 0x12c400f82c702b2) (w 0x97c00184e9090a 0x2e0e18019002a 0xff41ed831d0f25 0x1854246800f0bfe))) (q (q (w 0x7c00c80030016 0x3e05a81068017 0xc4a005c00b0c25 0xa142768475004e) (w 0x560058047000e 0x137c32e84210285 0x1cc09082bf01ba 0x1d4c0c982dd057a)) (q (w 0x1c05485ff0b9e 0x1214001800b003a 0x28a00ac0150c3e 0x2c30f801789da) (w 0x8f42ce82d68033 0x6bc18881c909be 0xa4c09482dd057a 0x1fc05683930936)))) (q (q (q (w 0x17fc2f480a900aa 0x96c27187550b9e 0x54001860d033a 0x6422e84850016) (w 0x187c06c8614802b 0xc0058015002e 0xc6404582da802b 0xb7417440178626)) (q (w 0x6600584ed0c1a 0x4ec30885f709b1 0x13b4246801905ba 0x26418a40198016) (w 0x5c141865d05b6 0x1f640478310802f 0xafc00280790cba 0x18ba002c60d05ba))) (q (q (w 0x182405485ff05d6 0x142002c61f000a 0x18440dc8609056e 0x1430f825b027a) (w 0xc00580150032 0x9e03080a8803f 0x40ca82a90c21 0x6b4289821d00a6)) (q (w 0xaf42ca855103fa 0x52425e838d05ba 0x173c2af85530bd2 0x1e14013825b0baa) (w 0x138430487830c3e 0x76c0ce8461003e 0x2c0018019000a 0x1e3c01a4001802a)))))) (q (q (q (q (q (w 0xc1e9861902a6 0x1602383d10016 0xa14265808901f1 0x427680e10f3e) (w 0xa00ac00b0c1a 0x1d1a00cc60d003a 0x3c414e801b0c42 0x4c40a78145057a)) (q (w 0x187c06c861505ba 0x1c9c281401b8c1a 0x664075861903e2 0x137c3d1840f0526) (w 0x4c4270801b0396 0xfdc06c861505ba 0x183430f8017028e 0x400180190c12))) (q (q (w 0x2f200bc0150016 0x1acc26f809b029e 0x141db85df0286 0x8c02382dd057e) (w 0x406c86150262 0x17fc175800b000e 0x187c30680030152 0xd6a002c017002a)) (q (w 0xc6c0a98685001e 0xed41c58619081e 0xf7433a80390e52 0x18540aa83fd0142) (w 0xbac2e28131071e 0x17fc30186150a0e 0xb34054838f0c0a 0x183427184850c12)))) (q (q (q (w 0x5430f8017000a 0x422002c0010006 0x400584ed01c2 0x62c00640078c3e) (w 0x54c1f380ff007e 0x167406980f2801b 0x292007c2e705ca 0x137c10681430312)) (q (w 0xb8c00740158622 0xa4c0d7800d002a 0x12c40ed807f015a 0x179c00880d90c2a) (w 0x4234800b016e 0x1c00184e3000a 0x15340ca8550801b 0x1ec26f400f816e))) (q (q (w 0xa4c01681af0052 0xaac0d887a303d2 0x184417182a902b6 0x18241ee877b001e) (w 0x441c5838d001a 0x15342f38505011a 0x36405b80d10c2a 0x6740ed800107ee)) (q (w 0x138c002825b08d2 0x600580070006 0x2a42ff85cf09e9 0x12140ce80030002) (w 0x852000c005000e 0x22c010400585ba 0x9dc3064007844a 0x4004400d8622))))) (q (q (q (w 0x19ec15d80aa8013 0xafc033800d004a 0x14276856105ba 0x430682770f72) (w 0xb7418940058016 0x430f84ed03ae 0x1c009400d8016 0x2c00080030f42)) (q (w 0x137c0398684800f 0x2d420782dd057a 0x14a42e080e50c76 0x1140e286150c32) (w 0x12c405083dd01b2 0x55423484e30906 0x34002800b056e 0x3e0018009000e))) (q (q (w 0x78c20780570971 0x179c07180e50e52 0xf740e285290b82 0x11a427184830136) (w 0x4617182ab016a 0x32428280390c31 0xa4c0c982af01a2 0x184417182ab0022)) (q (w 0x340038155001e 0x2400580010006 0xa 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h61 h90 h92 h94 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u93 := (R (R (R Z4062 u29 29) u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have good : Claims4 f s2188754 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u93 Z1051 93),(R u42 Z2347 42),Z3877⟩,⟨(R u71 Z365 71),Z1224,Z2753,(R u71 Z365 71)⟩,⟨(R u93 Z628 93),Z1616,Z3328,(R u93 Z628 93)⟩,⟨Z808,(R u101 Z1936 101),Z3620,Z808⟩⟩,⟨⟨(R u65 Z64 65),Z1101,(R u127 Z2427 127),(R u65 Z64 65)⟩,⟨(R u42 Z453 42),(R (R Z1365 u25 25) u59 59),(R (R (R Z2832 u39 39) u53 53) u63 63),(R u42 Z453 42)⟩,⟨Z700,(R u42 Z1730 42),Z3401,Z700⟩,⟨(R Z885 u26 26),Z2053,Z3707,(R Z885 u26 26)⟩⟩,⟨⟨Z184,(R u71 Z1163 71),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z184⟩,⟨Z523,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2905,Z523⟩,⟨(R u71 Z745 71),Z1827,Z3477,(R u71 Z745 71)⟩,⟨(R Z942 u3 3),(R (R Z2196 u41 41) u59 59),Z3759,(R Z942 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),Z1198,(R u50 Z2651 50),(R u7 Z304 7)⟩,⟨Z567,Z1585,Z3264,Z567⟩,⟨Z780,Z1870,Z3545,Z780⟩,⟨Z985,Z2241,Z3820,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u93 Z1067 93),Z2370,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u71 Z369 71),Z1228,(R u62 Z2768 62),(R u71 Z369 71)⟩,⟨(R u93 Z641 93),Z1630,Z3351,(R u93 Z641 93)⟩,⟨(R (R Z833 u25 25) u49 49),Z1957,Z3652,(R (R Z833 u25 25) u49 49)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1126 u94 94),Z2461,(R u65 Z71 65)⟩,⟨(R u90 Z472 90),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u127 Z2841 127),(R u90 Z472 90)⟩,⟨Z705,Z1765,Z3433,Z705⟩,⟨(R u90 Z901 90),(R u42 Z2128 42),Z3713,(R u90 Z901 90)⟩⟩,⟨⟨Z247,(R u71 Z1171 71),(R (R Z2615 u49 49) u59 59),Z247⟩,⟨Z535,(R u62 Z1515 62),Z2909,Z535⟩,⟨(R u71 Z751 71),Z1842,Z3506,(R u71 Z751 71)⟩,⟨Z950,(R Z2218 u105 105),Z3764,Z950⟩⟩,⟨⟨(R u71 Z321 71),Z1205,(R u50 Z2660 50),(R u71 Z321 71)⟩,⟨Z571,(R u93 Z1590 93),Z3284,Z571⟩,⟨Z791,(R u101 Z1901 101),Z3577,Z791⟩,⟨Z993,Z2267,Z3828,Z993⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1080,Z2389,(R (R Z4047 u60 60) u124 124)⟩,⟨(R (R Z410 u25 25) u41 41),Z1233,(R u62 Z2773 62),(R (R Z410 u25 25) u41 41)⟩,⟨Z663,(R (R Z1653 u92 92) u94 94),Z3373,Z663⟩,⟨(R (R Z859 u89 89) u113 113),Z2030,Z3665,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z158,(R u7 Z1141 7),Z2470,Z158⟩,⟨(R u90 Z483 90),(R (R Z1393 u89 89) u123 123),Z2859,(R u90 Z483 90)⟩,⟨(R u7 Z719 7),Z1799,Z3449,(R u7 Z719 7)⟩,⟨Z917,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3719,Z917⟩⟩,⟨⟨Z266,Z1184,(R (R Z2641 u113 113) u123 123),Z266⟩,⟨(R Z544 u67 67),Z1558,(R u127 Z3245 127),(R Z544 u67 67)⟩,⟨Z768,Z1851,Z3512,Z768⟩,⟨Z961,Z2223,Z3780,Z961⟩⟩,⟨⟨(R u7 Z335 7),Z1213,Z2680,(R u7 Z335 7)⟩,⟨Z579,(R u127 (R u93 Z1595 93) 127),Z3310,Z579⟩,⟨Z797,(R u37 Z1909 37),Z3612,Z797⟩,⟨Z997,(R u101 Z2311 101),Z3854,Z997⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1097,(R u127 Z2414 127),(R (R Z4144 u60 60) u124 124)⟩,⟨(R (R Z436 u89 89) u105 105),Z1358,(R (R Z2804 u114 114) u126 126),(R (R Z436 u89 89) u105 105)⟩,⟨Z679,(R (R Z1658 u92 92) u94 94),Z3385,Z679⟩,⟨(R u50 Z871 50),(R Z2036 u39 39),Z3689,(R u50 Z871 50)⟩⟩,⟨⟨Z179,(R u7 Z1148 7),Z2487,Z179⟩,⟨Z499,Z1411,Z2881,Z499⟩,⟨(R u71 Z733 71),Z1818,Z3458,(R u71 Z733 71)⟩,⟨Z926,(R (R Z2191 u41 41) u59 59),Z3754,Z926⟩⟩,⟨⟨Z285,Z1194,(R (R Z2646 u113 113) u123 123),Z285⟩,⟨Z549,(R u93 Z1581 93),(R u127 (R (R Z3259 u123 123) u125 125) 127),Z549⟩,⟨Z774,Z1866,Z3527,Z774⟩,⟨(R Z969 u67 67),Z2230,Z3789,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z340 7),Z1220,(R u101 Z2729 101),(R u7 Z340 7)⟩,⟨(R Z597 u92 92),Z1610,Z3319,(R Z597 u92 92)⟩,⟨Z801,Z1931,Z3616,Z801⟩,⟨(R Z1021 u92 92),(R u42 Z2342 42),Z3873,(R Z1021 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u93 Z1054 93),(R u62 (R u42 Z2348 42) 62),Z3878⟩,⟨(R u71 Z366 71),Z1225,(R u62 (R u50 Z2764 50) 62),(R u71 Z366 71)⟩,⟨(R u93 Z631 93),Z1627,Z3333,(R u93 Z631 93)⟩,⟨Z809,(R u101 Z1937 101),Z3642,Z809⟩⟩,⟨⟨(R u65 Z65 65),Z1102,(R Z2430 u103 103),(R u65 Z65 65)⟩,⟨(R u42 Z455 42),(R Z1366 u59 59),Z2833,(R u42 Z455 42)⟩,⟨(R Z701 u94 94),(R u50 (R u42 Z1732 42) 50),Z3405,(R Z701 u94 94)⟩,⟨Z891,Z2054,Z3708,Z891⟩⟩,⟨⟨Z185,(R u71 Z1165 71),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z185⟩,⟨Z525,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2906,Z525⟩,⟨(R u71 Z746 71),Z1830,Z3481,(R u71 Z746 71)⟩,⟨Z945,Z2203,Z3760,Z945⟩⟩,⟨⟨(R u7 Z305 7),Z1199,Z2654,(R u7 Z305 7)⟩,⟨Z568,(R u127 Z1586 127),(R u62 Z3278 62),Z568⟩,⟨Z787,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3572,Z787⟩,⟨Z987,Z2254,Z3823,Z987⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1072 u69 69),(R (R Z2376 u106 106) u126 126),(R (R Z3977 u60 60) u124 124)⟩,⟨(R u71 Z370 71),Z1229,(R u62 (R u50 Z2770 50) 62),(R u71 Z370 71)⟩,⟨(R u93 Z644 93),Z1631,Z3353,(R u93 Z644 93)⟩,⟨(R u65 Z840 65),Z2011,Z3653,(R u65 Z840 65)⟩⟩,⟨⟨Z87,(R Z1127 u94 94),Z2462,Z87⟩,⟨Z477,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u127 Z2843 127),Z477⟩,⟨(R u7 Z710 7),Z1773,Z3434,(R u7 Z710 7)⟩,⟨(R u90 Z904 90),(R u42 Z2135 42),Z3715,(R u90 Z904 90)⟩⟩,⟨⟨Z259,(R u71 Z1172 71),(R (R Z2616 u49 49) u59 59),Z259⟩,⟨Z538,(R u62 Z1516 62),Z2910,Z538⟩,⟨Z758,Z1844,Z3508,Z758⟩,⟨Z952,(R (R Z2219 u105 105) u123 123),Z3775,Z952⟩⟩,⟨⟨(R u71 Z330 71),Z1209,(R u50 Z2663 50),(R u71 Z330 71)⟩,⟨Z572,(R u93 Z1591 93),(R u127 Z3298 127),Z572⟩,⟨Z794,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3578,Z794⟩,⟨Z994,(R (R Z2270 u106 106) u124 124),Z3829,Z994⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1088,(R (R (R Z2406 u39 39) u45 45) u63 63),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u65 Z415 65),(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),Z2783,(R u65 Z415 65)⟩,⟨Z675,(R (R Z1654 u92 92) u94 94),Z3380,Z675⟩,⟨Z864,Z2031,Z3666,Z864⟩⟩,⟨⟨Z161,(R u7 Z1143 7),Z2483,Z161⟩,⟨(R Z488 u106 106),Z1399,Z2862,(R Z488 u106 106)⟩,⟨(R u7 Z722 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3451,(R u7 Z722 7)⟩,⟨Z919,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3722,Z919⟩⟩,⟨⟨(R Z269 u5 5),Z1187,(R (R Z2642 u113 113) u123 123),(R Z269 u5 5)⟩,⟨(R Z545 u67 67),Z1559,(R u127 Z3247 127),(R Z545 u67 67)⟩,⟨Z770,Z1854,Z3515,Z770⟩,⟨(R Z964 u67 67),(R u42 Z2224 42),Z3782,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z337 7),Z1215,Z2683,(R u7 Z337 7)⟩,⟨(R Z593 u92 92),(R u127 Z1597 127),(R (R Z3316 u124 124) u126 126),(R Z593 u92 92)⟩,⟨Z798,(R u37 Z1911 37),Z3613,Z798⟩,⟨(R Z1017 u92 92),(R u101 Z2317 101),Z3861,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1098,(R u127 Z2418 127),(R (R Z4150 u60 60) u124 124)⟩,⟨Z440,(R Z1362 u25 25),Z2806,Z440⟩,⟨Z683,Z1712,Z3386,Z683⟩,⟨Z876,Z2049,Z3690,Z876⟩⟩,⟨⟨Z180,(R u7 Z1149 7),(R u50 Z2553 50),Z180⟩,⟨Z503,(R u93 Z1487 93),Z2883,Z503⟩,⟨(R u71 Z736 71),Z1822,Z3469,(R u71 Z736 71)⟩,⟨Z932,(R Z2192 u41 41),Z3756,Z932⟩⟩,⟨⟨Z287,Z1195,Z2647,Z287⟩,⟨Z551,(R u93 Z1582 93),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z551⟩,⟨Z775,Z1867,Z3528,Z775⟩,⟨Z970,(R u42 Z2234 42),Z3792,Z970⟩⟩,⟨⟨(R u7 Z341 7),Z1221,(R u101 Z2736 101),(R u7 Z341 7)⟩,⟨(R Z598 u92 92),Z1612,Z3321,(R Z598 u92 92)⟩,⟨Z802,(R u101 Z1932 101),Z3617,Z802⟩,⟨(R Z1022 u92 92),(R u62 Z2343 62),Z3874,(R Z1022 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u93 Z1058 93),(R u62 Z2349 62),Z3879⟩,⟨(R u71 Z367 71),Z1226,(R u50 Z2766 50),(R u71 Z367 71)⟩,⟨(R u93 Z635 93),Z1628,Z3337,(R u93 Z635 93)⟩,⟨Z811,(R u101 Z1939 101),Z3644,Z811⟩⟩,⟨⟨(R u65 Z66 65),(R Z1123 u94 94),Z2435,(R u65 Z66 65)⟩,⟨Z467,Z1384,(R u127 Z2834 127),Z467⟩,⟨(R Z703 u94 94),Z1751,Z3408,(R Z703 u94 94)⟩,⟨(R u90 Z892 90),Z2056,Z3710,(R u90 Z892 90)⟩⟩,⟨⟨Z186,(R u71 Z1167 71),(R (R u50 Z2567 50) u58 58),Z186⟩,⟨Z526,(R (R u93 (R Z1499 u89 89) 93) u125 125),Z2907,Z526⟩,⟨(R u71 Z748 71),Z1834,Z3486,(R u71 Z748 71)⟩,⟨Z947,Z2214,Z3762,Z947⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1200,Z2657,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z569,(R u127 Z1588 127),(R u62 Z3279 62),Z569⟩,⟨Z788,(R u101 Z1891 101),Z3574,Z788⟩,⟨Z991,Z2256,Z3826,Z991⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1076,(R (R Z2380 u106 106) u126 126),(R (R Z3996 u60 60) u124 124)⟩,⟨Z386,Z1231,(R u62 (R u50 Z2771 50) 62),Z386⟩,⟨(R Z647 u69 69),Z1632,Z3359,(R Z647 u69 69)⟩,⟨(R u65 Z843 65),Z2025,Z3661,(R u65 Z843 65)⟩⟩,⟨⟨Z141,(R Z1128 u94 94),Z2463,Z141⟩,⟨(R u90 Z478 90),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u127 Z2850 127),(R u90 Z478 90)⟩,⟨(R u7 Z713 7),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3436,(R u7 Z713 7)⟩,⟨(R u90 Z907 90),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3716,(R u90 Z907 90)⟩⟩,⟨⟨Z261,(R u71 Z1174 71),(R (R Z2618 u49 49) u59 59),Z261⟩,⟨(R Z540 u67 67),(R u62 Z1520 62),Z2911,(R Z540 u67 67)⟩,⟨Z761,Z1845,Z3509,Z761⟩,⟨Z956,(R (R Z2220 u105 105) u123 123),Z3776,Z956⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1210,(R Z2672 u60 60),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z576,(R u127 (R u93 Z1592 93) 127),(R u127 Z3299 127),Z576⟩,⟨Z795,(R u37 Z1906 37),Z3579,Z795⟩,⟨Z995,(R (R Z2272 u106 106) u124 124),Z3830,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1089,(R (R (R Z2408 u39 39) u45 45) u63 63),(R (R Z4111 u60 60) u124 124)⟩,⟨(R u65 Z418 65),Z1341,Z2795,(R u65 Z418 65)⟩,⟨Z677,(R (R Z1655 u92 92) u94 94),Z3382,Z677⟩,⟨Z865,(R Z2033 u39 39),Z3670,Z865⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1145 7),Z2485,(R Z163 u3 3)⟩,⟨Z493,Z1400,Z2865,Z493⟩,⟨(R u7 Z723 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3452,(R u7 Z723 7)⟩,⟨Z921,(R (R u42 Z2143 42) u58 58),Z3750,Z921⟩⟩,⟨⟨(R Z270 u5 5),Z1191,(R Z2643 u113 113),(R Z270 u5 5)⟩,⟨Z546,(R (R Z1579 u29 29) u63 63),(R u127 Z3257 127),Z546⟩,⟨Z771,Z1858,Z3524,Z771⟩,⟨(R Z966 u67 67),(R u42 Z2225 42),Z3783,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z338 7),Z1217,Z2692,(R u7 Z338 7)⟩,⟨(R Z595 u92 92),(R u127 Z1598 127),Z3317,(R Z595 u92 92)⟩,⟨Z799,(R u37 Z1912 37),Z3614,Z799⟩,⟨(R Z1018 u92 92),Z2329,Z3866,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1099,(R u127 Z2420 127),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u42 Z444 42),(R (R Z1363 u25 25) u59 59),Z2813,(R u42 Z444 42)⟩,⟨Z685,(R u50 (R u42 Z1726 42) 50),Z3388,Z685⟩,⟨(R u50 Z877 50),Z2051,Z3691,(R u50 Z877 50)⟩⟩,⟨⟨Z181,(R u71 Z1158 71),(R u50 Z2560 50),Z181⟩,⟨Z520,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2885,Z520⟩,⟨(R u71 Z739 71),Z1824,Z3471,(R u71 Z739 71)⟩,⟨Z935,(R (R Z2193 u41 41) u59 59),Z3757,Z935⟩⟩,⟨⟨Z288,Z1196,(R u50 Z2648 50),Z288⟩,⟨Z557,(R u127 (R u93 Z1583 93) 127),(R u127 (R Z3262 u123 123) 127),Z557⟩,⟨Z777,Z1868,Z3530,Z777⟩,⟨Z976,(R u42 Z2236 42),Z3794,Z976⟩⟩,⟨⟨(R u71 Z362 71),Z1222,(R u101 Z2742 101),(R u71 Z362 71)⟩,⟨Z599,Z1613,Z3322,Z599⟩,⟨Z803,(R u101 Z1933 101),Z3618,Z803⟩,⟨Z1023,(R u62 Z2345 62),Z3875,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u93 Z1060 93),Z2359,Z3881⟩,⟨(R u71 Z368 71),Z1227,(R u62 Z2767 62),(R u71 Z368 71)⟩,⟨(R u93 Z637 93),Z1629,Z3339,(R u93 Z637 93)⟩,⟨(R u1 Z814 1),(R u101 Z1940 101),Z3651,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1124 u94 94),Z2458,(R u65 Z70 65)⟩,⟨(R u90 Z469 90),(R (R Z1388 u89 89) u92 92),(R u127 Z2837 127),(R u90 Z469 90)⟩,⟨(R Z704 u94 94),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3432,(R Z704 u94 94)⟩,⟨(R u90 Z895 90),Z2057,Z3712,(R u90 Z895 90)⟩⟩,⟨⟨Z187,(R u71 Z1169 71),Z2594,Z187⟩,⟨Z529,Z1514,Z2908,Z529⟩,⟨(R u71 Z749 71),Z1839,Z3491,(R u71 Z749 71)⟩,⟨Z948,(R (R Z2217 u105 105) u123 123),Z3763,Z948⟩⟩,⟨⟨(R u71 Z320 71),Z1202,(R u50 Z2659 50),(R u71 Z320 71)⟩,⟨Z570,(R u127 Z1589 127),(R u62 Z3280 62),Z570⟩,⟨Z790,(R u101 Z1892 101),Z3575,Z790⟩,⟨Z992,Z2258,Z3827,Z992⟩⟩⟩,⟨⟨⟨Z35,Z1079,Z2382,(R (R Z4014 u60 60) u124 124)⟩,⟨Z387,Z1232,(R u50 Z2772 50),Z387⟩,⟨Z652,Z1641,Z3372,Z652⟩,⟨(R u65 Z849 65),Z2028,Z3663,(R u65 Z849 65)⟩⟩,⟨⟨Z155,(R u7 Z1137 7),Z2465,Z155⟩,⟨(R u90 Z480 90),(R (R Z1392 u92 92) u123 123),(R Z2855 u103 103),(R u90 Z480 90)⟩,⟨(R u7 Z714 7),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3439,(R u7 Z714 7)⟩,⟨(R Z913 u114 114),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3718,(R Z913 u114 114)⟩⟩,⟨⟨Z264,Z1182,(R (R Z2620 u49 49) u59 59),Z264⟩,⟨(R Z541 u67 67),Z1553,(R u62 (R Z3184 u58 58) 62),(R Z541 u67 67)⟩,⟨Z764,Z1849,Z3510,Z764⟩,⟨Z958,(R (R Z2222 u105 105) u123 123),Z3778,Z958⟩⟩,⟨⟨Z334,Z1212,Z2679,Z334⟩,⟨Z577,(R u127 (R u93 Z1594 93) 127),(R u127 Z3300 127),Z577⟩,⟨Z796,(R u37 Z1908 37),Z3610,Z796⟩,⟨Z996,(R u101 Z2304 101),Z3832,Z996⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1092,(R u127 Z2411 127),Z4140⟩,⟨(R u65 Z424 65),Z1347,(R (R Z2800 u114 114) u126 126),(R u65 Z424 65)⟩,⟨Z678,(R Z1656 u94 94),Z3384,Z678⟩,⟨(R u50 Z868 50),(R Z2034 u39 39),Z3677,(R u50 Z868 50)⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1146 7),Z2486,(R Z164 u3 3)⟩,⟨Z496,Z1402,Z2869,Z496⟩,⟨(R u7 Z725 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3454,(R u7 Z725 7)⟩,⟨Z922,Z2170,Z3752,Z922⟩⟩,⟨⟨Z284,Z1193,(R (R Z2644 u113 113) u123 123),Z284⟩,⟨Z547,(R u93 Z1580 93),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z547⟩,⟨Z772,Z1865,Z3525,Z772⟩,⟨(R Z968 u67 67),(R u42 Z2227 42),Z3784,(R Z968 u67 67)⟩⟩,⟨⟨(R u7 Z339 7),Z1219,(R (R Z2694 u114 114) u124 124),(R u7 Z339 7)⟩,⟨(R Z596 u92 92),Z1606,Z3318,(R Z596 u92 92)⟩,⟨Z800,(R u37 Z1915 37),Z3615,Z800⟩,⟨(R Z1020 u92 92),(R u62 (R u42 Z2341 42) 62),Z3868,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1100,(R u127 Z2424 127),(R (R Z4162 u60 60) u124 124)⟩,⟨(R u42 Z447 42),(R (R Z1364 u25 25) u59 59),(R (R (R Z2830 u39 39) u53 53) u63 63),(R u42 Z447 42)⟩,⟨(R Z699 u94 94),(R u50 (R u42 Z1729 42) 50),Z3390,(R Z699 u94 94)⟩,⟨(R u50 Z880 50),Z2052,Z3696,(R u50 Z880 50)⟩⟩,⟨⟨Z182,(R u71 Z1161 71),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z182⟩,⟨Z522,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2890,Z522⟩,⟨(R u71 Z742 71),Z1825,Z3475,(R u71 Z742 71)⟩,⟨(R Z938 u3 3),(R (R Z2194 u41 41) u59 59),Z3758,(R Z938 u3 3)⟩⟩,⟨⟨Z290,Z1197,(R u50 Z2650 50),Z290⟩,⟨Z560,Z1584,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z560⟩,⟨Z778,Z1869,Z3534,Z778⟩,⟨Z982,(R u42 Z2238 42),Z3818,Z982⟩⟩,⟨⟨(R u71 Z363 71),Z1223,(R (R Z2748 u113 113) u125 125),(R u71 Z363 71)⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),Z1614,Z3324,(R (R (R Z625 u5 5) u29 29) u45 45)⟩,⟨Z804,(R u101 Z1934 101),Z3619,Z804⟩,⟨(R (R (R Z1047 u5 5) u29 29) u53 53),(R u62 (R u42 Z2346 42) 62),Z3876,(R (R (R Z1047 u5 5) u29 29) u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
